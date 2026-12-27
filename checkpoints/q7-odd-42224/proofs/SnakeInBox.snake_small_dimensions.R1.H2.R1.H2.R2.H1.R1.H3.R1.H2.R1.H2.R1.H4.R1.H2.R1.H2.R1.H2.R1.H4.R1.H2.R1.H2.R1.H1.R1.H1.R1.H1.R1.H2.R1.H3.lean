import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2374563 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1695879) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628540153895) (lf 1712209) (lf 139104127639725)) (node (node (lf 1695889) (lf 126455112319016) (lf 1695889) (lf 1695889)) (lf 35737416572945) (lf 53332287348821) (lf 137454121795762)) (node (node (lf 118209782210711) (lf 138551351017536) (lf 118209782210711) (lf 118209782210711)) (lf 2072763) (lf 9298154428528259072156) (lf 3211535)) (node (node (lf 53328528793629) (lf 138553498501216) (lf 53328528793629) (lf 53328528793629)) (lf 125908377247941) (lf 108203214755541699262988326) (lf 3490133))) (node (node (node (lf 10000343173) (lf 85772107743256) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 8265082710607389065360) (lf 61030076833839)) (node (node (lf 14027071633) (lf 15436447846) (lf 14027071633) (lf 14027071633)) (lf 1466419) (lf 136903762043081) (lf 8523849851)) (node (node (lf 88520954929301) (lf 17046683715) (lf 88520954929301) (lf 88520954929301)) (lf 34638576148527) (lf 9371954918371161129118) (lf 3440925)) (node (lf 123705863938193) (lf 99135754527527676485877768) (lf 62129454243881) (lf 3539297))) (node (node (node (lf 1630343) (lf 16644243480) (lf 1630343) (lf 1630343)) (lf 792726454291169416) (lf 102762089264516544363790356) (lf 132507192107241)) (node (node (lf 46731190542357) (lf 126456051843126) (lf 46731190542357) (lf 46731190542357)) (lf 11946721428) (lf 1794139) (lf 140204578824383)) (node (node (lf 50031738724379) (lf 15033172047) (lf 50031738724379) (lf 50031738724379)) (lf 1581121) (lf 6913040483) (lf 3408183)) (node (lf 11208532131) (lf 1695949) (lf 132506789388489) (lf 3482023))) (node (node (node (lf 7379454317793297612932) (lf 131951865233436) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11611185293) (lf 990910679573102740) (lf 958515)) (node (node (lf 7822122132367603810436) (lf 131953878499386) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465886920854) (lf 68725718556701) (lf 8389402689)) (node (node (lf 2080595991) (lf 126458065109076) (lf 2080595991) (lf 2080595991)) (lf 1630403) (lf 107598678076773038304280644) (lf 3342663)) (node (lf 125905692565667) (lf 15906513101) (lf 16040943843) (lf 10201653272)))) (node (node (node (node (lf 1597573) (lf 15033171975) (lf 1597573) (lf 1597573)) (lf 100616656707747) (lf 62128917192721) (lf 139104396091597)) (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (lf 132503030849709) (lf 53332287348761) (lf 8523800679)) (node (node (lf 7896026205551422750854) (lf 14228676692) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16980123821) (lf 53332690001951) (lf 3326223)) (node (node (lf 53330676293661) (lf 138553766936676) (lf 53330676293661) (lf 53330676293661)) (lf 8412670172895966150788) (lf 131407277777095) (lf 3424599))) (node (node (node (lf 11074117765) (lf 102264782405656) (lf 11074117765) (lf 11074117765)) (lf 89464347826477860678582308) (lf 6107603027) (lf 140203907735727)) (node (node (lf 82814444134824463330082835) (lf 17047060606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959840803) (lf 136904298930389) (lf 16980599003)) (node (node (lf 119307817394327) (lf 116561655005256) (lf 119307817394327) (lf 119307817394327)) (lf 106115691372719) (lf 6510338129) (lf 3178789)) (node (lf 123708011454617) (lf 128107668906183) (lf 57731139051561) (lf 3457381))) (node (node (node (lf 22541666230281) (lf 11544002588) (lf 22541666230281) (lf 22541666230281)) (lf 1044931881915941000) (lf 102762974726248130400518164) (lf 132507191877809)) (node (node (lf 10268876947) (lf 139650191573046) (lf 10268876947) (lf 10268876947)) (lf 93696104730989123407855654) (lf 14832853203) (lf 140204511707326)) (node (node (lf 981886983952629915) (lf 15436734566) (lf 981886983952629915) (lf 981886983952629915)) (lf 4362543153) (lf 6913024035) (lf 3359035)) (node (lf 15235080355) (lf 1794255) (lf 136905372803273) (lf 3506547))) (node (node (node (lf 112709673787525) (lf 11544100904) (lf 112709673787525) (lf 112709673787525)) (lf 3288719403) (lf 103367511405016791359471638) (lf 974899)) (node (node (lf 30238650343447) (lf 12885450816) (lf 30238650343447) (lf 30238650343447)) (lf 31339772715033) (lf 139103053766869) (lf 3227907)) (node (node (lf 86441664369572614550798358) (lf 139652204838996) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 46734412161093) (lf 130307497681093) (lf 3457353)) (node (lf 125905692598437) (lf 15906611405) (lf 9224444023324234498218) (lf 12214255623)))) (node (node (node (node (lf 1597587) (lf 15436144742) (lf 1597587) (lf 1597587)) (lf 127005875314855) (lf 132505178579145) (lf 130307497500845)) (node (node (lf 1140957193) (lf 1597612) (lf 1140957193) (lf 1140957193)) (lf 97318390276241) (lf 48933972287513) (lf 7986798647)) (node (node (lf 31338296188949) (lf 15033983072) (lf 31338296188949) (lf 31338296188949)) (lf 2072733) (lf 123710025195735) (lf 3375385)) (node (node (lf 88521357631641) (lf 138553901154406) (lf 88521357631641) (lf 88521357631641)) (lf 127008023060679) (lf 1044962122311188646) (lf 3359067))) (node (node (node (lf 13221798021) (lf 10201194520) (lf 13221798021) (lf 13221798021)) (lf 97318121824421) (lf 14430150867) (lf 9372026984762365821102)) (node (node (lf 12013723795) (lf 13087719478) (lf 12013723795) (lf 12013723795)) (lf 1466531) (lf 136903762026649) (lf 16846250171)) (node (node (lf 720660063086346376) (lf 131954818023496) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200686117023) (lf 123710025179297) (lf 3424553)) (node (lf 8265006124671624773776) (lf 7969930299079227113608) (lf 128108608659657) (lf 3408231))) (node (node (node (lf 92918464454789) (lf 13087506460) (lf 92918464454789) (lf 92918464454789)) (lf 58827831861283) (lf 117112149942421) (lf 8892402629997261095088)) (node (node (lf 86321931657349) (lf 109963645616186) (lf 86321931657349) (lf 86321931657349)) (lf 93696104730988573316399126) (lf 16846151899) (lf 8523849841)) (node (node (lf 10478164982626875768844) (lf 2031823) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12953575585) (lf 15772475619) (lf 3522875)) (node (lf 55528088969251) (lf 1053962173398220994) (lf 9150666052579048063176) (lf 3187075))) (node (node (node (lf 918828892453707908) (lf 13087604776) (lf 918828892453707908) (lf 918828892453707908)) (lf 11745452199) (lf 122610110881991) (lf 679987)) (node (node (lf 84023517546408279781031942) (lf 13893107776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11585104751532957909018) (lf 123709890928797) (lf 3350935)) (node (node (lf 10671579287) (lf 131955757547606) (lf 10671579287) (lf 10671579287)) (lf 55530236715013) (lf 1062977070778040516) (lf 3244363)) (node (lf 11611185285) (lf 663631) (lf 68727060930661) (lf 12885426183)))) (node (node (node (node (lf 872488965) (lf 16912449543) (lf 872488965) (lf 872488965)) (lf 6715398561535624495238) (lf 123709085524113) (lf 1957999)) (node (node (lf 10805715081) (lf 14228488276) (lf 10805715081) (lf 10805715081)) (lf 106114751733905) (lf 136903762043093) (lf 2040024)) (node (node (lf 84628054252200188107210772) (lf 2031683) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 35738356244527) (lf 140202833862815) (lf 3490073)) (node (node (lf 123705863954585) (lf 139654083887216) (lf 123705863954585) (lf 123705863954585)) (lf 1646665) (lf 62129454243941) (lf 3375457))) (node (node (node (lf 581639) (lf 123155503644696) (lf 581639) (lf 581639)) (lf 128104984289447) (lf 14430134419) (lf 62129856946257)) (node (node (lf 15944596496403) (lf 116560447045686) (lf 15944596496403) (lf 15944596496403)) (lf 12282388627) (lf 136903761928345) (lf 139105000063196)) (node (node (lf 972865490711117960) (lf 14227767375) (lf 972865490711117960) (lf 972865490711117960)) (lf 140200551833775) (lf 1013431976714698912) (lf 3506479)) (node (lf 2617548835) (lf 647245) (lf 136904835915977) (lf 3309933))) (node (node (node (lf 110511187435657) (lf 117658213859356) (lf 110511187435657) (lf 110511187435657)) (lf 1053937981860438178) (lf 990910679573217476) (lf 974965)) (node (node (lf 14295441557) (lf 117660227125306) (lf 14295441557) (lf 14295441557)) (lf 855784546461073558) (lf 68725718605909) (lf 8523751489)) (node (node (lf 10805813389) (lf 17047347326) (lf 10805813389) (lf 10805813389)) (lf 581699) (lf 1876069) (lf 3440961)) (node (lf 95119098552483) (lf 5167947789) (lf 7449960491) (lf 3416479))) (node (node (node (lf 9961593105864873607174) (lf 116559507521576) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040452263) (lf 972895731106496662) (lf 2056371)) (node (node (lf 118208171548823) (lf 125357211287616) (lf 118208171548823) (lf 118208171548823)) (lf 1581243) (lf 139103053717709) (lf 3178765)) (node (node (lf 14966579351) (lf 125359358771296) (lf 14966579351) (lf 14966579351)) (lf 112713432342661) (lf 1062977070777794724) (lf 3375445)) (node (lf 8412490009117514285188) (lf 1712335) (lf 132507057873125) (lf 1597575))))) (node (node (node (node (node (lf 1106053) (lf 14228185172) (lf 1106053) (lf 1106053)) (lf 56628003266595) (lf 62127843418185) (lf 139104396091621)) (node (node (lf 1302663) (lf 131952670539816) (lf 1302663) (lf 1302663)) (lf 62126769446953) (lf 48934106603593) (lf 8389566565)) (node (node (lf 6715326495144419672198) (lf 139650862661696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1581229) (lf 1826911) (lf 3244303)) (node (node (lf 18143888220177) (lf 139653010145376) (lf 18143888220177) (lf 18143888220177)) (lf 125908377182341) (lf 108203214782563847118569510) (lf 3539285))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 8855446076609906966672) (lf 110621361578709332567638062)) (node (node (lf 7674638256168252833928) (lf 16107536496) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3959873587) (lf 119311441666201) (lf 8389615675)) (node (node (lf 84122774184073) (lf 17047249022) (lf 84122774184073) (lf 84122774184073)) (lf 34638576148511) (lf 9371950412022486253726) (lf 3490077)) (node (lf 123708011454621) (lf 99135754527527676485861384) (lf 57731273269289) (lf 3375461))) (node (node (node (lf 1122313) (lf 138548666662936) (lf 1122313) (lf 1122313)) (lf 1044931881915957412) (lf 102762974726248130400632852) (lf 132507192107217)) (node (node (lf 46730922074117) (lf 131953610063926) (lf 46730922074117) (lf 46730922074117)) (lf 1499191) (lf 6376087579) (lf 140204578693311)) (node (node (lf 87421711769747) (lf 15034081376) (lf 87421711769747) (lf 87421711769747)) (lf 4362592313) (lf 7181475939) (lf 3473719)) (node (lf 12013838499) (lf 1679555) (lf 132506789388457) (lf 3359091))) (node (node (node (lf 1155085) (lf 16644276252) (lf 1155085) (lf 1155085)) (lf 15906218149) (lf 1761367) (lf 1007735)) (node (node (lf 1237015) (lf 16644522042) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 123709890978005) (lf 7584096321)) (node (node (lf 4228112411) (lf 131955623329876) (lf 4228112411) (lf 4228112411)) (lf 1728707) (lf 107598678058756990325784612) (lf 3375433)) (node (lf 15369281699) (lf 14832738501) (lf 16846282987) (lf 10470088732)))) (node (node (node (node (lf 1204359) (lf 15033491552) (lf 1204359) (lf 1204359)) (lf 127004935774371) (lf 101553901283135817486237712) (lf 139104396091565)) (node (node (lf 1695919) (lf 12215222326) (lf 1695919) (lf 1695919)) (lf 106114751783081) (lf 48934106505241) (lf 8523800663)) (node (node (lf 1253401) (lf 14362001475) (lf 1253401) (lf 1253401)) (lf 16980123805) (lf 69825364451415) (lf 3391763)) (node (node (lf 35736342700049) (lf 139653278580836) (lf 35736342700049) (lf 35736342700049)) (lf 1630279) (lf 131407277777063) (lf 3473751))) (node (node (node (lf 13221601413) (lf 105563317338136) (lf 13221601413) (lf 13221601413)) (lf 89464347826474012186542088) (lf 5704933395) (lf 140203773485287)) (node (node (lf 10134659219) (lf 102266795671606) (lf 10134659219) (lf 10134659219)) (lf 3959840787) (lf 123709622493337) (lf 17114816747)) (node (node (lf 119307280507017) (lf 117661166649416) (lf 119307280507017) (lf 119307280507017)) (lf 106115691372703) (lf 106389051217826615441096736) (lf 3309861)) (node (lf 7084274890716363292816) (lf 128106595147913) (lf 62129453998121) (lf 3506533))) (node (node (node (lf 40133852274697) (lf 100066027552796) (lf 40133852274697) (lf 40133852274697)) (lf 1400875) (lf 121510599237843) (lf 132506789224625)) (node (node (lf 117108257235091) (lf 105565599039546) (lf 117108257235091) (lf 117108257235091)) (lf 93696104730989123407855638) (lf 16846135515) (lf 140204511576254)) (node (node (lf 981886983952621714) (lf 16107044943) (lf 981886983952621714) (lf 981886983952621714)) (lf 4362477601) (lf 15504023779) (lf 3391803)) (node (lf 15235113123) (lf 1925327) (lf 136905372803241) (lf 3539315))) (node (node (node (lf 112710479126669) (lf 100066832859176) (lf 112710479126669) (lf 112710479126669)) (lf 91277957943850287122169894) (lf 103367511432038939215052822) (lf 1007715)) (node (node (lf 47830836387863) (lf 13087801408) (lf 47830836387863) (lf 47830836387863)) (lf 35737953443865) (lf 121510733455517) (lf 3252619)) (node (node (lf 10805829783) (lf 123159664394326) (lf 10805829783) (lf 10805829783)) (lf 55530505183301) (lf 125909316706469) (lf 3490121)) (node (lf 11342749829) (lf 14832738445) (lf 1941613) (lf 12214919222)))) (node (node (node (node (lf 1597603) (lf 16107233392) (lf 1597603) (lf 1597603)) (lf 100617059360931) (lf 132506252353741) (lf 139104127393965)) (node (node (lf 3288473609) (lf 13423181896) (lf 3288473609) (lf 3288473609)) (lf 132503030833321) (lf 53332287234073) (lf 7986667575)) (node (node (lf 31337759285257) (lf 15301640259) (lf 31337759285257) (lf 31337759285257)) (lf 1135012671697289372) (lf 140202833862875) (lf 3408153)) (node (node (lf 106113677910173) (lf 139653412798566) (lf 106113677910173) (lf 106113677910173)) (lf 7896134315035445444742) (lf 1071984270166769830) (lf 3211615))) (node (node (node (lf 7231862348606289805445) (lf 13892780056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 92919941079177) (lf 14698586323) (lf 9372022478413690945710)) (node (node (lf 14161207443) (lf 109963377180726) (lf 14161207443) (lf 14161207443)) (lf 1466515) (lf 136904298930377) (lf 2072701)) (node (node (lf 972865490711134356) (lf 16644636744) (lf 972865490711134356) (lf 972865490711134356)) (lf 140200551866551) (lf 123709622460577) (lf 3457321)) (node (lf 8265006124671624741008) (lf 8560262138234951729288) (lf 136905372803303) (lf 3457383))) (node (node (node (lf 92919001325701) (lf 109961632350236) (lf 92919001325701) (lf 92919001325701)) (lf 129204361732267) (lf 121510599237829) (lf 1085498367919390896)) (node (node (lf 10537345173) (lf 12482895930) (lf 10537345173) (lf 10537345173)) (lf 105015642841255) (lf 14967070875) (lf 8523849825)) (node (node (lf 10805813403) (lf 16912449615) (lf 10805813403) (lf 10805813403)) (lf 106115624206496) (lf 15504007331) (lf 3350935)) (node (lf 55528088969221) (lf 1679437) (lf 8855486620552901755048) (lf 3219847))) (node (node (node (lf 647185) (lf 109962437656616) (lf 647185) (lf 647185)) (lf 12819226795) (lf 122610110881943) (lf 111830139851395718072385586)) (node (node (lf 100615582834835) (lf 116561118134336) (lf 100615582834835) (lf 100615582834835)) (lf 12819325083) (lf 139103322218701) (lf 3482023)) (node (node (lf 12819095707) (lf 16644751446) (lf 12819095707) (lf 12819095707)) (lf 55531042021381) (lf 1062977070778040484) (lf 3293515)) (node (lf 15369347237) (lf 647239) (lf 62129722662989) (lf 12886007872)))) (node (node (node (node (lf 2483101701) (lf 16912539772) (lf 2483101701) (lf 2483101701)) (lf 8486285992611741450374) (lf 132505178546321) (lf 62129856929895)) (node (node (lf 11879456905) (lf 14362706006) (lf 11879456905) (lf 11879456905)) (lf 132504104607913) (lf 123709622509769) (lf 16712007896)) (node (node (lf 84628054252196339615170568) (lf 2031811) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 35738356244511) (lf 140202699612375) (lf 3522841)) (node (node (lf 88521223381137) (lf 16913465468) (lf 88521223381137) (lf 88521223381137)) (lf 57729259986953) (lf 57731273498697) (lf 3408225))) (node (node (node (lf 1122439) (lf 125354526933016) (lf 1122439) (lf 1122439)) (lf 128104447402121) (lf 8043744303020015894674) (lf 7584211025)) (node (node (lf 46730922074131) (lf 117659958689846) (lf 46730922074131) (lf 46730922074131)) (lf 1466533) (lf 9150593986187843240136) (lf 2089087)) (node (node (lf 1269787) (lf 14228774996) (lf 1269787) (lf 1269787)) (lf 140200551833759) (lf 1013431976446263456) (lf 3178801)) (node (lf 2885984291) (lf 745551) (lf 136904835915945) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 123155772080156) (lf 110512261177481) (lf 110512261177481)) (lf 1053944579064422562) (lf 990910679573217428) (lf 1007733)) (node (node (lf 10537312389) (lf 123157785346106) (lf 10537312389) (lf 10537312389)) (lf 104465887019174) (lf 51133398294557) (lf 8523620417)) (node (node (lf 14832378013) (lf 117661971955796) (lf 14832378013) (lf 14832378013)) (lf 680003) (lf 59930162520101) (lf 3522881)) (node (lf 11342749859) (lf 7315496973) (lf 7181459499) (lf 3441021))) (node (node (node (lf 1187975) (lf 117659019165736) (lf 1187975) (lf 1187975)) (lf 16040583343) (lf 999917878962077846) (lf 1859795)) (node (node (lf 118209782161559) (lf 126456722931776) (lf 118209782161559) (lf 118209782161559)) (lf 16980123835) (lf 121510330736797) (lf 3195149)) (node (node (lf 14966841503) (lf 126458870415456) (lf 14966841503) (lf 14966841503)) (lf 125908377215173) (lf 1892455) (lf 3391829)) (node (lf 1368103) (lf 1695943) (lf 139104396091627) (lf 13422878792))))) (node (node (node (node (node (lf 1204357) (lf 14362001415) (lf 1204357) (lf 1204357)) (lf 56628540137507) (lf 62128917192777) (lf 132507057823949)) (node (node (lf 1433735) (lf 16644374568) (lf 1433735) (lf 1433735)) (lf 11216124826914795094032) (lf 48934106603545) (lf 8389566549)) (node (node (lf 7895918115861830975622) (lf 13423370312) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1581213) (lf 53332690034775) (lf 3260687)) (node (node (lf 35736342732825) (lf 131956697071716) (lf 35736342732825) (lf 35736342732825)) (lf 7822338331541218279556) (lf 108203214782563297027211302) (lf 3359063))) (node (node (node (lf 13221568645) (lf 11543969816) (lf 13221568645) (lf 13221568645)) (lf 26940786663433) (lf 1728595) (lf 140203907735787)) (node (node (lf 1543675923) (lf 2031788) (lf 1543675923) (lf 1543675923)) (lf 3691405347) (lf 136903762043033) (lf 8523833403)) (node (node (lf 119307280507029) (lf 13422420040) (lf 119307280507029) (lf 119307280507029)) (lf 69823216705591) (lf 1843297) (lf 3522845)) (node (lf 106113677861009) (lf 119311039013063) (lf 62129454227529) (lf 3391845))) (node (node (node (lf 22541666164741) (lf 139648178307096) (lf 22541666164741) (lf 22541666164741)) (lf 8560081976655523119240) (lf 102762974708232082422267924) (lf 132507192074449)) (node (node (lf 46731190509573) (lf 16644489270) (lf 46731190509573) (lf 46731190509573)) (lf 30239992635415) (lf 104576584825608357357961242) (lf 140203773386943)) (node (node (lf 837756402579759250) (lf 15301640271) (lf 837756402579759250) (lf 837756402579759250)) (lf 4362592305) (lf 6778806307) (lf 3506487)) (node (lf 15235063971) (lf 1794253) (lf 136904835899593) (lf 3391859))) (node (node (node (lf 1207006482650996740) (lf 138548935098396) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 15906218125) (lf 103367511432038939215151174) (lf 974947)) (node (node (lf 30238247673875) (lf 138550948364346) (lf 30238247673875) (lf 30238247673875)) (lf 35737953558569) (lf 139103322218715) (lf 3162371)) (node (node (lf 6375596059) (lf 16644735060) (lf 6375596059) (lf 6375596059)) (lf 1859779) (lf 130307766132963) (lf 3408201)) (node (lf 11611218085) (lf 15906480325) (lf 16040943787) (lf 11275395112)))) (node (node (node (node (lf 1335431) (lf 15301640199) (lf 1335431) (lf 1335431)) (lf 100617059377319) (lf 101553901350691461298487312) (lf 132507057627309)) (node (node (lf 927837191354318982) (lf 12483657786) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030849705) (lf 53332287332425) (lf 8523800631)) (node (node (lf 18143619768341) (lf 14362894422) (lf 18143619768341) (lf 18143619768341)) (lf 1417373) (lf 105785658228184424664121374) (lf 3227927)) (node (node (lf 53328528744465) (lf 131956831289446) (lf 53328528744465) (lf 53328528744465)) (lf 56630687899719) (lf 1071984270166999238) (lf 3490135))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 11074183301) (lf 11074183301)) (lf 89464347826477860678582280) (lf 6107619411) (lf 140203773452463)) (node (node (lf 14161191059) (lf 105565330604086) (lf 14161191059) (lf 14161191059)) (lf 1499315) (lf 136903762026697) (lf 17114816731)) (node (node (lf 88520954912905) (lf 123158724870216) (lf 88520954912905) (lf 88520954912905)) (lf 140200686117047) (lf 123710025212121) (lf 3375401)) (node (lf 8264866511433774596240) (lf 128107668906181) (lf 132506789404901) (lf 3539301))) (node (node (node (lf 40134926016521) (lf 102265050841116) (lf 40134926016521) (lf 40134926016521)) (lf 32438747488291) (lf 119311307530437) (lf 1085498367919587536)) (node (node (lf 10537312403) (lf 12482797626) (lf 10537312403) (lf 10537312403)) (lf 93696104703966975552176150) (lf 14832853147) (lf 140203706269886)) (node (node (lf 1286173) (lf 16107823216) (lf 1286173) (lf 1286173)) (lf 11806208975238511067168) (lf 15772459235) (lf 3440955)) (node (lf 8338730055520019054755) (lf 1925315) (lf 132506789159081) (lf 3252619))) (node (node (node (lf 112711552868493) (lf 102265856147496) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 122610110882003) (lf 811091)) (node (node (lf 47832447000599) (lf 109964048269376) (lf 47832447000599) (lf 47832447000599)) (lf 1531963) (lf 123709890928845) (lf 3293443)) (node (node (lf 12819112095) (lf 125358687682646) (lf 12819112095) (lf 12819112095)) (lf 55531042054213) (lf 130307766132901) (lf 3539273)) (node (lf 15369314469) (lf 8707854109071898083468) (lf 62129722712165) (lf 12482723847)))) (node (node (node (node (lf 873787397950718084) (lf 2031623) (lf 873787397950718084) (lf 873787397950718084)) (lf 127005875298467) (lf 132505178579089) (lf 9298240007368016167084)) (node (node (lf 9731940489) (lf 1409103) (lf 9731940489) (lf 9731940489)) (lf 132504104607917) (lf 123709622509781) (lf 16712007896)) (node (node (lf 31338296188937) (lf 15302418532) (lf 31338296188937) (lf 31338296188937)) (lf 1564735) (lf 140202833862871) (lf 3424537)) (node (node (lf 123705863954589) (lf 16644964464) (lf 123705863954589) (lf 123705863954589)) (lf 8486430125394151096454) (lf 1071983720075411622) (lf 3277151))) (node (node (node (lf 1105927) (lf 116558433779736) (lf 1105927) (lf 1105927)) (lf 128104447402149) (lf 14295916691) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 12214460470) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 123709622395033) (lf 14020088513050675347548)) (node (node (lf 972861642219094152) (lf 138551887888456) (lf 972861642219094152) (lf 972861642219094152)) (lf 140200551866543) (lf 1013431976714764496) (lf 3506473)) (node (lf 8265006124671490523280) (lf 8560262142083443769480) (lf 132506789404873) (lf 3506535))) (node (node (node (lf 110511187370117) (lf 13892812828) (lf 110511187370117) (lf 110511187370117)) (lf 129204227498147) (lf 121510599237781) (lf 1085498367650955440)) (node (node (lf 10268876933) (lf 13893058618) (lf 10268876933) (lf 10268876933)) (lf 105015642841239) (lf 9224371956933029675162) (lf 8523849793)) (node (node (lf 14832345243) (lf 16913129596) (lf 14832345243) (lf 14832345243)) (lf 1597507) (lf 15772442787) (lf 3375425)) (node (lf 1315073083908046852) (lf 5436448781) (lf 9150634525732254580904) (lf 3375485))) (node (node (node (lf 647199) (lf 11274936360) (lf 647199) (lf 647199)) (lf 16040452267) (lf 999917878962176198) (lf 2056419)) (node (node (lf 118207768879251) (lf 117660629778496) (lf 118207768879251) (lf 118207768879251)) (lf 16845889723) (lf 123709890863261) (lf 3514795)) (node (node (lf 14966579355) (lf 138552827412566) (lf 14966579355) (lf 14966579355)) (lf 117111747322053) (lf 1044961022799544484) (lf 3342667)) (node (lf 125905692565637) (lf 778319) (lf 68726792429645) (lf 1597447)))) (node (node (node (node (lf 2483134469) (lf 17046683655) (lf 2483134469) (lf 2483134469)) (lf 8486322024707295297670) (lf 132506252353681) (lf 69826572574823)) (node (node (lf 14026940553) (lf 15033794656) (lf 14026940553) (lf 14026940553)) (lf 132503030800529) (lf 136904298930391) (lf 16712007896)) (node (node (lf 84628054252200188107210760) (lf 16912449603) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 35738356211759) (lf 140202699579551) (lf 3375389)) (node (node (lf 106113677893785) (lf 17047683198) (lf 106113677893785) (lf 106113677893785)) (lf 99135754527527676485877828) (lf 57731273498665) (lf 3440993))) (node (node (node (lf 1237127) (lf 126454038577176) (lf 1237127) (lf 1237127)) (lf 128104984289445) (lf 1744981) (lf 7584210993)) (node (node (lf 46731190509587) (lf 123157516910646) (lf 46731190509587) (lf 46731190509587)) (lf 1466517) (lf 8265118743802991411352) (lf 8523833455)) (node (node (lf 32437673631771) (lf 14362001487) (lf 32437673631771) (lf 32437673631771)) (lf 7084410014100092207262) (lf 1013430876934635680) (lf 3244337)) (node (lf 6644080675) (lf 876623) (lf 128108608430249) (lf 3309935))) (node (node (node (lf 110512261243017) (lf 125354795368476) (lf 110512261243017) (lf 110512261243017)) (lf 11879686309) (lf 972894631594852500) (lf 958563)) (node (node (lf 14295474325) (lf 125356808634426) (lf 14295474325) (lf 14295474325)) (lf 104465887019158) (lf 68725987057749) (lf 8389533793)) (node (node (lf 10537312397) (lf 123159530176596) (lf 10537312397) (lf 10537312397)) (lf 811075) (lf 64328745918501) (lf 3547567)) (node (lf 125905424130211) (lf 14027432133) (lf 16040960235) (lf 3539325))) (node (node (node (lf 1302673) (lf 123156577386536) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 999917328870719638) (lf 1859763)) (node (node (lf 100615985488019) (lf 131954281152576) (lf 100615985488019) (lf 100615985488019)) (lf 1532077) (lf 8265136760400524181660) (lf 3244301)) (node (node (lf 1318945) (lf 131956428636256) (lf 1318945) (lf 1318945)) (lf 117111478853765) (lf 108203214782563847118798918) (lf 3424597)) (node (lf 56627600613411) (lf 1827023) (lf 132507057873069) (lf 1695751))))) (node (node (node (node (node (lf 1335429) (lf 14362402902) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 53331750363153) (lf 132507057823917)) (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 97318524526761) (lf 53332287348809) (lf 7852564565)) (node (node (lf 7896026205551489900678) (lf 1597519) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 2072769) (lf 69825498701911) (lf 3293455)) (node (node (lf 53328528777241) (lf 16644866148) (lf 53328528777241) (lf 53328528777241)) (lf 8412634141899923931268) (lf 131407277777123) (lf 3408215))) (node (node (node (lf 10000375941) (lf 100065759117336) (lf 10000375941) (lf 10000375941)) (lf 31338833174537) (lf 5839167571) (lf 140203907735783)) (node (node (lf 1812127763) (lf 16912842876) (lf 1812127763) (lf 1812127763)) (lf 3691405331) (lf 123709622493385) (lf 17114833147)) (node (node (lf 88520954929289) (lf 13893173320) (lf 88520954929289) (lf 88520954929289)) (lf 140200686117051) (lf 53332690051153) (lf 3440927)) (node (lf 123705863905425) (lf 128107132035271) (lf 62129454227497) (lf 3424613))) (node (node (node (lf 40133852209157) (lf 92369446043676) (lf 40133852209157) (lf 40133852209157)) (lf 1044931881915957384) (lf 102762974726246480931749908) (lf 132507192074417)) (node (node (lf 86321931657363) (lf 138550679928886) (lf 86321931657363) (lf 86321931657363)) (lf 93694038668630720082395158) (lf 14967087323) (lf 140204511707358)) (node (node (lf 981871590655615122) (lf 15302516836) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362592289) (lf 7181492323) (lf 3522871)) (node (lf 11476983971) (lf 1925325) (lf 136904835899561) (lf 3473779))) (node (node (node (lf 95117487743109) (lf 139648446742556) (lf 95117487743109) (lf 95117487743109)) (lf 8707655931444491223180) (lf 103367511432038939215151126) (lf 974931)) (node (node (lf 47830433718291) (lf 139650460008506) (lf 47830433718291) (lf 47830433718291)) (lf 35737953558553) (lf 123709890977949) (lf 3195139)) (node (node (lf 4228112407) (lf 138552693194836) (lf 4228112407) (lf 4228112407)) (lf 1613893) (lf 128108474425509) (lf 3424585)) (node (lf 95119098552453) (lf 13758931085) (lf 15772442795) (lf 1409159)))) (node (node (node (node (lf 1335443) (lf 15301927012) (lf 1335443) (lf 1335443)) (lf 127005338443943) (lf 123709085556937) (lf 139104127590573)) (node (node (lf 1187857) (lf 12886310976) (lf 1187857) (lf 1187857)) (lf 106114751766697) (lf 53332287332377) (lf 7986798679)) (node (node (lf 31337759301653) (lf 15033172035) (lf 31337759301653) (lf 31337759301653)) (lf 2072749) (lf 105785658228184424395685918) (lf 3277079)) (node (node (lf 53330676293657) (lf 16644882534) (lf 53330676293657) (lf 53330676293657)) (lf 98530627489893313900199942) (lf 1071984270166999206) (lf 3539287))) (node (node (node (lf 13221666949) (lf 109961363914776) (lf 13221666949) (lf 13221666949)) (lf 89464347826477860678565896) (lf 5839151123) (lf 8855513644349823500462)) (node (node (lf 10403111059) (lf 12214362166) (lf 10403111059) (lf 10403111059)) (lf 1532083) (lf 119311307448473) (lf 17114816699)) (node (node (lf 119307280490633) (lf 126457259802696) (lf 119307280490633) (lf 119307280490633)) (lf 140200686117039) (lf 123710025179345) (lf 3408169)) (node (lf 8265006124671624773784) (lf 8560262142083443769540) (lf 136904835916005) (lf 3359079))) (node (node (node (lf 40134926082057) (lf 105563585773596) (lf 40134926082057) (lf 40134926082057)) (lf 58827831894059) (lf 119311307530389) (lf 1085498367919587504)) (node (node (lf 14295408787) (lf 13087752250) (lf 14295408787) (lf 14295408787)) (lf 93696104730989123407757334) (lf 14967070931) (lf 1148555359906676926)) (node (node (lf 10478164982626875818004) (lf 2031695) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12953575601) (lf 15369789603) (lf 3506491)) (node (lf 1351717) (lf 1925339) (lf 136904835670185) (lf 3449251))) (node (node (node (lf 918820095555379332) (lf 105564391079976) (lf 918820095555379332) (lf 918820095555379332)) (lf 16040468655) (lf 119311441748119) (lf 811059)) (node (node (lf 47832446984211) (lf 12885549120) (lf 47832446984211) (lf 47832446984211)) (lf 11585104751532957909034) (lf 139103322218709) (lf 3326211)) (node (node (lf 14966595743) (lf 126458199326806) (lf 14966595743) (lf 14966595743)) (lf 46734143692805) (lf 128108474179749) (lf 3195211)) (node (lf 125905424130181) (lf 1695823) (lf 68726792478821) (lf 12483354682)))) (node (node (node (node (lf 1089541) (lf 2031751) (lf 1089541) (lf 1089541)) (lf 127005875364007) (lf 132506252353737) (lf 9298240007367613317292)) (node (node (lf 10805715085) (lf 1695916) (lf 10805715085) (lf 10805715085)) (lf 132503030833297) (lf 119311441764553) (lf 2040040)) (node (node (lf 84628054144109948558278664) (lf 16107724912) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 35738356244535) (lf 123710025162911) (lf 3473689)) (node (node (lf 106113677910169) (lf 138554572243056) (lf 106113677910169) (lf 106113677910169)) (lf 8486466157489704943750) (lf 1908841) (lf 3318163))) (node (node (node (lf 188423) (lf 117657945423896) (lf 188423) (lf 188423)) (lf 97318121824393) (lf 14698602707) (lf 7584211053)) (node (node (lf 1220629) (lf 13893025846) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 136904298930329) (lf 16980599005)) (node (node (lf 972865490711134344) (lf 139651399532616) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200551866527) (lf 1013431976714764448) (lf 3522857)) (node (lf 1335331) (lf 8560262142083443753096) (lf 132506789404841) (lf 3539303))) (node (node (node (lf 92919001391241) (lf 116558702215196) (lf 92919001391241) (lf 92919001391241)) (lf 837765199746654370) (lf 119311307415701) (lf 1085497268139327664)) (node (node (lf 117108257235077) (lf 116560715481146) (lf 117108257235077) (lf 117108257235077)) (lf 105015642742935) (lf 1810525) (lf 8523751521)) (node (node (lf 10805813397) (lf 17046683727) (lf 10805813397) (lf 10805813397)) (lf 565315) (lf 8634112179769926238370) (lf 3408193)) (node (lf 10773348921001831055364) (lf 6241755205) (lf 7315742763) (lf 3391869))) (node (node (node (lf 647215) (lf 13892911144) (lf 647215) (lf 647215)) (lf 12819226791) (lf 999917878962176150) (lf 2056403)) (node (node (lf 100615985504407) (lf 123158187999296) (lf 100615985504407) (lf 100615985504407)) (lf 9224227823600260169882) (lf 139103322218653) (lf 3547567)) (node (node (lf 12819095703) (lf 139652339056726) (lf 12819095703) (lf 12819095703)) (lf 125907840344261) (lf 1062975421309026468) (lf 3178833)) (node (lf 15369281669) (lf 909391) (lf 13429734148749317144652) (lf 1105987)))) (node (node (node (node (lf 4630618117) (lf 17046757502) (lf 4630618117) (lf 4630618117)) (lf 1384489) (lf 8855446076609906966728) (lf 62129856897071)) (node (node (lf 11879587985) (lf 15302230116) (lf 11879587985) (lf 11879587985)) (lf 7084346957107568115856) (lf 123709622509721) (lf 2056315)) (node (node (lf 84628054252200188107194376) (lf 16913031292) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 35738356211743) (lf 8265145767599913156766) (lf 3391773)) (node (node (lf 106113677893777) (lf 139654889193596) (lf 106113677893777) (lf 106113677893777)) (lf 99135754527523827993837576) (lf 62129454243913) (lf 3514795))) (node (node (node (lf 1368199) (lf 131951596797976) (lf 1368199) (lf 1368199)) (lf 128104447385737) (lf 102762974726248130400632900) (lf 7584194641)) (node (node (lf 15944596496389) (lf 125356540198966) (lf 15944596496389) (lf 15944596496389)) (lf 1351829) (lf 9150593986187843141784) (lf 8523833439)) (node (node (lf 32437539397651) (lf 14362992726) (lf 32437539397651) (lf 32437539397651)) (lf 9371810785588751483038) (lf 1859683) (lf 3359031)) (node (lf 6644129827) (lf 12175328519692063703106) (lf 136905372803301) (lf 3342703))) (node (node (node (lf 6198790635083801870468) (lf 126454307012636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686285) (lf 990909030104334484) (lf 958547)) (node (node (lf 14295408773) (lf 126456320278586) (lf 14295408773) (lf 14295408773)) (lf 100617260679318) (lf 53332555767837) (lf 8389533761)) (node (node (lf 8117288054694580748428) (lf 125358553464916) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 1614019) (lf 59930162274341) (lf 3211591)) (node (lf 11611185315) (lf 14832771277) (lf 15906726115) (lf 3383707))) (node (node (node (lf 1433745) (lf 125355600674856) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 1777753) (lf 1728691)) (node (node (lf 118209782145171) (lf 16644571200) (lf 118209782145171) (lf 118209782145171)) (lf 1532061) (lf 9298167940976811278492) (lf 3162383)) (node (node (lf 18144022470681) (lf 16644833376) (lf 18144022470681) (lf 18144022470681)) (lf 125907571875973) (lf 108203214782563847118798886) (lf 3473749)) (node (lf 56628003282983) (lf 1958095) (lf 130307900350637) (lf 1105999))))))
set_option maxRecDepth 524288 in
private def p2374563 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd841ca40618076018213ac2750a09278e01e89e296471874590c5410afd2c7e1968352963b109c07684668e0b1c1403c4b1b8d5e1b3a373c6e700012c660288240962f0db41cf47518eba1d423a4c7df0e91286e04f8a1a962b153c0e64b1381fe0b72588c515082e126c29a49d98fbe2762144c2970512023212ac25503992c3e08082dc961b19e43654adf81f611ea16cc03d007e0b6246ac8d515bd2c2e31286c896130f7c1f48652960f181c2bc4b058fbe092c3a482ee9607186432747bb87fa0fe429d450187820f2428047058f761c12531c62714c62b6a57bc60d0ca52bd657a8af687130d7c1c44b018b6a189c32a47af8fbe1eba57fc6250bfa194a525c5150936292c3654afd81ea11da57dc4270885290616e82db01ee290257cc0f302612bde32a865707d217741e8432b86560ca40464af586be0d841d74a178532285a579c6cd0d960ffc33c85e305b608443174af186720cec0464aef81f604da576c057014526b61e389ac95d70ffc1fc865495d30a640464ae7884e11a2572c54b0b192b8e2e0857095c3152c56d4adf8fde0232282c5e504b110b6216850508c91b963e886e500012b76071846895b7189c2c64ad98b3e0e3456bc39d08ca1e143b14ad58cfe0b02569c9770d262322568c5bb0d2d2b3e2e5869c8eeb1dd41df4acd89661a62565c4e909a92b2620383a094330b7c16e827714312b1e16c823305812b16213848306da11143d485608a8f151c2a489ae93830b9c18b82a3069a27045584ac38b922b06259869c957f03a407286fc957b07ec16f4a0386da280a55dc6710885296e34286b514b6110a55cc49d0d312ade36e8ab593722662559c20913e52ac6076869305952abe1c685808e771cec03c4a8789521a6238dc493150d1c563e787148def1bdc38d47018e0201e2556c38d0a8215f2555c5b90d292aa635389da8e6712e434c46f38de61cca553c5cf0d2d2a9610882da9547079445447318f9e1cc238cc0c1150d1bd638c822d0dea1cd2550c2a3062e0804536817504592a7e4ce8999137222224dbc9b70e612a7607f82de8ee31dc41df4a9b8e661f0438b49db861e22a23bdc9db0ef5280e2a085608f871504213868f088a280c3bc87df0f852a6607d847894f302bc53c4a9789be2a3a54ac5630cda1112547c48d151d2a4e371899895230db45084a8f86da1102546c4a50d312a1e0c38a8695170d9c2204a0989662822544c491150f013c08f4a85896e1a62093c12704812a0e2e686569503082416d4a7f870215da53ec1fb0b0129ee13881c704b529e60b8814a94ef1e7c38c4a7585be0b6c071831502320d34539c9b70e2929c615682de94df03ec16f4a6d8d2208041644a6b8402168c11547858fbe1e12534c1a505320d4a2d8c54b06f616c42ba45118a2210dc23a4a6781ee0232532c28d0119298e33a86c894671a9c5194a61813e09bc04641b5872e16f41c941af835e01f40da4a5f884e119a52ec629051a195252dc7db0efb1f3c3be43258d1a0c941654a5986f615c252bc42909b2111a52ac54f0ae51dbe3b783be8e471bd43914a53866a0cdc0464a518a2a1b2a527c1d9039929360ec8240949719dc23b4a498dc2266a523c33305b929162e78a3e9487172434a432f865e0cc40464a41841a023251fc4b90d39183e0f9860f0ae51c7e3ec871e947b14d429e816f035528ee0f28a398526092251bc33b05b928d635386b89467189c3644a318d5e0bda517c39108f1271e4e38580945b1df43e78720945707941244a2984120adc16f4a27835212dc09b4a25865a1b22511c35f06c20eca3d4c7a90f821dfa510c20d06520b8250fc209056e0b6250ec9eb0a55286e1368a1982da0232392c6f70e49285e145808c8f4b1f643d24a158866116a509c3b507660f741c44a11884e1112507c51508ed283606789fe93d727ac3bd4a0b851e07941204a098b8a1a6a257c4af019604d2503c4ad140b173c34e490992120052501c4270d0e19ca500c803127602324ffc4350169269e48287fb134d1e9e3e787a6919f233c3f7801493fb0a6c12349fb8972128c4b949f98b5e1a522b2c5650d0105d64df872c828f05d40a349f789321a6239fc73f0fbe1c424fac079077e1c043e9876e93e70b6c16f8177020927c62df869493df16fc34b49ed8b5e1a5a4f5c7d90f3527a6218847893cf03cc16e47478dee1d1a4f2c2ad05b91ebe3d7857e93c705c405781028f131f3c3c449e188661a024efc65d0cb208042bf49dd886211d24edc7d90e2527663e1867293af0a8c18b82ca8ec3027412247098ec21bc603c86f10e1127462df89d093ab181c0f9857293a709f432b49d18c0e15ca4e7c4a512551e0637a8780939b109c49547d78fb21f5a4e5c4b10d31272620e8538938f1e8c4e2c7df0f5d270e187889293831d544dfc7df0e7d26f6002800f03f126ee0e285569373172c34b49b78f9e1d6237ec00100f21b9c3e987008dd705440a78065027e1bf4374c0010dd61ba24dac7c10f511d6e37b875a93671f643bd49b180fa01fc19e49af80020efc37487cd0ee126b61e785009357107414e86548e771bfc3e8873a935306840ca808c934f076c0f58014934b16dc10882468cbf234446e88d706da10fa1e6c3cd0029112634980ed091211a2220c4410cbe11224d1c2070c3e15fa4d0c37b08b1) (ReplayFast.packedGroup 6 0x221c2e585bb132e26442a086910ac2268c2b18637157e06e42bf48eb8d0e0c8c54788ea973f105c1db4b9d840229b42c18b9b8e721d0a3ecc7d907c61fe25ccc045017e047a533c32b05b60b7410b8a66972f03ac07386fc972b0a9415386e695ef1a442d18af70cde19b45368b7f08c92bde348820105ca16043db87b50e8e1dac536867108c90a5e14b841515ed2c2e28a89dc8d631ac41998b0a97270c0c4464b918b460e34347839f07420d9c20085710c9a14fc5c7c6190af916362c8858d04f208625c6c49d0d292e2e222877b02352e260f98b06970f1584336843e970b153c4ea4b83882e12cc29e4b8185d603040c28a8890e31a442488427071a03b443882cc96ff1dac3a24b7d91362ae444e4a2f81fe10e45174a11890a28425bdc2ad05812de6393877e96ef0ba417588ac95f70acc15887c88647121457d417f827a05fc0a7432186460c843764b758a962752381c2ab08561c0a5b9c66d0b012dc631286ab0d8d15163b885450dd11ee62da8553042a163a2fbc2a314d90efe2fb83bf0f712dbe214843e96db21845b5c30d11452da642d830d11392d9e19682dc92270c1418188488f8f0acc3e3480d928a244c40689f48eeb10dc34046ef8f0a11a22f9c54f0aed08be02281d3045d17b62f985ed0abe1dd4377842b017611125b2c9550026002400887cc8dcb24ec3724b638c061ae25b0c4130a712d7e0718abc830701240c1811e96bb182c309894d002600240088014803708a400d822c819b033406d87ca96b722740f9897896b30c1c188884e96af0c3c188884896ab0d8c1b286808ebb1d741ebc44307ae11125a9c0c10622211a110c2210ac52d4607082c0969f0c344534ae389662aaa1bbc37715c52d3618788a48dcb00243724b4b83f6038c171491f91e2247a57ac49115e922c600488b08e33104c32b450b8182137c285871896931e943b24b478d0e127425088f711da137c547836d0efe26d42b1450b8e2626cc54744038c3a0e3434784270eda1e3c3db83a1073e1194234857d08060dbc28580e70a8d2d1639b86f716870ab4117822d039e07ec16082df016e038c08d4b418bba18ba59fc2db05be05dc59ec0ab02092cee0c7818510b52ce6187888a966f22dc009800900221f1a59ac7850e212cce4d9844096630b7416f82770382086a597c30f11192cb6187888e9657123c06084df08852ca616e82df164f09dc10d4b258a9616bc2b94b1d8436003c00380e096371a44100859d162f15042c04af58b520db454a4aeb8606229a0e2c1c50d0122460048890959701240c6811e9463013c2d5822e920b002448249238856110a48fc013002200243e2491b81b603343e449178b7224562508694922319d4363490d8e4e1c5a484c5a9162d241e2d98696920b0044009878c91d725d425089349163004c00887b28dcb004c3724891802600443e448718e8a1dac234485185ca0b9c411482d8b5e152c401c5750ae60f941c248018b661a522b6c56d03f11fe633b845a8ea7107432b462b8c5615442f4435586aa1d4c37e47f58a9a1a023f1c2b5066628c23efc0590836028a3ecc67708b91ca633f845e8dcb00443e841d78dca1ba439487710bea075a3e9c6931635005640980148f9f202c3e747cd90361f323e5c7e10f951f2640b87c88f8f1fac3e347c58fe61f123e8c80312111f0640387c08f671f8c3d9479f901e1e7a3cbc81f0f2d1e463f287908f1b1f9c3c647738ff61dca3b7c6a9159506d61fd81b487a320041e847538ffe1dba1cbc0350ea50d86020836086ab1fdc1aa439587f60e5a1c9c3fb07250e3e1fd839486b30fcc1ac838e87a31fe41e8401380260f42004c00907a1004600883d0802b245c00a47cf922200523e6c91f00291f2e41680148f93246c00a47c7916200523e2c8eb00291f0648680148f67214400a479f922a00523cbc92300291e4643880148f1b224400a4773920a00523b7c90700291d4e3fa801486c30d8400a435586aa00521b1c36300290f0e1e1801486bf0d7c00a436586ca0052377c7530ddd0efe3cb83be80f31e5c03c40018f2e0002386c7cd0e191d763e9876e8dcf1f4c37346fb8fa61bea37fc7d10dfd1cde3ae87368ecf1f3c3b347038fb21c0a054c7d901511d2e3ec874a8ed71e7c3c647698f3e1daa39cc7c10f651c9e3e08768898b1f7c26246738f8e19ca385c7c90ce51c1e3e586728e071f1433944c58f2213121dfc773077d09ae39c826a82d31c9c0b440a98e1602a203cc70700f11bfe37f80788ddb1c0c03c40018dda0002377c6ef00012b665758af4958b1a3c56c4abf806e2afa3e1c6870f852a563438a948a8f0d742a34719891a1c62550c6871589288e1728aa09427288c5094b1b890a2c724d1c69113452b2e2198aca836b0d840da4a578d0a295a192c2a30649188e1fb862288170fc4205450d87ea14321c7c039071d10361f8840c8a1f0fd428740f1806e03c2530c333163526ee1ff8a60870b0d7c1c2405f8076017a210c3f90841108e1fc8422883f0fe420f4105807a0412084c03d0211040e01e8102820f00f4083421b807e086a317c3ff0c5d086601f8218843b00fc10e452187fa148221dc36308750e1e1af83868c630ffc318463386ca26ea2abc3650aad148e1fe85228a3f0ff428f439786c20e5a1c9c361072514161ff8632872b)) (q (ReplayFast.packedGroup 6 0xe3c3f688d9119b145423a847b0cee10e408181770d951fb6348836d09220e345d5831e81372cbc47286df11c21b8446d865f109a22ac17487ef0fda233446984a914861a5419488d10b2e16fc2d9804f11ba237c34882010a82026c4ee88d901da0e342c087b70e8e08ac167409b909a22ac59788e50dbe238436a88e70cbe1b8446d84a90d2a16cc46f86910b7e237452188d10a06145446c80ed09162f2202fc4b3082e0ebc1da802500be026404d8b830a76131c56c42198c4e298c56d85930aa609dc10c4be18ce211a25efc5ef03a226ba18fc69101da0e345734175845a05d4167431d8176030c373422b863e0c7417487470e6e08ac11681d303a20a0455f8701172a0b325eec515093a11ea414c5c5147d197e414865f0e6623425edc78515cd197e32f8b93972621b25a4c56116920e725c9c9b917252f663d88bd7936610fa32fc8290cbe2a3446c465f8cbe237c34c8b2f11ca12dc46d86dd120e23825eac36d15ad197e34c84b711b612c446b8b2f11ca168c1cc884d11561a4c100838d09ba197c46e86dd13de238232fc5590a82197c2c08bd18e721dfa426c8eb0d322cbc472884d11ae12a45e8484d965e239434c884d105212dc5e8c6e111b5277e28189de909b2e4c4f788dd0d2e1724468836d0b66237c2a085970d322c7442687830f5a2f442b180b7039e2dea426cb93137221b434b85c911a21bdc5c0884c9727238459788e517261b7c4654a43895a290a5e9c6790d561ab416e82db0a3e0414366800f0b16086c2e5862e961b05ac0b78b0c97a311fc59788e5163a284422088d909ba127446d4bcf88e60b7253ec9c514fa0b7a5e6c5bb0b252136426830d11192f2e05b8b7a96f32de41d14b238b3e0e341d04aad8b322c8a30ec68b0c3a2ab2586cb0d05b92f262d4854104020e342c08bc796fe11aa5d9c47908ea05e405581028ae32ecc2b84abd85422af25e2c42708c92f0e1ce857d138a1d8a5e0c0e308f52efe336857c977b15443404bbb8a8227142be4bb98b7e15c41ee826f8cae19341378504922b172448a4bb78e6a0cf25dac5c9147d2ece01883849757166c2a08baa97630e342be4baf8a061b1a555c4ad15552eb62e784bd0d312eae3c3878b0f4a1c9c39c8563073e088c2c04ba9884e110c2328ba793661e1a5d2c7810e891ea63d4843e974706142218ba18ef6046232fc427087a2c7446884830cbd2c764718b1d165e2394342868311ae23742df88e10dba2a1c46d4b358aea15cc1f28a3f0709119e2338b3502312ace1588ab297331a9c3404b8f830e046257bc38d15ed2dfe3b587b4964f2c9c4f24b1d8d2e238a57ac5c70d2d29963ac834c946312b434c49eb85d60a0c51849df971e1b1a4dbc9b7045923ae5c988ca8fa7152c2c8479b861a223a39ac27704f21b22138c667084e10ac2c086e70ebe0d6212cc27104b11c265588b7f0fa509660e382588bc70a7453243298d2a16cc2e4838e8373165c06081b90bc6265c19488870b9e16ec2e389351322262431e863986da1a1c2a084910d1e0e345508a110ef21dfc4e287270afa18e41ce46fb86ce0ec226dc2ad05b50ca610f81b9087a053408584db131216bc2e28991126a124437d8a770ed62e044808ab912ea1a3c1c68ae701c603b446382ad174a279416f832916391bee39a84db1312171449a804f092216bc4c885e3132e03042cb8aeb12020bac0c28283045a07ec10088c7055a29d226dc5e3132e06e42cb8953123a206434386fb132216e449a836d0f361eac26d87830dee2e045cc44db86da124434380c10882111457a84db0cda074c384479b81821e04508863c8df7156410f85e3037215ec56685d282c7053c0a8816300ca1bec38047098ac207442f645e38372172c2e485bf110e24d42f189888c7b2ae44ba45e38d0e0db40608aeb157224044ba8b810ef628420dcc1b90d31102610086910ef21e0c4e286f71346160408c818301da03a438483588373260426f848f0182165c5d189970812231c2f188870b9e16ec2e389351322262420285410d221a1c475836d03721de43bf82e7138a1c9c4da8901074615840218637114e15fc0fd8a0a8bc72e8c4cb80c10b2e0ba40dc89890b5e17144c889350d220804027871b0e221c4c38b89c513661bcc116863d13be15fc3368b2a8373137c06081b911d510264c08ba3132e137c0c3848f0182042c4f58887174210243cd85e3080a24d42dc85c5131223ac3c186f70232038c1568b3116f52e961568b7b13ca0b7c0e08329043527ae4cb848f0b9e171c49a8989080a23ac4f585e2974726e42e485bf110e24d44c4850b17430bac5cccaeb120110264c088431742221c20485c90b7e24d43d0c50b1311102642180b71302061c26f8ba1110e1e6c247859712a6247440c89970bc6101420489350b7217142508991131225d42a088eb0d1e1de43c182bd138a1bdc08c8b9901c60b7416f81fb04ee15fc10d861f036e2e5a3cdc7a10f361bdc4d98a8911d624d42e289888bc7265c29585030dc61b5c480899f065a1b2c36686790bc60b6c2c582790c5d2e864c084df1086061c24780b70b96173c2e38997126a26245478783057a1bdc08c80e30dc61b5c16e8901065a267a0dcc48f0f061bdc0c3811f02321dfc4da8779138a1a1c2cb8953123a03b44ba84a1126a1c6c1b6804b008e) (q (ReplayFast.packedGroup 6 0x456083869908fe1a5c2cb8ad10c6a18dc5538a25022a0b442548ab9047513f6501868f0c720e343d1810f17b508ee2f8868306060c1417c809b0d4613f437e88591096217c42b80ed071a109c34782a30a8208ea37ec6a30be21a0c37e86b509c2226237ec5f10d061f6c44c87a70efa0db4060854489fb24a4495811110a50b4636e8bf0847711a43b5870a847300ec01f8a0b0fcd045657a8303113d044621384e10182296a083caf5020e26241838af5020e262456886990c6a18dc55388f905ce22fc013c027093a126411c80ac820f18dc553810705a208ec60c8b2d15a2044408986970b2e1a6417388c1180206b445c84a90dc61a52089c8f505ce22ea088c69908fe1a5c2cb8635093a12640568503047e1a540888c0305ce301a088c4050222044c08a8a1d151d0446202836d09fa0e8c08887670f3a14aa34ac8bd05ce23da27ec36d080a2de4547423f91720b9c47940ad8d4e1b2c363827b015908ee3538ad10d3218d455382ad004e305c24e849904721b1c056c62f078e0f3c2ee80ac84731a6424c849d055a1a9c5688af508e6146c23682df0d0208242ab83c70bbe02b618884fd0d71009e3538bf515a21a6434b8af5055a0c3c01382c1062208d411e81db03d608fc16d82df067600f40828af101661a042ab83c7079e178403886c70a62147a013c2ad182e1a9c5fa8ad10d321a5c57a844906762cf416f803f041208ec11c8af1015a2d5406f8027097a14c4363862f079e178421d86808a6314c429780a2815b1a9c06780ad097a1a042ab85e10bbe1b1c29686b888930ab460b89e515e605e459e42d1820e1a5c56886990c6e2a9c49a899118360b444ba849912ce0cc60dc832f969e2192168c2ad0b2e0b445fd82c085a3118c40d80b70c72259c06780df17fd064e3b587aa820f1a6423f86970b2e2b4431a863715ea2a9c5128193062a0cc4193809b060e20644a9891d1036255449a8991118e0cbc2a082a3011e0a6418288650372259c4fb84a912ea26041c680ed0892010c168810703f62bac12042d18d221a541684449830e1014076838d0d222c8c3b1876d137e1e144e286f705a2112423589a3022e08142178509017e1bf2575c1db03d60afc15d87cd13fe05241e786ad0aae2782574c619175d06b60608638832718d451286990c6e2a9c0c9828b06a62ba4353830b0d9614c40d64ae98d321a5c31b8305035a219425481b912cd064e35d819315522baa0c9cad115d21a6423f86970b2e2fd436586c90a06186418389351322231c2a08b0d12ea126428e8967011a06e414c886503260d4a586c691071a03b45e3857c95d30c1c40d4a25865a289401e803f05c128961968699161a2bcc1fe869715d22892586c32d010e288460b867905721b2c239810495d31a6455c8ae9010e288460b82b902092ba61968af307fa14c428c8ae9163d06b603f8087051606b2512ca25053208e4046817905c128961968af30d321a5c1a98b0d144a19e45e78bd2944b0cb41a98b0d15e62b4434c8a250c5e0f3c60a851e970f1ad43ed877d0f4e2e1a611c4710d8d18de553882f184618dc4214a038d0e280a31bcad1107a1a644dc883f0d2e165c57a883b0c6e20e43718307105518de2a0847f09522ae441a883706da1a3c1c6863b0c6e18fc5e1463b86da1a1c2a0863b1405308e57a883b15a220f42a0869908fe26e441f86970b2e2a9c41786830be21b7441c84a9157220d441b836d14061a3c1c6863b8f462d244e2863b0af930865bf857c95ab10d456a81db03d60d8a60fc45d08b60f8c1c34c1d807a00fc16f4c1b918e0b9c4804c1991da0b9c4594c17841a0ce416d4c1588e62792609c59b0a820db43be87a7151e158c05b81cf058130461218023048d303e2f0868095030adc5404c0d96e611a25f5c0af17d5302e07e8a3698131e6c4274c0789be2d62602c4b31409300e26f8c018622212a5ffcab30f992ff64dc88a297f707944534bf987ca0e225fbc90305ce2322556c68915592fd61ff83fd0d8d2fce2ee8504835b06b41a94bf1860622725f7c48f090a25aa5f6c05b04912fae0b881048ee31dc412786ec97d3144c35686ca97cf0adc10a82de97cb04cc010813697c713841914bc9856e0d825c9c6e10dc6265a54ec2b915392a564d987a5152922c642a88b08bf7254430485fb11212e0e0278493023d09ce139827703991dd6356877496eb0f44008801306c60d843e0851508fa11d424f81028a8b111433685608a87150c2a24b2f85320a2c195808d163b03dc17044af81e612ba570c13902d604d22d6c51508e9067e2d68b748327067c0c9808c91d70f9c1c248e38b5a2b8246fc5150d8d06f631386c702f61b22077c0ef071a1ba40de858091bb026c47148d38ca61b3420e85190119234653682010cde15fa04dc09b172522ae218849908b521c623f86988137026c475484d8d2e1a642dc84bc8fdf1a44076848b071a197c23486710cda0b3434acb9b0b01197e348878f0f161d1c39c82cd0cde160204dc65f109a22ac174821f165e23943f786d50dc21b7c47388db11c2026c46b869508fe12cc24e88d111b20e4c34987ed11be08042d1838d063e21c43c5866f0e7216023f6c5b304311a5604d88d7165e239436a88e70dbe238437088db0cbe042c42688ab163a1fbc34a85c90b7e16cc46888dd11be) (ReplayFast.packedGroup 6 0x22dc076835b01820fbc0278a7d0236252438983fb1366251c343836d14210fbe3dd883314c224ec06083ff157224fc2428351116e022c3fe83ef07f20ff449384b315c6282429d85351292251c0be84d70d0e1504204832294c32a1c1ff435186a220cc3ddc1a907ff0ffc4a143518f7625640458351129b1b5c4a143518f76256434c8ab9150e12cc1a8893e86b7298441982eb05d223c445b8b1707fe250c55c893f14c220cc17588f105d222dc543894d06a3249c027835b07f6251c5ed817d150e24ec1b6868709160f241e583c1034622c40608a110f061bdc1a8435b950e24ec4938ab9127e122c04587fd07de25241ad86f717b605f45724bdb87f20ff429c8307060a1402572ca8712760f241e583c1034622c40608351822e038c1a889e494c30ffc5428942929b0ffc566894287ff022c1ff895917ea1a9c36e89548ca31b8c47843ff8dae022a1fdc5af07f506a625b81a8811725341ff83f915ca022c4788653052a225a045c95115ca25341fc83ff0116172c328408b8682022c5ed89548117022c45b887712a22b944a683f907fe19342d985c91292249c3708943150a2ae44198a7d127d022e4a883f915ca0ffc4a6865301161b544ac408b8102022c1a0829f0d660ff41ff86cd14c209745fd86e112852f6e572894d011602041fc83ff0ca60c3c14f46518ca20a4c44b456f81e60b7a1d6c45f08b615bc01883ad070d0b1e10082c696e70c0c44b4b178f762562572cb1712a11eee1fe83ff15c906a60d487ba962f225c4a683c9162e2dca4e3c541071a271c5014b7387922dcc1fe83ff04c62f6c4ac86cd17ea1abc5fd894306061b844784bfb8116022404083f907fa0c341818a85067a06ac5bd85390a7611542804bdb86061b544784ae5865a1b321fdc3fb07fe2b924e0c185138113de0d184f70a712f5e1ff83fd0d8e25625e9c4b3093a04525e8c6850d06257a564cac913321b5447e42cf8a5a1b1a163c2cf0cd20b1a54dc04f092208b454d811a95931b7c36889028cdf19bc33282c894ff261c4ca85f1133507860f0861114fd248e43e828312f901e62ff80788f7b184c300801280f31844009401b87ee1c0403c86e70f7a006c1418622809b013456440bb8176248a5e7c3830e512efe32a83e10c9d2ee61c7847c9767189432947c785621f1a5d7c6750d952e8e2fc857295fb10e457e470f8e0a1c3c0784b9d8c0a17e45b24b978e7e0b2a198c3310d2d2e3e0ef81f10f992e1e18a83170d961abc46e4b79823a1cfc167422b84021a44027822b16f1277621889dd176605e460f800502052de61008691009e1d1c39b8a6d059e29ac11682a503a60a0413f8abe96e718342fe8b6496bb12dc56749ad80ae04c2204c5a1081103be34880ee880701fc4d6435b8b3e100a138c35b04e12b860608ae095ef18145dc461785ca2bda0c6c04b0319112634784488c2b00fc02085928bdb18541e3861688130ba4204455d8aba17b2077c03701dd26b602089ac8807120c2014b4f8d0e304a138c66d04e12b863428ae0859b1a4c166470b8d0a2e1a31dc59f0c750636249818c8893122c224435786ae1c2a586c48b16191516343854491a31a444684b19806e2e5a1cbc69117390d561cb835493e71a3c4f941ad8b3206b231cc59f0c71286660e8a18934700344d1461d8b32187218fc483063d017e2e4805e865301041944a7d85d229f21d4c2910751280e2cd8a02821f042c08743778c0a0dda066c0d301992c5e3008b5c8c571aac3154905912e2412448c951112106d602081b4872b01041ca438f80820e3a575cab10e0f1d1c3834ae189c22e8a559c4d7087d2abe2a08687084e0e34241836d0b022a9e5e88444921b0e74293843e880f2f5c3b2418d880e06341d0890d0239042657081088cbf03b42448b8e859b0b3432f874308d21ce45b94a8f93b6267a53ec2010b461fba4d6c62f071e106429d8535034226b250ec965086225ca4f9c785138a2efc234469585721f22028c81700b601441c788190f910ea60f38b18872711f41d48476847f038c08b423b983a27ca08ac0410725044e0288248821f26e40138aa718322fdc50e8ad104762bd408a810f0dae1a52087c59f0d122ae4089861d071a043c543823e821f122c343836d021d28960608a96943b230c17388fc9417166c58b49a3801e2aca48ec38708bd206621c80ff08f91d9e2cd8541155d1c2e1b58371135d1bf60c985628c6f0db4343856288930e341b686870b361504087858085a30b7c0bb82da821f1ec43da89b30ed628440878ae6822b23e417388be820f26cc54b4027937204540838997060e041c08a899715a21a6431b8aa711fa0b9c01388c2822b041c08a82d1137223f4370897c85a3041c1684115820e0454168c9b90606228a08ac10715ea04543418af50c6e041c08a8aa713721a5c34c8ad1157223f4498859708fe12a44c6897105ce258c2a0868f071a230c1b682ad05a22dec05b844914220cec3bc8b3d14f90b462cb81cf046a158c16f87a301c62f6a08ac9b91309041e57a8107022a0b4436f88f885a30454083869905a2127427e42d1820e045434c82d1095213f636e86df11ed0b460838115154e0b4436f88ec85a318dc08a810705a21b7c47942d185a21b7c47a42d18be21a6423f86970b2e2b4427e86df11f508ee47d82e71181)))) (q (q (ReplayFast.packedGroup 6 0x20ec41b8c99055a038c5e54abd90a2209a505c9c50a82282c55e89d8993b229464dc1f103be1f2208dc4270906046a5e5c9e505be09dc0fd821b155e07045e54c9995862ae434c89ef105e20dc23f883b071a325e5d58ae6955f166c5574b7f89060e345738b7f0b053256617888490db21b417f884694ab078c52a4b3396661c4a62ec2eb1081246e1808c5c8e1f246c43140c3806e1c3a022c0c30089324e21c80ff08ed324617e88a4991f043c4354b2783da261a055c0ab164e2a72646c04304890116022811e99131ce438b473b8e760a1263bc54d0ae531466288c771912260436a88f6991719f41604c8998ee30ca640c2b301920b02339c5410ce531de64086db18ed321e54688f4990b2294641c30d10c5320636d8b2c95e310e407a869b15e211e2203c5a506da101c1ce4c7f8ef210fa590c1150b21284e1008b208767284c01883b298e3074c6384c7d84021d9a63dc02b070d31e60f8889c98ef1b4c48045918b5e164263ac88518e723fc17288c4905b073c2b146018c02004400487728b23152c2c68591000e07044164c7186e6158a637c89f06da224a621cc4312c931b60fb81e30f911bbe07186ee98d7307c018845c95231a1c5484c69819203cc09a4a398b9628e2633c5cb0812091a632c03b026931862e68c6081af035c3e44c63855a279416d80e303f62f1e3b38487071a2f1a630c41b0769317e36b88a2839b092c0e64c5d85fa229a1d7c37b0b820eba62dc0fb026704d4099809907dd285e33f8a1715312ad62a08986954f1b8c55a40a5885e029423441d983b20904143829101191876213836d154e187262cc61d0ce71ce43394c578dae258a62ac1db03d61f3a629c1db03d61f025fdc0d50581066e02b819b026106460c88bfa98a3260c4818c4f93b61b844cf4c4d93de23e25d5c6871755312e36d8c490daa2602624c6db1865311e2a0836d0f52158a622c30f1135310e343898697570db45d54c4192e612c44ad4c3f90be0e344294b1780762c5a61ec03108bd30ee2838bc4807300dc01c8ae7100930e606480d50f9130de18688a4986b1b644be4c33861e2272618c1291861034606380d10f8130c60cd83ee985f076c0f587c89287003c4a14c2d819e037c5aa4c2b91ea0bac43d4c298d561ab40094c2785ae1b32612c0f7146d13a610884e883eb07d42bb4197834a065c0464c1b93321a2c4b84c1993061a2c4b54c15933e1a2c4ba4c13914a18342fe889098231ab428d86c6980f05ec19e401f803e058a5ffc6110bfe22425fdc19b0119125e00484968d8721ac349887a87b31a9c36442518cf219dc16e86c308ed09361ec801f0ee21ba4126825113e929361d48291149a1f225fac4ed11212f6e356838097af02341fe8b0e979330741fe83f896eb0c5430c85030d992dce41b868f10792cbe5978481091a24aa597c95b090e24a210bcc1d07fa0b6c16e821701ee0232333c0590ccd2c5e02c808c8ccf066c09c46598cce19641b6848d087d2b4e569868d0d1622ea589c05317ca04d41ff802d04812bc62dd85cf071d22c645886890d1625ba572c69516261f224eec49b13b9299e5f4889094c326ac1fe4a538d4e1b1a0dac595036a163a527c6df1329291e3028890948325cc347898e945f19f410885911822285a3fac6ab0fe9286e19982b505c5286635683810ae9285e15c8bc89423126c29d49dd872223324d4c0110012004c3e7438187060e041e889598022004c1af49558a9e1a024a8c3810c2215e24a6c62711bd252615a8a46928f0ebc32b864d008226ea4a1c215047524fe31385b50c9924ee35782b50d011a5615b8694924f10cc448451d87fa1b2c364851d11e318a4046440388060232469c735043522de49b85cf111120ce26b88329163264c3478976912f1b7c4be487792f6215634888bc906717ac51a47fd84fa0d323dec6270b1d178e4c88691118d140628085e28f7723d434788fa8e572164347885e8e1b263434789708d6f2204347887a8ca31a3c4b545018d2214022f1c8c10d2625ba2dec8c30d2625c2288c89b0d1e2282280c68f117513e621889dd08f10d4621883508103020450b44f781021ef203cc08100f113a60408b2e892f02045ba445b8102234a207c08114cd102604085e280130204004401181020042009c08100250cae040832a87ff020450d43fd81022bc21fdc08114a50fe60408a408513020414443ef81022862046c08101190f2e04089a887930ea452787c8835308442de849b145e0e4428885910aa2154c44881a90f910f0622c802f08b50de627484f911210d6e247849112590d4624b89a083ab16fc5c641a986f2103c1d740f18e1a03c2045c98f0b962632040c95106b6022c04086d911e1020604083c1127d02061ad808b010206a44a6408186a225540408ad112920d6c04583f907fa20cc0ea89470d2e173c49386d7128613dc42a81ad150e24ea1e0c08b06b62ae44a6435b86a225544ac86a717ad0d461a88b7311e1075657a80808003000439581d48103020443b43518dbe022a08dc38d08c90226252847a810325441a8808b023623c4044808107f20ff41e081ab06b6250c54385390a021adc36c8bd68783022c54286e312850d6e045811b0ca10d46186889682370f241e583c102360c14458411b8f7620cc1ff8ab9127e298449d848506a2) (q (ReplayFast.packedGroup 6 0x26e456186270c52189443588b31182023459b804f0b460e3408d808f07a61e2c20686d98e4e0e8217bc8c512fe26541568a5117d228f436586c9084e121428c86290c4a224416e82ed902e023408580e317d62cf45708863079613d4035815e84eb0ab416d89e50d961b2434b86990e6a05e42c584bd0a3e17241e7862e84b307ac5bd414793ca1b2c2398698827708d410d4113855a205c37e8bd703d6044a02fc685064a0d0437086df00be1abc4d68983159226745618937092204ea02fc6e10d0a0c941a0805f13062b244ce8ac3126e26e4248888902770bfc43380c109c22e0438989b3064611044bb836d10d9017e1a383430dbe1b841578685062a0c9421e82ff05fa096436586c9028e003c13a82f7027602bc4f2805f018213840a787210e2a1df419182ed12fa25ac4dc891510fa2a2449642ed94a225c438c8ac3151224aa02fc6c902160bb442d8861043e294402f86270ac31b644294147855e051c17b827503961a04267843b08c615820a3c4d3028d0966431897f132a28b451e813b084e121417b8ae101c603b44628a1b0d620962516c68510c625fc06084e1147a053c516832294bf242c40289f485cf0b9c60088c494b31b2c2818a5e947b29444b94a3b94a222ea436c1d513150bb6176886d05fe21844dc8862935b1abc54f471992e626e443d45739152229401388688ac322a444e889b0d5e29422a1c9ad0a86158c5ef85608ae31c642b885728d531aa42728b628c17173430549ad89b22dba4d0c00b00061f2a305c05d147516c616482cb040e081455f449b8c1622921d7c47f09361574076897286a316c425384170b820ebc52c83510bf2035a2d8c4a70cf6153406b89a086a30d444d08395086a31b42d846db8dc225fa055c00f01551b561568b3f010e09dc59e89e48d77105c4d68a3c864b327c35d89f70daa2ad436d895d064a1a24483897a956b305436acab90d771b546248a870d751b6642c884b14fa217a35dc6bb0db21b6c60c832512b91b6635d86d9156a2e5c192830f11312ad655a832512c5305636d8c3493c711f44f184d497eb037c06787c895cb06841f746d58daa2b92206c6ff0eee103236ac6d517ea1b5460a8a8712cd305635d83251572305260dc0df019e1f3a497c92d12d622f453e897a8b57306c44085ab125d306e2cf85a110e52f8607689bf0f0a2f82600c34105ce2c825fac6db13012f865f08ab097a71b8443e44f9893213e25d1c6e111792e5e4838ab911612ad635d86d9183527ae2a68ba281af138c5fa40cb8196035a383c03106bd179e2a0870714d9058606f80cf0f95030e2cb85c1156a15f2053c161014e030a2d3c5e70396155a2aec2e7172e1af22a2c49b071d074e06085a709220db45c089eb0e2607440e989b30f4a11142a284290ab92d56004801316a92f1e37b8b8084570ba4115461d8d0e1872553c59b178d284e36d8aa6938f1a3c4e3468b8d22284a240c4810d1508ae2d4822a95d71a4c57544078d0e101a30ec4830c392f1e3438c4696ff1a3c5bf454386ba150a5d0c68f178d2c4e0018b12938f166c4e34b9d8d0e31c2509c59d14251a2e3458c3a96971a4c63e41d9801a07624a1c2b712852abe3478aae82870ae40a14af1894a2bc2590cb77191d046e347811a935b016c63047678d1e1d9a0d2c1a5135907862a781e08c07180c5ce432997a60ca2548c3e718f51f1e15687c6938719b422346ef807a040404646bd830a030408c460196960472192c60115ea0c946568ca8864b180419289b90d791afe248818501822e8454846bd8c022b4436c898c864b32a43008b211372312c55c860118960c9460289c28bbf177c2ab43258d7a1bbc62286bf01da0c7c3c7874706020c9404d46bf89221a1c4618c010182187235ecc4b0c0230144e1869908fe1a5c2cb8541188a0e3441686bf0d7a308408d482d884e0db42a0868715ba282c05b87a3105a2dea56ec4270d0e2a443bc8a0b871a1e1456e8a0a9933120c54846018c0232a418788688c03312c5668ca90c0227bc18786d9114518065908ca91386312c6548cad06220c3c424849101822e0438989b315222ae444d44f7912613dc3004b2199322c82657c30f114132b6187889e964332a4187882493f32c8424e89f8995729f44c84ca98daa32641988842994f0bfc04d4af7878e2bda02fc4b30652017a54ac42710be214c42e8c3f152a013c1b6839f01c6282c3b14a95884e217c4298c3f175611a24f5c5a709220db44f58a950e5d2d0e38a873116853296027822c9857211c186886896a703ec4f246ef8dde2d345a94bed827e26ba5a9c6ef15cb1b544cd414381fa050c05a4abd8b9a10245f6808c8dfb2a045724449821625cc59f81fb08911bbe1a08abd05d60b9c6478c4b0d321a5c55c847f0966165c37789b915a22bd436c82ad021626344988971130a0e34343836d0a8211240fd82df167e038c5bd8ae7039e1bf2377cc4b06822af417582e7191e329434c84b308fe2ae41568b53185621cc37786d911051bbe213890713de220443f838d08922a440fd87790dde0b7a652cabd194a26e436a86d9132d329617586d5110d328e2fd8891194313cc35c4abd957a327e36a8bcb969a266a55ec6d918962f2c55e8c99950a312a55ecabd137220fa5e5ca85107e2b0c4dc890713de2ae44178823107a) (ReplayFast.packedGroup 6 0x592250c6df1105100e18686e116d2100c44d443b93721c6421d887c88072ae464243358d5e29445c6849d0a2a058c19b83350d8e01042c4840288770ca40b143d98bf2153434085e90876003c12b431d87b2139c4e441bf855a30720b2c4c302ca176c0df850d0f260c743ae446d87aa104c1ff865288cf0fa429c440b891e25fa1ecc6c70c4a0bdc1eac4f516c10e6e4b98a51006f1b6c4cd401f864a00dc00f8a8e829f0614060814e8123030437b8091023d029e55c899c812303040c286f70e4a1af40a781510122029a1bbcaaf126100de192810b003e00dc175835986620d0e187857282270d6408943319336009c443414791b60c5c45e406b8aae1a0201bc06b006e051a18ccbad0d2d00de01b8319021610f418a863508c60c94554811316990c6618088dd062e2ce217bc3d1068509d65c088b2806f0c945548463062a10f4085803713ca038c13a8113132909d61928aa9090a109c231843d021628cc1ac83110d962904431850305ed059e10d800f03921a04267843a806f00dc18a846304ea0c945548485084e1b2c188850302ce0bde0c280c108cd09d62808a330b79059e42583170602237201bc3251552118c18a803702ce03b445a88c500a2230c1ec8a330d96189446085010a0609d445e8c030622212c17b868713de22fa17bc0c1031e12142138b2b17521e0c3be838d0dee1c943ce8acb02a214ac1ea840b06021ddc46e83190dfd09d62428ac317d222cc59b804f045e046a0a3c01f1336007c198406b85ee0c5c18a8325087a042c0358aa9028e22ec1bb897302270ab44f282750d321a5c36582db02f22cf4082852d0e6a2dec002800f0d72044c187856c86ef0c94554843d021625cc1acc6c90d9609d434c86970a5a190435c414780d60bdc18a8317028d0d0e0088b54828f0c945548b39028e2d32035c2f7062e007c4ba88c70686266c35586ad003e0c5421e810b157226045c982ad05b626e40354343803e0bdc18b88c712ea0c540a3899a85ef23741a1830105ee18d400f83459726260217bc01f05ee0c044ba42f7803e0bdc18a8a5086870d0c1a2434789be053a1a1c01f05ee0c541a188dd028e0d621a2c01f068a265c18088e0868b0c5400f834505ee0d0c1cd809b06ee0d1c060830105fe21921a3c6c90c4e186436582af068e26e40c78301122a1a6449a85e31322221c2368b830402168c34087110a7e1eba1cdc35911b90dde18088c686b3007c180899a868f0c044c0434585ee29441a1c9750602236217bc6a70d5e239216cc1fb155d055e2d98ada827716142bf839b06b103f649e8a5e80bf246440a894f11220f4c4fa401f864a017c09d869f003e239c18b88c9133a0c9407e86e1130503f619283411592021e5618b97120e27bc49b89930d2e2ae44c584910b2e0bda00fc13b0d561ab433c805f062a10f408588dd062e1b8436f8343068e0d1400f8087117a25f434b8699137217240ab82da810f1aac356869f0cf21a1408580fd043e0bb416c89e50d2e1a6455c80e305b6165c23f84b303f60ddc0438931009e1bd408e437781822b8454d89cc85db087c342810b166e1fac4618ac3065222cc3f68491009e23040b188bb0a0208bc08d850305da212c06084e117021dec19142ed882613d437e422f871a1e2c5d587270e7222fc30281838b7e2e420b1c49d119903f602889e50d322ae416d847f09661adc4dc8c170225014646189b910d5007e1a2834706861b7c370805f11ba0c5c18c813b0d561ab43428315102a253c44888c512fe26541e98051110a007c4b98485186e218c06084e106461e0c37b8725008a060c0b1401f92fe1ab4355889108260f4c18b88c5102e253c40a891906360c6434f86750d0a0c5419284630a2a1b3431486270342038c377808f05da1c14431879501821384287801f08fe124429d85351266027c56c83770b2e261c07e86b50bde27d42148141098a1c740a740fd8fba1c9439b822f02c5007e27080c10d7a1c4c38f89b302a2007c2204051902e1aac35686790d660d0410f8a8100a2305c16e897301c6109c2428ae101f9055e25e806b93ca03fc34b8699094211cc36682790b16086c377862f000e070400984150c8e01845bd80e102ae01aa043c699096611fc34b85970cf20b6c4f286ab0d5a042c48389ef11e226b461480110436021c08249ad882613d437e8519167a04141608005001e0c340fc48f18d3e21643958a948d6f1a5c2cb888310f621cc48389ef0d6e2204416887e8e1f09f4329860d11491bf636685390c520f2a176c3cb09ea27220d0c5150cee292c5dc41138d2e2bcc11a8519167a2dea07ec89112e61c3c21382c105da03f464a40698cf20b6455c8051932a1ab43558891150219e460b825b05ba2a9410f8515161e1bbc07f80510dfa1b342048c95029a01a408983130c82099a028c67905ba305c54086ab0d5a145455c8b0f0dde2244028899510c6102420e81a100d701ac051486d8d961b2428c88f08277017c192834111ba1a8c18b813b133a23243708ac90d2e1a644f7898315862e5c483859708fe12744c5893713260bde41689768277017c46e831706360c6418a810b0dc21b7c1a182f70d961b2443682ad13ca1a5c0a3817905b6162c59e81050e6a2dec007813a90db1b2c28186c9116a22f43f587e91476230c5f48519090a))) (q (ReplayFast.packedGroup 6 0x6141e982cb0ce20aa422187830dee1c9408f815100321baa165c3d3133600e4528833311ba1a8c40b851d083a023c19c894d0a2a2dc4231804509c21a1448c894f102a0b0c0608185029a007c1a082cb07d20fac05d834d04fa195c1898337084a10e41798442866f0ab434080f101fe326c13381cb04b503c623e8393071d02ee35184e10d0a030400f87550eae1d643a4871f0e2a0bbc0bf86bd1366110c05d842901e21dc2165c99b14a20ccc46e86a3102e147420e894d131e145427080c1029a007c1a08b11139224cc1c783ff012e206416583ed06ce0c4c22082f399361de45828266859717ac302898706da166c3854039807208b65a686df133504ee528851514a609ec5b8894d01d204ec18e833d059605dc1c7847d0cfe10dc17b413b81d214545b88a5108c60cdc24b84e5086e0bcc26a40e98c123282058c54508ed00e6022801f064a042c462899500722aa4058897306021214076869311ba0a8c2ae40b18a2a25345b88ca309ca2c441c7834a80732314022899b007225cc2138485027500e601c8885133626544628045030a007c0858c9111ba0a8c058847f09222334499838b0722105c4c78a6d0a9a22944df89870eaa181c2e089d3069902c646288dd0546265428a8b7108c613843428185003e042c07486ad1122104c058862713ba1c3c499816d869a29cc5c040b18182007c4c783d714da2e9422140399336265440b88c50a4a011400f83250682042c05888dd007225cc28a816d08fe124446689330722105c1658b110b9a297418e839b17d206843668ad902d626ea0b6c973132a14545b888c511ba0a8c40b801f01d219dc35688910206263c1eb869115c2038c23e8477075e0e3a081c4130c4e16dc5df86cd0c9a0ffc23340e992e6231446e82a309c21a144ca8919129e03040c2801f068228f446f894d0c52263c1eb833d0d22110c0b687790f060b2c4df86f7126608b408f40b1932a205c4628045087a042c35780e908fe1244242893312e628f420b82cb13ba2c442e68515066e0fec1ff809915b2195c1db84c908ee111408180b10ee911162b48bf9000e177a074c0e912e6100e213813b81da2b82074c6af043e138434289951232253c40b88150182061400f846314a2237c4a683fb0c32263c047869107ae2b8422180e90ef21e0c4df89c50eb61bdc392834d023e054439d8019040e16c4337813b172a1d7a1ebc98f0d22145400f84250ce20f542ae838f01c60ebc23b43d5803e1094338847d0797038c2ae4045808a0bac08583cb004e30aa1e5c04505d60c940858863061a15ca1a5c4370a36278a197c69317c10c760b6833c85db1b8c00a404596ae0112165c4170a2a2842153c81711220ff4355886c854b20042d986270b26163c2388910841f0ca43f685cb0c4e055c30a8a63179a26ac33a820f07f608be0de833c845b012c02385b08093172434b401b8506007c19282010b4229b416388d104320a9c15280e90c36187c024801a808b01141974219936e0d320c5c88713722e4a0b2c887118e18f41948ac30fda32ac49a4045990a059402282190316086455c86990966131442986970b2e216424284270d0a241c4f7885f0e5630fc42e8a95175611a435180e31292026a10cc2190dc22da210ccab905fe237410c86df16d5086628686a30d2e165c34c84b308fe241c4f7830d0805039636a821a808b0594642804508c60394370885b098a087c1948ac30fda1582072c045190a03945d18325003e1b8410c40e5808a059464280e5045a1b7c461422d864a007c2928219994e00e63498685007103962428463043e10f41a0863506522b0c3f6850104321fac45988c1009e0e342d1818301ca08b435686ab166e0bb4360846d0c1a222a116c8b30fd61b1c36586190c4a18a44d883cb011a0f540b98b3709ce135429c867b080219143248643074215c43b18bbb117d039635782af01c9060e10f83290fda23041c684630a02140c2898bc50f1608bc5d587270e722cdc45f85f9030508662928685003e0c9417f82ca81cb1b1c365862907f60f2c18e4045990a042c022885901ca062e370885a81cb058c19484c4808b0594642850f01ca0114086c6e1112d0396370896a808b087c00f8341122a0d6c17f88dd0d461b8445e890f1282202449682a3009e043443b897b04020394536828104fe0d2c3a087430e8a2de43a586f314ee0bbc535804503762afa086c8010b66189c10c856d182211c433a86ab0d9a163c4d489b104ee2efc186829e81cb168c100804f0d0a007c11681750e5a1cbc39880e5137e27144d9875914da23441a68671054a062c0868443088a0f5c26c836f157e18844d7456d900216cc3138c230431143e642850f0dbe2db22a6ca6d17362c6a296ca0913f20e3a287c10b0652058c286c30d113505966428165108e26e4262c6df10c1130e19982da8597237401cc6a30071059664281650dc22da416584850d3212cc61586970b2e0bfc46e86a3061a118c5688af508072284449889f0a2220b21aec463130a24c44c6870d10590b2e3708b6915721c6436f897082cb1a14642801f064a100c23182ff061a237435186e102ca21ac361803882cb007c35186e108c61a141928ad10a02222c01cc485084e118c07682a305961c2457587410e8a0fd41ae874b13661dac17782f10072) (q (ReplayFast.packedGroup 6 0x61400f801d011e024c05881b9132e2b04141816d126902c600f80450182006400e808f012610f408584e10dbe230c201897102c602c4296898d130a2b8c4988b8106da2cca058c8c302c60cd41c5852d11ba261404fc2a30a99024e44186df110d023e34b81b90b8e173c55c86df11862614498897101da1afa00ec52501820d04085820f06522b0c4dc816302ca1a14270801d011e109c1918ae10f0603b437b8274811f030400f88bb12de24ac5c087110e2626fc4d98abb14d901a600f88bb12de24ac1518b810e7e29b200ec63502160144201843a80330c94085801905d60b9c4428817055a305c00e847f09221214205893312e614545eb81a9192601f420c805b192a14ec55e809f012e2bcc12082d704a21b1c31785e51682099c2b9401d80320bac192810b06860072032c41b1505007600c801d12fe0bac08580398dc20cc200ec01902160bac00e8a4f06620c941a1401d80320b9c156881705d6221400e8627154a16dc530401d8032205c175888505ce0c944c7801d155200e4032841d053a17ec5d98ca2803b18d400c8919129e205c40a82eb110a0b9c02280c1030a007c1a0810b06621a14270801d0bd601a419983fd11ba023c35186b514b61f543ee87db0ce210a421587490e4a1df4177815102fe093422040698d0a0ab416e80e300d2109c347832314b61de434f878514b101a60348972803b0114085801905d60cc427086851232253c40b8815110a0b9c0608185029a007c1a0834901260cec19983fd08122374047841d0ea61a8c32985970b9a170c30c8933130e15041b684410e161e0c3bf87810bea17bc39289b5029e05440bf8563027e05044fa801d03ae06ec101826a8127205c049829d052600e43578312812718d41568c17102e2fa416d82dd08b607ec07186190c4a224420986570b2e17342e182351266261c1608b7f089201a651e86af00d100de3bd86bc803300645a6803681231b8c4ca4019845a006202fc08d07fa18b4364403987fa21b200cc99500320194022814d00720c94554805f12e603a405d88170182061400f843d0bf6328c15386b90c4a01fc03e841d09ae194c13e8289069a1d5c15689b307b2310c191406589ca126c51a405f81d202ec28a8a5116e20cec65184e505e500664ca8919129e205402280c1030a007c4cd868509c2017c4b98427090a0c8c57087790f0603ac3a4875b0dee1c941a6811f02a2024c00c80910d3e1abc52d88dd07b61bac03282a90df20bbc13486fe8123007c0228185133613840608685132a017c4b983230f061d6c1a6827d090a109c40b80390122189c364833307fa237420e86a30ca617ac52d4091808a06144cd84e101821a144ca805f12e60c8c3c1872502a2121437b811f0032007c3ad834d0126053c2138ae101ce1de448c894f102a00e4520898f012202ec46e86a30282296c1ed80b081771ac41998a668123263c4ca805f148201140c2899b09c20304342897306461e0c3928151090a1bdc08f8019003e1d6c1a68093029e109c57080e70ef224644a7881507a6024446e86a3028202c62a389d905521baa048c99500be01144cd8973084e121457080e3129200e202fc039008a05341a0810b0a2a2dc405886690cc6199404886770d5e1ab402f889108fe1244209853b0a6a11dc49983eb020206ac047807f013e02ea048c03901620ab433286630cd214545b88817008a053421e834114a2237c4a6851d01220ce4199808f083a11fc248853b0a6a24cc1ff8099012e02ec44884370eea03c432b8337062502ee64983c507a60fa456c85970b9a1704442898711ba266c2708919102a03040c2814d003e0d041898c9b04ce092c12d82ef036e1d343a787a70e462e7437540b1807214545b8899b008a05341a0810b018619dc35786ad11ba2244209805f08fe124429d853508ee11d449983e907c604041c889470356263c1d5808f013e2c2430c80b080bf00e428a8b710d5a224420986af11ba118c022899b09c21a1448c894f102e205416180c1030a007c02f86270d9a0ff4387808f0175017e01c851516e21ab444886af008a266c40b814d0682017c1fe86c1052e0c4a05dc34d0eae02ec4d98aba80bf1abc46e86ad0d3e14545b8846309c21a1448c894f102e205416180c1030a007c0d086cd01c604043148ae10d7a023433884290e221c4c04780bb0e921c7c3eb834d05de05fc35a82690bae017a061c0390a2a2dc44cd8817008a10f452888df129a14741998619131e023c20e88dd012211fc248853b0a6a24cc1ff8099012e02c4448843708ee0b543ba80c301e319042228b9e8187195c2e085570c66072c13388a481631a8c27086850182061400f83c507c62b641d885cd0b820e2c442898701861edc3d8875b0e4a1f5c1a6817f029e1ad413f81410bde017a048c8170072147420e8a5106660ce44a6851516e2266c02282cb112210dc048867115c2038c058847c8123266c46e86a3011e118c27086851232253c40a82c3030a007c05d834d01e217ac35a87d50fba1d24048826905dd03c613e814d087a0d040858657062603c4156833701fe09840338b5081771a8c2708685018206143ab80bb0e3e1f5c0a883db0d690bce21b894d0a2a2c4426a838f10320512165c03914a20ccc46e88170a3a023c022899b09c21a1448c88150182) (ReplayFast.packedGroup 6 0x2d143d282210ecd006e19280190036313c4c1401b864a0064464843d15862e5c49b89b91112006c4bb80ed14fa264c4fc898b0d7e007e433830d1151006e1928ac3126e013c24883291242207c4ab881d003e12745c681d51002165c4c5899306da08ac100876d0f5a1edc45483a314061a2c20085eb0c32194c13e828902ea145c5e04019864a042c00d82eb06b20064085801b004e0bac022814d01820b9c01b887b090a128443d843d0c6a27bc02486b7120e21fc4398663110201441c68c9901c62e9c57340378032006c08582eb064a009c55c887d0ae60c3c01c401b8036018c00c843d021621340618019006e0ab4074806300360c94022814d087a042c5c98aa902260c6434c8697015a0cec02884bd0b8a147c08283cf099e003c2ab8b988187006401b82ad008a0614060801b00c62fbc074810d064a10f408589811552044c18c86970672030c49185b914ea059c05640e98036018c00c80bb887a042c049c0930d31018e022801b0032018c4838ad1122e02ec061406381d2006c00c891506b600dc4dc8341008a053408581af064a03040c2801f087a1a6434b82ad00a216fc60e80e308e611bc35e8b710e261c5438f89b30eb20d3413e80f109be1b840a881b900c62aa45cc851d0d8e155c322800700c2028a078c35b018224b44bc836d113a1104270808f861e260201bc01b01e200dc00c8045020204340478ad1017616e434b4101803603c45f78037064a00640228185003e10f41a0810b100226e425e87ed07160e94580827d069a1d5408086e102762aa451981bd04da0c0419e413b918e0cbc4ba4101917a0cbc4b540f1806e006c00c804501e2040409d8917017702ec0a786e31261053e37188830a1626142a585af0c1e228a09dc03715a20062080c0f1006e006402283410b6620041528627122a26e4608856d0fda1a9c35786ab08e21b8449a810116ca1b340cf8bbf04ee26c414f40f1806e006c00c804501e2245c56880c281e3118c01b801b003201140c2801f021616cc3138915137210ec608892d0ada2e04355871513521d643fe8bbe811f2fbc45e896b011e260201bc03701d3006c05d8c330dc60c3c45140c3925a21f4058897c817704341a24093809212f201bc01b006e006402289b901260064187801b17de0114445830f011e226a049c0c3012602ec45e40938182007c04986e112ea221c076865f0e7e0b1a049cbef1302100c4b540378126006448a801b008a00dc4f7830f1126227444f850b10d100de049801b003224541ad8045018603a401b80f10dc204063d0888681e3030448789411012260445e897910fa13841b6822b0f061102074c92d0dc224d2061c97b01671b844c84037803216fc0498915071e006c1ad8045016600dc05dc6e1118d00de00c85bf003624541ad80450182061400f86910dc200dc44386030e36013c2d182010e2208644df89c504fa2c0c46840b38182260443e84e117021c4c44e89b315162e22049c9b9003100de00f851b086e00dc23e8661079500de28d843707aa11f459580e3006d006e00c8871003501a638989b3003b03043428be28037006c00c8325008a03040c286990d2e0ab455c84b3003a2b4448385af017601a45548093016621cc1418a750b16294c1678513146a224c30984f68167011400c801b0d3212cc00e8ad1120e1a5c2d78ab90176024c19282ad183a10f40348aa90216044c1fe80c1030a007c058887f0d7e3264071878305be1d6c37b858b069a047c52982cf04fa010c2988a3504ca21a2058c185003e030a049c0c1126226144418b810ef63262034c0c10372024c34284e10dbe0c8c4988bc70f05007600d832500320ab434b869909662ae4022814d087a042c00e8069016206e45548113067603a42e98051167a04145bd80b30ace2e62074c2ad15ea0c3c07488930182227c31c88a081d30304498898d130a1afc5af8aae8163109c00c86970b2e01140a6843d02161b7c57080e31292014446e8af50d460d72034c01d00322ae434b804512e21b7c62281b8803b006400d869909662ae434b8325008a053421e810b137216fc00e842700a2038c57081b91552044c19d830f167a04144de8b7a80a30ab44f282df0672086c0078007038203845bd401d803216fc02280c10e3224ac4b68b8106da1c4c44d89b30882138418781b8803701a400e8019008a10f4085801b15a22b8c4fc80510176023c45787e9116a22cc43588c3016222fa047c693011d02ee402893d121625c4495887b12da02c634381d280a314540b18b8d0b12294a00dc069064a00745548019008a06141a0810b0162140402884b3140a006c0478b388037007c45d8805121625c44b7887b05060d343aa8759137e2714398801a80a3042c1a08019064a00745548069016214040228185003e014405d808f116621ac46180c3850605b205dc8bb12e224ac4b7887b0b560804141804f04310146085834100320c9400e8aa90162140402280c1043e2bd4622808f118201444598639117d023e0478301013502c628a849d02c62e345288a53071e09ec1d3853b06020c72034c01d003201141a0820f064a2aa409d850101d22b0c31a852501820c0446e8069011e01444598b81009e1c4c0c189b316e2326459b86a9117d023e00f82a301da1572034c10b00d210ea00ec019008a))))) (q (q (q (ReplayFast.packedGroup 6 0x1d443a382c905de07ec0e640e5855a039459f40bd93de23f2054c86f11fa101447d859f0a06149434c84a511ea1eec180842702360e3456288dd0f1e1e1c3c5878506de0da43a387370e4e1ce43cc8b23009a14ac05e8227044a02a205ec8f50a061a9c3f888ef11d2160c2c086190c3619742a486c9175205ec28f84c1135e0c4405e884e815326cc1c684270fe223bc47480ef115a0c444278181029608a40fd81fd03fe29c438080e30dce02f409f82ab0151052e0e7822316f6160405b865d088503be1c682a314da080419082cd01de08a209dc0c10cbd04d6192896900322112084c5b70f79040e10481d881ff0a3439a82408163042409a4031807a3192014c3170bed008e06e82ad01620b04186803108be118421884350046070411d84b11149008e06e80b100621184186815b01ba0ab405882ff0062118422f84330582307421a810315aa0c340fc8023005203fc2188115029604ea07fcc3101fe04c209dc435086212fc0a7813b020a2b940af414f832a28dc5f5815e8297037415682c1183a02c4018845f086a040c56a830d03f200a4219843108c20bfc54384b102ae057c5f58a370295040e0fb815480630ab460e80dd058202c401881e30ad61c1c21a81668063037415682c100620c3417f8c1d016230dc455816515220e1c1e283dd029e040c0a981f902c6003c080816b020a0ce40c84165986e037415682c100620c3450381f906ea0ab460e80dd0582003c08081c102ca0cec1fe82df08621134333810482cf117c3fa8bdb0d0105560f1836281ff29e40af40b18162112c34c8c3681771a6445240b182aa0c3427d84eb09e20ab406e81750176003c0a1801113fe1aac0b380ff05821a0403585e10d9e02c4229816c81770ab448286ab02ce1a042aa817f114a09640018b7b0062117424c84b1017505fe1568c1d06c905d618684fb09d60ab43fa890482db037422e815509f613ac27882ad02ca00c460e816d06be00444ff86ab01fe1a0403585e10d8d059661481c481630ab406e843508be02c407f815513fd02c627d84eb002210d415686ab0d021784278833b0161056e25688a482b305ac082415782ca10cc21a86770cf6040c06e8305055a0bfc5bd8c1d04760c44186815b02b20d8c0188157036605ac1f7415780fe028410d825702ae17b41f6862b05ed059608182ad02c905b6041814306bd059e3558bbc82cb0374160830d02b630f40fc4103860a0ab460b81bf061a0644081406b8a3e13441e7806a8207087c44781031049058e60e89ff05be07041e1414f855a057c53c830d05ba0b7c60e83fd038207e41188233014504ee21a8433029504060e081c305b5030e021830f0205010e080888717a6010c54380c2821b17fc63b41018086030c08089b9150e0d12080c04301862a1c4dc810c81af07945bd40c38032259c43c8043003226e405fc6df12c5029e28d876e8087040c1878043110a040c4cd801912ca042c15681e50582037c06787c9014e268a021c103061e010c045ca4f1335010e4cd8103110a010c4c3814f0db6040c442801912ca0a4c641814d0682042c0458417094e2bfc58080d7072a1aea045c103110a0a4c641818503ca25cc4628817068224cc08a808b017e263c31389ab018502fe24580ed0d260e342cd81010fde1c440fd8c8d0239022e2458103110a320c0c2863501da1a4c48c88150b2e16dc04587ef071a081c10281010e22046408e80bf0172012c17e86e911ba1cf414289c0808700644b281e50276058c02181851905053e0a7888482c719d435686ab17fe05461c08576829f266c00c80a7949e029c36d413b852607940cf86070b8615e4327895114aa195c1bd8629043a1d842104113855a003c11d81c103922dec2278b9881770ab46168b7b03f20014469823a8163147c36340a788c6259405380b101760e3a081c08710d104060768785065e11ac2818b8681e3290c24c89f110020e3c27c4087914a03c4371808681e32ff445240e992ba12644b540c38c4e298c56d859307f619d439a822e8177189c40b851518222dc40818890816314545888b7101ad01e636480790d95029e4b28973143a12542d640638cea2862021c01912ca0d44031898f03da170c4f580a701760c54021406391c6253408a404392660064462806312ca15ec1c780b112e6122c1c6832f0e221d5408e834d008609f41228735043902ee1588a550a9e181449386808163125458540a7902e1b245f4886d0c4a0a745238752810f021c543889c810f006444c40798a061864586406392ca038c0768973143a12545074045841a0ce4171403980f215da01bc4f509ce0f4200fcb9b0d15006e37188a280330c9400c89db064a00644cf8019064a006c4ce82eb111226e401b401b864a006400f898300362a4a00fc019064a006c4cc899d003e222401c899f0622219c0588acd126d007e00c8325003e25dc00d8999133a00e44cf831115ea30145688867131624dc0d689928073006400d803786822b2200fc019064a029a00dc019064a267400f801b0175007e1928019133a00dc44483250032006c4c1891513de24dc4c5850b003d00de1928019133a006c50989828037006c00c8325120e1a5c0438ac313722ae434c89ef1326165c32d866b126e22244bb847f13160e34027836d073e1d8c3b68765138a) (q (ReplayFast.packedGroup 6 0x5d42e487fb02fa268453e8019100e03c4500417d82d2003400580030f8a0b941008817078a0214041807b007600f44e587d10d321294403851f155e2e1c05b80e102620a8c0d882ff11a905d634b8816828326e440b4119902e172c01f803b13f900de40b841302fe201c08c8801016605dc3fd81750fca00dc5ae8026806f00dc281814082ef205c020803b0b920ed20bac81702d229f454287e08283205c08c8801016627c4407816902fe201c349800d0006002c5438ac3159e1f443fd87e50236120c1c68baa823305fc403881702d200fc01d800d0006002c25484b709661f444d087fb00321fcc08c80b314fa1f9414d85cb048d046640b8169058601044dc87ec806f05fc4038413102e0f1c0b48041001a000c005814108fe12a425b84b30fa226843fd801901da1fcc01b853902fa068c3d980c102321c44389878513660c7c64c8174806f00340058003102e12a43e884b7134212cc3fd8169006e05dc3d9881b003a1de43c2831f0303241c408414182d205fc40386930826205c1e3803b001a000c00589f1100214d440780b309ae05dc27683e310361f445e88141084e1fec1c6848306da10fc3bc89c500d22d2c3f08b5d0fc905fe40b8041007a2f720bbc4e509e60f420bac80f11c620420b6c19d007600f4069813082d72b5c5748bc282d31fac00187c71839059e009825a82cb017407d80931442065a094c19702522882049c4a315dd019620d807f0b9a19545f98064804b12c406c809315aa00920b1c2b31419057e34c86970972174a09ec13d05e1056e0648af8807310cc2288038816702cc4c74157855a003c0798b28816702cc4bd8157150e25820abc699016625ec25b883d0032055a059ccaf0166055e47d83031141055607982b903362f220a9c027018500e633d843500720d8a0a7c6a30f4a26cc2ad855f0e06150a015c02b07ce0e220a5c5b7145e2a9207ac43901ea11e209dc32d13cd045e1c181f7191615da082c9cb02030c0c44c40e1871a1532012cc1f08ba0014012409389622812035c6ab181e1b22026c37d06ea2562017c019018625a44bb89f71339008647e89b9005e1a640ab88fb10de23f434b85bf11f202a4415806b13ee127447988f700422ddc026402180422dec0e780e080d723b4054882b11fa1a5c2df88f908fe055c47d886f004223d43dd838d14fa22b45bd80e701c601ac2548c9711e501ae0ab88ed0d2e21bc47d80a9105623d453e88ad00422dec07382ad0f7623f42df88f911ee024c035810118c60b6c10d85030a0e09e4366890280d723dc43788fb015220ac47688f514fa22b415685bf02ee0414002800f137a10d4030830d061e097413082fd00d606bc480811706721b4c48141178fe6023419f80a3082a2dc4322891f0d5a1b1a073c2ad16610396284813d08d61e240b440e191e602a441588ed0a820db434385a90ac61eac3c08a251811037647f8b7711fa172434e84ad11e612cc47b804d911e1a5c02688fd0b7e23e4285830d109d02f6208826e8157168c652402180420136476802f809223f2010c02111fa0e6401780bd0d32013434b89b90b6602a441584bd0156043a026c8fd017a27bc47c802f11ee27dc47a8487004202dc3f888ef11d2113c258882b1372043c4378697055a037406785a9009e16cc59f884f0f8a23ec3dd81fb0392061c0db838d0ece1a043db87b50d3e1bdc3a887250ed21dac08b839f009a0e8421680e301ce0dc41b5835705ba2c6418a82f51196093c177867108ca149c37540bd91fa313401780e5017a024e47e80a9012502f607280bd004223f45468697137216cc055c0ab0f360382072c9f711ea02f447e89b910de272c415802f11ee02dc34b82ad01ba16cc59f884f11f607ec38d80db99121d9a05ec8fd017a23d406d89b910dd036e054882b115a23f453e890711f502f6054882b0ab200bc47b839911fa26e443780bd11e6142c60440bd89f21264400838e80d303b43c2832f13e62dd4235402f81522a1c47980bd11f202dc47e82bd157223d409d8907167e0b6447d402191fa00b4017802111f2036c447402191fa26e403488f71572037c47980a911fa0084017806911ee05044768007016e23d409d890701c9050625985c9173d04ee054882b021e22b4248836d0d0e109c0768c9917161de4027878510de0c7c56888fa80d3054c03480df11e501a6034888e81b716fc583406989ba10f4292802f002e02dc47e87f111de23a405480db1056213c2478187029623e403486990d2e26e404982ad0b2e16cc2e4886f05fa23ec47688cb169e15041b686a30e422d1c385834703a217d42f7814117d901a6054882b11fa22b408789b910de142c4768069122a23d2034c0690275052e2df8b88821f043c5bb886e815b153c40140a98152053a012c025016102a65428c5102aa052c05e863512022d6454288f709be10f434b869915ea27b405685c508fe02a44764155950a052c34b85bf09fa23f20a5c73311f22a1447688f7165a24040aa88fb029617c40abc90711f90556643859b09ba12341b68687084e0e3421f87790efe1e14393811b0a520e720a9cb2d1201052e0a98a850295054e342814f939623ca0a5c8f709fa1a5c34c89cb11fa172423f84a511e627bc2d988ed11ea137447c88fb14060db421387a8827f29f44ad40ef8546) (ReplayFast.packedGroup 6 0x30b2040c003010101ee001820a80f3000c1b2406980060f32020c00306c500fe001832a807b000c1fe403b80060fea01bc00307f100d600182888063000c046400d833a07342ba400b80161f34187878c80171f2400c87d10dc22a1c3e74003806e00340058003006a1f3c0a086d702ea205c006800b000600dc10f803f0f9603343e280350f9e173c3b984930282101401e85c70f3e15042cb81690d221e5c0138031008200ec3e080ed0fde0e3436e8079031a081c10280690f9a0c5419387110ec60c2c46e8b230f66011c0c3865f01ca02e41aa403180621aac35683d08083205c0ba800d0016000c01b821f007e1f2c06687c50b8e1e7c0a08041001a000c0058037102e05d42e78035007e01ec04280831402087c3e580cd0f8a1f3c3b981410b8e1e7c01e8a030dba1eac3e68781144a0c2c3d940418be21f34184878c807f0034001800b006a1f3c01b8141102e05d42e78773080a00f42e3879f0a82165c0b48691010a020c03d803f08fe129425887c114021b5c1c6836d01ba109c0b58796807b00dc40b81c502e900de01b8817001a000c005803d14621dca01ec00b001a000c01e8015006e00ec3e088170f2205a402087cb14fa086a020c14f102d00f6001800d001600d43e78119001a002c001803d060e1f1201ec00d0006002c0b6403b902e010401e849913d100de006800b000602243e5807b010a020c500881700761dcc05e8037151a1f0201bc817001a002c00180350f9e12343c8803702d21a4c2138257071a094400a89ef0f3e1a1c1b68b4b17561ec43da811b13661da44864257801a000c00587c5064a1e5c0b480350f9e0b0c40b804104220bb2128c00d0016000c3e2816d806a05b201dc8170062000c25c8a3f007617141c4408980060034005807b010a020c500801901121f1208cc6dd0f9900ee01a8817006201ec020803b0d3a0ec42e48422806b205c0b48085010601ec0068003001600fc23f849d095212cc25b87c114021dcc3e580ed0032109c3e2803502321e4201ac817001a002c001803f096e1f2c03d8085010612a401a8a008283050440940658af601920afc57b02bd055e2bd8156829715ec2d340e78af6039a059c14b0165042608480b2849f1ef405940518af6014202fc05f016509362bd892e848b15ec2ef4239954a02ca117cbe7016508b627480b28457250c0594217842e02ca114c57b1481089e2bd8b72844b15ec28842218af622c210ec93f0165086e48380b2836b06d4059419f833e02ca10ccaab0165085656880b2837b06f405942118fda02ca107c58d0165082e20780b284072c9405941ff8f7202ca0fec20b016507de10a80b283af162c05941d58aa602ca0e9c211016507462bd85d2839b16bc05941cb8b6e02ca0e2c5bb0165070e2bd85d4837f16d405941bb8af6086a0dcc57b0c5d06ce2bd821c8363165405941ad8c4e02ca0d4c5870165068e2bd863283431544059419d8a9602ca0cac57b0729060e2bd85d0830315ec1c7417f934a02ca0bec5b3016505de4f680b2806305dc40b800d0006002c01f84b7095226843e88031006a1f92018c00d02ee205c25b89a10016000c25487d100321fcc24e8807084e05a4076847f00621fec08cc2e9009e05f4407836d0d0e0462018c17700620f841f28817008200ec25983b082fb0e6440b81690586010410f8a7d0b2220420bbc00d0006002c3e78177102600c436e881b0c261f9a0bbc0310c1a1f9a0a7c4b1007d0336006800300160c943cb881702d20b0c60080c2806b006411c87f2806301ec0428083001a002c00180bd0f8a00c400c8a01006a204c19287970dc6202c2768a350dbe206a018c00d017a00d440b808300f600ec01e87e1029e2a1409b8031019a06c20a7c14f102505b637187ce829f00340058003102e12dc3e7800d0016000c37187c481bb2aa406e4119829e2e2a06ec6dd103502f6006800300160226181878c807f1a6440b4035902e05a4161800d0006002c31a803502821f9401b87fb082205dc25c84ad13421f4400c818301b900de2cb8041007e168c2d488110fa6203a01ac81702d20b0c042808300f600ec0058035103e0c943f981190fca00dc5008089016602f43fd89f7100e29f43f084b101b202c2044c907102d00de40b8181102e00d4005800d0006207c192857b017a1fec3f983c5010600dc0b684130f9e14840d081190fca05a41008817008200f4557819d100e02243f0416d806a207c192857b0fe602141e3850502fe194a05ec3c70b9202f201bc0b7103e0c943f9800b001a000c01b89a1029f03040ca4037903e0c943f981190fca05a4100857b0016205c00680030d1a00ec01e8a2700621f3c23f84a5100e0e34240878b17561ce440785810a7e2bda01ac3d3102e05a416180410fee1ffc01a800d0006002c01b87cf02821f943f680b30d2208040be81830ff6068c4e587d113de1234407868702da1a6418387b3094a206c27082f9100e233c2138aaf1696271c55380c5029e1ec20d1c00d0006002c01b87cf02fa060c3fd81410fca05a4020881705861fb405989a114fa201c07887d1033a06864f7880e833b05a4174800d0006002c2858195860a1eca0c1c8170b92104432b817f852a1f9a0bec00d0016000c3e28041102e05a416181410fda02cc3f28037010a020c03d89ef101e))) (q (ReplayFast.packedGroup 6 0x18644f940bf817e0c3c4b340bf817e181c4b186df020102fe05f8101860623ca05fc0bf05e20bcc45c896502021a5c4798641064a25a417686e104150bce17882fd11ae0bfc43c82a312be04044798325062e0b944b486ad05e6082c0a086c714da007e30c801e85e7040417942ff9372259217ac0350ca50bce37088f2827f05d40cb813e84af094412b8128827f04fc49442f18c1a17f437242ed8d9a00f43638b71052e1ab437242c98b9a0b2216fc2010d950a56269829485bb313c166416b859a2592023c38d080a1da43b58b2308d211ac023842f0a121ba40b542cb884e120c221407380e61032163c0730e75070603983be837701cc378416b80e61bb20b4c1c10375059612683b082ab034c18680fc828f170c5c240fd904a00644474077840209b423a407380e6253a03ac1ed190101ce16e8939058e254c1de83bb077201dc03a807307e60fc434c869708fe165c0a3894502ca24941b68169073a03f43b281971366137436e8659129605540be41658d2e1a64163895302ea17240b24169858e254c16e89390d0a0fcc1f8816b06da19943478b49043617c44a541478d2e17140e68169124a24f4347814682d30b1c4a9869913de05940cb414785ba24e443883bd07760ee403b807500e605a40aa8147059505a616e893910e21a5c0bb859702d625120a3c2dd127221c41638953028e20c40b4869885bb0b1c4a982dd129e1b744a589cb148626e434c8831124a21d44fb821b08fe24f40a3894f077a0eec1dc807700ea01cc34789f701f90b7616a894e85b307f40fc828485ab064434c40a1850e028414242cf832e1a62166c1c50d310b2e43a8af510190b26116865682d70fd41f983f102d50b1e1878894857b080456f41198d1e046215dc68f14150ad63478adc85571a442f341138962044a0a7c10b029d0aa629284ba854f149427f42a58a4a12fa14fc52509790a76292841e835f14940d742958a4a1482146c5250a3d009629d8024851314e401242878a6e0092142c535004909de29e8024834f069c01241998332009213ac4e3004909be24a802484db127c012426b896a0092132c52f0049095e299802484a31074012424d88320092116c4170049083e28c80248417144c01242018a2a00920fec413004907e6276802483c712ac01241d789de00920e2c4b70049065e24e8024832312a4012417f894e00920bac4b3004905b60eb82da82d7109c5ea416988fe12dc0aa8025128a27bc0b2c6dd1295057e25b86e1004905561fb83f307e215042cd836d1785051e1fa83f307e2013c2d183a10ec61e144e284650cda0fcc1fb857c8277104410e412789162c8a08fc291050e00c2084c085041a049c51040b3816605fa074c0f31291039e02b8bc881b729ec13340ad857215ba012c02512fd02960ea81fd0211027e1568a21034a021401f8ac70261026e15a84c2811f06b43644025804a027c08f4025813621f401289b912f9009606d8839004a0ac4007809b10fa315416080d9016e001c047854f0b8e2cd2047c95d01b620e40478979148a17c42a08599125a2a84546896a81372fc4012817501b620e4047897d176a2a34496896b0ca2168c1c689cb12ba120c04d88bd13de25e45d5882d15ce1a8435180e31306252446e409b81b620e4546865112d625f45da892d000e023c404890f128210f404d89790b7e078c056409b89061a14100838d0b4615045a58bab138e2abc1b687b10bea02944d987a5173a150a012c0db1072023c0128c810f9e03545fd8b7b05420abc45e809b0d46027c4be8bb504362a344f789b9139624b442a896b12f221f44ae8bd1084e19cc5a5409f82da023a012c025042a31e404f80e90322023a012c0e9011e027c31a80db10721b444c18025117a057c15d82bf01b620e404786b303ca3154079813b02aa25241894025811e25e42f880db10720b0c34880e718aa2bc44b5802512ba2914496838d090618ea073c63501b6057c41c409f81d225e406d883912fa2ed410d8a8d125a25ac1c6889d03ca0c0c17e81f110fa23dc04d87cf01ce22f40a382e5013d03a62ac8b5a81cf03cc07340db81b6257400c80e8823f086c4be40db81b621f40b480e997e223da06dc43d0d3203a40b584ad125a0e340b289790b361264328847f0216023c359821f049a013c1568bf111ee0c941758983004606bc59d8119062a00f41998153062609f40cb82c1016e2cfc08f81fb01b5065e08580e704c207c40718061023a028c38b84010db105d627e808e82d71a6434b816b093210f4074810b02fa07140ba822b117a227417e8b690606026c47b8923138105d64be8165011e306c1608175032307e418184fc82eb31e4160416b893212b408a808f0cfa0ab4158816b02fa25f40b6cbf109f905ae10a820e82cb05dc57a816482d3042c192814f1305059621e869901d212b4496838d0932194423f887d049a013c2d18bf111ee0c94175898300462cec08c831502a627bc491415385d62d0c532408f811e22720a7c21f02a505060d686c6816702cc02b803e825300fc1a94119855a279416d80e303f6047438880e58f0a271460640038006059206ec0030251009600180248073000c01c404d80060132066c003032102f6001870680bf000c02f40b980062af2046c00318cd0226001822c810b000c0cb40838006) (q (ReplayFast.packedGroup 6 0xc944ce8005057203cc0748045179228dc06680570522025c0348015019610d44ff8149078a0f3c35684cd04b624740f482490aca099a00ac01508c6000c47f8325133a019415c8bc9034e015c1548c6880d322140f28885000623fc192899d05722f2403280f3008a069c51b80b901210196007800311fe0c944ce802d057203cc5e48057019204c2007c00311fe0c944ce82b701ce003c15b8209149a2f2202ec30f171d011e12781ad037e010608a81b0807f0ab4099403385da0c9416e899c802b005407d8041094600cc0c081d314e100ce00a803f008e0ae454e820d019200ca023c01501f601042528a29005b00b43e44041802a03ec5148065008e2a6407a8040808f019400a805d008e03ec62d812d145231a41b04065802a017406a8c5a80bb00fc00a80fb05a62c4c50b4047807e005407d813717ca017402b8a1714de08340e9803102f6060456f403f96a60052019cc5b04da03ec21c80c7016a20640b984d3052a25240a44015802a0adc1048065113500560198047007e226c00a82b901d202b45e48057052201a40f2806680d300141c384af0711019e1e383e500da036a00ac033017a226c01f801500ce25c400188f50dbe0c3c4ba4067947225ca032c03f015a00545e482d10752040c3e04033807e0194034889b00ae01f4081807103ce019c06a803280e31f040568235190101a601f82ad1792015c44d8291145501961568bc8808f00fc023800f056e082400a82d103b2226a023c02d00ea1f0201fc00311ea0c944bb403784da0af200ac05300ae00543e0402d81aa096200ac2b71791000e0168003002a00dc04f89a6800700dc034805d0006173c5038829097206541d9402d843e00dc04f8c94802b005407d8a2100ca28a40428137025e04c200ac037043e00b40798c95005a00fc09580dd01ee02040798037038a2c7c044804703de07740848014808f00b407b803f01ba04ac044806901022c7c11081c5096211fc0718037039e01c40238079071a2b9c0c9807a8113020404682d706a501ee2a0859b0c6d01c601680f318a600da01fc699007d011e4c586d7130900fe01b802d01e630ba016ca21010a019409b8a21010a01940988047005a287c61c402d808e25cc03d81e312ca00dc510808500ca04c4016869516ce267405b8069007e265430e8b26807f00fc14c8037144202140328131005a095c576826102ba01c203dc04714420214032813107320364154404780ca12c402381c480cb00dc1198057007e0b82023ca21010a04c44dc8037144202140328a7103f6011a03ccc5712d1019658f823d0d2d011e514804700d20e6401b80b700ca1b5c0f6808880cb00dc016809f0f8100de034807b016606d40fd82090286019409b8131016e00dc0828129031a03444b98c4110b2071457a807912da041c3d8418d828602cc0328137026206d4104812f894a30e2094c9fb139e24ca082c0b30286019409881b504120a6c12485cb187101c603883eb031900de03280b3036a050c0988137006e07141048c38811324c44b18aaf130901960da80b300ae08dc094403780d202cc03d8089006e2914032835305362652032c03f069e01944ca40378112118c0a181b503f602cc034812f006e09dc01f834f00ae069409b8249016e0aa42e5810506ee261213bc14313c900de0a180b3055a2bd4154813700ae00fc01b412f825e06d20a1c1b5041a050a0dac27701020d3c58e412f939602cc1068209019604bc0298131028703dc16b8a69006104be04480b3132a1f24079829b034a04a2044c46300f601a404489cb15ea291459786d712d224dc4c584050dba04bc4cf84df0616219a084c6d70f2d02ce0a18108811301ec36b899c80f70ab45e4832d14d101e64b88977155a25b2034c1d3011201a4120805700f501a604480b303a601ec03f82ad0472027c0ed81eb14de0cb403480790c6206d203dc2ad00f509de120810900ae04a2126c435008100ee36386cb007a00ec13d831c840f05fc1168276831b0f140fe828902f6148a0b5c22d0c99050e1458084825f109c1c68406818b03141b989c31739011e5518047028604bc422801912d22dec06f80cf001626744fb89a28287240c18188a8808f26740a18969119204bc422821f124220744fb82150d320b3c4dc869712ee2b4c23f81911332165c1c680ed02d6240c5fb87ef031a081410380470e8a22a417e89d711cd05ae12689b913321a6436e81908287050c23f86991339050e0b58143131505ae10f816b06da2674167c8b70d2d05ae09788450032240c126816b156e26720b5c3090f0e04bc42288c9133a05ac1678215126e0c7c4bb4309825e211400c890313660c2443380c1088213841264309825e211400c830512050936183899e825f04bc4ce419b849a1bea097caa3190222a4187899f0336266451c85cb00a61a6c3cb812f05ff0ac4160419b8dba0b320a1caf51339027e06480f3013d031e07980c70336050c01842f383ae1ae2178c20b02810bb61568c2482d7173c0ba869c817f02fc44c415383ca074c0e58293048504fe3148030820306140278152817f04044b28325017e25a418789670dbe258c4dc88790dc21a5c34c816b043601242cb847f032e20d409f892912b60bac45c804f071a0c3442b8051030a038c08c811d007a0cec388825105ea) (ReplayFast.packedGroup 6 0x39e03a80e70042014431a8ac91201039e16a8699038a04d2072cb21104d038e1f283e908b10176028899680070174001406780ce000a06ec2f50005036e0a38002807300e400140d7833e000a068c0d70005033608680028197182c00140c993a2000a063c1e10005030e5c28002806b00d400140c184a6000a05ec25f000502ee133800280db01b400140b98bfa000a05ac60d000502ce1318002815f077c00140ad84c2000a054c25d0005029e1498002813f0794001409b861a000a04ac075012a2e4c47e4095932a258c166883f003201d447e4089932a025403a88fd0112053c41f815f0d31025603a88fd0112053c41f89970d2e1a6435389cb042a29145468af50b2e11fc4b1893112e2261421380950d0e0db42a085eb00b628d43bc8ab28133120c1c6861715d20e5a04ac5411406016c3d14093852e000a048c201028102363038002811326641928020810f07cc00140858c22000a040c9d5000501ee0f8800280f30bf400140758606000a038c6e1108501ae061882280d302a4415406583ea000a02dc68f071a1e144e289df0235015e01e82da80a30c3c00140418cee0b7a016c1d503ee07fc020400f801e231200dc6c70d9205ec1464015962e024a001c0030216015c21e802d11460054452801b00ca172414f86988037016c434802d11462294001810b00ae086c00a801b114e123c21e891513de224c44f804f00d2222c035814d030e030451286d30f0622a437b823f00a101ae02b80030216244c07e40698006042c07e801505d2142c489405b914a00b45fe4057805a228c452806b1132005400d88a700b600b445188a500ae290c449405780d200b445188a50436089400a800311361224027838d0b4629f444589ef113e015c4f284db01c607ec5d080e50ec614a41d04057802a006c453832d00ad01a64fb88a4805b006c45386dd0029006e183888f114a0054016821b003500b60018015005a224c2498307111e021c434804f064a042c07e8899062221241758aa9114a22a40c785a300d21a6415689f71136044c1c6808302320b0418a8339020205a4141823b114627bc4de406980060c1c447808710d200b444985a3009e1acc48d888d021603f444c88a5111629f4511889b050603c4451402d80060c1c08580fd113228c44524015805a229c1838014805b02ec0168635114a0054001847f032e05d40c8889b11262264342807102ee1a3c1c6807510d229f4445891309c203045d4850300d21b444544075914a2bd4038c02d113e17c44528175112616940c888990d0a065c44d80150006244c00e84e101821df455087db0cd61ad2016c02d16fa2292016c8a3114a00b4035c8690b960192016c8a3114a00b44f7889e805b228c45280150006086c03285c9005a224c445848b0d320c1417c81911092223444c86a301820ad2016c003114a05f42e48a7d11250056001810b114a03f416a88988007005444c8825114a000c434802d00d601c434b817d00e901c6546889b084e1a6425c88930d2e165c23f8225071a01c44548aa900ea27bc44f8c6f0d0e15045d5811b0a061b1c30c8bc30afa149c5ec407591460c1c371888e80e3224c44d838d044a317c24089ef1756227a035c825059a2292016c8a5104a00b41664069865a1b2c36686790d5606e413c82da805b00b436e88a6805b005444c88a70d0a20940018869114a228c05d847f038a129425c84dd1136224c21389ef113e31bc21f87790efe2714393869702fa0e343b38aa70446242200ac82513962292001c8a5005a005445280650b8e227c2e788930b96228c192888f1396226400186d1114d000e343800311161a242a082fb151a223444d82a30d4a109c62c402d805a22a2032c6971149016e370888e80af1b4c454402d842a2bd444f8a451126166c2a089cb11321a1c63789b9151a1a64451889b08fe071436e838d084e1014453840710662d2200ac2151149003e00a802d001e0014420888511fe0c9400c899d12ca0ab40118c1700b6026c16882db00ae00c4032824316f6033c59f8bf5028a10c4034831300d61fd42a78b1503c21dd40b3406b84820254121818300d60f24340877504aa059c360829680d7052c2aa82670c1a1904608889080d310c435380a70d02153c2aa818306f217ec51a406580b6015c47f8325133a22140028841013600644b28023055a003c0f281ed192a0afc0f581db06262a7421a8c1f0d4e0a94340824505e5016e4428005108223fc156801912ca0c944ce820917ea0964160800b181607944428005108223fc00c8965064a2674011800f03da325421a805b0626252449d80af02961f8a02dc43500460ab435383010d02068c1e7814902c60b5c0354057910a001442088ff064a26741568c1700322594011802d001e026c168803100b6090412381e503da325415f8313153a10d4353868103460f1c1e785e1075a075c14686c6808b05c426a402d910a00b414788a4805b0014420888511fe00644b2802d041208c45fa8b7a805b221415682d10089003e002888503a6003c00a82ad05a200b4022c11f114900b642088ff00322594192899d055a08e401e81d30986008c5a6899b062607941208b7b0132027459f86dd040209bc012401586062292007c885132a054c4524005914a2214007802d110a0194007800311fe)))) (q (q (ReplayFast.packedGroup 6 0x2314043807901ae023464088dd0546001c61c87c90582045c03a80510cfa19e433f8965009223fc4cd808100c2009c18b85c3126606044428c750dc201dc04c8972800f0014462807911ba0a8c06b86910136008c04680870ab218d448c80070562014406d854f018617cc03a82c1133622142e0836711fe31d405b80d90d460c5c0148965070a03bc3a0868509c20f4c3c187dd0e96295c35a82ef0bae0702002c2ad007e036461c80d5015e3244002898700ea153c02488ff004e00cc01e80150102023401a85c10aee0e1447583dd00ce29c409181210145005603a88ff169a022a002c07500ca15641568b4d1336324446e86a3007e034c61c802301b225942708685000a087c02488ff004e00cc01e807f034e018c01b86b5149e17ac12880350cae070c1358059002a1f7c0ca802b02c900de002859d055a30e401e81a700fe034c01181b701b2259405b88150faa1f6c4e2877d0f4e031403481fb006e0e641358059002a09c40ca819b088d00de4998181059600dc4b9406981b2259405b82ad14de29c44b98195024604942138c99088e066c49940639336018c527406580ea2d344cd86e111fd018e0ea822f03ee03ec023403f969a266c03a88ff0dc201a45bd8c9d01e600fc23f82ad00ea01240138217169a266c03c88dd0d46001447f8033016632140328559034e01ac0f1815b00c624cc4b2809d06da13843858a7f035a0372035c26b00b2069c09c4069800a087c5bd8157193901964c3808716f5018e00189330b52261a030c37f00c9017e13a8a1480bb1ab4178405b800623fa02bc01911fd012e0018049864a23fa021c003110900f6018821300ad009e001899c8047000c431402185622552005c0d9019e037c0058160803b07f406e401b814e0b22009c04b058d00462d18bb0801b004c041400380ea0044028800d017e0064001815500360084038801c8043003400e8a8d0d3212e4028869708fe02540be89b913de1b8419286970b2e003405f8003016e0074432899f12ea24d4443898909be109c3438a970042016c3bc88c70d3e0aea00dc6e30039000e03a80510022000c00d80631311006e008801d010e0b04028867d01922e4a001c00d017e0044011802700c600f40018051118d000e10f800d003a2dec02886e10006055c00d403d803200740288070804f0044028801d015a0144011801d1372022406886dd118d008e008801d004201440c58063002100861728019001a007403c805111ba018c421801b00521d0c39c8b93151a01244ba8b4b1269006e10d86e30129003600680750023008402889010dba0072006c01d064a313c028869909320044156800d004e0072008c051001a00744e580110862006c011803d14862e4a01ec05d00d6017c00e4023886210d433b89cb0d3208ec227873502d20b0200dc9cb00a2053c4dc80890dbe210a008c01b1396008c0218051001a007434086ab00c2004406f80cf019a1a644fb8c29095a115422b803d01ca01a201ec697057e026c59f89a3038e074401e80bd0c960fb201ec6970b2e1a6423f801d017601b401e8085015b1b844434085810a0bac0384085810a0624370884312ea24d4027838d02310216429882110b2013c1c6818f0231018604381508023007402880230086026c030800d004e034400840619156126415383e308b9004600e83411396026c0d780230d021aac00d8043001a2dec34b869900f602bc05480ad095a03340e880611816004404283df07ba117a042c0dd014604fa00dc01d00a2008c02189cb003602d4042800d0166038c160844f0d31038e4e580e3095a1a5c0e880e5829e01c200dc01b0d5630a4041c0110012033200dc68105ee10c42ee801a80871ab44f0402380a2008c33d800d003a026c0218b7b0d2e021c0d183c7079e0a9c1d64043801a00744fb802793962e4c52180e4804719d404181c90aaa272c0068341003a1a644fb805100f211fc2568b3f11ba03a42818043004e008a021c6e1118e210c4ba8935062e185c02140e98cea00745d786c704f606e4072c9b900d30174035805f8dc2231c075884280bb0d04011c85101c900361a0801d00ba0ab4011821504320034034807b015e093403c82bf015202b46358499096206bc03080cd181603a433a821b0d2e017c0d480a30d8e0a741e2828c81d30ab460582190932045401186810d5a0a340a489ff0d2e03a4360816c81d3309c0d84069855a01a45bd80df019e03344fb822a801b021c00640e78d06158a066c00b0f9500360ce800c80c71b8400e400d801a0734066838100c6278202ec01d0dc20172034c0d9058101764e580511086053c443821f003a1a6424c84ad022a0844371805c803b0b5434c807501ce01a405f809b109e01e446e805112021a8c010847f032e05d407488f511da17ac2f8801d11f21dfc31f808704062bd43938127009e21ba073c0e7017e0b3404d8051003203dc42188210d3e1a14270869908fe065c0ba8837105e03d411380f1071a109c1b68541087e1de43c289c5057627645738767058a209a07bc0bf0032210c410868509c21a6434b847f032e05d42cb8837105e03d402d80f1907627bc078405b884e15041b6805b18fd03d605f80191086086c078c6df012902662d1809881d725d453e893480e703ac1b5807281d3006447a8111109d) (q (ReplayFast.packedGroup 5 0x9c0608c06802f000c4c34001855e014446e8003003202fc08582b105660334005872906fa0d9c5e7867f0782005c15682e7055e19e4150899b12322054462898712661b8452786a3062e1a0c137803f12e6166c2a08ab101c21fbc5758741040a10bc3d2800101cd02560148026800b016400180490996131c002802680af000c4cd4005800a17741f48075012209d405f800300ae00aa024c07500910016001800480ab01544204091801a247a047c06100ba2242022c17900890236218826f005211da042c1bf02d5020e1c6848b073d020605c80dc80ff05fc13286530cae070c032407d829a06aa037c14d00dd008e04d8022804f1b1c013407b8d96009a03bc6c9004d01c6366802680db083c013406b8672009a034c33b004d019e312802680cb06b401340638d8a009a030c6ad004d01763558026807f000c01f40118d1e0042017c325005d01660018c1280ab0b9c02a40078006001a02ac10f11fd014e33b87f9183e1f6413a800880830c6c09e403d8006205201dc1f9001900de1058026806709d4006402b80062102014c201004d007e013899500ba304a00ac99500fa009c12880dd0cae070c0d64007802a001601e801f00a2266c057803301b2259405b82b1000e261c00288c506820c940138029110a032c0528933030201e446e82a30d461b84015897304da080403b847b0cf603e40208273067900ae1b684830f8500a600f80af0136008c028803301b2259405b82b1000e261c0028079068231cc19280271336138434188c511ba0a8c18b86a3149200a40ea81ad005601746148c1303fa04ec06e8933041e06641b6802508fe09b422089730f061a4c07740298556153421280288067007c05782fe8053109c1c58032803f001c4c38005118a00dc065888500ea012447f8c75004e0194116803b00f202cc05488dd0ca6087400f80288077001461c803700ca09ac01d8c810f920154058403b806e01941168c3900d609ac03a8049004e08040128afd0076327433c82c0806f00dc01ec07511fd00de4998c39000e261c0028341006e2d344cd803d110a31d4029818100b201e446e40598d060c9401388c505460c5c35186e105560384212803280a72d344cd800500f2011e1928027035a1b8402e8c13007e1aac1608891015207f4329403f864a009c02e8c13035a0d0401581bd034203740fe8890807b00dc61c809f058100de1928027000e261c002867d054219e433f8afb055e01ec028899b006e029c02982410492072c07f81b2806f231446e8317064a009c1a08933110a31d4370802b03020384019c07712e500ae0478091037a2edc0234007800a) (ReplayFast.packedGroup 4 0x9444e280090c32019c0318011126605fc00ac2d900660a12004c06b00d200c41288027006e0022006c003132a00a44b9802b030a0004005861900ce00543db86f70e6e0074499817f003e0b6403d80610019007e01b803b007d0076027848b0c0202aa00ac22912e626540158001002215fc49981fb02fe08b41718015019e2cf40ac806d004900560bf805f001a01340fc8460801701dc038806100ba01b402c801d00190016011800700fa016c00189950052007c0328085005a002c002806900d600d400a8030800b01f4003800300ee01c402e800500a5011e161805b000e005c011807d0dbe00ac000803d000601e44ca88dd00521a8c18b82a312e62ac44e087410e8609f413f82810e961ce41778041049606ec3df807f0d160194023801f01be0afc0428653017600540fe806e80ff1764311407d80b602fc00cc019008b001c015403f840e08b40b7807d006e025c01380670122013405a83ec805300a4046843104de0b6401f809100c209d40228287014201f201fc05d00ce0252013c08101260242004c02700e2018402e8069001100160368037006a01fc05c800480130374002c0b501210006028800313361b84157805100060ab4192800102160ac415980cd0682006405f86790cfa09d40fc80090116001403385e900ee))) (q (ReplayFast.packedGroup 3 0x1410f82c30012118c4fb884100aa00ba004c2c3000e01f402d800500060024420897300aa008c36f8089001624cc00a80b90035002e0c280ed0006205410f848b00f223744e082a30d460c5c55887410e8a1d2c53b804105de04741348012800b010c002800980062f2a002c05b00fa001c00282d518b9001602d86df008e008c02d80070056061401e807d002e000c4628995005225cc00285410012186403380150b3a24cc006801104fe0a043db87b50dee1da4005401582fe08b400f80148017013c245838d0106047403983a080130024005400d80062654014897300560614006831500d201ac1a680310eaa) (q (ReplayFast.packedGroup 1 0x11403a88ff00020014025808705822fd406f8039018e023c01040058006012403a805100ae016c3708075000a087c0038003001d001e003807d00b6) (ReplayFast.packedGroup 0 0xc03a88ff000200644b240018006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2374563 : (runProg 6 (evenMask 217) (s2374563,get4 s2374563 0) p2374563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h22 h60 h64 h90 h92 h94 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2374563 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3920,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z926,Z2011,Z2788⟩,⟨⟨(R u71 Z322 71),Z3994,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1199,Z2224,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z538,Z4077,Z538,Z538⟩,(R u94 (R u90 Z1533 90) 94),Z2380,Z3384⟩,⟨⟨Z762,Z4151,Z762,Z762⟩,Z1755,Z2618,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3939,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,Z2059,Z2819⟩,⟨⟨(R u71 Z369 71),(R Z4012 u22 22),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1235,Z2257,(R u57 Z3106 57)⟩,⟨⟨Z573,Z4101,Z573,Z573⟩,Z1564,Z2432,Z3454⟩,⟨Z799,Z1843,Z2654,Z3764⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3957 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1017 u92 92),Z2139,Z2886⟩,⟨⟨Z453,Z4045,Z453,Z453⟩,(R (R (R u90 Z1338 90) u92 92) u122 122),Z2276,Z3252⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,Z1606,(R u57 Z2490 57),Z3574⟩,⟨(R u65 Z840 65),(R u101 Z1889 101),Z2685,Z3830⟩⟩,⟨⟨⟨Z191,Z3976,Z191,Z191⟩,(R u94 Z1119 94),(R Z2169 u122 122),(R u57 Z2918 57)⟩,⟨⟨Z488,Z4061,Z488,Z488⟩,(R (R Z1392 u92 92) u123 123),Z2348,(R u64 Z3280 64)⟩,⟨⟨(R u7 Z716 7),Z4135,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2562,Z3651⟩,⟨Z897,(R u101 Z1934 101),(R u101 Z2738 101),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3925,(R u65 Z23 65),(R u65 Z23 65)⟩,Z945,Z2031,Z2793⟩,⟨⟨(R u71 Z331 71),Z3998,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1212,Z2230,(R u57 Z3010 57)⟩,⟨⟨Z545,Z4086,Z545,Z545⟩,(R u94 Z1541 94),Z2389,Z3390⟩,⟨⟨Z774,Z4156,Z774,Z774⟩,Z1763,Z2626,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3944,(R u65 Z67 65),(R u65 Z67 65)⟩,Z992,(R u57 Z2070 57),Z2841⟩,⟨⟨Z410,(R Z4016 u22 22),Z410,Z410⟩,(R u57 Z1253 57),Z2261,(R u121 Z3137 121)⟩,⟨⟨Z579,Z4105,Z579,Z579⟩,Z1584,(R u64 Z2443 64),Z3488⟩,⟨Z803,Z1852,Z2663,Z3780⟩⟩,⟨⟨⟨Z158,(R Z3961 u22 22),Z158,Z158⟩,(R Z1022 u92 92),Z2143,Z2895⟩,⟨⟨(R u90 Z469 90),Z4049,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1363,(R u101 Z2307 101),(R (R Z3259 u123 123) u128 128)⟩,⟨⟨(R Z649 u69 69),Z4123,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u64 Z1624 64),(R u57 Z2503 57),Z3589⟩,⟨(R u65 Z853 65),(R u101 Z1895 101),Z2690,Z3840⟩⟩,⟨⟨⟨Z286,(R Z3980 u22 22),Z286,Z286⟩,(R u7 Z1132 7),Z2194,(R u57 Z2922 57)⟩,⟨⟨Z499,Z4065,Z499,Z499⟩,Z1402,Z2361,Z3321⟩,⟨⟨Z728,Z4139,Z728,Z728⟩,Z1723,Z2573,Z3656⟩,⟨Z903,(R u101 Z1939 101),Z2748,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3930,(R u65 Z32 65),(R u65 Z32 65)⟩,Z952,Z2049,Z2798⟩,⟨⟨(R u7 Z335 7),(R Z4004 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1220,Z2238,(R u57 Z3014 57)⟩,⟨⟨Z558,Z4090,Z558,Z558⟩,(R u94 (R u90 Z1545 90) 94),Z2409,Z3432⟩,⟨⟨Z785,Z4160,Z785,Z785⟩,Z1799,(R Z2644 u123 123),Z3733⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3949,(R u65 Z71 65),(R u65 Z71 65)⟩,Z997,(R u121 Z2093 121),Z2856⟩,⟨⟨(R u65 Z427 65),Z4037,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u121 (R u90 Z1270 90) 121),Z2265,(R u121 Z3149 121)⟩,⟨⟨(R Z593 u92 92),Z4110,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1589,Z2468,Z3510⟩,⟨Z808,Z1866,Z2676,Z3786⟩⟩,⟨⟨⟨Z179,Z3967,Z179,Z179⟩,Z1041,Z2152,Z2908⟩,⟨⟨Z477,Z4053,Z477,Z477⟩,Z1367,(R u101 Z2316 101),(R u64 Z3266 64)⟩,⟨⟨(R Z678 u30 30),(R Z4127 u60 60),(R Z678 u30 30),(R Z678 u30 30)⟩,(R u94 Z1635 94),(R u121 Z2525 121),Z3596⟩,⟨Z868,(R u101 (R Z1904 u69 69) 101),Z2694,Z3866⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3986,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1167 71),Z2201,(R u57 Z2928 57)⟩,⟨⟨Z519,Z4069,Z519,Z519⟩,(R Z1470 u30 30),Z2368,Z3328⟩,⟨⟨(R u71 Z742 71),Z4143,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1728,(R Z2588 u122 122),Z3665⟩,⟨(R u90 Z907 90),(R u37 (R u7 Z1962 7) 37),Z2764,Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3935,(R u1 Z36 1),(R u1 Z36 1)⟩,Z964,Z2055,Z2806⟩,⟨⟨(R u71 Z365 71),(R Z4008 u22 22),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1225,Z2252,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z569,(R Z4097 u60 60),Z569,Z569⟩,Z1555,Z2418,Z3437⟩,⟨⟨Z791,Z4164,Z791,Z791⟩,Z1818,Z2648,Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3953,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1003,(R u121 Z2106 121),Z2862⟩,⟨⟨Z441,Z4041,Z441,Z441⟩,(R u121 Z1277 121),Z2269,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R Z598 u92 92),Z4114,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1597,(R Z2485 u128 128),Z3542⟩,⟨(R u1 Z814 1),(R u37 Z1873 37),Z2681,Z3816⟩⟩,⟨⟨⟨Z185,Z3972,Z185,Z185⟩,(R Z1072 u69 69),(R Z2164 u122 122),(R u57 Z2914 57)⟩,⟨⟨(R u90 Z482 90),Z4057,(R u90 Z482 90),(R u90 Z482 90)⟩,(R Z1388 u92 92),Z2335,(R u64 Z3273 64)⟩,⟨⟨(R u94 Z692 94),Z4131,(R u94 Z692 94),(R u94 Z692 94)⟩,(R u37 (R u1 Z1672 1) 37),Z2541,Z3616⟩,⟨Z891,(R u37 Z1912 37),(R u37 Z2716 37),Z3875⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3990,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1174 71),(R Z2220 u123 123),(R u121 Z2941 121)⟩,⟨⟨Z526,Z4073,Z526,Z526⟩,(R u94 (R u90 Z1527 90) 94),Z2372,Z3372⟩,⟨⟨(R u71 Z749 71),Z4147,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1751,(R Z2593 u122 122),Z3707⟩,⟨Z913,(R u101 (R u71 Z1988 71) 101),Z2780,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,Z930,Z2023,Z2790⟩,⟨⟨(R u71 Z327 71),Z3995,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1200,Z2225,(R u57 Z2951 57)⟩,⟨⟨Z540,Z4078,Z540,Z540⟩,(R u94 (R u90 Z1537 90) 94),Z2382,Z3385⟩,⟨⟨Z769,Z4152,Z769,Z769⟩,Z1758,Z2619,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3940,(R u65 Z64 65),(R u65 Z64 65)⟩,Z973,Z2061,Z2830⟩,⟨⟨Z386,(R Z4013 u22 22),Z386,Z386⟩,(R u57 Z1248 57),Z2258,(R u57 Z3112 57)⟩,⟨⟨Z574,Z4102,Z574,Z574⟩,Z1565,Z2434,Z3456⟩,⟨Z800,Z1844,Z2657,Z3775⟩⟩,⟨⟨⟨Z141,Z3958,Z141,Z141⟩,(R Z1018 u92 92),Z2140,Z2888⟩,⟨⟨Z455,Z4046,Z455,Z455⟩,Z1341,(R u37 Z2291 37),Z3253⟩,⟨⟨Z626,Z4119,Z626,Z626⟩,(R u64 Z1613 64),(R u57 Z2493 57),Z3577⟩,⟨(R u65 Z845 65),(R u101 Z1890 101),Z2686,Z3833⟩⟩,⟨⟨⟨Z247,(R Z3977 u60 60),Z247,Z247⟩,(R u94 Z1120 94),Z2170,(R u57 Z2919 57)⟩,⟨⟨Z493,(R Z4062 u60 60),Z493,Z493⟩,(R Z1393 u123 123),Z2356,(R u64 Z3284 64)⟩,⟨⟨(R u7 Z719 7),Z4136,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2565,Z3652⟩,⟨(R u90 Z899 90),(R u101 Z1936 101),(R u101 Z2740 101),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3926,(R u65 Z25 65),(R u65 Z25 65)⟩,Z947,Z2034,Z2794⟩,⟨⟨(R u71 Z332 71),(R Z4000 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1213,Z2232,(R u57 Z3011 57)⟩,⟨⟨Z546,Z4087,Z546,Z546⟩,(R u94 Z1542 94),Z2394,Z3403⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1765,Z2627,Z3721⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3945,(R u65 Z68 65),(R u65 Z68 65)⟩,Z994,(R u57 Z2074 57),Z2843⟩,⟨⟨(R u65 Z415 65),Z4034,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1254 57),Z2262,(R u121 Z3142 121)⟩,⟨⟨Z581,Z4106,Z581,Z581⟩,Z1585,Z2457,Z3495⟩,⟨Z805,Z1854,Z2666,Z3782⟩⟩,⟨⟨⟨Z159,Z3963,Z159,Z159⟩,Z1023,Z2144,Z2904⟩,⟨⟨Z470,Z4050,Z470,Z470⟩,Z1364,(R u101 Z2310 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨(R Z651 u69 69),Z4124,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u64 Z1626 64),(R u121 Z2516 121),Z3591⟩,⟨(R u65 Z856 65),(R u101 Z1896 101),Z2691,Z3841⟩⟩,⟨⟨⟨Z288,Z3982,Z288,Z288⟩,Z1151,Z2195,(R u57 Z2923 57)⟩,⟨⟨Z500,Z4066,Z500,Z500⟩,Z1411,Z2362,Z3322⟩,⟨⟨(R u71 Z736 71),Z4140,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1724,Z2577,Z3658⟩,⟨(R u90 Z904 90),(R u101 Z1940 101),Z2753,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3932,(R u65 Z33 65),(R u65 Z33 65)⟩,Z954,Z2051,Z2799⟩,⟨⟨(R u7 Z340 7),(R Z4005 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1221,Z2241,(R u57 Z3015 57)⟩,⟨⟨Z560,Z4091,Z560,Z560⟩,(R u94 Z1550 94),Z2411,Z3433⟩,⟨⟨Z787,Z4161,Z787,Z787⟩,Z1813,(R Z2645 u123 123),Z3752⟩⟩,⟨⟨⟨Z87,Z3950,Z87,Z87⟩,Z999,(R u121 Z2096 121),Z2858⟩,⟨⟨(R u65 Z428 65),Z4038,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 (R u90 Z1271 90) 121),Z2266,Z3158⟩,⟨⟨(R Z595 u92 92),(R Z4111 u60 60),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1592,Z2479,Z3512⟩,⟨Z809,Z1868,Z2678,Z3789⟩⟩,⟨⟨⟨Z181,Z3968,Z181,Z181⟩,Z1053,Z2154,(R Z2909 u128 128)⟩,⟨⟨(R u90 Z478 90),Z4054,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1378,(R u101 Z2317 101),(R u64 Z3267 64)⟩,⟨⟨(R u94 Z681 94),Z4128,(R u94 Z681 94),(R u94 Z681 94)⟩,(R (R Z1657 u92 92) u128 128),(R u121 Z2529 121),Z3613⟩,⟨Z880,Z1905,Z2696,Z3868⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3987,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1169 71),Z2203,(R u57 Z2929 57)⟩,⟨⟨Z522,Z4070,Z522,Z522⟩,(R u94 Z1476 94),Z2369,Z3335⟩,⟨⟨(R u71 Z745 71),(R Z4144 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1732,(R Z2589 u122 122),Z3668⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1971 7) 37),Z2765,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3936,(R u1 Z38 1),(R u1 Z38 1)⟩,Z966,Z2056,Z2807⟩,⟨⟨(R u71 Z366 71),(R Z4009 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1226,Z2254,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z570,(R Z4098 u60 60),Z570,Z570⟩,Z1556,Z2420,Z3439⟩,⟨⟨Z795,(R Z4165 u60 60),Z795,Z795⟩,Z1828,Z2650,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3954,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1006,Z2112,(R u64 Z2867 64)⟩,⟨⟨Z444,Z4042,Z444,Z444⟩,(R u94 (R u90 Z1319 90) 94),Z2270,Z3211⟩,⟨⟨Z599,Z4115,Z599,Z599⟩,Z1598,(R Z2486 u128 128),Z3545⟩,⟨(R u1 Z817 1),(R u37 Z1879 37),Z2682,Z3823⟩⟩,⟨⟨⟨Z186,Z3973,Z186,Z186⟩,(R Z1075 u69 69),(R Z2166 u122 122),(R u57 Z2915 57)⟩,⟨⟨(R u90 Z483 90),Z4058,(R u90 Z483 90),(R u90 Z483 90)⟩,(R (R Z1389 u92 92) u123 123),Z2336,(R u64 Z3274 64)⟩,⟨⟨(R u94 Z694 94),Z4132,(R u94 Z694 94),(R u94 Z694 94)⟩,(R u37 (R u1 Z1677 1) 37),Z2548,Z3619⟩,⟨(R u90 Z892 90),(R u37 Z1915 37),(R u37 Z2719 37),Z3876⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3991,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1175 71),(R Z2221 u123 123),(R u121 Z2942 121)⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,(R u94 Z1530 94),Z2373,Z3373⟩,⟨⟨(R u71 Z751 71),Z4148,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1752,Z2594,Z3708⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),Z2781,Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3923,(R u65 Z21 65),(R u65 Z21 65)⟩,Z932,Z2028,Z2791⟩,⟨⟨(R u71 Z328 71),(R Z3996 u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1205 u22 22),Z2227,(R u57 Z2952 57)⟩,⟨⟨Z541,Z4080,Z541,Z541⟩,(R u94 (R u90 Z1538 90) 94),Z2383,Z3386⟩,⟨⟨Z770,Z4154,Z770,Z770⟩,Z1760,Z2620,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3941 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,Z976,Z2064,Z2834⟩,⟨⟨(R u1 Z389 1),(R (R Z4014 u22 22) u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u57 Z1250 57),Z2259,(R u57 Z3118 57)⟩,⟨⟨Z576,Z4103,Z576,Z576⟩,Z1566,Z2435,Z3458⟩,⟨Z801,Z1849,Z2659,Z3776⟩⟩,⟨⟨⟨Z155,Z3959,Z155,Z155⟩,Z1019,Z2141,Z2891⟩,⟨⟨Z458,(R Z4047 u60 60),Z458,Z458⟩,Z1355,Z2299,Z3257⟩,⟨⟨(R Z646 u69 69),Z4120,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u64 Z1615 64),(R u57 Z2497 57),Z3578⟩,⟨(R u65 Z847 65),(R u101 Z1891 101),Z2687,Z3835⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u22 22),Z3978,(R (R Z270 u5 5) u22 22),(R (R Z270 u5 5) u22 22)⟩,(R u94 Z1122 94),Z2191,(R u57 Z2920 57)⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,Z1399,Z2358,Z3317⟩,⟨⟨(R u7 Z720 7),(R Z4137 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2568,Z3653⟩,⟨(R u90 Z901 90),(R u101 Z1937 101),(R u101 Z2742 101),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3927,(R u65 Z26 65),(R u65 Z26 65)⟩,Z948,Z2035,Z2795⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4001 u22 22),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1215,Z2234,(R u57 Z3012 57)⟩,⟨⟨Z547,Z4088,Z547,Z547⟩,(R u94 (R u90 Z1543 90) 94),Z2406,Z3425⟩,⟨⟨Z776,Z4158,Z776,Z776⟩,Z1773,(R Z2641 u123 123),Z3722⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3947,(R u65 Z69 65),(R u65 Z69 65)⟩,Z995,(R u57 Z2076 57),Z2850⟩,⟨⟨(R u65 Z422 65),Z4035,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 (R u90 Z1265 90) 121),Z2263,(R u121 Z3143 121)⟩,⟨⟨Z583,Z4107,Z583,Z583⟩,Z1586,Z2462,Z3508⟩,⟨Z806,Z1858,Z2674,Z3783⟩⟩,⟨⟨⟨Z160,Z3964,Z160,Z160⟩,Z1034,Z2145,(R Z2906 u128 128)⟩,⟨⟨(R u90 Z472 90),Z4051,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1365,(R u101 Z2311 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z652,Z4125,Z652,Z652⟩,(R Z1627 u30 30),(R u121 Z2519 121),Z3593⟩,⟨Z859,(R u101 Z1899 101),Z2692,Z3854⟩⟩,⟨⟨⟨Z289,Z3983,Z289,Z289⟩,(R u71 Z1163 71),Z2197,(R u57 Z2926 57)⟩,⟨⟨Z503,Z4067,Z503,Z503⟩,Z1447,Z2366,Z3325⟩,⟨⟨(R u71 Z739 71),Z4141,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1726,Z2580,Z3660⟩,⟨(R u90 Z905 90),Z1957,Z2754,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3933 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z958,Z2053,Z2801⟩,⟨⟨(R u71 Z361 71),(R Z4006 u22 22),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1223,Z2250,(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z563,Z4092,Z563,Z563⟩,Z1553,Z2414,Z3434⟩,⟨⟨Z788,(R Z4162 u60 60),Z788,Z788⟩,Z1814,(R Z2646 u123 123),Z3754⟩⟩,⟨⟨⟨Z88,Z3951,Z88,Z88⟩,Z1000,(R u121 Z2100 121),Z2859⟩,⟨⟨Z436,Z4039,Z436,Z436⟩,(R u121 Z1274 121),Z2267,(R Z3183 u30 30)⟩,⟨⟨(R Z596 u92 92),Z4112,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1594,(R Z2482 u128 128),Z3514⟩,⟨Z810,Z1869,Z2679,Z3791⟩⟩,⟨⟨⟨Z182,Z3970,Z182,Z182⟩,Z1056,Z2156,(R Z2910 u128 128)⟩,⟨⟨(R u90 Z480 90),Z4055,(R u90 Z480 90),(R u90 Z480 90)⟩,Z1379,Z2325,(R u64 Z3268 64)⟩,⟨⟨(R u94 Z688 94),Z4129,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1659,(R u121 Z2532 121),Z3614⟩,⟨(R (R Z885 u22 22) u26 26),(R u37 Z1909 37),Z2697,Z3873⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3988,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1171 71),(R Z2217 u123 123),(R u121 Z2939 121)⟩,⟨⟨Z523,Z4071,Z523,Z523⟩,(R u94 Z1477 94),Z2370,Z3337⟩,⟨⟨(R u71 Z746 71),Z4145,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1749,(R Z2591 u122 122),Z3670⟩,⟨Z909,(R u37 (R u7 Z1973 7) 37),Z2770,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3937,(R u1 Z41 1),(R u1 Z41 1)⟩,Z969,Z2057,Z2811⟩,⟨⟨(R u71 Z367 71),(R Z4010 u22 22),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1227,Z2255,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z571,Z4099,Z571,Z571⟩,Z1558,Z2427,Z3451⟩,⟨⟨Z796,(R Z4166 u60 60),Z796,Z796⟩,Z1839,Z2651,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3955,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1009,Z2117,(R u64 Z2868 64)⟩,⟨⟨Z447,Z4043,Z447,Z447⟩,(R u94 (R u90 Z1320 90) 94),Z2271,(R u64 Z3213 64)⟩,⟨⟨Z602,Z4116,Z602,Z602⟩,Z1600,(R Z2487 u128 128),Z3547⟩,⟨(R u1 Z821 1),(R u37 Z1880 37),Z2683,Z3824⟩⟩,⟨⟨⟨Z187,Z3974,Z187,Z187⟩,(R u94 Z1113 94),(R Z2167 u122 122),(R u57 Z2916 57)⟩,⟨⟨(R u90 Z485 90),Z4059,(R u90 Z485 90),(R u90 Z485 90)⟩,(R (R Z1390 u92 92) u123 123),Z2341,(R u64 Z3278 64)⟩,⟨⟨(R u94 Z695 94),Z4133,(R u94 Z695 94),(R u94 Z695 94)⟩,(R u37 (R u1 Z1678 1) 37),Z2559,Z3620⟩,⟨Z894,(R u101 Z1932 101),(R u101 Z2729 101),Z3879⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3992,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1182,(R Z2222 u123 123),(R u121 Z2943 121)⟩,⟨⟨Z531,Z4075,Z531,Z531⟩,(R u94 (R u90 Z1531 90) 94),Z2377,Z3375⟩,⟨⟨Z758,Z4149,Z758,Z758⟩,Z1753,Z2615,Z3710⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),Z2783,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3924,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,Z2029,Z2792⟩,⟨⟨(R u71 Z330 71),Z3997,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1209,Z2228,(R u57 Z2954 57)⟩,⟨⟨Z544,Z4083,Z544,Z544⟩,(R u94 (R u90 Z1539 90) 94),Z2388,Z3388⟩,⟨⟨Z771,(R Z4155 u60 60),Z771,Z771⟩,Z1761,Z2621,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3943,(R u65 Z66 65),(R u65 Z66 65)⟩,Z978,(R u57 Z2067 57),Z2837⟩,⟨⟨(R u1 Z398 1),(R Z4015 u22 22),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1251 57),Z2260,(R u121 Z3132 121)⟩,⟨⟨Z577,Z4104,Z577,Z577⟩,Z1583,Z2437,Z3463⟩,⟨Z802,Z1850,Z2660,Z3778⟩⟩,⟨⟨⟨Z156,Z3960,Z156,Z156⟩,(R Z1021 u92 92),Z2142,Z2892⟩,⟨⟨Z467,Z4048,Z467,Z467⟩,Z1362,(R u101 Z2304 101),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨(R Z647 u69 69),Z4121,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u64 Z1616 64),(R u57 Z2499 57),Z3579⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),Z2688,Z3839⟩⟩,⟨⟨⟨Z285,Z3979,Z285,Z285⟩,Z1125,Z2193,(R u57 Z2921 57)⟩,⟨⟨Z497,Z4064,Z497,Z497⟩,Z1400,Z2359,Z3319⟩,⟨⟨(R u7 Z722 7),Z4138,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1712,Z2571,Z3654⟩,⟨Z902,(R u101 Z1938 101),(R u101 Z2745 101),(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3928,(R u65 Z31 65),(R u65 Z31 65)⟩,Z950,Z2048,Z2797⟩,⟨⟨Z334,(R Z4002 u22 22),Z334,Z334⟩,Z1219,Z2236,(R u57 Z3013 57)⟩,⟨⟨Z549,Z4089,Z549,Z549⟩,(R u94 (R u90 Z1544 90) 94),Z2407,Z3427⟩,⟨⟨Z777,(R Z4159 u60 60),Z777,Z777⟩,Z1787,(R Z2642 u123 123),Z3724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3948,(R u65 Z70 65),(R u65 Z70 65)⟩,Z996,(R u57 Z2080 57),Z2855⟩,⟨⟨(R u65 Z424 65),Z4036,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 (R u90 Z1268 90) 121),Z2264,(R u121 Z3144 121)⟩,⟨⟨Z587,Z4109,Z587,Z587⟩,Z1588,Z2466,Z3509⟩,⟨Z807,Z1865,Z2675,Z3784⟩⟩,⟨⟨⟨Z161,Z3965,Z161,Z161⟩,Z1038,Z2147,(R Z2907 u128 128)⟩,⟨⟨(R u90 Z476 90),Z4052,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1366,(R u101 Z2313 101),(R Z3263 u123 123)⟩,⟨⟨(R Z675 u30 30),(R Z4126 u60 60),(R Z675 u30 30),(R Z675 u30 30)⟩,(R u94 Z1634 94),(R u121 Z2523 121),Z3595⟩,⟨Z864,(R u101 Z1901 101),Z2693,Z3861⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3984,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u71 Z1165 71),Z2200,(R u57 Z2927 57)⟩,⟨⟨Z509,Z4068,Z509,Z509⟩,(R Z1469 u30 30),Z2367,Z3327⟩,⟨⟨(R u71 Z740 71),Z4142,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1727,Z2583,Z3663⟩,⟨Z906,Z1958,Z2758,Z3908⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3934 u60 60),Z35,Z35⟩,Z961,Z2054,Z2805⟩,⟨⟨(R u71 Z362 71),(R Z4007 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1224,Z2251,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z568,Z4096,Z568,Z568⟩,Z1554,Z2415,Z3436⟩,⟨⟨Z790,Z4163,Z790,Z790⟩,Z1817,Z2647,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3952,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1002,(R u121 Z2102 121),(R u64 Z2861 64)⟩,⟨⟨Z440,Z4040,Z440,Z440⟩,(R u121 Z1276 121),Z2268,(R u94 Z3194 94)⟩,⟨⟨(R Z597 u92 92),Z4113,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1595,(R Z2484 u128 128),Z3515⟩,⟨Z811,Z1870,Z2680,Z3792⟩⟩,⟨⟨⟨Z184,Z3971,Z184,Z184⟩,(R Z1070 u69 69),Z2158,(R Z2911 u128 128)⟩,⟨⟨Z481,Z4056,Z481,Z481⟩,Z1384,Z2329,(R u64 Z3272 64)⟩,⟨⟨(R u94 Z690 94),Z4130,(R u94 Z690 94),(R u94 Z690 94)⟩,(R u37 (R u1 Z1666 1) 37),Z2537,Z3615⟩,⟨(R Z887 u22 22),(R u37 Z1910 37),(R u37 Z2710 37),Z3874⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3989,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1172 71),(R Z2219 u123 123),(R u121 Z2940 121)⟩,⟨⟨Z525,Z4072,Z525,Z525⟩,Z1499,Z2371,Z3339⟩,⟨⟨(R u71 Z748 71),Z4146,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1750,(R Z2592 u122 122),Z3689⟩,⟨(R u90 Z910 90),(R u37 (R u7 Z1974 7) 37),(R Z2776 u22 22),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3938,(R u1 Z42 1),(R u1 Z42 1)⟩,Z970,Z2058,Z2813⟩,⟨⟨(R u71 Z368 71),(R Z4011 u22 22),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1229,Z2256,Z3105⟩,⟨⟨Z572,Z4100,Z572,Z572⟩,Z1559,Z2430,Z3452⟩,⟨⟨Z798,Z4167,Z798,Z798⟩,Z1842,Z2653,Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3956,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1012,Z2138,(R u64 Z2873 64)⟩,⟨⟨Z451,Z4044,Z451,Z451⟩,(R u94 (R u90 Z1331 90) 94),Z2274,(R u64 Z3214 64)⟩,⟨⟨Z605,Z4117,Z605,Z605⟩,Z1603,Z2488,Z3572⟩,⟨(R u1 Z830 1),(R u37 (R Z1888 u5 5) 37),Z2684,Z3825⟩⟩,⟨⟨⟨Z188,Z3975,Z188,Z188⟩,(R u94 Z1116 94),(R Z2168 u122 122),(R u57 Z2917 57)⟩,⟨⟨(R u90 Z486 90),Z4060,(R u90 Z486 90),(R u90 Z486 90)⟩,(R (R Z1391 u92 92) u123 123),Z2342,(R u64 Z3279 64)⟩,⟨⟨Z700,Z4134,Z700,Z700⟩,(R u101 (R u65 Z1692 65) 101),Z2560,Z3644⟩,⟨(R u90 Z895 90),(R u101 Z1933 101),(R u101 Z2732 101),Z3881⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3993,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1187,Z2223,(R u121 Z2944 121)⟩,⟨⟨Z535,(R Z4076 u60 60),Z535,Z535⟩,(R u94 (R u90 Z1532 90) 94),Z2379,Z3382⟩,⟨⟨Z759,(R Z4150 u60 60),Z759,Z759⟩,Z1754,Z2616,Z3712⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),Z2786,Z3919⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2374563 ok2374563)
