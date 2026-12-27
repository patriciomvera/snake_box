import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s2480834 : Store4 := (node (node (node (node (node (lf 1204357) (lf 7449600047) (lf 1810525) (lf 109961363914776)) (node (lf 117110136283283) (lf 9076653869361651826838) (lf 9003074083391570215076) (lf 116561118134336)) (node (lf 6375612447) (lf 125907840344261) (lf 17248936169) (lf 6375612447)) (node (lf 1368103) (lf 5906276372) (lf 8188166236) (lf 1368103))) (node (node (lf 40134926082057) (lf 35737416572945) (lf 140202833862875) (lf 123156577386536)) (node (lf 118207768879251) (lf 9224227823600260169882) (lf 9076870067985174806694) (lf 125357748158536)) (node (lf 35736342700049) (lf 48383880929288) (lf 2056437) (lf 35736342700049)) (node (lf 1035927981531660455) (lf 122610110881991) (lf 9445881521099197104318) (lf 1035927981531660455))) (node (node (lf 9731940485) (lf 1466419) (lf 141302345490653) (lf 100067638165556)) (node (lf 88520954929301) (lf 69823350956087) (lf 15638241481) (lf 139653278580836)) (node (lf 106113677861009) (lf 14027432133) (lf 16443547829) (lf 106113677861009)) (node (lf 128104447385737) (lf 5973401673) (lf 3211535) (lf 128104447385737))) (node (node (lf 14026940553) (lf 29140480991253) (lf 15772475619) (lf 117659958689846)) (node (lf 14698373275) (lf 140200551866527) (lf 15906676909) (lf 14698373275)) (node (lf 95119098552483) (lf 14027432081) (lf 17114783927) (lf 95119098552483)) (node (lf 1053937981860438178) (lf 123709622493385) (lf 3277151) (lf 1053937981860438178)))) (node (node (node (lf 9463472261) (lf 16040468655) (lf 14832853205) (lf 125354526933016)) (node (lf 99516071190661) (lf 106115288719529) (lf 64878568865895) (lf 126456722931776)) (node (lf 10805829787) (lf 125907571875973) (lf 17248886961) (lf 10805829787)) (node (lf 1324114369164197927) (lf 121510330671253) (lf 572024230805094494) (lf 1324114369164197927))) (node (node (lf 110510650499205) (lf 106114751783081) (lf 140202699612375) (lf 98967589650476)) (node (lf 100615985488019) (lf 1532077) (lf 7047274569) (lf 123159530176596)) (node (lf 10805829785) (lf 119310502125765) (lf 2056439) (lf 10805829785)) (node (lf 22542605918217) (lf 8191327264458147414166) (lf 17249067201) (lf 22542605918217))) (node (node (lf 1302673) (lf 1378133375436881971) (lf 141302345474209) (lf 109963242962996)) (node (lf 119307817394327) (lf 96114251522628260181950494) (lf 1049465172316979368) (lf 119307817394327)) (node (lf 11208532131) (lf 13758931085) (lf 1040503) (lf 11208532131)) (node (lf 8560118005452542083208) (lf 5973385289) (lf 3326223) (lf 8560118005452542083208))) (node (node (lf 7674638256168252833928) (lf 3557064724) (lf 1876069) (lf 139650191573046)) (node (lf 981886983952621714) (lf 9371810785588751483038) (lf 1957999) (lf 981886983952621714)) (node (lf 125906229436579) (lf 15101206673) (lf 2056315) (lf 125906229436579)) (node (lf 59926672416811) (lf 1008925627905638600) (lf 3309935) (lf 59926672416811)))) (node (node (node (lf 10000375941) (lf 12819226791) (lf 14832804045) (lf 98967321215016)) (node (lf 14295408773) (lf 101716973658265) (lf 64878568857638) (lf 1753174)) (node (lf 12819095707) (lf 1026932878649892996) (lf 1153052362329948336) (lf 12819095707)) (node (lf 100617059377319) (lf 9002984002601856041108) (lf 140204578824415) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 11879686313) (lf 1144036915530088606) (lf 1409068)) (node (lf 963857191877664914) (lf 105565599989932) (lf 57731139051561) (lf 123159664394326)) (node (lf 123705863954585) (lf 8560262142083443769540) (lf 2056419) (lf 123705863954585)) (node (lf 468400752277356552) (lf 9076798001593970114710) (lf 3350935) (lf 468400752277356552))) (node (node (lf 2214731785) (lf 12148170899) (lf 8302034753247350751392) (lf 125356405981236)) (node (lf 7969714099905612644488) (lf 106115691372703) (lf 16040943787) (lf 7969714099905612644488)) (node (lf 11476983971) (lf 53331750363153) (lf 8523800679) (lf 11476983971)) (node (lf 163831125229611) (lf 6510288921) (lf 3195179) (lf 163831125229611))) (node (node (lf 7748434236364146507923) (lf 531458844581576726) (lf 6980149284) (lf 116560715481146)) (node (lf 1220749) (lf 4362584096) (lf 17114718443) (lf 1220749)) (node (lf 99517145063557) (lf 14295916691) (lf 17114816747) (lf 99517145063557)) (node (lf 8707655931444491223180) (lf 14967087323) (lf 3219847) (lf 8707655931444491223180)))) (node (node (node (lf 13221666949) (lf 35737416622125) (lf 69825364418591) (lf 1376296)) (node (lf 47830836387863) (lf 864792845361676440) (lf 9076870068535266394278) (lf 2080894)) (node (lf 14966841503) (lf 15436677319) (lf 974899) (lf 14966841503)) (node (lf 127005875298467) (lf 64877494992983) (lf 140203773386943) (lf 127005875298467))) (node (node (lf 756688309946753156) (lf 12953460905) (lf 436900846807679008) (lf 123156845821996)) (node (lf 13745439023113) (lf 35738356244511) (lf 128108608659625) (lf 125359358771296)) (node (lf 15100813465) (lf 8560262142083443753096) (lf 1859763) (lf 15100813465)) (node (lf 97318121824393) (lf 5973401685) (lf 3326217) (lf 97318121824393))) (node (node (lf 5436219409) (lf 12550824099) (lf 9445746396616225063072) (lf 105565330604086)) (node (lf 7969822190145161560200) (lf 105015911309487) (lf 15906726117) (lf 7969822190145161560200)) (node (lf 29140078370853) (lf 14027432137) (lf 7986798647) (lf 29140078370853)) (node (lf 129205167038635) (lf 119311441764505) (lf 3277119) (lf 129205167038635))) (node (node (lf 99516071190675) (lf 7010591510958326464662) (lf 9003074085041039229124) (lf 126456320278586)) (node (lf 990879889287708812) (lf 141300197744817) (lf 140203773485287) (lf 990879889287708812)) (node (lf 125905692565637) (lf 1744981) (lf 16846119099) (lf 125905692565637)) (node (lf 7449485359) (lf 14967070875) (lf 100065759117336) (lf 7449485359))))) (node (node (node (node (lf 1335429) (lf 11879702699) (lf 6510321749) (lf 116558433779736)) (node (lf 10268876933) (lf 9076653868811560468630) (lf 9003074085041038983332) (lf 117660629778496)) (node (lf 4228112407) (lf 112713432342661) (lf 16040927441) (lf 4228112407)) (node (lf 56628003282983) (lf 119311307530437) (lf 884828) (lf 56628003282983))) (node (node (lf 1188972293469110281) (lf 11215841098488869093392) (lf 140202833862871) (lf 125355600674856)) (node (lf 100615985504407) (lf 12953542837) (lf 1908841) (lf 126457259802696)) (node (lf 53330676293657) (lf 57180510822408) (lf 2007267) (lf 53330676293657)) (node (lf 1035927981531652258) (lf 119311441649815) (lf 9445881518900173848766) (lf 1035927981531652258))) (node (node (lf 11611021453) (lf 3691421747) (lf 123710025212065) (lf 102266661453876)) (node (lf 84122774184073) (lf 69823350956079) (lf 15638241449) (lf 139653412798566)) (node (lf 123705863905425) (lf 15906513101) (lf 16443416757) (lf 123705863905425)) (node (lf 6789194545579406164104) (lf 5973401625) (lf 3244303) (lf 6789194545579406164104))) (node (node (lf 11879587985) (lf 3557179428) (lf 15504007331) (lf 123157516910646)) (node (lf 102815008776339) (lf 140200551833775) (lf 15906480301) (lf 102815008776339)) (node (lf 99517145063587) (lf 15101206729) (lf 16577781975) (lf 99517145063587)) (node (lf 1053944579064430763) (lf 123709622493337) (lf 3318163) (lf 1053944579064430763)))) (node (node (node (lf 10000343173) (lf 11745452199) (lf 123709890928845) (lf 126454038577176)) (node (lf 117108257235077) (lf 106115288719513) (lf 531485236149411878) (lf 139650862661696)) (node (lf 10805829783) (lf 125908377247941) (lf 1153052362330144976) (lf 10805829783)) (node (lf 96218610196643) (lf 9003002018649834406084) (lf 572024230805094462) (lf 96218610196643))) (node (node (lf 92919001325701) (lf 11879702697) (lf 140202699579551) (lf 100067101294636)) (node (lf 118209782145171) (lf 1581237) (lf 7047274537) (lf 125358553464916)) (node (lf 12953329823) (lf 110514274869385) (lf 2023651) (lf 12953329823)) (node (lf 216195324652584968) (lf 9076798002144061571222) (lf 141304358772929) (lf 216195324652584968))) (node (node (lf 1433745) (lf 12282405043) (lf 141302345441489) (lf 116560312827956)) (node (lf 119307280507017) (lf 106115691405495) (lf 16040960235) (lf 119307280507017)) (node (lf 11476967587) (lf 15906611405) (lf 974951) (lf 11476967587)) (node (lf 8560118009301034123400) (lf 48933972287513) (lf 3178785) (lf 8560118009301034123400))) (node (node (lf 10134659219) (lf 9002839869819446395028) (lf 59930430971941) (lf 105565599039546)) (node (lf 1269909) (lf 9371810785588483047582) (lf 69826438291503) (lf 1269909)) (node (lf 99517413531813) (lf 1008921229187940496) (lf 1040507) (lf 99517413531813)) (node (lf 216197523944275980) (lf 977398781112287384) (lf 3342703) (lf 216197523944275980)))) (node (node (node (lf 11074117765) (lf 16040452263) (lf 1826911) (lf 100066832859176)) (node (lf 14295670933) (lf 106115288604825) (lf 131407277777063) (lf 1835104)) (node (lf 14966579355) (lf 1026937276964839556) (lf 1153052362061512880) (lf 14966579355)) (node (lf 127005338443943) (lf 9003002017000365523092) (lf 140204578824383) (lf 127005338443943))) (node (node (lf 110511187435657) (lf 12953460909) (lf 1843297) (lf 109962706092076)) (node (lf 963870386419851410) (lf 1564735) (lf 7047028777) (lf 125358687682646)) (node (lf 123708011454623) (lf 8560226109437932765320) (lf 2056403) (lf 123708011454623)) (node (lf 97318121824421) (lf 1777753) (lf 3211529) (lf 97318121824421))) (node (node (lf 5435957257) (lf 12550856883) (lf 9445746397716005191840) (lf 126455917625396)) (node (lf 7969822190145161576596) (lf 140200686117047) (lf 9224444023324234498218) (lf 7969822190145161576596)) (node (lf 12013854883) (lf 184723389874192) (lf 8523800663) (lf 12013854883)) (node (lf 96218878664867) (lf 5973286937) (lf 3178801) (lf 96218878664867))) (node (node (lf 1220629) (lf 100617327796375) (lf 59380608049188) (lf 117660227125306)) (node (lf 14832279693) (lf 4362469408) (lf 17114718439) (lf 14832279693)) (node (lf 125906229469349) (lf 14698602707) (lf 17114816731) (lf 125906229469349)) (node (lf 3288719403) (lf 14832853203) (lf 92369177608216) (lf 3288719403)))) (node (node (node (lf 13221798021) (lf 35737416622121) (lf 1576312652513853470) (lf 109962437656616)) (node (lf 47832447000599) (lf 1531963) (lf 8781695141208057757862) (lf 116561655005256)) (node (lf 1318945) (lf 15436792007) (lf 1007667) (lf 1318945)) (node (lf 127005875364007) (lf 531476438982516758) (lf 9445881521099734106334) (lf 127005875364007))) (node (node (lf 900803498022609028) (lf 11879653521) (lf 436899747296051232) (lf 125355869110316)) (node (lf 48930482233367) (lf 69823350956091) (lf 15638257865) (lf 126458870415456)) (node (lf 12953329809) (lf 1794253) (lf 1728691) (lf 12953329809)) (node (lf 101716168335497) (lf 48934106603545) (lf 3178765) (lf 101716168335497))) (node (node (lf 9731940489) (lf 12550824083) (lf 15504023779) (lf 1490998)) (node (lf 10671579283) (lf 105015911309471) (lf 15906726061) (lf 10671579283)) (node (lf 55528357437477) (lf 114912724066449) (lf 7986667575) (lf 55528357437477)) (node (lf 129204361715875) (lf 123709622509769) (lf 3350935) (lf 129204361715875))) (node (node (lf 117108257235091) (lf 9076653869361651925158) (lf 9003074085041039229092) (lf 139650460008506)) (node (lf 2214846491) (lf 17248559281) (lf 140203773485231) (lf 2214846491)) (node (lf 125906229436549) (lf 51133264076821) (lf 8255283293) (lf 125906229436549)) (node (lf 4228243499) (lf 14698569883) (lf 102264782405656) (lf 4228243499))))) (node (node (node (node (lf 1335443) (lf 11879702695) (lf 123709890978005) (lf 117657945423896)) (node (lf 12147957909) (lf 101717107974313) (lf 1892455) (lf 123158187999296)) (node (lf 6375596055) (lf 125908377215173) (lf 16040927409) (lf 6375596055)) (node (lf 56628540153895) (lf 121510330785989) (lf 2089087) (lf 56628540153895))) (node (node (lf 1188989885655154697) (lf 97318524526761) (lf 123710025162911) (lf 126455112319016)) (node (lf 118208171548823) (lf 1581243) (lf 7047274597) (lf 139651399532616)) (node (lf 53330676293649) (lf 468422745127460872) (lf 2007251) (lf 53330676293649)) (node (lf 1384489) (lf 122609976533143) (lf 9408965512754617893054) (lf 1384489))) (node (node (lf 13758505101) (lf 3959857203) (lf 123710025179345) (lf 105565196386356)) (node (lf 119307280507029) (lf 69823350956063) (lf 128108474212521) (lf 119307280507029)) (node (lf 123708011454617) (lf 14832738501) (lf 134705476960436) (lf 123708011454617)) (node (lf 8560118009301034123428) (lf 53332287332425) (lf 3260687) (lf 8560118009301034123428))) (node (node (lf 14027071633) (lf 3557179412) (lf 15772442787) (lf 125356540198966)) (node (lf 120407194820755) (lf 140200551833759) (lf 130307497500845) (lf 120407194820755)) (node (lf 125905424130211) (lf 123709085524113) (lf 16577781943) (lf 125905424130211)) (node (lf 1053944579064422562) (lf 119311307448473) (lf 3342687) (lf 1053944579064422562)))) (node (node (node (lf 11074084997) (lf 12819226795) (lf 15101305045) (lf 139648178307096)) (node (lf 117110136316053) (lf 101717107875993) (lf 64878166204454) (lf 1638472)) (node (lf 12819112095) (lf 125908377182341) (lf 1153052362330144944) (lf 12819112095)) (node (lf 100616656707747) (lf 8117540287063797563540) (lf 572024230804963390) (lf 100616656707747))) (node (node (lf 110511187370117) (lf 12953460911) (lf 1008928926708973726) (lf 102266124582956)) (node (lf 118209782210711) (lf 1581229) (lf 7047258185) (lf 126458065109076)) (node (lf 15100813471) (lf 119310502125705) (lf 2023635) (lf 15100813471)) (node (lf 468400752277372964) (lf 9076770979996205891734) (lf 17248821441) (lf 468400752277372964))) (node (node (lf 1433759) (lf 12550840499) (lf 123709622460577) (lf 117659824472116)) (node (lf 101715094446217) (lf 140200686117051) (lf 15906726115) (lf 101715094446217)) (node (lf 12013838499) (lf 14832738445) (lf 974935) (lf 12013838499)) (node (lf 8560118009301034107016) (lf 5973385241) (lf 3277089) (lf 8560118009301034107016))) (node (node (lf 12013723795) (lf 1499191) (lf 7248609381) (lf 1523770)) (node (lf 1810587) (lf 1581121) (lf 201219084509230) (lf 1810587)) (node (lf 95119098552453) (lf 14430150867) (lf 1007675) (lf 95119098552453)) (node (lf 11879686315) (lf 1008925627905540248) (lf 3252619) (lf 11879686315)))) (node (node (node (lf 13221601413) (lf 16040583343) (lf 69825498701911) (lf 102265856147496)) (node (lf 117110136283269) (lf 864792845495992488) (lf 131407143297191) (lf 1867876)) (node (lf 12819095703) (lf 127008023060679) (lf 1153051262549885104) (lf 12819095703)) (node (lf 127005875314855) (lf 9003002018649834291348) (lf 140204578693311) (lf 127005875314855))) (node (node (lf 110512261177481) (lf 11879686289) (lf 53332690051105) (lf 116559775957036)) (node (lf 1253401) (lf 35738356244535) (lf 15638257893) (lf 126458199326806)) (node (lf 10805780625) (lf 8560262138234951729288) (lf 2056371) (lf 10805780625)) (node (lf 92919941079177) (lf 53332287348821) (lf 3227913) (lf 92919941079177))) (node (node (lf 3288604689) (lf 12282388643) (lf 9445746397716005126304) (lf 139650057355316)) (node (lf 7969822186296669536392) (lf 140200686117039) (lf 1941613) (lf 7969822186296669536392)) (node (lf 8338730055520019054755) (lf 184724396580880) (lf 8523800631) (lf 8338730055520019054755)) (node (lf 129204361732267) (lf 123709622509781) (lf 3260721) (lf 129204361732267))) (node (node (lf 46732801155093) (lf 105015642742935) (lf 130307497681093) (lf 123157785346106)) (node (lf 1810581) (lf 12953575601) (lf 16040911023) (lf 1810581)) (node (lf 125905424130181) (lf 14430134419) (lf 17114816699) (lf 125905424130181)) (node (lf 3288719399) (lf 14967070931) (lf 94568200896536) (lf 3288719399)))) (node (node (node (lf 1122313) (lf 35737416605737) (lf 1576329145188270110) (lf 116559507521576)) (node (lf 87421443301523) (lf 549473243359494186) (lf 9076843046387410583718) (lf 117661166649416)) (node (lf 35736342749209) (lf 1646665) (lf 8188248114) (lf 35736342749209)) (node (lf 819750800968704162) (lf 64877092331542) (lf 9445881521099734106302) (lf 819750800968704162))) (node (node (lf 900812294115631236) (lf 12953460881) (lf 123710025212121) (lf 126455380754476)) (node (lf 18143619751945) (lf 35738356211759) (lf 15638257833) (lf 139653010145376)) (node (lf 15100813457) (lf 1925325) (lf 9224480056518695862450) (lf 15100813457)) (node (lf 128105521160359) (lf 6510288983) (lf 3195149) (lf 128105521160359))) (node (node (lf 10805715081) (lf 6863008549520194945170) (lf 15772459235) (lf 109963377180726)) (node (lf 12550627475) (lf 140200551866551) (lf 130307900350637) (lf 12550627475)) (node (lf 55528894308389) (lf 15101206733) (lf 17114783975) (lf 55528894308389)) (node (lf 129205167022243) (lf 123709622509721) (lf 3178833) (lf 129205167022243))) (node (node (lf 12147925139) (lf 9076653869361651925142) (lf 8707908163813707907236) (lf 1572928)) (node (lf 2214846487) (lf 9445602264933327044768) (lf 140203773452463) (lf 2214846487)) (node (lf 6641602578041397330052) (lf 6174736469) (lf 999532) (lf 6641602578041397330052)) (node (lf 4228243495) (lf 16846119067) (lf 105563317338136) (lf 4228243495))))) (node (node (node (node (lf 10872832132) (lf 12819243183) (lf 15101305051) (lf 123155503644696)) (node (lf 14295441557) (lf 101717107974297) (lf 61029942616103) (lf 125357211287616)) (node (lf 6375858207) (lf 117111478853765) (lf 17248886993) (lf 6375858207)) (node (lf 1324087980348211239) (lf 119311307415701) (lf 69826438225983) (lf 1324087980348211239))) (node (node (lf 92918464454789) (lf 11879702701) (lf 140202833862815) (lf 139649252048936)) (node (lf 118209782161559) (lf 1532085) (lf 57731273498697) (lf 117661971955796)) (node (lf 10625756950164884619280) (lf 468422745127460872) (lf 2007219) (lf 10625756950164884619280)) (node (lf 26940786663461) (lf 9076798002144061571270) (lf 17249067233) (lf 26940786663461))) (node (node (lf 148437157003280) (lf 3959873587) (lf 123709890961617) (lf 1474612)) (node (lf 88520954929289) (lf 69823216705591) (lf 15638012073) (lf 88520954929289)) (node (lf 123708011454609) (lf 15906480325) (lf 2023543) (lf 123708011454609)) (node (lf 8560081976655523119240) (lf 6510288981) (lf 3293455) (lf 8560081976655523119240))) (node (node (lf 14027202705) (lf 29140413874196) (lf 1053968771944571042) (lf 126456051843126)) (node (lf 120409073868947) (lf 7084410014100092207262) (lf 1067481769849749676) (lf 120409073868947)) (node (lf 125905692565667) (lf 14027399313) (lf 16577650871) (lf 125905692565667)) (node (lf 1417261) (lf 123709622395033) (lf 3285391) (lf 1417261)))) (node (node (node (lf 13221568645) (lf 16040452267) (lf 15101305037) (lf 94569274638376)) (node (lf 12147925125) (lf 106115288703145) (lf 531485236149411878) (lf 1736788)) (node (lf 14966595743) (lf 954875284611965060) (lf 1071986469257216176) (lf 14966595743)) (node (lf 127004935774371) (lf 9003002018649834406036) (lf 141304358985919) (lf 127004935774371))) (node (node (lf 110512261111941) (lf 97318390276241) (lf 1144037465621479582) (lf 105564659515436)) (node (lf 819742003801809042) (lf 1482925) (lf 7047258153) (lf 139652204838996)) (node (lf 106113677910169) (lf 128107668971721) (lf 2023603) (lf 106113677910169)) (node (lf 468400752277372936) (lf 9076798002144061472918) (lf 141304291655872) (lf 468400752277372936))) (node (node (lf 11678236816) (lf 12148170915) (lf 9445746397716005191888) (lf 123157382692916)) (node (lf 6789122479188201341064) (lf 106115691372719) (lf 16846282987) (lf 6789122479188201341064)) (node (lf 15235063971) (lf 1712209) (lf 974903) (lf 15235063971)) (node (lf 1400875) (lf 6510288969) (lf 3309863) (lf 1400875))) (node (node (lf 14161207443) (lf 531458844581576742) (lf 59380608049188) (lf 109963645616186)) (node (lf 1810593) (lf 4362584112) (lf 16040943847) (lf 1810593)) (node (lf 125905692598437) (lf 14698586323) (lf 8523833403) (lf 125905692598437)) (node (lf 11611234445) (lf 1008925627771322520) (lf 3187075) (lf 11611234445)))) (node (node (node (lf 11074183301) (lf 1450033) (lf 53332690001951) (lf 105564391079976)) (node (lf 1237015) (lf 864792845495992472) (lf 9076870068535266394310) (lf 1884262)) (node (lf 14966579351) (lf 14362935495) (lf 1007735) (lf 14966579351)) (node (lf 100617059360931) (lf 1761367) (lf 140204310257855) (lf 100617059360931))) (node (node (lf 110512261243017) (lf 106114751733905) (lf 436900847076180000) (lf 117659287601196)) (node (lf 18143619768341) (lf 35738356244527) (lf 128108608659657) (lf 139652339056726)) (node (lf 12953329817) (lf 8560262142083443769480) (lf 1859795) (lf 12953329817)) (node (lf 128104447402149) (lf 48934106603593) (lf 3293449) (lf 128104447402149))) (node (node (lf 5436088337) (lf 12282388627) (lf 9445746397715736690848) (lf 102266795671606)) (node (lf 7969822190145161576584) (lf 140200686117023) (lf 7315693613) (lf 7969822190145161576584)) (node (lf 1351717) (lf 123709085556937) (lf 7986798679) (lf 1351717)) (node (lf 129204227498147) (lf 119311441764553) (lf 3277107) (lf 129204227498147))) (node (node (lf 10268876947) (lf 135802505322647) (lf 130307497435301) (lf 125356808634426)) (node (lf 1810573) (lf 17248559295) (lf 17114718383) (lf 1810573)) (node (lf 125906229502117) (lf 14698569875) (lf 16846250171) (lf 125906229502117)) (node (lf 4228259887) (lf 16846151899) (lf 98966247473176) (lf 4228259887)))) (node (node (node (lf 40134926016521) (lf 35737416605713) (lf 123710025195735) (lf 117659019165736)) (node (lf 100615582834835) (lf 549473243359494170) (lf 9076870068535266164902) (lf 123158724870216)) (node (lf 53330676293663) (lf 57180510879817) (lf 2023669) (lf 53330676293663)) (node (lf 1035923583082487970) (lf 531476438982516758) (lf 9445881521099733975230) (lf 1035923583082487970))) (node (node (lf 17985306637) (lf 7084346957107568115856) (lf 123710025212113) (lf 139649520484396)) (node (lf 396334361072533512) (lf 35738356211743) (lf 128108608430249) (lf 126459138850916)) (node (lf 15101075617) (lf 15705260236) (lf 16443547861) (lf 15101075617)) (node (lf 128104984289445) (lf 53332287348761) (lf 3162383) (lf 128104984289445))) (node (node (lf 11879456905) (lf 1482805) (lf 15369789603) (lf 116560447045686)) (node (lf 14698111123) (lf 140200551866543) (lf 15906676941) (lf 14698111123)) (node (lf 55528894341157) (lf 123709085556881) (lf 17114783959) (lf 55528894341157)) (node (lf 837765199746654370) (lf 119311441666201) (lf 3293521) (lf 837765199746654370))) (node (node (lf 14295408787) (lf 9076626847213796245654) (lf 9003056068993060733092) (lf 109964048269376)) (node (lf 4228128799) (lf 117111747322053) (lf 16040960177) (lf 4228128799)) (node (lf 8412526040113556504708) (lf 50583441154068) (lf 999516) (lf 8412526040113556504708)) (node (lf 7449468967) (lf 9224371956933029675162) (lf 1245208) (lf 7449468967))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aa2362c3050715 0x1812363c6a7077a 0x1a7a364c3bd07a2 0x1a72365c6b10782) (w 0x1b2e36583bd079e 0x156c04d83bf0739 0x12f40ca81ca877f 0x58c0b880068d9b)) (q (w 0x4f4096804e8d9f 0x1b4e2b9833e8da3 0x17bc2e946d58ae2 0x174e02382230b7e) (w 0x144a36bc56d0af9 0x15f236cc3690476 0x25c13846db89aa 0x1b7e12182648dbb))) (q (q (w 0x119a370c24504c5 0x56c2374467829e 0x1b961bb853c8dc7 0xbc2373c36908a9) (w 0x91413246e98246 0x1bb60ae82628dd7 0x11ea377c4e108f5 0xbba0bbc4e102ee)) (q (w 0x1bc614e857d03d2 0x13a379c18504dd 0x68a37ac133028e 0x57c13146f782a2) (w 0x1bee0ac82628df3 0x172237ec2ad0c65 0x160a2d8c0470b62 0x1bfe26a85c98802)))) (q (q (q (w 0x19ba380c4c30d41 0x12ac3514703854e 0x1c1e15786328e0b 0x1c2603d8371071d) (w 0xcfa385c36d074d 0x1c3e207870d880e 0x1a388c36d0755 0x104c2c4471384ae)) (q (w 0x116c25c84988e2b 0x1c661b683ac8e2f 0x11fa38dc2c105dd 0x144a1c1c5370706) (w 0x514310471d8472 0x1c0430d471f8c2e 0x1c861b880708e03 0xcda391c07b000d))) (q (q (w 0x17c42e8472586c6 0xf9403d80d48ba3 0x1ca62af83aa8e4f 0xe42395c3b90701) (w 0x14fc29b845f0e46 0xcd41a083128e47 0xdbc1c7472d866e 0x72c0a4817e8e5f)) (q (w 0x8a4027417f839a 0x8a40c881ca8e63 0x1cd616782788e67 0x81c39bc10d009d) (w 0x63412a82788e73 0x14be29782808e77 0x1cd60c88735059e 0x1cf616985610b39))))) (q (q (q (q (w 0x9fa39fc4a508e1 0x11fa3a0c18d04aa 0x15fa3a1c53f060a 0x63400347458ada) (w 0x1d2626b857c8e8f 0x158c1d6474b8ad6 0x6540e4474d862a 0x182c18a86048e9f)) (q (w 0x9f23a8c54b0a9a 0x7323a9c56105ca 0x11e23aac16b0462 0x5940e4475788b6) (w 0x1d6e0c8804e8eb3 0x9f23aec18d04fd 0x5240e642cb8596 0xb5c027475f8396))) (q (q (w 0xf9c22c476185aa 0xd5c22c476386c6 0x1d9629b838e86af 0x9e20e8c1d103d5) (w 0x16323b3c19105b2 0x4e40684769882a 0x1db629983aa8ed7 0x167a3b7c2550e25)) (q (w 0x11423b8c4230abe 0x158413e477386c6 0x1dde0b9826a8eeb 0x11e23bcc45f08f5) (w 0x10041c9477b860a 0x1dfe28d857e8efb 0x144a3b5c3e70ed5 0xa723c0c4f70456)))) (q (q (q (w 0x16c01d47838ade 0x7140e3828d0012 0x1d41e583808f0b 0xc8c029831e8797) (w 0x44c1fc842e80a7 0x6a60d481868227 0xc543a685370939 0x1e1e2b5857c87f3)) (q (w 0x1e2618d84bf062d 0x1e2e05383150759 0x8b611e822d009d 0x125c3c6c5310b39) (w 0xb418383348f1f 0x1e4e04583908f23 0x11e23cac1950939 0x13a3cbc4d908ba))) (q (q (w 0x46c17847998456 0x1e76051804e8f37 0x107c3cfc373074d 0x13bc23084968f43) (w 0xb5c21385a28f47 0x13cc2ae8513045a 0x1e9e05283aa8f4b 0x125c2cd8423062d)) (q (w 0x1ea6279855d0daa 0x14fc0ba830d08fd 0xe3c22083aa8f57 0x1eb61b6807b0142) (w 0x116c18284b708fd 0x1ec6185838a8f5f 0x1ece0878063009d 0x17623dac1750391)))))) (q (q (q (q (q (w 0x11c16485c50bce 0x8dc14982fc8f6f 0x156437947b98282 0xc5425b849c8de7) (w 0x9fa3ddc45b0ac6 0x3c18747bd814e 0x72423d847f068e 0x1bea187c7ab02ea)) (q (w 0x60424647bf848a 0x1f0e0c6827a8f83 0x99a063c0c70385 0x55c37047c580ea) (w 0x1f2603a83808f8f 0x9f23e5c4b908f5 0x1b0a3e6c0a7051a 0xacc13d46c38a96))) (q (q (w 0x1f46053827c8f9f 0x19a23e9c0a70759 0x2ac13f46698a9e 0x1f5e25a847a8fab) (w 0x11e23ecc21d0361 0x9ea3edc3010982 0xd041c547dd832a 0x1f7e299852108b2)) (q (w 0x11a3f0c21d05e5 0x156c13845c18b82 0x90c13147e38136 0x1f9e01b83348fcb) (w 0xe523f4c51b0b01 0xe421c6c38d0a4a 0xe562a1826b0a76 0x9fc13e82110e6d)))) (q (q (q (w 0x1fae1a883248e6f 0x1fb61b683d7071d 0x160a3f7c1810505 0xdb41f647f189aa) (w 0x10ba3f9c393071a 0x1fd61d683af06e6 0x125a39ac2890e69 0x16d23fbc55d09e6)) (q (w 0x25c1ce45b58bda 0x1fe601b81ca8bdb 0x16323fdc1f504dd 0x148c3ca47fd8ad6) (w 0x1dfc13247958a3e 0x200601a81ca8fff 0x13d424c48038476 0x201628f85230326))) (q (q (w 0xeaa0f0c4d103c1 0xdfa268c0970826 0x1004403c3cd00ea 0x202e11c82fc9013) (w 0x15fa406c45b0fed 0x1464132480f8ad6 0x1ed601787b49023 0x28c2cf83f10859)) (q (w 0x9ec1408535014e 0x3d4067442d8ac2 0x28c09782fd0372 0x1ee42168191009e) (w 0x202a216c29305a6 0x33a409c293026e 0x13c01880f50dba 0x204c15982d505ae))))) (q (q (q (q (w 0x10b4331854f0486 0x10b609b85a90526 0x188415287bf0ce9 0x20243428607085a) (w 0x1b763bf86fa885b 0x11f2409c77f04c5 0xdf223ec4830a46 0x10b6200842d078e)) (q (w 0x11ec21f851f0b35 0x130c26c845d0a16 0x1f9437c81570d0e 0x13c436a82430b4e) (w 0x10b42078407067e 0x1d8417e44838cb2 0x13c438648158526 0x1b543b085a10e1b))) (q (q (w 0x169c1b4835d087e 0x206620786d4902f 0x16862d185290b41 0x130c131815f0c11) (w 0x206e278833e8b47 0xd2c386481d8696 0x90c2d185150a26 0x205c11c85a70bf2)) (q (w 0x207e01880688b47 0x168c0a280f7102a 0x169c2418239102e 0x13a241c42d1012) (w 0x205622b85a3884e 0xeac0a1853b0e6d 0xdc21180a701ae 0xf241dc867f0d06)))) (q (q (q (w 0x205e14685610766 0x208606c807306fd 0x208e17182e5009d 0x9f413d809f0e8d) (w 0xc4015876f1046 0x9f23a3c28d0ac2 0x13dc29a804f0146 0x158441185a10b3e)) (q (w 0x1b54386859a904b 0x209411d881f069a 0x10044108447087a 0xd363a3828d0ac2) (w 0xd3422181431049 0x202a1a6c817051a 0xa341a6814505a6 0x111e11b8730869b))) (q (q (w 0x1c36221842705fa 0xa2438688190b3d 0x169c1a685fd05a6 0x10b440484830ac2) (w 0x120e207833e869b 0x20642ce870d89e2 0x17ea398c5ab07e2 0x1cc42cf85750f7e)) (q (w 0x17f42f985ab05a6 0x15841a6842d1012 0x17c07a80d88e63 0x10fc21e8209102a) (w 0xbf42b0859f0b3a 0xb4c14585ab028a 0x1efc33540f59032 0xd3430b85750413))))))) (q (q (q (q (q (q (w 0x16741f8870c887b 0x3d421e85610b3e 0x82221ec42d0e62 0x3d430b843d05ba) (w 0x169c1a6842d0e62 0x5643f240f5885a 0x3d41a686170cb2 0x115c213822c8413)) (q (w 0x10f60a285ab07ce 0x1c363b084270b41 0x186a398c7610b41 0x12a431247058e0a) (w 0x195a382c7050966 0x13c43874747854a 0xda421f87308ec3 0x1c3c31184d90a16))) (q (q (w 0x1cc62d586fb0df2 0xb34285843f0b41 0x9142c0865709aa 0x1004398851b0486) (w 0x1efc3a347318b56 0x8b4288480b8c26 0x20562d5843f084e 0xb3430a856d0539)) (q (w 0x73c40a85a10566 0x15c426c845d09a6 0x73e2d586fb0e1e 0x13240e782431015) (w 0x1ea20e7c7610e62 0x12d422d87a506ba 0x56431147318b56 0x1fa4131476182be)))) (q (q (q (w 0x1d843f2866509ae 0x73e20081cf0e62 0x144c28a83f11039 0x13041f3843d08ae) (w 0x5643b085f30e3e 0x10f61b185ab0866 0x98c12182450e8d 0xd3440481cf087a)) (q (w 0x3d6216820901ea 0x73e16882cf009d 0xebc104c4e90e29 0x158c18a845b092e) (w 0x10b604b839a869b 0xe9a21ec5490d85 0x162a1f9c3f307e2 0xcfa361c2b309d2))) (q (q (w 0x144c28a834b0996 0x1c560c8827a8997 0x19ea38fc09f019d 0x28c3ad4731854a) (w 0x1cc23a3c27d04f6 0x203a398c4010e8a 0x203c39847a58802 0x203c34547318802)) (q (w 0x3d620080f50e62 0x18ba398c0a10755 0x19ac07a87a98552 0x99a3f4c4010e8a) (w 0xee41be480982ba 0xf6c3b6859e9017 0x144a3b6c55f0846 0x144240ac4bb09e6))))) (q (q (q (q (w 0x90c137481789c6 0x19ec20a86729033 0x153c330481d8cea 0xee435848218a9a) (w 0x90c3794825878e 0x1d14152862c8de7 0x18ea413c401055a 0xf34303482982ba)) (q (w 0x1524334482b878e 0x1e3e279878e8cd3 0x3422e2c5e70b89 0xc541d7482d803a) (w 0x14b41d7482f8ac6 0x209c3f443a98752 0x17bc2e540f581ea 0xf1c34f43af8b7e))) (q (q (w 0xebc02345cb8792 0x16a4279850c875f 0x209e270847c8fd3 0x14f2418c0750dbd) (w 0x574304483382a6 0xdc06c48358be6 0x20e605383a8906f 0x9f241dc0750dd5)) (q (w 0x181241ec567015a 0x173241fc3b9079a 0x1dca2e6c5d50bce 0x100c3a245d587ce) (w 0x2741bb80708bcf 0x8d4113804e86ef 0xd8c1ed844e844f 0x1bac33547738846)))) (q (q (q (w 0x210e055827c9083 0x552422c5310931 0x169c3b1484788be 0x212603a82648ec7) (w 0xdfa031c0630e71 0x19f21bfc403078e 0x17140234739855a 0x1f9e18a87e68b8b)) (q (w 0x125a425c09b0735 0x114a426c563062a 0x21462d5884f8846 0x214e16985a905f9) (w 0x1b1a0f0c20f03c1 0x82c37b46c7904a 0x1ebe29f87ae8def 0x5da402c4bd1009))) (q (q (w 0xa2439941778a82 0x1d9e12987668e67 0x1e42412c4a508dd 0x131c401479187ca) (w 0xfe62b183f89007 0x212a3efc40b0fbd 0xf8c3d6484b8776 0x1d1e14687468f5b)) (q (w 0x11a1a6c4b70699 0x16fc02345c38b86 0x11e2e380468b7f 0x16fa124c5d70491) (w 0x17c42de45bf8bde 0x16de2f185b68b7b 0x11a2e3c5e30bbd 0x176c2dc40478bc6)))))) (q (q (q (q (q (w 0x175e2ad884a8b73 0x1a2edc259000d 0x14ac24f40e781ce 0x90c138449b8936) (w 0x149c29d83928bbf 0x27407180708bc7 0x120204ec25b06e2 0x9c03440e38a7e)) (q (w 0x10f40cc8006804f 0xd2c1a383928903 0x17c629f86c48bdf 0x14f22edc25b0bb5) (w 0xc62362c53f08ba 0x212e1d483ab0ac6 0x21561e883cf0c01 0x215430383d30d3d))) (q (q (w 0x18341e986a490ab 0x21662bc83fe90af 0x1d9c42dc031009d 0x1ec04f809d019e) (w 0x1d96291876490bb 0x106c02a85b10bc9 0x1ff417882ef0202 0x3440dd80d28837)) (q (w 0xda42d384588377 0x71c06681c48bcb 0x1484299838e819b 0x1ae4257862090bf) (w 0x157427c849690c3 0x21962aa826e90c7 0xcfa433c21d05dd 0x1da2434c3ab06e6)))) (q (q (q (w 0x21ae2b787698aa6 0x14f2436c211033d 0x10bc1d3486f80de 0xaec3b44871815a) (w 0x21c41d648738ade 0x20a60ac882890e3 0x21d618084b708f1 0x12622e3c5c70b9d)) (q (w 0x4042c6487789d2 0xadc177487981fe 0xae417842b78436 0x91c32d487b823a) (w 0xaec433487d8a3a 0x1f4047800690ff 0x1fbe15987ee811f 0x1152440c12305e5))) (q (q (w 0x15341cd488386c6 0x221e1ae8454910b 0xecc415884f107d 0x22262a58488907f) (w 0x108c37388230b41 0x22361b9853c9117 0xc92447c2bb05e1 0xb4c3ba48918042)) (q (w 0x224e1e9869a8eeb 0x1b0244ac0210645 0x18e244bc6b90b4e 0x4841794899855e) (w 0xe7420d489b8442 0x152415d82f1016e 0xe0434985a70d32 0x15b415b857f0806))))) (q (q (q (q (w 0x1ff220dc67d079a 0x20ec323489d8576 0x203a450c68f113f 0x66424c48a38806) (w 0xbba452c56508c6 0x220210dc21b0586 0xabc31848a7843a 0x62427688889153)) (q (w 0x6bc02385cf0bd2 0xad41e68381017a 0x87443f886705e6 0x19f444d82b710f6) (w 0x15c42cd40bd9152 0x3ec14f418989e2 0x1a3c15580bc81f7 0xae407d82f0817b))) (q (q (w 0x228405e85fe81f7 0x1efc1568634817b 0x19b405e85fe853f 0xae62d3888a817b) (w 0x142a43dc45b02ed 0x1afc430836309e6 0x1fda430c4a30d42 0x100c2bf4889862a)) (q (w 0xda4102823e9117 0x13cc24c850b0a1a 0x1a5c11fc55d08b6 0x12bc25188610d26) (w 0x218626a84ab0966 0x226e318887f0d31 0x220c2a482090a15 0x19fc345868506c6)))) (q (q (q (w 0x12cc25188611136 0x181a104c4d50ada 0x1832430c5a71116 0x15b4430889b90fe) (w 0xacc2d048618bfa 0x18141cc88670826 0x13cc3fb8751062a 0x1d46430889b107e)) (q (w 0x137c26c8421067d 0x8fe2d3823f1106 0x1a0411f887f0d5d 0xc0419f423f8c6a) (w 0x125c3d0833109de 0x116c1b183db062a 0x153421e86a50d6e 0x15f241fc5470a92))) (q (q (w 0x15b4157841b0412 0x82615580bd0bce 0x17d415587510bf9 0x1804305845b02ee) (w 0x12bc25182090c12 0x82605e84ab0966 0x1a0411f88a70d51 0x116c0bb82ab0c6a)) (q (w 0x180c355869b0d5a 0x12cc25784a30412 0x17fa05ec0bd0956 0x2f605e868f113e) (w 0x5de26f84d9067d 0x1d3205ec0bd0cd9 0x1b8a104c0ab06ea 0x154c1cc423f89ae)))))))) (q (q (q (q (q (q (q (w 0x154c20a85888837 0xb042aa858c8bfb 0x148c29b83908dc7 0x2186211870a8ea3) (w 0x14fc182875108fd 0x8d41b088169137 0x205e0ee8154846b 0x227e2b380a70e31)) (q (w 0x2286125828704fd 0x9ec13e819b0f39 0x114a455c28b039e 0x672456c4050842) (w 0x1b4059415382a6 0x102c1ae8458915f 0xe3c00c83109163 0xce245ac38b1167))) (q (q (w 0x57423848b786c6 0xb2e12982ca9173 0xbc23ccc23b0f31 0xe4245dc2bf023e) (w 0x14ec1c748bd87ca 0x230622d849c917f 0x230e0b38179000d 0x1e4a462c01708fd)) (q (w 0x3c06a48c7860e 0xe2a007c08b0722 0x2341c748c986da 0x16fc2dd803e9197) (w 0x14ec08c883c8b77 0x23361d483ad0fea 0x342467c3450625 0x1ac05748d18656)))) (q (q (q (w 0x45e1d683a7022e 0x13cc2d3878d0941 0x2341ca478d8aba 0x234e200857e872b) (w 0x235600580170391 0xe3a248c1810921 0xbca46bc0730802 0x15fa46cc221024a)) (q (w 0x69c13148db886a 0x14b41c841a784de 0x90c0d382ee84df 0x237604d839c834f) (w 0x235c2bf48df8ab2 0x8c428648d784ca 0x2fe08d80be91c3 0x1c32471c2ab0cd5))) (q (q (w 0x141611e822d0a0a 0x14442d083690b45 0x166c08c859c8b47 0x1dea386c4f30aba) (w 0x169c2cd477b8a7e 0xc5444f48e58846 0x203625a880c913f 0x1262095c12b009d)) (q (w 0x2132473c4ef08c2 0x4aa474c4ef08c2 0x12d443d412b8276 0x1594146827a8277) (w 0x42c3cc487b832a 0x6540e580d901aa 0x42c06a48eb851a 0xa3436648ed81b2))))) (q (q (q (q (w 0xa3405180d691df 0x1d3e146874e91e3 0x23ce27e82d50b39 0x15f2455c5651155) (w 0x135c13188f58a36 0x157447948f782be 0x159c1ec871891e7 0x27c39348f9814e)) (q (w 0x13c051828091f7 0xa4c11b8229039e 0x135c0af846e8503 0x15cc2af888c91fb) (w 0x12fc18a849e911b 0x15940cf449f8ac6 0x14bc13c48ff833a 0xcb6196831684f3))) (q (q (w 0x5d4297c165000d 0x1f5612b87d49203 0x240e0e2805f0391 0x1a258c4b11171) (w 0xc0cf490584aa 0x34c00580d6920f 0x242e01e80d69213 0x243612a819904fd)) (q (w 0x243e21085730b3d 0x9f2488c0370399 0x95c0e7804f0152 0xb5427b859c9227) (w 0xe3c0408006922b 0x246618a8334922f 0xbc48dc1750399 0xb0c275858a923b)))) (q (q (q (w 0x65413f44eb8aa2 0x248629b8392923f 0x1f0a491c7ab0122 0x5b40e647c384aa) (w 0x71400681ca924b 0x644171827a924f 0x94403e826a9253 0xe3c1a2831080fb)) (q (w 0x102419f43458722 0x248c22e892b8822 0x9aa491c7ab061a 0x24b61b886cf0a76) (w 0x1672497c2ad0c55 0xdaa498c57505ba 0x1434289834300ca 0x9fc08a827a80cb))) (q (q (w 0x24d620a83989267 0x10ea49bc4a70919 0xec2092c351024a 0x12621a8c3750156) (w 0x1a21dc463031e 0xe2c1c7801900d6 0x64416c827a80d7 0xec0e4493984a6)) (q (w 0x20f4027493b9206 0xec399483d839e 0x340e2403b8096 0x1ccc0c882290076) (w 0x230625c88c08077 0x1fe048807f000d 0x23023dac4c50f69 0x10ba460c1950aca)))))) (q (q (q (q (q (w 0x11ba217c11907ea 0x100c403446f894e 0x24f6205833e900f 0xc141c8493f880a) (w 0x250e03080389283 0x2ca4a2c05d0079 0x5c4135494791da 0x11c24a5c0891293)) (q (w 0x5440cf44a7894e 0x253e1f388b6929b 0x14ac106821509a5 0x1ec04e49518a52) (w 0x218e2308862813b 0xd42474c4bb11d1 0x159c3ea43518ace 0x120624086688fab))) (q (q (w 0x1f6a442c3b91109 0x116c43a47db89be 0x205e12c881690eb 0x1f4a3ebc45b0fad) (w 0x157c47247d38ace 0x24a62b0892891cb 0x247248ac5a91229 0x15743c7491d898a)) (q (w 0x237e1db88de8f1f 0x248a01dc2890075 0xf7c3c549238a7e 0xc3e3da830e8f17) (w 0x14123dac56710e1 0x150c48b45058a12 0x1ae29b806a8a13 0x2172438c5570739)))) (q (q (q (w 0x154c49a485d851a 0x168e2d385a2922f 0x205a475c4bd11d5 0x159c3c5481788ca) (w 0x1ae291806a8f17 0x254e1498031019d 0x1dec18283e50ea1 0x14fc3a8847892ab)) (q (w 0x386070885892af 0x76426d84ef09a5 0x21de0c0887690b3 0x9f21d7c3af024d) (w 0x23cc0ce49598516 0x125c29884630e7a 0xba2479c55d0936 0x24cc13d8155041a))) (q (q (w 0x1cc61ba8730841b 0x17a24adc4d908f5 0x13cc2d04047808e 0x257626a87868bd3) (w 0x14324afc3190761 0x178a4b0c5130686 0x14d448a4963861a 0x259e1a0838c92cb)) (q (w 0x1faa432c2c710c9 0x145c2be401f803e 0xc1c04883908fd7 0x1374272833e92d3) (w 0x25ae2b5876889cb 0xe2268c4d10b19 0x154c326403980be 0x1afc0ae865292db))))) (q (q (q (q (w 0x160e20185828ca7 0x25be4998939009d 0xbba432c24710c9 0x57c41249718566) (w 0xbae2c282ea92e7 0x16924bac2b312d5 0x79c273497785ce 0x25e60ac826889cf)) (q (w 0x20924bdc3d90e15 0x100c1be497d89ae 0x260628b857e92ff 0x1f424c1c52b02a9) (w 0x27c13f47d18ace 0x92c143826a930b 0x5460a8819c930f 0x5ec4c4c371000d))) (q (q (w 0x94c3e6498b82d2 0xad417747cd8ace 0x1ed41f8806a931b 0xc541eb874d0e16) (w 0x9fa3a6c4630a6e 0x264604b898f84a6 0xcc24c9c3050719 0x1f124cac4bb06c6)) (q (w 0x17c23e2c15d0a32 0x15dc42c499787ae 0xfdc29e485988c2 0x2404187893a87ef) (w 0x641c7499988b6 0x12e44cc499b8716 0xc0c1ad83389333 0xc0c48c40298052)))) (q (q (q (w 0x13843bd402f805e 0xdb44cb435b88b6 0x1bba4cec40d1233 0x1faa377c16f08b6) (w 0x14c40b7847b09aa 0x268626a847a933f 0x1d863b088290c1d 0x20a628b851911ad)) (q (w 0x1f6246bc4f30931 0x5240ce47d982b2 0x26860ab89a09347 0x20424d2c2b305e1) (w 0x1b4422949a780ea 0x26ae403868e9353 0x10ac4d6c4f7009d 0x26be411859f0b3a))) (q (q (w 0x1a62404c5191011 0x212435749b18a92 0x26d637686b29367 0x98a4dbc3171019) (w 0x1b6c3bd46538ca6 0x26e628b84b708b6 0xe4420080730ffd 0xdb41eb87ff932e)) (q (w 0x152c18289b90d6a 0xe4a4ddc53f0a9a 0x95c003830d0122 0x26f629f865d04aa) (w 0xcfa44ac4b31129 0x1cc1c989bf8616 0x14f444685711022 0x153c2a38895137a))))))) (q (q (q (q (q (q (w 0x22361b683d10a7e 0x26dc44684011301 0x1a8a446c9bb08b6 0x152c4dd888d112a) (w 0x25a44a1488d87a2 0xf5c18a83350662 0xdb429f8305096e 0x55c26a87d69287)) (q (w 0x260613187eb12d3 0x2236349888d1361 0x22224dbc3070719 0x57434a48898976) (w 0x1ae24ddc51904c6 0x22344dd49bd8dda 0x146429f8980911b 0x223644686189303))) (q (q (w 0x212435449ab9356 0x223628c888d1356 0x12d4285834f0649 0x3401c49ab89e6) (w 0xc6a01cc7af102a 0xce41988039133a 0xf8418283630982 0x203435a40398d4e)) (q (w 0x13cc35649c1862e 0x146401c89b49387 0x113a01cc54d0b4e 0x108c1ed89c591a6) (w 0x145c2d383630072 0x14644e089b4938f 0x20a24e4c54d0a96 0x272e1b683d50a7e)))) (q (q (q (w 0x208c31a8235067d 0x16843ec85710ae6 0x13cc259802111ca 0x272c356865f0d36) (w 0x108c2d3854f0a96 0x23942908828846b 0xc644e5c4f30fb3 0x151c1b683d50e16)) (q (w 0x1bb435549cd8846 0x272411a89cd139f 0x26c405a8519138e 0x113a11ac9a7111a) (w 0x19fa4e3c35f0816 0xf543858315112a 0x108c2a586890a8e 0x208a4e4c54d0d06))) (q (q (w 0x169c227859f06ca 0xc541ed83a70a66 0x19642a586890a8e 0x153434184230a9e) (w 0x27364e4868101ea 0x8427980bf0571 0x1d407a89cd0cfe 0x1a0c32c89c90d02)) (q (w 0x22344d882350d12 0x2fe2a7854d0a96 0x108c2d383631389 0xecc05a85170072) (w 0x26c444680bf079a 0x1a8c1b689ca8073 0x26c401c869b0d3a 0xecc2a6854b111a))))) (q (q (q (q (w 0xe605f83d3079a 0x15cc41189c7067d 0x13cc47285a10ae2 0x152c31283d50b4e) (w 0x187c211854f0c26 0x22344d8854d0072 0x8d627988e4817f 0xe405f88490c39)) (q (w 0xd9c26540398a32 0x12ec47940bf847a 0xae62d4831509e6 0x14f424c873d02a5) (w 0x16a422d84f3096a 0x10043f94153922a 0x1c3a2830d0122 0x94c12b82550cf6))) (q (q (w 0x1cc4db40918a7a 0x127420488090902 0x12ec10487b50d82 0x1d341eb83151286) (w 0x2d421e86690a8e 0x15242a686b706da 0x14fc22d80908903 0x24437686c08123)) (q (w 0x19a428c85470902 0x1adc1b680b5087a 0x15f2048c5490a9a 0x145c28c826312d2) (w 0x18fa344c43d0903 0x1b0425788fd055a 0x1abc04885210d12 0x54a048c0390a92)))) (q (q (q (w 0x13e439e415386da 0x16a4279873c8d13 0x26e40a989c08e9b 0x15342a580390a8e) (w 0x2fc4d741538a7e 0x10a41b689970982 0x2fe16985a90b3e 0x99c0ac82ad0c79)) (q (w 0x104419f42678a32 0x99c03989bf0fe6 0x167c2788429017e 0x1ad416985a90e7a) (w 0x2d42a381530cce 0x153c2a6854b0072 0x208205fc53f0122 0xae401c41538e9a))) (q (q (w 0xae63a6803884cf 0x199425788fd125d 0x2442a780390572 0x97c28c8653017e) (w 0x197a05fc0bf0a96 0xe405f86ad0e9a 0x2fe048854f0a96 0x128c23c84df067d)) (q (w 0x1d14039877c8573 0x1df629985210dd6 0x16a40bb80211355 0xe415c877d0cde) (w 0x26fc2ba85210a62 0x26e41e885710ae6 0xae43be86748573 0x15c42b989bf0aea)))))) (q (q (q (q (q (w 0x19e215cc091017e 0x152c4df82b90efa 0x2fc2b985710aea 0x14644da42b98122) (w 0x1a82133c2670a9a 0x14423bec4b3095e 0x13541938233069e 0x13cc010857d0c76)) (q (w 0x19dc35087bf0b52 0x8ce3be85750a2e 0x8cc193c5190dd9 0x26f401c83d104ce) (w 0xae404880bf0a32 0x8cc19386be8467 0x19c2119c54b0572 0x2fc2ba8233053e))) (q (q (w 0x2464d380390122 0x1cf448784f9067d 0x151c41086b505a6 0x2fe2d5854d0a96) (w 0x1d5c05684930505 0xd7c1a18341009e 0x99e0a986b48467 0x1f7a14fc3db08ad)) (q (w 0x23141c842b987aa 0x95425a8007061a 0xdb41ea853d04ae 0x116c33485470a7e) (w 0x15242a686b7087a 0xf6e0cd804e8687 0x22421b2c7bb06ca 0x10941b286a50966)))) (q (q (q (w 0x19a422c8453069e 0x15242a686b7087a 0x4fc4ce840d10ae 0x1adc1ea85ad016a) (w 0x14644d985490a9a 0xd9604880390a92 0x124e20583e106ad 0x214445686c51279)) (q (w 0xb5405786f500da 0x16ac3b882d305ae 0x2be1ea84230e52 0x1282376c37307fd) (w 0x16441af831707b6 0x114c22c8357084e 0x1dc413343578a62 0x99e2a6854b0b56))) (q (q (w 0x2be32f836d015d 0xe4048826706c9 0x1bd4373804e84cf 0xb5c16a88210846) (w 0x16ac13383db85a6 0x99e01c809106ca 0x2fc39ec40b0d4d 0xb4c05740bf8a9a)) (q (w 0x99c07a80bf0ee2 0x16ac17680b50a8e 0x153c01c809106ca 0xe2c1f089c0815f) (w 0x1f6c1f540bf937e 0x151c05f813f06ae 0xe404885ab016a 0x208429985210a62))))) (q (q (q (q (w 0x15c419f854b0d6a 0x15341b280af0ae6 0x2fc07a873c817f 0x24401c82ed067e) (w 0x2bc2b985710a9a 0x26fc46440bf86ca 0x1bd422a426787aa 0x197c19f84fd0466)) (q (w 0x16ac21185a10d5a 0x1bac33c423384ce 0x8cc03a84f306af 0x14d42a7854b0a8e) (w 0x15cc2b885750a42 0x2fc21185a1015e 0xe404883650b56 0x15cc2b880910906))) (q (q (w 0x115205fc365015e 0xae41af865f01ea 0x208419f804f0dea 0x165416982d705aa) (w 0x2bc2b88573017e 0xbb41b285ab0a9e 0x22e2057c0910072 0x2bc36080bf895e)) (q (w 0x15c434442338a92 0x14140cd85a28573 0x13cc3c7878d0bde 0xc5c0a985210a66) (w 0x2024039813f0926 0x1ad435982b9067e 0x16ac2a3890f1042 0x21420a9c54d0a96)))) (q (q (q (w 0xae60a983d5027e 0x153435987c50d4d 0xd9621185e886bf 0x16ac05782b906be) (w 0xe2e04880390466 0xd7c3b8857506ae 0x8cc2a582b90b56 0xd5e01c8091015e)) (q (w 0xd5c03a838b0d59 0x8cc057854b0572 0x16ac1ed80390122 0xae601c80910466) (w 0x54e2a681530d4d 0x16842b8893d1385 0x243c0a984230ee2 0x3d42a585ab0a8e))) (q (q (w 0x13e42cd415385da 0x108c202893d0ae2 0xb4c41086670cbe 0x152c2a780f502a6) (w 0x2bc11985ab0572 0xe417685470122 0x22342d583648123 0x189430f861305a6)) (q (w 0x189c2a5854d0a9e 0xe62a480390122 0x83c4df857903c5 0x1c480815508fe) (w 0x126426780ab133e 0x12e43d5876f0a7a 0x14fc3348039032a 0xdb42a3843d08b6))))))))) (q (q (q (q (q (q (q (q (w 0x2462a4854d0d6e 0x14f2057c9a50505 0x26fc23f415386ea 0x8ce37c863c841f) (w 0x24ac1c783290725 0x126418b85230a6e 0x13cc03988e70936 0x20840ca8811097a)) (q (w 0xae64d880390a8e 0x118c003802f067d 0xe9c24e88630852 0xf5c1048315097e) (w 0x2ba017c19506da 0x151c09188290746 0x7419140af86da 0x98c0ab81c70653))) (q (q (w 0x23f431c83578462 0x2bc34f86b9095a 0x2154291853908b6 0x65401784990936) (w 0xae405a85190a8e 0x26c42798039097a 0x45c4958764805f 0xf5c4748315109a)) (q (w 0xbc32d40af86da 0xc143ff402f8a9e 0x45e29f836d07ae 0xbe2a5802f0d2d) (w 0xd7e25c845b11ad 0x1dba017c02f0cf9 0x1d321b2c195124e 0xb4c144827b0a6a)))) (q (q (q (w 0x10a419f438b832a 0xe42a3838a8747 0x98c4d0857c8717 0x166a1d3c5170a32) (w 0x258426c86d30746 0x16a411c84f30fd2 0x23f21d1c5470972 0x2bc497865d095a)) (q (w 0xe8c33284bd09e6 0xe405a85470716 0x153c15c802f1362 0x152c2a686b4815f) (w 0x130c01d812a8573 0x2d408b823910a6 0x199c14482b91362 0x152c01c802f0a9e))) (q (q (w 0xab4119403b815e 0x2bc2a5803b0d7e 0x1a3a017c519005e 0x1aa017c02f134e) (w 0x1184231833f0816 0xc541fc849d0f42 0xd5a01dc3d5097e 0x12b447e863f097a)) (q (w 0x2be0ca85190d82 0x107c095c40d04cd 0x24424c84cf1096 0x12e422d83430a7e) (w 0xec3528857015e 0x2d42a383d506da 0x1adc01c8195005e 0x14644d985490a9a))))) (q (q (q (q (w 0x1e04027403b8a92 0x2461b1870d0db2 0x242057c84511c9 0x151c24c85310b4e) (w 0x126a048c4f3097e 0xc5c119c4bd09e6 0x1aa048c09104cf 0x12644528461127e)) (q (w 0x6542a384bd07aa 0x1ca4279802f0072 0x24421183d506da 0xec01c8195005e) (w 0x12843c4849880d7 0x146442486a68123 0x12f405743438a9a 0xd5e1e68892815f))) (q (q (w 0xe401780af0685 0xe40ca84f30a8e 0x1f6201dc03b00d6 0xf54385836d092a) (w 0x1ae41084230a8e 0x1ac057c4f3015d 0xbc01c85471042 0x197a035c03b0cd2)) (q (w 0xec035854f1092 0x2124356403b8a32 0x113c20284ca80d7 0x169c26383630f32) (w 0x1c2c1d58319015a 0xe42a383d506da 0xbc21e82b90846 0xec2a5854f0cce)))) (q (q (q (w 0x146401d854b00d6 0xe603b8006805f 0xee17787ef0355 0x35403180170385) (w 0xc3a035c02b1212 0x18c067430f8972 0x9e413f836511aa 0xd0e015828d032a)) (q (w 0x3621c5c3c506f9 0xcc02743a3826a 0xce01983a2878b 0x1d621d1c6c5137d) (w 0x208c3a343db831a 0xe2e201838a87f3 0x1432241c1990939 0x50c22b449380ce))) (q (q (w 0xeac29989af06c6 0xf7421183a90632 0x13f404844a1814e 0x6541fc804f0a72) (w 0x133e3cc86cc8997 0x13a282c5171115 0x29442d45e9826a 0x25da052c0d301b2)) (q (w 0x8bc0e382a9092a 0x64e0c9804e892b 0x4d424a83a50375 0x259a0ddc0490062) (w 0x21c0dd836b0822 0x19e033804e8377 0x10462b984290b35 0x125a24ac4bd11c1)))))) (q (q (q (q (q (w 0xb2a2f7c59b0742 0x4bc02742cb814e 0x5e4071412f8282 0x10a42d24179861a) (w 0x65414046898ae6 0x1b4e05187528d6b 0x9e237ac30d0f25 0x9fa385c28d032a)) (q (w 0x241413f470d8ede 0x14fc1d3473d8faa 0x1d3428286ae8e9b 0x1d3625a845b0a92) (w 0x654386c3430e19 0x266c0034753851a 0xdb422087ad0eb3 0x66c033850a8f03))) (q (q (w 0x13bc47384d90a1a 0x107c3c088b1067e 0xdb429f83ab084a 0x342033c4b5014e) (w 0xf2413280730652 0x1adc33480a70a32 0x1524017860d0a9a 0x107c473812a8653)) (q (w 0x14fc03383ab0332 0x12cc19486af06da 0x189c3a686bd107e 0x29c2a384b50ea6) (w 0x18342a686b70cd2 0x98a033c549005e 0xc9c360412b8a32 0x1c32194c549064f)))) (q (q (q (w 0x189c1468195097a 0x19a405385470652 0xbc306854d0d6e 0x19c19343298a92) (w 0xd0c39e40678a92 0xa340ca8327897a 0x141435e4343814e 0x19c1ec83dd0d5e)) (q (w 0x19a42a383430c4e 0x153435b802f0c1a 0x1d3435e40678a92 0x19c09c83290a92) (w 0x19e2a4802f0c1a 0x4aa194c02f0bfd 0x26e44e04343906a 0x19c2a6854b0d4e))) (q (q (w 0x19a629f86f48c1b 0x1bd629f836d1051 0x89c287834f063d 0x15f431a84d50e1b) (w 0xf3c27984b50df6 0xeac34d842b0966 0x29c24085250f16 0x183437a865f0d52)) (q (w 0x153c28b85190a8e 0x1ac2240c32900ce 0x342306c54d0a0a 0xa419f46a9826a) (w 0x6642158007009e 0x20bc43183730336 0x1e2c10484b70f76 0x1c32014c0a7062a))))) (q (q (q (q (w 0xeac31c84d50856 0xe9c29286fb0afa 0x1a7c25984f3096a 0x29c01485050b96) (w 0x19c28b85190a8e 0x1204306845b0652 0xa428286628053 0x273a014c4810a9e)) (q (w 0xa44dd44818a32 0x27c03b876a8053 0x11f4184832b000e 0x13e443184dd114a) (w 0x4e43b1432b896e 0x2704410832b0e1e 0x4ac0ab81590c6e 0x26d42a680670a96))) (q (q (w 0x8d2095c54d0a32 0x108c05387290a66 0xa432d80670256 0x2702014c54f0652) (w 0x152c30686a707ca 0xa42a6802f0c0a 0x153428c89b500ce 0x12c44e086b28257)) (q (w 0x181409583e70d3a 0x19c2a6854b005e 0xbc1a1412b8052 0x12c434f4329834a) (w 0xbc30386b907be 0x260444483ee8657 0x116c095802900ce 0xf64282868e8687)))) (q (q (q (w 0x1a4c01483430256 0xfbe282865e8687 0xca41ec85050901 0x4ac01483430656) (w 0xcae3d4866a8653 0x4ac19483dd0bfd 0x1d3a014c02f0052 0x4ae01b84bf0f8e)) (q (w 0x14e40ca830f0edd 0x3c003430f8a4e 0x133a007c0a707b2 0xca612a80070056) (w 0xd0419f84290f3d 0x12fc3f38863066e 0xd0e1ef8315006e 0x28c2658031099d))) (q (q (w 0xa3403385470e16 0x153430280290c3e 0x4ac1334481805e 0x19c24082dd0ce6) (w 0x187c0ca802f0c0a 0x8a095c54d0052 0x16d4011c32300a6 0x1206014861884cf)) (q (w 0xd7e033854706bd 0xe962d283a50505 0x55c26a878503e1 0x8ec131857d03ca) (w 0x208c2fa82dd05c6 0x14e425688fd074a 0x229424c86010a62 0x12f4473849f0936))))))) (q (q (q (q (q (q (w 0x151c1af860909e6 0x19c01785170a32 0x79624081950256 0x1f5413f82e50651) (w 0x794053828d0e16 0x65409580670a8e 0x14fc1f7412b8902 0x116c25c854f074e)) (q (w 0x4ac33180290c26 0x6ec28741e58a9e 0x55c26a87f70932 0x15f42918521100a) (w 0x12f4118882904c6 0x18ac1ec836d09e6 0x12b41c588fd0cbe 0xd0c32e85170a32))) (q (q (w 0xbc2fc80290c26 0x198c2a380671042 0x1c20ddc54f0256 0x79433240dd81ba) (w 0x6ee2a7812b0376 0x5fc2f780170149 0x118426d82d5039a 0xbf41b580610ae2)) (q (w 0x1942898411067e 0x8e425e87e912c2 0xa4c0f285a909e6 0x17e430983430376) (w 0x97c2a3812b1042 0xa4033854f005e 0x8443d3804e80cb 0x2bc36c85a10a66)))) (q (q (q (w 0x13cc25e85a7046a 0x17e430983dd0846 0xa4032812b1042 0x153c017854700ce) (w 0xc1404383908053 0xdb447c853f0632 0xbc30582b907b2 0x152c2a780290cce)) (q (w 0x19444586ac80cb 0x194c014854b0a2e 0xa412f85190c4a 0x1d7400340658a96) (w 0x1c9c06a808b0ede 0x23e418c803700cf 0x29614680a707b2 0x19405285050d59))) (q (q (w 0xbc305854f0cce 0x152c01485470572 0x199c2d384a080cb 0xbc30582b90a9e) (w 0x19435d843d0a8e 0x1952014c0290a96 0x1a017c02912da 0x120a032c081012a)) (q (w 0x58c10640a588c6 0xa140ca824b08c6 0x9ac0b883448257 0x44c1a8417f8a86) (w 0x44e1ba80ab00e2 0x1a0ddc1350e6d 0x83603b81e58106 0x18720ddc0c90375))))) (q (q (q (q (w 0x32c26742119146 0x14e413f823b9266 0x6542b284bd093a 0x12401e42b9851a) (w 0xa9c13582e9001a 0x3401e4329810a 0x12408680cf0687 0xe2e2b2890c86bf)) (q (w 0x19321d2c8a30d31 0x190c32583d910e6 0x18dc439862c874f 0x223c21a87fc87df) (w 0x1046407866d0576 0x1354360853f0fad 0x1b842be815702ba 0x189c357867b0ada))) (q (q (w 0xe9c32a443d8822 0x106c34843a7887a 0x874179880f086a 0xf6430c82a90c62) (w 0xe9c34c83b30d1e 0x8740d643a5874a 0x106e48b8690874f 0x1a6421ec8a30d1d)) (q (w 0x120e15486748903 0x1a4a24dc2a90c71 0x263a1d2c67d074a 0x6542b282530476) (w 0x12f41b2449f851a 0x9fc15982ef042e 0x6542b280a70e16 0x9043e744a1851a)))) (q (q (q (w 0x55c10b826305de 0xdc25f874f0396 0x12c614681950aca 0x13a413d85390121) (w 0x15943b485890566 0xae2048c415032a 0x12c425082b9862e 0x10b44c744a1874a)) (q (w 0x193420a88730c86 0x159405383268963 0x12c4193c28d032a 0x15941d984a10caa) (w 0x12c61d2828d032a 0x128625884a10c9d 0x24224fc49f0749 0x1a0c24f866b0ade))) (q (q (w 0x1a2c1d2828d064e 0x19aa1d2c4a10d0a 0x2442b7839b1322 0x1a0c20a81950aca) (w 0x29c1d9841a8123 0x106e2b283a51142 0x127e15788670c7d 0x128615385e70cf5)) (q (w 0x127c31344b18d5e 0x9ec159841b093f 0xe9412582870aca 0x226443f86748837) (w 0x1af431084b7854e 0x106e1d2841b0997 0xf400487a501f1 0xa9c17480490222)))))) (q (q (q (q (q (w 0x29c1ef827d019e 0xa1c12581bb010a 0x106c0cd83a50aca 0x9f419480ce8013) (w 0xca604282870496 0x1d2c35988730ced 0x27c003817b07de 0x9ac15382af0652)) (q (w 0x6ec04283e90a86 0xe942b282870496 0x2420d81990336 0x25ac44586a687df) (w 0x25c44244dd8ad6 0x9f440e86730ce2 0xa9c26e82b30576 0xf94143824b0aca))) (q (q (w 0x261d2800907de 0xecc1ec897f0d5d 0x55c1d3863e87df 0x150c259826b055e) (w 0x12c21d3c3e90d4a 0x189c1f783a707ca 0x214143824b0012 0x132c20d8181074a)) (q (w 0x25fc3404009874a 0x2434283b307b2 0x92c4ba827a874f 0x228c34043ef850e) (w 0x1d2c343441b8d0a 0x27c317800702f6 0xf941358329055e 0x66c0cc841b0a86)))) (q (q (q (w 0x1a141d3868307de 0x2140dd80090d16 0xe94143824b0aca 0xca61af826a8013) (w 0xd7e03c8089000d 0x240ca823b1141 0x15941d2824b050e 0x8ee43386368013)) (q (w 0x190a1d2c21f05e5 0x15417743a790e6 0xadc07d83af0576 0xfbe2b78245111e) (w 0x6c420dc051075d 0x1f8410d82c50963 0x126c10e886702b2 0x2d41f786750937))) (q (q (w 0x193c31086bb0956 0xaa431a44cb8d7a 0x12061ec848089bb 0xecc282c9350d21) (w 0x120634c84810a2f 0xbbc1788221075d 0x2424084ca8443 0x82c4a644818cfa)) (q (w 0x10d621a82f08997 0x9f4159880f0ffa 0xa1c1258567014e 0xabc31b45198902) (w 0x146628c86908b6b 0x145e28c83970a2d 0x120228cc2a70c29 0x12de28b8621096e))))) (q (q (q (q (w 0x1a1228bc86d1141 0x1a0a2e5c4b71146 0x172c34083d9126a 0x12de25b86850766) (w 0x12dc35e84a10901 0xe6446d87e08943 0xabc33d863f0ada 0x1adc35e83b3054e)) (q (w 0x120425086af07b2 0x120625b86270d16 0x1286067802b000d 0x9fc0dd8113031a) (w 0x44e0538567051a 0x44a0ddc75b04f1 0x4a42f444b78106 0x94c44e86708b97))) (q (q (w 0xf643a0820d0226 0x33a2f4c28d0ace 0x44a2f7c031026a 0xec43a0853b041a) (w 0x17a2089c28d0ace 0xc6428281130826 0x228c24080090766 0x17a61f2868e8227)) (q (w 0x1412302c2a90c6d 0xecc2f48113014e 0x12dc01c41139146 0xb6c02787410bde) (w 0x159c12987670f9a 0x16342b7866b051a 0x241ef83190902 0x33c094804e8073)))) (q (q (q (w 0xac04185e98bde 0x95c303c0070107 0xacc13c827d0322 0xa342b387410072) (w 0x1dc2f440398902 0x9e40c88083000e 0xdc3fe82b30e76 0xa341bc803907d2)) (q (w 0x1a0a01cc1130902 0xe434083d90732 0x1a0a01cc1130766 0xe404b80a7073e) (w 0x1a01cc1130766 0xec41a8853b096e 0x29c1ef87410632 0x104c20a86830ace))) (q (q (w 0xa3400481130072 0x150413540098902 0x8641d7403982e6 0x44e17882ef00aa) (w 0x1a4a1a8c7990385 0x8bc02740098012 0x5840e1822f844a 0x260048698873f)) (q (w 0x34414189070079 0x1340248129085e 0x1f4c3fa83a90a76 0x34605385670632) (w 0xb6402783c50d51 0x25e4317412985b6 0x210430b80730552 0x10be08d882c8753)))))))) (q (q (q (q (q (q (q (w 0x8740ac87e10076 0x12062b386310077 0x5643f0842f0361 0x1204282442f843a) (w 0x120612980090552 0x34409487c10505 0x181412984850ace 0x12ac2178481077a)) (q (w 0xef434840d18012 0x34405385050253 0x1206043868e81a3 0x2502068c8a301a2) (w 0x34430c44b78a7e 0x34620882870c8e 0x19f22f4c4c112a9 0x17439b40d181a2))) (q (q (w 0x29c02ec0d501a6 0xb43b746098ace 0x120645184808c17 0x2412986090a09) (w 0x2412986090252 0x130419840d181a2 0x21c0684129860a 0xc62068c411087a)) (q (w 0x233430480d50c16 0x19f2198c567014e 0xfbc24140d181a2 0xa1c327842f0c72) (w 0x121405a80a70662 0x126a217c6210956 0x193a241c4ab016a 0x126e3108483054e)))) (q (q (q (w 0x13ac2c684190441 0x19d405a82bb0ade 0x188421786b10936 0x10be042864e8833) (w 0x1a1420c86210906 0x10ba241c00901a2 0x1064241867507de 0x2d406886210d0a)) (q (w 0x1df423840d18012 0x14fc154863b0ec2 0x1c641b68315071e 0x228c407840109ba) (w 0x159c05386970076 0x34434882530012 0x34615486288077 0x141201dc03b0c8d))) (q (q (w 0x10661cb83ef877a 0x1a3201dc2a70076 0xec208442f879e 0x10460b480068077) (w 0xee240803b0c31 0x19f2081c1030735 0x19d201dc6930076 0x1dc06a4481854e)) (q (w 0x1d040f24483813e 0x79614680a70662 0x6441d587b31239 0x9f413c853b0ede) (w 0xa3401b80a701ae 0x13763af80068937 0xdc18284c50669 0x1e643c884dc8c17))))) (q (q (q (q (w 0x79226ec037098e 0x796146833100ee 0xcc625c89010e9d 0x1a1cdc4150735) (w 0xef4048460d8116 0x792048c3270d06 0xec00481e58ace 0x18be45186a68c4f)) (q (w 0x17bc015876f0e6d 0x21c14680d501a6 0x18ee31385048c73 0xdc24188ed09b9) (w 0x18ec36386cb010e 0xc6c01d828d0012 0x1ac38944838c4e 0xa34385838b04fe))) (q (q (w 0xe6a26ec1950aca 0x1b1c31784dd012e 0x189e1cd869089bb 0x46c49c888f0ce5) (w 0xdc01980d9009e 0x28c31383bd0d96 0xa340438639012e 0x120c19384dd0aca)) (q (w 0x1a0a019c03b0012 0xec00481e50832 0xec14680330122 0x27c06a40098d26) (w 0x214135403380f2 0xf6c18480068077 0xcc19a872d051a 0x58c0034091851a)))) (q (q (q (w 0x2342a1826b1296 0xc9e4c4834483cb 0x150c135816302e6 0xcd601b802b011a) (w 0xa3419a803303c9 0x27c00340338496 0x26004869883cb 0x25fa19ac21705e5)) (q (w 0x6c1c843c7878e 0xdd406e43db868a 0xb0415d865681bb 0x120e0bd84108833) (w 0x190206ec0a101b9 0x96c06e44dd854e 0x189e00a831081bb 0x123a06ec07701b9))) (q (q (w 0x1b92247c1850956 0x10d4371462f84b6 0x10d62b582c1101e 0x147231cc24f000d) (w 0x13442ef463b8ad6 0x183603d860c89a3 0x2322329c15f0fc9 0x5cc0bf46679166)) (q (w 0x10d432d417f84d6 0x150c49644358012 0x10d621a867c8cd7 0x19ee128807904d5) (w 0x1a060b0818f038d 0x7e4345c879075d 0x162c38d82f100aa 0x1a7e2b582c1016a)))))) (q (q (q (q (q (w 0x14721bdc37b101d 0x1a7c33146a98486 0x2621a86850012 0x1c8a21ac56b0d51) (w 0x262c1c846858116 0x1a6234fc3050f5e 0x20ac30140098012 0x1f242ff46ad87a2)) (q (w 0x228c34946b18d1e 0x1af6274850e8d77 0xeaa245c1fd0915 0x1de2363c3750156) (w 0x21dc2c546cb82d2 0x6445b46d990ca 0x15943ee400b8016 0x1b961db83988dc7))) (q (q (w 0x16d6359874b0b69 0xc6c37ac4c70e49 0x1a843a587068e17 0x18243a0835e8e0f) (w 0x92c1ee8567014e 0x1d2c157863c86bf 0xdc37a463d8d7e 0xd7c351831b07ce)) (q (w 0xc406c46a38d76 0x354053831a8d7f 0x1bd61f380370dea 0x71215cc3dd0571) (w 0x36c038470d831a 0x40411040a98152 0x6aa06dc21b05e2 0x4041d747138302)))) (q (q (q (w 0x1c662b387bc8203 0x1a5a06dc0db0b19 0x1c962ff871b90f6 0x13a112c225009d) (w 0x82c0a84727815a 0x189e1a4862682a3 0x1a22052c5650149 0x150436546898abe)) (q (w 0x1ab621986ac8d97 0x2062363c5670d8d 0xa42ef472d8052 0x1cf60a089528bbf) (w 0x1bba1adc4b506b5 0xa2c16546ef896a 0xe0e29f83828597 0x24da3a6c3d7113d))) (q (q (w 0xf94463474f8aae 0x1b962ab86e48eb7 0x2ba054c2570151 0x159435a40af8abe) (w 0x2f60d280bc8d6b 0x3a3a9c4b90ea5 0x1594095400f86da 0x1d762a984348257)) (q (w 0xd7a34fc53f0d3d 0xf9c15c435f850e 0x1d8601481a68573 0x5fa24dc5670935) (w 0xcc048417f8a86 0x24608a83288067 0xb2a194c02909a1 0x15841fc42cb8ace))))) (q (q (q (q (w 0xed61da891687f3 0x1d4a268c25312dd 0x12b423947538aca 0x126e1ef849a88e7) (w 0x123a019c0370065 0x154080448f8ab2 0x1634080c2f105de 0x9c22acc6790ade)) (q (w 0x3f607e88790a36 0x9c61428565123d 0x21f22c6c2850dc5 0x1cda3b1c66d0ade) (w 0x17ea39bc0710a5a 0xabc3164767854e 0x1da606d82bb047e 0x19dc3b5c2bb01b5))) (q (q (w 0x10cc15387690ef3 0x15ac2a484ab0d76 0x87425887e08ed3 0xabc135862d02ae) (w 0x92c16282bb010a 0x10cc15380db0436 0x15ac2a085490d76 0xca258c4ab0ed2)) (q (w 0x1bd41f384c70016 0x4042c384888017 0x13ac38385b50dca 0xce2a486bb0866) (w 0xcc25484a50d41 0x18641af831b0016 0x12c435d856b090a 0x18640b9803a8017)))) (q (q (q (w 0x12c4125800b0a82 0x1c4c13d400b8bfe 0x86c15982c50836 0xce10e88670fc2) (w 0x19e415d82b70ab1 0xd7e3b5862c856f 0x15ac2a4874b055e 0x1aec21982a70ef2)) (q (w 0xca258c5490ad6 0x2141af826b02ae 0xa9c15b85650276 0x10cc2b584b10a82) (w 0x17fc2a4824b0d76 0x2240bd826a8067 0x5ee35186248113 0x189404280390c79))) (q (q (w 0xc426840398496 0x159415c819511d6 0xa6e042829b0a32 0x23ac015812b03c9) (w 0x92c30c82b904e2 0xbb42c280850d76 0xdc01583448257 0x134c10981a083cb)) (q (w 0x9e20d0c1dd102e 0x1b9404b85870922 0x253a15bc2b3073a 0xae6260802d0612) (w 0xdc3e686e30e15 0x1a184c3e7051a 0x11e405283458036 0xd7e22d84b50fae))))))) (q (q (q (q (q (q (w 0x1246186808b0719 0x12c63a186851135 0x7c2268c305098a 0x13ae3138311068e) (w 0x142228cc45d12b5 0x155436c45099336 0x156626f84788aab 0x16d62df85dd06a9)) (q (w 0x1a312c5770d89 0xa9c068425b84b6 0x18b6154863081a3 0x142629b84630a11) (w 0x19ca31ec41f10d1 0x163430a4685854e 0x17ec15485f48d47 0x1b16316866c8beb))) (q (q (w 0x1bd63a586d98576 0x1a52315c2a90c55 0xdc3aa46f58dea 0x1c2e12983088e0f) (w 0xce143800b0065 0xbb400486bb0c05 0xe2301c5490b0a 0xa1c019800b0536)) (q (w 0x2c35180388d77 0xacc12582870066 0x1aec30146a38576 0x49a35dc6470bfe) (w 0x21e4093c2230b9a 0xbbc17881f900aa 0x15ac3a582238b16 0x1aec2e6c0bf0a92)))) (q (q (q (w 0x1aee37a86030866 0x2c143812b0071 0x173432382870066 0x1bd430184330d76) (w 0xc0c19f40398bfe 0xdcc4ca80a5000e 0x23a43c58209062a 0xe601c86948257)) (q (w 0x36a104c4c70a25 0x382181c4330ad6 0x3f411045cd8802 0x10cc2a4821b05e2) (w 0x196a10dc6030cb6 0x7e409342218072 0x49e02a858b10f2 0x152417880fd0225))) (q (q (w 0x88437a86030866 0x146c3fd83ae8227 0xbc402a812701fa 0x10cc089854905de) (w 0x1bd401c821b0c06 0x131c38340398442 0x1bd418140fd8522 0x1aaa089c5490c06)) (q (w 0x88a01cc0390e96 0x10cc01c81278a92 0x15ac08986f50c06 0x1a4415b868c8073) (w 0xa343e683090e4a 0x152432d866d04a6 0x44e16082bb0566 0x1e6427484d90a1d))))) (q (q (q (q (w 0x107c2128589067e 0xa8210dc4c30826 0xcfc2bb81dd01da 0x1142076c259080e) (w 0x37400380ed0436 0x253c180870b0cc2 0x130c1b182b9006e 0x3b609c83b30ad6)) (q (w 0x3b432e87cd0d39 0x19bc24d867281db 0xee41e480ed0cae 0x152401c86030226) (w 0xb0415d82b30bfe 0x44e015876e81db 0xbc410f82190d15 0x7762b5854905de))) (q (q (w 0x86e07686030866 0x10cc093c56b024d 0x86c07681a50c06 0x1a443dd869681db) (w 0xe642c48181090e 0x106c20981ab0362 0x98410e87e10baa 0x147430c83810272)) (q (w 0x17fc01c86030866 0x3b42a482c3058a 0x6ae2b5880f0802 0xa1c14d800b02f5) (w 0x137418e86470066 0xb042ff86030356 0x1f4c07588d08017 0x11f429085250542)))) (q (q (q (w 0x29c14184cb08f6 0xcfa075c2530ace 0x3ac26f84d90c7a 0xa0c003845f0292) (w 0x29c2b3812b01ba 0x13041f3861f0272 0x9a20bdc2530572 0x180c0bd815906f6)) (q (w 0xacc01c80ed0bfe 0xb0432d800b0772 0x52426a80ea8357 0x1c141857d08be) (w 0x4e406e80a70ace 0x5ec019864d0256 0xf9c2b580ed04a6 0x180c01c82b90982))) (q (q (w 0xb0426e82b30bfe 0x19b400583b90356 0x180c21981dd0576 0x4e420985d48017) (w 0x15242ff86030732 0x184c0bd86148067 0x1a5c255848c81bb 0x159c1a682830302)) (q (w 0x18ac2a48253014e 0xacc1f3856b0c0a 0x37606e866d0582 0x3b440784010066) (w 0x2c2ff86030072 0xce16082bb0566 0x3b401983b901b9 0x2c2ff86030072)))))) (q (q (q (q (q (w 0x2e16082bb0566 0xaec20c86a30c85 0x104c08d85d48067 0x203c20087fd05e2) (w 0x10cc06d40dd8a92 0x36e2b585490c06 0x180c2ff800b01b9 0x6c4259868c8017)) (q (w 0xb1410e82f30836 0x191a06ec1590586 0x37401980eb854e 0x10cc00580ed0c32) (w 0x10cc0ee85ff0c06 0xaa430a400b8c06 0x10cc30781270576 0xce00580ed0c06))) (q (q (w 0x1b6206ec2270c61 0x2e01980db0016 0x191a019c03500d1 0xf3406dc38100ea) (w 0xaec33640ed854e 0xa143b1412781da 0x5cc23d853904d6 0x18642a485410986)) (q (w 0x1cc2e9874b0d2a 0x13540fc80bd0702 0x203c3c3858b0802 0x3b41bc80b50ad6) (w 0x47408d82ef00aa 0x15241e6812705e2 0x1dc206dc3cd01b6 0x158433040ed8b4e)))) (q (q (q (w 0x4762d388e50b3a 0xe62093c3bb11b9 0x1e64019412b8a9a 0x3b615980ec8067) (w 0x237c33786d11105 0x13dc27886790e1e 0x169c2cf85a10aba 0x195c33985d70826)) (q (w 0x5ee07682a70566 0x20840bd856d10f9 0xa9c33640ed81da 0xad42f3866282f7) (w 0x26b2076c0ed02f6 0x169c2cf859d084e 0x776209812a8357 0x169c3b8859f0ce6))) (q (q (w 0xacc1538561079a 0xf341be421b81da 0x88e33a82218806 0x186210dc2a70436) (w 0x2f42f283eb098e 0x85c28a8379027a 0xca130c3690b4e 0x12419f861f008a)) (q (w 0x46c1b483cd0256 0x46c05e85e507d6 0x100426a826105e6 0x104c278857f0afa) (w 0x1dc42cf859d121e 0xde405a85a70356 0x1a4a019c56d0ac2 0x6ae2b6857f0806))))) (q (q (w 0xacc076821b0066 0x36c34c4033854e 0x257a019c03301db 0x108c29485330eda) (w 0x1b4420786e68437 0x115427b86d084c3 0x137c264429b8b42 0x8140cd89610a22)) (w 0xd741f584590da2 0x2a9881e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1144037463540572278),(5,954832945695694872),(7,604179726793211598816805068946),(15,3837359664878852579345),(17,9740349293663300681752),(19,62870636635070970534658181),(20,974901),(23,139652339499127),(25,9224187235120936640537),(28,1026937271796375576),(29,9002839869819446395033),(35,201763470950416),(41,57180510822417),(46,609131788111892360949530804372),(49,12819243169),(50,117110136389781),(51,40878142398283763899837342708879507592),(53,534847829968333896031388483717),(62,1098979476296204435),(63,14295515285),(65,6789185538379278893189),(68,73752924434039987816833157),(71,12148031637),(72,40545510826309376730891530528487579796),(78,959369535638675603),(82,1044962120432017571),(84,945856537733267603),(87,9408879932815281823910),(94,8117522257818525302825),(95,6778429481),(99,455615133428830169469295992983),(102,70124191552762045392953493),(104,12549783596),(109,69824693149721),(110,11879563308),(112,999920078253867195),(113,8707894651364685938852),(115,986391133604241540),(117,1531956),(118,139643681513497),(122,121501739647029),(125,549474892626935839),(126,905323042515001497),(128,3542202739855123136536),(129,4353854988144777617439),(137,824257149442138249),(139,1031442526463664181),(142,77078245444449883787018294),(146,3579082729848782200849),(147,531472590490230809),(148,8449581680390435315910),(149,6308954199),(151,106114550341785),(157,127008962420909),(168,100067035119783),(169,75566940623001156840734867),(187,15906676954),(188,8707894651364685750405),(189,1482810),(191,4381527900321481439729077982666900),(196,1153061708850094302),(201,1040424433863606416),(208,41543162098846422859991187079067631779),(211,4353724369459785146409),(212,10846928735012479344649),(213,15033081915),(221,57430765657765662059315344),(231,106115691372688),(232,90067113599800497725014028),(238,14965997655),(240,131403183644834),(242,4949472509238775234862699766775945),(260,9445804936813304217769),(262,10872889493),(263,604185469892033728732838142116),(264,954855488502898728),(269,633902378396416609984217333910),(272,6510256153),(273,1008908576817102873),(274,797232253143072912),(275,11879686302),(278,12953460894),(279,97318390276254),(281,1148544911861424294),(282,1148555359436939479),(285,7895981129966958395433),(287,57181383008297),(292,1801471740409708595),(301,102816351010948),(304,9445746397714998214801),(307,14647183217270041411608),(311,9113790569483148492948),(312,8523220020303370723478),(316,855785096552431766),(320,74356059173768196061970585),(333,77380661308245835767218366),(335,77379554490086765215948960),(340,348488692823987651072786979882071592591512),(357,968380035307593881),(373,7084410011900531949695),(391,8523427187535832834217),(403,604183655912936424538922713220),(404,4990007617582793217391283436707893),(405,105557411708972),(406,119311374540937),(408,69823915515782244624121992),(410,11878801440),(417,900812295524974729),(418,108312969625746),(424,6789163018732612862088),(427,116561655046169),(429,1040457422299799725),(431,73753182900152591858458770),(434,70126220762173494709846185),(443,66195256380948201331654803),(447,6510256148),(449,8560320693827207323812),(453,1040432681274597526),(454,990910679573102740),(458,65289853454972069885542553),(461,4686004472810476068886),(463,55616971036922052972101768),(465,619044377030187124733630783666),(466,35737148063761),(467,56221692011957276891422772),(468,7084306410959777734676),(474,69825498636373),(479,53332152868889),(482,905319193217540233),(483,794709),(485,46734143561753),(493,604183655912936430039031128212),(503,963840147165290583),(505,9076793500193768792262),(507,74357940935343790536409266),(508,9408663734191557648528),(520,1031423831544316036),(524,837769594772398143),(525,3541982045879048273929),(534,680108421227937879),(535,13422567513),(538,69826907660341),(541,9076870068535265927331),(542,14228119649),(547,106114751733918),(563,1053968771944571045),(567,486445391383437348),(569,59380406493220),(574,1062977070777794724),(576,123157449801786),(577,125906229436562),(581,4353927054535982309423),(583,60480052191273),(584,8449599696438547390597),(585,9445804952208547651729),(586,9445804952208480247977),(591,9371761233344439263294),(592,455613017550364399190490120338),(595,56631627423780),(600,574473397201542202150675054745),(603,8449581680390569533588),(615,8523224525001905651848),(616,69218973125754595669475481),(626,130307497607341),(627,1067481769849749549),(629,564561111473924030507882152068),(642,963840147165290584),(644,73752998414692509659340981),(651,4990042272649342409390900605296790),(652,1099007517265797284),(663,1031417234474549380),(682,4990047236500343923828955613192247),(684,9003056068993060806852),(705,7248552021),(710,8523251546600475345065),(720,1153061708313116862),(721,77077802713584915503775918),(728,224853215133712),(730,432390097535746064),(731,3318025),(732,3350793),(733,25290780835853),(734,3219725),(735,213858098855952),(736,215507366297616),(737,217706389553168),(738,220455168622608),(739,2760999),(740,1810540),(741,11678261401),(742,999919527893885021),(744,3219755),(745,1807988108998335512592),(747,423386199433338905),(749,12550824068),(751,34088551882774),(753,990909029164671124),(756,8707894644217054699668),(758,83021047464023),(759,6789163011584847675537),(760,8449599696438547857609),(762,83566776385560),(766,572024230268117079),(771,55617007930408000696795282),(772,65289927187904619238072468),(773,69218973125754597615673497),(774,117108861247637),(786,74357608907455764484284594),(787,125357748953229),(789,102816551452716),(790,1531948),(791,75566940623001157109244051),(796,99517815996548),(797,8523792434),(809,55529028624429),(819,4949472510447811757483962417119432),(820,8449581680390569140357),(821,7859263336088862007444),(829,9002839869818506780819),(832,70126220726139199461548168),(834,117659891580986),(836,1148548761561784510),(847,69823915664425224804671636),(852,67078128590901),(854,116558433886297),(856,116558433812533),(858,8523265057399088947353),(862,1062977069368344687),(863,65288783422205408773832849),(865,1076465322825826422),(866,475180),(867,999917878961954963),(868,117657945514073),(869,1062977070777671843),(870,8523224525002375504008),(871,99517145063570),(872,15100919969),(873,9408668240540568117401),(874,17114816716),(875,884795),(877,1941626),(878,50581092016169),(879,3691421716),(880,3959857188),(881,8523251547150365376681),(882,463922444504834121),(883,9445746397716004733073),(884,53330676531225),(885,3959857172),(886,9224371956933029716122),(887,1099005318040756393),(888,4501298322049729970221),(889,463904850171043881),(891,126456052408487),(892,55528894382125),(893,29140413947945),(894,109964115378220),(895,1941725),(896,1049448671051579432),(897,109963310071866),(898,126457260343401),(900,9003002018649833939091),(902,70124486763723117422739619),(903,15705317597),(904,9076798002144061595798),(906,74355948497810652570968233),(907,9076870067985375895718),(908,7932928714643804045465),(909,7010587004609315938406),(910,9445804950007913652393),(911,55617339931263982684496008),(912,7859114700806403817619),(913,69219378967641615043338372),(915,968374536876777616),(916,9408839395470833500310),(917,5839167508),(918,34088551882790),(919,9003002020299303198868),(920,9076798002144061104275),(921,8560158545546373832840),(922,869295345141883030),(923,3732416506929425325266455986593936),(924,1417280),(925,7010591510957722460310),(926,7121204404911619604625),(927,6913040420),(928,9076626847213192241302),(929,8560320698775009566884),(930,753723),(931,74355948493304303560368272),(932,8188108845),(933,8523653165),(934,8523364153085176242329),(935,463926292795432998),(936,1022435876964696212),(937,8523427186985137283222),(938,8560118012050081652872),(939,9003074085041173471428),(940,73752592536779443454361746),(941,9002970490153102155909),(942,69824827285557),(943,8560118009301034098824),(944,292768064330965033),(945,102266796236918),(946,1022438076189417620),(947,99516003336216),(951,12282388612),(952,9445881521098324631742),(953,9445881507354093740233),(954,9408708773487305965718),(955,73752924434039987816964244),(957,8707908163813708046537),(958,125357748199465),(959,753715),(961,571991241496346666),(963,1040492),(965,8523364151435908800665),(968,8560248627436069265541),(970,9039949558238112309417),(971,1099007517265797316),(972,11879653534),(973,10805059646),(974,824254399589310608),(977,1108014716520554694),(978,1810559),(981,8560320698775009304709),(983,1040457422299799716),(984,73752924596188818204934349),(987,38083487868852574695440400),(988,9445602264932320223377),(991,32439150157865),(992,91817140617319),(993,9076653869361651851427),(997,73753182900152593737392292),(1000,7932955736791659724953),(1002,968375087236694163),(1003,1099008066954502308),(1005,1099004218328064201),(1008,35737148137504),(1009,391847256133091353),(1010,3691421732),(1013,974956),(1014,9003002018100078518420),(1016,1941596),(1020,70125113957525223174881433),(1022,69826907979838),(1024,70125113957525223174881425),(1025,905324691513983121),(1026,134705677983913),(1027,53332018634777),(1029,6174728277),(1030,140203236565190),(1031,1040476),(1033,6174449700),(1034,9445881510651823202480),(1037,140203773345996),(1039,62870636635070971071570060),(1040,14362787959),(1041,140200551833744),(1042,59380540940324),(1043,1044961020786090148),(1048,46732935602201),(1049,75566940623001156505100451),(1051,65289410679062857581273236),(1052,8191327264457341984921),(1053,46733204037657),(1054,64986884076261718724296848),(1057,74356870862036485904154771),(1059,8449410519962276364451),(1060,46732801359897),(1061,8191327264458147430550),(1062,8781695141208057897161),(1063,77380661308244735987212448),(1065,9408708773487305949344),(1066,123158725328985),(1068,129208119943341),(1069,783719254499467401),(1070,64382199801014222205427859),(1071,1130524467246309524),(1072,77078097811945552831226054),(1075,35738289020969),(1077,572010484828979259),(1079,75566940623001154357485715),(1080,56630755123222),(1082,9003074084491283243209),(1086,100063746375739),(1087,571992890763747369),(1088,53330676416537),(1089,9445746397716005068960),(1090,51682885672982),(1091,9445746397716005101728),(1095,69823350923296),(1098,48383410905113),(1099,1157550457016320096),(1100,123157449801772),(1101,70126147119328882098208916),(1104,9076622342513851834518),(1105,8523620437),(1106,1071984270166646947),(1107,436884901003075609),(1108,1482796),(1109,8523265057399155925136),(1111,963870387829194903),(1114,604183656060523895077528502472),(1117,53330676473887),(1118,73752334255334215747051668),(1119,9003002018649834152084),(1120,1040457421293019305),(1121,125905692565650),(1125,73752592536779443454517401),(1127,1026942225304035460),(1129,1810554),(1132,53330676359185),(1134,531473140380262425),(1137,102266728611898),(1138,1148555359906701527),(1139,1108014716520554662),(1140,129208120172745),(1142,7969822189595405746312),(1143,8523220017553987543176),(1144,65288746528717261757423752),(1146,884787),(1147,6778429485),(1148,968391031162069145),(1149,64382716314359581811826824),(1150,57181383073837),(1151,1112484776747786402),(1153,8560118005452542083217),(1154,100617327624324),(1156,7969822190145161576581),(1157,4381495706021261492624337459609732),(1159,9445881518899301408958),(1160,70125113957525223174865049),(1161,74356059178275094559613072),(1164,1031445275377049801),(1165,70126146975193350909526149),(1168,9003033546046249140372),(1169,1044961021926908037),(1170,70124486732196270763475077),(1172,9408668240540568248489),(1176,9445881518900173562039),(1177,9076626847213796245663),(1178,572022030372372567),(1180,9076640358562769789097),(1181,574464631308560197744541761668),(1183,128657961754837),(1186,900812295256481924),(1187,4381530368342877960579801465110664),(1188,73751264213560905203613829),(1192,1112518866104737967),(1195,71335183677956398759051412),(1196,74356059205296692592320662),(1198,1941631),(1200,1153052362061488304),(1201,8449599694786998206597),(1202,1148553157863170223),(1205,69825498636350),(1208,12818325552),(1209,486445391383273517),(1213,9076798001594171441305),(1214,56631627194404),(1215,6510280789),(1217,9113493306615820222627),(1218,74355727132375418844422291),(1219,9002835366218879410324),(1220,117112149655684),(1221,1031441426817654949),(1222,35738087776304),(1225,8449599696438547783828),(1228,4949479940807540128452388091789458),(1233,819750800968704165),(1236,9445746397716005191854),(1238,140203772854416),(1247,1053968221517553861)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2480834,get4 s2480834 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2480834 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xade1ae840f0535 0xada15cc5a70846 0xae433985d70826 0xb0e2d386570daa) (w 0x15c42b982b9067d 0xb0c15a865a858b 0xb0e01982a70566 0xda42b488d30535)) (q (w 0x13dc279821b0e4e 0x86e2d384230b42 0x109c2c887990b45 0xa6e2d3829a8603) (w 0xa6c1b183eb1351 0x15f420084d50602 0x2d414289290afe 0x169c29a856906f2))) (q (q (w 0x183c3a486228537 0xc0e36d85108603 0xc0405e86d1040a 0xd7415482af0fb6) (w 0xcd428842a9881e 0x2f408d857d09aa 0xa0c04b88850c3e 0xadc20985910552)) (q (w 0x14c41bc80b5081e 0x14d42b485290a42 0x86c1ae829b0b4e 0x15c42b982a7067e) (w 0xce16180330566 0x6ac01982a70445 0x198a019c0ed0066 0xcfa0d5c641100e)))) (q (q (q (w 0x14b4278837d0b9a 0x104c2cf85a1056e 0x1dc4326809b110a 0x20c432185750b4e) (w 0xf3401982b3056a 0x20c4323421b8cb6 0x6ae019821b0356 0x1dc42cf81dd0c99)) (q (w 0x6ac2b082b30b4e 0x25820eec3cd0066 0x9f414c81bd0f32 0x164444280970506) (w 0xadc3268413084e 0x14d42b085a70572 0x7742b98571067e 0x6ac15982ed016a))) (q (q (w 0xf3435841ab8066 0x6ae0d58379016a 0xcc0d582210c9d 0x6f640386928067) (w 0xce07681ab0066 0x3b633a82b50cc5 0x1b9c20382611035 0x103c44341ab8da2)) (q (w 0x166c278833f03bb 0x88601986e88437 0x77438786ed067d 0x98601982f08447) (w 0x7741ae80630a21 0x18e19f857d09aa 0x7762b6854f10f9 0xa0e44183eb08a5))))) (q (q (q (q (w 0x101c10d85690afd 0x208c36886e70802 0x202a10dc2e30ac2 0xa661bc80bd0802) (w 0x88a154c2c50ee1 0x13dc17386d10222 0x108c17688e509e2 0x164c03142238552)) (q (w 0x88c2b485730ae2 0x18e2d384230552 0x88433181dd0ce9 0x774031869083bb) (w 0x49c32d4063854e 0x142a031c0630a9a 0x167a093c4df0982 0x169c211821b058a))) (q (q (w 0x158433a868503bb 0xcfa111c2a70442 0x108c3b882b70ae2 0xaa62d38561121e) (w 0x1f429e817308cd 0x13c421380b100de 0x163408e859f04fa 0xaa430f829b050a)) (q (w 0x92c2b0826d016a 0x1e64181406f8b4e 0x108c2cc83690c3e 0x1bc172821b1046) (w 0x1b2c047406f8b4e 0x1ae40b984c304d6 0x15b42be84d509ae 0x188414288990442)))) (q (q (q (w 0x92c111856d00de 0x2dc1ce406f8442 0x1bc2a682f10702 0x219a037c3cd0066) (w 0x77444c407d8066 0x8ec110856100fa 0xa6203ec033055e 0x1bc03e82f10236)) (q (w 0x18c01980b5054e 0x191c1e5868c80c7 0xd8c211829e80df 0x344321407d8b4e) (w 0x1f43958690811f 0x1d401982f10236 0x2c62d3877280eb 0x18c03780750c8d))) (q (q (w 0x8840de864e80df 0xcca031c06300de 0x156c46e406f806a 0x90c122865680eb) (w 0x4540d5804e81a3 0x108c2d383190762 0x1e6c03e411589ee 0x169c4728771022a)) (q (w 0x456110869280fb 0x147c019823500f9 0x45403185250a42 0xdf2031c6910067) (w 0xde420982830802 0x46c05a85a70256 0xcc1e6806304c2 0x36c34c82210d26)))))) (q (q (q (q (q (w 0x18e1ea88608067 0x1f626b815f08dd 0x8ca06dc1650389 0x26fc2ac4115832a) (w 0x240c11281c4823b 0x6ae1ea884e8257 0x1a3a0dec2571085 0x64c05741dd8066)) (q (w 0x113c085831906d2 0x62449f81ab0162 0xdb4394855f00c6 0xbba031c3d50846) (w 0x1bc2057c2bd0432 0x2c62b68247056a 0x1a4404d83c30739 0x774031865b1042))) (q (q (w 0xbc415a817a80c7 0x48c05884808137 0x18c318809b8136 0x177425483528163) (w 0x1a4c21c85bf0912 0x2bc1798697043e 0x1a4a0bdc2bf0a9e 0x104c0bd81898246)) (q (w 0x16742cf84e909e6 0x1ba434941938566 0x64c2ba866c8357 0x64e31881ab056a) (w 0xd41b082ff0671 0x10a4215804f067e 0x16742cf84f109ee 0x157c15980ed0aea)))) (q (q (q (w 0x2ec2ef4035898e 0x2154327803505e2 0x2d40c983b307a2 0x18c0ee80b10abe) (w 0x2c609083a4806b 0x1a4c05dc3bf0d21 0x196c031803501db 0x55c039889a806b)) (q (w 0x11e02384ec80c7 0x14f204dc5a70135 0x130c491845b0bb6 0x107434a817b0a7e) (w 0x191c2ba85e10ca6 0x161433685c5008e 0x2c41b6855f072e 0x6ac15f82bd056a))) (q (q (w 0x18c44b40b18312 0x131c32987e50dbe 0xecc1e888550c9e 0x2d42d3809b0162) (w 0x18c40ee80350b0a 0x18c2d380ec80c7 0x123201ac65b006a 0x22031c54d0952)) (q (w 0x174a004c143025e 0x3ec17781f303d2 0x26e2b6857d053a 0x1eba058c4d70dad) (w 0xa144a440ed8906 0x2c430a41218496 0x626257823e82f7 0xb220c9c94701a9))))) (q (q (q (q (w 0x17642bf856d11ba 0x178420e854d0b8a 0xf4421b81070b8a 0x6341cf41078246) (w 0x7a60f782a08357 0x7be12582850eed 0x144a10dc92101c5 0xe8418b422186ce)) (q (w 0x89627989308447 0x14ba119c56d0a39 0x8d626884c50f56 0x242a11dc2ff067d) (w 0x2841d6423f9212 0xd9437140a186ea 0x15bc28e4261897a 0xc4a141c029048a))) (q (q (w 0x204a00ac0150692 0x29c03342998802 0xdc1ec828d0ace 0xa6e22d87ca80cf) (w 0x106a14ec4c10ef5 0x6b40d880ff03fa 0xcc005429f85de 0x27c28b827c8017)) (q (w 0xa86143824b000a 0x11b2154c0790e3d 0x15b42c042af89ae 0x16e42f542b789ae) (w 0xc141f284b08573 0xdb41ec838e857f 0x36e0c680da8587 0xfe2162c02b1235)))) (q (q (q (w 0x15843dc812f12ca 0xa2411c85a910a6 0xb9e1f2860a8593 0x32609780c90e69) (w 0xbca180c0510649 0x1cc36f4303853e 0xc4e26c850a8613 0x1a5a18ec4b50d2d)) (q (w 0x121418c43258d9a 0xc6e242831a8633 0x1a5a199c45b0d2d 0x13cc34b433588c2) (w 0xd3624b86968693 0x1a5a1a9c49d0d2d 0x12140d143618932 0x67e242819e8347))) (q (q (w 0x1a5a1bdc4850ded 0x159434b437d8976 0xe7e25f86968703 0x1a5a1d0c4b90d2d) (w 0x158c34b43a5897a 0xebe2ae8696875b 0x1a5a0cac1950d2d 0x13bc34b43b188c6)) (q (w 0xf2e27c86968777 0x1a5a20dc4fd0d2d 0xc5434b441d89ea 0x6660cc8696862b) (w 0x1a5a0c7c18f0d2d 0x1ebc34b419b8336 0x10ae3ca8696883f 0x1c1221bc8150d2d))))))) (q (q (q (q (q (q (w 0x201434b445b890a 0x118e452869688c3 0x1a5a233c8750d2d 0x203434b446f9156) (w 0x121e3eb86968903 0x1a5a24bc8e70d2d 0x213434b449991d2 0x4ee09d86968937)) (q (w 0x1a5a24ec78b0d2d 0x266434b44b190b2 0xd6e1ad8696896b 0x1a5a25cc7530d2d) (w 0x1d5c34b40a5814a 0x12f626786968977 0x1a5a25fc6ef0d2d 0xd9434b4495892a))) (q (q (w 0xc3e187869686cb 0x1a5a264c7170d2d 0xe2c34b44cb8d6a 0x133e3a686968717) (w 0x1a5a198c3310d2d 0x1a7c34b44dd8d02 0x13ce460869689df 0x1a5a27ac6e30d2d)) (q (w 0x9c434b44f98b1a 0x10ee21d869684e3 0x6821afc35f0d2d 0x1e8c34b41a1890a) (w 0x1426284869689fb 0x1a5a28bc8ef0d2d 0x45434b45298aaa 0x3b60768696822b)))) (q (q (q (w 0x1a5a130c2610d2d 0x89434b429b8536 0xa8624282a0844b 0x1be263836700dd) (w 0x14f21b3c62b0cad 0x9ea242c36d075a 0x56414f452f8d86 0x28c13c429f85e6)) (q (w 0xa4c17c84470a63 0xfc2de85b285f3 0xb4c1644025804a 0xb260e782fc807f) (w 0x14ce1308031039d 0x19e033831911f1 0x4bc02d8061103d 0xa0416781cf0ebe))) (q (q (w 0x16e149818d0f86 0x166a11ac3e50469 0xf6430442818692 0xa1c1258088859f) (w 0x14e618a80a08113 0x206076808109dd 0x15561278251000d 0x15661d783490b39)) (q (w 0xc1444d83830725 0xa4c3fc43838a7e 0xdb403d83908ab7 0x5940ba831b000e) (w 0xc1429f84d105ce 0x200c0e7826085cf 0x9860ca82890472 0xa7a268c8f50df5))))) (q (q (q (q (w 0x874181429f843a 0x157626b89728607 0x45425e8037062d 0x8340674115851a) (w 0x81610289a2897b 0x1afa277c3e509dd 0x91c11941418282 0x92c142826a8467)) (q (w 0xa76199829c8ac7 0x24422b2c2571309 0x14cc1924569898e 0x64406387348a67) (w 0x147c13740c7825e 0xc141f2872284df 0xb1e16385288afb 0x156a294c3c10731))) (q (q (w 0xf84349455b8472 0x4fe09f869287c3 0x1a4a2bfc5ab0d25 0x16b434943e387c6) (w 0x4f609e86928b03 0x1a4a09cc1390d25 0x169c349440d881a 0x103e20786928b13)) (q (w 0x1a4a205c40b0d25 0x1104349435d86ba 0x108e21186928883 0x1a4a210c4210d25) (w 0x10943494427884e 0x10fe21f8692884b 0x1a4a221c4430d25 0x112c349436386c6)))) (q (q (q (w 0xda61b486928897 0x1a4a226c44d0d25 0xf9c3494445888a 0xf761ee869287cf) (w 0x1a4a1eac3d50d25 0x10143494145828a 0x11262248692880b 0x1a4a203c4070d25)) (q (w 0x4c434941338266 0x4b609686928263 0x1a4a0a3c1470d25 0x116434941438286) (w 0x113e227869288b3 0x1a4a229c4530d25 0x1144349445588aa 0x115e22b869288a3))) (q (q (w 0xfb21b5c43306d5 0x10cc1f443ed8866 0x10ce21985ae87d3 0x49a004c04b0011) (w 0xf7c29c412786b2 0x506149814086b3 0xe6a1efc4c70ab5 0xf94173439b8aa6)) (q (w 0x14ce149853285cf 0x472063c293018d 0x155c294411d8676 0xe662a883988677) (w 0x14a61f3814508b1 0x13c116841d0a25 0x116408781470a73 0xd8c28a410f889e)))))) (q (q (q (q (q (w 0x2061f080808aa7 0x8ea2adc36d0ccd 0xeb418a849907e6 0xfce1eb85230a12) (w 0x168224cc1730cf5 0xff429e4509884e 0xfd41fb43fb87f6 0xfde27f850887eb)) (q (w 0xc5a1fec1950991 0x132627981950faa 0x1426000800502f9 0x67a291c35d08b1) (w 0x2c325419f8292 0x164604f88a08b1b 0xc4a140c3af0501 0x101419f43138776))) (q (q (w 0x24643cb85938816 0x10142f845a3860a 0x146410745a786de 0x4cc29c420f8a7e) (w 0xd1229cc581028e 0x134c25885090296 0x14643cb84d90aee 0x18d22d5c3330776)) (q (w 0xe041fe45ad8e96 0x154e263855287fb 0x263417880550135 0x16ce20384548b5f) (w 0x11361b4844d0591 0x115a2dcc04b06d5 0xd8c19b45bd86d2 0x16461c08590866f)))) (q (q (q (w 0x4ce0998147009d 0xe62113c2270a21 0x1b4a2dfc3c1082a 0x108414045cd8496) (w 0x11e41a0850a8503 0x103e207833e8683 0x12222eac13d009d 0x27c19845d78952)) (q (w 0xa4424c43318972 0x2a402744998a82 0x12e604f80770bde 0x2240e4822b0345) (w 0xa44001802b058a 0x11a0d1c1730a82 0xd8c19c41c983fe 0x4140e445d9898e))) (q (q (w 0xe743a7848900a6 0x5cc28c41c98dca 0x11362c0844c8bbb 0x159c0e787151079) (w 0x178626287428bbf 0x54a2f2c3d90cd1 0x51417e415384a2 0xf9406c45e78b02)) (q (w 0x8a409745f1806e 0x180e15286428453 0x142a302c2a711c5 0xf9c41b460986c6) (w 0x183e1b184588c17 0x7d42e9462187c2 0x50c098804e83eb 0xe0e26283828c47))))) (q (q (q (q (w 0x70c06380310591 0x132c29944c5851a 0x14ce12a820c8997 0x70c0638273019e) (w 0x44e14681130472 0xac003828d0971 0x1cec39a80c9019e 0xa34089827d0a5a)) (q (w 0xbdc39d860d05ee 0xfa42f34273851a 0xbdc3e882fb04e6 0x18ca139c113051a) (w 0xbde35086a50e96 0x141c40f8041000d 0x7340c8818d009e 0x27c05180cb0386))) (q (q (w 0xa3417d80c904e6 0x10614682fb0ad2 0x73626585bf0b01 0x74c319874b0e01) (w 0x6940e6800702aa 0x27c051804f0d32 0x73c3a3852b04f2 0xdc015803107f2)) (q (w 0xa3417c81c50386 0x130c35941cd8226 0x5540e986370e96 0x13c34c81cd000e) (w 0x9e4295809f0146 0xc41fc81cf0e8e 0x71438c81c30056 0x44e089828d05f2)))) (q (q (q (w 0xa340a0879d01a5 0x6341064141825e 0x44c0c88141038b 0x177c34e40418082) (w 0x44e14680370062 0x7362a583b90739 0x31a139c3c110e1 0x1ee402740c78452)) (q (w 0x14c2114c0a304ea 0x131417ac44705ea 0x8a217cc041051a 0x8a617c81910082) (w 0xa3401881b90591 0x10617c80c70082 0x12f20dcc4c30ca1 0xbe40c682290082))) (q (q (w 0x9e2020c28d018e 0xa340da8031039e 0x3c440f40c78082 0xa3406380cf089a) (w 0x73c11b8735025e 0x1cd409780ce8453 0x21ac1f14237851a 0x1a943a586fc8593)) (q (w 0x8da17cc6a1007e 0xbe217dc09f00f6 0xbe225ec04102ca 0xbec25e800702ea) (w 0x36217cc0410d36 0x18da25ec14507c6 0x16fc262c6b30e96 0x5d40b6831911f2)))))))) (q (q (q (q (q (q (q (w 0x13b2283c4cb0082 0x1f431f452b83fe 0xfc0b685070d82 0x141e265804102ea) (w 0x141c32685bf0ca9 0x5c400b803f097a 0x23e417c8041051a 0x132a0b8c4cb0632)) (q (w 0x16f40e745078b7e 0x177e0a285e70b02 0xa3428380870979 0x5840b284c4897b) (w 0xbe402084bd000e 0xbec265831911f2 0x1f432a44bd82e2 0x58c01f863f0d82))) (q (q (w 0x132c020816102ca 0xbec0b884bd000e 0x16fc114407d85f2 0x1a9c09786af01ae) (w 0x1f5439a82790eea 0x132c1468257013e 0xfc3a586ae82e3 0x5840b286350d56)) (q (w 0x207a25ec041000e 0x179c06c81cf089a 0x1abc35385bf028a 0x4c11b803f014e) (w 0x1f40b884bd002e 0x6fc265828d05f2 0x1f62638041036e 0x23c400384470ebd)))) (q (q (q (w 0x4bc14683e50f22 0x19c18d82fb0e66 0xbec00341718996 0x6fe1688530836f) (w 0xa340a482f50ebd 0x9cc17b41498082 0x9cc26286b684e7 0x5b411b8097007e)) (q (w 0x5c40db8175002e 0x52402084cb00ce 0x5c603783e880cf 0x9c13a87b90896) (w 0x111c027831b0396 0x8dc0a080a3014e 0xa3400d80170026 0x1ccc09780410996))) (q (q (w 0x8da00dc07d00ce 0x6c003809f00ee 0x8da00dc07d0292 0x5c42f34067838a) (w 0x4e009802680ef 0x504013c017000d 0x644033818d013e 0x13c18d80770082)) (q (w 0x28c0538275068a 0x6340d98067013e 0x104265828d0322 0xda2033c01b06f2) (w 0x4e009832f07d2 0x73c2f384c707d1 0xde402080070026 0x6fc22381cb0036))))) (q (q (q (q (w 0x4e0648067051a 0x151422a83f50861 0x73c13b881f01ee 0x179c22682290b02) (w 0x53c1ef803f07d2 0x1040a6816502c6 0x6fc223801b06f2 0x1de0648067051a)) (q (w 0xde41ef83e90451 0x27c03382790036 0x4e03b8013051a 0xfc40e7836908b1) (w 0x177c2f385810862 0x6fc2238145007e 0xfe0098067051a 0x36203bc07306fd))) (q (q (w 0xfc0098077026e 0x9a009c28d0036 0x159c3ea82370e82 0xa340338013014e) (w 0x3400340138082 0x10400980c7013e 0x1aac2d686ae801b 0x44c25386b28037)) (q (w 0xf6c00d8157039a 0x16c29680cb0a3e 0x6fc02789290382 0x5340b08165036a) (w 0x30c0208031001a 0xdc0638097014e 0x3614684cb0026 0x147c16d851903c5)))) (q (q (q (w 0x8c4051893304f2 0x211c06d82030f32 0xa3412a818d02ca 0x6e01589248027) (w 0x9e14680a70105 0x12e201fc5430241 0xa3438c83750322 0x150c2b1404184ae)) (q (w 0x19e10685ee80b7 0x1de14683750971 0x5d425184710d0d 0x81c0e181cb02ae) (w 0x12c02681910376 0x29c146802b004e 0x64403b4027801a 0x1d0401380070faa))) (q (q (w 0x1a441468567014e 0x6f43a08606804f 0xa3413c81910ace 0x20e203bc691014e) (w 0x65402781190632 0xc43b787190322 0xa3406b8909006e 0x1f603b8691014e)) (q (w 0x46c15982f1004d 0x9c203ec07700fa 0xe434c40c78496 0xb8c10381c302ea) (w 0x9c14680b50322 0xac03e83d900ee 0x29c14680830d22 0xa343a080070d22)))))) (q (q (q (q (q (w 0x9e34880a70ace 0x9e01380410d21 0x106325800b0ca9 0x13c16c82c90c85) (w 0x22c067810d0012 0xe5c01780410caa 0x1ac01582b3004e 0x19c411402f851a)) (q (w 0xbe1468003005e 0x9c035c3a70ca9 0xf942df864880ef 0x13c018800901ae) (w 0x10432a807705b6 0x1d041c585470ac2 0x217203bc027051a 0x44402782e90012))) (q (q (w 0x1584020807b0e42 0x1c12b85650a8e 0xbc006828d00ee 0xb64171806a8013) (w 0xfa2004c0270012 0x83406980cf006e 0x9c1cb828d0b96 0x240c68191005f)) (q (w 0x1c1b880a880d7 0x19c041807f009e 0x6340358077851a 0xba004c0090322) (w 0x1cec13c819100ee 0x452004c28d0012 0x28c04b839710e2 0xbe01383bd0012)))) (q (q (q (w 0xef42a6842d0011 0x9c0178655082a 0x4c16280068013 0x1ae1468799005f) (w 0xfe2017c28d005d 0xa3412a81651206 0x11a42b280070372 0x1de14686550ac2)) (q (w 0x95c04f806707f1 0x195403b818d000e 0xf9c19b4067851a 0x4e40694077806e) (w 0x1c2c683e300f6 0x2414681b90026 0x1aa033c06708d2 0x19c04f80a30372))) (q (q (w 0xb941fb406788d2 0x64020847d0b12 0x4c448480cf07c6 0x6e4017806b0146) (w 0x42348009051a 0xbe03381750056 0x50c027819106a1 0x241f188ed01b2)) (q (w 0xadc3214041851a 0xe3431489390802 0x1041a2816d04de 0x27c01786510006) (w 0x3640a1804f01aa 0xa3400483e311da 0x18a43a586548007 0x1c12a81ab07f2))))) (q (q (q (q (w 0x36404f81430006 0x194414680d511da 0xe00483e3005e 0x158449485651209) (w 0x1942020c191051a 0x10432a802f0e96 0x10631480030056 0x74c0aa84eb0ea1)) (q (w 0x8bc0c8825502c2 0x147c0f24067809a 0x19c00383710aca 0xbc14681910082) (w 0xac01b800907c6 0x4c4069402b8006 0xc4015804f0146 0x241f1828d0006))) (q (q (w 0x242c44003810e 0x2d400180390caa 0x109c4d6402b805e 0x208c29a859d0b3e) (w 0x19542b0800907f2 0xbc05a80030072 0x3cc22c40418056 0x50c018806901b2)) (q (w 0x1c0c0856480cf 0x314008874f0e82 0x33a008c027051a 0xedc03380110bda) (w 0x1a400a806f0c92 0x1e641b4831b0aae 0x19441cb828d022a 0x19542b080270c96)))) (q (q (q (w 0xbc05a80030072 0x50c01880490056 0x1cda001c0090082 0x9e2004c0490212) (w 0x14b447f80710222 0x1a3a002c005009a 0xacc24f800b8016 0xf41f2800504fa)) (q (w 0x1e400480cf01a6 0x28c024824b0002 0x1a62002c2870b9a 0xe02004c2870b9a) (w 0x4613c827d033e 0xb41f284110071 0x9ac04880cf01a6 0x28c143824b016a))) (q (q (w 0x2140868009000a 0x150c2a08038800b 0x14008803a802b 0x92c05a8009002a) (w 0x16051804d050e 0x26143824b00b9 0x1da00ac2310ad1 0xcd4269402b898e)) (q (w 0x73c2238800805b 0xbf2017c28905a2 0x4cc17e4031827e 0x16242ac403b8b02) (w 0x17622f85e08083 0x122424681ff030d 0x8040fc82ee80cf 0x1be2c4843680d7))))))) (q (q (q (q (q (q (w 0x86a020c5750081 0x1d140ab80730802 0x154a03bc6e10dd6 0xe7c01740798b02) (w 0x42c027402f832a 0x1fe29388be80fb 0x20e22f82590a79 0x15b429f86db00ed)) (q (w 0x16602c85b480ef 0x3a201cc0330071 0xa442f8408b8002 0x2341c64091811a) (w 0x2a61f085a68147 0x3161b683d5071d 0x3261b683ad0651 0x32e1b8836d0165))) (q (q (w 0xb1a06bc36d07d9 0x35c1c640db8ade 0x1efc33840d78726 0x1760b2805c81d3) (w 0x356069894501a9 0x1752079c49306d5 0x16dc2e740f7825a 0x122a033c0670046)) (q (w 0x1d9c2fb41098402 0x43625682ae8217 0x187c2f988f90c39 0x77c10583608223) (w 0x65425a411383c2 0x209c31841158992 0x48631184568233 0x40a02bc0570601)))) (q (q (q (w 0xc3c2974103882e 0x4b61fe8381032a 0x18c2097c30f09e9 0x940f5413182de) (w 0x17442dd81d0804b 0x47c46c81590b82 0x920a0c21d05e6 0x7ec0ac81ad0966)) (q (w 0x220446c82ef03fa 0x1b840a04025843a 0xcfa012c159004a 0x12dc4c9836f0696) (w 0x5160b386308283 0x18120a4c3630a51 0xfc422b414d8dae 0xd8c1f385390292))) (q (q (w 0xd740608450829f 0x1902060c55b018a 0xd8c09041618006 0x59e27086308243) (w 0x121204dc21f0135 0xdf424d416d8a86 0x5c626f834082df 0x16ba0c3c1f30ba5)) (q (w 0x4ba0cfc247056a 0x95c29e402f805e 0x1d6c2be412f9312 0x14520d5c53f0a6e) (w 0x18c20d9c3630982 0x1c243ac41b5855a 0x5520dbc3d906da 0x556232818b03b6))))) (q (q (q (q (w 0x18c20c5c1e70561 0x8c4318416b82d6 0x6ee27186308373 0x18c20dec4db0c61) (w 0x79c0ef41bf83e2 0x5f60f3817c8383 0x18c20e2c1d70c61 0x7b431841cb83b2)) (q (w 0x73e0e98630839b 0x18c20e8c1d50c61 0x1d5431840438086 0x75639c863083a7) (w 0x18c20ebc8c30c61 0x12fc31841d989ca 0x3f607e863083b7 0xd2095c12b0c61))) (q (q (w 0x7a4318403583ce 0x78624a863083bf 0x18c20f1c35b0c61 0x12c4318413b8276) (w 0x7ae26e863083d3 0x18c20f6c1e70a11 0x89c318417982f2 0x5600a863083e3)) (q (w 0x18c2089c1e70225 0x76423d401b8036 0x197c01985f883b3 0x6446741e78cb2) (w 0x130c28c40198712 0x11940e284d283e7 0x1804019869a838b 0x9601281b083f3)))) (q (q (q (w 0x11e44ab80170e45 0x168a08cc1670232 0x137c23341b18a7e 0x6c43cb833f0636) (w 0x130418281290152 0x4a61f083630a7e 0x143a0d8c1891151 0x16040a441fb8b72)) (q (w 0x7f614382a88293 0x1432100c1b90aa5 0xea101c58112ba 0x13a420e858b0566) (w 0x80c01dc5490ad6 0x59c2434203874a 0x18c29585d6840f 0x12406540638902))) (q (q (w 0x73c423403d807a 0x10341c74049832e 0x1ec1b888bc8197 0x65e29f8305046a) (w 0x73e20080870719 0x1ba105c2810d31 0x1d2c34c406f86c6 0x1294177821700de)) (q (w 0x1852037c4ad0c36 0xb0415a86990082 0x1294309806f0566 0x1624112817a8083) (w 0x1041c0874b0d32 0x120c1354041894a 0xcb4067406f8a82 0x26c4c640d381a6)))))) (q (q (q (q (q (w 0x12da04dc247056a 0x35210dc36d07ae 0x262c15f4225813e 0x1f2113c08d096e) (w 0x1f613d827d0336 0x3120e8c1d109a5 0xd82114c073081a 0x102c3d8422f8336)) (q (w 0x109402742318a7e 0xdcc0bb835e846b 0xc541ac849d0a4a 0x1e5c19f42378702) (w 0xc1429287db06de 0x9662b585fc84ab 0x121a137c7a50179 0x54426942718db6))) (q (q (w 0x8140fd89a282a3 0x1c41c386c683f7 0x2ac1b683fb07ea 0xf8c202838e80e3) (w 0x3cc285420586de 0x11c02881ae81e7 0x6be211869880a3 0x23dc28e856d0d89)) (q (w 0x91436242738052 0x18ea139c8f704e6 0x12241a442758052 0x5dc287427789d2) (w 0x186426182770d12 0xc8c18f8021069e 0xd241fe803482ef 0x12cc254861903b6)))) (q (q (q (w 0x9cc34a853f02ee 0x1ba415980330d1e 0xf4409182f3042e 0x26fc25d40358052) (w 0xc7c20984a901c2 0x14fc28a834f0872 0xc8c010861881c3 0x189407084a30986)) (q (w 0x196c200866d0ace 0x203c141824109aa 0x10cc31d87870582 0x45c34680350d32) (w 0xcc34782ed06da 0x85c37482730d2a 0xa41e8812305e6 0x12a402985b08043))) (q (q (w 0xc5c03184810bd6 0xd634c86910d1a 0x19b43db821f0c59 0xefc01a830500ee) (w 0x8434885050206 0x9cc34a80330d1e 0x1ba409182f303ee 0x1472010c02907a2)) (q (w 0xd6014856d048a 0xdb43cb8231067d 0x1a4405483050982 0xecc1e983c30d1a) (w 0x171c1aa40638a7e 0xc8c18f806b0352 0x12a40298489091a 0x1b7c28d815704e2))))) (q (q (q (q (w 0x18c29f826504d2 0x84094868d0052 0xcc34782730d2a 0xc840fb805880d7) (w 0x2dc05c82f305e2 0x8a4348839d0132 0x18c094868d00d6 0x1a3c34a853f0042)) (q (w 0x8613980290066 0xb202cc5890d31 0xe9400d402d8396 0x564012401b8372) (w 0x18e1a48698804b 0xd82035c3c70d1d 0x1de18e845d0776 0x26629f833d0239))) (q (q (w 0x159c05684250755 0x2b621086988153 0xc5a05bc07b0449 0x2e601384f3072e) (w 0x232a070c1ab032d 0x21ba08bc52d0a3e 0x28a059c0b3115e 0x111445a40a387c6)) (q (w 0x476296851f087e 0x1a3201cc0390d1d 0x92c27c415987a6 0x65e2a081ee82ef) (w 0xfa044c5410111 0x130c2ee403f812a 0x6a618e8312812b 0x4a03cc23900f1)))) (q (q (q (w 0xa2401740138986 0x1260a28048805f 0xb20d5c3e5044d 0x15e4317402d8aee) (w 0x68e26181a28397 0x4820ecc14503b1 0x12bc020412187ce 0x1f61c0807c8083)) (q (w 0x16aa0bfc66b02fd 0x155c2eb41ef863a 0x45605c811483ef 0x4620a7c581029d) (w 0x14dc12a41198a7e 0x600080b6842f 0x1c205bc4650341 0xf041cc407184ae))) (q (q (w 0x896010829e8343 0x3020e4c5570391 0xf5c38840c187c6 0x8a62ba8698844f) (w 0x1a62118c5610d31 0x15c434c42558abe 0x9c62b9869884d3 0x1a62139c3af0d31)) (q (w 0x16a434c42778b1e 0xa0616e869884f3 0x1a62141c5990d31 0x13dc34c429f89e2) (w 0xab62ca86988553 0x1a62158c5970d31 0xb3434c42b585a6 0xafe20d8698856f))))))))) (q (q (q (q (q (q (q (q (w 0x1a62162c4290d31 0xb8c34c42c785ca 0xb3616a86988593 0x1a62168c2d70d31) (w 0xb7c34c42d385c2 0xb5e27d869885ab 0x1a6216cc3cb0d31 0x109c34c42db8afe)) (q (w 0xb7e2d0869885bb 0x1a62170c59d0d31 0x166c34c42e38b3e 0xba62d2869885cb) (w 0x10ca17ac5850861 0xaa417042f78b0a 0xbee0de81f085f3 0x16ca104c7990411))) (q (q (w 0x10c034413d827a 0xc06140871a8087 0xc3e043840d0719 0x1cba189c28105c1) (w 0x101439743158812 0xb54140819c8643 0xa0604382c2833b 0x32e1f180870195)) (q (w 0x212a161c37d0c11 0xf5412a81af044e 0xdf4110422786da 0xca61d888328443) (w 0x39619f80e506ed 0xcb61388269067d 0xcbe1b1837d0671 0xcde02c823105c9)))) (q (q (q (w 0xce6196820b067d 0x642ec433d80b2 0x661f380370c16 0x131c1b185810e39) (w 0xb44166804e8683 0x19ac1ed8394859b 0x18021a4c08d0a86 0xc4a1a5c3570792)) (q (w 0x95417243138462 0xb241704351835e 0x7742ff43558462 0xfc417a828283bb) (w 0xbd637f84570a22 0xe3a1abc1630e19 0x1540c340ef81de 0xbbc07d86f90f06))) (q (q (w 0x9142b782bb111e 0x18c13c82e080ab 0x8f413c82fc81f7 0xd341a88316830f) (w 0xbf601086468577 0xd66337810d0ced 0x1a521adc09b0cc9 0x2c41ad436b855e)) (q (w 0x92c1ac836b0efa 0x1942f1830712c6 0x94400380330d1e 0x22a417e824d049e) (w 0x22a417e435985fa 0xcc206868e86b7 0x1a3c091840c86d7 0x106408343738066))))) (q (q (q (q (w 0xbcc178821f0432 0x10041b9835b06d6 0xbf4126824b06b2 0xbc60d782e2849b) (w 0x9cc166832d01f5 0x5e409781d686b3 0xe8a097c45d028a 0x75e1c2830d0ede)) (q (w 0x17da1b5c13908a1 0x6bc1f1864d0fc6 0x190422a8459048e 0xadc15a83690c86) (w 0xcfa123c2b3059a 0x19b21b9c1bd0376 0x1d2c01680bf00aa 0x1a543c384d50776))) (q (q (w 0x7d4177402d8cfa 0x24ca02ac7610e5a 0xd5c09581cd1306 0xa142b18065031a) (w 0x1960b585430496 0x4d402782c900f9 0x7f40cd83c480fb 0x9ea095c2870aca)) (q (w 0xda41ac41358592 0x636031851312c2 0x66e22a86ff0a21 0xd0a0e6c2f508b1) (w 0xb6c0c6405f80be 0xc020c6c239074a 0xb7409041f584a6 0xbd637f844e84a7)))) (q (q (q (w 0xdf4110896106b1 0xb5417c422184f2 0xb4c02742d58452 0x22a43224215842a) (w 0xbe614f835485a7 0xc4a180c0590c41 0x1f9432343138452 0x1a5405f86468687)) (q (w 0x13a1abc8a906ab 0x1862021c3c50086 0x22c07c435786ae 0xc4416e80ad0c5a) (w 0x188429184530c4e 0x21c206813900b2 0xc0a045c3e3061e 0xd5c020861902b6))) (q (q (w 0x10605a86950cfa 0xb7408e82d5009d 0x148c22c845306d2 0x1b8419540f980b2) (w 0xb7a08ec69502ba 0x474169415b8592 0x191c01085fe823b 0x624020811d1152)) (q (w 0x183a020c6190d2a 0x134129411d87ce 0xb7421f82fa809b 0xa7c1a8415d853e) (w 0xaa40ad425384d2 0xb0c1a384e682b7 0x18c1be832f092e 0x102c1c642a984e6)))))) (q (q (q (q (q (w 0xf84190833f0476 0x78603181e08477 0xb8a09ac1910269 0x9541148351042a) (w 0x1341044191835e 0xb261b18063042b 0x1a3209ac2310269 0x78434883b90392)) (q (w 0x72623684d50402 0x7840de81bb0671 0x6ee34781c9094a 0x6ea0dec0330bfd) (w 0x101c20741bb80b2 0xf740d7813908a6 0xbd42a941c984a6 0x50c2de41e186c6))) (q (q (w 0x6ec02c81c88287 0x1a3c0de86950082 0xc6c03141bb8cfa 0xd8c026802b0412) (w 0x1a341b18214837b 0x57c4b9847300c6 0x72602c84d70c8e 0x43432e809b0e05)) (q (w 0x69402c81c9037a 0xdc02c82a8837b 0x25cc346819507ce 0x1040de810d09ae) (w 0x4720e4c6950cfa 0x188c02c868d0032 0x724001824b026a 0x1a540de828d021a)))) (q (q (q (w 0xb22001c67d0082 0x2c4337401980b2 0x7841158120837b 0x1640a18191037a) (w 0xf740d78695021a 0x7740dd80410006 0x22e04580038cfa 0x103431080f90315)) (q (w 0x16400183e30272 0xb9437f895081f3 0x110c13482d705be 0x3642c986230892) (w 0x23433581e5071e 0xf8c02085430522 0x3e404540d98006 0x67c2fd408b81b2))) (q (q (w 0x22e04585fe81b3 0x150c2068093071d 0x486454864681f3 0xabc25682a70379) (w 0x1a541ad86470287 0xc020c5c67d0042 0xc1c003815501ee 0x3e41c683710d9e)) (q (w 0x24c0c583e10476 0x191c2a1824d081a 0xc33e80210082 0x1060da80038116) (w 0xf8c134859310bd 0x102c291408b811a 0x1a540c4804081ef 0x133405940f98c32))))) (q (q (q (q (w 0x11407884e70e7a 0x111c2a283eb103e 0x194c2fc4045836a 0x1bfc02283e3048e) (w 0xda41a08511039a 0x6bc0a382b50d2a 0xaac15682830562 0x3e40da82d1088e)) (q (w 0x11600182cd05b6 0xda41a083eb0399 0x2ce05a8147088e 0xb6c0c68973048d) (w 0x103426b82cd028e 0xaac0da80450166 0x6bc14182d10d2a 0xc16682db01f2))) (q (q (w 0x4f414f840e808b 0xb6c1b4819b08aa 0x51c07c82d1088e 0x1160228003059a) (w 0x634412815f0c8d 0x3e402084d7051e 0x8e401886950006 0x11407c800305b6)) (q (w 0xc612a82f08007 0x9ea020c1b10d29 0x1160d6818112e2 0x1a2059c4d70b05) (w 0xd52034c04f078a 0x3e630c80418082 0x73c09ec75f0689 0xdc263856911f6)))) (q (q (q (w 0x160c347414787ca 0x57e36b85f482ab 0x15415e82670b85 0x7d202ac3cf1176) (w 0x15432d866d00ce 0x4940d280290e8a 0xa43544055879e 0xc920c5c57b024b)) (q (w 0xc8c033828d003a 0xa402a818b0cb6 0xf3c0dc81a50c8e 0x762ff88a908da) (w 0x51a014c7450d89 0x494346865b051a 0x22a432380290af6 0x17fc00e846d0372))) (q (q (w 0x1b5c362401d80d6 0xa340a3868c8053 0x98c370877f06ce 0x6e4014846b0fca) (w 0x67c0474029895a 0x694454802902c2 0x11ac37085f48053 0x17e202ac02902be)) (q (w 0x69403282a701b2 0x19402a85f680cb 0x1ac00e84a30052 0x19f407c80030d2a) (w 0x3ba00ec67d06b6 0x532014c09107ca 0x1a5447b864509ae 0x23dc3234055803a))))))) (q (q (q (q (q (q (w 0x1a5400e814300cb 0x1a3c2a1866b0052 0x19414880850166 0x3e434a8003003a) (w 0xbf447b85f68053 0x5bc1f9839080cb 0x23e2a1836d07ae 0x1fb2048c0bb0bfd)) (q (w 0x43434680910b92 0x160c34785430126 0x4340fc409189ae 0x1c05580c68167) (w 0x55c0b183ed12fa 0xa1401f805b02fe 0x434300865d049a 0x42a01fc0b30126))) (q (q (w 0x1eda02dc25f0dae 0x87c0bb86610206 0x1b5c17982b30432 0x16c3f581230dd2) (w 0x24c031808f0d92 0x16c25282ae80b7 0x194048803f02aa 0x1a5402a802909ae)) (q (w 0xe00e80f90006 0x2c4301401d8556 0x7400186950aba 0x1874006865e803b) (w 0x8b4110868c8053 0x18c13980fb05a2 0x88411c817a807f 0x14d4237405580c6)))) (q (q (q (w 0x258411c861a80b7 0xfc114832d00aa 0x18c13c84a3095a 0x1a5400e800311fa) (w 0x15615b80fa807f 0x62401f40658452 0x194321403f8d2a 0x9cc00186950162)) (q (w 0xc155803f003a 0xd82001c003036a 0x76139833505b2 0xfe29e825507d9) (w 0x1a5426b87870005 0x23433581e480cb 0x1d61e68074811f 0x6d2048c8a30005))) (q (q (w 0x8433e40ab80ca 0x19409085ff0163 0x2c605886468167 0x402059c0ab0165) (w 0x1d3c0fb81ff0b0e 0xc34a868d0342 0xc9a05dc027016a 0x2941b2827f0186)) (q (w 0x145c0ca801b0856 0x19f405d83a50702 0xf8c05581b9062e 0x9c1cb828d00ca) (w 0x4f42ec401b8166 0x131c01b801511f6 0x1940dc828d0036 0x19f200ac0b307c6))))) (q (q (q (q (w 0x147c060401b8156 0xdb41f1897b1096 0x1ff43168418814b 0xc6420680a50826) (w 0x296001854900ca 0x191c32d82c10191 0xc1f1856b014a 0x196c3ae8690814b)) (q (w 0x29605280030c8e 0x1bfc0df837b0749 0xe3c31381d30386 0xa441a4808f0cd6) (w 0x2942a1808d02d6 0xf8c03281b90036 0x71a047c0150166 0x129439f81570f82))) (q (q (w 0xbac0ef8068814b 0x15e407384610c46 0x27419f84050e5e 0x67c32181e90bb6) (w 0x1ec17f836302c2 0x3f405281eb000e 0x2ac2a480150cfa 0x6e426386950006)) (q (w 0xdc2ec830700ca 0x56059808f07c6 0x118407286230085 0xcfc202872f00fe) (w 0x1c03d8015005a 0xbfc18380a503d6 0xd8c26380370bb2 0x152405983e3011e)))) (q (q (q (w 0xc34a81b90156 0x22a200ac61900ca 0x10400a402d80ca 0x5401c801a802b) (w 0x6e04880158006 0xfba01ac0350cd9 0x196c1468027059e 0x9d430c82410486)) (q (w 0x21c0168647017e 0x1a5434785490166 0xe00d80150006 0x29c000838b001d) (w 0x3414583d9099e 0x3e09d80028003 0xd3200ac8a70cf9 0x9cc19983a100c6))) (q (q (w 0x13f419e401b8006 0x9cc199831d0132 0xcb40b6402d8006 0x11fc20f83170616) (w 0x14fc1d081730036 0x3b200dc0030666 0x121429e831706e2 0x18c04c832d069a)) (q (w 0x9cc199853f063a 0x78c00140398006 0x2640fd83608083 0xc740b38063040e) (w 0xc13983330a7e 0x1eac2aa801a8087 0x6e00183330742 0x5cc24c863904d5)))))) (q (q (q (q (q (w 0x14fc1d087ab0522 0x196001808d0666 0x93c18b85e5000d 0x6ac1a6853b04a2) (w 0xccc18e80630072 0x13ba034c00304e6 0x452047c003011a 0xbe001802f0512)) (q (w 0x246001853f01ad 0x27c39083fb067d 0xd7c3b784fd00f6 0x78c0b3831702f2) (w 0xccc29f831d0132 0x404ec0030702 0xf943cb8140814b 0xc7429f8305053a))) (q (q (w 0x14fc00140ab8006 0x2ee18280028167 0xa05fc5410005 0x130c00140c182e6) (w 0x31e0b380028187 0xa064c45d0005 0x11e400140d788fa 0x396186800281b3)) (q (w 0xa073c4770005 0x11d400140ed8616 0x3e6260800281df 0xa07ec1690005) (w 0x594001410182ea 0x42e23f80028207 0xa086c4d90005 0x38c00141218f56)))) (q (q (q (w 0x4964df800281c7 0xa09dc6690005 0x1b2c001413d8bd2 0x51e24880028287) (w 0xa093c1270005 0x120c001414d832e 0x57e1af800282ab 0xa0b0c4870005)) (q (w 0x264c0014163863a 0x59e20f800282cb 0xa0b4c3330005 0x224001416b8536) (w 0x20604080028113 0xa0b6c7970005 0xcc4001416f85ce 0x5d60f7800282e7))) (q (q (w 0xa0bbc4990005 0x254001417b8706 0x5fe0d48002812b 0xa0c4c20f0005) (w 0x5c4001418b8346 0x64614e800282e3 0xa02ec05d0005 0x20c00140138026)) (q (w 0x4b609680028107 0xa0cac1db0005 0x12dc0014115822a 0x5060a08002832f) (w 0xa0a2c1450005 0x5e4001419b83b2 0x67e0d9800282f3 0xa098c1310005))))) (q (q (q (q (w 0x86c00140498092 0x46608c80028343 0xa070c0e10005 0x81c001406f80de) (w 0x6a60f980028347 0xa05cc0b90005 0x1dc00141ab846e 0x6c610b800280ef)) (q (w 0xa094c1290005 0x4bc00140998132 0xe0eb8002825f 0x186201cc24b0071) (w 0x45430c41b3850a 0x17fc00a80b30366 0x20e2bc8082802b 0x43c22983690469))) (q (q (w 0x68a087c58102c6 0xb141ff41158166 0xc5400383ed01be 0x262405982710812) (w 0xb640a8801c81bf 0xdcc06c812504d2 0x7609881690166 0x89c196806d0a79)) (q (w 0x2624003802d062e 0x24ec085818f01da 0x5a405983a50242 0x82a016c16704e6) (w 0x26402c801d065a 0x3aa00ec16902c6 0x8cc336863b0486 0x15433e406d8a9e)))) (q (q (q (w 0x1b4114853d049a 0x19b434883ad06da 0x2cc0b48233077e 0x15632d854f0bfe) (w 0x1862036c6db02d5 0x56403680eb912a 0x15ac05981670d1a 0x1a340ac80ea80db)) (q (w 0xd0c040c0810182 0x196c03680eb82ae 0x452036c0550bfe 0x6c14b401d803a) (w 0x225430c802d031a 0x17fc0b3868d02b2 0x154075806d00aa 0x64200dc5ff0cb6))) (q (q (w 0x1c4092402d92ba 0x5141dd834500ab 0x2640d180f301b2 0xe04059816902c6) (w 0x1c60ba833e80db 0x64406c8055062d 0x1561c080b302d2 0x20206cc2ab0c8d)) (q (w 0x13540c88161002a 0x191c00780d90f0e 0x3e2ff801b0166 0xb41e888950d19) (w 0x8433e802f0c32 0x2cc00d85ff001e 0x1a340ac8894802b 0x186400a81290103)))))))) (q (q (q (q (q (q (q (w 0x3c010867d005e 0x3e2ff801b0166 0xe4323802103a9 0x13442ff801b001e) (w 0x1864040819109aa 0x191c010867d005e 0x6c05985ff0072 0xa8c323400f801e)) (q (w 0x196c3b1863b0486 0x10d432340158a92 0x1d8a00dc00f00ca 0xbe2a48021854e) (w 0x186401781a70c8d 0x5433e82c10036 0x3a00ac65b0a92 0x6e00a80b3014a))) (q (q (w 0xbe0b081ed02bd 0x40068191062e 0x257412f80b3001e 0x600a80d90036) (w 0x274063804100d9 0x400a82f7001e 0x110421f85148037 0x5141d580dd036e)) (q (w 0x68c053836d0152 0x2cc0b1809d018e 0x6c00783e30702 0x6042c8401b802a) (w 0x55c07e8007035a 0x87434689870966 0x19404686190112 0x2cc323867d011e)))) (q (q (q (w 0x38405c4039801e 0x13540174065801e 0xf64017c787062e 0x19412f800f0166) (w 0x5f40cc807680db 0x1dbc1fa8189067e 0x29c1b683ab0276 0x1941c0800f0166)) (q (w 0x1de0b181690132 0x2cc016806d005e 0xb601c806504be 0x5a40b1809900e1) (w 0xb400d402f8166 0x1212000c0150002 0x104021401584b6 0x6e00080b3032a))) (q (q (w 0x72c041813b000d 0x72016c0b306de 0x191a00dc0010036 0x400ec00f00d2) (w 0x6440e787f08073 0x10600780bb07ca 0x48421d8015062d 0xd3400780b301c2)) (q (w 0x88c174401582d2 0x20c016819d07ca 0xd8400a802f06de 0x5a40318163069a) (w 0x8a4139800f0166 0x134a00ac01d04be 0xb140c4833f01ce 0x97403d87310722))))) (q (q (q (q (w 0xdb424283290226 0xd84196831707b2 0x18c0b18099069a 0x9cc00780b302d2) (w 0x7412f80150082 0x5f200ac01b0002 0x1540034017802e 0xd341968179025e)) (q (w 0x26406381a308c6 0x2cc0b4806302c6 0x6e00a800104e6 0x7600783d900ed) (w 0xc5c0b380170155 0x58c231834d003a 0x9cc007816900c6 0x6c01c825f00ca))) (q (q (w 0x352000c001002a 0x2cc1c78193007a 0x1d14338400f828e 0x10f200ac40101ea) (w 0x434740178002 0x8f41ac401b878e 0x18c13c8221024e 0x6c4ae8078803b)) (q (w 0xbe005867c805b 0x17fa016c001005a 0xb400e40399092 0x79c1218038807b) (w 0x6432380010d1e 0x6600d802d007a 0x1d406d83ad0c99 0x192c32085f70c86)))) (q (q (q (w 0x1a3a016c00102d2 0xb406880010072 0x80a016c2a5074a 0x6c01682390526) (w 0xe6000802e805b 0x16415d402d805a 0xf6139816900c6 0x18c02c81710659)) (q (w 0xf601e852102d2 0x6c1d28019005a 0x53c0bf840e8033 0xdf42c0814906c6) (w 0x90c37d8618805b 0x6432381b50cb6 0xbe000802f0033 0xb0a020c1630079))) (q (q (w 0x18c02c811d0dfe 0x1a3c33e80330bfe 0x17fc09c80410002 0x64347867d0066) (w 0x66000801b005e 0xd8c093817f0679 0x18c0b18059007a 0xce1558038805f)) (q (w 0x6600d802f0032 0xf609983dd021d 0x1ac2020c2890259 0x5405e40438002) (w 0x40ee864b0c3a 0x1561378610802b 0x4fc13082a50002 0x17cc41d861480cb)))))) (q (q (q (q (q (w 0x40ee80f5017a 0x984152801500ca 0x5600b813f0032 0x42b5804100a9) (w 0x156152813f0a92 0x100405e80410c39 0x15ac2a48001101e 0x1041a580428083)) (q (w 0x5415280550002 0x19f400b8019027e 0x8ba00ac00103ba 0x5e1c08169057e) (w 0x5400dc01b005d 0x6ac1da864c802b 0x5400c80010c96 0x34a020c015005a))) (q (q (w 0xe6c04b89590a66 0x13a41a6896b0566 0x5a435383bd04b2 0x6414583810002) (w 0x640d58043826e 0x1b74108405586fa 0x100c0068001036a 0x10400a801900aa)) (q (w 0x7600e8015005a 0x10c12282cb0ce1 0x9b400080290df6 0x6d40b188a30032) (w 0xa2016c647002a 0x12c11f402981d2 0x3405383dd007a 0x149c0af400d8516)))) (q (q (q (w 0x8f427f846f1226 0xd4c1a682130516 0xec0b1838102d2 0x3d40068317069a) (w 0x5a40b182a50052 0xbb41c0826d0002 0xb40da81370516 0x7400a80190c8e)) (q (w 0x3ec0c3805a801b 0x3415a828b0702 0x3600c8015026e 0x5605c803702e5) (w 0x3600d800d0071 0x1ab44bf401b8066 0x6c01780010d1e 0x54c13b85128003))) (q (q (w 0x44069805f00c2 0x1c04f812b03fa 0x58c00b834d009e 0x19f4002807d00c6) (w 0x6c125838102d2 0x3f400a8089050e 0x404282ab130e 0x600680bf0032)) (q (w 0x261c004809f02a9 0xe4c0808988800b 0x17405d80b302f6 0x4f40b681408013) (w 0x2cc05d83e5010e 0x24c0b2400d81f2 0x462008c3e1081a 0x561f280bb01f2))))) (q (q (q (q (w 0x5e32382a50069 0x66059840d0501 0x74200dc0810bfd 0x13c196833f0192) (w 0x31c0f8836906ba 0x13a416f80ad05ba 0x5a00ec001091e 0x17fc05880178556)) (q (w 0xb600b867c8053 0x82017c1dd0cf9 0x40498551029a 0x22a445386188043) (w 0x17fc014802d0042 0xde45480288067 0x1862010c0210051 0x4a4010801b8036))) (q (q (w 0x8600b802f0066 0x35c07280df0249 0xbe04980210286 0xcda019c14b0381) (w 0x186201cc29f04d2 0xfc18a40098012 0xbc19f80ef06de 0x2fc06080c3012a)) (q (w 0x3b419680290126 0x2404886190042 0x86410f81070802 0x8437487e105e6) (w 0x93409180370126 0x1eda004c029005a 0x86000856d0212 0x19b2004c0090bfd)))) (q (q (q (w 0x196c0d2802d0136 0xdc1538093029a 0x24008801b0052 0x2601681dd0052) (w 0xa042824011816a 0x2cc2a8880f0802 0x71200dc0010012 0x1c092829f04d2)) (q (w 0x4ec05083150722 0x2cc12a836d07b2 0x2400a8319018e 0x5434640298002) (w 0x1af40fb40158012 0x30c0dc831f069e 0x186400084a9018e 0x6c0148691002a))) (q (q (w 0x12240298046805f 0x12a42a588bb015e 0x4401140378002 0x12a401b80668047) (w 0x42a5800d0d1a 0xbc00d80090022 0x5bc346400d805a 0xbe0008009079e)) (q (w 0xbc30d81a10c3d 0x3600683bd079e 0x6e00d80290d21 0xcec0c18105008d) (w 0x24d4244848d073a 0x152c255801b003e 0x56000800d002a 0x19f4323821d0049))))))) (q (q (q (q (q (w 0x5400b80010956 0x3e40d8400d801a 0x341d9842f032e 0x1ba006c009010e) (w 0x5dc0c582910c72 0x186400ac0010012 0x24006801b811a 0x21fc124863a803f)) (q (w 0x4240c280470b8a 0x236408f8489091a 0x97c45488670fc2 0xb4000854b0956) (w 0x112006c00d003e 0x6a200fc23102ae 0x51c09280070206 0x32c206830f06e2))) (q (q (w 0x2cc10283e30c2e 0x960048017001a 0x6a40c481250ea1 0x34059820507c6) (w 0x92014c0c30012 0x3a012c009010e 0x64065840d06e2 0x2400683e30166)) (q (w 0x1c24062800e8033 0x2400683e30166 0x6941368018801f 0x940d2826d052a) (w 0xbe00b800d0252 0xcec1a7841306d5 0xf0400683e3063e 0x38a01bc0090002)))) (q (q (q (w 0xc269815d0066 0xe4064831305f2 0x1641188269053e 0x1bfc205880f067e) (w 0x23e434180370802 0xc6433f802f0cb2 0x81401284ab0252 0x2400b800d0166)) (q (w 0xe00480870002 0x191c4c48299071d 0xa40ab81030202 0x2400680b307c6) (w 0x9b414a8018804b 0x6600b800d0252 0x444006840d006d 0x116c30d80190c26))) (q (q (w 0xde40948319004a 0x460008011001a 0x46c31187e10091 0xd3c06a8451052a) (w 0x104c1ce831f012e 0x1924326833b0782 0x12ac0d280030a96 0x1fc06281290022)) (q (w 0xf8c3848147000e 0x5c00480b3001a 0xa5400740198002 0x140c22c400f802e) (w 0x66c0e286230a02 0x341f180b30092 0x892012c009021a 0x94014c0010956))))) (q (q (q (q (w 0x1c0928019001e 0x217c1c6807f0eca 0xc1f18709028e 0x440d280b3040a) (w 0x1034004800d0252 0xe0048087001a 0xa007c0090036 0x135405b40119152)) (q (w 0x49400281550cae 0x217c00382c10f0e 0x28c08b8709028e 0x8141f1840d05de) (w 0x340598003011a 0x443f821d034a 0x3c01680110012 0x6140578050800b))) (q (q (w 0x12ac17780ff091e 0x45a00cc001043a 0x15c170802111a6 0x198419f83c1053e) (w 0x16432e803101ee 0x8142a583e30252 0x3c25580b3011a 0x46c00680030116)) (q (w 0x400480ff0566 0x92c00f8986801b 0xbbc00c800d050e 0xc04680b30fc2) (w 0x24007821d0956 0xb400280110002 0x191a002c68f0007 0x16400e82b30de6)))) (q (q (q (w 0xc005400d8002 0x191c3168034801f 0x113c0d7831a8023 0x1641b183e70056) (w 0x13b200dc0090002 0x122405780230572 0x1a3432d84a90792 0x40d2800b0a96)) (q (w 0x67a00ec003000a 0x13400d87990dfe 0x7400dc00900b2 0x186200ec0030016) (w 0x7600e801f8052 0x44323802d00d6 0x25c25040218006 0x104c0ad839d0c46))) (q (q (w 0x6c1dc868d0676 0x152c013828d0026 0x24035800b00b2 0x6e0018001000a) (w 0x1ac00d801f0c8d 0xc0088021005a 0x4e009820c8037 0x3341bd80f1037d)) (w 0x406381310372 0xc2400d40238012 0x9600b86450cb2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,102),(1,213),(2,84),(4,152),(5,14228119617),(6,6641395372868736745513),(7,1040449),(8,1474604),(9,100616656593045),(10,12148088980),(11,193),(12,4648872270790176088097),(13,12080808082),(14,819707913102073901),(15,756657518318886957),(16,1491124),(17,1044935180450701356),(18,100067638919232),(19,100616656592982),(22,64),(53,1736801),(68,100617461899397),(95,2007221),(97,1908905),(126,12148056227),(154,6789226075725204103294),(156,10805780576),(280,16577388670),(336,74355690229874573739974759),(355,105015642677374),(435,100059450884140),(468,7084306410959777734676),(879,3691421716),(917,5839167508),(1008,35737148137504),(1069,783719254499467401),(1108,1482796),(1219,9002835366218879410324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2480834 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (w 0x2401280130035 0x6c03986450752 0x30c0114013802e 0x1844007800c802f) (w 0x5c009806b0c82 0xd9a006c0030036 0x1cc36f8265048a 0x191a006c01b001a)) (q (w 0x4c035800d003a 0x1cac013400d8006 0x7c002c009000a 0x1ac00680110c8e) (w 0xc00d80730026 0xb1c42d80ce801b 0x1cc09a827d0272 0x241188005051a))) (q (q (w 0x44323800b003e 0x1ac010809f04ae 0xc004800d005a 0x2415080008007) (w 0x1604480088003 0x22005c9870011 0x22a40014009810a 0xc0048014801b)) (q (w 0x196a009c6190023 0x3c00987e10032 0x1a006c02d001a 0x3f400782310002) (w 0xb400680050016 0x4400180bf0012 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h14 h28 h33 h56 h58 h60 h62 h64 h94 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u78 := (R u33 (R Z3966 u14 14) 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480834 := ⟨⟨⟨⟨⟨(R u65 Z21 65),(R u7 Z1149 7),Z2329,Z3948⟩,⟨Z476,Z1392,Z2592,Z4070⟩,⟨(R u7 Z714 7),Z1750,(R u120 Z2890 120),(R u7 Z714 7)⟩,⟨Z917,(R (R (R (R Z2141 u34 34) u41 41) u58 58) u170 170),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z917⟩⟩,⟨⟨Z161,Z1199,Z2411,Z3992⟩,⟨Z523,Z1499,Z2646,Z4108⟩,⟨Z775,(R (R (R Z1840 u34 34) u35 35) u164 164),(R u121 Z2931 121),Z775⟩,⟨(R Z968 u67 67),Z2201,Z3261,(R Z968 u67 67)⟩⟩,⟨⟨(R u78 Z284 78),Z1235,Z2464,Z4017⟩,⟨Z573,Z1560,(R u120 Z2685 120),Z4157⟩,⟨Z801,(R u101 Z1932 101),(R u121 Z2981 121),Z801⟩,⟨Z1012,(R u60 Z2231 60),Z3384,Z1012⟩⟩,⟨⟨(R u71 Z367 71),Z1296,(R u121 Z2525 121),Z4042⟩,⟨(R u78 Z635 78),Z1595,(R u120 Z2792 120),(R u78 Z635 78)⟩,⟨Z891,(R u120 Z2053 120),(R u121 Z3038 121),Z891⟩,⟨(R Z1072 u69 69),Z2260,Z3754,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1165 71),(R u78 Z2362 78),Z3954⟩,⟨Z480,Z1425,(R (R (R Z2615 u35 35) u49 49) u179 179),Z4074⟩,⟨(R u71 Z733 71),Z1754,(R u120 Z2903 120),(R u71 Z733 71)⟩,⟨(R (R Z943 u3 3) u17 17),Z2161,(R (R Z3232 u64 64) u191 191),(R (R Z943 u3 3) u17 17)⟩⟩,⟨⟨Z180,Z1213,Z2420,Z3999⟩,⟨Z531,(R u94 (R u78 Z1534 78) 94),(R u60 Z2655 60),Z4133⟩,⟨(R u78 Z785 78),Z1846,(R u121 Z2935 121),(R u78 Z785 78)⟩,⟨Z973,Z2218,(R u120 Z3299 120),Z973⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1256 u9 9) u17 17),Z2477,Z4022⟩,⟨Z579,Z1579,(R Z2697 u124 124),Z579⟩,⟨(R u65 Z840 65),(R u101 Z1938 101),(R u60 (R u57 Z3000 57) 60),(R u65 Z840 65)⟩,⟨Z1020,(R u60 Z2237 60),Z3390,Z1020⟩⟩,⟨⟨Z386,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2541,Z4049⟩,⟨(R Z651 u69 69),Z1603,Z2806,(R Z651 u69 69)⟩,⟨Z899,(R u120 Z2057 120),Z3105,Z899⟩,⟨Z1080,(R Z2270 u124 124),Z3824,Z1080⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u71 Z1172 71),(R u78 Z2373 78),Z3981⟩,⟨(R u78 Z484 78),Z1434,(R (R (R Z2620 u35 35) u49 49) u179 179),(R u33 Z4087 33)⟩,⟨(R u71 Z745 71),(R Z1761 u97 97),(R u120 Z2909 120),(R u71 Z745 71)⟩,⟨Z948,Z2167,Z3251,Z948⟩⟩,⟨⟨Z184,(R u120 Z1221 120),(R Z2434 u103 103),(R u33 Z4003 33)⟩,⟨(R Z541 u67 67),(R (R u94 Z1548 94) u126 126),Z2663,Z4140⟩,⟨Z791,Z1865,(R u121 Z2939 121),Z791⟩,⟨(R (R Z996 u28 28) u148 148),Z2222,Z3328,(R (R Z996 u28 28) u148 148)⟩⟩,⟨⟨(R u7 Z339 7),(R u121 Z1271 121),Z2483,Z4028⟩,⟨Z594,Z1585,(R u101 Z2742 101),Z594⟩,⟨(R u65 Z849 65),Z2029,(R u57 Z3010 57),(R u65 Z849 65)⟩,⟨(R (R (R Z1049 u5 5) u17 17) u53 53),(R u60 Z2242 60),Z3519,(R (R (R Z1049 u5 5) u17 17) u53 53)⟩⟩,⟨⟨Z436,(R (R Z1364 u28 28) u155 155),(R (R (R (R Z2565 u34 34) u49 49) u58 58) u178 178),Z4056⟩,⟨(R u94 (R u78 Z695 78) 94),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2834 120),(R u94 (R u78 Z695 78) 94)⟩,⟨Z904,(R u121 Z2100 121),(R u121 Z3142 121),Z904⟩,⟨Z1125,(R u101 Z2304 101),Z3868,Z1125⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1184,Z2401,(R u33 Z3985 33)⟩,⟨Z500,(R Z1446 u124 124),Z2642,(R u33 Z4101 33)⟩,⟨(R u71 Z751 71),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2922 57),(R u71 Z751 71)⟩,⟨Z958,(R (R (R Z2191 u35 35) u41 41) u171 171),Z3257,Z958⟩⟩,⟨⟨(R Z188 u67 67),(R u120 Z1226 120),(R (R Z2460 u64 64) u176 176),Z4010⟩,⟨Z548,Z1556,Z2677,Z4147⟩,⟨(R u78 Z797 78),Z1870,(R u121 Z2943 121),(R u78 Z797 78)⟩,⟨Z1002,(R u60 Z2226 60),Z3359,Z1002⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z1279 121),Z2487,Z4035⟩,⟨Z598,Z1590,(R u120 Z2780 120),Z598⟩,⟨Z875,(R u120 Z2049 120),(R u57 Z3014 57),Z875⟩,⟨Z1058,Z2253,Z3610,Z1058⟩⟩,⟨⟨Z469,Z1388,Z2588,Z4060⟩,⟨(R u78 Z700 78),Z1641,Z2843,(R u78 Z700 78)⟩,⟨Z909,Z2117,(R u121 Z3150 121),Z909⟩,⟨(R u7 Z1139 7),(R u101 Z2317 101),Z3943,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1158 71),(R u62 Z2341 62),Z3951⟩,⟨(R u78 Z477 78),Z1393,Z2593,Z4071⟩,⟨(R u7 Z722 7),Z1751,(R u120 Z2891 120),(R u7 Z722 7)⟩,⟨Z924,Z2145,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z924⟩⟩,⟨⟨(R (R Z162 u2 2) u3 3),(R Z1205 u56 56),Z2414,Z3993⟩,⟨Z525,(R u94 Z1527 94),Z2647,Z4109⟩,⟨Z777,(R (R (R Z1842 u34 34) u35 35) u164 164),(R u121 Z2932 121),Z777⟩,⟨(R Z969 u67 67),Z2205,Z3262,(R Z969 u67 67)⟩⟩,⟨⟨(R u78 Z287 78),(R u57 Z1239 57),Z2465,Z4018⟩,⟨Z574,Z1562,(R u120 Z2686 120),Z4161⟩,⟨Z802,(R u101 Z1934 101),(R u121 Z2982 121),Z802⟩,⟨Z1017,(R u60 Z2233 60),Z3385,Z1017⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u121 Z2529 121),Z4043⟩,⟨Z637,Z1597,(R u120 Z2795 120),Z637⟩,⟨Z892,(R u120 Z2054 120),(R u121 Z3039 121),Z892⟩,⟨(R Z1073 u69 69),Z2262,Z3756,(R Z1073 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u71 Z1167 71),Z2366,Z3955⟩,⟨Z481,Z1426,(R (R Z2616 u49 49) u179 179),Z4078⟩,⟨(R u71 Z736 71),Z1755,(R u120 Z2906 120),(R u71 Z736 71)⟩,⟨Z944,Z2164,(R (R Z3233 u64 64) u191 191),Z944⟩⟩,⟨⟨Z181,(R u120 Z1215 120),Z2427,Z4000⟩,⟨Z535,(R u94 (R u78 Z1538 78) 94),(R u60 Z2656 60),Z4134⟩,⟨(R u78 Z787 78),Z1848,(R u121 Z2936 121),(R u78 Z787 78)⟩,⟨(R (R Z991 u28 28) u148 148),Z2219,Z3300,(R (R Z991 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1265 121),Z2478,Z4025⟩,⟨Z581,Z1580,(R u101 Z2729 101),Z581⟩,⟨(R u65 Z843 65),(R u101 Z1939 101),(R u60 (R u57 Z3001 57) 60),(R u65 Z843 65)⟩,⟨Z1021,Z2238,Z3469,Z1021⟩⟩,⟨⟨(R u65 Z415 65),Z1338,Z2554,Z4050⟩,⟨(R u94 (R u78 Z684 78) 94),Z1604,Z2824,(R u94 (R u78 Z684 78) 94)⟩,⟨Z901,(R Z2059 u103 103),(R u62 (R u57 Z3106 57) 62),Z901⟩,⟨(R (R Z1097 u30 30) u150 150),(R Z2273 u124 124),Z3825,(R (R Z1097 u30 30) u150 150)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u71 Z1174 71),Z2382,Z3982⟩,⟨(R u78 Z485 78),Z1437,Z2627,(R u33 Z4089 33)⟩,⟨(R u71 Z746 71),(R Z1763 u97 97),(R u120 Z2910 120),(R u71 Z746 71)⟩,⟨Z950,Z2168,Z3252,Z950⟩⟩,⟨⟨Z185,(R u120 Z1223 120),Z2435,Z4005⟩,⟨(R Z545 u67 67),Z1553,(R u60 Z2667 60),Z4141⟩,⟨Z794,Z1867,(R u121 Z2940 121),Z794⟩,⟨Z997,Z2223,Z3352,Z997⟩⟩,⟨⟨(R u7 Z341 7),(R u121 Z1274 121),Z2484,Z4029⟩,⟨Z595,Z1586,Z2748,Z595⟩,⟨(R u65 Z851 65),(R (R (R Z2034 u38 38) u39 39) u56 56),(R u57 Z3011 57),(R u65 Z851 65)⟩,⟨Z1050,(R u60 Z2243 60),Z3545,Z1050⟩⟩,⟨⟨Z440,Z1381,(R (R (R Z2567 u34 34) u58 58) u178 178),Z4057⟩,⟨(R u78 Z696 78),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2837 120),(R u78 Z696 78)⟩,⟨Z905,(R u121 Z2102 121),(R u121 Z3143 121),Z905⟩,⟨(R u7 Z1132 7),(R u101 Z2307 101),Z3940,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1187,(R (R Z2404 u39 39) u45 45),Z3987⟩,⟨Z503,Z1447,Z2643,Z4105⟩,⟨Z758,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2925 57),Z758⟩,⟨Z961,(R (R Z2193 u41 41) u171 171),Z3258,Z961⟩⟩,⟨⟨(R Z189 u67 67),(R u120 Z1227 120),(R (R Z2461 u64 64) u176 176),Z4011⟩,⟨Z553,Z1557,(R u120 Z2679 120),Z4148⟩,⟨(R u78 Z798 78),(R u101 Z1891 101),(R u121 Z2944 121),(R u78 Z798 78)⟩,⟨Z1004,Z2227,Z3372,Z1004⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z1280 121),(R u121 Z2516 121),(R u33 Z4036 33)⟩,⟨(R u78 Z626 78),Z1591,(R u120 Z2783 120),(R u78 Z626 78)⟩,⟨Z877,Z2050,(R u57 Z3015 57),Z877⟩,⟨Z1062,Z2254,Z3613,Z1062⟩⟩,⟨⟨Z470,Z1389,Z2589,Z4064⟩,⟨(R u7 Z707 7),(R u94 Z1647 94),Z2847,(R u7 Z707 7)⟩,⟨Z910,Z2130,(R u62 Z3166 62),Z910⟩,⟨(R u7 Z1143 7),(R u101 Z2320 101),Z3944,(R u7 Z1143 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u71 Z1161 71),Z2356,Z3952⟩,⟨(R u78 Z478 78),Z1422,Z2594,Z4072⟩,⟨(R u7 Z723 7),Z1752,(R u120 Z2892 120),(R u7 Z723 7)⟩,⟨Z926,Z2148,Z3211,Z926⟩⟩,⟨⟨(R (R Z163 u2 2) u3 3),Z1209,Z2415,Z3994⟩,⟨Z526,(R u94 (R u78 Z1529 78) 94),(R u60 Z2649 60),Z4113⟩,⟨Z778,(R (R Z1843 u35 35) u164 164),(R u121 Z2933 121),Z778⟩,⟨Z970,Z2214,Z3263,Z970⟩⟩,⟨⟨(R u78 Z288 78),(R u57 Z1242 57),Z2466,Z4019⟩,⟨Z576,Z1563,Z2689,Z576⟩,⟨Z803,(R u101 Z1936 101),(R (R Z2998 u124 124) u126 126),Z803⟩,⟨Z1018,Z2234,Z3386,Z1018⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u121 Z2532 121),Z4044⟩,⟨Z638,Z1598,Z2798,Z638⟩,⟨Z894,Z2055,(R u121 Z3040 121),Z894⟩,⟨(R Z1075 u69 69),Z2264,Z3757,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u71 Z1169 71),(R u78 Z2368 78),Z3959⟩,⟨Z482,Z1428,(R (R (R Z2618 u35 35) u49 49) u179 179),(R u33 Z4079 33)⟩,⟨(R u71 Z739 71),Z1758,(R u120 Z2907 120),(R u71 Z739 71)⟩,⟨Z945,Z2165,(R (R Z3234 u64 64) u191 191),Z945⟩⟩,⟨⟨Z182,(R u120 Z1217 120),(R Z2430 u103 103),Z4001⟩,⟨Z538,(R u94 (R u78 Z1540 78) 94),(R u60 Z2661 60),Z4135⟩,⟨(R u78 Z788 78),Z1853,(R u121 Z2937 121),(R u78 Z788 78)⟩,⟨(R (R Z992 u28 28) u148 148),Z2220,(R u120 Z3310 120),(R (R Z992 u28 28) u148 148)⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1268 121),Z2479,Z4026⟩,⟨Z586,Z1583,(R u101 Z2732 101),Z586⟩,⟨(R u65 Z845 65),(R u101 Z1940 101),(R u60 (R u57 Z3002 57) 60),(R u65 Z845 65)⟩,⟨Z1022,(R u60 Z2239 60),Z3472,Z1022⟩⟩,⟨⟨(R u65 Z427 65),Z1341,(R (R (R (R Z2562 u34 34) u49 49) u58 58) u178 178),(R u33 Z4051 33)⟩,⟨(R u94 (R u78 Z688 78) 94),Z1606,(R (R (R Z2830 u39 39) u53 53) u56 56),(R u94 (R u78 Z688 78) 94)⟩,⟨Z902,(R u121 Z2093 121),(R u62 (R u57 Z3112 57) 62),Z902⟩,⟨(R u94 Z1104 94),(R Z2274 u124 124),Z3854,(R u94 Z1104 94)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1175 71),Z2388,Z3983⟩,⟨Z486,(R Z1442 u124 124),Z2639,(R u33 Z4091 33)⟩,⟨(R u71 Z748 71),Z1799,(R u120 Z2911 120),(R u71 Z748 71)⟩,⟨Z952,Z2169,Z3253,Z952⟩⟩,⟨⟨Z186,(R u120 Z1224 120),Z2439,Z4008⟩,⟨Z546,Z1554,(R u120 Z2674 120),Z4142⟩,⟨(R u78 Z795 78),Z1868,(R u121 Z2941 121),(R u78 Z795 78)⟩,⟨Z999,Z2224,Z3353,Z999⟩⟩,⟨⟨(R u7 Z342 7),(R u121 Z1276 121),Z2485,Z4033⟩,⟨Z596,Z1588,Z2753,Z596⟩,⟨Z859,(R (R (R Z2035 u38 38) u39 39) u56 56),(R u57 Z3012 57),Z859⟩,⟨Z1053,Z2250,Z3548,Z1053⟩⟩,⟨⟨Z456,Z1384,Z2573,Z4058⟩,⟨(R u94 (R u78 Z697 78) 94),(R u94 Z1634 94),(R u120 Z2839 120),(R u94 (R u78 Z697 78) 94)⟩,⟨Z906,(R u121 Z2106 121),(R u121 Z3144 121),Z906⟩,⟨(R u7 Z1135 7),(R u101 Z2313 101),Z3941,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨Z141,Z1193,(R (R Z2408 u39 39) u45 45),Z3990⟩,⟨Z520,(R (R Z1469 u30 30) u157 157),Z2644,Z4106⟩,⟨Z764,Z1818,(R (R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58) u185 185),Z764⟩,⟨(R Z964 u67 67),(R (R (R Z2194 u35 35) u41 41) u171 171),Z3259,(R Z964 u67 67)⟩⟩,⟨⟨(R Z190 u67 67),(R u120 Z1228 120),Z2462,Z4012⟩,⟨Z557,Z1558,(R u120 Z2680 120),Z4152⟩,⟨(R u78 Z799 78),(R u101 Z1892 101),(R u121 Z2945 121),(R u78 Z799 78)⟩,⟨Z1005,(R u60 Z2229 60),Z3373,Z1005⟩⟩,⟨⟨(R u71 Z365 71),Z1282,(R u121 Z2519 121),Z4038⟩,⟨(R u78 Z631 78),Z1592,Z2786,(R u78 Z631 78)⟩,⟨Z879,(R u120 Z2051 120),(R u121 Z3036 121),Z879⟩,⟨Z1067,Z2256,Z3689,Z1067⟩⟩,⟨⟨(R u78 Z472 78),Z1390,Z2590,(R u33 Z4065 33)⟩,⟨(R u7 Z710 7),Z1657,Z2850,(R u7 Z710 7)⟩,⟨Z911,(R (R (R (R Z2138 u34 34) u41 41) u58 58) u170 170),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z911⟩,⟨(R u7 Z1146 7),(R u101 Z2322 101),Z3945,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1163 71),(R u78 Z2359 78),Z3953⟩,⟨(R u78 Z479 78),Z1423,Z2601,Z4073⟩,⟨(R u7 Z725 7),Z1753,(R u120 Z2902 120),(R u7 Z725 7)⟩,⟨(R (R Z938 u3 3) u17 17),Z2158,Z3231,(R (R Z938 u3 3) u17 17)⟩⟩,⟨⟨Z179,(R u120 Z1212 120),Z2418,Z3998⟩,⟨Z529,(R u94 (R u78 Z1532 78) 94),Z2650,Z4132⟩,⟨(R Z780 u14 14),(R (R Z1844 u34 34) u164 164),(R u121 Z2934 121),(R Z780 u14 14)⟩,⟨Z971,Z2217,(R u120 Z3298 120),Z971⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u57 Z1248 57),Z2472,(R u33 Z4020 33)⟩,⟨Z577,Z1566,(R u120 Z2692 120),Z577⟩,⟨Z804,(R u101 Z1937 101),Z2999,Z804⟩,⟨Z1019,(R u60 Z2235 60),Z3388,Z1019⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2537 u97 97),Z4045⟩,⟨Z644,Z1600,(R Z2804 u126 126),Z644⟩,⟨Z897,(R u120 Z2056 120),(R u121 Z3041 121),Z897⟩,⟨Z1076,Z2267,Z3823,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u71 Z1171 71),(R u78 Z2370 78),Z3980⟩,⟨(R u78 Z483 78),Z1431,(R (R Z2619 u35 35) u179 179),(R u33 Z4085 33)⟩,⟨(R u71 Z740 71),(R Z1760 u97 97),(R u120 Z2908 120),(R u71 Z740 71)⟩,⟨Z947,Z2166,Z3241,Z947⟩⟩,⟨⟨Z183,Z1220,(R Z2432 u103 103),Z4002⟩,⟨(R Z540 u67 67),(R u94 (R u78 Z1543 78) 94),(R u60 Z2662 60),Z4139⟩,⟨Z790,Z1861,(R u121 Z2938 121),Z790⟩,⟨(R (R Z995 u28 28) u148 148),Z2221,(R (R Z3313 u124 124) u126 126),(R (R Z995 u28 28) u148 148)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u121 Z1270 121),Z2482,Z4027⟩,⟨Z593,Z1584,(R u101 Z2740 101),Z593⟩,⟨(R u65 Z847 65),Z2011,(R u60 (R u57 Z3003 57) 60),(R u65 Z847 65)⟩,⟨Z1023,(R u60 Z2240 60),Z3505,Z1023⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z1363 u28 28) u155 155),(R (R (R Z2563 u49 49) u58 58) u178 178),Z4053⟩,⟨(R u94 (R u78 Z694 78) 94),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2833 120),(R u94 (R u78 Z694 78) 94)⟩,⟨Z903,(R u121 Z2096 121),(R u57 Z3118 57),Z903⟩,⟨(R u94 Z1110 94),(R Z2275 u124 124),Z3866,(R u94 Z1110 94)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1182,Z2389,Z3984⟩,⟨Z493,(R Z1443 u124 124),Z2641,(R u33 Z4093 33)⟩,⟨(R u71 Z749 71),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u57 Z2919 57),(R u71 Z749 71)⟩,⟨Z954,Z2170,Z3256,Z954⟩⟩,⟨⟨Z187,Z1225,(R (R Z2458 u64 64) u176 176),Z4009⟩,⟨Z547,Z1555,Z2676,Z4146⟩,⟨(R u78 Z796 78),Z1869,(R u121 Z2942 121),(R u78 Z796 78)⟩,⟨Z1000,Z2225,Z3357,Z1000⟩⟩,⟨⟨(R u7 Z343 7),(R u121 Z1277 121),Z2486,Z4034⟩,⟨Z597,Z1589,(R u62 Z2771 62),Z597⟩,⟨Z864,Z2048,(R u57 Z3013 57),Z864⟩,⟨Z1056,Z2251,Z3559,Z1056⟩⟩,⟨⟨(R u78 Z467 78),Z1386,Z2586,Z4059⟩,⟨(R u94 (R u78 Z698 78) 94),(R u94 Z1636 94),(R u120 Z2841 120),(R u94 (R u78 Z698 78) 94)⟩,⟨Z908,(R u121 Z2109 121),(R u121 Z3149 121),Z908⟩,⟨(R u7 Z1137 7),(R u101 Z2316 101),Z3942,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨Z160,Z1196,Z2409,Z3991⟩,⟨Z522,(R (R Z1470 u30 30) u157 157),Z2645,Z4107⟩,⟨Z768,(R (R (R Z1839 u34 34) u35 35) u164 164),(R u121 Z2930 121),Z768⟩,⟨(R Z966 u67 67),(R (R Z2195 u35 35) u171 171),Z3260,(R Z966 u67 67)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u5 5) u14 14) u38 38),Z1229,Z2463,Z4016⟩,⟨(R (R Z572 u28 28) u140 140),Z1559,Z2683,Z4153⟩,⟨(R u78 Z800 78),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2980 121),(R u78 Z800 78)⟩,⟨Z1009,Z2230,Z3382,Z1009⟩⟩,⟨⟨(R u71 Z366 71),Z1288,(R u121 Z2523 121),Z4041⟩,⟨(R u78 Z632 78),Z1594,(R u120 Z2791 120),(R u78 Z632 78)⟩,⟨Z882,Z2052,(R u121 Z3037 121),Z882⟩,⟨(R Z1070 u69 69),Z2258,Z3694,(R Z1070 u69 69)⟩⟩,⟨⟨(R u78 Z473 78),Z1391,Z2591,Z4067⟩,⟨(R u7 Z713 7),Z1749,(R u120 Z2889 120),(R u7 Z713 7)⟩,⟨Z915,(R (R (R Z2140 u41 41) u58 58) u170 170),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z915⟩,⟨(R u7 Z1148 7),Z2325,(R u33 Z3946 33),(R u7 Z1148 7)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
