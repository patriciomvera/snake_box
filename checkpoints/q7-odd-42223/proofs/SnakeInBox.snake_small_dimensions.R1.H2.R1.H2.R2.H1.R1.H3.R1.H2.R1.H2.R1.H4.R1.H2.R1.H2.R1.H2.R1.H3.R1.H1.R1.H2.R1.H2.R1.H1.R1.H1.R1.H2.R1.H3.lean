import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2272157 : Store4 := (node (node (node (node (node (lf 155653) (lf 828759099802173576) (lf 712787) (lf 3326269)) (node (lf 1946329093) (lf 132503030849709) (lf 123710025162911) (lf 139652339056726)) (node (lf 33537319477269) (lf 67624193466427) (lf 132507057627309) (lf 33537319477269)) (node (lf 123705863938193) (lf 9371810785588751548574) (lf 2089087) (lf 123705863938193))) (node (node (lf 9740061028098951421956) (lf 1053944579064422562) (lf 531472590289027094) (lf 3277149)) (node (lf 10256777044239291965458) (lf 3959873587) (lf 141302345474209) (lf 10256777044239291965458)) (node (lf 8117414155484147122316) (lf 33539064438813) (lf 140203907735787) (lf 8117414155484147122316)) (node (lf 6644129827) (lf 106115691421857) (lf 141304358904001) (lf 6644129827))) (node (node (lf 1302673) (lf 7449485359) (lf 14967070875) (lf 3187075)) (node (lf 252219172996694036) (lf 4353710854812276670486) (lf 802852) (lf 252219172996694036)) (node (lf 10671579287) (lf 69823350956091) (lf 62129655382064) (lf 10671579287)) (node (lf 56628003282983) (lf 1884359) (lf 3211529) (lf 56628003282983))) (node (node (lf 14027071633) (lf 35737416622121) (lf 123160135041180) (lf 105564659515436)) (node (lf 32437539397651) (lf 4362543129) (lf 7315742763) (lf 32437539397651)) (node (lf 53330676293661) (lf 106115691405471) (lf 549504032302579762) (lf 53330676293661)) (node (lf 1035923583082487970) (lf 15906611405) (lf 3326235) (lf 1035923583082487970)))) (node (node (node (lf 1409359877) (lf 32438613270563) (lf 5839151123) (lf 3227975)) (node (lf 10537345173) (lf 106114751766697) (lf 1008928926708973726) (lf 1966192)) (node (lf 2213753419977885646860) (lf 4501284810151336230938) (lf 69826572574827) (lf 2213753419977885646860)) (node (lf 123708011454617) (lf 1581121) (lf 572024230805094462) (lf 123708011454617))) (node (node (lf 11275534473) (lf 33538393350181) (lf 122060287959190) (lf 3277151)) (node (lf 118208171548823) (lf 3959840787) (lf 9445746397716005191840) (lf 118208171548823)) (node (lf 4228128799) (lf 12953559227) (lf 140203907735727) (lf 4228128799)) (node (lf 24741763391523) (lf 141300197695665) (lf 141304291786944) (lf 24741763391523))) (node (node (lf 1187857) (lf 7449600047) (lf 53332555816989) (lf 94568469331996)) (node (lf 84122774184073) (lf 104465954168982) (lf 61029808136231) (lf 84122774184073)) (node (lf 14966841503) (lf 69823350956079) (lf 9445818464107209818288) (lf 14966841503)) (node (lf 10846928735012546469922) (lf 5369282568) (lf 3162383) (lf 10846928735012546469922))) (node (node (lf 1812127763) (lf 26941055115281) (lf 69825498701911) (lf 1409068)) (node (lf 87421711769747) (lf 12416639129) (lf 16040943787) (lf 87421711769747)) (node (lf 53330676293649) (lf 140200686117047) (lf 974903) (lf 53330676293649)) (node (lf 22542605918217) (lf 62128917192781) (lf 3211559) (lf 22542605918217)))) (node (node (node (lf 1122313) (lf 102816082665643) (lf 6174687252) (lf 3244363)) (node (lf 47830433718291) (lf 132504104607917) (lf 53332690051105) (lf 47830433718291)) (node (lf 88521223397517) (lf 105015911211163) (lf 69826572574767) (lf 88521223397517)) (node (lf 8265006124671624741008) (lf 2398355985748246003744) (lf 141304358887615) (lf 8265006124671624741008))) (node (node (lf 95118293082253) (lf 846773498580123788) (lf 15034163414) (lf 3195245)) (node (lf 118209782210711) (lf 34638307680279) (lf 843875) (lf 118209782210711)) (node (lf 6375596059) (lf 103916399599773) (lf 1974385) (lf 6375596059)) (node (lf 3020234789) (lf 9445602264933595545760) (lf 3195139) (lf 3020234789))) (node (node (lf 3288604689) (lf 12819226795) (lf 53332555702301) (lf 139648446742556)) (node (lf 119309428007063) (lf 1515577) (lf 131407143297191) (lf 119309428007063)) (node (lf 35736342749209) (lf 69823216705591) (lf 974931) (lf 35736342749209)) (node (lf 100616656707747) (lf 1794253) (lf 3293455) (lf 100616656707747))) (node (node (lf 10403111059) (lf 35737416572945) (lf 52232909938719) (lf 131953610063926)) (node (lf 120407060603027) (lf 12953526441) (lf 62129722712109) (lf 120407060603027)) (node (lf 123705863954589) (lf 105015911309471) (lf 7986798679) (lf 123705863954589)) (node (lf 252227970163589156) (lf 6510223377) (lf 3309867) (lf 252227970163589156)))) (node (node (node (lf 22541666230281) (lf 129205167038635) (lf 1761367) (lf 3178833)) (node (lf 47832446984211) (lf 132503030800529) (lf 53332622934048) (lf 47832446984211)) (node (lf 121506572181645) (lf 103366643761306) (lf 13503521126143666995246) (lf 121506572181645)) (node (lf 2885984291) (lf 292768064398032928) (lf 140754602934462) (lf 2885984291))) (node (node (lf 253969) (lf 1062952877965025420) (lf 6241869851) (lf 3285391)) (node (lf 18143619768341) (lf 4353710855362368127014) (lf 6913024035) (lf 18143619768341)) (node (lf 3468267126628559306774) (lf 1564735) (lf 62129789829200) (lf 3468267126628559306774)) (node (lf 1368103) (lf 1630279) (lf 3285391) (lf 1368103))) (node (node (lf 10805715085) (lf 16040583343) (lf 123709890863261) (lf 126455112319016)) (node (lf 7969822186296669536392) (lf 3825655849) (lf 15503769766) (lf 7969822186296669536392)) (node (lf 35736342732825) (lf 69823216672799) (lf 1007667) (lf 35736342732825)) (node (lf 127005875314855) (lf 6241787981) (lf 3277079) (lf 127005875314855))) (node (node (lf 1946329107) (lf 91882494582086001678942224) (lf 12913288357382577635358) (lf 131954281152576)) (node (lf 981886983952621714) (lf 864792845495894168) (lf 62129722466349) (lf 981886983952621714)) (node (lf 88521223381137) (lf 140200551833775) (lf 8523833435) (lf 88521223381137)) (node (lf 828759099802173576) (lf 132506252353741) (lf 3178813) (lf 828759099802173576))))) (node (node (node (node (lf 141839281831940) (lf 101166882300040) (lf 745555) (lf 3277119)) (node (lf 86321931657363) (lf 106114751783081) (lf 140202833862815) (lf 1835104)) (node (lf 51129505521685) (lf 67624059232299) (lf 131957302051020) (lf 51129505521685)) (node (lf 123708011454621) (lf 9371810785588751483038) (lf 69827243663455) (lf 123708011454621))) (node (node (lf 92919001391241) (lf 1417261) (lf 531476438915268630) (lf 3162463)) (node (lf 100615582834835) (lf 3691405347) (lf 141302345441489) (lf 100615582834835)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 132507192090799) (lf 8117414157133615890572)) (node (lf 3615787041520735256611) (lf 141300197744825) (lf 141304358772929) (lf 3615787041520735256611))) (node (node (lf 1433745) (lf 7449468971) (lf 122060556427418) (lf 3219847)) (node (lf 252215324504653832) (lf 105015642742935) (lf 884772) (lf 252215324504653832)) (node (lf 12819095707) (lf 35738356211759) (lf 141303419363565) (lf 12819095707)) (node (lf 56628540153895) (lf 5436399625) (lf 3293449) (lf 56628540153895))) (node (node (lf 7674638256168252833928) (lf 62125695688745) (lf 1826911) (lf 117659287601196)) (node (lf 50031738724379) (lf 3825541145) (lf 7449960547) (lf 50031738724379)) (node (lf 35736342700049) (lf 140200686117051) (lf 1040503) (lf 35736342700049)) (node (lf 1035927981531660455) (lf 14832738445) (lf 3178785) (lf 1035927981531660455)))) (node (node (node (lf 2483101701) (lf 58827831861283) (lf 6107586579) (lf 3342663)) (node (lf 85772108734610) (lf 97318390276241) (lf 1144037465621479582) (lf 2080894)) (node (lf 3394471143134332141588) (lf 4501284810151336165402) (lf 62129856929839) (lf 3394471143134332141588)) (node (lf 123708011454609) (lf 35738356260913) (lf 572024230804963390) (lf 123708011454609))) (node (node (lf 1155085) (lf 59926672416805) (lf 118761685827734) (lf 3318163)) (node (lf 118209782161559) (lf 1515669) (lf 9445746397716005126304) (lf 118209782161559)) (node (lf 6375612447) (lf 106115557187757) (lf 140203773485287) (lf 6375612447)) (node (lf 2751766563) (lf 141300197695649) (lf 141303352131776) (lf 2751766563))) (node (node (lf 2214731785) (lf 11879702695) (lf 6241869853) (lf 105563585773596)) (node (lf 88520954929289) (lf 101167352037526) (lf 531485236082262086) (lf 88520954929289)) (node (lf 1318945) (lf 69823350956063) (lf 1153054011731607728) (lf 1318945)) (node (lf 10847144907794660253730) (lf 655368) (lf 3211535) (lf 10847144907794660253730))) (node (node (lf 3422740499) (lf 62125695672361) (lf 53332690001951) (lf 139649520484396)) (node (lf 102815008792731) (lf 106115288719529) (lf 130857723322538) (lf 102815008792731)) (node (lf 87046200935750735069642768) (lf 140200686117039) (lf 8523800679) (lf 87046200935750735069642768)) (node (lf 26940786663433) (lf 53331750395921) (lf 3227943) (lf 26940786663433)))) (node (node (node (lf 22541666164741) (lf 129204361732267) (lf 671764) (lf 3260747)) (node (lf 30238650343447) (lf 132503030833297) (lf 53332689952801) (lf 30238650343447)) (node (lf 86322065875085) (lf 104466222637226) (lf 69826438324327) (lf 86322065875085)) (node (lf 8265006124671490523280) (lf 292768064666533936) (lf 141304358756543) (lf 8265006124671490523280))) (node (node (lf 112710479126669) (lf 1062952877965025450) (lf 14564376728) (lf 3309933)) (node (lf 819742003801809042) (lf 30239992635415) (lf 876643) (lf 819742003801809042)) (node (lf 4228112407) (lf 12953559213) (lf 62129856946257) (lf 4228112407)) (node (lf 2751766533) (lf 9445602264933595480224) (lf 3219847) (lf 2751766533))) (node (node (lf 5436088337) (lf 16040452267) (lf 6241755165) (lf 100066832859176)) (node (lf 119309428007061) (lf 35737953558569) (lf 15973802182) (lf 119309428007061)) (node (lf 53328528793625) (lf 69823216705583) (lf 974899) (lf 53328528793625)) (node (lf 127004935774371) (lf 1925325) (lf 3326223) (lf 127004935774371))) (node (node (lf 84672462880915) (lf 62126769446953) (lf 69825364418591) (lf 1490998)) (node (lf 120409073885339) (lf 12953526425) (lf 7315742765) (lf 120409073885339)) (node (lf 106113677910169) (lf 140200551866551) (lf 7986798647) (lf 106113677910169)) (node (lf 252224121671548936) (lf 7583965201) (lf 3178801) (lf 252224121671548936)))) (node (node (node (lf 1677860873) (lf 102816082649251) (lf 52232641372183) (lf 3211601)) (node (lf 47832447049751) (lf 132504104607889) (lf 53332622835744) (lf 47832447049751)) (node (lf 6936696433977169445004) (lf 1548349) (lf 13503584177088541573166) (lf 6936696433977169445004)) (node (lf 2886000675) (lf 292766964886405152) (lf 1153061708313116862) (lf 2886000675))) (node (node (lf 385041) (lf 1433647) (lf 6376087579) (lf 3309935)) (node (lf 13745439023113) (lf 4353710855362368126998) (lf 7181459491) (lf 13745439023113)) (node (lf 10805829787) (lf 35738356244535) (lf 62129789829168) (lf 10805829787)) (node (lf 30239321546787) (lf 6912925767) (lf 3293443) (lf 30239321546787))) (node (node (lf 10805715081) (lf 8781505959783715651750) (lf 123160135155916) (lf 1376296)) (node (lf 7969822190145161576584) (lf 3825655833) (lf 130857387475110) (lf 7969822190145161576584)) (node (lf 53328528777241) (lf 96114251522628260181950494) (lf 811091) (lf 53328528777241)) (node (lf 100617059360931) (lf 7315529805) (lf 3195163) (lf 100617059360931))) (node (node (lf 15944596496389) (lf 91882494649641645491191824) (lf 123710025195735) (lf 1572928)) (node (lf 1286173) (lf 1531963) (lf 7315497005) (lf 1286173)) (node (lf 106113677893785) (lf 140200551833759) (lf 8523833403) (lf 106113677893785)) (node (lf 101166882300070) (lf 123709085556881) (lf 3195197) (lf 101166882300070))))) (node (node (node (node (lf 1335443) (lf 1400875) (lf 679955) (lf 3350935)) (node (lf 10268876947) (lf 132503030849705) (lf 140202699612375) (lf 139653010145376)) (node (lf 51131384602653) (lf 2287666513556575436826) (lf 1957999) (lf 51131384602653)) (node (lf 106113677861009) (lf 9371810785588483047582) (lf 69826438225983) (lf 106113677861009))) (node (node (lf 10201727113) (lf 33538393350187) (lf 122610110881991) (lf 3211615)) (node (lf 118207768879251) (lf 3691405331) (lf 9445746397716005191888) (lf 118207768879251)) (node (lf 1302559) (lf 1423171021246398492) (lf 140203907735783) (lf 1302559)) (node (lf 11476983971) (lf 141300197744817) (lf 141303419248833) (lf 11476983971))) (node (node (lf 1433759) (lf 4228243495) (lf 1810525) (lf 100065759117336)) (node (lf 252219172996694024) (lf 855785096552431766) (lf 1892455) (lf 252219172996694024)) (node (lf 14966579355) (lf 35738356211743) (lf 132507191877809) (lf 14966579355)) (node (lf 56628540137507) (lf 655430) (lf 3178765) (lf 56628540137507))) (node (node (lf 1204243) (lf 62126769446959) (lf 53332690034775) (lf 123156845821996)) (node (lf 10404368998033204142098) (lf 12953526455) (lf 7449960491) (lf 10404368998033204142098)) (node (lf 53328528744465) (lf 106115691372719) (lf 974951) (lf 53328528744465)) (node (lf 1384489) (lf 1712209) (lf 3277089) (lf 1384489)))) (node (node (node (lf 2483200005) (lf 10994736874783114616866) (lf 6241804309) (lf 3162443)) (node (lf 1237015) (lf 132503030833321) (lf 1843297) (lf 1237015)) (node (lf 3394471143134332092428) (lf 4501275802401721630746) (lf 69826572574823) (lf 3394471143134332092428)) (node (lf 8265006124671624773784) (lf 35738356260897) (lf 572024230268092478) (lf 8265006124671624773784))) (node (node (lf 24740957888517) (lf 59927477755949) (lf 122060220711062) (lf 3342687)) (node (lf 100615985488019) (lf 12617973908) (lf 9445746397715736690848) (lf 100615985488019)) (node (lf 2080595991) (lf 12685107373) (lf 1080995317913796782) (lf 2080595991)) (node (lf 3020202019) (lf 7121298999747529801888) (lf 3162371) (lf 3020202019))) (node (node (lf 3288473609) (lf 12819243183) (lf 6510321741) (lf 117658213859356)) (node (lf 119307817394327) (lf 855785096552431766) (lf 531485236082262054) (lf 119307817394327)) (node (lf 18144022470681) (lf 34638576148527) (lf 1007735) (lf 18144022470681)) (node (lf 10847144912193109418018) (lf 876635) (lf 3244303) (lf 10847144912193109418018))) (node (node (lf 3025491222364862709779) (lf 35737416605713) (lf 69825498701855) (lf 102266795671606)) (node (lf 120407194837147) (lf 106115288719513) (lf 1941613) (lf 120407194837147)) (node (lf 87046201075363972919820304) (lf 140200686117023) (lf 8523800663) (lf 87046201075363972919820304)) (node (lf 26940786647049) (lf 62127843418129) (lf 3309863) (lf 26940786647049)))) (node (node (node (lf 1677795333) (lf 102815948431523) (lf 6174687252) (lf 3293515)) (node (lf 47830836387863) (lf 106114751733905) (lf 53332555735073) (lf 47830836387863)) (node (lf 121506572230805) (lf 104466222637210) (lf 69826438324271) (lf 121506572230805)) (node (lf 1335331) (lf 292768064666533920) (lf 140754603065566) (lf 1335331))) (node (node (lf 112711552966797) (lf 8707709976289488486540) (lf 1794139) (lf 3211631)) (node (lf 963857191877664914) (lf 34638307581975) (lf 811043) (lf 963857191877664914)) (node (lf 6375596055) (lf 12953559197) (lf 62129856716849) (lf 6375596055)) (node (lf 3020201989) (lf 9445602264933327044768) (lf 3227907) (lf 3020201989))) (node (node (lf 5436219409) (lf 12819226791) (lf 12839366271999406604316) (lf 105564391079976)) (node (lf 6789122479188201341064) (lf 4362543159) (lf 15973802150) (lf 6789122479188201341064)) (node (lf 53330676293663) (lf 69823216705567) (lf 1007715) (lf 53330676293663)) (node (lf 100617059377319) (lf 15705260236) (lf 3211543) (lf 100617059377319))) (node (node (lf 1220629) (lf 62125695639569) (lf 12913153249393756520478) (lf 1523770)) (node (lf 981871590655615122) (lf 12416524441) (lf 7584194637) (lf 981871590655615122)) (node (lf 123705863954585) (lf 140200551866543) (lf 7986667575) (lf 123705863954585)) (node (lf 252227970163589128) (lf 62128917192721) (lf 3260721) (lf 252227970163589128)))) (node (node (node (lf 2751602697) (lf 129205167022243) (lf 531476438915366982) (lf 3244369)) (node (lf 10256632915856673923090) (lf 8855301943827497320616) (lf 53332488618016) (lf 10256632915856673923090)) (node (lf 8117414157133615939732) (lf 35738222026797) (lf 13503584176538450182190) (lf 8117414157133615939732)) (node (lf 3422871587) (lf 106115691421881) (lf 140203706269886) (lf 3422871587))) (node (node (lf 385055) (lf 3288719399) (lf 6107586587) (lf 3342703)) (node (lf 18143619768329) (lf 4353683833214512447510) (lf 884834) (lf 18143619768329)) (node (lf 10805829783) (lf 35738356244527) (lf 508967238280806448) (lf 10805829783)) (node (lf 56627600613411) (lf 179227241136199) (lf 3326211) (lf 56627600613411))) (node (node (lf 11879456905) (lf 1450033) (lf 123160135155868) (lf 139649252048936)) (node (lf 7969822190145161560200) (lf 35737953443865) (lf 1925227) (lf 7969822190145161560200)) (node (lf 35736342732817) (lf 106115691405495) (lf 811059) (lf 35736342732817)) (node (lf 127005875298467) (lf 7315628109) (lf 3244315) (lf 127005875298467))) (node (node (lf 1946361877) (lf 97318524526761) (lf 140202833862875) (lf 139650862661696)) (node (lf 51129237069845) (lf 34638710399027) (lf 13429734148749316948012) (lf 51129237069845)) (node (lf 123705863938201) (lf 7084410014100092207262) (lf 8255266875) (lf 123705863938201)) (node (lf 96768366002312) (lf 132506252353681) (lf 3244349) (lf 96768366002312))))) (node (node (node (node (lf 1327250) (lf 32438747504683) (lf 6107619411) (lf 3211591)) (node (lf 10537312403) (lf 132504104607919) (lf 140202699579551) (lf 1884262)) (node (lf 51131384569877) (lf 4501284810151336230954) (lf 62129856929895) (lf 51131384569877)) (node (lf 123705863905425) (lf 9371806279240076607646) (lf 572024230805094494) (lf 123705863905425))) (node (node (lf 11275468937) (lf 59926403964965) (lf 999917878962077846) (lf 3244383)) (node (lf 100615985504407) (lf 3959840803) (lf 8302034753247350751392) (lf 100615985504407)) (node (lf 2214846487) (lf 1423172670715166748) (lf 132507192058031) (lf 2214846487)) (node (lf 11409866915) (lf 106115557105825) (lf 141304291786976) (lf 11409866915))) (node (node (lf 11678236816) (lf 7449468967) (lf 6510321755) (lf 1245208)) (node (lf 252219172996677640) (lf 104465954168998) (lf 61029808365607) (lf 252219172996677640)) (node (lf 12819095703) (lf 69823350956087) (lf 1153054011731837104) (lf 12819095703)) (node (lf 56628540203047) (lf 573448) (lf 3195149) (lf 56628540203047))) (node (node (lf 1543675923) (lf 35737416605737) (lf 69825498701915) (lf 131952938975276)) (node (lf 10404369013426501148690) (lf 12416639145) (lf 15906726059) (lf 10404369013426501148690)) (node (lf 53330676293657) (lf 106115691372703) (lf 974935) (lf 53330676293657)) (node (lf 26940786663461) (lf 6510223437) (lf 3178789) (lf 26940786663461)))) (node (node (node (lf 162140582506987525) (lf 96218878664867) (lf 753746) (lf 3195211)) (node (lf 30238247673875) (lf 106114751766673) (lf 53332690051153) (lf 30238247673875)) (node (lf 88521223397525) (lf 4501284809600976371738) (lf 62129856897071) (lf 88521223397525)) (node (lf 8265006124671624773776) (lf 35738356162593) (lf 572022031244836926) (lf 8265006124671624773776))) (node (node (lf 9887797121270329483268) (lf 59927477723173) (lf 123709622509721) (lf 3178861)) (node (lf 118209782145171) (lf 1499191) (lf 9445746396616225063072) (lf 118209782145171)) (node (lf 4228112411) (lf 12685107357) (lf 1144046262788374702) (lf 4228112411)) (node (lf 24741763391493) (lf 9445602264933595545776) (lf 3187075) (lf 24741763391493))) (node (node (lf 5435957257) (lf 11745452199) (lf 6510321693) (lf 1277980)) (node (lf 119307280507017) (lf 104465886920854) (lf 531481387455791142) (lf 119307280507017)) (node (lf 35736342749213) (lf 34638576148511) (lf 974947) (lf 35736342749213)) (node (lf 96218610196643) (lf 181426532859980) (lf 3260687) (lf 96218610196643))) (node (node (lf 10134659219) (lf 62126769446957) (lf 69825364451415) (lf 105565330604086)) (node (lf 102814874558611) (lf 101717107875993) (lf 7584194667) (lf 102814874558611)) (node (lf 106113677910173) (lf 105015911309487) (lf 8523800631) (lf 106113677910173)) (node (lf 2066251531580122365960) (lf 7584096337) (lf 3244331) (lf 2066251531580122365960)))) (node (node (node (lf 2751537157) (lf 129204227498147) (lf 753684) (lf 3342667)) (node (lf 47832447000599) (lf 132504104607913) (lf 53332622934096) (lf 47832447000599)) (node (lf 121506572230797) (lf 855787295844155546) (lf 69826438291503) (lf 121506572230797)) (node (lf 2617548835) (lf 292768064666468384) (lf 140754603065534) (lf 2617548835))) (node (node (lf 112161729937549) (lf 1062952877763674252) (lf 6376104027) (lf 3260783)) (node (lf 1253401) (lf 2287648496959042666518) (lf 7181492323) (lf 1253401)) (node (lf 6375858207) (lf 12684992669) (lf 62129722499121) (lf 6375858207)) (node (lf 10773096719422698307588) (lf 9445602263833815416992) (lf 3252619) (lf 10773096719422698307588))) (node (node (lf 2951695242168969035784) (lf 16040452263) (lf 123709890977949) (lf 117659019165736)) (node (lf 7969822190145161576596) (lf 31339772715033) (lf 130857387475110) (lf 7969822190145161576596)) (node (lf 18143888220177) (lf 69823216672815) (lf 1007699) (lf 18143888220177)) (node (lf 127005338443943) (lf 1679437) (lf 3227927) (lf 127005338443943))) (node (node (lf 1677893651) (lf 62126769446929) (lf 12913288357932669026334) (lf 117660629778496)) (node (lf 981886983952629915) (lf 106115288604825) (lf 7584194605) (lf 981886983952629915)) (node (lf 123708011454623) (lf 140200551866527) (lf 8523833451) (lf 123708011454623)) (node (lf 252227970163572744) (lf 12396716473473078755344) (lf 3309873) (lf 252227970163572744)))) (node (node (node (lf 2751668233) (lf 1053937981860438178) (lf 531476438915366934) (lf 3342673)) (node (lf 10256777031044749778962) (lf 8855301943827363070096) (lf 123709890896033) (lf 10256777031044749778962)) (node (lf 8117414157133615939724) (lf 35738222026781) (lf 132507192090855) (lf 8117414157133615939724)) (node (lf 6644097059) (lf 106115691421873) (lf 141304358904033) (lf 6644097059))) (node (node (lf 148437157003280) (lf 4228259887) (lf 4501428942933745877018) (lf 3252619)) (node (lf 18143619751945) (lf 4353710855362368028694) (lf 7248560164) (lf 18143619751945)) (node (lf 12819112095) (lf 35738356244511) (lf 62129789599792) (lf 12819112095)) (node (lf 30239724216359) (lf 1753287) (lf 3350935) (lf 30239724216359))) (node (node (lf 11879587985) (lf 35737416622125) (lf 121510666272924) (lf 100067101294636)) (node (lf 1269787) (lf 4362543145) (lf 7449976939) (lf 1269787)) (node (lf 53328528777233) (lf 106115691405487) (lf 679987) (lf 53328528777233)) (node (lf 127005875364007) (lf 14832771277) (lf 3277083) (lf 127005875364007))) (node (node (lf 1677893637) (lf 106114751783085) (lf 140202833862871) (lf 1753174)) (node (lf 51131384569883) (lf 34638710399019) (lf 132507057873069) (lf 51131384569883)) (node (lf 106113677893777) (lf 9371810785588751548590) (lf 8255135803) (lf 106113677893777)) (node (lf 101166412513416) (lf 131955422757008) (lf 3277117) (lf 101166412513416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11461f484510939 0x1a3620f855f0575 0x26e04d846b068a 0x143e0e3850f0999) (w 0x1a3e266855d0571 0x1a460c08171008d 0x9e42e486410be5 0x16fc2de4693807e)) (q (w 0x18fc30845bd8006 0x1a5600183cf0b6a 0xc2dac5b70b69 0x16c432185ca8b6f) (w 0x80a34bc003007e 0xbc41d746998046 0x1a761fe84aa8d37 0x174a34fc1670729))) (q (q (w 0x182c2dfc03f0b7e 0x182e01882388ba7 0x1362350c187008d 0x5641cd46a383b2) (w 0x50403880b28d4b 0x1aa616e83988d4f 0x1aae22781610931 0xb1c16581470169)) (q (w 0x1abe321860e8d5b 0x1ac601f83cf0b96 0x1ace17982f50ca9 0x198633082970ccd) (w 0x1984144828d0cf1 0xa2417881f88cc3 0x176e32185da8cf3 0x104a35ac44f082d)))) (q (q (q (w 0xc8433a46b78802 0x1ae614180468643 0x11a35dc3650589 0x93612686bd827e) (w 0x11a35dc1d50d75 0x12c4260436186c2 0x1b060e882ca8d7f 0x7fa361c4d10b39)) (q (w 0xdec16446c583b2 0x1b2612880468d8f 0x11a365c2150465 0xd7416446cd83aa) (w 0xdac1b680468d9f 0x1b4e1b982c88da3 0x1b2213ec27d008d 0xc5418c86c9827e))) (q (q (w 0x162a09dc13b0dab 0xd7c1b046d788d2 0x1b661b882c886c3 0x166236dc2150631) (w 0x6e40d346dd88fe 0xdd41bb80468dbf 0x1b8e16a839a8dc3 0xc4a372c31d0ce9)) (q (w 0xcb418a46e786de 0x1bae30783ce8dd3 0x1b9a29cc50d0a71 0xdc418a46e78422) (w 0x1b9c02386ed81d6 0x15bc1a882ba8dcf 0x154c2ac858a8ddf 0x1bce2bd83068de3))))) (q (q (q (q (w 0x16362c7854d0b19 0x163e1e3804f0789 0x122a37ac401083d 0x12f237bc1450882) (w 0xe6237cc4df09c6 0x64a37dc04d0096 0x15020c6c18d0082 0x16c20c9c27707ea)) (q (w 0x12c425f46fd8c86 0x1434234858c8dff 0x16bc30683ce8e03 0xa6c14380468b5f) (w 0x18360ec84d4850f 0x11a142c285008d 0x2a42144703814e 0x173c31c86028e0b))) (q (q (w 0xed21adc03f06b6 0x180e0c2829505ee 0x1c1e2b981c30571 0x1a82384c0ab0595) (w 0xee426d46a182ea 0x1c2e29f83c50a0a 0x3e2386c01f0185 0x694110470f8282)) (q (w 0xd3415c4711849e 0x172c01f8713837e 0x15a400185b10b66 0x16ce150808f0126) (w 0x184a38ac0350471 0xe4a2dcc3cf0b72 0x6bc0fb4613863a 0x1c660e882c68e2f)))) (q (q (q (w 0x48a065c0cb03f1 0xbbc164471b806a 0x31a38fc0ab0e3b 0x1c8e0ad8721803e) (w 0xb22392c339058d 0x156c20947278156 0x1c438747298982 0x1cae0b380c08e1f)) (q (w 0x10aa396c1b903e1 0x12c425e472f8156 0x1cce200840e8e63 0xb2a308c611079d) (w 0xfbc24e4735815e 0x1ce619c82c88e6f 0x1f4391473b811a 0x1cf616f839a8e47))) (q (q (w 0x16ca39fc4010821 0x1d0606380c10032 0xb1a3a1c1610735 0x294039474583b2) (w 0xeec25884ca8e8f 0x172e2e5803e8e93 0x1d2e147827f008d 0x1d3604b85750575)) (q (w 0xf2a356c1d10d59 0x23c34b474f87de 0x155c20847518126 0x1d5619a82ac8ea7) (w 0xb3a3abc339059d 0x95435e4759849e 0xb3a3adc2cb0592 0x185c1e7475d8372)))))) (q (q (q (q (q (w 0x1d7e17882ac8c2f 0x30a35dc2eb0d75 0x16b40014761811e 0xb0c10045ad8c82) (w 0x75c29384d48ec7 0x1d9610a81a683af 0x87a3b3c2150461 0xf4422e476989d2)) (q (w 0xfbc2a0445d88c2 0x1dae200842088c3 0x11a3b6c557081d 0x1ae21bdc37906f6) (w 0xd9402346b9852a 0x754163436586ce 0xb1c05386cc8edf 0x29421446cd8592))) (q (q (w 0x1dce2ad84c08ee3 0xeca3bac21709d5 0x1dde368804704fe 0x15223bcc2f7076d) (w 0x116a3bdc52109fe 0x106c267477d87c2 0x173e31c85ce8eff 0x1e061f285050a7d)) (q (w 0x178e2e486410bc5 0xfa2fac6390be9 0x6e410045e38bc6 0x1e0e3b9840e8403) (w 0xcc43c2c2190625 0x1e2605584268f0f 0x8d61f083e30469 0x18d2058c0b10591)))) (q (q (q (w 0xf3c28c860f0c86 0xe04022837e8c1f 0xc2da85dc808b 0x854189437f81ca) (w 0xa4c14080468703 0x12ac2a2859a8503 0x1b0c16745b58906 0x93602f824c8bbb)) (q (w 0xa31ac2170465 0x1abc31245b18b62 0x1752357c475079e 0x27c361c0030dfa) (w 0x173e2e7803e8dfb 0x1e2e2008097083d 0x14343c6c4b10999 0x166c3c084aa8f1f))) (q (q (w 0x1b442d184830f03 0x1da612987688f23 0x1bba3c9c3730b39 0x15cc28746ef8542) (w 0x1c36171870c8a1f 0x1b3204dc5750135 0xb6c2d946cd85de 0x1d0616c87408b67)) (q (w 0xfa001c5bb0005 0x172401f45bb8b9a 0xfe2e8803e8b93 0x188a1e7c615079d) (w 0x19042e445cd8c82 0x171e32185c68b93 0x18c22e8c6430bf5 0x190c2d845fb8c86))))) (q (q (q (q (w 0x185632186ea8b63 0x175a304c63f0c11 0x18fc2f545d78c7e 0x188e31c86368bd7) (w 0xa2e1c62b0b85 0x18ac01f40038c56 0xf3e31583ce807f 0x18022f0c6050bc1)) (q (w 0x15d43c546018c0a 0x18ae19886e68c0b 0xd8402380eb062d 0x18de25a85608c63) (w 0x18c231cc4b30ac1 0x9fe195827f051e 0x8e2318c3730625 0xbdc1d6463f8a06))) (q (q (w 0x14ac27546418512 0x1b9e2df862c8c87 0x8c2375c3310c15 0xc1a3c5c3310062) (w 0x6fc10382b90a9a 0x15bc15c42078542 0x1e5e0d881f68f2b 0x7ca2e9c5d30779)) (q (w 0x1d423ccc1bb0352 0xd34103479b8376 0x1e6e0df879a840f 0xb400b81af001d) (w 0x1e6c15c479d8102 0x15bc15082d70dde 0x99c309479f86a2 0x1e8628284d48c27)))) (q (q (q (w 0x48c08f808701f1 0xc2f8820c81f3 0xfa435847a389ca 0xfc31d85188f4b) (w 0xc3c12184e50f4f 0x18b23d4c57b0b12 0x10ec07284750bc2 0x1eae27b84c28bc3)) (q (w 0xae23d6c0750559 0x10ec07247af837e 0x1ece20284108f63 0x1b6202808f00d9) (w 0x1ed610484b90345 0x31c06080190ea1 0x7c0fb47b785ae 0x640b280c68f73))) (q (q (w 0x119c23686b08f77 0x1efe03e864e8f7b 0x16223e0c4b1099d 0x1b5a3e1c56b0a1a) (w 0x142430a46d78ada 0xfc41f387bc8f8b 0x111c226861687cf 0x9ac27b84608f8f)) (q (w 0x1f2e2bd87c28f93 0x10423e6c57b0dad 0x2d23e7c07d089e 0xb1c165814700de) (w 0x1f4e0d884be8fa3 0x1f562bd83410dad 0x187e1fb85bd0c3d 0x1f5e1a4834b0b75))))))) (q (q (q (q (q (q (w 0x1f660dc808d059d 0x162a3edc463083d 0x13bc29d47dd86aa 0xe8c16747df8a12) (w 0x111c20843a38596 0x12cc25f47e18806 0x16323f2c4ef0fc7 0x161a3f3c49b0a6a)) (q (w 0x7323f4c50d0ad6 0xccc33447eb8bd6 0x97413583b70fdb 0x1fc61b382868fdf) (w 0x1f2a3f9c1e70981 0x13d430847f58682 0x1fe620284128fef 0x1fee0d581b30b62))) (q (q (w 0x157c20947fd8e52 0x200628885888fff 0x1f12401c57b06a6 0x1f162a0853b07d2) (w 0x1f1427884f90c29 0x1dcc2b0480584d6 0x1f72403c1ab096a 0x201a404c57b08da)) (q (w 0xfd402b4807854e 0xdfa02bc01904ea 0x178c0b6437f80d2 0x4a4095858a82db) (w 0x15ec09a87dc9017 0xdfe21d837e8fbb 0x100420286c30141 0x66c193830c8d87)))) (q (q (q (w 0xa9c0fb81f304d6 0x111c233843e901b 0x59402b480f8806 0x20460b3872080af) (w 0x204e20184370821 0x20560a881350181 0x205e13881630731 0x15ec40587dd0181)) (q (w 0x206e31284749033 0x2076130833d0725 0x207e0a8833f0729 0x173c2ec80a10e19) (w 0x208620984050802 0xb8c2b188191006 0x394193830906a2 0x104c2af8405100a))) (q (q (w 0x176c2e485f902b6 0x20642bd88030b96 0x208e17185630fc2 0x11d2412c2e30e41) (w 0x1d342c588279026 0x10fa414c57b06a2 0x100c071844b1026 0xd4438387a8887f)) (q (w 0x189441481cc9057 0x1ffc0cb87fb0bd2 0x7d429f81f70a1a 0x1443dd803b1032) (w 0x158c00c80c700a6 0x4c3cf47ff85c6 0x20be35b8474905b 0x20c640985cf0c52))))) (q (q (q (q (w 0x20ce1f4844d092d 0x104a41ac7fd0b95 0x113420b48378aae 0x20ee19e83989073) (w 0x18042de8209064d 0x20f60b388248413 0x16e241fc2730731 0x115431085cf0a16)) (q (w 0x188631d851c88ab 0x1504420c3d9082d 0xcfc0a8883e9087 0x111c24c484585c6) (w 0x21261208588908f 0xe62425c3410c25 0x1842426c1f7017e 0x16c42db85cb0a16))) (q (q (w 0x213e18f87428a17 0x2e0f8800b03e9 0x214618f81610729 0x15043e283f50b95) (w 0x57e0af849c8f8b 0x64429c163018d 0x215e19c875c90ab 0x7d242cc1ab097d)) (q (w 0x6ec15182bd0176 0xd641ab85ca90b7 0x9cc0b3839a90bb 0x234164485f85c6) (w 0x185421f816c90c3 0x14ec42085090e42 0x5b62e5857b0a82 0x20be2c58813105d)))) (q (q (q (w 0x31a431c5670de9 0x12aa432c01902ae 0x9a40fb486787f2 0x21ae01886d090d3) (w 0x142a436c31f0d49 0x150442084550f66 0x91c2dd44558a76 0x1dc05f85b703ea)) (q (w 0xce440b839908aa 0x9cc29d85050b3a 0x101403b841290df 0x13bc30b85bd10e3) (w 0x6ac437887389ea 0x11f43dc886f8366 0x21d62468273086a 0x2ec339875d03e9))) (q (q (w 0x1adc37a8605011a 0x164c23f867f0ace 0x9cc171886f08c6 0xe242d5848d0b52) (w 0x20ec2dd45938a62 0x6e40fa8019017e 0xc4387837b059e 0x48c08e85b705f2)) (q (w 0x104c03a8077055a 0x6cc0d585930806 0x9cc43688750c9e 0x14c41c485ab0b52) (w 0x191c1718675108a 0x191c13982e30f72 0xb941b482c88b27 0x304339808d0ebb)))))) (q (q (q (q (q (w 0x1dc20884950e82 0x15041f4850b080a 0x15041fa82e30a76 0x1d060d981ab10e6) (w 0x19cc1728369058d 0x13d430a85cb037e 0x7dc0dc80190986 0xb8c3a087e503e2)) (q (w 0x115403b85b68e83 0x1dc34a44558b76 0x11521f6c7ff07da 0x15041f6816d00fa) (w 0x200c0d981ab10e6 0x1ee417187df0ac6 0x13d430a43ed85c6 0x19ca22ac7e50986))) (q (q (w 0x1d7604680930eba 0xa84437c34f0575 0x16da43ac6730ad2 0x1ff403b807f100e) (w 0x19ca3fec5bb0b96 0xd441d6887785ca 0x100c20948798672 0x21f6223840e90f7)) (q (w 0x19d43a0887f8806 0x104a440c5a30d06 0x2fc24e48838aa2 0x15fc2238537101a) (w 0x6ac06f8455097e 0x193c2db811d096a 0x1d403e807700fe 0x16ec2e585f9106a)))) (q (q (q (w 0x220413182750b92 0xb8c33a85a30d06 0xea4156480d8cf6 0x834193830b10f2) (w 0x4742f785fd01be 0x1fc403864f0b6e 0x21ec03a807d00ee 0x15ec33d87df07da)) (q (w 0x1ff21f6c5631006 0x200c24683ed04ea 0x1a2c2d385630af6 0x88c2988675101a) (w 0xeb4172887487db 0x193c09180310da2 0x54c060807500fa 0x1d2c2d1875d0d06))) (q (q (w 0xc9c185480d824a 0x14242f785fd041a 0x1dc03f85b70262 0x201c2c5858900fa) (w 0x158c2bd83551032 0xfb401e880d0d16 0x19d411185930cf6 0x14721aac64705c6)) (q (w 0x6c429d86ff0fca 0x210a1f6c26b09ee 0x1f640fa44f989f2 0xfc31d83ec8a3b) (w 0x58c40e88451096 0xb8c18e826b0736 0x9ac0d887b887db 0xaf2406c2e30b27))))) (q (q (q (q (w 0xb8c2dd85b3037e 0x19a22d9c2a10ad2 0x191c17183550b26 0x20f42d0867a86ab) (w 0x20f634485630d16 0x210e123801f03e9 0x15ec41a83530b12 0x204433d85a10d16)) (q (w 0x1a2417187bb107a 0x11d43fd862486a7 0x20c412386b703e2 0xd042c585891026) (w 0x1a2c42a85630af6 0x1a0c2d2859f0cf6 0xd4e34482e306a6 0x1c0dc8071059d))) (q (q (w 0x1fee0ca81ab0346 0x13020e6c1cd03e9 0x21ee25a88758356 0x20ea440c5bb0b6e) (w 0xb94156483b82ce 0x1684345879f0ce6 0x1d4440883b0cf6 0xbe2442c07f00ee)) (q (w 0x1d5e1c488170eae 0x21e42bd82a10611 0xe8c1d4868b0ce6 0x1d5c33d83270b42) (w 0x23415685b70bfa 0x3140d581b10372 0x640b281f703ea 0x1fc03b82e3110a)))) (q (q (q (w 0x1f4327811d01be 0x7d21d1c0750c8e 0x162444080bf048e 0x15ec1a088170732) (w 0x167c33d868b0ac6 0x1fc1d186830b4a 0x191c171835300ee 0x21e442443538d12)) (q (w 0x1684345857b106a 0x1eec41e88110cf6 0xe8e12e868905c6 0xd0441ec8310b15) (w 0x215413085630af6 0x16942cf867b0d16 0x19a2442c2e30d06 0xe8c442488784ce))) (q (q (w 0x21d42db43a38d12 0x9c413085bb10eb 0x1a2c2d0867b1113 0x222e344854f0ac6) (w 0x223613882611101 0xc9c18584e50419 0x17bc2fe85bb04d2 0x201c2c485b70482)) (q (w 0x1684345857b10f2 0x1a24445888d0cf6 0x193c08e80df04ba 0x1d403e807700fe) (w 0xd4e32383530746 0xe8e19f81510731 0x1c8240cc5631031 0x1a2c2cf868302a6)))))))) (q (q (q (q (q (q (q (w 0x21e634482e31032 0xdec29481df04b5 0x1a2c3398687040a 0x158c2b48565061e) (w 0x12f22a6c5530a9a 0x834270888b8966 0x2343ac488f861e 0x7b427680c50466)) (q (w 0x19cc1bc84c1097a 0x17bc447855d0542 0x1fc03b88070b6e 0x103a2f7c66904ba) (w 0x190a3acc611089a 0xf5427686870426 0x1c25f81bd01e2 0x16dc0ca81ab0346))) (q (q (w 0x15f42bf83030eb2 0x17bc2ac85550aae 0x1dc344859f0d06 0x37c03e864f00fe) (w 0x7c06240f18cd2 0x3c434587dd0607 0xd401880470a9a 0x184c1ca825d0cd2)) (q (w 0xb8c19f81510746 0x48c092803d0d12 0x1f4327811d01be 0x191c1a9887900ea) (w 0x1a2c2b1880881e3 0x19ec2d285a10d06 0xd54344835301e2 0x65c0fa40f18cea)))) (q (q (q (w 0xfb4334435383ee 0x21b43278355866e 0x19a21f6c2e304e6 0xfb433d8333101a) (w 0x1a0c2cf868a87db 0xe4c0b383410c87 0x204444248798736 0xcdc3df868905c6)) (q (w 0xc6c43c82670cd2 0x1efe1f6868905c6 0xcd434187230c9d 0x1a243df867b0b4a) (w 0x1a2a1f6c2e307da 0x53440c80c10eba 0x1efe19a864f00fa 0xfb43df881f0cf5))) (q (q (w 0xb8c33a80f10636 0x20dc3fe40f18c8e 0xfb61718855108a 0x6ac20981bf0d85) (w 0x7c38687b903ea 0x1ff6139884505c6 0x207e00981b303ed 0x9cc17183ed0ffa)) (q (w 0x191c33a86891106 0x16ec3fd85b687db 0x217c41d883f05fe 0x2114171805702ce) (w 0xffc25542ff84e6 0xdec17f868308fe 0x164c33480350062 0x1a24139886d0c9e))))) (q (q (q (q (w 0x1a2c2a785530056 0x19cc2b3867f0ac6 0x220217fc2e30ad2 0x1dc13980571076) (w 0x50c3c043ff80fe 0x1d5c15647fb8906 0x7d406281b9011a 0x8ec440801902c6)) (q (w 0x1d413987fb008e 0x1d5e323807f00ee 0x200c1a088171101 0xffc34187570d16) (w 0x164c17f86690062 0x1fc08e81230056 0x21141f6807500ee 0x1a24139886d0c9e))) (q (q (w 0xd54323867505c6 0x1a24139886d0c9e 0xbfe32382e30cea 0x11fc34e837b0b35) (w 0x1c840b3868306ab 0x19fc33986870a4a 0x159c2b485650d16 0xf2a1f6c2e30ac6)) (q (w 0x1d5e1f283ff803e 0x11fc3fdc6b70cfd 0x1a0c34587570956 0x191c07882e31022) (w 0x31c41680a08ffb 0x59c39587d50ff2 0x21542e788310bb2 0x15ec1a0858b05c6)))) (q (q (q (w 0x20b41308842905b 0x1ff42bd83410b12 0x191c171867507da 0x1c821f6c0f105fe) (w 0x191c17183ed02a2 0xe6419c859687db 0xd5434181671112 0x19fc33986870a4a)) (q (w 0x153c2b385690aca 0x191c03f807705c6 0x147628e80c486ab 0xcec33988810032) (w 0x59c41d83990672 0x1ff6323807f00ee 0x19cc0fa88570731 0x181404680bb0172))) (q (q (w 0x118c23f867f0dea 0x20ee0b185ba905b 0x20b4421c7570955 0x223432387fd0d06) (w 0x1fc03b82e306aa 0x210c34143558c8e 0x2234323839902ce 0x15ec1a0858b08c6)) (q (w 0xb8c1aa868b0ac6 0xd56323807f00ee 0x15f42bf88750eb1 0x1dc2f785550aae) (w 0x11f41ea45ef80fe 0x1a0c3ab84ab0ef6 0x47406f825d0bde 0x193c03a8123006a)))))) (q (q (q (q (q (w 0x210a2f7c66900fa 0x20242c5868308c6 0x15342f7868b0af6 0x48c06f8031008e) (w 0x974334831b023a 0x5441d18613072a 0xd5401e8125067e 0xfb403a807d0c9e)) (q (w 0xb8c078867505fe 0xcd41d842ff8c8e 0x15443e7864f05ca 0x1e021aac5690ce6) (w 0x19fc1aa868308fe 0x15a433983690ace 0xe8e17283b486ab 0xd521f6c2e50761))) (q (q (w 0x19cc1b483a304ba 0x1d0433d43558ad2 0x1dda2a6c7e10d16 0x207c3cd45ef8f22) (w 0x19cc15082bb0572 0xa3c1d9833906d2 0x19a419985ef0092 0x21dc1d845ef8b26)) (q (w 0xfb61b483ec8c27 0x1a2433d85ef0c8d 0xd54171854d0d06 0x191c33d86890d16) (w 0x9d413188348a9b 0xaea2a6c6890a9a 0x30433981290542 0x1efc3a0c75d07da)))) (q (q (q (w 0x1a2c1aa82e30a9a 0x1536323867b0d12 0x16cc02b85ef0d05 0xd54171885b0b6e) (w 0xac03f80770d12 0xfb433980750246 0xae03e864f066a 0x9ac1d9886b0cd1)) (q (w 0x1d74437405784ba 0x19cc15080570056 0x193c19a812307da 0xd542a6807500fa) (w 0x19ec32382e30d16 0x208c412402b8d12 0xd4430940578ffe 0x19ec02b882f0672))) (q (q (w 0x1ffc2e786290af6 0x5b202bc5631006 0x13e4402861509e2 0x193c334843f04d6) (w 0x172c02b83350666 0x200c2bd867b0ffe 0x19ca02bc2e30ac6 0x1d5418682e50542)) (q (w 0x17e42f88327041a 0x1f7c40385ad0006 0x200c2bd867b0b26 0x193c03f807700ea) (w 0x1e7c43b400380fa 0x37c00182750fde 0x1fc3278335023a 0xb8c02b807500fa))))) (q (q (q (q (w 0xc0a001c5630cf6 0x15ec00187dd1016 0xb8c344802b0ac6 0x2c414340038c8e) (w 0x19cc1b482e50746 0xae2b385690cfe 0x15e15c879b0575 0x207c02b834d1069)) (q (w 0xb8c01587bb0542 0x5b633d83ed0ce6 0x8361d985b5050d 0x1d3434e847f0cfd) (w 0x83610683390da2 0x3941848225061d 0x17cc41b815b04f6 0x172c2e480c70bb6))) (q (q (w 0xaec11e81eb011e 0x9741d983390572 0x1a0c3f087bb02da 0xfb433982a1041a) (w 0xb8c33d802b0a62 0xb24046870c82db 0x1c5a112c36905ca 0x1e643a843278026)) (q (w 0x81c00f870d0f3a 0x19a443282250ce6 0xc6c19a83330c9e 0x1a2c33d82e302da) (w 0x97442d85b682db 0xce41a683b30b76 0x1a1a103c2a100ae 0x70c2cd82258a4a)))) (q (q (q (w 0xa1c33f81f5090e 0x3141d9809704ba 0x12400c81650da2 0xa841068683040e) (w 0x193c19a83ed0ce6 0x5b403e807700fe 0x1a2c33d82e30056 0xce4150805682db)) (q (w 0xfb41d9807f0ce6 0x4943df82870e82 0x1a2c015816d0072 0xae33d864705c6) (w 0xb941db87f10761 0x3940ad88288073 0x4c2ed8629018e 0x20ac3a885cb0b9e))) (q (q (w 0x162c40986ef011e 0xae40df81bb0af6 0xf2a0b6c2a106a2 0x5b400c80c700a6) (w 0xb8c391416d8a62 0x162c231869c840f 0x1fea106c33906ca 0x8341d182870162)) (q (w 0xcd432782070d06 0x5b433982e50072 0x5b62bd856305c6 0x824272863d0a31) (w 0x1c1c2c483090076 0xa841a8879f061e 0x47401c80df0ce6 0x1dc03f864f066a))))))) (q (q (q (q (q (q (w 0x14c433d807500fa 0x20640b642098af6 0x158c33d82e30412 0x19d417f80030056) (w 0x214a001c0f10c8e 0xc32d402b8df6 0x5b625a885881e3 0x1922104c087000d)) (q (w 0x1622106c3350666 0x24c06242ff8a12 0xcdc328435582a6 0x58c1cd43a38cd6) (w 0xf3c31943ed84e2 0x13c62fb827a879f 0x1c1a27cc3510b11 0x84c275454d8542))) (q (q (w 0x16b60d987288b27 0xe4a2d9c2f90559 0x3022dac2610692 0x200435845ef8126) (w 0x7d22f8c61510ba 0x12d42db45f3856a 0x14842ca46138c22 0xa84049886e8c67)) (q (w 0x1b4615087128ca3 0x30a389c2410c1d 0x9040f84717824e 0x10142b04741848e) (w 0xa9c31b47578552 0x49c09a84988c6f 0x1d7625987d28eb3 0x16ea3bbc0e3101d)))) (q (q (q (w 0x1c1a1a6c34f069a 0x1c823c0c2a106a2 0x1e4616e807d02b2 0x1e7625e855b081d) (w 0x1efe1488333076d 0x16c23e9c097057d 0x1a5a3eec2a3054a 0x16ea048c0950122)) (q (w 0x1a52238c61108e2 0xb2a203c4070812 0x13cc3ae461185d2 0x1f7e2ac85888ebb) (w 0x1fbe009807b018d 0x172a392c1b90e49 0x434097802f0b8e 0xf0c29f410d8216))) (q (q (w 0xf0e2bd8674825f 0x87a142c2990509 0x3bc18a4299834a 0x171c1c080068b8f) (w 0xa6612782988fe3 0x1ff61a281550729 0x1ffe04684630851 0xeda356c2e70d59)) (q (w 0x59c3544801852a 0x201627b853a8d53 0x15462af855100ad 0x161a3d2c3f50f49) (w 0x9740fc480f8af2 0x23421348198022 0x20962bc86b09047 0x1f0c2c685770f79))))) (q (q (q (q (w 0x13bc3fb48298a1a 0xd2413283988fef 0x20b637882b89057 0x2092417c4010839) (w 0x76416548258aee 0x1e941ee8496906b 0x14242bc86b10f8a 0x1b5c0aa81690a22)) (q (w 0x16223e2c3990b1a 0x210e29a87a50aee 0x21163e185550995 0x1d22429c3ef0935) (w 0x2723a4c56d0a1a 0x9641c1409d80ce 0x142435845918b22 0x14342c345098a22))) (q (q (w 0xd6a2b6c46f0ada 0xe6c1c9824502a2 0xb22122c1f507da 0x11943584857827a) (w 0x5a41cd446588d6 0x5a4358446b84e2 0xe4c1cd87fd0686 0x216e3ee82bc90b3)) (q (w 0x17ce16b85f30189 0x16c242fc0770185 0x30c435c07700fe 0x25c1dd876a90db) (w 0x1f742e548758ae6 0x154616b855090ef 0x1a5a43cc1e90185 0x312440c1bf0376)))) (q (q (q (w 0xa342a3488382a6 0x22161f2854a8a8f 0x1c1c0e1855d0999 0x13c025849a9113) (w 0x11fc2cf8594911b 0x1340278540911f 0x46c1f180369123 0xbd415643e3823a)) (q (w 0x225614687149127 0x225e14b82f103f5 0x8e411884ff0441 0x90411e84cc8443) (w 0x15409b85ba9133 0x226e11f849d0932 0x1b120fec1b903f9 0x29c16646c585de))) (q (q (w 0x184e2598612859b 0x112622484670931 0x12f244ec55d097d 0xaf244fc4130ab6) (w 0x13fc31a487990f2 0x94412a81a68c6b 0x158c1a3858a9143 0x229606786c49147)) (q (w 0x1760fd805d03fd 0x136a453c1dd0595 0x50405a44db8a3e 0x147e19b82ac8283) (w 0x1672454c56b0f1d 0xd443e648ab8ed2 0xd2428b8588915b 0x51c2c8456b8ad6)))))) (q (q (q (q (q (w 0x76426a82c70596 0x1c603881408b23 0x5060ea8379058d 0x110a457c44b0d61) (w 0x51c16348b188ae 0xeec3e048b38596 0x22d61f883ca8f83 0x22de19880ef0241)) (q (w 0xfc61f881690939 0x1ad245cc0af0859 0xdbc16348bb80fa 0x2c402348bd83aa) (w 0xd7416348bf86ca 0x153619d854c9183 0x1f1a461c2190631 0x84418948c58b7e))) (q (q (w 0x640098876918f 0x23260d281e090ef 0x1b209dc0410275 0xa9c3da406d854a) (w 0x1dde2bf87768f6b 0xfb242ac2dd10a9 0x140444a43ed85ba 0xe0f28002912b)) (q (w 0x1fc241fc2df107d 0x1435648cb8662 0x15b62bc856c8d5b 0x1f4a21fc57f087d) (w 0x15cc44447d38aea 0x1a362ba868c9113 0x15a466c2d30a99 0xb5c43c405785ae)))) (q (q (q (w 0x91616e824490f3 0xa7a16ec4690f89 0x1b214ec29d0086 0x15c43e0406d80ee) (w 0x17c62b785f0853f 0xf523e2c0f30885 0x1c1a280c50109fe 0x178c0b548cf8de2)) (q (w 0x69c12883828bc7 0x282468c8b3058e 0xc52469c5cf0bb2 0xfc31d48d581e6) (w 0x236600c80c491af 0x9242c348db82ca 0x87418c42498b16 0x237e014806291bb))) (q (q (w 0xc4a470c3c10859 0x1dc3d948e386c6 0x239603f85ac8f67 0x1b6e19880f30db5) (w 0xe123cac3510f29 0x50c31588e79142 0xc41b086e10632 0x9f2474c2150662)) (q (w 0x1d9e3b3827d8516 0xe023b2c1d30ec9 0x8c2474c33111d2 0xcc410a88e904fe) (w 0x49c2e5427f8cf6 0xae415f83990fba 0x2c339804f068e 0x69c0dc81dd03ea))))) (q (q (q (q (w 0x14ec288850d0d0e 0x23ae2b182df0a82 0x196c3b380eb0631 0x8dc276868b11d6) (w 0x9fc198821511d2 0x1fac3eb427f84ba 0x23a413f82308fd7 0x7c213fc331042a)) (q (w 0x1b7c15c48eb8dbe 0xc942fe85b7054a 0xbec0ca88eb0366 0x15a41c982150446) (w 0x196c33982df04e6 0x18c447180fb0cf6 0x23a41bb87670672 0x9fc10a83310626))) (q (q (w 0x854474823684ff 0x140434446318662 0x9fe36d827f0c62 0x153e2ae854f0571) (w 0x77610a81dd034d 0xade15f8553056d 0x194a15fc0bd03e9 0x18c632a855385aa)) (q (w 0x9fc02380eb07c5 0x22cc45e804687c7 0x1b6e15087948cab 0x1b7e152808f0579) (w 0x185412f826d0b95 0x1e5603382bc8ecf 0xada471c2e90559 0x5a42df48e98386)))) (q (q (q (w 0x23b619d885091d7 0x68a211c08d0845 0x21ac41841a3896a 0x15e41ed86ae91df) (w 0x11a437a46af8aee 0x23ce44082bc91e3 0x1d5604482f30ea9 0x107247ac2730725)) (q (w 0xb6c3a648f78776 0x57e1fa815e8e9b 0xc7416a833b0725 0x20641cc431d84de) (w 0x12641ec849a9033 0x23ee1dc83c691f3 0x1f5a47ec4570f89 0xce416248ff8092))) (q (q (w 0x4cc06249018372 0x241629480469207 0xdec2cc8597090e 0x2426139839a920f) (w 0x223a485c59f0d11 0x1d4061490d8a4a 0x7fe0e881fe8187 0x2c2487c37b0d99)) (q (w 0xf52488c04706f6 0x9941c9491388ae 0x8c02349158686 0x245e06b80dd0152) (w 0x10962ca842509a5 0x24660c28173008d 0x1b1a48dc4850b39 0x174c1e446c7814e))))))))) (q (q (q (q (q (q (q (q (w 0x247601981228793 0x247e1e3858f0041 0x2342490c0ef00e5 0x22e2468c2e703b2) (w 0x248e05780730dee 0x2482492c1790eb5 0x33449249278146 0x9243078586819b)) (q (w 0x249618d82ac8493 0x22960ec88a50c21 0x9e1c18041004d 0x9a494c1550931) (w 0xb2c16480d503be 0x19fc3ea8674804f 0x24ae13381f08fab 0x16ec3eb82610731))) (q (q (w 0x2040d585b6925b 0x113c35a878300f2 0x20be234882e925f 0x126447c84470c29) (w 0x53c0ae85ba9263 0x24d613887d69267 0x9c0448927000d 0x249e19782ac804f)) (q (w 0x22405588a7004d 0x9e21882e9019a 0x193a066c085000d 0x249449bc39502c2) (w 0xce432d82df019a 0x1a0c17480ab0592 0x2ac17488a7004e 0xb7c133839a804f)))) (q (q (q (w 0x9e0138430924b 0x218a478c8f10cfd 0x9c33d493988d2 0x93c0f04027914a) (w 0xf520f0c2cf0626 0x69418948a58066 0x175c3eb493b859e 0xb7613982dc927b)) (q (w 0xdbc162824f0625 0x104c2ec809c858b 0x2760aa81690b9e 0x23e413083bb0c1d) (w 0x15e428b809d0732 0x1c0436b858d0aee 0x78204ec40108d2 0x12c2f147019276))) (q (q (w 0x24fe44681f68097 0xe4c1ca82710bc5 0x250e12788c89283 0xe0a4a2c313058e) (w 0x10b437b81490632 0xb241e082551192 0x52617480ab0c22 0xe0e18d80270cfe)) (q (w 0x1bde1c98337110d 0x5241648339126e 0xb7c1c1867f0156 0x1a1a1c1c2e9004e) (w 0x218c0468739013a 0xabc05b82df105e 0x9c1c1846905d2 0x27633d86830cb6))))) (q (q (q (q (w 0xe4c0b082670745 0xb2418d8339072a 0xb7c17480ab0292 0x27432e867d0d0a) (w 0x1ef204ec431004e 0x5262c4856b0a26 0xe0e011817901a9 0x156c2c58901099d)) (q (w 0x1f021d1c41d0aae 0x1aac32745138372 0x19f605584308cbb 0xe4c028825f0bc5) (w 0x248c0034685872a 0x10c417786c1019a 0x19f4013809d0782 0x2ac1e0842a804f))) (q (q (w 0x10ae2338846813b 0x249233ec0550935 0x16c3ad47398646 0x1f0605580d901ae) (w 0x35c162805b008d 0xeec417405b81b2 0xba401387c10cfe 0x211e262809c858b)) (q (w 0x221e33f84690cb9 0xb1401388470112 0x1314013809c908f 0x16e36c805a813b) (w 0x1cfa36cc269127d 0x1d4044864b089e 0x211c162809d0cee 0xe5449a839a813b)))) (q (q (q (w 0x1a0a162c5b51266 0x249c326409d813a 0x23402d464d85d2 0xba432e86f5065e) (w 0xba43e0864d08d2 0x1936196866880b7 0x1f0402d80fb110d 0x11aa02dc02705d2)) (q (w 0x1f043ea465d85be 0x9e02d802705d2 0x16e05588a7000d 0x23c404688a70199) (w 0xba4042868700b6 0x1a0c33d8027013a 0x16e21183a2804f 0x27623183390b15))) (q (q (w 0x36604280a301b1 0xe8e26685550fd1 0x1a211c3bf0d45 0x9c34547d58146) (w 0x211e137839a804f 0x24aa3eac8d10fa9 0x9c400548878386 0x17643ee88a78b9e)) (q (w 0x145c236809f0baa 0x23a444482a50de2 0x19b2464c1c30e0e 0x19ca336c3470682) (w 0xd1c46448d1868e 0x20bc264858c9193 0xd1c45185590572 0x172a480c4690ca6)))))) (q (q (q (q (q (w 0x18541cc874104e2 0x12cc22684910b12 0x119c26087830aaa 0x1554451492388da) (w 0x1042491c9230982 0x1f7420282bb00ce 0x6c4260492b8b62 0x24d645185550cd2)) (q (w 0xf1c24981ed0731 0x10b41dc8923078a 0x1a491c93508c6 0x19d4490893784fe) (w 0x1e0a49fc8a30af6 0x124c247839903da 0xee4249c3c5078e 0x248c49f8463085a))) (q (q (w 0x19cc06880d305a2 0x24fe00485ac9247 0x1e9a491c9230861 0x1e9e451858d0aee) (w 0x2312491c0271245 0x1d743cb8783003a 0x197a462c2670362 0x19b449088c5126e)) (q (w 0x248c1a3834b0692 0x9c06880d305a2 0x14140dc84d681a3 0x346068865a81a7) (w 0x19ea33ec0510cf9 0x229c2d840d181a2 0x145c04f85d50bb2 0x222415182a5026a)))) (q (q (q (w 0x70c38388cf11d2 0x153c3bf4889868e 0x1dfe0e188cf11d2 0x130a453c0530bc5) (w 0x1a0a462c73307ba 0x404f40d181a2 0x172c2dd892b0bae 0xe12000c3f10eb2)) (q (w 0xc6c37b43f1827e 0x248237bc089055a 0x34437b40a5814a 0x23a604489268def) (w 0x34401386f70cda 0x19ba068c65b0cf6 0x18c4336c2df05b2 0x1622068c02701a2))) (q (q (w 0x24bc49646318eda 0xe6413886ab08da 0x19b432788d102c2 0x23aa068c0d1004e) (w 0x34432d46f782aa 0xc8c1c940d18cf6 0x5741cc48d184ce 0x34434148eb84e2)) (q (w 0x29604180a481a3 0x19ca1e7c3cf09f9 0x11343074923804e 0x24be2af840e9257) (w 0x600089478576 0xe6413881eb0791 0x6ec0008491091e 0xf0c4514001837e))))) (q (q (q (q (w 0xf2649b89348787 0x415b808d0851 0x11b423183470832 0xf24000c4191192) (w 0xf0a052c0b7014a 0x34405b80a50002 0x6013866d1246 0x1302052c55d0981)) (q (w 0x9b41cc40d18366 0x196a49ac1690793 0x24ac39940018002 0x162c2bc857705ba) (w 0x1bc433f87af0b1a 0x19fa16ec347119e 0x9c33682dd08d2 0x34a16ec0011246))) (q (q (w 0x15642c682b9077e 0x11a448088a30cb2 0x416e865705aa 0x193c4918347004e) (w 0x23242e984928003 0x1aac130846d08d2 0xd1c0b088eb0732 0x248c013866d016e)) (q (w 0x17dc13c40d38002 0xb7602a803f1086 0x904249c7df0571 0x11b416e8657847a) (w 0x1aac224849d0646 0x113c16a8399072a 0x5840698653068e 0x1e32000c0270002)))) (q (q (q (w 0x433d40d38386 0x11261dc88228003 0x194e07788c307a9 0x1c1a054c0a9084d) (w 0x3d2213c7c30ab2 0x101404f40f58286 0x1f9c1cc46598802 0x144441988248f5f)) (q (w 0x14223efc58d0b16 0x208e2c6858b0af2 0x142628488250b11 0xf3a1d1c50d0745) (w 0x79c05243cf87b6 0x18f41f585be814b 0x13243d285190c1e 0x10742c6849b048e))) (q (q (w 0x15dc2bc82b90136 0xd1c45185590aae 0xc621f5c46905aa 0x222207ac31301ea) (w 0x1dfe16983470efe 0x15ec37787ff1145 0x600086828f4b 0xb4e1698347084d)) (q (w 0x17642e782470c61 0x173a213c067013e 0x19642c485d9048e 0x109e21384110aae) (w 0x1272318c0891125 0x1ffe0b4839900aa 0x1f1c30786f70f5d 0x1e9a3d7c44d0b1a))))))) (q (q (q (q (q (q (w 0x5a41dd82470fbe 0xfac04d882f0b1a 0xb7204dc34708d2 0xb761cc849d0482) (w 0xaea1f5c46d1251 0x20b2213c2b9084e 0x26e1a384690136 0x26c3ff83eb084d)) (q (w 0x2243274427868e 0xbd43efc2ad0f4f 0x192e318864a905b 0x157c17a87ad0821) (w 0x113c05b82d5084e 0xab403a86b4905f 0x20bc416483385ea 0x50c1c2482d8ce6))) (q (q (w 0x8541c083191142 0x20b4419864a905f 0x109a000c001004e 0x19d41e182a10922) (w 0xe540b0864f065e 0xc6c33982d5068e 0x4013867b016e 0x9e18d86308003)) (q (w 0x1a0a213c50d1089 0x84c02340018002 0x6000868a8427 0x147a248c76710b1) (w 0x1ff424840898112 0x18c640c80c68923 0x1582325c2dd0b11 0x11b43f347678802)))) (q (q (q (w 0x142641583990a12 0x1f9e201840501c9 0x142a3fec013018d 0x137c1e743e987d2) (w 0xe6413b85088a17 0x1cde0b387368a13 0x7cc050807f0f35 0x20663ab80c7018a)) (q (w 0xa9c050886b0181 0x1d5c07287a90542 0x10ac3de814909c6 0x16ec2eb85cb08d2) (w 0x59c23685cf0bbe 0x99c3cb41498b12 0xc9430086168f2f 0x18062bd85770af2))) (q (q (w 0x1ea630088490d25 0x28415184bb0ac1 0x17fc2eb85b70b72 0x138c40c44bb8bfa) (w 0x174400f83e7064a 0x90449685cb0bae 0xe543b6858905ba 0xfac3ff842b0732)) (q (w 0x59c24c8469093a 0x1eba16ec8bb05c2 0xf9e3f1844d0f7a 0x1cdc3d7c01f0d25) (w 0x28419280c50736 0x1f5c2e785d70bfe 0xd241a58341068e 0x59c24c84690f66))))) (q (q (q (q (w 0xc942e885d48e6f 0x154062839b0142 0xd041a38737009e 0x11a424e87b30696) (w 0x24f239bc1670932 0x30406380a1009e 0x1274234873700fa 0xd1c0b387b30932)) (q (w 0x6742b047378696 0x7cc358886b09c6 0x113424787af0b0e 0x123e20685cb088e) (w 0x20c2035c06b0ac1 0x1ebe0fb8741017e 0x104a3dec6fb1061 0x162c2ab81f7017e))) (q (q (w 0xfae1f5864a8fc7 0x192e32d82730d51 0x206616e844d0c01 0xb74192844d0291) (w 0x162c23685cf0bfe 0x1aa413882611032 0xb720a4c64b0d3e 0x52632d8149089e)) (q (w 0x192e32d82670d51 0x52600086470292 0x20b6300865d1049 0x17fc2e780490c55) (w 0x123c3904833864a 0x19741cd890907fe 0x19d4226882d1066 0x19a432787370ce6)))) (q (q (q (w 0xd241a58341068e 0x28418143ff82ce 0xd2c1a387d70bae 0xffc22787368143) (w 0x11a405043ff8cb6 0x2860b387b30932 0x16fc050875d0f8d 0x7ba050c3490696)) (q (w 0x28400c88db0fb2 0x99c1a383390ce6 0x52432383ff0cb6 0x184c2b040a18002) (w 0xb9c19286730542 0x1dc20682ad0976 0x31c062807500fe 0x142423687a9009a))) (q (q (w 0x206436b858b0732 0x113c22684470636 0x59c0f282dd072a 0x162c23383ea8293) (w 0x5260a4864683df 0x8b43c186bf07cd 0x24d41cc842b04be 0x5243238167072a)) (q (w 0x1c6405780068293 0xf9e17382dd8592 0xb9c1f3886111e1 0xce41a383eb8ce6) (w 0x28600080a10292 0xb840a4c0010c8d 0x1fc3fe40a18142 0x16041c480a087ff)))))) (q (q (q (q (q (w 0x123e3d684168143 0xe6a39bc92f0571 0x1d40f682ad0636 0x1ff60b3872b018a) (w 0x191c3fe88610ce5 0x1ff61a3833905be 0x196a40cc2e10c8d 0xd1c19c87fd07d6)) (q (w 0x5261c4814887d7 0x19a42db88ff0c55 0x1dc32781b10356 0x59c1ff881100fa) (w 0x52416881e505f2 0x2841c4800107d6 0xb9c32d462b8b02 0xd1c31587fd8ce6))) (q (q (w 0x160400080a107d6 0xfae1a086750712 0x522315c7a10d0d 0x202419241498b02) (w 0x21ac2db85cb0bfa 0x31c03e80770356 0x98411481ed04e2 0x59c1ca86a907fe)) (q (w 0x5241f580a105be 0x1aa63a981ee8bfb 0x14242c5846d0f51 0x1aa4227844d0c02) (w 0x10ac1cc80c70df6 0x1db40f746a982ce 0x131c271860e83df 0xc9415086db0ac2)))) (q (q (q (w 0x1ea437d80c50976 0x162c2c4846d0482 0x113420685090c02 0xab43fe809b03de) (w 0x1d403e807700fe 0xe6421582290d52 0x20640b383950636 0x41f581490bfa)) (q (w 0x605085810712 0x172a04dc1bf0a31 0x90434940a182c6 0x600086828293) (w 0x1a0f7c0a30591 0x7bc1638313034a 0xfae326867483df 0x103621e840501cd))) (q (q (w 0x10ae0d884f70dfd 0xf6c1f984b70d61 0x15b429f853b0996 0x23da21ec3bb0a1a) (w 0x9b41cb44b78802 0x131e28986108977 0x131a271c5830995 0x10041dd8421011a)) (q (w 0x10bc39744c78cfe 0x191c00083c1098e 0x57425d4509898a 0x114c20744bb8646) (w 0x1f0436080cc8a27 0x196a2b6c42f0156 0x193415645fd85be 0x1a8c34346a980ea))))) (q (q (q (q (w 0x17f42b683bf0d47 0x191c28482d10002 0x1b1601186c48a13 0x16a01dc03b02d5) (w 0x201202dc55509c6 0x8c06e416b84de 0xe24336855281bb 0x154e16a867289c7)) (q (w 0x10bc21145098a12 0x1bfe17085088847 0x1ca397c1d103f5 0x3a056c0ad01d2) (w 0x3e01681b5002a 0x16d41ca812b1281 0x4ae1698672805b 0xb4e22b84590ca5))) (q (q (w 0xf52329c0310da9 0xb4c08e476d91aa 0x1a4408f47a981de 0x20ce0448668905b) (w 0x732104c2090c9d 0x54441d41cd86a6 0x2860a880a09077 0x112621384490575)) (q (w 0x6e43a487090cfd 0x1a2432382e90f1e 0x196c09586888e13 0x1c4374412b8e12) (w 0x10dc20741e183c2 0x1c263f488730806 0x6f4384857910e5 0x1434472878f0a76)))) (q (q (q (w 0x4ac32d868904e6 0x6f617481ee8257 0x162a384c35310d5 0x1614097402d805a) (w 0x19fc0fa88630ed6 0xb1c04680ab0372 0xd1c33982e90592 0x4be37f82730672)) (q (w 0x12b421a83df08bd 0x18b421784750952 0x23ac39f85bf0cfe 0x123407d8101020a) (w 0xf2a1efc4630296 0x14441ef804b114e 0x12342c4858b1016 0xe641c986470002))) (q (q (w 0x1052025c6ff04e6 0xe641c98101020a 0x12f21efc6ff04e6 0x13dc300445f8aaa) (w 0xf7c22fc45f09ea 0x9cc1c9804b0aae 0x16a4323812f0dfe 0x196c34485810712)) (q (w 0x1db422c871a8097 0xcbc13f87850412 0x7c0e6412f8c9e 0x9cc1f687d70bd6) (w 0xf7e1a383490dfe 0xe342c2c01f0a39 0xce41a3867307be 0x21aa1efc6ff04e6)))))))) (q (q (q (q (q (q (q (w 0x20c43d780a10356 0x117c2c4858b0a22 0x5641c98001091a 0x9cc1cc816302a2) (w 0x12c32d83df0dfe 0x20c2025c12b0d12 0x4ae2c4858b0a22 0xf7e04687ad0181)) (q (w 0x117e0b182770731 0x10f20f7c64d03dd 0x1c7c33f81ef04de 0x19cc17787450d0e) (w 0xd1c1a4834b0cea 0x10f632383390682 0x1414286860d0d0d 0x19d435484128b53))) (q (q (w 0x9bc2d485890af6 0x15b433f84010726 0xbd421e86ff0002 0x334156460d8c8e) (w 0xbd432687650d53 0x67c2b0471b8cd2 0x1b6c15086590396 0x1c6c33a857b0dde)) (q (w 0x1c7e32381e50d0e 0x15e415d841b08e9 0x1f0c2c684270ab2 0x17ac314871f0a1a) (w 0x53c49985cf0bae 0x9dc33480890c9e 0xe4c1ca891504de 0x10f437f8001091a)))) (q (q (q (w 0x1834339864705ea 0x19fc1dd805a8113 0xbd42b685a90b12 0x764362865480b7) (w 0x15ec33a805b0d0e 0x10f400085a90b12 0x12c344864705ea 0x19fc217844880b7)) (q (w 0x156423182bb0836 0x143421385890b1a 0xc7c38d86748837 0x106c34387df0646) (w 0x22418d805b0ce6 0x191c37f800105ea 0x16e0258689087a 0x12e4314886b104d))) (q (q (w 0x13341d185cf0b96 0xb1c02381b90092 0x143433f80b1117a 0x1ada044c7450d0e) (w 0x5ac33440b180fa 0x2c432783a39196 0x1d14343850d0112 0xd2c33a86730ffa)) (q (w 0xce41a083470692 0x2260f28001091a 0x1934058c7ad106d 0x109e1c9826f0837) (w 0x10f60ac807d0181 0x109c18d82e70161 0x1bfc3e187f50cea 0xb9c344805b0112))))) (q (q (q (q (w 0x4406140b18096 0x19a419b81f9055a 0x14fa061c25d04de 0x18ac2c4853b0d5e) (w 0x1e842c64427891a 0x5443438001084e 0xab2213c6ff0732 0xc6c21384190fa2)) (q (w 0x10f432780c30726 0x1a1c0ec82cb011a 0x1bfc05b82e70162 0x12c344805b0112) (w 0x1d4403f84128163 0x155c0e381c50576 0x14343e1868f0ab2 0x4ae41b812a8187))) (q (q (w 0x123409581510bdd 0x4ae37f845f0002 0x162c41184530ea5 0x24c2e78629104e) (w 0x1f421e882b012e 0x117c000848d02b2 0x1f7415d42cb8dfe 0x245405080b90893)) (q (w 0x9940e544b9872a 0xa8c3ee84270bd2 0x79415b82bb0372 0x117c061812b00fe) (w 0x100c23a40c38dfe 0x15ec0cf83c30ac2 0x18a419282b905f6 0x1d442e785d10fba)))) (q (q (q (w 0xe64415826f0b96 0x123406180930172 0x1fc25c845f0002 0x1bfc04482cb0256) (w 0x162428885ca8187 0x1a342ac87dd08e6 0x1fc06180970e9a 0x117c05886730256)) (q (w 0x16c344804b0112 0x5741cd404b8dfe 0x1052058c2770113 0xccc3af40c38ab6) (w 0xb2e19686ca8257 0x12da06cc2e901b1 0xcc416943c38ae2 0xcc619887a885a7))) (q (q (w 0x7ba20ac2e90ad9 0x25444141ef85d2 0x34e2b980d2884f 0x3a25bc2df1211) (w 0x1bc415d400f80f6 0x124a03dc131025a 0xaea096c511037e 0x4c6093880b0ab2)) (q (w 0x178a249c8a70a81 0x2bc49044b98262 0x14c42b1804a815f 0x15b617382c88a23) (w 0x1d122b9c2e71069 0x2ac32345a985ce 0x139437945d18cfe 0x1afa2f1c5890a32)))))) (q (q (q (q (q (w 0x13b444f45eb8362 0x1d404280070596 0x6f41b88281055a 0x1afa2f7c6690c9a) (w 0x19d43ab85b70356 0x12c406885eb0bde 0x158c37f805b058a 0x19d42f5841a8c1b)) (q (w 0x193a20dc60d0af6 0xce40de460d865e 0x4246802d0c1a 0x18ae20d85630dfe) (w 0xb432ac3410ce9 0x1bfc000848d0c56 0x19d2016c41b0ac6 0xb42bd864f11d2))) (q (q (w 0x17bc33a402d8836 0x1f7a20dc31f0646 0x158c02d841b0636 0x1054263402d805a) (w 0xb432d85630002 0x1c940f8402d8c8e 0x10560d8826711a2 0xab404281dd000d)) (q (w 0x77620a86690c9a 0xa9c15480d10b6d 0xfc31d85e30aba 0x23ac1ca82c5029e) (w 0xd042bd831f103a 0x1bfc28881dd0cea 0x193a0eec6870ac6 0x212c41942c591d2)))) (q (q (q (w 0x77432782c50cea 0x77632385630dfe 0x36a162c3490fd5 0x1a8402380230ec6) (w 0xbbc1b8836f050a 0x2261388088850b 0x23543b685010e29 0x10560dc88a886df)) (q (w 0x106e2e4861907ed 0x1922263c01f0f2d 0x1d422f1c32f065a 0xae415d81c7038a) (w 0xb41748646838f 0x186617487268bdf 0x77434385a90cb5 0x19cc19c85ef05d2))) (q (q (w 0x9222f7c3470c8e 0x772124c6151036 0x20eec2e9005a 0xa142d4462b8ac6) (w 0xb432d86870846 0x158c02d82e903ba 0x196c3ea857280b7 0xba40ee802d0d0e)) (q (w 0x18ac02d85810712 0x8ac35f402d8c8e 0x41420b405b8e62 0x4061c983990202) (w 0x41635b81030e65 0x4d415d80a5056d 0x1be428c863d0b7e 0x2962b185890b16))))) (q (q (q (q (w 0x15642aa87f30571 0x14440808261014a 0x19cc3bf856311d6 0x2502052c5630a12) (w 0x158c2da83950262 0x7762b1877e8203 0x183c2f2803b0731 0x11bc23985b90e26)) (q (w 0xee2b185090a22 0x7dc1cc801d0971 0x158c0d882670e82 0xadc311809a803b) (w 0x10a4192808d0bfe 0x153a04dc42f0f4a 0xf6425e83cb03d2 0xec39988c507ba))) (q (q (w 0x162437c858b03ba 0x26c33f85630a12 0x40428884630b06 0x142400e86f903ba) (w 0x103a01dc48d0ac6 0x155c30084bd07ba 0x7401d858b0aaa 0x158c284848d0202)) (q (w 0x6c41ee8600803b 0x155c25e84c1081e 0x40400e85890aaa 0x19cc2b18509091a) (w 0x76323862b014a 0x146201dc02d0ce5 0x12f202dc05b0df2 0x26e2aa882509f6)))) (q (q (q (w 0x18ec04d805b0b11 0xe5412f814f007e 0x144419184bb0726 0x195c349405b8ac6) (w 0xe4c1ca815d029e 0x20bc00340a58ac6 0x19d417a82ad010a 0x19a4052831b063e)) (q (w 0x16041c4865b00b6 0x1c6c343405b8a22 0xbd43428832814b 0x14241ca864f0262) (w 0x406246865b0ac6 0x40432d80270c9d 0x158c284862b00b6 0x17bc016801d0c8e))) (q (q (w 0x15ac418401d8076 0x15ec2c58687102a 0xb84000848d0682 0x1b9433440278ac6) (w 0xee128882c805b 0x16e09086530239 0x82402d80ef000d 0x194c198410184fe)) (q (w 0x4020aec087116e 0xb4c49b41018636 0x4062b180010202 0x193a0a4c8150291) (w 0xc6c18a41018202 0x86c22c882c83bb 0x237446a831707aa 0x10422c8036850b))))))) (q (q (q (q (q (q (w 0x9441f88385023a 0xab417383150632 0xf6622183d4862f 0x237400380af0cfd) (w 0x115c42683d50e7e 0xe1408e8339088a 0x10c0208181062a 0x42c08389006e)) (q (w 0x19a4133856305c2 0xcc36a811c806f 0x40d8803708b2 0xde334831b0ac6) (w 0x16042b183170001 0xc6c01b865b0712 0x1db404e83d8806f 0x25c124409d91ba))) (q (q (w 0x145c1238515056e 0xac41840af8b12 0xdc433980af0057 0x204c18c8251008e) (w 0x77419c858b102a 0x20dc04e83d70066 0xdc03a82090232 0xb84000848d0a22)) (q (w 0xde18d81010ac6 0x27608d81810da9 0xf5418c84570075 0x31c11d87bc8077) (w 0x116408f814b0d22 0xce42c588150076 0x82441b88dd050a 0x123401b809d00ea)))) (q (q (q (w 0xc6c2b182e10002 0x12c4202806a806f 0x21ac16285b70182 0x1f5c1a3856305c2) (w 0xee1a583490b96 0x1584035c4030d61 0x12d40b6819d09f6 0xd241c6809b0076)) (q (w 0x7c43ae88e50696 0x158c0d881f70032 0x20c201dc2e104ce 0x5443f185890e82) (w 0xec4268399106e 0x99c0d881f70032 0x158c1708001091a 0xf8c019876c8077))) (q (q (w 0x48c189821b043a 0x8743b684590d22 0x1c47383130436 0x16041c482ad05ce) (w 0x196c2b1831b0002 0xb1c18881a68137 0x227a04ec2e703a2 0x12441880af09f6)) (q (w 0x158c409848d106e 0x20c40b183c8815f 0x205405780470476 0x27433983471146) (w 0x26c03a8209106e 0x3bc334803b0cb6 0x1234288803701d6 0x4042b182e10002))))) (q (q (q (q (w 0x76c0d340378c9e 0x26e173872e8077 0x11c10781cf034d 0x84a04ec1230062) (w 0xf5400384eb015a 0x115c22c80310a02 0xf52057c0f10236 0x110c01a85010b26)) (q (w 0x14042a441018242 0x40422b84a1093e 0x2bc0b886910502 0x2dc10482ad05f2) (w 0x12c18d80010712 0x118c2c48505005a 0x19d42bd83410b16 0xf52057c563006e))) (q (q (w 0x115c22c85010eea 0x1e7c01d86728203 0x1a441cc820f04e2 0x2bc08080030296) (w 0x405b865b11ca 0x1624282802d0096 0xdc33a857b0682 0x1ca01dc56305c2)) (q (w 0x1ff43778007011a 0xaa057c209055a 0x26c33986db048e 0x115c08e8075102a) (w 0x1234057863507aa 0xd042c585890002 0x79433a857b05c2 0x12c01d8895051a)))) (q (q (q (w 0xdc016831b0ac6 0x8142f0830e8057 0x1d340dc808f04b6 0x1b6c3778651008a) (w 0x16043fe82e70542 0x79433a857b0ac6 0x8240e78630808b 0x1a4402282ad00ea)) (q (w 0xec146802b0296 0xc6c000848d0712 0x14142c5802d0096 0x19d42bd83410b12) (w 0xae2b182e1006e 0x104c0dc80bf03e9 0xe640a1855f059e 0xbe412e8281061e))) (q (q (w 0x8dc1568239040a 0x45c08a85010e1e 0x41c480b708ae 0xd04016804b0636) (w 0x19d42bd856305c2 0x196c01580df006e 0x2340f680c48077 0x94418782cf113a)) (q (w 0xbe42768205049e 0xa0415682390462 0x44408786910732 0xec001814b02e2) (w 0x41c480b70cb6 0x158c025831b05c2 0x19d42bd8341005a 0xee01580df006e)))))) (w 0x1c01880e9008d 0x82415680450442 0x9b851a 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123153826103361),(1,990894183341555753),(5,252227970163589125),(7,24740957986821),(14,8523358232),(19,69517920393602312821702672),(21,47456020589041788546940953),(22,102266124640317),(27,6899654276458270130201),(28,9445818439364976763040),(29,50780677273446461034692633),(31,222654191878160),(34,178110283612463618497081857230161137247208008476491801),(37,131949919125569),(43,292172589650920822259486687236),(45,66497856896844568011686036),(46,101166412513425),(53,3911083584180025802768),(54,30238314799123),(56,117658147291287),(61,38387748483619838664892443),(68,2398346976348961218577),(72,26295833830209098598187012),(77,99153602357404110958502581691866699271493926399331944803730685977),(78,4462595630550416228256093784219796),(80,1765446791144415257),(82,842266049319321644),(84,8191327264457341788313),(86,824246153520513171),(88,4169256927623244914705),(97,6644531220),(101,55617081717386495095152791),(102,10872889493),(104,6577004549),(105,60480052191273),(108,972878135094829192),(110,65288783422205408773832849),(120,990894183878492312),(122,8043627195683057139858),(124,544759510679549847462653173900),(130,5838741533),(134,125236539970805682994354307221482377445380),(149,106114483298452),(150,314472437459408636010303971369),(151,8301890619914446962716),(152,38387748483619838664908831),(157,103366643687583),(160,1148519072331587753),(164,152464945346011808818113607867526803521552),(174,557139515535317968272617586835),(175,508960090381066257),(181,62129789476909),(182,7248093219),(198,1008911880453062808),(201,508966138030858257),(209,225203073663139875),(222,855787295844262041),(227,2393579367619406385450881522991108),(230,727939572774482331711354249224),(235,132506654728361),(240,38219645784945554145328107145926033560),(247,855786745819766828),(254,96768365756455),(255,828762948092846216),(256,828759099801927719),(259,53329065648153),(260,10872856604),(262,106115556016156),(274,140203907735654),(282,8154384221869138354346),(290,2555744560401244932605849385508872),(294,12819243169),(318,97318390276254),(319,102815948365981),(323,132504104607902),(332,128654404575399),(334,1080969475564863656),(335,6912925734),(347,279253966913847318),(351,16926732546704362220757015),(357,1062952328209211555),(358,7010591510957521100953),(361,8302030231502895423635),(366,968378385838825641),(383,4686022498755535527998),(385,252224121268805654),(398,508942495980642349),(400,102258675392541),(403,2066251533779346857989),(408,68008977214817165452148883),(422,1783460091014864912),(425,252227970163564552),(426,3578920582117436104712),(429,38083487868852574695440400),(432,106115691405456),(434,106115691372688),(439,596757828106610275863823229085),(445,140200551833744),(447,28713242729567838944813060),(448,855787295844180131),(449,55616823408919120069165201),(465,7010605007459194880065),(481,6912983127),(487,4132561623150479679532),(495,6936804517063113834521),(497,465521978473571079637641101456),(499,118210252169385),(500,18777597028115513481014114180374069252),(501,12684050476),(502,292766963879583761),(511,252224121268805637),(515,3911101602428839280644),(518,1270060728543592475),(522,91817744670823),(525,33853465088905123471802384),(530,9445881514501657534679),(531,3579060194255640403976),(533,62129319551017),(542,292764764051021846),(543,50031738724372),(548,118781315487992678782779396),(552,508960089374457885),(554,216061618896932),(558,15034196124),(559,4169256928722756509713),(560,62129655521328),(562,32040113316027771239383056),(565,3578961117264539361297),(568,119687567279481713177509904),(583,12617973852),(584,2150175605558333567907064235614253),(585,2292179709277115165411320730451992),(603,508942496047636512),(611,292764765124894745),(621,1085496718316322982),(625,100066832949305),(632,122105640140007374858846224),(636,4686022498755333808183),(640,132507057733805),(645,4132570631999001862188),(647,508963389318815791),(648,8523751489),(649,5503557661),(654,470472525350943405326129635336),(655,101166680875156),(668,572019282331623504),(675,9445818464107209531561),(678,3800322045599298281513),(680,25087498400989216531152900),(681,12214345785),(694,104465886945430),(697,127005875314838),(706,57430728192253833657974809),(710,69826371108926),(711,573457),(712,77682007170795373673767081),(724,127006345191593),(726,2751627269),(727,213862125879372),(728,216056316706820),(729,7084396501101247135892),(730,4685765761687112507433),(731,218255339962372),(733,217706389553168),(734,224852409729028),(735,224853215133712),(737,3318025),(739,855787295844049043),(740,213858098855952),(741,215507366297616),(742,3187039),(743,220455168622608),(744,100615448084504),(745,3763523139640452431888),(747,3252503),(749,3219739),(750,77077544396103195135762582),(753,103916398542876),(757,6912581673),(760,2576168111189413295851028506460176),(761,19042611016973841802141704),(762,3285297),(765,3219821),(766,11274821689),(769,9445602264932320223377),(770,51682885427225),(772,3252551),(773,8707709976289488380049),(774,12685107228),(776,100616455266454),(777,445905846233350148),(778,216061149134924),(779,224307486343244),(780,118210252169369),(783,277327586008310764883130056708),(784,14905536726140376105006),(793,1153061708514549982),(794,8892389092806341533859),(795,549504031228649507),(796,549504032906559538),(799,72544183171941936441696396),(800,58337681405925716353351833),(801,141303418437728),(805,6198542893668553302041),(806,12685107244),(808,4353697344563485859865),(810,102263104741439),(811,38387748483619838665039919),(812,1252046328155013143),(814,436884902009708561),(816,797230050293841964),(822,105565330546729),(828,869289847181066376),(830,53332622581777),(838,3468379733113595944982),(840,123706736386205),(841,33851730937318615227285520),(842,3911115109376611991556),(843,1697253593662491852804),(844,828759099802067089),(845,9445602264933595480233),(846,77380144799411771899379857),(847,3578961118364319547417),(849,108863933456486),(850,2398346976349430980633),(851,100065961246871),(852,103366442369177),(853,53332622712861),(854,963870936913961112),(856,3911115109377417396240),(857,101715093749800),(858,6509797396),(859,712724),(860,106114751733918),(861,869295345141883030),(862,105015038714000),(863,843812),(864,828762948092846230),(865,3062402729309374701572),(867,1148519072331456665),(868,105014837387408),(870,855784545856987280),(871,869297544769233046),(872,4353697344563485990953),(873,1148520721666203798),(875,572024229395619902),(876,29319919365766935778459665),(877,571989592027619366),(878,1153061707440644286),(879,4353683833213707034643),(880,140200551866512),(881,292766964819296288),(882,102258943959085),(883,192967377928208),(884,104466155413658),(885,8707705472689861009553),(886,846779546565075101),(887,571989592027619350),(888,69825297104947),(889,4685752250888431747114),(890,64877494984726),(891,1842025578270933025),(892,909419),(893,292768064397778953),(894,25993159635432724009992196),(896,69520245237368733740368022),(897,824254399589310608),(898,999917878961758361),(899,3800308533151081578537),(900,118779028028668895664709640),(901,1040422780971647024),(902,22541666271252),(904,128655344099495),(907,2066183972087281123336),(908,855785096552456355),(910,855784545856987286),(912,252224121268805652),(913,436879952932216857),(916,294932),(917,3578961115063435575316),(918,752131927318011940),(920,884839),(921,753751),(922,968375087236694163),(923,4353845966649791275046),(924,292758717542432797),(925,101167351193623),(926,292766964349476896),(927,6174728212),(928,499930348118155300),(929,3578961117264539418653),(930,1040435979876753577),(931,968358592548864147),(933,106114751766686),(934,391847256133091353),(935,7584096264),(936,16624427273292065200537604),(937,8255143956),(938,12953297049),(940,53332488216599),(941,828762947555868816),(942,7181017129),(944,2066283047980212838408),(947,549504032302620722),(948,131403183644834),(949,64877025083414),(950,8633995065286276374685),(951,855785096552505513),(952,999917878961709203),(953,679972),(955,572010485097390109),(956,77378373745322217379725465),(957,77380661380310575825158317),(958,130307162087642),(960,4685936897923196837929),(961,753700),(962,1058450378654703789),(963,1058450378587480221),(964,8191327264457341984921),(965,6899875012220955107473),(966,64878568857638),(968,35736879603737),(969,1148548761762881719),(970,35665377961693285969993747),(972,2066283058976738533384),(973,16624242828369326241873924),(974,884828),(975,38385571736285695195611140),(977,33549388792942766262992900),(979,10268876828),(981,7583670308),(982,12617973781),(984,10404391516031340994578),(985,6174220307),(986,3800295016303744548899),(987,136187308481103552499790544900),(988,252227970163572761),(989,3578920574420452016145),(991,9445818439364708245664),(992,7969961814929762885780),(993,572024230469492798),(994,999920078253678749),(995,224307486400605),(996,62128916897833),(997,572019281995743291),(998,572010484828979259),(999,53331817111577),(1001,3210012722792375828505),(1004,104465885880343),(1005,1004367593928802326),(1006,216057726263300),(1007,103366442295324),(1008,6510305300),(1010,7584178212),(1011,1270060726664527899),(1014,12953559084),(1015,2066220001434324377605),(1016,855787295844180125),(1019,217710886494298),(1020,163859),(1021,1753108),(1022,12415582248),(1023,3579082717203660210193),(1024,77378373745326615426236561),(1025,572022031445876783),(1026,62129789337645),(1027,549504029684998179),(1028,572022030372134943),(1030,62125427204121),(1031,572022031244836955),(1032,3578961115064509341716),(1035,2398355983548215926801),(1036,10201079865),(1038,2398346977999235440681),(1039,252227970163482629),(1040,16322195849916354211774480),(1044,314470925933356873232188555280),(1048,3542202729407614976016),(1049,101165607100460),(1051,1007636),(1052,6510190612),(1053,1783461189653897241),(1054,2576168112700201509370556865216528),(1055,508942496181854240),(1056,5436448788),(1059,4169256927623245045792),(1063,3578961116714783604765),(1064,3578961118364252438557),(1065,62128917299232),(1066,292756517445337105),(1067,855785096552390815),(1069,118781315460970530121891844),(1070,1765480877145907216),(1071,252215324504645640),(1073,6308945942),(1074,2066219999784788459537),(1075,77380144799411771899748512),(1076,2066238020781105881096),(1077,216056316764181),(1078,14499393062208215891976),(1079,35665488646664077439131670),(1080,204819),(1081,4169455102498047205380),(1082,56630687752217),(1083,16624611794784794387357705),(1084,292170473846228521325665894420),(1085,335907),(1086,6510305362),(1087,794715),(1088,16624242828372074685399044),(1090,1153054011731345489),(1091,31132238184038102213140516),(1093,884843),(1094,53332622319625),(1095,1148550412104376535),(1096,62129654865929),(1098,8892253984817319059613),(1099,132504104542374),(1100,531481387455619119),(1101,14610258206123582955552),(1103,884756),(1104,12819226787),(1106,1053962170109403277),(1107,29017208250474767954706456),(1108,69826572509222),(1109,9408839381174296338594),(1110,572010484828954679),(1111,32039965656484245567414288),(1112,1013431976647172250),(1113,101167352037535),(1114,6509699080),(1116,999917328065290387),(1117,6509797401),(1118,842274297670394025),(1119,7932969247590541803664),(1120,869297544769233062),(1122,5839101988),(1123,855787295844196525),(1125,104466155413661),(1126,463906499706937385),(1129,25993897577256564964868112),(1130,986392784616775837),(1131,201763470950416),(1132,2066220001434055917585),(1134,1058449279075770522),(1135,62870636630567371377090700),(1136,126458737123478),(1137,103366375186580),(1138,2751668229),(1142,3578961116714783662109),(1143,973049888603068205452289581072),(1145,19607248888953831025780042417634934788),(1146,4169256928723025199145),(1147,531481387187494994),(1148,53332622811168),(1149,1630216),(1150,1013431976647418013),(1153,2324541972460802875400),(1154,1148550412170936464),(1155,9445881516149850955920),(1157,141304358772848),(1158,1148550411634614487),(1159,1148518521636069520),(1160,9408807852679108083856),(1161,1053966022695551133),(1162,4169256927623245127727),(1163,534855083523274103454310801556),(1164,106114550341785),(1165,1148548761561784510),(1166,66498484090639526938181777),(1167,1188988787217334276),(1170,292766964148150304),(1171,102816686514324),(1176,1769972934183206944),(1178,3578961118364051021841),(1179,102815948316818),(1180,69825498636310),(1181,7010609527556194721942),(1183,2751537157),(1185,126455314186407),(1186,69520245237368733807599784),(1187,4353845966649791275030)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2272157,get4 s2272157 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2272157 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19cc3fe8591004d 0x11c15080490d3a 0x8c4102820f061e 0x118c04e80750226) (w 0x3b422b81e501be 0x141404d863507aa 0xd042bd858b0b12 0xb84000848d0cea)) (q (w 0xec44a828d0712 0xb418d85630096 0xab2013c02b006e 0x9c0878691008a) (w 0x12341c4803b051a 0xb4025831b0002 0xd042c485050b16 0xb8401b86750af6))) (q (q (w 0x9e327802b0ac6 0xae01387910cb5 0xd1c33987fd0591 0x162a01bc1e50672) (w 0xb842b185890292 0xdc1cc86fb106e 0x564063851103ca 0xb8421e808d00fa)) (q (w 0x9e01580270646 0xae2b188371079 0x112c084806901cd 0x173c2ef810d005e) (w 0x42a017c5c90b8a 0xde2298413081a 0x10f449283ff005d 0x1342e785df006e)))) (q (q (q (w 0xd2c1a4839b018e 0x9c0ac807d072a 0x15b432d402f85c2 0xce41a38673005e) (w 0x56421e8395011a 0xdba017c02705c2 0x178c32786690f0e 0xee30984c0806f)) (q (w 0x12c1cd825d006d 0x9c17d802f0672 0x19a201bc56305c2 0xdc0a58045825e) (w 0xbec01785630002 0x249432d40378672 0x6a43dc404b804e 0x196c050882110d6))) (q (q (w 0xd241a5834705c2 0xdc025838f02c6 0x249c38c8208806f 0x79432786730ffa) (w 0xce417d8037005e 0xcc449b402f868e 0x12e13f8209006f 0x1ff415640698c9e)) (q (w 0x1d403f80b90892 0x19a412f802b0142 0x424681e500d2 0x5440a5839300a2) (w 0xe540ac864f065e 0x9c2b182e1005e 0x19a403a803680d3 0x196c2da82670056))))) (q (q (q (q (w 0x4246864f00d2 0x5640a5839300a2 0xb84017839502a2 0x1954017c0270ac6) (w 0xa9c3d88308806f 0x1dc03f85b70bb6 0x904015883b0142 0x19d42bd85890b16)) (q (w 0x1440178001091a 0xe540a881590726 0x9c2b182e1006e 0x198c2cf86dc8003) (w 0x9e33586650cce 0xa62015c1a30ea1 0xa7446f402f89d2 0xb9c01bc3fb0066))) (q (q (w 0xbc27482c707aa 0x14c423f859d008e 0x199401386630cbe 0x24ec003402781d6) (w 0x1a42028c5c70cbe 0x198c23f859d04a6 0x94c3c940698d06 0x1a4331802708fe)) (q (w 0x235418983150712 0x142013c65f0636 0xc54013841900e2 0x23406040278636) (w 0x116448e40518da6 0xf54034c691008e 0x3e204dc21b043a 0x166204ec4590066)))) (q (q (q (w 0x120c48240af8b56 0x39e2cf85990b2e 0x3a634884590d39 0x3b6099813710c5) (w 0x3e648586dd0cfd 0x1ac434984f3113d 0x1b8c06387e1009a 0xd0c341883902ce)) (q (w 0xaa026c1e5068a 0x81415a82b103da 0xc4c39580c707fe 0x1b8c32e82670c9a) (w 0x59c1a183390cb6 0x19d4339804d0d06 0x1a1a015c33901f2 0x87c0d181d7038a))) (q (q (w 0x16dc3ee8195035a 0x19a413685bb0b96 0x1361e98205112a 0x172a080c3890b65) (w 0x118c13681099262 0x148410c859d0cd2 0x40402683d509ba 0xcbc46a86e30626)) (q (w 0x1a0c0b3804d8c9e 0xd141a18339016e 0x1d403e807700fe 0xce407c86730056) (w 0x1c32015c6890cea 0x8fc39e41018266 0x59c42a810106b6 0x196c3fe82dc8203)))))) (q (q (q (q (q (w 0x415781010217 0x249a080c6830672 0x232c334410d85ce 0x43432d839b04ce) (w 0x1f434181670c9e 0x19d419c810100ea 0xce407c802b0cfe 0x104c277806a8057)) (q (w 0xee444f84f50b1e 0x19cc1a28343085a 0x11fc05b83150d4e 0x1a43b6406b8672) (w 0x1d403e864f01d6 0xc54274825300d6 0xce423f859d0626 0x193c0ac86e280d3))) (q (q (w 0x1a4326832f04de 0x7c12240698ce6 0x14b42d4865b04e6 0x14c418984e904a6) (w 0x1a94327406b855e 0x1ac326832f04de 0x19fc23f80690b3a 0x214a034c3390002)) (q (w 0xe242d5859908c6 0x59c19c85310d06 0x214a034c0690d06 0x173c31487e108f2) (w 0x19d4034802a8203 0x1ff41ef856c8057 0x1a633984b70cb6 0x234c00f87090e19)))) (q (q (q (w 0x196c07884450f66 0x58c1c780a107ce 0x19cc05b80690296 0x19fc34186dd1216) (w 0x12dc08540698672 0x6e43c6410b8ce6 0xb9c34382c70aca 0x7c1a9410d8b52)) (q (w 0x111419387b30b62 0x19a4086865b01e2 0xe3c050864f066e 0x1a4085814b02b2) (w 0x11fc485859d0a0a 0xce405b86830dba 0x8e2034c67f0ce6 0x97413386690a02))) (q (q (w 0x14841ea80330736 0x241c2cc8597090a 0x8c427f8710821b 0x150c48d410f8472) (w 0x18d40d283d50466 0x43e0878035000e 0x3044358195000d 0x43e08782cf011a)) (q (w 0x234c060887b10d5 0x172c334810f00ca 0xce412e827104ce 0x19fc19f833d05f6) (w 0x196c344833b0ce6 0x63422e80f080cb 0xcdc032810c821f 0x1cf41338669021e))))) (q (q (q (q (w 0x2dc34483e70cb6 0x19cc33f83390712 0xcec0348167091a 0x42c17d833d067e) (w 0xbec19c806902ce 0xac19d833f067a 0x1164341402b8cfe 0x118c30240658c9e)) (q (w 0x1b402640698b32 0x3ec197831501be 0xd141a18339016e 0x59c339833b0cea) (w 0x13421e864e809b 0x59c060807500fe 0x1a24034890b0d06 0x13633980970672))) (q (q (w 0x167432785050745 0x1344318463087a 0x19cc19d80970cea 0xeec343404d8672) (w 0x1e3434340698a4a 0x18da085c5050a4a 0x1ac41ad80910afa 0x12641cd8447047e)) (q (w 0xfb4341816711f2 0x16742cb84631216 0x1ff40dc88e50216 0x23409982c9059e) (w 0x159c20083390002 0x436344804d055e 0x118c2ce80690ed5 0xce4344810d10c6)))) (q (q (q (w 0xafc25b40698ace 0xb3c3fe81b904e6 0x436157808d0592 0x1ae33a832f00d5) (w 0x10ec2b081a10619 0x18b415384770afe 0x172c2df883110d6 0x58c13b839a821f)) (q (w 0x419e810e8223 0x43c035859c821f 0x118c32783390002 0x1234057406b8222) (w 0x10f4431846300d6 0x1a429880ed021a 0xce41c48567009a 0x19ca015c02b0802))) (q (q (w 0x21ac209404d8676 0x3140f486be80d3 0xb3c163808d0ffa 0x1a1c2b2810b0372) (w 0x1ae33983390a4a 0x13cc2d881b5097d 0x12435885cb0966 0x85410d8669008e)) (q (w 0x12642238007032a 0x118c23f868311f2 0x3ac2e383130b3a 0xce418a80df00da) (w 0x5406340af8ce6 0x1da40ca85b110d6 0x172c2fc83250446 0x94c02380490b92))))))) (q (q (q (q (q (q (w 0x37c075806d015e 0xd1433a8313062a 0xce4339833b0686 0x19fc07d838d0636) (w 0x161432d40af8056 0xe341c5833907ce 0x2be057802b0cfe 0x4bc155802f058d)) (q (w 0x3ec34884590246 0xbe274876d04a6 0xcc017806b0b55 0x13a4129876d008e) (w 0xce41c483130dda 0x118c355402f855e 0x1b742cc86830067 0x1aac341406b8672))) (q (q (w 0x1b9a076c46308fe 0x1aac24e8479009e 0xd0c457410d8fc2 0x21042778673082e) (w 0x14fc29d85dd009e 0x234099842d018e 0x167429680c10a0a 0xe2c07c847f0b3e)) (q (w 0x84410c807d071a 0x19d418d83390626 0x1ac1918669063e 0xac33f80af0c9e) (w 0xd1408680c6809f 0x113c03e80010686 0x2342b6870081f3 0x3b42ce85250182)))) (q (q (q (w 0x1a0c2d580f90ce6 0x1f433a806b009e 0xe24057864f063e 0xac1c6831b0672) (w 0x26c003404f8cfe 0x171c46a807501d6 0x19d40608313062a 0x1ae19c833b012e)) (q (w 0x7c434881b10089 0xb3c3fe81b9049e 0xc4c18a80710592 0x242022c67301f6) (w 0xffc181851d0032 0x12c434385a90cb6 0xbf419e86370ac2 0x114038c6750602))) (q (q (w 0xce405b806b0ce6 0x10641c6838b0636 0x1ff2035c5670802 0x25c33982c90f22) (w 0x1ac327843d011a 0x21d4343406b8672 0x16642ce85ab0a4a 0x1672057c60508c6)) (q (w 0x1bb42448599005e 0x19cc038833911aa 0x1a0c3e7864f015e 0xce41c4856700d6) (w 0xac1c6838b0636 0x206402784010832 0xae000868b016e 0x219a017c52107a9))))) (q (q (q (q (w 0x9bc1c9404f88b2 0x1c6015869e80d7 0x1042057c1d3034d 0xc2407287e70872) (w 0x8f405085db106e 0xe541c9808f0172 0xac15d82b90ca2 0xf52076c2a10ad2)) (q (w 0x1a440a1804f1162 0x165412c852106fa 0x12a2027c6dd08fe 0x23bc05040f98866) (w 0x8f40a8816302ce 0xadc1ca83930546 0x25c01588630e9a 0x2761e8809c8143))) (q (q (w 0x43622b877b07a9 0x43e07782d302b9 0x71a088c1ab0b61 0x223a08bc01b002a) (w 0xbe23f88fd005e 0xe5208bc117018d 0x15a408b41198056 0x1f40ac802b022f)) (q (w 0x1334159843c825f 0x1414097855d0ad2 0x4be4868687111e 0x39a0a4c1590231) (w 0x9741c840e786f6 0x5c60d581a282bb 0x1b820c6c7230cb5 0x193c027802f01d2)))) (q (q (q (w 0x11fc44786dd0a52 0x1a0c0a483890b3e 0x12c334402f80e2 0x19d40a5839304de) (w 0x52407681190c9e 0xbc01586730d12 0x12aa017c0710d06 0x193c0c080e91226)) (q (w 0xee4216808d087a 0xff42b284b10996 0x18cc34385050a52 0x11fc486888f01ce) (w 0x1a7c341404b8b3e 0x13e017802b0096 0x139c28182150139 0xab411882390412))) (q (q (w 0x1a0c33483370062 0x59c12e826f0c9e 0xe541c9814b02b2 0x1ff40a089110082) (w 0x13c34488f50cb6 0xbe015802f055e 0x141420f87d90999 0x13e2cc859708c6)) (q (w 0xbc33f80a10ce5 0x3b6017867e8143 0x111407c84630785 0x4640a580b70e7e) (w 0x526076859f005e 0x146c26681970d7d 0x16fc31b863d0afa 0x159c20080950122)))))) (q (q (q (q (q (w 0x3a448940958962 0x1a442cf863301f2 0x25444c839081d3 0x12407487db0172) (w 0x2dc33a864f01ce 0xbc298802b0002 0x12c4027837306f2 0x2842b3859f0802)) (q (w 0x3b40a4807f00fa 0x14042638668809f 0x15cc0ae865b0a92 0xff43ed808d0172) (w 0x165423e856701ce 0x1a1c35b859f0a4a 0x1004050802b009e 0x13e038868301da))) (q (q (w 0x9bc3fe851f0cd1 0x1a24327839311ea 0x1c4356820880e3 0x46447a81590cb6) (w 0xabc01580b70d12 0xb84050802f009e 0x1672017c0010d16 0x13e1ba831304a6)) (q (w 0x45410488dd07a9 0x472038c0fb0636 0x11a04ac12100b2 0x69410d80eb00ba) (w 0xbc18d8313062a 0x1a2427b889e8143 0x1fec23f88e1121a 0x19a405083770166)))) (q (q (q (w 0xaac1048075016e 0x181433f40a181f6 0xc4a05cc46308fe 0x235404d40e99156) (w 0x26c05740ed8626 0x252057c8fd11c2 0x69c188809b08ae 0x19fc04b82b70372)) (q (w 0x10405980ed015e 0x2dc050800707c6 0x2e402786910056 0x256017831b0ce6) (w 0x4740468445128d 0x25404380ef00e6 0x15a405c804f0d22 0xbc18d802b0ce6))) (q (q (w 0x2d423f80e8812b 0xdcc37685c70e32 0x2dc04a82e70da6 0x24da04ac02f0636) (w 0x26e017831b021e 0xdc0234095812a 0x874075859f07aa 0x235418a80e90b32)) (q (w 0xde02786910626 0x28608f87c51149 0x1c622c845700e1 0x286188821d0141) (w 0xa7421284a300c5 0x10a448684d10052 0xadc04b867f085a 0xc640dc81e30226))))) (q (q (q (q (w 0x2cc03880a1034e 0x19cc0158087000e 0x1b841bb804f0d22 0x2dc1c4831b006e) (w 0x11c43024029805e 0x2e401482ac809f 0xe2405b867305f2 0xa601780950636)) (q (w 0x11fc32d82670089 0xabc1b98027006e 0x41c480b70052 0x254246802f0636) (w 0x8b426140278136 0xac1cc86690452 0x9c017868302ce 0xbc18d87f08053))) (q (q (w 0x8f43e98478806f 0x140c2988279007a 0x1df41f08499086a 0xc4402d8399088a) (w 0x1e2c2fa85cd09ce 0x17e4024828b0dd6 0x82402381670bfe 0xddc3398683064a)) (q (w 0x40f2803706ea 0x3ec017831b0056 0x9fc111802705f6 0x8242d940378052) (w 0x2dc014827f006e 0x3ec017831b0712 0xb9c38c80068053 0xbc18d83730b8e)))) (q (q (q (w 0xdc3258668806f 0xdcc465802b0d06 0x15a013c0270052 0x72a014c02b102e) (w 0x15a415c886b022e 0xfc2f685cb0542 0x12fa01bc5690ca2 0xdc29b819f032e)) (q (w 0xee4344845f078a 0x8f4470842d121a 0x23415c81e50732 0x19fc23f85690576) (w 0x19cc33a82a10e9a 0x10b201bc0270056 0x11fc01b80bd11f6 0x1d3415d867f011a))) (q (q (w 0x19cc15085690056 0x105a01bc0270cea 0x31c0a58003088a 0x2dc014807f0026) (w 0x19d433982a10ad2 0x4e01380370cb6 0x66c072857d061d 0x18942db85db0c2a)) (q (w 0x31c23c807f0c4e 0x1bec33e844d088e 0xac1cc80010ffe 0x1d34080403782ce) (w 0xa8415c823d0ca2 0x15fc187403d8ad2 0x1c03980df08aa 0x21ac0ca819b032e)))))))) (q (q (q (q (q (q (q (w 0x794349803d00ea 0xaec04686830446 0xae411e86510b96 0xf62b486750542) (w 0xf432d83ff0051 0xaec1cc808f006e 0x59c328874d0572 0x15a415080130d06)) (q (w 0xac00086750ce6 0xbc013802d01f6 0xa63ac88d28027 0x274018828b0c7d) (w 0x22cc488804b042e 0x8240e886ad034e 0xb9c0a082ad0d22 0xb407d831b016e))) (q (q (w 0xde01780270026 0xff4001809d0219 0x39c02081810526 0xf1a01ec6891216) (w 0x172c0e08041877a 0xd4c0fa886b0c0e 0x5441398417017e 0x1ccc015883f02c6)) (q (w 0x20fc0a58003088a 0x2dc01b865b007a 0x4c016831b0056 0x244201bc027005e) (w 0x8240e886ad00ba 0x2dc1738141055a 0x644276860a807b 0x4940788613097a)))) (q (q (q (w 0x234c222844d088e 0x111c01d40298052 0x231427e4045889a 0x6ac0b6857d0c5e) (w 0x109c04886370b92 0x31401484010ace 0x9844088077003e 0xe6440b83ff04ba)) (q (w 0x59c01e865b107e 0xe2405b80370d06 0x88c07d831b0056 0xbc00982af005a) (w 0xae2009c0270cea 0x782013c7dd03fa 0x167c36e85970a4a 0x19fa014c3730702))) (q (q (w 0x1a243278097025e 0x19cc327843d0026 0x54013402d8026 0x99404980110b96) (w 0xe6421e80c704ba 0x564015802d08be 0x193c339856900fa 0x1ad434140158026)) (q (w 0x4c327807d002a 0x19fc4478682802b 0x1e6c04b87cf0216 0x2394432843d0aa2) (w 0x5432d883f0d12 0x56401586730ad2 0x56009864f00fa 0x193a013c2e700a1))))) (q (q (q (q (w 0x1a240148683031a 0x54013865b107e 0x56403e83230cd2 0xc6c01580b70c9e) (w 0x193a00ac02f0026 0x4c00a8675063e 0xa843a64013805e 0x4e1708012802b)) (q (w 0x600980010d15 0x240a009c8d70a35 0xb9416340278252 0xae1af88c68053) (w 0xb613a82630d61 0x1e0c39480770089 0x1944479402f91ca 0x94427540378542))) (q (q (w 0x12e2bd84f8807b 0x27a028c27503e9 0x16e15e82b90266 0xd8202ec185076d) (w 0x18e1db83af030a 0x1ae2038c0010039 0x1fe1db83b106ce 0x21e049814d0181)) (q (w 0x1b2048c15711b1 0xd5c096406d81c2 0x26e14d8360812b 0xd8204ec3b1076e) (w 0x2861db83b1051e 0x2be1fa82750a81 0x302008c01103f1 0x2ce16d809302a6)))) (q (q (q (w 0x1a1a05ac4c50781 0x136434340b989a6 0x37e26a86868183 0x1a1a073c4d70d0d) (w 0x14ac34340e983b2 0x3c6293868681db 0x1a1a07cc1d30d0d 0x1c2c343410183be)) (q (w 0x43626d86868217 0x2512087c4c51285 0x1d143434113898a 0x45e2d48686822b) (w 0x130a08cc5730d0d 0x4ec1d641218362 0x3d2092c361008e 0x16002821504fe))) (q (q (w 0x3d60f9822903e9 0x28403181730e95 0x4f402f8046825b 0x1ae202fc3b10496) (w 0x4be17b83a5059a 0xed2099c1b901cd 0xd8418a414186ca 0xcfc0a783948293)) (q (w 0x54607481fa829b 0x16520abc4c901cd 0x5cc1434159844a 0x58e0d887aa82bb) (w 0x225a06ec18501b9 0xccc34d417381f2 0x32c35d41818512 0x4b2065c91903aa)))))) (q (q (q (q (q (w 0x154232412d8656 0x14fa02ac49d0932 0x60c341418d84e6 0x6462d186828307) (w 0x1a0a0cbc5a50d05 0xfe4341417d82fa 0x67623f86828337 0x1a0a0cfc47d0d05)) (q (w 0x120434141a18906 0x71e1fe8682838b 0x1a0a0e5c42f0d05 0x115c34141898312) (w 0x74623d8682839f 0x1a0a0bbc1770d05 0x62c341417582ea 0x61e0c386828317))) (q (q (w 0x1a0a0e9c4af0d05 0x12a434141d7894a 0x76e255868283b3 0x1a0a0eec4a70d05) (w 0x123424441df895a 0x78e246848a83c3 0x116a0fec48d0b55 0x12340c7420f891a)) (q (w 0x84e2468430831f 0x1fa10cc48d0b4d 0x15bc025407f85d6 0x37617b80dc8097) (w 0x53209fc13f10ad 0xbdc065414d863e 0x1ee2b7807a8197 0x4c204ac56f0129)))) (q (q (q (w 0xb5c01b41298252 0x76403081d6806f 0xedc1b3874a80c3 0xb643c041318762) (w 0x86e0c5836483af 0x1bf20cdc19b03a5 0x1b6c37788ad0376 0x87e1ed84fc843b)) (q (w 0x77a0f1c44103c5 0x62c0234221838e 0x4fc3a5422382ee 0xcb417280a1075e) (w 0xbcc09640a186ba 0x1643648232825b 0xa340fd40598472 0x1ae209fc2e701d2))) (q (q (w 0xbc41d783b102ee 0x38407186948453 0x23410082c081c3 0xce41d0839f01b6) (w 0x8060da84c081c7 0x8b616a81b1110d 0x562086c72d0219 0xeec2654159833e)) (q (w 0xe0c0568046846f 0x1a52041c0a30106 0x2043b980ad835a 0x103c20b8403080a) (w 0x112c2298616847b 0x3403c840f0b7a 0x130c445855b096a 0x2b211fc4bd113e))))) (q (q (q (q (w 0x1a52056c4fb09e6 0x14cc0094241880a 0xf1409a82470df2 0xa7c26587310b1e) (w 0xeec25883c30ed6 0x9260cb87be848b 0x92e1b2876f117d 0x6ec3a8885f1101)) (q (w 0x7dc0f9826304ea 0x64028424f86aa 0x1d4443685ca80a3 0x93c0fa81ab04c6) (w 0xb5c02888e506aa 0x126409b8876849f 0x2fc02282bd056e 0xb2022c2d70176))) (q (q (w 0x1143f088390166 0x98c0f687e510e2 0xb62b4824f11ca 0x21cc2a083e90a75) (w 0x6ac36f805110fe 0x15a4472802d03e2 0x30c068402d85ae 0x6ec2d840458102)) (q (w 0x1f7422482b9011e 0x65c0c483b48177 0x7d407a827a817f 0x14e02984968187) (w 0x10740dc83b902ad 0x1bc42ab85050572 0x11a42b486d70b1a 0x26400680ac81a3)))) (q (q (q (w 0x218c35b84c1097a 0x196c3238675014a 0x1b5c2aa857b0af2 0x34416c82db08d2) (w 0x34423483c281a3 0x6bc3cc85b081a3 0x126207ac1ed04f6 0xa0c48c405380a6)) (q (w 0x93e227873282af 0x94632787550c8d 0x3441a3824f0cf6 0x107a068c4690c0a) (w 0x7204cc4090132 0x5d4023424f816e 0x8c0a04175830e 0x50617781f90196))) (q (q (w 0x33c0fcc6b90405 0x33e177871d014e 0x33c1b283a50d31 0x4bc0fd40cf85de) (w 0x1c0c06b412f85de 0x35e48c82ef01ba 0x36c01183650d99 0x75448c82ef019e)) (q (w 0x3240fc40db825e 0x35c17780db014e 0x326067812f03aa 0x11a065c1570195) (w 0x29e05382c30c06 0x50435c839f0599 0x324065807f05de 0x75406480a6819f))))))) (q (q (q (q (q (q (w 0x1a62053c71d019e 0xbbc0538365073e 0x1fe06480cb00fe 0x1fc33b824f0d01) (w 0x8c17781fe814f 0x61a064c0a7121e 0x36404280d50426 0x8c17780070146)) (q (w 0x28e06480a7121e 0x11040f186d301ed 0x20c03988b90286 0xbbc3e081cb0156) (w 0x3340ea80b5000e 0x1b0408c86110ada 0x20e05182ef0156 0x1e22051c6190145))) (q (q (w 0x156418540a7816a 0x1b1c34540ab860a 0x7605b801d05d2 0xed2064c2df11e9) (w 0x722065c1970446 0x33e26584cf048e 0x3560dc878d01d1 0x35e08a8415058d)) (q (w 0xa1a06cc3db0795 0x4f402340db82ee 0x17e02f83ae81bb 0x65c1d880db075d) (w 0x16241ac847481b7 0xa943ca40e98b0e 0x2400681f2822b 0x175c32c840e825f)))) (q (q (q (w 0x43ff87590b76 0x1ec2368138827b 0xd141cc40938126 0x7820a0c2d502aa) (w 0x24a0a2c441028a 0x103a049c15306b2 0x8f20abc4030896 0x17b20bbc4fb09e6)) (q (w 0x33e067891f0b86 0x196c40c80a30ce5 0xb8419c80cf0776 0x6c41cd83970dc6) (w 0x8bc11581ad036a 0x12c42b284bd0982 0x101420186948147 0xf2c24a80cf881e))) (q (q (w 0x59c0b485c10042 0x16c4205887c8043 0x13ec05180210c2a 0x6c40da81ad09e6) (w 0x8625884c1097a 0x28e210813511ed 0x4d60aa81690b95 0x203a0b3c4370935)) (q (w 0x59c24e416988ce 0x13cc27d861482cf 0x75603882448393 0x13ec20380a30835) (w 0x132c25e83c50df2 0x28e1dd84b10aca 0x8405184f70979 0x12c42658247035a))))) (q (q (q (q (w 0x163c14f83bb0aca 0x80425884c10776 0xcac01540a38962 0x78619586688057) (w 0x216a0f1c2910cd1 0x15bc1ac885d1102 0xa841a886f283f3 0x73c03283d483ff)) (q (w 0x1ec094813880cb 0x1ee23683590eb2 0x2012094c365075d 0xfc278413984d6) (w 0x16dc44685ba839f 0x19a2005c00b03ea 0x62417982018492 0x84e0c8867a8407))) (q (q (w 0x67423183c30cfd 0x14142a682130b36 0xb64383833901a6 0x70c36d868b0542) (w 0xfbc0b3421385b2 0x141c02884510d62 0x1a2a028c15b0386 0x59e16c81c30db6)) (q (w 0x121c24d82871109 0x1a242d0859b08c6 0x25c0ad867f00a2 0x34c28281670c8e) (w 0xce40e182bd0da2 0x84c1508707069e 0x153433d856905b2 0x1114001405185b2)))) (q (q (q (w 0x17dc07a8535092e 0xfc2e581f503e6 0xb640a58165017a 0x17ca05ec0d30386) (w 0x1a2207ac0190cfa 0x19ec2d080bd10a6 0xaf4368854d05f6 0x1b7c1508707069e)) (q (w 0x84c16c85690386 0x56c231859c82b7 0x1c1c19c80d30a0a 0xc320adc2d90542) (w 0x1394072801f0186 0x17dc2ed83cd0afa 0x214c01f85cb0026 0x70c1a782a101ea))) (q (q (w 0x56c2cd8463017a 0xbec06985050dbe 0xaf436d86d10a9a 0xb64383834f0672) (w 0x15a40e182130542 0x1b6c345864700a2 0x14a009c1c305b2 0x175c2e7862708f2)) (q (w 0x1f8420886590bb2 0x9a41a640518e7e 0x6bc0d485b70016 0x1eb4028400b869e) (w 0xd3c10980b7089e 0x1b6c15082bd0e0e 0xb642b486d10386 0x16da05ec01305e6)))))) (q (q (q (q (q (w 0x14c005834d0f6a 0x1a242d0859b08c6 0x2f419986690856 0x59c19c80d30a0a) (w 0x113c0288115025e 0xd3c1098013016e 0x1b6c15082bd0e0e 0x15a40e182d90da2)) (q (w 0x2e16c854d0cf6 0x14e16c854d0cf5 0x14c05ec7550c9d 0xbfa005c0130016) (w 0x143406940138aee 0x30e118866880a7 0x19a2072c2110cd1 0x1f439f40f58466))) (q (q (w 0x4be0e581d8822b 0x1d820adc2cb0cd1 0x64434416780ee 0x6be19b86688353) (w 0x19a20e1c28f0cd1 0xd433441f38472 0x8461448668806b 0x19a2109c2150cd1)) (q (w 0xa4c3344215842e 0xc60188668842f 0x19a2115c6790cd1 0x8d433442318f0a) (w 0x8d63a586688467 0x19a211cc6410cd1 0xe04334423d8dd2 0x9262808668848f)))) (q (q (q (w 0x19a2095c12b0cd1 0x151c334402b8056 0x6060c08668849f 0x19a2098c1310cd1) (w 0x14334425384fa 0x16602c8668800b 0x19a209fc13f0cd1 0x4b433440a18142)) (q (w 0x9663f682ac825b 0x96e20280790821 0x97e150875910dd 0x18a131c0010c8d) (w 0x18a132c3b102ba 0x18e19482650136 0x26e1b0818b0139 0x13d441480270d61))) (q (q (w 0x14e413a81eb09de 0xfbc0b481c10a7e 0xb8c2b2850d1152 0x2761a286b0804f) (w 0x18820b4c57d0c71 0x1eb444f403f807e 0x7ae24a83ca8383 0x26e0cb809b01b5)) (q (w 0x193a132c3890d65 0x224406341838306 0x5f432740c782ca 0x5660ac868a82cb) (w 0x8fa0bec5650489 0xa1c05f417782ee 0x19bc2888670848b 0x7760e581dc84d3))))) (q (q (q (q (w 0x2fa032c0fb00c9 0x1f421f40bf84ca 0x12cc27984be84d7 0x9de0c4877884db) (w 0x1c1201ec5230079 0x245a13cc1cb038a 0x2b213dc1750396 0x40406e40ad836a)) (q (w 0x4ba06ec2c70592 0x98c33d410183a2 0x6d6175824a825f 0x193a04dc3290135) (w 0x86c06d406580ca 0x36e17281970072 0x3c6078825501cd 0x193a031c2f300c5))) (q (q (w 0x20cc32741238246 0xa5c0cb827683a3 0x6760ce868a8437 0x1f1c29f84df0a81) (w 0x92e37b813d092a 0xb2212ac33b0571 0xa6172802900be 0xe4202fc19f0d15)) (q (w 0x1e8a0cfc261067a 0x118424942438486 0x1ae16a806a84c3 0x26202cc24d00b1) (w 0xb5447640998aea 0x9561508254849b 0x195a11bc571046d 0x15bc074427786ae)))) (q (q (q (w 0x7562b881d481d3 0x38a03dc56f00f5 0x168434540e3873a 0x9fe1b9868a84fb) (w 0x1a2a112c2250d15 0xda434542818a52 0xa161b1868a8507 0x1a2a144c4850d15)) (q (w 0xdac345428b86f2 0xa3e1b6868a851b 0x1a2a148c3770d15 0x3b4345429386ea) (w 0x6460c8868a81db 0x1a2a0d0c1a10d15 0x165c34542998b36 0xa762cc868a8537))) (q (q (w 0x1a2a14fc5950d15 0x160429742ab8b3a 0xace2c083868563 0x193a10cc5810431) (w 0x3ac32740ef81de 0x3ce079864e81d7 0x193a01ac0350c9d 0x5ec32742b5866a)) (q (w 0x5e60bc864e82f7 0x193a0bfc17f0c9d 0x5bc32740318062 0x6be0d7864e82df) (w 0x193a08ec11d0c9d 0x46c327411f823e 0x3de07d80f68237 0x63a045c0fb0115))))))))) (q (q (q (q (q (q (q (q (w 0xa0435e40fb81f6 0xa7c030829d03b2 0x894258823680c3 0xef42c7418f8a0a) (w 0x39c0ce83be846f 0x1c82073c0ed053e 0xa72076c01f0e2e 0x3cc18c42bf828a)) (q (w 0x162f18213000a 0x15ec187837f0b15 0xb0e0d887288583 0xa72162c2e30cb5) (w 0xad43ef42cb8506 0xa3c1468046859b 0xb3e2a9867a851b 0xb4e0c182b5076d))) (q (q (w 0xb5e32d80d30ce5 0x196a16ec07d113d 0xb7432342e18242 0x19d40eb867285bb) (w 0xb9e0ce829e83af 0x1dca177c7330cfe 0x103c2018405015a 0x80c17bc4450f3a)) (q (w 0x1c077814885f3 0xc40a4c361048e 0x3941894247841a 0xbee0b1865a81cb) (w 0x6441da42fd80fe 0x13433a42ff8506 0xc6c19187de809b 0x1014056889e8603)))) (q (q (q (w 0x5dc22587290826 0x2a2181c7a700ea 0xc52054c1cb0342 0x392182c5e301d6) (w 0xa4418240e58526 0x6f613f81bc8523 0x5e4023828b01b9 0x62e0c588008517)) (q (w 0x5bc0bf82350251 0xa0c01441298262 0x7ee07c81fa8053 0x37a121c2430581) (w 0x5fc1d940df8562 0x3941488235008e 0x68414e4293856a 0x141406982248563))) (q (q (w 0x73e13b81ce81a7 0x9120fac88103ea 0x9de13e82990342 0xec41db828f050d) (w 0x9f417982b502f6 0x176143805c8583 0xc1610882eb0759 0xc261d8828f0469)) (q (w 0x84c003430b876e 0x3cc077820f0466 0x3ce01881230236 0x83e1da82b10d71) (w 0xa0c175876f0445 0xc1445e82228467 0xac6175835d03c2 0x6bc0728291008d))))) (q (q (q (q (w 0x71c10b854a8523 0x6da182c6430522 0x3425a85af0bce 0x227c26184bd1116) (w 0xf940ce81dc801b 0x3040858445077e 0x7c43b981b9081e 0x13d406740c18d7e)) (q (w 0x1114032879d09ba 0x49c453810a836f 0x2c1cc82bb0372 0x13415086d104aa) (w 0x48c01882910cea 0xba43398569036e 0x3040d981ab055a 0x1e9c1398165016e))) (q (q (w 0x14140c6400b835e 0x6740ef82e707ca 0x19ec00586888217 0x49e22282ee8017) (w 0x5640dc80e707a9 0x233415082b9006a 0x49c33a804d0246 0x19cc2b480d3060a)) (q (w 0x190c0b282ad05d2 0x19ec00581af0f4e 0xbec344400b8cb6 0x4341ea40e78016) (w 0x66c0ce805f077e 0x7c202fc64303b2 0x17c0e583bf0266 0x6c42f582f7044a)))) (q (q (q (w 0x594073867b04ce 0x2e097865b0016 0x17e0d787a711c5 0x2e00585fd0cf5) (w 0x39e35b81070e65 0x41433f410d8cfe 0xa6a086c10d096e 0x5d408541338672)) (q (w 0xc7c0e5867501ca 0xa72085c31b0646 0x67406481658672 0xf2a085c10d0216) (w 0xe4413881ed07ee 0x6ac2db861d0266 0x1e404081030076 0x1adc0c7873302ae))) (q (q (w 0x19fc07384010a26 0x89405382d68207 0xb9c0e5819d0a0a 0x2c08586890206) (w 0x43434440a78cf6 0x16dc08387f88207 0x3040d981ab019e 0xc7c33a80e502ea)) (q (w 0x55c3fb82730636 0x30611f84f509de 0x1ac430c83430ce5 0x324058814f0672) (w 0x13bc27a80c1096e 0x40c3448157047e 0x29c321868905f6 0x19ec16f867b0016)))))) (q (q (q (q (q (w 0x196c33d80010c8e 0x1e9c35982ac8017 0x30617a81d0814f 0x75412781590491) (w 0x2741ca40cf831e 0x8fc082815709de 0x245405884010a26 0x1a2204ec0c101ce)) (q (w 0x19fc339809d019e 0x6f433a40cf859e 0x2aa073c31b063e 0x19d419c803b0332) (w 0x1e404080fd0d2a 0x103c27780a5022e 0x8fc0ea86b702ae 0x20c20080a58a26))) (q (q (w 0x5f409f40fd81ce 0x20c06080fd0d12 0x33e0008647019e 0xb3c33f809d0ce5) (w 0x30407380a4813b 0x191c04e80830802 0x406786430d12 0x2960c38220813b)) (q (w 0x9e4003825302b5 0x172a067c31f0cea 0x2c448a8395029e 0x13bc27a8615019e) (w 0x19cc11f815709da 0x3040b284190106 0x39e0ce81cb0ee2 0x89402380b50151)))) (q (q (q (w 0x1a2417380a50502 0x2960e5819d01ce 0x172c0a783450729 0x185406780b1122a) (w 0x55c27684ef09ea 0x10640418673047e 0x29432186890182 0x72c0418771059e)) (q (w 0x19ec04e819d0832 0x19ec00086470016 0x7043068674813b 0x29627b831d047e) (w 0x294344818f0171 0x29633f83bf0146 0x1a8a054c67305ea 0x2a4051c3bf0146))) (q (q (w 0x2a633d800b0cfe 0x1ac11f834504c1 0x427b826f108e 0xa04093806080d7) (w 0x8ec03586890c86 0xbd4181830104f6 0x19cc16781cb033a 0x2c05484190106)) (q (w 0x4323809d0cf6 0xa14149400b8cf6 0xa63f6802880c3 0x6440c482f30615) (w 0x2c323806b8fda 0x34c1798276813b 0x2c617d809c8153 0x71c2a484ed0241))))) (q (q (q (q (w 0x2c434480d3050e 0x2c0c8828f051a 0x1a2204ec65b013a 0x191c04e80b10152) (w 0x2a04ec00b0cb6 0x8341d9406b80d6 0xa432240a98306 0x274005819100d6)) (q (w 0x2c615a83b080d7 0x9dc0d0854503b5 0xbf434482f7048a 0x62414182ed076a) (w 0x27403586470ce6 0xeca035c00b0322 0x784072409d8fda 0x2d60c8809d0446))) (q (q (w 0x52c33a87ef006d 0x2a404e80b50122 0x25c34680990672 0x6840ce82350cfe) (w 0x196c171819108c6 0x15a048c6730ad2 0x19d402482a111ca 0x15a419c8285051a)) (q (w 0x19cc048829d00af 0x1ac32d800b0322 0x24600581910052 0x6c404b8773083d) (w 0x23437a40998ace 0x19cc14182e50592 0x67433f85670132 0x1ac32d800b08c6)))) (q (q (q (w 0x203434440998122 0x19cc02b829901a6 0x264165865b0322 0x2c0c8806b0122) (w 0x1ae0c8818080af 0x64414786b905a5 0x2c17880568123 0x6440c180b08133)) (q (w 0x1d3434c8646813b 0x19d415083390cfe 0xa3c35c8673050a 0x72c07140b1851a) (w 0x8e33985690046 0x1f416e80ad0e51 0x23c13580b58c8e 0x8c32382db0576))) (q (q (w 0xa8404887ed0162 0xa1414686750316 0x19cc2b481910672 0x8e04c800b00ae) (w 0x8c005806b00ad 0x6440c4820e80d7 0x2c623186f48123 0xf940ed84450229)) (q (w 0xa5c34484f70a7a 0xa6428283b504ba 0x6442b480970162 0x95c00880c48173) (w 0x2e40a58223074e 0x15a404b80b10532 0x460c8822905b6 0x4433f819d0539))))))) (q (q (q (q (q (q (w 0x1ac04e80910c8e 0x64433980990046 0xb2a008c00b00ae 0x8cc17f86b90342) (w 0x64402b801105d6 0x3bc003400b8016 0xa4400280310236 0xaea008c12f0f4e)) (q (w 0x19d415086d10496 0x20fc18d81610022 0x8e2b482730192 0x193400880330539) (w 0x19cc0118339009a 0x64c3a0803e8023 0x5ac0d8822d04da 0x19cc0a0801109ee))) (q (q (w 0x2c32d867b04e6 0x8e10480f28023 0x6bc1488005042e 0x92401e83d4807f) (w 0x50c0a2828906fa 0x48c01a829b053e 0xaec09e8445023a 0x1e9c33a82a10da2)) (q (w 0x15a409781af007e 0xa7a01ac67301a6 0x34c01a86ab08c6 0x19cc06981330ce6) (w 0x15e3e38782806b 0xa6c19c83990dee 0x6c43ae81f1037e 0x19cc069803504ce)))) (q (q (q (w 0x19ec008865b0d12 0x4633d84e30016 0xe643c181e70e6d 0xaaa01ac44f02c2) (w 0x1aac23180350672 0x19cc0698569007e 0x19c394403f8016 0x7ac1cc406b8076)) (q (w 0xf2a048c1e703d2 0x1ac2598017079e 0x111c04884c30982 0x1b4415d813d089a) (w 0x13433a82a104aa 0x15a4298803f002f 0x14201fc00b0ce6 0x22043e3844900ce))) (q (q (w 0xe640aa86f7026a 0x6fc1338569126a 0x1b642df805680a3 0xce41a282ab08c6) (w 0x7c40df893f00a2 0x99c0d8875d03ee 0x2c33980d3007e 0x19ec00581fd0cb6)) (q (w 0x4633d84e30022 0x9fc30c82bf0479 0x19d442781d0807f 0x1a240fe8273007e) (w 0x7ba01fc12f05d2 0x138402a405184fe 0x5b415381a3118a 0x16c433f81b90356))))) (q (q (q (q (w 0x11ac2e58619058e 0x5340cf83390736 0x14433a8851063e 0x113c0b0804504b6) (w 0xe4a02ac2e903a2 0xb1c19c827f0dca 0x99c0d881f10372 0x2c09782e900aa)) (q (w 0x4632d80110cf6 0x141411281390d11 0x19ec2fe801080ab 0xa4409d80fa8023) (w 0xcc0bc40578c9a 0xce40268057053a 0x52c34481fd107e 0x5c42d84033825e))) (q (q (w 0x172c44082050fba 0xce409b83430626 0x96c3558045006a 0x15c0248179089e) (w 0x14c400b85690c9a 0x19cc2b4812f0066 0x118c36c8108802f 0xce41a183450556)) (q (w 0x8b43ae80550732 0x19cc00b82670362 0x440a5800b0cf6 0x82c10f40178cda) (w 0x6ac0b682a70346 0xb1c2db85fb0372 0x207419c889b0b96 0x2240a6849d0e86)))) (q (q (q (w 0xc7c428825b008a 0x14433a805f089e 0xba40a5803f0a62 0xce40894033825e) (w 0xe6418d86e50516 0xcc13389250e72 0x2c09782e9003a 0x5c33d80110296)) (q (w 0x4632d867b0bfa 0x4600880010cf5 0xfac041824d0ce5 0x1ad403a82ad0e66) (w 0x2c17a81d1089e 0x400886470cf6 0x6c35840018cf6 0x21fc3a784ef09ea))) (q (q (w 0x113400640178e62 0x1242006c87f0f3a 0x1e74445844d0602 0x247a00dc2d510fe) (w 0xef439483c70012 0x124430385c1045e 0x6c27d84f30392 0x84052887f0832)) (q (w 0xb5417a80b703ca 0x20c20c80a28013 0x433d80090ce6 0x19ec13180110016) (w 0xa3c02e828c8003 0x4622781768013 0x241d7815d0761 0x2c00882c08013)))))) (q (q (q (q (q (w 0xad4053401b8002 0x5fc146401d8712 0xad4010c3af076e 0xa340b783b08067) (w 0xbc401982950d72 0xbc40e04033856a 0x9f434484f7056a 0x2a01ac0010066)) (q (w 0xd632d80350022 0x191c0d8802f0015 0x6e34480350036 0x2c00d87c90069) (w 0x1d435a80c08037 0x6c00080358256 0x143c00b403f8016 0x8440fd80b30962))) (q (q (w 0x196c178812b00ea 0x1361418718802f 0x1a2402680170ce5 0x2c019820904fa) (w 0x6c000812b05e2 0x22ec32d803f0c8e 0x2c32d803f0c8e 0x840bd83088067)) (q (w 0x201c2bf84548043 0x16ec2e585b70356 0x11412d815f04be 0xb643688021089e) (w 0x19cc33a86890ad2 0x1fb4014812d0012 0x742004c64705e6 0x8fa010c64705e6)))) (q (q (q (w 0x16dc03a87e10fee 0x96c179819504b2 0x1fb43548647089e 0x11413e868905e6) (w 0x840048647089e 0x2c000801b0066 0x22d43a880368013 0xbc00f81ab02ce)) (q (w 0xb8c010c8e50da2 0x18433a80298ad2 0x21e43f240378ce6 0x20e43f086b10ea2) (w 0x8c148403f8f76 0xeac0148675000a 0x19cc3f680370752 0x3ca011c20705ca))) (q (q (w 0x8240e1803782fe 0xa433a80050522 0x1c32002c2070fda 0x2343f682ad00ea) (w 0x19cc14180230592 0x2c0198009000a 0x196a000c01b0002 0x1c433d400585e2)) (q (w 0x24e42e840098002 0x2f4004400b811a 0x1014056401b8c8e 0x1f8435f87310826) (w 0x14156402380ea 0x1afc014c1b1000b 0x8e00482b50046 0x8240b982c30cb5))))) (q (q (q (q (w 0x8e004802300ea 0x6c01782b50009 0x8c01480230012 0x1a240088009056a) (w 0x1cc4276803c800b 0x71c1ea81c5008e 0x4040e9819b03b2 0xa5c05f81890396)) (q (w 0x4617c819703ca 0x12c400887670cfd 0x19d403f86730542 0x1d1a008c19700c6) (w 0x71400380f7010a 0x8e0e5810103b2 0x50c0668073000d 0xefc07882b3028e))) (q (q (w 0x2fc00881730046 0xbe414b807f056a 0x6242b181e50436 0x65c03186750af6) (w 0x112c01d40078002 0x5dc27d808100f2 0x196c0d882e10e52 0x191c1798007059a)) (q (w 0x400280710cf6 0x158420180b4800f 0x2dc2b182a100da 0x4625880010af6) (w 0x6b411380e10155 0x12f435f84fb09e6 0x10c06583390962 0x8c0da87fa8047)))) (q (q (q (w 0xc840088673001e 0x1c03e809b0cea 0xbc40cb829705a6 0x1400080710cf6) (w 0xb7411381fe801f 0x1f405b80010e52 0x440a886728023 0xc8433a8007001e)) (q (w 0x26c0cb829705a6 0x4038867b05e2 0x1a430d400f800a 0x1dcc27d83f7096a) (w 0x7c26183cb0982 0x6c400382c50352 0x1a24002800f0cb6 0xbc414b82d2800b))) (q (q (w 0x21ac0764007832e 0x3e1de85d30c0e 0x4601f81530f6d 0x70200ec23f0039) (w 0x196c178823f056a 0x58c00284f70012 0x360068005800a 0x8e00280350cf5)) (q (w 0x69401880250455 0x13b410481f301ea 0x3445d87ed0256 0x1984011867b0c8e) (w 0x4038865b000a 0xadc15281f8801b 0x23c0fa4023857a 0x73c40f801f0e1a)))))))) (q (q (q (q (q (q (w 0x960008563000a 0x37a014c0810b59 0x19d40d282150f96 0x74276815b01ea) (w 0x84400082030d12 0x4ac06688a10672 0x196c3f681890472 0x90200ec009000a)) (q (w 0x1eb439484130356 0x13bc247844b08a6 0xbcc3f681c10052 0x2400282030d12) (w 0x143411b401d803a 0x189404380e90be2 0x143406a40318c2a 0xc433987350232))) (q (q (w 0x4ac178808b00de 0x155c304865b0cfe 0x1adc20984ef0fee 0x140008563047e) (w 0x74323807d0012 0x802018c4530896 0x60417884ed00b2 0x1a240cb865b05ba)) (q (w 0x2400287ed0062 0x1641db4031803a 0x84417887ed0302 0x1f401884168067) (w 0xc1a018c01d0c8e 0xce42af830f01fe 0x3d406b8413040a 0x19d42bd823f09da)))) (q (q (q (w 0x84406d82b10d12 0x1fb4000865b0ce6 0xb4403e8009000a 0x74323803105b6) (w 0x74323807d082e 0x8fc0d588728063 0xc4472844b0e52 0xd600e864700fa)) (q (w 0x6ac01a84050c3d 0x227c20983cb01b2 0x239400f8729082e 0x1f401882e310ca) (w 0x7ea00ec01d0c8e 0x82419c88370f86 0x4ac17883ad00ea 0x140d7865b0422))) (q (q (w 0x1a24000801d0306 0x1e00e865b000e 0x40dc88a901f1 0x1c4003867a8063) (w 0x6ec12140078002 0xd4415086510096 0x19cc33a86ef0db6 0x1400184450f66)) (q (w 0x191c472801d0ac6 0x13a01ac001000e 0xfcc1a9800f0b6e 0xf1c0b383cb0a6e) (w 0x239427784f5003e 0x4003809500a6 0x48c03a889e801f 0x741238183041a))))) (q (q (q (q (w 0x3c0b681b7000a 0x19cc00388e5003a 0x191c00e8183006a 0x158c40381b6801f) (w 0x15ec00e800711ca 0x60c00186750002 0xe0038647003a 0x91c11a80eb023d)) (q (w 0x8c403282e5075a 0xc0c1820d06ba 0xe00e8005001e 0xe001801d0179) (w 0x5430380190081 0x19cc0eb80bb0f3e 0x65c05480390672 0x83433a868903c6))) (q (q (w 0xc00e8183000a 0x191c000856311ca 0x82408d400f800e 0x2a406182130622) (w 0x3c0f18197048e 0x60c002820d0d12 0x1a22007c003003a 0x3c00180050406)) (q (w 0xb8c0e886468007 0xc002801d05a2 0x522001c009000e 0xa8c02d4007841a) (w 0x1752004c2d90376 0x2600481ab08aa 0xb6433a807b0439 0x1410c8673025a)))) (q (q (q (w 0xa4227825b0a62 0x3e00080030036 0x2403d80950d2d 0x9a4336887f01a2) (w 0x113c0af825b0a62 0x158c001801b0052 0x3c32340098002 0xc40d340098012)) (q (w 0xedc06681850d92 0x8443f6812b0302 0x400282190cb6 0x2413285310006) (w 0x191c00080710cf6 0x4c40c2875a8013 0x1410c800b0fda 0xbb400080030a62))) (q (q (w 0x44422a40098012 0x1c4004867a801f 0x2ba004c6470002 0xc44085b70fee) (w 0xa9400840158376 0xb40dd801500ee 0x19cc43f8093012a 0xc00488e505c6)) (q (w 0x52008c0010ac6 0xb8c36d86ef011e 0x202443f800911ca 0x5600085630006) (w 0x172c00c82750399 0x20e435840198bd2 0x1dc15480af02d2 0x3c0d58873080a)))))) (q (q (q (q (w 0x202400a801908aa 0x21fc47282e31006 0x158c0018009004e 0x28433a400f8002) (w 0xc00280010432 0x19ec0088531001e 0x17c2007c00100e2 0x4c41c844f0ea6)) (q (w 0xce403a8209018e 0x604095801709da 0x196c16d80930066 0x14c400282190ce6) (w 0x21fc00780090ac6 0x1c433d80030002 0xbac09440118002 0xc00082190cb6))) (q (q (w 0x834008800f0a62 0x2400188bb000a 0x2600080710cf6 0x83403a8037000d) (w 0x24002868903c6 0x1eec01240078006 0x3416c8093000e 0x403880030012)) (q (w 0x1c0108674800f 0x19cc16c856304a2 0xc004800d0002 0xae43ee85d4800f) (w 0x22040118339013e 0x49448c8049075a 0x87417986750056 0x78c014825b0c8e)))) (q (q (q (w 0x113c03d80d10d12 0x1fb4000856305b2 0x140018009001a 0x340038673040e) (w 0x30a003c0090006 0xeb40bf80dd021e 0x7941ae82471182 0x78c1068003001a)) (q (w 0x3e00280090d12 0xc49c873b0f99 0xb943d640118002 0x6ac3614013800e) (w 0x4c017870d0826 0x2394002820d055e 0xb9400786751012 0x3400380bd0c8e))) (w 0x42b180030012 0x1f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,126),(1,96),(2,45),(3,1581238),(4,113),(5,824241753460318232),(6,7516987432),(7,1581084),(8,101167351390267),(56,1040449),(259,53329065648153),(287,884765),(645,4132570631999001862188),(871,869297544769233046),(955,572010485097390109)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2272157 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (w 0xee411f850b0789 0x162c33f8463085a 0x15ec3bb80110b12 0x1b3c16486750672) (w 0x42b180050016 0xc004800f05ca 0x340078207000e 0x1c433d80030012)) (w 0x2 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h62 h64 h66 h82 h90 h100 h113 h116 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3935 u62 62) u126 126)
  have u67 := (R (R Z3936 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u36 := (R (R (R Z4112 u62 62) u100 100) u126 126)
  have u39 := (R (R Z4128 u62 62) u126 126)
  have u103 := (R (R Z4129 u62 62) u126 126)
  have u42 := (R (R (R Z4138 u62 62) u106 106) u126 126)
  have u50 := (R (R (R Z4156 u62 62) u114 114) u126 126)
  have u60 := (R (R (R Z4165 u62 62) u124 124) u126 126)
  have u34 := (R u50 (R u42 (R u36 Z1726 36) 42) 50)
  have u52 := (R u60 (R u50 (R u36 Z2661 36) 50) 60)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2272157 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1021 u116 116),(R u57 (R u42 Z2067 42) 57),Z3604⟩,⟨(R u42 Z458 42),Z1212,Z2415,Z4146⟩,⟨Z664,Z1451,Z2795,Z664⟩,⟨Z799,Z1602,Z3211,Z799⟩⟩,⟨⟨(R Z162 u3 3),(R Z1075 u69 69),(R (R Z2194 u44 44) u171 171),Z3746⟩,⟨(R Z519 u3 3),(R u57 Z1248 57),Z2477,(R Z519 u3 3)⟩,⟨Z703,Z1508,Z2834,Z703⟩,⟨(R u1 Z830 1),Z1635,Z3299,(R u1 Z830 1)⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1139 7),(R u101 Z2317 101),Z3866⟩,⟨(R (R Z569 u44 44) u140 140),(R Z1367 u155 155),(R (R (R (R u50 (R Z2565 u34 34) 50) u52 52) u58 58) u178 178),(R (R Z569 u44 44) u140 140)⟩,⟨(R u71 Z742 71),Z1557,(R (R (R Z2885 u52 52) u64 64) u184 184),(R u71 Z742 71)⟩,⟨Z924,(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3352,Z924⟩⟩,⟨⟨(R u71 Z369 71),Z1187,(R (R Z2381 u106 106) u126 126),Z4002⟩,⟨Z605,(R u60 Z1413 60),(R u37 Z2710 37),Z605⟩,⟨Z774,Z1582,(R (R (R u57 Z2929 57) u58 58) u185 185),Z774⟩,⟨(R Z966 u67 67),(R u101 Z1939 101),Z3449,(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1028,(R u57 Z2080 57),Z3645⟩,⟨(R u90 Z478 90),Z1219,(R Z2430 u103 103),(R (R Z4163 u62 62) u126 126)⟩,⟨(R Z673 u142 142),(R Z1470 u157 157),Z2808,(R Z673 u142 142)⟩,⟨Z803,Z1606,(R (R Z3233 u64 64) u191 191),Z803⟩⟩,⟨⟨(R (R (R Z191 u66 66) u67 67) u100 100),Z1087,(R (R Z2219 u105 105) u123 123),Z3754⟩,⟨Z526,(R u57 Z1254 57),Z2484,Z526⟩,⟨(R u7 Z713 7),(R u90 Z1527 90),Z2841,(R u7 Z713 7)⟩,⟨Z865,Z1650,(R (R Z3312 u124 124) u126 126),Z865⟩⟩,⟨⟨Z334,(R u7 Z1149 7),Z2333,Z3961⟩,⟨Z574,(R (R Z1390 u89 89) u123 123),Z2613,Z574⟩,⟨(R u71 Z751 71),Z1562,Z2909,(R u71 Z751 71)⟩,⟨(R Z938 u3 3),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z3382,(R Z938 u3 3)⟩⟩,⟨⟨(R u1 Z398 1),Z1194,Z2388,(R (R Z4015 u62 62) u126 126)⟩,⟨Z626,(R u90 Z1423 90),(R u101 Z2742 101),Z626⟩,⟨Z778,Z1586,(R u60 (R u57 Z3003 57) 60),Z778⟩,⟨Z973,Z2025,Z3500,Z973⟩⟩⟩,⟨⟨⟨Z141,Z1051,(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),Z3665⟩,⟨Z497,Z1223,Z2439,Z497⟩,⟨Z680,Z1487,Z2815,Z680⟩,⟨Z809,(R Z1627 u160 160),Z3246,Z809⟩⟩,⟨⟨Z287,(R Z1123 u82 82),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3811⟩,⟨Z538,Z1353,(R u57 (R u50 Z2490 50) 57),Z538⟩,⟨(R u7 Z720 7),Z1534,Z2859,(R u7 Z720 7)⟩,⟨(R u50 Z877 50),Z1655,Z3319,(R u50 Z877 50)⟩⟩,⟨⟨(R u7 Z342 7),(R u71 Z1169 71),Z2344,Z3979⟩,⟨Z582,Z1394,Z2639,Z582⟩,⟨Z764,Z1566,(R u57 Z2921 57),Z764⟩,⟨Z945,(R u101 Z1891 101),Z3388,Z945⟩⟩,⟨⟨(R u65 Z424 65),Z1199,Z2395,Z4046⟩,⟨Z632,(R u90 Z1431 90),Z2757,Z632⟩,⟨Z788,Z1591,(R u57 Z3013 57),Z788⟩,⟨(R (R Z992 u52 52) u148 148),(R u36 Z2029 36),Z3524,(R (R Z992 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨Z158,Z1058,Z2170,Z3689⟩,⟨Z509,Z1227,(R (R (R Z2458 u44 44) u64 64) u176 176),Z509⟩,⟨Z696,(R (R Z1498 u89 89) u125 125),(R Z2829 u39 39),Z696⟩,⟨(R u1 Z817 1),(R (R Z1631 u64 64) u160 160),(R (R Z3260 u123 123) u125 125),(R u1 Z817 1)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1128 u82 82),(R u37 Z2285 37),Z3823⟩,⟨Z547,(R Z1363 u155 155),(R u57 Z2503 57),Z547⟩,⟨(R Z728 u143 143),Z1553,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z728 u143 143)⟩,⟨Z917,Z1765,Z3324,Z917⟩⟩,⟨⟨(R u71 Z362 71),(R u71 Z1175 71),Z2370,Z3994⟩,⟨Z596,(R u60 Z1403 60),(R (R (R Z2644 u113 113) u116 116) u123 123),Z596⟩,⟨Z770,Z1572,(R u57 Z2925 57),Z770⟩,⟨Z952,(R u37 Z1907 37),Z3427,Z952⟩⟩,⟨⟨(R u42 Z447 42),Z1205,(R Z2408 u39 39),Z4075⟩,⟨(R Z651 u69 69),(R Z1445 u124 124),Z2769,(R Z651 u69 69)⟩,⟨Z795,Z1597,(R u57 Z3117 57),Z795⟩,⟨(R Z1017 u82 82),Z2051,Z3598,(R Z1017 u82 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z1022 u82 82) u116 116),(R u57 (R u42 Z2070 42) 57),Z3610⟩,⟨Z467,Z1213,Z2418,(R (R Z4151 u62 62) u126 126)⟩,⟨Z665,Z1456,(R (R Z2800 u114 114) u126 126),Z665⟩,⟨Z800,Z1603,Z3225,Z800⟩⟩,⟨⟨Z184,Z1076,(R (R Z2195 u44 44) u171 171),Z3750⟩,⟨Z522,(R u57 Z1250 57),Z2478,Z522⟩,⟨Z704,Z1514,Z2836,Z704⟩,⟨(R Z833 u145 145),Z1639,Z3300,(R Z833 u145 145)⟩⟩,⟨⟨(R u71 Z321 71),(R u7 Z1145 7),(R (R Z2325 u105 105) u125 125),Z3868⟩,⟨(R (R Z570 u44 44) u140 140),Z1384,(R (R (R (R u50 (R Z2567 u34 34) 50) u52 52) u58 58) u178 178),(R (R Z570 u44 44) u140 140)⟩,⟨(R u71 Z745 71),Z1558,Z2887,(R u71 Z745 71)⟩,⟨Z926,(R u36 Z1825 36),Z3357,Z926⟩⟩,⟨⟨Z386,Z1189,Z2382,Z4009⟩,⟨Z609,(R u60 Z1414 60),(R u37 Z2712 37),Z609⟩,⟨Z775,Z1583,(R u60 (R u57 Z3000 57) 60),Z775⟩,⟨(R Z968 u67 67),(R u101 Z1940 101),Z3469,(R Z968 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1041,(R u57 Z2083 57),Z3651⟩,⟨(R (R Z488 u66 66) u106 106),Z1220,(R Z2432 u103 103),(R (R Z4167 u62 62) u126 126)⟩,⟨(R Z675 u142 142),(R Z1471 u157 157),Z2810,(R Z675 u142 142)⟩,⟨Z804,Z1608,(R (R Z3234 u64 64) u191 191),Z804⟩⟩,⟨⟨Z247,Z1089,(R (R Z2220 u105 105) u123 123),Z3756⟩,⟨Z529,(R u122 (R u90 Z1330 90) 122),Z2485,Z529⟩,⟨(R u7 Z714 7),Z1528,Z2843,(R u7 Z714 7)⟩,⟨(R u50 Z868 50),Z1651,(R (R Z3316 u124 124) u126 126),(R u50 Z868 50)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1161 71),(R u42 Z2336 42),Z3965⟩,⟨Z577,(R (R Z1391 u89 89) u123 123),(R (R Z2615 u52 52) u179 179),Z577⟩,⟨Z758,Z1563,(R Z2910 u116 116),Z758⟩,⟨(R Z940 u3 3),(R (R (R (R u36 (R Z1844 u34 34) 36) u44 44) u52 52) u164 164),Z3384,(R Z940 u3 3)⟩⟩,⟨⟨(R u1 Z401 1),Z1195,Z2389,Z4016⟩,⟨Z628,Z1425,(R (R Z2748 u113 113) u125 125),Z628⟩,⟨Z780,Z1588,(R u57 Z3010 57),Z780⟩,⟨Z976,Z2026,Z3501,Z976⟩⟩⟩,⟨⟨⟨Z155,Z1053,(R (R (R (R u42 (R Z2141 u34 34) 42) u44 44) u58 58) u170 170),Z3666⟩,⟨Z499,Z1224,Z2444,Z499⟩,⟨Z683,(R (R Z1495 u89 89) u125 125),Z2817,Z683⟩,⟨Z810,(R (R Z1628 u64 64) u160 160),Z3247,Z810⟩⟩,⟨⟨Z288,(R Z1124 u82 82),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3816⟩,⟨(R Z540 u67 67),Z1355,(R u57 (R u50 Z2493 50) 57),(R Z540 u67 67)⟩,⟨(R u7 Z722 7),(R u90 Z1537 90),Z2862,(R u7 Z722 7)⟩,⟨(R u50 Z880 50),Z1656,Z3320,(R u50 Z880 50)⟩⟩,⟨⟨(R u7 Z343 7),(R u71 Z1171 71),(R u42 Z2347 42),Z3982⟩,⟨Z588,Z1399,(R (R (R Z2641 u113 113) u116 116) u123 123),Z588⟩,⟨Z765,Z1568,(R u57 Z2922 57),Z765⟩,⟨Z947,(R u101 Z1892 101),Z3390,Z947⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z1200,Z2401,(R (R Z4048 u62 62) u126 126)⟩,⟨Z635,(R u90 Z1432 90),(R u50 Z2760 50),Z635⟩,⟨Z790,Z1592,(R u57 Z3014 57),Z790⟩,⟨(R (R Z994 u52 52) u148 148),(R u36 Z2030 36),Z3545,(R (R Z994 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z1060,Z2188,Z3690⟩,⟨Z512,Z1228,(R (R (R Z2460 u44 44) u64 64) u176 176),Z512⟩,⟨Z699,Z1500,(R Z2830 u39 39),Z699⟩,⟨(R u1 Z823 1),(R (R Z1632 u64 64) u160 160),(R Z3262 u123 123),(R u1 Z823 1)⟩⟩,⟨⟨(R u7 Z305 7),Z1129,(R u37 Z2291 37),Z3824⟩,⟨Z548,(R Z1364 u155 155),(R u57 Z2506 57),Z548⟩,⟨(R u71 Z733 71),Z1554,(R (R (R Z2881 u52 52) u64 64) u184 184),(R u71 Z733 71)⟩,⟨Z919,(R u36 Z1773 36),Z3325,Z919⟩⟩,⟨⟨(R u71 Z365 71),Z1177,(R (R Z2376 u106 106) u126 126),(R (R Z3997 u62 62) u126 126)⟩,⟨Z597,(R u60 Z1404 60),(R (R Z2646 u113 113) u123 123),Z597⟩,⟨Z771,Z1579,(R u57 Z2926 57),Z771⟩,⟨Z954,(R u37 Z1908 37),Z3443,Z954⟩⟩,⟨⟨Z451,Z1206,Z2409,(R (R Z4077 u62 62) u126 126)⟩,⟨Z652,Z1447,(R u50 Z2772 50),Z652⟩,⟨Z796,Z1598,(R u57 Z3118 57),Z796⟩,⟨(R (R Z1018 u82 82) u116 116),Z2052,Z3599,(R (R Z1018 u82 82) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1023,(R u57 (R u42 Z2074 42) 57),Z3613⟩,⟨(R u90 Z469 90),Z1215,Z2420,Z4152⟩,⟨Z668,(R Z1468 u157 157),Z2806,Z668⟩,⟨Z801,Z1604,Z3231,Z801⟩⟩,⟨⟨(R (R (R Z189 u66 66) u67 67) u100 100),Z1078,Z2201,Z3752⟩,⟨Z523,(R u57 Z1251 57),Z2482,Z523⟩,⟨Z705,(R (R Z1525 u26 26) u62 62),Z2837,Z705⟩,⟨(R u65 Z849 65),Z1641,Z3310,(R u65 Z849 65)⟩⟩,⟨⟨(R u71 Z330 71),(R u7 Z1146 7),Z2329,Z3943⟩,⟨(R (R Z571 u44 44) u140 140),(R Z1388 u89 89),Z2594,(R (R Z571 u44 44) u140 140)⟩,⟨(R u71 Z746 71),Z1559,Z2895,(R u71 Z746 71)⟩,⟨Z932,(R (R (R (R u36 (R Z1839 u34 34) 36) u44 44) u52 52) u164 164),Z3372,Z932⟩⟩,⟨⟨Z387,Z1191,Z2383,Z4010⟩,⟨(R Z621 u5 5),(R u90 Z1421 90),(R u37 Z2716 37),(R Z621 u5 5)⟩,⟨Z776,Z1584,(R u60 (R u57 Z3001 57) 60),Z776⟩,⟨Z970,Z2011,Z3472,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1046 u5 5),(R u42 Z2124 42),Z3661⟩,⟨Z493,Z1221,Z2435,Z493⟩,⟨(R Z678 u142 142),(R Z1472 u157 157),Z2811,(R Z678 u142 142)⟩,⟨Z807,Z1609,(R (R Z3235 u64 64) u191 191),Z807⟩⟩,⟨⟨Z264,Z1091,(R (R Z2222 u105 105) u123 123),Z3757⟩,⟨Z531,(R u90 (R (R Z1335 u82 82) u89 89) 90),Z2486,Z531⟩,⟨(R u7 Z716 7),(R u90 Z1531 90),(R Z2855 u103 103),(R u7 Z716 7)⟩,⟨(R u50 Z871 50),Z1653,Z3317,(R u50 Z871 50)⟩⟩,⟨⟨(R u7 Z340 7),(R u71 Z1163 71),(R u42 Z2340 42),Z3972⟩,⟨Z579,(R Z1392 u123 123),(R (R Z2616 u52 52) u179 179),Z579⟩,⟨Z759,Z1564,(R u57 Z2919 57),Z759⟩,⟨(R Z943 u3 3),(R u37 Z1885 37),Z3385,(R Z943 u3 3)⟩⟩,⟨⟨(R Z410 u137 137),Z1196,Z2392,Z4034⟩,⟨Z629,Z1426,Z2753,Z629⟩,⟨Z782,Z1589,(R u57 Z3011 57),Z782⟩,⟨Z982,Z2027,Z3505,Z982⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z1054,(R (R (R u42 (R Z2142 u34 34) 42) u58 58) u170 170),Z3668⟩,⟨Z500,Z1225,Z2450,Z500⟩,⟨Z685,(R (R Z1496 u89 89) u125 125),Z2821,Z685⟩,⟨Z811,(R (R Z1629 u64 64) u160 160),(R (R Z3258 u123 123) u125 125),Z811⟩⟩,⟨⟨Z293,Z1126,Z2276,Z3820⟩,⟨(R Z541 u67 67),Z1358,(R u57 (R u50 Z2497 50) 57),(R Z541 u67 67)⟩,⟨(R u7 Z723 7),(R u90 Z1538 90),Z2869,(R u7 Z723 7)⟩,⟨(R u50 Z883 50),Z1657,Z3321,(R u50 Z883 50)⟩⟩,⟨⟨(R u7 Z344 7),(R u71 Z1172 71),(R Z2353 u62 62),Z3984⟩,⟨Z593,(R u60 Z1401 60),(R (R (R Z2642 u113 113) u116 116) u123 123),Z593⟩,⟨Z768,Z1569,(R u57 Z2923 57),Z768⟩,⟨Z948,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3424,Z948⟩⟩,⟨⟨Z440,Z1201,(R Z2404 u39 39),(R (R Z4063 u62 62) u126 126)⟩,⟨(R Z647 u69 69),(R u90 Z1434 90),(R u50 Z2765 50),(R Z647 u69 69)⟩,⟨Z791,Z1594,(R u57 Z3015 57),Z791⟩,⟨(R (R Z995 u52 52) u148 148),Z2031,Z3548,(R (R Z995 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z1067,(R (R Z2191 u44 44) u171 171),Z3691⟩,⟨(R Z514 u3 3),Z1230,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z514 u3 3)⟩,⟨Z701,Z1502,(R Z2832 u39 39),Z701⟩,⟨(R u1 Z825 1),Z1633,(R (R Z3263 u123 123) u125 125),(R u1 Z825 1)⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1135 7),(R u37 Z2294 37),Z3825⟩,⟨Z551,(R Z1365 u155 155),(R (R (R (R u50 (R Z2562 u34 34) 50) u52 52) u58 58) u178 178),Z551⟩,⟨(R u71 Z736 71),Z1555,(R (R Z2882 u52 52) u184 184),(R u71 Z736 71)⟩,⟨Z921,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3327,Z921⟩⟩,⟨⟨(R u71 Z366 71),Z1182,(R (R Z2378 u106 106) u126 126),Z3998⟩,⟨Z598,Z1411,Z2700,Z598⟩,⟨Z772,Z1580,(R u57 Z2927 57),Z772⟩,⟨Z958,(R u37 Z1913 37),Z3445,Z958⟩⟩,⟨⟨(R u42 Z453 42),Z1209,Z2411,Z4078⟩,⟨Z659,Z1448,(R Z2777 u62 62),Z659⟩,⟨Z797,Z1600,(R u57 Z3123 57),Z797⟩,⟨(R (R Z1019 u82 82) u116 116),Z2057,Z3601,(R (R Z1019 u82 82) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z1025,(R u57 Z2076 57),Z3644⟩,⟨(R u90 Z472 90),Z1217,Z2427,(R (R Z4160 u62 62) u126 126)⟩,⟨Z671,(R Z1469 u157 157),Z2807,Z671⟩,⟨Z802,Z1605,(R (R Z3232 u64 64) u191 191),Z802⟩⟩,⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z1083,(R Z2218 u105 105),Z3753⟩,⟨Z525,(R u57 Z1253 57),Z2483,Z525⟩,⟨(R u7 Z710 7),(R (R Z1526 u26 26) u62 62),Z2839,(R u7 Z710 7)⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z1646,(R (R Z3311 u124 124) u126 126),(R (R (R Z859 u82 82) u89 89) u113 113)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u7 Z1148 7),(R u42 Z2330 42),(R (R Z3958 u62 62) u126 126)⟩,⟨(R (R Z572 u44 44) u140 140),(R (R Z1389 u89 89) u123 123),Z2607,(R (R Z572 u44 44) u140 140)⟩,⟨(R u71 Z748 71),Z1560,(R Z2907 u116 116),(R u71 Z748 71)⟩,⟨Z935,(R (R (R (R u36 (R Z1842 u34 34) 36) u44 44) u52 52) u164 164),Z3373,Z935⟩⟩,⟨⟨(R u1 Z389 1),Z1193,Z2385,Z4013⟩,⟨(R Z625 u5 5),(R u90 Z1422 90),(R u101 Z2736 101),(R Z625 u5 5)⟩,⟨Z777,Z1585,(R u60 (R u57 Z3002 57) 60),Z777⟩,⟨Z971,(R u36 Z2022 36),Z3488,Z971⟩⟩⟩,⟨⟨⟨(R (R Z61 u34 34) u130 130),Z1050,(R (R (R (R u42 (R Z2138 u34 34) 42) u44 44) u58 58) u170 170),Z3663⟩,⟨Z496,Z1222,Z2437,Z496⟩,⟨Z679,(R Z1473 u157 157),Z2813,Z679⟩,⟨Z808,Z1614,(R (R Z3236 u64 64) u191 191),Z808⟩⟩,⟨⟨(R Z270 u5 5),Z1094,Z2256,Z3810⟩,⟨Z535,Z1341,Z2487,Z535⟩,⟨(R u7 Z719 7),(R u90 Z1532 90),(R Z2856 u103 103),(R u7 Z719 7)⟩,⟨Z876,Z1654,Z3318,Z876⟩⟩,⟨⟨(R u7 Z341 7),(R u71 Z1167 71),(R u42 Z2342 42),(R (R Z3978 u62 62) u126 126)⟩,⟨Z581,(R (R Z1393 u89 89) u123 123),(R (R Z2618 u52 52) u179 179),Z581⟩,⟨Z761,Z1565,(R u57 Z2920 57),Z761⟩,⟨Z944,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3386,Z944⟩⟩,⟨⟨(R u65 Z415 65),Z1197,Z2394,Z4035⟩,⟨Z631,Z1428,(R u50 Z2754 50),Z631⟩,⟨Z787,Z1590,(R u57 Z3012 57),Z787⟩,⟨(R Z991 u148 148),(R u36 Z2028 36),Z3521,(R Z991 u148 148)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z1056,(R (R (R (R u42 (R Z2143 u34 34) 42) u44 44) u58 58) u170 170),Z3670⟩,⟨Z503,Z1226,(R (R (R Z2456 u44 44) u64 64) u176 176),Z503⟩,⟨Z687,(R Z1497 u125 125),Z2824,Z687⟩,⟨(R u1 Z814 1),(R (R Z1630 u64 64) u160 160),(R (R Z3259 u123 123) u125 125),(R u1 Z814 1)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1127 u82 82),(R u37 Z2278 37),Z3822⟩,⟨Z546,(R Z1362 u155 155),(R u57 Z2499 57),Z546⟩,⟨(R u7 Z725 7),(R u90 Z1543 90),Z2875,(R u7 Z725 7)⟩,⟨(R Z885 u26 26),Z1658,Z3322,(R Z885 u26 26)⟩⟩,⟨⟨(R Z360 u136 136),(R u71 Z1174 71),Z2359,Z3991⟩,⟨Z595,Z1402,(R (R Z2643 u113 113) u116 116),Z595⟩,⟨Z769,Z1571,(R u57 Z2924 57),Z769⟩,⟨Z950,Z1905,Z3425,Z950⟩⟩,⟨⟨(R u42 Z444 42),Z1202,(R Z2406 u39 39),Z4071⟩,⟨(R Z649 u69 69),Z1437,(R u50 Z2766 50),(R Z649 u69 69)⟩,⟨Z794,Z1595,(R u57 Z3116 57),Z794⟩,⟨(R (R Z996 u52 52) u148 148),(R Z2035 u39 39),Z3550,(R (R Z996 u52 52) u148 148)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z1072 u69 69),(R (R Z2193 u44 44) u171 171),Z3696⟩,⟨(R Z515 u3 3),Z1234,Z2476,(R Z515 u3 3)⟩,⟨Z702,Z1503,Z2833,Z702⟩,⟨(R u1 Z827 1),Z1634,Z3298,(R u1 Z827 1)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u7 Z1137 7),(R Z2299 u173 173),Z3854⟩,⟨Z557,(R Z1366 u155 155),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z557⟩,⟨(R u71 Z739 71),Z1556,(R (R (R Z2884 u52 52) u64 64) u184 184),(R u71 Z739 71)⟩,⟨Z922,(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3328,Z922⟩⟩,⟨⟨(R u71 Z368 71),Z1184,(R (R Z2380 u106 106) u126 126),Z4000⟩,⟨Z599,(R u60 Z1412 60),(R u37 Z2703 37),Z599⟩,⟨Z773,Z1581,(R u57 Z2928 57),Z773⟩,⟨Z961,(R u101 Z1933 101),Z3446,Z961⟩⟩,⟨⟨(R u42 Z455 42),Z1210,Z2414,(R (R Z4145 u62 62) u126 126)⟩,⟨Z662,Z1449,Z2783,Z662⟩,⟨Z798,Z1601,(R u57 Z3124 57),Z798⟩,⟨(R (R Z1020 u82 82) u116 116),(R (R Z2060 u100 100) u103 103),Z3602,(R (R Z1020 u82 82) u116 116)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
