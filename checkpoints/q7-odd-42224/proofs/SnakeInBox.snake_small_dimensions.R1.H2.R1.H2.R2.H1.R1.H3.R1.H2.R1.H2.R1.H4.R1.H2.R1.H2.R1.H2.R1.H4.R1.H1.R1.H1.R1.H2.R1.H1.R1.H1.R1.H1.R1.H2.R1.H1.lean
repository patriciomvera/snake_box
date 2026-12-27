import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2478469 : Store4 := (node (node (node (node (node (lf 155653) (lf 12819226791) (lf 15369789603) (lf 3195179)) (node (lf 1812127763) (lf 9076653869361651925142) (lf 7449976939) (lf 3375473)) (node (lf 10404369013426501148690) (lf 15436792007) (lf 1007715) (lf 138550545711156)) (node (lf 99517145063557) (lf 6376087579) (lf 1139548160517701820) (lf 99517145063557))) (node (node (lf 4630683653) (lf 132503030800529) (lf 1062977070778040516) (lf 3359035)) (node (lf 5704425477) (lf 1531963) (lf 62129722662989) (lf 3219847)) (node (lf 10805829787) (lf 15906611405) (lf 1126035161941164210) (lf 131953878499386)) (node (lf 127004935774371) (lf 68725987057749) (lf 141303889133792) (lf 127004935774371))) (node (node (lf 92919001325701) (lf 12282388627) (lf 9076870068535266394310) (lf 3195211)) (node (lf 47832447049751) (lf 1564735) (lf 1957999) (lf 102264782405656)) (node (lf 794657) (lf 14698602707) (lf 16577650871) (lf 136353669906516)) (node (lf 128104447402149) (lf 139103053717709) (lf 3383707) (lf 128104447402149))) (node (node (lf 2214731789) (lf 846776247694688404) (lf 66528037642281) (lf 3342687)) (node (lf 10330320810210796666888) (lf 21475344432) (lf 62129856913489) (lf 123156577386536)) (node (lf 8338730055520019054755) (lf 999917328870719638) (lf 16980599019) (lf 138553766936676)) (node (lf 128654538793122) (lf 12986944728738600452128) (lf 3195163) (lf 128654538793122)))) (node (node (node (lf 1204357) (lf 401455) (lf 1876069) (lf 3457325)) (node (lf 10403111059) (lf 101717107974313) (lf 16040960235) (lf 3482023)) (node (lf 119857371898002) (lf 1794253) (lf 679987) (lf 117659958689846)) (node (lf 810740302977712260) (lf 14967070931) (lf 1720442135784570974) (lf 810740302977712260))) (node (node (lf 13221568645) (lf 3959857203) (lf 1892455) (lf 3350935)) (node (lf 117108257235091) (lf 11585104751532957909018) (lf 68726792429645) (lf 3441021)) (node (lf 10671579287) (lf 62127843418129) (lf 8121147479) (lf 1753174)) (node (lf 127005875364007) (lf 8389402717) (lf 3219847) (lf 127005875364007))) (node (node (lf 1140957189) (lf 1387137825643986964) (lf 9076870068535266164902) (lf 3178833)) (node (lf 100615582834835) (lf 516151) (lf 7584210991) (lf 123155503644696)) (node (lf 123705863954585) (lf 6241820693) (lf 1153058410315186360) (lf 126458199326806)) (node (lf 6789194545579406164104) (lf 6510338139) (lf 3211535) (lf 6789194545579406164104))) (node (node (lf 5435957257) (lf 34638307581975) (lf 136905372803303) (lf 3424613)) (node (lf 101715631349911) (lf 21475229728) (lf 13577312604388730732592) (lf 136350717116456)) (node (lf 55528894275619) (lf 6510272597) (lf 16846119099) (lf 136355548954736)) (node (lf 1351139265060569100) (lf 123709890896033) (lf 3440925) (lf 1351139265060569100)))) (node (node (node (lf 1089541) (lf 3288670225) (lf 107598382910851810972958756) (lf 3424565)) (node (lf 29138736029715) (lf 136901614297257) (lf 9224444023324234498218) (lf 3252619)) (node (lf 1279072873453092876) (lf 5436448837) (lf 2023635) (lf 131953610063926)) (node (lf 30239724216359) (lf 16846119067) (lf 1720439936224313406) (lf 30239724216359))) (node (node (lf 1122313) (lf 3691405347) (lf 108203214782563847118798886) (lf 3473729)) (node (lf 117110136316053) (lf 9224227824150620029098) (lf 132507057873125) (lf 3383707)) (node (lf 14966579351) (lf 123159329734800) (lf 974903) (lf 1966192)) (node (lf 1035927981531652258) (lf 8389369933) (lf 3285391) (lf 1035927981531652258))) (node (node (lf 253969) (lf 103915996995749) (lf 66527500755045) (lf 3391829)) (node (lf 118209782161559) (lf 34638576148511) (lf 132507192090855) (lf 136349643374616)) (node (lf 2617548835) (lf 120960574963860) (lf 1024123) (lf 125359358771296)) (node (lf 8560118009301034123400) (lf 6376054815) (lf 3326223) (lf 8560118009301034123400))) (node (node (lf 10805715081) (lf 11437512784544503578646) (lf 132506789388457) (lf 3424615)) (node (lf 720660063086346376) (lf 125908377247941) (lf 9445818464107210014896) (lf 1474612)) (node (lf 55528894308389) (lf 6510272537) (lf 208915598884956) (lf 55528894308389)) (node (lf 4228243495) (lf 1153045214564941984) (lf 3227943) (lf 4228243495)))) (node (node (node (lf 4630585349) (lf 3288670225) (lf 130307766132963) (lf 3408183)) (node (lf 5704458261) (lf 136901614280857) (lf 7584194667) (lf 3449251)) (node (lf 4228128799) (lf 7315628109) (lf 2056371) (lf 117660227125306)) (node (lf 10847144907794660253730) (lf 68725987057755) (lf 141303956250849) (lf 10847144907794660253730))) (node (node (lf 22541666230281) (lf 12148170915) (lf 131407277777063) (lf 3178821)) (node (lf 30238247673875) (lf 139100906021045) (lf 132507057823949) (lf 3539327)) (node (lf 2214846489) (lf 6107603027) (lf 16712130775) (lf 123159530176596)) (node (lf 10920940892388331929636) (lf 139103053766869) (lf 3416479) (lf 10920940892388331929636))) (node (node (lf 1433745) (lf 103915996881045) (lf 66527500754985) (lf 3178845)) (node (lf 963857191877664914) (lf 105015911309487) (lf 131407344877742) (lf 102265856147496)) (node (lf 12013838499) (lf 1761367) (lf 1007723) (lf 138553498501216)) (node (lf 7181131819) (lf 122610177982622) (lf 3277079) (lf 7181131819))) (node (node (lf 14027071633) (lf 105015642841255) (lf 1080992019110461608) (lf 3244399)) (node (lf 828750302635262088) (lf 1630279) (lf 9445818463007429755056) (lf 125356405981236)) (node (lf 55528894275589) (lf 8120868889) (lf 141304224522429) (lf 55528894275589)) (node (lf 11879702695) (lf 6913040483) (lf 3375401) (lf 11879702695))))) (node (node (node (node (lf 286725) (lf 16040452263) (lf 15772475619) (lf 3244331)) (node (lf 10134659219) (lf 9076626847213796245654) (lf 7315742763) (lf 3408241)) (node (lf 120407194820755) (lf 745549) (lf 1007699) (lf 102266795671606)) (node (lf 125906229469349) (lf 104576584825608357357961242) (lf 1153060608667254972) (lf 125906229469349))) (node (node (lf 4630814725) (lf 131953275027600) (lf 1062977070778040484) (lf 3391803)) (node (lf 5704687637) (lf 34638576050203) (lf 7584194661) (lf 3375485)) (node (lf 10805829783) (lf 1712209) (lf 2023543) (lf 136351925076026)) (node (lf 100617059377319) (lf 6510321749) (lf 3162371) (lf 100617059377319))) (node (node (lf 92919001391241) (lf 12550824099) (lf 9076870068535266394278) (lf 3244363)) (node (lf 10256632915856673923090) (lf 4228341815) (lf 7584211051) (lf 1245208)) (node (lf 2214797329) (lf 14430134419) (lf 2039929) (lf 138552693194836)) (node (lf 97318121824393) (lf 1135030266232520908) (lf 3227913) (lf 97318121824393))) (node (node (lf 5435957261) (lf 846777897163456660) (lf 132506789404901) (lf 3490145)) (node (lf 88520954929301) (lf 21475344416) (lf 13577312605488510992432) (lf 125355600674856)) (node (lf 1351717) (lf 1108007568553951382) (lf 16980599003) (lf 131956831289446)) (node (lf 128655344124075) (lf 141302345490653) (lf 3244315) (lf 128655344124075)))) (node (node (node (lf 1335429) (lf 3288719401) (lf 59930430971941) (lf 3522861)) (node (lf 14161240211) (lf 101717107974297) (lf 15906726059) (lf 3539313)) (node (lf 2214813717) (lf 1925325) (lf 13651140118577370775602) (lf 123157516910646)) (node (lf 1026913085091496068) (lf 16846151899) (lf 1720442135784570942) (lf 1026913085091496068))) (node (node (lf 11074183301) (lf 3557187619) (lf 61029942616103) (lf 3375425)) (node (lf 117110136283283) (lf 105016045559979) (lf 8389501029) (lf 3473789)) (node (lf 12819095707) (lf 62128917192721) (lf 8121147447) (lf 1835104)) (node (lf 819750800968704162) (lf 68725718556749) (lf 3227907) (lf 819750800968704162))) (node (node (lf 139277) (lf 169328347856932) (lf 9076870067985174806694) (lf 3211601)) (node (lf 118207768879251) (lf 516143) (lf 7449960551) (lf 125354526933016)) (node (lf 123705863905425) (lf 12544200348022960848916) (lf 140754200477880) (lf 131955757547606)) (node (lf 8560118009301034123428) (lf 6510338135) (lf 3244303) (lf 8560118009301034123428))) (node (node (lf 3288604689) (lf 65424633159703) (lf 132506789404841) (lf 3457381)) (node (lf 101715631349909) (lf 1613893) (lf 141303419363565) (lf 138549740404776)) (node (lf 3557105701) (lf 8120885333) (lf 2072701) (lf 138554572243056)) (node (lf 3288719399) (lf 141302345474209) (lf 3473693) (lf 3288719399)))) (node (node (node (lf 872488965) (lf 7583703081) (lf 13134550210374361710628) (lf 3473717)) (node (lf 3556941843) (lf 136901614297241) (lf 1941613) (lf 3375481)) (node (lf 1279072873855746060) (lf 7315529805) (lf 2023603) (lf 136351656640566)) (node (lf 56628003282983) (lf 9224371956933029675162) (lf 141304224751857) (lf 56628003282983))) (node (node (lf 13745036271621) (lf 3691405331) (lf 108203214755541699262988326) (lf 3506497)) (node (lf 117110136283269) (lf 9224227824150620029082) (lf 139104396091627) (lf 3408255)) (node (lf 14966841503) (lf 131955422757008) (lf 7986798647) (lf 2031736)) (node (lf 1384489) (lf 105181121531399715726983244) (lf 3318163) (lf 1384489))) (node (node (lf 385041) (lf 103916265447589) (lf 57731273498665) (lf 3424597)) (node (lf 118209782145171) (lf 4228341815) (lf 132507192058031) (lf 138548666662936)) (node (lf 2886000675) (lf 117112082825364) (lf 8389615723) (lf 126458870415456)) (node (lf 8560118009301034107016) (lf 12913153249393756520478) (lf 3457297) (lf 8560118009301034107016))) (node (node (lf 11879456905) (lf 11437512780695877238806) (lf 136904835899561) (lf 3457383)) (node (lf 828750302635278484) (lf 125908377182341) (lf 8892402629997261095088) (lf 116560312827956)) (node (lf 55528088969221) (lf 8120885273) (lf 1711436586065690716) (lf 55528088969221)) (node (lf 7449468967) (lf 1153045214564843680) (lf 3260711) (lf 7449468967)))) (node (node (node (lf 2483134469) (lf 7583703081) (lf 130307766132933) (lf 3424567)) (node (lf 29138736029701) (lf 136901614182553) (lf 68726792478821) (lf 3473785)) (node (lf 6375612447) (lf 14027432133) (lf 1859795) (lf 123157785346106)) (node (lf 10847144912193109418018) (lf 68725718605909) (lf 141304157634800) (lf 10847144912193109418018))) (node (node (lf 1188963496839159812) (lf 12148170899) (lf 128108608413863) (lf 3227973)) (node (lf 30238650343447) (lf 12685099188) (lf 139104396091597) (lf 92369177608216)) (node (lf 6509830175) (lf 14430150867) (lf 16712130743) (lf 125358553464916)) (node (lf 10920940892388331929608) (lf 123709890928845) (lf 3449251) (lf 10920940892388331929608))) (node (node (lf 1433759) (lf 846777897163571364) (lf 66528037642341) (lf 3211615)) (node (lf 963870386419859607) (lf 105015911309471) (lf 1974385) (lf 1376296)) (node (lf 15235063971) (lf 52232641470487) (lf 1007707) (lf 126459138850916)) (node (lf 10994736881380318601250) (lf 1843297) (lf 3293463) (lf 10994736881380318601250))) (node (node (lf 14027202705) (lf 105015642742935) (lf 1117020816129425576) (lf 3285391)) (node (lf 1269787) (lf 21878194247) (lf 1007735) (lf 126455917625396)) (node (lf 99517145063587) (lf 8120967193) (lf 1153060609606910172) (lf 99517145063587)) (node (lf 12819243183) (lf 7181475939) (lf 3408169) (lf 12819243183))))) (node (node (node (node (lf 286739) (lf 16040583343) (lf 15504007331) (lf 3391789)) (node (lf 10403094675) (lf 9076653869361651826838) (lf 7449960547) (lf 3441009)) (node (lf 120409073901723) (lf 876635) (lf 1007667) (lf 1490998)) (node (lf 125905424130181) (lf 14967087323) (lf 8255299679) (lf 125905424130181))) (node (node (lf 10000343173) (lf 1466419) (lf 1044961022799544484) (lf 3440955)) (node (lf 46732801122309) (lf 67623924883483) (lf 68727060930637) (lf 3391869)) (node (lf 12819112095) (lf 62128917192781) (lf 991351) (lf 138550948364346)) (node (lf 127005875314855) (lf 68725987057741) (lf 3187075) (lf 127005875314855))) (node (node (lf 83572548509828) (lf 12550824083) (lf 8781695141208057757862) (lf 3260747)) (node (lf 10256777031044749778962) (lf 516155) (lf 7584211047) (lf 116558433779736)) (node (lf 6509830169) (lf 14698569875) (lf 206716307161192) (lf 123159664394326)) (node (lf 101716168335497) (lf 1135028616763703500) (lf 3326217) (lf 101716168335497))) (node (node (lf 2214731785) (lf 1499191) (lf 136904835916005) (lf 3514795)) (node (lf 101715094462613) (lf 175926021586976) (lf 13577312605488510795824) (lf 126455112319016)) (node (lf 29139809902627) (lf 1108003719927611542) (lf 16980598971) (lf 136354877866086)) (node (lf 1351106279309082636) (lf 141302345490593) (lf 3277083) (lf 1351106279309082636)))) (node (node (node (lf 1335443) (lf 7583703087) (lf 13134568226422340206660) (lf 3375413)) (node (lf 7748434236364146507923) (lf 136901614297269) (lf 16846282987) (lf 3359091)) (node (lf 6241394709) (lf 1925339) (lf 2056439) (lf 125356540198966)) (node (lf 1368103) (lf 14967070875) (lf 1720442135784439870) (lf 1368103))) (node (node (lf 13221666949) (lf 3557187603) (lf 61029808365607) (lf 3408193)) (node (lf 99516071190661) (lf 103916399648939) (lf 7315693645) (lf 3539325)) (node (lf 14966579355) (lf 1513262256791060496) (lf 974951) (lf 1867876)) (node (lf 1035923583082487970) (lf 6241820749) (lf 3252619) (lf 1035923583082487970))) (node (node (lf 106501) (lf 169328347856916) (lf 1908841) (lf 3244369)) (node (lf 100615985504407) (lf 516127) (lf 7449927727) (lf 126454038577176)) (node (lf 88521290481808) (lf 121510330785989) (lf 136905708339384) (lf 136353804124246)) (node (lf 8560081976655523119240) (lf 6510338079) (lf 3260687) (lf 8560081976655523119240))) (node (node (lf 5436088337) (lf 11437260579116744491030) (lf 136904835915945) (lf 3539301)) (node (lf 101715094446217) (lf 55531042086981) (lf 132507192107217) (lf 100067638165556)) (node (lf 6778331173) (lf 5839167513) (lf 1711436586065690716) (lf 138555109113976)) (node (lf 7449485359) (lf 1153045214564942032) (lf 3522845) (lf 7449485359)))) (node (node (node (lf 1409359877) (lf 401425) (lf 13134568224772871192612) (lf 3522869)) (node (lf 46732801122323) (lf 101716973658265) (lf 62129722712165) (lf 3408249)) (node (lf 1302559) (lf 5436448781) (lf 2056419) (lf 138550679928886)) (node (lf 56628540153895) (lf 1810525) (lf 141304224751841) (lf 56628540153895))) (node (node (lf 22541129293829) (lf 12282405043) (lf 128108608643271) (lf 3522881)) (node (lf 810731505810817156) (lf 9224218816401005428890) (lf 139104127639781) (lf 3441023)) (node (lf 1318945) (lf 1728595) (lf 7986667575) (lf 2064508)) (node (lf 26940786663461) (lf 123709890978005) (lf 3326211) (lf 26940786663461))) (node (node (lf 148437157003280) (lf 103916265447573) (lf 66528037642343) (lf 3539285)) (node (lf 118209782210711) (lf 4228341807) (lf 131957436268718) (lf 98967321215016)) (node (lf 11208532131) (lf 990909030104334484) (lf 8389615707) (lf 131956428636256)) (node (lf 3959808043) (lf 123710025195735) (lf 3211543) (lf 3959808043))) (node (node (lf 14026940553) (lf 11437512784544503480342) (lf 136905372803241) (lf 3539303)) (node (lf 828746454143238280) (lf 116561924366468) (lf 9445818464107209818288) (lf 117659824472116)) (node (lf 3557072901) (lf 8120967253) (lf 208915598770268) (lf 3557072901)) (node (lf 7449600047) (lf 1153045214430625952) (lf 3309863) (lf 7449600047)))) (node (node (node (lf 4630618117) (lf 7583703057) (lf 130307766132901) (lf 3473719)) (node (lf 46732801155093) (lf 833265998702641304) (lf 8389501035) (lf 3539321)) (node (lf 4228112407) (lf 14832738501) (lf 1859763) (lf 125356808634426)) (node (lf 96218610196643) (lf 6241869909) (lf 141304157634784) (lf 96218610196643))) (node (node (lf 84122371432581) (lf 12550856883) (lf 127008828350631) (lf 3227975)) (node (lf 47832447000599) (lf 16912982202) (lf 139104127590605) (lf 98966247473176)) (node (lf 270361) (lf 14698586323) (lf 16577781975) (lf 126458065109076)) (node (lf 10920940892388331913224) (lf 139103322218709) (lf 3482023) (lf 10920940892388331913224))) (node (node (lf 11678236816) (lf 846777897163571348) (lf 62129454227497) (lf 3277151)) (node (lf 963870386419851410) (lf 105015844126878) (lf 62129856946281) (lf 116559507521576)) (node (lf 11476983971) (lf 52232641372183) (lf 1007675) (lf 131956697071716)) (node (lf 129204361715875) (lf 6510338129) (lf 3326231) (lf 129204361715875))) (node (node (lf 1543675923) (lf 7010591510958326464662) (lf 1117024664621465768) (lf 3309935)) (node (lf 3959644179) (lf 1753287) (lf 974947) (lf 131953475846196)) (node (lf 125905424130211) (lf 6376104027) (lf 1153060609606910140) (lf 125905424130211)) (node (lf 16040468655) (lf 15504023779) (lf 3424553) (lf 16040468655))))) (node (node (node (node (lf 141839281831940) (lf 1450033) (lf 15772442787) (lf 3440941)) (node (lf 12013707411) (lf 9076653868811560468630) (lf 7449960491) (lf 3457393)) (node (lf 102265185853586) (lf 181426532859980) (lf 811059) (lf 116560447045686)) (node (lf 125906229436549) (lf 14832853147) (lf 7986864191) (lf 125906229436549))) (node (node (lf 11074084997) (lf 3691421747) (lf 1062975421309026468) (lf 3522875)) (node (lf 99516071190675) (lf 11585104751532957909034) (lf 8389533805) (lf 3416479)) (node (lf 14966595743) (lf 53331750395921) (lf 8121147495) (lf 1736788)) (node (lf 127005875298467) (lf 6510321741) (lf 3195139) (lf 127005875298467))) (node (node (lf 92368641532036) (lf 1482805) (lf 9076843046387410583718) (lf 3342667)) (node (lf 10256777044239291965458) (lf 4228309039) (lf 62129856897071) (lf 117657945423896)) (node (lf 6509830161) (lf 1744981) (lf 140754200477928) (lf 125358687682646)) (node (lf 128104447402121) (lf 1826911) (lf 3162383) (lf 128104447402121))) (node (node (lf 3288473609) (lf 30239992635415) (lf 128108608659625) (lf 3391845)) (node (lf 88520954929289) (lf 175926021586976) (lf 13577312605488242360368) (lf 131952670539816)) (node (lf 3557072931) (lf 1108007568553853078) (lf 16846250171) (lf 138553901154406)) (node (lf 1351139265060618276) (lf 141302345474257) (lf 3391773) (lf 1351139265060618276)))) (node (node (node (lf 10872832132) (lf 401449) (lf 13134568226422340206628) (lf 3391797)) (node (lf 1220629) (lf 101717107875993) (lf 16040943787) (lf 3424627)) (node (lf 1279039888104259596) (lf 15705260236) (lf 2023651) (lf 126456051843126)) (node (lf 30239321546787) (lf 14698569883) (lf 1720442135247568958) (lf 30239321546787))) (node (node (lf 13221798021) (lf 3959873587) (lf 108203214782563847118798918) (lf 3440961)) (node (lf 117108257235077) (lf 7010609527555859234970) (lf 8389501005) (lf 3359103)) (node (lf 12819095703) (lf 132506252353741) (lf 974935) (lf 1884262)) (node (lf 1035927981531660455) (lf 8389369941) (lf 3260675) (lf 1035927981531660455))) (node (node (lf 630797) (lf 169328347742228) (lf 62129454243941) (lf 3342673)) (node (lf 118208171548823) (lf 34638576148527) (lf 13503521126143666995246) (lf 131951596797976)) (node (lf 123156108132496) (lf 120960574963908) (lf 140754200363192) (lf 138552827412566)) (node (lf 8560118005452542083208) (lf 6376087639) (lf 3293455) (lf 8560118005452542083208))) (node (node (lf 82209907429036952849055752) (lf 11437512784544503578662) (lf 136905372803301) (lf 3359079)) (node (lf 6789122479188201341064) (lf 1459212463857246212) (lf 9445818464107210014928) (lf 102266661453876)) (node (lf 29139809902597) (lf 8120967255) (lf 208915598884972) (lf 29139809902597)) (node (lf 7449468971) (lf 1013431976714698912) (lf 3211559) (lf 7449468971)))) (node (node (node (lf 2483101701) (lf 925745) (lf 13134568226422339960868) (lf 3359031)) (node (lf 3556974613) (lf 136901614280873) (lf 68727060930667) (lf 3424633)) (node (lf 2214846487) (lf 7315497029) (lf 2056403) (lf 1523770)) (node (lf 10846928735012546469922) (lf 53332555817045) (lf 141304224686305) (lf 10846928735012546469922))) (node (node (lf 22541666164741) (lf 12550840499) (lf 131407277777095) (lf 3547567)) (node (lf 1237015) (lf 9224227823600260169882) (lf 139104396091621) (lf 3473791)) (node (lf 270367) (lf 5839167571) (lf 16712130791) (lf 117661971955796)) (node (lf 10920688686960707141640) (lf 139103322218715) (lf 3350935) (lf 10920688686960707141640))) (node (node (lf 1302673) (lf 101716973625493) (lf 62129454243881) (lf 3359067)) (node (lf 819742003801809042) (lf 4228341791) (lf 131957436235950) (lf 100066832859176)) (node (lf 11476967587) (lf 120960574849172) (lf 8389615675) (lf 136354475212896)) (node (lf 3959775267) (lf 123160269373598) (lf 3227927) (lf 3959775267))) (node (node (lf 11879587985) (lf 105015777091751) (lf 1117024664621465828) (lf 3211631)) (node (lf 828750302635278472) (lf 125358017388676) (lf 9445818464106941382832) (lf 123157382692916)) (node (lf 6778429477) (lf 6510256153) (lf 141304224768221) (lf 6778429477)) (node (lf 11879702699) (lf 1859683) (lf 3326247) (lf 11879702699)))) (node (node (node (lf 2483200005) (lf 132503030849705) (lf 128108474179749) (lf 3522871)) (node (lf 3556941829) (lf 1116994424628740264) (lf 68727060930661) (lf 3187075)) (node (lf 6375596055) (lf 15906480325) (lf 1728691) (lf 126456320278586)) (node (lf 100616656707747) (lf 8389369947) (lf 141304157569248) (lf 100616656707747))) (node (node (lf 92918464454789) (lf 12282388643) (lf 131407143297191) (lf 3162443)) (node (lf 47832446984211) (lf 16912982196) (lf 1080994218402152652) (lf 100065759117336)) (node (lf 270353) (lf 14295916691) (lf 16577781943) (lf 131955623329876)) (node (lf 92919941079177) (lf 139103322218701) (lf 3547567) (lf 92919941079177))) (node (node (lf 1187857) (lf 828761849185206420) (lf 66527500738601) (lf 3318163)) (node (lf 1253401) (lf 175926021586976) (lf 62129856946225) (lf 117659019165736)) (node (lf 15235080355) (lf 1108007568553951430) (lf 8255135803) (lf 136354743648356)) (node (lf 129205167022243) (lf 6510338081) (lf 3424537) (lf 129205167022243))) (node (node (lf 3422724115) (lf 9076653869361651925158) (lf 1925227) (lf 3342703)) (node (lf 6107389979) (lf 1884359) (lf 974899) (lf 136351522422836)) (node (lf 125906229436579) (lf 6241869851) (lf 1153060609606779068) (lf 125906229436579)) (node (lf 11745452199) (lf 15772459235) (lf 3522857) (lf 11745452199))))))
set_option maxRecDepth 524288 in
private def p2478469 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa9a3e2c4ff0a0a16323cfc79f0495194e34c86528f7314c416982708f1714142b845dd86720e6c1a545b78802108a135c641060d01960c1825e8067177418385b70c8d00561e5858c802700cc0338065002a004c0f2c26b021d076e0f281e90906076a3b8c51b06a11a5e2b0868d8ac60c3a333c8010d4519660e8815503a518fe0d1805c8c6b14ec2a64033806a00cc36d46178f121512307c3fd0841179e35385e680a30a941274033806601443614609896e108a302c127029917ae18f831d0af516e612785b90c1d09ae13582e884930a8c2a6405180a209243784477898a10c2124c6050492150c07d80b700be00c400887f10bd61c9c1ba872b0fe20a5407b80f50292029c02e800f0f0606740e4821f03ee0584200840508ed16f633585450b7a1a6a302c249016e017c01880110c0a1bc22f5c29501621fec2f5825e8c0b0a5407b80f5014e02c400787830e4e073c1ba819d0bb7176c39545b98b72204a2e0c551095615ba1d9c3b3082d099e2e082671091176e0a4805c882318d4174424980ce005c00c80130492104439943018aae15c2151c5370a720c02124c0110062004c00a805f006a019405b86051096019c00b86f10e6620dc3f885db0546092439a860904b203d2304c1cf03f2213411142a385461bc2303c50f0845181642581d103a60554378800f014e03d22f9c50d05650dfe0f4837f0add17b634486aa8bd71e0c12c88408bd3067c11f82828b830fe422884128b7f1e7c20942858a260a12208c47308ea11b4396873108221cba0fdc1fb0b77049402e45a98b7e17b21bfc6ab0d121822151c72d108e1f5412f42678f16199a061c68300a71a9c333405180a6019c032803300a2005c00a80130002093c30686110b8216ec30b85e90c0e044c0f481e506fe0c64241830704ce19142d485b10baa179406180c5020214d415145db852a1dc22d9c17b04b50a8e11782a304dd092625583af049207a2134c5b30bb5092608986090d1217aa029c24900a2014c01980350be609a40338065002e004c30246358c6a1f142a2460585be079431686018d4e18122f0c0ab1081169611d80a704b90ece3dc8666854b1e1c316426b8f72179a133c0530006180441a85e0849302dc0c6805100a600cc01a85f304d2099c000883d018a20ec135806700ca005c00a80130062000c16f862b0c5a18bc2e085b90b761a342f386050c1e1a5c08981e904920dfc24185e1060e16a431f86450bde16942d881990cb2179408082a507660fe441c8849106e1b0a426c5930a9d2126228854490730cdc28543b390721b0c1d984a70db61bc414a883f10910ece1d9836f106f1bc441b872690730dac36186db109620e4424484b85360a5437f4849839e211e37881830e5921162ca854e908711542a24841867e0232208c3f90946113c0f484110c0e19a634c86689077019c0328017002a004c41d85e70c0a044c18c81e8907b014c00185d50b52180441a85e100a2014c01980350be609a40338065002a004c41e81131076179a41fc6db0e5a11c4398483d80a2014c01980350be609a40338065002e004c18c81e90c0a20ee2dc862d05bd20e639684730e6520de41b80b101e920de14c82950dd120d618280ff03b5178632085e100a2000408081d9060d17ce00180010186065c2ec867b0be520ce40382e0906314ec2a5482f8a6e11942a3482d852e11cc2a7482b85861eba2fcc7a90bf120a630b85c10c56209e09e82e2904b14e42a5482385a61632410c055060e1724350864087870c341e1481f84fe0a0c09780d88fff1ffc30b461b8c361e8416f481d88de151a40dc3bd06a120663da82e88f5b0b24332c7ad05c1198e3328662902f107c1a9481585321532409c62d05d1204619d8364901f1a94341468190021a02406c23b01560972405c21705d120263ff86ae900f1f7c2c5480585ce1f7e3ef86ae8fcf18d43f3858c8c3f16fc30f4803842e0b92400c6b10d5d1ffe2e087fd8c560b8a3fdc25b04ba02ac3c146718ce21a6435a47f9846a0a023fbc5650a411fd634c86968fe70ff423384428fe308ec3f7c239001d1fb6094808901ad1fae26284e28fd304f417447e78b7e1ae23f2c6b50fc71a6430d47e1867a14823efc6b10c551f761b987288c2b16fc30a47db86760d7a3ecc50b0ae21a3435886a28faf02a419f83508fab02c405680a7001e10043e7c4250f9e108a3e9c3af0ae11f460b181d28f9f0c7c17a47cd829601723e5c68d0a15174602a85b70ba11f260b5824a8f8f05dc12547c58b7e1a723e1c17104951f060a282e28f7f1e4c35447bd845209323ddc7b505c51ee6353862c8f6f0b8c2b887b58c5a1a9635386a48f670a4c2a547b1851a1522337c6b10cdd1ebe299820f032a0b7c3d6c26f0f5718ac3d4c6b10c2d1e9e23a85488f4b0b8c3d1c6970f431a6431745ad800e01542d386a10b9116ae00385ad0b551e7e309879d8d1219aa3cdc22704991e662df86348ca31a9c3284797876e0efc1874795877a15ea3c9c5bb0c211e462ab856e8f1f15bc2a2878d8d4a1e2e35386948f131a543c3c6a70c1d1e16228845f0e5e069436d478382f61e060c0800e8eff055c007477d832a10c4283826e8ef71ddc39547798e6e0dbc39c477786de1ca23bac70906de1c2a3b9c21705c11dc612d825d014e02b43b7c17b001d) (ReplayFast.packedGroup 6 0xb824b2c53f080a069c22149638d2a1a943e94961845e219a24ec49d0add257e169858a92bb08640a182e892b70eac252856c92b31e8c170482b84de20ac1384173828616ba01bc03702e606f24abc1bd02a206ea4a2c945088525560cd81ba924324840dd42d185a209c24a9c3c70b19254625b857a929b25344a7c4bd061d25363ae84bb061d252e37e84b70df1252611488de928f19ec3214891858222424a2c18d1287058c0dc494182820b8a49fc1b9002e06ea32dc5a70cb60f4a1cbc69d07071e64493433986720e5c1e4838285af157408f82d6927b15741e682d69277157416a84c90b1524e62608442926f142c35a4935813a247a401c9310d721e644014933858a1632498c2c5120924be1e3892d898a14b42c444958986125427142d785ae1632495c52f0e991a0634084e292530a941254927858a209a492c2bb0b05248e10d87c90f0e18b43f44921831a02dc143491f8f7a0b1448ec2a505c5035606a8364923705ac2dc491985960b342d749178c562004488491587f2114c207491384361fa2488c55d058a005247bc21b11ed243e0b6840e921b09fc141812f01060362485c79911b1030e06184e281ab03541eb835e840308040d649098aba0052483c3fd08ca108a482c55d11d5240e29684c50aba0b142c587df11b12406146854c91ff0a3411a825a91fb0b1446c48fb8882111c10184d491f3050417448f7858a0b8247ac55d058a23ce17087df11d523c611482c511c923b629d88ec8fd70fe4251816d081e014c34187ea91df1af4476c28d0a950056297801491d714b4262858a91d30f241e688208423084402581e891cf1f942c548e591b2238e31688e18f0e1f2246fc09d0499237602a867d099d236e192882085f30f1c17c836091b3083c17048d786ee1caa443c1d9060d20ae0c88886859f0b3c4154887831e221a46ac5370a721d22469c46507fa1f3a468c5370b26233e2348546919b02dc3dc48b18a6209ba415c22f0322075413784fb054d073628b835081db073407681ca8fbb083424b88208d631544349869d0d2a20043cc86a511320b8c170857102360df41e9806b0d4f174433046a1844e18f4126869f8f0e186234cc7dd0d851a46395837b0d851a3e1b083630a7a0bfa344c3ff0a411a1e1228243001d19ee115822d0b5517ce28985f28ce71b8c24f86e68cbf145c1a946578a3e0d5231ec22704e118de113826e888b111428784488c5308bc41545b58c5216d22fbc6290bed171631485c480ab197c02a40078cf6001a2f8c6910be1175e34885d68c471a4431e426b8d4209aa2d3c6a10b4d171e34f85c68bff18dc2ff460b8c6e182a285c6990a15174e353862280df1a2403745cf8d121a1a2e5c6890ce50e0e35883828a171a3c28543838cae0e0a037c5d300dd01562e780548b8f171c02a45af8b960152003c5af000d16d62da80068f5b14c43d6487f877621fa424c527109120d622888348f7308bc3dc47f98a761fe23bcc8b10ef1232e26283f9086110ce219805486cf0ebc1b345a78b4e001a464c4c10861189e31b8626918f1834310c6b10c4107ee03b81fa918b10040b047cb8a0e103a33bc6b10f9519062b382b0860f0c1c26786410d4219da461c8010d2523062a080d5050122fe0688360917b118441d48bb8a36145c24848b982e21d7245bc3d1079e2082450c4c108950d9e05188a086c30d8428883668b9b15442b84031806203c2219c67b0b990d761ae8432916b0dd41bc86c89167089c43348b186ea0dac3a248af806203d2456c0cb06c522ae06883628c23154430848a982ee05ac37148a78db6116439748a58956129c3ae48a388c21512450c61104991a3605b83628c2318443468570913f02dc1e38362913b0614211489b84f6074244cc5510b19168e34f85a3000d18ee348863a8b871a442e148978a1a12ec2bd489586ca0d9c1a083d691270a5c131484d88ea2132323c647060d22460c682868ff30a343fc45fb87f2114c43085fb081d071614081c5050d16ee1418281040216ea447c2c1050d223612f851f06a5222e2f6840e85870b0c11782df0f5614d2444c2270495221e05d80b90b59207e2b7880f09d119ae0cf881e8a6b02f429a82708bdb17b43354885893e15ba2efc6990bbd220e31682e28b93172402a48818536152a43fc51707ea0c6c1a7487d8c5e1f8c433487b834a09fa2fec6990bf921e623184228f431e842fe487781a60a0a321c643060d17ee02985fa90eb03441b2487381a20a02438c0d1051e0a02437c467084519160cf827e8b630c1c2d886448f2f14541ff87970af521b611487c890d70ff4233884e8f9b05243e6486981a20a0a433c533032a09ba432c53f0a821cf41b5874885570aac15e4863881e14042b7486188a606540dc48338a0a13fc41947ad844e1eb242fc521056e0cf442f42af85620abc2b4885f8252042242ec5910afa0c7434b4819828a20642b747898f12092a42dc09d049d2166178834e90af0614179842490ab1344201844090a70f541a0835e90a30b24170484f82fa108a357c6af0d621832425c21f00b920f60578352907714942a24839898a0f2c2c748378452092a41ac3f9081d204e2a8856e8d1b1a6435445918b0615fc25984bb0d190e3629882c9098a115c3be412d825a0e341eb458f8b2213ec2c747fb8aba)) (q (ReplayFast.packedGroup 6 0x150415b4a3d896e28f20aec15d03592a8e28787ce946f061c51b8420954302b454fc18104bd2a7652680dc953703cc54cc071008d2a5e289829704bd1ffe3ff8636952b062c1304a9388ea16642a74a9187760c3a547c74106761d324d2c1a50a7e2692044c5410111269623389a493c712d42be407387fa110447d830b0912278a022c073008a073a546c23d03460b6413f435f8a3e0d7a536c177094629b2545c309070a2a262a9898b069d0096005802513ea00b40e9842503f20ff40d8466b801a19aa1aac2f706a92a1e1628716950b0a0c097827e8b1315442c44a83867e1e0c28f825e95031a941ca857493db0d4c1a882eb072a27b42064a7f86a60d4418e82f68447072c039822294fb072c01381d08cd708fc3354645847e191206cc4a71025022604480d894f714b416584cd0b1529e60c281d28b6708e42d94a77893e25ea159c565046e0ae415948938302224a49bc22f126d29d63ac85930ea929be3a185930e7d29a644c8a690d65280e24f8a0314dd29ce1a880ab001d29c635485cc94df127c536c3f9089e103a535c6a30ae1299e24f85510ada14b45334a698d4a1702533c4c514cb1a8c33783f9089e10c2391c72314ca1ce41b8873694cb0ddc1b687448e471b1436483690d8d04a615c82c50e45036609480d894c708fc0d3828294c30f9452fc0f3004a03da52ec43b05fd296e36e86e106d21b7a3dbc3a90aa205043db491d923a093a52cc00d00120622039c1cb00e6073a43bc0a3012e1b1215bc24110ed022e11e853707fa119422388fb0882069c2b38489091e14844838421056e022c52bc02f001d295629b846d0a990a1610d82e084fb0a1413e4a5386760ef44c6488b897612cc1874345868a02141c9463982d61b5a2aac88b0b810e7e1cf85548b47168c31c82ee94a31e344094a4f8f16092a526c0f9024603d22dfc351069e023c17585bf049d292e33d8a409493069429f828f04fd291e27e850708be05c43c48544948b0aec2bf4a4382d205e433d85a71483024c1264a3f8496141c2094a3d88c6183a034c4d10806110a033c06700d213a251dc52708b2151251cc5390a9928de17a830b13a1154e19d8350893b154c24e4a35895e2082519c531017a025c3504a11849a28442b84a3185d60d3a517c9e507c60d42516c33b0a72267440889e502620d44515c38507ad1f962c587e504e928a62cc896e944f02dc34746818d02162a512c39b1041288e47584c50d0123860ca82c90a62089c31b88e10c31286611387990c2a187c50c82e091cf14c42238441031a13044738636944320044754a1f8ade287633388ea943711cc2a645558aaa15c250cc26f036a092a467c537119d285e29b84650a99277610c89dc942b1664237854e94270fe44ba487d859221f4262821b10651e9e29d82910f4d2846047839506a1026e127824b013619ea507c5c90b5e169c33d8091049928363e5824a941714ec14884730a91282614889c6940f11bc2a44a05872a1732501c6690d52204a0dcc45d037128060bb885a93ff023c12749fd85960b3441049fb892e27ea3eec20d0fba20844fdc5530add27e626484c3104127de400889893eb009401581ce889311b422449f38936204a4f8c4a70ae927be234854c837305c40dc48cb889e232a4f6c5ed0ae927ae1d485cc93d3204c16487ba93cf08fc29f81a7050d27961b2835f0262020c06b49c393861f02217c8eb0a0210ba44ac36106ca225428f81331181278e48389c9939210824f0c0b106a1277e10e82e893b315644ec49dd828e0ba24edc33b069d27662ad882093af100c29049d5815e0d4c01480f493a70ee41a848db8656236a4e8c46f08420c6c4e7c4f909de07f426c49cd841e0ba248ac1711229272e2868421084617ac4e4c02f05e9271e29b846d0a9127160a080a305d2270e152824c9383128c27149bf844e1f0a4dec0b1057526ee2b183b90afd1ece29d87b29373085c42849b7813a1a82336c66d0c2a1f1a4dac12707b126ce33b860c90fb086c164887d10a126c62be85830ac2203a4d7c59512dd203e1dc880e935b108c287854c8a2b12dc2be885d0a2a108230dc61b10cd26ae14c854a935315fc2be83b71119269e1de85950afd253e29d8235051a09742bc854a911b12d44a7457384be223411d82390ae526961fe8446934702dc1e3868e9343147c1a8480f87820c3a304c4710c1115ce179800e827715cc40784e4823b04ec171400784e609bc003811d0bb203124cfc217094e0b943da856e933b14e43ed499b83fe266a4cbc5310146265a4cdc15d03c1212e110884a933316642a3846905fd265e16486a0932b089c164827093270f1c09a83f093231e64489498f8246035a30bc617049926361a78351131700b417b498987760cbc1fa4987846a0a2c14149858a820344408498383be05824c0c23f0482003a4bfc2310466169a2fdc16d0bf525f628d835292f7204c40784e292eb25d4255879d0d5615ba4bcc52f079616224bbc49f02e21efe2b787bf049525d6255890e92e714dc223844112e3080c0d5496f8a72151a3d8c53b0f6125b62538213103d240629d890092d70a3411a825e867303fc19c47e98d5a1e643f44819841e20624b3c95d12cd25a60f981ed03710b460f68306817708bc05d82d092cf082c4108139059a0b8a105c20b0596) (q (ReplayFast.packedGroup 6 0x14bc3a74b93858e0834170407b80f613c25c8c1a7088d2e2e02c814e97131a245b84b4b8e4e0da43944ae5807a03e21f2c3e516b9248e29685310e1d13fe298852f0e110f96491852309fe0f94368852d0a5e0a3c3b2874d034a0344141827d14fb223c4c041fb80820a3c0d2827d050629f44fa81fb01dd223e0208a5f01ea07ec01581c887cb148c5c48b4b111e071e55280d1052218d42a582ff10ea0d8428f83e515ca071c07b4b898522148c4478b4b01a2225431a8b8188da0bfa5a5c923154a2e0a447caa5170910fe260843f111e163a448c2e1112206da168c48105a124a635285cc89ff1ccc5c08b8912522e2c5c08b910b3213ec27f852d0a5e2e4c5a5876705fe26141b3873c96971b6c4948b8b0b321cd45ca8b4b0e612e564948b8b17022e4450b85990a5e2e4c39a89d509f613fc1b3873a93ab03444ea8a3897272e143a5874f0dbe285c5a587469723248c35d8b830da6285c3658b4b0d9e2e362cc84690a9d2e2e494852317022cea494c92917022e26291854a9253248c2918b8117122e04494859f0a4627ba494cb810a46164c5c5892908f21532494cb810a462e3449480d10a9a2e3e44a843b15ca09f45a1851f13020d8c09982dd00b2053c52f49298b262e2c29786df0e8a1d2c3a3821b02e224a25c6c9230d85275619d898513aa10ec4c08ae497172e044918a170a462e265c18b85170f034417f8894970b14b42978748970714b43664b8192460a4c3614929828224a25bfc3790e4d0be605b82f894fb069453e898096fb119c1fe8857130214825bdc73108b61cb25bccb7108492dde1a1852096eb2dc44ed4b7388be1cb25b8c2f1061d2dbe200852093cf279c1254b6d810602d25b5c4610e61045608a83d684ef09dc2234b69877a262a5b3c6db16cb114c39740d78676035c1b24b63883615ea5b0c51b0926108a5a9c41505d60d5a491c92316a52d7e2b4830e805b0d3c0168350954f08f42b2852107fa100c202880f069e0d44016800f05ee034c1848363154e0a1a4c5c34f06a217ac4c54b5d8a621c12491c52d0a62248c382872f16b72d6431a86da96b311b436d4b5787161482308c61104952d4627e84a308ba243a491c52512461cca5a4c6150f91259e2378a28924714b43978b4912ce1cac396882f0b32248c398496796a213fc0b8824b0f2618bc354881313e612a44b34b5588d225ba4b3c39f12cd2d4e292873296a31cd429685250e66248c3978b4f91a21cc2491c4ff12452d360168980969305ac04b8b48925313fc49482e8969713ec27f89769693051410785b8968f1d3c2a98742968b0b141714b43847a0a0a5a0c76508ea1d8a59fc2c9136d2cf623685370536153259dc5950a952ce62f8891890e3150411e8870966f1a7459ac7990ee52cce0a389de9663028c3de49b7817a26da571c44f15c526e63cc89b8965f14943c74b2d898a25ee10b897a9657149c3c74b298a762c9e1488a1a964b115441d4b2382a216b2590c4a70f1d2c7e25283b10ae9022613f808904f926464c8869c95832b041274b1d955e19ec04a824c902f02c414c88150ae6205c0bf818716370cfc0074b19893e2bc258bc4c508ae084c4bd4b1584362c4e0b58acc92f7129c4bd4b1187f2114c4ba4b0f88a62c361fc855112e92c2e16489f696130a944444b07846a0a2c12f4b0582d6093a581c23505160972439c54110e52c064ac854495ff0ae412e4afd89561e3a57dc19504d92be62928abf0a892b1e1178ac695ef0b0446c427380fa09ca458c227059222c257ac53b14352bce2498812858704f416145bd8a5a11442de883495e3214448ac7b510251e7e0b8879f122929b626286f10187085c061466d844e19b453640c38946030a332c18d0cc9030e536844f01852bbe17087b50b81218614b85b28bf30a943cd42758bf22182136c27509fe09b24f3c6130f261e743548862900f1544403828481cb14fc0d389e701ca09fa576c52f0de92bae35485070cd2103a574c50709fa09ba573c7a91002265444f858c95cb14ec14988688c97192c19647898abe089c3c44a5194a220ea571c4c514ed22e637388b90df92b863af8769093e1db256fc76311c323843884add8dfa086c36a4adb8dc2086c3aa4ad98aa2005256bc2fd08952b5637e88eb0df52b4e37c870d11c21d6a568cad115a61d6c22b875c95a7114c22e876295a31b8c373844f0dc92b3e398845d0e592b3604b813d0b712b2e17082a5137d271e14b89c6959315f4190857e958f0b4c4584ac58f0e1a943c5824c87870c2c1e14ac385d20b8c127824b04322464560c09f0cf5195e1798656957f1e342e04abd8582226255dc1750cf50dfe255816d06fd2ae60bf8260956f11342784ab58962108a559c245001d19062458640915b0d0c45640c78bb2031a558c2c90e1927de3e089f70c550aae146853b04b202b40538235001e069c202827f05560582557c16f02ca16aa556c4b1061d2aae3e2886681af0cec3ed89e5026229fc00480d6932b14c44ca4939831a24e2554c2270592270a553c13307ad274614d8a9280e714dc039499989722742151c2a31331260e19d881a8fbb101c4c1477d843a1f72299c5330ef903562a080d48c6b0a4431a455f8a56151219cc55f06712a961488a5490eb150443a487987fa21e2224c5370891260e1218982856f) (ReplayFast.packedGroup 6 0x16743b681e10e2e0b1448486b90d661e643528bd883c3180c3a6828b046a02c412e8bf10eda097c1e5853f02820ea4107858905ca0b04140827f019206a40d3800f005e0d5c4be865f0786078442f45898c5618b431988010d4a198c2c485750b820f842608493094e1d7c191876908c613ba312cbef0c070a2c11a843d81a22fb4531896882bf00c407287650a7e1ba437f815f068e0504448876d087a1c5c2ae82c5168a18ac40089110b1a1d3454783c7115510f611e83470a7e180c3a68a8f01a220443fb843d154d180e1e586ff0282273431687870542076e3bc86030f0e1804107816b178a1f2416589190456012c0ed443f955e1ab20afc0e502be1ba21d2c16b00a223620afc6250e810396018815f074a1b94072828b014e02b4058843f14b5039601883a50dca057c04786d50e361bac1ba86dd015e02a40078141075208fc0728ac50582220a38dc3a50daa00c4372853f02be023c1ba86dd015e02a40078141047e101448f86d90fee0cec5f043a582be0e9405887e6887f0344531800e874b057c04780310e3e202438d837506de15142268727015e05045a18981074a10fc37d4809847a1c6c1ba836f0a8a113439386f1074b050447883a5087f02a4057854101a2204419d800f06c60f1c4b280e5087e0b0440448f18ece22465578a4a8e3f1ddc0af808f0062150406887e7015e02a419d8981001e0d8c1e388910e3e2504315862d10021e1c2c687c50aba0934377471f85820b14072871e91231fdc20284010df61d6c557845f0d3a15123f3c3750e4d132e3ef894082bf1b6c0af823505162fb43bb415f82be132c1b7871911e21bd2265c15f01a215041ba872706760d8c38b8141078e157416287e705c5057e11e815f05162bfc5f6814106de0e961d28bfa82bf00c45e086f1047a0dd41b78545099622440af8bfc94971ab44f548918ef614fc11e872706761fdc1fe8b7287330e6434e471b8d2a1a9452589eb0e01057e068853f0e4e0cec39a815f0d5a28141a844cb8e920dd45ed873c82bf17fc3cc88908063057c3ab80310dc22f5c37b828b01621ce41b5842917ea1d12018c6e100621d145de871b0aba0b145eb86f714761a4c34e869510021e643528a7b0b1a162c5dd82e1079e0f442658759043217341d88820977b1b8422c823d17ae1bdc1458aff0eb215442a286930d3a1a5440087990d4a29ec3c78bbd0b992f5e51d8bb98d3a2abe3cc8615148100c63708459085203445fa828b00621bda520c2010ef32abc1168a408403082c5db82e317720ba20afc77902be08045eb4bd9841e1704172875f026a061c0bf80f30192003a5ebc429068e2fa25a1c719123e1bd2100c15f0ef210a45ed8bde82bf1de45fc80b102be2f9c374415f8ef22f5c2148bd902be0dbc36f8bfb0f1a28ea0afc23d0a82034419d8b43050208041b1815f05b60f5c5ffc5690a412f665fc808f0ef202c405780a917ae2ffc1b786df17b21bd25ffc23d0a82034419d8b43001e057c3fb4bf997f21cca5fecbfb02820e925fdc9eb0e9d292e34e86150f32292a5fccbd7047a2fb45618be097ef1eec4f5477997ae10a45fa8bef08522f5c3bc8bf58a822e1a5f9c2b904b52fc60a0880497df1d041b4874c97db15040688beb81ea01c607980710b752fa638b82c50e822504315880112222f6c3a64be782821bfc047891a874b1ab41ccc7991399047608e820b0b9a0e941cc89dd10412f5e5eb873297cb0c5c2d14be38c2a2c125efcbe114761a743cc8bde97c30dbc36f403194761a743cc85ff00612f7e0a08b4506de1c625eec6950d4a27aa5ebcbd715861b74214836f0dbe2f6e068854105fe2042561cbc11475292e0a082e305d20864561891902de292c5574031841e05ac4e6803103792246107816b139a2244018c13500612f660a0891a97af0a2c1ba86e90c4b2ea437f43df87be0b8a285c50b0c490a961528b448a9311d42a44bd5916e24b25c5c12517160b722f7c5a70bde065a5e9c96904bd2f4614782b9160616cc4b44bcf8ab2156c4fe4bcd8c7e09f2474c58b14f6132c47445858a02161421849338aba24ca5e5c2bd019208025e4c3af0b992bde2a080d115ee0a025e3c9b3106d080611e8b4304020a025e2c20f05c218ac31688010f0e1f143e441ff847a0ac413f815d83fe05725e1c21505d12f0634e879917652efe1028ad6977b0c641cf849d139a191c09b813f0ba12eee58182b9177524a61d7892897632ec412f4bbb91fa1c6a5dcc21912312ede09b813f0b5d2abe5578ac0976b028c582411d859a0472560cac104952ece10788f8863b0c745d94a638a7e298a5d9ca3d096e0bd40178878900b04a415c8717041e20144884bb180ae04940778027008d25a605380ad001d1e86183820b0f4225a25d7c8f7054b0a9441b407388ca01ca2a4c5930a91245e48b8940975b25d4255850713cd246e107891a814b15441d085710d5a185435188010496093c03f822b014a169c2d585c912320f3444c4bab8c5625025d4c20f02d6050405185b8974f097c0c08a7e974b0a34480854b08d2167a4ebc56113ad2e462028b90974714bc39b4ba188d2164c3d84b9f815602cc0074aed95da0f9629283e485070a3c0d281fb13020a0a5cec28f034a09f241ec2f310792e6e4c0800f034e09fa5ccc5310e292e5e297874a972b)))) (q (q (ReplayFast.packedGroup 6 0x245c38b88d90f92050440280b107960b242b288d90c5618cc3d486630fce20041ca880f002a163c3e283e108fe156c138826f018206443ef47e786a215fc2c0833d12e51f7e46d84cf060e19fc19385d08f57057c3bb47a582be00c4384836f0e25057e0af80310c511a363d4880104e2268c44c46298e0a0b243db873482bf057c36d435d8f4a15120afc033074600c41ae833b0e261bfc16480b102820d4440786290ebe057c3b2853d0806275c42f87170aba250431587a91002254c346415f828202c438982c908a6057a314c33b01620d444078561107a1fc4344853d0eca229c0afc20f0c52057c328c2b90e2d0d76018803307461c14164835d0b13234c5b9854486bb1c1416480df06ba0cec41e88d30a8a1bc4058835106a60ee45b8888d0e5e2dac29e887913ae05fc11d800e89c30ee45b843c397c21ba21aec2c9078628ec1ae869289431e4c35489ea892b117c2a243dd91221c521d1c6db065700c44728704864b11941fe8537110623ec25a8906806700cc36d42e792821f7c48241b593f227642c540338fce050433882c9006606d45fb8742836b050416483a311d21cd2019c727036a0b240a08a4b06561384378832507961ca40a082c904360b9c31885cf0c5618843d483cb11aa0a642a6844d079a0f241e380df115a1cbc50b872d092a242c38b83dd045e15743dc82a909d203f42508033018913861e583c7059206542e586fd0e960a6429c88ad12161c5c3d58940865705041648a4b0de2164c4d58539169506d63938589161a06d4192cb4f0ec506d60da83a30592050406f821b05ce18ac316862f0c66200432885fd0cc6163c2c683e109861384281855d0ab60cac19287170de20a6411b82b915fe096c0478163069606f400c86470b8a00ea586c2c90f86271631588d88b1306d4164859311a21c7c29c8bab0f86162238fc9ab0de106d61648141044e271438f81b50ffd242e2b282370572242c12d815b02ae148415882b50682042609581088ce300c438245cb8b9619c428288668ce3131422b88eb0b9619c42994ae993561c02555c7670a6e1c043b382990e352a9e1648a190d7222622e5c7e30d6a18742e5819508ae161447548e585922392404c6fb11a21bf235bc2fd10110e3616484c50b1e1ae435b861f0b960e32547c551074215c43568799041618542d78b1d014924262c989088fcf1f9c3994035806a01ba52dc7410dfe292e051899b8bf20b8a4bcc7b70e850e661cc854492e7222c2d04971842a0b9a346c2250a3e1a34138494f83e609ba1e1c3c31475239611388e486bf144c1af494385922362485c23712d22bfa3d5c7ab158d2426237851491ef0a6445c48f181461e6a474c7bb0b99234e485869c901314dc2328808917308dc57f48a7914e1cca441c447088205544b8435d8cde1ea40ca84590f862bec574835c883b10742be485f846e1fda404c3fd12e6111c005815511a51f2631587c38f52200455543c388b20b241e1479f830e05fc007461b85920b1438143c38d3a17fc34988010cde1ea40ca886715f614cc11987c5099a0f3406285d50bb225fc2198219127d057e0ca82e70c3618bc11285fd12860982072ca7f005e0d4a018c03107861dbc0728aa505fe057c5a5872a8edf08d414786f90906197a37cc0410162097c0bd8183163629fa32fc0b104be2a843b7459d830611c412f80ad0f9d120e05380c901e90f0e01880e5154a00c414780e50a76286c2a684750e5a1cbc5368730875305dc12742af89822b5a072c0e50e6600c43bd81a50a7e0a3c06882b7173a17a4447800e8187131406140e58e6603942a0877a81cb00c414782ff01ca1dec39941e1875e2abc35685cc828f08a45e3411d82e22eb2018c72b006214ec149811d1202152c0a38ba50b3e11bc480844d0e6a154439686db14261cba0a3c031023a051c0dcc53b052608d4058894f15fe097c1ab8351005e0cfc0078155150a09fc16e8b8b00b2011c07c4147806204740f0860316950476018853b05260ea43d9854d0372167c234846f0db614ec149854d089a047437d8701161a1be208ec2ff130a0abc38b855d058a08a40a389090d721acc3cc86150c4e1a9415387c30ec2204c241811c828f08a4162855d0e9e1d243a3879f02e212a441b82a50c1a051c40088e911310abe29d829307860f2c2ce8171047a0afc0a0871f058209fc14081ff0192159c4cd82ae8b3b22443b043c385fe261432f41b98db61bc40188293075216741e18a170f66164c0dc8717058a1f243a3874b02e22eba0dcc031075216741e18b4f006216741498a170a761ca41e5823d04361cb40b8814105d21c7c31782c10bfa09fc0c681b887870f0c37847c992121ae43cc861511ee22e441b471f85c618ac31688010f0e1f1412543c38f66164c29d82930a9a1ca4226872f07861cc22cec29313aa2f6a1d4c031052616741d4853b0e37152c4f7859e8cbf22443a7462591221d0a2cec03103c307845a543a98db600c414983a90a7615345a5853b052603445c743a983c20ea439e858986d21d221d4c53b0526152c2a686f1089a15ac1d4836914de0f0e262821b155e1a2c35c84e309ce20e44bc832b06262f3a1d4cba90e6d078617f815f8a760a4c072c0d1112900c6395803101ca1d94374815f046a0a2c301874d0c4a02c412f825d17e2) (ReplayFast.packedGroup 6 0x173435186ad0f5220043cc86150b1a23ac14283cd0d9a1aec55286bf0f3610ec44440518a3a004c2b580510d8a1754537873f0e72051404b891b0dba1e9c55487068bab014439c80130d8a14742ea821705922b34383817702d614ec39d8b270db917564a0862d0f0e025c0a2821712361b742ea879b0e0d17564a0862d0f0e2a94126873d098a20ca028c51d0026169c2b586c90baa29d43aa809d027a0144164870b0f4e246c3704051813a014432f431d92a20c7451e4051841e05ac02882de8bab027410b813d0baa2b3448d82c902ee1b843858b290ea119964a482c50f26198e31787728cbf1b8423a87a70e1626dc4b787448c53237c55d885a8bb3004c2d386c90a3a175609e8a4b05c61c2c315862d10021e1c46f885b0a0a23ac3a98aa502d61b822d3c37700261b0a2bcc53f034a1fca28ec0130a3a1b443ab83770e811476009851d116a1ce228ec01306f622d4362443b803e18f403e843a88ff11b4202877484eb09d4433443b85c20b8c31b806b085f07ac5914375895627a21adc55105921ea440083750c7a0d6c44c442d8a3a097a1efc6a30b8101be2a8806e86eb089c16487a9100219dc458842d0b150d7e30686a30f360d242e64327826e0ce2131c4c50cde2004217401380261caa0ebc23b014e097a0e4c1810082074c0e782070cc9053e44e82f48263085c47a40e7867a274a065c1830ae5027e131880d0b661e0200aca39064e2092009c0310c52004c0148015013e0a6c37880b10182144c28f888114360d44072857904c50306058865f067e045204fc09f002602c401482951172032c018870505921dec060874c81970a54058833b06a20ee406581310cc6075c289823906be0d8c00780e70302053c0e482ff0876074a0ebc2950cbd04c609383d6822b097c0c18ba681970a5405880f901e6010437c80cb0fdd027e3788015802600a4018801505362cf442680930e0a0b244a0862b10021ca439788390e61024e0eb833b0a7226744088a1b02620f5c18483b91511005633882c90126027c3a683cb0029027e3bd809380260cec33882c9028225043ff862d0f0e22243cd8151011e024c04f835107720b244a0862b0f52265405b801306760d6406f85a70baa1a3c08a80c4867317242d78a43158109ae14d853906e9004e13580310e0e0b24009897884d709ac009867105920f7c5a58029053614e419c85510742173435188010a9a11b423a859f13562b5219cc53905360ce457443df8f4a19c21bac9ab06731534193c4750b3d053e07c8a4d00ee053a135c013006211fc16483750f6e1db2124c6a30d5a20043cc83df113101be1138366802700a43388013053601bc164884d0e7e295439e824904d61f7a124c06f0052004c14d884d0e7e295439e84c503ae19c416482490de509ae15c82e70e2d09264a0862b0f5220044ca858f107202dc1e383610e6d075e5c0824880df004c014829b0ce20b240378369109a29540a08a4b0de20ae438b855d03ae14e42a68a1b0e621cbc226872d098a076610b84a30d01075e3a588030e9107562518a2280df19c4164801300520a6c0a08a4b0de221842d2800f015a224a009c7270ce21eac164802901be1f7c15c8717028215741178917128218ac31887a90c42200419c87b905521fec49e80fd03aa075c0ec80c50baa176413585a70866013c1938013042a01ba3d5c67105920dd43d547df852a1f262d9896904c6097411d87828f8b0a540c1825a8f8720dc35789108f57050452d47a591e20b243c9862f12811dd60d084468e370a540208aa103a6072452e835e8cc70d0c065868e8c670a5415c82370b662bfc55085cb814e003a23fc3750e250f8610d8b1887bb2364494862c871b0b241c6402980521caa1c6c5cb07190e9e469854486cb14e42a982ff133a0d940988a2a8657039412f4245848a14820edc2fd0889057e4d1858c806b147c19f80338f3e097a014c03100661b5c16480290f6e1baa019c02902be00cc01880350e0a0b240ed89430c561edc3a78aab07961f0a0edc0310e0a0b2419d853911b218ac23f87b7155502fe29b871a806b00a401883dd059200c401483dd044e238c4a04029806200d436b82c90066057c01486df017e1b543ba80c1922e1c5a05fc3cb0dae0b2400ac14112821ffc315862d0c661ea440087870cc6265400a858f017e03042ac855b03e622243cd8151003e16ac2d68643074e0c9c1f04029899600a436a40358656057c019803103b600d438b861b122e1ca2024c22f10ce1ea431588fc806b1dd437a86ed07960b244a0862b0c6218cc0a087a910021f0c33187c5002a163c404826f04e215642ad84c90436063c05f80c111b60f841d389f90c8616ac02480348eeb02c447b41db91ca076a084c2b102120ad20edc32b00621c241e58775028227343168787058a076a3bac70907962f12195c15f00660cac265c539067602c414c89ab0aa60d4c2bc8263101a097401787ee86570cac378447f8f521f0c44f8afa81e30b245734029859214e419d814105c618ac31687a90f0e26543cd80b7011e0d8c2a98353070a0f5c02b812701e200a402343a3880a0e8a1e1cb6f001d0e8e12187f682bf00c40af83a307861c4c3b6874d0592132c56c43c38eea0b241b787b70e9d0e8e0af83c30f4a0b240af83a300661eac3a686ff0796)) (q (ReplayFast.packedGroup 6 0x1cc4382872d04360e361648aca843326fc30687a9116206441648acb0b1a162c10c811f11b906d625080110b2a0f741c6882f036a11e428ec73109cb21f439744798b2a1c4438786ed12060a644d587170a9e143420ec5b5057210720dac6cf036a1afa1c6c3dd094200442ca86c3071a14dc38f438d88f2211414c86fd0dda0e3437d43dd894200442ca853b0f6623ba008c73500221b6a1e6c30b13310eae2cc87b280230784008439b95ce1832008c0110db508c605e82c90aa22bbc2e0851d042a1a8c2d787a90be214d41368231033103860f983068023038400882ab82760c02008c01102e712842cc88ed0de1038600883dd09421664164817308de0aac29d87b101c2281a155c6bf0dda070614c8a1482e70b24250870502e61a9c35e8293171905ce250853b02e61af414987a482e714ec146867082a704e40b940c792ae2552008c0110e69017e380829905820b2438a81c10555004639880110db500f615381530331004640687f10942031c35d8011007a154405183af06ce1f4c4748ac50a1208ac11686ad0d5204fc09b862d0c2a194c170824f0696083401185ac807b14dc2a186d505321d62008c5510a6e0b0416282c90e2e1b5c149823d050209fc06680c90352069c007805d0f9a004402f803d123203e405686d50cf60d9a063c0c704360ca617088390c590c0e29b846507fa251448341bb893e15b435685ff028724fc01d81ba818f031c09dc2c90e09031e0f080c7051a038614986bc818f0b1416087f109421bc429b8717047a09fc36182ab142e176412c80268073050c4ae80390c5e177c2fe892101c1005e4758b350d71000610b82cd05960274262855100020c0c1d584a5158a04ec1b686b306520f344964001859a0b2c2dc809d09ca050c174862d0c5e1a9433b8ac50bbe27ec0008017073616c41b680c701c1139616682cb0b7213142a889190ba2193c2ee89fd092e27ec35585cf065a13922eec09d073615c435686a90c2a194c46f85dd1103008c33d487b8aa2256c164885117260b8c2b889fb043a04e4512486185920c02426c6b310731a9406c482b822e10ea33bc6a513f619da3f2cad10fc9203e40687348fd7115c3f5480d8aa2244c404c7b50fa52016226897a90072ce40cb47ff9796003a3f8c72f0e6a1cc458b86da8fcf086c47947e594261d72022c9f500891f7e0c18608804f06a40d387cd0316009c07c46098b2e18223eac5cf0fa1199e3ba851315421ca419b87050e6a1cb43aa83f90aba24dc4824025830611cc50d8667004a2a5a333c18308e6199a3e8c2171381071e29d81c68f57165c23884b70f2e10823d2c54d0a96166423c47818e5e2a94399477b8e5e285c399438f8aca217c084838f05691dd659d87348eb31ba45ac854c8eaf14ec59d8a170ecd0aae47f82ab12d51d5638b82b90b4a16cc007475386d61ca22c8c2b90b2215f41db888a8e8b04fc4b84723846a15040688bed0bd225a237cc409107e1f52364c2ff117e1ca22cec4010b391b1e2538a228c1312dc3cb86088d4f166423487b08ce316642a546679546286a0e0c2350a761fe413f89ab019224040aa85990382003c0568187004e03e43e681a908f1197e36086d311720ae42b282b30c8f00ac15880850efd17662ec87168c830a0406886df0c8a003a312c53f10f517662d2823704ba096c015853b04fe055400745d5827a267a2e2c7a910022b1c49c858a8b6f05fc2db45b5846e2fca2d3c2c90e2914760f581ed0fc913de2a884f709f21304249851d0b150d0e1a180d306c51476333856c8943169c39543cd8d4e0f4a1c3c97f10550da638b853b046a0a343fc827f05722bfc12d808302aa07c6015800e836b0e343664167846a0a3412e40a5856615f42bf8ac9070e1904187409183e210c2028c5c50c9d00fe009851d00a200fc36287390e86024416487070a76029431286dd052205dc50d873a814b1b1439c874301220b2438382c50e2e08f429d86250dba0a4454684a105921c1c16086c50136246402f805d11821c8a048c5510f8227dc315862d079220043c386a50b16204c2e684810632191c321809b02ce05d42da867b0122270a01fc0510a3a06d401f80a50eb20c04164870b0a760da40b586e1052205dc50d875087431a9424e867686d3216c3c986a917910c0609e8249875e23a2052c51d00a206d41bb803f80261b2436986cf06d21b1c29c824905820b2416682cb0d7e0c0423a8291150e19141b486c7047a2a3414088c101a60174425800f00be00fc3e880a486030e842e686ad0f321aec4ee85d484930e8412485cc836b014428e80130bb21c5c2ae82c5079a24d44a48377028604e430687930eb2200435483011276256c1cd81b48bb3014428e85d905820b2416682cb0ce2197c26d859f0eb21c2c29d823d0df2282c1488a090ea209fc3a9849f031a131453288128df3136c3708adb0b7205940b786f910261ab43cc861512ba283a37cc09d094a125c33b862d12ba283c4108793073629c233bc787158a09341cd89468b73154404e885b0b721e4c0a186a90b9a256c4fd8a248ce3147402885d905820b2416682cb06ee197e26d859f00261b2436986bf074208f42e686ad0f32197c35d8b330bab1754052465f8a76282c1488a090d9609fc366818d14cd17560b78a8e879b1b2436985510742) (q (ReplayFast.packedGroup 6 0xb243b5811b013a04220b4c025023602740008017002215440b4870505921e6c4db860d0f2623543d488010c5e1aa4458858b10f6063426087f30ec505a600081d90021046e01280010022005c0ec811b059205cc14b816882e7076408d82c9142e0c043b3411b8e1e1bb414b8a16804b000400b8011004a1b4c08d8766804b0d1c008801700020b7c0378b2902f205cc01242df96521c3c35f811b8536285a000c017002212841a384290002166408d8609096e1eac0c2879705e9046e25080170002259c00885990f4e274408d82df06da0b241c089b70e9d0e0608d84a1000200444e885990f4e0b7c430836d8022046c250800113a216643d382df002212840008599002e1e9c4b3836c8003046c008801708e612840008595135e282c1af8381013a0f74164879b136e1e4c331874a87bb128400b811b000200442ca8a0b08e60d7c1c089af06db0db43844381868e1b3c35f82c910ee04221afc29b108900061af811b09421cc41ed80010e690d7e08d80110702046c008801706be1dac03782b486bf004400b811b07ba10741af8734883b2bd438243dd95ea04ea1e6c2c90aa223ac357879a87030a6c14882df85be1b4a1afc55111d620041af42b595ea1c4208dc4290022005c239840909420d1c08d84db0b3206d415a894b0f561e5c44e82f5879a0bd215ac4a10022005c08d81b50e02274435e85990f4e0ad20dac5991059046e008801708e6128408d89af0e520db40da42ab8b2a20b20dac47302e6211208dc011002e11cc594811b0a72153414b8173056a1c0208dc011002e2ca40da836d023506d62148b29068e05cc0da82c905561c0437e8551109a2b52155c347004906d60b980250dd905a6180870082371d3c3a587090aa20b2447586b90d661e64352887a802f1cb42508017002205a423a89af0b2a1e9c4e881b5023505a608d8017002212840b481d9055626bc236872e8557004410681b5836a1b0a108c749167e1c3a106c29b04210766552872e82d3005c08d81690e620764382416987f212842ca80110a760a443d988250e521cc4361833702d21c5c2ae838082d308f40b4820c83b30b24106411b8942005c008811b0de21654155411b8942005c008811b03b211d44d7836d0e510766250859500220764412839b852e1bc20ecc39b0e521c1439882c9098a113c0ec85050a6a1f5430e41d9859207621cdc011052212842ca88308237128400b8595002205cc4128a93023505ce14d839a823712840088017023615ac38282c902e50e6e14b86bc82e71b0c37887310536199a08dc5950f661b0a00bc72d0e6a046c00b8172836b1c1459f8728802f005c0da438785920e6c3cd4381845226cc4a443278f522004136858b031a130422442ab938e1cba118c4ab046204e44f441e988ea16643d881e90df505ce08d8173055606d215ac8610dd907a62cc8a08836b128400889d10d85005e2a88a010f261aa43e94001802e0b24000416985820b2c166827f031a232c33a87990c2a05a208dc11b0e6105e635e8b3d0df5046e0da811b0e59005e2a8801682371cd415a81e9093e154400888130d461ab440087990c2a0c9c2c5889905c6132408d8179154a1bc4382822711bd0c9e16482cb059a05e4552870482f31bec0b4c85b11be05e40b4867b141e054c4ef41e983d2004215ac011056a0a6c14886d30d7a0b7e03786be856b004415a870114aa030c3b3420d81460b7c32a86b911d6141428185590ab609343c9862f05c20b8c10e820d026e208417683ad06950b7e3cc861505c20b8c10e820d064d0ad600881e90022084652a872e83d306cc0a8c4c5093e15444098a0315c61a8c10e820d0cde2004465858b02a20b2440140d9842e1fa406c41b580220a5c52a87310e5e1cd4396821715c5062e3b38af10e1d02e605c84e4821317e43b9401180221b6a01bc5950aca0ae42bf857d15920edc01b40518b2a1b2c3ae875b0f6621f4386404d82da083c162845d09462364316862f0c6218042fe85cf042207a40de84e9009a0c5401d8051065900de25f848b046e0ad40848009001a021454a4011836a04f40da8011013a246a008c4a1002200dc3788595068e02e4417872f0e6221f410d88f50e0a1c5c3d8828d0aca107205cc59508f100de0da84a10022165401b86f107ba1c5c162859507ba02e438b40bb921a00ac0aa818a8173165409e820f05be18ac3d488ed0e0a08bc43388d10e5d00de378873104361cb456781b5094200442ca83db0b221c1416488510c5618b431786310f52188440085e70bfa173c01b83870e2e157411780bb158e1ee42c685350552063c05c83810cb50e1e10d83db0aca0ae42bf857d072a124c09e809909d2044c0318315070e192a2c8c4a1002209d62ca88ec814b0b0430d8565046e02920dac4a1002216541a381b504ea091c27286c30f662344382872d0e5e0b242a7c8b30d3e26fa272c59508de12dc4b3879705fa108c210802f05ea0c2c1df8999112e1adc5c8818884eb06d425080110b2a0d1c361827508de12dc2a38797139509d600888d10e5e12842ca84e505921bc439689ab0a1a083c0b685fb04ea124c11786510af913962ca87b30e0911e623784b712ce1ec43cb86b7146e108a1eec5650b2106d625080110b2a06d41ee882f0d861ecc56f84e50e090f762ca86c30f66) (ReplayFast.packedGroup 6 0xd8a0bcc873058205e20e3c0030a621c1436180030a5e14b40e386c30532000c297852d08fe285c040821b046a14bc160858710e61d3c3a3845d14ed11fe11a8299170a21cc160808085bf148c59d872901a211fc30182fe85af0f9437f86ed04d71b54134caa50df5071e0e38aa50c061b7a0e3cb850dca071c13541439256180c3b2408184361cbc27d808105ca18b435287d30e69020609a872901a2298c0798a5f0b95000e26d80030b4a05cc0a185ad0b2218ac3d4862110020dac16f8717045e15743dc893b007a0b5c2fa826905520204062403d845e157401e8ac68b5b05cc26d8003043611844ac883a8b4b136c00b85910c5a18bc3c387f502e615140a185a511e21bc22d2c45b08c208dc15c86c30e5a1f1436d414382861c1217dc6330dd9050e36184db02860bec2c8862b0c5a20043c385a50e2e24c43c045a586d61c5c2d28b310de1169625f87288b23136c001877285f7136c0018591042e0b8431787f505f5164626d81430006000438b86e904360b8431687871662136c0a187170aba000c3f386c309420f6c00086ff05161dec026875e8b0b084c3f545798a622a9a2adc3e5100d07ee29f81fa850714fc1414559852627520e4c29503910c9e29883268a070f9457340f187ca03c20c0c1810e3504be0978bb0828f0f940a344e587ca286225fc28b0e45098e296826286b714bc1ad40c1852a0302245c53f1735120e29f8b7c8507119c141447f8a82225223cc3e50d4111de1628916889f13ec2c2444985262bd220ec28b09050e3e14a8aa087030f9431e436d87ca18da1afc3e511450d0e2a0834284f714dc23f42238366229a0ddc53f1721050e1af844d0006005c00084a102861b0c1c0845506da028c14787730c5a06ec3c382db05b2093c02e87cd02c6010c111827b01ed0db614784a106d606ec16d82d900ba1f3402180f701a22f4437a414380020db40a186e904360b843168787176a1bfc15c838e86db1b4423086ba86bf005c001835f06da00041948381851e10743e48380883b0ae41c0c6ff014603663b982170c5618b44008787049e09340bb850510661d7c47580d886db005c1c08001042e0db4170862f0fea15141c7cb03015a0a2c2d285b5047a1ba44b4879f0efe056c3af838f0fd60f7629f876487030ae41b6c001042e0b8431787f50a8a1ba437f80a307490d7e00086d106532cdc2a24095812a08b4126400382760b1438b817300061b0c160823d06520a3c438862506da1a743cc819b05821b0c147862506da1a4c051869d0c2a0934115866f03660b2c16489190be2065c1af80a3049a141c1b584770e910db62a2835f86d611543a4432985f61a743cc819b01461854126822d0456093c16682cb02ea16b217dc5450287118436d400382e60b1400b800305f61b04377828f0e46050a17dc2c505820bec4388bd106d61bd217dc23d0d7a0a2417d400382e60b1400186ef058a0b0417ac6c1046a0a2c439814386d61c62001c1730582005c00182010daa2b7423085450d3a1e640a1813f1399050e16080031232080436a823d06d6170c23085450d3a17fc37a80d10a820a1c0c68142840308f42b282b905162c0c15885a50b6a02b43bf40038d7611842a2869b0b9e1a742ff879904360b2c164820105d2170c2f8813f05ea000a17dc56b0cbe16d217ac2cd0596171c324821b09420f6c262821d89c6139c189832c83370874063c13f05d100ee56088810499006e30a85a915820934087801b0cf5000e063803b0006066c49f4017802e1cd216fc4550a8a1a4c34e82630f320bec1718b930c462eda105c5510d2620042c5869d0f3212841ed836b05c207b43584017802e1cc206cc765098215e200bc0d9002e082a108c2170651082e2a887d3166a1ab200bc01702e60b2416282c10aa21f4c35487f50a8a115438b870503770dac1a3823d10ca1b0c147887104fe06943a4417380021cca00bc001002e05cc375876d0ed611845dc854482e7005c0f086da82131544590401782121bac3b5801700021db423089910a89005e00081090eda1bac3b584610a8a1a743cc821b0e02005c36982e100021db43b382c1058a0b243928715046e0a2c29f828101a205a61b5874e8213042437385510fa600043b486a90fea046e5b585448213000408d8109101a046e36d8551002e086c08d816900021bfc368876502e615440bcc80905c105ce16082c505921c5c38982370a7e0a2c140827f0192069c3cf8bd28237154400b811b02d3258c451411b80021bfc3af8ae10eca1174368821b0aa20f84409881f0e261ab429f823505161e6417082e9058201b413f8919031a0ebc2e181ba82130de437440178002166c25080170dd61db43b58457043628ec26286930d3a1a6c40087990b9e139c27183230626273409b813f026a082c4ec892d078e0fca00bc0010aa2005c2628001162e1ba422a897a813b2b4459640258a8221a200bc6e70ed2258c51d4011898a29dc10d81508003128400b80250b3220bc084809d002212840128599002e1e9c4b38001042104262508011002e00940da85990002046a04ec4a10022005c012859913a2000404e40258002004400b8473094200942ca89af06be282c0848169105e08420b4c2ab0b2a046e41786fa8213165404ec82f0d9900960b48011004a00043b38aa50e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x144c288832a80c31b0c01880b1004e018403a8711032a083c02482e10e4218ac31782370f5217f412f8afb02c602dc45781b680eb154410d84570d8d0186058861b059208dc388825f0436115c2628ae30e1a129c3cf84e30fae2a043414031848e00be02a8726804f091c02a802f0d86009c3a0876f0dd1009e361802f048e015401380310ede1bac13a81b8806314ec36e8743154a2cec39e852d0061009e11a853b048e0154361802f0ad6154403080b10f66205412f8bed102e1dbc22681630dc6026433986e70b3e15bc02f86a90dca19a420782fd07ee009c450897a80c31b74552873d0a5a004c4e884490e7e1cec02fc52d02a100be11a824700aa06cc03086c300be1d043b680b104ba097c45c81290e2e157403a81130eca180c4958013077a1f5c1ab87710f3e00bc013848b150a2efc16e4075841e02c42968013077a039c0e687d70f3e1d7c22981d500e31da42cb888b0af5017e36180610366091c02a853b00e2017c59d802903721cf43018ba280bf091c02a80610d8601c411a853b03661d0c04c876701621ecc40a88170ed6156412f859f089a1d8410d8b9505fa039402f80270a36128c22584c10fa21a04341850100a6243a038c53b0a5a004c1d58b3b0e861dac40b85850ec1018e0ad8b9e80c306cc12380550ad60444361811300c6136c04c87410eca018403a802880c308d4058825f0eca044c301874d125601c410781630eca044c2a881b30ebe009c25585c106fe09fc35186ad058220043cc860b0b16226417281e703de121c1e8806111b902661d58029174a0262089c53b07b9018e36181110ad606cc03180290b3e152c0a140758c0624aa031c6c3022208d4123805500c601d43a080b100e2097a03aca17102e1cf2031c2350d8604442a881b3048e015403a87690e821d943af821b0162117412f8bed12ea17041bf897b12da009c3a6892b07f61a8c18a8063099209fc40088b7157901d611a85510366240422687270162097c5f680750eba1d6c3a3821b0a5e039417e851b004e129c13f844b058213043404075846a02c45f6825f04ba15442b581b30226039417e851b067a009c15e827f150a112c16082d900ba0f6426087cd01f201d41f783950ae21a8c35488010cd2162c5a88b96822706cc3d241118aa206cc11a824700aa14b4361801302220eac3a080b104be058c08f851106a60d44175802f072a05cc089875e82e7114c1fc84130bda15c208fc2350162097c588875f00e31e7c06480710839044636181b3046a091c02a81110a761da43a08457098a086c0588a7704be1d7c0c381138f3e032454d841c82231b0c214856b036608d412380550222044c12e825f02fe061c3ff4113885215440d98b170fc904460588b170e7d043e2a882350a4a0d1c3e986a30d520dac43288010fea1514226872f021e2fb4394410f846a029c05686410582162c2608965001d03fe07f8734820302b40c3825e81ff1b0c2a887d30d5a0dac3cc823501fe10f439440ff95ee1d22050c0550d86028406c40fd88a21cb206cc36b0e5212fc36d40a194761a743cc823501b2154405040d9846a28ec34a86a50fa61a743cc80a191b20b044398168810311442558b2a80ab05cc296853100aa1bfc368892b0eca180c389405582e614c429685230006015435e86fd0dda1bec14989ee80ab05cc298805505320a3435f405582e614c4297852d0006020402a809908d2240204cc52317062e144d58599170d015611a86cf0e9610f43b1403d812a18ac3a282e305c204dc10485d100aa198433f85f501321ae430f8627007902662c5858d099e0c14243848507a61fec19b850a812b08bc3d4862110022b1c3fd858b03e6121c01e84cf0bee19fa027c22f000623f4315862d0f52188440085e70f722b1c16787fb0552162c2c6811f031e121c07e80ff099e0c1c33c867f075a013c2d585d1014204fc089401d8aa212841ed800304920ebc3e98137027e1a8c35686a910021e642d486530b16163442881ed086601542e4865d0bca19f42678305090a0f4c19b87d9046625fc08080a10696007408840818a461c4c49189ef0e21000e04080950006199438b408181021bc204ac00306f20b5c0018099010209a41f2800104b618b43c3879b0e26036404082d704d2000c12d862d0f0e179c15082cd012a026409e86290bc62464025810f02260e7408042698dfe0004296853104d21bb212dc25b00050b5e00183790006020404c813d05ae00041f286f085af1bfc48d86e884b704f4405408585121892015c2b9046e0acc144825b04ba16cc0158085001d071e16082c506d102060018379010105e6160861b056608dc2b282b90b6a191c45c408181022d740b9408181021ccc1bc80028103000c040853b051a2cec46b408189b6005c1f2852d0a6214940bc86ff0dda1bec0408aa50da905e626d80170a4a14c40bc892309fe1c4c04086d708da0a5c51c417989b6005c292873301022d6c26d80170a5a1cba040c80f0007000c1f286f1000614c438286c300061494296814300061b0c14580810a5e0b7a040c6c300061494298852f0a5a0f94291817912561bfc3b2871301a208d4145898710e6069416080810dd105e636180030a4a14c429683e509f6148c0e387010dda1bec57682d70526034410d81790a3e260405f854b14c2) (ReplayFast.packedGroup 6 0x16543ab8a170dca01543b1821105820b1438b8151057e07fa04ec0270d8600bc00886f107ca004c04e8595077a1ecc02886db01ce2382028c59500a1039e262821b10fa115c48187170aca18e43ca8493097a12d4271830f0d16039c30a89fe813b1cd401386c3005e004437880eb031e0f94009853b052601942a6809d0dcd03ae01386c3005e0044378817900aa03aa0dbc35b01e103ae1f28013162e238403285110b3228541a880eb07e20f1c2bc870482f31bc41f280130a760a4c032854d013a1cc20a8c5170ace15a4085cb71069d02762268b2c80c3154416488510c5618bc40085fd0b161304578849309ba0c0a028c0650a1a2542008c02f004e1b0c37883e500260044030876100a21b8c14d811280a3018401386c3005e1bc41f2801300221d842ca87b315621c341de80510eb614dc4688b3b0eba2b3c10d82850c5618c43d485cf06da063404e85610ac6073418780eb10fd02761de87951316124c28d833b055e138a028c0270d8600bc378806107ca004c00887610b2a1ecc3868227156210a443e88b300a218643c385d3013a1c5c2ae82a9116618643c3822702d61ebc085824e813b15943ca84b302d62534127808f01cd018600880270d8600bc37883e50026027414d8b3d02261d9c030871507ca004c4e8866d0ed5044e2ca83bd02f22cea030c3e50026274459e829b0a762cec0308766813b009c36186f10022027408981510dd61b5c37282c911a21b9c4548b090ee505460a883e500261cc42cc88cf0e5d054610d838d0e09044e1f280130f66165439a409d8022009c361802f0de20f9400983f9013a044c0a886e70dd61b5c2cc83bd036e29141de85990a1a15842b181cd0a960c3c0758988828f051c19a85be836f0ef42b288a90f2a222424984bb0966184c187879d067a28c420a415187f20f94009817108a606dc0dc859908a605c41fc854f0e2a05441de87170b7e157419a814682a31c541de856502a106e62a78710836f0b2430d87110e2a15942cc83bd02a31e542df84bb09660cf41874113804e29b204ec3e500261ecc2ca859900c3030c3b54011804e1b0c37883e50026154400881b3167a274404e875b0eba044c3868061079a23ac35c87990c2a187c171888910560e02089cb3d0eb60f9400989d10eba13144028634813b009c36186f10022027410686c2813b0f9400989d1036605443984011804e1b0c01786f107ca004c00886e3013a1d6c08981730eb9044e10d81130e1a2ac42bc807510a22bc42ad87470c5a120425283cf035f1e1c0d741138a6e0f9400982930ab21d1c089855b050a130c315862d10021e1c352889910260f3c25281af8ef2190a089c2c1058a06bc38b409d8dc610a456987b30b3202743ae4011804e1b0c01786f107ca004c00881b70b32233c3d986e502261c3a0dbc6db0de20f94009817100521d8c08985370e220a4c56781b702e200a42a883e5155e1ab435c8813073e162c25489f30f4106de16082c50e4206be11e828104fe033406481a70352003c3e6805d015e2b92008c0270d8600bc37883e5002600442cc87b3161e063e36b82c900ea1b7c1ad860d0c561a8c3cd82e3021a173202ac55100a9004621486f10aa20f94568801116221b9a0bcc5110a1a262a0b9c599119d00be0a1802e82b71a94579860682870f94094c0010e4d044e2a882c907ca26fc1f084e50c1a1ab435c87a913e608641c041118676260c29c89af17022792078c2270aa2183435188891422204c0b18b6080eb14e42a8833b00ea03c41ca8a6a80eb15441f2833b0aa6023c1c34071883212f425a87e1061d01962cc881c80ab0e5421f85708053154422e8977093e141c2aa4027804e00a4399404d83be1f742488203035d00d6175845d02da128c1d988d880530a643614027848e015401386c300521d0438980b10a62004c1ed80350eda0ef445c80e70fae0d440e687170a3e2a0c12f86e90f3e1d7c0268070806b1b0c123805500521d0401387130a620b2405880350dd2032c00980b10dd22a0c1a883950aa21d7c0ad80f90ae204d41f583e90d461ab440087990b160b94260820700ca1da427b84f5089a11ac5a0849307f227b2032c551133d00d6361824700aa00a43a080b10aa2009c3898531059200d43af85730f3e0cfc3eb88d906a60e54315862d083e1ea440086a50b161e2c260886704de1a343b2818d03b500d601480270e2600c6164811080531b0c0138031005200d403280130a62248c59e86d680cb02c409480650dd500d62b580350226004a01ac0b100ea00d4373806582f205ca01ac0b10aa2050c50b806502f21b9450e803482f3286c0c18a96806b02c401a8351072a27c2032c61b059208dc03286d6828701840a180b102e72a0c1a8815b01f20fac4d585130181056e0208a7e8287050c37285370eb1050e03a80b10aa2017c47586e30d662a0c3528351072a22942ba406185922ac436b805f167a1c3a014c6c30062009c0d98061028600a427f84cb1731050e058807502521c543b5887d0ece14dc3ba41299676144440d411f82f2169a030c1b30d86009c2b580610052044e05f892280c31b0c01880b1004e01d40308113142e1c3c3b182c90ae6086c0c3817f05c2003c253862d15021f5a089c075027602643ae8111841e2bba04cc13b042101d605881c10ce2)) (q (ReplayFast.packedGroup 6 0x39c3158926816f08bc4b386df105214d2030c2c50aa202dc29b846507fa05cc030871104072714073c5310b89018610d80610e0902de16282ff1246039c101870f0ec608bc10d88510c561ea43dc8535016e03ac46a88108407240c39840e792ce039a0ffc099005214ec0328717058a083204cc1c1005200440ff809902e6259c36d80e78e0a1cbc164820f10a218ac3d48afb017a1ca204cc20301321b9c07386d6813314dc23283fd0aa2026438882c90a62083c170862b0f52200444c858b078e1304220844305fa063419d8a2704d9018629880608407154449182030dce1b9436b84c50592162c4dc86b884071cc40c5c21b094e2c5c0c541ff838200a429d8065047a07fc36a86fd0462096c101846507fa148419d808b85fa09dc045425b8ace15a45488150846314ec03286fd142e080e58b86fa83ff14ec032828d1202285c226820303fd0836108873083ff07fc37342038e5e2c5c39841ff965a1b920e0c1c10022235c39341c1805200440a181ff041a080c0da89670381080e10c872683ff080c0ff82310dba1b5400081d5043108c61188967049313fc094423184321c1c39f821b0a6221f4030873c8433000c00085310e2107fe0ff830104321b720ffc59908de259c0ff421986021544379873f051a1f9c50b873c84070b2410187070dda000c00081d50e2108362398291154a28e45c28128840714ec03281ba83ff1ec40e0c6f315da00020a3c097123d0456164805f827a025c4cd402980521cd2018c3f9028d00a639681c1022a00c403a870503820454018802900be079c5ad82fe83db170410a86ad0b5e185404d411d82e20382014c0290239045608a872c83b30cfc53f41158062004408a87290e0a0b245194115802207a402fc53b022a1b6c55282910e5e19c402f873082bf204c57589e6822b1cb40188115023b22443954115806200a60b880290aa21cc40b98b650239038609e80971239035e40087a90aba057c3dc40318e6a00c439640b3805a29ca018c5510382004406f80310166045419d853901ae0bfc21481d9017e07b45c082970a8e1bb437b859f059214c40a284db13ee1f044f483c7079218ac254849b0d1e1ea440080b70b16038413641ed8dc21b5c0a2837483b3037c06b82ff054607641cd8a5483b31b5c339813d13d10456059803100220bf408a81ed03e6076414b80bf0e5d07ce27f86e10dbe1b5c1e58b0a83db15440f681f30dea1bb437d82c9017a05cc19386fd0d4622120f9c4ff052e29543a482310e1d07b627f86df04621b5a08ac011022a07a60ff872883b31bd41b886f6822b017c36d86f10e620a5c54940b38062070400880b30db61bc40ec87290022037c21481ed03fd02ce10180b303e609aa059c55101662a940b986d50dce045416085d4822b0a344128901046a0cec29d87f904fe034c0d38a5d001e26741f1802c81670cec29d86e505fe1bec14881e90c6a20444ce8235104a1d8c22680d3078e04541f1849f0166276c409800f05d61a8c3548645100219a4160840d09fa2262101c4290a5a017c17f81e704061bf436a84751451080e17f899d078e14ec0f3833b046a0a343d28115173e19141608a6883db14ec11a828d0f4a19ac5cf8a83022900c6587872f0de207b4018870483db0704008820303da07ca101c0110e5207b40ffc3710e5507b60b981ed0e6107ce29d81e7174a0bfa0f6c49f122a244a06bc53901ad079e19d899d151603520e0c1430de207040edc1290a4614b40ed41c1838207b427d801103e61d0c39d86dd03ce1ce20f9c73500221b6c0f983770ea107ce27d81e70e5507b600881c100021d0c39d86dd0e7215440f3c4ab103107060e081e70e4e0004296853103aa07a437641e7838204a4291852d03b61bcc00186fc83b70a5c2a68a550e7a000c5a041c1837616640e0852d03aa2bb45aa86fa83ab16640ea892316aa13fa0eac599051a1a9c4128b84838306ec00086f30e861cec36e81c100621c1a0e0c0010dba15443538b110e7906ee39880030e4d06de5d18003172d06461ff8ab4831f159415d409d8b2e2542017c2f3005d015614782db05b2212c3e6805d0086226c07b402f815e0d5a013c3fd08c621e421081bb14ad004639980270d8600bc008805505362cf42398a1b0c6a148c00989d1108a027438787630ece039e1648210813b11cc51c86f1013a0ad43a581b70ed5027639a84730c6a154438282c9144203c202ac011005e009c36186f107ca004c04e80e700aa1b5c37282c90a6e20bc23283fd0b2a1bac2a8818e80ab1bc41f2801300aa136c2cc846f12ce233c3a4870f03221d9c028c3bd00a1064616483e50aa215e407884e5079e1ea440086ad06da162c4098571032212041d8830680ab1bc41f2801300aa1654417872e80ab1bc402a87630ed61c4429b846507fa1544164818f80ea0bf447340558de2086c1f28013031e01543b387150a6e20bc23283fd059221441f1862b0f520db41c0818d016e111c17e833b0d1d063e0c787670e2a14dc23283fd059207541ac82fd038107561a38b47011e0e920c7c18f06b20bf40d7853708ca0ff40e0c8fb0882220c2448906835f086c387818b0af2214424b84a5079e06bc31641b98f0e1de20c7c3e501d605e603a870481d7086c3a480610e11039e37883e5002614ec3d9829300ca) (q (ReplayFast.packedGroup 6 0x7a401ac2970556044a018c05103b6000636d80350062005400880df000200dc024806300ca1c5c03a86f080c70a7408f40498b2a26bc1de89db01762d8a01bc0310a7200d400a8001002200fc06f803700921c5c2ae80b7051a02fc50b82fe809300dc19d853900ca217c51683fd05fd00de29c85951676260c1de8255017615fa000c051006a00c429c803f002a06ec2378593096e242450387b10572094c38b89071246000438380490e7900d636d8031002a004406f80350b2600dc0318073104a234414e82ff03cd01ce0288063806e005401a85930062004406f8063104a234414680d280c700d400a8727000214b4298872f17421c1201bc015006a164c018803f002200dc02880c300e501460a186f0806f005401880350a722cec2c981d500a204a201ac011006200fc00a803700c61c5c01a86f10e5a1cac0b88130806b06ec19d872b0e620b9c4a0872f0c5600d438280718a62035a01ac72d0a720cec146823503ce240441284350a4215dc01a89da80c7047429c80df03760cec42f807100c60392038c539067608dc15c88ff04c228b45cf83a305fd00de01880150022165401b8071037601ce19d8a53077a0d3c18f892480e314e459d85950376014619d898314a60ef41a78255063e160a01bc59501be00dc07581ba806300fc00a8011006201c438b86db03d202e4028859500e620bc07089030e5d03862ca83bd01761e5425a882f08121bf43b1894d11c20cf429d834f0836151a05dc5170ac2158c085407395da000403940b983d202ec028c051017102ee17e8275064a1474382407385fa038403989030e7901c636d807101761bc2038c565057207a42ca89a8806300fc00a801100e21c5c2ae812d15da000436d86f10e5a1ca439381710f862ebc3958731077a05cc3978b67006104c60a282a4825b1b6c394812d08ee1caa096c20f04ea0b0c38240e1836e000439f40bb82d60382038c0710176030c0f4411d8de2047439640c38aca16543ca80e7067a222c06186f101aa1cb2061c6e70dfa04743ae40bb80e2159415c89a703d101c60388aed025101c606f8249046e0ae429d828d11fe02ec0b3403f802a004416480c300e200fa052cab30fed01c65948704807f004400a82c50e2e030c06f80710a72029401f8065053a2cec08fca1701a70bfc5164065867614e42b2823d0fee0ff417f8065077a04c201fc565007e0f9429686f30df6000c37e8593063901c60088015058a1c5c16487050186034c576803f0aca14ec11e81e90b2a1e540388546807f000436e86f3007e02e458a873e81ab085c0bb8acc8187035408f82c90de21cb4382853b05222a942a4872f01861cc208fc56b052e071c08f40eb8aca0cec0738539104a151c14e823d03ce1fdc21a82fe81cf16545b440a585920b040e382b3014a1fb42ca8593025a0864347833b0e0d02960e382b90149035606986db0de2083c58940d38592071c382409b9026173418c837d05a101862b38688802b005439940298b8205dc57786ad041207b43cc813905c5006e16582cd0b8205dc35681ed0f321854174809b02a5005639a80290022070400d8061165207a400a829702f21bc204cc4b90841018600d81c10aa200a400880df01321c5c16280d300c214e405bca2d05fe11941fe80b70f8218ac0738704816f0b1438582030dc1018617e81f3016e0182069c53b03d202fc17f8ba500ea0b143db86f6817f14ec19d8811133a03540698385071600b4007898116dd026606f809903d20cec29c8a2d05fe11941fe80bf053a08dc29085670ad22dc41a98257084902de29b846507fa20bc22088830b3e13ac48340998a7608f40f4833b00ca11941fe882f0a42167c2b3856916e2183c25c830e80cb14ec19d823d05fe0d94408899d01aa020c1c28569005a0f0a030c4ff058a1cac3e089f70c560f2c3d4870912c21d2201cc56916e1006e0e080290022018401c801b011611cc1fe885702e614dc03282fd0d0e065a032c53704f623ec0078567016d006e01481c1007211cc31a80610022037c17f809901d6006c045404b8d66226200dc4730c6a006c09e80e100be0b8c0b187110c5a056c032401b88e618d4164871100ca04f404b82c1048e0afc2f980fb0036085402581e480370b2c166891900361ab4078c813093a0e7c51a40eb802204ec075870f14661d22075c55111d62004078870481330cec29c899d145e25ba01cc061002200e4045c71700eb04f40a3403980c2091c0e080290022037c01c829d142a285c03a8adf0dcd01d60e080290022037c030824700720a7450b83e501160264372870f035e01d4075408b838200a400880df00c2091c01c829d142e0b240c586d6807314ec11e8065007211941fe8a170116065e19d825b0a4100e629d80650e6200e410840998aa21f9c36d4039813208f401c801082630cec429868916e9026639784570db500e6160853b04ca0264372821b012e244c01c862d0372246204cc2cb07ca154426280990c5618b433788010f0e1a9449688130b9a27ec252837d0c8617c404b824d0a0e08ac2188779032d026648986da80c300a403080990de102de19f8244813311cc31a81b503060a5c50b89ad09261cc439785510e0a0b2450f4061838200a400880990e2e07fc162855100c21b5c05b86e702621b9429b846507fa) (ReplayFast.packedGroup 6 0x6e621489ce80d301a439741b790f21cba0daca3d0e5d06c64b2872e835f21ac39741a983521cba0d0c1a10e5d069e0d3872e835b134c39741a588721cba0ccc4d10e5d065e202872e831706943974181886e1cba0bcc53d0e5d05ce235872e82e3119c3974169885211ea0b3c53f0e5d057621481ac82b710a40d8415988961cba0a9c4450e5d053e221872e828f111c397414588821cba0a1c42909ad04ee201872e82730ff4397413188521362096c42905fd04a6231872e823f10a423e411d822e0b8a089c347002d044611380e0821f1154595403782ee00da024c01d05960122085c33d1315039e1af869d0c2a039a024c2cd00910296052869d0d2a185402987c702ee128c3e5403d87ca1a4c01e854481ff010453c4055833e0152075c23b0bc102562ae8822811314ac2ab82d315fa117c04a83de805708d4100856505660ac4015815d0111005e01d80168143117c0b689cd0c5a014c35280a081cf11841f2816b094e092c282878e81cb0ff443740e187ca185a063c9fb073e2c7c410877d018d03660718083131d035e1f285290de903562ae895e8073159c01c40d38c761932062c5670a41030e127824b011e141c5a940bd817a0d4204dc55100021494349869d0d2a20043cc86a51132162c170881309be026a05fc53d0676148411c80b2807b1834351803d049502f619d86988173150c00040378956170435686a90c2a19a401b824a816f077c15840a785aa0a9c0f7858a814b0f9422d85448147117433487f516a21512050c4ab10c5027654e80f48063083c0184099846a0a2454f407382aa056413f406f8296004a031c2c704120b8202fcb71013101560be81ca80a31eec2b7404f8bd612f4307403f88aa10c201dc3790001005e36180010a4a000c00b803b009e2dac2a2869d0f322abc37e88d9058a00fc390404f8076001400b86c30002149402f84b70b2e1e5c028806300aa01bc2a28a3b089a0dac28a84230e521c5c129825904a215745f6804f0e0901be03188d3007501560028017096e017c2cb805100aa1bc2031c051150d0156000852501461c5c162855d0f7a18343c98787100218bc34a858b05c215142608207156d014602f8005002e165c25b803b000214942a18565063a15f411182b90a8a1a7430a8bb50de1012e4e48422807f0b0416482010e2100ee0dd8017000a017c01d86db0b2e12dc3ef87ab0576217201dc565013a0efc36d84b70b2e1e5c3d58471029d005e39a80170d862f2435686db0f32083c0f088510de2014438240178e6a00ec0008525002e001423881b30d86000c204803f00961c1438b806f045e1bc442381c9052a1be421687ce80971b0c0008525000a0dac39480d1097e0a0c37886c900aa0f1c025403f8002017c3618525002e0014238803f0366000c204870500de1bc44238295046e1be412f40558f0e01ca01fc055000221c43a9403b80021b0c16282c900760b0438a872510e205a201dc2c9058a1b0c01f870300c600ec377403f8592000429280170d86001401d803f0dda0a540c1823704be0e3c053859d001d00fe00082c1036621c41b580d90de900ee2a882cb075e2f2405183670d5a1aa428487990c2a194c1a5803b007e2462039c6a5102617342578349049e05d41d0403f976e2f0a01ec40b102500160028726803b0004292845b06510016396801d00e600fc05086c300be0f6c36d80a50002149401e80b70de2089c0518a4b132e1e6c09b860d0f260dac3d4862f04de0b840f58bb70bae17c40628005033102de14a80b6807b000400185250aba08bc01e40b78eaa1c5c05688b8814b000429284510a8a1a743cc861500ea0b841718745040e082409b80010a4a11442a2869310021ea434a805308521bc417f8295014a16343a983c703020d844668754803b01cc01f80a1003a1cd2052c50113b20bb4256840c80e701cc38240a18002149422f83a6803b154400080030a4a1f4c10586a30a8a114404a801c80e71cb436180010a4a00fc039869d0c2a01d446986f101b20002049c8c909e101ce2a2845108be0dac43286db051e114422687850e5e1ca406882b70bd207ec007403f807e1c9a024c0010a4a116c2a2869d0f3218540cd8338807f0b2438282c50e2e1cb416082c500921b0c039803e80cb1514032869c807f000429282c1007e151434e86150de201d605183a880e7000410082f480cb18541d44063858a1c94000824705160144050810e80bf0004292801309421b12028c001048e0a2c05080fe80931cb416482c50582000436180490e2e1c1401fc23d007d012600085250a8a1a5435285c10e6900fe228845f0e5e292436d40378a0e1052014c5650572160200dc01b005100d628d8405016500c610b86e6802b0454383400180021cca008c3a30149000600880df002a000401880370092024c1488035007e1bc402f8704809316544128291022100de00881e9000200dc01a8031007e0054008859508e6151c288881b011e1bc40248729017a11e2024c59514161c1201bc01103d200d40188001007e00540088113052200dc0248716806f16542b2803701ce11d4288854680930ef43828aed0b2a01441178535009101462ae87a90fc618ac35a858d13262d12024c0750de900de378872d01aa1cc201ac0310002005414b80350126004400a80010062)))) (q (q (ReplayFast.packedGroup 6 0x47c0d380c51189030e22d84a302ee0f94061854481ff15844f140fb8a82024a05bc567048602da07bc45510021ea4262852b03f21414131827105f2163a06ec33f06760372077c2c7129d034e0588356818b123c0ac40ad80260a6a054c23304e5026605d8208812708fc5b74021849628fc506822b045a00845f2408d899a064c1658a7b089e163a03fc16700df04ec062406d8772158c0854065805a2db41a8405d851608d45f64055851608d45f54041819a016c145823500aa010402e825e80ab015402ec0b1002d01561458235025d010613e828102ba059a012c729051e0194012818b00da010402e8729024a01540378875068209ba037c28f0e520194012812d03150196020872901a20a3c13c8a7c80bb010439480d1051e03dc52f8043130200940d1805d03150156020872901a20a3c02a8981004a068c0c5806500bb0174099806d825a22fa032c043029603da02ac72900821504068828f14be223c0a582790b750106000872901a2071c001c00301be0104378816d0ede0012020c04100de06cc03280170e5a07ec39480550e6220fc04640418006032414781130e4e02a407a40038082000c398405590761a6c2e7869d0f321a4c40084c50a4e0152001c0030e4e07ec39484c500de149c41d86930d3a1a6c40087990b9e01563b9821705960b34273841109c60c4c036849913b22f52020c0550de2010426d81b3107e01bc03240558f06010423880df00aa02c40024055846a0a3c12f4041851e037c02a86f1046a01fc020808d001e05ec108800480ff0a3c03f800f015a026203fc19f02f6073a02ac06f051e024c069805500fe03bc42580cd029203da077c1d30cb207c203fc06f011a01fa049c527008608840e9865903a2058c007818d030a1cb41fc88490b7a057c34984930e6a19bc009809281a70a3c02a80d3019a052407940d380aa149c14780df109601740d181cb03a2058c046872d000a0204133873505d6087a02ac06f0a4e151434e879900aa01fe39680658a4e151434a80530d3a18540bb806501a6092c41a8021045601fc18b81130b4501561478055001e03fc10388f880df0a3c226845508a21cc43968055011a01bc00780ff1096033407a80af002d01be00b84510e5a0324120844d08aa1cc40468527051e02a442080ef0242212c0e881a300dd023602a828f0082010c007816d04820324378808d02c606fc13e82c1002e02a442080fb0256017416c87170452157415488c7106d02360208055001e005c064824100860a3c0548841011a07145e6850f02060a5a046c043051e0234095863f03950236064824100820a3c42581c3150a04ac2888aa30152023202ac28f047e067c0be88c500aa07dc42580cd04fa0b6c0c881e285470f64135423b8296176a01dc03b0009087e1228356842709143eb41eb8592026a0ebc13902e2215c0f5800e837b04e4211417384762dda055c00901560d52037c06f00b9056e0b9818b00d1008e0c182950016010407f8101039e087c0ad402180460084127416d852a075a069c177147d028e122857a80cf151434e8799018e0b8200cc45b0a8a028c34e86950d0a17fc02984a302da084c0de841709d2019c00c80d2854306b416e429d96fe001214dc0bb12a10226040808883f307e4475429386e61cda148c25904920c3a0a8cb7f05220dec06f8a3b0aa222f441d844d0e621a6419d8293053602cc01a85b702a2124c38b856f07061ab214dc0df0d3205e419d883b089a04e41bd8395049a095c2e686ad0f320a5c0bf8187001e08ec18780610533249c38b429783222de2149c8bd01be06cc3788293072a025c2e68be30d590a4e0bc833b0e6220ec2268351005a276c1498b71032201a40aa81888527096c5b6868e85232dcc41d40bf846a059c2904035806a02fa063c2e90232129c34a869b0d4a173c27181f5018d04c602c813109e905760aa815c851b094412e40bb8176005e00b872681771a5c1e080ba850b0e245ab41d78306075a141c33b151109ee128824d04c901e6134807904c9029e2ae80a680bf0c2402f40d58a62035204ac531012909de1ed85a084eb0f6c198426f87b60f5a136c3f30e5509ae1f7872a84d30fc4395426587da1caa12ec3f50e55052e0a5872a82930524395425b87aa1caa12cc3b70e55095e1da872a84a70f9c3954251865e1caa126c3bb0e5509261df872a848b0ef439542318b2e1caa009c5970025088e349854484332d2434e40138026000208ec22707ca15143c480e10d261a743d48799023a09c2108c0b104bd02062a8808081a70c4417780d30659030611b80c0841b291c4ba415f895605dc228815e84170f942a888990b1612742e6881306fa0c64183420982721482101c4b7036d04061458235020107fe2b0813b033212420cbc19702ce08fc29041fb825a2612009c3e5002501961f2845100c9004e009869081871a7434a861500a6030a0fcc8c3108507ce066805c823b047421d41ef8162154a0f6c33b02f214820d5c1f9035507ae0d0815283d302d41ab41e78a4a0002015c42900550396072872e817f02fc397404f809e1cba008c0110e5d00d601a872e83cb2154397404d88520132013c0270e5d0216042872e83c3189439741db934a1cba0eac3a30e5d072618e872e838f2e7439741c189061cba0ddcad70e5d) (ReplayFast.packedGroup 6 0x42a015c2c505820a2411a81e100561c5a00cc71d00321c82044c01b0ed5021e164811c801300240ec4085810a13c412984f2810b001439a807f80fe00041908493072a15442b686a90fea20ec042830f096203e2042c321000201fc24983950aa215b435487f51076021c00580850d5a136c361808b061e01ac3968705003e022437880c10e2d022e190807f1559021e55680fc810b01fc19080050789020e393808184ae0c3a03fc257002d01f609c80be8073001405d812b096e04a40278199007101ee5eb8000809b101c02640798a5a07e201fc527007d010e147804280ef117c36d402388e2008a038cb1b14e501ae0b3815a80cf12cc0ff40658a222782031c02503b60d6417e400787ca185430f800680c3002c000405f8616017a029c12907fe06640a740518a4e11641cc404b841e1184033404588b6029201dc2c9003e1ab435c80630aa2000429282c90b16089c1b680ef0856082a00fc2c90f32185430f885105c61e6c444838106da01ac03e801f022e10ba01cc07b09dd00d619e825706a100b61dc80ac801b00340f64029847a2ffa00dc0050e690036030805f16bd002e1bd8b7f01be1a64014873500160e5400d8257061e00b42e6800d0d521c143fa854100a500b619d85cd001a1ab438287990a82249c38b823d00c1003616485cd0f6a209a005c0290e6a006c06f869916fe0cec00587050a56154400686f1050602cc164813d00a20d74249844d0b6d003600581150e09002e5bf80df0d32002c378833b069e006c1418541005a024c01c871702fe154c1cb80290e6a037c0a8883b0db61134144819f0089002e0148735005a037c34c8b7f0676002c396840101f60d3c04b80390e2e08a43de80e10f261e1c22686a90d2a1e440a88493109e1b6a005c247005a002c00680df00362dfc20482f703d100b606f86990a82006c5bf833b06f6154c016834f01662d3400786f100ca0d0c408825b025a0c3c03f808a8053006c06f869916fe0cec1bd82450506154c016834f017600a43828541130203ec5c4800f04b60d12014c37b16fe037c34c801b048a0a0c19d802901660454378402981760914002873101be100401a813d059203dc3fe401b81be1a645bf833b06f60c24126803b00521a3c00d873500962dec2a9802d069e020c18d800f04d603642a0883b0fb61a74096879903aa0a62014c37b01be1a6429283c716fe0cec01d872d049a0c2400d873500961cc45bd816f0a8a1a4c40089330e2e00a406186f080370dec06f869916fe006c03886f080370dec06f869916fe0cec01d801b0e5901c62a8833b00761cb412680b3047204f405083750956020436d870500a20b04042405382a220ec36d80fd02b62dea01dc24d10b100d601a833b0aa600b404381ec802b0b4c0384005809608c40028259053601b2002c0770462012c12c829b00a6001401d80150de501de118804b04b20a6c036807900ee0004118804b04b20a6c01d829280f308c40258259053601b400240778096096c1a0854100ee22ac361407781be012c12c825b0ac60d041c98053046215fc15d810504d201e40a640538462012c12c829b00ee096412d856306820e4c18480530afe0484055814880ef01dc06f8699000101de118804b04b20a6c3618077067a07bc0c540778462012c12c829b0009012e118888b026209140898251009602f403b80a30c0a0992051c88b046204c40518565048a160c4de81cc817b222c1188131048a0a34089404b8462222c09882450146145c089889704a2049c00084f909ea06040d681330096038c34c404b824e08c444581310226094427c8001048a13d40d68133030206942c180a30aca225c079804b024a02f406c88110d31036609180d90aa6036a05ec27f04aa02f2092c1250541012e118888b02620914093811304a2000427a81ad0266012c0a941318292012e0938231053612dc09c8129049209140254127824e08c414d8245002d049e1188193061e0a4425d85830292028c093818e81c7154c408828d01c60192093c193061e12ec11880b90292028c28b8251037205a4148813103de049a098c2310315049e12884bb052208c41468265024e212c098814c832708c418584b30226052614e800081f32dcc36d40f38a3215ea055c2b90156041a031c6190f521a94315806281bb0d1c01d405384b2014a02bc1db02920702021c23b01f203cc02181f2808f011c02b80dc818f1a743cc88d9041e1184063418b869e00b417b830904a209ec4da825c82f711c40c8416f863e0c841a74165880e06740ee816082bb0cec3eb802d001d05660478110815313140544007844e001c0b2824a800f089c125879b02de001a099c23b051902a616480a908b214cc33781328153116429587a90445001e054800681e308e455c405384b609a2010c8490d2a014c34e861508a205dc010406380c60b8c09b80f082a7097412882830d31052e2a88b2f0001052619d82fc827709142c0412b836a0a6c270812a816b129c3df406980d206640bc82fd02a5021e04380b481e30b8410a80f082671a4c2af412f845e0b4c3fd412b81760722089c697014500ae15c802a82171c5436b86bf05f61c0a048c1f50121040e11d825c80f701ec13a40f581e62a6407a40c5846a146c288833b067e0cf43cf8423084e2dc4179800f05fa)) (q (ReplayFast.packedGroup 6 0x240008b250d2619bc22a84c50a5a1414283822b00f200fc04885ee80231bac4368724801b1414087400b960e015406480a08013005c05c8001001602ec03b801102ce015c00980150032035c004824504260014017800d0e6200c4007823f034e065c01e84c10a8a104434e869b026a1e642e782e109ce0b041918287019a0a8a00cc00b0026024c01d401580ee02ac19d81ed01362602004c6f10016004405d801302ce005400480950e62015c00e86da802b002c008801300ae02ec00a82fd0176024c2bd802704ed0056055801503d9004e0b380bb00ee0cf41dc81970132090400780af01c90046005807703ce00441228005005e004c17e8019001a011c058807101be0ae436d861b074d011e0058011000a004c17e8019001a079c01886f10a8a1a743cc861510a2290436b4039805e0d4404e804701e9006603b8245005e001410980ab017a006404980b3014e295c0254019817a01dc1868035001e036c0d080830071004e03b800b0426091405d80ab02f20cec0f681ef02ba090c15d813b0126096c1c98363019e041a008c777001602ec03b80ab02f20cec0f6809b002205cc3f74011802202ac00580bb03da089437880130db6006439840118016004403b80bb00d602f4378801304ee013c029830f05760372029c2bb137500e626a81fd01d9004603b833b01360042009c0130071004605581790021007e1f281088017007c00087350016015c123805f00c601dc02b81670156029402982fd028e051401381a909da13ac03f810280bf002c02b805f00c71cc4253800d0295017e123877700a70294055805f00ae059c03b80d106760d8c04d8981050a03641878189034e014a02bc06300ed009e0518a59004d00ee05d805700fa0cfc06280a1017d00a601d8730803f1cd40058705044e007c0b180290041007e03380c30926204c00f86ac80cf000422681eb107500a62a880b4801b2dac36d400b801a1bc411a802900ee02c4060828b17da2c1c17e8075163601f4005806d06a500a611a81670156029402f806900522c6c03b807d01620a2c5f680eb05fa07941874029814a08d40b380ab00ea069c0d8816100ce03640d6802903c501de045800080d301a403b808481d703041c8800f019203aa005c1670156051c0a281a9091a1352004c00b001100e601c800880fb01f4004405f80be0022016c02d0011039632b800880a7014c004406380c60022071c17b0011037e0788008806700cc004405780ae0022065c0cb001102b605680088133026400440dd81fe0022062c0c5001102ee05d80088047008c00440db83ae002206cc297001103560b68008818706f400440c18202002205fc203001102f60b880088167039400440ab82720022053c1af0011013e0278008814b04a400440a3836e0022013c027001102863cf8008813f0644004402f805e002204dc83d0011025e5b88008812b06d40044093911a0022042c4250011020e0be8008810306140044077830e002203ac17f001101be178800880db107c004406985e60022025c421001101262118008807711c40044029867a00a2006c7350de20184361806b00021494006803b00921c4402586d68093000429280490db500ee00480b1006a01ac09c8129052e061c0bf8071007601a40cc81ab01090036382800100d61b6c006852500930b2404d811a801b000426d836f0a4a0b2410788d915e218ac257862110021ca4024800c80d70024058813902e2215c14a818302da1fbc12f4067801204a40c8400d801205e419d812902721c5c11b800c806f14942a2878d1409006e00d8730802b26845a689da8013002400a84db00022dec033401580c21cb400480010d86005403b8066802b00242b5801501ba1c9c058803680cf2be43964037806e030415e4049812a08bc09780d50792029c4434037852a027a00ac6f10092000400487310e5a057c00a85c10d5a18540bb803700ea093c1758727011e0d5c126808280931bc400080090e5a05dc4f586ad0c2a22242a8804906f61c14361836f004a1b6a024c45f041901160128704807b146c19d81ba80770934040402b841e0f942a284110d3a1a5430a86a5160a04345274021800200ec043401d87ca2ecc3d188a28033086445e4015802a1a740048abf0032007c38640198c2a1e640358a410dc5005600083e5029200242a28551089a005400c80690e521e140bc833b0e0a089c1648503007900661f280150a8a0d641b7844d0292066418582fd00d207940c687850a221c144c687ad040e021200ac3e50012151426d803b0e1a01ac5b986e280170d3417989811711002639a80090de21cb400a80490e6200640a480130aca0d1c000800b003a26c42bd83c107720c3c3948021067605e403382ad00dd0076009806d1115006600a817702820a9438b40158002001439880450e59002e1b780008013006439a80090056002c0028731003a1cb2005c0970c560524000800b06de1b0c38b86db0e521dbc19d80150e09002639a80930292000400480b10115025e4a082e1000a085c398400982920ae411b826100121e0c36d4093803200ae00085250b11006639a82c900561c14160800100320804045c00b0d8500661628149068e000429286d90e3a125434e8799139a05040028018805706cc16282c90e6a091c000802b0016) (q (ReplayFast.packedGroup 5 0x2c401a800509b6002c0078009001a28ec00480770d36173c34e879900220014006821b0006002c22a84db000e02c401a80b9015213142cd871509ce010402e832307b200644e640118012001422a85270211003600186db001701dc058801c800b01dc0048007000602c401a80b9001a06cc0058005001f084c122809301421dc408f804880170034003808900ee002451d869d0f3223f410784590366001c00180b1006a00dc17080d300ca1f5c01781cd001e0b2452880970016028438184930099003603b802300070024001807b0012001c0088245001a000c22c852711461a4c34d80510cde20042e78135026e04fc004821b000e131404684e709c60c8c189826b13b224ba008c0030052003600180070049000e0048011011e001c00180050e62115437880e102222c94116869d0c2a093c0ba801280070024008801508aa1bc40ac800d00061baa006c011011e005400686f0802b1bc436d8007003600840014011801201dc00380b9006a00540d98011017600141098245005e154c1ab835113421dc400f811f001e01bc04b8511012601240ab81550922050c102805900b601cc143833301d20a8a008c009002a11642938007004e086c451869d0d361e6430a85cf0022066c20882e1023200ac3bc864d0b5e131c10e402b8012116401b87008023002403b80150a4e009c451869d0c2a1e6410d81b3000e00d43eb802f06ae003c04b82e1058200a40738011057e02da014c0090a4e228c0638700804f001c00a80258de2006c004816b08b200aa00fc0b9053e009200ac0150db6002403b8007048a00d41ab8097000a1cc41a889a10126084c017800f08aa149c04181650086050c45d81df042e186c58040158012005422a80270daa007c37540278006002400a8455010e1bc200ac6db002a058c04180810de22c6c1a883950006001c11386110035009603b87d70aa600e200ac7310052001c01a80e301b2025c4be4007800201dc0048015000e0dbc0968729130a02a4382400780ee001c05886db003b0a5406540158012050402880770046001e000800915860024293800708aa050400a40078e62001c37880ad005a0f0436d807700520dbc187809f02c601141648b091281001e39a8001000e007400440078012149c003845917ba1512003c077000e008e05886db001201dc39880d500460a543f78032800f00040048007003b2f74592400380ee00240018704800f0004004801d0a4e11642a2869d00ee0024030836f025a1ca437889850e0a0654003401d80021bc436d807706de00940108704801b002422a84a7001a038200cc13504d9005610b84108027) (ReplayFast.packedGroup 0 0xb800100ee002400380b90006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478469 : (runProg 6 (evenMask 217) (s2478469,get4 s2478469 0) p2478469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h22 h28 h32 h36 h44 h58 h63 h64 h100 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u86 := (R u22 Z1076 22)
  have u30 := (R u32 (R u22 (R u14 Z1514 14) 22) 32)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have good : Claims4 f s2478469 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z1172 71),(R u121 Z2523 121),Z3519⟩,⟨(R u1 Z398 1),Z1390,(R u37 Z2703 37),Z3826⟩,⟨(R Z625 u5 5),(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2923 57),Z4032⟩,⟨Z904,(R u37 Z2291 37),(R Z3209 u122 122),Z904⟩⟩,⟨⟨(R u1 Z44 1),Z1227,(R Z2588 u122 122),Z3589⟩,⟨(R u14 Z458 14),Z1447,Z2765,Z3868⟩,⟨(R u71 Z733 71),(R u101 Z1939 101),(R (R u121 Z2945 121) u122 122),Z4061⟩,⟨Z947,Z2341,(R (R Z3315 u96 96) u127 127),Z947⟩⟩,⟨⟨Z181,(R u121 Z1277 121),Z2641,Z3663⟩,⟨Z512,Z1553,Z2806,Z3944⟩,⟨(R u32 (R u14 Z774 14) 32),(R u121 Z2102 121),(R u121 Z3041 121),Z4137⟩,⟨Z1000,Z2372,Z3341,Z1000⟩⟩,⟨⟨(R u7 Z336 7),(R Z1339 u122 122),Z2665,Z3757⟩,⟨(R Z567 u28 28),(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2865,Z3992⟩,⟨Z859,(R Z2218 u108 108),(R u121 Z3136 121),Z4156⟩,⟨(R (R Z1072 u69 69) u86 86),(R Z2459 u64 64),Z3443,(R (R Z1072 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u32 (R u22 Z1184 22) 32),Z2541,Z3531⟩,⟨(R u65 Z424 65),Z1422,(R u101 Z2729 101),Z3830⟩,⟨(R (R Z647 u69 69) u78 78),(R u101 Z1891 101),(R u57 Z2928 57),Z4042⟩,⟨(R Z911 u86 86),(R u101 Z2313 101),(R (R u63 Z3232 63) u64 64),(R Z911 u86 86)⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1242 57),Z2594,Z3613⟩,⟨Z470,(R Z1470 u30 30),Z2770,Z3876⟩,⟨(R u71 Z742 71),Z2027,(R u57 Z3002 57),(R (R Z4106 u36 36) u100 100)⟩,⟨Z961,(R u14 Z2345 14),Z3320,Z961⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z1309 u28 28) u30 30),Z2645,Z3689⟩,⟨Z522,(R u63 (R u32 Z1560 32) 63),(R u63 Z2815 63),Z3953⟩,⟨Z791,(R u44 Z2130 44),(R Z3100 u122 122),Z4142⟩,⟨Z1017,(R u63 Z2385 63),Z3384,Z1017⟩⟩,⟨⟨(R u7 Z341 7),Z1358,Z2678,Z3778⟩,⟨Z578,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R Z2885 u64 64),Z3996⟩,⟨Z873,(R u44 Z2224 44),(R u121 Z3150 121),Z4162⟩,⟨(R (R u22 Z1102 22) u30 30),Z2476,Z3454,(R (R u22 Z1102 22) u30 30)⟩⟩⟩,⟨⟨⟨Z35,(R u22 Z1194 22),Z2564,Z3566⟩,⟨Z443,Z1429,Z2748,Z3854⟩,⟨(R (R u14 Z677 14) u30 30),(R u37 Z1906 37),(R u121 Z2937 121),Z4046⟩,⟨Z922,(R u101 Z2322 101),(R (R u63 Z3236 63) u64 64),Z922⟩⟩,⟨⟨Z141,(R u57 Z1250 57),Z2616,Z3617⟩,⟨Z482,Z1495,Z2780,Z3881⟩,⟨(R u71 Z749 71),(R (R Z2059 u100 100) u103 103),(R u63 (R u57 Z3012 57) 63),(R (R Z4110 u36 36) u100 100)⟩,⟨(R Z969 u67 67),(R u14 Z2349 14),Z3324,(R Z969 u67 67)⟩⟩,⟨⟨(R u7 Z304 7),Z1319,Z2649,Z3708⟩,⟨Z529,Z1565,Z2833,Z3957⟩,⟨(R u1 Z814 1),(R (R Z2166 u108 108) u122 122),(R u63 (R u57 Z3106 57) 63),Z4147⟩,⟨Z1021,(R u63 Z2401 63),Z3390,Z1021⟩⟩,⟨⟨(R u71 Z365 71),(R Z1364 u28 28),Z2686,Z3787⟩,⟨(R Z594 u108 108),Z1755,Z2907,(R (R Z4022 u36 36) u100 100)⟩,⟨Z879,(R u44 Z2230 44),(R (R (R Z3181 u30 30) u58 58) u64 64),Z879⟩,⟨(R u7 Z1146 7),(R Z2484 u108 108),Z3501,(R u7 Z1146 7)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u32 Z1199 32),Z2568,Z3574⟩,⟨(R u14 Z453 14),Z1436,(R u22 Z2757 22),Z3861⟩,⟨(R u7 Z713 7),(R u37 Z1913 37),(R u121 Z2941 121),Z4057⟩,⟨(R Z940 u3 3),Z2332,Z3307,(R Z940 u3 3)⟩⟩,⟨⟨Z158,(R u121 Z1270 121),Z2627,Z3632⟩,⟨Z496,Z1533,Z2791,Z3886⟩,⟨(R u32 Z764 32),(R u57 Z2070 57),(R u121 Z3028 121),Z4133⟩,⟨(R Z992 u28 28),Z2361,Z3331,(R Z992 u28 28)⟩⟩,⟨⟨(R u71 Z321 71),Z1331,Z2656,Z3742⟩,⟨(R Z541 u67 67),Z1590,(R (R Z2858 u103 103) u127 127),Z3983⟩,⟨(R u65 Z845 65),Z2170,(R u63 (R u57 Z3116 57) 63),Z4151⟩,⟨(R u22 Z1032 22),(R (R Z2434 u103 103) u127 127),Z3427,(R u22 Z1032 22)⟩⟩,⟨⟨(R u71 Z369 71),Z1378,(R Z2696 u100 100),Z3821⟩,⟨(R Z598 u108 108),Z1765,Z2911,Z4028⟩,⟨Z884,(R u44 Z2239 44),Z3200,Z884⟩,⟨(R u71 Z1161 71),(R u57 Z2490 57),Z3508,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u71 Z1174 71),(R u121 Z2525 121),Z3521⟩,⟨(R u65 Z415 65),Z1391,(R u37 Z2710 37),Z3827⟩,⟨Z638,(R u37 Z1875 37),(R u57 Z2924 57),Z4034⟩,⟨Z905,Z2299,(R Z3210 u122 122),Z905⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1232 u86 86) u96 96),(R Z2589 u122 122),Z3591⟩,⟨(R u14 Z459 14),Z1461,(R u22 Z2766 22),Z3873⟩,⟨(R u71 Z736 71),Z2011,Z2999,Z4062⟩,⟨Z948,(R u14 Z2342 14),Z3317,Z948⟩⟩,⟨⟨Z184,(R u121 Z1279 121),Z2642,Z3665⟩,⟨(R Z514 u3 3),(R u32 Z1554 32),(R u63 Z2808 63),(R (R Z3948 u36 36) u100 100)⟩,⟨(R u32 Z775 32),(R u121 Z2106 121),Z3052,Z4138⟩,⟨Z1002,(R Z2379 u78 78),Z3353,Z1002⟩⟩,⟨⟨(R u7 Z338 7),(R Z1340 u122 122),Z2674,Z3762⟩,⟨Z573,(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),(R Z2881 u64 64),Z3993⟩,⟨Z864,(R Z2219 u108 108),(R u121 Z3137 121),Z4158⟩,⟨(R (R Z1073 u69 69) u86 86),Z2464,Z3445,(R (R Z1073 u69 69) u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1187 32),Z2554,Z3534⟩,⟨(R u65 Z431 65),Z1423,(R u101 Z2736 101),Z3832⟩,⟨(R u14 Z653 14),(R u101 Z1892 101),(R (R u57 Z2929 57) u58 58),Z4043⟩,⟨(R Z913 u86 86),(R u101 Z2316 101),(R (R u63 Z3233 63) u64 64),(R Z913 u86 86)⟩⟩,⟨⟨(R u65 Z69 65),(R u57 Z1244 57),Z2601,Z3614⟩,⟨Z476,Z1475,(R u22 Z2771 22),Z3877⟩,⟨(R u71 Z745 71),Z2031,(R u57 Z3003 57),(R (R Z4107 u36 36) u100 100)⟩,⟨(R Z964 u67 67),Z2346,Z3321,(R Z964 u67 67)⟩⟩,⟨⟨(R u22 (R u14 Z261 14) 22),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2646,Z3690⟩,⟨Z523,(R u63 (R u32 Z1562 32) 63),(R u63 Z2817 63),Z3954⟩,⟨Z802,(R Z2142 u58 58),(R (R Z3101 u108 108) u122 122),Z4143⟩,⟨Z1018,(R u63 Z2388 63),Z3385,Z1018⟩⟩,⟨⟨(R u7 Z342 7),Z1361,Z2680,Z3780⟩,⟨Z584,Z1712,Z2887,Z3997⟩,⟨(R u22 Z875 22),(R u44 Z2226 44),Z3158,Z4163⟩,⟨(R u7 Z1135 7),Z2477,Z3455,(R u7 Z1135 7)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u22 Z1195 22),(R Z2565 u58 58),Z3568⟩,⟨(R u14 Z446 14),Z1430,Z2753,Z3858⟩,⟨(R (R u14 Z678 14) u30 30),(R u37 Z1908 37),(R u121 Z2938 121),Z4047⟩,⟨Z924,Z2325,Z3301,Z924⟩⟩,⟨⟨Z152,(R u57 Z1251 57),Z2618,Z3618⟩,⟨Z486,Z1496,Z2781,Z3882⟩,⟨(R u71 Z751 71),(R (R Z2060 u100 100) u103 103),(R u57 Z3014 57),(R (R Z4111 u36 36) u100 100)⟩,⟨Z970,Z2350,Z3326,Z970⟩⟩,⟨⟨(R u7 Z305 7),Z1325,Z2651,Z3710⟩,⟨Z535,(R u63 Z1566 63),Z2839,Z3958⟩,⟨(R u1 Z823 1),(R (R Z2167 u108 108) u122 122),(R u57 Z3110 57),Z4148⟩,⟨Z1022,(R Z2404 u39 39),Z3395,Z1022⟩⟩,⟨⟨(R u71 Z366 71),(R Z1365 u28 28),Z2688,Z3789⟩,⟨(R Z595 u108 108),Z1758,Z2908,Z4025⟩,⟨Z880,(R u44 Z2233 44),(R (R Z3182 u30 30) u64 64),Z880⟩,⟨(R u7 Z1148 7),(R Z2486 u108 108),Z3503,(R u7 Z1148 7)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u32 Z1200 32),Z2579,Z3575⟩,⟨Z454,Z1440,Z2758,Z3862⟩,⟨(R u7 Z714 7),(R u101 Z1932 101),(R u121 Z2942 121),Z4058⟩,⟨(R Z943 u3 3),Z2335,(R (R Z3312 u96 96) u127 127),(R Z943 u3 3)⟩⟩,⟨⟨(R (R Z163 u3 3) u36 36),(R u121 Z1271 121),Z2630,Z3635⟩,⟨Z499,(R (R (R Z1547 u78 78) u86 86) u96 96),Z2793,Z3940⟩,⟨(R u32 Z768 32),(R u121 Z2093 121),(R u121 Z3029 121),Z4134⟩,⟨(R Z995 u28 28),Z2366,Z3333,(R Z995 u28 28)⟩⟩,⟨⟨(R u71 Z330 71),(R Z1336 u122 122),Z2658,Z3752⟩,⟨(R Z544 u67 67),Z1591,Z2859,(R (R Z3987 u36 36) u100 100)⟩,⟨(R u65 Z847 65),Z2183,(R u63 (R u57 Z3117 57) 63),Z4153⟩,⟨(R Z1049 u5 5),Z2435,Z3428,(R Z1049 u5 5)⟩⟩,⟨⟨(R u71 Z370 71),Z1384,(R Z2697 u100 100),Z3823⟩,⟨Z599,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u57 Z2919 57),Z4029⟩,⟨Z892,(R u44 Z2242 44),(R Z3205 u122 122),Z892⟩,⟨(R u71 Z1163 71),(R u57 Z2493 57),Z3509,(R u71 Z1163 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1175 71),(R u121 Z2529 121),Z3528⟩,⟨(R u65 Z418 65),Z1392,(R u37 Z2712 37),Z3828⟩,⟨Z641,(R u37 Z1885 37),(R u57 Z2925 57),(R (R Z4038 u36 36) u100 100)⟩,⟨Z906,(R u101 Z2304 101),(R u63 Z3225 63),Z906⟩⟩,⟨⟨(R u65 Z63 65),Z1235,(R Z2591 u122 122),Z3593⟩,⟨Z460,Z1467,Z2767,Z3874⟩,⟨(R u71 Z739 71),Z2025,(R u63 (R u57 Z3000 57) 63),Z4063⟩,⟨Z952,Z2343,Z3318,Z952⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u121 Z1280 121),Z2643,Z3666⟩,⟨(R Z515 u3 3),(R u63 (R u32 Z1557 32) 63),(R u63 Z2811 63),Z3951⟩,⟨(R u32 Z777 32),(R u121 Z2109 121),(R (R (R Z3074 u28 28) u58 58) u64 64),Z4140⟩,⟨Z1004,(R Z2380 u78 78),Z3359,Z1004⟩⟩,⟨⟨(R u7 Z339 7),Z1341,Z2675,Z3763⟩,⟨Z575,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z2883 u64 64),Z3994⟩,⟨Z866,(R Z2220 u108 108),(R u121 Z3138 121),Z4159⟩,⟨(R (R u22 Z1097 22) u30 30),Z2471,Z3446,(R (R u22 Z1097 22) u30 30)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1191 32),(R Z2562 u58 58),Z3563⟩,⟨Z436,Z1424,(R u101 Z2740 101),Z3833⟩,⟨(R u14 Z665 14),(R u101 Z1901 101),(R u121 Z2935 121),Z4044⟩,⟨Z917,(R u101 Z2317 101),(R (R u63 Z3234 63) u64 64),Z917⟩⟩,⟨⟨(R u65 Z70 65),(R u57 Z1245 57),Z2607,Z3615⟩,⟨Z480,Z1478,(R u22 Z2772 22),Z3879⟩,⟨(R u71 Z746 71),(R (R Z2033 u36 36) u39 39),(R u63 (R u57 Z3010 57) 63),(R (R Z4108 u36 36) u100 100)⟩,⟨(R Z966 u67 67),(R u14 Z2347 14),Z3322,(R Z966 u67 67)⟩⟩,⟨⟨(R u22 (R u14 Z264 14) 22),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2647,Z3691⟩,⟨Z525,(R u63 (R u32 Z1563 32) 63),(R u63 Z2824 63),Z3955⟩,⟨(R (R Z805 u78 78) u96 96),Z2148,(R (R Z3102 u108 108) u122 122),Z4144⟩,⟨Z1019,(R u63 Z2392 63),Z3386,Z1019⟩⟩,⟨⟨(R u7 Z343 7),(R Z1362 u28 28),Z2682,Z3783⟩,⟨Z586,Z1729,Z2888,Z4017⟩,⟨(R u22 Z877 22),(R u44 Z2227 44),(R (R Z3179 u58 58) u64 64),Z4165⟩,⟨(R u7 Z1139 7),(R Z2482 u108 108),Z3458,(R u7 Z1139 7)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u32 (R u22 Z1196 22) 32),(R Z2566 u58 58),Z3570⟩,⟨Z450,Z1434,Z2754,Z3859⟩,⟨Z705,(R u37 Z1909 37),(R u121 Z2939 121),Z4048⟩,⟨Z926,Z2329,Z3302,Z926⟩⟩,⟨⟨Z153,(R u121 Z1265 121),Z2623,Z3619⟩,⟨(R Z487 u78 78),Z1498,Z2784,Z3883⟩,⟨Z758,Z2064,(R u57 Z3015 57),(R (R Z4112 u36 36) u100 100)⟩,⟨Z971,Z2356,Z3327,Z971⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1326,Z2652,Z3715⟩,⟨Z538,(R u63 Z1568 63),(R (R Z2856 u103 103) u127 127),Z3981⟩,⟨(R u65 Z840 65),(R Z2168 u122 122),(R u57 Z3111 57),Z4149⟩,⟨(R u22 Z1025 22),Z2409,Z3424,(R u22 Z1025 22)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1366 u28 28),Z2691,Z3792⟩,⟨(R Z596 u108 108),(R (R Z1760 u97 97) u100 100),Z2909,Z4026⟩,⟨(R u22 Z881 22),(R u44 Z2235 44),(R (R (R Z3184 u30 30) u58 58) u64 64),(R u22 Z881 22)⟩,⟨(R u7 Z1149 7),(R Z2487 u108 108),Z3505,(R u7 Z1149 7)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u32 Z1202 32),Z2580,Z3577⟩,⟨Z456,(R Z1441 u96 96),(R u22 Z2762 22),Z3864⟩,⟨(R u7 Z722 7),(R u101 Z1936 101),(R u121 Z2943 121),Z4059⟩,⟨Z944,(R u14 Z2336 14),(R (R Z3313 u96 96) u127 127),Z944⟩⟩,⟨⟨Z178,(R u121 Z1274 121),Z2636,Z3645⟩,⟨Z503,(R (R (R Z1550 u78 78) u86 86) u96 96),Z2796,Z3942⟩,⟨(R u32 (R u14 Z770 14) 32),(R u121 Z2096 121),(R u121 Z3039 121),Z4135⟩,⟨(R Z996 u28 28),Z2367,Z3335,(R Z996 u28 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z1337 u122 122),Z2660,Z3754⟩,⟨(R Z545 u67 67),(R (R Z1603 u96 96) u127 127),Z2860,Z3990⟩,⟨(R u65 Z849 65),Z2188,(R u63 (R u57 Z3118 57) 63),Z4154⟩,⟨Z1062,(R u44 Z2440 44),Z3430,Z1062⟩⟩,⟨⟨(R u1 Z389 1),Z1388,(R Z2698 u100 100),Z3824⟩,⟨(R u14 Z605 14),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),(R u57 Z2920 57),Z4030⟩,⟨Z894,(R u37 Z2278 37),(R Z3206 u122 122),Z894⟩,⟨(R u71 Z1165 71),(R u121 Z2516 121),Z3510,(R u71 Z1165 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1182,(R u121 Z2532 121),Z3530⟩,⟨(R u65 Z421 65),Z1393,(R u37 Z2716 37),Z3829⟩,⟨(R (R Z646 u69 69) u78 78),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 Z2927 57),Z4041⟩,⟨Z910,(R u101 Z2311 101),(R u63 Z3229 63),Z910⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1239 57),(R Z2592 u122 122),Z3596⟩,⟨Z469,(R Z1469 u30 30),(R u22 Z2768 22),Z3875⟩,⟨(R u71 Z740 71),Z2026,(R u57 Z3001 57),(R (R Z4105 u36 36) u100 100)⟩,⟨Z958,(R u14 Z2344 14),Z3319,Z958⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1288,Z2644,Z3670⟩,⟨(R Z519 u3 3),(R u32 Z1558 32),Z2813,Z3952⟩,⟨(R u32 Z778 32),Z2117,(R (R Z3099 u108 108) u122 122),Z4141⟩,⟨Z1006,Z2382,Z3382,Z1006⟩⟩,⟨⟨(R u7 Z340 7),Z1355,Z2677,Z3776⟩,⟨Z577,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R Z2884 u64 64),Z3995⟩,⟨(R u22 Z869 22),(R Z2221 u108 108),(R u121 Z3149 121),Z4160⟩,⟨(R (R u22 Z1098 22) u30 30),Z2475,Z3452,(R (R u22 Z1098 22) u30 30)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u32 (R u22 Z1193 22) 32),(R Z2563 u58 58),Z3564⟩,⟨Z440,Z1428,(R u101 Z2742 101),Z3837⟩,⟨(R (R u14 Z673 14) u30 30),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2936 121),Z4045⟩,⟨Z919,(R u101 Z2320 101),(R (R u63 Z3235 63) u64 64),Z919⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1248 57),Z2615,Z3616⟩,⟨Z481,Z1494,(R u22 Z2773 22),Z3880⟩,⟨(R u71 Z748 71),Z2051,(R u63 (R u57 Z3011 57) 63),(R (R Z4109 u36 36) u100 100)⟩,⟨(R Z968 u67 67),(R u14 Z2348 14),Z3323,(R Z968 u67 67)⟩⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2648,Z3696⟩,⟨Z526,Z1564,(R Z2829 u39 39),Z3956⟩,⟨(R (R Z808 u78 78) u96 96),(R (R Z2164 u108 108) u122 122),(R (R Z3104 u108 108) u122 122),Z4145⟩,⟨Z1020,(R u63 Z2394 63),Z3388,Z1020⟩⟩,⟨⟨Z360,(R Z1363 u28 28),Z2684,Z3784⟩,⟨Z593,(R (R Z1734 u33 33) u36 36),Z2906,Z4018⟩,⟨Z878,(R u44 Z2229 44),(R (R (R Z3180 u30 30) u58 58) u64 64),Z878⟩,⟨(R u7 Z1145 7),(R Z2483 u108 108),Z3500,(R u7 Z1145 7)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u32 (R u22 Z1197 22) 32),(R Z2567 u58 58),Z3572⟩,⟨(R u14 Z452 14),Z1435,Z2755,Z3860⟩,⟨(R u7 Z710 7),(R u37 Z1911 37),(R u121 Z2940 121),(R (R Z4053 u36 36) u100 100)⟩,⟨(R Z938 u3 3),Z2330,Z3304,(R Z938 u3 3)⟩⟩,⟨⟨Z155,(R u121 Z1268 121),Z2626,Z3620⟩,⟨Z493,Z1499,Z2790,Z3884⟩,⟨(R u32 (R u14 Z761 14) 32),(R u57 Z2067 57),(R u121 Z3027 121),Z4132⟩,⟨(R Z991 u28 28),Z2358,Z3328,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 Z320 71),Z1328,Z2654,Z3733⟩,⟨(R Z540 u67 67),(R u63 Z1569 63),(R (R Z2857 u103 103) u127 127),Z3982⟩,⟨(R u65 Z843 65),(R (R Z2169 u108 108) u122 122),(R u57 Z3112 57),Z4150⟩,⟨(R u22 Z1028 22),(R (R Z2432 u103 103) u127 127),Z3425,(R u22 Z1028 22)⟩⟩,⟨⟨(R u71 Z368 71),Z1372,(R Z2694 u100 100),Z3820⟩,⟨(R Z597 u108 108),(R (R Z1761 u97 97) u100 100),Z2910,Z4027⟩,⟨(R u22 Z882 22),(R u44 Z2236 44),Z3187,(R u22 Z882 22)⟩,⟨(R u71 Z1158 71),Z2488,Z3506,(R u71 Z1158 71)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1215,Z2583,Z3579⟩,⟨(R u14 Z457 14),(R Z1442 u96 96),Z2764,Z3866⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),(R u121 Z2944 121),Z4060⟩,⟨Z945,(R u14 Z2339 14),(R (R Z3314 u96 96) u127 127),Z945⟩⟩,⟨⟨Z179,(R u121 Z1276 121),Z2639,Z3661⟩,⟨Z509,(R (R (R Z1552 u78 78) u86 86) u96 96),(R Z2802 u86 86),Z3943⟩,⟨(R u32 (R u14 Z772 14) 32),(R u121 Z2100 121),(R u121 Z3040 121),Z4136⟩,⟨Z999,Z2369,Z3339,Z999⟩⟩,⟨⟨Z334,(R Z1338 u122 122),Z2662,Z3756⟩,⟨Z546,(R u32 (R (R Z1627 u28 28) u30 30) 32),Z2863,Z3991⟩,⟨(R u65 Z853 65),(R Z2217 u108 108),(R u57 Z3124 57),Z4155⟩,⟨Z1067,(R u44 Z2442 44),Z3434,Z1067⟩⟩,⟨⟨(R u1 Z395 1),Z1389,Z2700,Z3825⟩,⟨(R u14 Z609 14),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),(R u57 Z2922 57),Z4031⟩,⟨Z899,(R u37 Z2285 37),(R Z3207 u122 122),Z899⟩,⟨(R u71 Z1167 71),(R u121 Z2519 121),Z3515,(R u71 Z1167 71)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478469 ok2478469)
