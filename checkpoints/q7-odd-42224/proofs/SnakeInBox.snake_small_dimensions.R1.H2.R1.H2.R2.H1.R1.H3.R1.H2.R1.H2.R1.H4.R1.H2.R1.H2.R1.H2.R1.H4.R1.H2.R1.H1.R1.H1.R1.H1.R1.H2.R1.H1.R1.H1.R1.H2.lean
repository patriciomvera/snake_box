import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2076757 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116558433779736) (lf 155653) (lf 155653)) (lf 2886000675) (lf 14228750533) (lf 2023603)) (node (node (lf 5435957257) (lf 139653010145376) (lf 5435957257) (lf 5435957257)) (lf 130304812884109) (lf 121510599237781) (lf 141304358985951)) (node (lf 47832446984211) (lf 11363446580124630417428) (lf 68725987057741) (lf 3391773)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 876643) (lf 3359063))) (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (lf 99517413499043) (lf 5436448837) (lf 17114783959)) (node (lf 12013707411) (lf 7449600047) (lf 9076798002144061571222) (lf 141304224555201)) (node (lf 1253401) (lf 105015642742935) (lf 139103322218653) (lf 3178801)) (node (lf 12819112095) (lf 96111964126363120197550110) (lf 109412288176133265261609002) (lf 3408225))) (node (node (node (lf 1677860873) (lf 1474612) (lf 1677860873) (lf 1677860873)) (lf 1368201) (lf 14832738445) (lf 8255135803)) (node (lf 46730922074117) (lf 4362477585) (lf 14564384981) (lf 3514795)) (node (lf 972865490711134356) (lf 11585104749883086422042) (lf 69825364451415) (lf 3522875)) (node (lf 35736342732817) (lf 140200551833775) (lf 139104127639725) (lf 3457393))) (node (node (node (lf 918828891648401540) (lf 117660629778496) (lf 918828891648401540) (lf 918828891648401540)) (lf 102815948431523) (lf 6107619411) (lf 1711436586065690716)) (node (lf 99516071190661) (lf 3691405331) (lf 16846135515) (lf 3195157)) (node (lf 1286173) (lf 103916399599773) (lf 12986944728738600517712) (lf 3424585)) (node (lf 106113677893785) (lf 11806208975238511067168) (lf 202317522141232) (lf 3441021)))) (node (node (node (node (lf 1204357) (lf 138548666662936) (lf 1204357) (lf 1204357)) (lf 11208532131) (lf 4765294601) (lf 1728691)) (node (lf 10805715085) (lf 8707709974640019669132) (lf 990909030104334484) (lf 9445881521099733975230)) (node (lf 10256777044239291965458) (lf 103366241173652) (lf 51132995575837) (lf 3211553)) (node (lf 2214846491) (lf 35738356211759) (lf 7449894951) (lf 3490135))) (node (node (node (lf 11074084997) (lf 116559775957036) (lf 11074084997) (lf 11074084997)) (lf 99517413499013) (lf 7315497029) (lf 2023641)) (node (lf 14161207443) (lf 11745452199) (lf 1777753) (lf 3187075)) (node (lf 31337759301641) (lf 1107986125593821334) (lf 139103053652125) (lf 3473717)) (node (lf 14966579355) (lf 106115691405471) (lf 16040943843) (lf 3539297))) (node (node (node (lf 10268778629) (lf 105565330604086) (lf 10268778629) (lf 10268778629)) (lf 96768164659336) (lf 663629) (lf 16980598971)) (node (lf 46732801122309) (lf 12953460911) (lf 14564384921) (lf 3178765)) (node (lf 1269787) (lf 9224227824150620029098) (lf 12913288357382577635358) (lf 3326271)) (node (lf 53328528744465) (lf 9371810785588751548574) (lf 909419) (lf 3359091))) (node (node (node (lf 385055) (lf 139650862661696) (lf 385055) (lf 385055)) (lf 1053944579064422562) (lf 14295916691) (lf 1153060609606910140)) (node (lf 117108525670533) (lf 12550840499) (lf 14698569883) (lf 3277079)) (node (lf 88521223397525) (lf 106115557138589) (lf 12986944727638820388896) (lf 3195211)) (node (lf 106113677861009) (lf 141300197744801) (lf 974931) (lf 3359103)))) (node (node (node (node (lf 1089541) (lf 100066027552796) (lf 1089541) (lf 1089541)) (lf 15235113123) (lf 745549) (lf 8523800663)) (node (lf 11879587985) (lf 3288719399) (lf 103367511432038939215151126) (lf 17249067261)) (node (lf 118208171548823) (lf 1499191) (lf 105181121531399715726917660) (lf 3227941)) (node (lf 2080595991) (lf 69823350956063) (lf 1612353544361918502) (lf 3539291))) (node (node (node (lf 11074183301) (lf 138550008840236) (lf 11074183301) (lf 11074183301)) (lf 3691372583) (lf 100344827939109294114897932) (lf 8523849851)) (node (lf 15944596496403) (lf 16040452263) (lf 6510288983) (lf 3260675)) (node (lf 84628054252200188107210772) (lf 31339772813337) (lf 9298167940976811278492) (lf 3408183)) (node (lf 1318945) (lf 140200686117047) (lf 9224444023324234498218) (lf 3506535))) (node (node (node (lf 24740957888517) (lf 1490998) (lf 24740957888517) (lf 24740957888517)) (lf 58827831877675) (lf 6510223377) (lf 16846250171)) (node (lf 99516071190675) (lf 12953460881) (lf 15101272217) (lf 3162383)) (node (lf 10404368998033204142098) (lf 9224227823600260169882) (lf 140202833862815) (lf 3440961)) (node (lf 87046200935750735069642768) (lf 1581121) (lf 8523735087) (lf 3539315))) (node (node (node (lf 1433759) (lf 138552693194836) (lf 1433759) (lf 1433759)) (lf 11068532859376786292748) (lf 981902380739747986) (lf 2089087)) (node (lf 7822122132367603810436) (lf 12282388643) (lf 68725987057755) (lf 3424537)) (node (lf 121506572230797) (lf 139101174472861) (lf 123710025179297) (lf 3440973)) (node (lf 8264866511433774596240) (lf 1153027620231151776) (lf 1007667) (lf 3473791)))) (node (node (node (node (lf 1409392645) (lf 117658213859356) (lf 1409392645) (lf 1409392645)) (lf 29140078338053) (lf 1925325) (lf 7986667575)) (node (lf 1812127763) (lf 4228243499) (lf 119311441748119) (lf 17249067201)) (node (lf 118209782210711) (lf 93696104730989123407855638) (lf 139103053766813) (lf 3326251)) (node (lf 6375596055) (lf 69823216705583) (lf 7315742763) (lf 3277151))) (node (node (node (lf 1122313) (lf 105565196386356) (lf 1122313) (lf 1122313)) (lf 100067236438178) (lf 14832738501) (lf 8523833451)) (node (lf 46732801122323) (lf 35737416622125) (lf 53332287332377) (lf 3350935)) (node (lf 88520954929289) (lf 34638576050203) (lf 69825498701915) (lf 3522871)) (node (lf 53328528793625) (lf 105015911309471) (lf 68726792478765) (lf 3457387))) (node (node (node (lf 95117487743109) (lf 123157785346106) (lf 95117487743109) (lf 95117487743109)) (lf 10994736874783114616866) (lf 1728595) (lf 1711436586065690716)) (node (lf 117110136283283) (lf 3557187619) (lf 6376087579) (lf 3326223)) (node (lf 120409073885339) (lf 139101174472891) (lf 1144037465621479582) (lf 3547567)) (node (lf 106113677910169) (lf 11806208975238511067168) (lf 7449747505) (lf 3219847))) (node (node (node (lf 2214731789) (lf 138552827412566) (lf 2214731789) (lf 2214731789)) (lf 130303739125925) (lf 12544200349672429731860) (lf 14093884496544902398014)) (node (lf 47830433718291) (lf 1482805) (lf 68725718605853) (lf 3195163)) (node (lf 121508719763613) (lf 139100905906333) (lf 9445746397716005191840) (lf 3424597)) (node (lf 1335331) (lf 5704884293) (lf 13651140118577370775602) (lf 94568200896536))))) (node (node (node (node (node (lf 286725) (lf 117657945423896) (lf 286725) (lf 286725)) (lf 6644097059) (lf 13691822212) (lf 2056403)) (node (node (lf 3288604689) (lf 2064508) (lf 3288604689) (lf 3288604689)) (lf 6936768500368374268044) (lf 990910679573217476) (lf 141304358756543)) (node (lf 47832447049751) (lf 1387137825643986964) (lf 53332555702301) (lf 3490077)) (node (lf 8117414157133615939724) (lf 35738356244527) (lf 811043) (lf 3408215))) (node (node (node (lf 4630814725) (lf 98967589650476) (lf 4630814725) (lf 4630814725)) (lf 12148121765) (lf 6241787981) (lf 17114783927)) (node (lf 14161191059) (lf 11879702699) (lf 1108004270019068054) (lf 17248821441)) (node (lf 18143619768341) (lf 855784546461073558) (lf 139103053717709) (lf 3375413)) (node (lf 14966595743) (lf 96114251522628260181950494) (lf 16040960235) (lf 3440993))) (node (node (node (lf 1188963496839159812) (lf 138550545711156) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1450149) (lf 8707854109071898083468) (lf 17114833147)) (node (lf 46732801155093) (lf 11215908654132681342992) (lf 119311441764505) (lf 3547567)) (node (lf 972861642219094152) (lf 94905178124557991190806554) (lf 69825364418591) (lf 3211583)) (node (lf 53328528777233) (lf 140200551833759) (lf 139104127393965) (lf 3482023))) (node (node (node (lf 918828892453707908) (lf 123158187999296) (lf 918828892453707908) (lf 918828892453707908)) (lf 129205167038635) (lf 5839151123) (lf 208915598770268)) (node (lf 117108257235077) (lf 3959840803) (lf 14832853147) (lf 3227925)) (node (lf 51129237069845) (lf 139100906021037) (lf 106389051217826615441096736) (lf 3457353)) (node (lf 123705863938201) (lf 1441187618644951072) (lf 202317387923504) (lf 3473789)))) (node (node (node (node (lf 1335429) (lf 139648178307096) (lf 1335429) (lf 1335429)) (lf 11476967587) (lf 5436383241) (lf 1126035161941164210)) (node (lf 10805715081) (lf 8707709976289488437388) (lf 990910679573102740) (lf 9445881521099197104318)) (node (lf 100615582834835) (lf 99517749035156) (lf 68725718556701) (lf 3359011)) (node (lf 2214846487) (lf 35738356211743) (lf 7449665575) (lf 3539287))) (node (node (node (lf 13221568645) (lf 117659287601196) (lf 13221568645) (lf 13221568645)) (lf 1368103) (lf 5167947789) (lf 2105561)) (node (lf 14161240211) (lf 12819226795) (lf 53332287348821) (lf 3195139)) (node (lf 31338296188949) (lf 1107989974220062870) (lf 9298167940976811344076) (lf 3506485)) (node (lf 12819095703) (lf 140200686117051) (lf 16846282987) (lf 3359079))) (node (node (node (lf 10268844169) (lf 116560447045686) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 6510223437) (lf 17114816747)) (node (lf 83417800140907063963435012) (lf 12953460909) (lf 15101272277) (lf 3195149)) (node (lf 32437673631771) (lf 9224227824150620029082) (lf 123710025195735) (lf 3350935)) (node (lf 53330676293657) (lf 9371810785588751483038) (lf 8523735147) (lf 3424627))) (node (node (node (lf 148437157003280) (lf 117661971955796) (lf 148437157003280) (lf 148437157003280)) (lf 1417261) (lf 14698602707) (lf 1153060609606779068)) (node (lf 117110136348821) (lf 12148170915) (lf 9224371956933029675162) (lf 3326231)) (node (lf 88521223397517) (lf 139101174472885) (lf 123710025212121) (lf 3244363)) (node (lf 123705863905425) (lf 141300197630113) (lf 974899) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (lf 8338730055520019054755) (lf 876635) (lf 8523800631)) (node (lf 7674638256168252833928) (lf 4228259887) (lf 103367511405016791359471638) (lf 141304359002337)) (node (lf 118209782161559) (lf 31339772698647) (lf 139103322218715) (lf 3227943)) (node (lf 4228112411) (lf 34638576148527) (lf 1612353545167224870) (lf 3277149))) (node (node (node (lf 13221666949) (lf 139649520484396) (lf 13221666949) (lf 13221666949)) (lf 1324087980348203042) (lf 14027432133) (lf 8389615723)) (node (lf 29138736029715) (lf 16040583343) (lf 53332287348761) (lf 3285391)) (node (lf 84628054252196339615170568) (lf 35737953558553) (lf 9298167940976408625308) (lf 3424567)) (node (lf 35736342749213) (lf 140200686117039) (lf 1941613) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 138550679928886) (lf 42334217805837) (lf 42334217805837)) (lf 32438747488291) (lf 6510223377) (lf 16846119099)) (node (lf 117108257235091) (lf 1466419) (lf 1008925627905638552) (lf 3211535)) (node (lf 10404369013426501148690) (lf 106115557187765) (lf 140202699612375) (lf 3473729)) (node (lf 87046201075363972919820304) (lf 35738356228145) (lf 8523735147) (lf 3252619))) (node (node (node (lf 11678236816) (lf 139652204838996) (lf 11678236816) (lf 11678236816)) (lf 11068532859376786243596) (lf 1744981) (lf 69826438225983)) (node (lf 7822230220957683957892) (lf 12282388627) (lf 53332555816989) (lf 3473689)) (node (lf 88521223348365) (lf 103915996946589) (lf 141302345490593) (lf 3457357)) (node (lf 8265006124671624773784) (lf 9445602264933595480224) (lf 811091) (lf 3506559)))) (node (node (node (node (lf 2483134469) (lf 123155772080156) (lf 2483134469) (lf 2483134469)) (lf 1315075282931302404) (lf 1925339) (lf 2089207)) (node (lf 82814444134824463330082835) (lf 7449468971) (lf 122610110881943) (lf 141304358772929)) (node (lf 819742003801809042) (lf 93696104703966975552176150) (lf 139103322218709) (lf 3391789)) (node (lf 6375858207) (lf 69823216705567) (lf 7449960547) (lf 3318163))) (node (node (node (lf 13745036271621) (lf 116560312827956) (lf 13745036271621) (lf 13745036271621)) (lf 11208532105) (lf 15906480325) (lf 8523833435)) (node (lf 29139004497941) (lf 4362477615) (lf 5973385241) (lf 3416479)) (node (lf 119307817394327) (lf 11585104751532957909034) (lf 69825498701911) (lf 3359035)) (node (lf 53330676293663) (lf 140200551866551) (lf 8389501005) (lf 3285391))) (node (node (node (lf 95118293082253) (lf 1523770) (lf 95118293082253) (lf 95118293082253)) (lf 96218878664867) (lf 5839167571) (lf 208915598884972)) (node (lf 86321931657349) (lf 3557187603) (lf 104576584825608357357961242) (lf 3358995)) (node (lf 120409073868947) (lf 103916399665325) (lf 1843297) (lf 3227973)) (node (lf 123705863954585) (lf 1441187619047669808) (lf 202317522370640) (lf 3375485))) (node (node (node (lf 5435957261) (lf 139652339056726) (lf 5435957261) (lf 5435957261)) (lf 130304812916909) (lf 12544182333624451366932) (lf 14093884496544365527102)) (node (lf 30238650343447) (lf 31339638464533) (lf 53332555767885) (lf 3244315)) (node (lf 121508719730837) (lf 9298023808194401632412) (lf 9445746397716005126304) (lf 3473749)) (node (lf 2617548835) (lf 5704818693) (lf 2056439) (lf 98966247473176))))) (node (node (node (node (node (lf 286739) (lf 123155503644696) (lf 286739) (lf 286739)) (lf 6644129827) (lf 712775) (lf 2056371)) (node (node (lf 5436088337) (lf 2080894) (lf 5436088337) (lf 5436088337)) (lf 8707655931444491223180) (lf 990910679573217428) (lf 9445881521099734106334)) (node (lf 10256632915856673923090) (lf 1387139475112755220) (lf 68725987057693) (lf 3522845)) (node (lf 8117414155484147122316) (lf 35738356244511) (lf 15772442787) (lf 3424599))) (node (node (node (lf 78582687194285503361908741) (lf 100067101294636) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 11611185285) (lf 5436448781) (lf 16577650871)) (node (lf 10403111059) (lf 12819243183) (lf 1108007568621101206) (lf 1157564759124213952)) (node (lf 13745439023113) (lf 1107989974220161190) (lf 121510330736797) (lf 3391797)) (node (lf 10671579287) (lf 106115691405495) (lf 15906726115) (lf 3490145))) (node (node (node (lf 84122371432581) (lf 139650057355316) (lf 84122371432581) (lf 84122371432581)) (lf 1351817) (lf 1712209) (lf 16980599019)) (node (lf 29139004465157) (lf 11879702701) (lf 15101272279) (lf 3383707)) (node (lf 972865490711134344) (lf 138001528610971) (lf 12913153249393756520478) (lf 3244351)) (node (lf 53330676293661) (lf 7084410014100092207262) (lf 130307833036972) (lf 3506545))) (node (node (node (lf 253969) (lf 1572928) (lf 253969) (lf 253969)) (lf 129205167022243) (lf 14430150867) (lf 139105067180221)) (node (lf 117110136316053) (lf 3959840787) (lf 14967070931) (lf 3211543)) (node (lf 10478164982626875818004) (lf 139100906021021) (lf 12986944728738600517664) (lf 3490121)) (node (lf 106113677893777) (lf 106115691421873) (lf 1007735) (lf 3506557)))) (node (node (node (node (lf 1335443) (lf 94568469331996) (lf 1335443) (lf 1335443)) (lf 15235063971) (lf 1477229061658427460) (lf 2023543)) (node (lf 11879456905) (lf 1433647) (lf 1761367) (lf 9445881518900173848766)) (node (lf 118207768879251) (lf 846776247694688404) (lf 68725718491165) (lf 3457315)) (node (lf 4228128799) (lf 69823350956087) (lf 1612353545167454278) (lf 3359067))) (node (node (node (lf 10000375941) (lf 123156845821996) (lf 10000375941) (lf 10000375941)) (lf 30239724199971) (lf 7315628109) (lf 17181884632)) (node (lf 7748434236364146507923) (lf 16040452267) (lf 5973401685) (lf 3227907)) (node (lf 84626873552489231146975240) (lf 9076653868811560468630) (lf 8265136760400524181660) (lf 3522869)) (node (lf 14966579351) (lf 106115691372719) (lf 16040943787) (lf 3424615))) (node (node (node (lf 83572548509828) (lf 117659958689846) (lf 83572548509828) (lf 83572548509828)) (lf 32438747504683) (lf 5436448785) (lf 17114816731)) (node (lf 83418980732527781374738436) (lf 11879686289) (lf 123709622493337) (lf 3244301)) (node (lf 32437539397651) (lf 9224227824150619963546) (lf 140202833862871) (lf 3375425)) (node (lf 53330676293649) (lf 9371810785588483047582) (lf 1040495) (lf 3473779))) (node (node (node (lf 1302673) (lf 123159530176596) (lf 1302673) (lf 1302673)) (lf 11068262641749675245580) (lf 14430134419) (lf 1139548160517701820)) (node (lf 117110136283269) (lf 12148170899) (lf 1810525) (lf 3375385)) (node (lf 121506840682651) (lf 106115557073053) (lf 141302345490653) (lf 3260747)) (node (lf 123708011454617) (lf 869299194305052832) (lf 1007715) (lf 3408255)))) (node (node (node (node (lf 2483101701) (lf 105563585773596) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 181426532859980) (lf 974935)) (node (lf 1543675923) (lf 7449485359) (lf 103367511432038939215052822) (lf 141304359002305)) (node (lf 100615985488019) (lf 34638307581975) (lf 139103053766869) (lf 3195179)) (node (lf 6375596059) (lf 34638576148511) (lf 1925227) (lf 3211615))) (node (node (node (lf 13221798021) (lf 100067638165556) (lf 13221798021) (lf 13221798021)) (lf 12282290339) (lf 14832771277) (lf 8389615707)) (node (lf 46730922074131) (lf 8781505959783715651750) (lf 5973401625) (lf 3293443)) (node (lf 84628054252200188107210760) (lf 35737953542169) (lf 1826911) (lf 3473719)) (node (lf 53328528793629) (lf 140200686117023) (lf 8389501035) (lf 3391851))) (node (node (node (lf 9887797112474236461060) (lf 139650191573046) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 58827831861283) (lf 15034097868) (lf 2072701)) (node (lf 99516339626131) (lf 3691421747) (lf 6376104027) (lf 3244303)) (node (lf 102815008792731) (lf 106115557187757) (lf 140202699579551) (lf 3506497)) (node (lf 88521357631641) (lf 35738356228129) (lf 16040935598) (lf 3449251))) (node (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 97318390292645) (lf 51132995624981) (lf 14093884496544902529118)) (node (lf 1237015) (lf 12550824099) (lf 68725718605909) (lf 3490073)) (node (lf 121506840682645) (lf 139100905971885) (lf 123709890961569) (lf 3375445)) (node (lf 8265006124671624741008) (lf 1153027620231053472) (lf 811059) (lf 3539327)))) (node (node (node (node (lf 4630618117) (lf 1277980) (lf 4630618117) (lf 4630618117)) (lf 11611185315) (lf 15705260236) (lf 2023639)) (node (lf 10134659219) (lf 4228243495) (lf 1108007568621101266) (lf 17249050849)) (node (lf 963857191877664914) (lf 105015642841255) (lf 123709890928797) (lf 3457325)) (node (lf 10805829787) (lf 69823216672815) (lf 7449960491) (lf 3342687))) (node (node (node (lf 1140924421) (lf 117659824472116) (lf 1140924421) (lf 1140924421)) (lf 1368229) (lf 13758931085) (lf 8523833403)) (node (lf 46731190542357) (lf 35737416605713) (lf 6510288921) (lf 3449251)) (node (lf 88520954912905) (lf 11585104751532957909018) (lf 53332690001951) (lf 3391803)) (node (lf 35736342732825) (lf 140200551866543) (lf 8389500973) (lf 3375473))) (node (node (node (lf 95118293049477) (lf 138550948364346) (lf 95118293049477) (lf 95118293049477)) (lf 102816082665643) (lf 6107603027) (lf 208915598884956)) (node (lf 99516339658901) (lf 3959873587) (lf 14967087323) (lf 3522835)) (node (lf 981871590655615122) (lf 103916399665309) (lf 53332690051153) (lf 3375433)) (node (lf 123708011454623) (lf 1441187619047669792) (lf 202317522370608) (lf 3391869))) (node (node (node (lf 2214731785) (lf 1835104) (lf 2214731785) (lf 2214731785)) (lf 130304812884133) (lf 12544200348022960848916) (lf 14093884494345342271550)) (node (lf 47830836387863) (lf 1387139475112869924) (lf 68725987057749) (lf 3277083)) (node (lf 6936696433977169445004) (lf 9298010295745849426076) (lf 9445746397715736690848) (lf 3490133)) (node (lf 2885984291) (lf 1459212463857246212) (lf 2023651) (lf 100065759117336))))) (node (node (node (node (node (lf 141839281831940) (lf 1245208) (lf 141839281831940) (lf 141839281831940)) (lf 87650737709102135901454371) (lf 5436399685) (lf 1859795)) (node (node (lf 5436219409) (lf 139654889193596) (lf 5436219409) (lf 5436219409)) (lf 8707709976289488486540) (lf 972894631594852500) (lf 9445881521099734106302)) (node (lf 10256777031044749778962) (lf 103366241173668) (lf 68725718556749) (lf 3178785)) (node (lf 8117414157133615890572) (lf 69823350956091) (lf 15705333922) (lf 3473751))) (node (node (node (lf 10000343173) (lf 105564659515436) (lf 10000343173) (lf 10000343173)) (lf 12148056197) (lf 6241755205) (lf 2105591)) (node (lf 12013723795) (lf 16040468655) (lf 1108007568553951382) (lf 3162371)) (node (lf 18143619768329) (lf 1107989974220161174) (lf 139103053717661) (lf 3424565)) (node (lf 12819095707) (lf 106115691405487) (lf 15906726059) (lf 3514795))) (node (node (node (lf 9731907717) (lf 102266795671606) (lf 9731907717) (lf 9731907717)) (lf 1450121) (lf 6510223437) (lf 16980599003)) (node (lf 46732801187861) (lf 106114751783085) (lf 123709622509721) (lf 3227913)) (node (lf 972865490711117960) (lf 7010609527555859234970) (lf 12913288357932669026334) (lf 3277119)) (node (lf 35736342700049) (lf 9371810785588751548590) (lf 1957999) (lf 3539313))) (node (node (node (lf 385041) (lf 138551351017536) (lf 385041) (lf 385041)) (lf 1053937981860438178) (lf 14698586323) (lf 1153060609606910172)) (node (lf 99516339626117) (lf 12282405043) (lf 14967070875) (lf 3227927)) (node (lf 10478164982626875768844) (lf 106115557138605) (lf 12986944728738332016672) (lf 3162443)) (node (lf 123708011454621) (lf 141300197744817) (lf 974947) (lf 3539325)))) (node (node (node (node (lf 10872832132) (lf 98966515908636) (lf 10872832132) (lf 10872832132)) (lf 11476983971) (lf 1477229061658427400) (lf 1040503)) (node (lf 14026940553) (lf 3288719403) (lf 103367511432038939215151174) (lf 9408965512754617893054)) (node (lf 100615985504407) (lf 103366241058964) (lf 105180088500219139439820828) (lf 3178789)) (node (lf 6375612447) (lf 69823350956079) (lf 1612353545167454246) (lf 3490139))) (node (node (node (lf 13221601413) (lf 1409068) (lf 13221601413) (lf 13221601413)) (lf 3691307043) (lf 7315496973) (lf 2056315)) (node (lf 1220629) (lf 12819226791) (lf 48934106603545) (lf 3252619)) (node (lf 84628054144109948558278664) (lf 35737953558581) (lf 9298167940976811344028) (lf 3359031)) (node (lf 14966841503) (lf 106115691372703) (lf 15772442795) (lf 3457383))) (node (node (node (lf 24740957921293) (lf 123157516910646) (lf 24740957921293) (lf 24740957921293)) (lf 32438613270563) (lf 794705) (lf 17114816699)) (node (lf 86321931657363) (lf 106114751766673) (lf 14564368537) (lf 3326221)) (node (lf 50031738724379) (lf 9224218816401005428890) (lf 123710025162911) (lf 3408193)) (node (lf 87045020344130017658339344) (lf 9371806279240076607646) (lf 909359) (lf 3506547))) (node (node (node (lf 1433745) (lf 1736788) (lf 1433745) (lf 1433745)) (lf 11068532859376786292772) (lf 14698569875) (lf 1153060608667254972)) (node (lf 6641530511650192507012) (lf 12550856883) (lf 53332555817045) (lf 3408153)) (node (lf 121506572230805) (lf 139101174472877) (lf 123710025179345) (lf 3342667)) (node (lf 123708011454609) (lf 1153027620231151792) (lf 1007699) (lf 3441023)))) (node (node (node (node (lf 4630585349) (lf 116558702215196) (lf 4630585349) (lf 4630585349)) (lf 29140078338083) (lf 1794253) (lf 974903)) (node (lf 1812111379) (lf 3154468903) (lf 122610110882003) (lf 17249067233)) (node (lf 118209782145171) (lf 93696104730989123407855654) (lf 121510733455517) (lf 3309867)) (node (lf 4228112407) (lf 69823216705591) (lf 7449976939) (lf 3244383))) (node (node (node (lf 7231862348606289805445) (lf 102266661453876) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282355879) (lf 15906513101) (lf 8389615675)) (node (lf 29139004465171) (lf 1450033) (lf 6510288981) (lf 3326211)) (node (lf 84628054252200188107194376) (lf 1531963) (lf 53332690034775) (lf 3506487)) (node (lf 35736342749209) (lf 105015911309487) (lf 7315742765) (lf 3441003))) (node (node (node (lf 9887797121270329483268) (lf 117660227125306) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 10994520702001000833058) (lf 14027423888) (lf 68727732019293)) (node (lf 117108525670547) (lf 3959857203) (lf 6241869851) (lf 3260687)) (node (lf 102814874558611) (lf 106115557187741) (lf 1008928926708973726) (lf 3522881)) (node (lf 106113677910173) (lf 35738356162593) (lf 17047609518) (lf 3187075))) (node (node (node (lf 1140957193) (lf 1753174) (lf 1140957193) (lf 1140957193)) (lf 103915460059301) (lf 12544200349672429731908) (lf 14093884496544902529086)) (node (lf 30238247673875) (lf 12550824083) (lf 51133398294557) (lf 3522841)) (node (lf 121506840682637) (lf 139100905971869) (lf 141302345474209) (lf 3391829)) (node (lf 8265006124671490523280) (lf 1153027620096835744) (lf 679987) (lf 85772107743256)))) (node (node (node (node (lf 2483200005) (lf 138548935098396) (lf 2483200005) (lf 2483200005)) (lf 12148056227) (lf 1679437) (lf 2023607)) (node (lf 10403094675) (lf 7449468967) (lf 999917878962176150) (lf 17249050817)) (node (lf 963870386419851410) (lf 100617327796375) (lf 139103322218701) (lf 3522861)) (node (lf 10805829783) (lf 69823216672799) (lf 7181459499) (lf 3375457))) (node (node (node (lf 1677795333) (lf 123157382692916) (lf 1677795333) (lf 1677795333)) (lf 1450151) (lf 15906611405) (lf 8255266875)) (node (lf 29138736029701) (lf 4362477613) (lf 123709622509781) (lf 3490053)) (node (lf 720660063086346376) (lf 11585104751532957843482) (lf 69825498701855) (lf 3440955)) (node (lf 53328528777241) (lf 140200551866527) (lf 68726792233005) (lf 3408241))) (node (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (lf 129204361732267) (lf 5704933395) (lf 1711436586065690716)) (node (lf 117108525703317) (lf 3691405347) (lf 14832853203) (lf 3178773)) (node (lf 981886983952621714) (lf 139100906021045) (lf 53332690051105) (lf 3408201)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 1657385143260282928) (lf 3416479))) (node (node (node (lf 3288473609) (lf 138553498501216) (lf 3288473609) (lf 3288473609)) (lf 130303739076749) (lf 12544200349672429617172) (lf 115457101795695841518534718)) (node (lf 47832447000599) (lf 1387139475112869908) (lf 53332555767837) (lf 3326235)) (node (lf 8117288054694580748428) (lf 1564735) (lf 9445746396616225063072) (lf 3539285)) (node (lf 6644080675) (lf 117111747289221) (lf 2023635) (lf 105563317338136))))))
set_option maxRecDepth 524288 in
private def p2076757 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6ac03943ad875e0eb40394a4185a224ba51fc6230b571a2c34485ab0ba928f61e083c300e51a3605782fe8d171a342fd868a9477197451cc5ef08ed28de1688072946b116c2494533889e178a297c533082e14ba519c5eb0bd22892393c2ff03ef1c9c0fb865c894303d429a84a0946316b41334a2f843a09841414a2d85ae0c0a515c4610a6e123a3c2c6310cf11d6e3e9875a8d8f1f4c36346bd8d7a1e12514c4a3094a11ac2ac4a2790f6186442a47dd8c2e215235dc6bb0fb904f616583ee809b022c013813d0099289617f88cd919a11e2511c6371443141432e476f8ede105250fc6c513cd287625c80c3142d286e174835b0619286609a88a707c5285e09b8a158e4a0bfa509c5ff09052846228840e941f281c4c3865c941b0c2c3048486941700ac0264a098b02160c44c4a0789fa11e2502c33307020b741ec8a039156279a500c5ef08f127fe07d80f7114527f6115832893f70c044fcc5f708f127de33089f5930e11e24f9c6a313e3131431649ef889e27b632d89eb91de178a4f4c2351209279e07f86190631279616782c700e524d60df85688def12f44ea46f5926a1bd2378c7d50de11b0e36186f693c7132c31646d38da601aa4f0c37f07e906a60d4815e93bf017c14449dd8eae0f7a4edc6431109276647c856893af1a7444049d5889e15a23b5c76b082923460de83dc8eef23443bb49d38226128a4e8c55f0261273e25c81cb0261270605289c0939b132431649cb81ea0c9a4e4c4d10c59271e0898326938b030c23d4139827209224e1c23506491db63c986b3882a1acc3b649c1834a057a4dfc7a70de926f6194832501ea0dfc09883d9114f229c37849bb86c6098c14449b982260ca24dbc2bf0b7a26d24b0c637072e184c4b0865a936b18dc1c0865b11660f6a4d9c8ab07b526c606183048f031fac3c049af83d20b441fa49ad86a626ae17483068e8f01ac1d186d70f761d1a4d4c1a3134f024403946df800e033435387d70dbd26961b5866a8a97152c235849c934706c41ee49a1871a0f6a467c8cf0e751fa63f487eb0e45267e1d886868ecf024415380728d531aa43b38414933b173429d867a93370b5c17e49998fb21aaa4cbc6310cb5265616b8303132722f432d41f78faa1f820f9c1f300da07da4c8c07f00fa0f824c7c1a909ce15624c6c45b092119f606184bb05fe17dc23d467b8cfa179433d498b8c7a0cea4c4c5eb0be219e24c3c7e10ef31f543bc49858c260e5c18c49838be219724c0c70300e605541dc834a8e070974381447d88ba13d423e497f8b9a176a4bec625064d25ee34a88fc8ed31da420a497985ba0e0419e497786b60d2a381c3b706911b06360870292eb1a443354973877a0efc03949718d2625be2a686210d1124e6130834e8d731ae43b743a7874e24e24b6c53b0cf1255e0ce834b069e06844ab496b858a01ca4b4c3650cd5259e1dd83269277181c24246bb8d7624ea4b2c37f07bd258e29383710cd5258633c895f91ce1f6a4aec3b3076a01ca488c4fd0ad11eae48887aa92b708dc0394959919a11ea4abc2ab00e5255648f83e292a708844a447018fbe1c024a8c3e3123e0c124a7c4ed0ccd253631183c3064d252e21d84390ccd25261ba8306928f190c33343518c9e0d424a2c50b128718dc32e49418bde197249fc5fb069524f61d886230d0d24ee3d0856892730ea40394931846e24c41d689378c020caa49ac7a70fc924ce15281a100e524c61d683228e0b1b0c382471d8f861c72497c2c900e524b610f83069257119c24246bd8d7a1e8a494c50502cd249e22d847a924b1b9437cc7d90df11c6e3ef871a92470dac184492185da034418448f391e61dda48fc8910e9d1c563ec8714916f22dc380491d90ca07b60f6887c9237187c316491991aa0f7a48bc675122b239c3cf49138c3a130431649118fd61ef2487c3970cf12436098872f8e5e1fac376490b80d6105436989098fb21da2483c41b0a612416192832903560472362c72f0d8a240e3a683dc9203147424248ff8a4e19aa47ec6430cd123ee45983e291f31d543d2c7a70f4923de2b288f58fba23ce3ef87a091e3119425148ef91621efa476c8e70f7923ae17680d90611235646a87e88f5b1f543d647398d861ce2474c4ff038a1592473c7eb0fd123963d687d50fdd238e173832691c3192430548df8f56163a46ec7ef0e671f5439948db8fde23663ea878491af119c30548d58fd61d32396c6c30e59234e232849c826704cc392c72511a31f7c37747c98bf219743e488cf8fd61f6a466c77d0e55232e069846909092326285865c918f1f242fc48c581d60c3236cc06b0d721b62461c5050ac923061078238917f07740f78072917b22543f0477d8d821df245dc2d705fd22d60e588b4917322cc1ee48b78fbe1d3a45ac3dd0cba22ce3a788b18fbe1f72457c4cf0c5922b63f587aa91571d34454c7eb0e5d229e3ea8750914b059c0b28051029a052c451c00700d61aac3ec86d28d5f001c356c6af0d59228616a82fe8eaf1b0c3ab489f8a2a148c20e489d8fbe1dda44dc06d00de0f1244cc007082a1ab43e9876a912f146c33348958d7a1c9a449c6370cb522463ef8724911f088c183488d843e089c007420b8416003a445c5190a521072281c44b0a0615a2279c4f30a6e1592444c2bf07b51fee19783330ff5) (q (ReplayFast.packedGroup 6 0x249a592c37301aa0c32591c2e706152c764a288f516392c862578a48963f12e422981c912212c7625d844f037e244258dc39705ba2a3c46e89e695270c24018822115252c661d683f0962f12e450348b589fa22d21cac39507261ad258ac8b10cb92c4e3f0877908ed2c461f883f7059e2572587c18b03321592586c38507ba062419e4af785ba03ec57b4b0b8be61642584c2e306812c1e183830f05da0bac5734b05838e0f8a581c81b06e620b23b6c5cb0ced143e3b6850e8323064419e4b0195d2206a1a1c8c7040a0d0a57fc5070b76196257ec1c715552bee020813695f3071c35a4af7872a0c6257ac1cb07b927f607a89fc873f0e7c1ce86d295e71f343b54af1838615a2577c1c507b92bb656b847915d7109c56e4ae981aa2b9e073800e95cb13bc2b24ae385ce0c22210c423084211fa570c37506ee203256fc4270eb111ee22584fb0ac1109e23c842708f52b7635987930a21136e22e814f09ee2b5c26d4adb836e0e141ee4ad9836e06640984ad788ba135423c4ad5818622ea569c99902112b460c6818f0cf1074e38381d2957318f429f8ab8959f18f41cc8acd8ba219da4f8c61d13e12b2e0738ac984520c3a54cc61301fe14ec54c4ac787020f743a688e715892ab60618aac958b0e1c54647c5837e13fc22787c495870c24104803115252b063d78728957f14d455ec5cd0c1e19d255dc45d09de11e255cc39b0cf123b647685dc956f247c17e4ab588a6159a559c3770cd52ac635486c8955f0fdc1f883af13c90cb607a832c955b22ec1c38aa89557255445d4aa9923e0f7254aca9509452a9e29f8108954b0e3c1c886b4954718f41c3896c9543168c2ea4a9f864a0ca40d58a9d813a047254dc1cb037a206a54cc45b0972273c2488a978f021bb254ac1190ab212723e2c7c50bc12a4e06a800e952312e405e84ff08f12a3e31e896c951b18f453f4a8b85ce0c1a544c67511b6123a543c2a70ba92a1627784fb0edd2a0e31e838707b6235646a8a7e950311442238a7c8f8b1f143d2856892db18444b64a7f8c1e173433b49d181fe116c25c87230e561e044df877d0e96274423c4a7d8a7214fc4854207849e160c10346bf88be03dc35f4a7b88be11e253cc69f0d2221a253bc0c305fd1d8e1758221060d1bce3b186f294eb003c539c2ed01aa0c2238bc44b121509662ce8007800e1c5c12c4a7182a224940834a6f91ce19da536c9e70e9629ae1bf85350d1129a612688a294cb0fec23f4a31914e04da4cac613062d26060d280a5023d25ae1b0805b050524fe30184848fd70aec2da890a8fbf1b643ce47d9859a25aa3ebc2ef04c2087411a82130bfa0ca4192810f076e01cc02582cd04911f5616583ec8fa7098437d841c8fa30b543da82ff11221cc2275c65309d50d4617783bb06a11f3e17b82f5001d1f3616c82db0d5d12263e68441050e10f424447cd887e10ec24447cb808e024a3e0c355058e0b3c3e047c38c0224fa3e0c3a70f7701cc0aa834682b7138c329815b0f730bd41a747b78c1212223dac2d506311ece16a831682b7194c007815b05ee0d3a0adc15b001d1e9e131841c8f370d844c047698c6e26523a5c61914611ade3a586b68e931d2c3a446ff8e961bfa375c74b0dd51b3e3a586ce800f1e6c00346b18f761ac2389c7d30e251c463e987108dcf1f4c37346e38fa61b8a3acc7d90ed11aae3ec86aa8dc31f6437046cb8fb21b2a035c7d700d5026e3ac809a8e3f1d6438f47738faa1dca3b0c7d50ec11c2e3ef870a8e7b1f7c39e46db8f4e1b6a012c7a700491e263d387888ecb1e9c3b2470d8f861c3236ac7c30da91b463e186d08f5f1f0c3e047918f861eba3b1c7c30ec51dc63f5877089b71fac26d42078fd6081a35fc7eb0d7d17e63e685f88f1f1f3c2fc478d8fa217e23b9c7cb0bf116863db85a08ee31ecc2d0470d8f721682385c7b50b41136e3c684da8dbb1e4426d46db8f1e136a218c77108611b563b98430840f1c2c10346d18e1a081a04dc6dd01351afe36d809a80d71b4403546b58daa01aa012c6bf0049001e35a80068d631ac400346b78d6e001a203c4b1080d26061778980946312bc532494d878625324ddc5c113751c0e1778702930b0b744c2490987762422471c61f11c5254e175895291830aa446042ad855a28c2533ca010cb91a6e1d8869b07e9299622d80ff0921298e374834d869a01aa4ccc00713321b92393c50b0e4d2426311864f0d1d105620a89090f291aae35580069267011c12442b58b8e0ad23a0c7590e811cee3f5873a81230244499470f822e0c9a353c00704361a9c3eb870e918f1fac463471984c20d2237dc65106911ab606483c982a2001c35686fa878f0f2403883c68d73096420a86b90e3129863128119064d25363118551129a297e302868889c3138426e868893f327e417f4441887e11041434a5d8cba296e45e830494b327d432e4a578226127a529c2ef06c2294a52ac2ef14a71944131834894a319442d185a70d0e18041a44a4f85960fda383c70700d5101e2b08407091d073e03581cf0e0f1b443eb8706879f01bc03683ce8e4f031c3934a4d8b8e1782252c263068d127e24f85ff09491b5e318865c869b1eec36b4347869a18141a34a4b89c2138c1a548df8fd6237a524c45b08f1291e1938325021e256a522c237064907de31881f69487) (ReplayFast.packedGroup 6 0x36400742ab8b5e0aac133439f8c260e7c369853f0cf12e3e5c785648ff71fec3fe4c3586e60c3a41ccc351072212261ac335186930de0f883f4900b201461b886d096621aa61bc4b9095e21d2402c801100a12ac401483990720cc43ff4c358ff620d2147c1cd07ae0cec0fe828f114506960d2811c986702fc01f813694df18c430785cd132e2cec3ed83d314dd30c639588950efa1f845334c2f8a162c8258cc50511ed28863188a2092ef0cd41ee493785d225da191c9370645269e2028611096214ec58c85ed0be62a220cec19d134d30b6329841c98570aac15782129853280432c48c586e62312613c2d105920eb4039810f06552fd627c8bf4984b051c0cf814298470a54148858e983f079460f4c2185e60c9260fc1d700e5307603f80810bc5306e1d8862307e20fbc52f8766971b13742708b8d0d091aee35d866295531a641658b1104460d9c183830f07de0bac02683b304720922460c8c104910496092812715520bfa460c8c105052fee23284c109091fae1c587eb09e22fea60cc6330b72196a3f5c65d0cc618d43f54c1783960f8a4d4c7990a9125063d289d48b570b44164861b0d3225741f889a90b55165e458889d09fa250458b450f86120bb44464133895e03fc16a80c3026629da216c2d50c2618c407f89e70fa21cc439980bb11621fbc4cb865d0f0a19dc26a842d0b2e143a60ac2c10fd716ec3f54c1389fa2752608c4a90c59303e202849497bb0bfc5ee865c8e6b185c07f84b5080a303c24985f70be60c6c39a8590981f185c3c587870e721e4418d85f50b2130362a6849d093e180c236811b03561a22605c1cb181312e427e8564980f17dc24949158cf224542b24c058c2e03fc601c4051469300605a80c10d552ffe27a890a97fb02c435748ed94fe17344764a2b8c6a28ac5f1865c97f714045e84b0784460dcc5834bf983c2037c0a04bf789fa19725fac6350cb92fce2808bf18b76198a5f7c5e313d627b43e384f10a0218cc3ab8bec91df18c432c88ef12fd2fb61ed83e316ca0e240e6890a97d717344724be98bfe22ba5f3c61b0d3222ba5f2c61b0d3218b25f1c8b10f052ef65de856097c314f429b890a96c3072c5b04bdf8c3e22ba5eec0af09da12125edc6d30d6a1aac3e680b305fd235e2c388d697b3192c32685570baa1a2a52fc19f0346297a4f5c9eb0cc5233606188cd0fce1f84396877913f1233606189830cba29dc2f788cc97af126c1934bd588c2150430885cd080a2a225e9c38f0722242a5e7c5b5179d2f4615d87eb12162f3e319865a8ba317445e6c5cb1215283e22d84fd141d2f2e22d80c3140d23de47b865c9793239c3c248f591ea19725e3c44f12fd2f16112805d05160a0c2d38268963f239c53f412b889e13f431886590fc21f8c3f287790f5e1e942ed8b1f0ad217442e5812b03722cc25c7cb8f0f41239653f88e50b25041604a8104978710142074bc18226274c24f86090d060c9a4f9c11313e52efe32c88f50ac12ef635e848e97772cf41934bb98c3e28a60898a28941b03945064a5f94be0c9a5dbc241028927ce264861f123627cc34c8a28976b113c2b3490d921a1ed25d9c4a3093a06b404e811a97272e4c57a4bb194fe17b42c64b9b8e6e1ccc3c487ef17352ebe47c85669453127c2518a290c1206bc530494984462522479c8f30ac92eb603586c900a92eae0a28147013a047a5adc3e116b6177a5d1c63917452ea622d848e974f11942414ba58b9a29fc33d863914f92e8e31d890a974317cc2c64b9f81c6121c01581428e2f114c38b4b9d81fe12cc4f385f709212e6e24885ef12d9285650a813097330b5406189d114ed27764ee87a88f571eac2f04b978d0a1a1c29a837f0ace23e41f04b95838a031c1f18b93923e0bfa5c8c6470a2a19aa5c7c89d08f11eae3d5858c971b0ecc2ea4b198b1a1ec43d687890fde123c2f78b34925f2e2c58c83ad03ae24bc1f74b8b83ca0b441fb4b8989fe2e1e22d8479091e22743c14b858f121caa5c1c2b30ba92e064488a7696ff030c3e84777837a11e43bb813096fb0364076800e952f124454b813096f70bac4f44b79837e04c25bbc7890f612dd6348868696e71824234888d06152dc610f800e96df1a443164b6d96b60f8a5b5c0f50a6a127a5b4c6090909197e32f88ef0bbd2d9e3b987e096cb0e2c5b1c1bb07b928760e5833514392d8615f85bd16bf0f7c5aec5e316b71ebc3a949f5817a142c4fa894496b30cd41ee891f15a92d5e30e84c111a52d5615782b10d0d2d3634b89f0946302fc4a883e3002a28c2154c2a916992d4e05f8959026e1bbc448889d0602008c4e24959802a005c4ac4b51969e003c38cc2f50e312d3e17b815706952ca64f38b290e952d36107826696970b541c683189693088c174835b060d2d1e1118a8a968b224444e867c968700c4078495992b20c02365c16502ce064c02b86cb0da52d062c785f315211cd63c88734967f00cc20140a7814e047a59ec2f105e6003a16fc2df05c21aaa47dc8fb0cc52cee4cb8b3991de177259bc6f10f452cd6308853b0ce92cce32d88ef0bb52cc625b847f15760fe44854b2f917a250a596c33d0132166619d833d0b32054437f876e9657117427a8b130cb92c461b38b1096531e2439b49f38c3e27ca48bc9170ac129d653a880c964f2b9c4084927895e))) (q (ReplayFast.packedGroup 6 0x113c27e8be3025616d42dd847f122e0a743ac876f07f614fc3a186b7074207ec516406b8b9a113c25e877b0ef21ebc3d1897f0bc20a443d681b9037e0724035881d0e4224bc16188df8b7a220a3d6c9110ad2220c27f8c6286572d044208bd9129e269c19a844f097a187c43b88650f5a0b4416483ad00e6046419547ad8ab619c443b8865152a1734307861f10de030c58b84590bde17cc2c787b10f5a1e943f786750cee14d41bf849d0c560fd40d8891111be31c258bcb17152231c64418c63925e20724a7c5cd0c1e2d044208335089e12f45ec861f0ab619c43ba877b0ef222b447387af0f46163c4bf85e10bda16cc15b86750cee14d41bf83250c0a18241428a95093a2194437862b07ea06c44888569129e220a46fc4ff152215a42f988df0f3d2d064d385cd0c1e318c1158841066a113c25e8bd90ab619c443b8865110624bc54a881d10de06fc27f85690f3e1e84456889d1681318e629863117b208d411b844f097a187c2ad8671050a2a5430785cd10de13f45f1812b122e16cc2da85bb0b7a14d4417897b0596003c1128c6314c201d402c8a7d05160e64634c35510b5318e304831f094d317639687a8850b269c43b426984d20a12530c3ad14c201ca1dbc2ef046e0edc1924c5b934e20f261bc483090a00cc04e800e983f182424e492f8d3e0dc4497413d86de04f254ac61f08ca13045ab8a95082e13745fbcbfb167e120a5f1c63114fe1fb44588bf697b32104198885097af0fbc1f882c9183d269e2e689a696c3257c5464a5f86be24b24f4c00d13d127de458866292f711b408b84a6907311440e685688fff0d840ab81848d7b1af424a47fb8a7625b42f7848e8b570ca40d58324893320e43fd87fe80c7201c30d8c5b0c5a12a403185ab18a62194199885105ce126426589f110de21dc30a840512f62c8c11e821f04460ca4482882f01ea02a42de8a3518ba2f8c32d497b8c3621dc22d82e714be0f0c1dd8a9d10b60ca44fa823511eb20740738c4689330b9c30d887d089e072c24c84d301b22c8c11e8223064a20bc1bf8b6081b303640768b7b001d1266254861b09821264437885b09fa244431b88f4893312641dd82ef17ad1a6e1ae8c688b57018c30d8c5b0c5a201c34d85aa8f1f1e243c745a18b9209442d048bf87ee0fbc1d98c1e8b5712a4428833110822aa441785bd12f616ac1fb83ef076622fc60f887d18c620724bdc4a906d20d4c40e885b0c6e25ec43b8c6310fa132c437845b0a1602f44fb497b898a130443e8b1d10dd018e4038c5b1106018c34d897b10a20dac198884080c7186c62d88830c5a201c62988650666214403184c509822f6432186890d0a0acc2ea84190836168c333866906ee14b25ecc61b0c5a130426282e70c86126c2a984970652182c11a823d0b0e2a2c20c85a506ee14b43334b5f893628fa2b7c02b0491018e30d86430c5a0b9c4a48b5f06120c2c1bb823d0486087c1138245064a0ca41e1811d147a02a430585870832106c2d480630d0a15bc2ab4b5f8c360b9c62c86430c5a297c1e18a9d065208d4120823f147a2d7c00780ed005a134c2b786850baa106c2d484710c1515be2b8856f01252d7e32180d90146134c30585870b521694342856b0ccd297e30d82e718b2238c51f81ad1539267e0e5844f16bd1a6e1d8861b0c5a2f6451f869b133e307c52f83f497b30ec4038893118b2181417986890936047234dc61b0c5a27c434d80711262316451bc2f302391a6e1d88a3f0ae2154451b869a933f0ec44cf806f00e20b2461b499f876228fc4cf8a5f85a208fc03981ad0645267e1d88a3f0c3618b41fa8a5f00e602244cf860517ae2f624cfc61b07620fd452f83ef147e18b44cf85d50832106c2d185ad0aae130424d852d11c60c9c195866705de08f4142837c98c7113c6314b8d8bca196a4bdc6430c3618b42d5897b0cd60fdc1f7843f0aea06844ae8b8b18e22e3420e4c71887e186c20d85a30a5a1a1448985568d7714140e286ba947722744588a3a98b7316c4034c6b8a4a145c20e4c6998a2196a62dc69918b6314a633c487090a10e42014c5b98d2316c315869111062c8c54586970d3231ac057886510fa20bc22784bd0b7a319c631886f18df03ac40e4c6b8d2e186c5a4837310b621f440e8b1d10de03640768c6b001d31b622784bd18c5316e17386970d321a4430d823d04460c941dd885b110618dc62d4c6b93862dec34188d298d31a646304c67839624442cb87a098cb0c3c593c92d164d318e0df85050d7531864328c5f8666214262ec2e70c3618bc31b860b10b6161c1dd85af11c602941a84c5b90fa20bc618844f0b7a27b262cc23707820c9224cc64f07760bbc4848325064e08dc24c85d50b52182a4f4c2f113d1270e17889c298af02741934b0b9616124a62ac2170d5d06962de8996814b02940d24c5390820cd44324acd8c1e0e3c5664bf78c622fda5c7c1c509fe2e3a287c50f061d314631b885a989f29cc626800f125b0bac4964c4d81ce3102625c35d0611312605e850b14b1235646a83de988f003c622c0d51039310e32482e906be0d2a61fc81106ee29cc61f82eb001e2c9c620c227061d30fe4088a73060e0c2410f8b26956713b427f8ab3102130f61ea88f69877218415f882a9053217c15f88289863219415f882e945b30c45164c39890a) (q (ReplayFast.packedGroup 6 0x31fe0f087d4932b089c4ca48ef889e13f44774c0d81fe2dfa5ecc2bf0b7a2cea5ebc405091d2e2e26b8c14968707ec45149df815e22ea4e6c5bb0a1a198a4e3c1fd000d26e62de865a8dd71bac54242c3864a0b0c191491992322a324cfc469001d2656070830e930f261c32c496b8c4a271a49cc35f061123b60e686d890d3089463f47c384460c3a3dcc2dd1911189e5458b4315c517f63108c0c8bdb0cbc16a838d1329175e0de8a048b6318744e64585934222cc4cb44978e7a1cc20b7c88302de219434f893882df220c0b784970b0a0d9432482f50f860d240ac8265083a189c6484585892e19241b285850c4e19aa2c2c6710122125c30f85fd07a20d944b582f50a52146420e82650f72055443444978ce219241b282f50bda19b429484970b0a09942d885d7069117b632483650bda1a74290866a8baf0acc2eb4869879a30ac10a83d11862210443488508bdb16cc048896b05ea19c41e889991862210443e85cd0c1e17743de87c7115a1d5c4dc88ed133e0f6c2f68807065e163c428822b0c5126e61bf89c318e52666142887c892f02441b28649083a14642e2866c82df220c44286490ef60d9417a800d0d22324c0b786690cd6146420e85850b46182c3428471092e18b24b5c35d125924e61ab8b8b074e2f5a48fc2d5065e0bf2434c32f192916ae2d583b700e5218e27e88fa8fa7065c09847c190de030c4034725923e22821d0c725026109fe308883c81230d8413f8091145d083630f83a081230d84130827f0f820bd41068155068e0d3c0488bd9087e060a3e0c36104c209fc10e82888f3722a44738b4b0943128433c46298c3e26e2082c0c901722664082427f801624e41b0805f04fe1f4a106c7d9145d05be32488fe82d309841b082f502d2132c0b786070c060d241a7827f034e087451782cd185601ca0b4c2f504c20d840b484cf02de180c1a4834f034e09fc1308361145e1f5c1668973041905a61b0800b12721e6c3e9871905ea1f04314896b04c20d1c052860302aa05a4434864f0c5e1224431832710fa221463983db0e9a239c4b6887690d30c9c24c48638f360d8400589390fa6017c15b8a2e8913218c430416993ca12240b483ec8f3709fc4348091054a1e6c0d382cd00e525ae23284c102dd1e6e130800b12720d840c187b90a4a107213fc261001624e41b082f500be016c20e83a712e616143dc8651034e1e6c1e68c2b056609fc2d8486984c2002c49c836105ea0874517896b00be10742c287b91856069c039486390c6269c43448c58b821072314c5ff0c5205ba3e0c2211189083615287c1079905be64b8261001624e41b08c67041a120c292816f0f721072106c26106c20bd40058403087610e421e89df050e083404882a50f82060c1a281a70c16187c30d83cc992f0984005893906c21f4c2928483087608744ef4c9585aa2adc4d04c938d22190c648c669087e19aa647c69710653236434869710c5322e42a8697109d32261cb899493072244458898305fd321e1748308920f1064483493986c2056432987cf127132160618478990702d453d4c818a42276c3354c7f80ba0a2a63ec89d116230a24fdc89d13f51ee632887b898f709741414c798ca605641a546fb8b4e1bea521c3f707e20a940468a4298ef0d3463ac6e9021131ce4428bc9871a214257acaf517921d32638c5010cc5318e285845b095a2962383c70703a11cbe397831898b30dfc1c086890c9e216a5d9cc6b0909046e23288d3176606b4633800902352d2e3098b4a986f05640c24c2d89fe031c22d84ab144913ae0ac84ea980b14543334ac786662b1a3bbc0bd0eed1146020845096ff0cc45bf4b9986622e625e8c33515a90b8605a82e0880f13f4318865d0fb612ac3c0845b0c2214ec3f0877908ee1f943d2840697270b045e84129866a2e4a092c12902491f1625d87c488a312f422847fb8c221fea486c33112192e7630c8b9c92b303244ac4a31866a28c226dc64109b52a263088a8893ef0cbc4fb47218c2a1c825eac607186d283e2558a0e978b002c5e2463b8c762f525bdc00d16f52c4634c8b1096a30d845a84aad866a2ab254cc33315311f4e17a87d282670cc40994bcb895a3012595c4b917951afe31a8b2a840f0b8c10342e185c21afa195c2cd06552f8e3118c5893a718944e94b2585da2c924abc06d12ad25ee312897a97b319446164ba187b60f8c1c181cd0d691e364f387390f191dde285877696830384113830a8de7133c5a0445188a2072420786f302692e7e16a872305fd2d06004861d0c3e17fc0718049173e2c5e612811e94f3098c1a74a2d86ba313a50aca790cd527de1c087d092ff1704334494f81fe12cc5bc440d880a12c4227840c8d8b1b143d94933899e319a3d6c06d0096047c0a2477b8c362212221c5bd13ed10ce25a8a1484ef12e427e88cc84eb10cc22b416d80b2002401a802904ee09d413c834b0126110c0b6815c89cb06bc27285588e871014390c781115a2e8424943a1874a0bbc192432b844a24ca161c62501490a76074812b81ae003a035c84117b2156c338832b18a60a1454a886f066a01ac06182850b9a183c22784bd0c3e0c4458b84590bde17cc22f812b110624bc40e81bf09fe15a423f89170f3e1ea429a88ad0d86129c2c680f5081204ba095c4bd01862aec2e6860f066a) (ReplayFast.packedGroup 6 0x11642f784a08dd314fc666422d8c7a327c667899a820f02e4680406980d2041c1168a628dc307341f080870ad11ac64968921132a003a201c2bf13ba2752065c0cb08f217bc61e86770dd20a7c1a640cb812a041c37286e90dc20d34065829f0042100a034c6b70d621aac374810700d20194587839f0c722a1215ec32f0e461d34450891f07b6032410b82bd0572228a596cbb910a111b629d84ab1659043630e846d021a128a200c3790092036c02e8c25028e00dc0ef8073058a32f42004d0d844a08740074d0b828206c45da4c7b858a31ea669c0d1001d2dae669830e894322a447384a10f6928765b586788f4f1f6c32e416982d20d84304860308ce11a40078349143a1e9a0aec34902ba0d3a684c43b0b891e6e1c6879a9a0f07142828a389a0b2e6c3da4cbf8c7a0e340d38b1f963e1e7a5c7c4ff038a24542f78b8e987b116c22f810694f702e453d41a7896e27520aec1a702b92b260708ac8879b19241b280cf05ee055c5a7834f04c609741e6817d0302017c65f4a7985ee055c53c841c962b18c461e86310f0a2c543f64d0381ba0ba46254d0188be289267fc0c70e4b1c941ee430d84520c32040c0810ad1307e3008c1e971f18f45c7885b015e33ea67ec0c7114123b60dd88ec947322e436b4403947219da017c02f080533ee174893899f318c457f85d099870bdc66143cd83420f3267bc0850e0d238617488e0998711b46614cdb98ce00d42434bb99772221210fc2e7043e336c67a421f80920394185821f133d33d6072830b16822dc266dc0d10216050a2d5c2ef0b552ee666d8bb9133133ce1148221133f267c6334cf1902e33be2028cd099db0d8c4114491832e1242274c4e908e133ae41b8aa3107933a61ad883089e714144c14423884613cc4854ce786be0c1a572c53915c933964fc874e99c718244e94cdb99b62212670c21d0fb2092266fc9a7099221da5c4c0c71711337620287f30f12334266dc4c913313366070800e8ff7239c3c087850ff621e266bc049001d1fee20287fa92b7256c1914a7d8cee2b342e98a7c888f18c429d86d711ee28ac3f281bb039a1e9448584470ac1275e32489d693f3224444e89f899ab133c4354cd38452003a58cc1c51631292627f80c7149123fe1bc88fe8dbf025436f4ab583862ad2668c53b1751204e40c8aa31025333e14783da999b06ec2b24ccb8c9219a2664c407110521c643c8871103e14ec5964cc7819e331606d800e965b116c660419183222cb2422c30b044e319a13fc5e904fe2112661c157015933060638b8e997b170c1454cbb8b8e0adc32f4cb383d207640394caf890e00ac633401d803a1b2a2f4c5e9195d32ae0a081470222012c0394b7587120aec1ed49d786c619a2462c8c5105918363218b748bd3275c656860d178217a44034c85947a291a5e0c4c9178218b260dc8f907c52ede25b84b110d50a3e0dd828e9453155c34749d793ae1f7630787dc944f289c30986111099275e3068a291836275c2b9c4d1022618b44e9849f0c1215cc5db8628945318344eb8c1b099228a260dc5e918352c4e58986d693af183c4eb4c1b8c1e202a5eec6430d261a1234ac6950c862f720c2c181030a067c04481f4952b0d941a54a338d2a258a50ec5251955259e1778966927b111420746178c9e0bbc30545e98c2e17a465685eb93e221f22f4c1210bd2018c54a45e98bd2183430b862d095232b4489886f018628cc27e88828bd3156c30686170c5a183c09089db152a018c50e8cad122617ac395877d0bd20dc465783b1127a1a2424d85531262175420c85a30a5a251a2f4c60f13b612a42f4866b17ba13b46428cb2943b28744324bdd983624f247fc9db11fd287630686170c5a287443e84c51959287630686170c5a04842ad8cbd09a6123465d833517ba0cd450e88709977185c3068cbd152a0cd431684a90c8632ec2f5c5eb14ee21ba65fc519083932f630686170c5a13046564cbb839629ae39588950f4a1d445da8a6b12ed32364408c8c996f221459fc69710f9185e54a86170d32219230bca950d2e21f40908a9500c6185c59f8bdd84ee21ba59fca950d2e21f425e862b0396048454a861700c62f7465646178c1e221c30b8cb702422a5403186910d32219c30a8a1d839612e4061860f0bd217ac50e82ff144a0104395889509de26fc3d28751167e2ed460b81990a920aec3ef4a958c1e221230bc60f152a1f743488616952b183c54a869111052a56443855b152a275a440c6a30d3222025eecb5708ca14d45ee87a1176932e607a822b06fe0c8a4ebc61510f5221e65c89d7110d32e6348869710fd32de439869110e132d615f8c168c2f185c4294cb38c2e212a658c51b129532be30b885097bb17942f5889111622f72656c61510ed2ebe0e58baf07b9138e30b86151099046e232811b0945057e0be818709c6057a655c0e907fe122a654ca4b0839329e52a841c967f030c19a89ce8067120c01984849297120c242894b167d329615f895514ed07de0fb82fc994711ac275492581320544492810899430cf442d4ab7956e0f8a211c5650846159a64fc38707b9327617783288f0f2f2c3c587870e721e444f385f50b192e6e29d8b9a99371a7c1ac866899331a743164c978d3e32561ac820d074a08fc1f7470d8b961c32644c1cd05820f8a578c45315e1)))) (q (q (ReplayFast.packedGroup 6 0x174686828b089e2ed42d986730bb50046094838d088e072c25c80c3066a224444e801114ee32d43a687510eaa1e0437887a5139e005c09b430186022042196c8250603187c177832682df187c4e589ce8023111c0e58aad10b604a41bf8649169e006425c838d01860cd40b7807508a60cb40488409001e004402e8301042a26ec445841d02b22a540c1860903ea068c2754301913a2aec4488649079a0c0427684fb05a617c42fa87cd0cda0d243b585b3049616262e5870a865b227432480c3066a209430f82ef06920cb4276866d0df60aa4192432d839612e423c856908b21ea430586c30b5e273c154832c82df072c556885b06fe0e3c1c8838d02de31cc324840905de2a540ac8ca682df072c556885b0c9222740618655104a1b6430f82ef069205bc1db82670b2a2a145984129888e072c25c80c3066a25dc094874d0e9e1d442f885f705aa0b6416d88e711222274378896d0cf227144d889cf0a7e008c569455d89f6112c2b444e58b9a2e9433d82bb0aba2d6a251c53f0ba1127e4fc87a089131e840d344478032201a204c529080f170c33643cd912227ea1e3c109020f0b6c083439f8cf617bc31c8aec802f17dc16c82db138a005c35586e5081610242b38cd1154d0ad606e8c348107007c3da809501050a461ef875504831e940d3401980322212041c32f07b60f743d9808305222d0a086c2d5071a22a447388c70bda162433b40cb8b9a22b44738bb0804318f45628a830fea0b0415d87570e5a1d041ee82ff161a008200cc01910f9008606387068033006401080cb02061222010c0190196008407284cf021a08b630085ff1089043635288ae8043032c00c810318b600640658103021a0e3419780211a0e040c26786a5078e22bc06f85ff0de6319a010c4cf10f214ec197838d0962008468287fb103e03d43a680df13460502086c0190196040c2678bb9045a22bc2ff810c845b032c352410d909a14ec42986310962101458c881101be12142768c6b0dae16543ed8447071e1fea081c6a5122504060728cf508d22112065c019099e0a14034c4650c3a2d5c47881ad0ab2105c28a8bf680430cbc1c68d05020614ec120401990de043400c8867080e0ad4430401981960434090849f071a01a415a8bb7020218c427e840700421b5c41e8b150fb61f843f187e50a7e1cec47387790f4a19dc41c822d10320dcc1ae882b10b60b7419e8acd0ba629f44c5839f15022cc42df83f90daa093c04b80190d5508b631884fd0dae1f6c47386770fca1e943f38757038a0f7c2b482950ba62a02080c2b5199221e2010c38d1a0e0082034c10d0196127c1c68121045a01a45db81010b1621c442d8361079901a624f832f05aa0e34090848d0992187425b888309fa1b5c08387db0fce1f9445488e7132a1d5c3d285ed169628945b286e100d1127e5dc8853080e213415ac4c90c3a1a9431640cb90ca12dc0868b2d071a128c24f863109fa032c0e28a210fb61f9c3f288e70eae1e9433b83df0bb215a2065c10d0946127c27284a31772043415a86b1165a0e3406546b18d62203a065c49f09fa1b5c3ed88e70f0a14d442080dd183e0c22010c4fd0dae1f943d286e90fc21de41c686310fb6239c33b87e70eae22a44d086e1052a032c36985f705be281c010847689472cb4090858b094508b60e2822c8947043444142b5899212a409082b5094613942c5c4fd071a0b541978407020e1b5c3ed87e70fca22a447387570e5a1e945a585ed0dc22d944508069819201a2272c4070d6220f2251c4c9134e21e224fc6b11085108e490800e879b20c42c58878856b214c203884c853f02440074241838a0902086c10d10dd090657786c50e9a1d5447387a512da19ec55a8639053e108a086c865096e043459682b504810af615f8918856b0e340e2822d10820d7c42d84ff038a32fa120c10d165a090415a83c706ee0af215ac12105690906596810d079a2ee4120881d06ee2102120c24108030d9440e4241865e0b54246838d024209021e6c12109920ad415e837706be206440987f30f1233c215ec80f107a0d9466e8cea856b0e34197810110b60d941b18819057a2032080c38d065e0b54080410d896e1ac4596838d021a0714420822d865e33fa086ccdf10822cb41c6812105aa0cbc08683c7056a08b21e3c9a710310ad65968bb9056a162c43b42b5865e0e3415a87370f4a0f1c29d8d05105e03d404883cd093d0f1e32a882b02de0f3420042b5865e2d2c07a82b5105e02441e6853b078e1e7c24fccc51a150f1e3c08cee856b1954415816f079a331c007804902850436596832f05aa0e345dc8121091a0434120c3c710b618f44ee87230e9a22ec64f83db015e06c415b81470282090407a8cab0f6a1cc4399873d0fde0cec33b824b05690436596881d0c3a0cbc1c6849f01ea1ed4454874d021a2224417410d821a0244200c00f044a100224fc6490946127c304898f09ca2a52116c85b0203298c6828aa302021fd43ab872d0e8222ec064822c94c718f41c6832f05aa2774391874d0f3e22ec4cd8c9f16ca0f6c06480b9039a0a3c39f873d0e661fb45a580690bd9162e1c6832f057b34140818101057a0e3429d88a90f02239c2f68cd10b1619ea065c31701960c624eec63d05aa0e34454873b11ce2d2c19e8ab90cf2026426c8a70932b) (q (ReplayFast.packedGroup 6 0x162c19a88408b170f440428c610022162c34e861f193212a44f882e70daa2c8c67d823d10b60ca407a8387151a1fcc3c48c0310ed1b561e8808518c2187c09080110b161a744f882e7153e08ac11e83cd10b60e1c31e8beb080a21da2e5c32501ea08ac2e5458b810a0f4463082e7110618c453785bd105e2d2442d8453070e2a3436a881c8627136c44c40858b16021440383130dc32104197885086271b9c18988768d630dcc28743138dca18045a086e1062618f442d888306be24843584313880a12b418988508dc318c437046e78c3a1b9600884d119321b9431888828dcb00442688c9911061b8653f87ed116223240d282b4862729fc5f587f306261e2451a466d8096051a2a1c5cd14fe1fd43f987f10e821e243c88a350b1a164c07a85f5141208ac04c8c9d1941021640380110c3e134464c81d1010a220a0e8c61f0ae5021631880110b16156c43b845b095a10142e68a6f0c7619b40658a890b761c243a687bd0fb6150c4648b9307be178404281d08dab257c46446b1801e297c42d42b5903a20bc11182b48d4b141c3ac467b88b612b45eb466d8c6229fc53787ed0b7616d445887590bdb13d432e45d191c20f3467d80a309d5162e1c688510b160e1c42d837f05de1744008861f09a20c9c1928c9901ea044c11585cb10f1174600888090c3e1a74193832513e203d411585cb1005162e1c688510b16201a2e5c5cd0ab9162e1c3885b05de0dfc30f801109a213ec1bf838710b60bbc30f8327022602bc2c588770c62318c40e45af8b9a2cea2c5c38710b60bbc1bf861f0ce2036c4e183e08abb12b42028a3516ee164a27dca47009607ac0a3446f86be33a2008c01110f906160e386d2815b055c0c287ff015a017c301846f14f113960e580bd09fe17b21e6c2e919cd00461e6867107a211cc008888288a70dcc5498306888f0ba41ae8ac3060d0f3633883d100320f3440344218cba090612087e4879b0f3425c81cb18250f861bf8c73001e187c62b43cd89fa1e8445886d6857b236c4c44011802221f2154c7df0a8904265758a008023004422384b9039604241af885b0c7a0e1c15484ff163e2752154c35f10b60e1c31e81cb15c20afc46a4109888e12e40088019021231845718a8b00620aa40b080f1013a238c1bf8b8f0a6a14ec15e84b9039613fc20142bd8bb225ec41542a986660aa41e6885b070e072c15e43cd99f60ba419fc307006224b462342a98d6230fa084c44703960044154810906fe0e341c3885b1886052419f80bd09fe0afc2f6433f85d219241a48c4319f6027c1e68b268213072c25c8109017a13fc5778081084104260e584b907c2216c31e83dd0e9a1d3c3a887550e76239c44e86f10f4a2ae45478ae508a60c4457180af0262249419e833f0bee0b9412884790dd60422229c1cb158e30fa1f0ccfb0c92072c25c82bf07c213942c5845309da19b42d985cd16b513960e584b9015e1d543d2855d0e9a239c324842109da19b42d984e488431d543d281cb08410aa600882a906fe0e341c3885b0c920ba4621834919f6027c1e68b4910490f3654583438062082a154c44700220aa41e685af0c7a01940e584b905820f843a6875111ce1bc433b85cb15f61cec27784fb09fe030405a8475150a1dac35786ff05c605441a145af90b613b4324866d0b66072c160845316ba0f821e6c44700220aa427784fb09fe16bc2e8863d0a1e0f343a688e7157219dc5678bcc879b18f40e584b907c20adc358892d187e0f343fa86c30e7204dc3dc803904560924018822314e9174642d82e909fe143c4968b490d4a0c1a2d7c67b00210aa60e584b9055219ec04089910b5e1b82040c7510eaa1bc43d28081026d162e160845313b20f82154c2a910b6072c25c863d122a14fc29c867b0b161e7c3d088e7113a19dc23f83f90ba11ac6287892d15161764352c03114e919ee057850e8b5f2cdc09b42ab913a2802154c67b05d219241548309125a2d24183882500622a64007882b013e028c30e8c43069e0aac47042a985d2192430f8ae3151600c44968949001e027404f80a3193a0d3c47085af0551108625c856915ca1d343a788e7113a12e45008421079919ee17480af061119ce0098bac8bdb0f8c45b81648bb30b9c4a445d391f20f72008c0111081162e0e584b913a9162628c8ca289470ddc251850e8a23027410484eb8062003a251c377125a2ba2008c01110c911b6324896888bf1be436943cd8cee128c33c4011802221ba1e3c50b14710046008887c865b22444c182ff09ea2bca180c63101860cd44d88951112a071c3f086d715fe2f3c5ff40118022111c19a827711050046008886e82df2a0c42d412988ba117c0a84017884e135c288401190fa111c0e58aad10b604a4008836306ca0e441c6837f0972030c19a80170e9e1bbc6448cb5139e2a9440686e70659005e25c80c3066a22444fc8a7709fe0b4c408880d196a1d44378816e802304a41c8838d06fe111c0e58aad10b612e406183350022005c3a786ef1912273c55280f50dce0c04196c46d09fe0f1a00bc6490972030c448889d13f229dc4d88abb09da13ec16985f10bea17dc3368349138a16cc12580230f9a16243b5401182520e341bf844703962ab442d86490972030c19a8b4f00221d3c37787a10f7e305c65a89cf056e03d41968091001e) (ReplayFast.packedGroup 6 0x8b644187b30022048433883d1108209fc26084650c3a040c48988f116ae046c08c856d174e08b411989c3046a33845a483cb00de282a13fc0110f66266443b84b50c2218c4090867107a2101413f885118e6318407f8a7f0fea1fcc39c8789070f301c4f3427f8996187c1738b7b04662df43da42338e5e20ba10fc091043d08b60198c38843f1474480812b806604aa08dc4c10c3a046a100c53b15e9074625e84b510e907262ff8484820317342c640e3806a003a00ac5cd17b218c41c382d7158a032c0e487f50fb61d044cb8bcf0dae0cf419d85bb09ae080414b86b8802300441e886710202201c10f88410bd2006400a827f1105020e34e851b045a326200ac101100e004442085e90ce20f4410f863101c621445e486e1002a29fc3fa87570e5a1ce41ee891f0b0a062c04140e38bd219c41e880190b9a18c4188861f03a221dc2028bd9105e038c53f80cb03921fd43f887db04561d043c889970dae2f3c2c685bb09da17d42c188cb07c2216c19e833b09ae0a5c119876a87c31f5c2d5832b001d038e30f867106fe0e1c4e1885b05de13ec07183e084ff1a7428d88af045b17fc2fd894a802308b42f4801110dd08b6080878d1075087e26484d104fe0062096c61d0c621194096871309da1e9a096c6310bd211945fd80af025902b605685250a2e1832080c807043e1ecc33883d102021f7400c4101899e039411688af0202182424287c30aee051a116c4cf01ca08b23e1c04918cd1ed6679830a8f671e34437421f8f1a201c43784cf043d1cbe2e68bd889d725f41838309125a045c27544e986661cbc042420b98860ba4324835f079a33ec1a48031013e082a055c0ab09d11e7608b8cc28f37134464c429189fe0714148478d8c1e00423c3ccf70bc51dc62f883188e870d941b1880c885b0cc42164713865e1c4a0b6c41702d91b1619786c48dd717a437545a18b6e168239bc4ab14911c563118c8485f7190c519408385f6020a216c67d085912862f484a08e2717a43cd416d80da05b2385c6190f191c262788a2a8393183c5f5408183920202362c5e90d89032e30780ca80d31304034467380ee19ca375c4ab17111ba630a87428b4318fc2d046d98bd2243236ac5e90fa119f630c8c0c8cf717a44fb463b8bd22dfa204c3790811185e30a867a8c1b0d8437445cb8c46185a2d2c33504ed16162f487b48ae717a43d9455d8c3618322a1c61b16dd0e7e311896687230dac496438d86ce1f0a16dc649193500be21e802e856b0d7c67641c1817205be16d82fe821b0464039410983820f8a042c1bd017a04c2011cad915ae242a010c5ef021100561c6863114fe1fa4450401182de2104011885105aa19c46398011002a173432a80850ab6008425d80c316fe303453b812510ee1c8c3958a170c3a13144ca88e7021a1df40de839e804319c40118c7310a2004400a816f10821a74042855b0042216c4f8847d10ee207420280c701962e7a011c011002a05bc42084730d3a021430f8391193227c440387c1095221dc31d845b080a0ad406587230eea29dc4d8867d084e17c40118542856b187c1bf838710b60bbc2e5832682df173400880150d3a021433889f110ee10142ae880702de2144639878682df0f4430f85d9056a30c40b7455d8d3a27c443b84050ce20f441c889c910a231cc30080cb12921d3461889a0889b11f440c42b585ce0f3449c823d153d0aa62d28586825b0e3422688a0802b0aa40428011002a216c31e83871106210416b812d155a2b540db81c70e46225439d88e70fc20cf433b878509b233e2096c55b00410056154808500220cdc4418841056a005406186310b9a29fc3fa87ed0eae22c44c183db025a0f7200ac55b071a005215ac631010a00442ad88070b9a0ad453f87f50fda1fcc3ab873911621e241ed83dd11920b0415d8707031e062c5a588510c3e15cc43b84ad181d0ad6008867106fe31cc30f82ef0ae60c9c19282b510ed06160db8184878f0b5453b42b581ea08ac2ae42338e2608ca154c2b5010a161442d8883070e0f1c1e88ac515061fd43f68c310eae22c415486eb10a116161e88b4905d2220c4178c31034a16f42c287e710a21d5c30f83db07c60dfc0de89c3103a23d462542b58daa216c56287ed1162220c40381a5128a0ad236acb490b9a220c5ec882e8cbf187c64c45458a26107223ec52108d9113625087228723187c4e4438f837a02f436a88c8860306dc57c42a9903a0dcc5458ae30452088462342579082340c40e412d95fe13d415d81b704ad00562e68631070e0e3c1c8801505822a9436c879d025a305412b89970a0e1f6c46688e7095e151455e4257982a0b043698715057e2e4c3ac87db0fce16043b8872d04ae0b6453b412d818613d423e8a5c802b0e441c780c30b9a18c400a84110a0e16ec46689830cbe12bc3f6844d05522af200ac391071e0c040618709038e0f8c3a7875111620cb44c186f1179e0004518801509ea1acc2578c7502591c261c8838f060217343188aa508fa2f4c2da8b3a88fb030c27a865d0fce1f84396877914ee11f437ac0230f991bae3188aff071a26845ba83dd0cba2f3c16081b717fd1ba653c865108391b9e25d88cd0a0e030c372cb4507f60cb236ac6f502610cb64588bcf06590f1e0de83c68b1722cc464402185ae0e1c0104085810a))) (q (ReplayFast.packedGroup 6 0x1d5c3ac8184866f216c00183d10242126419b885087a7030c3f387e10e5a1de453b85ab124d065e0c68197152d0cb646685070186071c1608a3107c60cb43a7433780060dfc1c4838b0d2e0cda1bdcbcf0186233410f850704050cde327896f0d1214d41708bcf0bda16e432d83370e961e2c3ab8759182a06160c283e2866f20f44858c15078e071c4aa433381860f1c257830d81fe0e82170c7e70e5a1f6c3c0874b078e20f2001c00302290b7e26285fc84ab2f8c138402d82a209545844003805a18141bf80030bf611cc09089c3064a0c9c07a82df05c22014031838f061a08f418542e18c0a17ec19380f517c6270c3018121022e018c1708681093a22342548b23071e0c360578b010b2e1bbc4e742e196be246a16fc37f000600b430285fb064e0c945a68be3024209c634b8a3f047a154454e8b228007000c137c85b07022142107cbcf0bda080e4858b93160900b60168115802a2212016c00310b60e041bf820f11c603d442d820304de00b408a84730242201431b806304460e3c591881b103202bc507402d91c60b9c23983d10242045c4468a8b16460dcc07881f3005a09a60058be3021a0b343e58455086e1064134426f85ce00543bd832511c6080c32a83d104e204541bd8ae30a222a2a08ac0150153238c173877b138609bc05481150c16161c20d85a914510b0e269891a84e3238c32a847307a2048408b827106f6189a138c8e3022e0054137c77b1386003c573824b844e2c8a108c8e30d12126c48d420f86fe0e0c1c082030c6e317c42781cb097213f432e87e70eae0f8c15f8825085620441118373164a3192101c0150ef604842fa86970d12154442882e711c62a74192823d164504ae073830c80cb141c2f3400380ca06f4001812a80ab193c63c8b4f0d0e0d2423882ad0422182a001c06507ae071c0db81bd066e005400185bd0e8e080c2dc8c190bda0a6402a4203854216f459c40558d521b24011871b0f7e1b2a011c27104de006c02a400380ca0f5c0e381b706fe0e2400180230b7230642f6890a80470e240e581c7036e00543ed87810e960d343cc85470822104c30c80ff095e116c1c483d50396071c3ed87e70fc222a43c086c30ef21d2c20a8023030a18d427a80c118020b7c10187c8800700540de820f0396071c0db830100060612107c64f145a2082001c5bd05d215b41a583490292092c10780030b7230642f687588007000c2de87e70e3e09c45d68507084a27aa107c20f0b7230643528662841f1f6c3f382e10e3e1abc138801b04dd0196090801506fe1ae4032833318be083c1e9850b017a0cdc2de86630fce1f8c38287af02ca059c0c9804f0d961d1a107c2e90b7e1b841a58349190e0b0c04f820f001e00c454546e186ba018c41046cb854217722dfc5fb0c9e1b2c42a882101aa270c573406580ca142c35c86e100cf16f447d40658d720dfc00a86e107c61d343a787810e3622c42dc8c1900ce16f44318b8d0cb618bc2df84af082a01941ae88211036204431188e30d2e03d4344853513190196174833706fe0d24125827104de1dbc00d8064882b00541c5874b082a151a2dfc01507c61d3c38d82e906fe15b41a4824b04e209bc00d83370b7e1dbc032c6cf0e92019402a45bf87c61d3c38d82e906fe15b41a4824b04e209bc00d87530f5e0e241c58bad00f6178a2b6c33706ba15b441085f51035019e28385bf11f50196033806507451b8615f86b88bcf16fc33142038bce080c18d46cb8c9e2154410835d15c51ae600a81210d722d2403188328d730dfc09586cb0e9e1ae414983e28d97142c05e8015113a165c590850b0e0222c40b288c9029218bc49b8833105a20ac647896e8d7304ac25d842b8a1602f421583e30e9e22744588a01119110ae28580bd0d721f9c3f086c30e0a1de409b816708fe01fc009842b0d951ae628580bd1192198c500877f0d861c1409b816700fe004c21786ca871f0e3c2f787768c1b165c3d08c088beb1a5c4b7412b82562d244968a75189a2032214c8b10b7219743318a3b0c6610a435945ed8a0e2fc22dcc6350bd916ae37a89b085c70b8c127898a8b1b15dc182c0c904320c122bbc6af0f9a085c17e456d90ae0d7440c44fb862e0c64118822f13fd020e07f84b30a76020a240c61f05ce29cc48243cd944202ec52d42bd8256203c1b0882282570d741ad880c81072e6c4f382bd173901a64278405025500563d980150ce2020c03483cc885b0d7c67d83e1890219aa1e6c0150f66020c4cc43cb889e2eba1dcc64906be0ba41e68cfb0cd63244334888d0a26027c20e85a7069d020e2658082870f1a74658427f89e208b62df85b90edd087e27a845d14b104b62c0858c825703fc4548781070d005600a888282070cd40de80bb0e4903be0958484802b004411683350bd20be43d981210ce20f4431880150982119430e812d10a2040c48988f116ae173408b85350ada2f6433a8bfb006620bc3fa80af01de003c39680911176216a100c53516ad005611687b3002219c443b82011332187c43b86310bd2004409084cb080a173400a8bd910b620bc17783b7043e0dfc1dc88e500e608ac54f8905065608d62348c66843f0bbc25a8335043e0c9c40e80f5037a02ec37486ed026108064288c73085a0cd42f48200843f05a410f423391ce22a431e8a1d1309) (q (ReplayFast.packedGroup 6 0x15600a89db091a0dfc239812104221a4430d801513b60dfc344868704de0ba4621835f0692139c64885ad083900b66488184803b000c4218067095e12341bf805511c603d4054862f0c9a192c016841d0706107c09581cb016a207c05e808509fe1bbc3788701113a1d440b3847f196a322400e40b583960e141c1837f11c603d41738003095e116c0b08453106232d415f874f0ea21d5c50c871b0de219cc4e780af016a0304591821504da094419c824f113213bc29b86dc8257000c1bf848d002a1dec1738325024221fc47182e704a902a6090800306fe238c05280f505ce00543bd83250256072c101885d0706057c001837f002a0484095855b0151080e001837f088e24dc40f8831010a229c65a412b85ce1dec19288e310fe221c1054055802a1dec00184af10a60e2407f8055110e072c095815f903e02f404284ff0dde1bc4380889d0ea21e8c0b3847f196a3224281801c8257000c1c08a2d10b90156001838110ba0ba401680ff095e12341bf84730d1214d43a5878b0d86021440f835d00aa04ac5a8406780060dfc00a84730242019c1c08203095212e413889db02be201432f884c82bf25c4427815f107d09c643c8b4d10fd080e033838106fe00542398121010e276c101883d04222132133c6931901084617386230d22238c161832504172d541384203810e019c420837f070200544ed815f002a276c4b88621109e072c348855d0d122acc29a85530aca1ea43ab8cb5104a0dd464981858cd2168c20e415f8c421a4410840878006220a033c00306fe11cc090802d00ce12e442d815f010e20f44b8883e810f057c04381851009021e1af82e90c42021a0afc8790bea21fa033c003005a019c41e815f106d07d62a9858882bf0dfc001884312e220fc31086910d1214d42a9815f06ca0ad44078cb511f223a20afc6910263324c3348a510839019e033885a810307d40af406780060dfc0338081041621e2040c20305d2000c016837f01020d7c275408180060dfc43f81cb010211bc1ae8cb5103e1d4405e86f1026203d4471408185d20d244718ae31516045c1a1406785d2000c016837f010221e41af83490d221574649806681030ba4001802d06fe1884040835f010f1a44043420f869a1e6455d8549176902061018003005a214c43f83890716072c107846f06ba32d415f881f0ea21d5405e84ff09ca1bc43d289cf0102159404c84d908be054a107c00310fe0ba41bf834b029228b45a4881f10620afc2724203800600b41bf85f5030b0ba443c869306be3244334866b0692169c2a2413589fe0592043c3490d0e3244033c66b0b5a32a2016c6430c9e2172001c015110a0cb4033864f00060cd42d280c310b222ec1c1838508e1000e00180670c9e192c326862f065a0614188883f106e10740e584b909fa0e0c1c2841f11ee19743ed87e70fc21f9439d87570d861de43d28c830ad2065c1f18135010e116c5078537069a1b4c5f089f518021bf401641978242018a09ac4b9039600541f18087069a31dc3cc81350a92102c35f40678406116c25780670bd20cd40618197041e18dc1c18bd1112a1d443f0837a841f0cb40c280670bd20cd4101845b095e030c0cb85a5091a0c441bf8859041e2334146850b10360bbc3118121053e270c1cf868f014a06b41a8834b0aae0d8420d8266853f0bbc311812113860e7c07a80a50eee0d441a5881b06c20ab2033c32d000620fc0e584fd053e000c196883f040612bc246818506fe20dc27e81cb05de188c0908063064e03d4052838f06960af415f80668407080c19685a510f9080e090806300060cb441f84fd0396080c14fc6370841080e42d8003065a20f441f84fd0972072c0c2862306fe005414f853503361a3c10183e30e9e22c421485b913510a7e27e81cb181618343d487a1015e02f43ab88b1101e305c65a86630f3a0adc41182bd0b6621a414f432d87ae0cb4327885b07060e145e88471912a10563f08414865b0f5c0c2862306220dfc238848d0d2e1a1c196828d0706216c09085d50b5a0d44052839e865b17a419a80c308b612bc0cb820f866a233427a832d041d065e0cd819689331b9c3c18616841f00543a3820f112a2f42238c37f0bea21da055c5ad0b520d4405585ca885701bc5f18a3712b510562dc820f866a1d443f0820e88231f845c9418d831a1f4a101c00306fe0a4c15f842b04050f5e001884084070afc41182bd0e0629542ea4185800606141c18385070220d45e888950fc2030c1e881210932250c2dc8507179e2e4c57e890a830b000c0c282e107160e241e881210932080c20886350c6620fc0e584b909fa1c5c2b487a90f421d5c45883d68407000c0c282e107160e241e88121093210541e388950ea21f845e785ed0b72080a20ac003030a20fc0e584fd08410cde1e3872b137e1c8c45682d5018617a4098831501ee163c2f9858316a6228a170c8350b4a213a0c2c61b10b6193c19b86350bde17942f8855b00060f44090849906fe00540c288351916030c53b85f50d121cac3948895109a14d43be87af0fc212bc59085ed032e195c1708b930d95061631a86330bca000c1e8812109320dfc1c4838b030a10461e388950ea21f841ebc5ed0c6a18cc10142e18c6a18cc196890a830b17d434b883d0d1212bc07f8535131a0b843c585ed1726) (ReplayFast.packedGroup 6 0x276c03f885b017a06f40018015108217a45e887230e5622543c089bf0ea2185c1ec8ad90415021e010803b002e02f4285884119ca021a02ac0bd185d008601d8015169a005c09082030042220c4ed807f10b60b9c00a877b0bb2116c05e81bd00060f446188cad07b226f4202874d0e9e1d441158781115a22743788591146a04dc2c1858101f200fc21383128043005c05e81bd0006008201dc12100761a5c00b82df000606f405480ab10a100ee090803b02be138c34b801710ee214400a89db0ef6015442d835f14be174415486688157000c33e88408153138c05e884d107a081467e405580060b7407f84e88077005c05e81bd0006220c010c50b07ba0084155874e8043162c1ee4017832e00ec3488055002a00ec4ed80030152188c010801710362a6c25c812701561d541dd87a50d12082629a8bb4802f00840548055002a00ec4ed86550006082442d8bd1112a1d440938017105a0de420486690cd61464462401780062f4444a8751024e1cac3be87230e76030c15f80168413188c1b2812987760212010c021103901fe31183bb00fd00862ad8055018617a400a803b0caa000c133847d06f2216c5e882d70e461cac39d877d169a008422d84af1642109c104402180aa2f4444a87510e561df4391873b0ab6030c01d865500060f444158c3b002f0f640db81c709760b5c010833b067a09341a686fd0f2604a400b8a2484130084463833b067a167c26b8adc804318fc32080208153015401d8003024202a440883c70cfa225440c8751024e0b7c40d40a9841e13b405480c3000612ec4fc874f0411083e054800308da02d453b88950ea2082643e8127839625da054c01513b6000c1e8852108fa251c05488770cfa2142054c62112e2153405481a117ba0acc1e240b585aa0b5c42340a992e2153405440ab80062d6442d405580aa2102054c57b113610dc22b4055903a128c01dc8830076015405480ab0dce1d3a055c00307ba0f6c0db82bb082a0c0444a877914ee17dc2d584bb138902a6001883f039612e405a40558076015442086970c4611cc09080a90e9e22445e8885b0c9e0eec2fa868701561a22054c03b00aa2104043c6970c4627c431684a900060f74466850709da1a5c06185e910ee1b94202845b03621e0c3af8617092614d4093893d0af5015601d800300aa0b84043883f0c760f1c37380fb112a1d3c054405580060054090855b0d2e0b7c02a8835109a030c25d86e7093223343a786ef15b213d428383db0a8e2e4c1e9879680ab000c10480550c760f1c07d889501532dd420a40558412000c41e8bcb07ba0f6c3c181b711620152043c0a9010d082e202845b0976030c391872b0f0222b44df877d0c2e28d46198137084e2b5c07c80411412151c61187de84131d3c448874d0f020f1c5e5883c840b0b543918a171152010401f84fa807700ec44140878972021a01dc03b103902d627e85d313a900ee05a8209091a048401d800306e6081441742098006313c1ae885b0c6e22d41018b03040b0afc2de83db11661a6a101cb4d10ed02d61018c4f06ba216c0018637116a123400a84e310a212bc22d80ff05ba0c64594870b0e621cf444e833b016a0cf2101c003189e0d741b9885b0c6e22d41018b4d109a26dc4154203960626dc42741f588861d3a0c2c5bd0cc5057e34b82de826322e432d40b589b206542cf82050a8e1e546008ade8153000c0e588b507ba17c45014087800600540e584fd116a0f742f885e50c6a1d343a78755115210a43d283190f32302c07d854880ab17b42dc8b9280772a2c571848114e608245734003802a000c442401d8df61072001c03b095e116c24680150ef60dfc04389db0d221a2429a855d003a030c19a85e908e60484001807f10b62f4416b8723144a1e04276898d128e03d42d18055129a02a203fc6910d1215741cf8085014a06b41b18351023a00341564003802a000c00e8335010e276c01d818510a100ee00a877b06fe021c4ed86910d121574090807f007606f40e5813110ea20642a88521016a251a098c1cb02bd00ee00e813110b62f4439589bf070601fc188837f010e07d425c803a83eb057c43b418d8a3e170c4a3415f802a276c4b8887c826300541bf801d066a030c04389db02621a443bd80850d1214d40af84b9031a1d0c27f89f90f4215920c6c15f0972021c1bf801513b61a443bd808506ca04c43448535003a0cd465285f7198220720afc01506fe021c4ed847300fe21f4348877b0d12157409089710157154405580a880ff007404384bb002a0dfc4ed807f10b60e0c1c08bd1109a1cac4b889bf0256072c01d407f803a021c25d80150ef60dfc4ed86910d1215740618335026201fc42689710aa6213c016836506c6204441284ff13f21d3c65a41318d2206f40e5815f153621d40fa83650261057e4b8844c80ff12ec00e8335078e22543a883e301860b5450b807f07160e241bf80870aba171c19b403b81860cd409b818d00762f44555807f02bd00ee19a80150e8e0e8c644803b0e8a080c3a74067976a010403342038f9a2e020c2c3c70e461e0445482d50ef62e644438a6c82bf072c39587a50efa030c00a820e803b0484031801c825721641c0884e80cf1f7c2a4405589a6150a00ec067003a015442040b58b4602a621585d4810b1a1c33584e10059))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c43e881d017600e427682ff12821caa01cc6910c8619ac4a385c304f609f41408455142e00e41248093046e28f4550855c80df190c1b18128808f019c10480a90ce21a4447f80690242046c037807f010e2a6c05a885b0c861dec0568047017612cc53582fe808f2a6c0238810815b213440c8381020501fe34886430996063444b85c1070e119c20e406f8d22190c1b189d70cd6170444f406981522104348864304460dd42a183e1061d019e054806700d201bc441812703a2216c104826b041e072c03f80bf016602ec15a8383070a21dc0e5863705c2250c32d8bcf0a0213c460a890b0e2e0f8c20280410ea21d84207407f83962aac45d82ad112a140427887510fc22b6c5c9406f80ce01a40548021110619c43bd891316ae1a0c4e18535098223c408b846510b6049c104826b07a2048431b806f153601fc05684bd11ed02b62768033001d01fe54d807f103501be338877b12262d5c34189c3098223c4232812701de13b415680af19b6121c633802f005601bc0bc8269063e0cac12482c5021901a605480210ce21dec09382090242193c17783bb076e0e7c4e18069014a0d4413185d5121206b446b855680d319c43bd83bb13860e7c09384c108ca172c5ea858714a6241a010c067041209ac138802110b602d405688510702046431b831300d206dc0e381cb017e02cc09188750b0a0b0c39888a906762244458874d05fa2f3c5ba89c6823321fc1028878815b019c010885b04e202a4104826b0d2e132c4288069015a147403480af1202122c2348467005e04640d8831310f2011e07f8046823305fc0d4857880d30e0433d80ff01f60af443c402180ce008413880a9024e2a6c0438069015b02ec40e4087903602ec043406990a2228444a875112ee02b4259881900d221e2056c11905be03fc43c40879536213c43a81d1010d008632780a904120f44090809106c20494265829d015a003c112805d18f604ac010841d04c60a0c16689730f7500861b0822500ba31ec1ff852500421edc0c3895700e502b61b082f70159058e265887c8257145c61b4125841202a4048829d133e0d84048822500ba31ec11c832b12e601cc0b48155094a2eca08cc1cb05aa0b7c4508a17112a07d4092407f856a02ec18040698a0a260c3a783e305263224450838b0e56225436087e102ce2f3c3318bf5085e242a033c0a90ce21dec104812100ce01a44f4884116fa0cb2034c6710ef61304232891316ae1a0c4e182111081019e054820900ce046442d833700d2049c1a14069815e088c583830b024e0b4c0348853103e21e41c0830c80d30744057830b05a62a6c31b806910a20e041ee874d0eaa22a439d87a513ce0cf440c816313a901a6427812b143e21d2033c0a90412019c429884304462c1c09382ab103e21fc25e807f04020f2a033c0a90ce2082408c885b066e049c1a18b0700d2074454d863709c6019c65b406983a22a6c31b877b0c5a138c034806790a20e0416e83dd0e9a1d443aa88a90e761bc43d289e715ee0c5c19e833b026e206414b814f00cd01a6001826f025601a44814343906a20fc41e838105ba072c50f43378242046a08cc20916922102040c55316ad01be02e86710ef60cdc5a6806f010201c408c8bc5047e0c8a19bc2f30e1d0cb61118b2286270e0415a430d93ce22ac46840478702011a037c06f059a2f12180c8bb070a0ab455588950a1a13e420842e185ae17a43ed87e70e761d5c39683e305fa0b043698bdb0df207fc0fe88c7068211840a842df87422282161c2bd017e0b5c31b85e90e7e1cec44a874d0fb6266c1ed865b057630545ed846103fe1dca15ec2d70c6e22ec1568723112a1cec3a887e1067a0f6c5c5865a856b0b5c31b83dd0e9a1d3c39d889106760cf445d899b03fa025c05f86a685570dfc1c0885b0c9e0d6c50d871916f90a7e05d88a083eb1d440fa42678702288c4598aee8413099c10486970d2219c414f882f056a32da108c2e716fa2112104c0a90412099c09382110c8620bc54d8623057e21f465a87530f5e0aaa15ac2b511050a7e14f881a856b14140cb42ad928622f445d42ab889e12f45268b968413084410481bd04e20ad4155885104e221dc0de82bd10810aae156885110b60e0416e82ab143e20aa155c2bf055621da15ac271037a000c1e88121109620a443582ab056a20ec15ec0bb096a021a15ac6910a860ee426942718242046c054420984221a44338877b04ce000c0908817101a204413882bf0396046c40c80ff09660aac156880f196a011c3aa8c590f4a0822156c6910c8610b42a142ab940a216a0fac7e103e90a7e40f880d051b16f41054271902e049c40d426f90da130443a426d87ba1d343a788a911622e343b8865a84cf084441786910c86000c4378527024e199c2d9820b10f909563d78532842320bc46f820b0152083e093887c8417113c15f8b5d196908160e580ff008d080e0fd86a683eb305c64487ea832f07d465a415f8c6e26e2093c6710ef61a5c4f140ab857e237c2ee40a9800621ba043c30d1141011e1ee88ab0b0900ee07f86d88043011c1128036802f13fc0d34003822a04840318003002e06f401084ff00750086010887c80ff06f44298879129e229c1ee403b8ba6069a010c0150ef61a5c6088203091a008401d855b002a005c09080871106) (q (ReplayFast.packedGroup 6 0x42c5b88139006202bc077810b042a03cc5ef869f001e081610e847881df03bc09c823b00960eb419140ef926232cc09f81390062187c59e80ee82730ad443b820502720c742648144856b04e4102831d028a0af419642ab8ee61682102c205046e0ad418f4205856a04e40fe820514820f94155431f821e0c844d78072857b0af4178c9a7110904e60a18138857b0ad41788715076226ba15ac699110a0cac31582b5046e0bc4659828502260af424042b5856a092418ec04b075a0bc430f8a4685e713741e542f185e20bcc1248139063e0c741fa862b028904ae285812a85e7180411f8c2685e30bcc1788cd688f32104441885b105e16f43b442b99106216c0af882e840b092409c804b0571076e0f581db00e50196458847900c9050e1648cb2814303d40a1409f8142027a088c763022107be18681ee822323ac00782290409006647888d30032044221bc32b086d02261aa82650596325409e83a70112022c46041ef83de0772240c625075a2914530447d8b7a31b223cc1c10b1911c619a8666819717344568721019632e42c9422d845a31c2237ca4107e907be1d681ef03f9119e0a6814f113107761f783f103ba290222fc1e1117e0fc422ac3b514810e161c28b6288a707740f789e512ba0fba226c367168e2aa2223c37511f9108e1b38ac90845110e0ee81ef00e510de1aa826507de07bc1d3411182220f4a199c1630c5908ce1b48a7283a70dac18740578eb61daa022c233119601a2009c013084a015a01bc045006d04ce202844f0eca1e245e18493092a00fc231853d114501f62f482d705fe1c8c4548af713a2279c1998133072601f40e9442f88b612b423c442d880a17ec30288ad0dd227f42c94415861a1052100c4bb018e0be422784ff00d6127c100442b8a762af206ac0dd0856039c06a800f06e624b2215c7f90006209a03dc0e5099e01ec66d8b22885307b40a04421861a17aa20bc3290c5910561b1866e8487090c1834411866a19aa0fac63703e902fe31e80be825318f409442df86620b7a041c6130105008662f802088170cbc67e4041897a0102204c61517ad04be198812e86670cc419941018c1e04020e8c12103a107ce33881f28413184c10443c786620f1a0f8c55b03e10f9e2ad853087c3156c29643d98ab614aa1ebc55b09a50f4e2ad85588797156c2ab43b98ab614ba1dbc57d10f90ebe2bc887c874b15fc43e41eb83d621f20f7c1ef10f9076e0ed887c83bb077443e43a38a2621f21d0c57510f90e7e2b8887c873712fc43e4399898e21f21c7c54f10f90e1e2a8887c86f7153443e43638a3e21f21a8c51d10f9078e0f1887c8687148443e43418ad621f219bc4cd10f90cd628d887c865b134443e432b8d4621f2194c4c510f9079e0f3887c86271a7443e430d8d4221f2180c5b3112508e6315848481230d5404841f78d320ec41fa4189855e08e209cccb3046e04e4498409585ae18dc2f48943055a07dc3ed88a90e76239c04a41318c6e26d40fa81310312049a0f4c1e90cd90b8649080e5099e0c24187860905d6038c24342d38092051a0d6c147027e06b4264811e859f142c4c38054858b187c5bd42c391d6003c4468204833b0b240ce418d85c6063215ec04b0289067e1ac819e85730eb41fa42b587ce2904155c10f06450a760878072853703fc4c24039866a00e20ecc77b115d01060208a1082bb1e044568b0a812309940cf81d913c9003600682610122057214bc53f15a21592149c0bb16f1021e1af8086850313245f2427f86b2067c1f882d1074d001e31e800684fb0e94177834884f70dbc4bf4271817606fc4c187a10ded09be60d89d484d313f44a1413b996604ec498426587ee0fc416783a6843f18d410f42598c920d6434f866a84671194261848484230b5c1a0420f838a069a049c0290125082631e890e840b03b4187420189fe24d20fec3f707e20ebc52041f5867a233c32d41f38ef61a6434441d180c600e20b7c65d04fe196a059c0b302dd019660c80650b721daa00cc5e908d612742a585530031072e31e82510e1906a627381a8838f03fc2f487750f02300a0dbc5e905ae18f446341b38a0a06120cfc3f707de07a41d3418d8c7a0cf44c5814b029a29a203dcc67090e002403d40978c8625d2003c0bf003e262c19e86770b3a07f404b8006812b02fc00f8397130a1ee44c58677012a07ec12c4109979e2fd44e6890b172604220b4c003007221cc489887a82a70e5c119412f8176253a060c0c114c904b65c28bca813f027c1a5407b805601a2000c1bf0972142c05e812b0f4215a4461812d0efe1de438287e1026a059c4a285b90cc619740ca807b084a18cc3b786cf0dfe054c00085bd00ad04b605e84b90a1611fc0958a9100aa06fc25c87a1118614d428585690dde02f409680f5081604ba096c8610c3a1164253412b913a22c4533412987360cf40ca8678824f0b0415d8706824b0d6466541238b9204b208ccbf507b60f740d98b92822f09941a4410d802a21cc001880a8207133c2a140ef847a0ca205fc39906760a6c33b40b593b62852056c5fb0f36190c00c40a9882e106c2e240878c9219aa03fc4c1174d01be16a872680d32c5c0a14067833e0472023c38905720f6a01cc0670d2219c43bd820907a2048405488ff00d2011c093891303e62a6c0e8806f10b6) (ReplayFast.packedGroup 6 0x21bc08880d500160084000886f009a13f400a877b0006044405787f701c203442d8862d001e2064254822108b6038c6288a5880170134010800110de044405781c509fa00543bd862d095204ac24440018042013400580e501e2043408a822300c6127c0008490822b039440340f181ca002c010869900c600840268491100e0744000885e80c7212442580030ff9002e212800b02220084026822310ca045434880e51002202406a80630fed0396010886f02220344078800f0446219407284968447002c0a684970846201a078c00b0222038440340e385d20d6c183400b844603c407180030452002c088804d11ea21940a6869f1356220c58e885a8447008417682410446048442f81d1093d0906090817505da088e111807a81e30484088802101e20b9424b8ae882230e3443280e30a1e03961ad885b05ca0dd4026881d110613fc0e282411289038e010886e80030dd4172886700022052010c021029a0442010c02110c901ee0a683068043005444283a100f6038c173802080f7038c17582ed001e03b4026807b0c562da2071c04d074201ec24180e5099e0c2c46580e30915120e0e8880687430dd43488447012e324c28a84570839008600a877b115e0082133cb830d090086010880680c7018c133430b81ca0c2a026c04d0c362cfc316832d06660e84229c86f02eb05d443243a1809a2cfc0a68453090501361f2814d092e0134184830f05da08a4007404d8742053411181dd05960fdc221804d055e092213dc64504f51096212885a81c70884071449f821a217a1d0c32b07c902c6058882e85e30e84417426b84d60bc2054c26b01510836135820c80ff09ac03f445388a620ba15cc26b0571111e223882e889b11344174407880e20ba21bc437105d0446088882e8847108c4174089811220ba048c091105d0036006882e89331f6441744978ec620ba13dc27b105d0996132882e892b31ec4174491968e20ba1c6c38d105d05b60b6882e827b04f4417448f84d630c2242caaf105d120e588882e89031f54417447993ca20ba235c7d7105d1106220882e88d328bc417446394aa20ba22fc703105d016e02d882e80b30164417425f84be20ba12dc25b105d0b1e163882e84c7098c41744578b8220ba13cc279105d0df613585c480bb0174417426184c220ba1bcc379105d0b2e165882e80c309ac0304289851220ba143c287105d017e02f882e86e7170c417428b851620ba1b6c26b06f90d6e1ad882e844b08944174221844220ba114c229105d0b36166882e8447088c417436786da20ba1b0c361105d0b961b9882e829b0d9c41740b186da31fa04dc2e5029a02c4231809b0f16124a22ac0bb06621b5221dc0b90d5910a619683b7075e10d422b4425969220ba12ec90b183a2f0a0cfc25d105d020627f853b0101050e0a1819e85070a0c41744138c721db200ec35f05d2021c648866914960072208c78f091d0ff6202855d0d12171c29a87ab0be610221bac375105d0e16644838517420aec35a4165875a0fba09bc953105d01de28281c5163215942f7879f0f021022009c1bf137e1b043d2813702ce05942b2856900ee004c21284d915610a562f182950bb50f9e1d1841c87cb22141dcc01510c90e861bf839718d20fba1cdc63105ba0e5c4c2849706790b0e44a87e10e461cec45482d50c620e5c4a18893130a14040c842338b7a264c17e41f38c9e0eac0f9422d965e266a03dc07b105d05d6001880682df30640b78635045a2fb2075c61d0ef60054430408191e61cda03dc22302ea07440758807099e03945068b73087201ec04083e682eb05d443240eb81d61ac20bac3670ec605d419582c306ce1d8c1dc82331596003a0bac36707360f940ba83b9074218b4300888e82eb0d9c3b1823302ea2daa1f2c36702210e6e1b38a4e873316042d0436f8a7a12420d1c6bd176904ce0d183f4808310143b280410c2a1cd407f822f046204ca1aac355105d0c7e3f787e10c260e5c3c286590a6a13b41d742c9863e32cc1d982c907dd0c861b7882e863f0fc422a83f685f71a54442405780ae0ff213fc35f082108462b484d50acd07360dd81cd0da5054e1cd815280ff21bc13f807e83270b5c20982510c7e084419d8193079109fe1b8886480ff219417d827f0a4e1a7c33789630c8a191c20e843b00fe04e218ec7af178d09fe293831302c60bc208bc65105ea045a0a1c14304fd0bc6208866f0c0619146848482857b0fec44c40d988ca11a42ff82e7111a0c2c07280d8856b12e40e38b2a85630ac4192423d866a252a11dc337085108761b4845e831b014402782dd0319019e30485ff08d211940338326820310142e6867f0fe61fc43c48791091e17cc080415f96c2057a106c3f507de079c1be4035806a15ba102c7a1113a1cda0a5c6090bfe291a0a2c14f0296242a089c877099221dc52b8205022621dc31281a1043a274c2358bc107a5044e1028877022605140258ce30c5208dc106421d840a21dc089839919c618a411b81eb041b01cc0d78a5683d7012c0f58144840b21dc2648ce312d507de311813b865a2cfc31640ef8d3e18b2018c9f301de043c018813b148207dc079c139065900c6079803103da246c34c813985e221da079c245027100c609c8147015e085411e820d006203744978205198d00c607781390062))) (q (ReplayFast.packedGroup 6 0x22243a6874f1152224403283190dbe228203cc2d5007217a41c0863700f21d3409383dd161a062c39f8733063101e631b838105aa17a4454873b02a20c6404c897880c7247c44a875116ea1f84394871d05aa00e415f888904e62adc1c5807900c61c1a0d3c91f112a1f84391873b11520b542f483810c6e08b44bc88930632135c2dd819082a3078c4db8202810b102c44a8108809b0cbc17c80848087116c22782d70072013464483850d8e07b4395876517862564021404d880a0b5c01c85e90e9a1d3c3c088910c2e28d445d82fd0a7a085c082401f84d21f943d287e10ef21f6c39d84fd0c6e0b5c22784b7034e158441c8a7b0376007c1ea833d067613640a886fd0df20d343ca82530a9210ec507401f89fa09a43f287a5034e06ec3f08779096e29ec22785610fce1d5c3ed873b0c6e0b5c156822d01920a3c35383db03fe0e0c0f3804c800b0b5c01c87570e5a0e1417f82fd0dc61c4400f80048023113c01c8011110a1a44321877b0bd213b44a385b30a661ef43e387810eae185c1fe855f12c9081627f8205041d08761bf8888843713fc67e8c5d041d07ce25889d48073005401c8884839b1a444424193861a191c4d24167817a06fc0b3408590de210416a81f30e9a1d3c3aa873b11221e9467e830503820bf440e82170d561adc03280850ae6086c0c98a85046207340d3886e843721040f987550f4a21bc3a78891060a0b5467e881d05fa019404285730382085c3558015110a216c11881cd11061a4423684ed034d02161bf838110b600544428085110507ce444838106fe0054442885b10820b5443782bf172a207404282bf10de21041f1838905aa0e2c64486b503da22543f08063110507b618281c118aa0bf2042c64f0c361a441b2808483cf117422d84750a9220e43ef41e387020c5a0edc361103907461ae881c8313062412441cf96ce196a0e1c37b1109049e31b874d0fb60f741ed865d1126049c2788c14831f070c2dd85b51082031c28280190ce2034c1aa885b0c6e288c25b844f18c61f9410f87a50d6624442b08799031e15220e1c8410a0a006433187e70fc21cb43bc873710ee044c428840b050221920d5c0d30caa00c4428884105aa04841e885bd00321a645f3886f09fa12dc22786630fb61f9439d87a5122215840c7853503e6216c1b6863702c206ac1bf895d067601d412681ce81a7034c0dac8850d320b220d5c5610ad214d40d8868b19760fd20a7c885043a207428286370062214416e8be70b6216f40c28bb710de21dc27187db0fc21f8c3f2844f08b6231c3b087790f5e1e940a785611666166c23b82950a7a0fe412e407f8176030c03f881c812f025c1f241878bde17dc0b3833b009e093c12689fe829f11840a785370db5057e0c3881c817f0b5c2f48293017e31da0aec3b7074a14d42768b86828b146440e41398a2e207208fc85b10ee0a6c4284111817a136a080c33b067a09340a240238d6a0a6415080230896177a032c89100c9038e071801881e71264112828281d7089424a40d38ce20062066c1b10ded02e61cb815e815b10140ae40a783c62072047c8771106113c29d863109fa16f45df4019803213240794081864209ec08883e70cd501b629d84ab0b9a1cdc04081c30eea1de40da88e70f462cd44ce847b073a2e8a00cc885014e02b43188019002a1734432832b0b620054432832b0062247443b845b095a1014544853508520edc036808f175502b600c80a7110a0a142e6861d0c1e13f431884b711de113c2de85bb122e000429a85391082127452b845910a20b543078631162629643e483fb01722822053c883014e0f9434f85b10271029e1f288830626006444281ed123616c4513814310b6214443b863d072e12b4080853508520f3c4d7406193020d3c1a381ab014d00664378061110a005426780d30bd203ac43380ad023e03344d3801910c1047e267831317d208f2075c0eb099e03bc2fd85ff0d3e16c409c823c81d7018444140d3802a210443282e106d6220a030c88500c2132419689a719a901861f2888500c218c419581ed10de2f7c45789130bfe1bcc63380d30f5a10a429a8abd0fda22c432e84ed142609d41d2406180c221ba066c9a701d50186442801510ca2214318860f0b9a018436b87db11ce033433a80df8a6a02c65ab887680d30c743f14061806213b428281d11196207406f81e117f22fec0f48069023e260402481ab02fe02c421e806083a313b4282848b0233037c40e41098ea21f845ba89cd02120e2c08c416f8ef60cca0a6c367103904ee1a8881c826f076c0a3814100960a72096c2d70c6e08ca08ac1e7103904461b18406821b0cac2f540f1861a11c2066c6310855001610d80050199039607a872081c3038416940e38c3604ea06ac44f17dd0346165843680fb04b41e3407b81860cc403e406391da05ba026c2d70bd218dc27e87c8804302ec279400b90ee2e6440340018002201c005802102220bb40a6849719b10086000800b029a125c088807b0452334c4034001884a0084000886f009a0444005814d092e23d427f81bf00c61bdc3cf88e7163a220c546837f0279018e005844d1109002e432800b00c6220c08880d101c204dc0074063801600543bd8021000221bc001810d1012111c1ba8c930c86025c22b841d09ba099c270400b8042) (q (ReplayFast.packedGroup 6 0x1546368807096e022c047821f029d022e2d88bc7043d015600e88830006219408680e310ee015440340278002007444185bd00062194069892d100e021c446800f151626b4187802710a2216c07380e107de31b405c8880810f000c43280d3100e000400e88830b7a0bb4475830910de3114636810d10ee0b3c318888103ba18dc114885a803b000c432836b0d3e007404380b501b20adc1f783f7034205841c8808b01c2223417688eb124602f4051809d0bf6276c32380ef04f6129c1eb40e19516062206cc00310ca0dac1c880d911d6223400780ed03a503660018865016a201c043801d10de02f44ed85cd0f8902f634f836b000226943348c9101520b2205ac00310ca0dac0694087800621941b5808705da0bac47a8c41001d021e001886506d60cfc491401d8006219434f836b003a0c6414f866b0c0a090a00ec00310ca043443b869f00020dac00b886f01c6201c2578193017a021c1bf81ef10a22f2c3c188d9113a1fbc00e866b016a18bc53f401d8d3e13b41b18a01083a29fc322802d0039021e1b5869f03b9007634f877b04e60d040774017866a058c135400380020afc00a8003002e036440381bd18be0f8c3a788b1010e00740b44087839a32dc0d98882803b00540018001057e0364403801710a2175c42d81ff091a317c1e884530ef603841af81e3003a021c5c8824f05e600b413940e181fe06f415f83e30ea61ebc3bd88830b7a02ac2e3826706fe09b206cc01710a2000415f80150006038c01f887700ae040c4ed81cd10de0a441bf8381003a216a02bc1c5110614140d987e50f4a07ca01fc0e3057e16c40e688830b7a06cc12a87e2802f000c000801710ee044c00a83d1100e114c48981cd196e11f444140178006000401f874f0eaa22c43d2805701c607140d988830206005c4374057891a0b9c00a877b000600041e8880708a606f4162818b01b22df46338163036607cc44184ed13b6073433382a90c1500fe24682e700020afc00a877b00060f44070880708a605d40de83df06fe0b140c580d911c60c945be8c6701ea08ac25a840502c602b4227875d0f3e1ef42f18211081e103428185b7007e015a070c001057e000c07181c507be0dfc471810b05ce00543bd8b411386003a06ec20304420c9a001c3d102f2114c00180dd0002046c57180e103a2216c31b85bd057e07b44f78162823705e44038c5f10a20f44229800301ba000418481d110b60b741c0811b10ee0afc4d989e682f300041e880dd0006038417c80e304ae16f442d82bf0c6e27ba070c88305320c22001c00105d60bb40078003100e0f4406e8227061e0a6444180e110de038c2de84fd057e113c4f540e187a20374001880705d60bb400784cf044e0c3c070817916d10a2e0ff82530639037606e8c6f08a5082e334866b1922115c0a2841c832f076c0aa834a8127088c101826680670e4c1ca8bfd1149000e04980010066000c00a8cb6800700cc001886f0c020cca019c20b012600cc27682e718be065c441420b81260ba442d803305ce000c437829d0516005462f8851039a0a92019c09305ce0bac176800f000621bc3048033041600540e6800118be000c4378163051a220a152c169057e175a145c0010125082e049800101260bac001886f05da003c173860900660a2c44185bd18be082c0b1428b81260bac176800f07a2000c4378b7d0f6e0ffc17382e90c0a1804333866b002a0dd4145837d0b4609cc0d783c5054a0abc01a428b8c0a180413385a306f9024e01c884080b3016421f843501260a2a18ec19f069108d614e84010cd50026004823485cb080c1724319822a0a3c1fb424b849a092c03943178406088c1344313852a0514337427f852a09fc33741c383860eba12cc25910c90c3602d818286171f9c39681e6860f04e449542fd8b8e17340ff82e58442099a0dcc1190276122a0d1c1db04c200340ac834e81fb03f40dc853d03450b86189833285a709cc5c1826883e31dec646841682c305840f842c982c20f820bec17d1039060e0c1881c82ff05fc40e418183022072150c37910390a7e1a1881c83ab075440e41d783ae207202dc05b103905de0bb881c82f305e440e405d80ba207206dc0db103903a6074881c81cf039c40e417382e620720bdc17b103907960f2881c83bf077c40e41e183c2207214ec52710390a6e1ab881c85330ddc40e429586e22072147c3691039033e067881c81af035c40e40dd81ba207202fc05f10390a06292881c84ff14a440e415982b220720b8c171103905560aa881c82d705ac40e415782ae207213dc67107a509d6347888484e71a1444242698d122212133c68711090996345888484bb0e1c4424253877a2212127c3bf110909361da888484970ecc442424987822212120c3c3110908ce2aa888484530eac442422387622212110c3bb1109087e34c8884841f192c44242038c4622120ffc64f110907de31b831e82a7185421640cb8c22032a07cc61302a501ee001807a80ef12c403b4081861a0202056c6150159026e07c809a838f12bc0e341ed96e621120f3c331053d059e27f816682d300540b441cb8b6e072a006c2f50019078e324827e83770d5413240c1897603020c9c3a30325062e076824a803307dc00c4103820600620a8cbe70031049e299878681330b5401c85e9042e) (ReplayFast.packedGroup 6 0x134428891b020612a4264886f10ee00b4021885a805b009400588650002210401c8807020621bc0198015039a276c20082e5012e0514016404d801621940128017057e00543bd81cd0002210401c880705aa014c027885b07020f6c3a688a9115e0132029c00b10ca009400b82bf002a1dec0e68001108200e44038b950075013e00a877b039a276c20082350cd23244026837d1152168c3a6821d04cd005e00b800b10ca005400088410072201c0e6877b004a00cc01dc8af10dd00ce0058865002a073400088410072201c2d8820510ed009600588650033000442080390139005e150800b10ca00544ed81cd0415002e34f800a80270bd40d1400b802602040548017001621bc4898877003219940128851134e0c5c04983cb00e22a82012c001108200641ac885b05ae005c0368807052a06fc05d800b10de244c43b833101fe10ca00cc00b10de244c43b8017003221444d382fa8033002c437891310ee005c036880700022104198802510b6006458d89da8033000442082d5002e01b4403800b10de004c04080a90cd63244276829d00321072012c01700da201c005886f122621dc2598013010202a41e88001108209643248235087e02ec0df841d0076169c1bf83f107de06741a3400b802e0204036801308e6014c14a83590cca216c0058851009e246c18b809300662a82005c00110820b5c27f8807037e12e4061833100160f1c04782df004a28944fc861d0e461cac2d186ef0e761b041338c3306fe061a029c01700da201c00985b3000221040298851192e0bec42d806b05ae29dc5608bc680a7005c03688070972000442080c30026020405485b30662002c1e3861d0e461cac394877d0f5e2aec5e389db0cd63244276841d020e11fc06085950b460fe4044889910b6085c1178206802f02040368807002616cc1e88001108217a4210887700fe101425a801710de01f422d8851192e246c0f7885b052a199416b809b011618f405a83030432085c35b80bd0a82014c3b78a09039617e2029c50900a60fe421384490ef210c205ec45b170e104427b8509141102d625a84050bd2026c22d87230e5622540db877d0732160c0888927084e0af2045c31704460e7c12e846e802f005c0b183330cca17fc11e40898452099a01ec0c300790206036801300022104190845706e604f420e837f0c8e2e44040820b0cd621bc3e084df09ba022442d808b10a2013c17d408b900e000442083310daa002c07a861d094d0226190808904f208940ad406d80260004420810301c600c40a185b110de214442d8877134e10144ed877b00da06d414a84ff0dd6009429a85a304e501b619081b4807b071c59040138026191420d84190cd2199c14a803d02a20b24071403d8002210400986450cce13b43348295083610642f48807017600f443782c90976108443b807d164210145c388510eea14d40658316807b201c000884105b6216c16b80130c8a199c2768669052a03c400cc1bf0002210405d86450836113c25e891310ee269c00c84330662214404983170b8e14d4374879f0ac5006643b80f501fe2144111831706460f2c11f81328027022c20e801310de148c33385fb13b60b8448982848027022c20e8013007a049442d863d10a20004420827f05ae031c20f85e9123612a4027841506c6006421083210cce201c43b845b0b9a10140a9809b0e461dd41818b21042e086427b889914120aaa027c8510002013c028c06b0062201a027c4ff10a2246c254863d0002210416b80c70bd230b417f810713f221dc39186ef0f421fb42d8873b15e20a5c05f8806807b004c428808b083a276c04983170cce0d8c239891b00621754019c3d7093624c2009c08b083a09fc092885b0026276c6488667064213b41b180258002210416b80c7004a30b467e88770e461cac39485b10e7626fc360877d100e12e40df829302ce2a4409a8051009e17cc0c3831500660ce410b86d0804b1dec00088410662201c2d882d310ee14d420286ea80270004420827f024a216c16b863d072e00943378669082a13b430185fb011e01b40008841018e17a46168cfd10ee1c8c39585b10942239c40384a90826004a012c321024a216c1cb863d0002210413f82d7018e107c04780a319fa1c8c395873b13160cf40c682e304a2119c0808219007a0fec01240a380022104198809d81c6201a047c001017a2102045c00110820c4c045808f10a20274051832106b2216c05a886f017b02f4036c331100e16c40368876817b0004420839705aa30b467e88770e461cac2d8873b0d82201c0c68166816b191c60240a38c8e19a204ec6470ef6199c26e82d2811f191c047831709ba199a047c08b0c8e0c4c00088410cce145443780310402201a045c6470746199a043c28100be057a02ac05d001d009e24281d703ca11e40b2401d81f221da001c3ef07e20b1c2214001803a220c00188650002009c043828f00aa054423e8806810f009c000801d110616f4001886501a624b40438807001e310463680e6804f022c000801d110616f42d7800310ca0cac3bd833300aa009c0ee82d10495022e000801d1106000c43282b7004e0d4c147885b00aa0544403847d06560ccc0b1891b0ef602e44284055803a220c001886506a6216c31b828f000216f4437850b0cc21f843f187790f5e)))) (q (q (ReplayFast.packedGroup 6 0x220c0018005015e228444a87e101c613f40c2400590ca00040058883000606ac432821f03c2000c0058001065a051c0a08a43053607a4123824b0419000e0008841000e00e44038005065e005442880030232133c00681df03aa01cc24c8249046e052c4998035090d00360048141028e043c657804b0092091403986070c12052c615800e8007001c0008841002a000c005888310de00440038001000a00543bd8841065e214401c88070006002c0ed81ff05de11ac1108197002e291c24c81df00a900160038015000221040038039100e000c3bd800d0362077c0ea80730026216c00f886f0232133c1838005127e2da45fd83cb004a09241588274804b000442080070072201c08c8b69091624ec465800b110621440228381034e00ac3628215001e08ac12d8212803f002c441801310b600044208007003e000a009c0011082001c01c8807001a077c0ea807303b607fc129819f0516004c1a382f7001e05ac079400d800221040038039100e003408c84cf060e00940a089c1000a122c017817e800b002c441885b000221042398007000613b44a180050fcd00960008841000e00e4403800d099e046418381db03fe021c20e82630282051c01280610442118a012c465195d00360008841000e000c005888310de0034008c01f10b500360008841000e00e440381ff0026003406d80cf001d00360ff801303b6000c0038001108200e4403800b001a0044016815902ae05540b883d9001e10e421a802505de117c1a4807302da00da012c1ff005a05641ec843f02e205540ab81db0ef600940138073054e0a8c13a8289005206b2016c1db02fa0d2c02e87ce804f076c0ac815507b201cc0cf8440804b076c02d805502fa02340a3813f09922602006c1db0006002c127825300e60b3402a400780060004432804d004a001c0a8806b100d001e012804d10ca000c013800d10b6001c0f0802d009e21941f48032809f219400381e503ae01cc01383eb001a216c026814d0016220c0008841015e035c07481731176003c44a825b0fc20c041434033900e2fec43b8b1b10a2019c11c402d90ca001c0f281d700e6009c1f5800d00e2216a003c00b11060004420800d10b60b5c0128865029a000c2f48007015e22ec1568723112a1404278873b11ce1f841618129159e2f3c428890b00ea0eb42404007809a21940a88807001a216c012814d0006001c0af818117f6016c02e8877014a2c6c428861f075a2eea003c8650016220c0008841001a216c16b8025029a17a42768943055a08b43ed873b11ce001c1bf8480801b009c432814d001a0fa41f581e503ae01cc0cf834702ae05ac02c400d809a21940a6800d006604e4140841d0ca2098c13e8851005a013a006c04d10ca053417a81a30ca6194420e805f0502060c006806c809f0134432814d010e013c019800d0302045c0ac841c809f21940a6804d010e04e420e8263009e0d1c036c15508f20fb2027c04d10ca0544403802500060dfc1d4808304f602c2013c07900da216c432804f03c2201c012804d0006002c44180011082009c4288095163613c443b82c313be2fea013c14d004d01e6036885b10ca013c0f281d700e611e4038c04d029a002c4418001108213b409c828102ee08b420e821504be0a0a036c865009e07940eb8479029a0e9c1f7405981d611a4007404f809e216c02c88070016220c000884105ae00940268865029a000c2428851012a2c6c27684f110ee0b0c3468bfa804b219410f802480a7034c403402590ca00940f281d7029a092c029402590ca053401282cb07e50096432814d00490166026815110c9015602d815f02fa05640ab83d908820164130800e809b002c4418003009a21bc432800110820154403806b04ed01560a680d280a711e41f7404f83762192026c8650016220c001886f09fa05340008841043e013442d89430fce1cb40278807078e009c428404f843e05340f083f707e2093423c404d8ef6087c001886f029a07fc1148089009a075c3b383ee809b087c04888070ef607fc11482690016220c0008841090a0fcc4288479056a08cc43b40438cda291a019c011005b035c074800e801b05341d3800d068a0c3200bc09f01b6003a008c1db0302057c0ab8054801b016c186815f02b2055c074800d001d000e0018cb706560ee2001c0011082004442d800310ca00e440380a7065a005c09d81190372232c1d7802f035205fa00bc001108200e4403832d0016220c437802d0702005a016c91b10a1005e01c863705ae0cbc0d3813100f216ec06488bb0cf60ab439184f50e760642001c85b029a04542428851000605440b1813b100e0ebc0518535002e0fcc23c825d071e082446e811e802f216c0018163022a04ec1d7814d035e005a001c14d000621bc0a68115090a214400588830002210431b82d706fe00b406988070f820cc403d83c70c760ab443b8723112a03dc07d84f50a0e0ca439d859903ed00b60a68115004b093400bc47907ed004600c80d110c9002e01280170016219400a89db0002210401c88070bd207343bd82bf005a0cbc2d8810310a221dc5db886f08b600cc227840500222ef429a826904e60b4c1bf82410566171c2d1840300e6178433386690362012c3de817b01ca04fa016c00b10ca009400a81cd002e00044208039100e) (q (ReplayFast.packedGroup 5 0x7c4328c53100e044c053832d000e32dc43785bd091e116c25684050026216c15c82d70c6e1f6c4f681cf0f0211142c18493081205740cc81048027080c17e80250f7a02aa006c013001a002c44180030b7a01a400b4013801a001400088410006005430f8865002e0454018832b0fce201c19981fd0e5a21bc14d8ad510b50036009802310de0034014c0050062088c10180030016220c10f89130b7a113c01381e503ae256c039811d046e3082013c0050016220c0fe83f505360adc42d863713d9009610182ef0442037419280f5045602b2006c02310de000442088650072201c08c80050026002c4418003099e16f4247800d0a6606c45b640238026001400088410016220c00185e909fa019413b874f0f061efc40380310226219422d84ab0b7a123c33188891912041c3f3836f0e5a1c7c18285770d9a008a009c00504060004420801f10ca004c01c813b100e029c08c833716d204dc1248042803f080c440811504460fd4520825d04d209941078a86802721bc4328453000a044c00088410072002c44180030bd216f415f8065095a10143a787830f7e02ac5d4888907c6173c0cd8126800f080c65b88ae800b0004420800b1106000c4288013000a0cbc19888650356201a002c0130016220c00286310006001c00b87db11ce173455e8b3501bd001e002801307720004420800b110621bc003827700a5004e00288510006004c403801f02760004420803910ca0cc400b87e70e5a2284057832b02c60724199401f80022104009880700060014428833105aa21bc53b88950fc2005e00581a51105004e00288510002210400588830006004c197886501a60a6c05c885a8027029c00288510016220c1dc80d30536216c0038119066e04ec11d848b01ea00bc1cd814902fd001e00283b90536216c4378851000a0e5c000884105aa002c44180030b7a04b44cb896103ea086410b87e709b2065439681c10791001642880011082002c4418003000a0cbc1988865100e06ac051400590a20004420800b110617a4002880700722194003827710de087c3bd89130c5a21dc25480ff00821cd420287b10fca08c438480fd024611445f9890a800f00044208807007221940038011910205ba003c80700022104005888300060b544378a77112a1f84395877d0f8200e44328115110216f425d8c2909da001c42d807b10ee0ca40e14007822a2204114829b07e100164288005000e0544432800b1106000c2de82bf01a9001e0028cb703b10016002886f10a2048400088410016220c00185bd057e018c03282190e9e1efc04c83e3008e0e2c093400590de000442088510016) (ReplayFast.packedGroup 4 0x216a003c00300022104003801910ca00c440380bb0016220c00686310c3e0cac199886f18c612ec624887702561164194849d0fda2afa003c007001a214400180011082038c00b830b100d001e428800d07720b2c00180011082002c441832b01a20bc442d80e3100e0cc40f3800708aa1c8c43780ff00390036008820300060004420800b110617a465b833310de142c06380130062088c006880710ee12ec59084050eea2e1c29a831704ca171c0a9401380060004420886f018e002c441850b08a6044c21784ad18c6004c3ba401190a2000c00088410016220c2f48cb70ef60054432801110de142c06381f110ee00f421784ad100e1dd448e832d0f02185c2028535146a10a407a81ea802b000c00588830002210401c832f010a00ec403400d87a207c2003c50b09762332002c0030016220c000884102a20244437885b0c6e01ba001c001000a00340038003002a01444324003800e0014001800b11060004420801f0062088c403821f005216f443787c1097a113c27e8c7d004e1e84066401f80060034000848f0016220c2de800518a6201c0898007089e12c429989ed0f7a004e31b802510b5001e00588830006001c318801510ca045419585bd002e1f6c2d788e7056e278453f4007801a001418880011082002c44180030bd2))) (q (ReplayFast.packedGroup 3 0x21ba002c0090016220c00180070a0a0004420800510a200c41388806800b0024003800b110600044208003043e0014403802104ee1bbc437812f122621da002c0070016220c00081ab00090026000884110ca00e44038003000e071400588830a0a00241978851022612c40f9879f0f4222c4012894310b50026003844f000221044328039100e000c0e2800b110614140048851022612c435d826f0b7616d416082bb17c201da004c001108200e440380070016220c001810904362254399886f1142247c26780af016e0314004800f0d4e015c01f8876801f000442082d50bd207e40fd800f06360124050400d86aa) (q (ReplayFast.packedGroup 2 0x201c1e681bf017602cc49482ff00360b6423e86a6801b0024001800b1106000442080050c6200c4428806f02a221ba004c3b9000b002c4418003000e141400088410012001410f8011100e06fc198885118da1bdc11185bd0f420b2c45883ef12860032008c009000e002c44180010006003e0a881ab031e) (ReplayFast.packedGroup 1 0x400588830006001c0028009001a01ac0078806801b000c005888300022104003800514421f9c382872d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2076757 : (runProg 6 (evenMask 217) (s2076757,get4 s2076757 0) p2076757).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h36 h50 h56 h58 h64 h84 h92 h116 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u51 := (R (R (R Z4153 u50 50) u114 114) u115 115)
  have u99 := (R (R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103) u115 115)
  have good : Claims4 f s2076757 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3951,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u1 Z823 1),(R (R (R Z1759 u97 97) u100 100) u114 114),(R u121 Z2938 121)⟩,⟨⟨(R u7 Z341 7),Z4152,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1122,Z2156,Z3240⟩,⟨Z509,(R Z1312 u58 58),Z2343,Z3452⟩,⟨Z701,Z1554,(R u57 (R u51 Z2499 51) 57),Z3716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3979,(R u1 Z44 1),(R u1 Z44 1)⟩,Z895,(R u37 Z1906 37),(R u121 Z3037 121)⟩,⟨(R u65 Z421 65),(R u7 Z1149 7),Z2219,Z3306⟩,⟨Z546,Z1384,Z2371,Z3545⟩,⟨(R u71 Z739 71),Z1574,Z2722,Z3759⟩⟩,⟨⟨⟨(R u36 Z159 36),(R (R Z4028 u50 50) u114 114),(R u36 Z159 36),(R u36 Z159 36)⟩,(R u116 (R u84 Z1006 84) 116),(R u101 Z1940 101),(R u57 Z3124 57)⟩,⟨Z455,(R u56 Z1202 56),(R u124 Z2252 124),Z3337⟩,⟨(R Z595 u92 92),(R Z1472 u30 30),Z2394,Z3596⟩,⟨Z772,Z1597,Z2788,Z3829⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4071,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1054,(R u57 Z2076 57),(R (R Z3183 u30 30) u58 58)⟩,⟨Z480,(R u57 Z1251 57),(R u101 Z2310 101),Z3413⟩,⟨Z652,Z1534,(R Z2456 u64 64),Z3654⟩,⟨Z796,(R Z1631 u64 64),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3958,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u65 Z840 65),(R u36 Z1822 36),(R u121 Z2944 121)⟩,⟨(R u71 Z362 71),Z1127,(R Z2168 u122 122),Z3260⟩,⟨(R Z519 u3 3),(R (R Z1337 u92 92) u122 122),Z2347,Z3470⟩,⟨(R u7 Z707 7),Z1558,(R u51 Z2607 51),Z3722⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4008,(R u65 Z64 65),(R u65 Z64 65)⟩,Z907,(R u37 Z1911 37),(R u124 (R u116 Z3086 116) 124)⟩,⟨(R u65 Z428 65),(R u71 Z1167 71),Z2223,Z3318⟩,⟨Z554,(R Z1391 u92 92),Z2375,Z3568⟩,⟨(R u71 Z746 71),Z1582,(R u101 Z2738 101),Z3764⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4035,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1017 84) u92 92),(R u56 (R u36 Z2023 36) 56),(R u121 Z3138 121)⟩,⟨Z460,(R u84 Z1213 84),(R u124 Z2259 124),Z3372⟩,⟨Z599,Z1495,(R Z2408 u39 39),Z3612⟩,⟨Z776,Z1602,(R u56 (R u51 Z2807 51) 56),Z3833⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4078,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1075 u69 69),(R u121 Z2100 121),(R Z3206 u122 122)⟩,⟨Z484,(R u121 Z1268 121),(R u101 Z2320 101),Z3427⟩,⟨Z679,Z1538,(R Z2461 u64 64),Z3663⟩,⟨Z801,Z1642,(R u57 Z2921 57),Z3880⟩⟩⟩,⟨⟨⟨⟨Z35,Z3963,Z35,Z35⟩,(R u65 Z856 65),(R u37 Z1875 37),(R u57 Z3011 57)⟩,⟨(R u71 Z368 71),(R u7 Z1135 7),Z2193,(R u124 Z3291 124)⟩,⟨Z526,Z1341,Z2353,Z3491⟩,⟨(R u7 Z716 7),Z1563,(R (R u51 Z2618 51) u52 52),Z3741⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4015,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u51 Z935 51),Z1931,(R u57 Z3106 57)⟩,⟨Z441,(R u71 Z1174 71),(R u36 Z2228 36),Z3323⟩,⟨Z569,Z1397,Z2379,Z3574⟩,⟨Z758,Z1586,Z2748,Z3791⟩⟩,⟨⟨⟨Z264,(R (R Z4044 u50 50) u114 114),Z264,Z264⟩,Z1032,(R u36 Z2029 36),(R u121 Z3149 121)⟩,⟨Z469,(R u84 Z1225 84),(R u124 Z2268 124),Z3382⟩,⟨(R Z621 u5 5),Z1499,Z2418,Z3616⟩,⟨Z780,Z1606,(R u56 Z2815 56),Z3841⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4138,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1100 u30 30),(R Z2112 u97 97),Z3211⟩,⟨Z488,(R u121 Z1276 121),Z2332,Z3434⟩,⟨Z687,Z1542,Z2468,Z3674⟩,⟨Z806,(R Z1655 u92 92),(R u57 Z2925 57),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3972,(R u1 Z40 1),(R u1 Z40 1)⟩,Z881,(R u101 Z1892 101),(R u57 Z3015 57)⟩,⟨(R u1 Z398 1),(R u7 Z1143 7),Z2200,(R u124 Z3297 124)⟩,⟨Z538,Z1364,Z2365,Z3525⟩,⟨(R u7 Z723 7),Z1568,(R u37 Z2710 37),Z3754⟩⟩,⟨⟨⟨Z141,Z4019,Z141,Z141⟩,(R (R Z969 u67 67) u115 115),(R u101 Z1936 101),(R u57 Z3116 57)⟩,⟨Z450,Z1184,Z2236,Z3328⟩,⟨Z577,Z1461,Z2385,Z3579⟩,⟨Z765,Z1591,Z2762,Z3806⟩⟩,⟨⟨⟨Z285,Z4058,Z285,Z285⟩,(R Z1046 u5 5),Z2064,(R (R Z3179 u58 58) u64 64)⟩,⟨Z476,(R u57 Z1244 57),(R u37 Z2291 37),Z3390⟩,⟨Z635,Z1530,(R Z2432 u103 103),Z3620⟩,⟨Z790,(R Z1627 u30 30),(R u56 Z2869 56),Z3868⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4145,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1109,(R Z2140 u58 58),(R Z3234 u64 64)⟩,⟨Z497,Z1288,Z2339,Z3443⟩,⟨Z694,Z1546,Z2484,Z3710⟩,⟨Z811,(R u36 Z1723 36),(R (R u57 Z2929 57) u58 58),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3952,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u1 Z827 1),(R (R (R Z1761 u97 97) u100 100) u114 114),(R u121 Z2940 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z4156 u50 50) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1123,(R Z2164 u122 122),Z3247⟩,⟨Z512,(R (R Z1313 u30 30) u58 58),Z2344,Z3456⟩,⟨Z702,Z1555,(R u57 (R u51 Z2503 51) 57),Z3718⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3999,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z901 84),(R u37 Z1907 37),(R u121 Z3038 121)⟩,⟨(R u65 Z422 65),(R u71 Z1158 71),(R Z2220 u99 99),(R u124 Z3309 124)⟩,⟨Z547,(R Z1388 u92 92),Z2372,Z3563⟩,⟨(R u71 Z740 71),Z1579,(R u101 Z2729 101),Z3760⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z4032,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,(R u116 (R u84 Z1009 84) 116),Z1957,(R u121 Z3132 121)⟩,⟨Z456,(R Z1203 u20 20),Z2253,Z3339⟩,⟨(R Z596 u92 92),Z1473,Z2401,Z3608⟩,⟨Z773,Z1598,Z2799,Z3830⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4072,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1058,(R u57 Z2080 57),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨Z481,(R u57 Z1253 57),(R u101 Z2311 101),Z3415⟩,⟨Z659,Z1535,Z2457,Z3656⟩,⟨Z797,(R (R Z1632 u30 30) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3959,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z843 65),(R u36 Z1831 36),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z365 71),Z1128,(R Z2169 u122 122),Z3261⟩,⟨Z522,(R (R Z1338 u92 92) u122 122),Z2348,Z3477⟩,⟨(R u7 Z710 7),Z1559,(R u51 Z2613 51),Z3724⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4009,(R u65 Z65 65),(R u65 Z65 65)⟩,Z917,(R u37 Z1912 37),(R u124 (R u116 Z3095 116) 124)⟩,⟨(R u65 Z431 65),(R u71 Z1169 71),Z2224,Z3319⟩,⟨Z558,(R Z1392 u92 92),Z2376,Z3569⟩,⟨(R u71 Z748 71),Z1583,(R u101 Z2740 101),Z3784⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4041,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1023,(R u56 Z2025 56),(R u121 Z3142 121)⟩,⟨Z461,(R u84 Z1219 84),(R u124 Z2261 124),Z3373⟩,⟨Z602,Z1496,Z2409,Z3613⟩,⟨Z777,Z1603,(R u56 Z2808 56),Z3837⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z4132,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1076,(R u121 Z2102 121),(R Z3207 u122 122)⟩,⟨Z485,(R u121 Z1270 121),Z2325,Z3430⟩,⟨Z680,Z1539,Z2462,Z3665⟩,⟨Z802,Z1652,(R u57 Z2922 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3964,(R u1 Z36 1),(R u1 Z36 1)⟩,Z859,(R u37 Z1885 37),(R u57 Z3012 57)⟩,⟨Z386,(R u7 Z1137 7),Z2194,Z3293⟩,⟨Z529,Z1349,Z2358,Z3501⟩,⟨(R u7 Z719 7),Z1564,(R (R u51 Z2619 51) u52 52),Z3746⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4016,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z938 u3 3) u20 20),(R u101 Z1932 101),(R u57 Z3110 57)⟩,⟨Z443,(R u71 Z1175 71),Z2230,Z3324⟩,⟨Z570,Z1400,Z2381,Z3575⟩,⟨Z761,Z1588,Z2753,Z3801⟩⟩,⟨⟨⟨Z267,Z4048,Z267,Z267⟩,Z1034,(R u56 Z2031 56),(R u121 Z3150 121)⟩,⟨Z470,Z1235,(R Z2271 u100 100),Z3384⟩,⟨(R Z625 u5 5),Z1527,Z2420,Z3617⟩,⟨Z782,Z1611,(R u51 Z2817 51),Z3854⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4139,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1102 u30 30),Z2117,Z3231⟩,⟨Z491,(R u121 Z1277 121),Z2333,Z3436⟩,⟨Z689,Z1543,Z2471,Z3675⟩,⟨Z807,Z1656,(R u57 Z2926 57),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3973,(R u1 Z41 1),(R u1 Z41 1)⟩,(R (R Z887 u20 20) u50 50),(R u101 Z1901 101),(R u124 (R u121 Z3026 121) 124)⟩,⟨Z410,(R u7 Z1145 7),Z2203,Z3300⟩,⟨(R Z540 u67 67),Z1365,Z2367,Z3528⟩,⟨(R u7 Z725 7),Z1569,(R u37 Z2712 37),Z3756⟩⟩,⟨⟨⟨Z152,Z4025,Z152,Z152⟩,(R u84 Z999 84),(R u101 Z1937 101),(R u57 Z3117 57)⟩,⟨Z452,(R u56 Z1191 56),(R u36 Z2238 36),Z3331⟩,⟨Z579,(R Z1469 u30 30),Z2388,Z3589⟩,⟨Z768,Z1592,(R u56 Z2767 56),Z3823⟩⟩,⟨⟨⟨Z287,(R (R Z4059 u50 50) u114 114),Z287,Z287⟩,Z1050,(R u57 Z2067 57),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨Z477,(R u57 Z1245 57),Z2299,Z3401⟩,⟨Z644,Z1531,Z2435,Z3635⟩,⟨Z791,(R (R Z1628 u30 30) u64 64),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3873⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4146,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1117,(R Z2141 u58 58),(R Z3235 u64 64)⟩,⟨Z499,Z1302,Z2340,Z3445⟩,⟨Z697,Z1550,Z2485,Z3712⟩,⟨(R u1 Z814 1),(R u36 Z1727 36),(R u121 Z2935 121),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3953,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z830 1),(R u51 (R u36 Z1773 36) 51),(R u121 Z2941 121)⟩,⟨⟨(R u7 Z343 7),(R (R Z4157 u50 50) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1125,(R Z2166 u122 122),Z3258⟩,⟨(R Z514 u3 3),(R (R Z1314 u30 30) u58 58),Z2345,Z3458⟩,⟨Z703,Z1556,(R u121 Z2532 121),Z3719⟩⟩,⟨⟨⟨Z61,Z4000,Z61,Z61⟩,(R u84 Z902 84),(R u37 Z1909 37),(R u121 Z3041 121)⟩,⟨(R u65 Z424 65),(R u71 Z1163 71),(R Z2221 u99 99),(R Z3314 u120 120)⟩,⟨Z548,(R Z1389 u92 92),Z2373,Z3564⟩,⟨(R u71 Z742 71),Z1580,(R u101 Z2732 101),Z3762⟩⟩,⟨⟨⟨Z178,Z4033,Z178,Z178⟩,(R u116 (R u84 Z1012 84) 116),Z2011,(R u121 Z3136 121)⟩,⟨Z457,(R u84 Z1209 84),(R u124 Z2255 124),Z3341⟩,⟨(R Z597 u92 92),Z1489,(R Z2404 u39 39),Z3609⟩,⟨Z774,Z1600,(R (R Z2802 u114 114) u120 120),Z3831⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4073 u50 50) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1067,(R u121 Z2093 121),Z3193⟩,⟨Z482,(R u57 Z1254 57),(R u101 Z2313 101),Z3424⟩,⟨(R Z675 u30 30),Z1536,(R Z2458 u64 64),Z3658⟩,⟨Z798,Z1634,(R u57 Z2919 57),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z847 65),(R (R u36 Z1839 36) u52 52),Z2999⟩,⟨(R u71 Z366 71),Z1129,Z2170,Z3262⟩,⟨Z523,(R Z1339 u122 122),Z2349,Z3483⟩,⟨(R u7 Z713 7),Z1560,(R (R u51 Z2615 51) u52 52),Z3733⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4010,(R u65 Z66 65),(R u65 Z66 65)⟩,Z928,(R u37 Z1913 37),(R u124 (R (R Z3101 u92 92) u122 122) 124)⟩,⟨Z436,(R u71 Z1171 71),(R u36 Z2225 36),Z3321⟩,⟨Z567,Z1393,Z2377,Z3570⟩,⟨(R u71 Z749 71),Z1584,(R u101 Z2742 101),Z3787⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4042,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,Z1025,(R u56 Z2027 56),(R u121 Z3143 121)⟩,⟨Z462,(R u84 Z1220 84),Z2262,Z3375⟩,⟨Z605,Z1497,Z2414,Z3614⟩,⟨Z778,Z1604,(R u56 (R u51 Z2811 51) 56),Z3839⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4133,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1097 u30 30),(R u121 Z2106 121),(R Z3209 u122 122)⟩,⟨Z486,(R u121 Z1271 121),Z2329,Z3432⟩,⟨Z682,Z1540,Z2464,Z3666⟩,⟨Z803,(R Z1653 u92 92),(R u57 Z2923 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3965,(R u1 Z38 1),(R u1 Z38 1)⟩,Z864,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u57 (R u51 Z3013 51) 57)⟩,⟨(R u1 Z389 1),(R u7 Z1139 7),Z2195,Z3294⟩,⟨Z531,Z1358,Z2361,Z3519⟩,⟨(R u7 Z720 7),Z1565,Z2700,Z3752⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4017,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z945 84),(R u101 Z1933 101),(R u57 Z3111 57)⟩,⟨Z444,Z1177,(R u36 Z2232 36),Z3325⟩,⟨Z571,Z1406,Z2382,Z3577⟩,⟨Z762,Z1589,(R u56 Z2755 56),Z3803⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4049,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1041,(R (R (R Z2058 u100 100) u103 103) u120 120),Z3158⟩,⟨Z472,(R u57 Z1239 57),(R u37 Z2278 37),Z3385⟩,⟨Z628,Z1528,Z2427,Z3618⟩,⟨Z785,Z1612,(R (R (R Z2855 u103 103) u115 115) u120 120),Z3861⟩⟩,⟨⟨⟨Z334,Z4140,Z334,Z334⟩,Z1103,Z2124,(R Z3232 u64 64)⟩,⟨Z493,(R u121 Z1279 121),Z2335,Z3437⟩,⟨Z691,Z1544,Z2474,Z3707⟩,⟨Z809,(R Z1657 u92 92),(R u57 Z2927 57),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z3974 u50 50) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z891 84),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u124 (R u121 Z3028 121) 124)⟩,⟨(R u65 Z415 65),(R u7 Z1146 7),(R Z2217 u99 99),(R u124 Z3302 124)⟩,⟨(R Z541 u67 67),Z1378,Z2368,Z3531⟩,⟨(R u71 Z733 71),Z1571,(R u37 Z2716 37),Z3757⟩⟩,⟨⟨⟨(R u36 Z154 36),Z4026,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u116 (R u84 Z1000 84) 116),(R u101 Z1938 101),(R u57 Z3118 57)⟩,⟨Z453,Z1196,(R u36 Z2241 36),Z3333⟩,⟨Z583,(R Z1470 u30 30),Z2389,Z3591⟩,⟨Z770,Z1594,(R u56 Z2768 56),Z3826⟩⟩,⟨⟨⟨Z290,Z4063,Z290,Z290⟩,Z1051,(R u57 Z2070 57),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨Z478,(R u57 Z1248 57),(R u101 Z2304 101),Z3410⟩,⟨(R Z647 u69 69),Z1532,Z2437,Z3652⟩,⟨Z794,(R (R Z1629 u30 30) u64 64),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3874⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4147 u50 50) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1120,(R Z2142 u58 58),(R Z3236 u64 64)⟩,⟨Z500,(R (R Z1310 u30 30) u58 58),Z2341,Z3446⟩,⟨Z699,Z1551,Z2486,Z3713⟩,⟨(R u1 Z817 1),(R (R Z1737 u33 33) u50 50),(R u121 Z2936 121),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z3954 u50 50) u114 114),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z833,(R u36 Z1819 36),(R u121 Z2942 121)⟩,⟨⟨(R u7 Z344 7),Z4167,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1126,(R Z2167 u122 122),Z3259⟩,⟨(R Z515 u3 3),(R (R Z1336 u92 92) u122 122),Z2346,Z3469⟩,⟨Z704,Z1557,(R (R (R Z2537 u97 97) u114 114) u115 115),Z3721⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z904 84),(R u37 Z1910 37),(R u124 (R u116 Z3083 116) 124)⟩,⟨(R u65 Z427 65),(R u71 Z1165 71),(R Z2222 u99 99),Z3317⟩,⟨Z551,(R Z1390 u92 92),Z2374,Z3566⟩,⟨(R u71 Z745 71),Z1581,(R u101 Z2736 101),Z3763⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4034,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u116 (R u84 Z1015 84) 116),(R u36 Z2022 36),(R u121 Z3137 121)⟩,⟨Z459,Z1210,Z2256,Z3353⟩,⟨(R Z598 u92 92),Z1494,(R Z2406 u39 39),Z3610⟩,⟨Z775,Z1601,Z2806,Z3832⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4077,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1072 u69 69),(R u121 Z2096 121),(R Z3205 u122 122)⟩,⟨Z483,(R u121 Z1265 121),(R u101 Z2317 101),Z3425⟩,⟨(R Z678 u30 30),Z1537,(R Z2460 u64 64),Z3661⟩,⟨Z800,Z1641,(R u57 Z2920 57),Z3879⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3962,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R u65 Z849 65),(R (R u36 Z1843 36) u52 52),(R u57 (R u51 Z3010 51) 57)⟩,⟨(R u71 Z367 71),(R u7 Z1132 7),Z2191,Z3263⟩,⟨Z525,(R (R Z1340 u92 92) u122 122),Z2351,Z3488⟩,⟨(R u7 Z714 7),Z1562,(R (R u51 Z2616 51) u52 52),Z3739⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4011 u50 50) u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u51 Z932 51),(R u37 Z1915 37),Z3105⟩,⟨Z440,(R u71 Z1172 71),Z2227,Z3322⟩,⟨Z568,Z1395,Z2378,Z3572⟩,⟨(R u71 Z751 71),Z1585,(R u101 Z2745 101),Z3789⟩⟩,⟨⟨⟨Z261,Z4043,Z261,Z261⟩,Z1028,(R u56 (R u36 Z2028 36) 56),(R u121 Z3144 121)⟩,⟨Z467,Z1222,(R u124 Z2265 124),Z3380⟩,⟨Z609,Z1498,Z2415,Z3615⟩,⟨Z779,Z1605,(R u56 (R u51 Z2813 51) 56),Z3840⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z4134 u50 50) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1098 u30 30),(R u121 Z2109 121),(R Z3210 u122 122)⟩,⟨Z487,(R u121 Z1274 121),Z2330,Z3433⟩,⟨Z685,Z1541,Z2466,Z3670⟩,⟨Z804,(R Z1654 u92 92),(R u57 Z2924 57),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3971,(R u1 Z39 1),(R u1 Z39 1)⟩,Z869,(R u101 Z1891 101),(R u57 (R u51 Z3014 51) 57)⟩,⟨(R u1 Z392 1),(R u7 Z1141 7),Z2197,(R u124 Z3296 124)⟩,⟨Z535,Z1363,Z2362,Z3524⟩,⟨(R u7 Z722 7),Z1566,(R u37 Z2703 37),Z3753⟩⟩,⟨⟨⟨Z87,Z4018,Z87,Z87⟩,(R u84 Z948 84),(R u101 Z1934 101),(R u57 Z3112 57)⟩,⟨Z446,Z1182,(R u36 Z2234 36),Z3327⟩,⟨Z572,Z1447,Z2383,Z3578⟩,⟨Z764,Z1590,(R u56 Z2757 56),Z3805⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4057,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1044 u5 5),(R (R (R Z2060 u100 100) u103 103) u120 120),Z3166⟩,⟨Z473,(R u57 Z1242 57),(R u37 Z2285 37),Z3386⟩,⟨Z631,Z1529,(R Z2430 u103 103),Z3619⟩,⟨Z787,Z1614,(R (R (R Z2857 u103 103) u115 115) u120 120),Z3866⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4141 u50 50) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1107,(R Z2138 u58 58),(R Z3233 u64 64)⟩,⟨Z496,(R u121 Z1280 121),Z2336,Z3439⟩,⟨Z693,Z1545,Z2477,Z3708⟩,⟨Z810,(R Z1658 u92 92),(R u57 Z2928 57),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3978,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z892 84),Z1905,(R u124 (R u121 Z3029 121) 124)⟩,⟨(R u65 Z418 65),(R u7 Z1148 7),(R Z2218 u99 99),(R u124 Z3303 124)⟩,⟨(R Z545 u67 67),Z1381,Z2369,Z3534⟩,⟨(R u71 Z736 71),Z1572,(R u37 Z2719 37),Z3758⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4027,(R u36 Z156 36),(R u36 Z156 36)⟩,(R u116 (R u84 Z1003 84) 116),(R u101 Z1939 101),(R u57 Z3123 57)⟩,⟨Z454,(R u56 Z1197 56),Z2250,Z3336⟩,⟨(R Z593 u92 92),(R Z1471 u30 30),Z2392,Z3593⟩,⟨Z771,Z1595,Z2773,Z3827⟩⟩,⟨⟨⟨Z293,Z4070,Z293,Z293⟩,Z1053,(R u57 Z2074 57),(R (R Z3182 u30 30) u64 64)⟩,⟨Z479,(R u57 Z1250 57),(R u101 Z2307 101),Z3412⟩,⟨(R Z651 u69 69),Z1533,Z2439,Z3653⟩,⟨Z795,(R (R Z1630 u30 30) u64 64),(R (R u56 Z2883 56) u64 64),Z3875⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4151,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1121,(R Z2143 u58 58),Z3237⟩,⟨Z503,(R (R Z1311 u30 30) u58 58),Z2342,Z3449⟩,⟨Z700,Z1553,Z2487,Z3715⟩,⟨(R u1 Z821 1),Z1756,(R u121 Z2937 121),Z3945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2076757 ok2076757)
