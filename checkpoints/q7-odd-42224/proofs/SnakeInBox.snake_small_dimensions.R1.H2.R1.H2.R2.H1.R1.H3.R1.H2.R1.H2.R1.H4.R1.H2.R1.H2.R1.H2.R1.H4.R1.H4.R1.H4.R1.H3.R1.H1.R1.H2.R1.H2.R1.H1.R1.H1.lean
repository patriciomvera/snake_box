import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2486812 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 100066027552796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 58827831894059) (lf 1794243) (lf 1007735)) (node (node (lf 2214731789) (lf 125356808634426) (lf 2214731789) (lf 2214731789)) (lf 12282405043) (lf 103367511432038939215052822) (lf 8389533793)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 33539064504365) (lf 52232909938719) (lf 3391803)) (node (lf 123705863954589) (lf 35738356260897) (lf 57731273498697) (lf 3342703))) (node (node (node (lf 78582687194285503361908741) (lf 105564659515436) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 103915728511147) (lf 647239) (lf 135255098540210)) (node (node (lf 10134659219) (lf 12885819456) (lf 10134659219) (lf 10134659219)) (lf 99517816152213) (lf 48933972287513) (lf 3383707)) (node (node (lf 120407194837147) (lf 138553766936676) (lf 120407194837147) (lf 120407194837147)) (lf 106115557187741) (lf 123709958062288) (lf 3375433)) (node (lf 6644129827) (lf 1859779) (lf 16040960235) (lf 3359103))) (node (node (node (lf 40133852209157) (lf 116560312827956) (lf 40133852209157) (lf 40133852209157)) (lf 12819243183) (lf 123709085524113) (lf 16577781975)) (node (node (lf 46731190542357) (lf 16913031292) (lf 46731190542357) (lf 46731190542357)) (lf 1581239) (lf 136903762026649) (lf 3424537)) (node (lf 720662262378037388) (lf 7084401006900703232156) (lf 15504007331) (lf 3359063)) (node (lf 12148056227) (lf 125908377247941) (lf 62129722466349) (lf 15033171975))) (node (node (node (lf 112709673787525) (lf 116560447045686) (lf 112709673787525) (lf 112709673787525)) (lf 11216124826914795126800) (lf 12544200349672429731860) (lf 16980476092)) (node (node (lf 117108525670533) (lf 15301640271) (lf 117108525670533) (lf 117108525670533)) (lf 94905178124558541550665754) (lf 53332555816989) (lf 3440941)) (node (lf 12819095703) (lf 106115691405487) (lf 1062977070777794724) (lf 3514795)) (node (lf 11745419427) (lf 57729259986953) (lf 62129856929895) (lf 105563317338136)))) (node (node (node (node (lf 1597573) (lf 116558702215196) (lf 1597573) (lf 1597573)) (lf 102815948431523) (lf 1679437) (lf 1007715)) (node (node (lf 5436088337) (lf 138550948364346) (lf 5436088337) (lf 5436088337)) (lf 12550856883) (lf 9076798002144061571222) (lf 3162371)) (node (node (lf 10330573011789929414664) (lf 16644751446) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 68723570860077) (lf 105785658223678075989245982) (lf 3408193)) (node (lf 106113677893785) (lf 4362592289) (lf 128108608659657) (lf 3506547))) (node (node (node (lf 11074183301) (lf 117659287601196) (lf 11074183301) (lf 11074183301)) (lf 130303739076749) (lf 1695943) (lf 8523800631)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 34638307581975) (lf 136903762043093) (lf 3195149)) (node (node (lf 120409073868947) (lf 138553901154406) (lf 120409073868947) (lf 120409073868947)) (lf 139100906021045) (lf 1013431976446263456) (lf 3195211)) (node (lf 11476983971) (lf 46734143692805) (lf 16040943787) (lf 11543085063))) (node (node (node (lf 13490004101) (lf 126455917625396) (lf 13490004101) (lf 13490004101)) (lf 16040452267) (lf 6107603027) (lf 16712130777)) (node (node (lf 29139004465157) (lf 116561655005256) (lf 29139004465157) (lf 29139004465157)) (lf 1581237) (lf 8265118743802991411352) (lf 3162395)) (node (lf 846764701413179532) (lf 35738356244535) (lf 13134568226422340206660) (lf 3539287)) (node (lf 15369347237) (lf 8412634141899923931268) (lf 110016382146554406048989228) (lf 917511))) (node (node (node (lf 112711552835717) (lf 126456051843126) (lf 112711552835717) (lf 112711552835717)) (lf 12953460909) (lf 119311307530437) (lf 2089087)) (node (node (lf 1237015) (lf 2031823) (lf 1237015) (lf 1237015)) (lf 103916399648923) (lf 53332555767885) (lf 3375413)) (node (lf 35736342749209) (lf 140200686117039) (lf 108203214755541699262988326) (lf 3457381)) (node (lf 15503646887) (lf 99135754527523827993837576) (lf 110621361574202983892762670) (lf 10201194520)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 7315628109) (lf 811059)) (node (node (lf 10805715081) (lf 109964048269376) (lf 10805715081) (lf 10805715081)) (lf 12550824083) (lf 1777753) (lf 3285391)) (node (node (lf 10268876937) (lf 126458870415456) (lf 10268876937) (lf 10268876937)) (lf 35738221912093) (lf 140202833862815) (lf 3547567)) (node (lf 123708011454621) (lf 869299194305052832) (lf 15638257865) (lf 3449251))) (node (node (node (lf 73735) (lf 11543642156) (lf 73735) (lf 73735)) (lf 8707709976289488486540) (lf 62127843418185) (lf 13798732086115580952630)) (node (node (lf 7748434236364146507923) (lf 15033172035) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437512784544503578646) (lf 136903762043081) (lf 3260687)) (node (node (lf 1286173) (lf 17046683760) (lf 1286173) (lf 1286173)) (lf 106115557138589) (lf 7181475939) (lf 3342667)) (node (lf 1351717) (lf 97926090784102505085681668) (lf 62129722712165) (lf 12483354682))) (node (node (node (lf 1155085) (lf 139650057355316) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 14430150867) (lf 8523833403)) (node (node (lf 117108257235091) (lf 126457259802696) (lf 117108257235091) (lf 117108257235091)) (lf 1581209) (lf 6241869851) (lf 3490077)) (node (lf 6375596055) (lf 35738356211759) (lf 130307497681093) (lf 3211615)) (node (lf 99517413499013) (lf 98531217785703672605851654) (lf 139104127590605) (lf 16912539772))) (node (node (node (lf 253969) (lf 139650191573046) (lf 253969) (lf 253969)) (lf 3691421747) (lf 117112082825364) (lf 140204243271870)) (node (node (lf 47830836387863) (lf 117661971955796) (lf 47830836387863) (lf 47830836387863)) (lf 855787295844221082) (lf 68725718556749) (lf 3506485)) (node (lf 53328528777241) (lf 140200551866551) (lf 9076870068535266394310) (lf 3424615)) (node (lf 1908901) (lf 8560262142083443769540) (lf 1076488969238724782) (lf 125354526933016)))) (node (node (node (node (lf 872488965) (lf 139648446742556) (lf 872488965) (lf 872488965)) (lf 26941055131685) (lf 15906480325) (lf 2023635)) (node (node (lf 14027202705) (lf 117660629778496) (lf 14027202705) (lf 14027202705)) (lf 1387141674136125460) (lf 53332287348761) (lf 3449251)) (node (node (lf 50031738724379) (lf 139653010145376) (lf 50031738724379) (lf 50031738724379)) (lf 68723570810925) (lf 53332690051105) (lf 3342661)) (node (lf 1335331) (lf 811075) (lf 16712016073) (lf 3375485))) (node (node (node (lf 1122439) (lf 100067638165556) (lf 1122439) (lf 1122439)) (lf 3154468903) (lf 101553310987325458780586000) (lf 16712130743)) (node (node (lf 46730922074131) (lf 917571) (lf 46730922074131) (lf 46730922074131)) (lf 12819292327) (lf 136904298930389) (lf 3358995)) (node (lf 85837127663781805736230924) (lf 139101174472861) (lf 15504023779) (lf 3424597)) (node (lf 29140078338053) (lf 112713432342661) (lf 68727060930661) (lf 13422878792))) (node (node (node (lf 9887797112474236461060) (lf 13087719478) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 35737416605713) (lf 14430134419) (lf 2072701)) (node (node (lf 86321931657349) (lf 139651399532616) (lf 86321931657349) (lf 86321931657349)) (lf 1531963) (lf 14967070875) (lf 3227943)) (node (lf 12819112095) (lf 34638576148511) (lf 1062977070778040516) (lf 3342687)) (node (lf 30239724199971) (lf 8486430125394151096454) (lf 1135037413930598604) (lf 94568200896536))) (node (node (node (lf 1433745) (lf 13893058618) (lf 1433745) (lf 1433745)) (lf 3959873587) (lf 103367511432038939215151174) (lf 8523849793)) (node (node (lf 118207768879251) (lf 14227996756) (lf 118207768879251) (lf 118207768879251)) (lf 1548349) (lf 105180088500219139439820828) (lf 3473719)) (node (lf 87046200935750735069642768) (lf 140200551833759) (lf 9076870068535266164902) (lf 3441003)) (node (lf 1400875) (lf 745549) (lf 7584194609) (lf 138548666662936))))) (node (node (node (node (node (lf 1106053) (lf 102265050841116) (lf 1106053) (lf 1106053)) (lf 10994736874783114616866) (lf 1925315) (lf 974947)) (node (node (lf 2214731785) (lf 126456320278586) (lf 2214731785) (lf 2214731785)) (lf 12550840499) (lf 122610110881991) (lf 8389533761)) (node (node (lf 13745439023113) (lf 125358687682646) (lf 13745439023113) (lf 13745439023113)) (lf 33539064504349) (lf 69825364418591) (lf 3440955)) (node (lf 123705863954585) (lf 4362592317) (lf 62129454243913) (lf 3457393))) (node (node (node (lf 10000375941) (lf 11543273516) (lf 10000375941) (lf 10000375941)) (lf 130303739125925) (lf 778319) (lf 2023543)) (node (node (lf 10403094675) (lf 16644571200) (lf 10403094675) (lf 10403094675)) (lf 12685058197) (lf 53332287234073) (lf 3178761)) (node (node (lf 102814874558611) (lf 139653278580836) (lf 102814874558611) (lf 102814874558611)) (lf 139101174472891) (lf 1013431976446263456) (lf 3408201)) (node (lf 87650737709102135901454371) (lf 1613893) (lf 15906726115) (lf 3383707))) (node (node (node (lf 40133852274697) (lf 117659824472116) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 941365585509941392) (lf 16577781943)) (node (node (lf 29138736029701) (lf 17046683715) (lf 29138736029701) (lf 29138736029701)) (lf 16711688375) (lf 136904298930377) (lf 3473689)) (node (lf 846764701413228692) (lf 9298010295745849426076) (lf 15772442787) (lf 3408215)) (node (lf 15369281699) (lf 117111747289221) (lf 68726792429645) (lf 15033491552))) (node (node (node (lf 95118293082253) (lf 117659958689846) (lf 95118293082253) (lf 95118293082253)) (lf 11879702701) (lf 12544182333624451366932) (lf 2072764)) (node (node (lf 117110136348821) (lf 917583) (lf 117110136348821) (lf 117110136348821)) (lf 94905178115550791936065562) (lf 68725718605909) (lf 3457325)) (node (lf 14966579351) (lf 106115691405471) (lf 1892455) (lf 3375461)) (node (lf 15503515811) (lf 44535120437257) (lf 69826572574823) (lf 10201096216)))) (node (node (node (node (lf 1204359) (lf 117658213859356) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 5436448837) (lf 1007699)) (node (node (lf 82209907429036952849055752) (lf 139650460008506) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12282388643) (lf 9076770979996205891734) (lf 3195139)) (node (node (lf 10330573015638421454856) (lf 138552827412566) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 35738221977645) (lf 123710025195735) (lf 3440961)) (node (lf 123705863938201) (lf 11806208975238779502624) (lf 15638257893) (lf 3539315))) (node (node (node (lf 13221666949) (lf 123156845821996) (lf 13221666949) (lf 13221666949)) (lf 6936768500368374268044) (lf 1827023) (lf 7986798679)) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (lf 65425170161687) (lf 123709622509769) (lf 3162383)) (node (node (lf 837756402579759250) (lf 139653412798566) (lf 837756402579759250) (lf 837756402579759250)) (lf 103916399599773) (lf 123709555343520) (lf 3244363)) (node (lf 12013854883) (lf 55530236715013) (lf 15772442795) (lf 12080701492))) (node (node (node (lf 13490069641) (lf 12080513076) (lf 13490069641) (lf 13490069641)) (lf 12819226791) (lf 5704933395) (lf 16712016089)) (node (node (lf 46732801187861) (lf 117661166649416) (lf 46732801187861) (lf 46732801187861)) (lf 16711688373) (lf 9150593986187843141784) (lf 3195163)) (node (lf 4228128799) (lf 35738356244527) (lf 13134568226422340206628) (lf 3359067)) (node (lf 12148056197) (lf 1630279) (lf 139104127639781) (lf 1106032))) (node (node (node (lf 112711552966797) (lf 12214730806) (lf 112711552966797) (lf 112711552966797)) (lf 11879686289) (lf 118761551708356) (lf 115457101795695841518534718)) (node (node (lf 30238247673875) (lf 16913129596) (lf 30238247673875) (lf 30238247673875)) (lf 105015911276699) (lf 68725987057749) (lf 3391797)) (node (lf 53328528793625) (lf 140200686117023) (lf 108203214782563297027211302) (lf 3506533)) (node (lf 1368229) (lf 99135754527527676485877768) (lf 140203773485287) (lf 116558433779736)))) (node (node (node (node (lf 1597603) (lf 10469900316) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 7315496973) (lf 679987)) (node (node (lf 14026940553) (lf 12885549120) (lf 14026940553) (lf 14026940553)) (lf 6863008549520194945170) (lf 53332287348821) (lf 3326211)) (node (node (lf 1269787) (lf 15033303136) (lf 1269787) (lf 1269787)) (lf 68723839311917) (lf 140202699612375) (lf 3178821)) (node (lf 123705863905425) (lf 565315) (lf 136904835899593) (lf 3187075))) (node (node (node (lf 188423) (lf 16644407340) (lf 188423) (lf 188423)) (lf 8707709976289488437388) (lf 62128917192777) (lf 17114800375)) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (lf 11437512780695877238806) (lf 119311441666201) (lf 3293455)) (node (node (lf 51129237069845) (lf 16913465468) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472885) (lf 6778806307) (lf 3211601)) (node (lf 29140078338083) (lf 97926681079912863791333380) (lf 62129722712109) (lf 12885426183))) (node (node (node (lf 24740957921293) (lf 102266795671606) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622125) (lf 14698586323) (lf 8255266875)) (node (node (lf 99516339626131) (lf 13422690376) (lf 99516339626131) (lf 99516339626131)) (lf 2040001) (lf 6376087579) (lf 3178785)) (node (lf 6375858207) (lf 35738356211743) (lf 130307497681061) (lf 3244383)) (node (lf 125906229502117) (lf 98531217821735768159698950) (lf 139104127590573) (lf 17046683655))) (node (node (node (lf 385055) (lf 105565599039546) (lf 385055) (lf 385055)) (lf 3959857203) (lf 118761551593620) (lf 140204243140798)) (node (node (lf 47832447000599) (lf 123159530176596) (lf 47832447000599) (lf 47832447000599)) (lf 855787295844155546) (lf 51132995575837) (lf 3522869)) (node (lf 35736342700049) (lf 140200551866543) (lf 9076870068535266394278) (lf 3457383)) (node (lf 1908913) (lf 8560226109437932765320) (lf 1144045712696787118) (lf 126454038577176)))) (node (node (node (node (lf 2483101701) (lf 98967589650476) (lf 2483101701) (lf 2483101701)) (lf 90673421238059478307651620) (lf 13758931085) (lf 2023603)) (node (node (lf 7674638256168252833928) (lf 123158187999296) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1387137825643986964) (lf 48934106505241) (lf 3490053)) (node (node (lf 10404368998033204142098) (lf 126459138850916) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 68723570810909) (lf 106389051217826615441096736) (lf 3211591)) (node (lf 2617548835) (lf 1614019) (lf 1925227) (lf 3391869))) (node (node (node (lf 1237127) (lf 102266661453876) (lf 1237127) (lf 1237127)) (lf 4228243499) (lf 123709085556937) (lf 17114783975)) (node (node (lf 29139004465171) (lf 1597552) (lf 29139004465171) (lf 29139004465171)) (lf 9076653868811560468630) (lf 123709622493337) (lf 3522835)) (node (lf 103914386186389) (lf 139100905971885) (lf 15772459235) (lf 3473749)) (node (lf 55528894341157) (lf 125908377215173) (lf 62129722662989) (lf 1695879))) (node (node (node (lf 9887797121270329483268) (lf 109963377180726) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 62126769446957) (lf 14698569875) (lf 68727731888189)) (node (node (lf 117108525703317) (lf 14227767375) (lf 117108525703317) (lf 117108525703317)) (lf 67624193466427) (lf 14698569883) (lf 3309863)) (node (lf 10671579287) (lf 69823216705591) (lf 1062977070778040484) (lf 3408225)) (node (lf 56628540137507) (lf 8486466157489704943750) (lf 1067481769849749676) (lf 98966247473176))) (node (node (node (lf 927837191354318982) (lf 116560715481146) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405331) (lf 103366625961301253300994070) (lf 8523751521)) (node (node (lf 118209782145171) (lf 16644735060) (lf 118209782145171) (lf 118209782145171)) (lf 35738222026805) (lf 105181121531399715726917660) (lf 3506487)) (node (lf 87046201075363972919820304) (lf 7084410014100092207262) (lf 9076870067985174806694) (lf 3309933)) (node (lf 32438747504683) (lf 876635) (lf 7584161841) (lf 139648178307096))))) (node (node (node (node (node (lf 1204357) (lf 105563585773596) (lf 1204357) (lf 1204357)) (lf 96218878664867) (lf 1925339) (lf 974931)) (node (node (lf 3288473609) (lf 12483166266) (lf 3288473609) (lf 3288473609)) (lf 12148170915) (lf 9076798002144061571270) (lf 8389402689)) (node (node (lf 10330320810210796666888) (lf 126458199326806) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 68723570860085) (lf 105784551419033653416149022) (lf 3277119)) (node (lf 123708011454623) (lf 35738356162593) (lf 62129454227529) (lf 3482023))) (node (node (node (lf 11074117765) (lf 109962706092076) (lf 11074117765) (lf 11074117765)) (lf 130304812916909) (lf 909391) (lf 8523800679)) (node (node (lf 12013707411) (lf 138551351017536) (lf 12013707411) (lf 12013707411)) (lf 846776247694688404) (lf 123709622509781) (lf 3211529)) (node (node (lf 120407060603027) (lf 15435956326) (lf 120407060603027) (lf 120407060603027)) (lf 103916399665325) (lf 123709958062240) (lf 3457353)) (node (lf 11476967587) (lf 42336097181701) (lf 15906726059) (lf 10200743943))) (node (node (node (lf 9740205138888510980100) (lf 123157382692916) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 11745452199) (lf 1728595) (lf 16577650871)) (node (node (lf 46730922074117) (lf 17047249022) (lf 46730922074117) (lf 46730922074117)) (lf 1499289) (lf 123709622395033) (lf 3490073)) (node (lf 846764701413228684) (lf 9298023808193998979228) (lf 8634112179769926238370) (lf 3473751)) (node (lf 12148121765) (lf 125908377182341) (lf 68726792429613) (lf 15301927012))) (node (node (node (lf 95118293049477) (lf 123157516910646) (lf 95118293049477) (lf 95118293049477)) (lf 106114751783085) (lf 12544200348022960848916) (lf 16980476092)) (node (node (lf 6641530511650192507012) (lf 1695856) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 105016045559987) (lf 51133398294557) (lf 3211569)) (node (lf 1318945) (lf 140200686117051) (lf 108203214782563847118798918) (lf 3391845)) (node (lf 12282355879) (lf 57729259970569) (lf 62129856897071) (lf 13087473688)))) (node (node (node (node (lf 1335431) (lf 123155772080156) (lf 1335431) (lf 1335431)) (lf 102816082649251) (lf 6241787981) (lf 1007667)) (node (node (lf 10805715085) (lf 12885450816) (lf 10805715085) (lf 10805715085)) (lf 12282388627) (lf 9076798002144061472918) (lf 3227907)) (node (node (lf 10330573015638421438472) (lf 139652339056726) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 35738221977629) (lf 140202833862875) (lf 3473729)) (node (lf 106113677893777) (lf 12953575613) (lf 136904835915977) (lf 3228023))) (node (node (node (lf 13221798021) (lf 125355869110316) (lf 13221798021) (lf 13221798021)) (lf 8707709976289488486564) (lf 1958095) (lf 7986798647)) (node (node (lf 12013756563) (lf 14362001475) (lf 12013756563) (lf 12013756563)) (lf 11437260579116744491030) (lf 136904298930391) (lf 3211535)) (node (node (lf 981871590655615122) (lf 2031728) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021037) (lf 1859683) (lf 3260747)) (node (lf 15235113123) (lf 55531042086981) (lf 1071986469458690218) (lf 12214255623))) (node (node (node (lf 13490135177) (lf 16644472884) (lf 13490135177) (lf 13490135177)) (lf 16040452263) (lf 6107619411) (lf 136905708339416)) (node (node (lf 46732801122309) (lf 123158724870216) (lf 46732801122309) (lf 46732801122309)) (lf 1482905) (lf 1794139) (lf 3244315)) (node (lf 6375596059) (lf 35738356244511) (lf 13134550210374361710628) (lf 3244381)) (node (lf 15369412773) (lf 56630687899719) (lf 130307900350637) (lf 2031623))) (node (node (node (lf 918820095555379332) (lf 16644489270) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751766673) (lf 118761551708308) (lf 140203773386943)) (node (node (lf 47830433718291) (lf 17046683727) (lf 47830433718291) (lf 47830433718291)) (lf 105015911211163) (lf 53332555767837) (lf 3424565)) (node (lf 18143888220177) (lf 105015911309487) (lf 131407277777123) (lf 3539301)) (node (lf 1908903) (lf 99135754527527676485861384) (lf 140203773485231) (lf 117657945423896)))) (node (node (node (node (lf 873787397950718084) (lf 16644276252) (lf 873787397950718084) (lf 873787397950718084)) (lf 1053944579064422562) (lf 14027432133) (lf 13651140118577370775602)) (node (node (lf 11879587985) (lf 13893107776) (lf 11879587985) (lf 11879587985)) (lf 1482805) (lf 48934106603593) (lf 3350935)) (node (node (lf 32437673631771) (lf 16644833376) (lf 32437673631771) (lf 32437673631771)) (lf 68723839311901) (lf 140202699579551) (lf 3195205)) (node (lf 123708011454617) (lf 581699) (lf 16712016101) (lf 3219847))) (node (node (node (lf 319495) (lf 138550008840236) (lf 319495) (lf 319495)) (lf 3288719403) (lf 53331750363153) (lf 16712130791)) (node (node (lf 15944596496403) (lf 15302418532) (lf 15944596496403) (lf 15944596496403)) (lf 11437512784544503480342) (lf 136903762043033) (lf 3326223)) (node (node (lf 85837127663781805736280084) (lf 17047683198) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 106115557073053) (lf 7181492323) (lf 3375445)) (node (lf 55528357404707) (lf 117111747322053) (lf 68726792478821) (lf 12886007872))) (node (node (node (lf 24740957888517) (lf 105565330604086) (lf 24740957888517) (lf 24740957888517)) (lf 62125695688749) (lf 14295916691) (lf 8255135803)) (node (node (lf 117108525670547) (lf 16644636744) (lf 117108525670547) (lf 117108525670547)) (lf 2039961) (lf 6107586587) (lf 3359011)) (node (lf 10805829787) (lf 69823350956087) (lf 130307766132933) (lf 3277151)) (node (lf 8412526040113556504708) (lf 127008023060679) (lf 130307497500845) (lf 17046757502))) (node (node (node (lf 9961593105864873607174) (lf 13087752250) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 3557187619) (lf 1761367) (lf 140203706269886)) (node (node (lf 47832446984211) (lf 125358553464916) (lf 47832446984211) (lf 47832446984211)) (lf 846779546229620890) (lf 68725718556701) (lf 3359031)) (node (lf 53328528744465) (lf 140200551866527) (lf 8781695141208057757862) (lf 3506535)) (node (lf 1908873) (lf 8560262138234951729288) (lf 7584211053) (lf 10201464856)))) (node (node (node (node (lf 4630585349) (lf 100067101294636) (lf 4630585349) (lf 4630585349)) (lf 90673421238059478307651596) (lf 1062963875027648652) (lf 1859795)) (node (node (lf 1204243) (lf 125357211287616) (lf 1204243) (lf 1204243)) (lf 11363464594523139899412) (lf 53332287332425) (lf 3514795)) (node (node (lf 10404369013426501148690) (lf 15301738596) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723570745373) (lf 123710025179297) (lf 3227975)) (node (lf 2885984291) (lf 1630403) (lf 7181459499) (lf 3416479))) (node (node (node (lf 1630343) (lf 105565196386356) (lf 1630343) (lf 1630343)) (lf 4228243495) (lf 114912724066449) (lf 17114783959)) (node (node (lf 46732801122323) (lf 2031683) (lf 46732801122323) (lf 46732801122323)) (lf 1499317) (lf 136903762026697) (lf 3375385)) (node (lf 103914654638229) (lf 139100905971869) (lf 15369789603) (lf 3490133)) (node (lf 55528894275589) (lf 117111478853765) (lf 62129722662957) (lf 14362001415))) (node (node (node (lf 86321394720901) (lf 12214460470) (lf 86321394720901) (lf 86321394720901)) (lf 62125695672337) (lf 8043744303020015894674) (lf 14020088513050138345532)) (node (node (lf 117108257235077) (lf 14362001487) (lf 117108257235077) (lf 117108257235077)) (lf 94902964506261946789871642) (lf 122060489244826) (lf 3244331)) (node (lf 12819095707) (lf 69823216672815) (lf 8707908163813707907236) (lf 3440993)) (node (lf 56628540203047) (lf 1646665) (lf 1135037413930401964) (lf 100065759117336))) (node (node (node (lf 1187857) (lf 117660227125306) (lf 1187857) (lf 1187857)) (lf 3959840803) (lf 103367511432038939215151126) (lf 8523751489)) (node (node (lf 6715326495144419672198) (lf 138552693194836) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35738222026781) (lf 1826911) (lf 3522871)) (node (lf 88521357631641) (lf 9371810785588483047582) (lf 1908841) (lf 3211631)) (node (lf 32438613270563) (lf 12175328519692063703106) (lf 7583965233) (lf 94568469331996))))) (node (node (node (node (node (lf 1335429) (lf 109961632350236) (lf 1335429) (lf 1335429)) (lf 102816082665643) (lf 1053962173398220994) (lf 974899)) (node (node (lf 5435957257) (lf 16644522042) (lf 5435957257) (lf 5435957257)) (lf 12148170899) (lf 8191327264458147414166) (lf 7584096321)) (node (node (lf 10330573015638421454868) (lf 14362214486) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 33539064438813) (lf 105785658228184424664121374) (lf 3375425)) (node (lf 88521223381137) (lf 4362592305) (lf 136904835916005) (lf 3359091))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (lf 130304812884133) (lf 1712335) (lf 8523800663)) (node (node (lf 14161191059) (lf 139650862661696) (lf 14161191059) (lf 14161191059)) (lf 1499191) (lf 119311441764553) (lf 3178765)) (node (node (lf 120409073885339) (lf 16644882534) (lf 120409073885339) (lf 120409073885339)) (lf 103916399665309) (lf 123709957996704) (lf 3490121)) (node (lf 12013838499) (lf 55531042054213) (lf 16040943843) (lf 10201653272))) (node (node (node (lf 9731907717) (lf 125356405981236) (lf 9731907717) (lf 9731907717)) (lf 12819226795) (lf 5839167571) (lf 16712130793)) (node (node (lf 46732801155093) (lf 13422420040) (lf 46732801155093) (lf 46732801155093)) (lf 2039991) (lf 136904298930329) (lf 3522841)) (node (lf 846763051944411276) (lf 1564735) (lf 1876069) (lf 3490135)) (node (lf 11611185285) (lf 7822338331541218279556) (lf 59930162339885) (lf 15436144742))) (node (node (node (lf 112710479093893) (lf 125356540198966) (lf 112710479093893) (lf 112710479093893)) (lf 12953460911) (lf 12544200349672429617172) (lf 16980476092)) (node (node (lf 7822230218758660702340) (lf 2031695) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 105016045559979) (lf 68725718605853) (lf 3244337)) (node (lf 18144022470681) (lf 140200686117047) (lf 108203214782563847118798886) (lf 3424613)) (node (lf 15503581351) (lf 99135754527527676485877828) (lf 110621361578709332567638062) (lf 109961363914776)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 6241755205) (lf 811091)) (node (node (lf 11879456909) (lf 13087801408) (lf 11879456909) (lf 11879456909)) (lf 12550824099) (lf 9076798001593970114710) (lf 3252619)) (node (node (lf 88520954929301) (lf 125359358771296) (lf 88520954929301) (lf 88520954929301)) (lf 68723839311925) (lf 140202833862871) (lf 3522881)) (node (lf 123705863938193) (lf 12953559201) (lf 16712016103) (lf 3252619))) (node (node (node (lf 7231862348606289805445) (lf 126455380754476) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707655931444491223180) (lf 1712209) (lf 7986667575)) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (lf 11437512784544503578662) (lf 123709622509721) (lf 3244303)) (node (node (lf 981886983952621714) (lf 16912449648) (lf 981886983952621714) (lf 981886983952621714)) (lf 139100906021021) (lf 6913040483) (lf 3293515)) (node (lf 8338730055520019054755) (lf 55531042021381) (lf 1941613) (lf 12214919222))) (node (node (node (lf 7379382255801213173892) (lf 138550545711156) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 16040583343) (lf 5839151123) (lf 8389615675)) (node (node (lf 86321931657363) (lf 125357748158536) (lf 86321931657363) (lf 86321931657363)) (lf 2039989) (lf 6376104027) (lf 3277083)) (node (lf 4228112407) (lf 69823350956091) (lf 13134568226422339960868) (lf 3277149)) (node (lf 15369281669) (lf 98530627489893313900199942) (lf 139104127639725) (lf 2031751))) (node (node (node (lf 918828891648401540) (lf 138550679928886) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460881) (lf 972894631594852500) (lf 140204243271902)) (node (node (lf 30238650343447) (lf 17047347326) (lf 30238650343447) (lf 30238650343447)) (lf 855787295844221098) (lf 68725987057693) (lf 3473717)) (node (lf 35736342732825) (lf 105015911309471) (lf 131407143526599) (lf 3359079)) (node (lf 1351817) (lf 128107668906183) (lf 140203773452463) (lf 123155503644696)))) (node (node (node (node (lf 1089541) (lf 138548935098396) (lf 1089541) (lf 1089541)) (lf 1417261) (lf 15906513101) (lf 2023651)) (node (node (lf 14027071633) (lf 116561118134336) (lf 14027071633) (lf 14027071633)) (lf 1387141674136125476) (lf 48934106603545) (lf 3375365)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 33538661785629) (lf 1843297) (lf 3227973)) (node (lf 123708011454609) (lf 680003) (lf 15638241481) (lf 3277179))) (node (node (node (lf 581639) (lf 139649520484396) (lf 581639) (lf 581639)) (lf 3288719399) (lf 62127843385361) (lf 16712130775)) (node (node (lf 29138736029715) (lf 15436636262) (lf 29138736029715) (lf 29138736029715)) (lf 12819292339) (lf 123709622493385) (lf 3457297)) (node (node (lf 85837127663780156267462668) (lf 139654889193596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 139101174472877) (lf 6913024035) (lf 3391829)) (node (lf 55528894275619) (lf 125907840344261) (lf 59930565189677) (lf 1597575))) (node (node (node (lf 42334217805837) (lf 12214362166) (lf 42334217805837) (lf 42334217805837)) (lf 62126769446959) (lf 14698602707) (lf 114248139091603012690067514)) (node (node (lf 117110136283283) (lf 138551887888456) (lf 117110136283283) (lf 117110136283283)) (lf 1116998272919437464) (lf 104576584825608357357961242) (lf 3162407)) (node (lf 10805829783) (lf 34638576148527) (lf 130307497435301) (lf 3318163)) (node (lf 1368103) (lf 7896134315035445444742) (lf 139104127393965) (lf 85772107743256))) (node (node (node (lf 1302673) (lf 109963645616186) (lf 1302673) (lf 1302673)) (lf 3557187603) (lf 48934106488855) (lf 8523849841)) (node (node (lf 47832447049751) (lf 126458065109076) (lf 47832447049751) (lf 47832447049751)) (lf 855786745484361882) (lf 68725718491165) (lf 3408183)) (node (lf 53330676293657) (lf 140200551833775) (lf 9076843046387410583718) (lf 3539303)) (node (lf 1044931881714614408) (lf 8560262142083443753096) (lf 62129856946257) (lf 16644243480)))) (node (node (node (node (lf 4630814725) (lf 102266124582956) (lf 4630814725) (lf 4630814725)) (lf 90673421238059478307602444) (lf 663631) (lf 1728691)) (node (node (lf 82814444134824463330082835) (lf 126456722931776) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1387141674136010772) (lf 53332287332377) (lf 3547567)) (node (node (lf 102815008792731) (lf 16644866148) (lf 102815008792731) (lf 102815008792731)) (lf 106115557187757) (lf 123710025113761) (lf 3342663)) (node (lf 2886000675) (lf 1728707) (lf 109412288176133265261609002) (lf 3441021))) (node (node (node (lf 1122313) (lf 109963242962996) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 123709085556881) (lf 17114783927)) (node (node (lf 29139004497941) (lf 2031811) (lf 29139004497941) (lf 29139004497941)) (lf 16711606453) (lf 119311307448473) (lf 3408153)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 15772475619) (lf 3539285)) (node (lf 11611185315) (lf 125907571875973) (lf 68727060930605) (lf 14362402902))) (node (node (node (lf 95117487743109) (lf 13893025846) (lf 95117487743109) (lf 95117487743109)) (lf 62126769446929) (lf 1744981) (lf 2072812)) (node (node (lf 99516339626117) (lf 15033172047) (lf 99516339626117) (lf 99516339626117)) (lf 94905178124558541550665770) (lf 53332555817045) (lf 3309867)) (node (lf 14966579355) (lf 96114251527134608856825886) (lf 1044961022799544484) (lf 3490145)) (node (lf 10847144907794593103878) (lf 40136939708425) (lf 1957999) (lf 102264782405656))) (node (node (node (lf 1140957193) (lf 123157785346106) (lf 1140957193) (lf 1140957193)) (lf 3959840787) (lf 103367511405016791359471638) (lf 8523620417)) (node (node (lf 7896026205551489900678) (lf 139652204838996) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 68723839311931) (lf 53332690001951) (lf 3359035)) (node (lf 106113677910173) (lf 1581121) (lf 62129454243941) (lf 3285391)) (node (lf 58827831877675) (lf 1925325) (lf 111225344864161882050265136) (lf 98966515908636))))))
set_option maxRecDepth 524288 in
private def p2486812 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77a212c4250bcd0ece1c983b28a1310942f4450788461422282c4230a0910e6211850687630e4c1d84045806201121e9c03707a50f4601b83d0879f00dc1e7441f883e10e2221c42d13d10f1e1ce89a2809f0e6c1e340398072013a213c427088503f601d80fc81ff00ec07f45f1885a17c222ec39f08b90f261cd83c88be710b42f94545874215121edc39d07b50f5e1ce83d687b30e741ec4a6d849229b20adc03b02b52a26220807a950f143c2924a858c820f542b84a3f888e03cc23e46b187aa28fa345c6b100e9000634580008dff1e8c37f4999812a2662541c6110a951e1e3d1878685c7046c1714a8184120bba366c26b00f51a3608d80010d1a1b3251bca3705311b4e03a86ab0f261b4a3bfc5eb0ce1123621584270a51121e243861909191c1632083d509190d7e1af870500e91ac63bf86b094ff0c7c1b2839094fb05941c84a7b81962952132c9c100f609941c8455d839214e42ae426f888e1182133c26f04cd29e61bb837900f529de29d855a94eb111c23f4a738b8a16fc48e4a7183ce17bc2b94a6f8c0e181452a4a6d8b520842535c1cf0ab529a60df82090455299e10481ae94cb09cc182829c94c7018c0c3814894c3226c52fc68111411a263c9868900011c5e3c7871694bb0b543f04a5b81e6042252cc583079a0f9c23c87410e41295e13880bf0209295614c896b08c1294e1d3892294a30c3c4534a4f817e292a398c73107f9041614c86eb0209293624f80c714950c9614183250549292e0868a498dd60a62523c27305f60a62522c2710565290e30c846a9483111c24a83a708c61da42a44a3f809a0fd251ec4eb08c1254e1a482790716254c51a4a3b8c1611824fec27113f928e607780eb129d255e182895694470e9c5114a378c2611824ecc65d13b2118251ac0f30c5e0ac2519c26d04ca01ea3c8c5b90a911b063c886c08d8f163c326469f8d3e1b1a518c2cf10a128be49882d30d0e229a356c6ad00e928b6375810c94570f342978564927f0b5449a415f929a0a72097c15f025d1a86350862f01e624fa514c58d0c9908fe11f8212944f183c2a54a25882e199a4b6c2cf12691cae39583fc8e6f25b439b4a238a5e152228cc519020d28861d385850a9d287e24f8177020d28760658a1b89da284250cc5bd0a95285e2cc88d8942b16643264a11893a2842509c3a7132928461d38466941f0b543fd4a0d8d0e24c2505c5930c9928262c5855a940f031c231472d8e9e1a461fe86910e591b163b086c4940b0efc2af44b5896a260a4f7c5390b1627ba4b3c18312cd20be2be85490a9e14bc0dd858f105d280e01980350565280625c847293ff031c14f47418f461d024fec319052d1c16358877f0e0927ee229847086670ccc33149f98a720eec2c4855e93ef073c1e2855e93eb14e42f585cb0ae619c42d6855b03c6079c1b281c9041d27ce2858457090927c6229846a93df070c2ad49ed81ba11ba4f5c54103c615da4f4c095048601ea4f3c27305f60a5a4f2c15d0255278e1ea89a70c3a15da4f0c0c709420a64309846293bf194416f49dd8a9a276e4a6829693b31e7c39cc7910e71275e314835b05610dbe1b6807b023e0dbc178436d840e0db2394c3bb0ab11b4639483fc86db0db4177469d8d3a1b424d4c2fb135127561b9837500f5274e287863d0ce5274635086ff05c10d8e10482f486c30d841b149b785e20bd40ac89b6939f1a1c46949cd865e198a09dc2ef02760bda4e5c33d0cc5272630e846c938f10ec29549c58672198a4e1c30b05f6207a4e0c36906d601ea4dfc96b08c526f6319864c93770c2c1878834937325ac14e49b7848e01ea4dac5390ab126ce2e9855a936316bc32f49af8832197a4d6c5d30cbd26ae196866293530d241c549a787aa190424549a58d0e24524d1c6350c6e0f6a4d0c3bb0abd267e138829a933b00541cd839d07e9266e4a6854c86c70d8c03d47698ed21e1439d49998482056403d46e38f0a1b8a133c26700f51d963ce8764932f114c23649858c3a14f44c2846e932b111c23149938a1e264631e84888ddb0c6c27a865c8d971e5436546e18dda1e44370498f927a1c224c6c2cf0fb5262e16a82cd1099262616a898785a2228a4c2c0d100291d9e3c8876690eb21d43d88014930718d42c3864c9303057c096497f820e1bd637a87a30d7925f603a83fd0d5a1e5439444698c3a11a42af497b897211b23afc7610ebd1dc63c887708dfb1a7c37e497982260b823d0c7a30f4125de29c858b0ae5056e0ad80a901f925d6228848892e7114c31046f38d3e1bca4b8c451090925be08486eb8dd625b63ce86be92d71cf4378496981a211542364967832601ea3c3c7870c291a8e03a80450d561e4c351496580c608ca35ac71f0d2b01d434a86b492c70c644b0c1bb052d257e0c2819700f525761d18462928b2514230495b84e6197414c89598d321e7a39ec69d0e79255e13982988f371e743cd495588b618823b7c7a30edd254e38389518f461bd24a7c00100ea1a2c3ca86ac8d1f0004346c68f0d192536377894b8f0a1da24a4c457091d251e13882988e1f1a7c387436786ce0dc41a049458e12250e3ce873680ef01dc03c837a928300041fe868d0f1e1caa34cc6990dd91a4e00086950d2524fe37a82b0927b1e74375493b831e060403d44038806005249cc3bb08d5) (ReplayFast.packedGroup 6 0x2b1a58ac2cf10752c4e3d8856305aa166444283d90d6e19f44454b118e6e041a587c7870dd12a7624a83a7088e2a7440180c102de265439f869f020e03cc586c2c710a52a7617c833d067e20ec40f81bb15392bce07980c715e52a7654e89fe961711f45498106961318cc3104b0782e2041a3bac7250ee91b1e31a86c6960b0b543ef4b0390f2172c2e88874960314e42bb446f897e11ba51ec49f14792bfe18782ff107528f613880c7147a2bf64b5829895f705dc52642458496093433841a9848a06a235fc0c31422043435f893d12860a6c00f8a0695f306f414d4a11803600745084af795e21de4540c28f15012bc6148812305e1084651a8ad90f0906a60d48210858715f408087d101820b0c49785990b1e165446b892907b224842fb890b0d6e2bc449b4af5861a2bce1aa87be95e30b4c33e88a495df09c41aa82b08d6f18dc256850f090a121c22c89d3058e058407e45f7874e14bc250862b079a29044ca87350e761dbc35b85650bee0f9a576c70913c324f44a189e0942326fc14d441f883e17fa161ca1110de245c497868705862292508ca110b2a2482508c0c1122e05c4276864b093e1f442cc858f125e235c1ec843314221cfc39c869f0eba041c28d80e901e613f4243890a95d7055c07e4ae981b611b2573c6b90df12b9601583c895131494295851115112b8e28685248a0311fc240844f0d1e1cac280869a929f03c4076894e95c30eec2af861d08dd2b7e2f6867095bb18dc256864c95b7118c39b810895b31c9437d4ad781f611644d34995892e2652137c49704dd2b5624f8a3c86b30d641ab869a92cb116c143862084db09b44b24ad38896118a560c27901de2b02565c60f0ad114ce39585330d1d0b8e309844b05c51dee2878aca8e5b0bfc182883c8b9317241fe877a82d705ac077810a89f31cb427c4ad194061eb2567c5390b12156a566ca9b156625f2565c4ab0a492b2622b8620958f1d0423f4ac582e61a6a1d0c53d07412b0e287852695830d6415848eb91d6004c00480110ef12afe2eb88e5002600240088014957b09cc51f474f956a1d3a55dc5d312392ae61cf83a10c412ade3688ab588c2103c231474f8d221d3c27d44d7889204642728aaf09ad2ace1cb839308c52ac60b48151020d2abe22484cf08c12ab60638a4695571aac35687130002112c2308463081e0eca0bdc6d302f52aa62dd872a81cf028c0734aa78b6214c42a54aa58892137c2304aa3876e16242ac4a59912a2962550c6330c7221c254fc33f10252a76378873d140d2a6e019803102111c8e3b28722953316842f84a9782ee05bc406485f90be004c00480110ead2a56223849f143e11f4549c7410d792a4624f80c109da1182547c5390b0e156a546c5710aee09342f947158d361c541e8451981e6111c24f86e90de21d04362873d0f0a14642304a8b8962282a43ac00910e922d600488b494e31eec14d41a383fa14dc0d146af889603ac3574a5980260044004874a81a7037c0698760947f031c14c49e98b7a28824f1c58d118b12c432646c38d6e1b0a460c635145121d6009801110e922fe3aa8504917728d43c2834709fa19ca45bc17712a522d600980110ec122ce0fd894e915f042437a85e691531bec392847e8d6b108435a83d2911f161c29c88598abe156c20c804e8fcb18a415747cb8c7617ac2b847c78656018c1154111822207da3e2c8b111be1f044a747c3878a00b42ec82328f7f09c43c682990f7724f437b47b9890e122432083d88f6f0a241b882f68f5f0a44147840084eb09d413b868e8f471064238479d8f160bc23cbc28906e20bba3cac5310f0d1e4e30d82f08f1f0a3c17a478d84e20ac22bcc271055d15d62ba86170af11e2e09484008f13162c4f4436f86560dba3c2c62f13c500563e580148f071f0c3c247798fa21e0a3b9c7a70ef11d863e787728eaf1ebc3b0474b8f6a1d5a3a3c7bf0e951cbe3e387468e4f1f14397471d8faa1c9a214c7b90e39101e3dd8406873b00f41ce43c788520f1a1edc42907b50f5e21483d687b310a41ec43d388420f4a1e8c42107a10f3e21083ce87a70e541e943d1872a0f421e7c395079d101e3db84068027004c20340098012101a008c011080d005645d80148f0b22cc00a4783918200523bcc7e500291dce45f80148ec3216400a4757911e00523a5c8af00291d1e45b80148e5f22d400a4727918a005238ec8a9002910062008014873b0e7400a439f873e00521cdc39b00290e861d0801487fb1d5c1fe40758eae01d2318c78f0c611b663c786d88e2b1e3c38e46d18f2a1b42000c79500011c463ca87148d531e5435446ab8f261aaa36bc7930dad1b263c986c8813f1c4404f47018f3a1c02010c76100411c963b087468dab1d84393408b8f0a022a35dc7850f051ae63c287728d6f1e1439244d78f46135a0d1c7a303451abe3d186ae8caf1e5c32b46318f1a18c230ac7890c291ace3c586148b3f1de42cf44d78e96135a1fec72f07f9068e36a81a2813f1aec04f46af8d72027a045c6b7011501d635980748d571aac03a469b8d5e01d2010c69b00411a5e34b8020947318ac52c49f5806628e24f4c63b13e90dbe144836e930b0e844c246a380621a8a4f1c497147d275e32089e2934718ec538455d8b1615722f4c45309b90db6144836c8bcf09e44eb41df806a)) (q (ReplayFast.packedGroup 6 0x47c0f0837c847f0bec11f45a58c66186446c84bd08d9084e1658a490b2a04143198637121a18d44958aa10c46186c30b80b301c6036c06a88510ff61c7413880f3038626842ad855f11b20b4c20c83cd0936160c453861103ae06bc10985d3041224dc4458aff047f0d243df42138b4a1774331832f047e084c57381f6949318cc49842cb8c922dfa082caa10c660b3c428827110320b2c08289190c6e243416a87fb017e1e4e52486b981e6126458346118566184437c847f0d722b2a165c6330f260b2c428479385f218cc5be42cb85f218cc16588a7062a2dea082c633020a28c2110c2d3114d041614a8105001e12e430c82d501ca11b20f7c3ab037a1532082c4b90c66206431b890d0c6a24ac47687d311862a8430c871d013a07bc4918b53059e2144138810511b211b42c080b301a21fec07985691102126c14c81dd03b605b40b386f10d361b1434780410211041655082710c6618d4495852f09721f541e38637121a188c30d859905a6229c5c080b30146034414c87fb0dd21bbc079816f12a2252c3df810505660d1c1a4803f03ae040c1fa879305ee0e8c498857f16ce153441b81b1044207da5c0c4b916ff18642364b538c660be45a9885116fb0c6c5bd4b538c6612e43ea861916a52dee331893683df12e431988190faa0f1c31b890d1542185c2ca82d3114e0b3c16a88510ff609c418680f3017e05bc44088d9077626840f783f49103126c4404b7991de004c008871c96ef11042904b7591f61144484441d8a5e16042a5422380be00b4111841c96e7160c1e68a298e821dbc514847e96e30a343b04b6f83d2190c5804b6d81c21d825b5c0c7074e118a5b4c5970ab12c062c58b0092bb14b4307895d0abd0f5e01e83d696cf06ec2de8b4e96cb15040f1857296c7094c08d4b6188b203ec2474b5f8656048c0a34b5d8cfe21525adc68512252d6634086831135185623f87250c29167e2f081ff0b3d2d5e22384f5018227620afc5bd0376057c5a747758c5a0f3407987750ac904fe02e813e96ab225c12d882696a711b423580d707352d462dc8b4f8a5e15fc2a54b4d8cf6226a5a5c52f0afe159a5a3cb47169223cc24c88f09693127c24b8900968f1fac3f784930fd9046e34586cf12fa046c32982e087df15cc1f7857a968b030c020810c84031cac100869a968712942364b418a1a19ca541ca8305392cfe27a826e967b0a2c1ce4b3b8d0a2ce6343892e966f032c05f87ea966b0c6c18688a4966714e40e781c3073a15da598c0bf05312cbe47485cb0ba222d2125c247049606ba564c63d15912cb618382e081fb101c0088013073e0e743a3850f0c7a123c24284af01f92cae0098b2a88b7116c05184dc96570044004840705262ae2594c4630c1e1522299c3470f1914c629885328d1318ec59443b18d121c4c1d84b298bde0da43384b2788da11ac05983a313360a7a592c6d90d3502ee0db81bd04ea000405d8298964706dc3474b21831a05fc03d48878206221a589c271052d272625686b7137a163c4e4496f892e03cc13880c712de28fa081c10311120b4c589887295cf01e401c47458ea210e22b4c62d01e6126c1e6861108fe184c30782b315ce15a2308c62d0e921d1437e86b9056618442b44b1f8a1e1214243845901fa05843394b1d85662c6e309847e96331144254863702c7058c2364b178c5a03cc1e68a74818b02e40628000962b036c23947238a921c8c1f34b138d062212586c3cd08fd28b6516829e960b2a0c14b4215838e0194119822b0b4a0852581c583079a0faa515c6270bc628aa3bac77509012bfe1678afe95b314f42af855b0ba2013a4bfc97f0f19058e245848502c6028407e488395b21202355c3db09620f62353c53907fe172c54788830ab1016635586a700b12aa62e98aa8958f111c23c4aa983922a3a54ec5b115512906228846a9453183c2b249c98b320f62462c3bd13d9040e0818884910700b402748819492041a43ec271018e146451f4103820621fc169868710e521ee17c86628e330ecc349871890f318d425e8a2890ef0ddc2f848758eda1bcc14f47b18c6e2312323c4a90c99131e15986f502110a8e39286f082070b4c439864715ba21f4081887b0972193430c86230c6618e4331897b1116214c17c80b305460d5441d87bf01e62c12081cb0d0c8e040c44186350c9a130c43b84c70fbe2b7443e88730f62220454e86628f63191c56e887d0206220c31a864d098e1f7c079862f0f62130c1eb865f0cc6172c581853905f215c42bb824d0be6143433982cf068e0fa441d410390ea130c43b865f0b5e191c56e887d020622042b188730c9221e2081c581020521e62e58b03110a19f4445850d0ce619bc12785f090eb191c3268633111621cc31c885306aa2b7443e866305f218ac16a87df01e62c541f4c0c70f7d040e24a83cd0c56111c29783a7148215243b1876b0e821b5423f847907ce0fa427e842f0206148426387de8c8f165443988810c8e21ec33182d50b32163c3ef887711062a74589887c903f06ec14f46479102191c325857d0cbe16bc43c866305f20b3c16382d50b32163c41d88530fbe21dc44182710a5e2b1c1d1841907921524002800700561db414989c90de625cc14b88750376173c40f4ac78c5a09c4500846b01661114228829910fa1ba4079849b079a) (q (ReplayFast.packedGroup 6 0x2cec48b4ad792520c3c44f436186c221ba555caab061e2aea565c8550c5a227a55fc8010c5a204255dc8550c5e2262555c86f0c5e242a551c9bb114a0c6441043c381c20f0c2394aa1966a205c187880494a3294449b4a8b8cee24b250fc0c7143d27ce22b84dc877307a42c884ab15ae0f544f985770a7e150416583b90ec11896312892d0c4a18a443682c10cfa228a544c46b005611b2313c46b08da26bc57246258c520b1c312862710c612b443282d316b9189631482c70c4a21a42c786230c992a0624f84a11199293e253893887e305bc52743b9877210ec1f84a719266245c256890a91d319f449743c7878e24ba472c3bb08e5225617c830f0cc624ca215c8e908562394169867d11291a4e05b80c30d2529a607983e8864b0f3423c40c981920a7a0e2c1c5064909d613c827494cb18f458f47e584e20d543f249db82de254a477c9db0a951b86370821a885b16643d8442b803e10b4215866f11dd294e343891094930c2c138894f96ce06ec4ed47c78d0e21923c7c4b90d650dbe0a78106856b0dbc498867911410ab64a882b50c0e0ab2375c9430eca2ca22c6c4c30b1a0fda366c3a710b5150e375810686fb189c421436f8d0619dc4534363818e1fda1b0c30f10a9092e0f1894e800f0cac0038a808453247c49685b91265001e00680070f8e2664120822902ba1b32114c32b028908261388a34800f0824006800706c60cac147806b00c6004c1b089d50a861e3c0ae836f06fa092c12782290b591f1e104800d000e0d8c195828f037e29a43e3806b0026150c3c7824b02ba01ea518c67b114d09d61ad87e48193032413a4a2b8dd60a7a1b1c32b024e1ebc1b14265866a05140318264945312f449c4a23837209d2508c4eb08cd283e0fe868e93a3044c4e84959863217140dd864f14ca256432e49e3840e08aa178c12705e11b4e28784af0a4905e636981788deb1bd41584963868e19ca4a7c28f0a8206fc53348b582161bd415a47cb88a2058a3e1c62915dd1e7616a87f88efb049c0a3477589da032c223849314a91ace00f864c85c71124171427b87861aca09dc043027502e605c827a8d8711445a146b595662aaa171c60b05c51ace01387c28277128c09d46af89361dd2355c033129d1a860668a10891b123454444d78c522bd21d8c65509ad0e4e1c983b08c23001c56c4215800e08522fbc32b15ed171e2c185f68b6f162c59945a58afe28aa2c0c495162d068e13e81a284f709ec35745338b02288a21ac539154509b619a826c884b18dc4f1441d806e1ad21ecc3d910610f6e3228b6087b3173c55f43c7957620c217ac63715150b6e29f87ca859723a445a4213807a1aaa0d2c03d07b5058601e83d8803f18cc00f8220816309c40638a710565007e5508161003e18cc05888ff0c6e243424b80f3088e18d449588ed0c460b3c4288271018e0a6c37486f112a21d0436282b30f0a2c5c0838109156207740418a110d45012651a86fd0d65007e3198a3102c218cc05888ff0c6e243431a892b1542188c00f88ed042616642ca8a5311b1007e0b08633016223fc0638aa104e206c431b890d092e03cc3ea83c70c6a24ac47686230c2e084c1d1801f0abe248c0dd83a7106e236402484c7007e0b2a024c63311b218d449586170abe248c2978161016223fc0638aa104e218dc486849701e6111c3ea83c70c460774165803f009204244b786bd0f0e1a8417c81610c6602c447f80c70c6e24343ea88ed1542186c1a381a504de0b6c32d8103126e0bbc33285cf0412175c3ce8b78859719241fa41a5818e125c07987350e7e1d0434f8785020e06940844213818e09c424b80f3088e2b6c503801b0e6a1cfc4a887410d3e28d41598785162e041c0ee81a582a6020c35141618c66283a058c649016104ee21a817507d61b0c08540b1816218645bf802b08d5041605f888081c7082c17a40b1820a18cc30c82131246169452487fb15960b2c0d880e308da12e448c80b1106e0b3c09d40b18c6e18e431986190c3606fc195871d02462bc4058816101fd04ee319863512562a8431b890d0b0215a40ed81dd10a209c424d80f311da1f4c4618623027602dc06180010efa069414b896305f22dea0d2c581079a1ba43778a29129610745b385b7084904ee24d8581079a14bc14d86e90de21bbc3a086c51296041c20e81ef02ea171a071c2cb03622b2c55086330c6e24340828a490ff603cc31180b301c60354428871d04e20a6c0d286e90276254429942cb959618cc08282130b4a29243fd86351256248c2c08637121a2a84311861b0c2e0b2c07180d510a21c7413885690332075c0ee81af041220dc0dd861105f20c645bd4acb954218cc31b890d020a29243fd80f30c46222c16580b301c6214411f8220949318642608ae88c2321442c083cd0a5e23b43e988c30166036c14e87fb0dd21bc437780f309361d04362894b021210740f780430b8f16dc2e385008b4b18cc0828637121a2a8431185a50166038c06d80d510a21fec38e827101e618440d881a505361ba44a8878d068e04ec4458349044104ee30d813a8c232a843198637121a04142d280db0ff603cc109892301c6214406a871d11b202cc25e8635125614bc311861905a6229c11f81030c2220dc0dd830b164e15fc49846118c7218cc30d861704120cac17a81af05de) (ReplayFast.packedGroup 6 0x81c53c8a7e81cf09643118ad702c623ec0638915093e2bbc160886d0c5e242417c8949123e1f3c08086050c06181c07388d515d20e9c39f873b0e721bcc4a5875d053606c40dd883304d208541b289c1110e0c0c40a826d0b5e15242c2892c842b1a243e78673072224b427e816514f210cc40a84ed0a35039e34482f90f9e0a542c883d505b610f4339836b06ca2704133888706060c0440a883314f20854031826501ce052221ec7cf0a2a144c03d82cb009610f41f984190ccd2d7614a810105ad252612c80c7093e1f3c30286070b1614e44d18b5d114625244998a9f09d6205452a8a7916c30c1418c8887106609a453f4b5d84b22d0e343892c82c709640b18b3d95de2c5e493862d162d2ce6484862b124d058e59c8aef15ae096448a816304b22ace4998a198d0224b20b1c2590202181c31189c5102a02fc160816311aa2acc48f887b05321bbc4a5892d0c0616143318337106606ec50c4ab3938a11443c485391322198c31082cb0646144c2f4867302ba2aca59ccaef1643096458fc9090c5e2c5e160886c9597162c29c89f715961882583c40f07cd2bfe1b8828905752b2e0f48acb16012bbe12c8aef1259058e22884a707aa058a57ac5af0e452bbe12c891515cb1a1c4514ad784b2189449a4acb851a2cf2543c50f158610fc4f982ca8077129401d89d306d2257c54349c7896e271a54fc6050c0e2a7a55fc3d514c92ace056812a953f13d418d8a548f07004400480130f0529c61e283c1080e287e0088013073526462e8865e929321ec53784ed11c3198c19c8814918f14f43104807878217542b046c38a1e114425286c313222a243318525014204f407246a7877a11ca2b9c2890c410a2e1458b7089bf1a0c5ad403b807600f424544c992761232258c68111490d864b58ae8855714e40e4855e84b30404302860706c2137c1638b61018e28fc378873d04b22b5415584c9058e2d8430280c70c0e0d8451f86f10e7a096456a82ab05a6188c3268491140e0e8c2588add1136120e341891284b3181c1b08b61147e1bc439e82c709be040430282590556120c264c64b0b2a163c5a1816115d22bd431688d089070b1c12c82ab0c0e0d845b08a3f0de21cf457284df0c0a188c3268491140e0e8c258847515ba29c443288cd0cbe18b45748911121e14e4353855f03d616dc580845909062c22258c6050c460f5c5908aef15d22c5c58f8539160207ac2af42ab8c461664258864c84b3181c1b08b61147e1bc439e82d3058e18943028b0704b2192c2ca858f15fe2d0c574868711210966080862515ca0b1c28b836109be0b4c5b08b070992188c32682ab04262d7432f8663159618143038a3f0de21cf45488abf067e0cbc063849f154a2ad455986c515361a6438586e90dfe0a543118a1f02ee03a412c8ae91686172c2e88aab0a262522155c1010c4a2b94163851706c2137c169860716c228fc30286f10e7a2a4424f8b070992281c1d186230556229440288910cbe2ba444e85390d4e17442af8a5903d616dc2898457024a1372155c6230c9a04043128ae5058e145c1b084df05a6181c5b08a3f0c0a1bc439e8a91018e127c58384c9140e0e8c5528ab515661b1454d8a1f02ee2bec2b986870556248457488d68557181c51f86990e161bc439e86e90dfe18143318a9f04b22ba402188e110ce20b456b880e84b3181c42d88c7100e209407782ab01d60cbc1c5888704a6096408d45738a72157c2ac81eb0b6e2c042b98459090617ac59c8b098ba22c2400880ad09b913262648aef0d66163c58b4b078b321ec455d8687160d2d8657282d3112e0b1c5a9858f10c218bc4788add11e62b9e34388f8896312c42618ae696bb24a4316886e96a7218431688f695d312845b543f18c0e0fc2572c6250202188c57482c705a62154316862f113212a45724b43923618b44334b3395de2c5a595c8d109362412574c4df0c4a04041638ae90d0e2bfc2548b069643216c31788ca963f219c317890295d3188c5744aef8c5a2bba58bc8690c5e2412583c86b0c5e241a57fc6b30b1e2bde435862d12492ba657486b30b1e16640b08af50c5a18bc5724af590ca21a45328aef8c56218a574c4a909722b9e480862f10c92b96359858f0b3205843e5890495b70cfc3314a4f88e623662aa865e8c8f1d6428344df8c4a137c48c82c710e218b4317892b121a13a62c78adc89bf0d8431286050c46137c49b82c710e218b43178a3d1256243447f858f0c8d137e3128a4f106e23b446187d306c218143038623058e0b4c43888a70c5a18bc0bb892b121a163c212864d11b2124425488ff018e28fc52a8afb0dd21bc434c84e909da137c02186ff0d8a1c2c3318819143e2b5e19782ab01de03ac4438b630715293e1b086250c0a181c31182c705a621c4453862d0c5e24ac486858f084a193456e88d9092212a448c88ff0d0a28fc49b86f115521cf45b589228857114452742678856099a132c42b04c9001e215800681fb10ac07e4aab88562caa53cc42b164100262158008802310ac0084a33885628ca009c42b00252666215899894c310ac53c49d5885627524e0c42b1381259e215896692bf10ac4af49b7885626da03dc42b00f524ee215893a8e5b221c17d872d11490d8616982c710f60d843168ad70b1e2aac56e8adb061e298256dc8a515b3)))) (q (q (ReplayFast.packedGroup 6 0x9c02740d39066034c40a40fb88b203ec24440d3800e034a3a7ca751526042201ac74f147500ce0198031006a22d23dec01900b11e962eb8a588f472734402479d858e21523c4c89b0ebb19ec450467f8d961ab2302c67f0c091d362488b448b2728fc51189fe882300043528044854b09dc152440f881e10421d0c5930ac2156c1df83a08da703744c240bd817a2bf4369473b8b1e27aa064c58b0abd02ee356869b0176032238acb13037624720cdc19b03bd033606683af137e1c5239cc0cd075e1c54396c96b08cd0a9605e82a48e2b033457c46d3817a2b4a344c26313c50f0e003832b0c3e114c22a839f05de0f0c10580088cdb0a444aa4667867a0cfc40d40e38522048c0718010854b112c52a41d183a20a92318c0cb128d189601383c8882310442a7434f86aa0d3c4294623809a0eec2cb83f48ab329ac02785588c1303743b045ad8c1a1824477453b8a7616b2303c4db08b9181633e89128c071a1c48341cb8cfa241a0e0c1c103961d2a300c93d128628da2b6c30d0ff9108621087148a3b00cc01b8a750f790326064829689d726ec42783131035033e06780d90ef10df601d837d10a10f4e004801307a50a2e21783e684db0f144f6403b851609b401d83b98fee0dfc4c4428b85a609b61dc826d10da18bc484862d124e00ec3fb828b0c4613ac48a850f0f9e19bc2f789670da513ee289866e89d70ee449683b915c912d60e781c30ec112360e489b2877309b401d83b905aa1f7431687f2877300ec1dc847b93121f821dcc26d051611ec25a82d509d612342c7803b0fe20ee43fc868515ba1fba1dcc03b0fce11d42c78563137a2b7424884a90fde1fac1d384fb166e02f406687d707721fd21e9c0110ee50ee601d87a50fc6180c2198585077206ec0db87d900020cfc38d866107a62bd225ac26d091a12d401d87f504da123425a803b0b1e2b7434387ee89f7181430389bf053113ae212848d80760b543ee862f0fd911ee01d830f10f61e721f9c32d0cc103f600480fc87e3263c1c543b98c06181c4ee428b84da0a2c49a862910d90a2e01d82d505150ade341886a85171fec31487dc84db00ec16382c50fed096634187f481cf163c2cc816080c3144c339403b80c2096458b806101ce189412c893502021814303803b11f6031c58f82c1056e2354250826d123e2ba439f86f3147e21ec4998b61153e064440a426d84b200ec47d810101ce189449a8061163e188c28782c1056e235425087cf0c0a1804303858b0a72268c4af826d12662d8451f86e90de21bfc39e8a0707462b0c33785eb05160d1c1b289c1110e25e4543428b96820b2c20b855884db09643e780e700c2189449a858b0a72268c4af8b1f007623ec300860710f61e244e98a3f068e0d944e086e9110e2744543403b80c2039c3128259126a188c59084510075018614582590772247c03089270c5a21b43e780e70c4a24d459c850f04da040414a86050c0e1b0c4e988fb14c228fc378873d15d223542558b76877309641dc83ef9266080445143b984b20184493862d10da039c31289351672143c311866f13a60ddc2f882db8b96197a030c25900c22d7215bc4ab157d0a9e341893280c30184145c25911460964112c93304031a0c496406181ce2b5c32c82a70ac609b428b82590c4a040414a86050c02181c31188e7117a1f343e7806108ea1b0c4e983b90c6223ec1a3837114c223543a680c7147e221c03e84a10dd21bc453786ff0e7a0b7c1708ab509a2080408a84fa80c3096445180e715ae07a413682950c0a18043038909044a23ec0638497147e29bc37486f10dfe1d0439e8ab5140e01841a38371110e0b7c17084d105160964302862311aa0f5c5748b01123d0a2e331865f0f9e298403e8371110e0e8c0f48591009611041f983f707960a2c3368527031e26641b3822703ed0a2e311828b092e1f3445e88e70c0a0fbc337853909fa143448f847b05960ebc07880ed0bae08045078832851717ac29f83ee80c3181412c890904da2b5c451822511f6125c3038a3f0de21cf450383a3018e2ad437786e30dd21d043e787cd11ce039c0f482950c4619cc3388b4109fa14442f585ef059601ec4c8843f00fa247c1d383af11aa164402583f307ee0f2c28e847b01d203c415d8aff0516221c32f866300c216bc2eb809b10660d0412881bb0262087c10d81fb00b1089612c89090f9e039c0f482950c46197c33182db06ee123446a83d709362c0427586670cda1a2440a836707e2175c1128227007e0b2c0fb8453056e15b43104689867e24ec2ed84170a4d199e27586630cbe15ec337861d0a82143416585d70f460d9c28ac0d516d913ae2f5853f0af512363e78a6106ee198c32f84b70b22012c220848d0a420fdc0c7850d135e0d9c21ec5cf05950b6e32f85af0f9e180c30386230ce619c45a0892d0a2217ac2f782cb165e01ec20b89af0bae247c41981bb052e1bbc4a5854b0afa161446a84b700960fda136c259112a228a132c2950e59092e125830d05f6200a125c87306062012073c25901ce2cf20b1c2c11145039e12c816311f6031c48a849f15de039c53784eb09da0856470893281cf2bbc12c8ad702c623ec0638915093e1f3c302860705f2039c4998a9f15aa0c1418c88150e7e221c41986f306ca092c578826905361d840d880650456) (ReplayFast.packedGroup 6 0xb2c2eb83408353239c098833f006220cc0dd821e815f11d422f8289138207943cb832d03521edc05785f10b4e15ca3cbc7970b5217c22fbc49f0bee2422319c90916860d1c2fbc9d312290afe1c181d10bee21bc16382be8bef037c1a381d1057e024c22e8b3b110911764aa86e90e822544138801f11750afe0e88932835b21fc1a4886481bf037c0d6884d01be06b454380df035a0afc319884c864f021435142bf88ba037c0d68347069220ec07984970ce613f43c287490d3e26cc47742838b5209242f841ad857a0b3c43683491005037e0e8884f08ba24cc15f8093003e074443781d10692222414180f3092e11d41a3845f0ce613f43c287490d3e26cc40b8327035a037c2fb445d8f7a0d2422e884310c60afc484445d8f7a0d1c4e9845d108a1a1c425498188921182442c90b13a6245a3dec7bd068e221442189d30d0e2112442c8870fc622140e88ad8910b07441a389d30fc6242a3f2c4ed02691ef60e8892f10961f8c442471f90e219e6163893483a3024c0e88683126107460e8856b858e08022b3c49708ea14745498a9a85130a240e2415382a6053a1b7c14b06dd14de163884c83a31a0c0e88b5a879f1f0446f86950e3e255437886c50dd21dbc13880c70076292c08382a901d60f3c30785370d7e1f121e7c56b0ace0f841e741d18d0607420a7c14b029e2c2a0e8c7e503a20d1c04983890cf2007c3de4679909a21b433c88b5818e255424b888381e6150a370c1bb0dc227fa3f2c1d1061e212a3dec1d1068e212c43589d3018e258c483894709fa1ba43a087848e6f031c3c282a3128d1bd639b826e8d5712b4532467d857e21c222ec349059e1bd20e8c68303a10bc626c898083a30b3c49640df81be07420d6c2f115e219c4177845d14da06b431041a98b5206a233cc9d31211106e167881484fb20ac4e9882883c309f40fe89de835f07840d740e3828e050c03189b680d72d7c03580e2804f106c013460584e62c3c4ab44d7855e0ac40ee81db13e90d861dd84b706c224e42298b2f16d1024e04988b486c312dc30e89388127024c1b0434f897a28520e5c4550ef1024e302867d0126130c33c89bf0076072c4c782f90b320b1c56e864d0c3223e44bd80b309ae0cbc1a7886b153e241a26bc98f10d6241c26b88128177097c05d43618cc619e21aac0430d5504f622383611559024e45a898f02021ef404984a9058e026658c86c702c1024e3028a8d0b2a19a4167837d07ae1ef41aa8679131e0dfc25c8a0f135a0b1c32686190cc6197c4bd846b0ba2155c4f18341027a149429584fd084e024c04c81f703ae19f44698907109621ac492849b01e61f941e68882953f03cc13b4a8d8c0a0b3c3de83550cf2263c25c82c70d8e278c44386510cfa241c48e884b10d62494079887b04e214bc13b8049016611144bd49e3858e27344f1867d11a6241c4258813093603cc54f47bd859e2a3431481cb0f792a7e0b780bf0f7d135e07984d691b312a456e88d914812a3e05f8a2c951b2a1c01d81cb14fd2a1e163883886ab0d5433e82c710d529fe1638860941f165431a853916022a342b881eb141d288e51188cd144612644654a798a6a159251dc0f312a21d0451d4a6f8d0a2192535c0bf04ed29a6070814894772c6c51a4a3788da11ac54480d50735288e251849b1201284e267844d08f11b4e31283c9083208ba304c0d10c111a9e1dd859713421b4c57040dd81ba1a9a1e2c3c501ba11ca4c7c98f1169283e2d08a8e8c870b3c32147bd8cfa23e237ac2bd10d9190e16687f685771a1448041c58c8607a415d40d39066034c0e246078dea26ca057c0af0c0d16ce065830d128d12362c5848c806300c43de459f8b66167a358c5910d610126317804893b7172c58447bd80fe1ef2298c3990a6125fe3218aca8c5718ac5b9459f8ca6167a3dfc03b12fd09de01d87be817b09dc05e46b189661ac2462c62f14d1108617e89da847f00ec11f40b1807602c21f4c03b07d1032629c80c8864b18ac1924037806e10823c6c4bf1189038e19580e28ae718fc2b942ab8b160aaa322c03b0f1915e601d857881f7191407d473b8c6a1cea27dc63d09f527b63198670938318fc57f477f8c761dfa1e3c547078d189620d8624891b14e424649b382de030408340358c1600d20e5c9bf03961654302867915ba283a4afc55b10b217542e680088397072c33e891c91a31f8c08147c3892a251c4b58a12839726fc33c86051366072c16387c315ba16642c788d08f87181416a87c310f6257c26188c1120a2bcc43447c38fe627043f341cb8c0a21ec163898f039618dc2568add01ce163c3e188689367181433c89bf13da283c56e85991365283e163898f10f6072e0e58af313c527b62b186050cf226fc43d83dd074e05844c789e10e860b1c4f18581039618dc25687c3874e278437b80c7128e1f0c37880e90e7a27ae245844515d1278e33e886a931f0b544c749dd939a202a4e8c4a102de03045888a129383130c46049bf8cfa26ee167884a936719f446949a385aa26324c7c67d0fe9259e167884e92bf216c57988ca92ab09c451f4949892a284a477c9cd0ffd23a60b48ac491c3067c0ef48b58cfa24b233cc67911d12256170811309b9200e44387e38652198a192c447092a0c9226ac4d508960472244c3a7121d013e13c8886804f)) (q (ReplayFast.packedGroup 6 0x18fc287803d0cdd084615e836683cb04e4209865c83a300d449682a703ca00c443681d11212125c079862f0c0e09e440141e5806a24b4153816f06fe02bc0188663065a0ca441981e504b60fc2057c3510cbd00f62c685f0806b00d401e8253058e269201ac035007a0b1c40a4035807a084406380af0cc6273419f865f04a6221c55682730dd21bc434c86ff0d8a1cf438582c70a2e1964018883311ce22f412d838b02ca05a40b9837b1212111c24b826f156a00d416f82e103fe07ec2688acc86f722f447387cf0a2e18fc32c89d30a1e298433785250a4e1684248843f059600d44bc89f284a700f4163892c806b194c32a8034807b084405780310202094c1bd8801102a23144058687101a272401e86aa86f7024c1bd89a5003e00c41bf89cd070228fc377894b0d0e21941c18389918a24021c1c65f0b5e198c19f89cd085a0e242e885cb0f0613ec22b851309ba19cc0908382871320ac46682e3121d0dee14a809300620dfc33189cd067e197c1c085af06a228fc37886ef0e7a252c0e8801f06aa0e244c883870a1a2d043378077049e109c1bd81590a4d0e260638389118a26543668866871320a446582e312050e1e4c885cb15550b8e0dd8a2084a7204c0188211070a084405789cd070200ec4968103155a1ba44a88ad10d321c2c378873d0d8a1bfc331833f06fe00c41c380c708ea10b40d488d310d6244c45c88e310620fa407780eb0af205dc57d8aa507162d14042825313ea046c345819f156a1b3c1714387939a197c1a8838590d6231448343518c7a274c287835102b219bc1c1c24f06f50e06138827310a50d464e9850f0ef60e02108c351042221143438351109508461a8853706a202bc3ff89cd0cbe198c333884b04b6213441d883904f21eac018809306fe040400f89c906aa210c108895309fa059433983818a4e01dc20b842686fb18bc51d4351815e08064e5841a815f02bc1008ad906a20b1c4994351909e1f44018810110de231448589c912650aee3278604840315ac05782010576137c193c4e9064d0aee018835106aa29bc3428845118a10b415d4355898616644de435186fe0d2c5ac8b5a8697058408086ab064f0adc018823b118a031211dc683109508765588753087107f6384893d0e0e1d044aa883f1092160442141e5909a255443641d192122134462886c83432124462886882a725540a8c2710dd2292c4a8814f8086010426b414d8e0e0e2a06fc151087100de317864f092e111c23a80f304f20ac410880490dee1bec21183990e02250c39282df05c2147401b40c58d06241a057c2cf044900de269814d0b3a068421c8751018a2ada018c383012600dc06f803102de02bc42888b503ca21c2057c0af0126074401b8327126d00c601b80931032053c2d780af01be125c223847503a224dc46188ed0fa60c9c428837d018e054c331832f067e222c41b834b155a09cc37886ef0d8a1cf43718a07156a0e241c38a4b0d7e041c01880ed043a08ec0fe8354864f1f8c44583490cf90bee1398a54857f11144a240df81be079616380ae829f024c01b81d10cbe24da06fc093006e243406f80fd941a246206fc093006e21c41a4888b03a224dc4e688190fc62144138830d147e1bbc4a580af15ba12b436385951256285c49189b10a6502be01b8093126900de05782c701fa037c04980af003e0d1c33984fd0076031c01b8a9501e609f201bc0af058e024c06f80af057e03f401b838108ba0e140b9816f018e111c00f83470ce613f424b803b029e159c14a886510ba20045a083cf0cc6273419f8aab110e197c40e840913220d2c55682730b5e219c37780cd03761b8c0f24037815e0b1c01b423b85f60a541bf8217068204c40188327043a087c0fe81bb0e3100de07e80df018e111c01d8497012602bc00f8347057e19cc27e8b0b01e6053c4328b4110f621ac1e7885f132206b432f8867103a16bc0dd825b13fe28b41a886e90de21bbc11d87410e7a1b8c4a584791292087c5b3807f006d0f3e2c689ec86a3264432f88670b5e1b820f2c059043d06b62eb865e81fb03f416380ae81fb0e0c1a380fd110e0d2443189d304fa06b207ec2bf068e079407e886313a6219413ec68710d507960b781e5139a2a5a0f2c9d313b903f606f895504e20afc05781a90126007c0638347149600fc07e81e50c0624020f2c0df057e024c057801f06a20d4c0638271149600ec4aa86e912a2280c378875f0e7a1a7416c83470ce613f4331832f065a079434388e3079e204a0f2c01f068e19cc28989550de21b14063810701d609c452586ef129627b42ef827d1226079421288cd168a010c3e281b30b1e27a448784d50efe1e0a26ac9af0ba226d20f2c9550de21b14063810705521ba43b7803b122207945a582f5121d0f3e2768a910fca146c26a80870cfd07960638271149624444668043079d03f6377894b13da19cc4e98b410a22241c331832d1052079407e858d8b42197a2b9c595137907964c889af0cbe240c20b8b67037624144f4858d119506a60808491093e12844de859901ce232c35588cc815f0e241c180df0c6622d406384970076111c0a982bf052a0d1c1bf886d0c7e0e1c339867109fa2c2c07480af110e0d2c55682730de21bbc525873d0dc62ad44968687122a2d04331865f0b5e1684597891f0352) (q (ReplayFast.packedGroup 6 0x12e43c783550d8e15f42ca80e70d6e2ccc09e892f109e24a45248920827b1b1c3418a731096234c492891d120e09c424d83cd0a5e06ec0798b270b5a111430a410d803223f434188f881fb0d1c4b1867101e313f42ef86ae81a7220c4a3403391f603a4079890916ea12944c94031837a2c8a00cc093006200641bf803310a221ec5284033806200ca054c3710c7e19cc33882f10be202a4144408d811a15b440d408d86220c2c3ff4047828e02340a14031806221ec00c403581e61efa018c035008e24cc0188ad9109e031c01d87d102022724163890b10de0d54223849701e6235c32286f70df6250c3628725140e042405dc3df14e9011e01a8019061e08ea01ec047038e00ba01ac019059e24cc18a831305fe034c44340198126006407e8093003200c401e890d006a2144462871e807b00d401e8019012619e201ec0190126214449a84ad006221c44aa83e90de203a439e8add003e16540738a1713d6248a01ac0190067024c4b6401981e202ec0188019021a06d434383851095006600c80bb007a00d423a810d09be05440d4842d00661a1c27680c102de00c4049884b10d61f2447188d312aa09c41f486010de2292c52a80ef0e121bdc3ad873d008611241c5857908ce08dc1f186950c8e146a019c563018205bc018884510ca2334489895504e20fa437486f10d32292c07789510daa1c2c0218579071608dc2fd825b0bfa107441583e71552122200cc0bb006a00c40a98b491666068401981b5027a006413e41b583d221920d0c0350176054c5a484df007a068459d868710d606d448341a19692219448081b5122d054e05d803d0342054c2168a8082a7043405d803d006a03040b78031085a054c4e7813d89da03040b780310d0e212c43588b911c62bdc09e4153908a054c46641a194a62492019c1a1120900665a480c1006207a42768019006603040b7803111ba22b40e8884280332d24060803103d20064019c6f50d710066018816f0066030446e88430c02255413883e90e121bdc3788a4b055e03bc1c5869d0e7a076c0ee80850272006435a41e9871221120e8c2710c02292c39c87090dee0e2c04284d6838b25ac4aa4153807622c446f815310c9054656c80bb807a0b1c01e80bb092226f424b84a10202166407386ab1195053e0608b3e81e30b1c01e40bb807a0b1c01e8093003e00d40a7810d06aa054427483d703a2024c00f80c102de00c40e288570f5a217441c885b10d607a443389d1129203c439f870f0de60e2c12b80ba83d3024c00f803115522c0440e81eb04b603241c583a315d9071601880f3038a26cc58086bd03ae0ab20e8c3d70ac603040b7803110c6241c42188cb0c6209c41f486e90de21a6452580ef12a21b5438580430af20e2c0eb82370bfa17ec580841d07ce0e9c4814151820200f40868355029e00d40b086ab16660304018816f02a2159c0d085170126074442b883910b621ac2e38867135a207412d838b0e0e1c243858741127a250c36083250b262abc10e41d182de00c40fe88c5038a0e2c42589ad04b6206a0dac62f036a23420e2c03101e6231441f89d1108d054659980c110c623744568843119624140a88630836b00c413c80f30c0d053e01e8035006204340a782c310de213c56e88c51215053e01e8355064e0d2a09ec2711496180437b814e821b0b3c01ec03d01f72d0c48a403d83a21f3c01e84910942125c2fb88d512122984220850f0a4100f60188035026205bc06081d1125a0a9c01e80fb121218fc1bf86630cbe04343398371110e04f41c587090e1624f43608aad13662134074833b038904f644380c102de04c41bf8251057a21341a082731496089c24681e9007e247c0fb813d0b222352086c03503a224b4153865f0cc600c4098816f018200f407d8909117a239c3e7850d0a222cbc146891f00fa06d4165859b0a7e1dfc2e7828110661394279825b0da20e2c35287090e16250c3608995129204341d78044836b00d40e8892d054e198c018813102de00f41bf81ad1066096c1c5870b0d8208444d940fb8c7e143c33785eb0f9e274c530837106f203ec12982ca81f7197c2d7850f132206b421f891f1066148412d84ab071623543848585074e1baa01ec7cf006a074449682a70c7e04c401e84910942125c2fb88d512120ddc1b88a610882143c07d866f0a5217c42d085a91332023433087cf06fe0af41a0822f038e06fc201403d83a209141bb803d16722424493892d054e18fc331865f0b5e06d415f8a990cdd0afe2d787cf14c201f422388bd11ce1f3428b8035018205bc098803109fa14345858b2f059603c448f859b0b9e168c2bf85c710660a0412d84e509e60e2c4be86d10e1a179439986bb083d06d60e887cf048a298403e8377007a24242238b39124e22f43e68035125a0a9c31f80c102de00c41ff8991035a17c448f88330cde171c12d84fd07162c2c384870b01da250c3b286c1132a2d3c08683af036a1042122c03d1212111c59c803503a224b4153863f018205bc09886710ce613f458580e90b1a18fc3388b410cc60dfc2f882cb048a06b415e89c1068100f60e8892d007a0a9a140c63f10660d9c12d828107160afc310421181d2071610881e9038a27041408340851b18fc03d8a610bde19c2129c45709ba04ac14683db0ade2b2201ec9d306ee) (ReplayFast.packedGroup 6 0x3f455080fb0066008c0028153036f251c3dd81a0800b00145a086730ce20bc40db80090416168411741b787fe17c454482070c3e0bda0d0c271002e000c01d834713aa082403e88dd115a135c48240af937a16540f981f102020a54334801f06aa039422a82910c4202bc2d586d308d503f6086808d01fa2cec25c81a0833b072c23640fd821a053407d8033011a03f40a8417786560194017827b041608aa07ec5730656001c334801f137a0d54363857d03e207cc07e84730c4a1a24119814704562a64176867081fb02cc07080d50e5e1d1c3bc87570e4e10a429780f3061e03f413b40fb811a03ec08641698b9a29da0a8c4df15b105360468967011a0b3c11d40fb82020262057c6690f1e12e436385950a890266254842d013101c61a482090dee24f458982710c9e1c0416f819d0d1e1b7400086e505c2254c3418235040609841fd80710d1902a62eb843c8147150c4a3408d8066023431f8225125a006447d89a50cc60cb456d81ad0cbe174c2e782cb08a614345a085e913ca0014051846d029a27ea046c03310da089456d8815125a198c17c833b065a213444380bf06922a7c484801911f6198c19d8101015d00ce01982c7011900ce0468033044a205415e884d017e03ec426881510660c4431f837f0cbe198c2d7836706822d043388b2f0b4224b448f825b03760a7c37786e31296086c5b381f9124e1edc2f780a8829b12dc1e440af8d862692046c033015e05440b481b7059e02340a6881d107202fc0bb84b90f8d05de4de86c70b2a21a44338b67037621d20a6c17702de0534414881b017e034c248849b137a1664412414d8cd207a40a68687036905364de8599029906d60b784910972211405f80d2829b096c0b78669003e26f4363857d0b2a053405f80d309362cac52488ce829b20fc4248847093614bc07e81b5029907a64218687120208742ca878e836f05dc0b780190202209c43088f106220b3c42080bf01a6126c5a38355119105de00c8101027a1a1c4798add01ce1ada0b9c68711e505a60a880af00660064343816882a302bc019881310620b3c435831102e602144258907017e09c43c94085835205bc3348019010a05420b9c101035204f625489bd01ce2c62057c13d006620cc40a892d134a096c1bf81010cc602bc19482d6815f21b41bf8887015e108448441698cd220243fe8801101a12e43c786c7059e165440887ff1492203a0a8c78f122504160748276810b21ac080859901ce23e44698b19059e241c42580f304e20412039c8f30952240202cc67101e219ca019c033058e00cc4198225057a2134039891f01f606ec185801911f6239c3e787cd0c7e04c4334865f139a16bc44389e70de21bbc34c86c50dc6252c35d870b125a096c5a7821f0436249c0ff81fb010a05940b481730d2a1e04284805911aa12dc4e38ae309920b2c1bb877e80b316142a785ff08160eac02c4085803223ec47387cf0f9a04c41c58347069a19c43398b410efe17bc28882cb127601ec2048417138e01f402c852b0e9a2352039c01911f624b44d2863f0cbe01cc1b08b2f0b960f5c2868b4116de21dc33740738c7e1144252850f085625fc0b08970806704c43348019027a00cc1678151104e20743d48823103627344e182710cbe221c2d7834903d220b40fe882901e6082411f86f70df602cc06180b7127a1c043b286c5162606dc34786e7042220ac0bb86870932254c1ec810b010a09842668073046a1a3416e42118f1e28041d1882e83d3006441386590cd216541e3878f0d0e20aa0a8c019027a00cc167887b02a220e44e6888703d2219c0dd89e70dde252c13e886110ca21ac25c8b670d8e21a20f4c01910c219a42ca886b0f1e1f1a0a8c13d00660b3c09881e9139a221c0a88211069207f411b81770c0608244a986f704b624f438a423783fa00ec10e80f304121bdc37d893d0e4a074448784b906aa1b1c31388cf1236111424d8b0c843b24044818907097229243638904842304c416789cd02a209e41a481ab108a05dc0fe884312a6096c42541fd8952114421686268357040425c83550d861b1c313883f10862ccc424844501e628d424d83cd1151054632f8669003e26442e58aab03fa08440bb803b132219a400f865f0b962aac2298279069216544de84910952180c079820912a600d437b86fb04a202cc49e87010d8a1c944fd810b0aa2155c01f897303ee06ac14989db09fa11f43058151162508462ca84cd069219a44de878f0952244c480825b01e608244a986f702d205cc49e87010f8222c413c8349047e2c4c06180b703661f1434681fb05b907f6334884b0b2a096c4de878f0952211445b884283d3006409e8033059e2b9c00c88410cd2007c1bf88f30cbe27341aa8351110e23e4478834916aa08244a986f702ca24f40e888f513220e1c2868b410a4e01dc2134033827a00cc41941d183762c4a019c0fb10da0dfc33189cd139602bc17c8887109a24241a482090dee254449e87010e0e09e41a4801911f6197c01988bd11ce1f3411f8b13018602dc0d981bb0d1e247c597892d08a6143426e825b02260e2c16e81fb11d104f659d813c836b210c41f8849079a0df20d4c01911f1054610c82de827b089416784eb02a2054c09e81a18906245a0a9c2b710dd054641a8683106104f63348101021a))))) (q (q (q (ReplayFast.packedGroup 6 0xe821c0c00315710dee001878a86f3000c3d74377800628ca1b7c00307350d9e001840086c3000c4ce435580060e7a1a8c0030f710d3600189d48697000c2214345800626da196c003130901ee001807a84cf000c133410f860e043a194c1a504ae157a112c1e304490c9e05f831b128d0a0e306861313b106d62b18282835306a40da43258ac62a6218ac4d503690c4e36381b486232d940da42ff918206d217ec48d0369032606481b485ef1cec0da42f192ee06d2155c2ab03690bb635881b485cf1c140da42dd960206d2161c5b703690afe44781b48427158c10942bd950a06d215bc9b503690ab643c81b4854f10d40da42a3959e06d214fc55d03690a364f781b4851727e40da428993ae06d2140c9a70369079e0f381b483c7078c0da427d87aa06d213dc5ef036909862f581b484bf15040da42578b0e06d2129c63b0369092e32081b4848b18d40da423b8b1606d211bc58f036908d62c881b4846716240da422f8ac617c2113c57b036908962ba81b4843b15dc0da42118ae206d20f7c53f0369069629c81b482c3158c0d2400d8ac60582005c093000a1c72001c0030faa024c0f787b480071f3c0068003001607bc3a5800505aa1e9a107c317129d07fe138830d14f507f6134839083f3138c4c041f1860618c20f7c2d30f9d00ce0dd8032820b121c1a3810483db0c6c27a860083d31a6c4be8031154d077e018872a83ab0c8c33141cb84e60c1414b41b5836a227c1698926836b249c049892b05aa06d205cc117017107060778167020d00ce01989e8836f019453441b5800a1fca0d6c5b90b0a15220d5c171151d06a629c8a0883431614450412f89b204ba03ac0f3018e09c401d87350e7e25443a086f30d3e08241598a7505360424083836f047a006c04186a300ea0f3436d819a81f3116407c848a821f194417089df022a045c45940a1821e02845754199877a0ed450f41758d4e165c31189f703860e720b9c0f314d505be5b38153929a01ca07ec0fd104102662038013001200441cd839f08d5003e2ca800f112226f445388a1058e21544c1889f0bc6054c2c182cf0132236416a8663107a02cc44c864d0fc20be413883cd01e6126c315888114861c840b283a3051614aa007c00f0c3a28a2007c3bb1342003c23941538f12229a0a8c5d50b9a29620a6c64f0f0d04f602181750215043605f86b881fb173c3d240fb852e0a7c13980bf0f4621ca06bc95505461602062c2cf107902be4cd829c814f1cfc3798630813325ec30c8a4f0c9902361638098810b178453c407384e606ec180829680e30b9c123820e807b19dc452400f914602140df81c300e20be401e883d016606c414f86ef1296003c44d84b90119003e01e883d058e2154138803b00e202140df82d50fc202cc17c81b1053e1bbc4a586f10d8a1ba44a88821038622740cc87b3112622845b3889f0e76003c1ea889901e6082424c8109020e0acc11e836f01062c940ef400f810a003c01e8029107a01c416a80e501660be40d8829f0dde252c0e1807311390236410889d11422d9c363889e810b00a43a580d500e20be401e883d016606c414f86ef1296228c04288a5068a072444e88a116a2227c2c78068810b01c404282270cbd0216451803d00521d2c0ea88a1014a029c32f85570aa611ac31084b9169a007a038c8a1114607c40384073807a20f401480d50e9606fc4108b67113e1cec1eb84a90d8d01c60348663114901a65ac86770f1d017e2548a40807b035c0e040338ed22522011c041074a0fb200ac395072e11fa002c08d058e00cc046800500be01a401e82cf15b60dfc080813d1356092c038868710ca008c00a40718cd2007c25c81ad0cbe0d542e985cf0c4e114c5554069807a26ac44382c7059e20e413c83490d0e211432f85d30355017e0028033011a017c163803d15b60dfc4d5824b020204f44358813120e02140b780bf0932034a02fc9bb011900f600c8adb035200f44d58887059e05cc00c88410202202459b82fd092205bc25688f101a629fa01ec1a900322b6c404816f1156236c08089bd0d8e0b1c167857d0b3216545a988f710c2210446488f50a5e0c3459b8271128e1ba4377869912a2252c38581ef1356221c1a489a904be135a002c08d058e05440a68005110e03ec046810d0066085c25c89bd06aa1b1c2be859502a600f402f80bf102e1a0c409405f82620dfc132803d0166030c05b846d08e6115422983a30c4a017c0b28069125e242c49088d71252254c24d83cd0a5e17f42fc872280d31a0c3e488b900e2241a02fc141025e149201ec23f01e603144854005829a043404680fd000a12e401e8a6f10dd00f6046810d06fe2a8459d802389720a5400c880d036a01ca002c14d06fe03f455080fb011a04340198023000a2cec00ac80d017e02ba002c153137a16540f981f10afa07b4363837f154219a400f8015000600144ea81b70342017c01e80bf0dee0e8c40b88131022203c3b2852f0f2100160018b41000a19cc338805f00d2144400485ed00f500562368015033b187c30e8a66802b11b422a819d0d060052011c08d029a0dfc07e8aa101f602cc0118b3b015f2a5c334886512021acc06985991445008e07e814d052a043404680330202008c072800f015d008e0a6808d021a26f40f981f10d8e0dfc334801f0166) (ReplayFast.packedGroup 6 0x101a14cc6f30eca2a0a0ccc1c30531031606289c511450316062819900be130c16982951122228402c889d0cc60be4197887304e6253c15640c585ea0b4c06242f591460b24426405f80be066647d82d3112d017e261866306720cf441e832f10e60be40cc88a3107a017c02c889c80bf22843f0827307ba06840dd85bd129e01cc12286e90dde25444a582370a9e152c1d1852d058e017c42a889907ae03cc10e81d705e9066645188a109822c5400783a3113a06840dd85bd033201ca251c4a30fed135e0b1886c89ab15244a6894689a71144200846c81f70ed407d435386a60ac2212c6d90849134629e828f0c41056e0ad835089971004520425f846a097a14cc53d0531132603a8ae8898b114c31344c390660b4c16a88210fb2024c002883685ff0e7417f44bf80aa014c087c279021d008602a83a90082008225ec40309b9077e2da85c303bd12ee24b85c516ad12e63fb84b7896e228a1fbc6f10dde1cf44a58b28858b0fdc26e4163858a1fdc0b184b78126001449a44af887e1d120afc27302bd12b632a844d0c29043e0f0810e8957182447d415f8602057a1cfc597073d12a60c9818300f5129622a8354891b085c1a0448987c6101a242c3f1084d10b61e3842d084e102a173c3ab05ce075c07482f482b3056403d40838106108a23dc3c712d1118622780f508f908960d2823b13ee08941b3442d897e24e21d0c1cf07410f960d2855a820f041c2448108872f110445f435f88821d5217bc2a9047a02fc4a386f10d8a070408480a301060d7a17ac03b14890b0e49f87fa8533165c4d0429387861212144c18f00f509560eb80e90511086603e841c842706140cb807a82d7193c4ad413d8c7a0f54339413b8636034a081c39d07860f5a023c127008d03ee2298938813b0e745054061877a193202cc7b3111a20f4450803b0cbe16bc2e885cb0ba629640308897001e124432483bd098212a425e864b0cc61f8444c889105f210cc163885504e203cc04e85830ad219ec1e681db03ba229c09d80fb0df61bc451a83470ce6016427e860f1472251c1d1839681f70f3421986d50e4a2c0c23f84810082113c27f80bb8d1e109204ec00f0952226426087e101e620f413888a1092212f444883d7077a10cc33182f908a61334410803b111a1ecc17b81a505ba08444fb897303ae177c3a580ad06f20acc04e84dd02060d0437b86f90df613f4098893d0e021aec3628725090204f423e860b01f606e40d9868f06b20b8416f868d043205ac1f085fe80c311ec41e80610426226432f85d310420c5c23080bb11220b1c42a842d12a902ee24b831700761ecc163885512aa01d44b780f30dd226543a080ba8427197c2e885cb14b222844c487e10426144c518840284270bd4448863708ea197c2e98821062e11842e885cb14b213342d788a10f6612842ca82c70c9a21541e1827112aa05c433d843309da1bc43778a4d0146229c39e875f0d76010c077866f08ce146c2ef83e50a0e17fc3aa82550869018641e846108be197c2e885cb14b21ecc40289cd0cc6040c17c827305321ba44a88595058e0b5442a87e1085a122c44c863708ae193403082770af203a40eb848d091e13741098125034a0b0c3108611052512361e188a10a2628c2030c34706b60184453448b807609cc14c86e912a22b0428c8a35116a25bc1ab8489810605ea216c6e90e8210b444c87850a3222d427e839d02ca1042230c0c708f50e16223849508c1077e1c281de83d30e140f44075870a01d2241c3851539043e1c2810e88f30e144a0441d870a1072234c3850a6105e61c2817882370e1408d445d870a14021afc38506bd0d661c2835882f70e140bd4443870a13e21fec38507f911061c28690887f0e14368443d870a1cc221dc3850d2910d61c2868a88530e143564425870a1a6a211c3850d450d8e1b188fa884319ec49640e5826203921fbc4db0c410e161c288e6868b0f8c0cb83448007000c1fb423384660694394441f8822025c205425f84be078c1d5441d8c5a135a1ccc31b07310aee01d82ba827b128c09e42e38b7a0b8a07cc4b301f1074618581d081bb12fc06e441b8a2e132a1a2c5230689104e2938344882314941a2440b8a420d12203c52b0689064e0c98344832f065c1a2418183020d120c1c183068906160c283448807142c1a24195832a0d12200c4a506890ffe257834487f712ac1a243f1898a0d121f6c43f06890f9e28f834487c711041a243db8a220d121ecc50d06890f562878344879f10ec1a2418b83160d120c7c18f06890f1e25d8344878712b41a243bd89720d120c8c19106890ed625b8344854f174415343ab849609f410e439d89860d121c5c6ef0d7617fa1c2c2d50fd20b4c4498093000a23b2196c007070a0e1a0efc1df0b9109ae1dd84bf0659098e135826300f50d161c5839d1135011e023834502850e2e1c589148743165c502414d84f205321ccc0cb09ea29521c5c39907150e7e1dd8ae108d211c21cec2d312290e6e0d286208733024c002891881f309f407c4281894e0a020bac4bf02e90e5e05989fa872b0c5c40f438b85aa1fba014c02901c9083616982d511421fd40498005126106be147820d035d0e26228824b0c4106664a6854e8007000c0cc4175800605d2071c00301c50e1e0018a36870b000c1e143838006)) (q (ReplayFast.packedGroup 6 0x1aa103c4a712e9005600a845c83db125c106410f860e043a083ca9b020d079618384be81db00641a9402d87a600b204fc0ed013d06de31784e8834f00ec271416b860a05aa03ac49700e9030627680c0831709e415a40f78c5e03da0bbc31b14d5056606581ec82ab18bc23041398472238208fc2d301c70a8444b40d18b9614ea067c15901a1011e16a8005008e09643fc4047800a0b54023409789ee079204ac3d900d50246002804780661a1c3fa4009854200643fb400790f60c341b0830f06160be41bf8265000e011c06780090122038c0038123023e1de403d8065040e062a048c007019e0dc2023c30b061a0d841bf8265000e0c3c17c84c90272011c3bc8065036e051c0aa81a70122025c04a818b000e04e4023877900ca1df410588eb044605da0d3c007099204e4023877900ca051c0db8155058601ea023c291008d04e607080d50ef103060608171027100a60d3845f095600a215ac349055d0a8647d800505aa1faa002c093000a01aa147c3d500d5017e05f80c700be0d82141c3f3128e21b213fc2750f7607c2131c36105b6050a115c29500b100a60d38515014a0a8401442038cbe17442e5806682b7100c0ad84dc8313081c10981fc82af0b7c170820302320ad20a4c40304fd04fe27885c30cb903fe06080bf108102860ab80a109a603fa06cc0c10761019e1e3809880bb031c24b844705062952004c291051e002416a876080132624004818901b2186c049806b027e19ca004c989139a0b54499868504560f6c1ec80d90312186c0a4806700ba002417a807a84572624049806a829305241748140827f0d3417282eb027d062e13181c70455062605a8189139a062c25889cd1676062a17ac34d15bd0b0e0e384f88573024c45142b587fa1b7a12bc18b06c1088617a8662805b09940168aa0830319dc05a40db81b60d82035c221145e24d2016c0070572095c1c384a501c201940db8473030200b40354221858623fc110893505a60ad20bbc0e102ed088649a8221126a007c1de864d0b2a24d400f83bd0c9a24dc32f89310e3e25b4428892305aa166411b84c514920cd41a0800a85db0b6c1b042c3858600641108934818b0c2c0624175877e0bb2068c3bb02ea034422a846e88870c5c318404d8966092c02640c5862e03141b0419183220d82206c285118d0d8624588148503284c221840d160d03e62288280809b08d4026825f01f20d8225dc6530f29093e12784a889170b5416987d7100a00140498818838b031c27a831b038a119a1a9c0c709150c7618e84ba81ef03dc1a944c98ff2006447e44c38936111c264413b8932004e05f813a8017004c00542478cf602d2120c6810169004652f88a480170044004800b0ee501ae1238241045501262238048808f011c0354217883211aa062c2170189017e10b805e80d701ac261426384c6130a155c2ab09850a7e14f84c283fb07f426141b7836e130a038c21700e105460a884c282ef05dc26144f98d12130a054c0a9098506760ce84c282d305a426140e381c6130a275c6d3098512164af84c285fb0bf426143d3842e2a8a1bbc8070985001e00384c28447088c261437386ee130a1b8ca6309850db61b684c280c7018c2614205840a130a105c20b09850d0e10b85dc8683173c261433f842e176a032c06509850cee19f84c284d309a4261406f842e01ba118c23109850cd62eb84c2845b08b4261432d842e0d0a195c5d30985071e0e384c2837f06fc26142db866a130a15cc32b098509fe1ff841084d7093c117420d888e030413c830301a605cc4b7816d02ce0d5c3508422822f121420940b5841a24b204fc27f022e02d4227809f0e9211fa103c207098508ae11584c284af0cb426141598c3a1e34135415381261f82081c25d043d00ce3fb82d30fc2024c3fd801f0066130c0a987db0206197c2e785d707a60f64339866f0822107c127815882a700cc261833b0cc5040e08187f1077a1fac3fa839d0fce16141d3849102a61f7c01984c305a61f8432f86630b5e0cfc3eb8b3707ee291a0a9c033027b26ac2614103806626b4261403385a61f8404980330fd60ef432f86b30206264416d855513e20f4a081c0330fd60ef43f8831305a61f843fa89a3058e29243ee403385a61f8404980330fce0e742cc86b28067263416987e101261fec3fa80330fda04f41f585950fe20b8c081876d110e1bcc1b881d10fb900ce16987e101261fec1ee801f0fea11d41eb80330fae273432f87df02061fc416d85d107a60f64339866f049e08bc0c081a504ae104c10e8427057201da081c15305c500ce22f87f502622cdc08180330fe1040e14a821705a61f8404987fb0cc6040c1a041d383a6130a192c3b51271040e3eb82db0fd607543f087f50b2a024c00f82cf066e0b1c3ee89bd0b661ba44a886870206197c2e883d307b219cc337896306e60c942bc81d705b907661ab81d90af104260798497021113a622380f3146a125c45444e381e6031c24b874e89bf18dc00f80931131136e08680bf1455136613983030ee907260e484c2898314d42cf43f3866e21321f5c637078619321caca25084d0c7e18f84c2866f0b4c41e8093066e214219ec5af0b7a0fcc2614337800a268a17ac3370985042e05f83948113010c1f5808902150a2620089708303060414442ad8952) (q (ReplayFast.packedGroup 6 0x3e204dc6990ece2c12046c28f041a01aa034c28f041a0a22032c94709ad018e16182b500f5002e0058a5880c3221c18083f280b323ec484888709b20fca017c1bb0196286c18b89b8805b0b241f94027801e228a008c45108020834147820706a1003e00780110625005e04a826a802b07740bd400f804e038c00a889d001e2294450859500d1005600788a5004e038c45080150b3201a200ac00d1122228400788a50b7214bc2bf82cf107a00ec01380e3111a1ecc163885504e20b543f08b1911320f34079849b0ad2077400b8677002a05dc19380bf00260bdc377816b02ce05b404f84ad129613dc0f44017859e20f4008800f114a009c0718241005900561638855059e228401380e305aa22442bf87e10a8e003458c88990ad2075c41e82710a5e003c4528011002a01644a781bf0cee1acc0f98241002e0f2420a84eb0816101c10282e9031e01ea00bc2cf107a004400788a5004e038c239846b016611140ce82bb10e5005616a802701c6038400b82cf107a0b1c42a8271001a2244450800f114a16e4297857f007600443d987e11632253c44c81c700ca0f3433b80f3093615a435981db03ba07d401783a3035a1c8c3b18431086e1d043b7808500290166008802701c61d2c25280d508d9012e24d8a5a803f25443a08b1c8023009c07183bd0022003e00f88a10cf60164167883d004e038c45083bd001e22742bf852f0096186431c8a4308da197c3318855074602cc2d782f909a9012e01380e3059e20f402c83bd001e22744c487e10a5e22842bf801f0bc619341a782c701ce224442a87cb04e222642d286af0eee13f4379840b083e012c1ca4059804e038c122823700c21d7400fc02701c626243f0808d11320b3c02c82c7107a227442a8271003e0d1c10486f7127a012c331401f804e038c4c487e1011a226400f82c710aa03cc1a78891059e016444e81a1107a09c455d8063077a126c18384fd0cbe198c2d7804b0dd21bc437787410d8a252c23e810d066206ec513404b85f22cc40254063804e038c4c487e1011a226400f834f1122126c450800f098a1934189889d058e0b3c2be83cd0a5e215441e8063068e0df43b18b6701fa197a031c30701e20bd2025c331065e01cc439403d8bbe0baa015c1ef04c201ac113828f07ad009e45082cf107a009c44e802b11220e9c0d0879d13121f8406384a100c61ecc261889904e2223402583c3007a16e4452833d0cc60c4c43982f9066214bc4aa80bd015e1ba437880310e7a0364241403d80562244167883d0f661e74013889d13121f84261889911420e9c0d080c70942018c02583f712aa0be404d876b0e7a2ba422283eb0cc6039c01e409b859e20f4013889d0f3a26243f080c7005622440d083a709421ecc26188991142018c02583c30a660c4a025c2cf107a00ac4488027113a228434088a50f3a26243f0804b0cc5018e2de81bb07ee267a025c2f9066225544b58a1c807b00f4149402b805600440158599059e20f416a82c70f621f8442a889910f621f2024c04b07c6018c04d402b873a1664013889d059e20f416a82c70fc2215406382710056012445086b30cee04f44524049859e20f445081bb05361bbc4a58b6705fd00ae1ce802b0a5e0bfa015c873059e20f4138864d0d66137c328835b0091009e167883d0f6616540f582bf05aa1f84015809d05f2198c4528b3504ca0f4c0138123073a0b1c42a81091132051c30e845702a2156a0a3c169028e0edc25e8a58828f158425e8150821309c4063803b08ea111c24b807502c2281c137895d0746196c3c383f50d7a00fc0844027813a00ac16a82bf03d616541638891059e20f417c866307a622943f087b310aa009c296814707d622620a3c2710942031c01d844700ea03cc1e683850cb6185204ec2cf107a027411588a4813b228433b802b05aa1f840f58595059e20f400f809d058e0fac448885501ae2262015c3290021009e22f855f10b212141d180270056051a091c123024e05441c14329859e016215fc2bf1142007c167867700b2229215fc1c9059e20f411583d3057e224416a87e10b2a0b3c41e822b114a07ac45082c70c9a215406b88990d020f0a15fc8a1059e20f411588a50d0202720f5c2cf107a228411588a503d61a0417f41eb94ba1654167883d048a08ac15f81eb06720b7215fc2cf107a1654122822b058e069422f83e506520afc1d18419004e00ac0a38a590b42084419cc33907ad051e42a889109422294167883d038a031c0808147128e1bc439e8a11140e265422288990786056a0a3c2f904ca049c0a3426b80d609ac1834293803e0a3c149433980220faa098c13109190cb6098832c80db04c4036412d826204b2095c131025505160a28360828305041b04147828e0d820a1c14306c10cc619d8360831f063c1b0417d82fa0d820bfc17f06c1018e031836080cb01941b040e181c20d820c6c18d06c1061e0c38360865f0cbc1b0432186420d82187c33906c10c36198836081ab03541b04127824e0d82090c12106c1049609283608247048c1b0430b8cd217ca035c66f00d50c1e339806a85eb19c403542eb8cea01aa174c3db00d50986130806a85cb17b403542db86ea01aa161c36b00d50ad61b4806a8543144c035427b84f601aa129c36500d5088e129806a841b18f4035420b8c7e) (ReplayFast.packedGroup 6 0xc00982eb028e0b4c26b87cd117a0b241f980bd063602fc19386f10e7a01b444380b3121205cc0a788fb00b623541da8345016a1044205818504260d2c1c783cf04f60924172815f0bb2009202dc357064e1ba44a8803b15821bbc4a586f10d3a1b143a080bf0636012c0188043008210a421a86a90eaa10e41fc84e70232256402d813680db135c19386ef12960c1c30d8223016a01b45b3831e817b051c015800305a6135c16483f304e200ec06e801305d6177c3e688bd032202cc48480bb110e193c18280ed11f6104420983b5085e02f417685c50376258437486ef0d3225443a0894b0f3e02d40848ac101ee2a9c32e840f033902f60a381fd072217144b08251016a04241c540bb86420c1c30d806c8167004c001820d060d004e0a3802b00060b4c1a3825300c60374009803f1211013e16f82e103f604e408a8424807f135c0798253110e09e43278063032e0d1c164838d009e0fcc37b830502e609dc38080b305c2044c0a14013910e0b4c26b82790c9e22f416483f300760c1400980bf02ee0c9c00886e90d3223ec4a886ff0f3e13d415782df0dda04fc4ac819f047216d40ab401380fa019c46a80130802107a009c3050076040413c864f0f9a22f447d836309420e9c55e83e913c202f437486f10d3203bc37b86ff0e7a1e7c15782df03f204fc11c811a800702ec06e82e9051e00ac13384fd028e0b4c26b890901e6036c2e280f50c9e0c24096831d11f6004c16483b505b20ba4133809507e60cb40dd807307221bbc0b283e71296295c01f80b5169e000a009c1470056037405d82d309fa0a3c174826701b603d4484812d05b2135c46a849b05920fcc1968a7d002504b60a3802b09fa0a3c174826701ba03d418484d70b8a24240c88391061a0fcc02881bb00e623ec37486ef0e82252c07b80b5169e024207bc1470376171426b862f01e6235424d847d0c1e04242a540f59212135c31780f30f9a0dfc44382c907e60c6439b827111f6258437486ef12a2252c51a82b301c60bdc24d88d501222d9c05a40e383220c841c840db851e051c01580dd01760b4c48484d70c5e03cc3e688bd05d2099c04a84fd059202a41f9831b017e1cdc0b98271064e23ec37486f10dde25443a086c512960acc06d888700622354048852f03b6053422780b5045215fc5a7816b0a9206f427b83928007028411a8002806318bc079849b0096055423e848100860f841ef860f06b200c42a640db863e062417782f3052204b205dc02b04a6221c05d814701ba036c16984d7009e1bdc49e80730059036e14780da817700ac031819704a6221c1a380dd051e13f40a380e301b60b4c45e87cd09ae013c079862f04f21bdc37d872502aa11f4226802d127a02ec0e585b903bd038e0158063032e0374147849101b6126c169848911a90376063802a81b70b4c48440c785a60ee205dc3050c9e24f4380879b12ae0b8432e80b3022604cc13140a983220bb41c840a18446098417a4091876a088c17a830704f60ba410981b4809f0d1c129804f1469004607480f300222422040c401051e0044050841080cf0a3c0c883fb0821014601d80c70ace03b2015c027015200ac26b82d5034100ae01380a903420b3405482d5010211ec01380b500ce096c33182f90cbe16bc0a383f30376074452486ef04461b8c4a5821f00a20244098802b01ba08d40bc876106220b6c0db402b810202a41e38223035a0b5401380670cbe16bc0a383d70212189c2a7861d074611cc30481e30056089c19f827b082e0ab2048c3c708f6095c06d80af028204bc20840678cbe066c09e8341066a0244033809502f617a2054c1e9004e00140d3408183de009c0718019006606fc0f7802701c6006401982d502c621b405480b51212262c31787cd117a096c0a385bd003200cc00381bb1492074413886e90dde2544371894b01ee086c10f82e311aa020402a805302f20d1c15782b10472067c07a80ba82f3088c18382f505d206da040c14703a21a6438580af110e26a40fd808102f102a60f7802701c6051c00c8033037e006401981eb03360b341f982d510da16cc37487cd117a032c00380b50cb2242422387c311aa02a40f983ad075e062c09e8886831700ec138852f0f0e254411f84bb0316195407a81db08f107ce2d986e9007609c4223852f0f0e15fc377894b0de21cf43b780cb08c6152423285b10b7617d42728565088211dc11f865681530fc416a8223015201ac0db8183082102a604a80a90cbd07be01381e901c600640d3c259034d07ae16a816283d30b541f741c78e920a643a1417b878e11ec0bd41bf841a0ffc0d641b787e209ec25481b5891201ea0d6c28f011a10441278306834f00cc3fc41a1800a00ca0cec4cf095d00ae111802a83370cc4331419584f612a20c7c30707220ba41b9417b8822060c0954147923e051c44e800505aa1fc20bac5a30b420af20b0c3fb051e0b9a0a8c0c702a105260ca814882a301d4137414785a6247a036c2eb05de0c1c0da8222807b13f401e4025846208b4012806c82470ba4133410d851e0c1a084c0b5123e161446a40fd8542106a078c1a504460f941a18261042202341eb40e788b20e841aa404d82ea013206cc0c7088e03cc0db8a75034e1d2435086f30dfa0ecc4cf82b30e2608f436b819a815f0cbc331409d81d2)))) (q (q (ReplayFast.packedGroup 6 0x58c45e800b026e00d411189330972037409f80f10132197c014815501ee02541bc8092805300d4111800b126600a401c84b9052a04dc09f80f10132055432f80f70cc60c3c04e80e5132e106c1c68072813b02b405285e901fa265a04cc137027e03c422984a501ee04ba014c02d02a6046c07b845313f600a40aa4039801624cc01a822300720fca049c3070bd205740734039826e04fc078808702720324071810108a6259406c403581aa05ec43687cd01260ae43fb84210132197c33180dd0666235407b832307e6017c01c888712120d6c079849b041200d445786f702da0104380810e8133054c07d83b50282020607180988073114c200815a8017196401c8a19013a002c06a81b1007621b43fb89fd04e20044374808112a20acc0eb8223018e031408f84a502de0f5a007c047001d02760c280398072286406a811b027e027201cca190016035414a82d70072088c09b813f01e2033422980bd012a0de418384dd0586039e056812a8073046c111813701020f5c09f80f102d200e410e81e306dd03360668113020103565458932807303540b4813f02260404134813701e20bb4092814302fe063401c807b03ce07da005c00b059e0cda06cc18706dd000e0738002809b0134001405380a603620c4c203000503460688002819f033c0014187881a000a0c2c1c9000505f6195800282f70bf40014175853e000a0b7c325000505a6155800282cb12d4001415f89a2000a0abc199000505561cd800282a708cc00140fb81f6000a0a8c2250005053e1cf8002829b10b400141478742000a0a0c2a7000504fe11d8002827b0bc400141398352000a09bc1a5000504ce15b8002825f0a34001412d862a000a091c2a30005047e16e800282370a2c001411591ca000a064c0c90005044e0b48002821b1564001410b878a000a084c26d00050406538800281f310ac00140f7965e000a078c9f70005038e2e58002819b157c00140c78386000a062c1cf000502ee02983b2816717440014087839a000a016c3bb0005002e05d83f3005a0b340a9800b0006069411d89f7039a02cc2af8287010d002e0a9800a8167000c0d281cd01660a2c1c483d6817b025422982c4813b000c0d2809c817700b425b400b8006074c11181a5047627dc155837702d2002c2298965081a0dba059c0030446069411d81cd0352157c10883c104c20d0a04ec55f078203c2041c2530175014e2a380028097024c0134025844224ca001c0030126012c07b802704420092017c0d5005d012e0018093004e0b4c05a80030cee020c499845f00a6235405a81090006024c01381470b7a135c31482c907e602cc0dd80c504e2037404e87f7017e0a5c0e386f10dde1b144a5854f0a960e8c30784cb1212126c079804b07be11fa04ec0931311020e0018093004e0b240018093004e23ec02988d5016a051c1f981bb05c61db437982d10179014e029800301260b4c013405381ee000c04980270592014c26b893301c6000c0498027016a051c1f9831704e20754443835b129e031c05f817304ee027448440538006024c01382c9126602d40a383f301c60c5c26b8271037623ec065829d0dde252c5b382350dd225441ee80030126009c06380b3010624241fd805304fe09542f3408384e2000c0a384470e6e23144b788b5092e0334281835d010503de0c0800281c702d400186770006024c01382d30006024c10a802681c30af40ba83ab049a0c2a059c0b50cf6000a04dc11f11f501ce10682a1060d00be0708760800700bc1208002805f00bc0128072805f00bc110807281230d1c10c8062805f03dc017807305a624cc50c8002805f01cc1698073005e014e0ea8886805f0fcc26b827101c60c5c0a381bb01661fdc05f829d0dde252c378875f0dd225440018163117a1f3401788fb09b62dd44848171012202d42de822305b2014c050830709fa0a8432f8aab0812085c24884a70356028c46a8109008203ac219854b0a361384234405384e2051c05a85bd00760244039834700c60ac403e80e9013603e4084402f82161bc43af873d0d3a1b143748951062e06ec26d8271017e05c4276849f005e03043f28a4d054a1ce40e08aa500a6011421186cb0002076408e409b84e60c5c0dd82970b5a026c374870312a2013c2bc40f7859201ca07ac4c10ee20212076c27906b21072048c0730592051c039809107e606ec05a8b670eda1bcc16983f309ae27f4499409180e602440a340e380e60376187866281230fcc05a82d309ae09c410783f302de024205ec3f309ae0d8c4cf40b385a201ca043c28506dd01163528751008a141c043851a812302bc4434073816a009c34380028063088c22b82a104fa123a015c18702fa01ea001c0030056051c05a82c905a20b4c1608033016602f417c830f06460e3444380dd00da22f43e6890907e621b400880bf00e605bc13b86e90de21bbc11180910e821b144a5830711aa13f401840dd8056000c05e838d00da0c8c0a3830f110e0b4401982c105a60b243e6890907e621b447d84c303d9036e13382e9060d02ee05d812301c502f6331800280c3221c48483f310da23ec03080508167000c110802a81531f3448483f310da054447d400380060094015406d841a043202dc2690151009616989328027114c4cb845b02561372001c0dd0056) (q (ReplayFast.packedGroup 6 0x113421c86930eb1008e168816300061fdc1f9800b11aa004c006837f10da0604499822101ba017c331892d0646221c001835b0ca2160c2f1831704e200ec45e87cd00ca05cc13b86e90de21a6448480e901de03ac37f87a10daa130459681e10cd6046427e8505072e121c3a984310922008c347401b878e02f200ac00306fe0d1c0318091055e01f400a8b448033020c009c2d1001623541f9837f0fee128c559822101ba017c18b817103aa221c00183f309ae09c43fb88bd0f9a00740518a4b0dd203ac021804112a203b420e868f055206cc0d1400b85a60b44164816300060fcc00580130cc60c8c443827301ba088418b803b003223ec49688bd0f9a00cc07f83dd10da0a0c0f686e90dde1a6448489510dfe1e8405c86e3098200a413a8ac10bc619441ad81dd03b619ac0f282e1023214143a987510eaa1a3c21f84350372170408140198016012407d83b50102197a009c2c90016037400d87f711f613b4009800b048e037400d822107ba11d40b188fb09da1fdc24f83f3062e05c407f886d0506180413880a30de21d6c52a8a4d01de1a7439e80188037002c06e82210fee0fcc07c890909ae126405f831702e2034a009c1630151002e169893305a20b2400d801300162a2c3fb83f311f603fc18d84f5125a23ec1f98029121202a424b844700ba082c17d85bf110e00ac18f836c80530fec147834500c601b200dc2c90026002c1da816f022a187422a801a803b058c141401b828e0392009c2d305a20b24499800b00261fdc1f984d7121205c409d4013802624ca00cc4490182119c02a8057008a1c4405d40138592058c001800b09de0f7407c83f306362cdc3e688bd0fee21b447d8171147a0a0c138849f038a1804526860b08961124378869901461bdc00e869d0f3e03bc0608097026a02ec03f87130e2e1b24076811c80170b4c16882c9156624cc3fb801302c624b400586770106019c0304013925a064433b80288017055c017802d029e11c422a81648007003c0b180028013037c53a40038016000c47d804f0036002419987e3114600643fb8037006203dc00940318092088c04a830700d601dc13d84270952104a004c01b0092002c09b8035006e016401a803710da0fcc138803b0012000c027801b125a088c00588fb026e0254026865f060e01ac1ff85af02fa0d1c2ef827b07ae12a4209842f0062228c12d85b30dd21bbc4a886bb055e17fc0eb857d043900c6001804f0062006a01bc0030036013c02483f102f2013407b82cb0cc2048c13080c701a201c40bd40358006006c027803109710026001801b009e012400580dd015e080432f88a3006a002407b8077009a095c04a811680370fbc164893305a221b41f98271001623ec49687f700362354250803709ea0c6c19381c507321a641d1860b0f3e19742d785bf02e900de1f987f7006e002c027800311f621b40c88083110e0c140288909051e104c0278003011a01b4130806307da0b2a00dc7f707e6013c4368003026e08d400d816100ce1bdc49e8326803708d41ee83f300160d8c3fb886d04e200ec47d804f04461f3409b89090152111c24b80f300ea13c4503805307960f4410e871b03ae1c4405884c7003602ea01bc86d04e2013c0018223001623ec04a8307068e094c443864f060a00dc55e89090dd2115c37f889480b303dc09f810c809f0ae406a833305a21fdc06a82b9125a0374110886d001623ec45e87cd07e609c418b89550dd21bbc37f805911aa0754443835b0ca209fc0f2804f02da010c21b825d011501661f987f7046a0ae406a822101ba0c5c436800b11f604dc0ea865f110e03841ad88c51211013611180950822065403540498166197a018c223027e01ec0968213006200d41c68662806b088c18380a1012a2aaa018c32304a6036c1c8402b842600d2014c26900b60124031400380060b240144003925a2b94018800315660fcc00588fb10da09c401584ed11aa12740bd83170196023c07b8421110e0fcc18b800b11f6032c27682710f9a07c402c8a550c021ba4039860b0dee1bfc1a380630af201f402740319566002c47d83f310da09c401584ed0006235424e817b062e032c04780f70842088c09b866d02ca03241d180a708cd000e1f98003110e00ac181800b11f6032c276886d04e21084559804d011e03dc02c8137028e00c4037825f01561d82026c00b11f6124c24f8909009a1fda015cab301ba00a65a188a28007002c47d802909da0fcc4368003121202a422384930fee07fc4c3402995660cbc0a08421044604dc0bd807b028e037425c802b0cca03dc0438028811f04fc09c813303620e8c396829c80df092c22b8154800704dc0a3824b04be000c0378760810f04fc09b866d024e0de41c081450286031c0f1808f022101ee111827b014901be1488154805301bc03d81210289004e04381388017002c16a809d001604dc04983c70052088c00940298016027404983c7021600a423d82b9031205241eb80ac812724b404c8ae48027062401c80950126060c0098256815b04fc00583c7080a265c1b3815103c6031c05640bd80720622056c30b0486044204ec933016a026404e40a583ce04f204ec68311450266168800a8127114c336815f02120d9a01cc095082100d6129831f031d00a6067800b8016003e169800e8017) (ReplayFast.packedGroup 4 0xc3fb80130046002c46a83f3117a21b41388015017e000447d80111266088422183170dd21bc406b8951121201b404881b90041004600187f70016235400088fb094200541f9886d04e2004c01188bd038a13d40ac83a901521bdc048806c8003000c1f987f7002a02fc4368271001623544968583004600ec45e87cd002600341bf8069002224241e6849b0ad207740ed8019062e22040b3816d087610a43ac801d1266075432f888701ee027c07a84cd000210f421c81b9008201541d284810e821a5a00ec003062e02fc01d832702ee16fc374869905ee05ac3a084c109ce13dc25784808033000c00588d5001a01a4484849b079a004401d8025064e05dc37483470e8218ac01e8480802b000c1f9886d04e21fdc00980230076002c46a88bd0f9a037400c8933110e0c1400e88fb0942255406b86e90de20054484401d8006004c06e893307e6008c00c8887060a21b4138800b11aa24b42c187f7007622f43e6800d06fe117c034801112120f3424d856903ba00ac2df80f5003e007413b88810de2052c014401f800615a40ed849b079a193c182803b018602dc00f868f0d7a1c843cc865d05021d2437e808901d900ae06e8933007e016a00ac9510d8a2b0400a806c80531b14083401f800600ec4a88741003e2b0423f848103b6))) (q (ReplayFast.packedGroup 3 0x51c018812906f605940d7401380260072004c0090035005e12b80168003000409840318952005a017c3ff002d00b62d9801a80570fc400b4003845e000a014c0850005009e0008076804b125400d400d801a000a011c3cd000500862c18002803f032c00dc09b003a000400b804b0032006a00ec001001e0fba00dc1890092114c00b80190312006c04a81930299006600080b5001e2b92002c643000a005200bc001002a011c25c40158002009a009c17d0cbd0046000804a8017000c202801680030b2416980008013111c0658271007618c452a86e909ca13cc3a0835f00110006168800080130024563400182c6) (q (ReplayFast.packedGroup 2 0xe4209802b084e01e4013800305d5001e00a8011003a0064007886d07e6001c057801f001600340048909005e0a3c082806c8013005400880b5001e002c46a802107e621b400e8019015e00b4374876f000e00ec45e8025004600a4004400b801e007400c80110056197c07b800b012a185c30c841109ba) (ReplayFast.packedGroup 1 0xa003c0b18011001e007400c86630092004c0038001002e197c07b80e3012a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486812 : (runProg 6 (evenMask 217) (s2486812,get4 s2486812 0) p2486812).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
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
  intro h58 h60 h64 h84 h92 h110 h120 h122 h125
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2486812 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3963,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1038,(R u101 Z1898 101),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z336 7),Z4059,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u121 Z1265 121),Z2195,(R u64 Z3278 64)⟩,⟨⟨Z546,Z4140,Z546,Z546⟩,Z1505,Z2395,Z3591⟩,⟨Z788,Z1609,Z2650,Z3825⟩⟩,⟨⟨⟨Z61,Z4002,Z61,Z61⟩,Z1104,(R u37 (R u7 Z1971 7) 37),(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R u65 Z415 65),(R Z4075 u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1322,Z2238,Z3341⟩,⟨⟨Z629,Z4156,Z629,Z629⟩,Z1529,(R (R Z2482 u110 110) u128 128),Z3652⟩,⟨(R u1 Z830 1),(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),Z3880⟩⟩,⟨⟨⟨Z156,Z4025,Z156,Z156⟩,(R u71 Z1163 71),Z2055,(R u121 Z3039 121)⟩,⟨⟨Z453,Z4100,Z453,Z453⟩,(R u92 (R u84 Z1425 84) 92),Z2265,Z3434⟩,⟨(R Z700 u110 110),Z1547,(R u121 Z2529 121),Z3716⟩,⟨(R u84 Z892 84),Z1755,Z2769,Z3925⟩⟩,⟨⟨⟨Z286,Z4041,Z286,Z286⟩,(R Z1205 u20 20),(R Z2140 u58 58),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z484,Z4120,Z484,Z484⟩,Z1470,Z2333,Z3530⟩,⟨(R u71 Z748 71),Z1581,(R Z2593 u122 122),Z3763⟩,⟨(R u84 Z944 84),Z1828,Z2807,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3971,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1054,Z1905,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z343 7),Z4063,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1274 121),Z2219,Z3317⟩,⟨⟨(R Z570 u28 28),(R Z4144 u60 60),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1509,Z2408,Z3615⟩,⟨Z796,(R u64 Z1616 64),Z2676,Z3840⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4009,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1121,(R u101 (R u71 Z1997 71) 101),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z424 65),Z4080,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1358,Z2252,Z3373⟩,⟨⟨Z644,Z4160,Z644,Z644⟩,Z1533,(R Z2486 u128 128),Z3663⟩,⟨(R u65 Z849 65),Z1727,(R u101 Z2742 101),Z3901⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4029,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u71 Z1171 71),(R u57 Z2070 57),(R u92 Z3088 92)⟩,⟨⟨Z457,Z4105,Z457,Z457⟩,(R u92 (R u84 Z1431 84) 92),Z2271,Z3441⟩,⟨(R Z704 u110 110),Z1554,(R Z2562 u58 58),Z3724⟩,⟨(R u84 Z903 84),Z1761,Z2776,(R Z3931 u120 120)⟩⟩,⟨⟨⟨Z292,Z4045,Z292,Z292⟩,(R u84 Z1219 84),Z2145,Z3211⟩,⟨⟨Z493,(R Z4127 u60 60),Z493,Z493⟩,Z1479,Z2340,Z3563⟩,⟨Z764,Z1588,Z2618,Z3780⟩,⟨(R u84 Z952 84),Z1842,Z2832,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3975,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1072 u69 69),(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z365 71),Z4067,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1280 121),Z2223,Z3324⟩,⟨⟨(R u92 Z586 92),Z4148,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1514,Z2418,Z3620⟩,⟨Z800,(R Z1656 u128 128),(R u84 Z2683 84),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4013 u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1126,Z2023,(R Z3024 u60 60)⟩,⟨⟨Z436,Z4089,Z436,Z436⟩,(R Z1364 u28 28),Z2257,Z3386⟩,⟨⟨Z652,(R Z4164 u120 120),Z652,Z652⟩,Z1538,(R u57 Z2493 57),Z3670⟩,⟨Z864,Z1734,Z2754,Z3908⟩⟩,⟨⟨⟨Z247,Z4033,Z247,Z247⟩,Z1182,(R u121 Z2093 121),(R u57 Z3118 57)⟩,⟨⟨Z470,Z4109,Z470,Z470⟩,(R u92 (R u84 Z1437 84) 92),(R u37 Z2285 37),Z3456⟩,⟨(R u7 Z723 7),Z1558,Z2573,Z3752⟩,⟨Z907,Z1788,Z2796,Z3936⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4049,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u57 Z1239 57),(R (R Z2168 u110 110) u122 122),(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z500,Z4132,Z500,Z500⟩,(R Z1496 u125 125),Z2346,Z3569⟩,⟨Z771,Z1592,Z2641,Z3787⟩,⟨(R u92 (R u84 Z1011 84) 92),Z1865,(R Z2855 u120 120),Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3979,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1077,(R u101 Z1937 101),(R u121 Z2937 121)⟩,⟨⟨(R u71 Z370 71),Z4071,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R Z1311 u28 28) u58 58),Z2230,Z3333⟩,⟨⟨Z609,Z4152,Z609,Z609⟩,Z1518,Z2439,Z3641⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),(R u84 Z2693 84),Z3873⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4017,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1141 7),Z2033,(R u121 Z3029 121)⟩,⟨⟨Z444,(R Z4095 u120 120),Z444,Z444⟩,(R u92 Z1372 92),Z2261,Z3401⟩,⟨Z678,Z1542,(R u121 Z2516 121),Z3710⟩,⟨Z881,Z1751,Z2764,Z3916⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4037,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1196,(R u121 Z2106 121),Z3158⟩,⟨⟨Z477,Z4113,Z477,Z477⟩,Z1447,(R u101 Z2317 101),Z3501⟩,⟨(R u71 Z739 71),Z1565,(R Z2588 u122 122),Z3757⟩,⟨Z928,Z1814,(R Z2800 u120 120),Z3941⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4055,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1248 57),Z2191,(R u64 Z3268 64)⟩,⟨⟨Z523,(R Z4136 u120 120),Z523,Z523⟩,Z1500,Z2351,Z3577⟩,⟨Z780,Z1598,Z2645,Z3805⟩,⟨Z1023,(R u37 Z1875 37),(R u64 Z2874 64),Z3958⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3964,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1046 u5 5),(R u101 Z1899 101),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z339 7),Z4060,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1268 121),Z2201,(R u64 Z3279 64)⟩,⟨⟨Z548,Z4141,Z548,Z548⟩,Z1506,Z2401,Z3593⟩,⟨Z791,(R u64 Z1610 64),Z2653,Z3829⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4003,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1109,(R u37 (R u7 Z1973 7) 37),Z2999⟩,⟨⟨(R u65 Z418 65),(R Z4076 u60 60),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 Z1326 92),Z2241,Z3351⟩,⟨⟨Z631,Z4157,Z631,Z631⟩,Z1530,(R Z2483 u110 110),Z3653⟩,⟨Z833,Z1712,(R u101 Z2732 101),Z3881⟩⟩,⟨⟨⟨Z159,Z4026,Z159,Z159⟩,(R u71 Z1165 71),(R Z2060 u120 120),(R u121 Z3040 121)⟩,⟨⟨Z454,Z4101,Z454,Z454⟩,(R u92 Z1427 92),Z2266,Z3436⟩,⟨(R Z701 u110 110),Z1551,(R u121 Z2532 121),Z3718⟩,⟨(R u84 Z894 84),Z1756,Z2770,Z3926⟩⟩,⟨⟨⟨Z287,Z4042,Z287,Z287⟩,(R u84 Z1209 84),(R Z2141 u58 58),(R (R (R (R Z3207 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z485,(R Z4124 u120 120),Z485,Z485⟩,Z1472,Z2335,Z3531⟩,⟨(R u71 Z749 71),Z1582,Z2594,Z3775⟩,⟨(R u84 Z947 84),Z1831,Z2811,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3972,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,(R u37 Z1906 37),(R u57 Z2924 57)⟩,⟨⟨Z360,Z4064,Z360,Z360⟩,(R u121 Z1276 121),Z2220,Z3319⟩,⟨⟨(R Z571 u28 28),Z4145,(R Z571 u28 28),(R Z571 u28 28)⟩,Z1511,Z2409,Z3616⟩,⟨Z797,(R Z1627 u28 28),(R u84 Z2677 84),Z3841⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4010,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1123,(R u101 (R u71 Z1999 71) 101),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z427 65),Z4085,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1360,Z2254,Z3382⟩,⟨⟨(R Z646 u69 69),Z4161,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1534,(R (R Z2487 u110 110) u128 128),Z3665⟩,⟨(R u65 Z851 65),Z1728,(R u101 Z2745 101),Z3904⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4030 u120 120),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u71 Z1172 71),(R u57 Z2074 57),(R u92 Z3098 92)⟩,⟨⟨Z459,Z4106,Z459,Z459⟩,(R u92 Z1433 92),Z2274,Z3443⟩,⟨(R u7 Z713 7),Z1555,(R Z2563 u58 58),Z3733⟩,⟨(R u84 Z904 84),Z1765,Z2784,(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z293,(R Z4046 u120 120),Z293,Z293⟩,(R u84 Z1220 84),(R (R Z2164 u110 110) u122 122),Z3237⟩,⟨⟨Z496,Z4129,Z496,Z496⟩,Z1485,Z2341,Z3564⟩,⟨Z765,Z1589,Z2620,Z3782⟩,⟨(R u92 (R u84 Z998 84) 92),Z1843,Z2843,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3976 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1073 u69 69),(R u37 Z1915 37),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z367 71),Z4068,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1282,Z2224,Z3327⟩,⟨⟨Z599,(R Z4149 u120 120),Z599,Z599⟩,Z1515,Z2420,Z3632⟩,⟨Z802,(R u37 (R u1 Z1666 1) 37),Z2687,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4014 u60 60),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1128,Z2028,(R u121 Z3026 121)⟩,⟨⟨Z440,Z4090,Z440,Z440⟩,(R Z1365 u28 28),Z2258,Z3388⟩,⟨⟨Z659,(R Z4165 u60 60),Z659,Z659⟩,Z1539,(R u57 Z2497 57),Z3690⟩,⟨Z869,Z1735,Z2757,Z3909⟩⟩,⟨⟨⟨Z261,Z4034,Z261,Z261⟩,Z1184,(R u121 Z2096 121),(R u57 Z3123 57)⟩,⟨⟨Z472,(R Z4110 u120 120),Z472,Z472⟩,(R u92 (R u84 Z1438 84) 92),(R u37 Z2291 37),Z3469⟩,⟨(R u7 Z725 7),Z1559,Z2574,Z3753⟩,⟨Z908,Z1791,Z2797,Z3937⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4050,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u57 Z1242 57),(R (R Z2169 u110 110) u122 122),(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z503,Z4133,Z503,Z503⟩,(R Z1497 u125 125),Z2347,Z3570⟩,⟨Z775,Z1594,Z2642,Z3789⟩,⟨(R u92 (R u84 Z1014 84) 92),Z1867,(R Z2856 u120 120),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3999,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1098,(R u101 Z1938 101),(R u121 Z2938 121)⟩,⟨⟨Z386,Z4072,Z386,Z386⟩,(R (R Z1312 u28 28) u58 58),Z2232,Z3336⟩,⟨⟨(R Z621 u5 5),Z4153,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1519,Z2457,Z3644⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),Z2700,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4018,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1143 7),Z2048,(R u121 Z3036 121)⟩,⟨⟨Z446,(R Z4096 u120 120),Z446,Z446⟩,Z1393,Z2262,Z3410⟩,⟨Z684,Z1544,(R u121 Z2519 121),Z3712⟩,⟨Z882,Z1752,Z2765,Z3920⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4038,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1197,(R u121 Z2109 121),Z3168⟩,⟨⟨Z479,Z4114,Z479,Z479⟩,Z1451,(R u101 Z2320 101),Z3505⟩,⟨(R u71 Z742 71),Z1566,(R Z2589 u122 122),Z3759⟩,⟨Z932,Z1817,(R Z2802 u120 120),Z3942⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4056,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1251 57),Z2192,(R u64 Z3272 64)⟩,⟨⟨Z535,(R Z4137 u60 60),Z535,Z535⟩,Z1501,Z2353,Z3578⟩,⟨Z782,Z1600,Z2646,Z3816⟩,⟨Z1025,(R u37 Z1885 37),(R u64 Z2877 64),Z3959⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3965,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1050,(R u101 Z1901 101),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z340 7),(R Z4061 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1270 121),Z2217,(R u64 Z3280 64)⟩,⟨⟨(R Z567 u28 28),Z4142,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1507,Z2404,Z3610⟩,⟨Z794,Z1614,Z2659,Z3830⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4005,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1117,(R u37 (R u7 Z1974 7) 37),(R u57 Z3010 57)⟩,⟨⟨(R u65 Z421 65),Z4077,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1339 u122 122),Z2250,Z3352⟩,⟨⟨Z632,(R Z4158 u120 120),Z632,Z632⟩,Z1531,(R (R Z2484 u110 110) u128 128),Z3656⟩,⟨(R u65 Z843 65),Z1725,(R u101 Z2736 101),Z3895⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4027,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u71 Z1167 71),Z2064,(R u121 Z3041 121)⟩,⟨⟨Z455,Z4102,Z455,Z455⟩,(R u92 (R u84 Z1428 84) 92),Z2267,Z3437⟩,⟨(R Z702 u110 110),Z1552,Z2537,Z3721⟩,⟨(R u84 Z901 84),Z1758,Z2771,Z3928⟩⟩,⟨⟨⟨Z290,Z4043,Z290,Z290⟩,Z1210,(R Z2142 u58 58),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨Z487,(R Z4125 u120 120),Z487,Z487⟩,Z1474,Z2336,Z3546⟩,⟨Z758,Z1583,Z2615,Z3776⟩,⟨(R u84 Z948 84),Z1834,Z2813,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3973,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1060,(R u37 Z1907 37),(R u57 Z2925 57)⟩,⟨⟨(R u71 Z362 71),Z4065,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u121 Z1277 121),Z2221,Z3321⟩,⟨⟨(R Z572 u28 28),Z4146,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1512,Z2411,Z3617⟩,⟨Z798,(R u92 Z1633 92),Z2681,Z3853⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4011,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1124,(R u101 (R u71 Z2000 71) 101),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z430 65),Z4087,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1362 u28 28),Z2255,Z3384⟩,⟨⟨(R Z647 u69 69),(R (R Z4162 u60 60) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1535,Z2488,Z3666⟩,⟨(R u65 Z856 65),Z1729,(R Z2748 u125 125),Z3905⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4031 u60 60),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u71 Z1174 71),(R u57 Z2076 57),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨Z460,Z4107,Z460,Z460⟩,(R u92 (R u84 Z1434 84) 92),Z2276,Z3445⟩,⟨(R u7 Z720 7),Z1556,(R Z2565 u58 58),Z3745⟩,⟨(R u84 Z905 84),Z1773,Z2786,(R Z3933 u60 60)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z4047 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1222,(R (R Z2166 u110 110) u122 122),Z3257⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,Z1487,Z2342,Z3566⟩,⟨Z769,Z1590,Z2621,Z3783⟩,⟨(R u92 (R u84 Z1005 84) 92),Z1844,Z2847,Z3952⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3977 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1075 u69 69),(R u101 Z1932 101),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z368 71),Z4069,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1288,Z2225,Z3328⟩,⟨⟨Z602,(R Z4150 u60 60),Z602,Z602⟩,Z1516,Z2427,Z3633⟩,⟨Z803,(R u37 (R u1 Z1672 1) 37),(R u84 Z2688 84),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4015,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u7 Z1132 7),Z2029,(R u121 Z3027 121)⟩,⟨⟨Z441,Z4092,Z441,Z441⟩,(R Z1366 u28 28),Z2259,Z3390⟩,⟨⟨Z675,(R Z4166 u60 60),Z675,Z675⟩,Z1540,(R u57 Z2499 57),Z3707⟩,⟨Z871,Z1749,Z2758,Z3910⟩⟩,⟨⟨⟨Z264,Z4035,Z264,Z264⟩,Z1186,(R u121 Z2100 121),(R u57 Z3124 57)⟩,⟨⟨Z473,(R Z4111 u60 60),Z473,Z473⟩,(R u92 (R u84 Z1440 84) 92),(R u37 Z2294 37),Z3477⟩,⟨(R u71 Z733 71),Z1560,Z2579,Z3754⟩,⟨Z915,Z1799,Z2798,Z3938⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4052,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u57 Z1244 57),Z2170,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z509,Z4134,Z509,Z509⟩,(R Z1498 u125 125),Z2348,Z3572⟩,⟨Z776,Z1595,Z2643,Z3791⟩,⟨(R u92 (R u84 Z1016 84) 92),Z1868,(R u64 Z2861 64),(R Z3956 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4000,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1100,(R Z1957 u110 110),(R u121 Z2942 121)⟩,⟨⟨Z387,Z4073,Z387,Z387⟩,(R Z1313 u58 58),Z2234,Z3337⟩,⟨⟨(R Z625 u5 5),(R Z4154 u120 120),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1520,Z2468,Z3645⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),(R u37 Z2719 37),Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4019,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1146 7),Z2050,(R u121 Z3037 121)⟩,⟨⟨Z450,(R Z4097 u60 60),Z450,Z450⟩,(R u92 (R u84 Z1422 84) 92),Z2263,Z3432⟩,⟨Z690,Z1545,(R u121 Z2523 121),Z3713⟩,⟨Z884,Z1753,Z2766,Z3923⟩⟩,⟨⟨⟨Z284,Z4039,Z284,Z284⟩,Z1198,Z2112,(R Z3183 u58 58)⟩,⟨⟨Z481,Z4116,Z481,Z481⟩,Z1468,(R (R Z2325 u110 110) u125 125),Z3521⟩,⟨(R u71 Z745 71),Z1571,Z2590,Z3760⟩,⟨Z935,Z1818,(R Z2803 u120 120),Z3943⟩⟩,⟨⟨⟨Z334,Z4057,Z334,Z334⟩,(R u57 Z1253 57),Z2193,(R u64 Z3273 64)⟩,⟨⟨Z540,Z4138,Z540,Z540⟩,Z1503,Z2382,Z3579⟩,⟨Z785,Z1604,Z2647,Z3820⟩,⟨Z1028,(R u37 (R Z1888 u5 5) 37),(R u64 Z2879 64),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3968,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1051,(R u101 (R Z1904 u69 69) 101),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z341 7),(R Z4062 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1271 121),Z2218,(R u64 Z3284 64)⟩,⟨⟨(R Z569 u28 28),(R Z4143 u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1508,Z2406,Z3614⟩,⟨Z795,(R u64 Z1615 64),Z2675,Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4008,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1120,(R u101 (R u71 Z1988 71) 101),(R u57 Z3011 57)⟩,⟨⟨(R u65 Z422 65),Z4078,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1341,Z2251,Z3372⟩,⟨⟨Z635,(R Z4159 u60 60),Z635,Z635⟩,Z1532,(R (R Z2485 u110 110) u128 128),Z3658⟩,⟨(R u65 Z845 65),Z1726,(R u101 Z2738 101),Z3896⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4028,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u71 Z1169 71),(R u57 Z2067 57),(R u92 Z3087 92)⟩,⟨⟨Z456,Z4103,Z456,Z456⟩,(R u92 (R u84 Z1429 84) 92),Z2268,Z3439⟩,⟨(R Z703 u110 110),Z1553,Z2541,Z3722⟩,⟨(R u84 Z902 84),Z1760,Z2772,Z3930⟩⟩,⟨⟨⟨Z291,Z4044,Z291,Z291⟩,(R u84 Z1213 84),(R Z2143 u58 58),(R (R (R Z3210 u110 110) u122 122) u128 128)⟩,⟨⟨Z490,(R Z4126 u60 60),Z490,Z490⟩,Z1475,Z2339,Z3547⟩,⟨Z759,Z1586,Z2616,Z3778⟩,⟨(R u84 Z950 84),Z1839,Z2830,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3974,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1070 u69 69),(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z363 71),Z4066,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u121 Z1279 121),Z2222,Z3322⟩,⟨⟨Z573,Z4147,Z573,Z573⟩,Z1513,Z2414,Z3619⟩,⟨Z799,(R u92 Z1644 92),(R u84 Z2682 84),Z3854⟩⟩,⟨⟨⟨Z87,Z4012,Z87,Z87⟩,Z1125,Z2011,(R u57 Z3015 57)⟩,⟨⟨(R u65 Z431 65),Z4088,(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1363 u28 28),Z2256,Z3385⟩,⟨⟨(R Z651 u69 69),(R Z4163 u120 120),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1536,(R u57 Z2490 57),Z3668⟩,⟨Z859,Z1732,Z2753,Z3906⟩⟩,⟨⟨⟨Z189,Z4032,Z189,Z189⟩,(R u71 Z1175 71),(R u57 Z2080 57),(R u57 Z3112 57)⟩,⟨⟨Z467,Z4108,Z467,Z467⟩,(R u92 (R u84 Z1435 84) 92),(R u37 Z2278 37),Z3446⟩,⟨(R u7 Z722 7),Z1557,(R Z2567 u58 58),Z3746⟩,⟨(R u84 Z906 84),Z1787,Z2788,(R Z3934 u60 60)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4048,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u84 Z1225 84),(R Z2167 u122 122),(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z499,Z4131,Z499,Z499⟩,(R Z1495 u125 125),Z2345,Z3568⟩,⟨Z770,Z1591,Z2632,Z3784⟩,⟨(R u92 (R u84 Z1010 84) 92),Z1852,Z2850,Z3953⟩⟩⟩,⟨⟨⟨⟨Z35,Z3978,Z35,Z35⟩,Z1076,(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨⟨(R u71 Z369 71),Z4070,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1310 u28 28) u58 58),Z2227,Z3329⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,Z1517,Z2435,Z3635⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),(R u84 Z2689 84),Z3870⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4016,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u7 Z1135 7),Z2030,(R u121 Z3028 121)⟩,⟨⟨Z443,Z4094,Z443,Z443⟩,(R u92 Z1368 92),Z2260,Z3395⟩,⟨⟨Z677,Z4167,Z677,Z677⟩,Z1541,(R u57 Z2503 57),Z3708⟩,⟨Z873,Z1750,Z2760,Z3914⟩⟩,⟨⟨⟨Z267,Z4036,Z267,Z267⟩,Z1191,(R u121 Z2102 121),Z3129⟩,⟨⟨Z476,Z4112,Z476,Z476⟩,(R u92 Z1443 92),Z2299,Z3498⟩,⟨(R u71 Z736 71),Z1564,Z2586,Z3756⟩,⟨Z917,Z1813,Z2799,Z3939⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4053,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1245 57),Z2179,(R u64 Z3266 64)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,(R Z1499 u125 125),Z2349,Z3574⟩,⟨Z777,Z1597,Z2644,Z3792⟩,⟨(R u84 Z1019 84),Z1870,Z2862,(R Z3957 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1102,(R u37 (R u7 Z1962 7) 37),(R u121 Z2944 121)⟩,⟨⟨Z410,Z4074,Z410,Z410⟩,(R (R Z1314 u28 28) u58 58),Z2236,Z3339⟩,⟨⟨Z628,(R Z4155 u60 60),Z628,Z628⟩,Z1528,Z2470,Z3651⟩,⟨(R u1 Z823 1),(R u101 (R u65 Z1703 65) 101),Z2722,Z3876⟩⟩,⟨⟨⟨Z141,Z4022,Z141,Z141⟩,(R u71 Z1158 71),Z2052,(R u121 Z3038 121)⟩,⟨⟨Z452,(R Z4098 u60 60),Z452,Z452⟩,(R u92 Z1424 92),Z2264,Z3433⟩,⟨Z699,Z1546,(R u121 Z2525 121),Z3715⟩,⟨(R u84 Z891 84),Z1754,Z2768,Z3924⟩⟩,⟨⟨⟨Z285,Z4040,Z285,Z285⟩,Z1202,Z2117,(R (R (R (R Z3205 u110 110) u122 122) u125 125) u128 128)⟩,⟨⟨Z483,Z4118,Z483,Z483⟩,Z1469,Z2330,Z3524⟩,⟨(R u71 Z746 71),Z1577,(R Z2591 u122 122),Z3762⟩,⟨(R Z940 u20 20),Z1822,Z2806,Z3944⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4058,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 Z1254 57),Z2194,(R u64 Z3274 64)⟩,⟨⟨Z544,Z4139,Z544,Z544⟩,Z1504,Z2389,Z3589⟩,⟨Z787,Z1606,Z2648,Z3823⟩,⟨Z1032,(R u101 Z1892 101),Z2882,Z3962⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486812 ok2486812)
