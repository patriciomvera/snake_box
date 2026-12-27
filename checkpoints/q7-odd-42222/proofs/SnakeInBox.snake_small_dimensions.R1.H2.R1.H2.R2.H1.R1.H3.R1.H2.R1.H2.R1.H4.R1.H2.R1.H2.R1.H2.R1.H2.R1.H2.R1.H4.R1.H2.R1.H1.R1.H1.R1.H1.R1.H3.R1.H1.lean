import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2320383 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 126456722931776) (lf 548869) (lf 548869)) (lf 132503030800529) (lf 139103053717661) (lf 3178801)) (node (node (lf 46730922074131) (lf 139653278580836) (lf 46730922074131) (lf 46730922074131)) (lf 69823350956091) (lf 57731139051561) (lf 3539297)) (node (lf 10805829783) (lf 98531217821735768159698950) (lf 974899) (lf 1105999)) (node (lf 26940786663461) (lf 46734814781461) (lf 139105000063196) (lf 131952670539816))) (node (node (node (lf 1237127) (lf 15436636262) (lf 1237127) (lf 1237127)) (lf 29140480991253) (lf 1585320401457348640) (lf 3350935)) (node (lf 116560313417877) (lf 140200686117051) (lf 68726792429645) (lf 3285391)) (node (lf 53330676293657) (lf 972888033719779464) (lf 8523817079) (lf 16912539772)) (node (lf 32438613270563) (lf 12618104422856248672326) (lf 1148555360443547838) (lf 100067638165556))) (node (node (node (lf 92919001391241) (lf 138551887888456) (lf 92919001391241) (lf 92919001391241)) (lf 93696104730988573316399126) (lf 13134568226422340206628) (lf 3457353)) (node (lf 13745439023113) (lf 106115624206496) (lf 62129856929895) (lf 3391869)) (node (lf 2617548835) (lf 15906611405) (lf 17114783927) (lf 92369446043676)) (node (lf 11879702695) (lf 119311307448473) (lf 3178761) (lf 105565330604086))) (node (node (node (lf 1187857) (lf 123159664394326) (lf 1187857) (lf 1187857)) (lf 8389140539) (lf 135255433986214) (lf 3490133)) (node (lf 119857371906203) (lf 55530505183301) (lf 1974385) (lf 10470088732)) (node (lf 30239321546787) (lf 101553901283135817486237712) (lf 8523849851) (lf 136349911810076)) (node (lf 62125695639569) (lf 53332555816989) (lf 3408153) (lf 13893058618)))) (node (node (node (node (lf 1589382) (lf 13423370312) (lf 1589382) (lf 1589382)) (lf 3959857203) (lf 1826911) (lf 3391797)) (node (node (lf 29138736029701) (lf 136355548954736) (lf 29138736029701) (lf 29138736029701)) (lf 34638576148527) (lf 66527500509225) (lf 3457381)) (node (lf 12819095707) (lf 1646665) (lf 811091) (lf 14362001415)) (node (lf 57727649128457) (lf 1531270608053633044) (lf 16980476124) (lf 98967589650476))) (node (node (node (lf 13745036271621) (lf 16644595832) (lf 13745036271621) (lf 13745036271621)) (lf 12148162708) (lf 1013431976714764496) (lf 3473729)) (node (lf 47830433718291) (lf 140200686117039) (lf 139104127639781) (lf 3457393)) (node (lf 88521357631641) (lf 1925325) (lf 8523800679) (lf 100065759117336)) (node (lf 128654538801323) (lf 9076798002144061571270) (lf 3187075) (lf 109963242962996))) (node (node (node (lf 900803498022609030) (lf 14362001487) (lf 900803498022609030) (lf 900803498022609030)) (lf 1107986125593821334) (lf 1933541) (lf 3195211)) (node (lf 1261025489527685128) (lf 106115624206496) (lf 69826572574767) (lf 3506557)) (node (lf 55528088969251) (lf 909391) (lf 2039929) (lf 102265050841116)) (node (lf 12819226795) (lf 136904298930329) (lf 3211535) (lf 116560447045686))) (node (node (node (lf 5436088337) (lf 136353804124246) (lf 5436088337) (lf 5436088337)) (lf 8389091373) (lf 66527500755045) (lf 3424599)) (node (lf 88521223397517) (lf 55531042086981) (lf 13577312605488510992464) (lf 11543830572)) (node (lf 56628540137507) (lf 8265082710607389065360) (lf 8523833403) (lf 100066832859176)) (node (lf 91882494649641645491191824) (lf 68725987057741) (lf 3522841) (lf 125356808634426)))) (node (node (node (node (lf 2483200005) (lf 14228676692) (lf 2483200005) (lf 2483200005)) (lf 3691405347) (lf 69825498701855) (lf 3522869)) (node (lf 46732801187861) (lf 69823216705567) (lf 15906726059) (lf 3408231)) (node (lf 1318945) (lf 12101532530700077023300) (lf 2056439) (lf 15301927012)) (node (lf 10920940892388331929608) (lf 121510599237781) (lf 14093884496544902529118) (lf 109962706092076))) (node (node (node (lf 40133852209157) (lf 13422420040) (lf 40133852209157) (lf 40133852209157)) (lf 1499191) (lf 7181475939) (lf 3178821)) (node (lf 47832446984211) (lf 140200551866551) (lf 132507057823917) (lf 3391859)) (node (lf 106113677893785) (lf 6241787981) (lf 7986798647) (lf 109961363914776)) (node (lf 129754184655018) (lf 136903762043093) (lf 3285391) (lf 123157382692916))) (node (node (node (lf 385041) (lf 117661971955796) (lf 385041) (lf 385041)) (lf 855786745484361882) (lf 61029808136231) (lf 3178833)) (node (lf 119307817394313) (lf 581699) (lf 110620845065368920025317422) (lf 3408255)) (node (lf 55528357437477) (lf 1958095) (lf 8121139304) (lf 109961632350236)) (node (lf 1450033) (lf 6376104027) (lf 3326223) (lf 126456051843126))) (node (node (node (lf 10805715081) (lf 126458870415456) (lf 10805715081) (lf 10805715081)) (lf 8389140533) (lf 62129454243881) (lf 3178845)) (node (lf 1302559) (lf 117111747322053) (lf 13577312604388730732592) (lf 12483354682)) (node (lf 100617059377319) (lf 6107603027) (lf 16980598971) (lf 13087604776)) (node (lf 132503030849705) (lf 105181121517887267174711324) (lf 3211559) (lf 12885450816)))) (node (node (node (node (lf 188423) (lf 15033983072) (lf 188423) (lf 188423)) (lf 12550856883) (lf 53332690051105) (lf 3473719)) (node (lf 117110136316053) (lf 96114251527134608856825886) (lf 68727060930661) (lf 3539303)) (node (lf 53328528777241) (lf 12101532530700077006856) (lf 2056371) (lf 16107233392)) (node (lf 96768366002312) (lf 972894631594852500) (lf 14093884494345342271550) (lf 123156845821996))) (node (node (node (lf 40134926016521) (lf 125357748158536) (lf 40134926016521) (lf 40134926016521)) (lf 11437512784544503578662) (lf 1876069) (lf 3342663)) (node (lf 118209782210711) (lf 9371810785588483047582) (lf 139104127590573) (lf 3449251)) (node (lf 106113677861009) (lf 15906513101) (lf 16712130775) (lf 126454038577176)) (node (lf 7449485359) (lf 136903762043033) (lf 3449251) (lf 136351522422836))) (node (node (node (lf 1302663) (lf 131955623329876) (lf 1302663) (lf 1302663)) (lf 1126002723126591642) (lf 108203214782563847118569510) (lf 3375445)) (node (lf 972865490711134344) (lf 1630403) (lf 140203773452463) (lf 3539327)) (node (lf 55528894341157) (lf 62128917192777) (lf 16712122584) (lf 123155772080156)) (node (lf 35737416605737) (lf 14832853147) (lf 3227927) (lf 139650191573046))) (node (node (node (lf 14027202705) (lf 126459138850916) (lf 14027202705) (lf 14027202705)) (lf 8389042221) (lf 62129454227529) (lf 3408225)) (node (lf 4228112407) (lf 1630279) (lf 132506990543024) (lf 1105987)) (node (lf 819750800968704134) (lf 14430150867) (lf 2072701) (lf 117659019165736)) (node (lf 106114751766673) (lf 123709890928797) (lf 3424553) (lf 13893107776))))) (node (node (node (node (node (lf 548883) (lf 136352327729216) (lf 548883) (lf 548883)) (lf 132504104607889) (lf 139103053652125) (lf 3211569)) (node (node (lf 46732801122323) (lf 131956831289446) (lf 46732801122323) (lf 46732801122323)) (lf 69823350956087) (lf 66528037642313) (lf 3375461)) (node (lf 12819112095) (lf 127008023060679) (lf 1007715) (lf 1695879)) (node (lf 22542605918217) (lf 51132995510293) (lf 16980590828) (lf 136350717116456))) (node (node (node (lf 1368199) (lf 16107044931) (lf 1368199) (lf 1368199)) (lf 3557072917) (lf 1585320401457250336) (lf 3375425)) (node (lf 1237015) (lf 106115691372719) (lf 68726792429613) (lf 3375473)) (node (lf 53330676293649) (lf 972891882211819656) (lf 8121147495) (lf 17046757502)) (node (lf 10994520702001000833058) (lf 12618104422856248672278) (lf 1148555359906676926) (lf 102266661453876))) (node (node (node (lf 110512261177481) (lf 139651399532616) (lf 110512261177481) (lf 110512261177481)) (lf 855784546461073558) (lf 13134550210374361710628) (lf 3490121)) (node (lf 10330320810210796666888) (lf 12953567408) (lf 69826572574827) (lf 3416479)) (node (lf 6644097059) (lf 663631) (lf 16577781975) (lf 94568469331996)) (node (lf 12819243183) (lf 136903762026649) (lf 3211529) (lf 12214362166))) (node (node (node (lf 2214731785) (lf 125358687682646) (lf 2214731785) (lf 2214731785)) (lf 3959857197) (lf 1108016365720617126) (lf 3539285)) (node (lf 1286173) (lf 55531042054213) (lf 62129856946225) (lf 11274616839)) (node (lf 30239724216359) (lf 132506252353737) (lf 8389615707) (lf 138548935098396)) (node (lf 62126769446929) (lf 53332555767885) (lf 3424537) (lf 116560715481146)))) (node (node (node (node (lf 1409359877) (lf 1597519) (lf 1409359877) (lf 1409359877)) (lf 3557187619) (lf 53332690034775) (lf 3424565)) (node (node (lf 46730922074117) (lf 138554572243056) (lf 46730922074117) (lf 46730922074117)) (lf 34638576148511) (lf 108807751456828358694338600) (lf 3506533)) (node (lf 12819095703) (lf 44535120453701) (lf 811059) (lf 14362402902)) (node (lf 10920940892388331929636) (lf 12544200348022960848916) (lf 2089087) (lf 105564659515436))) (node (node (node (lf 22541129293829) (lf 16912449603) (lf 22541129293829) (lf 22541129293829)) (lf 12148162708) (lf 1013431976714764448) (lf 3506497)) (node (lf 30238650343447) (lf 140200686117023) (lf 139104127639725) (lf 3482023)) (node (lf 106113677910173) (lf 1794243) (lf 8523800663) (lf 105563317338136)) (node (lf 1417261) (lf 9076770979996205891734) (lf 3195139) (lf 13893009460))) (node (node (node (lf 900812294115631238) (lf 15034081376) (lf 900812294115631238) (lf 900812294115631238)) (lf 1107989974220062870) (lf 1876164) (lf 3244363)) (node (lf 1261025489527668744) (lf 12953452704) (lf 69826438324327) (lf 3539325)) (node (lf 55528357404707) (lf 1712335) (lf 8121139304) (lf 105563585773596)) (node (lf 12819226791) (lf 136903761928345) (lf 3244303) (lf 117659958689846))) (node (node (node (lf 5436219409) (lf 138552827412566) (lf 5436219409) (lf 5436219409)) (lf 8389091357) (lf 57731273498697) (lf 3473751)) (node (lf 990879889489084564) (lf 55531042021381) (lf 13577312605488510992432) (lf 12080701492)) (node (lf 56628540203047) (lf 8855378520966094717072) (lf 17114833147) (lf 102265856147496)) (node (lf 97318524526761) (lf 53332555702301) (lf 3178785) (lf 131953878499386)))) (node (node (node (node (lf 4630814725) (lf 14362001475) (lf 4630814725) (lf 4630814725)) (lf 3691405331) (lf 8265145767599913156766) (lf 3359031)) (node (lf 46732801122309) (lf 69823216672815) (lf 1941613) (lf 3424615)) (node (lf 53328528793625) (lf 12101424440460528091144) (lf 2023635) (lf 15435874311)) (node (lf 10920940892388331913224) (lf 119311307415701) (lf 14093884496544902529086) (lf 11543371820))) (node (node (node (lf 40134925950981) (lf 116561655005256) (lf 40134925950981) (lf 40134925950981)) (lf 34638307581975) (lf 6778806307) (lf 3195205)) (node (lf 47832447049751) (lf 140200551866543) (lf 139104396091597) (lf 3424627)) (node (lf 123705863938201) (lf 6241755205) (lf 7986667575) (lf 116558433779736)) (node (lf 129754184654988) (lf 136904298930391) (lf 3326211) (lf 125356405981236))) (node (node (node (lf 9961593105864873607174) (lf 123159530176596) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1126004372998078634) (lf 108203214782563847118798918) (lf 3342673)) (node (lf 720660063086346376) (lf 680003) (lf 140203907735783) (lf 3441023)) (node (lf 29139809902597) (lf 1712209) (lf 991336) (lf 10469629980)) (node (lf 35737416622121) (lf 6241869851) (lf 3490065) (lf 131953610063926))) (node (node (node (lf 14026940553) (lf 131956428636256) (lf 14026940553) (lf 14026940553)) (lf 4362444829) (lf 66527500755017) (lf 3277149)) (node (lf 2214846487) (lf 125908377247941) (lf 132507124990160) (lf 12885426183)) (node (lf 127005338443943) (lf 5704933395) (lf 17114816699) (lf 109962437656616)) (node (lf 132504104607919) (lf 139103053766869) (lf 3309863) (lf 13087801408)))) (node (node (node (node (lf 319495) (lf 15301640259) (lf 319495) (lf 319495)) (lf 102266796671155) (lf 53332555735073) (lf 3506487)) (node (lf 117110136348821) (lf 106115691405495) (lf 62129722662989) (lf 3228009)) (node (lf 53330676293661) (lf 119311039013001) (lf 1728691) (lf 16643981319)) (node (lf 11342758024) (lf 990909030104334484) (lf 115457101795695841518534718) (lf 125355869110316))) (node (node (node (lf 40134926082057) (lf 126457259802696) (lf 40134926082057) (lf 40134926082057)) (lf 11437512784544503578646) (lf 57731139018789) (lf 3375433)) (node (lf 819742003801809030) (lf 1581121) (lf 139104127393965) (lf 3187075)) (node (lf 123708011454617) (lf 14832738501) (lf 16712130743) (lf 131951596797976)) (node (lf 4228243495) (lf 123709622493385) (lf 3482023) (lf 138550545711156))) (node (node (node (lf 1433735) (lf 136353669906516) (lf 1433735) (lf 1433735)) (lf 4362559541) (lf 135255904018630) (lf 3391829)) (node (lf 972865490711117960) (lf 1728707) (lf 8855513644349823500462) (lf 10200743943)) (node (lf 55528894275589) (lf 53331750363153) (lf 16712122584) (lf 125354795368476)) (node (lf 62125695672361) (lf 1810525) (lf 3277079) (lf 105565599039546))) (node (node (node (lf 82814444134824463330082835) (lf 131956697071716) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8389042205) (lf 62129454227497) (lf 3440993)) (node (lf 6375596055) (lf 56630687899719) (lf 1007735) (lf 1597575)) (node (lf 1035923583082487942) (lf 14698586323) (lf 8389501021) (lf 123156577386536)) (node (lf 132504104607917) (lf 139103322218701) (lf 3457321) (lf 116561118134336))))) (node (node (node (node (node (lf 548899) (lf 138551351017536) (lf 548899) (lf 548899)) (lf 1466419) (lf 9298167940976811344076) (lf 3309873)) (node (node (lf 29139004497941) (lf 138553901154406) (lf 29139004497941) (lf 29139004497941)) (lf 69823350956079) (lf 66528037642281) (lf 3391845)) (node (lf 14966595743) (lf 7896134315035445444742) (lf 1007699) (lf 14227767303)) (node (lf 26940786663433) (lf 1531274456545771588) (lf 16980590812) (lf 138549740404776))) (node (node (node (lf 1630343) (lf 16107724912) (lf 1630343) (lf 1630343)) (lf 1387137825643986964) (lf 1585320401323032608) (lf 3408193)) (node (lf 17044108140563) (lf 106115691372703) (lf 132507057873125) (lf 3408241)) (node (lf 87045020344130017658339344) (lf 12175328519692063703106) (lf 8121147479) (lf 85772107743256)) (node (lf 102816082665643) (lf 12618104419007622332438) (lf 1148553160883421374) (lf 105565196386356))) (node (node (node (lf 110512261243017) (lf 14227767375) (lf 110512261243017) (lf 110512261243017)) (lf 1107989974220161190) (lf 13134568226422339960868) (lf 3539273)) (node (lf 1261025489527685140) (lf 12953567392) (lf 69826572574823) (lf 3441021)) (node (lf 87650737709102135901454371) (lf 647239) (lf 16577781943) (lf 98966515908636)) (node (lf 16040468655) (lf 136904298930377) (lf 3227913) (lf 13087719478))) (node (node (node (lf 3288473609) (lf 126458199326806) (lf 3288473609) (lf 3288473609)) (lf 3959857181) (lf 1108016365720617126) (lf 3359063)) (node (lf 51129237020685) (lf 46734143692805) (lf 62129856913457) (lf 11275395112)) (node (lf 56628003282983) (lf 123709085524113) (lf 8523833451) (lf 94569274638376)) (node (lf 91880723694654925561987088) (lf 68725987057749) (lf 3473689) (lf 117660227125306)))) (node (node (node (node (lf 2483101701) (lf 1695939) (lf 2483101701) (lf 2483101701)) (lf 3557187603) (lf 69825498701915) (lf 3473717)) (node (node (lf 46732801155093) (lf 138555109113976) (lf 46732801155093) (lf 46732801155093)) (lf 69823216705591) (lf 109412288176133265261609002) (lf 3539301)) (node (lf 14966579351) (lf 40136939708425) (lf 679987) (lf 15033491552)) (node (lf 89464347790445215167578120) (lf 1531274456545656852) (lf 69827243663455) (lf 11543273516))) (node (node (node (lf 40133315338245) (lf 16913031292) (lf 40133315338245) (lf 40133315338245)) (lf 12148162708) (lf 1013430876934635680) (lf 3522881)) (node (lf 47830836387863) (lf 105015911309487) (lf 139104396091621) (lf 3539313)) (node (lf 106113677910169) (lf 1925315) (lf 8523800631) (lf 10201096216)) (node (lf 97318390292621) (lf 9076798001593970114710) (lf 3227907) (lf 116560312827956))) (node (node (node (lf 95118293082253) (lf 15435874383) (lf 95118293082253) (lf 95118293082253)) (lf 9076653868811560468630) (lf 15839568068) (lf 3260747)) (node (lf 88520954929289) (lf 1597507) (lf 69826438324271) (lf 3359103)) (node (lf 55528894275619) (lf 1695943) (lf 8121139304) (lf 10469531676)) (node (lf 16040452263) (lf 8265118743802991411352) (lf 3260687) (lf 123157516910646))) (node (node (node (lf 82209907429036952849055752) (lf 139652339056726) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4362510381) (lf 57731273498665) (lf 3490135)) (node (lf 990879889489084556) (lf 97926090784102505085681668) (lf 13577312605488510795824) (lf 12214255623)) (node (lf 88859811084653856798556166) (lf 1728595) (lf 16980599019) (lf 105564391079976)) (node (lf 106114751783085) (lf 68725987057693) (lf 3391779) (lf 138550948364346)))) (node (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (lf 12282405043) (lf 1843297) (lf 3408183)) (node (lf 99516339658901) (lf 69823216672799) (lf 62129722712165) (lf 3457383)) (node (lf 53330676293663) (lf 12101532526851584983048) (lf 2023603) (lf 15436144742)) (node (lf 96768366002312) (lf 990910679573217476) (lf 14093884496544902398014) (lf 116559775957036))) (node (node (node (lf 22541666230281) (lf 117661166649416) (lf 22541666230281) (lf 22541666230281)) (lf 65425170161703) (lf 7181492323) (lf 3211591)) (node (lf 84023517438318590189256710) (lf 140200551866527) (lf 139104396091565) (lf 3539315)) (node (lf 106113677893777) (lf 7315628109) (lf 17114800375) (lf 117657945423896)) (node (lf 3288719399) (lf 136903762043081) (lf 3350935) (lf 126455917625396))) (node (node (node (lf 1187975) (lf 125358553464916) (lf 1187975) (lf 1187975)) (lf 1126004372998078618) (lf 108203214782563847118798886) (lf 3227987)) (node (lf 7969714099905612644488) (lf 811075) (lf 132507192058031) (lf 3473791)) (node (lf 55528894308389) (lf 53331750395977) (lf 16712122584) (lf 116558702215196)) (node (lf 62125695688745) (lf 14967087323) (lf 3490067) (lf 136351656640566))) (node (node (node (lf 11879587985) (lf 136354475212896) (lf 11879587985) (lf 11879587985)) (lf 8389140509) (lf 57731273269289) (lf 3318163)) (node (lf 4228128799) (lf 954875284611965122) (lf 132507124990128) (lf 12886007872)) (node (lf 127005875314855) (lf 6107619411) (lf 16846250171) (lf 11274936360)) (node (lf 106114751766697) (lf 139103053766813) (lf 3375401) (lf 109964048269376)))) (node (node (node (node (lf 581639) (lf 15302418532) (lf 581639) (lf 581639)) (lf 1482805) (lf 1585320401457348688) (lf 3522871)) (node (lf 98966516727957) (lf 106115691405487) (lf 62129722662957) (lf 3359083)) (node (lf 35736342700049) (lf 972891882211819716) (lf 137455463973042) (lf 16644104312)) (node (lf 96768366002312) (lf 990910679573102740) (lf 1148555360443678942) (lf 126455380754476))) (node (node (node (lf 79791760533807327459983364) (lf 131954818023496) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11437512780695877238806) (lf 59930162274341) (lf 3408201)) (node (lf 963857191877664902) (lf 4362592289) (lf 8855504637150434525356) (lf 3219847)) (node (lf 123708011454609) (lf 15906480325) (lf 17114783975) (lf 136349643374616)) (node (lf 7449468967) (lf 136904298930389) (lf 3514795) (lf 139650057355316))) (node (node (node (lf 1433759) (lf 138552693194836) (lf 1433759) (lf 1433759)) (lf 4362559533) (lf 135255904018598) (lf 3424597)) (node (lf 102815008792731) (lf 1613893) (lf 9372026984762365821102) (lf 10201653272)) (node (lf 88255274378863047984037892) (lf 62127843385361) (lf 2040024) (lf 126454307012636)) (node (lf 35737416572945) (lf 53332555817045) (lf 3326231) (lf 12482797626))) (node (node (node (lf 1220629) (lf 136354743648356) (lf 1220629) (lf 1220629)) (lf 8388976669) (lf 66527500738633) (lf 3490145)) (node (lf 6375858207) (lf 98530627489893313900199942) (lf 974947) (lf 13422362631)) (node (lf 1035927981531652230) (lf 1744981) (lf 1711436586065690716) (lf 125355600674856)) (node (lf 106114751733905) (lf 139103322218653) (lf 3522857) (lf 117660629778496))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422362691) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3691421747) (lf 8265136760400524181660) (lf 3375413)) (node (node (lf 46731190542357) (lf 139653412798566) (lf 46731190542357) (lf 46731190542357)) (lf 69823350956063) (lf 62129453998121) (lf 3424613)) (node (lf 10671579287) (lf 8486430125394151096454) (lf 1007667) (lf 14228185172)) (node (lf 57727112224777) (lf 1531274456545771540) (lf 139105000063196) (lf 139649252048936))) (node (node (node (lf 1122313) (lf 16643981379) (lf 1122313) (lf 1122313)) (lf 1482930) (lf 123710025212065) (lf 3440961)) (node (lf 30238247673875) (lf 140200686117047) (lf 139104396091627) (lf 3441009)) (node (lf 87046201075363972919820304) (lf 1679555) (lf 8121147447) (lf 98966247473176)) (node (lf 129205167038635) (lf 12618104422856248573974) (lf 3162371) (lf 13087703092))) (node (node (node (lf 756688309946753158) (lf 14228774996) (lf 756688309946753158) (lf 756688309946753158)) (lf 1107989974220161174) (lf 15839568068) (lf 3162443)) (node (lf 1261021641035644936) (lf 106115624206496) (lf 62129856897071) (lf 3473789)) (node (lf 29139809902627) (lf 778319) (lf 16577650871) (lf 100066027552796)) (node (lf 11745452199) (lf 123709622395033) (lf 3162383) (lf 109963377180726))) (node (node (node (lf 5435957257) (lf 131955757547606) (lf 5435957257) (lf 5435957257)) (lf 8389091381) (lf 62129454243941) (lf 3408215)) (node (lf 88521223397525) (lf 55530236715013) (lf 62129856716849) (lf 11543085063)) (node (lf 56628540153895) (lf 132505178546321) (lf 8523833435) (lf 98967321215016)) (node (lf 91882494582086001678942224) (lf 53332555767837) (lf 3490073) (lf 123157785346106)))) (node (node (node (node (lf 4630585349) (lf 14227767363) (lf 4630585349) (lf 4630585349)) (lf 3959873587) (lf 69825498701911) (lf 3506485)) (node (node (lf 46731190509573) (lf 139654889193596) (lf 46731190509573) (lf 46731190509573)) (lf 69823216705583) (lf 16040960235) (lf 3359079)) (node (lf 14966841503) (lf 44535120437257) (lf 13651140118577370775602) (lf 15301640199)) (node (lf 10920940888539839889416) (lf 121510599237829) (lf 69826438225983) (lf 13087637548))) (node (node (node (lf 22541666164741) (lf 17047249022) (lf 22541666164741) (lf 22541666164741)) (lf 1482900) (lf 6913040483) (lf 3547567)) (node (lf 47832447000599) (lf 105015911309471) (lf 132507057823949) (lf 3359091)) (node (lf 123708011454623) (lf 1053962173398220994) (lf 7986798679) (lf 13087473688)) (node (lf 96768634470540) (lf 119311441764553) (lf 3252619) (lf 117659824472116))) (node (node (node (lf 253969) (lf 16107044943) (lf 253969) (lf 253969)) (lf 1531963) (lf 1892455) (lf 3342667)) (node (lf 119307817394325) (lf 565315) (lf 69826438291503) (lf 3383707)) (node (lf 29140078370853) (lf 1827023) (lf 991350) (lf 13087506460)) (node (lf 16040583343) (lf 9150593986187843240088) (lf 3293455) (lf 125356540198966))) (node (node (node (lf 10805715085) (lf 125359358771296) (lf 10805715085) (lf 10805715085)) (lf 4362510365) (lf 62129454243913) (lf 3539287)) (node (lf 990879889489035404) (lf 97926681079912863791333380) (lf 13577312605488242360368) (lf 12214919222)) (node (lf 88859811120685952352403462) (lf 5839167571) (lf 16980599003) (lf 11274838056)) (node (lf 106114751783081) (lf 105180088500219139439820828) (lf 3178789) (lf 139650460008506)))) (node (node (node (node (lf 73735) (lf 15033172035) (lf 73735) (lf 73735)) (lf 12550840499) (lf 53332690051153) (lf 3424567)) (node (lf 117108525703317) (lf 96111964126363120197550110) (lf 68726792478821) (lf 3506535)) (node (lf 35736342732825) (lf 12101532530700077023240) (lf 2056403) (lf 16107044871)) (node (lf 11812544678) (lf 990910679573217428) (lf 14093884496544365527102) (lf 117659287601196))) (node (node (node (lf 40133852274697) (lf 123158724870216) (lf 40133852274697) (lf 40133852274697)) (lf 11437260579116744491030) (lf 6913024035) (lf 3227975)) (node (lf 84023517546408279781031942) (lf 9371810785588751483038) (lf 139104127590605) (lf 3252619)) (node (lf 123708011454621) (lf 14027432133) (lf 16712130791) (lf 125354526933016)) (node (lf 4228259887) (lf 119311441666201) (lf 3416479) (lf 131953475846196))) (node (node (node (lf 1433745) (lf 126458065109076) (lf 1433745) (lf 1433745)) (lf 1126004372998013082) (lf 108203214755541699262988326) (lf 3277139)) (node (lf 972861642219094152) (lf 1614019) (lf 140203907735727) (lf 3506559)) (node (lf 55528088969221) (lf 62128917192781) (lf 2040054) (lf 117658213859356)) (node (lf 62126769446959) (lf 16846135515) (lf 3211543) (lf 138550679928886))) (node (node (node (lf 14027071633) (lf 138553498501216) (lf 14027071633) (lf 14027071633)) (lf 3557138461) (lf 66528037642341) (lf 3375457)) (node (lf 6375612447) (lf 1026932878649893058) (lf 132507124760752) (lf 1597447)) (node (lf 127005875364007) (lf 102157552558725185994768402) (lf 16846119099) (lf 116559507521576)) (node (lf 97318390276241) (lf 139103322218709) (lf 3408169) (lf 12885549120)))) (node (node (node (node (lf 1122439) (lf 15435874371) (lf 1122439) (lf 1122439)) (lf 3557187621) (lf 12986944728738600452128) (lf 3277119)) (node (lf 116558702772373) (lf 106115691405471) (lf 68727060930637) (lf 3211631)) (node (lf 53328528744465) (lf 936859236700815496) (lf 2023543) (lf 16912449543)) (node (lf 11812544648) (lf 1761367) (lf 1148555360443678910) (lf 131952938975276))) (node (node (node (lf 79791760605864921497911300) (lf 136352864600136) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11437512784544503480342) (lf 13134568226422340206660) (lf 3424585)) (node (lf 1253401) (lf 1441187619047604256) (lf 1957999) (lf 3375485)) (node (lf 8264866511433774596240) (lf 13758931085) (lf 17114783959) (lf 138548666662936)) (node (lf 7449600047) (lf 136903762026697) (lf 3547567) (lf 102266795671606))) (node (node (node (lf 927837191354318982) (lf 139652204838996) (lf 927837191354318982) (lf 927837191354318982)) (lf 4362559517) (lf 130857387475110) (lf 3473749)) (node (lf 120409073885339) (lf 46734412161093) (lf 9372022478413690945710) (lf 10469212167)) (node (lf 1368103) (lf 62128917192721) (lf 2056315) (lf 131951865233436)) (node (lf 62126769446953) (lf 68725987057755) (lf 3375385) (lf 13087752250))) (node (node (node (lf 29138736029715) (lf 138553766936676) (lf 29138736029715) (lf 29138736029715)) (lf 1564735) (lf 66527500738601) (lf 3514795)) (node (lf 10805829787) (lf 98531217785703672605851654) (lf 974931) (lf 13422878792)) (node (lf 1384489) (lf 51132995625029) (lf 139105067180253) (lf 126455112319016)) (node (lf 132504104607913) (lf 139103053717709) (lf 3195179) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22460b584c708a9 0x59c22a850b0471 0x171c35d86009127 0x225602981e70c03) (w 0x16ca44bc6c30c11 0x182a2d9c0070b6a 0x1adc325460b8b72 0x226600383250b5a)) (q (w 0x196a44dc4ad0891 0x16fc316489d8d86 0x9c0e881988c5b 0x227e35586888333) (w 0x16b600385af0b59 0x14c2d586bd0b91 0x1ae431345af800e 0x1bfc40480089143))) (q (q (w 0x202636786128dff 0x1b3c34748a38c46 0x1b02453c683114b 0x16f433048a98d86) (w 0x22b629a85569157 0x65a258c4b10891 0x16d42e848af82be 0x174631c85b580a6)) (q (w 0x6ca458c099045d 0x26c11648b3809a 0x171c35d85c0916b 0x143a2e0c053007e) (w 0x22ac30746af8d5e 0x22e636185e0916f 0xde41d448bb8c12 0x18462df8610917b)))) (q (q (q (w 0x19a245fc6cf0c45 0x230e36988c18d72 0x185a462c17508c1 0x231e36986178d72) (w 0x1082464c4090b21 0x15c428e48cb881e 0x233e10a8246919b 0x1b4a468c215044d)) (q (w 0x1b32469c6930d72 0x46c21048d58d9e 0x16fc30e48d787ce 0x236629c855a8c3b) (w 0x156a349c6b90d25 0x22fc36648db8a76 0x22fe46a86a28d9b 0xeaa46ec48f08b5))) (q (q (w 0x1b0c33c48df86f2 0x19f2360c6c111c3 0x238e315867d8cfe 0x1612472c5370aad) (w 0xfe41cb48e78802 0x23ae29b855491d3 0x155a476c2150455 0x1af432448ef8a2a)) (q (w 0x23c602983250b92 0x184e30986cf0bbd 0xa342ca48f3818a 0x23de36786a291eb) (w 0x23e629c83b10ab1 0x8f447dc8090be9 0x23fe46a867691fb 0x1bfc1e583b710d1))))) (q (q (q (q (w 0x2641e080d69203 0x16e432e838c8133 0xf1c09d80d89207 0x1f7c37880088277) (w 0x1a1e35c86868fbf 0xf2c1e0854f10b5 0x1c1c423805e920b 0x241e1e2855c908f)) (q (w 0x1572484c4690a99 0x85c113490b8796 0x1dc43728008921b 0x243e0fa81948ee3) (w 0x160a2ffc6bd0bfd 0x244e2b889118972 0x1094470c8e10cb5 0x1c744148008922b))) (q (q (w 0x1c6441280089053 0x20961f3838c8e33 0x2248bc30308c1 0x246637a87f38fe6) (w 0x19ea48dc36f0711 0xf9c48a45b98b72 0x12d42c14825904a 0x247e16b844a923b)) (q (w 0x1a12490c5250a9d 0x248e35286858d86 0x1e3e374878f0011 0x1832492c1ef00bd) (w 0x5c40ce49278b76 0x66e011819a9253 0x17a495c2a30485 0x92a0e1c1c30206)))) (q (q (q (w 0x24ac151824b8a2a 0x1aac32f492b82e2 0xa7c02f492d8d12 0xb5c16c8320853f) (w 0x15042cf492f8012 0x81c1124931854e 0x24d62b882549267 0x1b7636e872f0011)) (q (w 0x108a397c6ab0d8d 0xefc2ae49378cf2 0x24ee28882549273 0x206248fc91f0011) (w 0x24f60048811104a 0x1e9c004493f878e 0x214c48d88608f4f 0x167a4a0c3c7076e))) (q (q (w 0xf242ae494389a6 0xcf419d8580928b 0x251e25a85888677 0x3624a4c5270a99) (w 0x672099c3c70266 0x1c1c00441f183e2 0x253645b83889297 0x91a4a7c1310ff5)) (q (w 0x23dc34749518536 0xaa4155805e8d1f 0x149c2a748f7858a 0x2556370800892a7) (w 0x1e9a4abc3fd0b09 0x1d3c4aa47a78dd6 0x36404b894e92ab 0x1494428494f81ae)))))) (q (q (q (q (q (w 0x24161e083b7120a 0x4ee3a5813b0eb1 0x7d402f82a50581 0x212c38681311256) (w 0x4cc3ff87cd0f32 0x20444a5413b8276 0x25544a783c11023 0x103c47b87bc9097)) (q (w 0x19e437587ab0846 0x223d5c65b0b6e 0x2064004474f8e9e 0x25c06a48198e1a) (w 0x4c406940d58782 0x253e48588289297 0x1e9a4acc02d0dfe 0x16524adc95504de))) (q (q (w 0xf0449e495d881e 0xa7a49ec92f078e 0x19c49e429f853a 0x9c007800b00c6) (w 0x243e48786e8927b 0x24f401186f504ee 0x25543d3802712b6 0xe2427f854e927b)) (q (w 0x14042a74905920a 0x19842de860f044a 0x2416497890512b7 0x151c29f82b904a9) (w 0x1c2c1b683ab0a2a 0x164012891b0712 0x39c383895b00b6 0x39e06c80d7012e)))) (q (q (q (w 0xedc15cc9210e15 0x1c84378857101ce 0xaec138825b120a 0x10041bc839681cf) (w 0x1f163e280088a7f 0x3405180e70f4d 0x24f4013800f0016 0x7ac49440e792b2)) (q (w 0x2416013892e83d7 0x16de20785b7126d 0x23dc48d87ef0cb6 0x1f963f387e30fca) (w 0xb12494c1310fe5 0x20340044937853e 0x24de3f98937101b 0xace15982b500bd))) (q (q (w 0x1f0215ac929126d 0x16f4307893303d6 0x246c13186610f16 0x1fec3fe87db00be) (w 0x4a609881290ff2 0x7ae33186111265 0x4ee1e089410276 0x23dc32d85b7105d)) (q (w 0x4ec00488151236 0x1fcc07187e504c6 0x18c03380a30252 0xf1c1e083b700c2) (w 0x3c005800d120a 0x212c15a880d004e 0x9c03080a301c6 0x8c131890e8253))))) (q (q (q (q (w 0xa6c10c82428277 0x24cc377813b0de2 0x246c33085bd0c1e 0x36438383b70e16) (w 0x8c37a813101aa 0x2c00780270252 0x246a094c0a3001a 0x1eb41db87af0f56)) (q (w 0x4c43d880d501b2 0x39c09487a50266 0x2c0078027127a 0x28c033806300c2) (w 0x241206ac02d0dfe 0x1d3a073c0270336 0x18c005800f127e 0x28c06a809900ce))) (q (q (w 0x1c32094c0e7004e 0x4a43708707104a 0x2c00780e7078e 0x35404c806700c6) (w 0x2052005c0270146 0x35c1db80091242 0x35c1db82b9012a 0x28c013800b012a)) (q (w 0xb437f80d512b2 0xb615682528017 0x2e014800b0db9 0x8b2014c6490649) (w 0xc0c1d64099813e 0x35626284e8813f 0x2e015800b0ee1 0x952016c1a50059)))) (q (q (q (w 0xb402f80dd055e 0x14b4146823a805b 0x4a635c865c81cf 0x7140ce41338d8a) (w 0x12242a9413b839a 0x14042838594855f 0x166427d8596856b 0x13ee1b783a28573)) (q (w 0x165e0328063057d 0xa0c26284711125 0xd7c27845998a5a 0x1af42d545b783c6) (w 0x197621784408b7b 0x1986262840f0571 0x16a62d486470649 0x191e03a81c500bd))) (q (q (w 0x17a2a6c5210a99 0x250a370c20303e6 0x1140cf46f58ad6 0x1c36181845a8e0f) (w 0x153a252c4a5088d 0x12a4224474f8a42 0xdee1bd839a8f17 0x187a3d5c07500bd)) (q (w 0x9523f2c5cd0d42 0x19923f9c2190536 0xef41ce46658d9e 0xfcc1bd47f987ee) (w 0x59c23a818e86f7 0x11b40b3818a904b 0x6400d823c9097 0x14c40b3823891ef))))))) (q (q (q (q (q (q (w 0x243e2a18916920b 0x245e2438359062d 0x222f3c67f0bcd 0x8e2417c82f0e46) (w 0x1932144c1630512 0x19cc2d8c3250b62 0x12de25b84488c9b 0x652339c4bb0b11)) (q (w 0x15ac41740cd819a 0x24a604683889243 0x46449bc03b0195 0x24fe171838c927b) (w 0x155248dc2e31235 0x14241c44941876a 0xf9c49f49438886 0x3124adc09112b3))) (q (q (w 0x11e4222495f8242 0x1064062496185c6 0x25961e5855a92c7 0x17da4b3c42f087d) (w 0x22e432d49698d0a 0x17ec35585e492d7 0x192c192496d8196 0x25be1ac84248c97)) (q (w 0xafc4b8c8a10c7d 0x25ce1ac81210632 0x64c15f88a10bf1 0x17e635c85f89143) (w 0x9124bac5110aad 0x16ec2fd497782ea 0x25e621784528b77 0x1724029497b85f6)))) (q (q (q (w 0x16fe2df85e88b93 0x1a222f1c6b90bc5 0xe4c22545e98e5e 0x1cbe08c84248d13) (w 0x14a4bec5e9087d 0x17a300c1e50c02 0x115a4bfc1f903da 0x14cc11d498185f6)) (q (w 0xecc2ac4983815e 0x17ee49385fa930b 0x249e112850d070d 0x259a304c6090cb6) (w 0x554499465b85c6 0x2ac05385ae92cf 0x26262828386930f 0x32a4c5c3e5070d))) (q (q (w 0x146c116498d811a 0x26461ad8316931f 0x11024c9c2070479 0x10bc236884b12d2) (w 0x32c45c8608932b 0x64a304c08d07ca 0x8b245cc15508f6 0x193c1924997842e)) (q (w 0x184e30980c88c9f 0x155a4ccc1f50585 0x14cc3ec499b8a76 0x12cc2c047d990da) (w 0x16e62dc86688967 0x199431d46698842 0x116a4cec3110742 0x17124cfc53d09a6))))) (q (q (q (q (w 0x11dc2a545c58d6e 0x268e0da82389343 0x169e35d85a7000d 0xe824d2c5610b29) (w 0x6721bac3750816 0x80610089a78086 0x243a378c6f100bd 0xd6427849a982ea)) (q (w 0x205640a80089357 0x168a4d6c36f0749 0x24922d1c5a50a22 0xa8c02f45a583fa) (w 0x150c3864925854a 0x232625f88c88e1b 0x224d7c4bf08b5 0x1bbc3e248219042))) (q (q (w 0x26c61b783868f8b 0xe0628483810885 0x17ee11285fb0315 0x952195c32b0011) (w 0x24121ebc3d707b2 0x146412843d9840e 0x1a842e6425184ae 0x17363f2805284af)) (q (w 0xa660ea81e10532 0x1d22350c2230325 0x117a3a4c27b04ce 0x17aa3f2c15f097e) (w 0x4942e3c5c70d76 0xc2c1d0412580a6 0x171c029430b883a 0xe061c083848b8f)))) (q (q (q (w 0x20ba2f5c9530f89 0x11f42a846bb8542 0x26d60aa887a9367 0x94a4dbc4850aa5) (w 0x69e10c8575034e 0x167a378c7e10de1 0x150412647e18ae6 0x26e601080230e46)) (q (w 0x91a4ddc5190b41 0xea205cc5470172 0x1af434f49bd8812 0xc9619284d10c92) (w 0x1aba268c57504a5 0x142c11245758d9e 0x70e03a81c28c93 0x1a7e23f848510f5))) (q (q (w 0x1a357c167031d 0x173414b45ab8b56 0x13ac07e81e10b9b 0x164c27581d50b22) (w 0x1c2de85d6937f 0x95e12b8052800f 0x2bc1d145bd8bb6 0x207400449c186de)) (q (w 0x270e2178454903b 0xb6418349c5898a 0x137e1a884de860f 0x104a182c2d90609) (w 0xd4426e434f869e 0xbde16b82f68827 0x5e226ec02302f9 0xd4426d41798046)))))) (q (q (q (q (q (w 0x5ee011817a89b7 0x2ea0bec1c702f9 0x8405e40bb8042 0xda61a58368817b) (w 0x1221a5c34b06d5 0x7c0234049803e 0x12e00f804a808f 0x191a17ac2d705e9)) (q (w 0x14ec467435186a2 0x2d600c80b486d7 0xbf205bc019016d 0x7417f42fd803a) (w 0xc0600e830085ff 0xfa01ec0170079 0xb3c176403f802e 0xbbe16782ee85db))) (q (q (w 0xdda1b0c34306c1 0x6c0b6437785a6 0x5be00d816e82db 0x2242073c20f01cd) (w 0x148c48446478a62 0x170600b85c09123 0xb2192c3490649 0x644c3402d8432)) (q (w 0xa660ef8298919f 0x14a2e5c5cb00a5 0x174c03640538b9e 0x1ee2ea807a80db) (w 0xdda0a2c5ed0289 0x19541bb45cf8cae 0x123634e848c86ef 0x143a2e9c6b10a1d)))) (q (q (q (w 0x1ad428745d58d66 0x1236367848c8a1f 0x1a522f6c6ab0c81 0x1aac35446418d56) (w 0x190e33f86428cab 0x1b232bc67f0cd9 0x19fc03d406d8cfe 0x516361814480f7)) (q (w 0x18fa2e9c6c30ba5 0x1ae42ea463f8d72 0x17f631785fc8bab 0x16aa317c6bd0c65) (w 0x1af401445ab8d7a 0x18ce35b86368053 0x1a6a2ecc6b70bb1 0x1adc1bb46378d6e))) (q (q (w 0x14e33a805286ef 0x222eec6210bb9 0xc9c00442d785ae 0xb6e16d8008864f) (w 0x22196c32d0011 0xb6400442cd859a 0x188637b800885b3 0x22336c80b0011)) (q (w 0x1bec1974009905a 0xbf616882fc865f 0xc0217fc2d105fd 0xd1417e430185a2) (w 0xbfe1a282fe85fb 0x2032180c3450601 0xd3418346758e06 0xc161a68304860f))))) (q (q (q (q (w 0xb320bec02302f9 0x9416c42cd8df2 0xd3600a862085b3 0xcba310c7010cd9) (w 0x1c4440e432f8e06 0x19fe38a88208cdb 0x2234ac70b1029 0x14cc4e040098e42)) (q (w 0x1a762a288c48d37 0xe6a354c67500bd 0x81c11c46ab85ae 0x1ace103823a8d63) (w 0x94235ac51b0735 0x1ade14f805f01ba 0x1ada35cc5151275 0x16b235bc1ed03f2))) (q (q (w 0x185235ec20b041a 0x7d416046c3912e 0x1dd43b785ae8d9f 0x1bee29682388def) (w 0x219219ec33d05e9 0x1102381c5370a72 0x1744180470b8926 0x17e43534711868a)) (q (w 0x584467476f89e2 0xec48b477582c6 0x203612f89549017 0x20562c984bf08b9) (w 0x20763ef825d0f1d 0x1792410c35711e1 0x121c4b9482d8bda 0x215a48bc03b03be)))) (q (q (q (w 0x96c3ef493b91ca 0x8e4463859292e7 0x261e29681630992 0x19124e0c82d0195) (w 0x146411649c78bfa 0x272e1b983869393 0x1e3a4e6c5390aad 0xbc0c749cf84c6)) (q (w 0x31401a88ce93a3 0x121c0c949d38196 0x47c06549d58076 0x104447849d7806a) (w 0x1b0c11249d9881a 0x276e29c89848d87 0x250e24082e31285 0x258e34d8963070d))) (q (q (w 0x258a4eec42f08ad 0x183c33285e71156 0x258e057836f0c0e 0x14c40b3846d13b9) (w 0x14a4262859293bb 0x2576295895c93bf 0xa24f0c2db0a39 0x12fc27549e38986)) (q (w 0xf8c32749e58926 0xb8c22149e787ba 0x164446183a093d3 0x20c049889893d7) (w 0x116c0e6817893db 0x11840e6841293df 0x25743e541cd88b6 0x27c609088188827)))))))) (q (q (q (q (q (q (q (w 0x25724f9c56913bd 0xf9c1c349f58ad2 0x1a1422049f7810e 0x27ee33285de93f3) (w 0x25024fbc89d13ed 0x45c3ac49fd8a72 0x42c05e49ff8242 0x1102500c2450492)) (q (w 0xa044ae4a0382a2 0x23443d34a058ad2 0x282646887c4940f 0x19461b085a90ca1) (w 0x282e217846d0881 0x172a4b6c96d1171 0x2da143c285050e 0x19043064a0d8822))) (q (q (w 0x188c46a82b8941f 0x164417c89ae9423 0x5c06349af8742 0x12d438c4a138032) (w 0xb14152897e942b 0x14344944a178596 0x1a2c30888ab044a 0x161a50cc4430d1a)) (q (w 0x165250dc56d0952 0xf741c342918522 0x10c42204a1d86e2 0x139c15c4a1f892a) (w 0x14a42c84a218846 0xa943704a23898a 0x1b543208452944b 0xa3c2648592944f)))) (q (q (q (w 0xd5c4f1428f8ad2 0xa424f1c4f109d6 0x15d2148c5690822 0x1642514c2d305aa) (w 0x49a515c349068e 0x3dc2ca41278b8e 0x1c05b40f781ea 0x2da003c36f06e6)) (q (w 0x96c3d345c7881e 0x28be25c8586945b 0x28c616982cf0711 0xe22519c5ab0be1) (w 0x107251ac3870666 0x108a51bc35707c6 0x21ea51cc343068e 0xf742104a3b8972))) (q (q (w 0x28a410787c2947b 0x62c0068190947f 0x278c1af85c89483 0x52422049e389e2) (w 0xa5414985c89487 0x291e13f859e948b 0x29263cf84ad0f35 0x1c6251dc4b51475)) (q (w 0x1624525c66d095a 0x16062568580949b 0x16cc1b980810711 0x126c24a843d0c9e) (w 0x5be0b78190949f 0x29460c981410321 0x294e11c87750475 0x28961658a250589))))) (q (q (q (q (w 0x27a52ac4c108a5 0x28c4478409f8a86 0x10cc5214a579426 0xd0c1a484e89487) (w 0xd0c1a3841c94b3 0x127e24f857c94b7 0x25fa1f7c64d07dd 0x7a2326c2c10172)) (q (w 0x2dc06441e98c0a 0x295e3108a5694bb 0x297e32584330b59 0xa22530c50908ad) (w 0x6e41924289841e 0x3cc07d842094c7 0x299e1b9838894cb 0x267a481c9030d89))) (q (q (w 0x231c4f94a6985b2 0x29ae107828d120a 0x83c4fa88c71305 0x240c2be48c7851a) (w 0x22fc277490387ca 0x29be32b861a94db 0x27be29b89ef08c1 0xf32501c4a31405)) (q (w 0xb7c4784a718a72 0x23b2539c38d143a 0x26ba53ac0cb00fa 0x26be295866511aa) (w 0x29de295840f0b21 0x8e253cc5e30cf5 0x59c22a84bf148e 0x22fc2744a478a62)))) (q (q (q (w 0x1a6a53ec59114f7 0x14341d046698cd2 0x1a5c30e8657120a 0x14c40b384570d32) (w 0x241453783a094ff 0x11d453f850b0a12 0x18bc2e14a7f8a62 0x84c2d5462f85da)) (q (w 0x2a42d74a818422 0x141c2c940a9815a 0x2a1617b83949507 0x1164543c6410c31) (w 0xbf2544c167120a 0x115422981650ba2 0x28660aa8a188ba3 0x2a2e17e86330c95))) (q (q (w 0x14244a6c94d0449 0x28660aa8a190a16 0x25324a8c21912a1 0x8924a6c00d001e) (w 0x71c0d44a8d82b6 0x24fc49684448353 0x22f20e3c2e30902 0x18a245ec5390762)) (q (w 0x9843ef4a8f8caa 0x237646e84489523 0x161219dc33b05ed 0x195c34b4a9387ee) (w 0x29fe17d8a7e952b 0x147254bc1190189 0x31254cc5350ad6 0x108a54dc3a313f6)))))) (q (q (q (q (q (w 0x19ec27782bf0b1e 0x17942f186550c4e 0xec1ac84870196 0x3122c7c12103be) (w 0x23450c496b92d6 0x24b649683849433 0x2a76046896312cd 0xe1c1d0889d0ccd)) (q (w 0x2a861f38a9f86de 0x4d4551c1fd0595 0xe842828a76954b 0x1a5c34986570da6) (w 0x60c22b469388a6 0x17b43208443062a 0x2a9e333866b0d0a 0xafa347c68f08a5))) (q (q (w 0x22741c34aa98242 0x2ab61df85549557 0xfcc2c24aaf8a6e 0x12742754ab18ade) (w 0xd6424384ee9567 0x238e47182be956b 0x2a9a347c68f09dd 0x27b2553c46b085e)) (q (w 0xe9a4f6c3dd07c6 0x1b345544ab785f2 0xe8c282895c8d9b 0x282e0aa8a0a9573) (w 0x137a55dc0851279 0xcdc27c84f3038a 0x14341d141c5888e 0x2082279c0af1306)))) (q (q (q (w 0x159c2c8482186be 0x1c441708310957b 0x23c255fc40f13b2 0x15944ec4ac18ace) (w 0x2b0e26289df0572 0x2b1614281d7057d 0x2b02563c36f0741 0x23841c24ac18aca)) (q (w 0xf8c16f8a371593 0x75c53682b8946f 0x13b2142c2850992 0xafa276c2bf151e) (w 0x235431682b909ca 0x732272c6770d02 0x2384210478b8f16 0x195c3698ab891c3))) (q (q (w 0x1072536c61b0c2e 0x23c44f18821066a 0x48c26484c30ace 0xafc15c895d022a) (w 0x189c33d86a70da6 0x20842b2859293c7 0x43405d44e789ce 0xae445f8ab4821b)) (q (w 0xeac08683a8917f 0x23ce47986b2821b 0xbd255cc3590845 0x25fc16144b7896e) (w 0x2a5654a83a69597 0x25ea4ddc9bb048d 0x27124bdc52b098a 0x13144bc49c588ce))))) (q (q (q (q (w 0xe824bcc4670a52 0x1b0420e4acd8b72 0xc2c1c246c18afa 0x2aac33c430b8cfa) (w 0xd6423780d49557 0x132426188f0959f 0x2b4e16e839a95a3 0x123256ac20d0b55)) (q (w 0x5540c541a38346 0x1f406d448d88f6 0x2b5e1718a1881b7 0x2b2a56cc5030af9) (w 0x2b2e09a812b124a 0x26ee08081051375 0x197624c81550cb9 0x107256dc6410cbd))) (q (q (w 0xee42ae4acd959a 0x9fc08882c095bb 0x2094186845695bf 0x8f2570c53102ce) (w 0x22c2d54ae39502 0x2b9e0638ae58102 0x23a2574c53708c1 0xbec4d64aeb8136)) (q (w 0x432576c531015e 0xde4577c3b10a72 0x165447f842095e3 0x3242df86d895e7) (w 0x172257ac12112ba 0x142c22b4af79502 0x19ac30e8641047a 0x115a57cc5310cde)))) (q (q (q (w 0x1434284823d150e 0x2bc17d8af9074a 0xbe41d54afb8a62 0x229411e84570146) (w 0x60c0634afd9012 0x58c0b085ae95ff 0xde41d883969603 0x2c1653083a09607)) (q (w 0x2c1e03380630845 0xb1416189bb06a1 0x13c24ddc2a70a82 0x17a584c06500ce) (w 0x1112585c1350256 0x5342d64b0d82aa 0x1bd629e86f4961f 0x2c460dc81b508a9))) (q (q (w 0xbb62d3863105d9 0x107252fc43114bd 0x10342104b1386b2 0xdc41c443e187c2) (w 0x10fa527c43d149e 0x89258ac3890a12 0x2c5e0aa820d00fe 0x278257fcaff0479)) (q (w 0x1eaa10dc32f0436 0x14244f540ff81fe 0x14ac20786930a06 0x14142c8469385f6) (w 0x90e12582428f57 0x92e29b88dd0399 0x231246ecac90839 0x21439948c585b2))))))) (q (q (q (q (q (q (w 0x120456b49eb8122 0x12e02580d89593 0xc604480310195 0xe2a083c1070179) (w 0x115256bc2d3059e 0x90258cc42f08ce 0x2c62120c20f051a 0x14a426286bf114a)) (q (w 0x14a44e24b1b8afa 0x12642b08b1a963b 0x2aae55584209637 0x2c7e21784670881) (w 0x1724590c4110b29 0x2c7a591c52d148a 0x135c2cf4b258932 0xa6c16144d78552))) (q (q (w 0x7c011819c964f 0x2cae16b83949653 0x2a42596c3db0b09 0xf9c5554b2f921a) (w 0x23241d44aab8236 0xc7a464c3030e1a 0xe92598c353004e 0x41c1234b3394c2)) (q (w 0x840118248966b 0x2bc54a8452966f 0x1a4254ac53105f6 0x6840a58457028a) (w 0x83c217853102d2 0x52e4538452828b 0xda20d0c1cb09b9 0x13d427b833900ee)))) (q (q (q (w 0x2cee2b085909673 0x2cf6124810b0489 0x103c4ae85050741 0xb841738898967f) (w 0xd6e1ad831885cf 0x26025a0c09b045d 0x1f7a4c0c46b085e 0x2d161138b43842e)) (q (w 0xf9c48a808712b1 0xe4c19e49158232 0x1574117844b0892 0x11bc2628692867b) (w 0xb140f78b0a8727 0x127458f46938586 0x146c1d4495982b2 0x2d1e2b487de8a37))) (q (q (w 0x2cd610c8b350fe5 0x11325a4c40f1571 0xab412244b7896e 0x17a156c21902e2) (w 0xc1202fc9250172 0xe4c34a40b9804a 0xa6c2b88b34860b 0x293e0a68a4e966b)) (q (w 0x130c264811f157d 0x195433e84e9084a 0x1b1c36484110c7e 0x12642be86c10d8a) (w 0x18fe23c83590ac2 0x1b06207840d1515 0x41a545c8c314ed 0x29ec15c45478a8e))))) (q (q (q (q (w 0xa6c10c8244957f 0x216c1bc88689697 0x2d3e31382be969b 0x2d4641c839310c5) (w 0x2d4e3d483930f5d 0x2bea5aac535105d 0xcc2d74afb88ea 0x2bee0b38afa8b5f)) (q (w 0x18641d2864114c1 0x2a5a530c23d15f2 0x12ac2c14af9815e 0x2d66341844296af) (w 0x28c013807d01ad 0x22ac1d283150712 0x1a0c34586650c86 0x10bc23582e30886))) (q (q (w 0xe221d2c2fb06de 0xbec171845715b6 0x196a56dc42f06de 0x161424983db125a) (w 0x2d6e17185110b06 0x8f2287c61d0a1d 0x1b0e103808d0d86 0x2bde01a802f15ed)) (q (w 0x62e23881df0315 0x18e432782fd14a9 0x29561b883730b66 0x2922183c025060d) (w 0x25436e4a3b9476 0x2d7604d88109493 0x1c425afca150f1d 0x14dc2314711803a)))) (q (q (q (w 0x906296824088c7 0x1f7a32dc46b0cb5 0x119c4bd4b6184d2 0x1b8e37186f692f7) (w 0xbb2003c019000d 0x11c432e42ed859e 0x1b061a386c08cbb 0x253237bc34713b1)) (q (w 0x14c4544494d8126 0x2a600c80a893b3 0x13ca449c5311125 0x6c58044f38a66) (w 0x20861a188209513 0x2cfa568c34915a1 0xb3c1734b018a56 0xe9629783a485cf))) (q (q (w 0x2b8257bc01715ed 0x14cc5304ae188ea 0x23262a188c894c3 0x26fa539cad714e5) (w 0x103c4f149bf9456 0x28ae2b987de93c7 0x1a56bc5451189 0xb44360400785a6)) (q (w 0x71625781c48d83 0x1f121a1c34309cd 0x283c22b44af842a 0x10bc298816712ce) (w 0x2b8422144e788da 0x186434285bb0c82 0x14c40b3823d0c2a 0x283e0aa842f040e)))))) (q (q (q (q (q (w 0x265a570c2b51209 0x103c5794b3f80fa 0x2da5b1c3ed0236 0x13425b2c2570bb6) (w 0x7fc16544d18922 0x2da644e892696cf 0x3225b5cb430459 0x16425b6c11f006a)) (q (w 0x8b25b7c595037e 0xce427a422d8d6a 0xa74128433989ee 0x7840ea86f6853b) (w 0x20604089ca89eb 0x8924e5c08d070d 0x293e0468a8d149e 0x1e1a5b8c28d0df5))) (q (q (w 0x26423c3c7810726 0xd042c24b738072 0xf2c05c4b758b06 0x12642224b778772) (w 0x21ec240883c96f3 0x11ec243883896f7 0x104c3e64b7b96f6 0x1de43c3877e8827)) (q (w 0x260a3c3c77b0ee6 0x15844ae4b7d840e 0x1edc0ef876696ff 0x2e0e2b888e69703) (w 0x26d63c089b50f6d 0x2e1642588fb07b1 0x2e125c3c8b712cd 0xbe44de4b858506)))) (q (q (q (w 0x229446a89791446 0x2e2629d8b4a937b 0x249a5c5c52b0f5d 0x1b2c36286110252) (w 0x2e3604683e50afa 0x8de11f8501046d 0x8fe43c81550f69 0x312280c095045d)) (q (w 0x11fc3dc4b8f81f2 0x13a23d9c7b30ece 0x11e434386a706b2 0x2ab405c496192c2) (w 0xa7c3494b9191f2 0x2d444374693954a 0x14dc22d4aa590f2 0x84c053823c96a3))) (q (q (w 0x3be07789549727 0x1bee10382830df5 0x63a26ec44f09b9 0x2b7c2104b9582aa) (w 0x2dc256fc40f12ba 0x5a42d54b71841e 0x2e660b38236972f 0xf601e85c50b95)) (q (w 0x140c11283830885 0xe0e207895d056a 0x13ba2e2c2f50899 0x2cd43ef44ef951e) (w 0x31c45d8966951f 0x4ce099857c966b 0x2e6e1718499070a 0x188c404866509e5))))) (q (q (q (q (w 0x103c5554b9d9552 0x15c42c34b9f86de 0x2e8e2828a229743 0x151e12285470485) (w 0xe824e2c1671389 0x1240ca43a185f6 0x1fc04485b2832b 0x2e9e2d98638974b)) (q (w 0x13a2277c4ef057d 0x29b2491c65b1246 0xb8c4944a6d881e 0x1d845c187de9753) (w 0x9c4137825b111a 0x2eb610c82489757 0x25525d7c5710b09 0xcc42114bb18802))) (q (q (w 0x28ec2c143318842 0x1d84200888c9767 0x22ec1124bb590b6 0x1d444fe87569177) (w 0x2ee610c88cc976f 0x1d5a5ddcac910b1 0x15c45174bbd84de 0x25a64b48442977f)) (q (w 0x3125e0c47b0881 0x2eec41e4bc38222 0x22dc1124bbb90f6 0x2f1e0518950978b) (w 0x155a5e4c2670fbd 0x14845e5c8290a3e 0x22ee45d893c979b 0x1ce03980790339)))) (q (q (q (w 0x118203cc1331315 0x125447841339722 0x15c459b89e088c3 0x227c21f493d8432) (w 0xcee19d83949723 0x20ba5e7c08d12bd 0x9943ef4bcd979a 0x2f4e4ab895497a3)) (q (w 0xf5c5eac32f13c1 0x19fc16c89ee87af 0x2f66138800897af 0x2f6e3eb853310d5) (w 0x20ba5eec9ef0cfd 0x9c44004bdf8ae6 0x9b43c74be1910a 0xa7e33a829e97c7))) (q (q (w 0x1b82016c6750059 0x19d415946e18cea 0x70e33a81c28567 0x1ada492c6751249) (w 0x19d44bf46b78cea 0x285e33a8a1692ff 0x1932512c6751449 0x19d4585464d8cea)) (q (w 0x2b2e33a8aca9617 0x3fa02fc67500bd 0x19d42d240ff8cea 0x19d633a86928b4b) (w 0x20ea226c38f0899 0x1dfa349c48108da 0x1a4e349877308d6 0xcea3bfc3db0739))))))))) (q (q (q (q (q (q (q (q (w 0x14bc4364be587ee 0x4ce0ba813297cf 0x19fa443cbe7110d 0xb743bf41338266) (w 0x24443c8477f80fa 0x2b2c50b49119082 0x8401182429597 0x26ee4dd893097cf)) (q (w 0xeae01080250755 0x154a03cc3e500f1 0x9bc3ac4be988fe 0x2fb65f4887897d7) (w 0x1daa34fc69f0aa5 0x86428e4bef84b6 0xabc4204bf18ae6 0x28ec2244bf384e2))) (q (q (w 0x9b421c8553090a 0xac437a869e890b 0x149c5f487cf0fd2 0x1a7e12d8bcd1796) (w 0x121434f852317d9 0x26dc44544859796 0x2fcc4358303133e 0x148c5e6827117c2)) (q (w 0x1dc42428bcb0a4a 0x26dc5e544859232 0x117449881788a4b 0x147c38c84d709a6) (w 0xcbc16b4485890a 0x19fa179c2f309af 0x2f2c2918525090a 0xd8420e4485979a)))) (q (q (q (w 0x1496179844a86c3 0x2f34242856b0011 0x122423f88388d3f 0x1a7c1338a2a8913) (w 0x19b2242cbcd090a 0x99c3f1469f97d2 0x121624287708deb 0x20e2498c8c50f89)) (q (w 0x932241c48308ee 0x24c24cfc2b10432 0x2f2c29384850a3e 0x21ec23e883c890b) (w 0x96c3f144838906 0x9c442e45278ff6 0x1bd442e49318ff6 0x26de2b589ba8deb))) (q (q (w 0x2f2c29184850cfd 0x14a42958864890b 0x14ac3e54887910e 0x167a3ecc7d90a5a) (w 0x14b43eb49bb8ad6 0x4b43544a2b911e 0x80c27c4a3b8272 0x2f3613789549797)) (q (w 0x26de1538be7136d 0x1ef25f0c0911555 0x20d25c5c4851716 0x21425f6c8430a56) (w 0x14fa5f9c85f0a56 0x15c44f04bf58136 0x2fe626189e697ef 0x1b5c44e86570615))))) (q (q (q (q (w 0x732185c36f0da2 0xc942c84bfb8956 0x9bc3aa432596de 0x21742b08b6297fb) (w 0x21de13a887696c7 0x1e9a5ffc5710b05 0x2fbc3b34c0192e6 0x300e5ec87a697df)) (q (w 0x24fa08ac1150841 0xb8c342889d0702 0x10c421989ec8703 0x55422183811286) (w 0xe061718685113a 0x2042219c4e116bd 0xcfc17b493f812e 0xa1c0e982be85ef))) (q (q (w 0x97c5d842878b96 0x250e12f8740867f 0x6400e89ad0e11 0xb44580881293db) (w 0x2b1a580c8d50cca 0xf740144ac7881e 0x26c2198c4210662 0x22602c3e70122)) (q (w 0x11fc2a54c0784ea 0x9b413787428a97 0x1e2413987449813 0x9b43ca4c099812) (w 0x2ef65de87ae9817 0x1d863b083c30ea9 0x2a9a606c27110d5 0x24b42214aa785c6)))) (q (q (q (w 0x1152496c42f05c6 0x20a22c6c5030b1a 0x30343d74c0f8a9e 0x1aae16d86aa981b) (w 0x21ea498c9310f59 0x2d4c3db4aa5954a 0x2a860488aa096a7 0x303a608c3b90d29)) (q (w 0x103451e4c139336 0x30565d88754947b 0x1d5260bc74f1051 0x149c3d6493f927e) (w 0x1e8c50287ae8a4f 0x306625f82b88f47 0x1e7a60dc40f10c9 0x1e743cb87910726))) (q (q (w 0x2d4e5a987b48f2f 0x16c5f38bad056d 0xade010802300b2 0xe8a497c045125d) (w 0x1f448d4ba39746 0x95c0ee8a40975b 0x200e2a7880283bb 0x1efe14182810f7d)) (q (w 0x290640488d515c1 0x1e42570c74f0f05 0x110a60ec79b05c6 0x57c40a4c1f85d6) (w 0x197c2818b90902b 0x1ac43f282b89723 0x12041c086150da2 0xf941858b7e9843)))))) (q (q (q (q (q (w 0x29bc5634c23881e 0x2002537c2fb07b2 0x132c1984c2593de 0x2dcc22c8125148a) (w 0x19942f686410cee 0xbec23a8ac70cd6 0xa4c14a840f02ce 0x176c0ee85aa8663)) (q (w 0x3ec26780b50bae 0x2e6444982110426 0xa0c0b389051482 0x233205ac8a51012) (w 0x20545b841dd842e 0xcd619a84448427 0x1f7a40ac9ef10e1 0x2e9c17f48cd8ae2))) (q (q (w 0x1f4c256858285ff 0x1f1c47287d10726 0xc3435083869483 0x2b3446e85f90252) (w 0x121c0ef835913c6 0x2474517888307b6 0x1c4c40f884d0f3a 0x9b41b7840f14fe)) (q (w 0x15e447289110506 0x1e4c61046a184da 0x1e743cd878d0dce 0x1a1c1c146e7881e) (w 0x278c36888dd0c16 0xe0417181df06b2 0x103c43c823f1106 0x3084336423f86de)))) (q (q (q (w 0x29fc373891d047e 0x8fe141826d081e 0xb3c41183591339 0x77c45f438385a2) (w 0x23da389c349109e 0x8fa3c6c01914da 0x24745bd87130706 0xdbc2078a7f0dce)) (q (w 0xa0c103878d04da 0x58404182fe847f 0x12344b38ac7129a 0x17e430588c11172) (w 0x2dec0ef89e3170a 0x20e448e8155107a 0x8fc40388310f22 0x81c13686a10f1a))) (q (q (w 0x1ed211fc36f0506 0xbfe3d48a7f11ca 0x8fc1c1c57112e5 0xa0c34a840f05fe) (w 0x103c53f893a847f 0xa0c11f88511066 0x2ddc1e583b90a02 0x27bc442423f8f8a)) (q (w 0xa0c138884114de 0x1ea461187ba85ff 0x3034498828305fe 0xee43e2823f0a02) (w 0x29ba11fcb770796 0x38c47288010662 0x1fec37987f10fee 0x1e9217fc7f50ffa))))) (q (q (q (q (w 0x1f0405f82ff0a02 0xf2c609823f0772 0x8fe40c8771181e 0x145c2b782f30735) (w 0x161217fc5851436 0x154c3dc43318706 0x100417f83310f66 0x8bc11f83c3012e)) (q (w 0x2eaa17fc23f012e 0x1ee2198c3c30e9e 0xcc61e183310e9e 0x9843ef8097132d) (w 0xf0c198874f111a 0x8fe48c823f05fe 0x8da130cc130f89 0x1f5a17fc0190036))) (q (q (w 0x27bc3ae433184ea 0x1d44141840f14fe 0xf2c1dc87470eae 0xb7c531438396ee) (w 0xe1417d82df83be 0x227456382b9057e 0x159c33288d50c5a 0x19dc34086790aca)) (q (w 0x103c1b7842115e6 0x1f243e587c707ce 0x2e02350c11b0f86 0x1a52373cc09123a) (w 0x85c114807d173e 0x1f7c13785710dce 0x1b9e08d825f057e 0x239443284750169)))) (q (q (q (w 0x235c20788351472 0x2c042fc867d05fe 0x188c313862b1012 0x2d608d80bf0dce) (w 0x103c53f89ef10ad 0x1a8405a88511066 0x8a45d687ce816b 0x1e8444e82171482)) (q (w 0xdbc46b8be10cf2 0x1f2c3e38571081e 0x2d414187bf0f92 0x2ddc1e583b90706) (w 0x1d441418c22816b 0x1d1c3b087630eae 0xafc16f838485ff 0x2354316889d0572))) (q (q (w 0x1a0433c85650ace 0x235c53f8af30cee 0x21ac420840f06de 0x46c1f382751056) (w 0x9d45b1885084eb 0xbfc19882830d42 0x15241dc83cb016a 0x2d611f8c13182e)) (q (w 0x1d9c12f890d0ed5 0x2cfc3ef427584de 0x1d0216fc5691556 0x2d611f80b504ea) (w 0x1fec55082fb1849 0x24343ed42758fea 0xcc21c1c28d0663 0x103c1f3830b13ea))))))) (q (q (q (q (q (q (w 0x103c13a87a50706 0xf2c5bb87fd0fea 0x1fec3a588030772 0x8fc60980b50f82) (w 0x2d42a78874816b 0xc2e44d887284eb 0xc2c535890d0fcd 0x187410289048617)) (q (w 0x260403e86990452 0x11d4185886f15b6 0xee4430828302ce 0x2fda185c3cb106e) (w 0xc2c40a4331842e 0x214c13787b10ef6 0x9d443b87cd16ee 0x304c05a87ff0eb2))) (q (q (w 0x153c41f40b5847e 0x77c4718ab8847f 0x8fc157882884eb 0x2b8405a83c30782) (w 0x260205ac0b50786 0x145428d423f82ce 0x19e0338424855f 0x79a185c157183d)) (q (w 0x1ac02983430c0a 0xe0e0b389c283cf 0xae228dc78d0e11 0xd244248ac71186) (w 0x19042cc4345868a 0xae436c86d50c3a 0x1c622ccc283098a 0x24743cd46059136)))) (q (q (q (w 0x23ac18346a190f6 0x11c42c689de860f 0x1b4c30c864102ce 0x234c449458d8c2e) (w 0x131423889df0b1a 0x185c28389048c2f 0x284415f458d8b1a 0x157230bc1df098a)) (q (w 0x42407040b5816a 0x2d605a8c0e81c3 0x2afa084ca21057d 0x2b4423c828508c2) (w 0x1b9e0af86fa88c3 0xae42ca856715a1 0x2b4456085928de7 0x2bcc28282de8e27))) (q (q (w 0x1aca08dc3e70236 0x14dc3c542df94da 0x1d8613787468e97 0x38612980e104b1) (w 0x28a212cc72105b5 0x2c4a3b5c82b0ac2 0xbec582478b881e 0x195c320878d88ea)) (q (w 0x2c323c9c6d70daa 0x126423d857d0bd2 0xa0c2c685988bd3 0xd241a382b88b1b) (w 0x20e0418a66868f 0x10921a4c0931519 0x166609182bf00d6 0xbac1a488b70719))))) (q (q (q (q (w 0x6e40f340938126 0x4520f3c2bf084a 0x2ebc3ef41158822 0x1e960a0816c8f37) (w 0xbec25f84630f39 0x199446a8ac70572 0x23943cb479d881e 0x2cb41c247b39136)) (q (w 0x1b9c3ce47b58cb2 0x1ecc60e87b51012 0x1b9e141836f0f22 0x12fc22884630cfd) (w 0x1bec56382b902be 0x2ddc404866511aa 0x12da228c283081e 0x48c23044638972))) (q (q (w 0x28dc3c58ab907ba 0x1bfc38c866d06b2 0x114433b8463059a 0x2ddc1e586e7123a) (w 0xdbc2b882070a36 0x2cc1dc840f068a 0x3044136828305be 0x305a091c7a712e6)) (q (w 0x98460b81230aba 0xee415782268247 0x46c204840f0d2a 0x48c16c850112aa) (w 0x24641308283182e 0x14043d0411b9022 0x1ea2091c7d704e2 0x1a546118a91121a)))) (q (q (q (w 0x48c141800904e2 0xf2c1dc854905fe 0x46c0044123980e 0x48c46c42af84e2) (w 0xbfe609811b182e 0x1ea44c5804501b5 0x1b44088890d113a 0x308c5bf8af31522)) (q (w 0xbfc34a840f06de 0x304c09182610506 0xabc00483e50ac2 0x2d605a811b182e) (w 0x36e43589fd1081 0x2d640880b51231 0x96c2a78bb50f35 0x2d42bc837d04de))) (q (q (w 0x1f2c1c987c68237 0x1572091c7d10fa6 0x2d408d82618786 0x46c45887a68237) (w 0x22c43d38bd9016a 0x20bc40c8919016a 0x46e0b3818a816b 0x643828bcf0db5)) (q (w 0x2c5c05b8bce8317 0x2f3a157c6110b7e 0x249c05b860f0bce 0x176415786630102) (w 0x4542108287081e 0xcd2143c08d0242 0x24a439642af8666 0xb4e16982cf101e)))))) (q (q (q (q (q (w 0xbfe2b3840d0b29 0x2c1a19ac0b50db9 0x175c01f804f0b8e 0x24a417585ab0b86) (w 0x1434105820d1752 0x108c5638a0c809f 0x18c4177830f061a 0x3c2d585a70bae)) (q (w 0x1434105820d1252 0x17742e382b88417 0x159456089e70372 0x6e42de42ef87c6) (w 0xbbc4ae8593016e 0xbbe0a088ce816f 0xd240a081b5119d 0x82e027820a861f))) (q (q (w 0x2da1a2c1e70b25 0x4221a4c2b50822 0x178c46a86270cf6 0x268c15f41098bbe) (w 0x164c36c862d0c3a 0xf0e2b28283099a 0x8e42c984cb02d9 0xf2e2b2880911aa)) (q (w 0xd121eec5970195 0x4844e581150a0a 0x2da21a2c08d143a 0xf8c3894451912e) (w 0x12de25d858688c3 0x16cc5fc44cb8806 0x164c2088ad0899b 0x249c28382b507c6)))) (q (q (q (w 0xe1a280ca1d044a 0x32a003c115000e 0x195c33e895f0416 0xf8c36c86d70b7e) (w 0x227422882250a02 0x456090808d112e 0xafc38984111441 0x105c276420b958a)) (q (w 0x2b0c15c850d83ae 0x14343794567898a 0x1332286cad10e26 0x124c28684eb014a) (w 0x61c1ed83e31742 0x19f44af80cb000e 0x18a431585e30caa 0x54c0a38aa90c4e))) (q (q (w 0x28741a3812103be 0x5d40cb4007811a 0x2b44fe8864814b 0x424171895f1076) (w 0x14342b3841110f2 0xdb44e58929146a 0x124c25c80a50a3a 0xadc01681f71166)) (q (w 0x15c428080070ee2 0x86429d823117c6 0xd1c090825b0fbe 0x1c3a056c08d143a) (w 0x118c1ac831305c6 0x17b44f689fd0dfa 0x62c2ef85e50cca 0x2b20c3c01d002e))))) (q (q (q (q (w 0x1092056c897113a 0x62e10583e306ae 0x65e3128679147a 0x2b61a38121015a) (w 0x257c510841116c9 0x19ec5638ac5057e 0x4a4332862d0b7e 0xc51886590cc6)) (q (w 0x48404680ad05a2 0xb2056c3470462 0x86429d8061166e 0x9c0cf87708417) (w 0xafc06581d103be 0x2b436c862d0b7e 0x23405a81870416 0x96c3ef857117c6))) (q (q (w 0x2b660783350242 0x1c55488a314a5 0x61e1a381df02a6 0x130c2088a730b81) (w 0x16fc2c985950196 0xe3434085050026 0xd1c0468345070e 0x2b142308121158a)) (q (w 0x23450e83470242 0xfc4f3896e8027 0x16cc46785c30786 0x32c0a0800d0b56) (w 0x20242f1867d0472 0x4c31186270c56 0x1f1447980a70156 0x2274280821f030e)))) (q (q (q (w 0x9b4090808d112e 0xd1c0908197068e 0x6040cc86e2832f 0xafc49980cb02be) (w 0x18442df8239158a 0x196433188090c5a 0x28c410388f30156 0x400180050f86)) (q (w 0x1bb2000c121011a 0x65a001c01911e6 0x23409080030002 0x10ec04185ac8003) (w 0x1af42458225029a 0x1314261864b0c6e 0x2e8424984ed09e2 0xdc00583db07c6))) (q (q (w 0x257c06589d7084a 0x195433e82d3143a 0x18ac44b889d0bc6 0xafc31286270c52) (w 0xd1c00081e306be 0x96c3ef8549016a 0x4840568003181e 0x452000c335011a)) (q (w 0x8e2002c08d1266 0x87c00687c505de 0x28e40ef8065000a 0xafc4af80cb05a6) (w 0x187444e867d158a 0x1b5c31686110b7e 0xc00086d90da2 0x48404680b5015a)))))))) (q (q (q (q (q (q (q (w 0x28545d04001866a 0x16228800387b6 0x1340fb8a150365 0x15c429d82b7005a) (w 0x20e174838c805b 0xf0c056c64b13ce 0x29c46785ad0b66 0x56c01687d311e6)) (q (w 0x287410f89b5029a 0x23410e889d000a 0x247442788230e2e 0x9b45f186050d42) (w 0x48412d87df0ae2 0x89458b8348822b 0x1bdc2ca4181811a 0x227c22085030862))) (q (q (w 0x2e8424981810c1a 0x62414383db07c6 0x60609082bf03a6 0x208c38b80030689) (w 0x247433c8625109e 0xe12d87df0ae2 0x164c20880b703cd 0x894283820d056a)) (q (w 0x60400186630c22 0x247442788230e2e 0x1f7c2b886050d42 0x257c31282bf04b6) (w 0x28f404685e10196 0xe11881210cf2 0xc05bc02d1369 0x15c4302891d043a)))) (q (q (q (w 0x2252001c25b0fbe 0x2ac11c81b5030a 0x32c00187d3040e 0x18542f082bf12be) (w 0x9b404681150c4a 0x2f8c48e884f0e2e 0x48412d87df0ae2 0x19ec4f385988007)) (q (w 0x32c2ef85e30796 0x45602881210b2e 0x45431183cb0159 0x16b42d985ab0be2) (w 0xb43e988f3014e 0x26d40aa814d02b6 0x22740028a1d043e 0x208c38b808d043a))) (q (q (w 0x1814350891d109e 0x1f7c2b8826d17c6 0xc028812104b6 0x18942f083dc800b) (w 0x4840468003000a 0x2e840c4870a8007 0x8941ed850b009e 0x1a1444e808d08a2)) (q (w 0x1c5c10e8231016e 0x1814350891d1046 0xc3c49940058ae2 0x143e982070472) (w 0xafc4af80cb0b2e 0x18442df861d0cfa 0x1b6436886d70c5a 0x213c30286a10006))))) (q (q (q (q (w 0x2f8c48e80011046 0x96c3ef8571011a 0x9b460783350242 0x11bc0eb84ee8003) (w 0x104451a88f106b2 0xae42828565176e 0x1d7426289df0cc2 0x1404003874115ae)) (q (w 0x1b7c090825b0fbe 0x225c3af874d0ea6 0x8c4046889d143a 0xdc2078bb68007) (w 0x178c33e80cb0846 0xd7c15f86270c56 0x484046800303c6 0x20c0ae40038ebe))) (q (q (w 0xf0c2f7864b13ce 0x16b42d988cf0b4e 0x8e40658141001a 0x188c31388090bc6) (w 0x81c50e81870026 0x48447980ab014e 0x17c41e54005811a 0xf8c2d685ab0c96)) (q (w 0x275c21281410016 0x178c33e82390196 0x188c313862b1012 0x1440f1835f057e) (w 0x23cc0538933000a 0x28740018747040e 0x1b7c0468897113a 0x24743af874d0ea6)))) (q (q (q (w 0x96c3ef85710e86 0x78c0c540038242 0x189433c82bf147a 0x1d343a986df0006) (w 0x15c43a1891d0ebe 0xe090825b0fbe 0x32c01381d1033d 0x16fc15f81df0e82)) (q (w 0x1d7c00186d90c5a 0x9b40008743123a 0x1f7c2b8808d04de 0x303c19a812104b6) (w 0x95406f8bd48003 0x132c29d8219034e 0x1e3c3e280038ae2 0x413f8283000b))) (q (q (w 0x2554607825b0fbe 0x204440c826d04de 0x1e05782de8003 0x15d2000c00117b1) (w 0x322005c6bd06ee 0x448c4013960e 0xb60dd84548003 0x16d437b865306c1)) (q (w 0x17340f58a1c809f 0x19c304405191e2 0xf942288679023e 0x43d34067811a) (w 0x2de258878e815b 0x4562b88a4b0b05 0x2d3a0aec9c90b09 0xa0c50441818bc6)))))) (q (q (q (q (q (w 0x5d60ba867e830f 0x31a0c4c3591229 0xad20c5c9ad13f6 0x2cbc3d341979186) (w 0x74e47f8ab88333 0x303c0ebc8ef044d 0xaec1be80ac83cf 0x84a056c1e70b16)) (q (w 0x25da0f3c80911aa 0x11ac56d41eb8a8a 0x1aa40e784f683ef 0x8361b783a08417) (w 0x137a109c69d0cfd 0x87e27b84f9094e 0x10fa12ac2710f4d 0x1172143c2cf05aa))) (q (q (w 0x5ba15ac44913ca 0x2bec3e7416f94a2 0x71619481c4856f 0x1d14169c3fd175d) (w 0x2b44a286dc85bf 0x2554139878e85df 0x23341378bd2861f 0xfec339431384b6)) (q (w 0x85c1698098866b 0xd165af85888133 0xcd625c83350b89 0x2074187c2d3061d) (w 0x226c3364335866a 0x124410b80e08693 0x2a4400440e1897a 0xf1446d4217921a)))) (q (q (q (w 0x85e10b8c0286c3 0xb7a1bbc9071069 0x39c48d87df010e 0x19bc333861d113a) (w 0x1e843d780af15da 0x2b44ed899b03ae 0x227459689b085bf 0x45c04380c50bc2)) (q (w 0x1f1c4ab80af0ea2 0x15742ab83c50a22 0x276c16f83771336 0xb7e056821705de) (w 0xbbe47289071075 0x45c043896b1235 0x1f444ab80af0eba 0x239428887030e72))) (q (q (w 0xbbc4cd89450aae 0xb7e056821705be 0xb7a177c4b517fd 0x19b405682170626) (w 0xdde483833c85bf 0xb7e16f80ad0f4e 0xb7c0568313042d 0x19fa16fc829015b)) (q (w 0x78c15f43a18a8a 0x153c16f411d823a 0xb7e284838a83c7 0x26ea1c5c541133d) (w 0xfdc40c43c38a6a 0x25604a87a68797 0x1aca1eec4850d61 0x15045f843fb890a))))) (q (q (q (q (w 0x108e28a88c487fb 0x83222ac52f1301 0x1214361420d8a5e 0x7de29781f688bb) (w 0x2712230c475141d 0x14cc11f44638a52 0x122e2958ac6847f 0x20421c1c46d0705)) (q (w 0x121447944919706 0x12d616a8a5e8963 0xc3a25cc52f0f25 0xa4c4c3430f9226) (w 0x13b65f3864c899b 0x1e32237c46f1245 0xf0449745018a5e 0xe0624083808783))) (q (q (w 0x13a27fc4ff14a9 0x14c41c1404f94b6 0x1436294858c8707 0x24b2297c4851541) (w 0x11ac5ad453588d6 0x13fe1b784fe8a8b 0x3cc07b85070475 0x1196232867e81e7)) (q (w 0x78c2b2c52d1411 0x163624287a68acf 0x260a0f1c1e30ace 0x14b440488d51506) (w 0x1f742b48a3e8acf 0x16362c680ac8b2f 0x166600e801b08ad 0x20422d3c3bd11b5)))) (q (q (q (w 0x1b7445885ad83c6 0x10bc28789048b7b 0xf245c580b48a1f 0x144419d45c38772) (w 0x16f412a433b8a26 0x25c12c88e884ab 0x170c13783130ec6 0xaec242858b016a)) (q (w 0x16f436e85ad0f4e 0xcec2ac409784aa 0xe5205ac3f7120e 0x25c414425585e6) (w 0x162c0f18bf2812f 0x159c3f2823684b3 0x1eb2179c0af1012 0x2bc57a433b83c6))) (q (q (w 0x2d7411745678506 0x170e05688108b7b 0x25522e2c2151169 0x159c40b45c78136) (w 0x159a2ebc8130f86 0x1d1c3a887590076 0x202c4b88aa88bb3 0xc1c57845dd83be)) (q (w 0x60406443078762 0x7400b83168303 0x1e24280068bcb 0x17be3d68b8b0159) (w 0xad2302c4091179 0xec243819102be 0x79a15ac1df0a6e 0x14e446f41e78a5a))))))) (q (q (q (q (q (q (w 0x1f3457d88708c13 0x8aa312c83710c2 0xb64578422b8d12 0x13440d4824c8c63) (w 0x24d42c38253020e 0xc10c85710802 0x1e843d687450a76 0x2f32001c26d04e6)) (q (w 0x2b400187a7000a 0x61c05f858b1716 0x2ff2001c28304fe 0x162c15d800105a6) (w 0x12141898000800b 0x41e2c582bb0f4e 0xde41d584011655 0x61c47c81068353))) (q (q (w 0x1e5c3cc40038006 0x12144c28000820f 0x14e42c582bb0676 0x1eb44898c0a830f) (w 0x11342ae4253815a 0x1f7a141c4ad0b02 0x25c10b82810006 0x94c242833a8007)) (q (w 0xde429c8bb884a7 0x26605f80988503 0x215c04c83cd11d5 0x21443e4883315f6) (w 0x23443ec80ad0eee 0x1eb204cc0bf0b16 0x2645c580ad000a 0x306c13a40058b16)))) (q (q (q (w 0x1e1c312850d0242 0x2cfc2c740998b16 0x13cc2dc8ab885a7 0x1de4057840f14da) (w 0x28541e5812105a6 0x160c2c283f301c2 0x1f143ec8b8316ea 0x15c4002858b11a2)) (q (w 0x77c2078b9c81c3 0x1dcc41a883d106e 0x2a4c46887c501c2 0x602070c571000a) (w 0x1bfc01d80af03b2 0x27fc3b8869516be 0x38427084910b06 0x15c454988d10f8a))) (q (q (w 0x1ec2070c00506fa 0x9d20ecc7af1692 0x1ec4169c40f0242 0x53405443138f5e) (w 0x2a627184410746 0x15c42c2826f1761 0x1407087a70677 0x38612c85c2800b)) (q (w 0xfce12c80ad10b1 0x162c5f680ad1065 0x21441698852889b 0x9641f980ad0eee) (w 0xcdc03b834a84b3 0x1f421584290ff2 0x178c2ca80cb0812 0xafc311862711aa))))) (q (q (q (q (w 0x1d7a03bc3f7077a 0x145c57542d384be 0x1d721a5c3bd12ae 0xfce3ab874715f6) (w 0x10a6070834b1019 0x2bc08b861301cd 0x219c3e9875f0076 0x77c169442b8f02)) (q (w 0x1d5c072842489a3 0x2bc1ae806d10c2 0x175c21584130eea 0x32c53a81910022) (w 0x178c2fc867d068e 0x188c313862b11aa 0x134445082bf0302 0x4601d856913fe))) (q (q (w 0x1b604d840102b9 0x42072c20f1305 0x10a40708b7b00da 0x281409081d282bb) (w 0x1de43c0877b081e 0x17620aec42902ba 0x15a4468869504be 0x20642b386948303)) (q (w 0x60404d88ed0f8a 0x1d920c0c5690076 0x2bcc1ed894704ba 0x1dec2958121081e) (w 0x10a40ae81810ef2 0x1d420aec0e10ad2 0x74e1a5818184be 0x74c41b86cd1409)))) (q (q (q (w 0x17143a8425d83be 0x20dc463825f0f8e 0x3840ae883503a6 0x74e12d87b682bb) (w 0xc4a0aec15d1459 0x96c3d4435d84b6 0x140ae87de8853 0x160018217012e)) (q (w 0x220a0aeca930669 0x48c04c886715f6 0x162c468874b0c4a 0x134644d815d0172) (w 0x23440ef8b9d0f8d 0x20d441e8837081e 0x15c444d815d09a2 0x48e09187cc82bb))) (q (q (w 0x41c268cbb1177d 0x195406582b5010a 0x189c31485e30bf2 0xec45082bf029e) (w 0xc4c4f881df090e 0x9b45d94107861e 0x41c3db85710872 0x235460c41079136)) (q (w 0x20ec311845b056b 0x4840ef86171552 0xc4c44d883c8627 0x1c20787c70a76) (w 0x41c3d48835106e 0x2e40ae8253061e 0x116c15a8676820f 0x162c3c087871572)))))) (q (q (q (q (q (w 0x1dec20787730172 0x41c3b8415d8ef2 0x77c08b8076820f 0x15a401d842b07e6) (w 0x20f203bc58b0fb2 0x1dc3e3883b0a1a 0xcd42d3834b0e96 0x1de44d80b90b16)) (q (w 0x48a129c2590899 0x26c476874b0132 0x2e42c584870022 0x1f4a008c07704a6) (w 0x97c463875f0b8a 0x20d204cc86710e6 0x94c04c801104ba 0x149a008c89b00ee))) (q (q (w 0x162c5c580ad0576 0x15b42b7825480ef 0xef41fb8a930a2e 0x4408380770133) (w 0x74c1ae842880ef 0x4600880771136 0x2b43bb834b1285 0x57203bc7790a56)) (q (w 0x1dec3c381210a6e 0x1dc5f7409b8b16 0x226c00881070136 0x25c00281070fbe) (w 0x20ca002c003042e 0x2eec3db401183c6 0x26e4ed800480ef 0x104420685b715a1)))) (q (q (q (w 0x13bc170843d0caa 0x245c31488a104ea 0x214c554812106b2 0x77c42a8705101e) (w 0x2162083c03b03c6 0x2dec008810703c6 0xde41d5833082bb 0x772129c3b10a72)) (q (w 0x95629c815d06f2 0x2dec008810700ed 0x41e5f587b080ef 0x177455c82f90c09) (w 0xafc315867d020e 0x1da083c9ff03be 0x1d6212ac25511f2 0xbe4578425984be))) (q (q (w 0x178c12c85dd14ea 0x2fc0ef82bf0c4e 0xec1d88bf513fe 0x6041d88bf505a6) (w 0x5760ae83b117ea 0x1f42c7825b0f61 0x10a41d881070a7e 0x1f7c0ae81d300ee)) (q (w 0xc10b809b04aa 0x305203bc097000a 0x26e248879504e6 0x23e440885650159) (w 0x163404d40ad800a 0x30042b8891d0b0a 0x23e40568077042e 0x2fd44a14077800a))))) (q (q (q (q (w 0x1ddc12987df0762 0x1dc10b800503c6 0x9bc0d487408137 0x121400083b10a72) (w 0x162c15d809b0ece 0x1410b807713b6 0x1314125885680ef 0x177409084ef05f2)) (q (w 0x214c0ef848706b2 0x162c00881e310b2 0x1403b89db0006 0x1dc10b889b012e) (w 0x2fba008c00511f2 0x1ddc05683070502 0x2fc002801103c6 0x1d52002c217012e))) (q (q (w 0x1f7c0f1825f0b7a 0x2142584011921a 0x61c0704077822e 0xef405a40118022) (w 0x2d043ab409b86ee 0x206412f87c5118e 0x24343ef809b11a2 0x23e410b8011012e)) (q (w 0x14445f2409b8022 0x85c1de85550a26 0x14ec49e40ad8022 0x386543897a816b) (w 0x41e3d8887107f6 0x2bc083800716a5 0x1c41b41078d2a 0x1eda08bc7a9106a)))) (q (q (q (w 0x41c4338873000e 0x2a9405a8123022e 0x2d4424781cc816b 0x9bc3ab84010b0e) (w 0x162c29b85710f5e 0x1e645fd8586820f 0x9bc3ac826d0802 0x5762b8858b0f62)) (q (w 0x140c28280310151 0x1e843e7811d057e 0xa141a384130572 0xbcc580862d0d0a) (w 0x19e4272866511aa 0x2ae408486770d02 0x5740908359081e 0x2b5c29b8b8b020e))) (q (q (w 0x45c3e340a98b16 0x1edc00387d2820f 0x41c054886710e6 0x2a605c80b515ae) (w 0x1e2205ac7610f41 0x4263a28273123a 0x2bc00380770eb1 0x124408480b5177a)) (q (w 0xdf42b880a91336 0x1e8c47f81d88153 0x96c3d487b10242 0x231c3d040b583a6) (w 0x266c12d87af0f62 0x25c05680a90fbe 0x440028003042e 0x26410b40058136)))))))))) (q (q (q (q (q (w 0x1ec204cc0050022 0x19dc0ec40a996a6 0x1e84054812105e6 0x2e43d787b70f62) (w 0x1dc26840a9820e 0x9b400380af0f32 0x162c3a586950246 0x226c4cd80a90172)) (q (w 0x1f7c44d80b5000f 0x25c0028099000e 0x26c0088003042e 0xe414801111f2) (w 0x29b44c1819709e5 0xc841b38046800b 0x42c585ee800f 0x62c582bb1716))) (q (q (w 0x1740e580bd06d5 0x4629d82151402 0x11e1ca82f109ad 0x2ab41b088d10001) (w 0x170a000c0030a76 0x62c580010fb2 0xa002c40f0009 0x1612000c0011272)) (q (w 0x2bc00240778796 0x14e44a08002800b 0x233a000c8290002 0x8e411d816b02d2) (w 0x25e23f87708007 0x204cc47d0dfd 0x14842a5409b8e9e 0x13f40a1823c8153)))) (q (q (q (w 0x2d62a089e0815b 0x174a05cc1e3105d 0x2b65728a81015a 0x662083c0f5171d) (w 0xf5c2c2410984e2 0x2a1c4ee411796ea 0x440bd411d920a 0x254c24287a08023)) (q (w 0x10e021831e8243 0x20a091ca690cfd 0xd4c274408387c6 0x5ae5aa855682bb) (w 0x5ee2be85031781 0x20a20c0cad90881 0x65e0f1818782d6 0x6660cb88d10bd5))) (q (q (w 0x11020d4c51f0a9d 0x65a0a0c1430282 0x86405a41438bd6 0x78c10b89211372) (w 0x1f7c0a182190562 0x2d605c8199145a 0x204205cc15b161d 0x1f45694143816a)) (q (w 0x6661de8818832f 0xfea0e5c2150489 0xaf409240fb81f6 0x223c0008804824b) (w 0x66a0e6c2b10536 0x6dc560419b803e 0x2f020e9c5910572 0x138c42541d98a16))))) (q (q (q (q (w 0x21c57c41e38706 0x14ec0088a00842f 0x69414e4011842a 0x113c0e242399616) (w 0x8ee20783a6838b 0x7da125c53712c9 0x75447841f782ce 0x25f42be425383c2)) (q (w 0x262c04580ac84ab 0x199c2e4861d113a 0xa54149811f0cde 0x1405786690d36) (w 0x14b42b0840f06de 0xc34221408b87ca 0x55421784e7104a 0x183444f85bb0902))) (q (q (w 0x29c42ae40ad92ce 0x19ec46542598aae 0x11b40a58a0a84b7 0x17820a5c485085e) (w 0x9761b7821713ee 0x322136c08515f1 0x2092137c037023e 0x10bc171848112d2)) (q (w 0x9ce17d8a6084e3 0x11620c8c1e10321 0x2e8a0b2c4c702ca 0x9d6295866511aa) (w 0x2f520c1c1830f49 0x15ac2c242818a26 0x28ec0e78b38850b 0x166a14ec2c30596)))) (q (w 0x2ca414e42b1944e 0x216448581ff128a 0x195c280429d84c2 0xad630c861b0c82) (w 0x2b9881e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8523808833),(1,421969743184182849975524084990973204103172),(2,38387748641262868523048985),(3,596752388641456837677311918232),(4,2064508),(5,37729437877603243063081003623757857707406319992836),(8,75264118737155510238511256),(9,871594416043372443829702672401),(20,14499618272979467206722),(22,886400735498763035597200678959),(24,10330505473189352775685),(30,1582206226354241226135316910358532),(31,9740205152083120300036),(33,7674750867053080813713),(35,70730277996751719241498825),(36,109961364504713),(37,65289373713512167852130448),(39,32154452271064085514196671098464081357266514739206),(40,5323576943489438177250838345609951158323355583603385298976774),(41,14942214005766452543494),(47,64986884071755370049175686),(51,37782510914142569163333649),(54,139102516584605),(57,114910307860625),(59,139104999874656),(60,37783433354953238615048212),(61,129660319644891343849947155),(64,1531274456545304595),(65,12544240887016878350356),(69,21104029974472660835389131592474763270),(73,3726656680787848871941),(74,86321931657268),(75,92367097765989),(76,109959283810405),(77,1040449),(79,8523395679382683590806),(82,127005875372201),(84,69827109363753),(86,31133566426172603503026196),(90,696385),(91,16175112236),(92,119989614136321549866778630),(93,100066162573463),(94,117658348617879),(102,6494015113553058668695),(106,111225861386506744800010320),(109,1135044003617226824),(112,93998668456995530079920201),(114,11437373172956323569689),(115,1396185707433091094),(119,990879888884989980),(121,945879886451055117350778183711),(123,14093884496544901898271),(125,11437409201753074081823),(127,797232802361991302),(131,1261042532360593428),(132,1024065),(134,74356907868128918665347224),(138,139100771188836),(139,76473782570676314021781682),(141,89464680079549716725309476),(142,31133566412665653045903401),(144,100067638714487),(145,17114734694),(146,1582183943433644796783006824136710),(147,1947304459941199242945950717706246),(148,3449173),(153,9187586551325960511590),(157,131403384955016),(160,13134568226422339723299),(161,1736769),(162,257522661737771761182796259363),(165,33249445000048515221987369),(174,13577744952702140252264),(178,886400735609443500037578809385),(181,2039934),(182,10847144907794660253730),(183,6004321182859828938082193601011720),(186,100616656707686),(188,100067236446375),(189,7708197100478707265417795000934436),(190,126456052408487),(192,940942028867007175288410570788),(193,10847144907794593128457),(195,1032312),(196,34155881083312061513179161),(197,292180146544188121310654791688),(200,89464680084040121072099336),(202,7379490355938111717520),(203,990909030103293973),(204,136903762026592),(205,1384583),(208,126456656478375),(209,562195986370959680856852267883732960378914),(211,1058450378587562157),(212,2023545),(225,105015240040582),(226,1144046811872862311),(227,267425577257171164430682325012),(229,1107989974220185766),(230,9298019303495060914296),(233,4259615215970089092412976636790541391918923782),(235,2039989),(236,107598567396306943423619108),(238,1139545959749345461),(241,7261835532766731215143489757323300),(243,1022612829910598193041780465719),(244,122105640140007374858846224),(245,1040435979809603753),(248,1085463728806477960),(251,255046176679849920945535131668),(256,1085478022457639057),(261,72845455337600367404908678),(262,12618036868861838139465),(265,108863933456486),(267,84628386433234242399084569),(269,619044377214654560521313239220),(271,76776124683524217620529326),(277,1031443625975128242),(278,990909029164687508),(283,1396149973036613654),(284,58337570657900681810362502),(285,103367843581523604846198806),(287,108202661339699891323461673),(288,11437553315291882373142),(289,104465886920854),(293,136904701452441),(296,104466155389082),(297,18777495598732707710884511605890203654),(298,309521886043808464729033900100),(299,14794640053176776130566),(300,1121519466746282136),(301,15495837032401188085792),(302,3579060210200169652249),(304,16711852185),(310,84628386433217749590450201),(311,10330613570575056158737),(312,255046176606008891558624264200),(313,257522661221276435718452068374),(314,124826276857168573565165590),(320,9224425999028509573298),(321,9335178538109248512213),(322,17114833116),(323,1603340847951945795),(324,11437512782895236112425),(327,14093884494345543311407),(328,14093884494344469569567),(332,2555863408085367002833756348465158),(334,9187347836354440331348),(335,869299743993495686),(342,1107988324952694953),(343,13134550210374026240036),(344,21103969179244283554915497800689565758),(345,1148522920890466438),(346,93997782927702801128955942),(347,564555667839405557962009550873),(348,770037091630745471645229850662),(358,67),(363,1613958),(364,199),(365,1728646),(367,12544231877068844466196),(371,2150185509078721673959301611405318),(374,207996898847158477818741964804),(375,139104395681965),(378,116561924391109),(379,125357748953229),(382,179226167279687),(383,14093884494344469831742),(384,179227241136199),(386,7895778482829684121673),(387,9187446939738652983448),(389,107598235323386772274356229),(402,519972560624373217060128007931353023217730),(403,1679494),(405,1794182),(406,1925254),(407,128657491853447),(412,132507124736176),(413,1139527816262983733),(414,136904567226549),(415,1139532216054325307),(417,34894767849227468366422464835095647484215759716358),(418,139102985781292),(420,16980516964),(422,7),(423,1008928926708973726),(424,1076457628526428294),(429,99135754568056224505536520),(436,1008921229187940496),(442,12618104424505784590406),(445,1139531116543770772),(448,69288058043844768866875220448814374918),(449,13208364209366676987945),(453,1148520721598955670),(457,4685981958111478079561),(464,16577388646),(466,534836342184368728903346888740),(480,959377232891158662),(481,1148557009912447166),(485,139103053717600),(492,11437445230550093045801),(494,1396149973036736550),(496,12987079838376621506589),(503,2150173130585465956269840052797468),(505,569517102317941753621516615705),(509,1396149973036736534),(510,140201826934967),(529,127005875396777),(537,139104396091436),(552,15384998935372285378580),(554,13208332683068834390054),(558,25691703047370651400871958),(560,31133566426172603503026198),(561,108203546837467422882455593),(562,1108016363505762406),(567,279807698323495990643430916169),(577,1080989268317249641),(578,974901),(580,1026930674324283433),(581,12618144956902162473030),(582,89464680070535919931039782),(591,14020088513050473889869),(594,132506923606212),(599,12148170806),(600,18740379584583234373206036),(601,1139548160853246157),(602,250093812170447533423001124868),(603,1139548159443837101),(604,115758447680766126273667110),(613,1139548158436941981),(614,38387896287255459245973545),(621,1080995317913796782),(622,100067236438119),(623,1144045712696983726),(627,31133566412661804620914708),(630,64986884103283316488511648),(634,21103786607843360405955800021114101766),(637,12618104422856248696854),(639,267897727131297793740453417331652345778334388377927684),(647,2474746156628341608175289424560169),(653,529876724562784006780983066631),(658,128658230165717),(663,29319919505400516405796893),(666,31133566511757491043901476),(674,76473671246124000479952969),(675,7010587004609114628248),(677,66528373153833),(678,8523817064),(698,15237560108916392214578),(715,15237848374478862467139),(716,13208400238713586335751),(721,140203706269886),(722,869292046204256390),(724,14352044320389790793794),(725,14499438098204019703812),(726,14228119617),(727,106180229023547274675281792488792834252806),(728,14794766178158820032578),(729,15089733908562725355524),(730,15089787958356128956422),(732,2892119),(733,3481897),(735,3547417),(736,193140408490553001469529890820),(739,117110136283164),(740,14462598659850004201478),(741,14610172612439680614406),(742,1582186424452580546205703156662278),(743,14757800630218742456338),(744,32702415028987189600061777988242621852080230498310),(745,15385134061506068627506),(746,15532708014095745040434),(753,3449113),(754,1477237857751474183),(755,3514649),(756,309521886228262389717431394345),(757,1491065),(758,3481929),(764,3449129),(765,257507548283359593711190442004),(766,3547433),(767,3219755),(768,1582186420220897410657437207363590),(772,9187451444438664528022),(773,3449141),(776,3547445),(782,3547447),(784,79),(791,9777152703221035737092),(792,1121514519010918552),(793,3252551),(799,1416267480067569535053966754091104943032442886),(800,3481959),(801,3514697),(803,108203030288100962167349295),(804,1387163114612752404),(805,14610298737421724516418),(807,15053020595190753755202),(808,2271892346101135253292025345753104),(810,3481969),(813,13134568225872584286281),(814,107599010140683813456879657),(818,3383639),(822,1867876),(826,869297543762387078),(830,3514721),(831,1884262),(834,3416421),(835,3449189),(839,2393604140929073032062179803185200),(841,1035937876733141093),(842,1753174),(845,12617996332616766644249),(847,15301812265),(852,95668115996806),(853,120960574455942),(855,89464348038150891455676424),(858,990909029164671124),(859,58337570675921678262050950),(860,135802438246554),(861,106115691405438),(864,38387305919409498479984711),(871,869299193298362528),(878,1245208),(880,1085473624947933318),(888,837765198806908986),(890,1135023666812846133),(891,2576128492272046993798200480104454),(895,1638472),(899,110512731136153),(902,130857387614409),(904,3763523139640452431888),(908,1966192),(919,12986944727638283100185),(932,102265051390005),(935,1040505),(949,15238145581817094758450),(951,10957874945921974403120),(952,1376296),(959,972894623742074901),(965,106390158108042179981795401),(967,1409068),(973,16980344890),(979,1474612),(981,14093884494345342271571),(994,1490998),(1007,1523770),(1008,1148553160883159227),(1017,1126006022265561242),(1028,3383607),(1029,99136086609449551411879961),(1032,1736788),(1036,1835104),(1040,2292174757820739162940200003551238),(1044,2031736),(1046,2695449),(1047,2080894),(1059,954858789118541908),(1061,89464311135655545251635236),(1091,139653413519479),(1096,8121016421),(1099,3416373),(1100,2150158270771006118228631549427716),(1101,16980517093),(1102,3416405),(1103,3481957),(1106,3383655),(1107,2941285),(1108,3416445),(1109,3514709),(1110,2089209),(1111,11812544551),(1117,1967574486820059665611604044750868),(1120,3449175),(1123,4685909891718796730393),(1124,7748452462183015252642955118198902),(1125,12987079838376689066016),(1127,1582191373794443236556237485244420),(1130,3383679),(1136,1535780805556273184),(1138,2040039),(1139,139104999874717),(1141,16711999704),(1144,2150158270771006118235229424582662),(1146,115457101795695840444506167),(1148,16711868629),(1149,2548009),(1150,10957897434779428896790),(1152,977365239832690760),(1153,37783433354953238614933524),(1154,11437445230550093021225),(1156,66528373170277),(1157,16711753881),(1158,1532085),(1159,127008023060646),(1161,139103590375597),(1164,1572928),(1165,12544240881519320178708),(1166,139105000104109),(1167,1876102),(1168,16980598910),(1170,869299743725060230),(1173,869295345141883030),(1175,972888031773270150),(1177,1387138925356941332),(1179,10330505466592283009044),(1180,16711852233),(1181,136903425572948),(1183,954847243641978908),(1186,16711950489),(1187,139104395952301),(1188,8121024567),(1189,7121150361716091158664),(1191,13490135160),(1192,1107991623756079254),(1193,991287),(1194,1277980),(1196,13134590743870720876589),(1197,102762421346442267177951261),(1198,14093884496543493054526),(1200,279807698323486981245152862244),(1201,93393098625440303915671572),(1203,11363649243207575085076),(1206,2292162365120612586711660286345224),(1207,12987016787981905764384),(1210,2056441),(1212,13208440776058035019846),(1215,869292046472691846),(1220,1531291499445788692),(1222,10330559516384881221640),(1223,14161453204),(1224,99135754568056224639754248),(1225,11437512780696078565398),(1226,32644797613767974040444964),(1228,106115624181929),(1229,2039991),(1232,66528373252197),(1234,14093884498194169839678),(1235,905320293467472017),(1236,1040449724912951465),(1237,111225344855152483302449200),(1238,12618104419007823659030),(1239,1022612829910598193043928178770),(1240,1531274456680013844),(1241,66528373153865),(1243,140204712665271),(1246,68626385290013864731876430773832441957),(1247,285879952189649324631225289022997450960780896705519622),(1248,1481701871268823048),(1249,108203214782563847118823462),(1251,2695465),(1254,2040023),(1255,11543207989),(1256,89464347758918368374235141),(1257,381129212263185203158231723975436505612292),(1258,89464679944432381115793433),(1259,10330613552982870097937),(1260,272378244514438206082985115689),(1263,14093884496544566927422),(1267,123314344747336099095494722),(1268,107598235323386772274618404),(1269,954846687443263509),(1270,1540348728224423943),(1271,1121523314097307816),(1273,14093884491596093177915),(1274,14093884482798926413883),(1276,15385071003414905503780),(1278,16711868617),(1281,107599010100150317097525289),(1283,1499188),(1285,13134568225872584024105),(1289,153933305774087),(1291,869295345007591558),(1292,31435797935126603150729241),(1294,1531277205727518740),(1295,13134590746069945851940),(1297,14093884496544566927454),(1298,1085473625350602886),(1300,1860053724232704050),(1301,1144052856032034935),(1305,10883876259756947587076),(1306,1531270608053706772),(1309,869290396399902854),(1313,13134568226422339739683),(1314,118479416146543790589607942),(1315,487335862188254038473221401601543793688617),(1316,99516339626008),(1317,139104126632036),(1318,139102985781348),(1319,3791545930403809003446374208012030985399115782),(1321,421969742677092898114105378711087295365124),(1323,462830544142487055252367311834356084015120),(1324,1657386792527921231),(1326,5679763009678207904344244589051912),(1330,1585320401322631191),(1333,4685981958108927680553),(1339,14093884496544365551703),(1340,2892057),(1341,14130714927699797540944),(1342,2576168112700828914875934930878544),(1344,14499438109751106387972),(1346,68916889258320926755881160),(1347,2941239),(1348,1582191373794258791636246970105860),(1349,12655038458795020525655),(1350,11363649242107861958661),(1351,76473634852585995811094586),(1354,2231322579063310946032723608133657),(1355,10330613546385800347668),(1356,1148557009912217778),(1357,292182262238213470250569220116),(1358,250093207596888775321025060889),(1359,35666780080896418228256788),(1361,106114214789265),(1363,849262534061933689622128803881),(1366,136905708183753),(1367,136904701550793),(1368,16980336853),(1369,111225344864159682825420845),(1370,111225344864155832655675433),(1371,12618469227620675018774),(1372,12987016787982039982112),(1373,84628386370166254490329113),(1374,14093884494345342271579),(1380,3726625148993387438105),(1381,869295345007566982),(1383,111225861386506744732852297),(1384,2576145827663652890332513010057222),(1386,118779396986073866154590212),(1388,1711436585126092892),(1390,16711868569),(1391,7748752036719759632005411812114519),(1393,7971754532725210308949869229817860),(1395,7971680246349215079729945590693894),(1396,136904701427878),(1398,103366957998189880329822233),(1399,75263565330344543872532632),(1403,1582191373794627758048966672064521),(1405,3800421132487614603289),(1406,4605438757239141006403171110384577788753887270),(1407,51513264203524986388969750141889331220),(1409,1121517267924459668),(1412,13577312604388730216457),(1413,869290396399935622),(1414,107598382910851808959569961),(1416,108203214755541699262816303),(1418,881516070650823149021578166292),(1419,11363649242107258019859),(1420,108203214796077944535818278),(1421,38388006967746293205270566),(1422,13208440776058035019814),(1423,13134590746619634556964),(1424,115457101795695840645857311),(1425,65139919988403118505392991128179048454),(1426,13134644792563942072356),(1427,106115422937264),(1429,990910679573217414),(1430,16980590685),(1432,905332389906620425),(1433,7261949424761318277198634274832406),(1434,250080512621206049824081870856),(1435,135252212596871),(1437,14093884498194169970782),(1438,1107986125593821343),(1441,12148170810),(1442,1482810),(1443,12483289211),(1445,1107991623756079270),(1446,1117008714118381652),(1450,16712130686),(1451,139105000054957),(1452,15200585546629831491620),(1454,99516339626068),(1455,139104126631980),(1456,12483272749),(1459,132504104542368),(1461,12147916858),(1462,10330613552982870114321),(1463,14093884496544902397999),(1464,1396185707433091110),(1465,99135754568056224639950865),(1466,16980590797),(1468,107599010140684363212816420),(1469,1080989268317118505),(1470,11437373172956055117849),(1471,14093884498192760496190),(1475,12581134352072405491732),(1476,1121502422638190758),(1478,309521886043776930732528926745),(1480,12581233460404688822340),(1481,11437512780695071825939),(1482,89464348029142592689324040),(1483,973052003153381909922811265028),(1484,11437445230550092947478),(1485,309521886228262389718572482633),(1490,123615100264523036400721926),(1495,16980345019),(1496,139103053717532),(1504,107598567396306946577735716),(1505,1261096408027676692),(1506,1535756613347213332),(1507,1107991623756079127),(1508,12483272757),(1509,1085497266528592017),(1512,12482682909),(1514,9224480051020600803506),(1515,136901412847718),(1517,1135024766056366199),(1518,1121505171081592934),(1519,16845856894),(1524,8120999977),(1535,16980476091),(1536,12483723329),(1538,12544222867120810532893)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2320383,get4 s2320383 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2320383 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47215ec26110b1 0xee4428893b05f6 0x81c48588330aba 0xafe3bb899b0f92) (w 0x190c0c68b730b5d 0x1a5c05884cf0bfa 0x90415881450d32 0xae420782fb047e)) (q (w 0xf241dc885310a2 0x1204382880f108a 0x59c217852902a2 0x42c3f1804b0ad2) (w 0x289416287c9053e 0x22b442f890b1066 0x7ec3ca81d10eee 0x211c09680f100b2))) (q (q (w 0x8a2025c20303e6 0x155c28a82cb019e 0x239442b804b0aba 0x2172025c2bf0f5a) (w 0x112425c84ad16fe 0x214c4288167081e 0x25145aa85390f92 0x23942ab899b10ae)) (q (w 0x242c419804b10aa 0xa7415e82610eee 0xb0c09c829e8097 0xcc18b41458596) (w 0x23c42e483550b56 0x108c0f5415196e6 0xbec2f98182831b 0x3403185c100a6)))) (q (q (q (w 0x31408381bb15fe 0x8f44d68225018e 0x199430885bf16fa 0x121432c86631012) (w 0x36057808d040e 0x96a0c1c23901d9 0xa942d241298252 0x1cba0ddc2cb058a)) (q (w 0x7cc16141eb87ce 0x8e62b488f483e7 0x8fe2b183df0af9 0x82a005c4850015) (w 0x82e08180710636 0xb2c10581a10339 0xa7a0d0c1ff0586 0x82e16282cb0406))) (q (q (w 0x4d4585829f03e5 0x7e414f41f38416 0x13aa12dc2cb058a 0x287a0e9cad103a6) (w 0xa762e588f10172 0x5ea158c8ab1311 0x13c20bdc6c90d16 0x137a15ec35f03c2)) (q (w 0x6a438e42bf839e 0xb8637782d38a76 0x24641c5809b0e45 0x84011824d0536) (w 0x15437882e10432 0x26e377805b00b2 0xb8637784af166d 0x1c8417082670dd5))))) (q (q (q (q (w 0x4c44aa42f18136 0x1f404880d305e7 0x2d5c1fa832e861b 0x92428c84cb0b0a) (w 0x98c132878f12aa 0xbc437780230042 0xb4c04d82e10dd6 0x37c4aa409b8dde)) (q (w 0x9264a9809a81bf 0xe5a075c0eb12a9 0x22454642d3931e 0x4e08f801285c3) (w 0x34a178c03b0d5d 0x4c400f8021012a 0xfd4201832e812b 0x924456871c861f))) (q (q (w 0x1ba40a785fa8627 0x26c10381d103f6 0xc6e5748714829f 0x1c74012802315d1) (w 0x11d418d431f8492 0x92438e80250046 0x28609880a08047 0xc6e124855d0e39)) (q (w 0x20ba190c19b0dc9 0x92448c80010626 0x2e6c5c883848627 0x1c52197c2e307ca) (w 0x940bf8afb13de 0x92438e809b0462 0x19fc57d83208663 0x1b92190c09b063e)))) (q (q (q (w 0x239433f43318662 0xd1e269867e866b 0x19fa1a5c45b0cfd 0x113c26d435388be) (w 0x5f6227817c86bb 0x19fa1b0c5370cfd 0x14f433f436b8a86 0xe2e26c867e86ef)) (q (w 0x19fa1cbc4d50cfd 0x5cc33f43038606 0x5de0bb867e82e7 0x19fa1d3c8eb0cfd) (w 0x26bc33f43ab921e 0xf5e557867e877b 0x19fa1f1c70d0cfd 0x27c33f43f59192))) (q (q (w 0xfde4d4867e813f 0x19fa201c44f110d 0x113c34944138846 0x296052867e8847) (w 0x19fa10fc44f043d 0x113c1f941e783ce 0x6360c6867e87e7 0x19fa008c44f0021)) (q (w 0x113c0d0424b8496 0xafe22782be8343 0x1c7218fc31f0cfd 0x2bec34a42498492) (w 0x1bfc19086dc8853 0xecc1e283c90d2a 0x1e9a18dc2490636 0x19b454e832183ae)))))) (q (q (q (q (q (w 0x1dc418d88190492 0x16c02c88470136 0x12a4187442b80aa 0x255400485830b0a) (w 0x14445aa825d0116 0x1c0400a842b0aae 0xc6c40c82490df2 0x15402d8059108e)) (q (w 0x27f412c408b8136 0x1a5405f831b0492 0x242c124408b8116 0xd840fb869484b3) (w 0x35c03e855b0a72 0x92404d801f0042 0x15402d8059108e 0x246a0fbc2590dfe))) (q (q (w 0x7c010830d170e 0xee434a83210136 0x96437f824903ee 0x15402d8059108e) (w 0x103c03e8a9e83ef 0x155c28a8b550452 0x14c4124831b1032 0x25541f382fb0136)) (q (w 0xc6c40c821d012a 0x36405080d6812b 0x542050c01f0042 0x131c26085ed0816) (w 0x27640a38619056a 0x9fc2fd871907ba 0xb2c16281d1029e 0x1c0400a807d019e)))) (q (q (q (w 0xbec18d88190df2 0x59c13980b10166 0x5604d8023040e 0x243ef89130f1d) (w 0x255413d826504ee 0x28400a80d30262 0x2b7434a80950f4e 0x840fb866d063e)) (q (w 0x1bfc3b88249003e 0x211c04586dd04b2 0xc4c02a805b00b2 0x841d88608802b) (w 0xcd200fc249004a 0xcc434a402195f6 0x1b7200fc015003e 0x54124801f04c2))) (q (q (w 0x7c49c86fe803f 0x560cd80150492 0xcbc282850904a9 0xf9423c82e30932) (w 0x8e1b38042803f 0x1f1423f82130ee1 0x1e9c242854e804b 0x1f7c0d481dc8087)) (q (w 0x255412f801505b6 0x15605a804316ba 0x1aac5d8825f16d5 0x2d4408804300aa) (w 0xcfc1424043802a 0x2a6405a88111686 0x20bc16d81090012 0x15600a85490002))))) (q (q (q (q (w 0xcb4118833b0435 0x15ac5aa83270656 0x1e9c2a48001105e 0x2d4408800900aa) (w 0x300202cc0150212 0x15402c87c507fa 0xb6c2a48001105e 0x10c4144055802a)) (q (w 0x10e084800900aa 0xea202cc085152d 0xefc1cc405b875e 0x104407b84208117) (w 0x26e00a86a8812b 0x1b82050c015053d 0x541a840b5802a 0x34e00a832a819f))) (q (q (w 0x70a06bc0150565 0x5449240d9802a 0x42600a832681ef 0xb6a0a3c0150d6d) (w 0x54196414f802a 0x66e00a82d682a3 0x285a0d4c01512fd 0x5458541c3802a)) (q (w 0x17e00a805e83bb 0x3fa0fbc0151655 0x542d240ff802a 0x92600a86748453) (w 0xf0212ac0151475 0x543554259802a 0x97e00a892e84bb 0x512139c015123d)))) (q (q (q (w 0x540c14145802a 0x68600a81a08307 0x7ca105c0150415 0x5456541f3802a) (w 0x96e00a825a853f 0x147200ac0150375 0x6a20ddc37906d6 0xace12d8145025a)) (q (w 0x2c445ca80350b69 0xbf445285bb0c72 0x2bc05586070c1a 0x117449984e70bf6) (w 0x10bc1038485011a 0x19401e42b582ce 0x3e44258b95036e 0x81c242823d07b2))) (q (q (w 0x1d404d403d82ce 0x19616281c10202 0x1d633288a51665 0xfd207cc0371321) (w 0x235429c83b5137a 0xb2c10180f68383 0xa8c12a42d7858a 0x33216dc2d70586)) (q (w 0x33612a892b02e2 0x2ec0858101058d 0x5b40538a328177 0x2eba085cb7101ce) (w 0x7bc07f416d8796 0x2c9c14d87f3058a 0xdac08640ff8ae2 0xc361bc810d8606))))))) (q (q (q (q (q (q (w 0xb6c096c12d0169 0xc3e0f987de85b7 0x6a40d680dd0305 0x4c41644147828e) (w 0x80407b818c8263 0x12fc232418382ea 0x8061818bdc831b 0x246204ec0e30139)) (q (w 0x41c59043138086 0xde41d881f68637 0x79e14681e683ef 0x1f7a18fc6a709d1) (w 0xf1440c42498492 0xcae1dd8818864f 0x206209bc1371031 0xf2440c432d8766))) (q (q (w 0xcc61fc8818865f 0x206219dc4271031 0xd9440c433f86c6 0xd8e1e3881886a3) (w 0x2062097c12f1031 0x10b440c413d827a 0xd3e20a834e86cb 0xf321b4c41506d1)) (q (w 0x105420243a9882a 0xee620a84068767 0xf3a09fc415027d 0x14b411c43bb882a) (w 0x8ee295823a8473 0x120b2c47102c9 0x11d417840058a66 0xe06310838085e3)))) (q (q (q (w 0x492079c0f501e5 0x12640bd40f581ea 0x5ee298850e824b 0xad2001c5310005) (w 0x29640e942b588da 0x2d41cb84f683a7 0xcfc27c43c18136 0xe760cd839c878b)) (q (w 0x157202dc30300b5 0xb6c16b43c7864e 0x15b42b7852485af 0xf2647d82f085b7) (w 0x233a1e6c6210b81 0x188414c43cf8c42 0xfd631089d28533 0x192a1fcc6210b95))) (q (q (w 0x188402943fd8c42 0x101631085c880a7 0x16d212bc62104ad 0x188432744078c42) (w 0xa631080288817 0x16a220ac6210b61 0x18841f744278c42 0x10ae31088f087df)) (q (w 0x294a216c6211489 0x1884093443d8c42 0x113631085d0824f 0x2c8a227c6211511) (w 0x188431f445b8c42 0x117e31089e688bb 0x1802173c62105cd 0x188457b44658c42))))) (q (q (q (q (w 0x12463108a4e88ff 0x1732254c62109fd 0x188425a44af8c42 0x1463108050896b) (w 0x2262001c6210005 0x188432844b98c42 0x3d631080f48983 0x32129c62104a5)) (q (w 0x188414e400d8c42 0xad631082b4853b 0x49a01ec6210079 0x18bc01f406380c6) (w 0xdac1bc805a807f 0x8541d0851c80b7 0x27544e3880a898f 0x4f409783c08997))) (q (q (w 0x4f405043c1867e 0x26a268c25b0586 0xf241ec41c98392 0x121447e8b948793) (w 0xcfc19143d9840e 0xfc421386708647 0x4bc09e809a87e3 0x6c408181c8884f)) (q (w 0x27ca037c1b300de 0x64a0e4c4c514f6 0x7c2015c1e10056 0xd40c8417382e6) (w 0x7c648687bc8323 0x12144c944d382aa 0xa2c3f781f109ab 0x27420f8c0ab046e)))) (q (q (q (w 0xac45c6423782ae 0x2340aa8499024a 0x2f144c4428b87ca 0xf940468b8d0a0e) (w 0xbac16f830a8563 0x224499408f811e 0x18c063415382a6 0x1a420e4063818a)) (q (w 0x8cc55b835280d3 0x1a421040c782be 0x6960d2878e80d3 0x95216fc2d90695) (w 0x51c3f541ef83de 0x1cfa0a3c75f0f3e 0xd92185c72704ce 0x1f7a19fc32b067e))) (q (q (w 0xf541a7434b939e 0x21b458e8862869f 0x7bc066435390ce 0x11ac4f44015802a) (w 0x1b444fa40cd885e 0x1076197855c83df 0x135e02180151231 0x11602283630645)) (q (w 0xa9407b8229134d 0x13e424782be854b 0x151c35c432389ee 0x123e10c8b4b06c7) (w 0x99c160829b0fbd 0xc9e19383a689b3 0xef61b7840f0779 0x10d41aa80330971)))))) (q (q (q (q (q (w 0x2c41888315086e 0x1d42f6837508ae 0x196432f8665114a 0x59c299836f070a) (w 0xd3a019c47505f6 0xd9203ac59d021e 0x59c26a4315866e 0x287c11f82e6866f)) (q (w 0x22a458b8a43161a 0x126424388970d0a 0xbb428582e085cf 0xb9c5e084451486) (w 0xb9e58b847b0d0a 0x59c32e88a71639 0x57c4e18174869f 0xb9e24c82e686ab))) (q (q (w 0x6dc035c06b08c9 0xa921bac4eb09d2 0x4bc05a42a582ea 0xe16080809a816b) (w 0xb0a032c0650585 0xb2a05ac2c5016a 0x1ac2744445826e 0xdc1e7406b89d6)) (q (w 0x259c0cb8b0c890f 0x79e2b481e6832f 0xd2e2008baf0695 0x20441a5806d0f4d) (w 0xd2e1df804680db 0x10063d382630fbd 0x2af2016c1bf0059 0x26dc41744b9881a)))) (q (q (q (w 0x137e5d8858489b7 0x12a2272c1990ab1 0x13be21782e305d2 0x2b9a279c63307f1) (w 0xa4c14a842d08fe 0x14c411e8b990422 0x16fc30e8b6d02ce 0x13e62498bfe88ff)) (q (w 0x8cc0c88237079d 0x12ce1ff84b289fb 0x2b8a0fdc1fb0f1d 0x14b414a842d089e) (w 0x13fe1f2857c889f 0x122a0e1c1c30f1d 0x127a245c2fb154e 0x34c1d9449f87d2))) (q (q (w 0x99c12440d38212 0x426395827b0e4a 0x2434135c26b0fbd 0x14e40d083a88767) (w 0x29241d987248343 0xaec0848727045e 0x1cc02b84dc8213 0x13dc19c807386d2)) (q (w 0x74a281c4bf0a03 0x47c32a86d30876 0xe2451a8491143a 0x2a6c33588c1044a) (w 0x81c0068963052a 0x14ac00280af0d36 0x36046840f06de 0x1d8a0e9c8e11809))))) (q (q (q (q (w 0x187410b80e70492 0x103c27d866f0b7e 0xefc057885d02d6 0x1f5c485855d0e7e) (w 0x85e1cf899b17b6 0xe7c05f83a90ab9 0x1152124c37d042e 0xafc0984389915e)) (q (w 0x1cc3b184a509ee 0x1e9c0e2852f05ea 0x19041c4887f067a 0x266c17d820d0cd6) (w 0x85c420840f0b16 0x7fc124873f06fa 0x92649c88408263 0xc24183802110d5))) (q (q (w 0x1e1412487d7017e 0x14c457e40219336 0xf0c03a80768493 0x1d65aa882f050a) (w 0x7440ef82c30ff9 0x196c0cc8810850b 0x1a1435389ab0aaa 0x18e42fb85f905fa)) (q (w 0x55c0a485b309fa 0x20245c98285132a 0x115c16886470b32 0x2d5423d842f0a62) (w 0x12640b388a5163a 0x15cc28e4285815e 0x2414102820f0fbe 0x2c745aa8809050a)))) (q (q (q (w 0x2652142c167114a 0x1840ef83cf02ae 0x1f7c15080d70ffa 0x9fc482820f0422) (w 0x191c40480af050a 0x59c452845705a2 0x126423d842f0a62 0x9fc3f087de80c3)) (q (w 0x18411e8b99041e 0x2c745aa88090a62 0x22941c184bf02ce 0xa64269899480c3) (w 0x8f45cc820f0fbe 0x18443681f1015e 0x229458e85991012 0x11ec217853102ce))) (q (q (w 0x50c3fe40618932 0x83c3ef82a100ea 0x20242b583c3148e 0x10e41a9847b085e) (w 0x59c58e8b5509c2 0x1d64528383097e 0x1d4435814f00c1 0xa245a24061815e)) (q (w 0x123434c87af0c3a 0x14c423d81d50c8e 0x1842fa8167085e 0x9fc1614075815e) (w 0x7443fe82fd023a 0x524425811b05e2 0xfe41e78a810c66 0x64411b8075080a)))))))) (q (q (q (q (q (q (q (w 0x640b380610bea 0x11ec05788130156 0xcd44a4886880c3 0x62a03ac47b015e) (w 0x21fa06bc0af011a 0x1b040b24115822a 0x104422684350dee 0xd641af8357081e)) (q (w 0x13a208dc471098a 0x21a208ec4f10372 0x144428a83610376 0x52607b82c28287) (w 0x17602b805d027d 0x6320abc1db1565 0x23545b8859302be 0x4543f441659012))) (q (q (w 0x14e02981e8822b 0x1db20c5c2550591 0x1e3a0c6c7c109ae 0x3f407d4191835e) (w 0x6f40df83dc81f7 0xf9c20781d2835f 0x6ee0e7835c8373 0x1e3a0dec1f90f1d)) (q (w 0x6c43c741b38366 0x6fe25d878e8363 0x12f20e9c1f50f1d 0x12ac3c741db8356) (w 0x7a60f6878e83bf 0x1e3a0d6c1ad0f1d 0x69c3c7404d809a 0x7b64a3878e834f)))) (q (q (q (w 0x1e3a0d4c1a90f1d 0x13b43c741f18d9e 0x7e64cc878e83eb 0x1e3a107c91d0f1d) (w 0x2d5c3c7421184b6 0x8f6159878e846f 0x1e3a037c06f0f1d 0xa7c3c7425b85de)) (q (w 0xa26268878e850b 0x1b214cc4b70f1d 0x15b411b406d8356 0x21ac57d88408357) (w 0x1d441f98724846f 0x1f5c11b873e853f 0x25bc53c8936846f 0x7060e088508543))) (q (q (w 0x2462094c1291361 0x152c3b842b380aa 0xbbe19182c885a3 0xad2178c99b0f89) (w 0x234273801d02aa 0x67626e819c856b 0x244013894b0ead 0xc4420b853485eb)) (q (w 0xe941b7820d065e 0x1a0c33282e305f6 0xc1e066868b0c86 0xade43182b70e6d) (w 0x20e2183c155060d 0x2b744354323856e 0xb14096814486a7 0x28c03e82f4825b))))) (q (q (q (q (w 0xc1c23080ad04e2 0x15a40bd427182aa 0x9dc3a8417b851a 0x5ec3ef81f3047a) (w 0x9c4421883506de 0x75c3d382070ee2 0xcd417888ad0846 0x5ee159881115ba)) (q (w 0x452138c30f0eb5 0xb9401941158af2 0x101420385ab08be 0x45412080b30162) (w 0x116421b8435099e 0x17b43208b7308ae 0xbec15c820d0cd6 0x218c23a8167081e))) (q (q (w 0x20e4387881b0efa 0x1384408817b1102 0x14c456e841d115a 0xce13082f1066a) (w 0x4b40a282030141 0x99c19040b18566 0xcd208ac87f0167 0x223c146804b0916)) (q (w 0x28ac42083530f0a 0x2c43ef81150166 0x138420e82b30066 0x242c1788231115a) (w 0x73c28083348067 0x7fc48582f10462 0x12e019855d065e 0x3440b9813b0a01)))) (q (q (q (w 0xbc4118804b0592 0x157419781ff1216 0xafc19c404b8066 0xbbc02083690652) (w 0x62c12a81ff033a 0x7fc0258335065e 0x448c890b0aba 0xbc41188033105e)) (q (w 0x3d2019c8ad0a92 0x10840348b6f04fa 0xf942b0840f12ba 0x235433e89ed0d2a) (w 0x15f435f86c90cca 0x204405f856107ca 0x2dc5aa8add0806 0x155c13084490926))) (q (q (w 0xcc19a855d065e 0xcc44d8009115a 0x98c29d8a8e8067 0x840368277053e) (w 0x23e4564830902fe 0x1f1414683c88043 0x24640f982850fbe 0x96c11b404180aa)) (q (w 0x99416187df0536 0x840fd804112aa 0x2b2440888f9066a 0x15448c803302aa) (w 0x1f12010c30902d6 0x42020c3350852 0x1e9c019804102fe 0x464e68021066a)))))) (q (q (q (q (q (w 0xad43e240218dfe 0x15744cd83bf1022 0x1e9c00883350042 0xcc36e401183ae) (w 0xcc00886dc8043 0x682020c7710023 0x1042ae85571336 0x15448c8033066a)) (q (w 0x564037404186fa 0x12e32d80cd0926 0x210423585031529 0x266c10b840f0fae) (w 0x5ac3c2886b03fe 0x10bc47c80210022 0x24640208811066a 0x17410f406980aa))) (q (q (w 0x239c259807305de 0x7fc4ba899b077e 0xcd401988ad0aba 0x1dc402ec0551232) (w 0x4402080691022 0x1df416d82828023 0x14ec22383228083 0xcc1c78a4b0aae)) (q (w 0x10427088f9066a 0x29341df801100ba 0x1062ae801109c2 0x10b4018807f172d) (w 0x44413780c509aa 0xbbc2df861d07f6 0x7fc039866f0f4e 0xbec3c2823b067a)))) (q (q (q (w 0x7140578841046e 0x266c2ae87d7077e 0x21fc38f882b10d6 0x22b447c80410e7e) (w 0x4419a816b0066 0x19ba018c0551232 0x4c427d878508fe 0x1f5c43580af081e)) (q (w 0x1c7c415899b139a 0xcd429480330e7e 0x2464018881102d6 0x46008834900aa) (w 0xa541498277024d 0x35c1fd80c5006e 0x1e9c2df861d011a 0xbec057833d0cde))) (q (q (w 0x21043eb886b15da 0x204444d873f0e3e 0x147c5aa8199016e 0x155c4cd89cd0aba) (w 0x15401983350cda 0x2d9a018c011078e 0x1063b18785026e 0x1d5a02ec36f0a89)) (q (w 0x7fc2ab805d088a 0x664408832d0062 0x1dc400880551232 0x15448c80110082) (w 0x2b241904041866a 0x10401880330dba 0x10600881991022 0x19643328aed0669))))) (q (q (q (q (w 0x21ac3eb80871236 0x89c3d3405d8e7e 0x2cb41c6406982b2 0x1a4066868b1156) (w 0x25d42ab820f0a2a 0x1b74043833505c6 0x2044020899b00ba 0x440198199065a)) (q (w 0xf1c37f855d0062 0x2cc3ef40118022 0x246400881f30063 0x7cc392404180aa) (w 0xcc185827b0fbe 0x15448c80110af2 0x444105405d843a 0x9ec0f987570252))) (q (q (w 0x17404682670fbe 0xf1c1f289fd0642 0x1bfc2ae83bf1022 0x5ac00880551232) (w 0x28409e820a80bb 0x2cc05a87df00d3 0x1b600880551232 0x4413c822b0f4d)) (q (w 0x15741d485570a2a 0x1b402e83090066 0x17401982b7016e 0x231c13840b1939a) (w 0x246443187cf04f6 0x5ac008806d00aa 0x12409d40b38f4e 0x1cc17781dd026a)))) (q (q (q (w 0xc2401981ff0a02 0x246445681c500ba 0x231c3bc407380aa 0x7cc3ef80730ed2) (w 0x15448c806d02d6 0x8ec25f8a8a80e7 0xbec05781ff0a02 0xc243ab87470e82)) (q (w 0x1e9c059807304f6 0x158402e80551232 0x27340b5801100da 0x16e411d40738162) (w 0x1de417d80af1196 0x75c03940b18ed2 0xb0a039c3351336 0x7ec24982cb00de))) (q (q (w 0x158404682791206 0x15448c832105c6 0x1cc0b5806d00ba 0x2434018406f8022) (w 0x15c0ce40b38022 0xb0c081813f00e2 0x7ec16580330082 0x1b405987a704f2)) (q (w 0x15448c83350022 0x1d041f680b08067 0x1bc40888f90066 0x7ec16581110082) (w 0x1b405987a704f2 0xcd402e801102d6 0xce4cd80551232 0x9ec3a38b270e91))))))) (q (q (q (q (q (q (w 0x9fc01981550792 0x1e9c13c81fb0586 0x17400880730166 0x10402a8919066a) (w 0x9e43d340118042 0xce5e887a68043 0x214057803b1669 0x160c28c82268083)) (q (w 0x2a433640558866 0x554173405d9052 0x1be008882880db 0x15f2039c1d30511) (w 0x22a41128b0d0efe 0xb0a054c8970d0a 0x70c12a82a303d2 0x2b62059c6dd0163))) (q (q (w 0x22a43428a030946 0x3461e680c8816f 0xf72034c0690169 0x6bc27581b5036e) (w 0x21ac07287ec816b 0x4dc4aa40d78e7e 0x3d6198895481cb 0x32a08ac3b704bd)) (q (w 0x1c62094c11f1612 0x9e40d4412d8022 0x3f4035413189b2 0x3f60e982ca80d7) (w 0x4de420839310d5 0x614129829507b9 0x2ad425c84950936 0x18540aa848512c2)))) (q (q (q (w 0xd6418c86d10d4a 0xe0431e847b05c6 0x3ec0798ab88277 0x117c3c540f3890a) (w 0x130c07984070e22 0x19e430a813b0992 0xc6401c83110da2 0x18f423d82e306b2)) (q (w 0x2b5431a40398702 0x25e427782fd0aea 0x119c2178529114a 0x3ee0db84ea81e7) (w 0x53407986a306e9 0x2c7c143843f02b6 0x119c217865b12b2 0xd7c27940f3898a))) (q (q (w 0xb456780d505fa 0x1a1c45286a712f2 0x119c21785290d06 0xb450580f2805b) (w 0x1644208859314ee 0x1de2016c4c50a52 0x3560c68add03f2 0x1b0412988210d1d)) (q (w 0x14a422180cd059e 0x10442628467085e 0x94c55a86c0819b 0x229451486a712f2) (w 0x55406686830d0e 0x824146828f01aa 0x126c27c849d0fbe 0x1524000802d092a))))) (q (q (q (q (w 0x164420884b914ee 0x1314294859304fe 0xb456e8708805b 0xb2a016c4c514ee) (w 0x7e40e988350096 0x1f2c1c187791216 0x12e56e87fd0162 0xf6c58f8221070d)) (q (w 0x8243ef879b09f2 0x2564025836f0baa 0x1b4c44e86850c82 0x401686d10daa) (w 0x131421785290a92 0x24041d340018642 0x12e242854a805b 0x1dca066c12d0f05))) (q (q (w 0x1e143be8777003e 0x9242fa40d58e32 0x121429687a081e7 0x2424256866c8277) (w 0x160c03781230a46 0x153441741238ad6 0x1240b941238246 0xb2c1e08427027a)) (q (w 0x48c414404983fe 0x7fc1e241238022 0x11a452586ff028b 0x56609184e108e6) (w 0x51413980990cd9 0x11402440998246 0x292c16c847d0dfe 0x48c27081590132)))) (q (q (q (w 0x11404b8122808b 0x4441482730cda 0x5dc1c240458626 0x1f22024c245048e) (w 0x59204bc851015e 0x21f204cc5130ad2 0x2dec008883f0902 0x5161b38bca8247)) (q (w 0x56639b847b0e75 0x15c410c829b022d 0x5c00d818e822f 0x6c26a86ec82b7) (w 0x19412341658032 0xa62032c2150396 0x44411417387fe 0x4439d4177904e))) (q (q (w 0x4438b417b8e7a 0x4441e41858e36 0x1224091418b907e 0x6360eb88288247) (w 0xfa0a3c1fb028d 0xa6c247400f801e 0x55e23d8156807f 0x1220d0cac90569)) (q (w 0x8d406340498742 0x46e294811a818f 0x1b2031ca1300c5 0x1424254406d8516) (w 0xf60aa803c835f 0x20ba054c1550151 0xddc41741b78a82 0x72e1a3882e838b)))))) (q (q (q (q (q (w 0x20ba0e7c2a7105d 0xaa441741dd8716 0x7ee155882e83e7 0x20ba101c5a3105d) (w 0x1684417420b8b3e 0x83e2ce882e841b 0x2552074c0e912a9 0x4d44aa40dd81ba)) (q (w 0x1360268954826b 0x2552095c12b12a9 0x38c1dc40ed81da 0x38e071813e842b) (w 0x4fe10781bb0419 0x2ae20ddc2750bbd 0x1a1433d8a1f09ea 0xa842f085e307d6))) (q (q (w 0x21408c8abb12da 0x83e01d815508f6 0x103c00280c709a9 0x31e3328809015e) (w 0x31c1d184bf0f55 0x199424280af081e 0x1ac4ef40c791aa 0x235432a86471446)) (q (w 0x131435f86c7114a 0x17fc0d1802880d7 0x2c640f281690c06 0x121440488a5016a) (w 0x2d623384eb085e 0x10fc111800f0195 0x2d42ef8683164a 0x10bc274835f0836)))) (q (q (q (w 0x8fc133846704f2 0x3e24c857d093e 0x2d607681ad04a1 0x27e20480a3013d) (w 0x20a437f85211365 0x5a613980110cda 0x153206fc0df0fe5 0x292c16c8953004a)) (q (w 0x9603784e10b12 0x3dc03282650f4d 0x15fc3ef81450bd6 0x2ec403785110ae2) (w 0xca032c169004a 0x1f141d084c7022e 0x160c253814f12a6 0x1bc0128bb100ca))) (q (q (w 0xeec003831c804b 0x254c3e282d70426 0x940b480450022 0x9610982d0800f) (w 0xeb40878105058d 0x7fc08a809b0176 0xe5c01281790046 0x1c1b583e30756)) (q (w 0x66c414866d0a42 0x226c008814f05b2 0x71416f400782d2 0x1e00380238396) (w 0x960db81cf0419 0xce0fd81f30135 0x1e9a022c1c50415 0xbdc0774065831a))))) (q (q (q (q (w 0x171c07a82d28177 0x43e23b871881ef 0x4561d782590619 0xab208bcbc30581) (w 0x51610c817106c6 0x99402c8bc70fd9 0x20fa0b4c0150e7e 0x120c38c887d08f2)) (q (w 0x73c0db820a82e3 0x4f609e8aa282f3 0xb0c16281e9084d 0x73e09a809a8347) (w 0x4ac09a81a90291 0xcac05d41498386 0x171c07b80f5045a 0x3de35d820a8177))) (q (q (w 0x6a205ac0dd0169 0xbcc16582c503f6 0x94407481908387 0x2840d4809b034a) (w 0x3b204dc1350256 0x37412881ad01a6 0x3a617982c10352 0x34e02680d301dd)) (q (w 0xc4a076c12d1051 0x1a7c0c341918386 0x4bc06741a58ee2 0x692097c2c50586) (w 0x4f61898033027a 0x1ca0d6c0e50589 0x6b4135890d0042 0x2409e81a50626)))) (q (q (q (w 0x43e087866c834b 0x16120d6c1ab0435 0xb1409782030676 0x5440ed412f9242) (w 0xc4c09e812e82a3 0x774022412f834a 0x2f605e8242808b 0x1c6209ec5530319)) (q (w 0x55e25f81cb02ae 0x6963ea80110fa5 0x70e434801110cd 0x6c4026817d0329) (w 0x1c1c3e3417d8366 0x6c64908582832b 0xdec35a82810735 0x72e1a081508367))) (q (q (w 0x220edc8910cd9 0x41406741dd84fa 0x3dc10682c50586 0x61a067cbdf0d76) (w 0x542082c66d1122 0x1be5ba858300de 0xb0c16581350065 0xcc09582c482a3)) (q (w 0x5440fe8229030f 0x7a60b5888c83cb 0x8a0f9c1e50ee1 0x242c06a4023820a) (w 0xc4c067840081ab 0x1c62067c105038a 0x2f7c07b40238046 0x4ae09581ce81ef))))))))) (q (q (q (q (q (q (q (q (w 0x160c2c280070395 0x72e08283131242 0x7720f2c1e50625 0x7763b881e50396) (w 0x7140e585571119 0x3dc5b041cb820a 0xf9405b86a502ae 0x4140e283131022)) (q (w 0x72c33681dd08f6 0x8ba011c023025e 0x9f406780230b8e 0x8e0ee869f0396) (w 0x8c3b881d302a1 0x8c0c840b78626 0x1b740d08810819f 0x33c07bc1490f8a))) (q (q (w 0x41633680230626 0x2b2437f82010d29 0x1f1436e8811153a 0x41406788290292) (w 0x8c189812f0cda 0x21aa067c17f0f4e 0x33c05b410593fa 0x136c0908550816f)) (q (w 0xc4c0ed8007021e 0x33e35d81ac800f 0x2de05b80070011 0x3f40fc81390065) (w 0xce01183130ee2 0x16ec44f808f0079 0x183400e88091156 0x2b427386070c1e)))) (q (q (q (w 0xf6048846d12ce 0x8c058816b0fa9 0xf9c01e40ad8626 0xf40b5885a807b) (w 0x2fc097866d015a 0x1aec5e840338066 0x11412a82c4807b 0x1e9c0198921007a)) (q (w 0xce0038313016e 0x1163d3803d03f1 0x1dc2056c3d5027d 0x2b410a4045808a) (w 0x1f540d0873c815b 0x77c05685848163 0x445aa81b1037e 0xbe459840ad9242))) (q (q (w 0x19e422980cb083e 0x12fc20486910bc2 0x94228883f05ba 0x4645648a1902f2) (w 0x11b4056873d0162 0x8c1898921085e 0x19b40aa89eb090a 0x832012c12f07ce)) (q (w 0x161410a83d5007a 0x248409781b1037e 0xc4c01281c50046 0x2dc3d380451022) (w 0x9601980230626 0x92019c10f0aa5 0x242c4204007800e 0xf62df8168804b))))) (q (q (q (q (w 0x21042348183021d 0xf4331895b0aa2 0x1e144a987d7036e 0x4bc24283130cda) (w 0x1eec42e81e90096 0x1e33680b7000e 0x98401ec9a11051 0x12142c18b5f0cda)) (q (w 0x11601189210f4e 0x248426d80cf03f1 0x55445d404b96aa 0x1bfc102804b0ee2) (w 0x53c5aa808b17aa 0x5cc3d380850336 0x248426f81ab1562 0x11436e809d007a))) (q (q (w 0x160c3d38b5f090a 0x4bc336892109be 0x2f0201ec0230626 0x229444f838309c6) (w 0x259c2fd86070c1a 0x10bc103847b02aa 0x78c5e0404582ce 0x186434285bb0c82)) (q (w 0x3ca025c42f0c2a 0x1845ca83790762 0x11402583370182 0x11ec0aa842f02ce) (w 0xf40044045840e 0x43c09e4007800e 0xf60118055031a 0x20404184b51781)))) (q (q (q (w 0x11ec331868d011e 0xf40044055810e 0x2bfc50f4007800e 0x20c50e8a57079e) (w 0x1a140c0403d93ae 0xfa403640819152 0x2024308808102ca 0x55435186ad0d4a)) (q (w 0x6a2041c49908f6 0xc4c0a881bd030e 0x8e003827b0046 0x2bc05382570b9d) (w 0x21606580c5006e 0x634011c0230f4d 0xecc0f98312810f 0x432003c023000e))) (q (q (w 0x216c4348b4d075e 0x1c5f480868047 0x21e3a780078cda 0x514095408b81da) (w 0xb0c09a80a0811f 0x26404f409d8596 0x2024146823901ce 0x1534003409991aa)) (q (w 0x39407a833e813f 0x2b619a8828814f 0x227c01e811307e9 0x58440485e71156) (w 0x181c307860d02c6 0x121410389670bf6 0x1ba01eca1905d6 0x1be414800912ea)))))) (q (q (q (q (q (w 0x1bc01082691689 0x19b423383348043 0x2c618286fe80df 0x22c01084e10065) (w 0xce037883e8043 0x246401081d30e0d 0x2d1a037c0070b5a 0x20fc4208001047a)) (q (w 0x2464076866d00de 0x1be01080070b5a 0x2de42d890b1065 0x253c060c335107d) (w 0x1dca037c0b700de 0x1be03787831216 0x19b4000855f0b05 0x11bc2498009000e))) (q (q (w 0x20a40968359098a 0x2044037866d000e 0x1ac0ca406f815a 0x7c27f8b1b0036) (w 0x74c003856107ca 0x126448c80150042 0x563368467085e 0x7c4050893f01a5)) (q (w 0x5413d82f30dea 0x842bc818d0f4e 0x4b400385ad1232 0xb200ac06f1052) (w 0x840e9800715be 0x1afc36488d50cfa 0x15841f2801f09fe 0x20443368499000e)))) (q (q (q (w 0x2464414812d002a 0x56003806f0b5a 0x3343c184e101a9 0x560378579002a) (w 0x2c52016c4b90855 0x184444e86850922 0x1be04686d90da2 0x2b6065882d0631)) (q (w 0x67c36e80271319 0x1f7c4f986d90b7e 0x75c3d381d3013a 0x4440fc827f000e) (w 0x672013c02101fa 0x3f4038805703a6 0x3fc5e840578042 0x9c07180570f4e))) (q (q (w 0x7e407e810303ae 0x1c2d689190042 0x3408240279022 0x1c415871f0cda) (w 0x3642081d70f4e 0x1c2b48a770209 0x11440a681ae80af 0xba41bf84670126)) (q (w 0x1b5403785d30c82 0x15a410480570da2 0x19b4233842f090a 0x1c415871f098a) (w 0x73a02bc841011a 0xab44a881f10202 0x14ec02b87df039a 0x75c3d3800d0fae))))) (q (q (q (q (w 0x8c40be400d8042 0x11bc24983090042 0xd643368007098a 0xdc08f80ac80af) (w 0xa44147802c80e3 0x1c336820900de 0x4d402f402d890a 0x734156821903e2)) (q (w 0x1f5c038802d0fbe 0x126c24a853900ae 0xb8c1ac846f026e 0x24640e9800d0612) (w 0x1c7c262866d08ce 0x1cfc04680071056 0x3601081d70f4e 0x4640dc818901b5))) (q (q (w 0x9c42e873f001a 0x4b42d680150cda 0x20a40eb87a7000e 0x104c59e80bc801b) (w 0x3419a4027854a 0x13a006c7711052 0x178433c86d10636 0xf942b0806708a2)) (q (w 0xa7407d8592805b 0x284c18d812915a2 0xb3c174837106e6 0x16fc34386550876) (w 0xac4481807911aa 0x1afc36586c50d8e 0x158408484ff011a 0x12143368499000e)))) (q (q (q (w 0x29dc1b681c0809f 0x3c35188d50aea 0x10bc23384c500d6 0x19b424c85610b5a) (w 0x844078705090a 0x20cc103812d000e 0x9fc2ef811680af 0x25c4288005018e)) (q (w 0x34202fc231000e 0x19dc16080130222 0x9fc14a82930bbe 0x1420780c70112) (w 0x27f404b885100be 0x1ccc0e9883300ae 0x246400687a7009e 0x840eb80150b5a))) (q (q (w 0x8c4414812d000e 0x2c9411180848027 0x16fc34284190c8e 0x8fc20888a50aea) (w 0x1a8c35686a50afa 0x1314567806b14fa 0x1c2b08021085e 0x11e410384850932)) (q (w 0x121a02bc3590cda 0x3140658293029a 0x16fc2c982e11266 0x1a8c35688d50c22) (w 0x158453e84e90832 0x81c2428499000e 0x1be1ac866d08f2 0xdc08f89c101f1))))))) (q (q (q (q (q (q (w 0x44c05584b0806f 0xc0401b842d080e 0x130c20580290c6a 0x17c1cf806f0992) (w 0x11741f483df08f2 0x1c143368007101e 0x1a9411189f8806f 0x2a02fc49909d2)) (q (w 0x2e42208683018e 0x12d402f84c307fa 0xfa401b808900fe 0xd6402b845d07be) (w 0x74c2b0801308f2 0x203c382866d0932 0x343d3804f0e66 0x75c00a85ad1232))) (q (q (w 0x20a409680070042 0xd5401f86f48017 0x214453b86d50c82 0x15e423384c513fa) (w 0x121433680070ac2 0x9a009c04f1066 0x20cc009817507ee 0xfa009c53b009e)) (q (w 0x1a8c37a88a506aa 0x1c2bc84c5159e 0x19b423c84850932 0x2c3e48013014a) (w 0x75c09687a7009e 0x246401081d31052 0x3400a80070b5a 0x2e003874f0ee2)))) (q (q (q (w 0x1392009c0871051 0x9e41480158a76 0x1e9c13380730fbd 0x21c48c818d0042) (w 0x21ac07080d6806f 0x1f5c19a828d11f2 0x1c336888d1082 0xfe01080730fbe)) (q (w 0x1444027c4e51051 0x2464013803f00ee 0x10c0458037010e 0x10740b8809e804f) (w 0x20a4045802709c2 0x4a013c027083a 0x9e3b88027078e 0xde28b8577008d))) (q (q (w 0x2ea01fc69f004d 0xf2c1a2404381ca 0xe5418a8a84808f 0x104318886a80bf) (w 0x1f140b6888d1082 0x19b436e8027007e 0x11c445404197a2 0x3940a7805e808f)) (q (w 0x540cc804101ea 0x182020c03f1052 0x12c19b80450a72 0x19b40aa8041064e) (w 0x543e286dd004e 0xfc4148011008e 0xfc41483210042 0x1060348888802b))))) (q (q (q (q (w 0x18a022c27b0029 0xf444d2829509fa 0x290c2be82af07de 0x16ec44f86c5143e) (w 0x182c46a876b0bce 0x259c303860f0c1a 0x1214091857906fa 0x81c266849902aa)) (q (w 0x19b400380270ac2 0x2840d482c0808f 0x3bc075804d01ba 0x1f12025c0e501ea) (w 0x12c03e86dd008e 0x1f7c02282bb0042 0x13a023c01504ce 0x744df404b8742))) (q (q (w 0x1a1c0a588d50d4e 0x197400ec4c50d06 0x99c02382310096 0xfc15d866d0932) (w 0x48c00380150ac2 0x102023c485004e 0x2f2401f8047025a 0x10601f8065002a)) (q (w 0x11601f804500c9 0xac01781270185 0xa5427e807b05da 0xfbc1e983d1134a) (w 0x290c2be8509055e 0x59450f8b791782 0x1b443b5889f0d8a 0x182c30a85e10bee)))) (q (q (q (w 0x1334303860f0c1a 0x1f1410389670152 0x12142b0857906fa 0x19b424c847b02aa) (w 0xd2a013c027000e 0xdc06f8829029e 0x1b74013829b034e 0x99c3ef839d00fa)) (q (w 0xcac18480150576 0x1e9c01080f50082 0x9e01f80450086 0x93c0508147058d) (w 0x22241b283510062 0x29c07a80e5004e 0x54020832b008a 0x20a200ac021007e))) (q (q (w 0xfc414402784c2 0x56189801504c2 0xae043826500c9 0x1f7a017c0870319) (w 0x364108402b8056 0x1bfa018c2890346 0xc40154037864e 0x1c00a85ad1232)) (q (w 0x68401b402b8042 0x4c07e87711592 0x19401580e50cda 0x1c00a85ad1232) (w 0xc636e8021010e 0xac01881490f89 0x1c00a85ad1232 0x2d40d4402b8042)))))) (q (q (q (q (q (w 0x1a1c0ec82248063 0x15f436586c50c22 0x1c2b0866d0932 0xac20e8012806f) (w 0x2c00ac0151022 0xba4481402b86fa 0x1c2b0866d0942 0x174003403f802a)) (q (w 0xdc38c40418056 0x3a405080d300fa 0xf942bc82670fbe 0x1e9c0aa8011002a) (w 0x19b4015802103ae 0x16b4020891905e6 0xc72021c00706fa 0xf8c18184bf02ba))) (q (q (w 0xd841de8735076a 0x1b1435286870cba 0x13fc04082dd0d7e 0x7c24c85e90e62) (w 0x9ec021817b02b2 0x541f280070ac2 0x1e9c0aa80110a92 0x19b4015804103ae)) (q (w 0x10b40b183dc803f 0x86414d81f48087 0x10940888043034a 0x103443380290982) (w 0x1b440168b6f081e 0xfc24b86150cf2 0x1f7c2288177030a 0x23456480670562)))) (q (q (q (w 0x55400f82670516 0x24640eb87a7090a 0xac02085490022 0x84336856107ca) (w 0x1c1be85ad002a 0xe43488462803f 0x54003866d0702 0x287c08380508057)) (q (w 0x179c44f8099087a 0x183c30683031012 0xac012402d8c0e 0x1c7c41587d70e7e) (w 0x541be801f001a 0x9641481d70f4e 0xae3ef823d0db9 0x2b7437f851b0071))) (q (q (w 0x29ac14686dd0496 0x121400f800d0cda 0x24640158209002a 0x1e9c003837d0b5a) (w 0xe6010882903ae 0x1f2c13f838103dd 0x92c56e82c50f8e 0x1ca4376800105e6)) (q (w 0x1e9c00f800d0cda 0xac2b4801503ae 0x16b448c8829004a 0xe4003802106fa) (w 0xb542cb8b588003 0xac1278001059e 0x121400385ad1232 0x20a40eb87a702aa))))) (q (q (q (q (w 0x34336847b0042 0x600a837d003e 0x21ac0ea81e10059 0x684103803d12ce) (w 0x1c7c3eb8841153a 0x1c0aa84850b5a 0xba41678ac9011a 0x75c3d38a1905d6)) (q (w 0x7c006847b1052 0xae336801506fa 0x5fc33680f717ad 0x246401081d70f4e) (w 0x405f80070b5a 0xdf400f800d1052 0x16b448c8149002a 0x6010800706fa))) (q (q (w 0x183c39a88ab1809 0x71c4b3873113fa 0x55411e84f90e52 0xf9c336801f001a) (w 0x1e9c0008091002a 0x20a4012802103ae 0x1c1be85ad1232 0x75c3d3800117a2)) (q (w 0x246401080b31052 0x96003837d0b5a 0x7541a18967095d 0x13e402a84eb0c22) (w 0x1b4435284850fbe 0x1645328ad103d6 0xb3c2f089d71426 0x244228867907c2)))) (q (q (q (w 0x408c815507ce 0x75c3d38a1905d2 0x9400f800d08f6 0x16b4414866d002a) (w 0xaa016c00706fa 0x9943ef802d12a2 0x1084051811b06c2 0x19e402c8a1303d6)) (q (w 0x114416786910bc2 0x2440128a190232 0x246423d800107ce 0x1e9c0aa80070b5a) (w 0x7c006882903ae 0x1c64336801506fa 0x5ba000c8290022 0x17c4202803503c2))) (q (q (w 0xdf42a5800a801b 0x4290866d002a 0x9c4084001800e 0xb742f4401f8002) (w 0xde4581839907b6 0x440840258762 0x17ac00f86dc804f 0xae23d8196803f)) (q (w 0x7e00f80210291 0x10f42278a4309f9 0x1b1430a85f70d0e 0x15f4040807f0112) (w 0x55424c852d006e 0x81c266866d08f6 0xa2016c0070ac2 0x235444f845b143e)))))))) (q (q (q (q (q (q (w 0x1c33686070c1a 0x17dc0ad4029802a 0x12640aa802d0102 0x592016c66d08f6) (w 0x158430380291012 0x1d42274029800e 0x12140368615087a 0xb41f48007040e)) (q (w 0x19b458b8153002a 0x5c00d83d8806b 0x1f401280350032 0xf7c1f4802912ce) (w 0x158410384cd005a 0x11ec04182bd02aa 0x54003866d0932 0x20a4096801f0f8a))) (q (q (w 0x4b200bc065004e 0x20a4003866d069e 0x2400b80650f8a 0x23e45568834802f) (w 0x20240b2845d018e 0x9741ed857d0d7e 0x7c00a80070ac2 0x661b0866d0932)) (q (w 0x6e1b083910ab5 0x1413f80310581 0x160108015000e 0x6c00281f70d29) (w 0x8404d801f0032 0x6343d388291792 0x312002c0ed004e 0x2c9411984190446)))) (q (q (q (w 0x1a1458e89df1446 0x1a9445288d50b7e 0x15f400786a30d5a 0x4010805700d6) (w 0x126421780150ac2 0x1c262866d08ce 0x5945438598801f 0x19b42178467001e)) (q (w 0x4ec15d800501da 0x7c00b818d0f4e 0x21c00487c5000e 0xa6c04781f0800b) (w 0x5e5038004801f 0x2fc010800f0fbd 0x5c00282670ee2 0x19b42a5800f803e))) (q (q (w 0x5e00480070a42 0x47c23285e50df9 0x84212811d09e2 0x16c0e14019802a) (w 0x540038409081e 0x20a200dc0011022 0x40918811155a 0x141d0800f002e)) (q (w 0x16fc58b8a5c804b 0xec18b86450c22 0x106400d83010316 0x19b42078411082e) (w 0x192200dc015000e 0x1a145218441174a 0xc9436c86d10c22 0xff42ed86330036))))) (q (q (q (q (w 0x121400384150816 0x6e0c2866d02aa 0x14a014c3d71051 0x28c5b680c90226) (w 0x63c0da815f049a 0xa40c5803b0326 0x110434685bf0bfa 0x86414d801b0862)) (q (w 0x6142bd82670fbe 0x1c2b082310576 0x541f483df0742 0x1e9c0aa801f004a) (w 0x5c0108005031a 0x132a00dc66d001e 0x1c38d883f09ea 0x1dbc246402d802a))) (q (q (w 0xd609a80488063 0x57c01881d10582 0x105c180802d1712 0x12640aa8025081e) (w 0x99c3ef829b0432 0x19b4007801f000e 0xff43198005002e 0xb600a83e907be)) (q (w 0xa5c07880350261 0xa401689a516de 0x8c415d84150c3e 0x12141f483df0ac2) (w 0x99c3ef829b0432 0x1e9c00a80070036 0xa60028017031a 0x2cec3438417063d)))) (q (q (q (w 0x1c01484c3143e 0x5542428025002a 0x3c00b818d0f4e 0xa6336801b0932) (w 0x18442fe815b00d9 0x6c01486d90da2 0x19b40c687a702aa 0xfa40078017003e)) (q (w 0x6e0138025002a 0x13242d580950019 0x1a1c0ad89bf1486 0x1b142fb86a50da2) (w 0x20433e807f0112 0x11ec09280370afa 0x55413380ed0932 0xaec0c687a7090a))) (q (q (w 0x5c0028231003e 0x5400385610cda 0x3b2006c01b001e 0x99c00e401b802e) (w 0x1e9c00d84990cba 0x1411882bb031a 0x1c2948561002e 0x19b4007800d08da)) (q (w 0x14ec09940058012 0x1c645d881ec8013 0x54010800b001b 0x19b400289a10017) (w 0x42a007c0070a42 0x3a00bcb710282 0x1c290866d0a96 0x6e5d8879a801f)))))) (q (q (q (q (w 0x140138bb10b11 0x231c08a8868803b 0xcc1eb87d50f06 0x54336846708f2) (w 0x50c0f34025800e 0x8e1eb80228053 0xd6a016c1e7000d 0x11941f88b090666)) (q (w 0x8414882ff0032 0x130c278811d0002 0x1c00a835909d2 0x1b6430e80168033) (w 0x1a8c170811d0032 0x181c31d86770d06 0x8c0608359005a 0x2fc15d80010286))) (q (q (w 0x824336813b0af2 0x9400e84930f4e 0x2c00a818d118e 0x6c003828d003e) (w 0x5e002800f004e 0x184430e82e10005 0x27cc0e486d906be 0xa3410480150cda)) (q (w 0x155c38d4003800e 0x231c0018143002e 0x1c00a818d0f4e 0x2c012801d0926) (w 0x1400780270036 0x9a001c7c5003e 0x6ca005c021001a 0x2c3403e851705ba)))) (q (q (q (w 0x181c34189670056 0x6fc0ef802908f6 0x6343d385890926 0x7c3368a6b118e) (w 0x84013801b1762 0x14007800b0006 0x5243e28007002a 0xe18982cd0042)) (q (w 0x6ea002c3350025 0xc207826d015e 0x1a52005c007002a 0xb64005814f15de) (w 0x4c130812d0dba 0x1f14002802f0f4e 0x1dc2002c0011022 0x2604388290012))) (q (q (w 0x156447c83bf0161 0x24005c007002a 0x21c414812d0a76 0x1c641a6820e8013) (w 0x9841eb86dd0dfe 0x5433680130022 0x1c0c687a70006 0xe0028009010e)) (w 0x4429d800b0e31 0x204400280030026 0x66c22582cd0002 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h64 h66 h73 h81 h82 h92 h113 h116 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2320383 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4074,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1227,Z2374,Z3545⟩,⟨⟨Z444,Z4157,Z444,Z444⟩,Z1557,Z2663,Z3764⟩,⟨(R u71 Z736 71),Z1791,(R u57 Z2922 57),Z3919⟩,⟨Z971,Z2126,(R (R Z3205 u122 122) u128 128),Z3995⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4094,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1296,(R (R Z2458 u44 44) u64 64),Z3613⟩,⟨(R (R Z491 u66 66) u73 73),Z1583,Z2770,Z3823⟩,⟨Z777,(R Z1868 u116 116),(R u57 Z3000 57),Z3936⟩,⟨Z1028,(R Z2191 u44 44),(R Z3260 u128 128),Z4017⟩⟩,⟨⟨⟨Z184,Z4112,Z184,Z184⟩,Z1367,(R Z2563 u58 58),Z3656⟩,⟨Z548,(R (R Z1653 u92 92) u94 94),Z2807,Z3874⟩,⟨(R u1 Z814 1),(R u101 Z1939 101),(R u121 Z3038 121),Z3960⟩,⟨(R u71 Z1161 71),Z2264,Z3351,Z4035⟩⟩,⟨⟨⟨Z334,Z4140,Z334,Z334⟩,(R u30 Z1504 30),(R (R Z2644 u113 113) u116 116),Z3713⟩,⟨(R (R Z647 u69 69) u73 73),Z1724,Z2859,Z3898⟩,⟨Z919,Z2034,(R u57 Z3106 57),Z3977⟩,⟨Z1201,Z2333,Z3433,Z4055⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),Z4080,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u81 81)⟩,(R u57 Z1242 57),Z2382,Z3564⟩,⟨⟨Z454,Z4162,Z454,Z454⟩,Z1564,Z2667,Z3780⟩,⟨(R u71 Z745 71),Z1818,(R u57 Z2926 57),Z3923⟩,⟨Z989,(R (R Z2141 u44 44) u58 58),(R (R (R Z3210 u94 94) u122 122) u128 128),Z3999⟩⟩,⟨⟨⟨Z152,Z4098,Z152,Z152⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2482 u128 128),Z3617⟩,⟨Z497,Z1588,Z2784,Z3829⟩,⟨Z785,(R u101 Z1892 101),(R u57 Z3010 57),Z3943⟩,⟨(R (R Z1072 u69 69) u81 81),Z2217,Z3318,Z4022⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4116,(R Z189 u66 66),(R Z189 u66 66)⟩,(R Z1391 u92 92),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122),Z3663⟩,⟨(R (R Z571 u28 28) u44 44),(R (R Z1657 u92 92) u128 128),Z2815,Z3878⟩,⟨Z868,(R u37 (R u7 Z1974 7) 37),Z3052,Z3964⟩,⟨(R u71 Z1169 71),Z2268,Z3384,Z4041⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4144,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u30 Z1509 30),Z2649,Z3719⟩,⟨Z680,Z1729,(R Z2880 u64 64),Z3902⟩,⟨Z932,Z2059,(R u57 Z3118 57),Z3982⟩,⟨Z1206,Z2343,Z3439,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4086,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u57 Z1250 57),Z2392,Z3570⟩,⟨Z459,Z1569,(R u101 Z2736 101),Z3786⟩,⟨Z758,(R Z1839 u44 44),(R u121 Z2935 121),Z3928⟩,⟨(R Z995 u28 28),Z2156,(R Z3232 u64 64),Z4005⟩⟩,⟨⟨⟨Z156,Z4103,Z156,Z156⟩,Z1341,(R u57 Z2493 57),Z3632⟩,⟨Z509,Z1592,Z2792,Z3835⟩,⟨Z796,(R u37 Z1907 37),(R u57 Z3014 57),Z3948⟩,⟨(R (R Z1124 u82 82) u94 94),Z2252,Z3324,Z4027⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4132,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1494 u94 94),Z2613,Z3689⟩,⟨Z590,(R u37 (R u1 Z1672 1) 37),Z2829,Z3882⟩,⟨Z877,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u188 188),Z3968⟩,⟨Z1182,(R u37 Z2278 37),Z3390,Z4045⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4148,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1513 30),Z2654,Z3742⟩,⟨Z705,Z1749,(R Z2885 u64 64),Z3908⟩,⟨Z948,(R u57 Z2070 57),(R u121 Z3138 121),Z3986⟩,⟨Z1215,Z2354,Z3500,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4090,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1274 121),Z2439,Z3577⟩,⟨Z482,Z1577,Z2764,Z3792⟩,⟨Z771,(R Z1844 u44 44),(R u121 Z2941 121),Z3932⟩,⟨(R (R Z1019 u82 82) u116 116),(R Z2167 u122 122),(R Z3236 u64 64),Z4010⟩⟩,⟨⟨⟨Z160,Z4108,Z160,Z160⟩,(R Z1363 u28 28),Z2541,Z3651⟩,⟨Z538,Z1604,Z2797,Z3861⟩,⟨Z801,(R u101 Z1934 101),(R u121 Z3028 121),Z3955⟩,⟨(R u7 Z1139 7),Z2259,Z3333,Z4031⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4136,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1498 u94 94),Z2619,Z3707⟩,⟨(R Z597 u92 92),(R u101 (R u65 Z1698 65) 101),Z2850,Z3886⟩,⟨Z882,Z2028,(R (R (R Z3101 u92 92) u122 122) u128 128),Z3973⟩,⟨Z1193,(R u101 Z2311 101),Z3425,Z4049⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4153,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u30 Z1518 30),Z2659,Z3759⟩,⟨(R u7 Z722 7),Z1765,(R (R Z2911 u116 116) u128 128),Z3913⟩,⟨(R Z964 u81 81),(R u121 Z2093 121),Z3158,Z3991⟩,⟨Z1222,Z2368,Z3510,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4076,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1228,Z2375,Z3546⟩,⟨⟨Z450,Z4158,Z450,Z450⟩,Z1560,Z2664,Z3775⟩,⟨(R u71 Z739 71),Z1799,(R u57 Z2923 57),Z3920⟩,⟨Z973,Z2135,(R (R (R Z3206 u94 94) u122 122) u128 128),Z3996⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4095,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u30 Z1305 30),(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨Z493,Z1584,Z2771,Z3826⟩,⟨Z778,(R Z1869 u116 116),(R u57 Z3001 57),Z3938⟩,⟨(R Z1044 u5 5),(R Z2193 u44 44),(R Z3261 u128 128),Z4018⟩⟩,⟨⟨⟨Z186,Z4113,Z186,Z186⟩,(R Z1388 u92 92),(R Z2565 u58 58),Z3658⟩,⟨(R Z567 u28 28),(R (R (R Z1654 u92 92) u94 94) u128 128),Z2808,Z3875⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1962 7) 37),(R u121 Z3039 121),Z3961⟩,⟨(R u71 Z1163 71),Z2265,Z3352,Z4036⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4141,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u30 Z1505 30),(R Z2645 u116 116),Z3715⟩,⟨Z652,Z1726,Z2863,Z3899⟩,⟨Z922,Z2054,(R u57 Z3111 57),Z3978⟩,⟨Z1202,Z2340,Z3434,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4083,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u57 Z1244 57),Z2383,Z3566⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,Z1565,Z2671,Z3782⟩,⟨(R u71 Z748 71),Z1819,(R u57 Z2927 57),Z3924⟩,⟨(R Z992 u28 28),(R Z2142 u58 58),Z3211,Z4002⟩⟩,⟨⟨⟨Z153,Z4099,Z153,Z153⟩,(R (R (R Z1338 u82 82) u92 92) u122 122),(R Z2484 u128 128),Z3618⟩,⟨Z499,Z1589,Z2788,Z3830⟩,⟨Z787,(R u101 Z1898 101),(R u57 Z3011 57),Z3945⟩,⟨Z1076,Z2220,Z3319,Z4024⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4119,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1392 u92 92),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122),Z3665⟩,⟨(R (R Z572 u28 28) u44 44),(R (R (R Z1658 u92 92) u94 94) u128 128),Z2817,Z3879⟩,⟨Z871,(R u101 (R u71 Z1988 71) 101),(R (R (R (R Z3073 u44 44) u58 58) u64 64) u188 188),Z3965⟩,⟨(R u71 Z1172 71),Z2269,Z3385,Z4042⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4145,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u30 Z1510 30),Z2650,Z3721⟩,⟨(R Z701 u94 94),Z1732,(R Z2881 u64 64),Z3904⟩,⟨Z935,Z2060,(R u121 Z3132 121),Z3983⟩,⟨Z1209,Z2344,Z3469,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4087,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u57 Z1251 57),Z2430,Z3572⟩,⟨Z460,Z1571,Z2753,Z3787⟩,⟨Z765,(R Z1840 u44 44),(R u121 Z2937 121),Z3929⟩,⟨(R Z996 u28 28),Z2158,(R Z3233 u64 64),Z4006⟩⟩,⟨⟨⟨Z157,Z4105,Z157,Z157⟩,Z1358,(R u57 Z2497 57),Z3633⟩,⟨Z512,Z1594,Z2793,Z3837⟩,⟨Z797,(R u37 Z1910 37),(R u57 Z3015 57),Z3951⟩,⟨(R (R Z1128 u82 82) u94 94),Z2255,Z3327,Z4028⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4133,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1495 u94 94),Z2615,Z3696⟩,⟨(R Z593 u92 92),(R u37 (R u1 Z1677 1) 37),Z2837,Z3883⟩,⟨Z878,Z2011,(R (R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64) u188 188),Z3969⟩,⟨Z1187,(R u37 Z2285 37),Z3397,Z4046⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4149,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u30 Z1514 30),Z2655,Z3746⟩,⟨(R u7 Z710 7),Z1755,(R (R Z2906 u116 116) u128 128),Z3909⟩,⟨Z950,(R u57 Z2074 57),(R u121 Z3144 121),Z3987⟩,⟨Z1217,Z2361,Z3505,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4091,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1282 u73 73) u81 81),Z2450,Z3578⟩,⟨Z485,Z1580,Z2765,Z3795⟩,⟨Z774,Z1862,(R u121 Z2944 121),Z3933⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R Z2168 u122 122),Z3237,Z4011⟩⟩,⟨⟨⟨Z161,Z4109,Z161,Z161⟩,(R Z1364 u28 28),Z2557,Z3652⟩,⟨(R Z540 u73 73),Z1606,Z2799,Z3866⟩,⟨Z803,(R u101 Z1936 101),(R u121 Z3029 121),Z3956⟩,⟨(R u7 Z1146 7),Z2260,Z3335,Z4032⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4137,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u30 Z1501 30),(R (R Z2641 u113 113) u116 116),Z3708⟩,⟨(R Z598 u92 92),(R u101 (R u65 Z1703 65) 101),Z2855,Z3895⟩,⟨Z884,Z2029,(R (R (R Z3102 u92 92) u116 116) u122 122),Z3974⟩,⟨Z1195,Z2329,Z3427,Z4050⟩⟩,⟨⟨⟨Z410,Z4154,Z410,Z410⟩,(R u30 Z1519 30),Z2660,Z3760⟩,⟨(R u7 Z723 7),Z1773,(R u57 Z2919 57),Z3914⟩,⟨(R Z966 u81 81),(R u121 Z2096 121),(R u30 Z3178 30),Z3992⟩,⟨Z1223,Z2369,Z3512,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4077,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1235,Z2376,Z3550⟩,⟨⟨Z452,Z4160,Z452,Z452⟩,Z1562,Z2665,Z3776⟩,⟨(R u71 Z740 71),Z1813,(R u57 Z2924 57),Z3921⟩,⟨Z976,(R (R Z2138 u44 44) u58 58),(R (R (R Z3207 u94 94) u122 122) u128 128),Z3997⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4096,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨Z494,Z1585,Z2780,Z3827⟩,⟨Z779,(R u37 (R Z1888 u5 5) 37),(R u57 Z3002 57),Z3939⟩,⟨Z1051,(R Z2194 u44 44),(R Z3262 u128 128),Z4019⟩⟩,⟨⟨⟨Z187,Z4114,Z187,Z187⟩,(R Z1389 u92 92),(R Z2567 u58 58),Z3660⟩,⟨(R (R Z569 u28 28) u44 44),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2811,Z3876⟩,⟨Z833,(R u37 (R u7 Z1971 7) 37),(R u121 Z3040 121),Z3962⟩,⟨(R u71 Z1165 71),Z2266,Z3353,Z4037⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4142,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u30 Z1506 30),(R Z2646 u113 113),Z3716⟩,⟨Z670,Z1727,Z2866,Z3900⟩,⟨Z924,Z2055,(R u57 Z3116 57),Z3980⟩,⟨Z1203,Z2341,Z3436,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4084,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u57 Z1245 57),Z2385,Z3568⟩,⟨⟨Z456,Z4165,Z456,Z456⟩,Z1566,Z2722,Z3783⟩,⟨(R u71 Z749 71),Z1822,(R u57 Z2928 57),Z3926⟩,⟨Z993,(R (R Z2143 u44 44) u58 58),Z3225,Z4003⟩⟩,⟨⟨⟨Z154,Z4100,Z154,Z154⟩,(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z2487 u128 128),Z3619⟩,⟨Z500,Z1590,Z2790,Z3832⟩,⟨Z790,(R u101 Z1899 101),(R u57 Z3012 57),Z3946⟩,⟨Z1105,Z2222,Z3321,Z4025⟩⟩,⟨⟨⟨Z287,Z4122,Z287,Z287⟩,Z1393,(R (R (R Z2593 u82 82) u116 116) u122 122),Z3666⟩,⟨Z577,Z1659,Z2821,Z3880⟩,⟨Z873,(R u101 (R u71 Z1997 71) 101),(R (R (R (R Z3074 u28 28) u58 58) u64 64) u188 188),Z3966⟩,⟨(R u71 Z1174 71),Z2271,Z3386,Z4043⟩⟩,⟨⟨⟨Z360,Z4146,Z360,Z360⟩,(R u30 Z1511 30),Z2651,Z3722⟩,⟨(R Z702 u94 94),Z1734,(R Z2883 u64 64),Z3905⟩,⟨Z940,Z2064,(R u121 Z3136 121),Z3984⟩,⟨Z1210,Z2345,Z3479,Z4063⟩⟩⟩,⟨⟨⟨⟨Z88,Z4088,Z88,Z88⟩,(R u121 Z1265 121),Z2435,Z3574⟩,⟨Z478,Z1572,Z2754,Z3789⟩,⟨Z768,(R Z1842 u44 44),(R u121 Z2938 121),Z3930⟩,⟨(R (R Z1017 u82 82) u92 92),(R Z2164 u122 122),(R Z3234 u64 64),Z4008⟩⟩,⟨⟨⟨Z158,Z4106,Z158,Z158⟩,Z1359,(R u57 Z2499 57),Z3644⟩,⟨Z515,Z1595,Z2794,Z3841⟩,⟨Z798,(R u37 Z1913 37),(R u121 Z3026 121),Z3952⟩,⟨(R u7 Z1135 7),Z2257,Z3328,Z4029⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4134,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1496 u94 94),Z2616,Z3701⟩,⟨Z594,(R u37 (R u1 Z1678 1) 37),Z2839,Z3884⟩,⟨Z879,Z2022,(R (R (R Z3099 u116 116) u122 122) u128 128),Z3971⟩,⟨Z1189,(R u101 Z2304 101),Z3408,Z4047⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4150,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u30 Z1516 30),Z2657,Z3756⟩,⟨(R u7 Z713 7),(R Z1760 u66 66),(R (R Z2907 u116 116) u128 128),Z3910⟩,⟨Z952,(R u57 Z2076 57),(R u121 Z3149 121),Z3988⟩,⟨Z1219,Z2365,Z3508,Z4067⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4092,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1288,(R (R Z2456 u44 44) u64 64),Z3579⟩,⟨(R (R Z487 u66 66) u73 73),Z1581,Z2766,Z3801⟩,⟨Z775,(R Z1865 u116 116),(R (R u121 (R Z2945 u113 113) 121) u122 122),Z3934⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z2169 u122 122),(R Z3258 u128 128),Z4012⟩⟩,⟨⟨⟨Z163,Z4110,Z163,Z163⟩,(R Z1365 u28 28),Z2560,Z3653⟩,⟨(R Z541 u73 73),(R u30 Z1609 30),Z2802,Z3868⟩,⟨Z804,(R u101 Z1937 101),(R u121 Z3036 121),Z3957⟩,⟨(R u7 Z1148 7),Z2261,Z3337,Z4033⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4138,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u30 Z1502 30),(R (R Z2642 u113 113) u116 116),Z3710⟩,⟨Z628,Z1712,Z2856,Z3896⟩,⟨Z887,Z2030,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128),Z3975⟩,⟨Z1199,Z2330,Z3430,Z4051⟩⟩,⟨⟨⟨Z440,Z4155,Z440,Z440⟩,(R u30 Z1520 30),Z2661,Z3762⟩,⟨(R u7 Z725 7),Z1787,(R u57 Z2920 57),Z3915⟩,⟨(R Z969 u81 81),Z2117,(R (R Z3179 u58 58) u64 64),Z3993⟩,⟨Z1225,Z2371,Z3515,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4079,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1239 57),Z2377,Z3563⟩,⟨⟨Z453,Z4161,Z453,Z453⟩,Z1563,Z2666,Z3778⟩,⟨(R u71 Z742 71),Z1814,(R u57 Z2925 57),Z3922⟩,⟨Z986,(R (R Z2140 u44 44) u58 58),(R (R Z3209 u94 94) u122 122),Z3998⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),Z2465,Z3616⟩,⟨Z496,Z1586,Z2781,Z3828⟩,⟨Z782,(R u101 Z1890 101),(R u57 Z3003 57),Z3942⟩,⟨Z1058,(R Z2195 u44 44),Z3317,Z4021⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4115,(R Z188 u66 66),(R Z188 u66 66)⟩,(R Z1390 u92 92),(R (R (R Z2588 u113 113) u116 116) u122 122),Z3661⟩,⟨(R (R Z570 u28 28) u44 44),(R (R Z1656 u94 94) u128 128),Z2813,Z3877⟩,⟨Z866,(R u37 (R u7 Z1973 7) 37),(R u121 Z3041 121),Z3963⟩,⟨(R u71 Z1167 71),Z2267,Z3382,Z4038⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4143,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u30 Z1507 30),Z2648,Z3718⟩,⟨Z679,Z1728,Z2869,Z3901⟩,⟨Z926,Z2056,(R u57 Z3117 57),Z3981⟩,⟨Z1205,Z2342,Z3437,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4085,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u57 Z1248 57),Z2388,Z3569⟩,⟨⟨Z458,Z4167,Z458,Z458⟩,Z1568,(R u101 Z2729 101),Z3784⟩,⟨(R u71 Z751 71),Z1831,(R (R u57 Z2929 57) u58 58),Z3927⟩,⟨(R Z994 u28 28),Z2154,Z3231,Z4004⟩⟩,⟨⟨⟨Z155,Z4102,Z155,Z155⟩,(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R u57 Z2490 57),Z3620⟩,⟨Z503,Z1591,Z2791,Z3833⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),(R u57 Z3013 57),Z3947⟩,⟨(R (R Z1123 u82 82) u94 94),Z2251,Z3322,Z4026⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4124,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1447,Z2594,Z3670⟩,⟨Z585,(R u37 (R u1 Z1666 1) 37),Z2824,Z3881⟩,⟨Z875,(R u101 (R u71 Z1999 71) 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64) u188 188),Z3967⟩,⟨(R u71 Z1175 71),Z2272,Z3388,Z4044⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4147,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u30 Z1512 30),Z2653,Z3724⟩,⟨(R Z704 u94 94),Z1735,(R Z2884 u64 64),Z3906⟩,⟨Z943,(R u57 Z2067 57),(R u121 Z3137 121),Z3985⟩,⟨Z1213,Z2351,Z3488,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4089,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u121 Z1268 121),Z2437,Z3575⟩,⟨Z479,Z1574,Z2758,Z3791⟩,⟨Z770,(R Z1843 u44 44),(R u121 Z2940 121),Z3931⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R Z2166 u122 122),(R Z3235 u64 64),Z4009⟩⟩,⟨⟨⟨Z159,Z4107,Z159,Z159⟩,(R Z1362 u28 28),(R u57 Z2503 57),Z3645⟩,⟨Z519,Z1603,Z2796,Z3854⟩,⟨Z800,(R u101 Z1932 101),(R u121 Z3027 121),Z3954⟩,⟨(R u7 Z1137 7),Z2258,Z3331,Z4030⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4135,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1497 u94 94),Z2618,Z3703⟩,⟨(R Z596 u92 92),(R u101 (R u65 Z1692 65) 101),Z2841,Z3885⟩,⟨Z880,Z2025,(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128),Z3972⟩,⟨Z1191,(R u101 Z2310 101),Z3424,Z4048⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4151,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u30 Z1517 30),Z2658,Z3758⟩,⟨(R u7 Z714 7),(R Z1761 u66 66),(R (R Z2910 u116 116) u128 128),Z3912⟩,⟨Z961,Z2086,(R u121 Z3150 121),Z3990⟩,⟨Z1220,Z2367,Z3509,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4093,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u30 Z1293 30),(R Z2457 u44 44),Z3610⟩,⟨(R (R Z488 u66 66) u73 73),Z1582,Z2767,Z3820⟩,⟨Z776,(R Z1867 u116 116),Z2999,Z3935⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z2170,(R Z3259 u128 128),Z4013⟩⟩,⟨⟨⟨Z164,Z4111,Z164,Z164⟩,(R Z1366 u28 28),(R Z2562 u58 58),Z3654⟩,⟨Z546,(R (R Z1631 u28 28) u64 64),Z2806,Z3873⟩,⟨Z806,(R u101 Z1938 101),(R u121 Z3037 121),Z3958⟩,⟨(R u7 Z1149 7),Z2263,Z3339,Z4034⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4139,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u30 Z1503 30),(R (R Z2643 u113 113) u116 116),Z3712⟩,⟨Z635,Z1723,Z2858,Z3897⟩,⟨Z917,Z2031,Z3105,Z3976⟩,⟨Z1200,Z2332,Z3432,Z4052⟩⟩,⟨⟨⟨Z443,Z4156,Z443,Z443⟩,Z1553,Z2662,Z3763⟩,⟨(R u71 Z733 71),Z1788,(R u57 Z2921 57),Z3916⟩,⟨Z970,Z2122,Z3192,Z3994⟩,⟨Z1226,Z2372,Z3519,Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
