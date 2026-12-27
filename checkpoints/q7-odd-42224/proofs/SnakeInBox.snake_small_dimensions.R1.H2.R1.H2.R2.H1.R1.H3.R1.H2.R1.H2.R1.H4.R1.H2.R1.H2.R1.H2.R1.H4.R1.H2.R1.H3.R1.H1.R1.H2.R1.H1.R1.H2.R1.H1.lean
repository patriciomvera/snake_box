import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 125356808634426) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607889) (lf 68725987057749) (lf 140203706269886)) (node (node (lf 1812127763) (lf 16644735060) (lf 1812127763) (lf 1812127763)) (lf 140200551866527) (lf 107598382910851810972958756) (lf 3375425)) (node (lf 14966595743) (lf 8560262142083443753096) (lf 9224444023324234498218) (lf 3539325)) (node (lf 11879653543) (lf 14832804051) (lf 1085498367919587504) (lf 15033663584))) (node (node (node (lf 1155205) (lf 131954281152576) (lf 1155205) (lf 1155205)) (lf 1581239) (lf 9298167940976811344076) (lf 3252619)) (node (node (lf 30238247673875) (lf 126459138850916) (lf 30238247673875) (lf 30238247673875)) (lf 106115624206496) (lf 128108608643239) (lf 3260747)) (node (lf 123705863954585) (lf 15906513101) (lf 132507057873069) (lf 13422878792)) (node (lf 59926672416811) (lf 972895731106496662) (lf 111830139851395718072385586) (lf 116559507521576))) (node (node (node (lf 110512261177481) (lf 16912449603) (lf 110512261177481) (lf 110512261177481)) (lf 138001528610971) (lf 8265145767599913156766) (lf 3326223)) (node (lf 10330573015638421454856) (lf 125907840344261) (lf 62129454227497) (lf 3162463)) (node (lf 24741763391523) (lf 1712209) (lf 8855504637150434525356) (lf 17046757502)) (node (lf 7449600047) (lf 123709622509769) (lf 2056315) (lf 117659287601196))) (node (node (node (lf 1695919) (lf 14362992726) (lf 1695919) (lf 1695919)) (lf 69823350956087) (lf 1859683) (lf 3522857)) (node (lf 121506572230797) (lf 8486430125394151096454) (lf 136905372803241) (lf 3244397)) (node (lf 127005875298467) (lf 5839167571) (lf 140203773452463) (lf 126454038577176)) (node (lf 62126769446957) (lf 9150593986187708924056) (lf 114852565098911132447113276) (lf 123157516910646)))) (node (node (node (node (lf 1597573) (lf 138550948364346) (lf 1597573) (lf 1597573)) (lf 3691405347) (lf 139103322218715) (lf 8523849793)) (node (node (lf 10403111059) (lf 125358687682646) (lf 10403111059) (lf 10403111059)) (lf 9371810785588751548590) (lf 130307497681093) (lf 3547567)) (node (lf 12819095703) (lf 1794255) (lf 59930565189677) (lf 10201653272)) (node (lf 58827831877675) (lf 1761367) (lf 974965) (lf 2031772))) (node (node (node (lf 188423) (lf 13423370312) (lf 188423) (lf 188423)) (lf 16711606441) (lf 69825498701911) (lf 3416479)) (node (node (lf 47832447000599) (lf 139653278580836) (lf 47832447000599) (lf 47832447000599)) (lf 811075) (lf 1071984270166999206) (lf 3375445)) (node (lf 123708011454621) (lf 13758931085) (lf 139104396091621) (lf 14362402902)) (node (lf 97318390292621) (lf 53332287348821) (lf 16779067602) (lf 126455112319016))) (node (node (node (lf 1207006482650996740) (lf 13893173320) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 137451504222362) (lf 6510338081) (lf 3424537)) (node (lf 1269787) (lf 125908377247941) (lf 136904835916005) (lf 3375461)) (node (lf 55528088969221) (lf 132505178579145) (lf 1957999) (lf 100065759117336)) (node (lf 11745452199) (lf 119311441666201) (lf 8255266875) (lf 131952938975276))) (node (node (node (lf 5435957261) (lf 16107823216) (lf 5435957261) (lf 5435957261)) (lf 69823216672815) (lf 7181492323) (lf 3522861)) (node (lf 990879889489084556) (lf 99135754527527676485877768) (lf 9150634525732254580904) (lf 3482023)) (node (lf 8486322024707362447494) (lf 14698586323) (lf 1974385) (lf 139648178307096)) (node (lf 97318524526761) (lf 14967087323) (lf 139105000063196) (lf 16644489270)))) (node (node (node (node (lf 1597587) (lf 109964048269376) (lf 1597587) (lf 1597587)) (lf 34638307581975) (lf 139103322218709) (lf 8389533793)) (node (node (lf 1745043) (lf 138552827412566) (lf 1745043) (lf 1745043)) (lf 1581121) (lf 129757741859012) (lf 3408201)) (node (lf 1318945) (lf 1925339) (lf 68727060930605) (lf 11543830572)) (node (lf 129204227498147) (lf 103367511405016791359471638) (lf 974947) (lf 100066832859176))) (node (node (node (lf 1237127) (lf 15033172035) (lf 1237127) (lf 1237127)) (lf 2039977) (lf 140202833862875) (lf 3522821)) (node (node (lf 118209782210711) (lf 139653412798566) (lf 118209782210711) (lf 118209782210711)) (lf 1859779) (lf 1908841) (lf 3490133)) (node (lf 8265006124671490523280) (lf 8707854109071898083468) (lf 139104396091565) (lf 15436144742)) (node (lf 96768634470540) (lf 48934106505241) (lf 8523800679) (lf 139649252048936))) (node (node (node (lf 918828891648401540) (lf 125357748158536) (lf 918828891648401540) (lf 918828891648401540)) (lf 68723839311917) (lf 123709890961569) (lf 3178785)) (node (lf 102814874558611) (lf 8412670170696942895236) (lf 132506789404841) (lf 3506533)) (node (lf 30239724216359) (lf 132506252353737) (lf 61030076833839) (lf 13087473688)) (node (lf 16040452263) (lf 123709622493337) (lf 16980598971) (lf 102266795671606))) (node (node (node (lf 14026940557) (lf 16913129596) (lf 14026940557) (lf 14026940557)) (lf 106115691405471) (lf 15369789603) (lf 3473719)) (node (lf 4228128799) (lf 128107132035271) (lf 7181459499) (lf 3252619)) (node (lf 57727649128487) (lf 8043744303020015894674) (lf 132507192107217) (lf 12483526714)) (node (lf 132504104607919) (lf 14967070931) (lf 115457101795695841518534718) (lf 12482797626)))) (node (node (node (node (lf 4630618117) (lf 117660629778496) (lf 4630618117) (lf 4630618117)) (lf 11437512780695877238806) (lf 139103322218653) (lf 3162371)) (node (node (lf 1745053) (lf 131956428636256) (lf 1745053) (lf 1745053)) (lf 4362477601) (lf 108203214782563847118798886) (lf 3539273)) (node (lf 53330676293657) (lf 6241755205) (lf 68726792233005) (lf 12483354682)) (node (lf 1053937981860438178) (lf 122610110881943) (lf 1007667) (lf 13087604776))) (node (node (node (lf 22541666164741) (lf 16107044931) (lf 22541666164741) (lf 22541666164741)) (lf 1531963) (lf 140202833862815) (lf 3162383)) (node (node (lf 1253401) (lf 16913465468) (lf 1253401) (lf 1253401)) (lf 55530236715013) (lf 62129454243913) (lf 3473751)) (node (lf 11476983971) (lf 1712335) (lf 130307497500845) (lf 2031751)) (node (lf 129754184654988) (lf 53332287234073) (lf 7986798647) (lf 13087637548))) (node (node (node (lf 1433745) (lf 138551887888456) (lf 1433745) (lf 1433745)) (lf 35738356244511) (lf 1013431976714764448) (lf 3408169)) (node (lf 981886983952621714) (lf 98530627489893313900199942) (lf 132506789388489) (lf 3457383)) (node (lf 88859811120685952352403462) (lf 8855446076609906966728) (lf 140203907735783) (lf 116558433779736)) (node (lf 35737416622121) (lf 136904298930329) (lf 16846250171) (lf 12214460470))) (node (node (node (lf 14027071633) (lf 123159530176596) (lf 14027071633) (lf 14027071633)) (lf 105015911309487) (lf 8634112179769926238370) (lf 3391803)) (node (lf 6375858207) (lf 8560262142083443769540) (lf 16846266603) (lf 3375485)) (node (lf 10920940892388331929636) (lf 12544308438262711230546) (lf 132507191877809) (lf 1278031)) (node (lf 132504104607917) (lf 16846119067) (lf 140203773386943) (lf 13893058618))))) (node (node (node (node (node (lf 1106053) (lf 126456320278586) (lf 1106053) (lf 1106053)) (lf 7084346957107568115856) (lf 68725718556749) (lf 1148555359906676926)) (node (node (lf 10109185075051814371347) (lf 138552693194836) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 140200551833775) (lf 107598678058756990325784612) (lf 3408193)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 1941613) (lf 3383707)) (node (lf 1400875) (lf 14832836821) (lf 1085498367919390896) (lf 15302099044))) (node (node (node (lf 13221601413) (lf 16644571200) (lf 13221601413) (lf 13221601413)) (lf 1499305) (lf 8265136760400524181660) (lf 3285391)) (node (node (lf 47830433718291) (lf 131956697071716) (lf 47830433718291) (lf 47830433718291)) (lf 565315) (lf 131407277777095) (lf 3293515)) (node (lf 123708011454623) (lf 14027432077) (lf 139104127639781) (lf 1695879)) (node (lf 59926403964965) (lf 999917878962077846) (lf 2056419) (lf 117659019165736))) (node (node (node (lf 6198790635083801870468) (lf 16913031292) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 104466155389082) (lf 9371950412022486253726) (lf 3358995)) (node (lf 1261056276323049480) (lf 125908377215173) (lf 57731139051561) (lf 3211615)) (node (lf 55528088969251) (lf 62127843385361) (lf 9298240007368015970476) (lf 10470227992)) (node (lf 11879702695) (lf 136904298930391) (lf 8523849851) (lf 123156845821996))) (node (node (node (lf 927837191354318982) (lf 15033172047) (lf 927837191354318982) (lf 927837191354318982)) (lf 34638576148527) (lf 6913040483) (lf 3375405)) (node (lf 10805813389) (lf 8486466157489704943750) (lf 132506789159081) (lf 3309933)) (node (lf 127005875364007) (lf 6107603027) (lf 8855513644349823500462) (lf 131951596797976)) (node (lf 35737416572945) (lf 1794139) (lf 139105000063196) (lf 125356540198966)))) (node (node (node (node (lf 1204359) (lf 139650460008506) (lf 1204359) (lf 1204359)) (lf 3691405331) (lf 123709890977949) (lf 8523751521)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 9371810785588751548574) (lf 1062977070778040516) (lf 3211591)) (node (lf 14966579351) (lf 1925327) (lf 68726792478765) (lf 1278087)) (node (lf 96218878664867) (lf 103367511432038939215151174) (lf 958563) (lf 16912711804))) (node (node (node (lf 319495) (lf 14227767363) (lf 319495) (lf 319495)) (lf 1581225) (lf 53332690001951) (lf 3449251)) (node (node (lf 47832447049751) (lf 131956831289446) (lf 47832447049751) (lf 47832447049751)) (lf 1614019) (lf 1044962122311188646) (lf 3391829)) (node (lf 123708011454609) (lf 15906611405) (lf 132507057823949) (lf 15033171975)) (node (lf 130304007577771) (lf 48934106603593) (lf 8389566565) (lf 131952670539816))) (node (node (node (lf 95118293082253) (lf 116561655005256) (lf 95118293082253) (lf 95118293082253)) (lf 35738222026797) (lf 6510223393) (lf 3473689)) (node (lf 50031738707987) (lf 125908377182341) (lf 128108608659657) (lf 3391845)) (node (lf 1368103) (lf 132506252353741) (lf 62129856929895) (lf 102264782405656)) (node (lf 12819226795) (lf 136903762043033) (lf 17114833147) (lf 16644407340))) (node (node (node (lf 2214731785) (lf 2031695) (lf 2214731785) (lf 2214731785)) (lf 69823216672799) (lf 6913024035) (lf 3359031)) (node (lf 1302559) (lf 99135754527527676485861384) (lf 9150666052579047833768) (lf 3359091)) (node (lf 1384489) (lf 14698602707) (lf 7584211025) (lf 11275567144)) (node (lf 106114751783085) (lf 14832853203) (lf 16980476124) (lf 138550679928886)))) (node (node (node (node (lf 1597603) (lf 12885549120) (lf 1597603) (lf 1597603)) (lf 11437260579116744491030) (lf 123709890928797) (lf 8389533761)) (node (node (lf 1286297) (lf 139652339056726) (lf 1286297) (lf 1286297)) (lf 4362592317) (lf 129757943210180) (lf 3424585)) (node (lf 35736342749209) (lf 1053962173398220994) (lf 68726792429645) (lf 12214255623)) (node (lf 102816082649251) (lf 103367511432038939215052822) (lf 974931) (lf 102265856147496))) (node (node (node (lf 1368199) (lf 15033983072) (lf 1368199) (lf 1368199)) (lf 2039961) (lf 123710025195679) (lf 3547567)) (node (node (lf 6715326495144419672198) (lf 16644964464) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1613893) (lf 62129454243941) (lf 3539285)) (node (lf 1335331) (lf 663631) (lf 132507057627309) (lf 16107044871)) (node (lf 129754184655018) (lf 53332287332425) (lf 8523800663) (lf 100067101294636))) (node (node (node (lf 918828892453707908) (lf 126457259802696) (lf 918828892453707908) (lf 918828892453707908)) (lf 1564735) (lf 123709890896033) (lf 3359011)) (node (lf 120409073885339) (lf 8412670172895966150788) (lf 136904835915977) (lf 3539301)) (node (lf 56628540153895) (lf 123709085524113) (lf 69826438291503) (lf 109961363914776)) (node (lf 16040583343) (lf 136903762026697) (lf 17114816747) (lf 105565330604086))) (node (node (node (lf 10805715081) (lf 17046683727) (lf 10805715081) (lf 10805715081)) (lf 140200686117051) (lf 15772475619) (lf 3506487)) (node (lf 6375612447) (lf 128107668906183) (lf 109412288176133265261609002) (lf 3449251)) (node (lf 57727112241161) (lf 1744981) (lf 132507192107185) (lf 12886179904)) (node (lf 97318390276241) (lf 16846151899) (lf 140204578824415) (lf 13087752250)))) (node (node (node (node (lf 9592613182895642705925) (lf 123158187999296) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 11437512784544503480342) (lf 139103053717709) (lf 3187075)) (node (node (lf 1745029) (lf 16644833376) (lf 1745029) (lf 1745029)) (lf 11806208975238779502624) (lf 108203214755541699262988326) (lf 3162443)) (node (lf 10625756967207516225552) (lf 5167947789) (lf 110016824881924623630434348) (lf 12885426183)) (node (lf 1053944579064422562) (lf 122609976533143) (lf 811091) (lf 109962437656616))) (node (node (node (lf 22541666230281) (lf 16107724912) (lf 22541666230281) (lf 22541666230281)) (lf 94905178124558541550665770) (lf 140202699612375) (lf 3211535)) (node (node (lf 18143619768329) (lf 17047683198) (lf 18143619768329) (lf 18143619768329)) (lf 55531042086981) (lf 62129454243881) (lf 3490135)) (node (lf 15235080355) (lf 1695943) (lf 139104127393965) (lf 16912449543)) (node (lf 1433647) (lf 123709622509781) (lf 7986667575) (lf 109962706092076))) (node (node (node (lf 1695889) (lf 139651399532616) (lf 1695889) (lf 1695889)) (lf 69823350956091) (lf 1013431976714698912) (lf 3424553)) (node (lf 10805813403) (lf 98531217821735768159698950) (lf 132506789388457) (lf 3506535)) (node (lf 127004935774371) (lf 8265082710607389065360) (lf 132507192058031) (lf 117657945423896)) (node (lf 35737416605737) (lf 136903761928345) (lf 16846119099) (lf 13893025846))) (node (node (node (lf 14027202705) (lf 125358553464916) (lf 14027202705) (lf 14027202705)) (lf 105015911309471) (lf 1876069) (lf 3440955)) (node (lf 10805829787) (lf 7969930299079227113608) (lf 15906726059) (lf 3391869)) (node (lf 10920940888539839889416) (lf 12544308436063486623812) (lf 132507057856721) (lf 1695900)) (node (lf 132503030833297) (lf 9224371956933029675162) (lf 140204511707358) (lf 116560715481146))))) (node (node (node (node (node (lf 1204357) (lf 131953878499386) (lf 1204357) (lf 1204357)) (lf 8855301943827497287824) (lf 12839492374438441861196) (lf 8523849841)) (node (node (lf 1237139) (lf 139652204838996) (lf 1237139) (lf 1237139)) (lf 140200551833759) (lf 107598678076773038304034852) (lf 3440961)) (node (lf 12819095707) (lf 1794253) (lf 62129722712109) (lf 3441023)) (node (lf 32438747504683) (lf 14564368581) (lf 1085498367650955440) (lf 15436316774))) (node (node (node (lf 1613957) (lf 138551351017536) (lf 1613957) (lf 1613957)) (lf 1499289) (lf 9298154428528259072156) (lf 3326211)) (node (node (lf 30238650343447) (lf 16644866148) (lf 30238650343447) (lf 30238650343447)) (lf 581699) (lf 127008828350631) (lf 3342667)) (node (lf 106113677893777) (lf 14832738501) (lf 130307900350637) (lf 14227767303)) (node (lf 90673421238059478307651620) (lf 999917328870719638) (lf 2056403) (lf 123156577386536))) (node (node (node (lf 7379454317793297612932) (lf 17046683715) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 137451705688234) (lf 1843297) (lf 3375385)) (node (lf 10805780631) (lf 117111478853765) (lf 62129453998121) (lf 3318163)) (node (lf 24741763391493) (lf 101553901350691461298487312) (lf 9298226494919463764140) (lf 92369177608216)) (node (lf 12819243183) (lf 123709622509721) (lf 8389615675) (lf 125355869110316))) (node (node (node (lf 1187857) (lf 15302516836) (lf 1187857) (lf 1187857)) (lf 34638576148511) (lf 7181475939) (lf 3391789)) (node (lf 14832378013) (lf 1646665) (lf 136904835670185) (lf 3285391)) (node (lf 6715398561535624495238) (lf 5704933395) (lf 9372026984762365821102) (lf 16644243480)) (node (lf 62126769446953) (lf 6376104027) (lf 16980590828) (lf 126456051843126)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 3959840803) (lf 139103053766869) (lf 8523751489)) (node (node (lf 1253523) (lf 131955757547606) (lf 1253523) (lf 1253523)) (lf 9371810785588483047582) (lf 129757943210210) (lf 3342663)) (node (lf 14966841503) (lf 1794243) (lf 68727060930661) (lf 11274616839)) (node (lf 102816082665643) (lf 103366625961301253300994070) (lf 958547) (lf 17046929534))) (node (node (node (lf 581639) (lf 14228676692) (lf 581639) (lf 581639)) (lf 1581209) (lf 105785658228184424664121374) (lf 3482023)) (node (node (lf 118209782161559) (lf 16644882534) (lf 118209782161559) (lf 118209782161559)) (lf 1630403) (lf 1071984270166769830) (lf 3424597)) (node (lf 7084274890716363292816) (lf 14832738445) (lf 132507057823917) (lf 15033491552)) (node (lf 130303739125901) (lf 48934106603545) (lf 8389566549) (lf 16644374568))) (node (node (node (lf 112710479126669) (lf 117661166649416) (lf 112710479126669) (lf 112710479126669)) (lf 68723839311931) (lf 123710025212113) (lf 3490073)) (node (lf 102815008792731) (lf 7822338331541218279556) (lf 136905372803303) (lf 3424613)) (node (lf 30239321546787) (lf 123709085556881) (lf 69826572574823) (lf 105563317338136)) (node (lf 16040452267) (lf 123709622493385) (lf 16980599019) (lf 138550008840236))) (node (node (node (lf 3288604689) (lf 2031823) (lf 3288604689) (lf 3288604689)) (lf 96114251527134608856825886) (lf 15504023779) (lf 3408183)) (node (lf 2214846491) (lf 119310502125765) (lf 9150666052578913616040) (lf 3391859)) (node (lf 22542605918217) (lf 14430134419) (lf 111225344864161882050265136) (lf 11544002604)) (node (lf 132503030849709) (lf 16846135515) (lf 2089087) (lf 139650191573046)))) (node (node (node (node (lf 873787397950718084) (lf 13893107776) (lf 873787397950718084) (lf 873787397950718084)) (lf 11437512784544503578662) (lf 139103322218701) (lf 8389402689)) (node (node (lf 1745049) (lf 125359358771296) (lf 1745049) (lf 1745049)) (lf 4362592305) (lf 1892455) (lf 3457353)) (node (lf 35736342700049) (lf 1679437) (lf 68726792429613) (lf 12214919222)) (node (lf 129205167055019) (lf 122610110882003) (lf 974899) (lf 105564391079976))) (node (node (node (lf 1630343) (lf 15302418532) (lf 1630343) (lf 1630343)) (lf 16711688345) (lf 140202833862871) (lf 3383707)) (node (node (lf 7895918115861830975622) (lf 138554572243056) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 55531042054213) (lf 57731273498697) (lf 3359063)) (node (lf 2885984291) (lf 647239) (lf 139104127590605) (lf 16107233392)) (node (lf 1062946280693907596) (lf 53332287332377) (lf 8523800631) (lf 102266124582956))) (node (node (node (lf 9961593105864873607174) (lf 131954818023496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 35738356244535) (lf 1013431976714764496) (lf 3162407)) (node (lf 837756402579759250) (lf 1630279) (lf 136904835915945) (lf 3359079)) (node (lf 56628540137507) (lf 132505178546321) (lf 132507192090855) (lf 10201194520)) (node (lf 1450033) (lf 136904298930377) (lf 17114816731) (lf 13087719478))) (node (node (node (lf 11879456905) (lf 17047347326) (lf 11879456905) (lf 11879456905)) (lf 140200686117039) (lf 15504007331) (lf 3522871)) (node (lf 6375596059) (lf 128107668971721) (lf 16040960235) (lf 3187075)) (node (lf 57727649128457) (lf 102762974726248130400632900) (lf 132507192074449) (lf 1597596)) (node (lf 132503030833321) (lf 14967070875) (lf 140204578824383) (lf 109963645616186)))) (node (node (node (node (lf 1122437) (lf 125357211287616) (lf 1122437) (lf 1122437)) (lf 12819292327) (lf 139103053717661) (lf 3195139)) (node (node (lf 954848893111255172) (lf 138553498501216) (lf 954848893111255172) (lf 954848893111255172)) (lf 12953575601) (lf 108203214782563847118569510) (lf 3195211)) (node (lf 106113677910173) (lf 14027432133) (lf 132507057873125) (lf 12886007872)) (node (lf 1417261) (lf 999917878962176198) (lf 811059) (lf 11274936360))) (node (node (node (lf 40134926082057) (lf 2031683) (lf 40134926082057) (lf 40134926082057)) (lf 94905178124558541550665754) (lf 140202699612319) (lf 3244303)) (node (node (lf 1261056276323049494) (lf 139654889193596) (lf 1261056276323049494) (lf 1261056276323049494)) (lf 55531042021381) (lf 57731273269289) (lf 3539287)) (node (lf 15235113123) (lf 1827023) (lf 9298240007368016167116) (lf 16912539772)) (node (lf 3288719399) (lf 119311441764553) (lf 16712016089) (lf 13892943916))) (node (node (node (lf 1433759) (lf 14227767375) (lf 1433759) (lf 1433759)) (lf 35738356211759) (lf 1013431976446263456) (lf 3457321)) (node (lf 10537361549) (lf 127008023060679) (lf 136904835899593) (lf 3539303)) (node (lf 127005338443943) (lf 8855378520966094717072) (lf 140203907735727) (lf 123155503644696)) (node (lf 26941055115281) (lf 8265118743802991411352) (lf 2072701) (lf 116560447045686))) (node (node (node (lf 7674638256168252833928) (lf 126458065109076) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 140200551866551) (lf 107598678076773038304280644) (lf 3211583)) (node (lf 10805829783) (lf 8560226109437932765320) (lf 16040943787) (lf 3416479)) (node (lf 10920940892388331929608) (lf 12544308438262711230532) (lf 132507057660081) (lf 14228357204)) (node (lf 132504104607913) (lf 1810525) (lf 140204511707326) (lf 117660227125306))))) (node (node (node (node (node (lf 1335429) (lf 16644522042) (lf 1335429) (lf 1335429)) (lf 3959873587) (lf 123709890978005) (lf 8523849825)) (node (node (lf 1269907) (lf 123159664394326) (lf 1269907) (lf 1269907)) (lf 7084410014100092207262) (lf 130307766132963) (lf 3522881)) (node (lf 14966579355) (lf 1925325) (lf 68726792478821) (lf 10200743943)) (node (lf 32438613270563) (lf 990910679573217476) (lf 1085497268139327664) (lf 16107405424))) (node (node (node (lf 73735) (lf 139650862661696) (lf 73735) (lf 73735)) (lf 2039991) (lf 1826911) (lf 3350935)) (node (node (lf 47830836387863) (lf 138553766936676) (lf 47830836387863) (lf 47830836387863)) (lf 680003) (lf 1071984270166999238) (lf 3178833)) (node (lf 123705863938193) (lf 15906480325) (lf 139104127639725) (lf 14228185172)) (node (lf 90673421238059478307602444) (lf 1777753) (lf 1859795) (lf 125355600674856))) (node (node (node (lf 1155085) (lf 17047249022) (lf 1155085) (lf 1155085)) (lf 137451705688218) (lf 6510338141) (lf 3408153)) (node (lf 10805780617) (lf 125907571875973) (lf 132506789404901) (lf 3514795)) (node (lf 55528357437477) (lf 123709085556937) (lf 9298240007367613317292) (lf 94568200896536)) (node (lf 16040468655) (lf 136903762043081) (lf 8523833403) (lf 126455380754476))) (node (node (node (lf 1140957193) (lf 15436734566) (lf 1140957193) (lf 1140957193)) (lf 69823216705591) (lf 6778806307) (lf 3440941)) (node (lf 14832345229) (lf 99135754527523827993837576) (lf 8855486620552901755048) (lf 3441009)) (node (lf 8486285992611741450374) (lf 14430150867) (lf 9372022478413690945710) (lf 138548666662936)) (node (lf 62125695639569) (lf 6376087579) (lf 16980590812) (lf 131953610063926)))) (node (node (node (node (lf 1335443) (lf 13087801408) (lf 1335443) (lf 1335443)) (lf 1499191) (lf 139103053766813) (lf 8523620417)) (node (node (lf 1286291) (lf 16644751446) (lf 1286291) (lf 1286291)) (lf 9371806279240076607646) (lf 127558718603460) (lf 3375433)) (node (lf 8191210140627843104918) (lf 1925315) (lf 62129722662957) (lf 11275395112)) (node (lf 102815948431523) (lf 103367511432038939215151126) (lf 958515) (lf 94569274638376))) (node (node (node (lf 1122439) (lf 14362894422) (lf 1122439) (lf 1122439)) (lf 2040001) (lf 123710025195735) (lf 3514795)) (node (node (lf 118208171532435) (lf 138553901154406) (lf 118208171532435) (lf 118208171532435)) (lf 1728707) (lf 1071983720075411622) (lf 3473749)) (node (lf 8265006124671624773784) (lf 15906480269) (lf 139104396091597) (lf 15301927012)) (node (lf 130304007577741) (lf 53332287348761) (lf 7852564565) (lf 138549740404776))) (node (node (node (lf 112711552966797) (lf 123158724870216) (lf 112711552966797) (lf 112711552966797)) (lf 68723570860077) (lf 123709890961617) (lf 3522841)) (node (lf 120407194837147) (lf 8412634141899923931268) (lf 132506789404873) (lf 3457381)) (node (lf 56627600613411) (lf 132505178579089) (lf 62129856897071) (lf 10201096216)) (node (lf 12819226791) (lf 136904298930389) (lf 16980599003) (lf 139649520484396))) (node (node (node (lf 11879456909) (lf 16912449615) (lf 11879456909) (lf 11879456909)) (lf 106115691405487) (lf 15772459235) (lf 3424567)) (node (lf 2214846487) (lf 119311039013063) (lf 7449976939) (lf 3539315)) (node (lf 57727112241189) (lf 14698569875) (lf 132507192107241) (lf 12215091254)) (node (lf 132503030849705) (lf 14832853147) (lf 69826438225983) (lf 105565599039546)))) (node (node (node (node (lf 1089541) (lf 116561118134336) (lf 1089541) (lf 1089541)) (lf 11437512784544503578646) (lf 123709890863261) (lf 7584096321)) (node (node (lf 1286277) (lf 126458870415456) (lf 1286277) (lf 1286277)) (lf 4362592289) (lf 108203214782563847118798918) (lf 3490121)) (node (lf 53328528744465) (lf 7315529805) (lf 59930162339885) (lf 12482723847)) (node (lf 129205167022243) (lf 122610110881991) (lf 1007715) (lf 11274838056))) (node (node (node (lf 1122313) (lf 15436636262) (lf 1122313) (lf 1122313)) (lf 1116998272919339160) (lf 123710025162911) (lf 3178765)) (node (node (lf 7896026202252887867526) (lf 139654083887216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 46734143692805) (lf 57731273498665) (lf 3408215)) (node (lf 87650737709102135901454371) (lf 778319) (lf 139104127590573) (lf 2031623)) (node (lf 129753983303820) (lf 48933972287513) (lf 7986798679) (lf 105564659515436))) (node (node (node (lf 1302673) (lf 16644636744) (lf 1302673) (lf 1302673)) (lf 35738356244527) (lf 8302034753247350751392) (lf 3375401)) (node (lf 981871590655615122) (lf 56630687899719) (lf 136905372803301) (lf 3408231)) (node (lf 56628540203047) (lf 132506252353681) (lf 140203907735787) (lf 13892780056)) (node (lf 26941189365801) (lf 123709622395033) (lf 17114816699) (lf 109963377180726))) (node (node (node (lf 11879587985) (lf 117661971955796) (lf 11879587985) (lf 11879587985)) (lf 140200686117023) (lf 15772442787) (lf 3359035)) (node (lf 4228112407) (lf 128107668906121) (lf 15906726115) (lf 3219847)) (node (lf 10920688686960707141640) (lf 12544200349672429731908) (lf 132507192074417) (lf 13423050824)) (node (lf 106114751766673) (lf 14698569883) (lf 140204578693311) (lf 12482895930)))) (node (node (node (node (lf 13221568645) (lf 126456722931776) (lf 13221568645) (lf 13221568645)) (lf 104465886920854) (lf 139103053652125) (lf 3227907)) (node (node (lf 1237015) (lf 139653010145376) (lf 1237015) (lf 1237015)) (lf 12953575585) (lf 131407277777123) (lf 3244363)) (node (lf 123705863954589) (lf 14832771277) (lf 139104396091627) (lf 1597575)) (node (lf 26941055131685) (lf 999917878962176150) (lf 679987) (lf 13892911144))) (node (node (node (lf 110511187435657) (lf 2031811) (lf 110511187435657) (lf 110511187435657)) (lf 105015911211163) (lf 140202699579551) (lf 3260687)) (node (lf 1261056275853262856) (lf 117111747322053) (lf 62129454227529) (lf 3277149)) (node (lf 124256223805603) (lf 1958095) (lf 9298240007368016167084) (lf 17046683655)) (node (lf 7449485359) (lf 136903762043093) (lf 16712007896) (lf 116559775957036))) (node (node (node (lf 1695903) (lf 14228774996) (lf 1695903) (lf 1695903)) (lf 35738356211743) (lf 1013430876934635680) (lf 3506473)) (node (lf 14832345243) (lf 7896134315035445444742) (lf 136905372803273) (lf 3441003)) (node (lf 127005338427555) (lf 1728595) (lf 140203773485287) (lf 125354526933016)) (node (lf 62125695672361) (lf 9150562459341049888920) (lf 8389615709) (lf 117659958689846))) (node (node (node (lf 1204243) (lf 131955623329876) (lf 1204243) (lf 1204243)) (lf 140200551866543) (lf 107598678076773038304280612) (lf 3277119)) (node (lf 12819112095) (lf 8560262142083443769480) (lf 15772442795) (lf 3441021)) (node (lf 10920940892388331913224) (lf 14564368595) (lf 1085498367919587536) (lf 14362574934)) (node (lf 132503030800529) (lf 68725718605909) (lf 140204511576254) (lf 123157785346106))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5a6019816882cf00cc0b34563867e158a0b2c03302c90dc61578370859f0aac16742d185560b422b2c33f0ac911e6158847888870cf42214441867a1102171c2ad05c50b7e15682de8acf0cfc2b342e1855a0b8205bc031016d0116017804492ff07344bf467f81be19fa4e4c4630931271e21a8458938b0b7425349c386c21876054838e8003187400049c1856a0b9a4dfc15302f526f60c881b29377152424c46778e0619da07fc07701fd1a36238813e83f71c0c34641ed83f607b403149b9831e09124dbc5d904890a2e0c8813e85130a2c02e8288936b0fb41f485fe863f0c7c19585829367015431c86f50ca126c602c8057051d18fe136863f00a926be2ac894d11c126b61f683ef048d269e3ff880b08521ff24cfc99f134d0b4e15582d29357133c2ac85848dab1c0c36a492b886a0f0449585fe93530d841bc49a78b0a161c19584f5062526961f583e90739268e192831f05f1268621a839d0b4a17ea4cfc2ab055a0be24cec283050a018a212c3070849266e19f83390b0926661b08390932b136424548c988da23823f9c5d70fe623224bfc4fd033125ee0c781b0927b063c09f4921899e12a248bc0a1017d23862ac84a6919711d42d448c3916216e43f646cb912616ec3f646a587860e7a34dc6a506051a0e23184b712be260423f466586c20eac15a837b0d9e11f232ec5ad08020de232dc255040e0a6c47086428cab029405086208c9f0ad44bf46498b5a178449e83788c8702a42dd82168c770b5c24d463583ee07ac03146338de61922315c6330c9d18a631d80548c37172c00c88850c3302643c640198b96211c43a8921062a17444058741108a1cfc43985cf0b9a2664413899b0f6222ec11382330fda1da412a878d1186023c04b8015026626542f589170a6a0cbc29d88b711521f3c0f285af0496051c00c829b0c2e04444bd889f08b6056608380d8819718d42dd80a91195020e26985be80cf013c0db40198a1e130434086830d0a18d4314862b0c861994365865b034a069c23f848502fe05e40c2818900ce00642cd859d08c6012431b861b0c32195434d800102b20c0c05080cb010518b6316865c9337172c11888ba9333172c4cbc22f11752656190831f0bd5264e379865a93230ca4248498f898e12324c6c20704aa054c4b088ff02f9262e4c588ba91bb237432d498b84621ec234fc69f060526263b4898781261e324c2c0c30dd71974374864a8d571bac3554983890a2606488865892ff118c23e497d856a12fc242497b822203a43c64979876a046405e4977890625d62cd837a92e70ecc15a837692e30f544b7c4dd0b7d25b61db86a1807a030a311c3030c461a824b5c04f037125a60a882630429259e0e4813903351936363864c91a7168c23788d30bc52596163848e8b2f17842cb847e92c711b416e84cb095504c6269813092c316e40a9821492bf12dc0a9817892bb054c25e817a8dcb245c2f2832512411ad638186b48cff021c1f780d68c7f18fc372867e92b7040403b806292b3173c2f3495788da0b0c265848e92ab173c2f14953886a17ea4a7c557129d25462e585e6929f147c2bf41ef83de018a4a6c5a30bf9252e2e689498a3e17924a3c4110bcd251610081f100c5250e1aa8062923f01dc0e38062922f17ac2f3851f0a5e247a098c2dd122e169c255412f825e015c098494186c20e3a49fc5c7047524f637f86ad8de61ab249dc5b504ce085a13cc27900c6033413d824684f3063413c49398eb224de04c8742926b11c4246469d8d3a0c0a13cc279048924ce12588089263227412887c2925f09fc1408062925b10d42ff492b8b4a0e7a494c18f0491249e2e885d71179244e137891283d307a403149258c2a22e2491c4df0b7d24862e6891f8b9e0c4a48ec46d0915246e19383250bc524662e585e2922f0b741d049158586123a489c27100c51b3e36786e90d5d03fe0e280ff00c5244637e86ca8ccf14540d386670909243e29885e4921b0d841bd490b8dfa1992484c5370bc920b641680148ccf199c366c6f30d99241e3f98719002907f60fe8584920b13242df48e384aa238a46bc8e9109616bc4288829109216b442c89050bca179c29188d6920b168c2e685cf0626240e29a890189220c942f548ff91be195a335c66b0e06191247ec055060618ec37b869c91f7135c2df48f9883a179a47bc5cb0bc923d61b383a08ceb18cc33a48f38ba216a236ac6d5093119be379866e91e3162c2c48153093123be1b3839c8dd71bf4323468d8dd61682320c5b90932167410c46278d1a0154313864091db0acc1bd46b18a5a1232317c62f0d611bee37e86fa91d70d5c22d48e981321dda473c5b908c6051c0a9847f09321b24472c7030da9238e2dc81db02a60a6c10a88e18d02237e381866a8aef15dc03e48dd8de61a12310c00100aa187437b863a8c3f0004310861e91b71ba436748d986d60e92343c6330d0d235e461877691ab1bf435548d38812105418948d180ae016414346f180020c0c30f86f10d3d233e20885e2884b0c4421248cd86ae07fc2c246258002189c31248cb8cd6085a464c5d30baa0c4a463c127023e018a187c30f002923160a984990b3a08521bec5bb01520ebc1c8437786ee16341be48c3881e107c18948c182ae153c24c40ab815610ac12f838f0b3e085a45fc2c3070d) (ReplayFast.packedGroup 6 0x24cfc14712be1a0c32b858f133d29be2dc84bd14de16742cd896114a60e2a537c5b902a6126c36e86db0cea1a5c4b0859f071529b62dc81530932152450a821494d712f416b85b705ce0ba41598341091615fc2308549092d29a628a89f894cf12ac2538a6583a20592531c3c30b7d29861bd86ab017d297e23e859b06e9297623886b094b70d4452cc3d508bd295e2648796938f0f0c4e34a558b720edc1b082d701521f5410c4a538d2e19ca3cbc46d0956129c2b08165000e27b43cb848e948f1e1404b8a4694a31dbc04b86ee921b0eb44864a4f8c7a1aba4d4c3ad135125d64ba847c949b0ed432e42f588b60bd422c4a4b84ca098c318436f86de16a2524c08f0d81291e3c2808f0db1291623686b0948700e405f49cd812e2732233c20d08ce18e2077c0ef017d2906232847c92d3081c4b44a3f8b36126a51ec5570ba617ea34fc69f08ce187a108c21102f928ee267847502c212a24bbc91111aa0af40a489768dc7081c4b0430386061b8a51cc36306e928de3c0808f012e1bf2508c467142128d623684cb091928ce1b585a8946317ac297851f0b9e281a416c215105a085a517c471056128b62388490945713641664a29807205240bf4a27812e1bda198c04f0661289643880130012004437b485f8b9e1c4642f8710907f173c2e68757001220fa4f0ca1d13c1288e0ee817e9443277c2978820943f0d2c22d4a1b8a6214ec50d4a1d8a5214d450dc86900260024008801493c3228c432852f002600244f04a198f0e14a43c14a1783aa0a8250ac2530bf9284e0ef81e50f6d28460a1847e941f195405f4907811e025c4834a0d80760454061483f8eae17342e7883e941725ac009440587ca0de418c84049367023c04b86f48d7f0abc15885a88c471a7418cc37906320dea202c6230d7e1012151c2a705460dea1f2c36307ca0de208dc9b30235281e3cf8a06941319ac4bc46bb812e1aea503c0090026004435d499585822652502c86d0bd6179c28f852f0b9e20ba501c5b3111d280623f817908c2052c254405d80ba015c10249ff93ba1e22388c0090e21277e40a89de93fb2044269881e906b002441a49fb8052009c05f49f9828e11fa4fbc085016927d608c878093e71f6c009800900221bba4f8c361076a25e41c789ef8d6a19124f6c46d09921232344c4a7095607442b2465181520d841d6866d0ce62354326869706f202fc05e870307ca00ec079811b085a1a2432849e98b72054c25b89e893d7054c4f4c4630935279e1e3896e906f002441b49e58032179a4e5c61b0bcd210e29885ea905f0024417446b90da272c4214187807a13140bf4137830e11ac09b49e3807205ea351c7bd0f9214bc00486a293c3004436249df8026004400486ec93bb025c04786f293b7143c4be49d989a6275e1e385be86b7012c027835b0b0a06bc2bf49d5807a02fa4e9c5a30bf5274631e864a939f0adc17549cd811e1ba24e0c4c31381272e2f385eb0b9a173c29d8008938703a404780d88d47004400986a2933f237c4b048e38ce6193405f4847811e02ca421c5e70bd617342e7853b105d20fe00980110de920ee16e82fa906f004c0088906906b004c00886c68e23004c388482d82a220b2419c6430e06094c21385fe905f004c00886f2905b053432a4829817e19ac49d480f845e1fba3eac6730d2e0e42313c22f10410cd60a6814102f50a9619a862705491ee63b6824b0ee11e76264846d0f33123c2468797864e0b323bac4cd0b7d1d460a3817e8e6b16d410a472f8f3a1e5c3104727831e26dc009427b819a09ec121472384fa1c7e2eb824483ef07ac0fb871e83f711940fd471f9226018c06682428e230044374470b8a5a148400986c48e13081c47147038b76270a00ac73500291bf639686fc8def1cf437b46f58e121bd2379c7390de51bbe38a86ee8ddb1c7437646e98e4e20b236fc7290dd11b6639886de8d8f1c2c36c46c58e5e1b1a360c7410d891aee38786c08d471c4435d43138e421a8a171c72306250ab601a82ac85c30cec17142df86760b7a16dc33b05c10a9619a82a485b30cd416c42a5854a0b6a16cc2a505b10c4e38f83128027004c189400980120c4a008c0110625005641d80148dfb20cc00a46f79086005237ac75100291bce41f80148ddf1f5400a46ed901e0052374c82f00291b7e41b80148db31dd400a46c7906a0052362c84700291b063cc80148d771ee400a46a390520052186c30d00290ab61568014855f0abc00a42ab85560052158c2b100290c0e36283028d3b1bdc34e40018dee000202ac6f500a91a2637a86c080371a2400d46618d121982334c6890cd11a4e37986928c731bf431c46798dfa19e234bc6c70d751a5636386968ca71ba436c463d8dd21a5209bc703026d168637785a08c731bb42d044f38dbe13ca181c6a3060504de329813680ab18e402a46318c7a015200dc6310035266e4cd899e8cab00a432a49778b5e25da333c5ab0ccd02ae2dd80aa8ccb16bc33246e585561b92471c24b11c5239e25b88e693870eb44e1497d8b5e25f2469c2b111a523062dc88c082630f1c098493b840e24ea216c33708590b6e01682da85b300b416c434586660d1248fc33f123d256e19e895a859b0aac1664043805e010a1aec33906b90d6e19c835a86b30ce41ac40b5806202d2059c0310165)) (q (ReplayFast.packedGroup 6 0x27124a1c55508e612a2464c11d00c5203e236896314ca2712403c9ab1002250a401c4c7119120062ac85fb021a17f226ac37f100d08a61e182290b7e135427282da86ff0dfc11887928fef2a9435e47f58d8610b2310c151029a18823e8c2b514c10dfe1bf880e8e330adc1bd43d991aa29321c9c5b901520ec416b83930722167c2cd821914f2126a1c9c5b90d7a1ae433a86530432167424d437f953e089c3e8816b07b2202438c86090c2a184c40587ff100a0e4c3fd837f074e0f541e187f50ffa0b7c2dd87171006054c25e82d7154e295435c859d0ca6126a38bc4cd15590dfe1c987fb07b22024304880b0c26201430a87ff153e02e411387d106fe1c642df84df09ae13343fa880110060b6c38b87fd0fe310d41ce83a30b4a0db405981090bfd1c5e2dc82b5076e0b5c0b68aa687270f644048613100a18543ff8a9f044e1f4438c87170fe21fdc1e78a9b0b7e29f43fa84b109ae133401e8801100616e40a98463072623bc3fe80a905ae126c36e86751542086a1c9c2270fa20f644048613100a18244058a9f0c2a1ffc1e785bf099a200c2dc84d710022a6c3fa8427086a1ff405483b107252ad61b0837c95670d7c5264ab186ce042a557ca710c5101ce1ea835105f20bfc00f804300e601d452d845d07d2266a556c559135e23842568475039e0592555c59f07212aa61b383bf0215141e28381430de12a9e2dc80a905ae2662552c62b017d2a8e0be88ff04350846315866104220302550c25f04ba19d4330817b02fa05240a181e30caa18a45388218953f08cc3a54a9d8ca61aba54dc3d312452a6626a84ac949f293c1754a9589720b5c174494d89be0e0a36dc559129a12ba1c9c4c308c6054c16b849b0db60e4a085c3a102160e72549c32505a5042e085808501652a1e16b849c8c6f0b841e382da8093015431b8048906f0d841c547f9813e0e8a1ecc231044e0f6224bc46311ca125a0e3c4d709160c742c3857f038e159a30ec4df13ad0f663c98a9310021f4411787ef0c3a20143fc84cd10060f64405861b1532140c2b785310bfa1ed41298a9087b308bc3f783d915351fe611787ef07b21ffc5438a950c3a201411787ef0ff217942f3851f0a5e14c441b840f0f712a1e2df83a7152620043e8822f0fde0f643ff82330e96046430e880506fe1fe454c85030a3e14bc29888370f6a173c0ed81470d06200c54d880b0ab217f42fd8253021a109c21d829b050e1ff43408a870b7602a435a84ad05aa0e4a54dc60f0ffd2a6611787ef07b21ffc2f28a958c1e186a549c61d100a1fe426b8a8e937726ec2fe416d896a118c0b649ef884e17ea4d3c3d301051aae35589788c3b08bc3f783d90c39238e08c86a187721a823f9c8d5135105b635b86b9122218f4329848305ce05b424d47978a9217ea3b8c5cd0bc9199647182188b1b235435b43d9845e1fcc1ec87fb079e10444f743d98b1a1dc42df83d50fea0f643a58a630ffa02a43328801056a298c2df83d50fea0f643a583a70ffa0d841bf82310f2600f453046658ee2298c33288030b7e083c38c83d505be0dcc3f985290a4611b425384ab03a2159411887968ccb2a4c1ea87f50fe6140c3b88a630ffa19944d388008ccb12d43324a938ee216fa548c1db133d27d623e86cf06e9199623186648ee31dc44fa87fb0fe61fbc3fc85e70b9e00642e688370a5e183440249f588221fcc2de89ef8bce1fe42d285cf0b9a0e1c1938836920f1b4c33081868ee310643b847f38ff217942f585cf0b9a105441b437f86fe0e16483877086ff201c54a837f100a2a443fd85af1002269c3ff822f0c2e1fba1bfc37f09ae2a621bfc37f0e9608cc403437f900e2a541bf8805070a08bc3f78a630c3b185c3ff4385870a163611387d08b130e3c4f780bc870b1ff45498a9b0f2602a41c285cb0b7e1624339864d017e00f43fa83d307aa18722c4c5bf0ffa02a45498a9b0f26163c2c685890e32085c10c82530296054c2ff8803084e11d4255838f05be1af41e983d50c5618763fd87ff12f2203a1c2c7fd01522a4c2c7858910160e14339821704c2203a1c2c7fd01522a6c3c9864d0d2e02fc30e803d0fea0e0e1ea85be86ff16fc1c288090ff20dfc3fd85af151e20021bfc5bf070a20245498a9b0f260efc1bf83cf07060f4c3fe87f5007a2a6c3c98227045e02643e887ef0bd627d4054852f0fe50e162d685ab0ff620041c28471091d2a4e4038a93076a0eb43ff8a630ff92a6e1188806953320042d78a92952f172c2d44a95901216b4549c7fb152302643b84a6f85ae29ba547c5290bca1b942d1848a8db71a5c36d4a8b8d0a0a6a4d3c7f91516173c2e689a7106e2a3620a85ea9517179c2f28409134d1bae0bf86eb01812a260f28186934f1fe42918535106d237646e817c8fe7163c2c487f90182191446f8217043209840a9880b10061fcc465461d8b1a16243fe89a70c392a1e0e781d10bf92a162c9836106ca126c000868b05b129fe0e48a7e95072a044dc86f6950303441234a538c86294c3814a7f827206620f7c1ff03dd29f62df84cd09be0b6a114c3c3086a0e741d185a506da24b411489a1821202ca2a6c5490a9a268445e40fd81fa02ca53dc15312c2127453cc6530ce129de1c382cf804a0b3a53ac34b08bd028e05380a30c4129ce0a381df0a1e1a0a538c2090416) (q (ReplayFast.packedGroup 6 0x1e9c3d584b30f512bf60c7800d11b206c457dc1f705192be657c84c1098a214257cc8a3098621521e5c3cb07b60b7a57bc5cb15eb179419585e68e6b099c39a4af38006003418945378a6e2552494c0d30bb624a238fc2730e3d279620c89e495e3013c0da4aef8b0a0c842c043a585b60e9200ec07d003a0112576c19715152bae29789f295cf034c0744aaf88020dda553c51f0bd5045e08b803b01812a862ec819584de065412246cd8a2a0ad43664a2b892212341928a2a951717641244a858a3a123252bc22f0fd1283e2ed80d3048d26de27d89b690e3179c2f28a65081e147c4f9454b8a5614745124229906a227445a82290c1a22f224cc993151508a643880b90e7a126442c8a0f076e298c11484350786199425887af116a089c01e81e50fd629f452b84c9114e0ad43f882d509460b9c2fd86990bae1984404854b030d295e45782db0b72054c1d1809f154512661ea84990b7d283e1b9822711221fac05482df10b20eb41b082310f5e00f436088af14ae24f645388f58b5e1f4224cc499044e1faa2a6c98112f9152e2a683c3079e089c2a58871845e20922a5c7eb040e08cc3b382550a961bde11887ae8a9722443f580a90b76220c16f88590bda21bc420816b007a24f436088b50c8622bc0f284c50ce2237c52b8aa30c5a229c0a68a29056a152a2a6c2330ece08bc4128231044e1ebc2a681e5116a199447a454d845e209411387eb04aa081c119876710b208c43d7803d0b7e12c411c898d115e1324453814902861e2c2df84c9114e133445a82270fd608c43d7822f096208cc3b388590e7a21bc43888410132023c44182b50a96237c3218891086a025c37b854d0b4a0e7c1ce80b309460424300454d88ea10d449685fb11a22364251806302120e8a2a5c3b7007a191432b868f02fa0bac0a88343141d126625882e507aa137c4b884d309ca22d445388af0f5e07942318153150a195c3548ae71452051c0a187cd0a96202412a84988a970f543c585d70e7a21c404780970dee2a0c0c7828104fe24bc12488c706a619fc22f449982a616e423184450e76081c4b086710ce6194c34b84990936152c16a854d11221e2c04c88830b5e1c0c15383ad08092a162dc88df11ca126424d854905aa153444880a90436094c12a89bb0bf929f612982550bfe26ee2eb84d4927b22f44a688f591221ebc3f5885905be1b0438b88ae8ea311d449e46e189861d42335c0c10cd6086a332c56910de1cec42088f5013e16fc25884df09ae1334270885905b6229c45787af08c608bc1198227104a1d9c3f5803d0b72054c5588883056a0edc4ba85af0d321b4c36e82eb0906193c24c8317028e05240a184ef0a361b8430f820b0cc925d60a985b9007a2a8453e48f5924621644ba88f50742220c1af85a50b7e135c26684e1114e22bc3d789bb04661d9a4ddc2b5096221bc420803d076e08bc113882513761faa53ec1530b7200f453e49bb8b72054c4dd8a7b14fb19d43308961043625740be82090292078c0ec865494f716bc359837a9377054c2dc846310de1cec420825304c22a8445e86dd137525d63ba82da8a8f14cc2908a24873301641cc440585461012153c2a712e9071e29581c6806700cc01a84ac8a7f14fc1838546873300d41cc4405866e10124bac59b15091b362d686cc804f009c55748c58b5e25d2310c02b0c41028e2dc88c4805300a4051472f8b7229ea385c5330e151c36386872e94d30eac553480f8996203a039c4df00e526f601a8a7c841b16ac5344137841a04da4cac5251379193e25a864e931f11b44c742a58a562652016c02d05491a8e50d86a2949b133c52649cd813227324d9c0931365286e2938a1a943b148c50e482f90da20ba31bc0350c6d0b8601a82e085b700d416d442590ea00242124ae98b5e29ca573c4bb03ca05e2557c03b155d283605f8a0d155f00e45574ae58c862b8e33a85a0953b118c2d7836105ae0eac15a849b153a0dea570c66102f127464e880c095bf149c2f246c182a612f41c9442590ea004c00886c08737025c36043998ac60b6c1a9845d08aa049c21242fb87360e6417d4add856a0dea56dc5230bc90b7e01a82de949f293c1ba463b896a118c31d4ad9856a16bc2414ad7821a0e92563c783012e2b1a56ac6110c26206a569c613102d13ce2a5818909e52b462e585ff159f17ec0e9856309ea179252fc3710b5127be2a489ee8d9b178437f86ad0d9a297a566c3970bf52b2e20583fa8c9f16bc3274a3f821a11021c8c0990f05040e51f8390811302240814ac9812e1dca301c97f0c052b1e362808f0f052b162e8824695870c9c1694ac1902e07843df4abf870e02441554abd811e1dca55dc33f067a17ea55cc817156f02643b94aa5954a2adc43c83af10ed2ade1da83ad110d2a963ac875d07521d6a372c5290dca17942d184908207040c05a42f389520bcc2574a9f886217542ff4a7788e61554257401f803e0b4a41ac6150c2e22d23bdc77b106928ce1b383bb082229da29ac86d0a4614d4417499190da14bc28f882e91b3072c0e7813e8d3f175451943c5865e2642186c30d0dbe0ab401888d8855f0b8c0088013055e0ab436f8435074a0e741e280b2837f119434f41bd837e06f424c4a45898e2912532c41f0a5e17a252ac1b9036214840cd48c9824a2322526c55508e6) (ReplayFast.packedGroup 6 0x1b2e36585b50b661f7a41dc5e715ea17943c6883b0f9d2c7630988b29637103c20f89f29633103c20f882e962f223c2db88ac962b09f410f4b13881e179a588c36d0b512c36180805f00261b7a37ec05f0602004c37e42c985960b24585c2e31613017c00982aa960711c42d4499b84020d544cd4b018ab2133c2bf4aff8bae16a257ec01306252886410851f14410e661cc806291f3186c47c4afb90f210643be4ad58bce149c207871081ef03dc0604abb8c262262552c8970b721f82547c5cb0bf52a2e2ac84a8925f22bc2dc87ea914322842dc87e28437086c4974a59903216dc40f4a0b8fc616ec444499d933a1e6c25a87a8933b130c25b8852928b0da4503421b8b72086a497c7e50b76222a494c9af0ab20874256421b8b6e1f7a02dc05b0435056e02d815a836b016c0da491b80b62bfa146c05b0519244e02d8afa8dcb016c37242af80b60aba403c05b100d232602d88c891b3016c54741ef80b607ba469c05b141518d602d86348027016c00940ff80b603fa463c05b133921d602d892e83db016c0f6486d80b62512434c05b11a5219e02d891280c7016c031486580b6231a430c7d30b72207a424c7d30b76206241dc40f0a4e109240ac76f0b761dfa008c7eb0b762242004c05b135a004400482e30d7d1f6e0128386859f0e1c48d82ce8f7b0ed41db884e87e70fcc2d4479f8b9a173c417475789ae298a3a8c98109051cd645c889d0786224220dc3b710ad0e2e456888f10ae258c452433f91021e2420e88b8867b1074206841b0ef50cee06e81b686730b5c1c54301812e1dea02dc05b10d909ee1fe89a880bf023c3bd405b845e089c02f88150c1a016a030c13902c9017e030887480b721b413d886d00b621a419c833f0afe138426684df0f3e219c424805f10c21b04180405f90da16f405c833b00be0cf41ce83a306da089c059406180c2017c19e833f0c022aec2eb82868e1700dc47682fc8a97054c109430b840e1cd202dc05b10d90c261d1809f0425016e385816b10d20c24185875110ca2784296854b09ae016c41d887480b7018402d8339067a0cfc3008585053a080a3a8c70b0a0621a43ab88d9044e133443387bd0ea2076c11788148ea31f6c3de833d067e08bc40a899f04a609843a848d982d6018402d8339067e161411782028eaf21a41848a1b0a8e1d5c41dc22f0c1220523abc8751576175c19e833f0c02018402f8227045e0a1a385c70b0f3d1d4630088748e1708c44364301844e1f6a13dc2330ead090e10580a1043108a633c866c8437107c207801283ef10642f341f387aa0f0c16f41e989a627120adc18f03e608a40fb81b502b61d4446c81f7036a07a41218b03064214cc0038929031e07cc57d80991586140c0ad8751161611d411481b1027e2c3c0ea814b00ea08cc10d88170fa620843a684c1118a2044269883b06020bf4552881910360b541b0865d0b1a0df210dc1e90466063c0f981b1036a11d40ad875103ee090c5818533161e01d409f814b03aa0c84003892915f60264561850304522c3443f876304362be4462885484371774180821a84871d44494818f03e62bec385881c83d306d4585875102b62c520dac00d031e07cc0fb81e904f606d4121497b81ee02f2393c5ad0b5621ea13ccb05116e182441041b583da14cc0da4243831e07a439182290ea2089c58288b283d300340c781f304f207dc006818f03e6090c4bd80ff0e4e07a40db80cd16111c9e0f9818f045207dc39388d991b214cc0db48d98f2a1e9e30987aa84871c9c114800d031e07cc4dc82430bae03340f481b103da2c02393c18f02d61e9c0b487271372168c09f47a7831e07cc0d847278126003439381f70452063c0f981b701fe05ac19585330642208445587e700ba1d8c3d388b311b222644e38a59111a1b0442a48d98bba20d2393c16b03ee08a4006818f03e615a40d881b700ba0cac1908169027e168c122824901b6024c3d382370c261d3440f87d315aa271c52c88190d82204233fc6830e9105a60e1816883ef063c0f981f7036d165647f895e83ef07cc0c7800d036207dc0c7800d1252004c23b813f0e4e07cc0d880ff11b22a2c06681e90b2a2c442ec809904522c4c57e8169162a003c465867f06e2271c308881a962b024c11b4b138e462c12588c595001a24a4009852103e6063c13c88208b2b24a40098521161a22cc49480130a422c340f9818f001a24a40098a8b019a08a439385d908ee0264007822703622bf407f867f0bba22cc2d48371138e086e41a88988427086c2ca8212961f06c409f81c304092c363098228918b00f41db82b502fa196446a891111891c2e11480071252063c0f98afb001e06dc385861311450c061ea84d306012c2e0c7847502c204fa582c6130c0a209a114c1f3031e24a4582818f03e606c40068929031e02645818aff117207dc1144b09865603a2114c8251106024c1148766960f16742c8821490770f1c41d4b05836e2bfc2a34b03831e07cc0db4751801a063c0f9827983ee06c20f9c929009e09e4393415b82b61d420f4c00d12f607cc0f44b018f5618143d84afb836e0a362928afa84f3063c0068929009e012c0098913125e11dc54585d9020a09e446c828c95ff14ec293801295f714e400947a7838a2bea259c4b30f4e228425d88a28f4f12dc26088aa8967)))) (q (q (ReplayFast.packedGroup 6 0x12343cc85390a4a0c0217dc3d501050af627b847884b7140c327409d84620272063c3ab15b9027604e80bb1706031c3b58419146207da063cb85013b02ec3628971170602ec36283d50106031c05c807309660dcc04e837f04b6171c05d83d501060b945d485af044e183439988ab0fce118c103815312c219b433889110c7218b432982bd06be0d8415389eb111a050c50882d50742120c0bd8503073a0acc01b85eb089a0bea04ec5d1172e179c2f28af50812260c293809c818f02ec362897101761b141ea83730ef601cc4de80c68ef71dec0498b949307150427d8249010e2da2362c0bb17061b14434c8690ef610640fb85eb0b9e183450e477b8c1a1e1a362cb9901762e0c5d286c50eee10640fb85eb154e173c297805f06022bf2362c0bb17060dcc05c8bab06fe15a4575877b174217342e789e1151a1b123bdc20704b600f42b485af09860ad43bd841903ee17ac55389828ef72eb43b6890f174e1dea5d6c4c3007a076c3a886e10f0a195c3ba88df0786190c3bf4aeb8ad2089c5754bab8ba22e5c2f385e515ea102428f809d80be0c0404e4ba5973e2be45cc8ba5175318344514ba5974a2e0a5cec5e7173a17923bdc5cd0b9e1dea5d3c4150a7617aa5d2c2b50b5e00f405d860d0f0e10640fb85eb0b9a260e2e785030d46076c0a389830dc12e661198b989747076c4cf85030bc92e862f285e715ea147c20486c490d3135c294886909192e665c18a2f17311d4623181db028e1d444af4b9d8a4e2e725cfc60d10a92e76204877a973727241e18904973308cc5ca4b978832030a5cac60d0ec52e4e36088ae970702ec5c1860914b60d841c482330ece1ebc1b9807310b20edc01e82270fd61b0405488af139224f252dc4450e6a199444841c7860e071a063c35107aa137c17c82ff018e007c4d18a5a80e70f544de807295e71eec513808f15e52d263bf87c1144e29740478b4897231c543b78a270f652e3e52e8a46971b1b043f141b58f0a06d43e34ac7811e056c04b86de8fff1ffc3c5496992d21f32506c15114191f163c18ac70f8915362a68a88971700f40be41b5836a291a5c4c77111652e1e128858a970b18343d54b838c12183445a4b81882a178a5b2cb450ec91dc65028415081220bc4c8877086730d841d58338953b12d454e40bb8c1e226c30780bb04621e9205dc60f0176226a5a6c0df15d902ee30780bb169a051c44a86090c1a2d9444e4b4d8c1e1f0c304889d0c1a22645a6878096ff2dec3e140bb8c1e17b414880bb0c1222725bcc0e7081e016c48d8191036d2d5e29684d7092625ac0dc8b4b80460b32528c7b30ede023c0ad8a50880b09441268404958f056c5634a2782b61ac404b808f0561162e2c587ca92d3056c3ffc08f144d162e1968788880b1e243e584d5065b056c4ee4261865a06e205dcb5f0c1e098411880ba84c30984098c2270fc102ee30787a50f022d7c5ab85dd16fe076c11387e10c1a22645a58b650ffe225412582070b5e162c44b84cd0eea0e9c0988115022625a405d803d1276213c33689d70cf22354443893f06c2294c0c4840492d30e9c395883110c620a40548887078e213c26186e10cae2de446f89690c5104c61d3829b0cb61a14443863313260f1c098803d109d2de632b865911be25dc5bc41778fee2662098c0c102fe05dc04f80a90296054c44388970262213c0c384c316ca22525bfc7810f862d345a74b7b82b628da575cb7f0fce173c2e68aeb16f52dfe3f388710edd2df63e4801582b6023c04b80148d771dac3c7815b011e1aea5bdc76f163617aa5bcca7110592dde0ed86e086ef1b443178376945f1d0c517883f083e14bc2f54b5796ae183c3ae4b758a76277a5b9c41f081e277a061c5d10bcd00e601c80c296e3179c57a8b70969717445a54b71935a108a517ca650bce17942078a2e96df11bc2464a2f8a3e2c9a2cac41f0a7617a226ec4dd092612341638a2e8b1716544b0448581261db2240c4810b1612125b4c24516d209223dac7cd049a1ed2310c20b0c410c0e18b830296db132423686890a4627b25b5c2c709252da608280d696cf147c38849c985be1e7228dc15313910c2e0a9830a857b052415e43038606146a31dc1530c752d9644c8b6389ae23623cec4c90f392d8625e88568f3b11b453380070f390af615e848296a32d444404b5f8c1e226a1d4c3a911012b761b085af15b92d761fb837096b7118c25b820c96af2d5c4c3416d8b5e05b25abcb5716b3024c3b94b578c1e2d56049878096a7024c3be4b518b5e22925a7c60d11312d3648785310b9a173c2f5841f0df92d2e2f285e715ea226428f840f0df905b615a816c963f147c58f403f969a2d2a017c02f007d2d3610f813904892d2e10f82450392059a5a4c0030dbd2d1e294898e968b024c3c44b43813222020b0c47502c12d06048809b0d7d280e50188ba967f00942474b278602004c5934b3d8ba617540094b3b95de20ba59cc5d715012cde45b85b311192cd644f85b3110d2cce45e85b311212cc62fd8397094d2cbe3e585330a4220ba596c52b0a3a20ba595c5d5087617ea594cb190f112c9e02f86f4964b1d242dd875a8d8b0c0402f80130d890abe18082ae96471f0c29386fc9643172c2fe407b8afe01ec2c0416182c212aa01fc03f00c5230e46185b10b6a1f9258fc40f0849) (ReplayFast.packedGroup 6 0x105c12e8427087217cc168821f013e02d4149807f0d7a1adc3158039018200ec01e863110ae187c15288a508ce248458b42d18f5a22cc39c83730172052c4b382d1054a22941c687cb066222b451d89dc871b14cc0f68af0866312dc5ad814715c21b4a168c41706960f7c22f88650386058c57785830a5613a2058c89b0baa174c41782550fd21ce4129843501610a4e1b08941071a2c5c16a86da84bf07540ed85830a661f2a12ec60108b6157443240b18c0215642ae81cd01621e24108c865082e23aa0e6c4350b4a24ac1d2416780d2027426a82550fb601a426a825504b2095c12986150c26059c11385ff084e17f405c87d90fc21c5438987ff0fce2a7c21c83ad046216cc2ac855d0aae1e443eb87e500c627cc01e84bd05ae0ce403283150d72015431e82e882cf0dcc3f4889b116624b454f85ff0bfa10e42ac855d039a087c11181670277003c09d8a5e839b02e44fb41c7916617fc2fe8a9f08721ce42ae855710ca018c41780d7882e013602689c280d3027403488730bae035a034c09d01ae175c3c6809d0c26185406b87b50bae02e445d889f052209e42d9885b007a0edc2ed85d9084a0c540b5873f0b460a5414b829306e6105c48e820f04ba097c0e388a909860ad4108869905d6015403481cd0f9e025c1688330839b051c33341c78eae27240e340d78c2a094c04e83730522035c44f82790f1a1d045078a81048e09141cd80cd0326065c09e801300c621942d4841711d629d41ca808a81af0a5c309861504a6073406b434f95d61dda06bc2470bfe0fd408380d6839b094c54081cd033a26e44a38933012e1b7c4c586ee839b091c06682451502283c1b980b9012e037c06e80db0a0e17fc2fe88e9039a13f44bf892d0dfa003409e82311132018c2d4834f0c3a0e5402285770b7d141e05c889b0de61ce4459892d10d204e40c9806311d602241b083ad084e2c5428387e8937b056c04b8a48931716ec05483ad06c229f42c4c4270b11035e04380d686271b041894947844e162a499c9b9125a28da48ec5d70fb523a62eb8a0f150217f4122837112fe233e09e85a890d324b444747ff925a1f7a3edc7ed0f8f089c45d47b58bae262a3d1c88f04621e8a241c4830d751e4e48e8935148d1dc621387028a0f02a42dd8588890708c42c542cf8bb20b3a0dfc225037e120c283847c870b183c52e87ff049a0e12307c7b504a224ca306c329169518265c787c68a331c3c3b58793144e1e3a259c2c10a3108961ff8a3882c312cc2f5415596a61d6205dc215042e055c0aa8654813b08941a28225110218344598609013a1fa42da87710175027611288810c1a22cc304809d0bda1e243b880bb0b620584501454783aa076c2c384e30f59058645684cf05ba05844ee4387926a2dac3794225846202741c382251536233a1c3c225013a0e1c30e88ce870f183c112c547013a089405c807310d20f5420889470b4a17342e787db070e0afc585460f8c1e17b455f4869844e2b7447445b3846201ca04ec09d0b662d7a42fc03d10bd16ce304809d0c1a2e2204ec23101390b3e27d8248813b02743048b630c12027443488ce813b0b3c4de809d0b6a089c3c842cf94620b3c11280b90b660efc3ba82270d3516ce2d9860f10f202742da813090bf092c24c45b38c120b3c53184b114620f0c3ba8225017217b436585b3044e027442f884b175621f43ee87bf007a13540ed898c9463233c16786090786089c56e85b311d3183443f45b386ce28cc2088387064e17aa167c609044a0b3c47487a30b6602744deca9d0f4123a65b188e8928b0f3c47d48e985be17b4474822701322db45758b9e91d318344de42cf8c1208944a288e9128a2a344a28445044e104404c860d0f0e2a145758a31059d1ece3f184990f652bae3bf876f0d821e124a2c5ed128a183c55fcb35013a21e24a2c4450bda18344de86cb013a1df457d894503ed217e5d3890f0b9a217a24cc1db09321b824dec9bd013a21fa4a2c5cd0b9e17ac2978710919f183c5a7469b85b62aa2167c7a50f560f3c20888cf059e14bc28f89448a3314ac249450b8a32142c34d4925924a226a304c5470c111a9e440834581321e2202ac0550d4e0d12304c6091171151e30485470c1e22722a3c6090a8e2afc44145478bda183404e88b50a8e2cca572c84f110e1f843608896955702a45554ae381321db2555c8df0d6a2aaa56ec60d013a16d43f34abf81321e2a555caab0c852a9e3ed8abe953b02643b54a8d8c1e27aa542c3cf0ee927ae04c878086630d2c2998330918718543f046cb844e230c36583c30ee927363be815b139926f62f6860d166d11be2378a849273118c5718960896714bc41f4225896602541128b53096724e4112c4b30b6a26f41128764937b12cc2da82330a27089c3a444ff8a2611f223cc4ff027a11e24bac6170f491e660c5813e8a9b051c2a6408b81162d7235fc30100261afa282cb3f0f31089611287e889e71414279451b8b72146a462c4c312e91dee2dd8ae48667130c462430386660c0a0dfc2a9037d13ce2e484f28a3712dc28d463b8b7618ea362c5b715390ce62db83388a8f0f0c3324537881e14da0f9c5310a8d07260f989bc80c3072403040b1806202c40314015802a1e1a2e8cb8709a912ce04e8765013a2d1200ac251049a1f2400a88048743)) (q (ReplayFast.packedGroup 6 0x2d40548231071200241b980b9039216cc38b879b0f5229a435e86b70c5619d446a86430426082c103820902ae0dfc04488e9033a120a044c231017216cc3cd870f075a0d8443a8065017a044c38c870c809b00c405c8615009a0222053c61311190226018807f84621e9a026c2310f4601343d240358bae24b453183c3086a0964140827f0bf600d42518398809b072412c403f8a5613642bf40319172072c1b980b90e721e2430a8613113622cc0188389007e01341428283118e21940e985f70862035c417878906e211dc4ff404d81720dcc1c4803f116607bc0b5873900122a7c0e385a30ba620bc20b825d069617cc21c825f02621f2c044829b0d021ad403f8865009901fe4598739153e174c417825d084e0eb41c481bb00fe029c4a0829302c62c5a044c1ef0696097c39c825d0872109c20b8a9f01720dcc1c4803f0222045422f83df054a2294044804d809a018a044c37301720e241ef883d10d606ec044814f115904c61a585330261053e25b83ad07122d6c19886c90da6052c0a786b50cc20a4c51480288113058c17940318c2622cc30a889b0f121ce4447843500620a0c0e988c6806300c4496403f83de05ac2eb872304fa0cb412380890116087c01f8aff08e629fa0f7c2230f59074e39c886511d60844205882f0ba6141a0e5c8b903960eb41b08009013a16b430a886b107a1fa40e984d50b8a081c52986430ef619b407ac67911aa08f411d83e701ea13c421686230d85074e30988b30c2a226c3f487890e7216b400485d703a609ec140827f10ea21942c581ef0b32177c32187f30cd907be3f480a90b760eb41b08461084e07bc1c781130d7a1a1c2a3446191d6102c28341ef86ae1fa405485bb0e720eb41b08009084e17e4529838f0d7a1adc31586751222084c2c481ef119a11842c184db09a2215c28188a50c9e22b22c4c7e90e6e20f44358a0d0f59151e1ab85ad075a0d841c4800906e602e414d858911d611741fe83df0bc2140c2a3427b8f120e241b9832d11d1074e3f487390df21bfc35a86ad0e06109c0e9827f10ea219413d88ea88c3138c46641d38bae17fa0e5c8b90c2a226c0e985a30baa174c23085f70c261ce43c4882f116613f443281cb039e04fc4ee446789fa0d2c07f858288c3074c018c6130061074e233823908c20a4430987390f12223c459843512a6155c0e9828710ca041427e882f06d62b2a233c9bb08ce13522bbc3b51135119e23384608a0f17ec2ab825709fb105c50f446784fe0a0445c87390f12223c43a86150c26226c459843512a62194475840b0422155c1574461911e24b4492437186e216a2034c617116d002604e80090f8e01a2212c24b107501a604e80090fda09544058069117a0064129837308c22b145b880d315ea10942f24461813a00243f68255101601a445e8b970f1910964db842486e3023c1b84141940a1794207899080b7091459c8247141e05041b880cd0b52110409e86028013016c00443a58a5e107c48c439b8bfa179c4da838d95ea179427a825680b7016c129809d0032089c2fe838d0f110e56373856c871b179c2f284f51631016e04e801904a617fc2fe838d09aa095402d438d958a09141fa8af509fa095e171839480b71dbc2f385e509ea2c6a004c00904ae01a402d425780d21fac03482551012095c1c4825306e61e2c4748141812e2a0a004c00904aa05043ef8227111d05061c6800904a609540a0439580be1afa0a0c141072a027400c8227125a185c44d4395813a006449686170fc1050604e8019072a089c45985ff087626442f241378282053c09b4395813a00643f38b210bfe155c21d8af713e50e36034800904aa1fac02dc2271171002626a800900b60e3430b8886871b0024034825704a60e3402d856900d20c5641a889c80b701a412b8253125a224457a85e50bce091427d83148013094c03482570012016c45a888d100a0e3612285ff0bfa2bd42f3843b09fa118202dc06904a6141c11384668013094c034838d04ae0dcc1ca88b50fce2234402824516422bdc53e85e709fa002421d805a872b094c034838d04ae0dcc283857706fe0e942fe85570ab215242ff843b073608c408c839515ee179c230c01300110e5630e866510b224bc45787af072a1a840a984bd0b52191423086d48aef094c03484670a0f095c44887fd12a22bd42f289ad0a3e2c32233c06904ae01a412985fd0aae17fc21d88b915ea20ba1d2c7eb0bfe17f44a88af50876155c58d842280b7016c211439b913a17fc2fe8af50876155c37e438d84ae24b4448888d15ea17944a8851f062b102458642578b96175c40440318ba61754459888f0f1200c441741cd81e225ea0b3c4cd11c102c641e873710d620bc18a88fc80d3027403480b1101609543ed4131887217cc0f68582806310d4300825d0ab200c40e640b182ce01a412984d504aa185430980b10262174c2ea8257044e0b460b580b913e61c543f385b303921f5c38b83b7007a1f9412c87df04360a5c19c84270ede09761a5841704b90a5e16b86b902da18f432987e30a560a5626b8a6a84b30f0c3f84257844e02d6118879081630a5414b86130c2a01a426a825504b2095c0b382530fd2226c459822301621e2403fc88f075a0d843d688b30baa174c417834b0e7221ac39b883d09aa17042d185ad0172) (q (ReplayFast.packedGroup 6 0x8c4026817512ea06ec30b8b22837711ec04e8019001206742a084f5164217ec08684410376276430b87e11746225a0ddc617109d05d623d87e70f56286c42a87c90a822e8c27a84f711562c842fd81e9147d0136004817512ea185c0268b2282eb22643d58a1b023200f424c87c882db059c45186171129059e04e80190bce103c57a85e5143a148c30b86fc82bb027400c80090262050e44d8617116504c62b4814110e20e944a885e50462103c28f8a070602278402f80130d462e8c36c82ad0e2d044604e803113ca1e2411380f5813a00644f2811702221e1c1b9876f04621dac07a87830b5e0134539877705f61e1208bc76d15ee2e7207ac76b017225c407a8b9b0eee09645754111813a2794113808984621dac0e480b904b20222082c4cd125100de3ba84cd0ab212b4254839713a500ce0e4871709c215640b38033135e2a6446685a302ba21d44008286806300c41138036809b143c2a64037809a1e2c0188105113a00dc41a40a18152190c0558213022e188201bc111009a00c43c58105113a1fac00480371012081c02d861d112202a4504864280b720240b5889d076a04641b982910172016c3ba84cd0ab21c5c1ee8b2b072e055c30085a30ba623442548967144a073c577820306b607cc0db405b90b200f43f58207108221bc39d800906e622bc4978153097a1c244b0866b131a1f343388673014a02840ea81e303b22d5c316864d0c52229c4ae80390286000201bc031022205ac026878b020a22741da81190fd61cf404e800906e6249c098861d09be2244008805b04fe21d41aa80370e2e201c16a81d515561a0414d4037912202a41b083b50232002445782e102a6152c335866d0ce219cc46f803711aa194c34b868105fa1c0c14d82b3084e111c0ba85fb06ea15244784131813a01344938031022205ac3c58105113a0464004837301722164098877502ae0f72098c03d0f161fac4578153097a04c40ed89688263237414d4111809a1bdc01841058fd6002411887af00de22d40f280351012081c0518891075a02a432d8a530c860444213866d0ce6235432689d510b20e0c4b882f5114e0ff42d789a881471ebc3f583730172298c21a825909620b5407a88a7029e22bc4ec84a310b22cac2fd83b7007a0ad42d285d30d4a289404f8417026204444e340358fd608c403788b50f5e0dcc05c80351122028c1c1897109a6229c45785af14e625a2051c7eb01520eb41b087af06e62164360803d115e2e6c49e406f8f5e1fac05c8a5b039216cc38b8b9310b101360188227009a00c4051838900de18543c080b5011305ac05c81c90b661c5c1a7406f8146013401880890376230c1c4816b0b5a027400483730172185403f872d06fe175c0828775099a156438b880107ba0bbc2fd85fd0b0a110443a80ff00de0fa457341058bae1cb405483ad0712002457282e1112e137c2a5866d0ce6235432686970e06109c2ff887506aa02fc1d683610e150226051804d0062022408286130fcd041604484450012027403f837f020a0bec0b58373173605b4309885482db02a41d683610b5a00f430987d1114501fe2dd85ad00fd041605481050d82152c33689110c262df442a8b5b12e2228a082c613115502261d6838902d6002414880b90ad207242d987170436022438a87d70fca00f416b84bd02da071c08285d50ba627cc16884fd0bea044423385330a561eca082c7d70e2a17ec2ff85490aae1574468886500c613f408289f308160fec22d85a7068215d42b882e9091a1a3c24b87e2838f175c0e5416d82d6072438b87e505ae0e2410d8427086220dc35c829702da18f432989f30fc6147414a4089888a16b4004809d011202a400485d7038e1c84429854b0ce61a5c3818427039717ec2ff855d10ea219423041c78bae02a41d6838906e61b0401e81b50e620674474827f10ea21942308427014f1fdc38140a3806202e4051877f014e04d630a8780814f09640e480b48147013401880a7026a028c0ddc615157504d630a8886814705ac00482910c3a1ef40dd84d50b8a18543f0883110c61cac4278207007a071c552889702a6028c4b081e303b20a6433686710ce619ac33c862d0c9a08ec4ae8039026a19520e3c775099a1564556815716560e5c2d185d30c0212a44b386fd11a2073c57782030a66019a0ddc61d0f7a05ac2eb81570c2a1f8441888630e56213c55288970146076c5bf40a3897a054c01e85ad001205f455186570cb2264c05088df11ca2354342896101460a6c2cf8209022a0de41bd831907fe0adc32a85510de1055e3ba84cd0ab22b3455640d78f861cb451340a7809a00c406b80a7006201340b5800906e602e401a83c314c610d412c84d505aa03d430987e71146081c0a788ab094617ec30085a5073e0424423414f92c229e44f4413193a20b9a07ac97117360b6a06bc16b00120dcc05c81c90b66096438b884d0fbe222c01e8153097a035c2e28207131a25840ea81db0cda1f0433c89110476060c5ab81b304b6222206bc72906fe175c56387c111d2076c198827f10ea2224432835708c2135c21885f90afe14742958b0c809b00c402682310ed502d630987868113135403fc5c5011101360188227006201fc0264089875a0d840548207042e294c3bd866d066e0aa407a407f80fe16b411886150f4a) (ReplayFast.packedGroup 6 0x146c10c81c1004d01561b0865d135220941fe80a280672adc4108033103a135c1728ac9157a05d2019c227006620640cc8ab880672d6417288210066205c118879516b21d3402a881b00da25cc1fe840101462092036c2b5007a130c1dc86b30d5e18ac31e86a108960baa02acb59104207243a68073102e0edc0b3881d056a16bc222871b102606b440c83c3044e298c11887750fa6218408584b10f2a207c1af8153007a118c1bd8a6114f61aa435780a50c561984472863d11b625b40be82eb08fa01b40de831700a906b6039881702ce2074113819880e7089c41083cf03921f4c5548819046201ca0b3c82102ce251440b416784620dcc410875710320724172879516b2089c3a687d30f3a059a0d5c2270fa506665ac874d0fa60edc15a85af06c202a4530803d032f08c43ca41758dda11c428240738f2a1d3403987751022059e360881e82af054c362414386aa16120a0c6c110ed04d643389b682632d643a64117832e0912088c09d110a00243b440f78bd6179c2e7891a81eb0efc16f40f1860a0c442a040d7860a0c442a240a38bd6179c2e78a2081431b3c0634089903a1edc0a3879480df095437140698baa0fea02dc0f101ed00e63be859515aa1792018c52516dd005600a80310ed500d654d8033877e1dd434d4031846200543c4401d8c2621fa00ac009002a08c404c87a0802b2d0c004c0090062027400a880b049a22f400c8424802b002404e878d013a002400a801903ee227c0348a650bce2c7c2f240158012027401888bd04a200e2004c015006a02740048019006213543dc824b121e045c02d4015806a02740048019002a179c57b837301720e6c13e801d006601bc3c080350012027400c876f0efe20540e5406f8bca179c57b85b312e210244c1852704ad00ce4ec806f0c3a108c1f48ad0803b02740048019002a0e6c01a85e50bce2bdc0198373052202e400e808908460f741f483eb0b7e17ec47984870ade127c27340898012027400c8015073609f407a401d84fa09fc2f285e715ee0e24037812f08460c441f483ef0d3e0924088813d10ea066448781ad03560d6400e406f82ea071c0dd40358012027400c80310bce103c0fb85e515ee00d426a824b1646185c50d86a30a3e1f2201ac009013a00642f3840f0bca2bdc12b80df059d00ce11880158f12002404e801913ca05040a1401194f2146a004c0151172089c00a88b9006600243f5803509aa081c3c582310f5e01bc448801106c20eb4054864314a619c433984270ca619344ea8859062a25c417d88a7115e16bc49c851b0b821e5a037c00901460c5201ac315006a1e2a00ac0330062184c00a405b82621e02019c06f1172089c019806f113a0ed408c88b9006202843d780d700121fac04484d5040e1e2c02d861d112202a432186730c9a02f2044c89d076a022400885d70fd622440e5889c8113175c3f5873b0f5e210443785af0ad218740ab8859115e267401e82b5118a1d4434c86d30dba29ec175864f0a360d8c277830280df00c412684d5006601bc09a861516f501be0188615126100ce01880a100de00c41488251049a13542028947017216cc0e48a51011200cc12c81b502ce056c04b8ac7011e0c4c35d41678f821eec360878e81af00c4050816703a6035c0ec88a5114e093426a82270bae22840ab8a0a83b302840ec88b9044e00444978157148a175c30741d984a209342e8822709aa135c5c885d70b7616e45a481570c11074e1d383b50aee23ec44a40d78062059c06b88b9113a229c26b82270fd6074c30e889100620e142eb81cb815225e44f88645088e237c35a81cb0b1e20ca0e9c8b911f6227408c803101420dcc05c885907ba1ebc01e82270fd6135c39e80310f160e1451385d70f9a055c0ed88af097a054c4c2817c81af00c40b38251049a13543e28031049a135406b85d083971aac4d440d78062094426b861501ae1e020b3c0a102ce01be45c822700dd059e1488251049a13543e285d112e21d5c26b822700662d2428c8a51011206d43608af2814308c420288b8807326f43e74031813a00c4050889f007201a2050c03900620274148878d13ca09e445e4039813a00c445d8227013a00c43f6884510e600240e5889f02320ed430a88bd003208c448787b10f9e076c14d86810d0a237c35a8633132600e405088930c3a216c01e86e10f1a059c45441cb813a00c43f68373129a1b2c42d8231076e1ec401e81cb11260d8405486c111622e6c47a88a8839702744a6885b007a0edc0e488450e8221cc39f80090786298c3ab8775096222a445885af056a23140a987510d321b4c36e87cf05d6193c28d83410a0615242c181d503da2a8c21b87f8820b04143ba80370ab20e5c10e8600830313343ba80370ab2055c0c08b2b16622bbc2398256838f10d412c8a6309462a3a0ddc435159e24b20bac175086a28f4496838905020abc20485e682eb14bc5c0416d89122b0c00382bc82bb0cbc41741118016000c006830d05c501362138a52806304440268789044e00c2098c6170f0d00c63c086170f121dbc04e8031003200241b9878704621dac2f285e715ea243c50c84230eda0fa45d185fb0ab21e12026c0310222013404e80190bce179457a840f04ae147c1138142809b04440048031013a006409885e70bca2bd4207815d02da))))) (q (q (q (ReplayFast.packedGroup 6 0x93428187690e9208dc12a8207027207d433686790df608f42f08613019218541fe87630a5a14cc290875f167a095c21880690bf60d7c0c0821a83eb1d24103825512c20aa409f814b042a2c9430a861307860b9c3b140dd8126002404b808f0dea02743b483f508aa1d9c06e81f504622c7206ec0dd079111565bc89188793002404987648353062c03140dd87ea025c047809300121bd404e8769044e03740c1c7670b962de42f340dd8012056c3a5874904aa1d1404e8769027206dc07380dc82731714126820704aa060c09c813d079103760ad874b0b8a16b43a482070e8a06a406e804f00962cf422a813f0d1a169c15484770ebe0604009836100d210ec3ad445582d2057c102831300c50fd60498009012e023c37a815b0e9602743b481b3037225ac0c18139027a039c59e85e90ece09342e282f90e8a1d94113874904aa081c1e4c23b0cf619bc4b086130ec607640ac42f9801208c43b241938e8e00243db40d581aa21aa0bac35302560efa096c2d107820be207dc3c9086e018c017835305fd035606a885d045e08cc23e40d581321de203cc351079a10bc168832302ea0be2007c5d506d2101c22c83f500f20fec0078095013203ec06a812d00c6064c38f407988b201e422a4483882a17aa23ec81300121d52082c2310b9604140ec822705be0cda23cc4350bf511d620885e688bb018c1d982c50b0906fe2d581be804f16e401340bb8b7202ea02ac5b900a906062dc8938820b04140c041bb897a06ea0a7c5ab029d00fe1a4803e888b104457d43e1888a0f82210c445084104be222812e8883111422043bf88ba0efa22bc457077d116e22d83be88b311641df445588aa0efa22fc45f077d04ae09583be823f047c1df412182420efa091c123077d10be21783be8817102c1df440988120efa203c407077d114622883be87770eec1df43c187820efa1ebc3d7077d114e22983be889f113c1df434d869a0efa1abc357077d0d4e1a983be86a30d441df444d889a0efa21bc437077d10e621c83be886710cc1df443188620efa21ac435077d105e20b83be882b10541df4347868e0efa209c413077d049e09383be883310641df43d187a20efa208c411077d0f0e1e183be879f0f3c1df412982520efa1e6c3cd077d11ce168821e88db09f44eb43d587aa0efa233cac110fd03d618a80f50b7d0d6e1ad833686e30d241b843b187622a521dfc3bf113511860f7848c889719644888b5a889311c4158444783c607bc0ac43bf877e27ac43c8009045e206a216c16b002910ae483897c877f2d543ae43bd843617ea03dc5fd0bf6160403d810d077a07141df8286884b0e6c1234423868600b2081c6b511ca040a0c7c00f031e056c5b44405833a14fa09ac3670b51000e001813482eb000c0ba43f580062a9a1f7c00309b90f9e0018b4087bb000c46443d3800618d2155c00305550ac600182b0861f000c18740ff800603fa1dfc003118d0ef6001887483db000c0f643b98006247a1d9c00310d90e96001895a8737000c43340638006018a1ccc1c302c9072e11788b2837b07bc14a848e836b295c3e9400d877a0e72005c6c70dea002404c86e8800706d4006800b0006072c0de4397892a11e20acca8b02b105b624a816c806f00dc0ac4105820a05620c0c18102b10e3e24a8aea8107020c0ac43858f3a05621c1cb4702b10df624a8a5886e32c040ac4363892a21821adc92902b105a624a816883d307a40ac435994ee05621a7c4950c6d0d2e4e28158866f2ab40ac432d8d120562194c80f02b10c8e52681588637250c0ac4317931e056218ac9a702b10c4e4008158861b1c5c0ac43039006056217dca6702b10bd651a815885e727b40ac42e994020562173c77502b10b8e4d5815885c3232c0ac42dd92ae056216dc96302b10b4e482815882bf057c0ac416382c60562168c2dd02b10b162ad8158857f15840ac42bd8abe0562157c55502b10aa623a81588533125427342978946056214ac4c902b10a4e268815885071254274427d89a6056213dc4cb02b1097e267815884bb12542b1425b895e056212cc4ad02b1088e2548158843f12ac0ac421d894e056210dc55902b1084625281588417127c0ac41f7894205620f9c47302b107be236815883cf12542b341e5892a0b6a0f1c4c702b10766266815883a7125427541cb801a002c00186e900121c7411787388143051c05041c98a3a15fa0e3c32306b906f6363800d136506ee01e89be836b0264006800300161b1a043c08701f905663c28159045e22b20d6c3ab0d99028605089da83330ecc366415982b2024c3b04159903e002404c887c829f244437d859681fb0fd40ac402380460ca416940c585ae053a042c0c5010a03f20bac2c5057e2c220b3c517034e0c6c24040a583ce05f2051c5390a4a277a02ac46302a60152039c52716e901b625e8b8a80ab168433a821880672084019881109be16fc019881107a6205c1e3881906c20f5440d83db0e9a0e9c41084df044e1f4c42480a900aa20740368b63104a1974359862b089202f2036c36112821adc46a865d11b2209202ac03310220f1c40c83db0e9a208411387d3015221241e9881706c20f5440d83a7102620342d780550d521acc46f86b511ca18ac381837d017e10a4215882704621e5401382d50e2e207a013c1530a96) (ReplayFast.packedGroup 6 0xc220aac1c9102e02b430b887e815b02b40df411389160c742bf40ad82aa02b40e48817004e220400a84d70b7e0504372811282470ff422d411980ee179208ac431077902b60aa8027015a0e0c44140ad8172009c440822f05a6205c08881e90605009e013888081570ef418984408093048c21b83be804f2d4c00887bf009208bc40b809d04621e8443d85690eb20454013884b007a2ddc32c865f122219345ad88830c361e843ac88e30159009e024822f102e08c43d0887b0eb2045425b80110f7e076c0a3882b0c3a137c43b82270b7e1f741d383d512be02a408c86570dd6237c35a88e50156009a08ac049045e205c04e888504620764173835b024204541028615110606444a8840f0ef9045602482e7045e205c04e8885046207641ad8121020a044e30a8882809322040d48b530eb2220421687a110f621fc26080110f7e051c13c87fb0496078428787250c2e0a244258a890cb2242c48881a5034e059c240818505720a2c42f811502260122145c88104f21fec12a82270fb90a2600887bf07aa089c04187dd04aa267a13cc09d110a21fc2eb86130c2e03ec441424d85be0872102c21b04be0dc403d85d50ba61c420f4c615024100464408011035308bc40b4011910200444e687fb013a221447b88830b8a184c30a887f04621e8411982270eb21f740d4820704aa21ec39381e90b7e04840a0833683d316f426f81d9109607940c086c106be21dc01cc4350739004600888830a76149c01c871080232204008852d10fe08bc56940118022205c0e4c22f1101007616884ec8023004400e41c3860a0c4429e4011802206fe3ee815f844e2202008c15f139a1fec0df87a1040e21ec440822f102e027412a88850baa070c21883bd0bf625842a48010838722041178615102d06fe1188880836f0b444d240398b9e00e20d7c1ed0b0504ae091812b00c506a604e8881085a1e840d488830c26185443f88fb0a5a0c5c11381410fb906a630d8908832314bc5b340ad90fe17942f38af50a3e02b20c1c153007a06ec0368335028a075c0ee80a282830f541e1814082c7054c10381bb11fe08520a0c1411095057e29985210e2104b621a85fe82430f541e182de81f711142f340ad88121c42033c06707ae02b416d82d10746058c07d406784be0f5c1a8832305a204b416d832905fe0b040af8013005e26940908066803f0d4412f83c105a205a4096845f05fe268c00f41698256048c22e407986d2101c45f400d86ce0b44006825f00f1056e15781c881cf04ac10082a081ab0f544b7406b80d6039a013c0d5004d04e606a81be823f0354285411b81aa1bc205dc0d50175012606a8048821f035431f402981aa00a207bc0d51495039e06a811a81cb035441640dd81aa23f206dc0d50d3902de06a86308147035432a40778b9e168c03b822f0a6a24043cf40778c3602742e785cd0b46240c4ef4069813a0884113882280cf10cc22b405d8c0a22ca027c093032601a40c1808f012e1bb406e882505162084308808f012e1bb4049874d02b6070c03b837301ba209405b828b1046089c3f785c50b5a036c0518067009e06440d481b2809f056c00988d3009e0172051c79502b603940518013065e0c8412640a39042028c40e84c102b61fbc183819108ee13e427a813f0b5204ec1af83c30362012c073815f03d2018c1ae843708ad039e3e9820708c60d8c0c085a10c72099c33a86d714da209a072c1af00bb017406c80e881b71e541b980e7082e277c0c88477122606dc0d8813f103a13e427a81d5029605a4199881103d204ea03bc0b7011e025c37680db0516208403b80730c22209206dc0e3016e023c04b86ed023e049c031818b036e06c403981ed01fe0ee4412810f0b4617f413c40b7811e025c37680b710320dac09c80e501c6036c07b842f023e049c1fd80630b46062c08781ed036103de07280f703e904e605b808f012e1bb409c80dd03eb20944118611006504e604780970dda102c07b828b103210bc205836b06220c1404780970dda04e42d1847105520e5c1fd853d067504e64108819085e102c04780970dda1a7c58280f70e6a116205bc305011e025c37680b708e214dc10288250a5a2084308840b021e08dc17c80e90096116c22c882307aa0d72087c0e3023e049c031818b161d02de411808f012e1bb40ad87ef103a04e441285c50b5e0d841c48311060a1e54049874d044e00cc3e980b70ad2081c054853d00aa07d41548077046e03a4025828905f2043c031815f0f310be61f883f285131fbc3e9820706c2094c14486430bda19b41ec8650846f0fdc1fc85a880ef038c0dc8077036d070e04780970dda140c0e1830503ea081440e823712aa209211bc50d046d08163768373040a28b20fac0e707da0fac46781b68387140c04780970dda019c145882102722094286881d145a07d40e181a9064a004a145c569046d093607480fd08b508de019882280cf11c4154839708ee019c0094205859a0fbc41141c388e2056c0fa805d035203640e141f5932a234a0e1c013078a019c03b80e883530a2c0c881c3036e012c102407780ba01dc0d4418380d208c44114139811e025c37680dd96f203da034c0930326023c04b8009013a1bd43b4818301ba024c0048097011e1bd40ad874b013a16b417c8069044e1d92034c7450b8a)) (q (ReplayFast.packedGroup 6 0x434147409f812e1e22040c01b114a130c42b84c1116600dc0b984b102a6052c0408789013e22ec04980a7019205dc23940c9911e17740ce809d10461d9405480c901ea135449d86070ce604a40d481bf0d2e1dc444040f5884a09241008355024a161c07480d709f60572064c09d1046032407a84d5019a0ecc069811907ba0b140ca8b3a823303341d982a1047e27fc154813e81eb170c1038267049e24ec114823c814f22ec2da85a3012611cc10f8765111e0b5405480990399027e50288b88103006c45284c310ae130445980370962054c3c480811172252c58c408191760ff4040809f09a9020604e8823041e181c0d4840b082e007c040882f09f20abc0ca81c8813f229404e8823049e014c37c88df1276181c0d4801f111e024c054876481030d4420584170afe01e6157882e80a716ac2e185150bc100ae2048415105d006e0b98153029611ec053801b116613141c588570f1207bc258848f05ba024c1598881055a1d9200dc0a701ea054c0f7803702e612c40a5816b0232006c1e284d51176027441184b1033a118401588810b5a07bc23d848f056608b4282876505ca0e2c1b080a9075a2982015c1ef00f200ac165848e8057101c2ed8305026a0b7c04c825900a60b142b985710256117c22d83d1086601140c8401b823200dc45d80a70b8603d41f1815303de20f40b9817102de12c40a6802b040e099c04f86f90e02237c33b866912761ac40c9824f047a03240408123034e140c08f87930c4a0acc00d409f806e22ec08c80a701ea054c0f784b1029605641e288df1276170c04e8823049e027a0acc0371176099c1038119014e170c07a815303de0274411817102de12c40a586630d62064c127809f127619b433c823d0192048c0ac81a682470274411812302521e220acc50308c1048e0238789081603a204fc1ef013e0564447836b085e088c1cf82c5077604ac440848d0b5a140c2b881230bc105660548b64823300dc45d8607014f12c445c88d908f603d401b88bb013a208c0b98153029622cc262838b068a220408c8429075208b43b280a9014d046619288b881eb00dc0b9815301ea22040ac84c50962052c23d838b10ae0814417828710ae12c41c387930566052c23d838b011a1d94156811911710ab61d680a906c216b45304287917616d4258814b09ea096416a878901261d9405480aa840b07bc160848e82b312c44598b2d08c103d62588153029603d44598b2d0f260c6c16440f5898a0b7442b403782a6052c01b80f5088e22cc262885702b20b7444081ed80122d9207ac153006e052c25881ef043e07b40ac844705a603d400883cb0012185c3b141ed82420b4a0acc03702b208bc0a984b1029607bc10f8033098a20440de82ed01050786009830100be0ab20acc82302b208b43b241c58c2222ca0acc14b006e11ec0a98447116613141c585bb10ae208c25881ef04460afc15e821f05aa05cc0548159038a07360558880838b0b0c1e6807903c20cac4174159829600dc23d8153088e22cc262838b015216ec42b84b103de087c16a83af02b2266448a888082b3052c01b847b02a6111c45984c507160ebc05481730fed00de0a984b102960e442608037116605640bbc2a913fd02ae1d68176806f05ac107814b02a612c41c884c1098600dc03d81c5015600ca0e2c4c10522189a055c3d70466073203dc159061a086c03d861d1246168c18185fd0bf60bbc18980ab040a161414e81ed038a035c0618286806f215401b830c872322941c8822f103900de01b82de87af05ac18a81d915f10e46452839110f60024119875e879300243af407b82b2168c03d43c58d62064a1dec2a905610ee603b8908802b00543a2439788d213ca1cac20704ce24fa1c9c3c30b7d0bce14a82f286eb130c1db82b511aa24444bb8374862f00f426183b7056a293c175869111aa24444bb831686eb0c5c1ba43838b72237c472849d0936152450a8b0686e307e40c9436988962dda1b2c03d097e0edc4e0842305d50d8e0ed833086bb15742c281c50bf90cee1dd88ee8633155c18c8a3c80f70c4c10d8581076601ea199c5cd15b5045e2ec8116865b168c0f985e515ea1502161c2c304f61e4a0f0c12b08b2117c21c81e080f30f3403c432588120c1a191c1ef091e12440f18542863317f40868440862f166c1b284ff02710c261d982a0860f01dc2f341a98252104c0d442f383de087419684f505e507660ec80f506b5064e3e5822f060e02e40c98ae30f7d05561b38154860f12143a3430387aa020a15cc3dd0f110a2e21383be85130d041ca4279813a261a06dc31907ca036c3fa424b88c612d456c420587d211020f4c605117100e61dd83670071006604e801883c30d4c03141cd8ec6002443f41c98456072416f83510afe161414e89b6839309645a68164837f116c22c835107bd06a61e6835108bd031e0b4845a817f0d442bf40bd91aa031a035c0bd00d602fa0d2c14716b626040dd419180fa018a0a4c14913c5059e11986190221029601d80a482bf10442f14155886a0f0c1ce410f839a043a008c0ad10fe009c440815f0392205c118801105a6185c0a0c12107aa0e12008c88104661d640e4881702be1f74013809d04621e8444280ad0022119c43f8153097605540a0896f109607941c9806d10ee195c21a88df14fa) (q (ReplayFast.packedGroup 6 0x15241ed8a9b0ad208bc019805f005e089c1178091001e02b42d788e6805f015c02c802f0082005201cc0b5018a00e4119800f046215a41178033044e00540ed80fb015a0244004811f074e16f409083c3066e1d6c25e815305ae055c04d807302f2195c46f838300de175c1bf4073801211bc03985a30baa123c2468327164d01ce237814506c20b5c0a984bd00121c1c3a785ad03b609441c186a900e62c9c29588ed092501ce25e82d702a60e0c34085ed07c610c453e8a6f00e60a6c0798a710fe9047e2b4822f006602b400482310466005400788fb00be051c0fc40fb8ad208bc019801503b607641e7803511f6026c0a385ab06d2145401e867e807303ec11982310ad208bc01987af0ece002400881d9079e07941138ab1007103ee1198569045e00cc2e580ab001203ea062c233001e08c42b4822f0066235c3cd875303b6002400881d9079e089c47d87d710a2054c0a3868306c6140c42c85cb02bd02d61ea8922813722245c6875e809f0c442e983188017004c005400f845e003c008804f0ee6003c0088009009e08cc3a140918fa61f74004874880bf07ac43d400f845e2adc0b380b50466024404c8231044e005400780350135003e41a800e8017017c180800a816b172c47b895115ee10340c6825681372a6c04d40a18136005201cc7eb00721d9a04dc777071e1d0a048c00f0c2a026404e809b01220ef43c5861b0bce0e0454b409f80121d0a039c4bd0141003e11781b90bda08cc007861b08ea027c03980b380120042007c20300220264007878a807322443608858801f06e41018011079e003c01c84d50bae063c1f3400f8862003a01cc11f0406004404c83cf00720b9c05a4039823e00e41188233040600441e78099044e02cc3b74029868600a2059c0150b7e081c12a8613016603144918786818b1b043bb40b38ec6135c54d875f018a1d4a01cc1b90406004404c80b3044e05540f280390efd05561e785bf0efe055421a836705e20efc042839e816706e41018011079e16fc04c8233044e1dfc0aa8297086a0d9c300839f021202440594203840608bc0048773045e013a102c2b5007a0edc2d686590cbe2354488837512ee19341128a111482100c48b811a840708cc117804f0e8507e649182e70ea6092c36488df11ca01bc31d851b09aa1d6c2a485d708f107ae1e4881c839b18140a641bf8b9a06fa0dcc233011a047e11781b9102e08bc08f41b9845e2ada0cec2b506c9059e04e8166832706e42464141828222ca039c07303250326064819281e3067407841c9833a0cb20e0c19d064506be0d78192831f063c0c941bf95be064a06bc19d01ad02260ce8088806300c40c941bb8742064a0dcc28d032506ce52a81928363067450941a387a6064a0d0c46b032506560ce897e8097012c0c9418b8316064a0c8c1eb03250636293819282ef06742a24173833a1502028c19d00a105c60ce820282df14e40c941698366064a0b0c1b903250576290819282b314c40c9414d916621fc0a0c22f10420024119876281f3235455740b791aa24441bc859b13f100ee01d8a228003054c1218219041202dc5218000816f070433e868b00121674103849b05b21c0c2f780f904d9016e0a9803d0376060c0368335028a152c0ee81d70c3e016c05b413f8772064a096c18d0325048e0d88192823f013c3b94119849e1714103815312c219b433886790df618b411d85e1034606840bc407391ee179c204807281eb08bc3b240c98a7607e4130884281571d9404fc09f032608bc3a6809d0ed223dc4a885270155027e117874d013a186c04f84750eb1027e0648763013e1d4c1ea830312de16fc3af84e50b5e1d145398512813f03d404f40a187560b5c53789ef0e5d00de1138036813f0b9406487630ebe027c3ad823101421d1204fc22f0e9a027430d876901920f0c21a812d0726089c2fd82310532082c14b809f13420e8a07ac307066602aa064c0c901e9044e1a8825f02d103d60b085e681931054055883f129102ae20480aa815f14ac08940ab882a2c9a053c27b12c9027e2e58b108103210c0c9401d8a5a064a00dc1f30a3e13d412d801d04450016002822f003500de0a082d28037006c0028037010200cc05c808d8222027430c4081803602e40a98005006e05cc0a585690982131404082f305aa02342da809d10220b6c40c80a905ba02ac40b408d904e216c16e8110810322a404e881c80370204002808d013a006c3b182350065006e0468153000a083c260809f0c1608d43af801b05a5027e046809d0261023600280370119020600280370ad20204019809d011b08cc3b44081845e001200dc16b02420f541e783850ea6130c3af40058036229426088b3006e22ec04e88230102064c0fc84c310ae12c40a9814b041e05ac2c5809f011a1d94002888f05a20db412c82c5014e0a8414780af15ad029e04e82b91045001600288bb09aa171c1338207013a208c0fc85b5041e02e4321866f0e0a029c12c85490be2109c214835102d20efc150845b079a26c4549804305f9029e2da82d501920244440409f806e054c25881730036229426088b30986215c040858b0326052c04f86f3077a04fc239818b014e223a064c3610152190c1d687d4814f135445d809d104607e4107822d0eca02a441483a7075e0d4409583bf0542) (ReplayFast.packedGroup 6 0x6b205fc38105c10236046894b001620bc29782570bd5027e12f8142813700240794091904202d4412408b8096009a044c25f017d005600a8ab8810b0edc01e80ef12d9020e2d4808b048d00ce0f9822900be096c09c82de804b23040874015844e08c40078795004a022400a80330262003c005809f103a143c215881106061f4c308860b104a186c0e4812700531794078838c804b00541b9829508c206f41938025059a07bc14a8033006e020c308860b05da209430d821d0b52179c1f5838c802b065c0988091076a0054172800f0066002c406871b02d6027c25d80291032089c3e98153015200040bc8085011100060a986570cbe237c35a88e50c9a084c0008640805300541188795001e00cc4f382270051024600a83d5001e00cc118896f044e1e54014c81d15d21f4a00ac0150052065a00ac015010b002c042809a80530054042800f006620942888015005204c2042c077060e2bd4199810313bd00565ac8015102200cc007881d0a1e193c36986610c561b2446f84b90262203438d8039035500a601483730016027c06a81fb102100a61b9800b013e00cc32b865f13261ad447286950dce181406a8811022a0edc01e803703ca061c04285490122017c0e387ef0ad604dc17582b700510246213813906722062014c0330c0a264c373865711ca0dcc005880d01aa00dc408811503ca061c1db803d010a15242a7802910320f0c09c839d0b4a017a014c65f0d2a195c1d8802901210216019856d0682021440c837d150d02161e18139044e0efc04283a283f700f4172800b022a05f401b818782a606aa093c0330b5e049c35c8187085620420c3c27d06960c0c10e881905aa2ad2093c033098218b446d818713fa0ba2082c127020903a60fd823e800316e4000402781d2009a093c127004d098620b80268097012c01340df81be009a071c0e3004d0496092802684b310740134257883e009a069c0d3004d03860708026819f033c01340cd819a009a068c0d1004d09562f6828e83cf17b40f342518bda1592127c5ed0885017e2fd805e849717fc02f423f8bfa017a11ac60100bd08ce21c805e84530af402f422584fe017a10fc28100bd086e13b805e842309d402f420b8876017a101c43f00bd07fe139805e83f7157402f41f98aae017a0f5c21b00bd076e2ea805e83b3174c02f41c78bae017a01cc3b70071036e15180da80d727ec03541b9801219420dbc5af062d06c62d58374816f16bc05b4183897a060a0b1c5af13e902462db80908037148c00d401f8b72058a006c00d003d04860058120806f08c401b41af80162812053c1ef014d056e0f1815a8353003c2c54199881225620c7c00b165d063626c84b2802b08c400a417180162cb20b6c00b1321059e03881c682bf215c005885482b31cdc005873282af10c402f41558eca002c3b14145907a002c41c413f801e220209cc43500bd04be20085c5049e11ec42b81110331032602f88b301922cba094c8b300ae017c1ab81af0b0e0a0c10d41218802009c45c894b1632281208ec11d004d047e1e0842f077d045641084c51021044e12784d482232be4005885709862292082c45b00cf102c013404386a2044c16883c100ce0bfc22f8043036e266a081c40f004d03ee0d4802681e7016c00840cb80e62092064c5d50229031600585870b060a0c16240b5816a02362e7808c816b252c0058991090620ba056c4650a1211fa050c419004d026e04d8824813f076c0d88820813718444104099813a208a04bc7ad04660052049c097004d023e0478026802b08bc00a879481230b5c081408d9626009a040c11500bd01ee06586f880eb104c013406f8252009a02fc9890172265c046882680b70264013404f8126009e0138788808317240fd4039807a245c02d40278466002c3c38039004e1df411787730c2e0104309878a8083172c23a40278e86002401340398f1a0274013c22f0ee500660ac85e5027e00e401380190b9a0204005804101921e7a020cb730ee500e60ac85e50b9a0cf40404035922223544bb89170271008e22f845b085e0f7a005c569001608bc019809d0f1a15a411780330016008c04c8110805f16343814023801615a411a82790065002e1198569045e00cc01c8023005e089c04c8035001615a41178033126e10b405081d88047089c2f68023006a002c2b4822f006608c408288f90141008e2b4822f006602b40048a2e80172a6c119822f004615a4019834900de172c01c861d009e002c0568b13013d008e1198569045e00cc01c8a9b004600be30a80728047003c01184df0b960d7403185bf07b608bc4a78a9b005e161c1188170805f172c1898569045e00cc28185290a5e017c005843d0bfe094c1428091152208c400a402389be2a6c01c8569045e00cc49183db078e013c017804100de172c03a852f001601ec171834f05fa008c03e8b13025d01ee2b4822f006600e449183c7009e0f6c03780750a5e002c26f85cb1536010401781ff0ae617ec1f8809b06b62a5c108822700f5026e1a782fd02da2a5a03ac8f700dd01ce3b380091105010601c892307b62a6c2b4822f006602b400486e5008101be4918569045e00cc1ed8a9b00de00e2017c9230ad208bc019803907b6137c54d807505c616142c38503005e14a4037c0ad0012010630a8766805f)))) (q (q (ReplayFast.packedGroup 6 0x1cc0378391002216bc11787ad1172013c3b2807d008a223c0548361008222cc05184d501de081c2e2807f00aa094c0f580d50541028e0e381ff019a091a020c011111e0eb41b080a9117214540a38737107a16bc14884c114e6028c26a80ef0b8a01fc1318265008202b424082bb0c9201ac1ff864b01ba18b401d4041840e0eb41b085bb0b5e1b2436886b5008218bc06d87028147071c0ff81dd036a0654154808280fb0e4445c8515028e1cdc41e807310ae044401e82b5034a0edc102848102fe1b440ea81df0d2a0a8445982eb04a607fc0f5834109aa03bc0bb807f0272223a00bc05b00e6005c00782210fd1005e055807300de003c00888b901c2135410385c5017a04e4022801711660dc4150810906ae04a4001845a808b04e403783c102ea0efc22c8109068e019c087824a802f003c3d68391098222e42868569015601cc00880e109aa081c2e280bd02720e2439b883d00de215c01e82050192005c150824b046a07540d1819103b607642a4825d02fa03ac417815104c2067422d86930511005e2b4807301c20044037839104a6086c08481a30096005c045808f01b2070c0b0401780ca0edc260850d01720ff422780a3036201f43368045002e0392064c3bf08b20d041fe81b6817b1eb45a8807300de0e4444780a906c201540fb80bd116603241b88129036507de03781f704a60a840d182330496076c0ec882f04c20d1c22d41f78372190a070c1ff01c102f6260888f075a02e442b83df007a0ad405e86b70d221c0c175842703ed02ae0078b648013004400480ab0c260552002c2130b3a001410641f786820efa093c1d903f201d2039c04f03ce061c093805b00e5049e02781f7024e03ca0fbc1e701e60dcc309814c815702ac3b3403383b200ca0f3c015104503a60e3822501d1027e12f809f15de039a0eec1ff0489072627b84f5069506f61e0824e836b07fc11f41b382120a820d6c109049506ae0ff824a832f02842f541878c3605ee05085e682ef116c0018582819b03340378308829f071c12540e181c2053c0d18063024a0a820b1c425019a018a0aec12500c503f6047845b01fa009a0a7c1c7043e053a070c1c7044a03820a7c0cd048d039e0f581090286039a096c003080904ae09c824a81ff087403a82de81cf07ac11f40e1825a091206ac23504660eca051c5910b26004415a816280eb04e402f404982720cea001c00300ea002c440804f024d004e11587ac800702fc05a800b117204ac024800301c2061c3d688a504421fa40a98067031e0cc40378a16800701d41a8812b002613642c28201076603fc084810d077e0f04001401382560384024800b00261eb425b88a48027094c14e829f014607fc0848211025608840708049065602d406a815d00ce004c02581b281ab002c1fe80d4814708b4110807500162d4409580e106a201241488503016a15a42d880030f5a047c07381b5107a05540c788a502a6239c4cf8b5b0aa6077436486d311be198410a82130292082405140e7801622e206ac8b90fd222942d580e6817f013c05f8075002102fe0c381150092140c1fe800b114a215c32782b506ed0126148850307fa02d4005856900ea004405f80490962078c14980d502ba088411681b5022a22e441e873702aa1eb44528857028e08140d8803d02f61a440a589c105aa0d6208ac00b0ad2106c0aa40bf80ea04ac19580b506a2038412f858506e2061c00681770442000c08a831a809308ac095832b0442012428e81ef043a088c0f083ed07d60b8405f4049845a08ac03a801102560ff405a800b009216141a088b9022f002c2b4814e809304ac19580b506e20a740bb84f9047e002c05a8075002208ac1b88221065622e40bb84f709f20a742be83b302560ff4001804904460e9c05f81170b861eb4452885701de0444366418780ce05c205fc399017d04ae27a80d4824f002c2b481550012208a084c21b0422018a070c4e306a207f2040c1430102049a029c1e70b09000e02980d506222a844db8003025609c41ab824f01c20efa029c22d04420a44195800b00ce014c0ae882e80f7002c2b4888f075a0552029c32b07fa02d4005856900ce06d4417851d1172229426a888f01de05540298267040e01ea073c8b909aa04643d6405980b2015c12a80e681c308b400583df089e114406a84f5136e000c167829d01c2161417b807c81ab0cac0058067105d02fe2c280bf01aa0fa41f5818706a2114c1ab844f05420e6c0e7825502ca0424154839f0499061e05f808d001604d630388b881ab03540b281cf011a161402d842108a60a8206ac585068216041fe808d001615a41548013043a147406a835105be04d4008822d1172053e41e8737114a215c3d681b702a9035602d8420817f02340f580d5022a0c7c2c28143047e017c10883e9089a059405f84208287168c0ed81d9024f078410e411583d60ecc1cc821b055208fc11a821d03b6076410181e105be0d24195857e81ab07ac0a5808d001612c40f180d5063e0dc41d9821b047e071c07781d507fa22e445287ad0a2a051c0a7865902f1035600580d50227076c087c1d9105d03560fb825f03c612c40f58061011a002c11f805f03fe08441f48165002614040ae80bf01aa03be08988b881ab0fa421081390022002c1fe88b9114a215c26a888f0b8a) (ReplayFast.packedGroup 6 0x32411b81db02ae019c04581ac806302ac02580a1016a01ac01880a701b20aac0f081db06dd00fe05a81eb013602bc1a8803f01720202021c0a1013a001c02140af819e02d40f580af0285033e05a81eb01fd018e03180bd80ee179c05e8b2880c7016c4408063013f07b44114063917204d403181c5016a07ac04d821d015e0b7c0a1803500be082c06a4063826a22e403181c4812b05ac0514063814207ac04f803f0402039a014c029015501460288063019e009a014c0b5014200a2019c0330142025206cc0b505f50016224800481af063400240438086001206ac171000903260c98004806f00dc00240a7814e0012062cb030009030e0e08004817b0ccc002407780ee0012057c0af000902e60ad8004816b07bc00240ab85ea0012050c27b0009027619480048137078c002403f807e001204bca2d000900c6018800481230e1c002408d88de0012044c1bb00090216282800480fb24d4002400d801a0e2a03dca2b000901e629a800480e70a94002406b891e0012034c4d9000901361638004809705bc0024035891a0012016c491000900ae2498004803b11c40024019878a001200bc01d0009004e1608004801b11ec002c005001e00340028017002622e430580191165004e0068607002d0036002805b027e013c002800f001a1fa40348016801b00140d48765002e02740f3806f000a13541338207005a0034001818f00260d4422d811f0099004e0168005001a063c00180130056005c02d809d03ce01bc08a8023068200d2006c4d50026005c04e81e7000a0e441b8804b06a200342c386dd04be19d4185404b802e02740f3806f000a0dc4150801302d6083c0158115006a0d042c1858700960a0c130806700f1012e02d80170046116c025810d049d00d63b28857007a0e4415a811102d61cdc41e811705d6100c34c86910c5600d2025c017013a079c002837108b6031421b8254805b005c015805b0399004e00b809d0026079a015c005001e22e40df802b034100361a885830b0e152428d825e800b005c04e81e7045e016c440802d000a077c1c8800d10ae005c0a3809d03ce143c116842b0ec900ee130806701be2bb4417400d800a00343028016801b005c04e81e7045e005c04e81e7001a01bc45c80a1032e179c061879f068e0cbc039402d802e027405181e680530d2c0e4847303a20942006c0050c16005a002c04b00161a9c1c8802900fa0234048800502be02e41b98115001a0ad40ac814500161454110806f045602b404b8147022200f424082050dc21b2436986d10076075c35a862b0d2a0bac4e08341005a0e2438183df051500b6042802c801b05640a28515096a193c36486d3044208ac46f862b0cc202b401c8096800b00a4048800b000a03ec440400580520d44048808d0172002c03e80170722088403780ad0b6a08ac04b809b04be0034447807b0152022406384270e061af435b862b0cea24440358005042d01ae148826904d601aa044c029001601f42ee812d04c2019c03c808881370e440a3802906a2024403e85150b56177400b88e70d0615240ea8583054205dc00180d7021a06f422f4091802e002c04c408d80162d9203ec029002e027404880c9016a072a014c029009705040794029802e181c04680c880371dc44474017803600a43088016808f076c105824a8037006c00786a70036003c45980ab00fa088405680bd008e0dc401480170722012c150811d024a018c00789ff01c6062c091404b8212012c12980e109aa081c2e28371001e1cdc4ff80b7024604cc0c7813d03b6026c0f582f900bd026e2d5815312c206043368671013625dc32982a6816f0dc40b0804b01c606ca055c0ab0036003c00b83b50d4d02ae00d80aa81370ad407c4047803601f41c88111096e011a014c01b0052003c45c40298c36006c0078028812b07cc1148222808f07ac1b8809e805306fc59485e68037011c00b861101e6006c03e804f017a011c0ef83910a1e051c07a842b045e215a00dc09500360dcc18a833f139622e200dc07d009e004405d807d017a011c0ef83910982143c2b4814702d6025400b861b0bca179c07a8af5005203c41fe83b502e608fc02f821b088211b400d814b02f202dc32c404780fa072c06a807d012a002c1c88017017a1a9c0f5809b09aa17142ee800b01de14542d58147024204bc2f0825f013e1c040ea83b3040207c433481a70436039c02382350692041c1d2857f0656009a06ac07d0197032404681ca819322e400588b48137071c0da4095872201f404a809b014603240ef822114ae054c19880bb845e22e204dc095009e01f41c885690016055445c85ab0a2a02f45ad86c90da6198446f84b7028e15a40ac8145044202b42dc81530d0600ec121814903aa026c26a81370c3e081c07b80ba812b01f4110861b0722025405e40c9839601f204ac5e704b2025400885af028229cc52b40bd80fa028e11580968137071c0ff80e90542092c080815c812b17940d7810302d901f60f3809b00fa025430d85e70bca040c12c816d029902560988617002d01f603e809b014501f603e8937012a01f2056c7e900161f9a051c1f5002d01f600b81f50c2a013c0654073814203f2026c04d111d005e0c380730456005a02ac1d9045208fa020c1c70355005e02d8073002e088452b4017802e)) (q (ReplayFast.packedGroup 5 0x1bc02d8001056618341bd802706be033412080c4801b003c459801706e20584000801300b6003200cc007097a19b4323865900710056003815309aa03bc18582670cda19c400f86790c5a0e540cf806c801b1834016400384c2116a000c22f017a08bc0278007001a0b9402d88810e6e20f411088b90eca028c52b85ad0b72054c00188b309761814022888f01520eb400080a5002a13541038018802b001c1d680a90976054c2dc8291047207fc0a784270e0606e435e86b90432152c31586530b3a0092001c007001a22e43b280a30442295c0a985b900b622042d6801509aa081c0018045111e02a400cc1b90431000e003822114ae005426a80690146016c440806f061619cc34b8019000600ba00cc35108be116c1e0801a801b013c45c81c501e622e40068765002a1354077801d0df2237c00c401d8b8a01a420085ad0bc2140c0174019800e088452b820700d216e405181530616086410a80a904a6223c02380d5005d00560038069011a035c41785db01a6091c21281ff04de0a741aa8052801b023c00681c48027023c00e80930561003600b806900fa00ac00682aa800f001c02d8037000e002c02d814d0026185c00a4013845e001e02d8881013e0884003400d809a00aa003c063001a016c440809f009e1d9403180070456016c05a8021002600641308113105e08a4019805500ea04ec10881648033018c003804b00de00fc02d801902720f7c22f8167010e009a00cc0b500c6001c010806f08b600640898321063a00b2009c0b500c6001c010804b09aa08ac3f488b900b6220405080450062223c077807f04a60154009882e804301bc0ed815700ce092c22d810900e208dc0134019800e018c02f824b08b608a4084834d105d001e0318081000d003603b819900f21792003c04f000e07a4014400783d2018c4598021016a016c04d803500ce006404c800d010601bc01180590afa15c41508223060a073c0b2800700a1008601d81e9004100ee05087e9001a1354133820701061d9404c805b1102018c0f488b300860d444478a53084e019c0634029816a22cc04d80d50069003600688b900ba016c05a809b0109003605080b5001a004e009806a801b0264006802100c601bc2b48029014e20bc2ec8aa102c6015c1a9824f00c20b3c068830f0076116a030c0a1005f023c048402180c602d4459835100e602e4417400d81321d9404185db06220c1402d8881117216b43f4806300de019c0d480d3004e1094124802100e2018406182cd05660b9422d800d084e00bc4864083812a0262040c07702f5012e02d80b5038e07fc09580828063028403780b50062) (q (ReplayFast.packedGroup 4 0x402d80b30c2e0552000c1e70442013c52b8015045e001c00580a302a60014115806f0bba16e400081e50eca215c39b883d16c200f4360888f009204e400880410b5a0edc26a85c5000622cc0e9800d01de006428881df0df6178403683fd07fe100c32b865f1326116c46f81370d2a0e5c1a08243139e046a006c001002600840444003800e0014000885701461b04447813900de049c0068047054208d4417857900050036003800110ae028c39b883d000a0794360888f0092004400680190cf2177409c804101de049c26a85c5040e0edc2d68b6102a616e412981090232085411d823d00ca0d5c08283ff001e06240c280ed0161003609c80410019002e0058015845e02f445c400b8c22001c00a805b0022028c002800103ca05340a2815902aa002c36083e1111e005c00c88d51566042a00bc017016d0056000861102bd003e003803d0ce219cc316864d03060302006c01706e205a40b080070002079402481270c1a025c016819b0b4608440954005801a001430580810175003606580058c0a013c05186070bba00040af80ad02aa0034117801502aa0034000815f02b2051402d814d00220edc2d6801911aa016c000808f0126001400780bf00f5003e000806f00b6023c0498005010a002c4ff800f012e15ec01180d4801f) (ReplayFast.packedGroup 0 0x4f0002000c02d80088007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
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
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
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
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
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
  intro h14 h60 h64 h74 h90 h92 h122 h123
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u94 := (R u92 (R u90 (R u74 Z1326 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4059,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1228,Z2341,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u1 Z398 1),(R Z4137 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1595,Z2564,Z3614⟩,⟨(R u71 Z740 71),Z1870,Z2748,Z3879⟩,⟨(R u92 Z1001 92),(R u74 Z2150 74),(R Z2907 u128 128),(R Z3973 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4075,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u92 (R u90 Z1421 90) 92),Z2376,Z3322⟩,⟨⟨Z496,Z4153,Z496,Z496⟩,(R (R Z1656 u94 94) u128 128),Z2624,Z3666⟩,⟨Z791,(R u101 Z1934 101),Z2783,Z3916⟩,⟨Z1080,(R Z2220 u123 123),(R u57 Z2929 57),Z3990⟩⟩,⟨⟨⟨Z186,Z4099,Z186,Z186⟩,Z1489,Z2430,Z3390⟩,⟨(R Z571 u28 28),Z1750,Z2660,Z3750⟩,⟨Z865,Z2011,Z2802,Z3938⟩,⟨(R u7 Z1149 7),Z2254,Z3105,Z4009⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4117,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1560,Z2488,Z3515⟩,⟨Z687,Z1814,Z2691,Z3813⟩,⟨Z958,(R u57 Z2067 57),Z2850,Z3955⟩,⟨Z1197,Z2275,Z3183,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4063,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1250 57),Z2358,(R u64 Z3268 64)⟩,⟨⟨(R u65 Z424 65),Z4141,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1601,Z2573,Z3620⟩,⟨(R u71 Z748 71),(R u101 Z1895 101),Z2760,Z3896⟩,⟨Z1032,Z2170,(R u57 Z2914 57),(R (R Z3977 u14 14) u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4080,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u92 Z1429 92),Z2388,Z3331⟩,⟨⟨Z503,Z4157,Z503,Z503⟩,(R u37 (R u1 Z1678 1) 37),(R Z2642 u123 123),Z3707⟩,⟨Z800,(R u101 Z1938 101),Z2790,Z3924⟩,⟨Z1105,Z2224,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3994⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4104,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R (R Z1498 u89 89) u94 94),(R u64 Z2445 64),Z3434⟩,⟨Z599,Z1755,Z2675,Z3775⟩,⟨Z880,Z2049,Z2806,Z3943⟩,⟨(R u71 Z1167 71),Z2258,(R u57 Z3123 57),Z4013⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4125,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1571,(R u57 Z2499 57),Z3534⟩,⟨(R Z702 u94 94),Z1843,Z2697,Z3830⟩,⟨Z968,(R u121 Z2096 121),Z2859,Z3959⟩,⟨Z1209,(R u101 Z2304 101),(R (R Z3209 u94 94) u122 122),(R Z4047 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1358,Z2367,(R u64 Z3278 64)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4145,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,Z1606,(R (R Z2592 u82 82) u122 122),Z3653⟩,⟨Z758,(R u101 Z1901 101),Z2768,Z3902⟩,⟨Z1056,Z2194,(R u57 Z2920 57),Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4089,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u92 (R u90 Z1435 90) 92),Z2411,Z3338⟩,⟨⟨Z538,Z4161,Z538,Z538⟩,(R u101 (R u65 Z1704 65) 101),Z2647,Z3713⟩,⟨Z810,Z1957,Z2794,Z3930⟩,⟨(R (R Z1123 u82 82) u94 94),Z2232,(R u57 Z3010 57),Z3998⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4108,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1515,Z2474,Z3469⟩,⟨Z631,Z1762,Z2680,Z3782⟩,⟨Z922,Z2054,Z2819,Z3947⟩,⟨(R u71 Z1174 71),Z2262,(R u121 Z3138 121),Z4034⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4129,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1582,(R u121 Z2523 121),Z3577⟩,⟨(R u7 Z713 7),Z1850,(R u37 Z2719 37),Z3854⟩,⟨Z977,Z2112,Z2888,(R Z3964 u14 14)⟩,⟨Z1217,(R u101 Z2313 101),Z3237,Z4051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4071,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1365 u28 28),Z2371,Z3317⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4149,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u64 Z1626 64),Z2616,Z3660⟩,⟨Z777,(R u37 Z1910 37),Z2773,Z3908⟩,⟨(R Z1072 u69 69),Z2203,(R u57 Z2925 57),Z3986⟩⟩,⟨⟨⟨Z155,Z4095,Z155,Z155⟩,Z1447,Z2418,Z3382⟩,⟨⟨Z546,(R Z4165 u60 60),Z546,Z546⟩,Z1728,Z2653,Z3721⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1988 71) 101),Z2798,(R Z3934 u60 60)⟩,⟨(R (R Z1128 u82 82) u94 94),Z2241,(R u57 Z3014 57),Z4004⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4112,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1556,(R Z2484 u128 128),Z3509⟩,⟨(R Z651 u69 69),Z1787,Z2685,Z3789⟩,⟨Z943,Z2058,Z2837,Z3951⟩,⟨Z1187,Z2268,(R u121 Z3149 121),Z4039⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4133,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1590,Z2537,Z3591⟩,⟨(R u7 Z725 7),Z1865,(R u101 Z2734 101),Z3873⟩,⟨(R Z992 u28 28),(R Z2140 u10 10),Z2895,(R Z3969 u14 14)⟩,⟨Z1223,(R u101 Z2322 101),Z3257,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4060,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1229,Z2346,(R Z3263 u123 123)⟩,⟨⟨(R Z410 u10 10),Z4138,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1597,Z2565,Z3615⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),Z2753,Z3881⟩,⟨Z1023,(R u74 Z2156 74),(R Z2909 u128 128),(R Z3974 u14 14)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u92 (R u90 Z1422 90) 92),Z2377,Z3324⟩,⟨⟨Z497,Z4154,Z497,Z497⟩,(R u37 (R u1 Z1666 1) 37),Z2626,Z3668⟩,⟨Z794,(R u101 Z1935 101),Z2784,Z3920⟩,⟨Z1083,(R Z2221 u123 123),(R u121 Z2939 121),Z3991⟩⟩,⟨⟨⟨Z188,Z4100,Z188,Z188⟩,(R (R Z1494 u89 89) u94 94),Z2434,Z3401⟩,⟨(R (R Z572 u10 10) u28 28),Z1752,Z2663,Z3752⟩,⟨Z868,Z2030,Z2803,(R Z3939 u14 14)⟩,⟨(R u71 Z1161 71),Z2255,(R u57 Z3106 57),Z4010⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4118,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1564,(R u57 Z2490 57),Z3527⟩,⟨(R u74 Z689 74),Z1817,Z2692,Z3816⟩,⟨Z961,(R u57 Z2070 57),Z2855,Z3956⟩,⟨Z1199,Z2276,(R (R Z3205 u122 122) u128 128),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1251 57),Z2359,(R u64 Z3272 64)⟩,⟨⟨(R u65 Z431 65),Z4142,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1602,(R Z2588 u122 122),Z3644⟩,⟨(R u71 Z749 71),(R u101 Z1896 101),Z2762,(R Z3898 u14 14)⟩,⟨Z1050,Z2191,(R u57 Z2916 57),(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4085,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u92 (R u90 Z1431 90) 92),Z2389,Z3333⟩,⟨⟨Z512,Z4158,Z512,Z512⟩,(R u101 (R u65 Z1692 65) 101),(R Z2644 u123 123),Z3708⟩,⟨Z804,(R u101 Z1939 101),Z2791,Z3925⟩,⟨Z1106,Z2225,(R u57 Z2951 57),Z3995⟩⟩,⟨⟨⟨Z287,Z4105,Z287,Z287⟩,Z1502,(R u64 Z2455 64),Z3436⟩,⟨Z618,Z1758,Z2676,Z3776⟩,⟨Z917,Z2051,Z2807,Z3944⟩,⟨(R u71 Z1169 71),Z2259,(R u121 Z3132 121),(R Z4014 u60 60)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4126 u60 60),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1572,(R u57 Z2503 57),Z3572⟩,⟨Z705,Z1844,Z2698,Z3833⟩,⟨Z970,(R u121 Z2102 121),(R u64 Z2867 64),(R Z3960 u14 14)⟩,⟨Z1210,(R u101 Z2307 101),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1362 u28 28),Z2368,(R u64 Z3279 64)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4146,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u64 Z1610 64),(R (R Z2593 u82 82) u122 122),Z3654⟩,⟨Z764,(R u101 (R Z1904 u69 69) 101),Z2770,Z3905⟩,⟨Z1060,Z2195,(R u57 Z2921 57),Z3983⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4090,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u92 (R u90 Z1436 90) 92),Z2412,Z3339⟩,⟨⟨Z540,(R Z4162 u60 60),Z540,Z540⟩,Z1712,Z2648,Z3715⟩,⟨Z811,(R u37 (R u7 Z1962 7) 37),Z2795,Z3931⟩,⟨(R (R Z1124 u82 82) u94 94),Z2234,(R u57 Z3011 57),Z4000⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4109,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1553,Z2476,Z3477⟩,⟨Z635,Z1763,Z2681,Z3783⟩,⟨Z926,Z2055,Z2824,Z3948⟩,⟨(R u71 Z1175 71),Z2263,(R u121 Z3142 121),Z4035⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4130,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1583,(R u121 Z2525 121),Z3578⟩,⟨(R u7 Z714 7),Z1852,Z2722,Z3861⟩,⟨Z980,Z2117,Z2889,(R Z3965 u14 14)⟩,⟨Z1220,(R u101 Z2316 101),Z3251,Z4052⟩⟩⟩,⟨⟨⟨⟨(R Z61 u10 10),Z4072,(R Z61 u10 10),(R Z61 u10 10)⟩,(R Z1366 u28 28),Z2372,Z3318⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z4150 u60 60),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R Z1627 u28 28),Z2618,Z3661⟩,⟨(R Z782 u14 14),(R u37 Z1912 37),Z2777,Z3909⟩,⟨(R Z1075 u69 69),Z2214,(R u57 Z2926 57),Z3987⟩⟩,⟨⟨⟨Z158,Z4096,Z158,Z158⟩,Z1469,Z2420,Z3384⟩,⟨⟨Z551,(R Z4166 u60 60),Z551,Z551⟩,Z1729,Z2654,Z3722⟩,⟨(R u65 Z853 65),(R u101 (R u71 Z1997 71) 101),Z2799,Z3935⟩,⟨Z1129,Z2250,(R u57 Z3015 57),Z4005⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4113,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1557,(R Z2485 u128 128),Z3510⟩,⟨(R u74 Z679 74),Z1791,Z2686,Z3791⟩,⟨Z947,Z2059,Z2839,Z3952⟩,⟨Z1193,Z2269,(R u121 Z3150 121),Z4040⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4134,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1591,Z2541,Z3593⟩,⟨(R u71 Z733 71),Z1866,(R u101 Z2736 101),Z3874⟩,⟨(R Z994 u28 28),(R Z2141 u10 10),Z2897,(R Z3970 u14 14)⟩,⟨Z1224,Z2325,(R (R Z3258 u123 123) u128 128),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4061,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1233,(R Z2353 u14 14),(R u64 Z3266 64)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4139,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1598,Z2567,Z3616⟩,⟨(R u71 Z745 71),(R u101 Z1891 101),Z2757,Z3883⟩,⟨Z1025,(R u74 Z2158 74),(R Z2910 u128 128),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4077,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u92 (R u90 Z1423 90) 92),Z2380,Z3327⟩,⟨⟨Z499,(R Z4155 u60 60),Z499,Z499⟩,(R u37 (R u1 Z1672 1) 37),Z2636,Z3670⟩,⟨Z798,(R u101 Z1936 101),Z2786,Z3921⟩,⟨Z1098,(R Z2222 u123 123),(R u121 Z2940 121),Z3992⟩⟩,⟨⟨⟨Z191,Z4101,Z191,Z191⟩,(R (R Z1495 u89 89) u94 94),Z2435,Z3432⟩,⟨(R u74 Z573 74),Z1753,Z2666,Z3756⟩,⟨Z876,Z2035,Z2804,Z3940⟩,⟨(R u71 Z1163 71),Z2256,(R u57 Z3112 57),Z4011⟩⟩,⟨⟨⟨Z334,Z4121,Z334,Z334⟩,Z1565,(R u57 Z2493 57),Z3528⟩,⟨(R u74 Z691 74),Z1818,Z2693,Z3823⟩,⟨Z964,(R u57 Z2074 57),Z2856,(R Z3957 u60 60)⟩,⟨Z1200,(R u37 Z2278 37),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1253 57),Z2361,(R u64 Z3273 64)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4143,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,Z1604,(R (R Z2589 u82 82) u122 122),Z3651⟩,⟨(R u71 Z751 71),(R u101 Z1898 101),Z2764,Z3899⟩,⟨Z1051,Z2192,(R u57 Z2917 57),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4086,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u92 (R u90 Z1432 90) 92),Z2406,Z3335⟩,⟨⟨Z529,(R Z4159 u60 60),Z529,Z529⟩,(R u101 (R u65 Z1698 65) 101),(R Z2645 u123 123),Z3710⟩,⟨Z805,(R u101 Z1940 101),Z2792,Z3926⟩,⟨Z1112,Z2227,(R u57 Z2952 57),(R Z3996 u60 60)⟩⟩,⟨⟨⟨Z288,Z4106,Z288,Z288⟩,Z1504,Z2463,Z3437⟩,⟨Z628,Z1760,Z2678,Z3778⟩,⟨Z919,Z2052,Z2811,Z3945⟩,⟨(R u71 Z1171 71),Z2260,(R u121 Z3136 121),Z4015⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4127 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1577,(R u121 Z2516 121),Z3574⟩,⟨(R u7 Z707 7),Z1846,Z2699,Z3835⟩,⟨Z973,(R u121 Z2106 121),Z2882,(R Z3961 u14 14)⟩,⟨Z1212,(R u101 Z2310 101),Z3211,Z4049⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4069,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1363 u28 28),Z2369,(R u64 Z3280 64)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4147,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,(R u64 Z1615 64),Z2594,Z3656⟩,⟨Z775,Z1905,Z2771,Z3906⟩,⟨Z1064,Z2197,(R u57 Z2922 57),Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4092,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u92 Z1439 92),Z2414,Z3341⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,Z1726,Z2650,Z3716⟩,⟨(R u1 Z817 1),(R u37 (R u7 Z1971 7) 37),Z2796,Z3932⟩,⟨(R Z1126 u94 94),Z2236,(R u57 Z3012 57),Z4001⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4110,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1554,(R Z2482 u128 128),Z3498⟩,⟨(R Z646 u69 69),Z1765,Z2682,Z3784⟩,⟨Z932,Z2056,Z2833,Z3949⟩,⟨Z1182,Z2266,(R u121 Z3143 121),Z4037⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4131,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1588,(R u121 Z2529 121),Z3579⟩,⟨(R u7 Z720 7),Z1861,(R u101 Z2729 101),Z3866⟩,⟨Z989,Z2138,Z2891,(R Z3967 u14 14)⟩,⟨Z1221,(R u101 Z2317 101),Z3252,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4073,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u92 Z1372 92),Z2374,Z3319⟩,⟨⟨(R u74 Z488 74),Z4151,(R u74 Z488 74),(R u74 Z488 74)⟩,(R u92 Z1637 92),Z2619,Z3663⟩,⟨Z787,(R u101 Z1932 101),Z2780,Z3910⟩,⟨Z1076,(R Z2217 u123 123),(R u57 Z2927 57),Z3988⟩⟩,⟨⟨⟨Z161,(R Z4097 u60 60),Z161,Z161⟩,Z1470,Z2424,Z3385⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4167,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,Z1732,Z2657,Z3724⟩,⟨(R u65 Z856 65),(R u101 (R u71 Z1999 71) 101),Z2800,Z3936⟩,⟨(R u7 Z1135 7),Z2251,(R u92 Z3098 92),Z4007⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4114,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1558,(R Z2486 u128 128),Z3512⟩,⟨(R u74 Z683 74),Z1799,Z2687,Z3792⟩,⟨Z950,Z2060,Z2841,Z3953⟩,⟨Z1194,Z2271,Z3158,Z4041⟩⟩,⟨⟨⟨Z386,Z4135,Z386,Z386⟩,Z1592,Z2562,Z3608⟩,⟨(R u71 Z736 71),Z1867,(R u101 Z2742 101),Z3875⟩,⟨(R Z995 u28 28),(R Z2143 u10 10),Z2901,(R Z3971 u14 14)⟩,⟨Z1226,Z2329,(R (R Z3259 u123 123) u128 128),Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z4062 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1248 57),Z2356,(R u64 Z3267 64)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4140,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1600,Z2568,Z3619⟩,⟨(R u71 Z746 71),(R u101 Z1892 101),Z2758,Z3895⟩,⟨Z1028,(R Z2164 u122 122),(R Z2911 u128 128),(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4078,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u92 (R u90 Z1424 90) 92),Z2382,Z3328⟩,⟨⟨Z500,Z4156,Z500,Z500⟩,(R u37 (R u1 Z1677 1) 37),(R Z2641 u123 123),Z3689⟩,⟨Z799,(R u101 Z1937 101),Z2788,Z3922⟩,⟨Z1102,Z2223,(R u121 Z2942 121),Z3993⟩⟩,⟨⟨⟨Z247,Z4102,Z247,Z247⟩,(R (R Z1496 u89 89) u94 94),(R u64 Z2438 64),Z3433⟩,⟨(R u92 Z589 92),Z1754,Z2674,Z3763⟩,⟨Z877,Z2048,Z2805,Z3941⟩,⟨(R u71 Z1165 71),Z2257,(R u57 Z3118 57),Z4012⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4123,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1566,(R u57 Z2497 57),Z3530⟩,⟨(R u74 Z696 74),Z1842,Z2696,Z3828⟩,⟨Z966,(R u121 Z2093 121),Z2858,Z3958⟩,⟨Z1201,(R u37 Z2291 37),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4066,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1341,Z2365,(R u64 Z3274 64)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4144 u60 60),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,Z1605,(R (R Z2591 u82 82) u122 122),Z3652⟩,⟨Z754,(R u101 Z1899 101),Z2766,Z3900⟩,⟨Z1054,Z2193,(R u57 Z2918 57),Z3980⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4088,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u92 (R u90 Z1433 90) 92),Z2409,Z3337⟩,⟨⟨Z532,Z4160,Z532,Z532⟩,(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123),Z3712⟩,⟨Z807,(R u101 Z1941 101),Z2793,Z3928⟩,⟨Z1118,Z2230,(R u57 Z2954 57),Z3997⟩⟩,⟨⟨⟨Z293,Z4107,Z293,Z293⟩,Z1509,Z2472,Z3439⟩,⟨Z629,Z1761,Z2679,Z3780⟩,⟨Z921,Z2053,Z2813,Z3946⟩,⟨(R u71 Z1172 71),Z2261,(R u121 Z3137 121),Z4016⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4128,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1581,(R u121 Z2519 121),Z3575⟩,⟨(R u7 Z710 7),Z1849,(R u37 Z2703 37),Z3841⟩,⟨Z974,(R u121 Z2109 121),Z2886,(R Z3963 u14 14)⟩,⟨Z1215,(R u101 Z2311 101),Z3231,Z4050⟩⟩⟩,⟨⟨⟨⟨Z35,Z4070,Z35,Z35⟩,(R Z1364 u28 28),Z2370,(R u64 Z3284 64)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4148,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R u64 Z1616 64),Z2615,Z3658⟩,⟨Z776,(R u37 Z1908 37),Z2772,Z3907⟩,⟨Z1067,Z2201,(R u57 Z2923 57),Z3985⟩⟩,⟨⟨⟨Z141,Z4094,Z141,Z141⟩,(R u92 Z1445 92),Z2415,Z3372⟩,⟨⟨Z543,Z4164,Z543,Z543⟩,Z1727,Z2651,Z3718⟩,⟨Z833,(R u37 (R u7 Z1973 7) 37),Z2797,(R Z3933 u60 60)⟩,⟨(R (R Z1127 u82 82) u94 94),Z2238,(R u57 Z3013 57),Z4002⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4111 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1555,Z2483,Z3508⟩,⟨(R Z647 u69 69),Z1773,Z2684,Z3786⟩,⟨Z935,Z2057,Z2834,Z3950⟩,⟨Z1183,Z2267,(R u121 Z3144 121),Z4038⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4132,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1589,(R u121 Z2532 121),Z3589⟩,⟨(R u7 Z722 7),Z1864,(R u101 Z2732 101),Z3868⟩,⟨(R Z991 u28 28),(R Z2139 u10 10),Z2892,(R Z3968 u14 14)⟩,⟨Z1222,(R u101 Z2320 101),Z3253,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4074,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1393 u89 89) u123 123),Z2375,Z3321⟩,⟨⟨Z493,Z4152,Z493,Z493⟩,(R u92 Z1638 92),Z2621,Z3665⟩,⟨Z788,(R u101 Z1933 101),Z2781,Z3914⟩,⟨Z1077,(R Z2219 u123 123),(R u57 Z2928 57),Z3989⟩⟩,⟨⟨⟨Z185,(R Z4098 u60 60),Z185,Z185⟩,Z1487,Z2427,Z3386⟩,⟨(R (R Z570 u10 10) u28 28),Z1749,Z2659,Z3746⟩,⟨(R (R Z859 u82 82) u89 89),(R u101 (R u71 Z2000 71) 101),Z2801,Z3937⟩,⟨(R u7 Z1139 7),Z2252,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4008⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4115,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1559,(R Z2487 u128 128),Z3514⟩,⟨(R u74 Z685 74),Z1813,Z2690,Z3805⟩,⟨Z956,Z2064,Z2843,Z3954⟩,⟨Z1195,Z2273,(R u64 Z3161 64),Z4042⟩⟩,⟨⟨⟨Z387,Z4136,Z387,Z387⟩,Z1594,Z2563,Z3610⟩,⟨(R u71 Z739 71),Z1869,(R u101 Z2745 101),Z3876⟩,⟨(R Z996 u28 28),(R u74 Z2147 74),(R Z2906 u128 128),(R Z3972 u14 14)⟩,⟨Z1227,Z2335,(R (R Z3260 u123 123) u128 128),Z4058⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
