import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2197786 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1925325) (lf 17046683655) (lf 9518817198302440767492)) (node (lf 10330428900450345582600) (lf 9371954918371161129118) (lf 12483231802) (lf 10330428900450345582600)) (node (lf 127005875364007) (lf 1040505) (lf 15033204832) (lf 127005875364007)) (node (lf 1564735) (lf 3408201) (lf 1564735) (lf 1564735))) (node (node (lf 24740957888517) (lf 1712209) (lf 10469343260) (lf 24740957888517)) (node (lf 1286173) (lf 127558852591782) (lf 15033172035) (lf 1286173)) (node (lf 11879702695) (lf 1711436585126035516) (lf 139654083887216) (lf 11879702695)) (node (lf 140200686117023) (lf 3490145) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 9731940489) (lf 122060287959190) (lf 12885426220) (lf 9731940489)) (node (lf 14966841503) (lf 16175145161) (lf 13422592072) (lf 14966841503)) (node (lf 12953460881) (lf 3195139) (lf 12953460881) (lf 12953460881)) (node (lf 141300197744801) (lf 3449251) (lf 141300197744801) (lf 141300197744801))) (node (node (lf 1237015) (lf 53332555767885) (lf 13087719478) (lf 1237015)) (node (lf 88521223381137) (lf 1957999) (lf 1695868) (lf 88521223381137)) (node (lf 1414164371881811994) (lf 3522841) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 98531217821735768159698950) (lf 1105964) (lf 98531217821735768159698950) (lf 98531217821735768159698950)))) (node (node (node (lf 1409359877) (lf 1053962173398220994) (lf 100065759117336) (lf 1409359877)) (node (lf 972865490711134344) (lf 1585320401457250336) (lf 109964048269376) (lf 972865490711134344)) (node (lf 1908903) (lf 1040487) (lf 15033401440) (lf 1908903)) (node (lf 35738356211759) (lf 3244363) (lf 35738356211759) (lf 35738356211759))) (node (node (lf 647199) (lf 101553901350691461298487312) (lf 109961632350236) (lf 647199)) (node (lf 87971467575436) (lf 62129454243941) (lf 15436636262) (lf 87971467575436)) (node (lf 16040452267) (lf 140754603065566) (lf 16040452267) (lf 16040452267)) (node (lf 140200551866527) (lf 3457381) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 14026940553) (lf 123709622509721) (lf 647212) (lf 14026940553)) (node (lf 53330676293663) (lf 68727060930667) (lf 13422788680) (lf 53330676293663)) (node (lf 105015642742935) (lf 3350935) (lf 105015642742935) (lf 105015642742935)) (node (lf 1153027620231053472) (lf 3187075) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 100615985504407) (lf 68725987057693) (lf 117659958689846) (lf 100615985504407)) (node (lf 123708011454621) (lf 140203907735727) (lf 819284) (lf 123708011454621)) (node (lf 12550750362) (lf 3326247) (lf 12550750362) (lf 12550750362)) (node (lf 8486466157489704943750) (lf 14362001415) (lf 8486466157489704943750) (lf 8486466157489704943750)))) (node (node (node (lf 581639) (lf 100344827939109294114897932) (lf 10201235480) (lf 581639)) (node (lf 50031738724379) (lf 1603340847951945796) (lf 12885721152) (lf 50031738724379)) (node (lf 32438613270563) (lf 843831) (lf 1015908) (lf 32438613270563)) (node (lf 106115691405495) (lf 3342673) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 1433745) (lf 132506252353681) (lf 10469802012) (lf 1433745)) (node (lf 4228112407) (lf 66527500755017) (lf 1015875) (lf 4228112407)) (node (lf 35737416622125) (lf 140203706269886) (lf 35737416622125) (lf 35737416622125)) (node (lf 1581121) (lf 3285391) (lf 1581121) (lf 1581121))) (node (node (lf 1204243) (lf 6376104027) (lf 819244) (lf 1204243)) (node (lf 35736342700049) (lf 68727060930661) (lf 15033172047) (lf 35736342700049)) (node (lf 12282282134) (lf 3178765) (lf 12282282134) (lf 12282282134)) (node (lf 581699) (lf 3416479) (lf 581699) (lf 581699))) (node (node (lf 118209782145171) (lf 123709890863261) (lf 131953610063926) (lf 118209782145171)) (node (lf 123708011454609) (lf 13577312605488510992464) (lf 1015892) (lf 123708011454609)) (node (lf 68723839311931) (lf 3277119) (lf 68723839311931) (lf 68723839311931)) (node (lf 12101532526851584983048) (lf 819207) (lf 12101532526851584983048) (lf 12101532526851584983048)))) (node (node (node (lf 10268844169) (lf 909391) (lf 126454038577176) (lf 10268844169)) (node (lf 120409073885339) (lf 1892455) (lf 12885917760) (lf 120409073885339)) (node (lf 59926672416781) (lf 208915598770268) (lf 15436054630) (lf 59926672416781)) (node (lf 106115691372719) (lf 3539285) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 927837191354318982) (lf 1531274456545656852) (lf 10469998620) (lf 927837191354318982)) (node (lf 12819112095) (lf 66528037642313) (lf 13422420040) (lf 12819112095)) (node (lf 62126769446929) (lf 141303419248833) (lf 62126769446929) (lf 62126769446929)) (node (lf 11806208975238779568160) (lf 3506545) (lf 11806208975238779568160) (lf 11806208975238779568160))) (node (node (lf 46730922074131) (lf 122060556427418) (lf 1015852) (lf 46730922074131)) (node (lf 123705863954589) (lf 68726792429645) (lf 16107044943) (lf 123705863954589)) (node (lf 66524279136281) (lf 3244303) (lf 66524279136281) (lf 66524279136281)) (node (lf 55530505183301) (lf 3539325) (lf 55530505183301) (lf 55530505183301))) (node (node (lf 1253401) (lf 105785658223678075989245982) (lf 105565599039546) (lf 1253401)) (node (lf 10847144912193109417990) (lf 141303419117745) (lf 131955757547606) (lf 10847144912193109417990)) (node (lf 35738221912093) (lf 3522881) (lf 35738221912093) (lf 35738221912093)) (node (lf 647245) (lf 983047) (lf 647245) (lf 647245))))) (node (node (node (node (lf 1204359) (lf 1794243) (lf 17046757502) (lf 1204359)) (node (lf 87971199107208) (lf 1843297) (lf 12483264570) (lf 87971199107208)) (node (lf 1035927981531652230) (lf 991335) (lf 126458870415456) (lf 1035927981531652230)) (node (lf 35738356244535) (lf 3490121) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 42334217805837) (lf 53331750395977) (lf 100066027552796) (lf 42334217805837)) (node (lf 85837127663781805736280084) (lf 1071984270166769830) (lf 15033983072) (lf 85837127663781805736280084)) (node (lf 16040468655) (lf 2089087) (lf 1015928) (lf 16040468655)) (node (lf 105015911309471) (lf 3514795) (lf 105015911309471) (lf 105015911309471))) (node (node (lf 10805715085) (lf 118761685827734) (lf 548908) (lf 10805715085)) (node (lf 1318945) (lf 1630363545496281130) (lf 126457259802696) (lf 1318945)) (node (lf 16174817457) (lf 3227907) (lf 16174817457) (lf 16174817457)) (node (lf 106115624206496) (lf 3473785) (lf 106115624206496) (lf 106115624206496))) (node (node (lf 87421443301523) (lf 68725987057749) (lf 109963377180726) (lf 87421443301523)) (node (lf 106113677893785) (lf 110621361578709332299202606) (lf 17046683727) (lf 106113677893785)) (node (lf 1414163272302936090) (lf 3522845) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 127008023060679) (lf 12214919222) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 73735) (lf 5436448837) (lf 105563317338136) (lf 73735)) (node (lf 1269787) (lf 1585320401323032608) (lf 12885590080) (lf 1269787)) (node (lf 127555161342088) (lf 1040471) (lf 15435874404) (lf 127555161342088)) (node (lf 35738356211743) (lf 3342667) (lf 35738356211743) (lf 35738356211743))) (node (node (lf 647215) (lf 132506252353741) (lf 10469670940) (lf 647215)) (node (lf 120957017759898) (lf 66527500755045) (lf 16107044931) (lf 120957017759898)) (node (lf 12819226791) (lf 140754603065534) (lf 12819226791) (lf 12819226791)) (node (lf 140200551833775) (lf 3539301) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 11879587985) (lf 119311441666201) (lf 688172) (lf 11879587985)) (node (lf 35736342732825) (lf 68726792478821) (lf 139651399532616) (lf 35736342732825)) (node (lf 104465886920854) (lf 3416479) (lf 104465886920854) (lf 104465886920854)) (node (lf 1153027620231053472) (lf 3219847) (lf 1153027620231053472) (lf 1153027620231053472))) (node (node (lf 118209782161559) (lf 68725718556749) (lf 123157516910646) (lf 118209782161559)) (node (lf 106113677861009) (lf 140203773452463) (lf 15435874388) (lf 106113677861009)) (node (lf 104466155389082) (lf 3522861) (lf 104466155389082) (lf 104466155389082)) (node (lf 1646665) (lf 14362402902) (lf 1646665) (lf 1646665)))) (node (node (node (lf 1237127) (lf 663631) (lf 117657945423896) (lf 1237127)) (node (lf 87421711769747) (lf 195720318353509) (lf 126456722931776) (lf 87421711769747)) (node (lf 58827831877675) (lf 712759) (lf 17046683748) (lf 58827831877675)) (node (lf 106115691405487) (lf 3391829) (lf 106115691405487) (lf 106115691405487))) (node (node (lf 1302663) (lf 186923151433796) (lf 126454307012636) (lf 1302663)) (node (lf 6375858207) (lf 66528037642341) (lf 1597564) (lf 6375858207)) (node (lf 62126769446959) (lf 141304358904033) (lf 62126769446959) (lf 62126769446959)) (node (lf 35738356228129) (lf 3408241) (lf 35738356228129) (lf 35738356228129))) (node (node (lf 10403111059) (lf 6376087579) (lf 15435874348) (lf 10403111059)) (node (lf 53330676293657) (lf 62129722662957) (lf 819279) (lf 53330676293657)) (node (lf 104465886920854) (lf 3195149) (lf 104465886920854) (lf 104465886920854)) (node (lf 1614019) (lf 3441021) (lf 1614019) (lf 1614019))) (node (node (lf 118209782210711) (lf 123160135155916) (lf 12214796342) (lf 118209782210711)) (node (lf 8265006124671624773776) (lf 13577312605488510992432) (lf 123159664394326) (lf 8265006124671624773776)) (node (lf 33539064438813) (lf 3350935) (lf 33539064438813) (lf 33539064438813)) (node (lf 8560226109437932765320) (lf 15435874311) (lf 8560226109437932765320) (lf 8560226109437932765320)))) (node (node (node (lf 13490069641) (lf 1695943) (lf 131951596797976) (lf 13490069641)) (node (lf 120409073868947) (lf 130857454854342) (lf 1597524) (lf 120409073868947)) (node (lf 11068532865974057410602) (lf 208915598770236) (lf 139653412798566) (lf 11068532865974057410602)) (node (lf 106115691372703) (lf 3490139) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 1187857) (lf 1761367) (lf 139648446742556) (lf 1187857)) (node (lf 10671579287) (lf 132506789404873) (lf 13422461000) (lf 10671579287)) (node (lf 12953460911) (lf 141304291786976) (lf 12953460911) (lf 12953460911)) (node (lf 11806208975238779502624) (lf 3252619) (lf 11806208975238779502624) (lf 11806208975238779502624))) (node (node (lf 46731190542357) (lf 1810525) (lf 17046683692) (lf 46731190542357)) (node (lf 106113677910169) (lf 68726792429613) (lf 983119) (lf 106113677910169)) (node (lf 66524816023577) (lf 3260687) (lf 66524816023577) (lf 66524816023577)) (node (lf 55531042054213) (lf 3383707) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 18143619751945) (lf 140202833862871) (lf 117660227125306) (lf 18143619751945)) (node (lf 12282355879) (lf 9445818464107210014928) (lf 14362280022) (lf 12282355879)) (node (lf 68723839311917) (lf 3547567) (lf 68723839311917) (lf 68723839311917)) (node (lf 745551) (lf 1106040) (lf 745551) (lf 745551))))) (node (node (node (node (lf 1597587) (lf 1925315) (lf 85772107743256) (lf 1597587)) (node (lf 118757994471574) (lf 12986944728738600452128) (lf 139650460008506) (lf 118757994471574)) (node (lf 1450151) (lf 991319) (lf 131956428636256) (lf 1450151)) (node (lf 35738356244527) (lf 3162443) (lf 35738356244527) (lf 35738356244527))) (node (node (lf 9887797112474236461060) (lf 62128917192777) (lf 102265050841116) (lf 9887797112474236461060)) (node (lf 85837127663781805736280076) (lf 130857387475110) (lf 819267) (lf 85837127663781805736280076)) (node (lf 11745452199) (lf 141304358887647) (lf 17046683768) (lf 11745452199)) (node (lf 140200551866551) (lf 3391845) (lf 140200551866551) (lf 140200551866551))) (node (node (lf 14026940557) (lf 122060220711062) (lf 1597484) (lf 14026940557)) (node (lf 18144022470681) (lf 16040943787) (lf 131954818023496) (lf 18144022470681)) (node (lf 16174686353) (lf 3252619) (lf 16174686353) (lf 16174686353)) (node (lf 140750441922736) (lf 3506553) (lf 140750441922736) (lf 140750441922736))) (node (node (lf 100615582834835) (lf 53332555767837) (lf 13893025846) (lf 100615582834835)) (node (lf 106113677893777) (lf 140203907735787) (lf 14362001492) (lf 106113677893777)) (node (lf 12752216234) (lf 3359011) (lf 12752216234) (lf 12752216234)) (node (lf 7896134315035445444742) (lf 12886007872) (lf 7896134315035445444742) (lf 7896134315035445444742)))) (node (node (node (lf 188423) (lf 6241755205) (lf 13087473688) (lf 188423)) (node (lf 32437673631771) (lf 9445746397716005126304) (lf 117660629778496) (lf 32437673631771)) (node (lf 1400875) (lf 1040439) (lf 16107044964) (lf 1400875)) (node (lf 34638576148527) (lf 3457357) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 9961593105864873607174) (lf 132506252353737) (lf 117658213859356) (lf 9961593105864873607174)) (node (lf 120956816408716) (lf 57731273498697) (lf 983107) (lf 120956816408716)) (node (lf 16040583343) (lf 140754602934462) (lf 16040583343) (lf 16040583343)) (node (lf 140200551833759) (lf 3359083) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 14027071633) (lf 123709622395033) (lf 14362001452) (lf 14027071633)) (node (lf 53328528777241) (lf 59930565189677) (lf 688207) (lf 53328528777241)) (node (lf 12752183462) (lf 3449251) (lf 12752183462) (lf 12752183462)) (node (lf 140750441808032) (lf 3375485) (lf 140750441808032) (lf 140750441808032))) (node (node (lf 100615985488019) (lf 68725718556701) (lf 12214632502) (lf 100615985488019)) (node (lf 123705863905425) (lf 9372026984762365821102) (lf 16107044948) (lf 123705863905425)) (node (lf 35738222026797) (lf 3359035) (lf 35738222026797) (lf 35738222026797)) (node (lf 57729796874309) (lf 15033171975) (lf 57729796874309) (lf 57729796874309)))) (node (node (node (lf 1368199) (lf 647239) (lf 123155503644696) (lf 1368199)) (node (lf 102815008792731) (lf 195720049893444) (lf 131954281152576) (lf 102815008792731)) (node (lf 15704899755) (lf 8121032761) (lf 131956831289446) (lf 15704899755)) (node (lf 106115691405471) (lf 3424597) (lf 106115691405471) (lf 106115691405471))) (node (node (lf 1433759) (lf 186923151433748) (lf 131951865233436) (lf 1433759)) (node (lf 10805829787) (lf 62129454227529) (lf 17046683715) (lf 10805829787)) (node (lf 35737416605713) (lf 141304358904001) (lf 35737416605713) (lf 35737416605713)) (node (lf 35738356162593) (lf 3457393) (lf 35738356162593) (lf 35738356162593))) (node (node (lf 10335994003) (lf 1558297154291458074) (lf 16107044908) (lf 10335994003)) (node (lf 53330676293649) (lf 68727060930637) (lf 15435874383) (lf 53330676293649)) (node (lf 35737953558553) (lf 3162383) (lf 35737953558553) (lf 35737953558553)) (node (lf 1630403) (lf 3473789) (lf 1630403) (lf 1630403))) (node (node (lf 6715326495144419672198) (lf 1826911) (lf 12214829110) (lf 6715326495144419672198)) (node (lf 159432004911139) (lf 13577312605488510795824) (lf 14362116182) (lf 159432004911139)) (node (lf 68723570860077) (lf 3408193) (lf 68723570860077) (lf 68723570860077)) (node (lf 8560262138234951729288) (lf 15436144742) (lf 8560262138234951729288) (lf 8560262138234951729288)))) (node (node (node (lf 13490135177) (lf 1827023) (lf 10201530392) (lf 13490135177)) (node (lf 981871590655615122) (lf 130857454854310) (lf 14362001475) (lf 981871590655615122)) (node (lf 11068532865973856059404) (lf 208915598639164) (lf 16107110512) (lf 11068532865973856059404)) (node (lf 140200686117047) (lf 3277151) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 3288473609) (lf 122060287959238) (lf 12214255660) (lf 3288473609)) (node (lf 12819095707) (lf 16175145191) (lf 117661166649416) (lf 12819095707)) (node (lf 16174686383) (lf 141303352131776) (lf 16174686383) (lf 16174686383)) (node (lf 11806208975238511067168) (lf 3408249) (lf 11806208975238511067168) (lf 11806208975238511067168))) (node (node (lf 46730922074117) (lf 53332555816989) (lf 102266795671606) (lf 46730922074117)) (node (lf 123705863954585) (lf 59930162339885) (lf 1695864) (lf 123705863954585)) (node (lf 1531963) (lf 3326223) (lf 1531963) (lf 1531963)) (node (lf 55531042086981) (lf 10201653272) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 10330428900450345598996) (lf 140202833862815) (lf 123157785346106) (lf 10330428900450345598996)) (node (lf 15503581351) (lf 8892402629997261095088) (lf 14362312790) (lf 15503581351)) (node (lf 68723839311901) (lf 3227975) (lf 68723839311901) (lf 68723839311901)) (node (lf 876623) (lf 1015815) (lf 876623) (lf 876623))))) (node (node (node (node (lf 13020315782) (lf 1925339) (lf 10200907800) (lf 13020315782)) (node (lf 118757524684936) (lf 1585320401457348640) (lf 13087801408) (lf 118757524684936)) (node (lf 1368201) (lf 991287) (lf 15033368672) (lf 1368201)) (node (lf 35738356244511) (lf 3195211) (lf 35738356244511) (lf 35738356244511))) (node (node (lf 647185) (lf 101553901283135817486237712) (lf 105563585773596) (lf 647185)) (node (lf 85837127663781805736230924) (lf 1908841) (lf 15435874371) (lf 85837127663781805736230924)) (node (lf 12819226795) (lf 141304358756543) (lf 17046683772) (lf 12819226795)) (node (lf 140200551866543) (lf 3424613) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 10805715081) (lf 123709622509769) (lf 13422362668) (lf 10805715081)) (node (lf 35736342749209) (lf 1941613) (lf 13422755912) (lf 35736342749209)) (node (lf 132504104607889) (lf 3326211) (lf 132504104607889) (lf 132504104607889)) (node (lf 140750441922720) (lf 3539321) (lf 140750441922720) (lf 140750441922720))) (node (node (lf 118207768879251) (lf 53332555702301) (lf 12214501430) (lf 118207768879251)) (node (lf 123705863938193) (lf 140203907735783) (lf 15033172052) (lf 123705863938193)) (node (lf 12752216218) (lf 3424547) (lf 12752216218) (lf 12752216218)) (node (lf 8486430125394151096454) (lf 1106004) (lf 8486430125394151096454) (lf 8486430125394151096454)))) (node (node (node (lf 319495) (lf 5167947789) (lf 109961363914776) (lf 319495)) (node (lf 32437539397651) (lf 9445746397715736690848) (lf 123158187999296) (lf 32437539397651)) (node (lf 32438747504683) (lf 843863) (lf 983140) (lf 32438747504683)) (node (lf 96114251522628260181950494) (lf 3178833) (lf 96114251522628260181950494) (lf 96114251522628260181950494))) (node (node (lf 1302673) (lf 132505178546321) (lf 123155772080156) (lf 1302673)) (node (lf 4228112411) (lf 66528037642343) (lf 1597560) (lf 4228112411)) (node (lf 1450033) (lf 1153061708313116862) (lf 1450033) (lf 1450033)) (node (lf 7084410014100092207262) (lf 3211631) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 14027202705) (lf 123159866572952) (lf 15033172012) (lf 14027202705)) (node (lf 53330676293661) (lf 68726792478765) (lf 14362001487) (lf 53330676293661)) (node (lf 12752183446) (lf 3547567) (lf 12752183446) (lf 12752183446)) (node (lf 565315) (lf 3391869) (lf 565315) (lf 565315))) (node (node (lf 118208171532435) (lf 123709890977949) (lf 126456051843126) (lf 118208171532435)) (node (lf 123708011454617) (lf 1974385) (lf 983124) (lf 123708011454617)) (node (lf 35738222026781) (lf 3440955) (lf 35738222026781) (lf 35738222026781)) (node (lf 12101532530700077023300) (lf 15033491552) (lf 12101532530700077023300) (lf 12101532530700077023300)))) (node (node (node (lf 1630343) (lf 778319) (lf 10201366552) (lf 1630343)) (node (lf 102814874558611) (lf 1603340847951945796) (lf 12885884992) (lf 102814874558611)) (node (lf 26941055131661) (lf 206716307046456) (lf 15436021862) (lf 26941055131661)) (node (lf 140200686117051) (lf 3473749) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 1695903) (lf 186922681532436) (lf 10469965852) (lf 1695903)) (node (lf 10805829783) (lf 66527500738633) (lf 17047249022) (lf 10805829783)) (node (lf 62126769446957) (lf 141304358772929) (lf 62126769446957) (lf 62126769446957)) (node (lf 11806208975238779568176) (lf 3482023) (lf 11806208975238779568176) (lf 11806208975238779568176))) (node (node (lf 15944596496403) (lf 14967070875) (lf 983084) (lf 15944596496403)) (node (lf 106113677910173) (lf 68727060930605) (lf 15436734566) (lf 106113677910173)) (node (lf 66524816023607) (lf 3211535) (lf 66524816023607) (lf 66524816023607)) (node (lf 1613893) (lf 3506557) (lf 1613893) (lf 1613893))) (node (node (lf 7895918115861830975622) (lf 53332690001951) (lf 139650191573046) (lf 7895918115861830975622)) (node (lf 1368103) (lf 13577312604388730732592) (lf 126458199326806) (lf 1368103)) (node (lf 68723570860061) (lf 3440961) (lf 68723570860061) (lf 68723570860061)) (node (lf 8560262142083443753096) (lf 16107044871) (lf 8560262142083443753096) (lf 8560262142083443753096)))) (node (node (node (lf 24740957921293) (lf 1958095) (lf 10201563160) (lf 24740957921293)) (node (lf 981886983952629915) (lf 1071984270166769830) (lf 14362894422) (lf 981886983952629915)) (node (lf 4228259887) (lf 1711436585126035516) (lf 16107143280) (lf 4228259887)) (node (lf 140200686117039) (lf 3408225) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 5436219409) (lf 999917878962077846) (lf 12482723884) (lf 5436219409)) (node (lf 12819095703) (lf 15638257865) (lf 123158724870216) (lf 12819095703)) (node (lf 132504104607919) (lf 3187075) (lf 132504104607919) (lf 132504104607919)) (node (lf 11806208974138999439392) (lf 3424633) (lf 11806208974138999439392) (lf 11806208974138999439392))) (node (node (lf 46731190509573) (lf 68725718605909) (lf 105565330604086) (lf 46731190509573)) (node (lf 123708011454623) (lf 68726792233005) (lf 1015887) (lf 123708011454623)) (node (lf 1414164371881812010) (lf 3408153) (lf 1414164371881812010) (lf 1414164371881812010)) (node (lf 55531042021381) (lf 360455) (lf 55531042021381) (lf 55531042021381))) (node (node (lf 10330428900450345598984) (lf 140202699579551) (lf 126456320278586) (lf 10330428900450345598984)) (node (lf 15503646887) (lf 9445818464106941382832) (lf 139652339056726) (lf 15503646887)) (node (lf 68723570745373) (lf 3342663) (lf 68723570745373) (lf 68723570745373)) (node (lf 12175328519692063703106) (lf 1106044) (lf 12175328519692063703106) (lf 12175328519692063703106))))))
set_option maxRecDepth 524288 in
private def p2197786 : Prog := (q (q (ReplayFast.packedGroup 6 0x166e02d826d05b605fc2c0458585a215d61548292817702ec03b457384c60c722b0c26d0469154613484ae83ab05cc0b04075800a07541b9827b048a08f4124807485970b2c18d4153828204ec0cc803900d2054a2a7c0ff0299150607280d7007114d613d833306510d2e1a583208a5b0b3c18d44e181a606fa1a0c0d304c60a1a02ec05900ba0d0206ac1b7037e03240c480d50aa50b26164831a8407080c18d44b384c61612257c551063912a61ba853b0641128e17382a4893f03941d6c14103990e5e148839704650bde0658235072601f20c5c265044a033c14583ad05ed03260c580c90371126e09b82d7037614f418d447988f205d42204487812e059a09ec1450279118609b8458889305e422c4429833205340a78101085111162a782f2888714d41ea831a87df097c1f7831c818b023406280a287ef098c2a0434d869a0f4a1f7c3d307cf068c11943e5897e078c27943e185ca0ca21efc3f70956154a1edc0d1037d0f2e0ce814e878311241ef84430aa50eee26984a507e2154a1dcc4e1000a0e6a1a2c0d3037108ae115828c801b034c1a2400b801a002c03f43b78426085c144420d846a083411b4391818e061c0dc430b861613ea000c00107210ed606980cb085d0eb61d083b881eb044407a43a3800a0e321aec21506ba0742101c1330592154a01bc1670136080a019c033006d001e1f7800687370ffc1cd438d87f60e321c3c3e308c10e0e1f2838686fb0f9c24d437387d60e0a171c3f506f908261f0837283d3086c17141d5802e0752081c0150205079e10d81e883cb086c0f241e18436079a0e8c21503a20782002c0050411001e2518006873712cc003438d895e001a1c3c487000d0e0e24f800686fb12a40034373888a001a101c203000d07560ea800680030dcc000436986e60da21bdc3bb06f90dae1e5838686830f2c1a0435387960d4a1b3c37b06d50d1e1e0834684ab0e8c12a436587460e0a108c3b704210d661db83b485870f6c16140f587b603d2161c3ad058509561cd825484230e3410840f586ca03d21a3c36701e900b61ac802c80030d1c000402182e600821e4c1710ae502d60bc83c8806f00dc05a42ed85821582171c1d50ae909e610c82e281f30adc296400f801e03e2113c213044d08a610b827883c300440f04125842608a2091c21f024501de009807680eb004c03a4103824a040a140c0150205087610e8280858b087c17641e983aa07a20f2c1d503c9079e0ea81e6825304a4162429b83c60a6a0fac1e303e90d6e1ad802c86830d04000436d87b60db22ccc071029d165e039814e896f09ec19843b1896e0c7211fc06b047d027604e816686b70ec41ad45478602151a2cac305060e11a22c9c1e30479164603382408ad7053c0a680690ad5163e03280828af30c042bc41998336066401c455d828215720d6c1ab035a00e218ac315052516361598292877f0efc1e083d30639162e16d82d70a1916261038272858b0b1408a4561828a0f4600d810a879f0b9c14d434b86960f3a1c5c269063907fe1c581fe874b0f441d2412b82a2053c095856081cf0acc16880e7062d052e07d814c820f041c0a545858b0a0e5418e458787520a4a0fac01d03e9161613182348b0705ec22d4581863e12de1ca82348807100c25b80068ac70a441d4c56307510d86168831a869f0d3c1b0435786ae00b21e4c15b026e15fa1aac227005a0e3c1e483548aff033c1a2c345062d15f603881508a8f0c1c23b4389871207fa1c9c547072515ee0ed82b5052d0a1613a82848af30c0c28d437f80d6053a06ec0dd06fd15de0358150874b0e941494545805a063c1ad83b106e1039e073831a885301a401c43858a8a0db209ec13d00710a8e1c282a308690e1618b82b308610a8e18b838508520a9c1808303060a0c1c21d8433085a108c17381e301fe0a8a1c2c317056e10c209fc147027e00e2091c04b024600e219fc33f070a07fa2bac1e9057e07922b9c183063a14f40dd439587a6068e1e08394812b02540d181668ae304ac0854387870e07fa241c18302c105b60b684828acf05ec210446188c2001a0cac1a7035200e20c9c27b065902e60c98194816b02d40b381690172159a206c1a5029d0f761ee840d000d15be0cf81a1007115b60c8814e8ad703ec01c4569827a042a2b3c127007115960d6814e868b0d140df4563876e0f520e9c00703a607540fa4195832a00e21cbc3a9076e0e5a2afc0fb0abd158605c80388abf06640a54363869e0d8a2aec13b0071156e1e883a48ab3065c0b3434b86960e7c145455783c60a8224dc49b000d0e9e1e083a6869b0d341ca82388aab092c27d4553805a07fc1ab83cb070d0e861d183a08aa30a1c1e783d1073d153e29d83b28a9b099406782868a97022c0b0454987820efa2a3c3d106bd15161ed83cc8a8709b418e437f81da00e21aec37f069300b41a4835c8a83034c29fc1b9063a14f61ba853b87a20f3a29cc231051914de0dc8345877e0f041bb4021814e028c010808f011a0004016834107960d5a1a1c001068a0d0a29ac3b707510de61a783788a670aac2604531800207fc1a183bb071114be118814505fd039e1e783d10779036607380d9007114b615580ff098514ae15e80ff021508161028006855f14ac28582af0a1914ae15982ab0a2914a623682b308e1) (q (ReplayFast.packedGroup 6 0xf6089811100ba0832004c00909b600240fe81fb03f200ac0148027030200f426880d3076e0e7c29d857302f60f0201ec30d09c60c1426781fd03f607e40158029004e08641098193066613641e0817b026e0b5c17a83b30a760c6a004c00902f605f421081810012121c21f4009861a00f422d81810012032c01e816700f20474057823b0176172c2068422815f034c0b2844f015e113201ec03d060a047401e8181061a0434094c4770a9e15e2086c18102ca043408e803d001206cc0da80d3019604a41da842d0546064c1e3833306ce10d416b811a8253060424383730302046423581278606171208ec307007904660578164816312741f48552804b09ac01240af84f6167201ec1810012032c02c4009830200240ad8059007a020602d84b2807b0c340c085d10012056c02c826d00b6060411a858107320b5c1b180a3011605ac292849b02520caa007c15b02aa11ca004c009010200240ae830d023e003c1838127016200f2007c5d1001209b4057800f0162049a057c26d00b60f641b180a70232160203fc507096e13ea03ec49b032613ea004c009030201662df8436801f081c007802585be0c82007c4ad07f204ea004c5d103020c34004811f037e0dd429d8371063900262e8830d001206fc1ba853b076100262e8815d03020c3409b8135060e0ec41e683d907a60f5c1a7836703460e84005854506060c1405780b10166095403f807d0682002402c8351001e09ac16f8233041e0472007c165021a009416781ff0a620d1c1b4800e804b0594086818f058609e41d7835300490ec618e818106e3098c0b2812906360b6c28982db0b1614041afc33306550d4625084b5093a173c255418f867e0d44012c025023b0594086811c8103024c0df403d84da016c0c783710b460d7c0058081007a0d6a16cc2070596154c13582d90641095612f8254841b0ec410685528ba3173422b45cf8666064a16ac26b05a917360c08303060e150c21e45cb890e082221fc17b041105b621f817b02d917262a784ea88ff153c23f41ff85be0b3c0ff43b184be0ec22e3c263095d17162a78502855b09bc15642a98552143a2e1c5750a1d0c8e12381e0861b0c04185c30d08e60c0418483230616145c2e0c0ff0afa0e3209dc131027507d615f81f4827705ec09d41f5849607d21c5c17d07150e8e07583a280e7004c039803888c3032c02d807c837b0f1c1bc8461036d04e606881390379150e2a784528a7b04dc22b4357818e0d5a148c29b0991073e0e78290812714f42a1406d80da024c02a45bf890e0e3214bc2b5052d08de0d18236888710240ab841c852f076c1688443052d150e0be85428b7b15f41ee420784be0c7204ec207013916ee032814e86af03441ab45b9883e056c29145b780e209022d4c071071911962d4814e827714b423240d583ba08e2064c0c90276035229bc43702ae14dc151453f8b220e32299c0cf02f206e2043c0cf04d2021a21fc45902e210fa043c17d0a7d02160328086808f01ac0438085008e04aa261c065000d0ac615884c3056e142a158c2b10a65165e00c85968aa3033c2a845b58a4605ec22b45b381fe0af4150430b861614922b2c0690ac9054e07f81528b5703ac06d80388313062409981b68b2f03840414593827a14aa222c039035a165a09fc015035a04fa152c44506350a762cc838c83d30a940f4829c8b1315e429245878a8e14922b7c56f06060c1427b456f89f60c3c28b456b8982143415b84c489830ae415984c0851f091c1474005800a0b8a2aec2e70a691376123859285f70b9c15d82fa893f0aec1e740178026005c121427f835a0cb4195827f08530ba401c423d83c208f21cac0bb02cd086e23883110a2902e610d80b886d7086c2ae41538436054a03ac21b00e9087e10d8428827b086c09e4005843600120ccc21b033106b610d81ac832b086c0ca413f843615aa095c21b0255037610d813e81b3086c06e4039843600e2027c21b01b10126024804f0215026613780988437137424f84dd06d6086c10f82a485ab0b54190431983b60b44146c233072a0c6212dc25b0519135e032815081370f4c1d3809a851b030c146449f8606135a1b5c303060e0daa232c1350aa50dae26b80ff08c904ee1b58131026a0d5a05cc49f017204ea294c50f0a3a0b44291429785a20a5a24dc5250a0e0ccc28e43df840216220a3c46708e6151c239847508da051c294847105a20f7c23580e907c6119419b81c7093e15ba1efc2630b0e0c6212cc2630471051e1f1846504b211dc19a85ab028e035c09f42598646151c2394147839a071c0a3856e8133026412c43a38032020a093c05b024d0d760bd849a806f000c01b42038272080a1a5c17d06950bde26c83de82570054095401180220d72019c02f00650ab626e83a283d3005c0f441e7802e079a0f0c01703c1049e13682f681370ab414940378136081c01b812702d1155e0c8814c8a8303fc15f855683cb005c0f2413b838a071c09d85408aa305f42a845b180e209122d7c151017e05322d6c1750b0916ae0e681c5033e15022d4c0710735169e2b1831e8b4b09bc12c434b84d2033c1a545a38a760c7200ac013002a05422d0c0fb035605322cfc0ff02a102ee02980ba8b3b04a4198458180b609b42c0458585a2110c2c243a987521612093c1270229) (ReplayFast.packedGroup 6 0x6004800502b6148c00085290a3a004428380d304c60c841ec83790a7a06ea008c00502b6000428e85230a5212b426d83f90a1e003c0048457026e00440d2848106c20d741ec80c706ce0172008c00502b6000400785230a52160402c807c800300140ad84db07f2143c291800905de004428380d304c6000427d845705b60c841ec83d307ae0de40d183a1037608cc1a0828b026204d40ee81db04ee0d52000c00502b6148c008850704c6034c25682ef001e16841fc850f002a01e422285c1007600bc14e81a5064e120401e81eb05da0c741c680f7079a0f4c1eb805108ae0e8407a83e7051607740ef8001044d00be002815b001e16842e08015088a148c008850704c6034c0048079005e069424084af063a09d41e6836d007a0bb41c681490a96015201ec24f047900be002815b0a4600442838263065a09d41a085a3073d0046007815b002a0ccc065802f00220c3c28b80ff0091004627d827b0aba16a40b8400580220c14008800507d2133c24e84fd09ea00f401f84f8807b001424e8011099e0fa418184f7027613cc1f5804f05de0ccc06582e7002e00ec118835f097a0bec0d282c708f6113401e831a809f004400285948023148c00880090a3a143c1b083d906f214f40db402589f60c4c23940118022013c15e802508e60ccc02782e707f614bc065404f800a15ba012c00500270c4c27d40058012001429185110026147c15981bd062d004e00285230a220024009850901a606e418183770a32152417380bb062d004e2ae83030a3100160028013004a04ec28284a109a20fb4280803f856600fa012c0090a52141c0698263095206e2009c005047609ec00980250606013c26e80e70956136400b84c4809f145415784d507e6129c01fc099062d009628683f1094a134c04c8303062e142c26e84c0802709ec00283f909b612b428785290a3a004c012851709ba15ec2634025800a0fe426d84ad0a3a004c29485c2802700241d583a706f20f4c08e400584760bbc00280130276128426885010606140c00b84bf07ca127a00bc13b0012076c15b831707de0efc1e383bd078a09ac1bc853b06ca06e416580d107120cfc1bd838f03a204940f74013800a004600483f70a0d0016008827b0aba005c0b88093066614d4174827b0aba004c03983030866013c0aa8004802f0044287833304f60f8429a82e907f609fc00b843704da15740c98025048e0612012c05b03c2131c12281db00c2043411c401787f6013c01f82ad0a71004609380bf015e09ec00b823b0012046c14c84dd002215ac18b83c7077a0de429d81b9036e081c06380d1025a00242b58317078e0de40dc80d1018e0ef429d81b7004a1152008c3f909b612b4287852908e61474263800903b60ad40998375070206e40c48139018e004416c81f107a601ec11b41338ab615ea08dc01702360abc0048317078e0ef41bc853b037206dc10380c701a2086c096c2c905aa04cc07383ba8237046c2394017824e02fc05780090aba024c00b4127827602ba061c30708e902fe2838075860e11aa00bc1b1066609ec29a819305d2005c21c812d07fe01d401f8194802f0ba405f824702ba005c061804f0a6e108a05fc2e904f60ccc11d81e1048a004c05f8039024e08c421b8423054614dc12d83be831f016c2b0404985ce0af409e804905fd04361c98460819706b40864093819600240494185848205241764171848a0c8c120411b8622145a049c0930371017602e810f023504a613080d4800b04a41f080048133002404c415d866608b413d828e81330f1c1de83790a76047203ac27b04760ccc04c81930a6a06a403a403d80120f341ec83d306da0de40d181b9036e0e440988357007a057a0aac26f0a7104760dc81b7018e0472096c19304f60ffc194812d05ca06bc02780bd025216941dc413b80120fda012c207026e0094296813105ed04a6138822a824f013c29c826f007e01d61728074823b0b54103820281770a9c15582b705221462058c4490871002605883050012148a057c0af08e902c6058800909fa060400484648163002423a8009015f0c1c291407f899e02c201fc04f04e214e2004c00903020c3403f803f090a060c094403f80fe06040d880af027605c40c28187017600fc19e832d04ea049c06985c6807f0bbc0b8803f078e0ef41bc853b040e0c74131826b09a212841f6811d089d00fe0ad8317024e15cc069826302aa0f641e983d7095e0d3c0d183a1042e002c119828b041607b401f8354817705740c783030a9e150c25384d507e602ea0c7c3030a9e14520aec33303260cac173856e82ab056c27083750a7615ca09dc009015e060403f830308fd0436199832d065609f421440af80fe06040d8810d015e05c40c1846b01a6098c18184af08de09d4196833105ce0cf2057c0af00fd043603f810d0b2904760ad852d02760f6c2a9410d80fe056c0c08193066602bc0b8818308e2039c23640bb82e2056c09b82d706360f641bc805d037d02be004830708b901fe03f830d0a4901fe004848103060604239848102e206c403f850701a6098c2578275065a0cc419e82e7053a15ba03fc47300fb12040b8830d00fa153c2b7407d88ae0a0c11d807f00fa0b8416b813706360f541ac82f30a9e0aa428b405d82e20c6c1e981a307b20d9c06883570236))) (q (q (ReplayFast.packedGroup 6 0xf603a819d029a00f41e54015802a111c2258029010a116c0ce814d0796116401e8451066a01ec22a4015802a11341828456802b01b4014807d00290216180845680fb00a40ce830908b501b62cc820880d701f40e3806b038900f601e81c480d7037c0304015817e02c400a40298896115c0148065860a0062004c3d3074e15d2001c00301fe0022001c003033a0a74004830f09f5017e032841c8007125c02f80030839002602f841d0012019600184968013019400484c680cb02fc058814d002b066c08d812507a1002628784ef0012115c0228481002a0a5c291401582ea148a004c51d017e0e342be830b0a4a002400a81e480bf00641c684d7017e08ec08140218686017c01040478122023403f401980ca01ac00c824b008e021408c404780ca027c023857d01f601b2023c38d00ca01ac18181188033011c0324007813e019403581210aee03ec05f8007025600e406c80c1010a08fa003c019000e022204fc37f00c901b6023812100d601b402a85b1017a095c051840d013d019608180bf09ae0dca025c0650606012a032c0650719036600e80e90111012e084804b017e0364018811700ca15dc0ce811d058a03da0a4c303060a02fc2bb84f8805704d4098802a827b0c04181813d0875051e0a38422808b02fc2ab4041808a01040f9413f8b0e149418284ff01fe02fc2be8402820f0b6c19040d181a215a2080c0bf0b5e0402032c065020d01b6032859700da00e209dc3a5077904b62b2811900d604b2002c15b000904e60e281c700660492076c0df01e200e2051c25701d9015e04780570145009e01381fe81d7009c29840c9804e032203fc0270aa500b601383488057009c0164021804e0082014c40700021102013c4db0606134c014802709b100a626d84df02760b4409c402789a604fc25c80ad09b607f40fd81f9005600a40138301060a138c03f80cb01d504fe26d84cd042a084c15b81db03de0e042ad8294827b067408b413b89be086410982d105660bc209cc3b30ab61632028c24b00a103fe18480fe81e70a0c0794133850609ca093c283067903b6141821c800f03b400340f181e2001a06fc0df000d03be077800682430924003410d848e001a074c24d000d039e13e8006817309ec003407d8672001a03ac337000d01c607480068097012c03e400780ea1054003848f0002139a003c5070606039c23580b90232048408681e500e2001a073c3070a0d02e62738509089e01d420a8001091e039c0ba817f08fa10bc00380b9012e156419d40e78a0a049c284850701ce1402093c5090a0e141422782d70a020c6c1e983a7062901d62838075024e130c0a84127817e0c0c28341078abe0e8c093811b020e020a096c009020200740f24121817e0bb408d811681b7024c19540b781b60182028c0cb00a1026605d80988097045c00c811a807b071c09080b7009600e200ac0150079042600a8108824f00542d54101802a040205cc0150171049600a836a81b3005406c4123802a04f208fc01503a5047600a8204823700540cc40dd802a048a030c01501b900e601c8015802a0fea004c00900c104662cf8060822f153c030410d8b660182084c15300c1040e14c856e8203164c03040ff8532162207ec1f500c103de0f4806081eb0a6c03040eb879e018206cc21f00c1034e080806081a303f403040cb83c60182063c2eb00c102fe07f806081770af403040b1857e0182056c2bb00c1029614c8102813b0a641404099853e018204ac2a100c1024e1738060810f0a640f340858532078203ec52b00c101ee131831880f3097c11a4015860e005203bc09d0229005600a83e280e702340b040618a2e0184183846e80c315bc039851700c206742bc40738b320b8a030c49309d6000420c807300c2140c1fa85a1027e036400c858f05c501ce186851a80c3145c180851b0926018420c800109d5018603985190a2e124c0be8269027e0064285845305c613ac16d8065010a0c841a5815107a6088408483a707ce0a4c0eb82b100c207ca005c15b0016021a039c43305c601942cb813e80c705841c2831a80c3092c0f3405d856e125a028c0670485010e1348042809f03ac0e64049884e05dc040404385ae05fc190403f845e0bfa01ec14d05da06b201dc0630105002e0ad817d0076138408f82690602034c2e68135060a0c1c1c58551079a0f6410b80b306da0d3c1b1800b06b615141ce822904a6058c08b80a480770dd429d838a805f05b423c8498802f00042784005802e000c00084f1089605ec01784e7000a00041ec8379068a060418185c8805f0004017830509c90016002831a805f09ec1be80710b6e16c42cf8322802f000c0008011860e119a004c0ff0945001627882db09d1000e2778001861a000c293830d0006160c00040038002000c058800102fa159a001c00102da000c03c8005081a069404a8487023201da002c001000a0c1c00440038002000c0088097090e05a40d38195002e0f7c08a4017815a010c0554011887e0e6a004c43d02f611d2001c003087e0ffa002c5b500030c34000800502b61492002c005061a000425a84e30802149c008852101320c1418b85470af213fc15c800880230004186852705de00041868513061a000400284b509c60c0c28d83050a8e13fc00b80098a82132a002c30d0a4a) (ReplayFast.packedGroup 6 0x68c1ec8363079a0db4134806d07f212b40678021090200ac001802d86260142001c0e90582007400182f9005a075c1194003800603a4160801d0216027400d838d014a00c401a816b0142014c041402b802a005c01280cf095a0fe40368523014609a416d8047079a0db41ec83630042120400e80e90582000c015838d015202740918033007500ae049811d012200f40a5402182f20f240c1815f090601cc09881350222023c010802a805b07dc04381f2803715c404e401780aa006c00b8001860e001407f80010181005e00b814500a9005e0518025002a015400b80e90036001416d815904c600b41e98307060600ba02ec463013208ec00c402f81260e9c149802f003a00fe05681010b2900be23180f90aee026200dc01701d2015400a80250146036424c82db000a098c017832107a60e9c183845f01ee0a4c155805d020202fc244801b0b5e00e2017c02f060e117c07d80b90b320e0a00bc0a300aa0054012803f01a6005c1598137001b05ec006830702a900fe0128055002a028c06c8145000a0acc169817b007e0564131830502ae169c00c84690606017e0eb80fd08c5015602f80a3004a005424b852300da05ec16d838d006e12040c18063011601540338012806f0e3401b809702ce05a40878119022a00e410080e1026602aa023c26902fa0c8201fc13b062d00a605182b301d1009601280750052036c0304029815e0094014815301b604f400a8143008e03a2014c09f004a00a403580e88053027c014802500ea00fc00a804701da021408d8303018d02160428594808f05fc05182d100520acc04f802500ea072c097812501ce046c17082a48053009403a8029013e011c08d40d580b609b40ed80ee808f071c0e280df01b900fe03a803f038d009e16d805b04da009c18f81a3079a0db40af811301aa011a014c0a30052027c00a80f10b3613ba078c02501ce049403a803f0391027e012807501e2041a014c02501ce01d420e81250051009606980050002028c00a8025083e01240ac8103013e021408681490b6e0f720a4c00102430c1c204409f81a600940028049060a027a024c001083900960a48025024202142c8823b003201220acc17b05b60adc0ed8563063505260128121010a14fa012c02500ca165204cc1e506060262012c003004902ae0558097071903ee05c8395029103de07d80f681b3125c182830701b1026605f809882ab030407f414b821e00e2054c1190151036e06d814b01d9054e03a803f00c3036c0e5812501ce047a027c061009d054605380e3038e07340848060829b03940e140a38a1e053423680a309220c04181814f81b6045a0a6c3070a1d03c607883ac8147143c0d880a3060e019423641498172053a07bc0f7029904fe083813e828b0c14183801908e9008e1118022823b024c08e413f8126029c08e413d81b601d40e5412d8992144427882b703b60e5a083c109020e00e2007c00f0886102a079c5b9093101de03b852280470b74133802303b20842069c497060a0c0c183848d08be0e0c05f857c8133024c04c40878496021a040c17f010102a6069811c8143028407940078152001a055c0ab000d035e06b800681cb039400340e181c2001a071c0e3000d025e04b800682570cc409f411f865a04fa08ec32b027d046e197813e81cf039c09f407580ea04fa08cc1a7027d043e0d4813e8213068409f4107833e04fa07bc1ab027d031e063813e81d7065c09f40db833a04fa069c2e9027d024e049813e81a30c9409f40b9834a04fa053c335027d011e0b98046804f05d4013400d82b60032039c16f00e50236132808c807b051401e409181760342007c00f01210016002848a8123117c0ac849680e7061c039408d80b60334053400589de0044186813f060a00640028410810b02e409f405189f61554028407782ea1202038c111022603aa034c2cd0525011e0af81d5021e011a024c307070d009e1b783d302be058418f810f01220234013404581fa11a201fc071000f001c215403d858200fa016c17b020d001e21b802d01b6001c212803d084e0c340ab843b01ee108a01ec007084a00f42028437005a04740c885570ada16ec069806900ee059201ec007084a036c0168437000205640228426800f10e4003803d080a0214024403d8212108c0328436800f036c21b80070846055c08c4007861a10ec0038405000200f42134007886e0c1400340db81b60052022c0450845036e21c843701b60a8c1de82d70ab6163421840db81b6109c0008405005a10d421b830d087604b408e40db805a10d421b811b08760cd406d819d023b0c1c211411b860210da08cc085084d04261838436805b0c0c21b4027805a009a00bc017083d040e20780010975027604e810a81ff117c2338001081101260008048814713a4051849081ef069408b40ef869a0c7a074c51d01d20c0429040e981de106c2768001092a147407b819d01d103de28e830708e20c0c08b40ef8a3a03bc0a4847081df0c1c28e40e9860e11c2028c051003a02c408f40d98032117a056c0ad01e903061818305017e16f420940bd844a0b441a540a38002105a04fc41300021392044c17f0b01021621b8307027a108a03ec28b04a20a22036c00308e5005622b8015060e10f2014c0ef0399005622b80150602116a00ac0150052)) (q (ReplayFast.packedGroup 5 0x1c012800501d200a4169814502fe09a4008807b0b4e0c1c02f8594800b0004053800480130004001814f000e0c1c0a34007804a002c0748007001a148c20e804307a6068c0c784ee800f002c0008003004a028c074806d09de148c03d84c70162001c07a8012800f03a4004806d09de148c131807b098e001c05880c701a20c4c27d80cb071a091404a806f020a053401c40078162002429182d3030203ac08381c1090201dc031828d0116075c00380410626032c27d400d8a46028c00580e9004a13bc03d84c700da000c016400b8002000c05380930176050c17f813f009a0732001c30300020094051800301d2002c29183a90085002e29185ad090203ac02c400980120504092810701ae071a001c001014e000c24080eb0271000e05180250002000c20e852300da029c0a1800909de05fc13480cd05b60c7c1ec836300ae0f5c1d083d303460f341fc84ad00b6035403c8259011a04a406284c703be007c0058071004e0b84161818d00fd002e0a180a7058200f417f810704420a1408d4009838a0734072810680070c0c05180250002000c00480e9098e148c03d84ee80130544263852302fe09a416d809b063d001600281c5016e071a002c109009e041a001c3030146001407482d3004a000400185230012010a002c001003a012c0a180a70582006c0e240038606012c00e80e3000603a4291803700ee1612001c143014e0b0400d81ca8003000400b8015004a000c205849901020012001c0d90003005c00a80250146000c000800b056602d4006840f017a107a006c13705660b4c006815700ca118c0c58004801b04dc15981790afd002e00080250006005c00a8179019e028c074800d00160adc18180bb0126003c16382dd05b60b341fe84b101e60c5c2bf83c7078a04bc098813506f20e8417e853304420a2403e80b300fd003e00c815b0182003a00cc303056e05e40678317078e0ef41e283c306f2156c29d83a1004614cc0e7804703020ff408b8475025609d4143825d00d20322005c4c90016103a006c003014600540158005002e009413280a3002a000c000812d02b20c1c02e4001804a000c0518017002a00041598137016a0064006841e803300040018017002a0094051800506060acc1698265060e0c141cb81d700320112000c00300020084001402b85b60512010c01d01d20c0c049803e8007005c00a80250146000c29184c7000a0b6c02383d304d2076c1f34003800601240024003800a00540018137004a028c16982ef002e05e40678523024e011c1ec83d706f20e840dd8181023e09d42a64003800a009405180150a460b6c00b804707a6) (ReplayFast.packedGroup 1 0x61a0054051800b01d20b4c00380090002000c0a78005001a00440448120801b053c061400580120004001814f0146))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2197786 : (runProg 5 (evenMask 217) (s2197786,get4 s2197786 0) p2197786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h58 h59 h64 h82 h84 h90 h92 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u81 := (R u90 (R u84 (R u82 Z892 82) 84) 90)
  have u86 := (R u90 (R u84 (R u82 Z901 82) 84) 90)
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u74 := (R u122 (R u90 (R u82 Z1334 82) 90) 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2197786 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u101 Z1892 101),Z3937,(R (R u1 Z18 1) u5 5)⟩,⟨(R Z572 u44 44),Z2432,(R Z4062 u124 124),(R Z572 u44 44)⟩,⟨Z961,(R u59 (R u57 Z3000 57) 59),(R Z4147 u114 114),Z961⟩,⟨Z1553,Z3653,Z1553,Z1553⟩⟩,⟨⟨Z264,Z2011,(R Z3961 u86 86),Z264⟩,⟨Z652,(R (R Z2644 u113 113) u123 123),Z4089,Z652⟩,⟨(R u71 Z1161 71),(R (R Z3184 u58 58) u64 64),Z4164,(R u71 Z1161 71)⟩,⟨Z1589,Z3762,Z1589,Z1589⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z2219 u105 105) u123 123),(R Z4002 u86 86),(R u71 Z361 71)⟩,⟨(R u71 Z751 71),(R u84 Z2692 84),(R Z4108 u114 114),(R u71 Z751 71)⟩,⟨(R u84 Z1225 84),Z3319,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1642,Z3861,Z1642,Z1642⟩⟩,⟨⟨Z493,Z2340,Z4037,Z493⟩,⟨Z795,Z2806,(R Z4129 u126 126),Z795⟩,⟨(R (R Z1470 u25 25) u61 61),Z3439,(R (R Z1470 u25 25) u61 61),(R (R Z1470 u25 25) u61 61)⟩,⟨Z1791,(R Z3902 u86 86),Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u101 (R Z1904 u69 69) 101),Z3943,(R u1 Z37 1)⟩,⟨(R Z597 u92 92),(R (R Z2460 u44 44) u64 64),Z4067,(R Z597 u92 92)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R u59 (R u57 Z3010 57) 59),(R Z4151 u126 126),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1558,Z3665,Z1558,Z1558⟩⟩,⟨⟨(R u7 Z315 7),Z2035,Z3968,(R u7 Z315 7)⟩,⟨(R (R Z699 u74 74) u94 94),Z2648,Z4094,(R (R Z699 u74 74) u94 94)⟩,⟨(R u71 Z1171 71),(R (R Z3258 u123 123) u125 125),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1595,Z3780,Z1595,Z1595⟩⟩,⟨⟨(R u71 Z367 71),Z2256,(R Z4006 u86 86),(R u71 Z367 71)⟩,⟨Z768,Z2755,(R Z4112 u126 126),Z768⟩,⟨Z1384,Z3328,Z1384,Z1384⟩,⟨(R Z1656 u94 94),Z3866,(R Z1656 u94 94),(R Z1656 u94 94)⟩⟩,⟨⟨Z525,Z2345,Z4042,Z525⟩,⟨Z800,Z2841,(R (R Z4134 u106 106) u114 114),Z800⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z3506,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨Z1817,Z3923,Z1817,Z1817⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1931,(R Z3951 u106 106),(R u7 (R u1 Z101 1) 7)⟩,⟨Z609,(R (R Z2562 u49 49) u58 58),(R Z4073 u114 114),Z609⟩,⟨Z1028,(R u59 (R u57 Z3014 57) 59),(R (R Z4156 u114 114) u126 126),Z1028⟩,⟨Z1580,Z3696,Z1580,Z1580⟩⟩,⟨⟨(R u71 Z321 71),Z2057,(R Z3974 u114 114),(R u71 Z321 71)⟩,⟨(R u7 Z722 7),Z2655,(R Z4099 u126 126),(R u7 Z722 7)⟩,⟨Z1184,(R (R Z3263 u123 123) u125 125),Z1184,Z1184⟩,⟨Z1606,Z3823,Z1606,Z1606⟩⟩,⟨⟨Z387,(R u37 Z2278 37),(R (R Z4011 u86 86) u114 114),Z387⟩,⟨Z775,Z2764,Z4118,Z775⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z3372,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3875,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩⟩,⟨⟨Z535,Z2370,Z4046,Z535⟩,⟨Z804,(R Z2880 u64 64),(R (R Z4138 u106 106) u126 126),Z804⟩,⟨Z1504,Z3610,Z1504,Z1504⟩,⟨(R Z1842 u44 44),(R Z3927 u114 114),(R Z1842 u44 44),(R Z1842 u44 44)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R u37 (R u7 Z1974 7) 37),Z3955,(R u84 Z184 84)⟩,⟨Z635,Z2594,(R Z4077 u126 126),Z635⟩,⟨Z1092,(R (R (R Z3179 u58 58) u61 61) u64 64),(R Z4160 u126 126),Z1092⟩,⟨Z1584,Z3715,Z1584,Z1584⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z2143 u44 44) u58 58),(R Z3978 u126 126),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z739 71),Z2664,Z4103,(R u71 Z739 71)⟩,⟨Z1202,Z3310,Z1202,Z1202⟩,⟨(R Z1629 u64 64),Z3831,(R Z1629 u64 64),(R Z1629 u64 64)⟩⟩,⟨⟨Z444,(R (R Z2325 u105 105) u125 125),(R (R Z4015 u86 86) u126 126),Z444⟩,⟨Z788,Z2770,Z4124,Z788⟩,⟨Z1404,Z3385,Z1404,Z1404⟩,⟨Z1724,Z3879,Z1724,Z1724⟩⟩,⟨⟨Z546,Z2408,Z4050,Z546⟩,⟨(R Z942 u20 20),Z2905,Z4143,(R Z942 u20 20)⟩,⟨Z1514,Z3619,Z1514,Z1514⟩,⟨(R u37 Z1873 37),(R Z3933 u124 124),(R u37 Z1873 37),(R u37 Z1873 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u101 Z1898 101),Z3938,(R u65 Z25 65)⟩,⟨(R (R Z593 u74 74) u92 92),Z2435,(R Z4063 u126 126),(R (R Z593 u74 74) u92 92)⟩,⟨(R Z969 u81 81),(R u59 (R u57 Z3001 57) 59),Z4148,(R Z969 u81 81)⟩,⟨Z1554,Z3658,Z1554,Z1554⟩⟩,⟨⟨Z267,Z2022,Z3963,Z267⟩,⟨Z675,(R Z2645 u123 123),Z4090,Z675⟩,⟨(R u71 Z1165 71),Z3211,(R (R Z4165 u124 124) u126 126),(R u71 Z1165 71)⟩,⟨Z1591,Z3763,Z1591,Z1591⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z2220 u105 105) u123 123),(R Z4003 u86 86),(R u71 Z362 71)⟩,⟨Z758,(R (R Z2722 u49 49) u61 61),Z4109,Z758⟩,⟨(R u84 Z1226 84),Z3321,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R Z1653 u92 92) u94 94),Z3862,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩⟩,⟨⟨Z520,Z2341,Z4038,Z520⟩,⟨Z796,Z2831,Z4130,Z796⟩,⟨(R (R Z1472 u25 25) u61 61),Z3458,(R (R Z1472 u25 25) u61 61),(R (R Z1472 u25 25) u61 61)⟩,⟨Z1799,Z3906,Z1799,Z1799⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 Z1906 37),Z3945,(R u7 (R u1 Z89 1) 7)⟩,⟨Z599,(R (R Z2461 u44 44) u64 64),(R Z4070 u106 106),Z599⟩,⟨(R (R u84 Z1021 84) u92 92),(R u59 (R u57 Z3011 57) 59),(R Z4153 u114 114),(R (R u84 Z1021 84) u92 92)⟩,⟨Z1559,Z3670,Z1559,Z1559⟩⟩,⟨⟨(R u7 Z316 7),Z2051,(R Z3971 u106 106),(R u7 Z316 7)⟩,⟨(R (R Z701 u74 74) u94 94),Z2649,Z4095,(R (R Z701 u74 74) u94 94)⟩,⟨(R u71 Z1172 71),(R (R Z3259 u123 123) u125 125),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1597,Z3783,Z1597,Z1597⟩⟩,⟨⟨(R u71 Z368 71),Z2258,(R (R Z4008 u86 86) u106 106),(R u71 Z368 71)⟩,⟨Z770,Z2758,Z4113,Z770⟩,⟨(R (R Z1388 u89 89) u92 92),Z3331,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R Z1657 u92 92),Z3868,(R Z1657 u92 92),(R Z1657 u92 92)⟩⟩,⟨⟨Z529,Z2346,Z4043,Z529⟩,⟨Z801,Z2850,(R Z4135 u106 106),Z801⟩,⟨(R (R Z1499 u89 89) u125 125),Z3534,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨Z1818,Z3924,Z1818,Z1818⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u37 (R u7 Z1962 7) 37),Z3952,(R u71 (R u65 Z125 65) 71)⟩,⟨Z626,(R (R (R Z2563 u18 18) u49 49) u58 58),Z4074,Z626⟩,⟨Z1032,(R u59 (R u57 Z3015 57) 59),(R Z4157 u114 114),Z1032⟩,⟨Z1581,Z3708,Z1581,Z1581⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3975,(R u71 Z327 71)⟩,⟨(R u7 Z725 7),Z2658,(R Z4100 u126 126),(R u7 Z725 7)⟩,⟨Z1191,Z3298,Z1191,Z1191⟩,⟨Z1612,Z3827,Z1612,Z1612⟩⟩,⟨⟨(R u65 Z424 65),(R u37 Z2291 37),(R Z4012 u86 86),(R u65 Z424 65)⟩,⟨Z777,Z2766,(R Z4120 u114 114),Z777⟩,⟨(R (R Z1392 u92 92) u123 123),Z3373,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3876,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩⟩,⟨⟨Z538,(R (R Z2376 u106 106) u126 126),(R Z4047 u124 124),Z538⟩,⟨Z808,(R Z2881 u64 64),Z4140,Z808⟩,⟨Z1508,Z3613,Z1508,Z1508⟩,⟨Z1867,Z3929,Z1867,Z1867⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R u101 (R u71 Z1997 71) 101),Z3956,(R u84 Z186 84)⟩,⟨Z644,(R (R Z2641 u113 113) u123 123),(R Z4086 u106 106),Z644⟩,⟨(R Z1098 u18 18),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4161,(R Z1098 u18 18)⟩,⟨Z1585,Z3739,Z1585,Z1585⟩⟩,⟨⟨Z334,Z2170,Z3979,Z334⟩,⟨(R u71 Z742 71),Z2679,(R Z4105 u106 106),(R u71 Z742 71)⟩,⟨(R u84 Z1213 84),(R (R Z3311 u124 124) u126 126),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1630 u64 64),Z3854,(R Z1630 u64 64),(R Z1630 u64 64)⟩⟩,⟨⟨Z453,Z2329,(R Z4016 u86 86),Z453⟩,⟨Z790,Z2771,(R Z4126 u124 124),Z790⟩,⟨Z1413,Z3386,Z1413,Z1413⟩,⟨Z1726,Z3881,Z1726,Z1726⟩⟩,⟨⟨Z557,Z2414,Z4057,Z557⟩,⟨(R u84 Z948 84),Z2906,(R Z4144 u124 124),(R u84 Z948 84)⟩,⟨Z1515,Z3620,Z1515,Z1515⟩,⟨(R u37 Z1879 37),(R Z3934 u124 124),(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u101 Z1899 101),Z3939,(R u65 Z32 65)⟩,⟨(R (R Z595 u74 74) u92 92),(R Z2457 u44 44),Z4064,(R (R Z595 u74 74) u92 92)⟩,⟨(R u84 (R u82 Z997 82) 84),(R u59 (R u57 Z3002 57) 59),Z4149,(R u84 (R u82 Z997 82) 84)⟩,⟨Z1555,Z3661,Z1555,Z1555⟩⟩,⟨⟨(R Z269 u5 5),Z2028,Z3964,(R Z269 u5 5)⟩,⟨Z676,(R (R Z2646 u113 113) u123 123),(R Z4091 u114 114),Z676⟩,⟨(R u71 Z1167 71),Z3245,(R Z4166 u124 124),(R u71 Z1167 71)⟩,⟨Z1592,Z3776,Z1592,Z1592⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z2222 u105 105) u123 123),(R Z4004 u86 86),(R u71 Z364 71)⟩,⟨Z759,(R u101 Z2742 101),Z4110,Z759⟩,⟨(R u84 Z1227 84),Z3322,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z1654 u92 92) u94 94),Z3863,(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩⟩,⟨⟨Z522,Z2342,Z4040,Z522⟩,⟨Z798,Z2834,(R Z4132 u106 106),Z798⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z3477,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨Z1813,Z3910,Z1813,Z1813⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u37 Z1910 37),Z3947,(R u7 (R u1 Z99 1) 7)⟩,⟨Z602,Z2485,Z4071,Z602⟩,⟨Z1023,(R u59 (R u57 Z3012 57) 59),(R Z4154 u114 114),Z1023⟩,⟨Z1564,Z3675,Z1564,Z1564⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z2054,Z3972,(R u7 (R Z317 u5 5) 7)⟩,⟨(R (R Z703 u74 74) u94 94),Z2650,(R Z4097 u124 124),(R (R Z703 u74 74) u94 94)⟩,⟨(R u71 Z1175 71),(R (R Z3260 u123 123) u125 125),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1598,Z3801,Z1598,Z1598⟩⟩,⟨⟨(R u71 Z369 71),Z2267,(R Z4009 u86 86),(R u71 Z369 71)⟩,⟨Z771,Z2760,(R Z4114 u106 106),Z771⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),Z3333,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨(R (R Z1658 u92 92) u94 94),Z3873,(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩⟩,⟨⟨Z531,Z2348,(R Z4044 u114 114),Z531⟩,⟨Z802,Z2856,(R Z4136 u106 106),Z802⟩,⟨Z1502,Z3589,Z1502,Z1502⟩,⟨Z1830,Z3925,Z1830,Z1830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u37 (R u7 Z1971 7) 37),Z3953,(R u71 (R u65 Z126 65) 71)⟩,⟨Z628,(R (R (R Z2565 u18 18) u49 49) u58 58),Z4075,Z628⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),(R u59 Z3061 59),Z4158,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩,⟨Z1582,Z3710,Z1582,Z1582⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3976,(R u71 Z330 71)⟩,⟨(R u71 Z733 71),Z2659,Z4101,(R u71 Z733 71)⟩,⟨Z1196,Z3299,Z1196,Z1196⟩,⟨Z1614,Z3829,Z1614,Z1614⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R (R Z2299 u41 41) u61 61),(R Z4013 u86 86),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨Z778,Z2767,Z4122,Z778⟩,⟨Z1400,Z3382,Z1400,Z1400⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3877,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩⟩,⟨⟨Z540,Z2382,(R Z4048 u126 126),Z540⟩,⟨(R (R (R Z833 u18 18) u25 25) u49 49),(R Z2883 u64 64),(R Z4141 u114 114),(R (R (R Z833 u18 18) u25 25) u49 49)⟩,⟨Z1509,Z3615,Z1509,Z1509⟩,⟨Z1868,Z3930,Z1868,Z1868⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R u101 (R u71 Z1999 71) 101),(R Z3957 u124 124),(R u84 Z187 84)⟩,⟨(R Z647 u69 69),(R (R Z2642 u113 113) u123 123),Z4087,(R Z647 u69 69)⟩,⟨(R Z1101 u18 18),(R (R (R Z3181 u58 58) u61 61) u64 64),(R Z4162 u124 124),(R Z1101 u18 18)⟩,⟨Z1586,Z3754,Z1586,Z1586⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2217 u105 105) u123 123),(R Z4000 u86 86),(R u7 Z340 7)⟩,⟨(R u71 Z745 71),(R u84 Z2680 84),Z4106,(R u71 Z745 71)⟩,⟨(R u84 Z1215 84),(R (R Z3316 u124 124) u126 126),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z1631 u64 64),Z3859,(R Z1631 u64 64),(R Z1631 u64 64)⟩⟩,⟨⟨Z455,Z2333,Z4034,Z455⟩,⟨Z791,Z2772,(R Z4127 u124 124),Z791⟩,⟨Z1447,Z3390,Z1447,Z1447⟩,⟨Z1729,Z3896,Z1729,Z1729⟩⟩,⟨⟨(R Z569 u44 44),Z2418,Z4058,(R Z569 u44 44)⟩,⟨(R u84 Z950 84),Z2908,(R Z4145 u126 126),(R u84 Z950 84)⟩,⟨Z1516,Z3645,Z1516,Z1516⟩,⟨(R u37 Z1880 37),(R Z3935 u126 126),(R u37 Z1880 37),(R u37 Z1880 37)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R u101 Z1901 101),(R Z3941 u86 86),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R (R Z596 u74 74) u92 92),(R (R Z2458 u44 44) u64 64),Z4066,(R (R Z596 u74 74) u92 92)⟩,⟨(R u84 (R u82 Z999 82) 84),(R u59 (R u57 Z3003 57) 59),(R Z4150 u124 124),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1556,Z3663,Z1556,Z1556⟩⟩,⟨⟨(R u7 Z306 7),Z2034,Z3965,(R u7 Z306 7)⟩,⟨Z678,Z2647,Z4093,Z678⟩,⟨(R u71 Z1169 71),Z3247,(R Z4167 u126 126),(R u71 Z1169 71)⟩,⟨Z1594,Z3778,Z1594,Z1594⟩⟩,⟨⟨(R u71 Z365 71),Z2254,(R Z4005 u86 86),(R u71 Z365 71)⟩,⟨Z764,Z2753,(R Z4111 u124 124),Z764⟩,⟨Z1228,Z3327,Z1228,Z1228⟩,⟨(R (R Z1655 u92 92) u94 94),Z3864,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩⟩,⟨⟨Z523,Z2344,(R Z4041 u106 106),Z523⟩,⟨Z799,Z2837,(R Z4133 u106 106),Z799⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z3481,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨Z1814,(R Z3922 u106 106),Z1814,Z1814⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u37 Z1912 37),Z3948,(R u7 (R u1 Z100 1) 7)⟩,⟨Z605,Z2486,Z4072,Z605⟩,⟨Z1025,(R u59 (R u57 Z3013 57) 59),(R (R Z4155 u114 114) u124 124),Z1025⟩,⟨Z1579,Z3689,Z1579,Z1579⟩⟩,⟨⟨(R u71 Z320 71),Z2056,Z3973,(R u71 Z320 71)⟩,⟨(R u7 Z719 7),Z2652,(R Z4098 u124 124),(R u7 Z719 7)⟩,⟨Z1182,(R Z3262 u123 123),Z1182,Z1182⟩,⟨Z1600,Z3820,Z1600,Z1600⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z2275 u106 106) u124 124),(R Z4010 u86 86),(R u71 Z370 71)⟩,⟨Z774,Z2762,Z4116,Z774⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z3339,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3874,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩⟩,⟨⟨Z532,Z2359,Z4045,Z532⟩,⟨Z803,Z2859,(R (R Z4137 u106 106) u124 124),Z803⟩,⟨Z1503,Z3593,Z1503,Z1503⟩,⟨(R Z1839 u44 44),Z3926,(R Z1839 u44 44),(R Z1839 u44 44)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u37 (R u7 Z1973 7) 37),(R Z3954 u114 114),(R u71 (R u65 Z127 65) 71)⟩,⟨Z631,(R (R Z2567 u18 18) u58 58),(R Z4076 u124 124),Z631⟩,⟨Z1079,(R (R (R Z3078 u44 44) u58 58) u64 64),(R Z4159 u124 124),Z1079⟩,⟨Z1583,Z3712,Z1583,Z1583⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z2141 u41 41) u44 44) u58 58),(R Z3977 u124 124),(R u71 Z331 71)⟩,⟨(R u71 Z736 71),Z2661,Z4102,(R u71 Z736 71)⟩,⟨Z1197,Z3300,Z1197,Z1197⟩,⟨(R Z1628 u64 64),Z3830,(R Z1628 u64 64),(R Z1628 u64 64)⟩⟩,⟨⟨Z441,(R u101 Z2317 101),(R (R Z4014 u86 86) u124 124),Z441⟩,⟨Z787,Z2768,Z4123,Z787⟩,⟨Z1401,Z3384,Z1401,Z1401⟩,⟨Z1712,Z3878,Z1712,Z1712⟩⟩,⟨⟨Z541,Z2389,Z4049,Z541⟩,⟨Z917,(R Z2885 u64 64),Z4142,Z917⟩,⟨Z1510,Z3616,Z1510,Z1510⟩,⟨Z1870,Z3931,Z1870,Z1870⟩⟩⟩,⟨⟨⟨Z261,(R u101 (R u71 Z2000 71) 101),(R Z3958 u126 126),Z261⟩,⟨(R Z649 u69 69),(R Z2643 u113 113),Z4088,(R Z649 u69 69)⟩,⟨(R u7 Z1137 7),(R (R Z3183 u58 58) u61 61),(R Z4163 u126 126),(R u7 Z1137 7)⟩,⟨Z1588,Z3759,Z1588,Z1588⟩⟩,⟨⟨(R u7 Z344 7),(R Z2218 u105 105),(R Z4001 u86 86),(R u7 Z344 7)⟩,⟨(R u71 Z748 71),(R u84 Z2683 84),Z4107,(R u71 Z748 71)⟩,⟨Z1217,Z3318,Z1217,Z1217⟩,⟨(R Z1632 u64 64),Z3860,(R Z1632 u64 64),(R Z1632 u64 64)⟩⟩,⟨⟨Z458,Z2335,Z4035,Z458⟩,⟨Z794,Z2773,(R Z4128 u126 126),Z794⟩,⟨(R (R Z1469 u25 25) u61 61),Z3433,(R (R Z1469 u25 25) u61 61),(R (R Z1469 u25 25) u61 61)⟩,⟨Z1732,(R Z3901 u86 86),Z1732,Z1732⟩⟩,⟨⟨(R Z571 u44 44),Z2427,Z4060,(R Z571 u44 44)⟩,⟨(R u84 Z952 84),Z2910,Z4146,(R u84 Z952 84)⟩,⟨Z1520,Z3651,Z1520,Z1520⟩,⟨(R u37 (R Z1888 u5 5) 37),(R Z3936 u126 126),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2197786 ok2197786)
