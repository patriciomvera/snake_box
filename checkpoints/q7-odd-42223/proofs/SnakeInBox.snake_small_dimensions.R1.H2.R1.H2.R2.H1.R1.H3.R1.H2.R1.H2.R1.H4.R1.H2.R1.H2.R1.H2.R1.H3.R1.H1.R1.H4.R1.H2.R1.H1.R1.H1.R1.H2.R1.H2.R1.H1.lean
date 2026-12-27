import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2478410 : Store4 := (node (node (node (node (node (lf 155653) (lf 97318121824421) (lf 1777817) (lf 140754468946156)) (node (lf 85771571798148) (lf 12416491669) (lf 123709890961569) (lf 3277107)) (node (lf 10671562903) (lf 4026925088) (lf 16175145189) (lf 15436144742)) (node (lf 2214846489) (lf 14027432133) (lf 9372022478413690945710) (lf 13893058618))) (node (node (lf 1089541) (lf 129205167055019) (lf 14832853147) (lf 141304359002353)) (node (lf 927837191354318982) (lf 1515673) (lf 15772459235) (lf 3244363)) (node (lf 7969822190145161576596) (lf 15369609413) (lf 1941613) (lf 15033630744)) (node (lf 2886000675) (lf 1827023) (lf 9445818464107209818288) (lf 15302418532))) (node (node (lf 7231862348606289805445) (lf 7449485359) (lf 123709890978005) (lf 3350935)) (node (lf 7674638256168252833928) (lf 8389107771) (lf 1044961022799544484) (lf 3309933)) (node (lf 51129505521677) (lf 1044953874094915720) (lf 68726792233005) (lf 126454307012636)) (node (lf 55528357404677) (lf 14295916691) (lf 974951) (lf 15436734566))) (node (node (lf 9731907717) (lf 3288719401) (lf 9298167940976811344076) (lf 3195163)) (node (lf 10268876947) (lf 11732696719070832476190) (lf 62129454243941) (lf 12482723847)) (node (lf 6375612447) (lf 1794255) (lf 69826572574823) (lf 139649252048936)) (node (lf 127004935774371) (lf 990909030104334484) (lf 17114816731) (lf 16913268860)))) (node (node (node (lf 548883) (lf 128105521160357) (lf 15101272217) (lf 2089087)) (node (lf 253959) (lf 12349374612) (lf 9445746397716005191840) (lf 3211583)) (node (lf 1302679) (lf 680003) (lf 1925227) (lf 16912539772)) (node (lf 2214797329) (lf 13758931085) (lf 508967238281003056) (lf 126456320278586))) (node (node (lf 4630585349) (lf 33538393350181) (lf 9224371956933029675162) (lf 141304291885296)) (node (lf 3288473609) (lf 4501284810151336230954) (lf 15772442787) (lf 3178833)) (node (lf 1269787) (lf 15369543813) (lf 68726792478821) (lf 138548666662936)) (node (lf 11476967587) (lf 16174948557) (lf 974931) (lf 16107724912))) (node (node (lf 319495) (lf 7449600047) (lf 121510733455517) (lf 3195149)) (node (lf 5570224147) (lf 8389107757) (lf 61029808365607) (lf 3342703)) (node (lf 3394471141484863324172) (lf 630851) (lf 132507057873125) (lf 11274649640)) (node (lf 15369281699) (lf 1744981) (lf 8389615723) (lf 16913129596))) (node (node (lf 92919001391241) (lf 3288702993) (lf 1576312102422429726) (lf 3277089)) (node (lf 10537345173) (lf 140200551866543) (lf 62129454243881) (lf 1105987)) (node (lf 6375596055) (lf 1925339) (lf 69826438324271) (lf 647212)) (node (lf 15503515811) (lf 122060287918278) (lf 9372081034554964132026) (lf 138553766936676)))) (node (node (node (lf 1335429) (lf 8560118009301034107016) (lf 8255152219) (lf 572024230804963390)) (node (lf 1187975) (lf 12416508055) (lf 1859683) (lf 3350935)) (node (lf 18143619751945) (lf 1728707) (lf 7449960491) (lf 92369177608216)) (node (lf 88521223381137) (lf 8707854109071898083468) (lf 141303419363565) (lf 1695811))) (node (node (lf 4630814725) (lf 2213825486369090469900) (lf 68725718605853) (lf 3187075)) (node (lf 10805715085) (lf 4501284809600976371738) (lf 55531981545509) (lf 3277149)) (node (lf 102815008792731) (lf 1630279) (lf 62129722662989) (lf 102265050841116)) (node (lf 1017906985415508131) (lf 16175079633) (lf 811091) (lf 17047249022))) (node (node (lf 1368199) (lf 11745452199) (lf 123709890928797) (lf 3244303)) (node (lf 10403111059) (lf 1564735) (lf 4353927054535982366758) (lf 10200743943)) (node (lf 121506572230797) (lf 876623) (lf 132507057823949) (lf 11274936360)) (node (lf 15369281669) (lf 414379549934633028) (lf 8523833435) (lf 125358553464916))) (node (node (lf 6198790635083801870468) (lf 7583703057) (lf 17114603743) (lf 3211559)) (node (lf 14295474325) (lf 1144019321196232862) (lf 7047258153) (lf 1695879)) (node (lf 10671579287) (lf 6241787981) (lf 132507192090855) (lf 15301640236)) (node (lf 26940786663433) (lf 122059885166742) (lf 68727664902236) (lf 139653412798566)))) (node (node (node (lf 1335443) (lf 58827831877675) (lf 4501428942933745877018) (lf 1153061709118554302)) (node (lf 1433735) (lf 12752191638) (lf 7181492323) (lf 3227975)) (node (lf 396334361072549896) (lf 55531042021381) (lf 16040943843) (lf 13087473688)) (node (lf 725166411895472272) (lf 778319) (lf 141303419347177) (lf 14228676692))) (node (node (lf 11074117765) (lf 3984766960640735870988) (lf 68725718491165) (lf 3260675)) (node (lf 14026940553) (lf 137451705688218) (lf 468429893160960036) (lf 3342687)) (node (lf 120409073868947) (lf 15637995717) (lf 62129722466349) (lf 13892812828)) (node (lf 55528357404707) (lf 6107603027) (lf 2056403) (lf 1835215))) (node (node (lf 22541666230281) (lf 16040452263) (lf 139103053717709) (lf 3211543)) (node (lf 46730922074131) (lf 8523341871) (lf 1044962122311188646) (lf 11274616839)) (node (lf 990878240020267148) (lf 1695949) (lf 1135037413930598604) (lf 125355600674856)) (node (lf 56627600613411) (lf 119311307530437) (lf 16980599019) (lf 139652204838996))) (node (node (lf 86321394720901) (lf 97318457376912) (lf 17114587295) (lf 3326251)) (node (lf 17044108140563) (lf 4094042145) (lf 128108608659625) (lf 1835143)) (node (lf 14966579351) (lf 7315497029) (lf 140203907735727) (lf 17046683692)) (node (lf 468400752277372964) (lf 1777877) (lf 141304224768237) (lf 468400752277372964))))) (node (node (node (node (lf 286725) (lf 101716705222823) (lf 15101272277) (lf 140754468946140)) (node (lf 112159850864772) (lf 12349374612) (lf 123709890896033) (lf 3195197)) (node (lf 10671562903) (lf 1597507) (lf 132506789388457) (lf 16107044871)) (node (lf 18143888220177) (lf 15906513101) (lf 1974385) (lf 116560715481146))) (node (node (lf 872488965) (lf 129205167022243) (lf 14967070931) (lf 141304359002337)) (node (lf 1187857) (lf 12416524441) (lf 15369789603) (lf 3260747)) (node (lf 7969822186296669536392) (lf 13758931077) (lf 62129722712165) (lf 125354526933016)) (node (lf 3422871587) (lf 1958095) (lf 9445818464106941382832) (lf 15435874371))) (node (node (lf 1105927) (lf 7449468971) (lf 139103322218715) (lf 3178761)) (node (lf 1812111379) (lf 68723570860077) (lf 1062975421309026468) (lf 3211631)) (node (lf 2213753419977885646860) (lf 1044953874766020744) (lf 110016824881924623630630988) (lf 131951865233436)) (node (lf 10773348923200854310916) (lf 1794259) (lf 8523800679) (lf 16107044943))) (node (node (lf 92919001325701) (lf 7583703087) (lf 8265136760400524181660) (lf 3277083)) (node (lf 117108257235091) (lf 12819325103) (lf 7047274597) (lf 12483354682)) (node (lf 2080595991) (lf 1925327) (lf 62129856897071) (lf 12482723884)) (node (lf 11745435815) (lf 990910679573102740) (lf 17114816699) (lf 17047486590)))) (node (node (node (lf 9518817198302440767492) (lf 8560118009301034123428) (lf 1794139) (lf 69827243663455)) (node (lf 647199) (lf 1343636) (lf 9445746397716005126304) (lf 3244351)) (node (lf 1253401) (lf 811075) (lf 7449976939) (lf 17046683655)) (node (lf 10625473221738958618640) (lf 15906611405) (lf 508967238280806448) (lf 131953878499386))) (node (node (lf 2483134469) (lf 26941055082509) (lf 1810525) (lf 141304291786976)) (node (lf 5435957257) (lf 4501284810151336230938) (lf 8634112179769926238370) (lf 3211601)) (node (lf 50031738707987) (lf 125908377247941) (lf 59930565189677) (lf 139648178307096)) (node (lf 15235063971) (lf 14027432081) (lf 974899) (lf 16912449603))) (node (node (lf 581639) (lf 11879702695) (lf 139103053766813) (lf 3326221)) (node (lf 3025491222364862709779) (lf 8389107741) (lf 4353927054535982596166) (lf 3252619)) (node (lf 3394471143134332092428) (lf 745549) (lf 139104396091627) (lf 102265856147496)) (node (lf 11342749829) (lf 51132995624981) (lf 8389615707) (lf 17046683727))) (node (node (lf 10268844169) (lf 7583703085) (lf 15101321435) (lf 3178789)) (node (lf 10268876933) (lf 140200551866527) (lf 7047274537) (lf 1597575)) (node (lf 10805829783) (lf 1053962173398220994) (lf 69826438291503) (lf 1695788)) (node (lf 15503581351) (lf 122060287918230) (lf 2072701) (lf 139653278580836)))) (node (node (node (lf 1597573) (lf 1400875) (lf 6241869851) (lf 572024230268092478)) (node (lf 1302673) (lf 12819161239) (lf 6913040483) (lf 3178821)) (node (lf 48930482233353) (lf 1859779) (lf 16040960235) (lf 10200907800)) (node (lf 123705863938201) (lf 1695823) (lf 132507192107185) (lf 1597519))) (node (node (lf 10000343173) (lf 3984766962290204688420) (lf 68725718556749) (lf 3195139)) (node (lf 11879456909) (lf 138001260044443) (lf 59930162274341) (lf 3211615)) (node (lf 102814874558611) (lf 1468216364241534982) (lf 62129722662957) (lf 10469531676)) (node (lf 1351717) (lf 15101206673) (lf 679987) (lf 14227767375))) (node (node (lf 1630343) (lf 12819226795) (lf 139103322218701) (lf 3260687)) (node (lf 14161240211) (lf 4228341807) (lf 131407277777063) (lf 10201653272)) (node (lf 720662262378037388) (lf 876611) (lf 139104396091597) (lf 13892911144)) (node (lf 1026913085091496068) (lf 414379549934632980) (lf 8523833403) (lf 126458065109076))) (node (node (lf 1155085) (lf 91882494582086001678942224) (lf 15101321375) (lf 3227943)) (node (lf 14295408773) (lf 4228358193) (lf 7584161833) (lf 14227767303)) (node (lf 12819095707) (lf 7315529805) (lf 140203907735787) (lf 15435874348)) (node (lf 26940786647049) (lf 1777753) (lf 68727664902204) (lf 138554572243056)))) (node (node (node (lf 1597587) (lf 10994736874783114616866) (lf 14967087323) (lf 1153061709118423230)) (node (lf 1433759) (lf 12349390998) (lf 6913024035) (lf 3342663)) (node (lf 396334361072533512) (lf 11953868503918561476612) (lf 16040943787) (lf 10201194520)) (node (lf 1335331) (lf 909391) (lf 9445818464107210014928) (lf 1835075))) (node (node (lf 11074183301) (lf 3984766962290204639244) (lf 12839352759550854397980) (lf 3285391)) (node (lf 11879587985) (lf 137451504222362) (lf 486445941139210276) (lf 3195235)) (node (lf 981871590655615122) (lf 13356277897) (lf 68726792429645) (lf 116558702215196)) (node (lf 24741763391493) (lf 5704933395) (lf 1859795) (lf 15301640271))) (node (node (lf 9739988966106397196292) (lf 16040583343) (lf 121510330736797) (lf 3227927)) (node (lf 46731190542357) (lf 8523341855) (lf 1071984270166769830) (lf 11275395112)) (node (lf 990879889489035404) (lf 1679555) (lf 1957999) (lf 126455112319016)) (node (lf 56628003282983) (lf 990910679573217476) (lf 16980599003) (lf 15302656100))) (node (node (lf 112709673787525) (lf 3959840803) (lf 9371954918371161129118) (lf 3178801)) (node (lf 1252017190627065862) (lf 4161241136) (lf 16175145191) (lf 15301640199)) (node (lf 14966841503) (lf 5167947789) (lf 140203773485287) (lf 12482797626)) (node (lf 468396903785332744) (lf 14564368537) (lf 141304224768221) (lf 468396903785332744))))) (node (node (node (node (lf 548869) (lf 128105521160359) (lf 123709622493337) (lf 139105000063196)) (node (lf 385041) (lf 1507492) (lf 9445746397716005191888) (lf 3277117)) (node (lf 1253527) (lf 565315) (lf 15638241449) (lf 16107233392)) (node (lf 2214830105) (lf 14832738501) (lf 62129856946225) (lf 15033909306))) (node (node (lf 1409359877) (lf 128654538793122) (lf 16846151899) (lf 141304358904033)) (node (lf 1140957193) (lf 12416524441) (lf 15772475619) (lf 3293515)) (node (lf 7969822190145161576584) (lf 15369674949) (lf 68727060930667) (lf 126454038577176)) (node (lf 3615787041520735256611) (lf 1712209) (lf 9445818463007429755056) (lf 15436636262))) (node (node (lf 73735) (lf 4228243495) (lf 123709890977949) (lf 3227913)) (node (lf 1812127763) (lf 68723570860061) (lf 1062977070777794724) (lf 3285391)) (node (lf 3394471143134332141588) (lf 1044953874766004360) (lf 110016382146554406048989228) (lf 138548935098396)) (node (lf 11342749859) (lf 1728659) (lf 2056315) (lf 16107823216))) (node (node (lf 10268778629) (lf 3288703017) (lf 9298154428528259072156) (lf 3326235)) (node (lf 10537312403) (lf 12819325087) (lf 57731273498665) (lf 548871)) (node (lf 4228112411) (lf 1794243) (lf 69826572574767) (lf 548908)) (node (lf 127005338443943) (lf 14967005335) (lf 16846250171) (lf 126459138850916)))) (node (node (node (lf 1106053) (lf 8560118005452542083208) (lf 6376104027) (lf 572024230805094494)) (node (lf 647215) (lf 12819308711) (lf 9445746397715736690848) (lf 3277119)) (node (lf 13745439023113) (lf 1614019) (lf 7315742819) (lf 17046757502)) (node (lf 123705863954589) (lf 14832738445) (lf 508967238012370992) (lf 138550948364346))) (node (node (lf 4630618117) (lf 59927477755949) (lf 68725718605909) (lf 141304157569248)) (node (lf 3288604689) (lf 4501284810151336165402) (lf 1876069) (lf 3244369)) (node (lf 10404368998033204142098) (lf 125908377182341) (lf 68726792478765) (lf 92369446043676)) (node (lf 11476983971) (lf 132506252353741) (lf 1007715) (lf 16913031292))) (node (node (lf 1122439) (lf 12819243183) (lf 123709890928845) (lf 3162383)) (node (lf 10134659219) (lf 68723570745373) (lf 4353927054535982596134) (lf 3187075)) (node (lf 88521223397517) (lf 876621) (lf 139104127639781) (lf 11274838056)) (node (lf 15369314469) (lf 46734814781461) (lf 8389615675) (lf 17047347326))) (node (node (lf 11342585993) (lf 3288670225) (lf 140202833862875) (lf 3195173)) (node (lf 14295441557) (lf 17114325167) (lf 7584161893) (lf 1695751)) (node (lf 12819112095) (lf 1679437) (lf 110620845065368920025317422) (lf 14227767340)) (node (lf 8486285992611741450374) (lf 118761350283414) (lf 68727732019293) (lf 131956831289446)))) (node (node (node (lf 1204359) (lf 32438747504683) (lf 6376087579) (lf 572022031244836926)) (node (lf 1695889) (lf 104465954029718) (lf 7181475939) (lf 3195205)) (node (lf 396334361072549908) (lf 1613893) (lf 15906726115) (lf 102264782405656)) (node (lf 123705863938193) (lf 663631) (lf 132507192074449) (lf 1695939))) (node (node (lf 13221568645) (lf 3984712917445207425036) (lf 51132995575837) (lf 3227907)) (node (lf 10805715081) (lf 104466155389082) (lf 486445941139456068) (lf 3277151)) (node (lf 120407060603027) (lf 1892551) (lf 68727060930637) (lf 13087506460)) (node (lf 24741763391523) (lf 132506252353681) (lf 549504032302579762) (lf 14228774996))) (node (node (lf 1122313) (lf 16040452267) (lf 123709890863261) (lf 3293455)) (node (lf 945840594210685075) (lf 4228341791) (lf 1071984270166999238) (lf 10469212167)) (node (lf 990879889489084564) (lf 876635) (lf 139104127590605) (lf 116559507521576)) (node (lf 1368103) (lf 396363501956268052) (lf 8255135803) (lf 131955623329876))) (node (node (lf 9887797112474236461060) (lf 132503030849705) (lf 140202833862815) (lf 3326247)) (node (lf 7822122132367603810436) (lf 4228358177) (lf 132506789404901) (lf 14228185172)) (node (lf 14966579355) (lf 5436448781) (lf 140203907735783) (lf 16107044908)) (node (lf 57727649128457) (lf 5973385241) (lf 68727664771132) (lf 139654083887216)))) (node (node (node (lf 1597603) (lf 10994736881380318601250) (lf 14832853203) (lf 1153061708313116862)) (node (lf 1695903) (lf 12752044182) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 101715094462613) (lf 11953940561512599404548) (lf 15772442795) (lf 13892780056)) (node (lf 2617548835) (lf 1712335) (lf 9445818464107210014896) (lf 1835203))) (node (node (lf 13221666949) (lf 1433647) (lf 12839492372788972978204) (lf 3318163)) (node (lf 14027071633) (lf 4094124077) (lf 1062977070778040516) (lf 3178861)) (node (lf 981886983952621714) (lf 1044953874766020804) (lf 68726792429613) (lf 15033663516)) (node (lf 55528357437477) (lf 1745107) (lf 16779067602) (lf 15302516836))) (node (node (lf 9740061023700435124228) (lf 1450033) (lf 139103053717661) (lf 3277079)) (node (lf 46730922074117) (lf 69823216705583) (lf 1071983720075411622) (lf 360455)) (node (lf 2214846491) (lf 1794253) (lf 69826572574827) (lf 131952670539816)) (node (lf 10847144907794593103878) (lf 990910679573217428) (lf 16980598971) (lf 15436873830))) (node (node (lf 112710479126669) (lf 3959840787) (lf 141302345490653) (lf 3326257)) (node (lf 10268893331) (lf 4161241120) (lf 132506789404841) (lf 15301927012)) (node (lf 1318945) (lf 7315628109) (lf 8855513644349823500462) (lf 13087752250)) (node (lf 468400752277372936) (lf 1843417) (lf 141304224653533) (lf 468400752277372936))))) (node (node (node (node (lf 286739) (lf 101716705222821) (lf 14564368537) (lf 140754468831452)) (node (lf 647185) (lf 1507476) (lf 8302034753247350751392) (lf 3326269)) (node (lf 1237139) (lf 581699) (lf 16175145129) (lf 16912449543)) (node (lf 2214830097) (lf 15906480325) (lf 508967238281003088) (lf 125356808634426))) (node (node (lf 2483101701) (lf 59926403964965) (lf 14967070875) (lf 141304224686305)) (node (lf 2214731785) (lf 1531963) (lf 15504007331) (lf 3342667)) (node (lf 7969822190145161560200) (lf 14295801989) (lf 62129722712109) (lf 131951596797976)) (node (lf 11208532131) (lf 1513254010252525584) (lf 1007735) (lf 16107044931))) (node (node (lf 188423) (lf 7449468967) (lf 139103053766869) (lf 3178765)) (node (lf 3422740499) (lf 4094009373) (lf 1892455) (lf 3309935)) (node (lf 3394471143134332141580) (lf 647245) (lf 110016824868412175078228012) (lf 139648446742556)) (node (lf 125905424130211) (lf 14698569875) (lf 8523849851) (lf 16912449615))) (node (node (lf 11342520453) (lf 62125695672361) (lf 1826911) (lf 3178785)) (node (lf 14295408787) (lf 17114325179) (lf 7584161895) (lf 1597447)) (node (lf 4228112407) (lf 1925315) (lf 69826438324327) (lf 1597484)) (node (lf 15503532199) (lf 14966907031) (lf 16846119099) (lf 131956697071716)))) (node (node (node (lf 1204357) (lf 8560118009301034123400) (lf 6241869907) (lf 572024230805094462)) (node (lf 9961593105864873607174) (lf 12819308695) (lf 9445746396616225063072) (lf 3309887)) (node (lf 18143619768329) (lf 1630403) (lf 7315742763) (lf 85772107743256)) (node (lf 123705863954585) (lf 15906480269) (lf 508966138500743216) (lf 139650460008506))) (node (node (lf 4630683653) (lf 59927477723173) (lf 51133398294557) (lf 3162371)) (node (lf 5436088337) (lf 4501275802401721630746) (lf 59930162520133) (lf 3244381)) (node (lf 10404369013426501148690) (lf 8412670172895966150788) (lf 68727060930661) (lf 10469343260)) (node (lf 15235113123) (lf 123709085556881) (lf 1007699) (lf 17046683715))) (node (node (lf 1237127) (lf 16040468655) (lf 139103322218709) (lf 3211535)) (node (lf 10403094675) (lf 11658900734477227884572) (lf 4353900032388126785574) (lf 3219847)) (node (lf 121506572230805) (lf 745551) (lf 139104396091621) (lf 13087604776)) (node (lf 125905424130181) (lf 51132995510293) (lf 8523833451) (lf 15034122324))) (node (node (lf 11342651529) (lf 7583703081) (lf 123710025195679) (lf 3227941)) (node (lf 10537312389) (lf 17114325151) (lf 62129454227497) (lf 1105999)) (node (lf 14966595743) (lf 5436448837) (lf 110621361574202983892762670) (lf 1835052)) (node (lf 1384489) (lf 122060287819926) (lf 68726792364093) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 32438613270563) (lf 6107586587) (lf 1153061709118554334)) (node (lf 1302663) (lf 12752191654) (lf 6778806307) (lf 3227973)) (node (lf 396330512580509704) (lf 55531042086981) (lf 15906726059) (lf 10201096216)) (node (lf 123705863905425) (lf 647239) (lf 132507192074417) (lf 14227767363))) (node (node (lf 10000375941) (lf 3984766962290204688396) (lf 68725718556701) (lf 3252619)) (node (lf 11879456905) (lf 137451705688234) (lf 486445941139456036) (lf 3318163)) (node (lf 120409073885339) (lf 14027382981) (lf 68727060930605) (lf 10469629980)) (node (lf 55528088969251) (lf 1728595) (lf 2056419) (lf 1835087))) (node (node (lf 22541666164741) (lf 12819226791) (lf 139103322218653) (lf 3326223)) (node (lf 1220629) (lf 8523341883) (lf 1071984270166999206) (lf 10470088732)) (node (lf 990879889489084556) (lf 12175328519692063703106) (lf 1080994218402152652) (lf 15033761832)) (node (lf 25841275035683) (lf 414379549934518292) (lf 17114833147) (lf 138552693194836))) (node (node (lf 9887797121270329483268) (lf 132503030800529) (lf 17114587355) (lf 3195179)) (node (lf 1237015) (lf 4228259873) (lf 15638257893) (lf 1835015)) (node (lf 12819095703) (lf 6241755205) (lf 132507192058031) (lf 16912449580)) (node (lf 216195324652584968) (lf 15101272277) (lf 68726725247036) (lf 139654889193596)))) (node (node (node (lf 873787397950718084) (lf 102816082649251) (lf 16846135515) (lf 1148555359906676926)) (node (lf 1695919) (lf 1515689) (lf 15504023779) (lf 3195211)) (node (lf 6789122479188201341064) (lf 14295867589) (lf 9224444023324234498218) (lf 116558433779736)) (node (lf 3422855203) (lf 1695943) (lf 8892402629997261095088) (lf 15301640259))) (node (node (lf 13221798021) (lf 4228259887) (lf 105181121517887267174711324) (lf 3326211)) (node (lf 14027202705) (lf 4094124061) (lf 1062977070778040484) (lf 3195245)) (node (lf 1286173) (lf 972891882010476680) (lf 59930162339885) (lf 125354795368476)) (node (lf 55528088969221) (lf 14698586323) (lf 1040503) (lf 15435874383))) (node (node (lf 92918464454789) (lf 3288719405) (lf 139103053652125) (lf 3293463)) (node (lf 86321931657363) (lf 69823216705567) (lf 1908841) (lf 1105964)) (node (lf 4228128799) (lf 1925325) (lf 62129856929839) (lf 138549740404776)) (node (lf 11342766243) (lf 972894631594852500) (lf 17114816747) (lf 16107962480))) (node (node (lf 112710479093893) (lf 1378133375235407890) (lf 141302345474265) (lf 3195187)) (node (lf 10268893331) (lf 4161142816) (lf 15638257833) (lf 15435874311)) (node (lf 2214846493) (lf 7315496973) (lf 9372026984762365821102) (lf 12482895930)) (node (lf 468400752277356552) (lf 15101272217) (lf 1153060609606910172) (lf 468400752277356552))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf6a3fcc26b05f5 0x117c1b547fb864a 0xd9c00f47fd8896 0x6540c680a086cf) (w 0x177c2f0836a8fff 0x1934366867a9003 0x200e2e685f28cf7 0x1a82402c44f0bfd)) (q (w 0x2c1ab86350d96 0x202606b828a900f 0x114c1b5480b87a6 0x18dc31a480d8886) (w 0x1b3c32746358016 0x18de005808f0c66 0xf52407c3b50915 0x190432b4811862a))) (q (q (w 0x195e34d8641811e 0x190a34dc0f10515 0x23c02e864d0d9a 0x20560cb80a09027) (w 0xf7240bc4370be9 0xfa2071c0e30782 0x11141b54819877a 0x1174302481b88aa)) (q (w 0x207e1de83ea903b 0x994410c1850601 0x20962b085889047 0x209e24f84f909ad) (w 0xa1a414c5dd0b79 0xef41f6482b81ce 0x20be22783dc905b 0xf72418c45d0c05)))) (q (q (q (w 0xf64260483388a2 0x1b3c34f43d98b76 0x23c1ab864f106b 0x20e60ba813a906f) (w 0x7a41dc4a90b79 0x28241ec77d0dc6 0xd0a41fc6f50f6a 0x1e6400f48418762)) (q (w 0x210e19084c28f33 0xa1a33bc6cf0ced 0x1b3c330484581c2 0x211e19284c28cc3) (w 0xa1231ec63d0cbd 0x5b4050465f838a 0xd02126c24d1093 0x212e00f830d061e))) (q (q (w 0x213624984e30971 0x1302427c1df0535 0x17342fa4851864a 0x215629e85f290a7) (w 0xcd41f648578b8e 0x216e2eb85fe90b3 0x17fa42ec5790141 0x12fa42fc387070a)) (q (w 0x127c25e48618a9e 0x21960e3820c90c7 0x83a433c2530141 0x78c050486984ea) (w 0xec4204848e90d7 0x21be22b819310db 0x1764438c5db06d5 0x8ec287821c90e7))))) (q (q (q (q (w 0x5b443348758462 0x1fda0b6c2b90576 0xfaa433c5dd0bc6 0x11c430d48778b72) (w 0x28243dc62310f3 0x1dba175c2e905d6 0x21fe3f0887d8592 0xada440c2bd0f19)) (q (w 0x734145488385c6 0x221e34f8356910b 0x12f2444c4a3097d 0x10ac1f0488b864a) (w 0x4c417282b8911b 0x1f5431387ce911f 0x18542d386129123 0x18562d983d48c27))) (q (q (w 0x5d60ba842708f5 0x224e05480a705fd 0x180c2a5855310e1 0x95415b48718c0e) (w 0x2256289857f04b6 0x18ca44bc5c70be5 0x124c25b48998d9e 0x227608288589137)) (q (w 0x1a76318869d06ad 0xcfa44fc33507dd 0x79c26b43e787ce 0x152425084bc9143) (w 0x229613a80a09147 0xbf2453c3bf07b5 0x152c2cd48a982fa 0x22b62a9859a9157)))) (q (q (q (w 0x1302457c46b0909 0x22c624f832509ee 0x282459c32b07b5 0x17ca0b7c16f0176) (w 0x1b1434648b58a5e 0x22de04782e10ca6 0x193431886a9074d 0x7e41228631811e)) (q (w 0x108409d48b9815e 0x21ca45dc0cf0843 0x22f64388601070a 0x22fe25b85ad0be5) (w 0x127c19a84f709b1 0x18042ec880c9183 0x41414d48c38c0e 0x20560c78814918b))) (q (q (w 0x99417d82d10539 0xa6c07b8114918f 0x232e19484c09193 0xc040c282a10e55) (w 0x128440685fe919b 0x14cc11a480d8b6e 0x233e0398779037a 0x1faa468c1710279)) (q (w 0x130c3fa8265119e 0x1f8c1c486270ef2 0xfd408a817d02ae 0x233e06b80f10fb2) (w 0xc7c08a83f307b5 0x233c3a380f5030a 0x1cac00881b10426 0xfd408a48cf81ae)))))) (q (q (q (q (q (w 0x3cc3a387d9030a 0x1d84467801f01de 0x35c386829f0522 0xa0408e872b01ee) (w 0x1f3443985b90b6e 0x219c46885fb0f62 0x47606685db0bd6 0x1a8a148c2bd0ef1)) (q (w 0x1ac431dc3570c76 0x233e15e82fa8d47 0x1fd43bc88d384d6 0x1ff430387e30c4e) (w 0x23563d885d90f9a 0xa5a46bc1bb03fd 0xc8425e48d983be 0x237627c84be91b7))) (q (q (w 0x237e08282a30531 0x23862db8505097d 0xf5a471c8430fd5 0xb4414b48e5862a) (w 0x23a6082829891cf 0xf52475c26b0601 0x2342476c4b90b62 0x7540fc48d181a2)) (q (w 0x23c608283ec91df 0xbf2479c4930969 0x1a841ab48f5830a 0x23d615f88f48d43) (w 0x12fa47bc1070535 0x156c45048f989ea 0x22862db826b0b12 0x1de247dc29f0509)))) (q (q (q (w 0x226c3f884ff1142 0x14cc3bc48a18bae 0x230a450c5d71142 0x23f63f188c38c4e) (w 0xa7c47fc1e7052d 0x1fd42a988fc9203 0x1f3443988a11207 0x240a450c5d70f62)) (q (w 0x1f3443988a109da 0x23ea450c5d70f62 0x2382450c8a10366 0x1faa470c555039a) (w 0x1f3443988e11142 0x2332450c5d70f62 0x21cc48182bf04de 0x17743c787b10f9a))) (q (q (w 0x23362eb88a10ec2 0xa5a461c5531185 0x7e416888e183aa 0x1fd413782fb120b) (w 0x1f3443987e31186 0x1e3c15f81b30f62 0x175c45087610bba 0x155446d48c3919a)) (q (w 0x16dc26f84f10fd6 0x1d843d887cd10e6 0x231246dc5d71142 0x230a483c1d50542) (w 0x230e2eb874711b6 0xbea484c2d111d1 0x1de415e826511ce 0x394077801f034e))))) (q (q (q (q (w 0x17743c7870d050e 0x175c45087610f62 0x137c0fc48e79186 0x7540d381d3097a) (w 0x1fc4688779118e 0x56c0aa838f0712 0x21cc2ee85db0b6e 0x1ff40d988a10ec2)) (q (w 0x175c3d885d90f9a 0x230e47382811186 0xa44461817d0601 0x230e2eb85dd0f1e) (w 0x21cc461826f1205 0x22843b087b10f9a 0x23f43fa48c38bae 0x1d843d887cd04de))) (q (q (w 0x231e2fc85d71142 0x175c2ee88d50f1d 0x1de40de88e291ab 0xb4414e81d503f2) (w 0x23343a3811d11aa 0x17e4142828b118e 0x1ec43e688730b6e 0x175c45087611186)) (q (w 0x22e42c7411d91b6 0xaf4180818105f6 0x1fac3bc826f037a 0x1cac29085550fea) (w 0x1ff4074860710e2 0x1c2c3e585d90e8e 0x21cc1b685dd0f1e 0x22843b087b10f9a)))) (q (q (q (w 0xa2c08e88db0bae 0x230c14288cd1186 0x17e60788286823b 0x23a3fec0ed050d) (w 0x19ec047464f8c9e 0x133e0ec84ce8cf7 0xc02438c5af07a5 0xb04401487384ca)) (q (w 0x22e616085f49143 0xa6c14c82571091 0xef41fc83dc9093 0x231e29086049187) (w 0xd5a466c1d50539 0xf0c23d46a78d4e 0x16f246ac3ed07de 0x15d426a48db894e))) (q (q (w 0x1916365864491c7 0x2a34bc6cb0d2d 0x135a317c6cd0c5e 0xa4c10748e789f6) (w 0x240e099815491fb 0x2002485c51b0449 0x2823bec5e30efa 0x127c47148018dc6)) (q (w 0x243e2e385f4921b 0x1182488c5010979 0x14dc3f3446186d2 0x16bc1e849138a7a) (w 0xe742d149158bea 0x41409249178746 0x246e1d9848c9233 0x247617682ef0141))))))) (q (q (q (q (q (q (w 0x247e186830f0679 0x206e3a7881b0e59 0x16941c5851306d5 0x40443549218b46) (w 0x136a435c299052e 0x12e2491c3a3073e 0x186a492c5b1079a 0x21de23883fd10ee)) (q (w 0xcba232c13f08c9 0x247c490432f861a 0x24862e38610923f 0x194a493c3f50e41) (w 0x1b3c33646538d8a 0x199a494c6710cdb 0x1372495c64d0d9a 0x24ac047492d893e))) (q (q (w 0x24be2e385f09257 0x24c62dd85b90a3d 0xa52400c7811001 0xfba499c04f00a2) (w 0x11c430f4935820a 0x13c028829c926f 0x107c20d861a9273 0x24ee08482988837)) (q (w 0x15b434f86cf0d85 0x179415b469f86ae 0x24fe09682ae927b 0x11c41d883fd0909) (w 0x250e20481209283 0x1f9a05dc0bb0499 0x2a126c4f109e6 0x20d435946338c66)))) (q (q (q (w 0x187a41ac46906ae 0x226432c49458bc6 0x194c04746598016 0x226619a84d48ca7) (w 0x13324a3c4710911 0x5d24a4c5610926 0x53c45d41758742 0x242e12a890a9177)) (q (w 0x12aa2c0c3a30b01 0xe8c2bf44ab8626 0x11ee1d0847a8aff 0x7b22bec3a30af9) (w 0x13403841ed80a2 0x5be1d0816e80e3 0x3ea4a2c2e71289 0xe541d340fb808e))) (q (q (w 0x12e0258332874f 0x17202dc04500b5 0xc1418d405d808a 0xcce1cc84688637) (w 0x15b2234c39b0add 0xc1418e456d8736 0x1276185849c863b 0x226a0eec04903b9)) (q (w 0x1d4c40d456f89c6 0x2036189880c9037 0x2252409c0451025 0xc3445e48958746) (w 0x1a7e1cd869e9137 0x21aa45ec917123d 0x18fc005486b8546 0x2e31c800a8c7f))))) (q (q (q (q (w 0x23a31cc651011d 0x1954047464d8c9a 0x194633f827e811f 0xd5a13fc68104fd) (w 0x1aec24e43578d4a 0x1936366864c893b 0x1a0a324c6cf0c91 0x1b3c34a46558d9e)) (q (w 0x1a0636786be8cff 0x221a319c6cf0c65 0x1b3c24e46838d9e 0x19463678650893b) (w 0x196a34ac6cb0d31 0x1b2c337465b8d96 0x19ce36586728cdf 0x23a005c6c50015))) (q (q (w 0x1adc1ab408f8d6e 0x192e348864a86af 0x19d2332c6910cc9 0x1a4433c46758d22) (w 0x19f6348867c8cf3 0x18fa343c6910d0d 0xc4c00f463f8d22 0xc36186801e8627)) (q (w 0x7a1adc35b003d 0xc0c00f43118622 0xc3e187801e8607 0x7a1b2c365003d) (w 0x1e4c00f46918dce 0x1a963ca801e8d33 0x7a35bc767003d 0x1ec400f46bb8e9e)))) (q (q (q (w 0x1b163d0801e8d7f 0x7a365c735003d 0x1c6400f46cd8f4a 0x1b9e3d6801e8d9f) (w 0x7a38cc79d003d 0x6c1b5401f8f52 0x4e009836a8037 0xdaa00ec01d06d5)) (q (w 0xc1c025436b8dd6 0x1bc4352404b872e 0xc0e37483028d4b 0x1a42187c053061d) (w 0x1bbc34c40438086 0xdae378836a8d23 0x1aea34cc6df0d6d 0x1c3435f46b78db6))) (q (q (w 0x1afe37e86c48d77 0x1b32362c6d70d95 0x1bd43cc46cb8e02 0x1b3e36986ce8d9b) (w 0x1c6236bc7090dcd 0x1c1400f46df8df2 0x1b9e00d86cc803f 0x1a82374c13906c9)) (q (w 0x17cc21884390b92 0x17c06046eb8bee 0xb9c2f182b680bf 0x4c417282b48ddf) (w 0x179c37482b88de3 0xf9e1f384868dd3 0x10a237ac4a10b79 0x1a4431b46fd8bce)))))) (q (q (q (q (q (w 0x190435c47018606 0x5842068333015a 0x248417e82fb0bea 0x149441b47198b8e) (w 0x1bdc31b473584c6 0xf723a7c79b0f6e 0x1d3431b47678b72 0x13c43ab46378ea2)) (q (w 0x15ec26a47938fb6 0xafc16387628af7 0x1cbc15e87308f2b 0x1ad419947998f2a) (w 0x1b9e00e86e68f3b 0x1e8600e801b0d89 0x1e9600e801b1079 0x1ea600e801b0d9d))) (q (q (w 0xbfa3d6c265119d 0x16ec1f447b184de 0x6c00e8698910f 0x55c072813c919f) (w 0x74188413d82b6 0xfac02983c3078a 0x394143491f87de 0x23c363856c9297)) (q (w 0xac41218511129b 0x4b24a7c5d30c1e 0xeec1e94415882a 0x254e00d86be92a3) (w 0x154c467c013119d 0x1e924aac76b0eea 0x6ac2de47a58026 0x170c2b0860e92af)))) (q (q (q (w 0x256e1d2848a92b3 0x7b24aec5d312b1 0x61439e495f84ae 0x258e289857c92c3) (w 0x1aa24b2c1bd096d 0xb6c31c49678d3a 0x11408b496985b2 0x4c3d0496b808e)) (q (w 0x75407b829c8f43 0x1484412811c92db 0x23d24b7c6070c06 0x4c373497185ae) (w 0x17642a686048dcf 0x25d619a84d892e7 0x25de19084f70979 0x24424bcc3c30b79))) (q (q (w 0xb7c30849118642 0x1574291858885bf 0x148c24a84b692f7 0x15842e1860c92fb) (w 0x260633981dc92ff 0x1ada4aec2d712b9 0x1d4c009801d0036 0x16d425883d49307)) (q (w 0x6dc0df86330776 0xb742b2860e8963 0xe6430642dd8ba6 0x58430849858736) (w 0xddc18e498782be 0x18cc1dd83d307aa 0x2626326864f0d26 0xb7e2e9816905bd))))) (q (q (q (q (w 0x19661dd865901f5 0x262e1dc840d07a5 0x5a60c081690229 0x2636136818905fd) (w 0x174c4c382df0229 0x253e096894e85bf 0xbea4c7c6b30665 0x45a4c8c26105a6)) (q (w 0xc74000805701f6 0x193432986930cba 0x189c3e1499392d6 0xb5417e49958f6e) (w 0xc141ea49978302 0x262c19949998612 0x12cc24e86709337 0xeec1ea85b503ba))) (q (q (w 0x19c40ee449d833a 0xf5c1be8546933b 0x12c431980310376 0x174c24e899d0d02) (w 0x19c224ec19d1332 0xf540ee80310c66 0x67424e85b304fa 0x16340ff850b0ac2)) (q (w 0x25ac279858f03fa 0x2bc05680851332 0xfd42df80590236 0x12c6329879c893b) (w 0x16fc2e9898505ba 0x12c64c584b08f3b 0x267631d86b10879 0x267e1e9837707a9)))) (q (q (q (w 0x267c2d983bb129d 0xccc35986610d06 0x1e74258856b0ad2 0x183c4c688f51316) (w 0xb7c4cc82d70c22 0x16fc2e9898512d6 0xc40ff456987ea 0xc4c2de46b380ae)) (q (w 0x1a5c18e479d8622 0x14841d3858e91eb 0x19344a7c6050d52 0x1ec44d0c2d3131b) (w 0xfd4279896b04de 0x194c2af863a9347 0x162221ec43d0d62 0x9bc21e86b1918e))) (q (q (w 0x268613789a0887b 0x253a4d2c11d1319 0xac413d827d0c5e 0x14842c489a50486) (w 0x175420989a10c0a 0xf4c1ea86b3087a 0x6141378999023a 0xfd44b5898c887b)) (q (w 0x4b24a7c26f09e6 0x90c35382b10cca 0x181429085890abe 0xee41dd894f05a6) (w 0x61421e85b30b5e 0x9bc4cc811d1346 0x90e1fa84f312d6 0xac61b8836f07ad)))))))) (q (q (q (q (q (q (q (w 0x1814290843d8b1e 0x13cc137811d0486 0x6043d8424387ea 0xe6c2c6455f85aa) (w 0x157c1218665872a 0x1f7a121c4f304de 0x1f8a4a7c6230c42 0x26364a787f50c4e)) (q (w 0x62408d42438486 0x90c4d1c0591343 0x462121c3f50ad2 0x183a2b4c047008a) (w 0x76423449a58482 0xe9c1a4834d0c66 0x193404786a90d8e 0xe5412380450c9e))) (q (q (w 0x163c2c481ff03f2 0x181414585210366 0x1cf431187468693 0xe40518082934f) (w 0x18141458349071e 0x9bc2af89a702b6 0xd2608e898d09e6 0x1ec40d9811103fd)) (q (w 0x35c16b826f0516 0x25dc00d49a789e6 0x4d44b98521093e 0x26ae16b87ac9353) (w 0x26b60ff811105fd 0x26ac3b786270ee9 0x36406e8349134e 0x90e12180d701b6)))) (q (q (q (w 0xd2607280ef0d9d 0x9e0fc802703f9 0x26be39586230e41 0xf4c4cec99f1339) (w 0x6740ee49b19316 0x26ce0ff81fd0ce6 0x26bc4dac9ab0e25 0x26de0d981f8935f)) (q (w 0x1c742ec85db0f51 0x90e12189ae8f53 0x26be3c786230f09 0x163c15882db0c61) (w 0xc724dcc2d904de 0xf5435987630a66 0x18342ae86830772 0x16fc1fa877b0962))) (q (q (w 0x1b843bf864f09e6 0x17643d2836d0b8a 0x1e0429086050bb6 0xb6c4b486971372) (w 0x268c3bf86e105b2 0x26e613784f307ea 0x12c434185d10c21 0xac42ae85650c9e)) (q (w 0x26ee2df858f0b12 0x184430785650961 0x26ec29086050b8a 0x9bc4dc87b10302) (w 0x1dfc3bd86e109e6 0x26e61fa89a30b7e 0x26ee30285db0f49 0x153c4b9849f12ee))))) (q (q (q (q (w 0x189c3c249bd8f12 0x1e224dcc9b90f16 0x74c41e82351352 0xb3c0cd81a103b2) (w 0x193c18086550c66 0x91416d80590222 0x9bc0fc89ad03fe 0x1dec370878109e6)) (q (w 0x26a60d987310efe 0x66c4d6863512d1 0x1d8c0e980a304ca 0x1b842a9854f0106) (w 0xe40d9877f0ef6 0x7e416888cc937f 0x23443b18265135a 0x1c544df86050bb6))) (q (q (w 0x233606b828b0366 0x13c427589bd0f0d 0xe44d4878b119a 0x1cc40ad815500e6) (w 0x36c06c80dd0516 0x26bc3c089b901ae 0x61408a48cd8e2a 0x394077883c91a3)) (q (w 0x26a60db84b6907b 0x180a121c2431199 0x266c30848cd823a 0x1ae632086b905ae) (w 0xb7c4b582dd093a 0x16fc1fa85d3130a 0x122a24ec8cd134e 0x4c4a949a78762)))) (q (q (q (w 0x1f9c3de8553003a 0x4c00d801e92a7 0x153c2aa87c5003a 0x1640c1811a935f) (w 0x26e61d6848a8307 0x17642ed89ab12a9 0x254a4dec6070c06 0x26f44664953935e)) (q (w 0x153c2ff449d893a 0x75419a84dc937b 0x16240fc87890ab6 0x99c0de84f312de) (w 0x15543b1878b0f0e 0x1e9430385210aa6 0x180c2db85d90bb6 0x1276121849d0f02))) (q (q (w 0x176438e80130f51 0x26d446647a98bb6 0x90e121849d0e2a 0x1b9a24ec6230f9d) (w 0x26ac3b646e78f6a 0x1f624dac7d912df 0x26d43c149bf9356 0x13dc44c449d893a)) (q (w 0x156c44c49b58ab6 0x270e4b788cc9383 0x270a4e2c4670c21 0x90e1218783093a) (w 0x1b5a24ec2bf1041 0x1f2400e80130036 0x163c12386309387 0x9f431a49c78b12)))))) (q (q (q (q (q (w 0x170426481d90b6a 0x23c31c86c708d2 0x4ac06544c9848e 0x26b431a810f04fa) (w 0x193416981d705fe 0x16341d386ad0d52 0x7fc02b80590992 0xd541a5826f03f2)) (q (w 0x3641ea412b8baa 0x12cc353863f0776 0x4520ebc5310a46 0x3e61fa80d901f2) (w 0x11a21a5c5c10995 0x6f42c4856f12fa 0x1d21aac2670a66 0x86411982370376))) (q (q (w 0x866133834d0a4e 0x7f221ec5390879 0x6ec18e44c992da 0x1a9c1dc812b07aa) (w 0xd543498641087a 0x8644d5808f0d8e 0x26442af864d0c8e 0x99c24e83010312)) (q (w 0x7fa095c3f5057a 0x35c088828b0366 0xaf4180812b0433 0x1ca43e387ab0e0e) (w 0x1f5c3c6877704ce 0x34414e412b8486 0x7740fe40d183aa 0x1fdc4d5877686ab)))) (q (q (q (w 0x10f63f987e10c4a 0xbfa291c2650eed 0xb7a293c2d50302 0x18943f042df8b7e) (w 0x4ac21e45398fe6 0x7f2095c2430f1a 0x10f22eac1ff033a 0x90c3c6812b09e6)) (q (w 0x11c41fe84888257 0x25b63fb87e1087b 0x16fc2e982dd0d71 0x1f1c38389a312da) (w 0x1e341fa87f30abe 0xaf447546b98e52 0x6cc0ff87770222 0x35c13787290516))) (q (q (w 0x1ae63c687f30d72 0x16dc30b84710fc1 0x15d427d833509aa 0x247430e496d8fee) (w 0x1fba4bec471101e 0x25b62df85c112da 0x1fdc1d884710915 0xdfc03a49c98fc2)) (q (w 0x6d410b82330462 0x4ac4e486b89397 0x1f824e4c2430fae 0xb5c3088467134e) (w 0x1e344b689c90ba6 0x90c3eb812b0d72 0x132626481188257 0x70a35cc1890c71))))) (q (q (q (q (w 0x15c46b466b8cd6 0x238e19a88e291af 0x1ddc4d587f30fee 0x13cc3f487ef093e) (w 0x4ac26f84f109d6 0x1d5a095c2430f1a 0x2682121c7610c46 0xb7c30884b11126)) (q (w 0x16fc2e982dd05ae 0x1d7c36c87510486 0x18da121c75d07ea 0x8c40c48215042e) (w 0x9ac15e85270602 0xa2c3a480730366 0x36406e872d02b6 0x1b6412180d701b6))) (q (q (w 0x1d5a10ac75d0e22 0x1d543af82150c4e 0xb5c4698748842b 0x8543af8603023a) (w 0x152c2ed89828487 0x1d7430386030aa6 0x85610a875f0486 0x1d2a121c26b0e91)) (q (w 0x20da10ac12b042a 0xb7e3dd879f0df6 0x20da293c0d71021 0x20463b486dd0eca) (w 0x234e4b58999106d 0x67431c866f0385 0x4440fe81ff0092 0x10b433288d301ba)))) (q (q (q (w 0x17d429b85350a4a 0xc040c489910be6 0x17341fa88b50abe 0x1db20cec2c104de) (w 0xb042e685f30a6e 0x13dc25f455f833a 0x130a4b6c49f0cdf 0x239629085ef11ca)) (q (w 0xc724d0c4971351 0xc141e849a98d66 0x14d42f849c98612 0x4442ea49cd8866) (w 0x39407786de939f 0x1a8c21d49d18e7a 0x157e2af82148877 0x1a8e2df82d70c1d))) (q (q (w 0x1f9c3ed86250fd5 0xf5416a899293a7 0x268c2d585a90552 0x140425f42a987ea) (w 0x1dd24c9c4a30b57 0x1a8c3b787790c4a 0x27562e6852d0a16 0x1f0c35186250f95)) (q (w 0xc024ebc39b0f6e 0x276e13689d98312 0x277637b879b106d 0x277e38187a7106d) (w 0x278638587af106d 0x184438c86e51069 0x18944f085bf05ae 0x275c4ed89dd13be))))))) (q (q (q (q (q (q (w 0xdf421689d5132e 0xb044c885f30bea 0xee41e848358b9a 0x15141ab86c093ab) (w 0x1f3c31287d88d83 0x17342f9850b0d46 0xb5c49049d78582 0x1f3c31287d90b7e)) (q (w 0xdf44eb86a7081a 0x276c2f985f50c82 0x17341608991132e 0x1f543d987970de6) (w 0x157e10a855f106a 0x17cc4ebc5370e25 0x20da4efc2c10b9a 0xbec285898704da))) (q (q (w 0x16fc16b86a305fa 0x277c39386250e56 0x17d41be842d0e42 0x1c5c2e689910be6) (w 0x277e160871b0da2 0x6fe18c81bf11d9 0x8542af89df0e3d 0x1a0c35583a68633)) (q (w 0x1aae16487628abf 0x10cc0c08249106d 0xc0417d85c90b96 0x277e4ed85f30bee) (w 0x1b8413785890d56 0x278e38a877f0ef6 0x279625381e909ad 0x1aac10a49e789f6)))) (q (q (q (w 0x1e124f5c31913d3 0x225c4f6c78f0c4a 0x8544f1878b13d6 0xbea4f1c3190f06) (w 0xbf24f7c26105b2 0x27bc41b818105b6 0x1e14312878f13e3 0x1dfc3bd86e1085a)) (q (w 0x243c4f649f393b6 0x27d629b876293db 0x14b43b149f78f16 0x1c543c1837d13e6) (w 0x8544f589f713da 0x85218cc9e30632 0xeec49f49e39142 0xbdc08d45b38b66))) (q (q (w 0x4b402b86b3055a 0x16d413d827d0c6a 0x194c33185b307aa 0xfd44b582a90c72) (w 0x1ace13d82ae8553 0x20da49fc1b30515 0x1aca4f5c6d50e66 0x36406e8635025a)) (q (w 0x143c29486630552 0x204431c86530a1a 0x17343b486dd0eca 0x10cc21684370bde) (w 0x17bc4ed8991132e 0x1a8424b8634825b 0x85409689e28553 0xe6c35187ca825b))))) (q (q (q (q (w 0x1a8e28586a28d67 0x1a424c9c1c91325 0x1a424f6c0e501de 0x6cc0e881f901a2) (w 0x264c4f681550516 0x86446987c30e6e 0x127c1a587be81a3 0xd2e1cd83970922)) (q (w 0x342470c8e103f1 0x1eb416f830105a2 0x276c4c8899704ca 0x4b429e852d07ea) (w 0x17bc21b842d0866 0x8544f1819d0a42 0x15cc2ef861681a3 0x173406888b8825b))) (q (q (w 0x18bc33540d1842a 0x18be24a84b4833b 0xaaa335c2410d3d 0xb1440b49e382ba) (w 0x9040fc42c58b9a 0x39436649ed848e 0x89c0ff49f381de 0x32c157810f044f)) (q (w 0x272c31940cb84fa 0xabc0888226821f 0x235c087827d0196 0xc0424e840f0826) (w 0x1db42968265106e 0x17d41be864f0f2e 0x193432385cd0be6 0x1bcc3d989db1322)))) (q (q (q (w 0x34410a82c1132e 0x34629687128197 0x43e16a89e305f9 0xa744be810910b9) (w 0x1cac0ea871d0da6 0x29c16882d703fa 0x28c136830105f6 0x1c844c886d1106e)) (q (w 0xab2113c71b0e2e 0xbf413d821b02ba 0x89c16a810f0f5a 0x1c6c38b86a70cf2) (w 0x275c39380d11322 0x17d4219842d0be6 0x32c38f82c10b9a 0x186a065c2150632))) (q (q (w 0x122c48e83ad0efa 0x1e043718471101e 0x27a2068c0cb0632 0x23043c3410f8196) (w 0x86e24a896482bb 0xf52113c9db13e1 0x6d44d4863f0776 0x20dc10c824503f2)) (q (w 0x1a7435381810d26 0x14f418082fb11ae 0x1b843b182650a5a 0x17cc4ed877f0ef6) (w 0x43c2fa8433085a 0x1e0c10a871507ea 0x277c2c442198196 0x3443c5427d84de)))))) (q (q (q (q (q (w 0x1dec370878504fa 0x1c5408787830efe 0x85410c85c70f1e 0x273c18040d18196) (w 0x1a9c31f876304ca 0xf4c1bc802f01b2 0x1b8406885ed122a 0x1e0c1fa877f0ef6)) (q (w 0x16bc065810f0e2a 0x85410c85cb0b92 0xec42ba859a805f 0x32e26f87e50f26) (w 0x3463a080e50d95 0x20d2087c3351219 0x86610a802f09e6 0x34c00d85df0b79))) (q (q (w 0xc340728155026a 0x12f44bb81d10392 0x1d0c401852112da 0x127c3e28705086e) (w 0x17d43f689ab0fea 0xb042e687750fce 0x4d63db89dc81a7 0x16741da824b04f1)) (q (w 0x127c2ba84d70b36 0x1dbc29681348497 0x1e8c2968836855b 0x92c3b987bf0dfe) (w 0x276c4c88997055a 0x13ac27884df0196 0x1a8c3bc40cb8a42 0x14b44f042ad9022)))) (q (q (q (w 0x265c35982ad1356 0x32c2e689db1322 0xb0421684331142 0x13c427584f301a6) (w 0x173445c40cb89be 0x85401782190196 0x238c4d5872a8197 0x1c94393849f0e26)) (q (w 0x13c426f80cb0e46 0x32e01784f309d6 0x15442a4846d0dcd 0x26fc312824b134e) (w 0x1f4c3ea87cf0eda 0x13c426f80cb0fa2 0x32e01784f309d6 0x1504296842d0d4d))) (q (q (w 0x10dc48740d38c82 0x92e1e385bc8433 0x43c3c782c9121d 0x15243d2410f8ec6) (w 0x269c2cd846d0aa2 0xec43c086250aea 0x17cc2968226855b 0xab43c785c70592)) (q (w 0x43c21684330f0a 0x1dfc3bd86e10ec6 0x1c543c387890f16 0x13ac27980cb0f06) (w 0x85401784df09e2 0x32e1378820805f 0x43e08383c510b1 0x3463a080ef01a1))))) (q (q (q (q (w 0xab6397894b0d31 0xab2157c1d10d31 0x259218cc1d10392 0x20f414343c78a7a) (w 0x104e2388818881f 0x86a24ec2a10535 0xec41a2421b8a56 0x76c32b804a8a57)) (q (w 0x193a31fc4cd0996 0x52c0b280770c92 0x9dc4524165828a 0x19e60d682248caf) (w 0x19e2349c1330571 0xea41c8467984a2 0x1aae16086aa8d47 0x1e92359c50310c1))) (q (q (w 0x16dc25e46d388b2 0x1b8e2a786011136 0x1b4e3c084470da5 0x16223bec3f90ff5) (w 0x7cc08d48358a66 0x166c127858090b3 0x12942de424f8b4a 0x21762e888368b03)) (q (w 0xbfa44dc3bd07b5 0x2172450c2d904c6 0x191c03a485d8b9e 0x5ec49d48a58c9a) (w 0x132a45cc3ef11aa 0x12fa46ac9590b5a 0xbea471c6050b6e 0x10ac2fa497d8592)))) (q (q (q (w 0x25262708948934f 0x20da268c1d509a1 0x17ca4dfc5650aba 0x1cd441b89cb8b92) (w 0x14944e5426384c6 0x272e18a83e08e6b 0x273e16c82db106d 0x20da4ebc5cb0be9)) (q (w 0x37431949dd885a 0x35c08d49df81b2 0x278e078883293c3 0x201e29481b7100d) (w 0x27a63b1853d0f0d 0x27c62e4852d0be5 0x27de2048403005d 0x27e623886250c2d))) (q (q (w 0x452486c4f51219 0x2ac2c749fb82fa 0xec42d149fd8152 0x54c1c680828b47) (w 0xfe440c438d82aa 0x2806276815c93ff 0x103e14281c5081d 0xa2c3c180d707ad)) (q (w 0x128421586d3062a 0x73435988e3098a 0x78446046d38a9e 0x7343cc828b107a) (w 0x1b4c3c584e70f12 0x25cc4dd46d389be 0xedc2de483d8f02 0x20f421585fb07a2))))))))) (q (q (q (q (q (q (q (q (w 0x222c25e8783062a 0x153c371849f12ee 0x13cc275878b0f12 0x137c3c086d30e96) (w 0x103a2fdc6ab0f1a 0x1d2c3cc840f853e 0x17ee2fd878709e2 0x13cc50081e70e95)) (q (w 0x15c425284d68d57 0x15c425288988da7 0x3c422883e0907b 0x13d4431488b877a) (w 0x280623883e89377 0x195a501c6730c71 0x83c093812302d6 0x4920b5c2a303ce))) (q (q (w 0x275a502c2a30202 0x125415444318862 0xf542d884b48553 0x172429485f293af) (w 0x281e43885f08b93 0x6c2504c1c90509 0x270a505c25304ae 0x10a2506c5dd0bce)) (q (w 0x283e1db85af138a 0x136e27f833509b5 0x23da3d0c7390f41 0xc3c26c4a1183ce) (w 0x71e24f81cf038e 0x2de10580b70419 0x49201ac035065d 0xa6a509c1210066)))) (q (q (q (w 0x178430d4a1583d2 0xfdc4174a1788da 0x1b60368210905f 0x185a50cc06f0421) (w 0x12da50dc3a30742 0x89250ec49309c2 0x39c1864a1f84a6 0x1a9a510c3dd07b6)) (q (w 0x9ac3b8467d8cfa 0x289613587729447 0x215a513c26b0ed9 0x7344304a298592) (w 0x28ae2ee82b890c3 0x28b606d843707a5 0x1aea517c52f112d 0x842518c1c50396))) (q (q (w 0x183a033c067039e 0x73e2e182d90ad6 0xa6a2b5c537112d 0x6cc14445c383ce) (w 0x78c17682969467 0x28de0728288946b 0x28e602780510535 0x28ee0e281cb0621)) (q (w 0x28f62f182e70c31 0x5de14d8177052d 0xfc251fc8570e51 0xa5a520c3c5020e) (w 0x162a521c1e305c6 0xaea522c0af015a 0x3c1b486e9143e 0x1aea09cc1390032))))) (q (q (q (q (w 0x1ba63e6801d0036 0x287e220844d0039 0xa2205cc0b900e1 0x7e2523c0eb0396) (w 0x14aa524c4e904de 0x4c3744a4b8812 0x179450646e98f9a 0x1e963c087a4941b)) (q (w 0x15ea467c76b119d 0x15344d744a5894a 0xd2607483488af7 0x26ea4d7c0f113e5) (w 0x13ec41e49bb8a9e 0x24462a88910907b 0x23e24bbc49f12ed 0x141403348f9893e))) (q (q (w 0x4e62f3813880cf 0x22720e3c4f9038d 0x28e442444f98802 0x18de36c86369093) (w 0x27aa095c1ef0255 0x11c32c489d8e6e 0xf9e1fe83e68cb3 0x26fa021c0430e01)) (q (w 0x16a450747018736 0x16ce2d785b28b53 0x26c20b5c4fd02d5 0xe6425849b18732) (w 0x271e33289c6937f 0x98a4c4c9991311 0x17843d2426384e2 0x20ba4f5c5e30bbe)))) (q (q (q (w 0x5409c49f3877a 0xc2618486588273 0x26c22d9c3b90b65 0x1244e346599332) (w 0x271e2dd84bc9363 0x56237ec1370df9 0x24ac0c54a0f826e 0x15442a489c29257)) (q (w 0x293e0748286949b 0xa5c0d8825305e1 0x197407d4a5182ee 0x1e40ad465d8ca6) (w 0x24f628b893c94a7 0x179c52ac1370571 0x29662a484be94af 0x183252dc5e50575))) (q (q (w 0x181a52ec6110492 0x7241454a5f8a96 0x296e1118a5a94c3 0x271e1f08501138d) (w 0x2542531c4571199 0x3740df495181b2 0xd7e1af8460837f 0x5540ac80b10105)) (q (w 0x18041c586028163 0xc7c22d83da88c3 0x1d74270875a94cb 0x13bc3f644e18eb2) (w 0x13a43f347ed89ca 0x138627087ed0fca 0x25a23f6c5dd1061 0x13c43e849819302)))))) (q (q (q (q (q (w 0x20943ae4a678eaa 0x452412c7610eb6 0x4c41c64a6982ce 0x4600b80110142) (w 0xe360bb8a430141 0x29ae22f844b0039 0xb042e685210be5 0x29be4a287cc94db)) (q (w 0x1a92538c56f0f81 0xa1414d803b019a 0x29ce14f82870cbe 0x29d62eb86211435) (w 0x23ea53bc2d105f5 0x8041424a79839a 0x245a100c507122e 0x29cc10082050406))) (q (q (w 0x9a441b42018f8a 0x1f3431287b88407 0x14841648205912e 0x189c3dc4a738ed6) (w 0x1f141008a730f92 0x29bc3d242018ea6 0xd641d185cd0b8e 0x29be1b083630742)) (q (w 0x9e41648205122d 0x2542bd876b0f92 0x14843e28361013e 0x248a04ac20103de) (w 0x9942b787c111de 0x13c4290876b037a 0x25610080950f7a 0x1ef429084fb14e1)))) (q (q (q (w 0x1f143de876b037a 0x25428080950402 0x16dc26e40958f8a 0x29da100c39f0746) (w 0x18942d0861d04ba 0x1f141ce83a10746 0xfdc2434205812a 0xe741d0830102fa)) (q (w 0x142c199860c84f3 0x23be132876a8667 0x17d421587b904f2 0xa84527427994de) (w 0x27c4113871d122f 0x10dc21687a10ed6 0x8143e682790f6a 0xd642f985f506fa))) (q (q (w 0x1bb41c9836106c6 0x81653787b90f22 0x1f1410285070ea5 0x89e164876a840b) (w 0xfdc40c4205840a 0xa2a13cc39f0742 0xae411288bb0352 0x27c04e8363056e)) (q (w 0x122c22b87a09247 0xbfc17d817d057e 0xe741d0835905ae 0x1802538c36106c6) (w 0x1f3453887a50bba 0xd841b1835914ea 0x1f1431385a104ba 0x1ee41ce80950746))))) (q (q (q (q (w 0x81610287c914e3 0x24d2539c2a1050d 0x1ee41ff839f0742 0x29de4ef864e94eb) (w 0x20dc21682790f69 0x225c4f882d90a82 0xc040c4818112fa 0x1f343b582c9121e)) (q (w 0x1e4437683930c4a 0x8142cd859f04ba 0xe8c1ce80950f8a 0x29d438e8a710f92) (w 0x5f410a40958f72 0x9e60758282840b 0x7240e883c10621 0x29c64d081dc8f8b))) (q (q (w 0xe841d185d70c3d 0x27de4fb848694f7 0x121a501ca0303b9 0x1e8422b8a7d87fa) (w 0x1c743d8817d030a 0xe741d0835914ea 0x1ee404a836106c6 0x3b45394a758f92)) (q (w 0x6bc0d684dc94ff 0x1f04112839f0746 0x181429085890ac2 0x177404a809f06c6) (w 0x1e942ee82b71246 0xb4453d87cd05ae 0xd8c1ac826f14ea 0x1f2404a84f306c2)))) (q (q (q (w 0x8d62908234873f 0x1daa26ec5570c09 0x254137839f12fa 0x172c21d4a7585a2) (w 0x17dc2f9827d06ea 0xb244f882370b1e 0x4ec09f876b0a6e 0x1bb41c98361013a)) (q (w 0x84c1cf84f30f22 0x32a13ec09504de 0x1a4c13e43758596 0xd8c1ac83750f42) (w 0xadc04a839f06c2 0xd8c1ba87a084fb 0xe7c04a835906c2 0x158410087c086eb))) (q (q (w 0x14dc0fc858903aa 0x13cc0d9876b04ce 0x259a100c39f012a 0x163c21683a70aba) (w 0x1e441c9892f0b12 0xe7c04a84f3139a 0x1bb629b876a8727 0x23bc0fe80590726)) (q (w 0x3bc35281b103aa 0x80434d828b0f6a 0xacc3e683750266 0x9f42db85c513d6) (w 0x254279835914ea 0x806153871d073e 0x1daa13ec5370be5 0x1bb42f942b38586))))))) (q (q (q (q (q (q (w 0xe7c2e680950566 0x1f32100c2010f02 0x245c10042b38c3e 0xdd613782fa8403) (w 0x8ec18081410bed 0x9bc0d98537059a 0x4ec067828b0ed6 0xe7c04e82010f42)) (q (w 0xd8c1b08359012a 0x14d421c85f68283 0x10ac24587b88403 0x1e0416b82b28727) (w 0xe8c17d82d10572 0x25413781410742 0xe7a0a0c39f044e 0x5f41c942b3844e))) (q (q (w 0x27ac31483010bea 0x160c1ce83a106b2 0x5041cf8a6f0bd6 0xe4e159809504de) (w 0x10ac30e89f70c59 0xc042fa82d102fa 0xe741d083a305f6 0x2542c1826f14de)) (q (w 0xa9c2f482b303de 0xe7c2f583630726 0x17da0a0c3610282 0x29bc45a42b38a6a) (w 0x29e43a94393812a 0xe4e1c987bd0282 0xe4a0a0c1410ea5 0xa7c1414227844e)))) (q (q (q (w 0xe7647f81408727 0x17743e682d70f01 0xe7e11387c90bae 0x89c3e4844f0f71) (w 0x1ce422b87b88743 0x248c16882fb058e 0x89c3e48359141a 0xe8e3b5809504d6)) (q (w 0x1f021cfc39f05f5 0x18244ae82f1073a 0x1e0404a809f013a 0x3bc07286a4813b) (w 0x188c231865f050e 0xa7c04e87cd1436 0x1dac13582bd073e 0xd641d083a30f02))) (q (q (w 0x1f2404a814106c2 0x188c3dc409f844e 0x2743e685d71436 0xa7c11387c9054e) (w 0x7342ab409d8282 0x1e045068605050a 0xd8c1ac829f013a 0x1f2404a85830282)) (q (w 0xa44094095844e 0x25604f8094813b 0x111404fc3c30df9 0xf6c01e83dc8283) (w 0xc8c1d58344844f 0x2543ff435980c2 0x28604a80a086c3 0x20520b6c09502d9))))) (q (q (q (q (w 0x2544064363812a 0xe7e04a8848873b 0xbaa1d0c09510d5 0x25448e42eb812a) (w 0x2ee04a80ba8747 0x247a00ec0950039 0x25400d43ab812a 0x4e04a80128037)) (q (w 0x1b8a231c0950cad 0x2540b545e9812a 0x195e04a88b882d7 0x42352c095143d) (w 0x2541c64011812a 0x25604a8a6a871b 0x270a371c3bd0ef9 0x15d426b46ed8bbe))) (q (q (w 0x1f8c22b874689af 0x1f3c22b873a8dfb 0x1ce62bc80a08e3b 0xc023a9c6211379) (w 0xcd4486476b84de 0x18943f947818faa 0x1e043e947918c46 0x1ed602a833e8f03)) (q (w 0x23e23dcc4a30b79 0x155442d47bd8a42 0x4c36547c188b2 0xc323e4c01b003a) (w 0xdac3e6c01b003a 0xcb6196832b0fff 0x6c009801d0dbd 0x204e1de85bc901b)))) (q (q (q (w 0x218c08484d30539 0xebc1c183810142 0x134e00d801e8703 0x20561de83f914c9) (w 0x2032424c2e70539 0x1884301486b88b2 0x23be24f85bc9173 0x130a48ec5df0de9)) (q (w 0x221c26c491f8a9a 0x221e1fe84ff066a 0x248e2eb86230c2d 0x19aa2d1c5070b45) (w 0x1ac050495d8a16 0x21960ef886480d7 0xe8651c83a30741 0x259e05083a31275))) (q (q (w 0x16724fbc1e909b1 0x246a05fc59b017e 0x7435f459d86c6 0x1b3a35fc0130036) (w 0x178c349491b8036 0x280e0248a029437 0xc4405083590025 0x1440f581e908f2)) (q (w 0x230444f84a50786 0xcd427c810f09ee 0x178400e410f820a 0x7448d43598bbe) (w 0x1f40ad44798026 0x43e200810e894b 0xe8a27cc13301a9 0x248c43c825b0b3a)))))) (q (q (q (q (q (w 0x16e41f780530c46 0x11c408283ff07d6 0x246e25389f68b3b 0x2942491c5d90b01) (w 0xa7c0f384a7038a 0x297434f860c93ef 0x25a413082fe943f 0xb2c48742618c72)) (q (w 0x5fc0c3863894a3 0x2996136896894bb 0x1e72535c1d10dad 0x1902537c0e101d6) (w 0x21cc353817f030e 0x29d6165843113e2 0xa7415b825103d9 0xa740d682b683db))) (q (q (w 0x9462a785aa835b 0x6b2026c04d00d5 0x6b40f6406b8bba 0x29e053892a83db) (w 0x1814301854f0c55 0x29ee42e85b48b57 0xbec17e826d1255 0xa6c4af82989503)) (q (w 0x7440e486de92bf 0x2a1607e895e9507 0x182e2d6860b0999 0x47e0348191023d) (w 0x6460e281cb0d99 0x2a1e0e281cb0dbd 0x5b2544c52f0bed 0xb1c4394a8b941a)))) (q (q (q (w 0x48405a839e951b 0xa1205ac1050246 0x257c14d8a8f834e 0x140419e495f820a) (w 0x13941e34a91864a 0x9943b14a938926 0xbf45328300952b 0x2d252ec9ef14ba)) (q (w 0x131c4af4a658542 0x3ac187495f8542 0x285454cc0e1152f 0xa8408280b50cae) (w 0x86616582189537 0x10044af8a9b0fb9 0x195e082865692bf 0x48a54dc2e30141))) (q (q (w 0x48a54ec0fd01be 0x2a5a54fc0e101fa 0x41405a8657109e 0x16b44bf46578546) (w 0x2a7c32b4a97899a 0x195e200895f0546 0x71451d830d07bd 0x48c1448a47009e)) (q (w 0x1bc32b412381da 0x2a7c091465792be 0x13e2091c2a300de 0x16e406a44f9878a) (w 0x24aa06ac1330d26 0x9944be40af815e 0x171c4e6870092bf 0x28244a58a6a953f))))) (q (q (q (q (w 0x3fc27c4a6b8506 0x2a8e19683e09543 0x2a9613282c705f5 0x29be2ee8a6f050d) (w 0x2a82435c44710d5 0x29445240df81be 0x7240e886ca9543 0x38407586b6954f)) (q (w 0x2aae2a589549553 0x4ea556c54b0dcd 0xaec1e1817382e6 0x6a42de8aaf856e) (w 0x177453782850356 0x2ac400c8a6e9563 0x2a5e2b08a9694df 0x2ac63bb82c10ec5))) (q (q (w 0xaea559c4a71051 0x20320b9c2b702e6 0xe643094ab58a96 0x64413c43998736) (w 0xa9432f88450d9a 0x218624f886084f3 0x218255bc49f1131 0x128448f486189fa)) (q (w 0x2ae642286de923f 0x1b7c55dc0e10511 0x2afe5438282957b 0x2ad631585531569) (w 0xf7a46ac56111a9 0xc9414587c58f8a 0xc943e288b09583 0x3ac0e882828f8b)))) (q (q (q (w 0x179c2f28aa29587 0xbcc4704aa38b72 0x173c32c48e185a2 0x79c41346598b5e) (w 0x19ee33d8272904f 0x46a562c6970635 0x10b409a4ac780ae 0x80e4f88202826b)) (q (w 0x1812564c5dd0c05 0x9142664acb8aaa 0x1a7e285869e959b 0x2b3e0e281cb0d9d) (w 0x1c82568c65f0691 0x112c04f4ad38cae 0xb3c34386a695ab 0x1a1e2e985cf0ba2))) (q (q (w 0x19ea56bc5010b3d 0x31c2da49a5934a 0x180c2ee8762818f 0x1814109823495b3) (w 0x229211ac5dd056e 0xa7c14340238046 0x2b76077801e95b7 0x1ccc07280ef0605)) (q (w 0x2b760728adc8607 0x2b7e0e581c5003d 0x7fc4f68111137d 0x224e44989be95c3) (w 0x91c27984eb1299 0x21c2123c1f703fe 0x91c088894d933a 0x184c2d785cf0ba2)))))))) (q (q (q (q (q (q (q (w 0x127c4ba42478c22 0x137c3c984eb0fba 0x1d5c0fb81ff03aa 0x137c55b879292eb) (w 0x73c2ad8ae10fba 0x4444df86590c1e 0x6240c0824712ea 0x17ac3ab826505fe)) (q (w 0x249c37b879b0f6e 0x274414349758cae 0x29ea4cec29f0cbe 0x268424b81a30a7e) (w 0x7fc49280590e9e 0x7443ed879303f2 0x36414581a90dbe 0x1e6c3db80d701ba))) (q (q (w 0x8d253dc7570dee 0x22941dc84190856 0x23b418b885d11a6 0x7443ed87930436) (w 0x1ac4e886df0516 0x46c08a805701ee 0x26743ab879b0f6e 0x1cf451581330252)) (q (w 0xf5a035c6f7137e 0x1814452842b005a 0x8cc118852106fe 0x29ec4d1806b05ea) (w 0x177409982b70426 0xb6c16c87851456 0x25d413289ab05a2 0x1bdc3db899d0eae)))) (q (q (q (w 0x1dbc39e8657124e 0x33c543402d95a6 0x28ac14f8287050a 0x2a3417e875705a2) (w 0x25c43c2876f058e 0xb6569802d030a 0x1b5a035c45f1595 0x41c1f5437f81de)) (q (w 0xb24389445f878a 0x25d606e8ac6914b 0x1d2401d865f0559 0xb241658287050a) (w 0x11e023865c94f7 0x19761438a090691 0x1d7a55bc29f0e91 0x4dc4c14ac7853e))) (q (q (w 0xdfe1bf87449597 0x1d1451b82830cbe 0x2b4e34b89a8946f 0x2b8e02382f50229) (w 0x276c4f884330269 0xb6443f876f121e 0x1c8409ac7e105b6 0x2b96304802d0cae)) (q (w 0x10ac4d189510e9d 0x1f6c14585ab01ae 0x6ec0de81b50bba 0x1c84493876f026a) (w 0x1e1416d82d90cae 0x2b940d9860905ae 0x6ee0e48888826b 0x16ac04a814f14b5))))) (q (q (q (q (w 0x6f414587db13a2 0x1cf401685dd0366 0x1eb455287e10f0a 0x4d4304876f12be) (w 0x4d60c4864e812b 0x26722d5c26505f5 0x6cc142474f8432 0x1d3c3f0802d1113)) (q (w 0x2543ab8609053e 0x25607e8298805b 0x1d240e281cb0d31 0x105c1dd812e8e9f) (w 0xcc01e852a882f 0x124c27289648067 0x1cb40e586c489cb 0x249e2998a1c8a57))) (q (q (w 0x6a43674a1d837a 0x28ac01d82b7019e 0x1c5439482870bba 0x2b9e21685f495cb) (w 0x2ba644b853d0e25 0x23dc2318acf0415 0x271422f48f782ee 0xa241a4803301ea)) (q (w 0x77c5748723039a 0x28e41fe850711ee 0x171c01683c9114a 0x153c1ce86b28067) (w 0xc1c18584ca873b 0x1ace1658816860f 0x21022b5c2c90ad5 0x38418848178a0e)))) (q (q (q (w 0x23c451c884f01d6 0x21061ff8105016a 0x3ac0708a8f0d6d 0x102408280b5093a) (w 0x21044278a9891e3 0x21061ff8105016a 0x15ba427c1c50dad 0xa1430281b30a42)) (q (w 0x1d3c4938ade91ef 0x285455449278366 0x27161ff8105016a 0x20a250ac1bd0465) (w 0xb254cc5dd155e 0x78c1b14aa99082 0x9ac41a4aaf824a 0xe76313839c906b))) (q (q (w 0x2d2574c8450e9d 0x114c2ff4aeb8812 0xe760e6839c95db 0x282577c3fd08bd) (w 0x1b6283846300da 0x118c03681e30415 0x124c1e3406d8a0e 0x7a0f1c4e10fce)) (q (w 0x584540420b8076 0x82a1e3c9ef05fa 0xa14143894b1412 0x252c3a782848417) (w 0x11402481fc9503 0x18c602c863095e3 0x9bc52481ff03b6 0x29544e14a4989d2)))))) (q (q (q (q (q (w 0x7540fb4a55941a 0x9bc4bd89ce95e7 0x444158863095eb 0x55a089c0450226) (w 0xc2c25a4af786c2 0x3941bf4af9860a 0x17541aa437f8e8a 0x1ae60c086b886ab)) (q (w 0x7ea0b0c1611255 0x193c328819f0346 0x2b220fdc9db13de 0xb1c467465188ae) (w 0x11842a684430f42 0x1e8257dc6010c06 0x114c3d44afd8886 0x152c22184788f53))) (q (q (w 0x1774300860308c2 0x74c07a828a95ff 0x152c00d8013003a 0x180c30084610886) (w 0x2bea580c5dd0ca2 0x81257dc5dd0ca2 0x60409a4b0388ae 0x2c161508908826b)) (q (w 0x28bc3ac872306ea 0x3a43598742960f 0x1c9c1ff82a1016a 0x2d62e3802d160e) (w 0xb2445289170e5d 0x2d605a8b078596 0xa844a481d51189 0x2d43f487f30e52)))) (q (q (q (w 0x10b40c482de816b 0x149429a82d905b6 0x17cc1ba890f0ed6 0x14d62e38a2f0eb2) (w 0x14bc2b0826f0b11 0x20941798958945f 0x131c304852f145e 0x15ac29a87710b8e)) (q (w 0x17c229ac4c709c2 0x1dd2517c4330a76 0x131c29a875d03c6 0xee420683d083c7) (w 0xb6c52484b303ae 0xdcc1fa895912fe 0x4d407c8a488a6b 0x1a8434181d70c6a))) (q (q (w 0x7641b985350ba2 0x25ec2c6858903b6 0xfd42b081bf1292 0x1f1c3f487f304de) (w 0x13843af87070f56 0x2d605a81e3098e 0xb6c0578b070601 0x25640e786b30b1a)) (q (w 0x13a41378af1130a 0x1d2207cc5610b8e 0x3e607c81d78ad6 0x1c9c35989170e85) (w 0x123207cc5c701f2 0x21744bf846707fe 0x5fc0c3817d13de 0x1ddc3a28a8d058e))))) (q (q (q (q (w 0x16241d28373149e 0x9bc2b082a10b1a 0x1f1c3f9872909d2 0x3e43af87070f56) (w 0x3e63048629005a 0x7664ed89dd121d 0x17bc4ba89510339 0x14942ea81d905ea)) (q (w 0x16342c486311492 0xb6416d8307139a 0x15ac4c283f512b2 0x12b4274826f15e2) (w 0x6760eb85610b8e 0x10b44e7895f0d81 0x17cc4ed890f06fa 0xb243ba41d98b8e))) (q (q (w 0xffe296877483c7 0x1e9c0f185f303b2 0x6743ae87030f86 0x26fa0cec4ad0b8e) (w 0x7661fa89db14ee 0x76417a89e10515 0x18c452485d50366 0x25644bf81cf05b6)) (q (w 0x16242c6837307ea 0x7662b084e904de 0x151c16d822f1491 0x4d435e830105fe) (w 0x1334341869d03b6 0x7642d685cf0ba2 0x15842c6858906e6 0x1f1c3f984e904de)))) (q (q (q (w 0x6743af87070f56 0x2d605a84ad01f2 0x17cc07cc52f0ee1 0x2bd20cec56b0b8e) (w 0x7740fe80450156 0x163c21686a70cea 0x14bc4978af91342 0x2382274c2d904de)) (q (w 0x1c8c15082850366 0x13a64bd84e88a4b 0x256a292c26f0a4a 0x14d6497858f0856) (w 0xbfc233817d01f2 0x18a401685250c22 0x9bc12689850c12 0x6742e389cd0ad6))) (q (q (w 0x11405340f9816a 0x1a0c00281c2814f 0x17540ee86710cda 0x10b405381fd03fe) (w 0x9bc180890f0e6a 0x171c4e6856b0d66 0x12b458382db05b2 0x67458382fa833b)) (q (w 0x9bc07c84f3130a 0x271207cc5c7016a 0x3e4388875b0542 0x13a207cc0b5005a) (w 0x15ac3b884f304de 0xf420cec5c7139a 0x1ae41dc86971352 0x14bc2f786fb05be))))))) (q (q (q (q (q (q (w 0x15742b284670a6a 0xbec0be81810312 0xb43d8860f0c22 0x9bc279898507ea) (w 0x26140ce85c7139a 0x6762e386090c52 0x1cd44ed842d1021 0x171c4e6856b121e)) (q (w 0x2a7a274c2db05b2 0x26a44e483d10772 0x163c2c686970bde 0x9bc02c863104c2) (w 0x772130c5c7139a 0x7fc2ea81c31252 0x15a44ba826103fa 0xb6416d84e905ea))) (q (q (w 0x13cc1fa84ad04de 0x17544ef41c38ad6 0x4d454f898b0222 0x15940c4818104de) (w 0x14d42f789c915e2 0x184417d817d08ce 0x26140e187b10c1e 0x9bc0ce83f509e6)) (q (w 0x2d43048629005a 0x46207cc0f90b8e 0x3e40eb405d80ba 0x67615088e881f3) (w 0x171c35983c70c21 0x1d7458287c30e06 0x21620e1c1e30e4e 0x125431784b7079e)))) (q (q (q (w 0x28bc2f8842d0cd6 0x1c0c1ff89ce83af 0x183a130c7a70f86 0x10cc21682610d3e) (w 0x276c48789ef112e 0x1d743d381c303c6 0x3e605a85c701f2 0x163c25a836f0d0d)) (q (w 0x1a1a0e1c5ad12ca 0x70e0e185310a66 0x1d12130c2c70eed 0x2c1417d8261122e) (w 0x1d7c3f9826f0e52 0x44c0fe43c781f2 0xf464d0858f03ba 0x26d42c643ff8a66))) (q (q (w 0x1fa424f83550226 0x25a4339877707fe 0x1f1c38389db0602 0xb64279826f0fde) (w 0x10bc4e743ff85b6 0x18d41848951133e 0xa740ea81f9036e 0xfd406d811501ee)) (q (w 0xc264b482db05a2 0x6f42998a7103f1 0x25ec18482cf09d3 0x25a4339897505ae) (w 0x132402c864f0caa 0xfd427982d105ea 0xc2616d82d904de 0x262408a8007008d))))) (q (q (q (q (w 0xfd43e3870701b6 0x13cc4e08588800f 0x283434986d68a4b 0x25b44bb81bb03a2) (w 0x1c3a285250a42 0xc243f4849f09ee 0xbd44ba84c900b2 0xb6416d878d07fe)) (q (w 0x1eac38382d105ae 0x13cc13787ef0f8e 0x6dc4ef400787ea 0x15944df8ae1026a) (w 0xfd40e1860f0c22 0x6240c0818505f6 0x6de279826f05fe 0x163c4df822f048d))) (q (q (w 0x13cc1aa81130222 0x19cc3bb83ff87ea 0x6040c282fb0d72 0x1c13782ff0312) (w 0x1d7c38387ab0f8e 0x44411781fe8a4b 0x184c1b986590d0e 0x15942c4860f0b1a)) (q (w 0xbec17f81850a4a 0x13cc1e383f5000e 0x1eac3e387f304de 0x1e05a80f90ebe) (w 0x26fa05ac5af1299 0x3e630786110aca 0x2d62e785d10169 0x1d3a117c6ab0f11)))) (q (q (q (w 0x1c4c1518285012a 0xa9455443c783de 0x14c62b587128a4b 0x8641528a4f0e5d) (w 0x14c600385310ad6 0x204429ac26313b1 0x10b439a86dd0eca 0x261416d82d9121e)) (q (w 0x151e2e389cd0ad6 0x173e0f7829f14f5 0x6244e745478a8e 0x151c29846558602) (w 0x9c417f4547800e 0x262c469466b8312 0x28443b9466d82d2 0x7bc14f82890e9e))) (q (q (w 0x35c4ac856b000e 0x15742b2866b0cda 0x151c49089cd0c1e 0x14c41fa85c7130a) (w 0x1c9441387228a63 0x215c10587e68a8f 0x8643a187750592 0x82e2988007053e)) (q (w 0x1c62298c2a51081 0x171c30782fb0482 0x1a0c0b4898e8abb 0x17c425a842d079e) (w 0x14943944671945e 0x266a343c0070416 0x193c24d86b513be 0x28c2668a970ca6)))))) (q (q (q (q (q (w 0x290c14b80a103aa 0x1f1c3d587071276 0x23fc3f785610e12 0x2b1c47f87ef09ce) (w 0xb5c16c82db0f1a 0x126e1fa81ef05a2 0x13360c280db0229 0x29ac14189270fd1)) (q (w 0x13343a2865901ae 0x7bc520829b01ee 0x754233829f07ea 0x184c46a860b0662) (w 0x126c2b084e712b2 0x1c10587f30d0e 0x1fbc23388868537 0x184c2ad84da8cb3))) (q (q (w 0x79c3f7802d0cb2 0x1a1c24d829b0fde 0x1e003820b0fe6 0x3e2105c99f10b9) (w 0x82a07cc61102d2 0x774013420b8b5e 0x522001c05b0006 0x61c180402786f6)) (q (w 0x16341b983a680b7 0x9bc2b081498b12 0xb6c16c864d0d52 0xa1214dc71b0da2) (w 0x10621bdc5eb15ca 0xf5a20cc3b9085e 0x10643808435004e 0x1ad4105899b0c1a)))) (q (q (q (w 0xc1aa40278ca6 0x191433981870536 0x1b4416c8a5d0602 0x1c44279826f0e36) (w 0x13c08480a08007 0xf5e16387128537 0x40414c40038006 0x3ac0d483650276)) (q (w 0xadc04a8933050a 0x177451582a114e6 0xb440038003012b 0x67438a4003827e) (w 0xc16b82d10277 0x237c14f837a8007 0xc1bdc2d705a2 0x13cc0fe4003800e))) (q (q (w 0x11402486d904de 0x7f6273822e8093 0x148418080af0b1d 0x115c13784f30c0a) (w 0x177438d870f0e22 0x106648b8094845f 0xb44003802d045e 0x8be00182db05b2)) (q (w 0xae403589731595 0x13b4396875908ae 0x8ba24dc5dd09e6 0x2ac4d8422f8092) (w 0x1c8c0de81f903fe 0x11e4389836d0aaa 0x1814290893d0b1e 0x1c3c388845714ae))))) (q (w 0x287427444db8bba 0x19cc34282cf09d3 0xb6416b89690ca6 0x136a167c2f305b6) (w 0xbcc16882db0832 0x191622b872e89b7 0xb424d84db045d 0x8be00182d1000e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,594249606605695851314695872536),(3,1135039056016490581),(5,14794586003383372529668),(8,56523702268096275570393232),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(17,1582216129874555527191914881294342),(19,778596043165629186023949755712543211682513451603747536902),(22,123153826103381),(23,66498742336053757865033769),(25,40046725754857339724225092362263052312),(26,1026937276964839561),(33,3286111874179291240596150509764612),(35,2877899257575767162896),(36,11275214855),(37,2670663),(38,95668116070537),(45,32988570296337),(46,653658938586595961818792984580),(47,62870636635070970534658181),(51,1031425481550143621),(53,1139548160047816861),(54,8892159398779179745414),(56,756688309946753156),(71,14942214005766452543494),(74,1139515171880009881),(78,23576599340355015929888777),(79,999920078253678749),(80,95668115996806),(83,23575750731575332442406921),(87,200569862114963179866100531206),(88,8117486213078185050244),(90,2576173065971220881105149608820756),(91,8560118005452542083217),(92,941344691298836612),(93,105015240040582),(95,9445818464107210014865),(99,4501537032622733189139),(101,508939745993400345),(104,1035916984737120284),(105,170159296078386367733228142054230097788934),(106,7010605007461678219411),(111,102814874542227),(113,990910679572750483),(124,172883715516376593685735946852204982435846),(125,152834129715218),(135,140203236565145),(137,1724205386172506985245828880474121),(142,16980598910),(143,55616823408919120069165201),(145,118761551372441),(149,66498742336049359281422377),(150,1153061708514549982),(154,14462598659850205601798),(156,14698373267),(157,104466087362584),(158,66498963696978244198965388),(160,1013431976647418013),(164,12396720984770830794768),(174,1040433779644858426),(176,235232183214953826463495880710),(178,8404504247171742905464286788575477208127102828548),(180,427890345192398868),(181,596756922371390669638341820550),(182,9224214298506116071558),(183,1004400035360940166),(185,9224353924389289558162),(186,139653010940059),(187,12349391007),(193,3246811620502199762961),(200,954856040809250900),(206,1556633),(214,1126004372997955734),(219,1416266119769092455167698195510490852487274502),(221,129757943210147),(223,31435797948646747076239365),(225,1416266120599859959965746555066109881970139164),(227,8523427179288354660498),(231,69827176489007),(235,766339071902967966393159608401184625525907710262701719577),(236,21103969166862766840788487063252180998),(238,1324114368627269666),(241,131949784858685),(246,9224407969235226394774),(253,1416238890532523726983927609259752432399876102),(254,102262165545018),(256,563012080996155421),(257,170156138857637947955548996046882584379398),(258,66498742336053757327933473),(261,172883881061334451025454368448056469356550),(266,66498742336053757865033852),(268,69827377668125),(269,481942341511651369),(275,990910679573217413),(279,4868241345230664062266184286330904),(282,626464157809086171234812854284),(289,92366560436264),(291,428040169908453686513220752671213763190125434397393514205615600304134),(293,137454121869459),(294,131956697014313),(295,633902075796053851399440351440),(296,1139543212245663908),(304,138546787098653),(305,20771479569277307081933195874920546310),(316,116559575195732),(318,563017031214399533),(319,1801471740208234514),(328,139646432944187),(333,11678179472),(340,2048768509300306193827614299308036),(342,828751400736751644),(343,1031415035249967148),(344,396363501889232916),(345,563012082002927676),(354,68725181472797),(359,1416266118938142416113576736302618558326767622),(366,572022031445876783),(367,564532698138107373520033136656),(373,1148522920890466438),(385,89070441619484),(387,531485236149411907),(388,11602052046340930365820810089029210694828320563206),(390,887298196832829572),(391,109412279795844),(392,950348591616016516),(393,1022406185653944452),(396,1031425480810922012),(397,1459212463857246212),(398,1459221259950268420),(406,1053968221517553861),(407,1026937276964839556),(409,866596415396075995577409290270),(420,89070979162136),(421,125909315944527),(426,88859885123836129285840904),(427,14942340130748496445506),(428,140204578537635),(429,923326993851793540),(431,1135036313747824852),(432,1013405584475791494),(433,1013405584475758726),(434,986377388634980484),(435,1058434982672908420),(437,128657491853447),(442,62126568210473),(445,1139503622980624408),(447,1134996176539451420),(448,4848067892790204226146120817295494),(454,6899911038818682273926),(457,11342741652),(460,8523472958),(462,1139543212245655721),(463,101165875511440),(464,1148519071391883408),(465,140200551514246),(467,184723389906960),(469,8634076144374293643396),(483,104464946397208),(488,220007241523841619108222524168005961019407564642959385),(491,83566977589272),(492,8560320693827207323812),(499,68010194857571808651174024),(511,544714713061884314400226110516652917144601783610264525073330281785554036676755462),(519,102265924067386),(521,1148541614534860998),(522,10404391516031340994578),(523,10404346509174138716187),(524,139100973129881),(525,1153061707172241598),(528,995382389537726610),(536,68725584134173),(541,262471399174598936929398964252),(542,1153061707440685216),(559,14899937427),(560,140754468946125),(561,1085464828318040198),(562,9298154428528259072029),(564,13503584176538450182190),(572,1053962173263577112),(573,1144037465621479582),(589,626465668966360755496542871580),(590,11141324950),(594,8117490718327281189009),(597,1053968771944571042),(600,1927046815486374483271816646361094),(612,470448650246597637117340491784),(614,396363498399146006),(615,35667149065323534627446819),(616,6161744005855139651654),(617,72544183235001126378045552),(619,9408924972660920434854),(622,76473782543654718807965900),(624,1080990369708310633),(626,486445391383207977),(628,727942899091585372200188092457),(636,842259452048605331),(657,138546787000361),(658,761192458188931157),(659,887291046114533458),(661,6088155213235491242012),(664,15100879001),(666,170159960631519699615196740596903419453446),(668,1157565308879208560),(675,8781411370992501817368),(686,38388006990250544829267974),(687,32039854998555396720312336),(692,48380659310599),(693,69827377897517),(694,13503521126143666995246),(695,59380540940324),(701,1139541013222342768),(702,1080995317913796782),(703,1144046262788374702),(704,137454725947602),(718,140204712927385),(721,9445818464106471358633),(724,75565981279679744934830142),(725,34088887361577),(729,698223874893051050564908204060),(737,127005942423702),(740,68726658211900),(743,11342422077),(746,468400752277348360),(756,1153060609002897637),(764,14295695517),(765,837727260957450298),(773,38387933203288546393972774),(777,69826371108926),(778,396363501016604692),(791,486447590608248900),(792,1643068319513201681459426290114566),(793,14499438098204019703812),(794,14647012050793696116740),(795,415961757322706005379592093700),(796,14610172612439680614406),(797,14794766178158820032578),(798,3318039),(799,19608344260406572436205103977051848710),(800,15089787958356128956422),(802,1139534415614279708),(804,3219725),(805,3350797),(806,14351918195407746891782),(807,14462598659850004201478),(808,1153060607928787101),(809,14794640053176776130566),(810,172881056492390895521514960152472919941126),(811,17047486617),(813,3252503),(814,125906430697496),(815,12349415587),(816,3219739),(818,62129386938416),(821,62126567923729),(822,17614197990965621690593832150610640912),(823,1062976521022226596),(824,11419342034124386306888180075801627697151459475481),(825,3252519),(826,3350823),(827,3219755),(828,15704875175),(829,2271823009066154195719340926566406),(830,11252991316006586122306),(831,3219781),(832,3219821),(833,14499618272979467206722),(835,9298239946887090839576),(840,89070240825423),(841,1126004372997906579),(842,3252551),(843,3252549),(844,89070240825388),(845,14295531677),(846,14352044320389790793794),(848,14610298737421724516418),(849,8892393614000101294220),(850,1053966022695624867),(851,15053020595190753755202),(856,76473782453516197887279152),(857,68727664713757),(859,756693807639068712),(860,14610172612439882014726),(861,1144003375592931454),(863,1053967671761666148),(864,2271899778577775274351287710793772),(866,729668911339962396),(869,1035916984536039526),(870,954852191243370580),(871,729666712316706840),(873,1085496718383702182),(875,1134996176338190460),(879,123156175143044),(881,15369732309),(883,1053962173800874068),(884,1144042962843959422),(885,119688268314298360822988829),(886,9408974522701309378684),(887,17114292394),(888,102815747006621),(890,137454725931218),(894,1144053408405110812),(910,1139532215987372060),(922,68727060914236),(924,9408924976504311513222),(935,90719507546152),(937,9408979025752724644060),(947,1130524467246309524),(949,62126433837088),(958,125908847075538),(960,9408870918462288740436),(968,1157565307067269232),(969,125359359328361),(970,12482748445),(972,12483526717),(974,1125988977083465860),(976,1053962173263609884),(978,1053962173263855674),(980,9335183028513393541144),(982,34088820252713),(984,62126568054816),(986,972891882010476553),(988,137454323122339),(990,1085494519158571117),(992,9445881522747860492493),(994,8523427205130031890566),(996,1053968771273293926),(998,8634058123378244501636),(1014,1153060607123480733),(1020,62126568210477),(1021,1031445275444158674),(1022,14295695513),(1023,1053962173263945860),(1024,837765198806908986),(1025,68726724984891),(1026,9445872513899808170197),(1027,1393944954803470532306562123364968728857985028),(1028,1343509),(1029,738640922329915474),(1030,128657894621388),(1031,77380144799411771899379857),(1032,32039854976019804249636880),(1033,16779067605),(1034,14295867549),(1035,8892344072204706979976),(1036,122060287942854),(1037,8634089657919538003996),(1038,1139548160517644445),(1039,122060287942806),(1040,32988570296345),(1041,270240719405555737),(1042,628946083992408995423637078056),(1044,139103389237435),(1045,14295695507),(1046,118761551610006),(1047,1139534415078768788),(1048,1153060609606721693),(1049,8302007727800892760212),(1050,508967238012543021),(1051,2150158270771006118235229424582662),(1052,1004422574141300882),(1053,137454725775523),(1054,16175161575),(1055,954858789118541908),(1057,1062975421309100196),(1058,12349284499),(1059,1062975421309165732),(1060,140200283259030),(1061,70125667260751747770007684),(1062,56631627382820),(1063,9297920212206147895420),(1064,1044961022799683748),(1065,68725651243067),(1066,563017030409093165),(1067,572025878931275821),(1069,1153061709319864540),(1070,2576170576490284032236265043787782),(1071,1153060609606656197),(1072,1139543212379906217),(1073,1062977070912282820),(1074,8560320675682312282248),(1075,138001259675772),(1076,72846340749790159054356616),(1077,1139539363619381461),(1078,9445818456959310102681),(1079,9445872508951267090585),(1080,553993337607725076),(1081,32988369068064),(1082,6044306632224107511002792215199756),(1083,1153061707440439446),(1084,1153061709118447806),(1085,1148557009979449534),(1086,15033409597),(1087,16913268797),(1088,1135009369000747053),(1089,137451504263338),(1090,15369314452),(1092,1507365),(1093,123709353918621),(1094,959382182505381981),(1095,137451504132253),(1096,1157564206683127892),(1097,1927046815485784187461457940652038),(1098,9372072021308731138235),(1099,69827377856572),(1100,130857454854370),(1101,120960776315076),(1102,386269332112014665571836854288),(1103,127008492945558),(1104,69826572050464),(1105,1085496718383685828),(1106,83571272818712),(1107,990912329042010308),(1108,10805035068),(1109,77380587593335932066791632),(1110,77380587593335931865268429),(1111,9445746396616426455248),(1112,127008962683044),(1113,8449599696438547857613),(1114,563017031214735420),(1115,311984466277949301900057903110),(1116,1148557009979580636),(1117,121506639339669),(1118,633898146455031147736273125552),(1119,4612172464368527048740),(1120,15504023718),(1121,14765695124),(1122,12349391001),(1123,139104999932013),(1124,6789149465043917807636),(1125,1044961022799282309),(1126,140754468700286),(1127,128657491853356),(1128,396332711805108244),(1129,144294679174493007316924108101138809782288),(1131,3837138964855463813125),(1132,104465954054307),(1133,137454457340067),(1134,8707903660214080315556),(1135,12752068761),(1137,9335115478367811109028),(1138,4645231397704560300127142099263508),(1139,1085498367583994022),(1140,12752191641),(1141,62126433869856),(1142,31435797948646748888268820),(1143,137454457495762),(1144,1013411082503659560),(1145,486445941273698372),(1146,1787984032748314628),(1147,9335178522162503671909),(1148,1085497268072390820),(1149,1384612),(1150,70124745022643748983726216),(1152,15503704233),(1153,8117409653533988520083),(1154,6788870228124199362596),(1155,1253415),(1156,12349284415),(1157,16040419490),(1158,1148550411634647238),(1159,69827377725500),(1160,132506520928461),(1161,1080989263283986477),(1162,4612100397977322422332),(1163,1286297),(1164,972878685320454280),(1165,127558852591779),(1166,140203505000658),(1167,1139539913710534820),(1168,572025880072405054),(1169,139103993389266),(1170,3837377677628765667349),(1173,193132549993065123368197554182),(1174,1071983720276738214),(1175,69827377856604),(1176,1071986469458567338),(1177,12752191623),(1178,122060287819929),(1179,1148555359906701502),(1180,1556615),(1181,12752191647),(1182,130307900031163),(1183,1212453),(1184,1153061708514468060),(1185,8301863583471933505684),(1186,140203706269883),(1187,9445881507354093748384),(1189,12349317267),(1191,141304359002224),(1192,414379549934166035),(1193,9335119983066211024996),(1194,9335119983066211024940),(1195,137453047685283),(1196,572024230469492798),(1198,277332120513269112250800029745),(1199,68723637854249),(1200,123155771564057),(1201,1080995318115123374),(1202,3984965149814423920681),(1203,1148519071727353990),(1204,14610393306415822405638),(1205,48380189507591),(1206,129757876101284),(1207,954832945628536873),(1208,69822948024345),(1209,139103993372892),(1210,3247009785483343634437),(1211,129757876101325),(1212,16779067611),(1214,68723637878829),(1216,2576118583008154340842962262556678),(1217,1053962173263708200),(1218,69827176611919),(1219,572024230804463647),(1220,136127570000526968320373729493003760877572),(1221,427891998285537300),(1222,141304223744112),(1223,215510655123486),(1224,32989308641321),(1225,132506990715043),(1226,141304223629391),(1227,32989308510233),(1228,48384216424468),(1229,12913148741945502449684),(1230,15033770012),(1231,396363501956341780),(1232,486445941138989091),(1233,396339308874858513),(1234,1416263397510136748298192636242683125653700614),(1235,121504424476732),(1237,69822948155433),(1238,31434358922440823045038101),(1239,89070979162196),(1240,279807093712890604409082593296),(1241,119989724978912830534524936),(1243,743151116342337574),(1244,77380144799411771899748512),(1245,1139543212379906244),(1246,9445872513900143747292),(1247,235235206968407448680176680966),(1249,1135035763589218428),(1251,72846488526429473927102612),(1252,50583441154115),(1253,990909030103941189),(1255,2576128490155799620174094440464390),(1256,123156175167516),(1257,1157550457016418404),(1258,414381199403425860),(1259,32644834507274265884655636),(1260,32988570263569),(1261,32988100501521),(1263,118780098020886115820675078),(1265,1013428677710069917),(1266,130857454854307),(1267,132507124949155),(1268,1026922978011357242),(1269,140204578537530),(1270,499956736397221924),(1271,69823015280681),(1272,68726657876013),(1273,139103322153108),(1274,837738257751842874),(1275,1144041311428747427),(1276,1148555360108134625),(1277,725127920196173844),(1278,508966138500227081),(1279,14899912902),(1280,1148541614534836422),(1281,30830486299435568262791184),(1282,7969754636151153696904),(1283,4612172457770585071636),(1284,15369437347),(1285,1017918530891579555),(1286,138002401026172),(1287,8117553783565471350924),(1289,7969822190145161576581),(1290,32644723642140245988032553),(1291,1153061707440677054),(1292,8560118009301034107033),(1293,1148522371134759059),(1295,21103969179244888091607775611196112962),(1296,66498890031626627358703748),(1297,125351909687345),(1298,126451421331505),(1299,116555816534065),(1300,69827377799213),(1301,139100973129882),(1302,4612082381929343852569),(1303,563017030409297997),(1304,1144007225158811774),(1305,12349243429),(1306,140200082006185),(1307,9297987768400789602332),(1308,1507463),(1309,950352441181880454),(1310,140754603065531),(1311,76167935017932727750336536),(1314,508967238280421393),(1315,101166412406917),(1316,18777434729220976048623797677704028166),(1317,8892375602349766549640),(1318,9298244510967307911292),(1319,12349317273),(1320,69827377725469),(1321,8117288054694178070661),(1322,76170960630786924215509116),(1323,120409275457693),(1324,8892389116999154548900),(1325,129205166956698),(1327,1153060609002922204),(1328,15369265300),(1329,1153060607928541310),(1330,14496768148),(1331,1026937274548166740),(1332,3246910701343672049684),(1334,15905824827),(1335,9334894775592891392134),(1337,1253524),(1338,2535494342074613072402299276730374),(1340,1876137),(1341,101163458863144),(1342,1013431976714698912),(1343,1745049),(1344,101165606207528),(1345,125909115117714),(1346,8486331028607679537299),(1347,123156645060754),(1348,563012082607030332),(1349,61662116607793867349082236),(1350,24741763350557),(1351,12349399203),(1352,8892362086604223414470),(1353,563006585048506409),(1354,102258474098729),(1356,9335070417628565831826),(1357,860290343769342086),(1358,7969822188495894110344),(1360,1582216129874555527190265345392644),(1361,9261296970277437530260),(1362,34087880695837),(1363,1035953819450753126),(1364,6789163011583303925845),(1365,9335137999113987948588),(1366,76473450488741795987030100),(1367,4564077006535420583622004303790214),(1368,138550947848236),(1369,1139537713412137123),(1370,9482770507296189186266),(1371,12415500328),(1372,1008907482473635972),(1373,101166076862611),(1374,8264970097524141662340),(1375,1008907482943357074),(1376,1031443076219043974),(1377,125906430664837),(1378,1787975236655292420),(1379,138550881255464),(1380,140754468700347),(1382,35667370430758769427734575),(1383,761199056936648728),(1384,828755250706030616),(1385,982955826953593044878410194969),(1386,1139532766213791901),(1387,8892402629997059768496),(1388,1153060607592185900),(1389,1384596),(1390,1080952981548081264),(1391,1080956830375624816),(1393,14623090137582042198177559796225556496),(1395,563017029738209340),(1396,828753051413479464),(1397,123707407409300),(1398,9445872513899808170189),(1399,15101313171),(1401,752127528801697800),(1403,68010194704427980441092230),(1405,9445872502354197569597),(1406,76473192180283217255039004),(1407,77380587593328782019330072),(1408,5192923329040899391455091559301272),(1409,5132006766821482423444184656478241),(1410,1253439),(1411,8389107736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478410,get4 s2478410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8bc38a89170e61 0x238a001c00305ae 0x1a4c0f38895038e 0x1c942a3872308ae) (w 0x1a0e3c5dd0e1e 0x1c4a001c00306f6 0xf5c117c2fb04d6 0xa84574828486f7)) (q (w 0x1fe417d826f07af 0x1a6400b8a6e89b7 0xa84539884501d6 0x1c26d82c7027e) (w 0x1c421bdc00306f6 0x25e423c465989e6 0x1c8c0358973093e 0x2bc39289870386))) (q (q (w 0x16242c785610aca 0x1b442f586050a42 0xbfc387871b0e2e 0x1c4422b826f05f6) (w 0x70e2ee802d0e1e 0x1a1613789170e59 0x10841ae836909b9 0x6a450482bb02e6)) (q (w 0x211417280eb0d8a 0xa8404a8a73050a 0xc0e185dd122e 0xa1a04ac37b000e) (w 0x2932210c29f15a2 0x113c43544dd8a9e 0x1aae2eb88b88d3f 0xe82380c2a5148d)))) (q (q (q (w 0x169c30543a18546 0xbe0f7802e8b4f 0xaa21c6ca390719 0x29401142a98616) (w 0xc2e3138afe8047 0x18c2057c395015d 0x171c05a460b808a 0x80e1648202816b)) (q (w 0x2ac2011c0450045 0xe5430540458592 0x18c61ca8a488c17 0x70a101c25f0405) (w 0xdec38780030842 0x15fa0e1c583000e 0x151c39182e312e6 0x139c2768659038e))) (q (q (w 0x1c3c22b81c309be 0x1c016860906f6 0xc11741c38b06 0x70c38a82bf0b06) (w 0xbec0568160838f 0xaf4389416185fa 0x1b4416e861102c2 0x71c38a85d30e36)) (q (w 0x5862c180030386 0xdec3ca800309b5 0x121a0e1c58302c2 0x16f41d989830846) (w 0x1024050897300d6 0xb8c0c98457093e 0x1b6c3ad875905ca 0x139c276849b0e5a))))) (q (q (q (q (w 0xb42ee809509e6 0x70c0b08583000e 0x71e48b8798812b 0x160c001868505f6) (w 0xe04a81c302c2 0xa14422865f0a55 0xc15181ef122e 0x1b12001c1610386)) (q (w 0x1d3c141409581fa 0x5760ae878882c3 0x13e2001c5bf0005 0x16fc00341c3820e) (w 0x20244d1422f8b06 0xdcc318885d0366 0xc1c2c4858d03b2 0x199416c82db0ac2))) (q (q (w 0x13cc137800307ea 0x267c569896885bb 0x8ca183c9a307aa 0x1dcc18481bd0a66) (w 0x199416e87a30fca 0x17ac2c184e10092 0xadc109800304de 0x8bc2ee81ef05a2)) (q (w 0x4c00e879c86f7 0x295c03589730843 0x12416e874108ae 0x41c1bd83f5099a) (w 0x17740f680f7009e 0xb400181ef045e 0xb743c4437b85a2 0xb7616b837b0dc2)))) (q (q (q (w 0xc2418380c9008d 0x32c26681831332 0xb6c11785eb01b6 0x19940f7804905b2) (w 0x13cc137800307ea 0xd5433986b88193 0x231c1e841838992 0xb3c27483010c8a)) (q (w 0xb6416d80030bd6 0x25a4339822f0bba 0x182a184c26f0cca 0x24f42ab858f06da) (w 0x1cfc22b8605118e 0x24b21bdc5dd0b06 0x7440fc830f03aa 0x35c14581b30352))) (q (q (w 0x20a41db83c5060e 0x156c184837b093e 0x16432686a90292 0x12433280c90306) (w 0x177415b83f509e6 0xc13781ef045e 0xb6416d82d1005a 0x572183c2dd098e)) (q (w 0xc0440082cf03d6 0x4ac0be8195031a 0x164064873108ae 0x1dfc1fa84f30306) (w 0xb7426383070dc2 0xf2416882d905ae 0x9bc11785eb0216 0xa2a064c02d0006)))))) (q (q (q (q (q (w 0x2b5201ec91f007a 0x19cc1ff415d88d6 0x15943d187730d72 0x181429085890ac2) (w 0x13cc11785eb0bba 0x1ec40c48181030a 0xbec0f780490732 0xf24095826f0006)) (q (w 0x5f411785eb0216 0x2272095c0030f62 0x17442d3837303b6 0x14242c4858d0c26) (w 0x1d043d0856103b2 0x115c22984431392 0x9bc117812b0856 0x6040c284f3005a))) (q (q (w 0x1241cc87b10312 0x4ae00181ef07ea 0x159435c81131365 0x604137858f0b12) (w 0x74440541838006 0x248c39f86c5076e 0x5cc3d081b70446 0x114c221845f1392)) (q (w 0x11fc23e842b08ae 0x17ac2ee86010c0a 0x60c2908185045e 0x7bc024812b098e) (w 0xc1fa87b10732 0x4ae01684f30192 0xbc0c1c4570f31 0x1ec40be82fb0256)))) (q (q (q (w 0x42c1e4802d0192 0x16fc001826f045e 0xa7c33c82948193 0x23dc0e68a228257) (w 0x177414f8773050a 0x184c0b4820a836f 0x7b4168866b12b2 0x3243a8875b0ac2)) (q (w 0x15a4450822f0bba 0x3dc06d8999030a 0x76600183f5099a 0x9a0edc29f0531) (w 0x15a4450827105e6 0xfd406d8999030a 0x9e16d85bf0006 0x7ae07b82d103b5))) (q (q (w 0x76400183f5099a 0x10ac438895883db 0xbfc13581b7144a 0x61411781d903da) (w 0x6de00183f501b6 0x1d24290826b1049 0x126c0ecc4570c0a 0x7b62ee85830e5a)) (q (w 0x24cc01d80cf06cd 0x4ac14282870cbe 0x177415b8a2b053e 0x14740d784aa819f) (w 0x41c01d879c8257 0xa14143865f1266 0x7b401dc29f03b6 0x7b62ee860905a2))))) (q (q (q (q (w 0x1d6c39684e703b1 0x7662ee85830c12 0x34418180b512b1 0xa7c143865f01ae) (w 0x6dc0f6839903b2 0xc1fa802d0192 0x1d22068c22f0b7e 0x1d440138301058e)) (q (w 0x4a400181850192 0x33c11782d11456 0x133407b822f05a2 0x170a013c00307ea) (w 0x9ac3a481b7853e 0x133407b802705fe 0xc1fa80c9030a 0x62404e402781a2))) (q (q (w 0xfd408a811713ae 0x8d45508118813b 0xa2c0ad81b302fa 0x3dc04e80d701ba) (w 0x1ac1c7829d0eb2 0x9ac4c1867906da 0x18143a48521127a 0x1cb424d845714ae)) (q (w 0xadc1fa87510db2 0xb6c16c89010bba 0xc01680c905a2 0x9c068822f0b7e) (w 0xe6405a80f8813b 0xc2df83f50cd6 0x4cc0cd86b681f3 0x56c0aa86370072)))) (q (q (q (w 0x27920ecc17d0302 0x4cc2c486b709be 0x56c0aa85650072 0x9ac17f817d03b2) (w 0x36406e828b0e92 0x148444a80f901ae 0x1d3439684570c0a 0x3242c186090db2)) (q (w 0x34411785dd005a 0x16fc04e866b004e 0x266407c40d18006 0x3e600183f512d6) (w 0x3e40f6c0d715b5 0x9c04e80d101f3 0x1d8c3ca88ea804f 0x9c001818512e2))) (q (q (w 0x5f412182fe813b 0x1d2c22b82d7042a 0x17ac08583c90e5a 0xc01680c9045e) (w 0xe04e80270b7e 0x32616b840f0e61 0x9c04e800301f2 0x32c12183008007)) (q (w 0x3140234027830a 0x19d4364409d82c6 0x3e607e894281a3 0x1c8a0b1ca930e25) (w 0x1c3c0b1820b8cba 0xf1a0b1c5c70d66 0x17cc2ae853d05a2 0x171c38d86d10b7e))))))) (q (q (q (q (q (q (w 0x24ec036422f8e22 0x73401982d11266 0xce0b187110b7e 0xcc39188a5045d) (w 0x16fc343872902c6 0x58e4848aa48067 0x8d6359822f8eee 0x8be11a85c7045d)) (q (w 0x1cbc3a2890912bd 0x293c3a24235949e 0x8be11782348487 0x29ca11ac2cb04c1) (w 0xa565048b0706fe 0x213a167c5bf0a49 0xb3c3af42dd8396 0xc0e298875e859f))) (q (q (w 0xc0a167c6b3059d 0x28a43a443078b8e 0xb429883098eb2 0x384362437b8b7e) (w 0x73438081bb0512 0x225c39685210a06 0xb3c1bd8295149e 0x16fc0168687060e)) (q (w 0x8bc1818033045e 0xce2df802d0066 0x1c3c1058a290e25 0x1cba105c7290432) (w 0xb45148aeb01d2 0xa5a117c2190b7e 0xb4416d80a715e6 0x9944af887313de)))) (q (q (q (w 0x6cc3b882cf8592 0x1eec39f80e90506 0x8be1058219045e 0xb3c0d987bd112d) (w 0x293c39b87410e5e 0x1a1c10c822f052a 0x2a92117c20b0b7e 0x1ddc0de8265120a)) (q (w 0x2b0c36b429589e2 0xa5c07e81e9059f 0x1ddc55282d10532 0xc1c14a87e8860f) (w 0x82c11782430fde 0x16fc554875a8417 0x71405b838c845f 0x1b1427e81e713ee))) (q (q (w 0x3a407080eb0e5a 0x5ac034838c816f 0xc22121c40903ce 0x28e4121872d0cba) (w 0x25214ac609016e 0x6dc0b5806313ee 0xa22031c72d0812 0x1b3a04ac609016e)) (q (w 0xf6a0b5c0f301ce 0x16e42f285e7065a 0xdee16c8980860f 0x140403283291495) (w 0xca601f830c80cb 0x28403488fd0249 0xb94171846306c6 0x9b402d42e58546))))) (q (q (q (q (w 0xe360c78a0486c7 0x29621e3c5dd0c09 0x14ec4e743d18942 0x103e1138a2087ff) (w 0x126628584990995 0x1b7a250c5e70b79 0x12f2255c0f301ce 0x7ec2da44db8aa2)) (q (w 0x138614f85f883f7 0x1a9a274c5e50de9 0x10ea27cc5410a5a 0x225c48789f106fa) (w 0x149607b81da8a3b 0x243c1be840d12b9 0x1544262452d912e 0x145e28b82ba8a77))) (q (q (w 0x103a2a3c5611069 0x1ffa2b2c5bb094e 0x89e11383db063e 0xeaa025c04b099d) (w 0x24043a543ab88d6 0x1a0c4c78a1e899f 0x864394457f930a 0x229451f87128b4f)) (q (w 0x174658285c38e52 0x82e15080330415 0x1c8c3e888df0eb2 0x1c7a2e8c2d10ba2) (w 0x16fc3048657005a 0xa5614a822e8c63 0x82c01984cf045d 0x133e16b82d10542)))) (q (q (q (w 0x18c438a830b0e4d 0xc2e8863785ae 0x4ee20c813a8c8b 0x191232cc62710dd) (w 0x174416b82d10276 0x1c7c20c87828277 0xb4416b85d10276 0x5400686ce8277)) (q (w 0x170e2e187228ba3 0x2402322c5bf0ab9 0x1fbc27e840905ca 0xcc10c87090ebe) (w 0x16fc34382a10416 0x3f438086d685cb 0x1fbc3af81b713ee 0xa8410580330432))) (q (q (w 0x170c31882e50c12 0xc26184875e8cbb 0x90a14ac2a10529 0x1c243a287ef01d2) (w 0x16fc3438309052a 0xa84019820b0542 0x90e32e85c30c62 0x18c3a7819301f1)) (q (w 0x8bc05b80951472 0xc0c15086091452 0x18c4150820b0066 0x170c12185bf0d0e) (w 0x1142ae40338cba 0x1bec2df813b0486 0xce01987e90f76 0x156c12e85a30e21)))))) (q (q (q (q (q (w 0xaf430782fb1356 0xc2c38a87130ba6 0xc39386270b7e 0x116019813b0c62) (w 0x2a94031c5310eb9 0xc48b87430eea 0x25609d8631008a 0x184c2ad8aab0b41)) (q (w 0x21b4246844308ce 0xbec17e825d02fa 0x2de1d884090c4e 0x110c300854b119d) (w 0x1e5456c85dd08a6 0x189c00180b7057e 0x99405b40f9954a 0x152c57e40b785f6))) (q (q (w 0x180423086030327 0x2dc0e385dd045f 0x3e43138003122e 0x3e616383d6816f) (w 0x110c45e850711e1 0x5f443684090762 0x3e417d82fd04ba 0x3e605b86270542)) (q (w 0x3e448b85310e59 0x4ec3188095016e 0x2752019c0450066 0x14fc25a4045885a) (w 0x2562d6885d062e 0xcc09d8aa50ed9 0xec4283859e816f 0x2dc298875481f3)))) (q (q (q (w 0x2de019871f0c62 0x2dc39d89170e3d 0x264c1a440b78066 0x4ee0ff81b30516) (w 0x25dc0ad81d10105 0x6ec392834911f2 0x28c09d84df09d6 0x29c49585210856)) (q (w 0x21cc44b890f02fa 0x1c9c38d86d1016e 0x169c38787290006 0x4ee13282d905b6) (w 0x1c420e3c3210a75 0x2dc389813b14f2 0x1c6c36887290c8a 0x4ec00186368277))) (q (q (w 0x1c9c1ce86308487 0x4ee09d80b70006 0x1c4417d82650e25 0x1ca209dc2430276) (w 0x1ea43004243914a 0x90c2a786270c0e 0x2dc31887270276 0x3f4557413b8006)) (q (w 0x14c231884b041e 0x1bc40b838d10ca 0xa8c281840900ca 0xa563728682841f) (w 0x4ec05b820f0c61 0x260a181c5bf0d0e 0x12fc2a885490756 0xa7435b84a3034e))))) (q (q (q (q (w 0x1024396810501be 0x2612032c0650a02 0x82c03240df8b7e 0x2dc2df86870606) (w 0xb94168813b0c62 0x4ec26786310276 0x82c36c864480cb 0x4ec03285c701be)) (q (w 0x82c3af40658606 0x19609d830300ca 0x37e32c820f0e59 0x4c00e836b1095) (w 0x1bc4b9869314ae 0x1d7422b806b0a0a 0x177420480df0e86 0xb4416b80df0f16))) (q (q (w 0x2a74033801e8417 0x141403782a310ca 0x97406f87430eba 0x18c4204820b05f6) (w 0x19409d8003016e 0x18140ae857a80cf 0x17a206fc4570bba 0x18c40aec6270a02)) (q (w 0x15ea105c065016e 0x1e2c2ee860514ae 0x115c17d89ab05a2 0x82c3ba82650e86) (w 0x2dc03280030c62 0x574031406780ce 0x4ec00180b70c62 0xb4420c406380ca)))) (q (q (q (w 0x83e55287748417 0x18c0ae80670416 0x18c405b813b00ca 0xc107420b8006) (w 0x574105878b05ae 0x19400180b70c62 0x181a031c06300ce 0x1963138afb0306)) (q (w 0xaf43ba40678a9e 0x1d0c06f815d8f16 0x16fc01680670006 0x37c163877481bf) (w 0x16fc016800300ce 0x2ac4164888080cf 0x281a0c1c06701bf 0x128c41b88e50866))) (q (q (w 0x262c34c81cf0ace 0x3bc3b989a302d2 0xa2c47c80d701ca 0x1d9436e872f000e) (w 0xfd4308860f0ed2 0x19c3bb85c70b7e 0x115405980828417 0xbfc0be815502a6)) (q (w 0x167c34c825d0266 0x156c0e883190502 0x1cbc0c1860f0416 0xb41d887770b8e) (w 0x19c00385010376 0xc84467420b8b7e 0x83e28083d1098a 0x16dc2f28911119d)))))))) (q (q (q (q (q (q (q (w 0x83c0e886990d26 0x6ec10582d114ae 0x1c280872f0306 0x27a105c5bf00ce) (w 0x295c168861108ce 0x15242f888cf0856 0x171c10585210aa2 0x19c00387770e5e)) (q (w 0x283204fc1830b7e 0x54a105c5b71222 0x2841b0859f0166 0xaec44782531216) (w 0x74436b81330d26 0x1c240dd837f0516 0x82c28083b10e8a 0x55429384c0841f))) (q (q (w 0x8941b084a30392 0xaec16882530b52 0x1524222813714ae 0x1404105820f09ba) (w 0xb24105c7450e12 0xfd40168183013e 0x8d42df8067000e 0x29e43af409f80ce)) (q (w 0x29ec1648ab68307 0x19e033809f0306 0x12c204fc3b115ad 0x171c4c289a302d2) (w 0x24840e785bf07ea 0x2bda0c1c5bf0b8e 0x39406a420f84a6 0x1254249857e81ab)))) (q (q (q (w 0xb6c16c8ae285cb 0x12d2181c3f51346 0x11415484b9100e 0x25a40d186348613) (w 0x7e41e680590b6a 0xc24179830303fe 0x171c51784f1037e 0x102185c3f50b7e)) (q (w 0x31a020c0550646 0xc16d830305ca 0x1562df85c7145e 0x7403e86f11535) (w 0x296c15d82b50bce 0xa2c0e980170352 0x5b4029833e85cb 0x233c19780710bca))) (q (q (w 0x115424181950902 0xb940ac8153088a 0x7bc01683c90216 0xb962df80670592) (w 0x1f418cc29b0539 0xad400e8679043e 0x39434c8a5b14ae 0x1dca190c2e50592)) (q (w 0x183c0c1855b13ce 0x171c19082d10647 0x1a642df80d70dba 0xc8617282c901ca) (w 0x60c2ad88e70ee5 0x6a415a82d10c1e 0x171c2df81ab034e 0x2bda197c2c90dba))))) (q (q (q (q (w 0xad400e821f08aa 0xcfe52d801714ae 0x55c22284550039 0x1dcc2538a0b06c2) (w 0xc8419f82d10306 0x1a6400b8a5b065e 0xb417280d701ca 0x60e16486dd0b7e)) (q (w 0xb9607780390515 0x6540b685e5119d 0x5640a9844508aa 0x60c00680ef05ca) (w 0x60e16485bf005a 0x82410383ad0b3d 0x242c2f282ad119e 0x81e0e282b50572))) (q (q (w 0xab2190c27701f1 0x55405d859f0412 0xc840418455075a 0x81c168860f0ab6) (w 0x7143a780150272 0x81e3a485bf0726 0x3943a78ab70509 0x60c2e3802d040e)) (q (w 0x81e16485bf000e 0x296c0b680150d31 0x11540ca88cf0bca 0x8260ac8153088a) (w 0x55c2228455119d 0x183c2ad80f90176 0x5c52d833f05a2 0x81c10480e50d32)))) (q (q (q (w 0x60c3a485c7005a 0x3e616485bf000e 0x3bc103c1cb0725 0x1c0c1874901f2) (w 0x145a07cc5bf0592 0xcbc3a741838bca 0x87c12b85b70362 0x5c19f836102da)) (q (w 0x82406b80e50d32 0x16fc01681950592 0x5b4077815882db 0x60c2ac838f02ae) (w 0x3e4290892f0856 0x3e62df800700ce 0x270c52d81c306cd 0x20c0ca8155088a))) (q (q (w 0x5b638485bf005a 0xb440e981a90569 0x5540be82ff0516 0x7bc132816d08aa) (w 0x1ddc03385bf005a 0x5b456d875e82db 0x183c4f6813482db 0x102c168868305fe)) (q (w 0x1f1c2df89c314aa 0xc620e1c7070f56 0x7541bf82b5043e 0x6f4278826503f2) (w 0x8263bb80670fd2 0x183c30889ed0cd9 0x70c03e820905a2 0x268c10d88ed062e)))))) (q (q (q (q (q (w 0x1fa42788265037a 0x35c05a877700ce 0xfd42df87ab0f8e 0x70e07c837f14b6) (w 0x1d7c0e28ac70509 0x3e40b6837f0386 0x654545416d85ca 0x54e0ac815308aa)) (q (w 0x270c15d8445041d 0x224a0acc709141a 0x5f41b0811b047a 0x5a40ac845502ae) (w 0x296c19f82d10c22 0x54c06b837f016a 0x1eac383870902da 0xfd401680f90f8e))) (q (q (w 0x138c33840f98b7e 0x14844f287730926 0x156c407851f0b32 0xb44490860f08ce) (w 0x20c11184a9056e 0x1d944c2802d0d32 0x14242df83f50b8e 0x88444140838bca)) (q (w 0x20c00680790142 0xb243b888cf0bca 0xf9c14e407980ce 0xa2c0e281a700e2) (w 0x1a642df802d0216 0x1a6400882e30592 0xeb41c4807d00fe 0xb40a8814d00f2)))) (q (q (q (w 0x4cc09881370b7e 0x6cc2b740118592 0x1b0c11e8a0b0ada 0x10b40ad868306c2) (w 0x147c290892f0856 0xadc168860f0ab6 0x261400b82230952 0x14242df85c7145e)) (q (w 0x173c3a440718bca 0x11424b84b30616 0x26144b489cf0c6a 0x1dc451787650dba) (w 0x17c44a880670592 0x171c2df83f50856 0x19b412e89ac808b 0x12cc03089ed0182))) (q (q (w 0x1b744c284f10612 0x843b88a2f0eca 0x171c30789210146 0x17a030c5bf07ea) (w 0x114030874908c6 0xed421589510be2 0xd84050815b0146 0xfd401682b70442)) (q (w 0xb242e380670b7e 0x8400685e50a12 0x3417183608043 0x1dc403886990042) (w 0xc016876500ce 0x4c400882c90266 0x18405040458b7e 0xa2c3a782e30762))))) (q (q (q (q (w 0x56c21589510be2 0x3401082d1008a 0xc28480710d32 0x4c42df83f5005a) (w 0x1dc43b285c70266 0x8600880670592 0xf3c2da84af0be1 0x2494005830904fe)) (q (w 0xa7407b811501b2 0x1d3c0d384f1037e 0xb24153828b0366 0xfd42e38a2f130a) (w 0xd84171819b0b7e 0x4cc2df802d002e 0xb243b887650dba 0x1322005c17d00ce))) (q (q (w 0x15bc1bd40418082 0xe4402c85211342 0x6cc01f81f903fe 0x13c436e82f30082) (w 0x14842b781d68083 0xfd40d9803f0722 0x183c17f828b09e2 0x261400187490082)) (q (w 0x19c16487710eca 0x81c2df83f50b8e 0x5f42df802d075a 0x1a64006836105c6) (w 0x233c22a815b0016 0x4dc01680110042 0x2e16485bf0266 0xeec4a8842d00a9)))) (q (q (q (w 0x261417a8303022a 0xc8c2df83f50b8e 0x171c3b887650dba 0x462df80670592) (w 0x1d3c010c29f00d9 0x1a6400b80110e92 0xb2400580d701de 0x31a005c1330262)) (q (w 0x18d408a84930776 0x16fc1fa89df06f6 0xb6c16c864f12d2 0x16d41dc88368023) (w 0x125c4d081a30a7e 0xb6417a80950022 0x7e410d81bf05b6 0x13c40de81ff00b2))) (q (q (w 0x4613285bf07ea 0x91c30789ed137d 0x26b417f80b50302 0x6f40ff80590022) (w 0x16fc1fa84f104ca 0xb7414f8a368023 0x1fa43bb80110ebe 0x2c3e387ab0e0e)) (q (w 0x1c03380f90266 0xb24397400b8b7e 0x2e00587450083 0x8941c7801715ed) (w 0xaec0c182530aae 0x115c1e385dd1456 0x23ea022c6510c4e 0x1d74022813315be))))))) (q (q (q (q (q (q (w 0x1e9c38187750022 0x194431389950fce 0x19c2df802d0006 0x8ba008c00b0bd6) (w 0x177400887430c4e 0x16fc01680030016 0x1e92008c0df0017 0x176c2a98955057a)) (q (w 0x189c301860714be 0xc008815d08ae 0x1e6400585bf005a 0x4611a800b8016) (w 0x2c02022cac70531 0x110c55540558c4e 0x1dd431386030c02 0xb1c00887950bba))) (q (q (w 0x16fc01680030016 0x1dd4439875c8017 0x51421586030c4e 0xbf41688a2b0252) (w 0xb4001818501b6 0x462ee800b0b7e 0xadc4a982131429 0xb44290893d14ae)) (q (w 0x99422b82fb078e 0x17743ba875d0e86 0x1542a7860080c3 0x42c00880610c4e) (w 0x16fc01680030792 0x64a008c5dd0016 0x180430184610ca2 0x1d2a02ac6270bba)))) (q (q (q (w 0x6144b88301152a 0x115c102887280c3 0x19e2f587310ec6 0x26ac17e8b030e5d) (w 0x19e2f5806705ae 0x115c16b88a90429 0x184033872d0e96 0xf2400885eb0216)) (q (w 0x4600585bf005a 0xbf407b82d1019d 0x2c1fa8185099a 0xa7c14b40618022) (w 0xb4415b893d0cf2 0x26fc30840678bba 0x7b4038c5bf016a 0xbf412f80ad0302))) (q (q (w 0x115c1e3806705f6 0x1e9c38187c30eea 0xc03080550e86 0x2c2df83f5005a) (w 0x7ac17e40558022 0x2c1fa8185099a 0x174c4d240618022 0x19e1cc87630dba)) (q (w 0x1c61cc899900e1 0x19c03cc25f03da 0x7bc17e80ad0302 0x18406482fb0006) (w 0x16fc1fa80550022 0x7b44b540558016 0x4600883f500aa 0x10bc0a180c5025d))))) (q (q (q (q (w 0x194c331816500ee 0x51202ac64d0c8e 0x18621a899f082e 0x1334439897500a9) (w 0x2a4329866300c2 0x1f1c16c83010236 0xb6c2b480110432 0x2c0c280db05fa)) (q (w 0x3dc168804507ea 0x61410c84cd05fa 0x116008800b07ea 0x262418e86150349) (w 0x234c2e4850d0a1e 0x7cc0f8869715ce 0x2d433d896912ea 0x15a416c82db0006))) (q (q (w 0xc0408d80a91332 0x2c4878433112e 0x171c4c2405587ea 0x443bb805500c3) (w 0x1562df82a7008a 0x16fc27882a903f5 0x66c157406785b6 0x1dc431980d50516)) (q (w 0x43403387650e5e 0x35c16882a701ee 0x1fe15484b880ef 0x7d403f83330a89) (w 0x1af403b811903e6 0x194c326864f0d6a 0xb6416d80030cf6 0x171c06e80d90ad2)))) (q (q (q (w 0xf2c1e78433085a 0x1543bb8897121e 0x4415380450602 0x1de00585bf07ea) (w 0x1da03fc9db0e91 0x443bb85c7130a 0x1de2df800b00fe 0x142c35a899b0c19)) (q (w 0xb6c4b588d30ca6 0x225c2e3807f05b2 0x2c4878433085a 0x16fc008877707ea) (w 0x68c0cf81f680ff 0xd4c28686350b6a 0x1a042df80670a8a 0xbdc16c86b9026a))) (q (q (w 0x4441e587490dba 0xc03f80d901ba 0x10cc21688970b8e 0x1dc3bb800b121e) (w 0x171c4c28011054e 0x19e00885bf0eee 0x1d3448780d3112d 0x21cc134875f0ea2)) (q (w 0x2c1fa83010ad2 0x1de16c82db0022 0x8dc0da85110439 0x68443a407f8476) (w 0x13c40de823103f2 0x1fe03f850b0a86 0x8c0008047022d 0x61fa807f00ea)))))) (q (q (q (q (q (w 0x13ac46b804b0c65 0x267c2b685b10776 0x26fc3068001069a 0x19242df83f5016a) (w 0x23c36386770d02 0x13c410587e88003 0x408889df0baa 0x1d7c35c81350d2a)) (q (w 0xb400187070f56 0x44003800b07ea 0xb6c15380450b7e 0x1dc17b818905b2) (w 0x684021400180ce 0x1cc09981f70462 0x6cc0e881c903b2 0x444145815b02aa))) (q (q (w 0x234c06b80d901ba 0x10b4219889d05be 0x243c4f88a290856 0x11400583f50002) (w 0x5f416c82db054e 0x19c03b82f70312 0x26142e387c68003 0x35414f81608047)) (q (w 0x2a408c80f70e5e 0x15a402a867b01ae 0xb4400580030602 0x40f782d905b6) (w 0x16fc1fa80110046 0x1dc2021c2a7008a 0x2044025ca790b92 0x1ddc487842d0866)))) (q (q (q (w 0xb6c00580430312 0x44011800105b2 0x29e416f40438b7e 0x1564f8830104d2) (w 0x234c16f80d71109 0x10b421980550312 0x2c48789f11452 0x8c00082d905b6)) (q (w 0x10c2df83f50022 0x2b6c46c837e8087 0x1140f78043158e 0x16fc00880230002) (w 0xb7a000c2d1054e 0x10e4088a29110a 0x204413281d90515 0x35c06c80dd0086))) (q (q (w 0x90428588d3113a 0x183c215842d0866 0x8c2e3890f112e 0x61417d80ad0022) (w 0xfd400082fd0302 0x1dda021c00b0b7e 0x60417d80ad00f2 0xbf40c280430e0e)) (q (w 0x4400583f50002 0x114291875e808b 0x417d80110086 0xb5c3b140018016) (w 0x80c32a40438002 0x10cc02182db13e2 0x1dec3c6890f085a 0x8c00582d70dc2))))) (q (q (q (q (w 0x10e00085bf0022 0x19ec13986e50cf9 0xb412e809e808b 0x11451482df0b7e) (w 0x156c120850b005e 0x10ac21684330a42 0x171c48788970c1e 0x1c00183c90216)) (q (w 0x2b400080110046 0xbf40c0817d05f6 0x1e00585bf0086 0x198413d84150555) (w 0x4d406c80dd0c6a 0x184412080710d72 0x1e343d585d30c1e 0x400880230e0e))) (q (q (w 0x6040c282fb015a 0x16fc1fa804305fa 0xb82000c0070016 0x1e15386830d12) (w 0x1a005ca790ee1 0x4602584330eca 0x27242fb8379000d 0x12c1fa8011122a)) (q (w 0x462e58ae6800f 0x1a3a003c001000e 0x46417080fb0c7a 0x4003874900b2) (w 0x1e1fa80d9054e 0x22da021c4330565 0xfd415380010ad2 0x189443c4007800e)))) (q (q (q (w 0x1dbc3ba85e3008b 0x13b425a404b8ef2 0x17da02ac2a90a5e 0x12c02a852f079e) (w 0x245202ac00b0022 0x2c02a8433062e 0x12c13787488017 0x36400083010016)) (q (w 0x1c04483f501ba 0x2a408d400785a2 0x1b74329400b8602 0x4170868d0016) (w 0x29a41fa8007054e 0xc02003c00707ea 0x1e003800b847e 0x12e35985af1459))) (q (q (w 0xa54344405587ea 0x8e2033c2e1116e 0x1d415b8213127e 0x1e9a038c69d0c8e) (w 0x1ce3cd87af008a 0x244a038c5ed00e1 0x29e43ed407794f2 0x1de29e807713f2)) (q (w 0x1dc3ab89f90eb9 0x1e653c87ea80ef 0x17cc29e80770ec2 0x18d40cd890b00e2) (w 0x27c415b80730d42 0x4406b80d901ba 0x1c61fa81150866 0x17cc3b0853d00f1))))))))) (q (q (q (q (q (q (q (q (w 0x1c2039c5c50bc6 0x10cc033808902ce 0x27c400882a705a2 0x9447a407180e6) (w 0xc1408c81150d42 0x14f4033891502ce 0x27c403885f70a82 0x9941fa82a70022)) (q (w 0x1c000826b04d2 0x17da003c00b0602 0x214170400b8a82 0x1e02a8006804b) (w 0x1d202ac51b0cf1 0xae11b82330056 0x2a033c5e30ef1 0xebc53e400b8866))) (q (q (w 0x284039c45500e3 0x146c4858017003a 0xadc238861f04aa 0x1d615c813114ae) (w 0x274436f835f14a5 0x244400e4077844a 0x1dc03cc223035e 0x14dc29e87df0fb6)) (q (w 0x2c353864b0056 0x8f4050801113e2 0x1be43cd86f7116e 0xa9c2f583c900ea) (w 0x1a4c52b82b70426 0x1de16882b90262 0x14dc353864b0055 0x1d0c00889f10016)))) (q (q (q (w 0x258439988790c4a 0x6140be800100ee 0x1c17b81890302 0x1de16882b70426) (w 0x1fe07781d10515 0x1fac03f80790d75 0xac29b853d0fea 0x27c400586a70c96)) (q (w 0x1d1c52b86930022 0xadc10980770f5e 0x6240c282d10002 0x1faa015c00705ee) (w 0x14dc29e87f51222 0x17942f386e90be6 0xac2db85c50bc6 0x1cc467402b8002))) (q (q (w 0x24e430f80a10a36 0x1ce098876f08e2 0x1ca03bc0ef0f39 0x19c15b82b914ae) (w 0x20e279814880f3 0x61400080790e5d 0x1b7445b823d02fa 0xac0c48181054e)) (q (w 0x1de41688001000e 0xd82003c0010056 0x187c12a890b002e 0x2512015c87f08e2) (w 0xac039847104aa 0xae52b82b70572 0xaa039c55b1289 0xb243b782c90bd6))))) (q (q (q (q (w 0x1c16482cb0e5e 0xb24000877905a2 0xb240008067000e 0x24e43ce4007800e) (w 0x1154252402b81de 0x88c00e83610142 0x109c41c4067843e 0x9ac29b858a80f3)) (q (w 0x21e431287c31022 0x22c043839b072a 0xd441a78347011a 0x1edc00087cb0bc6) (w 0x20da003c00705a2 0x4439a80430a6a 0x80c4ec88368113 0x11d439c409593e2))) (q (q (w 0x27e312861b0c32 0x1dec3bf86e10111 0x4644a880fa8153 0x16342c480ab0bde) (w 0x17ec238861f0ab6 0x27c3c582710152 0x28c0c4868b0cb6 0x24e41fa88b705c2)) (q (w 0x1dfc37082d10002 0x23ac3b1409f800e 0x21e431280df0f16 0x1c2f582d102be) (w 0x10c2af858c8153 0x1dfc0fe80110e6a 0x37c022878b0ef6 0x27c0428249047e)))) (q (q (q (w 0xb4400385eb0152 0x1dd204fc0070f0a 0x44054c7a70406 0x190c023805c8157) (w 0x1dac32680050012 0xfd405582710112 0x1dac01d8750800b 0x10cc2b480050f86)) (q (w 0x173416083f50bea 0x1f0c0544005808a 0x1418040098022 0x13e43ba40058582) (w 0x1e9c32080110be6 0x2042023c7c30e06 0x17cc39a80430a6e 0x173416080470022))) (q (q (w 0x160028189008a 0x1e6c37b80950edd 0x442fa84330f6e 0x14022c5cd0582) (w 0xb4404f82d305aa 0x10cc04a8778808f 0x1f2c38580110bea 0x1e3c2e682c10f5e)) (q (w 0x1e3c16982d50002 0x1c000804700bb 0xd8422a880e808f 0x122c2bc8360813f) (w 0xeb422a80a98c3a 0x2ac02788768157 0x1cc2056c62508e2 0xfd44f580ad0096)))))) (q (q (q (q (q (w 0x17c06b89fa816b 0xd6c295807b0512 0x189443b80f7015a 0x2a202fc1ef076a) (w 0x17c03dc7a1134e 0x171414f88d908c6 0x41c08485df0bc2 0x15e443b829b076a)) (q (w 0x17e31284710c3a 0x4444e850d0c7d 0x1d042e084eb0be6 0x2b436a87370e5a) (w 0x12c2ad85c506da 0x1894238861d0aea 0xed402f807b07ea 0x21dc14d804b0146))) (q (q (w 0x1714238861d0af2 0x24e41fa85df0bc2 0xb0416982d50c4a 0x11c1688007016a) (w 0x1d0c077828880f7 0x41c025835b15be 0xfd414f88d903b6 0x24180404b9272)) (q (w 0x42c22a802f02fa 0x261b687030792 0x1d72054c2c50e85 0x2a40f1804b0012) (w 0xd6426940098f16 0x242ef85e10026 0xb4403d878b05aa 0x1e12004c047000e)))) (q (q (q (w 0x112025c009000e 0x2402582d305aa 0x244fa85f28013 0x37c00380470b8a) (w 0x2042022c0070bd6 0x17cc29b89670146 0x28d439a80430022 0x12e1608939053e)) (q (w 0x1243a8874d0111 0xbc0be876a8093 0x42c2fa842b0092 0xb4c16a804b0792) (w 0x1c16880450582 0x17400480470b8a 0x1e32003c001000e 0x21e2004c5d70bc6))) (q (q (w 0x2032022c0090f22 0x186423084770ae6 0x1f8431080478c36 0x1f7c003800905a2) (w 0x1161688007008a 0x129c3f485210cdd 0x242c41a85890352 0x1d7c13784f30eee)) (q (w 0x146c12a857d1202 0x187c2ad8583056e 0xb4443c84710c46 0x1f82024c0070012) (w 0x1dac3ab404b800e 0x24168803b00bb 0x22ec1e3407b800e 0x16240d985210516))))) (q (q (q (q (w 0x13cc124824503f2 0x1bdc3ab888f116e 0x62417b89610f6e 0x28ac01d807b0302) (w 0x2416880010096 0x1160228049000e 0x1143c6887b0f09 0x26003800905a2)) (q (w 0x1dda022c0830ebd 0xb74144404991d6 0xa7c46c810706fe 0x1934354804503b6) (w 0x1240c2818905ee 0x11c43c8861f0ab6 0x1c1c16887e110f2 0x82022c0070f8e))) (q (q (w 0x76c084810705ba 0x112024c7f30e12 0x11600482d505a6 0x1c3af85230601) (w 0x1d1422a87e08097 0x5f40c2821500f7 0x42c024804b0107 0x177c4e182d10792)) (q (w 0x12600382a70bc2 0xa2406b88d106fd 0x236407b810705ba 0x1daa025c1db053e) (w 0x124025875f0106 0x1142f085df1386 0x1c16883c90216 0x7e2022c009054e)))) (q (q (q (w 0x452024c4ef037a 0x1e740e5828901ae 0xa7c46c80f7020e 0x449c811d03b6) (w 0x253c02387de8097 0x6c210404790f6 0x408e80468107 0x172044c2d1008f)) (q (w 0x408e887b0096 0x4441e9404b85a2 0x18cc10b85d50b66 0x1dbc4a8866111ae) (w 0x1d5c10a84f30856 0x1bdc3db81350076 0x5f40c282f70f36 0xf2408580890096))) (q (q (w 0xb5416982a7000e 0xb44000811d10f6 0x298a004c0450012 0xfd400440458c46) (w 0x12e1b580828013 0x17628d82550af9 0x112c041c5130095 0x186430184610c02)) (q (w 0x118404186008113 0x20e30c86030836 0x20d40d4896d0fd1 0x9543bb890b0afa) (w 0x160c2ad82b70a36 0xb4443c87e08147 0xf942de40a9800e 0x2d615b81ad035e))))))) (q (q (q (q (q (q (w 0x1e3416982d50c15 0x162429083730146 0x187c2ad84c90b1a 0x160c279862d08e2) (w 0xb4401d875f0a72 0xfd417a82f3000e 0x1d12051c0090152 0x178c06f40a984c2)) (q (w 0x28e00480a30183 0x1622062c11d10f5 0x20a2063c8b70492 0x14cc4b283e50922) (w 0x1dbc48587db0c3e 0x1b7c0ea807f053a 0xadc0d981a903f2 0xec3ab84f31436))) (q (q (w 0x6b2044c089129e 0x35c015811501ee 0x47450d80890516 0x28c06282f505e6) (w 0xfd416880090002 0xb4405180c50f0a 0xaf43b7402b8002 0x28c062802b0193)) (q (w 0xae00082d10012 0x31439e82c70edd 0x28c015800105a2 0x154c3d040098012) (w 0x217c2aa88628057 0x110c49e86e88147 0x31630184610c02 0x5140a580a50139)))) (q (q (q (w 0x1f2c06d8185099a 0x46c1fa80090002 0x61416985ff0856 0x474062878f057e) (w 0x298c3a380db05a2 0x2400080070fee 0x152c3fa409d87ea 0x1d8422186e90ed6)) (q (w 0x27401d860308c2 0x3143c782bf030a 0x298c3a382d1023a 0x2400080070fee) (w 0x2964398778813b 0x24000809d0fc5 0x31637e8604813b 0x32c26685250ec1))) (q (q (w 0x474168898d018a 0x41fa80070fee 0x1de2065c09d0012 0x32c06280cf858e) (w 0x2400387f7023a 0x126c06340cb8002 0x8543f1898d054e 0x5f40c0818905ee)) (q (w 0x42c01d8761014a 0x1f2c38582d10792 0x32c2fe8521023a 0x400387f7013a) (w 0xec3b040c78012 0xb440638185014a 0x1c00487f7023a 0x1ed40ff40a58002))))) (q (q (q (q (w 0x13943f883fd066a 0x1de4315824d037a 0x154c1c183870fd6 0x295c49e86e900d6) (w 0x1fdc290811d05a2 0x4179809d000e 0xa443c7409d8012 0xec3b0809d018f)) (q (w 0x1fdc065811d05a2 0x29400080070012 0x2760678746800f 0x2940008009000e) (w 0x3945188284800f 0x80a004cadb053e 0xbec052c00b0022 0x10c00882628197))) (q (q (w 0x12c22a89b8819f 0x1232069c6170ae6 0x2b437640d587fa 0x33a056c879142e) (w 0x33e00382fb132e 0x4f2069c5df01a5 0xba03ec45500fa 0x17c4c180d9934e)) (q (w 0x15e42e285e306c2 0x1874055861b0ae6 0x42c49c8a1708e2 0x1b6a02fc3f50792) (w 0x352055ca39053e 0xbb41d18361076a 0x14c1fe83ee81ab 0x17c23880d5009e)))) (q (q (q (w 0x1d44067875c80bf 0xa7c3a586d90e9a 0x1d62067c259052e 0x1d7424588b50702) (w 0xd8448089831036 0x285c49c80cf0afa 0x178c2e284710c3a 0x269a067c8790bbe)) (q (w 0x22a401740d58b8a 0x178c06780d581aa 0x1c1e4810b10f2 0x2b6c32f8adc819f) (w 0x1f206ec75d053e 0x6c403b407d86ba 0x1d3c142828b051a 0x146c28c85bd078a))) (q (q (w 0x12c222843c80ef 0xe8c1b0807d00ee 0x185c17382ed05de 0x177c467407788e2) (w 0xd8403b807d0bc2 0x3743fc80ab0746 0x1de17382ed05de 0xbc21588530f15)) (q (w 0x1f617382ed06c2 0x33c03b83750e0a 0x1c1e4810b00be 0x1c3fc874880bf) (w 0x1dc14f8a8080ef 0x1de00380dd0ff2 0x1bbc12a836100e9 0x1d6238861f1272)))))) (q (q (q (q (q (w 0x1e2c4cb89910009 0x1c03b837500ea 0x42c2f180d4800b 0x1203ac0070792) (w 0xdd403a870500fa 0x42c02f862500ee 0x1cba002c0070792 0xbf417d8181014a)) (q (w 0x1439986d50e6e 0x26743ab4005800e 0x1c4af876e80bf 0xa12002c00500be) (w 0x2b1c3af894b05ba 0x111406989c280eb 0xe8c1b0802f013e 0x1e4405682ed05ce))) (q (q (w 0x11c438483750fe6 0x1c1e4810b0fc2 0x16002874500ea 0xa5a017c6251281) (w 0x114c57e407585ce 0x188c238802f025a 0x14000862314c6 0xbec135872e805f)) (q (w 0x298c003802f0e86 0xbe00080050c46 0x15ec4a9854b0fcd 0x20342a587de80ef) (w 0x180c225860108c2 0xa7c51d828480fb 0x1f41ba80ab0eae 0x12c28a85bd078a)))) (q (q (q (w 0x180c30084610896 0x14000811d000e 0x253c1ba805e813f 0xbc0028007013e) (w 0xbf2002c02f0e7a 0x154c576402f800e 0x2960c2802e813f 0x6040654005800a)) (q (w 0x1f2c3858007005e 0x2ae00080050f5e 0x405280090e8d 0x2ac3bc40a5800a) (w 0x1d1a055c0050002 0x1f8c4c6818514c6 0xdd40028001005e 0x1fdc00380a50ec2))) (q (q (w 0x1600280010156 0xbe4aa854b0ee9 0x5c38482c90d31 0x187a052c015001a) (w 0x2ae17482b704aa 0x3940a78a5b0f39 0x1c405040ad81de 0xae411181310096)) (q (w 0x2ac1b08141056e 0x3943ce82e708e2 0x1c600280a501de 0x295c033890b126d) (w 0x29417386ef111e 0x1114056804a80cf 0x294033807108aa 0x21fc0024067800a))))) (q (q (q (q (w 0x19e00280df00ce 0x2a400282cb0081 0x14060800500ce 0x19e4a7807c8083) (w 0x11e02082e7008d 0x1c02387b10ead 0xb9c01d80830c46 0x11e0208001023a)) (q (w 0x231c05a80730b11 0x224145814f13a2 0x258402f806709e6 0x188c023818505f2) (w 0x1417382b90106 0x11e0008041023a 0x1402280c90f09 0x1e6402380010082))) (q (q (w 0x1aea020c005008e 0x1de2022c0ef01ca 0x402080050592 0x17e4f68112808f) (w 0x128c37483c31051 0x219c3f5806b12e6 0x122033c7f708ae 0xac403382651362)) (q (w 0x6240c080d7008a 0xfd42c780070f62 0x219c09f80c50a42 0x1d844c684f304ca) (w 0x11c3fb8a630012 0x7fa022c0010082 0x11414581b300be 0x13cc0c0858f0b12)))) (q (q (q (w 0x3144c685210f62 0x4fc3e5800714c6 0x243b0826510ce 0x402080470fee) (w 0x1de400080410fc6 0x1404e80410002 0x1406380010082 0x104a000c0010082)) (q (w 0x175c3a9400587ee 0x261b8843a800f 0x10608480bd0331 0x251a022c32d09b5) (w 0x1124507404787ee 0x2bbc0c8828480bf 0x1f3c000829f08e2 0x15442d240678002))) (q (q (w 0x11c020848480d7 0xfdc23883bd07d6 0x11e0cb86568083 0xf7a038c5df0b01) (w 0x744187407387f2 0x255a03ec8b10392 0xef4039408386b2 0x1b7c34d803f01e2)) (q (w 0x1a6c1de808308a2 0x1bd40e9403f88b6 0xfc007801b0bbe 0x1a6c56d83bd0106) (w 0x3e22d844901e2 0x17d42fb85cd13d1 0x1ce07888c2807f 0x724188400f801e)))))))) (q (q (q (q (q (w 0x1dcc4af875a8107 0x74404140898fde 0x27620289e28107 0xd8c21883ff0be5) (w 0x122052c5c70596 0xda42ac404984ce 0x17940b940a986ba 0x2b627e84d68157)) (q (w 0x16242c78563015d 0xdf424c86c0815f 0x1c7a05ac5f30bea 0x161429640c18276) (w 0x248430782fb112e 0xb04062c5c70b7e 0x17430c40c785ae 0x1ab202ec5e3056e))) (q (q (w 0xb342fb40c98d2e 0x15d451e40cb8a6e 0x113c1d888ae819f 0xf6a069c4030c4e) (w 0x4c00d830d0622 0x34c06ac36b003a 0x189c402809f0a96 0x27e2278403023a)) (q (w 0xf1a069c44f1199 0xda41ae844f0aae 0xc04135877881bb 0x61406e878f057e) (w 0x3b44f1872b0e8e 0x1fec069898d0c46 0x27c2278403077e 0xc7c41d80d4813f)))) (q (q (q (w 0x27c1de811d07b6 0x113c07380f30d76 0x188c020409f8806 0x113c07680f1013e) (w 0xc7c3e6404193e6 0x98c02d409f864e 0x1cd42188201106e 0xf1407f83ec80b7)) (q (w 0x37624f88dc81a7 0x39603784ff0419 0x3be29e81bd117d 0x1f9427882cb0ee6) (w 0x57c12280a681ef 0x29e17d81f903fe 0x17dc2c785cb0011 0x2629b87350be6))) (q (q (w 0x3e62f085df0f91 0x3a43e980010e49 0x47c1d040fb81e2 0x1b2a07ec2a301fa) (w 0x1fba07fc701038a 0x72c365410781ee 0x3f607480fd038a 0x43615080191509)) (q (w 0x1f92088c4f101dd 0x44e3b98111154e 0x7140e5882b0d95 0x4443f24115853e) (w 0x1dcc553875b0592 0x1dca08bc69b09c2 0xdf411f82db012a 0xc0417e8431112e))))) (q (q (w 0x1d041658185121e 0x1efc3d186ff022e 0xc5425d40958fe2 0x2544f987ee822f) (w 0x29cc39240958fba 0x2a343b94095812a 0x3ec3a0875b030a 0x3ee04a80ed0e4a)) (q (w 0x3ec08cc29f0cbd 0x25604a80f30d96 0xcc1508aa70509 0x2543e980010e4a) (w 0x338fe2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,696345),(1,8523751509),(2,140202833780934),(3,1148557009375502556),(4,20771479603941441644440241810629304348),(5,562996687833366573),(7,17114505373),(8,68725584339004),(9,128657491853445),(13,128657491853459),(14,128657491853475),(15,1080952980809744496),(16,1085460429935984774),(17,138546988892239),(18,11732696719070832345105),(19,756666863831982105),(21,76473450488750592482312220),(22,123153826103381),(23,1139541012483276844),(25,139653412962406),(26,1026937276964839561),(29,16778772649),(30,1139539913710272645),(31,1026922978011217980),(32,139103322153086),(33,563012081533165628),(34,596757829656321447083443396813),(35,139648782508177),(36,508962286250303526),(37,137454658732236),(38,95668116070537),(42,16040419495),(45,2535580998481826021879800603582470),(46,9445881515601101832379),(47,8080633273820288024716),(48,69827377938511),(49,954832945695653912),(50,9335137998564971257917),(51,140201961005081),(53,77380144830940816776732848),(54,8892159398779179745414),(56,140203505017042),(57,14765695133),(58,140200283406502),(59,1139541012483276900),(60,122606016749714),(61,1135028615890567196),(62,1040457422299783314),(63,15369216133),(65,1031440324218732678),(68,1135033561209684030),(71,14942214005766452543494),(78,1013427028240867481),(79,1053962173867925638),(80,95668115996806),(81,77380587633865029909782733),(82,21104029996759812524586165865101369350),(83,2109563735561560609731290280984600),(84,138554371768539),(85,8670951602178003009682),(86,9408924972110828609702),(87,18777536198221790867422301268239122438),(88,8117486213078185050244),(90,11419342047736677904727509665676828693151070257196),(91,125358553686040),(92,941344691298836612),(93,105015240040582),(95,9445818464107210014865),(96,116558434131992),(98,4686036000755170132028),(99,572025878998433851),(100,2761029),(101,563012082002665501),(103,1153061708514517179),(104,3006759),(105,118760544608403),(106,8634067138275356352716),(108,524942797611256036271933849641),(110,1062976521021759652),(111,16912957501),(113,990910679572750483),(114,8523224517305122979993),(119,4612154448317998538793),(123,8486529163347756392477),(124,1148555909125472358),(126,77077507263905573553512550),(127,8486263472963397501030),(131,9298194966415080235037),(134,126455112736915),(135,140203236565145),(136,563005482785415209),(137,69519322710979773616062505),(138,1035945023626322022),(139,887268507200036900),(140,1384611),(142,16980598910),(145,118761551372441),(149,126459139874987),(150,1153061708514549982),(154,14462598659850205601798),(156,14698373267),(164,12396720984770830794768),(177,828746447095930909),(181,959355791273533464),(183,1004400035360940166),(186,139653010940059),(187,12349391007),(200,954856040809250900),(206,1556633),(219,15503532182),(221,129757943210147),(227,1085495068914720932),(231,69827176489007),(238,1324114368627269666),(256,563012080996155421),(269,481942341511651369),(275,8634067138275356352722),(289,138548666146840),(293,137454121869459),(294,131956697014313),(295,633902075796053851399440351440),(296,1139543212245663908),(316,116559575195732),(318,563017031214399533),(333,11678179472),(359,76170776073258799128002684),(367,564532698138107373520033136656),(373,1148522920890466438),(387,9261296970277639069883),(390,887298196832829572),(391,109412279795844),(392,950348591616016516),(393,1022406185653944452),(397,1459212463857246212),(404,887299847174111366),(406,1053968221517553861),(421,125909315944527),(426,88859885123836129285840904),(427,14942340130748496445506),(429,923326993851793540),(433,32988100534289),(434,986377388634980484),(435,1058434982672908420),(457,11342741652),(463,101165875511440),(464,140199075192976),(465,140200551514246),(467,184723389906960),(483,139104060407995),(488,1085496718383685796),(492,8560320693827207323812),(519,8117540287063797284998),(524,139100973129881),(536,68725584134173),(559,14899937427),(560,140754468946125),(561,1085464828318040198),(562,9298154428528259072029),(564,13503584176538450182190),(572,1053962173263577112),(573,1144037465621479582),(590,11141324950),(592,124259512500411),(597,123159597826197),(616,6161744005855139651654),(622,1085497817693896828),(624,14295572637),(626,486445391383207977),(628,129207985914043),(636,123315045777652445849600045),(654,2576175531877513834560624175456284),(661,6088155213235491242012),(675,4685981958661636661293),(690,8523418200130002264198),(693,69827377897517),(695,59380540940324),(718,140204712927385),(725,34088887361577),(740,68726658211900),(744,89070643503128),(764,14295695517),(791,486447590608248900),(794,14647012050793696116740),(796,14610172612439680614406),(797,14794766178158820032578),(800,15089787958356128956422),(806,14351918195407746891782),(807,14462598659850004201478),(811,17047486617),(815,12349415587),(818,62129386938416),(825,3252519),(831,3219781),(833,14499618272979467206722),(840,89070240825423),(841,1126004372997906579),(843,3252549),(844,89070240825388),(845,14295531677),(846,14352044320389790793794),(847,139103926198485),(848,14610298737421724516418),(849,8892393614000101294220),(850,1053966022695624867),(853,140204713058524),(856,76473782453516197887279152),(857,68727664713757),(860,14610172612439882014726),(861,1144003375592931454),(863,1053967671761666148),(866,729668911339962396),(869,1035916984536039526),(870,954852191243370580),(871,729666712316706840),(873,1085496718383702182),(875,1134996176338190460),(879,123156175143044),(881,15369732309),(883,1053962173800874068),(885,119688268314298360822988829),(890,137454725931218),(910,1139532215987372060),(922,68727060914236),(935,90719507546152),(947,1130524467246309524),(949,62126433837088),(958,125908847075538),(960,9408870918462288740436),(969,125359359328361),(970,12482748445),(972,12483526717),(974,1125988977083465860),(976,1053962173263609884),(982,34088820252713),(984,62126568054816),(988,137454323122339),(992,9445881522747860492493),(994,8523427205130031890566),(1014,1153060607123480733),(1020,62126568210477),(1021,1031445275444158674),(1022,14295695513),(1024,837765198806908986),(1025,68726724984891),(1030,128657894621388),(1033,16779067605),(1034,14295867549),(1036,122060287942854),(1038,1139548160517644445),(1039,122060287942806),(1040,32988570296345),(1041,270240719405555737),(1044,139103389237435),(1045,14295695507),(1046,118761551610006),(1047,1139534415078768788),(1048,1153060609606721693),(1049,8302007727800892760212),(1050,508967238012543021),(1054,16175161575),(1055,954858789118541908),(1057,1062975421309100196),(1058,12349284499),(1059,1062975421309165732),(1060,140200283259030),(1062,56631627382820),(1064,1044961022799683748),(1066,563017030409093165),(1067,572025878931275821),(1069,1153061709319864540),(1072,1139543212379906217),(1076,72846340749790159054356616),(1081,32988369068064),(1086,15033409597),(1090,15369314452),(1092,1507365),(1093,123709353918621),(1094,959382182505381981),(1096,1157564206683127892),(1099,69827377856572),(1100,130857454854370),(1101,120960776315076),(1103,127008492945558),(1105,1085496718383685828),(1107,990912329042010308),(1109,77380587593335932066791632),(1110,77380587593335931865268429),(1112,127008962683044),(1113,8449599696438547857613),(1115,311984466277949301900057903110),(1118,633898146455031147736273125552),(1120,15504023718),(1121,14765695124),(1122,12349391001),(1123,139104999932013),(1124,6789149465043917807636),(1125,1044961022799282309),(1127,128657491853356),(1133,137454457340067),(1140,12752191641),(1141,62126433869856),(1143,137454457495762),(1145,486445941273698372),(1148,1085497268072390820),(1149,1384612),(1152,15503704233),(1153,8117409653533988520083),(1154,6788870228124199362596),(1155,1253415),(1158,1148550411634647238),(1159,69827377725500),(1160,132506520928461),(1162,4612100397977322422332),(1163,1286297),(1164,972878685320454280),(1165,127558852591779),(1166,140203505000658),(1168,572025880072405054),(1175,69827377856604),(1176,1071986469458567338),(1178,122060287819929),(1189,12349317267),(1195,137453047685283),(1199,68723637854249),(1200,123155771564057),(1201,1080995318115123374),(1203,1148519071727353990),(1207,954832945628536873),(1208,69822948024345),(1209,139103993372892),(1211,129757876101325),(1214,68723637878829),(1217,1053962173263708200),(1224,32989308641321),(1226,141304223629391),(1227,32989308510233),(1232,486445941138989091),(1235,121504424476732),(1237,69822948155433),(1239,89070979162196),(1243,743151116342337574),(1245,1139543212379906244),(1246,9445872513900143747292),(1249,1135035763589218428),(1251,72846488526429473927102612),(1253,990909030103941189),(1257,1157550457016418404),(1261,32988100501521),(1267,132507124949155),(1270,499956736397221924),(1271,69823015280681),(1272,68726657876013),(1278,508966138500227081),(1279,14899912902),(1280,1148541614534836422),(1281,30830486299435568262791184),(1284,15369437347),(1289,7969822190145161576581),(1292,8560118009301034107033),(1299,116555816534065),(1300,69827377799213),(1304,1144007225158811774),(1305,12349243429),(1306,140200082006185),(1314,508967238280421393),(1315,101166412406917),(1320,69827377725469),(1328,15369265300),(1330,14496768148),(1331,1026937274548166740),(1334,15905824827),(1337,1253524),(1338,2535494342074613072402299276730374),(1343,1745049),(1345,125909115117714),(1347,123156645060754),(1348,563012082607030332),(1350,24741763350557),(1351,12349399203),(1352,8892362086604223414470),(1356,9335070417628565831826),(1361,9261296970277437530260),(1362,34087880695837),(1363,1035953819450753126),(1366,76473450488741795987030100),(1369,1139537713412137123),(1370,9482770507296189186266),(1372,1008907482473635972),(1373,101166076862611),(1374,8264970097524141662340),(1375,1008907482943357074),(1376,1031443076219043974),(1377,125906430664837),(1378,1787975236655292420),(1379,138550881255464),(1380,140754468700347),(1382,35667370430758769427734575),(1383,761199056936648728),(1389,1384596),(1391,1080956830375624816),(1410,1253439),(1411,8389107736)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c9407088850219 0x113c08340958066 0x48c07187410eb6 0x2dc1e08405013a) (w 0x1fc43ee8725012a 0x41c3a040958066 0x100c1ee8833089e 0x1d6a04ec0010fa6)) (q (w 0x39c3ee809d15b6 0x25400087d30782 0x20bc3ee409d8066 0x1f4c01980e70782) (w 0x1a4a071c0950002 0x61421587411546 0xb241688873121e 0x31c3c487730112))) (q (q (w 0x43e980e70f46 0x221407187ef0eb6 0x43e980e7013a 0xce3f88033012a) (w 0xf741ef84410659 0xcac07c4089923a 0x128c35285bd07b6 0x22407980e70d96)) (q (w 0x1f7420183bd123a 0x1043ee40898066 0xa12020c0330c12 0x3dc3ad829f022a) (w 0x1d0404480410fde 0x1d6a020c033001e 0xa1407f8aa701ee 0x439282a1108a)))) (q (q (q (w 0x1fbc3a080410fa6 0x256173819c8113 0x3f43ad810d0225 0x2c1c04480e90512) (w 0x1c9415080330fde 0x167402087d30002 0x439280330fba 0xa0a019c0410fa6)) (q (w 0xb0c13e404181e6 0x276310885a8113 0x17c09b80390161 0xfec1ee403986ba) (w 0x111c017405f877a 0x2c62008918805f 0x11a2044c5cd0111 0x14424e40d181a2))) (q (q (w 0x89415d40e3809e 0xfc40ba847b06d2 0x20fc41683bd07ee 0x177407185d10002) (w 0x26404b809100a6 0x13c0288849002e 0x18e000806281c7 0xef41f884671241)) (q (w 0x12742e88001107e 0xb442df80e30e12 0x2004424870d053a 0x14c0288017009e) (w 0x38e04c80970122 0x441f80050dbd 0x127414e85d105e2 0x5c006804f002a))))) (q (q (q (q (w 0x25c048805300a2 0x1607182a70132 0x362b780310969 0xca00ac4ed0b19) (w 0x127c019401789ea 0x1462ba8032809f 0xca029c4d50065 0x13ec019409189b2)) (q (w 0x26627b8032812f 0xca071c4ff0065 0x79c01940f789fa 0x3ee253803281f3) (w 0xca07ec5710065 0xcd401940ff8aee 0x44e0f48032820f 0xca08ac1e10065))) (q (q (w 0x2304019411b83ca 0x48e4588032823f 0xca094c8db0065 0x25dc019412f93ce) (w 0x4ce48680328263 0xca09bc9bb0065 0x1b4c019413b91f2 0x50641e8032827b)) (q (w 0x93a0a1c8990065 0x227c0194145898e 0x53e48d8032829b 0xca0a8c8ef0065) (w 0x2184019410f821e 0x556559803282a7 0xca0abc7c50065 0x6dc01941599202)))) (q (q (q (w 0x5762b2803282b7 0x258a051c0a30065 0x1c40194161898e 0x2b6056803280e3) (w 0xca03ec07d0065 0x131c02e40e581ca 0x37606e803280bb 0x4aa019c0cf0065)) (q (w 0x131c08640cf898e 0x1a7c52886d6821b 0x222c20786c50856 0x280435d830d06ce) (w 0x14187831107ee 0x101434f80d48257 0x1b3409586de82cb 0x1dc032412b8002))) (q (q (w 0xc03184ad003e 0xd9c0b286cd016e 0x182432b835b06ca 0x196002812b0d9e) (w 0xfa20b2c0050f39 0x14050416787f2 0x5a6002816e8143 0xe8a0b6c00505d5)) (q (w 0x1405d416f800a 0x5ce002835a8177 0xd920bac0050621 0x141894181800a) (w 0x62600284628307 0x2b020c9c00512cd 0x140ab419b800a 0x1b6002806c82af)))))) (q (q (q (q (q (w 0x5720cfc005081d 0x14010415d800a 0x68600283288043 0x20a04fc005013d) (w 0x3b402f4005800a 0x186405f816e8107 0x5be34f8226817f 0x20ac36f8a870081)) (q (w 0x6960758ab88347 0x1c8400081a30f9d 0x77c0bb806c835b 0xa7c3ef81ad038a) (w 0x258416388ea80db 0x13843e741ad8e7a 0xc020d7c7210002 0x6bc39e8961058e))) (q (q (w 0x1dbc036872104d6 0x21140d28abe80db 0x1b603682a50cbe 0x2a320d2c0510c2d) (w 0x2ad20d7c73d12c2 0x11743f6881d0072 0x17740d7869b01e2 0x1c843e789ab0f0a)) (q (w 0x1f8c2df8657005a 0x1b43ab802d8fc2 0x1c8400087ce8363 0x1d5a0dac917001e) (w 0x6c40da806d035e 0x99448287ac8363 0x7e44838720836f 0x6c40de84f104ca)))) (q (q (q (w 0x1d5a0d8c06d0eae 0x1cf4150806d02c6 0x58e0008721036a 0x1f3a0dac2a11585) (w 0x1bd434f416382c6 0x6c43ed86e3077a 0xb40b187e10bae 0x34a016c06d0eae)) (q (w 0xb43b740d3820e 0x1f40738156805b 0xf0400283d880fb 0x154422d89c682c7) (w 0x1e120d8c80d065a 0xb42e68657012a 0x70e16485f2837f 0x72e0df802d0ede))) (q (q (w 0x13c00b89b7097d 0x14dc29e87df0fb6 0x99401681cb0a42 0x6d455c41cb8ede) (w 0xa8408981cb0f26 0x6da0e5c75703aa 0x1d5c0e584eb1112 0x2543c282a10ede)) (q (w 0x6d40e68abc812b 0x21543ed41b78542 0x2540ef81b70397 0x6fc016876f0592) (w 0x25632b82a1118a 0xb42e381cb0edd 0x73442b87da836f 0x232a0dfc02d0ede))))) (q (q (q (q (w 0x41c04841cb8a0a 0xc421b8ac48123 0x12dc2fb82010dd6 0x13b42f985ad096a) (w 0x75e43e802c8063 0x13cc16480010011 0x439041d984ce 0x3c3f141db812a)) (q (w 0x2540d6872083c3 0xc6c06483a6835b 0x225c3f140c986de 0xb43b78537001e) (w 0x75c3ef81db0f9e 0x1f7c0d6876e83af 0x45405641ad83ae 0x140442840ad81f6))) (q (q (w 0x58c446890e83af 0x44c2558157064a 0x1f3c3b7802d0592 0x5c04a87210002) (w 0x17842de41db835a 0x1f44518163101a 0x43e783251222 0x5c02780950e42)) (q (w 0x76c3f181ad0266 0x3e607c87568267 0x58e0168a290edd 0x4cc3ed811101f1) (w 0x3e6016876f0592 0x3c40d781df0ead 0x43e7876f0956 0x1d5a099c0950e42)))) (q (q (q (w 0x3c0d741db910a 0x1c8400087cf0ede 0x28cc2b741e3812a 0x76c3ed829f0a7a) (w 0x1dbc09981e30eae 0xe4a099c0f9005a 0xb2409987e3037e 0x13120dfc02d0ede)) (q (w 0xc942808521136e 0x6b413284eb0be6 0x171c0ea80010f9e 0x4cc3f188570fb6) (w 0xb2404a872101f2 0x12aa07cc02d0ede 0x3e43ab81bf03be 0x25439080010f9e))) (q (q (w 0x1d614f807481f3 0x1a6c55186931505 0x26ac48787850856 0x3c4168800f0fc6) (w 0x3bc0d7895f0fb6 0xb24036875709d6 0x43e7802d0ede 0x6c2036c0950e42)) (q (w 0x5c541813d0272 0x6b400787e3036e 0x3e43b7802d0592 0x1f3c34d80f100da) (w 0x4ce04a87210002 0x1f6c02781cd03ad 0x1c8400087cf02c6 0x58e03681ad012a))))))) (q (q (q (q (q (q (w 0x3e40b180750fc5 0x1d4546875680eb 0x1dbc099873d12c2 0x78203ac0950e42) (w 0x1f3c3b781af1356 0x1e1404a87210002 0x31c3f140f980ea 0x1e14036802d0f36)) (q (w 0xa7c0d1402d80ea 0x3e43ab802d015a 0x6b400087cf00da 0x2862016c0950e42) (w 0x1a41d0406d8a0e 0x176173805c80eb 0x1f5204ac2cb0bed 0xe6c26540ad944e))) (q (q (w 0x43d940f9872e 0x176c0b741338e36 0x1a420b1c5b90bb2 0x68e00e801b0026) (w 0x520d6c0630f65 0x3f4455401584de 0x6be201802c81fb 0xb20d8c6230059)) (q (w 0x113c01641b78c4e 0x75e202802c837f 0xb20edc47f0059 0x65401641e188ae) (w 0x78e228802c832b 0xb20f2c6250059 0x113401641e788a6 0x7ae1d6802c83d3)))) (q (q (q (w 0xb20f6c47d0059 0x11b401641f188e2 0x7d6237802c83e7 0xb20fbc4750059) (w 0xec401641fb88e6 0x8061d9802c83fb 0xb2101c4090059 0x1104016420587fa)) (q (w 0x826221802c840f 0xb2105c4450059 0x63c016420f88d6 0x6360c6802c831f) (w 0xb20cbc1970059 0x12140164213891e 0x85e244802c842b 0xb210cc48b0059))) (q (q (w 0x1234016421d890e 0x87e0df871c805b 0x34a0b1c1af02c5 0x6bc0b740d38802) (w 0x1161ae804482df 0xc201cc4490071 0x6fc30140318a5e 0x8960f886168443)) (q (w 0x204a113c2090345 0x175c0df822f82ba 0x1c6a118c3f90f96 0x8c43d9800114ca) (w 0x1a44083814e8467 0x438d80e101d6 0x8ca11ac2310f66 0x438d82350406))))) (q (q (q (q (w 0x682118c2310f66 0x94409b81c901a6 0x2dc3e1871b009e 0x34e1e480030002) (w 0x17e07681bf00bd 0x4aa09bc1bf07b9 0x4dc07980e7029e 0x41c1de805f0e36)) (q (w 0x8c406987b307f2 0x1d4400a87ba80bf 0x25c07180990f86 0x561cd839500be) (w 0xa8402fc0010e35 0x7f410a40d3850a 0x9bc08c875081c7 0x6fc0d7819f0cca))) (q (q (w 0x139c00187b3077a 0x5843004003802a 0x7c430d861704b6 0xc3e585d70362) (w 0x89a001c0150b06 0x6bc099401583ce 0x26543e180e30406 0x152c2ff40e38006)) (q (w 0xef4099c16f02c6 0x83c00189950f86 0x2b243bf413781c6 0x1f2c09b81ad057a) (w 0x26543b480e303e2 0x7c409640e38006 0x17642a58600826f 0x1f0c4ca80e3002a)))) (q (q (q (w 0x9ac3b440038006 0x85c05e8214802b 0x38e16582fc817b 0x41a00ac0150cc9) (w 0x6bc40c801509ce 0x53e0838166802b 0x2e200ac0150f85 0xcf40e681d101da)) (q (w 0xc9409181570682 0x137c03ec1af00fa 0x26403e40b989ce 0x7ac0f4821480fb) (w 0x81c0a081a28247 0x6bc09181fd042a 0x124c07c4161802a 0x170407cc7bb09c6))) (q (q (w 0x81c0d1416182c2 0xc9428082151146 0x540d7812303fa 0x724348401582c2) (w 0x16fc0f887ca82c3 0x7c403087ca82df 0x5bc00180618f8e 0x27c19e4015802a)) (q (w 0x6bc10781070282 0x108c2de41a383fa 0x8c3e541ad884a 0xc2df8022844f) (w 0x14bc27685868047 0xc3e3839b072a 0x1d440e688468463 0x161c1a5826f0a42)))))) (q (q (q (q (q (w 0x8c416f80b90cca 0x22c043839b072a 0xd441a78347011a 0x8c3e581e50f86) (w 0x7941134015802a 0x24d402f40238006 0x543d9820502de 0x127205cc5c1020e)) (q (w 0x41408784e709a2 0x8c416f839b072e 0x2341a3834f0116 0x438d8351010e) (w 0xc31480150f66 0x8e05c80230f86 0xd0a043c2310f85 0x22e050804d0402))) (q (q (w 0x1004083814d0206 0x10040fd808a811b 0x13c0a18259011a 0x264045c107023e) (w 0x543d9805f011b 0x2e60e8816080bf 0x41c10281fd0679 0x5a410a4103812e)) (q (w 0x169407f82050426 0x8c1c283870b36 0x81408383428047 0x17c00a8023006a) (w 0x21c0fe8103012e 0x3e2011c05f0f76 0x34c01185c10172 0x81422f80150f66)))) (q (q (q (w 0x8c2e0800300c2 0x5600087128007 0x6c00e801300c9 0xd622c83e08047) (w 0x17e0e480e702e5 0x4742ed85d90045 0x1842aa884280c3 0xc45b40618b6e)) (q (w 0x2e60018638810f 0x1932069c0030d41 0xc04740f98006 0x3fe001864e811f) (w 0x1a0a081c0030c81 0xc31d410f8006 0x586001869c829b 0x29d20b4c00306ad))) (q (q (w 0xc35c416f8006 0x4d6001813482e7 0x13e20e4c0030a39 0xc05242278006) (w 0x16e001805a814b 0x280a05ac0030169 0xc00442318006 0x29e00180a68013)) (q (w 0x762018c0030061 0xaf403140038006 0x7343a587550e92 0x1e6448b80c083b3) (w 0x1e0a119c0630002 0x764119823592de 0x47403081630bba 0x24124805a80c3))))) (q (q (q (q (w 0xc040af85370b12 0x1a5c06940098592 0xef40a7405b8636 0x59c04b81a281a7) (w 0x1fea0a7c3bd020e 0x1f620b3c3bf040e 0x6a40d041a38002 0x13ac0458a668467)) (q (w 0x1db2045c1ef09be 0x82437342378592 0x6dc4de80fd0473 0x13ac0a0423b80c2) (w 0x1db211ec4f30faa 0x225c081c103044e 0x31416c82db13b6 0x1b9c205808b0182))) (q (q (w 0x8ec3eb8237047a 0x1f54027891103fa 0x137c27584f314ce 0x22e379879703de) (w 0x8dc2f989db0205 0x102c11d87d70b8e 0x5c379879706ba 0x1b9a081c2db05b2)) (q (w 0x40c02789110282 0x28c11d410383fa 0x28e3eb8061036e 0x28c3cb82370189) (w 0x5c08180a383fa 0x8240f380228207 0x8c2ad88ac8283 0x180c2e285db0c1e)))) (q (q (q (w 0x7f404b80fd0282 0x1db2113c1b70b7e 0x89e11387d712be 0x29616585c90149) (w 0x8c40a088c71341 0x75402c8097027a 0x1f5c0fc81ff0bba 0x1db451481bd04ca)) (q (w 0xb5c16c82db0f06 0x30408187d1044e 0x6cc09d40598116 0x994439816f014e) (w 0x1db411b86f30f2e 0x17cc290890f06fa 0x10643eb85c7046e 0xb4416b82d90f06))) (q (q (w 0x5c051810b016e 0x22c02c810b016e 0x16610f8602802f 0x1d615180750421) (w 0x1b9a045c1f10c35 0x7f41a140a3825a 0x11842a58238814f 0x1f5444886010c06)) (q (w 0x26bc48186cc8207 0x42e03f85010376 0x1f443ea887302fa 0x225c42b85210a6e) (w 0x154c556413b8856 0x4f63eb85db0c0e 0x180a0ddc20f0429 0x38a09ec7d7027a)))))))) (q (q (q (q (q (q (q (w 0x852052c0a5030a 0x79c37341d5840a 0x181c2ec85db0423 0x1eb2113c7d70c02) (w 0xaf4410423985a2 0x1d545828aa48477 0x1db411d871f04f2 0x8f616b87f88477)) (q (w 0x47402c423f857a 0x8ec11f80890fae 0x2263ea876d015a 0x163c4fe80290191) (w 0x6f413381ff0976 0x642014c4ed0a66 0x562064c2851296 0x64202ec2e700ba))) (q (q (w 0xa1c142815b019a 0x1743ec85890ac2 0x13b43b68533053e 0x2b404487830fa2) (w 0xa43aa405d8faa 0x1f543e8876d00ba 0x226161880280bb 0x4f40a085d90205)) (q (w 0x160c3b68a290fae 0x17da066c7d100ba 0x56e29e81598592 0x1f5c0c8c2090421) (w 0x854096842b02b6 0x4b60fe820503e2 0x1f62051c1e70145 0x1f4402e80cd025a)))) (q (q (q (w 0x7c40d2405d8eda 0x4b651487d0819b 0x7fe02e85830f01 0x1d540ff80170fb1) (w 0x148411b889683ff 0x54c3eb81cd01ba 0x1f6206ec05d03fe 0x3760ff80dd00ce)) (q (w 0x1b320a9c1f30349 0x72c0728abb022a 0x39602781cd054a 0x160c00b87810fb1) (w 0x37438f80e50eaa 0x148444b401780ba 0x1db42a787d70592 0x18430040dd80ba))) (q (q (w 0x5bc09d873a822b 0x171c2fa86f30f2e 0x7f40a2413b8592 0x1d540e6814587a2) (w 0x225c2a081cf0276 0xb2428080170c12 0x4543eb85c70eda 0x51209dc05d01ba)) (q (w 0x140400b860903b2 0x257c09d80dd00ba 0x4ec3c182d70eda 0x37609d8234802f) (w 0x3740ec83d10281 0x4ec00b87d7027a 0x28a00bc05d0a02 0x862051c20903e2))))) (q (q (q (q (w 0x186c2ca85c5134e 0x5f44af82d10c3a 0x37613282c90602 0x1f5c003c0a3000d) (w 0x5c3ec876d01ba 0x7c402e85030eaa 0x362051c0170fb2 0x186c0ce85c50bc6)) (q (w 0xc040be895f05a2 0x1c7a06ec2c904ca 0x64c13b807500ce 0x1d540e6829f146a) (w 0x1743b687d701ba 0x1c05180170fb2 0x7c402e80170fb2 0x1b32003c0170fb2))) (q (q (w 0x5e50488451586 0x156c02780990285 0x1db427982670b12 0x1d600387d500ba) (w 0x1d42908537044d 0x1d600387d50eda 0x1c7c05682c71041 0x1db403a875501ca)) (q (w 0x1d639d805d000e 0x16609f806100b1 0x16f414483c50009 0x28e074804f0542) (w 0x1c7c03380030ea9 0x1db409f87970146 0x1643eb80070faa 0x282001c05d00ea)))) (q (q (q (w 0x15ac3b640a3832a 0x1d402c87d70faa 0xc3ec805d000e 0x1db429b81c28007) (w 0xc2e287d70faa 0x174003807500b2 0x18042a681908007 0x16602e80610c06)) (q (w 0x1f5c02ec00912f9 0xc27380ad00b2 0x1e5c3b680070faa 0x6fc2ff40038de6) (w 0x1d608d886880b3 0x2c40828047073d 0x2b603782a5008f 0x1aea058c1e30e8d))) (q (q (w 0x20ac32f8a310082 0xc9402784c081bb 0x7341e840e5839a 0x406e87d88237) (w 0x2b6056872b053e 0x3760378407024d 0x49e0d781fd0425 0x4ee1e0832702e9)) (q (w 0xf2408e8061016d 0xf040ba413d8002 0x65c0c780a0828b 0x1bc1018124831f) (w 0x77c0e2820c8323 0x4960cb81248327 0xe7c0c8406980d2 0x414151820300d2)))))) (q (q (q (q (q (w 0x1bc10180a680d3 0x45e0d98116814f 0x4820c8c093073d 0x40407081910802) (w 0x2a3c0ba40e18542 0x5dc07082031426 0x4041508093073e 0x40410183ea81c3)) (q (w 0x3860ce80e102f6 0x231402382570099 0x492023c2a1033a 0xa4c12b80a1009a) (w 0x11e0708046809b 0x2862aa854d0035 0x10a2053c507014d 0x55c3b8410182e2))) (q (q (w 0x229a090c4f109d6 0x3cc34c4125888e 0x1c446741719056 0x3c401c83bd102a) (w 0xf0411982b680e3 0x5de1ee876707c6 0x16b4498855b0c1d 0x16fc25d84b90a42)) (q (w 0x27c3a781a90242 0xf8c1e083150342 0x6cc0ab877107ba 0xfe40f180f10072) (w 0x213201cc0710ef2 0x1dc40f183e3062a 0xe407881b30336 0x4a40cf4039835e)))) (q (q (q (w 0x2314070804c80e3 0x13610182a111d2 0x7940454015802a 0xb4405287790bc6) (w 0x1b7401880e30eea 0xc63b881850eca 0x1b8c27481e9119d 0xc61de803102ce)) (q (w 0x10341be8567021d 0x243c307861101fe 0x26444cb89db112e 0x1d8c06f82d7018e) (w 0x171c2df87650dba 0x5da052c7770ef2 0xe416881e3035e 0x3c078869b014a))) (q (q (w 0x543b68a7f0e26 0xc43a4400f8e92 0x43a018c1af0596 0x2d407f84390a52) (w 0x9bc13684310bea 0xbf418082d505a6 0x41c2e084eb0be6 0xef40f883e90662)) (q (w 0x6bc16587650dba 0xc43b180a50b9a 0x1d24007872f030a 0x543b68a7f0e26) (w 0x5c456d400f8eee 0x3c018c29f0cbe 0xa1a007c0150eda 0x24201cc69901e6))))) (q (q (q (q (w 0x35c4644091812e 0x20ac01c81a7050e 0x1c4c2fc872f030a 0x255c0cf40398eda) (w 0xfcc0df8163077a 0xe6142876d0072 0x33a052c69b0e5d 0x55441482b70946)) (q (w 0x1ec43ca82d10bba 0xa3c1f540b58ed6 0x33c15d82b700f2 0x1d8c2ee88290946) (w 0xef400c813f12e2 0x44c07d80908033 0x1aac017860080f3 0x643bc811d0c42))) (q (q (w 0xfe405a877500f2 0xe40188749077a 0x1c4c00780a5030a 0x6600a876d14fe) (w 0x6bc0df83bd033d 0x543b6800f0032 0x67c09d83e28033 0xa04017c1bf035e)) (q (w 0x29fc00780390032 0x204a018c0150eda 0x1db400c80310356 0xd44674031802a) (w 0x16e42ec85db013e 0xe400c82810062 0x543b68a7f001e 0x560d7889a801f)))) (q (q (q (w 0x12d4317849308d1 0xc60d887c08033 0x37201ac001016d 0xb201cc0ed054a) (w 0x6bc0b340798176 0x2d60f28136814b 0x29437185011179 0x27c1f040b783fa)) (q (w 0x31e2dc85d90bb6 0x2fa051c18d0145 0x92456640bf80a2 0x8b4114856e819f) (w 0x22629e808881af 0x20ac29580410d89 0x852020c1ef0cbe 0x7c40d88819066e))) (q (q (w 0x4ca06ec1bf1136 0x85206fc1fd0376 0x1e82070c1fd03ca 0x1ea07fc9c303c2) (w 0x60a03dc0ff03ce 0x439140ff81f6 0x4c00d830e820f 0xefc3fd410f803a)) (q (w 0x4a601a8a668243 0x8a099c1bf0c09 0x492090c5550242 0x12d40118315035e) (w 0x164290854b0aa6 0x138c24980c1036e 0x158441a800e824b 0x49627181250e4e))))))) (q (q (q (q (q (q (w 0x12ec0b583c11395 0x23ec0d981c5159e 0x6fc1e480290e22 0x3c29984ed0182) (w 0x4940d78070826f 0x152c2a98023077e 0x4dc39381b700b2 0x26f2011c0c1037e)) (q (w 0x6bc0604071836e 0x1c8c2a68120824b 0x49406081bf0046 0x3040b180c10266) (w 0x17d4215877c8047 0x30442b87230b8e 0xef401187290592 0xb6406240238182))) (q (q (w 0x3a060c5c7039e 0x26446540238046 0x25c0a140c583a2 0x794066409780a2) (w 0x8240f38478819b 0x22c10280788243 0x8c395407983e2 0x144c112408b8362)) (q (w 0x1cac30086030242 0x22e0458023023a 0x37e0df83bd01bd 0x38610481f301c1) (w 0x4860fe85010b49 0x7a092c82b15bd 0xa1200fc65f108a 0x49614f87d5024a)))) (q (q (q (w 0x49209bc0010fa9 0x7a092c7270002 0x7e09282a5148e 0x1c9a088c2c90221) (w 0x1b3a092c137009a 0x6c00981378256 0x41e08387d08277 0x1d7209dc01d0275)) (q (w 0x43eb4143803e 0x7ac03541558e52 0x55e164887280d7 0x68c0db811d0441) (w 0x1fdc0ab800e82cf 0x59e056876102ce 0x40c280b10fb1 0x1f6403987468163))) (q (q (w 0x59c00081850162 0x2c616480ee80e7 0x3be000804d0e1d 0x62c04284691489) (w 0x5a40af86690d8e 0x1cd44be8301029a 0xb2413580110086 0x39439f40438a6e)) (q (w 0x3bc39d84df09da 0x3bc020873a810b 0x99427980088083 0x2a643a240e592be) (w 0x6a4048874301ca 0x3cc09580ff034e 0x20ac14382850e1e 0x1cec39986d50ffa))))) (q (q (q (q (w 0x4ac0b5409181de 0x39e07680e701e6 0x3bc39d8113050e 0x1e642d582d1052e) (w 0x3c020872d0122 0x142c18d80188083 0x1f4234873f069a 0x1aa41aa80570292)) (q (w 0x3e433f86730d8e 0x276c09a8173011e 0xb5c16a82a10e1e 0x1b543b582fb1322) (w 0x9bc27980ef0e76 0x15e14f872c8033 0x47439887990479 0x1cec1de88131052))) (q (q (w 0x15a047c0fb01de 0x1cba00cc2bd0032 0x15e3a28743011e 0x25f439680850011) (w 0x3bc39986d501ca 0x1cbc02b800984d6 0xa439f40578e86 0x542042c0ef03a2)) (q (w 0x1cb404281d3028a 0xa2c14f80ef0e76 0x1d142ee805701ce 0x1cbc00c87310012) (w 0x104077873b0e86 0x3bc0a7873a8013 0x6c402c40098012 0x153405287a08033)))) (q (q (q (w 0x3bc39d80190062 0x1ee4073401980c2 0x1ac2018c3bd1186 0x9ac00c87470ac2) (w 0x87c038874309ce 0x6600480ef00c2 0x1cc40d783070061 0x10ac206892105ae)) (q (w 0x1704399890f0392 0xb24077873b0012 0x17a018c0190e8a 0x10ac26183e103a2) (w 0x17d419687a10a42 0x17142f085df0be6 0x3bc39d85b70b72 0x15e135805c8083))) (q (q (w 0x1e405b405d89ce 0x1040f281af03fa 0xc4077873b0e8e 0x1ccc36a805d0e86) (w 0x1d14164800901de 0xaa00cc00f0032 0x1d12015c85b0a96 0x1cfc290853d013a)) (q (w 0xaa018c72f0032 0x70c3a2402b8c42 0x10ac39780310056 0x172015c4110816) (w 0x1cbc07787330daa 0x6bc06e40418012 0x1d14077873b00bf 0xae01587430082)))))) (q (q (q (q (q (w 0x1cfc29980310e85 0x27c2018c72f0032 0x1a5c357843f0592 0x341bb831b00b6) (w 0x138c0778733096a 0x6439f80090926 0x17c3a2400d8e5e 0xac018800c8083)) (q (w 0x56c020400d8856 0x6439f80ef0e76 0x1cc2006c00d0e5e 0x1d0c16b81b71592) (w 0x2406b826b05fa 0x1cbc5148745043e 0x6439f800d0e8e 0x1394396402b81de))) (q (q (w 0x17741e385210076 0x1d1410f80090f32 0x6439f872f1452 0x343a382d101de) (w 0xae01582ff0602 0x3bc10f81270e75 0x138c2a38743036e 0x1cbc51487450012)) (q (w 0x6439f800d0e8e 0x772004c02b02fa 0x27b410d89a101a2 0x3629981bd0092) (w 0x6f4278856f0b12 0x1fd400782670a66 0x1d84023872b00e6 0x1b8a00cc7eb015a)))) (q (q (q (w 0x6400087d9037e 0x3a00cc0470e56 0x1cc3fa800101ca 0x1fdc3d7870b0e56) (w 0x11c05687610032 0xae0f180088033 0x3f42a981f30095 0x640fe80bf034a)) (q (w 0x352018c3c9006a 0x85407e8553035a 0x7f40d7805902ba 0xc60188007037e) (w 0x169401b80b30101 0x11641d486a307c2 0x1c4c1809f0aa6 0x16e42ec813d0bb6))) (q (q (w 0x31c41840318062 0x400380f108ba 0x1e01889170116 0x1a018c1530031) (w 0x138c26f84ad036e 0x4a2003c4ed0286 0x13b40a184ad029e 0x2243a5403789c6)) (q (w 0xdc00c81e50066 0x138c0a180070ebe 0x245c004400789da 0xde07880088067) (w 0x1060db805f0005 0x10400082030115 0x11e2eb80cc8083 0x10405a80e10d7d))))) (q (q (q (q (w 0x29a024c5530a9e 0x6c09d8983061e 0x2d4070801d0026 0x154c290804109ca) (w 0x11e0238049001e 0xfa2024c04101c1 0x6c18781750082 0x2d40248013003a)) (q (w 0x43aa404183e2 0x1040f3809c8093 0xd43e84041808e 0x6401a8002808f) (w 0x37a020c1b70082 0x1060db8041035e 0x1042a781b70229 0x12e10781d48083))) (q (q (w 0x1fca02cc1e91165 0x6202dc07709ba 0x16ec02c405f83e2 0x2a44451810f008a) (w 0x6bc19281fd0a02 0x79400c4045814a 0xb5c3fc800e80b3 0x1c63eb80031122)) (q (w 0x1c603882bd001d 0x18140ed81ed08bd 0xc2ee81390142 0x1ce3eb80710f06) (w 0x88c36681d10079 0x50410481e10156 0x6d4411808a807b 0x1f5c0078009058e)))) (q (q (q (w 0x1dc15080f480ef 0x74409b407980e6 0x5e00b82851412 0x1dc03c8a6100c9) (w 0x5e3eb8073002e 0x19425183c30941 0x1554373801700fe 0x1cc01e83c712e6)) (q (w 0x5e3eb80710f06 0x17740818029001d 0x1c43c180170fa2 0xb4401d40178fae) (w 0x1e0c00b87550bba 0x322014c7d700e2 0x1fe41638009053e 0xa4020800f024a))) (q (q (w 0x5e3eb80170eaa 0x8141e1829b07d5 0x26c04986e703ea 0x46c0e68021038e) (w 0x182400186290a06 0x1e0a014c0170bd6 0x26ac0be80090216 0xdf4007887302de)) (q (w 0x17cc29085f50856 0x18a401487550182 0x18243cb86f30006 0x5c11b85c70bd6) (w 0x5e0078017025a 0x62014c00300b2 0x1a438f403b85ce 0x6f42b7800c807b))))))))) (q (q (q (q (q (q (q (w 0x14cc2768017106a 0xf2006c00f0fa2 0x1d5400b801900ce 0xa4092400d801a) (w 0x29b4098400d801a 0x177c2f086e70f06 0x178c00680610fae 0x62014c0170032)) (q (w 0x44c366403d812e 0xa42de83c5023e 0x36006804f018a 0x1bcc3cb805d001d) (w 0x6c43eb800d024a 0x5c00c800303ca 0x5e0b68018801b 0xfaa014c1b10031))) (q (q (w 0x22032c10903f6 0x18c00640678146 0xd601a800c80c7 0x16a038c501038d) (w 0x3dc03a405b895a 0x1d6281811a80e7 0x1a03bc29f0325 0xb1c013400789e2)) (q (w 0x1e61fc881e804f 0x6203fc5e30031 0x178400c40818bbe 0x1460288018810b) (w 0x62047c5730031 0x187400c409183ee 0x25e30d80188127 0x6204dc6170031)))) (q (q (q (w 0x3a400440198c3e 0x261058008813b 0x6204fc13f0331 0x1e2051c07f0076) (w 0x5e4080407980be 0x2040878052814b 0x602029c5b7010a 0xc40da87b9021a)) (q (w 0x10420f841d0152 0x21404086be8063 0x26e02f809a814f 0x7342ac40a98a26) (w 0x2404a81548157 0x1484215813b040e 0x2b602085130716 0x144c02080ab00d9))) (q (q (w 0xb1c031406d8b26 0x164423280310792 0xe2c020800f00da 0x56403d40318792) (w 0x148421580310012 0xf7a018c513001e 0x4c00e801b02ea 0x81c0eb80ed065a)) (q (w 0x15642c880310006 0xe28980410716 0x1041c580450ab1 0x14842fb40138a26) (w 0x4ec004800f059a 0x10ac001838b0a26 0x104001801302aa 0x18c163800e8007))))) (q (q (q (q (w 0xc15080ac8027 0x6e02f89fe8007 0x17c1f482030275 0x16e40428081021e) (w 0xc02c838b0136 0x76000800c8007 0xb2c03140318046 0x81c009800880c7)) (q (w 0x10ac49740138006 0x63a036c0030a42 0x1bc152803900e6 0x7e44d082308073) (w 0xc040c3817f13de 0x13c40de82650ade 0x138c4794073858e 0x1bc1a283150072))) (q (q (w 0x1d7c28381af03fa 0x1fa401a802b00e6 0x4c007858300b6 0x1b402085210006) (w 0x52c06186348073 0x9a411580b9028e 0x6e40e082d905b6 0xb1c2b782fd0602)) (q (w 0xe40118185029e 0x3c3f480350056 0x1b438387ab00b6 0x160c29080030026) (w 0xb3a001c42b0082 0x4e01a88451412 0xdc015c02b1185 0xa1c32f80e68073)))) (q (q (q (w 0x7bc01a8ac700b7 0x614546800e80db 0x1d7c01a87290072 0x1b601a8a7f00da) (w 0x2a32037ca7f0069 0x15841174073830a 0x1f9c290826f0b12 0x6fc0b18133049a)) (q (w 0x1d6401a81af0082 0xf8c003811680f7 0x2ae01b800f0516 0x6140138a8d0285) (w 0x1bc01180ab001e 0x6fc02081af00f6 0xd40b181330a42 0x714145402780da))) (q (q (w 0x464073402f805e 0x1b40138035005e 0xbe02f8096804f 0xd604e8037020d) (w 0x28c15b8055052d 0x29ca01bc07f0076 0xac0834055806a 0x243a015c055006a)) (q (w 0x1fa4007842b058e 0x26a01ac02b037e 0x16f402e851913a6 0x1bec1de805f01a6) (w 0xd405383c90f3e 0x1afc0df87e9001e 0x20c01ac20703d2 0x154411872280ab)))))) (q (q (q (q (q (w 0x3c01582c70eb2 0x1f9c032802080ab 0x71400780270ad6 0xd41de81af033e) (w 0xcec03b402180aa 0x6c00a80e70672 0x15401080351186 0x6e0758a72802b)) (q (w 0x1a40ce82390eb1 0x8600a8107001e 0x843c3803b0831 0x8600a8047020e) (w 0x11c083803b0339 0xb1c01f4035802a 0x843f48035086e 0x3c0158015001a))) (q (q (w 0x860828078802b 0x26a015c0910431 0x1ca201ac081011e 0xe4006403b8116) (w 0x44401d803f8002 0x11e0268015001e 0x11c38880390091 0x2f404f4047809a)) (q (w 0x21410380a5042e 0x6bc09180350276 0xd602f8079077a 0xec16584371511) (w 0x171435940558002 0x5f407182d1012e 0x16402f8205005a 0x154393803b03fa)))) (q (q (q (w 0x40268015008e 0x860108055801a 0x5427880b1001d 0x3c039803a80cb) (w 0x86023802100ca 0xf2436c874d00ad 0x29fc01a4007800e 0x8402380070286)) (q (w 0x11e02a8015001e 0x11c02c80070285 0x3c010801500aa 0x11840548556800f) (w 0x104014811d0c02 0x1e01080070ebe 0x161c2ad80170031 0x17c03f83a50402))) (q (q (w 0x660348006802f 0xec01b80890e29 0x6402f829f0002 0x340038015001e) (w 0x1c14f805a8033 0x16401a40078032 0x1c51480148033 0x540138006802b)) (q (w 0x5603e8007801e 0x1a010c505000d 0x140c0034027839a 0xd626280068053) (w 0x1a01bc4bf000d 0x152400340418982 0x1564888006808f 0x1a02bca09000d))))) (q (q (q (q (w 0x12f40034005800a 0x19604c800680b7 0x1a027c04f000d 0x234003406980ea) (w 0x186030800680db 0x1a037c0a1000d 0x1ac00340738242 0x116022800680d7)) (q (w 0x1a038c071000d 0xa400f400782a2 0xa6027803c803f 0xf6030824b00dd) (w 0x1c42037c537001d 0x5401840498092 0x3a03bc03300eb 0x3400087170086))) (q (q (w 0x1dc0aa8029024a 0x252000c033002a 0x54006843700de 0x1d400a8029024a) (w 0xa600a81550002 0x54009801500c5 0xa8442240138542 0x4bc02981648087)) (q (w 0x194027805100aa 0x144065812480a3 0x4c00d800f0086 0x4e00a800d086e) (w 0xa8402180570dad 0x401480130036 0xcc00e808a8003 0x12009c001002a)))) (q (q (q (w 0x1602d8041007a 0x22c1fa80db07a9 0xc540368015001a 0x13c0328013000a) (w 0x40308007076e 0x1629080348003 0x16dc2cb8593006d 0x1e02f802f0126)) (q (w 0x8a009c0450061 0x21cc0a14015807e 0x3c0c282c711d6 0x4e0118013002a) (w 0x9d40c480670055 0x12c09d401580b2 0x542d2806b008e 0x56009805903fa))) (q (q (w 0x5403880090275 0x173406780868013 0x50a00ac0010b5a 0x21cc00988eb0032) (w 0xe400782c7030a 0x17402287268033 0x1b4438b83c9001e 0x6600080190076)) (q (w 0x8401380690011 0x25f40af80ae8013 0x139c135853711d6 0x24393401b8002) (w 0x17ac12186d10036 0x260078019003a 0x17dc00f83150009 0x2421b80cb122a))))))) (q (q (q (w 0x17ac121800d004e 0x160078019003a 0x90c15385cd01b1 0x62a004c01d0bd6) (w 0x5843338013004a 0x444f881690d1e 0x17ac121800b0e2e 0x244af815f001a)) (q (w 0x1c44007815702fa 0x2600c801d000a 0x2435983630029 0x13ac0ab895f02be) (w 0x90c00780050e22 0x342e080130bd6 0x400c801d0da2 0x1600c801d0076))) (q (q (w 0x173410e80170e29 0x17dc2f9817d0856 0x139c13585370602 0xec009805f07e6) (w 0x74002808b0486 0x6000800f0032 0x12405d8027000d 0x5f4001887300e6)) (q (w 0x1640fe802d042a 0x90c00780010e4e 0x141f9808b00be 0x1340098019003a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h32 h48 h58 h60 h64 h86 h90 h91 h94 h100 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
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
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2478410 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z997,(R u107 (R u100 Z2258 100) 107),(R (R Z3206 u94 94) u122 122)⟩,⟨(R (R Z294 u69 69) u86 86),(R u90 Z1328 90),Z2474,Z3559⟩,⟨(R u91 Z525 91),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u100 Z2685 100),Z3930⟩,⟨(R u32 Z764 32),(R u101 Z1932 101),Z2858,Z4055⟩⟩,⟨⟨Z35,Z1064,(R u101 Z2311 101),Z3292⟩,⟨(R u71 (R Z333 u69 69) 71),(R u91 (R u90 Z1423 90) 91),(R u121 Z2519 121),Z3665⟩,⟨Z595,(R u100 Z1750 100),Z2753,(R Z3953 u48 48)⟩,⟨(R u1 Z823 1),(R u101 (R u71 Z1999 71) 101),Z2909,Z4092⟩⟩,⟨⟨Z87,(R u7 Z1139 7),Z2356,Z3328⟩,⟨Z386,(R u32 Z1504 32),(R Z2591 u122 122),Z3816⟩,⟨Z667,(R u100 Z1868 100),Z2773,Z3975⟩,⟨Z883,(R u121 Z2100 121),(R u60 (R u57 Z3001 57) 60),Z4123⟩⟩,⟨⟨(R u100 Z180 100),(R u32 Z1187 32),Z2376,Z3443⟩,⟨(R u90 Z469 90),(R Z1579 u27 27),Z2648,Z3907⟩,⟨(R u7 Z714 7),(R u101 Z1895 101),Z2811,Z3998⟩,⟨Z947,(R Z2168 u122 122),(R u121 Z3143 121),(R Z4151 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1011,(R u100 Z2267 100),Z3211⟩,⟨(R u7 Z311 7),(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2484,Z3608⟩,⟨(R u107 (R u91 Z538 91) 107),(R u37 (R u1 Z1677 1) 37),Z2700,Z3936⟩,⟨(R u32 Z775 32),(R u101 Z1938 101),(R (R Z2881 u64 64) u184 184),Z4060⟩⟩,⟨⟨(R u1 Z39 1),Z1087,Z2325,(R (R Z3312 u96 96) u124 124)⟩,⟨(R u7 Z340 7),(R Z1469 u157 157),(R u121 Z2532 121),Z3689⟩,⟨Z599,(R u100 Z1754 100),Z2758,Z3958⟩,⟨(R u65 Z843 65),(R u100 Z2049 100),(R u57 Z2921 57),Z4096⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u7 Z1149 7),Z2362,Z3373⟩,⟨(R u1 Z402 1),(R u32 Z1515 32),Z2607,Z3825⟩,⟨(R Z677 u142 142),(R u37 Z1874 37),Z2780,(R Z3980 u86 86)⟩,⟨(R u90 Z899 90),Z2117,(R u57 Z3110 57),Z4129⟩⟩,⟨⟨Z184,(R u32 Z1196 32),(R (R Z2404 u43 43) u48 48),Z3472⟩,⟨(R u90 Z478 90),Z1594,Z2654,Z3913⟩,⟨(R u7 Z723 7),(R u101 Z1901 101),Z2821,(R Z4006 u86 86)⟩,⟨(R u91 Z958 91),(R (R u107 Z2217 107) u123 123),Z3155,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1022,(R u37 Z2284 37),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u71 Z319 71),(R u91 Z1375 91),Z2488,Z3613⟩,⟨Z557,(R u101 (R u65 Z1703 65) 101),(R u37 Z2716 37),Z3940⟩,⟨Z795,Z1957,Z2887,Z4082⟩⟩,⟨⟨(R u1 Z45 1),(R Z1097 u150 150),Z2339,Z3318⟩,⟨(R u71 Z362 71),(R Z1473 u157 157),Z2551,Z3746⟩,⟨Z628,Z1765,Z2765,Z3964⟩,⟨(R Z859 u89 89),(R u100 Z2054 100),(R u57 Z2926 57),Z4102⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1167 71),Z2368,Z3385⟩,⟨(R u65 Z424 65),Z1553,(R Z2619 u179 179),Z3895⟩,⟨Z687,(R u37 Z1880 37),Z2791,Z3988⟩,⟨(R u90 Z910 90),(R (R Z2138 u58 58) u170 170),(R u57 Z3117 57),Z4134⟩⟩,⟨⟨Z188,(R u32 Z1202 32),(R u107 Z2414 107),Z3500⟩,⟨(R u90 Z485 90),(R Z1603 u96 96),(R u60 Z2662 60),Z3920⟩,⟨(R u71 Z742 71),(R u37 Z1907 37),Z2833,(R Z4011 u86 86)⟩,⟨Z976,(R (R u107 Z2222 107) u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1032,(R Z2299 u173 173),(R Z3259 u123 123)⟩,⟨(R u71 Z328 71),(R (R u91 (R Z1390 u89 89) 91) u123 123),(R u57 Z2499 57),Z3645⟩,⟨(R (R Z571 u28 28) u140 140),Z1732,(R u101 Z2738 101),Z3947⟩,⟨(R Z805 u96 96),(R u37 (R u7 Z1973 7) 37),Z2896,Z4086⟩⟩,⟨⟨(R u65 Z67 65),(R Z1101 u150 150),Z2349,Z3323⟩,⟨(R u71 Z367 71),(R (R Z1496 u89 89) u94 94),(R (R Z2565 u58 58) u178 178),Z3757⟩,⟨Z644,(R u100 Z1847 100),Z2769,Z3970⟩,⟨Z871,(R u57 Z2070 57),(R u121 Z2940 121),(R Z4119 u48 48)⟩⟩,⟨⟨Z158,(R u71 Z1174 71),Z2372,Z3424⟩,⟨Z444,(R u32 Z1562 32),(R Z2644 u123 123),Z3899⟩,⟨(R Z703 u94 94),(R u101 Z1889 101),(R Z2804 u86 86),Z3993⟩,⟨Z921,Z2145,(R u121 Z3136 121),Z4139⟩⟩,⟨⟨Z284,(R (R Z1229 u86 86) u96 96),(R u107 Z2427 107),Z3525⟩,⟨Z494,(R u32 Z1620 32),Z2677,(R Z3926 u48 48)⟩,⟨(R u71 Z749 71),(R u37 Z1911 37),Z2841,(R Z4016 u86 86)⟩,⟨(R (R Z992 u28 28) u148 148),(R u107 (R u100 Z2251 100) 107),Z3186,(R (R Z992 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1001,(R u100 Z2260 100),(R (R Z3207 u94 94) u122 122)⟩,⟨(R (R Z296 u69 69) u86 86),(R (R u90 (R Z1335 u89 89) 90) u94 94),Z2476,Z3599⟩,⟨(R u107 Z526 107),Z1659,Z2686,Z3931⟩,⟨Z769,(R u101 Z1934 101),Z2859,Z4056⟩⟩,⟨⟨(R u1 Z36 1),Z1067,(R u101 Z2313 101),Z3293⟩,⟨Z334,(R u91 Z1428 91),(R u121 Z2523 121),Z3666⟩,⟨Z596,(R u100 Z1751 100),Z2754,Z3954⟩,⟨(R u1 Z825 1),(R u101 (R u71 Z2000 71) 101),Z2910,Z4093⟩⟩,⟨⟨Z88,(R u7 Z1145 7),Z2358,Z3351⟩,⟨(R u1 Z392 1),Z1509,(R Z2592 u122 122),Z3820⟩,⟨(R Z673 u142 142),(R u100 Z1869 100),Z2774,Z3976⟩,⟨(R Z889 u26 26),(R u121 (R u107 Z2102 107) 121),(R u57 Z3010 57),Z4124⟩⟩,⟨⟨Z181,(R u32 Z1191 32),Z2377,Z3446⟩,⟨Z470,(R u91 Z1590 91),(R u60 Z2649 60),Z3908⟩,⟨(R u7 Z716 7),(R u101 Z1896 101),Z2813,(R Z4001 u86 86)⟩,⟨(R u91 Z948 91),(R Z2169 u122 122),(R u121 Z3144 121),(R Z4152 u48 48)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1018,Z2276,Z3225⟩,⟨(R u7 Z315 7),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z2485,Z3609⟩,⟨Z546,(R u37 (R u1 Z1678 1) 37),(R u37 Z2703 37),Z3937⟩,⟨(R Z780 u48 48),(R u101 Z1939 101),(R (R Z2883 u64 64) u184 184),Z4061⟩⟩,⟨⟨(R u1 Z41 1),Z1088,Z2329,(R (R Z3315 u96 96) u124 124)⟩,⟨(R u7 Z341 7),(R Z1470 u157 157),Z2537,Z3690⟩,⟨Z618,Z1755,Z2760,Z3959⟩,⟨(R u65 Z847 65),(R u100 Z2050 100),(R u57 Z2922 57),Z4099⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1161 71),Z2365,Z3380⟩,⟨(R Z410 u137 137),(R u32 Z1516 32),(R Z2615 u179 179),Z3854⟩,⟨(R Z678 u142 142),(R u37 Z1875 37),Z2781,Z3983⟩,⟨(R u90 Z904 90),Z2124,(R u57 Z3111 57),Z4130⟩⟩,⟨⟨(R u100 Z185 100),(R u32 Z1197 32),(R u107 Z2409 107),Z3488⟩,⟨(R u90 Z480 90),Z1595,(R u60 Z2656 60),Z3914⟩,⟨(R u71 Z736 71),(R u101 (R Z1904 u69 69) 101),Z2824,(R Z4007 u86 86)⟩,⟨(R u91 Z961 91),(R (R u107 Z2219 107) u123 123),Z3158,Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1023,(R u37 Z2285 37),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u71 Z320 71),(R u91 Z1384 91),(R u57 Z2490 57),Z3632⟩,⟨Z564,(R u101 (R u65 Z1704 65) 101),(R u101 Z2729 101),(R Z3941 u86 86)⟩,⟨Z797,Z1958,Z2889,Z4083⟩⟩,⟨⟨(R u65 Z63 65),(R Z1098 u150 150),Z2346,Z3319⟩,⟨(R u71 Z363 71),Z1493,Z2560,Z3752⟩,⟨Z631,(R (R Z1787 u36 36) u43 43),Z2766,Z3966⟩,⟨Z864,(R u100 Z2055 100),(R u57 Z2928 57),Z4114⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1169 71),Z2369,Z3386⟩,⟨(R u65 Z431 65),(R u32 Z1555 32),Z2627,Z3896⟩,⟨(R Z699 u94 94),(R u37 Z1883 37),Z2793,Z3989⟩,⟨(R Z913 u86 86),(R (R Z2140 u58 58) u170 170),(R u57 Z3118 57),Z4135⟩⟩,⟨⟨Z247,Z1205,(R u107 Z2415 107),Z3501⟩,⟨(R u90 Z486 90),(R u32 Z1608 32),(R u60 Z2665 60),Z3921⟩,⟨(R u71 Z745 71),(R u37 Z1908 37),Z2834,(R Z4012 u86 86)⟩,⟨Z982,Z2223,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1046 u5 5),(R u101 Z2304 101),(R Z3260 u123 123)⟩,⟨(R u71 Z330 71),(R (R u91 (R Z1391 u89 89) 91) u123 123),(R u57 Z2503 57),Z3651⟩,⟨(R (R Z572 u28 28) u140 140),(R Z1734 u36 36),(R u101 Z2742 101),Z3949⟩,⟨Z811,(R u37 (R u7 Z1974 7) 37),Z2906,(R Z4089 u48 48)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1102 u150 150),(R Z2351 u48 48),Z3324⟩,⟨(R u71 Z368 71),(R (R Z1498 u89 89) u94 94),(R (R Z2567 u58 58) u178 178),Z3767⟩,⟨(R Z647 u69 69),(R u100 Z1848 100),Z2770,Z3971⟩,⟨Z876,(R u57 Z2074 57),(R u121 Z2942 121),Z4120⟩⟩,⟨⟨(R Z163 u36 36),(R u71 Z1175 71),Z2373,Z3425⟩,⟨Z453,(R u32 Z1563 32),(R Z2645 u123 123),Z3900⟩,⟨(R Z704 u94 94),(R u101 Z1890 101),Z2806,Z3994⟩,⟨Z924,(R Z2164 u122 122),(R u121 Z3137 121),(R Z4147 u48 48)⟩⟩,⟨⟨Z286,(R u57 Z1253 57),Z2432,Z3545⟩,⟨(R (R Z519 u27 27) u43 43),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u100 Z2679 100),Z3927⟩,⟨(R u71 Z751 71),(R u37 Z1912 37),Z2843,Z4051⟩,⟨(R (R Z994 u28 28) u148 148),(R u107 Z2253 107),Z3187,(R (R Z994 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z1005,Z2262,(R (R Z3209 u94 94) u122 122)⟩,⟨(R u7 Z305 7),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z2482,Z3602⟩,⟨(R u107 (R u91 Z529 91) 107),(R u37 (R u1 Z1666 1) 37),(R u100 Z2689 100),Z3932⟩,⟨(R u32 Z770 32),(R u101 Z1936 101),Z2863,(R Z4058 u48 48)⟩⟩,⟨⟨(R u1 Z37 1),(R (R Z1072 u69 69) u86 86),(R u101 Z2316 101),Z3298⟩,⟨(R u7 Z335 7),(R u90 Z1434 90),(R u121 Z2525 121),Z3668⟩,⟨Z597,(R u100 Z1752 100),Z2755,Z3955⟩,⟨(R Z833 u145 145),Z2011,Z2911,Z4094⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1146 7),Z2359,Z3353⟩,⟨(R u1 Z398 1),Z1510,(R Z2593 u122 122),Z3823⟩,⟨(R Z675 u142 142),(R u100 Z1870 100),Z2776,Z3978⟩,⟨(R u90 Z892 90),(R u121 (R u107 Z2106 107) 121),Z3105,Z4125⟩⟩,⟨⟨(R u100 Z182 100),(R u32 Z1193 32),Z2380,Z3449⟩,⟨(R u90 Z472 90),(R u91 Z1591 91),Z2651,Z3911⟩,⟨(R u7 Z719 7),(R u101 Z1898 101),Z2815,(R Z4003 u86 86)⟩,⟨Z950,(R u107 Z2209 107),(R u121 Z3149 121),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1020,(R u37 Z2278 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u7 Z316 7),(R u91 Z1372 91),Z2486,Z3610⟩,⟨Z548,(R u101 (R u65 Z1692 65) 101),(R u37 Z2706 37),Z3938⟩,⟨Z788,(R u101 Z1940 101),(R (R Z2884 u64 64) u184 184),Z4063⟩⟩,⟨⟨(R u1 Z42 1),Z1091,Z2335,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u7 Z342 7),(R Z1471 u157 157),Z2541,Z3691⟩,⟨(R Z621 u5 5),Z1758,Z2762,Z3960⟩,⟨(R u65 Z849 65),Z2051,(R u57 Z2923 57),Z4100⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1163 71),Z2366,Z3382⟩,⟨(R u65 Z415 65),Z1520,(R Z2616 u179 179),Z3866⟩,⟨Z680,(R u37 Z1876 37),Z2784,Z3985⟩,⟨(R u90 Z905 90),Z2126,(R u57 Z3112 57),Z4131⟩⟩,⟨⟨(R u100 Z186 100),(R u32 Z1199 32),Z2411,Z3489⟩,⟨(R u90 Z482 90),(R u91 Z1597 91),(R u60 Z2658 60),Z3918⟩,⟨(R u71 Z739 71),Z1905,Z2829,(R Z4008 u86 86)⟩,⟨Z966,(R (R u107 Z2220 107) u123 123),Z3166,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1025,(R u37 Z2291 37),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u71 Z322 71),(R u91 (R Z1388 u89 89) 91),(R u57 Z2493 57),Z3633⟩,⟨(R (R Z569 u28 28) u140 140),Z1712,(R u101 Z2732 101),Z3944⟩,⟨Z799,(R u37 (R u7 Z1962 7) 37),Z2891,Z4084⟩⟩,⟨⟨(R u65 Z65 65),(R Z1099 u150 150),Z2347,Z3321⟩,⟨(R u71 Z365 71),(R (R Z1494 u89 89) u94 94),(R (R Z2562 u58 58) u178 178),Z3754⟩,⟨Z632,(R u107 (R u100 Z1799 100) 107),Z2767,Z3967⟩,⟨Z865,Z2057,(R (R (R u57 Z2929 57) u58 58) u185 185),Z4115⟩⟩,⟨⟨Z141,(R u71 Z1171 71),Z2370,Z3388⟩,⟨(R Z436 u89 89),(R u32 Z1556 32),(R Z2641 u123 123),Z3897⟩,⟨(R Z701 u94 94),(R u37 Z1885 37),Z2796,Z3990⟩,⟨Z917,(R (R Z2141 u58 58) u170 170),(R u57 Z3124 57),Z4136⟩⟩,⟨⟨(R Z269 u5 5),Z1215,Z2418,Z3506⟩,⟨Z488,(R u32 Z1609 32),Z2674,Z3922⟩,⟨(R u71 Z746 71),(R u37 Z1909 37),Z2837,(R Z4013 u86 86)⟩,⟨Z989,(R u60 Z2239 60),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1049 u5 5),(R u101 Z2307 101),(R Z3262 u123 123)⟩,⟨(R u71 Z331 71),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2511,Z3661⟩,⟨Z575,(R Z1735 u36 36),(R u101 Z2745 101),Z3950⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1988 71) 101),Z2907,(R Z4090 u48 48)⟩⟩,⟨⟨(R u65 Z70 65),Z1129,(R Z2353 u48 48),Z3326⟩,⟨(R u71 Z369 71),(R u32 Z1502 32),(R Z2588 u122 122),Z3810⟩,⟨(R Z651 u69 69),(R u100 Z1865 100),Z2771,(R Z3973 u48 48)⟩,⟨Z877,(R u121 (R u107 Z2093 107) 121),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4121⟩⟩,⟨⟨(R Z164 u36 36),Z1182,Z2374,Z3427⟩,⟨Z455,Z1568,(R Z2646 u123 123),(R Z3901 u86 86)⟩,⟨(R u7 Z707 7),(R u101 Z1891 101),Z2808,Z3995⟩,⟨(R Z943 u27 27),(R Z2166 u122 122),(R u121 Z3138 121),(R Z4148 u48 48)⟩⟩,⟨⟨Z288,(R u57 Z1254 57),Z2464,Z3551⟩,⟨(R u91 Z522 91),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2680,Z3928⟩,⟨Z758,(R u37 Z1913 37),Z2855,Z4052⟩,⟨(R (R Z995 u28 28) u148 148),(R u107 (R u100 Z2254 100) 107),Z3198,(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1007,(R u100 Z2264 100),(R (R Z3210 u94 94) u122 122)⟩,⟨(R u7 Z306 7),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z2483,Z3604⟩,⟨(R u107 (R u91 Z535 91) 107),(R u37 (R u1 Z1672 1) 37),(R u100 Z2692 100),Z3935⟩,⟨(R u32 Z772 32),(R u101 Z1937 101),(R (R Z2880 u64 64) u184 184),Z4059⟩⟩,⟨⟨(R u1 Z38 1),Z1083,(R u101 Z2317 101),Z3304⟩,⟨(R u7 Z339 7),Z1447,(R u121 Z2529 121),Z3670⟩,⟨Z598,(R u100 Z1753 100),Z2757,Z3956⟩,⟨(R u65 Z840 65),(R (R Z2033 u36 36) u48 48),(R u57 Z2919 57),Z4095⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u7 Z1148 7),Z2361,Z3372⟩,⟨(R u1 Z401 1),(R u32 Z1514 32),Z2594,Z3824⟩,⟨(R Z676 u142 142),(R u37 Z1873 37),Z2778,Z3979⟩,⟨Z894,(R u121 Z2109 121),(R u57 Z3106 57),Z4128⟩⟩,⟨⟨(R u100 Z183 100),Z1195,Z2382,Z3469⟩,⟨(R u90 Z476 90),(R u91 Z1592 91),(R u60 Z2652 60),Z3912⟩,⟨(R u7 Z722 7),(R u101 Z1899 101),Z2817,(R Z4004 u86 86)⟩,⟨(R u91 Z952 91),(R u107 Z2214 107),(R u121 Z3150 121),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1021,(R u37 Z2281 37),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u91 Z1373 91),Z2487,Z3611⟩,⟨Z551,(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),Z3939⟩,⟨Z791,(R u101 Z1941 101),(R (R Z2885 u64 64) u184 184),Z4064⟩⟩,⟨⟨(R u1 Z44 1),Z1094,Z2336,Z3317⟩,⟨(R u7 Z343 7),(R Z1472 u157 157),Z2547,Z3745⟩,⟨(R Z625 u5 5),Z1763,Z2764,(R Z3961 u86 86)⟩,⟨(R u65 Z856 65),Z2052,(R u57 Z2924 57),Z4101⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1165 71),Z2367,Z3384⟩,⟨(R u65 Z418 65),(R Z1525 u26 26),(R Z2618 u179 179),Z3868⟩,⟨Z685,(R u37 Z1879 37),Z2790,Z3986⟩,⟨Z906,Z2135,(R u57 Z3116 57),(R Z4133 u48 48)⟩⟩,⟨⟨(R u100 Z187 100),(R u32 Z1200 32),Z2412,Z3491⟩,⟨(R u90 Z483 90),(R u91 Z1598 91),Z2660,Z3919⟩,⟨(R u71 Z740 71),(R u37 Z1906 37),Z2832,(R (R Z4010 u48 48) u86 86)⟩,⟨Z970,(R (R u107 Z2221 107) u123 123),Z3178,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1028,(R u37 Z2294 37),(R Z3258 u123 123)⟩,⟨(R u71 Z327 71),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u57 Z2497 57),Z3635⟩,⟨(R (R Z570 u28 28) u140 140),Z1729,(R u101 Z2736 101),Z3946⟩,⟨Z802,(R u37 (R u7 Z1971 7) 37),Z2892,Z4085⟩⟩,⟨⟨(R u65 Z66 65),(R Z1100 u150 150),Z2348,Z3322⟩,⟨(R u71 Z366 71),(R (R Z1495 u89 89) u94 94),(R (R Z2563 u58 58) u178 178),Z3756⟩,⟨Z635,(R u100 Z1845 100),Z2768,Z3969⟩,⟨Z868,Z2064,(R u121 Z2939 121),(R Z4118 u48 48)⟩⟩,⟨⟨Z155,(R u71 Z1172 71),Z2371,Z3390⟩,⟨Z440,(R u32 Z1557 32),(R Z2642 u123 123),Z3898⟩,⟨(R Z702 u94 94),(R u37 (R Z1888 u5 5) 37),(R Z2802 u86 86),(R Z3992 u48 48)⟩,⟨Z918,(R (R Z2143 u58 58) u170 170),(R u121 Z3132 121),Z4138⟩⟩,⟨⟨(R Z270 u5 5),Z1227,(R u107 Z2420 107),Z3519⟩,⟨Z493,(R u32 Z1614 32),(R u100 Z2676 100),(R Z3925 u48 48)⟩,⟨(R u71 Z748 71),(R u37 Z1910 37),Z2839,(R Z4015 u86 86)⟩,⟨(R (R Z991 u28 28) u148 148),(R u107 Z2250 107),(R (R (R Z3184 u58 58) u64 64) u190 190),Z4167⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1060,(R u101 Z2310 101),(R Z3263 u123 123)⟩,⟨(R u71 Z332 71),(R u91 (R u90 Z1422 90) 91),(R u121 Z2516 121),Z3663⟩,⟨Z593,(R u100 Z1749 100),Z2748,Z3951⟩,⟨(R u1 Z819 1),(R u101 (R u71 Z1997 71) 101),Z2908,Z4091⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1137 7),Z2354,Z3327⟩,⟨(R u71 Z370 71),(R u32 Z1503 32),(R Z2589 u122 122),Z3811⟩,⟨Z652,(R u100 Z1866 100),Z2772,Z3974⟩,⟨Z880,(R u121 Z2096 121),(R u60 (R u57 Z3000 57) 60),Z4122⟩⟩,⟨⟨Z179,(R u32 Z1184 32),Z2375,Z3428⟩,⟨Z467,Z1569,Z2647,(R Z3902 u86 86)⟩,⟨(R u7 Z713 7),(R u101 Z1892 101),Z2810,Z3997⟩,⟨(R u91 Z945 91),(R Z2167 u122 122),(R u121 Z3142 121),(R Z4149 u48 48)⟩⟩,⟨⟨Z291,(R (R Z1256 u26 26) u27 27),Z2473,Z3555⟩,⟨(R u107 Z523 107),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u100 Z2683 100),Z3929⟩,⟨(R u32 Z761 32),(R u37 Z1915 37),Z2856,Z4054⟩,⟨(R (R Z996 u28 28) u148 148),(R u107 Z2256 107),(R Z3205 u122 122),(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
