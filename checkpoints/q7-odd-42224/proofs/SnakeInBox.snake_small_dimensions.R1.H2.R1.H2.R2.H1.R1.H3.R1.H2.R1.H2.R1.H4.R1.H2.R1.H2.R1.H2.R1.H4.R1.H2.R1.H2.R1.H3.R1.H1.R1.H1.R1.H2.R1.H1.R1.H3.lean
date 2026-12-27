import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2456843 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139649252048936) (lf 155653) (lf 155653)) (lf 7449468967) (lf 1531270608053633044) (lf 8389615675)) (node (node (lf 3288473609) (lf 15033172035) (lf 3288473609) (lf 3288473609)) (lf 12953526453) (lf 17114603743) (lf 3244303)) (node (node (lf 6375612447) (lf 138555109113976) (lf 6375612447) (lf 6375612447)) (lf 4362592289) (lf 132506789159081) (lf 3293515)) (node (lf 10847144907794593103878) (lf 876611) (lf 140203773485231) (lf 11543085063))) (node (node (node (lf 13221568645) (lf 102266661453876) (lf 13221568645) (lf 13221568645)) (lf 35737416622121) (lf 1794139) (lf 14093884496544365527102)) (node (node (lf 7674638256168252833928) (lf 123158724870216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12752216218) (lf 8302034753247350751392) (lf 3244321)) (node (lf 123705863938193) (lf 565315) (lf 62129722712109) (lf 3211615)) (node (lf 10920940888539839889416) (lf 7315529805) (lf 132507192107241) (lf 12885426200))) (node (node (node (lf 79791760605864921497911300) (lf 12482797626) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030849709) (lf 68725987057741) (lf 141304358772929)) (node (node (lf 116560313360516) (lf 16107823216) (lf 116560313360516) (lf 116560313360516)) (lf 8389140525) (lf 108203214782563847118569510) (lf 3178801)) (node (lf 1351717) (lf 117111747289221) (lf 132507057823917) (lf 3441003)) (node (lf 129204361732267) (lf 1712335) (lf 1007715) (lf 98966515908636))) (node (node (node (lf 95118293049477) (lf 12885549120) (lf 95118293049477) (lf 95118293049477)) (lf 8855301943827363070096) (lf 139103053717661) (lf 3195139)) (node (node (lf 88521223397525) (lf 131956428636256) (lf 88521223397525) (lf 88521223397525)) (lf 69823216705567) (lf 62129453998121) (lf 3522881)) (node (lf 99517145063557) (lf 12101532530700077023300) (lf 62129856929839) (lf 3408249)) (node (lf 95119232770189) (lf 123709085556881) (lf 1745077) (lf 94569274638376)))) (node (node (node (node (lf 1335429) (lf 11543273516) (lf 1335429) (lf 1335429)) (lf 11879702695) (lf 1827033) (lf 8255266875)) (node (node (lf 5436219409) (lf 15435874371) (lf 5436219409) (lf 5436219409)) (lf 16711688377) (lf 53332690051105) (lf 3490065)) (node (lf 53328528793625) (lf 141300197744825) (lf 7449976939) (lf 3244369)) (node (lf 127005338443943) (lf 1679555) (lf 9372026984762365821102) (lf 13422362631))) (node (node (node (lf 11074183301) (lf 109963242962996) (lf 11074183301) (lf 11074183301)) (lf 62125695672361) (lf 14967087323) (lf 140754603065534)) (node (node (lf 46730922074131) (lf 136352864600136) (lf 46730922074131) (lf 46730922074131)) (lf 4362559533) (lf 9445746396616225063072) (lf 3178789)) (node (lf 2617548835) (lf 1614019) (lf 62129722466349) (lf 3342687)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 141303419347177) (lf 647192))) (node (node (node (lf 110512261177481) (lf 13893058618) (lf 110512261177481) (lf 110512261177481)) (lf 97318390276241) (lf 105181121531399715726917660) (lf 141304224555201)) (node (node (lf 153933305774088) (lf 16913129596) (lf 153933305774088) (lf 153933305774088)) (lf 8389042205) (lf 130857454854310) (lf 3522869)) (node (lf 24741763391493) (lf 7822338331541218279556) (lf 139104127590605) (lf 3211631)) (node (lf 129205167055019) (lf 1712209) (lf 811059) (lf 13087506460))) (node (node (node (lf 918828892453732493) (lf 15302393920) (lf 918828892453732493) (lf 918828892453732493)) (lf 3959840803) (lf 9298167940976811344028) (lf 3326211)) (node (node (lf 121506572230805) (lf 15436906598) (lf 121506572230805) (lf 121506572230805)) (lf 106115691405487) (lf 128108608659625) (lf 3227973)) (node (lf 125905692565637) (lf 114912455598217) (lf 69826438324327) (lf 3506553)) (node (lf 130304007577765) (lf 132505178546321) (lf 8523800679) (lf 11274838056)))) (node (node (node (node (lf 1089541) (lf 116559775957036) (lf 1089541) (lf 1089541)) (lf 12819226795) (lf 15101272277) (lf 17249050861)) (node (node (lf 11879456909) (lf 16643981379) (lf 11879456909) (lf 11879456909)) (lf 1116998273120764072) (lf 1585320401457250336) (lf 3408153)) (node (lf 53328528777241) (lf 141300197695649) (lf 7449960491) (lf 3490133)) (node (lf 1035923583082487970) (lf 1925327) (lf 62129856946257) (lf 15435874311))) (node (node (node (lf 73735) (lf 123157382692916) (lf 73735) (lf 73735)) (lf 62126769446953) (lf 1810525) (lf 141304359002353)) (node (node (lf 29138736029701) (lf 14228774996) (lf 29138736029701) (lf 29138736029701)) (lf 3959857181) (lf 13060772241828601151522) (lf 3309863)) (node (lf 2886000675) (lf 46734143692805) (lf 132507057873125) (lf 3473761)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 8892402629997261095088) (lf 1867800))) (node (node (node (lf 109962438246537) (lf 126456320278586) (lf 109962438246537) (lf 109962438246537)) (lf 132503030833297) (lf 121510733455517) (lf 141303419248833)) (node (node (lf 50031738724379) (lf 15302557780) (lf 50031738724379) (lf 50031738724379)) (lf 11658900736126092673052) (lf 1908841) (lf 3277117)) (node (lf 95119098552483) (lf 12027736546106338197510) (lf 9298240007368016167116) (lf 3375473)) (node (lf 1417261) (lf 53331750363153) (lf 2040037) (lf 116558702215196))) (node (node (node (lf 647215) (lf 138551351017536) (lf 647215) (lf 647215)) (lf 3557072917) (lf 69825498701915) (lf 3482023)) (node (node (lf 121506572181645) (lf 17047519358) (lf 121506572181645) (lf 121506572181645)) (lf 140200686117039) (lf 136904835915977) (lf 3342663)) (node (lf 8412526037914533249156) (lf 7969930299079227113608) (lf 110621361574202983892762670) (lf 3391869)) (node (lf 1062944631225090188) (lf 6107603027) (lf 25233924214) (lf 13892911144)))) (node (node (node (node (lf 4630814725) (lf 131952938975276) (lf 4630814725) (lf 4630814725)) (lf 16040583343) (lf 16711885001) (lf 69826438225983)) (node (node (lf 14026940553) (lf 17047249022) (lf 14026940553) (lf 14026940553)) (lf 94905178124557991190806554) (lf 141302345474257) (lf 3195163)) (node (lf 53330676293649) (lf 1153027620231119008) (lf 16040943787) (lf 3195229)) (node (lf 26940786663433) (lf 1053962173398220994) (lf 13577312605488510992464) (lf 11274616856))) (node (node (node (lf 22541666164741) (lf 136351522422836) (lf 22541666164741) (lf 22541666164741)) (lf 91882494582086001678942224) (lf 51133398294557) (lf 141304358969569)) (node (node (lf 99516339626117) (lf 1867983) (lf 99516339626117) (lf 99516339626117)) (lf 4362510381) (lf 61029808136231) (lf 3522857)) (node (lf 11208532131) (lf 125907840344261) (lf 130307900350637) (lf 3228003)) (node (lf 10994520702001000833058) (lf 663631) (lf 1007735) (lf 16912449560))) (node (node (node (lf 95117487743109) (lf 139650460008506) (lf 95117487743109) (lf 95117487743109)) (lf 132504104607889) (lf 139103322218701) (lf 9482770506746634698944)) (node (node (lf 14631010459) (lf 138552693194836) (lf 14631010459) (lf 14631010459)) (lf 69823350956091) (lf 66527500755017) (lf 3375425)) (node (lf 125905692565667) (lf 40136939708425) (lf 9298240007367613317292) (lf 3359091)) (node (lf 7315234853) (lf 101553901283135817486237712) (lf 2072789) (lf 131951865233436))) (node (node (node (lf 1695919) (lf 1695811) (lf 1695919) (lf 1695919)) (lf 1564857) (lf 12913153249393756454942) (lf 3326217)) (node (node (lf 990878240020267148) (lf 139653412798566) (lf 990878240020267148) (lf 990878240020267148)) (lf 17114325167) (lf 132506789388457) (lf 3162443)) (node (lf 56627600613411) (lf 647245) (lf 140203907735783) (lf 3359103)) (node (lf 4228259887) (lf 46734814781461) (lf 1153058409375531192) (lf 126455112319016))))) (node (node (node (node (node (lf 286725) (lf 98967589650476) (lf 286725) (lf 286725)) (lf 7449600047) (lf 1531274456545656852) (lf 8523833451)) (node (node (lf 5435957257) (lf 15033983072) (lf 5435957257) (lf 5435957257)) (lf 12416622761) (lf 17114587355) (lf 3260687)) (node (node (lf 6375858207) (lf 139654620758136) (lf 6375858207) (lf 6375858207)) (lf 4362477601) (lf 9150666052579047833768) (lf 3342667)) (node (lf 11342766243) (lf 876635) (lf 140203773452463) (lf 12080021511))) (node (node (node (lf 10000375941) (lf 105565196386356) (lf 10000375941) (lf 10000375941)) (lf 62125695688745) (lf 6376104027) (lf 14093884494345342271550)) (node (node (lf 10109185075051814354963) (lf 15302459464) (lf 10109185075051814354963) (lf 10109185075051814354963)) (lf 104466155389082) (lf 9445746397716005191840) (lf 3277089)) (node (lf 123708011454621) (lf 581699) (lf 68726792478765) (lf 3244383)) (node (lf 10920940892388331929608) (lf 6241755205) (lf 141303419363565) (lf 548888))) (node (node (node (lf 92918464454789) (lf 13087752250) (lf 92918464454789) (lf 92918464454789)) (lf 106114751783081) (lf 68725987057693) (lf 141304224751809)) (node (node (lf 18143619751945) (lf 16643981391) (lf 18143619751945) (lf 18143619751945)) (lf 8389140509) (lf 131407277777095) (lf 3309873)) (node (lf 29139809902627) (lf 125907840311429) (lf 139104396091597) (lf 3457387)) (node (lf 102815948431523) (lf 1695943) (lf 1007699) (lf 102265050841116))) (node (node (node (lf 112710479093893) (lf 13893107776) (lf 112710479093893) (lf 112710479093893)) (lf 3959857203) (lf 139103053652125) (lf 3227907)) (node (node (lf 88521223397517) (lf 136354475212896) (lf 88521223397517) (lf 88521223397517)) (lf 11732417495893935505438) (lf 66527500509225) (lf 3547567)) (node (lf 125906229469349) (lf 12101532526851584983048) (lf 69826572574823) (lf 3424633)) (node (lf 130303739125925) (lf 132505178579089) (lf 1135043460841767092) (lf 98967321215016)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (lf 12819243183) (lf 1777863) (lf 2072701)) (node (node (lf 82209907429036952849055752) (lf 15436636262) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16711622825) (lf 53332555735073) (lf 3391763)) (node (lf 53330676293663) (lf 141300197744817) (lf 7315742819) (lf 3342673)) (node (lf 15503532199) (lf 1794253) (lf 9372026984762097385646) (lf 1695751))) (node (node (node (lf 13221666949) (lf 12080242740) (lf 13221666949) (lf 13221666949)) (lf 62126769446957) (lf 14832853147) (lf 140754602934462)) (node (node (lf 46732801122323) (lf 138551887888456) (lf 46732801122323) (lf 46732801122323)) (lf 4362559517) (lf 7181492323) (lf 3195173)) (node (lf 2885984291) (lf 1630403) (lf 68726792233005) (lf 3375457)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 132507057660081) (lf 1695768))) (node (node (node (lf 92368641532036) (lf 116560715481146) (lf 92368641532036) (lf 92368641532036)) (lf 132503030833321) (lf 123709890978005) (lf 141303956250849)) (node (node (lf 153933775577096) (lf 17046683727) (lf 153933775577096) (lf 153933775577096)) (lf 8388976669) (lf 127558852591782) (lf 3359035)) (node (lf 29139809902597) (lf 8412670172895966150788) (lf 139104127590573) (lf 3285391)) (node (lf 129205167022243) (lf 62128917192781) (lf 679987) (lf 109961632350236))) (node (node (node (lf 647185) (lf 126456722931776) (lf 647185) (lf 647185)) (lf 3959840787) (lf 9298154428528259072156) (lf 3350935)) (node (node (lf 121506572230797) (lf 16107995248) (lf 121506572230797) (lf 121506572230797)) (lf 140200686117051) (lf 136905372803303) (lf 3342661)) (node (lf 6641602578041397330052) (lf 119310502109321) (lf 69826438324271) (lf 3539321)) (node (lf 792728653582860428) (lf 132506252353681) (lf 2039929) (lf 13087604776)))) (node (node (node (node (lf 1409359877) (lf 123156845821996) (lf 1409359877) (lf 1409359877)) (lf 16040452267) (lf 14564368585) (lf 16980484317)) (node (node (lf 14026940557) (lf 16644595832) (lf 14026940557) (lf 14026940557)) (lf 1531963) (lf 1585320401323032608) (lf 3424537)) (node (lf 35736342700049) (lf 141300197630113) (lf 109412288176133265261609002) (lf 3539285)) (node (lf 1384489) (lf 1794243) (lf 62129856946225) (lf 16643981319))) (node (node (node (lf 319495) (lf 15302295604) (lf 319495) (lf 319495)) (lf 62125695639569) (lf 53332555817045) (lf 141304359002337)) (node (node (lf 46730922074117) (lf 15033172047) (lf 46730922074117) (lf 46730922074117)) (lf 8389091381) (lf 15906709733) (lf 3375401)) (node (lf 6644097059) (lf 11953832472922519257092) (lf 139104396091627) (lf 3490145)) (node (lf 58827831877675) (lf 14832738445) (lf 9445818464107209818288) (lf 15435874328))) (node (node (node (lf 1155085) (lf 131953878499386) (lf 1155085) (lf 1155085)) (lf 106114751733905) (lf 139103053766813) (lf 9482770506747171700960)) (node (node (lf 10404368998033204142098) (lf 126458065109076) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1564735) (lf 66528037642343) (lf 3326269)) (node (lf 99517145063587) (lf 15503794375) (lf 9298240007368016167084) (lf 3441009)) (node (lf 3288703019) (lf 62127843385361) (lf 2040021) (lf 123155772080156))) (node (node (node (lf 9961593105864873607174) (lf 139650862661696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1387137825643986964) (lf 53332690034719) (lf 3514795)) (node (node (lf 720662262378037388) (lf 131956831289446) (lf 720662262378037388) (lf 720662262378037388)) (lf 12819325103) (lf 136904835915945) (lf 3424585)) (node (lf 8412526040113556504708) (lf 8560226109437932765320) (lf 132507192090855) (lf 3416479)) (node (lf 1062946280693858444) (lf 5704933395) (lf 206716307161192) (lf 116559507521576)))) (node (node (node (node (lf 9463472261) (lf 136350985551916) (lf 9463472261) (lf 9463472261)) (lf 8781505959783715651750) (lf 123709622493385) (lf 14093884496544902529118)) (node (node (lf 11879587985) (lf 13422420040) (lf 11879587985) (lf 11879587985)) (lf 105015911211163) (lf 123709890896033) (lf 3277083)) (node (lf 87045020344130017658339344) (lf 1153027620231053472) (lf 130857723322538) (lf 3244381)) (node (lf 26940786647049) (lf 1679437) (lf 13577312605488510992432) (lf 11543085080))) (node (node (node (lf 22541666230281) (lf 138550545711156) (lf 22541666230281) (lf 22541666230281)) (lf 91882494649641645491191824) (lf 53332555767885) (lf 141304358969537)) (node (node (lf 117108525670533) (lf 15435874383) (lf 117108525670533) (lf 117108525670533)) (lf 4362510365) (lf 108203214782563847118798918) (lf 3195179)) (node (lf 11476967587) (lf 112713432342661) (lf 139104127639725) (lf 3260771)) (node (lf 10994736874783114616866) (lf 647239) (lf 974947) (lf 17046683672))) (node (node (node (lf 95118293082253) (lf 12885450816) (lf 95118293082253) (lf 95118293082253)) (lf 8855301943827497320616) (lf 123709890863261) (lf 9482761497348356702400)) (node (node (lf 14631256219) (lf 139652204838996) (lf 14631256219) (lf 14631256219)) (lf 69823350956079) (lf 66527500754985) (lf 3408193)) (node (lf 99517413531813) (lf 44535120453641) (lf 1957999) (lf 3391859)) (node (lf 97318390292645) (lf 123709085556937) (lf 2072757) (lf 136349911810076))) (node (node (node (lf 13825851536) (lf 1695939) (lf 13825851536) (lf 13825851536)) (lf 1515687) (lf 12913288357382577569822) (lf 3326221)) (node (node (lf 990879889489035404) (lf 136355548954736) (lf 990879889489035404) (lf 990879889489035404)) (lf 1144019871287689390) (lf 128108474212521) (lf 3195211)) (node (lf 56628003282983) (lf 876621) (lf 132507192058031) (lf 3383707)) (node (lf 7449485359) (lf 51132995510293) (lf 8523849851) (lf 131952670539816))))) (node (node (node (node (node (lf 286739) (lf 102266124582956) (lf 286739) (lf 286739)) (lf 91277957943850287122169894) (lf 990910679573102740) (lf 8523833435)) (node (node (lf 3288604689) (lf 1867843) (lf 3288604689) (lf 3288604689)) (lf 16711622837) (lf 1144037465621479630) (lf 3293455)) (node (node (lf 1318945) (lf 139654889193596) (lf 1318945) (lf 1318945)) (lf 1441187619047604256) (lf 9150666052578913616040) (lf 3178833)) (node (lf 127004935774371) (lf 12175328519692063703106) (lf 9372026984762366017742) (lf 12482723847))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 62126769446959) (lf 6376087635) (lf 141304358887615)) (node (node (lf 1220629) (lf 126457259802696) (lf 1220629) (lf 1220629)) (lf 12550750362) (lf 9445746397716005126304) (lf 3326241)) (node (lf 123708011454609) (lf 680003) (lf 68727060930637) (lf 3277151)) (node (lf 10920940892388331913224) (lf 7315497029) (lf 132507192107185) (lf 1597464))) (node (node (node (lf 110510650499205) (lf 109963645616186) (lf 110510650499205) (lf 110510650499205)) (lf 132504104607919) (lf 68725718556749) (lf 141304224686305)) (node (node (lf 1261025489527668744) (lf 16644694136) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 3557138461) (lf 131407277777063) (lf 3391797)) (node (lf 29140078338083) (lf 125908377182341) (lf 139104396091565) (lf 3244397)) (node (lf 129205167038635) (lf 1827023) (lf 1007667) (lf 105563585773596))) (node (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (lf 3557187619) (lf 9298167940976811344076) (lf 3252619)) (node (node (lf 121506840682651) (lf 138553498501216) (lf 121506840682651) (lf 121506840682651)) (lf 11732696719070832476190) (lf 132506789404901) (lf 3178821)) (node (lf 125905424130181) (lf 12101532530700077023240) (lf 62129856897071) (lf 3449251)) (node (lf 130303739125901) (lf 132506252353737) (lf 8523817079) (lf 102265856147496)))) (node (node (node (node (lf 1597603) (lf 11543371820) (lf 1597603) (lf 1597603)) (lf 16040468655) (lf 1827015) (lf 8389501021)) (node (node (lf 9731940489) (lf 16107044931) (lf 9731940489) (lf 9731940489)) (lf 106115288703145) (lf 1585320401457348688) (lf 3522835)) (node (lf 18143888220177) (lf 141300197744801) (lf 7315742763) (lf 3391829)) (node (lf 15503515811) (lf 1925325) (lf 9372022478413690945710) (lf 15033171975))) (node (node (node (lf 13221798021) (lf 13893009460) (lf 13221798021) (lf 13221798021)) (lf 62125695672337) (lf 14967070875) (lf 1153061708313116862)) (node (node (lf 29139004497941) (lf 139651399532616) (lf 29139004497941) (lf 29139004497941)) (lf 8389140539) (lf 6913024035) (lf 3211559)) (node (lf 3422855203) (lf 1613893) (lf 13429734148749316948012) (lf 3408225)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 9445818464107210014928) (lf 14227767320))) (node (node (node (lf 109960827576452) (lf 123157785346106) (lf 109960827576452) (lf 109960827576452)) (lf 106114751766673) (lf 139103322218715) (lf 141303956250817)) (node (node (lf 1261025489527668744) (lf 17047347326) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11658630516849915559964) (lf 1071984270166769830) (lf 3195197)) (node (lf 29140078338053) (lf 1630279) (lf 130307497500845) (lf 3309935)) (node (lf 1053937981860438178) (lf 53331750395921) (lf 13651140118577370775602) (lf 10469629980))) (node (node (node (lf 385055) (lf 131954281152576) (lf 385055) (lf 385055)) (lf 1482805) (lf 9298167940976408625308) (lf 3416479)) (node (node (lf 88521223348365) (lf 16644866168) (lf 88521223348365) (lf 88521223348365)) (lf 12953575599) (lf 132506789404873) (lf 3211591)) (node (lf 8412526040113757855906) (lf 128107668971721) (lf 69826438291503) (lf 3187075)) (node (lf 1062946280693907620) (lf 8855446076609906966728) (lf 206716307161192) (lf 109962437656616)))) (node (node (node (node (lf 2483101701) (lf 15302230060) (lf 2483101701) (lf 2483101701)) (lf 12819226791) (lf 15101272265) (lf 140754468831452)) (node (node (lf 10805715081) (lf 16912449603) (lf 10805715081) (lf 10805715081)) (lf 4228341803) (lf 123710025212065) (lf 3490073)) (node (lf 53328528744465) (lf 869299194036617376) (lf 16040960235) (lf 3359067)) (node (lf 26940786663461) (lf 1925315) (lf 62129856716849) (lf 16912449543))) (node (node (node (lf 581639) (lf 126455917625396) (lf 581639) (lf 581639)) (lf 62126769446929) (lf 68725987057755) (lf 141304359002305)) (node (node (lf 46732801155093) (lf 15034081376) (lf 46732801155093) (lf 46732801155093)) (lf 8389091373) (lf 1062977070777794724) (lf 3424553)) (node (lf 6644129827) (lf 11953868503918561476612) (lf 132507057873069) (lf 3514795)) (node (lf 32438747488291) (lf 8707854109071898083468) (lf 9445818464106941382832) (lf 16107044888))) (node (node (node (lf 9887797121271134789636) (lf 136351925076026) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 132504104607913) (lf 123709890928845) (lf 9482770506747171700928)) (node (node (lf 120409073885339) (lf 131955623329876) (lf 120409073885339) (lf 120409073885339)) (lf 35738356244527) (lf 62129454243913) (lf 3277119)) (node (lf 125905424130211) (lf 1035941177416278210) (lf 8855504637150434525356) (lf 3457393)) (node (lf 3288703013) (lf 62128917192721) (lf 2039989) (lf 15302098972))) (node (node (node (lf 1433745) (lf 13422362691) (lf 1433745) (lf 1433745)) (lf 101167217803412) (lf 69825498701855) (lf 3547567)) (node (node (lf 990879889489084564) (lf 136354877866086) (lf 990879889489084564) (lf 990879889489084564)) (lf 17114325179) (lf 128108608430249) (lf 3457353)) (node (lf 8412526040113757855876) (lf 8560262142083443769480) (lf 140203907735787) (lf 3441021)) (node (lf 1433647) (lf 1744981) (lf 25233924200) (lf 123156577386536)))) (node (node (node (node (lf 10000343173) (lf 138550008840236) (lf 10000343173) (lf 10000343173)) (lf 1450033) (lf 136904298930377) (lf 14093884496544902529086)) (node (node (lf 14027071633) (lf 13893173320) (lf 14027071633) (lf 14027071633)) (lf 104466155389082) (lf 141302345441441) (lf 3178785)) (node (lf 87046201075363972919820304) (lf 9445602264933327044768) (lf 1941613) (lf 3277149)) (node (lf 57727112224777) (lf 5436448837) (lf 13577312605488242360368) (lf 12080021528))) (node (node (node (lf 40133852274697) (lf 139650057355316) (lf 40133852274697) (lf 40133852274697)) (lf 97318524526761) (lf 68725987057749) (lf 141304358904033)) (node (node (lf 117110136348821) (lf 15436734566) (lf 117110136348821) (lf 117110136348821)) (lf 8389140533) (lf 108203214782563847118798886) (lf 3309867)) (node (lf 11476983971) (lf 117111478853765) (lf 139104396091621) (lf 3359079)) (node (lf 96218878664867) (lf 778319) (lf 974931) (lf 92369446043676))) (node (node (node (lf 112710479126669) (lf 13087801408) (lf 112710479126669) (lf 112710479126669)) (lf 8855234388183685070992) (lf 139103322218653) (lf 3162371)) (node (node (lf 1286173) (lf 15302656096) (lf 1286173) (lf 1286173)) (lf 69823350956063) (lf 66528037642313) (lf 3440961)) (node (lf 95119098552453) (lf 44535120437257) (lf 62129856929895) (lf 3252619)) (node (lf 97318390292621) (lf 132505178579145) (lf 1876181) (lf 138548935098396))) (node (node (node (lf 1187857) (lf 14227767363) (lf 1187857) (lf 1187857)) (lf 1564839) (lf 15101321435) (lf 3162383)) (node (node (lf 2214846491) (lf 138554572243056) (lf 2214846491) (lf 2214846491)) (lf 1581121) (lf 136905372803273) (lf 3244363)) (node (lf 56628003266595) (lf 745551) (lf 140203907735727) (lf 3441023)) (node (lf 7449468971) (lf 1531274456545771588) (lf 8389615723) (lf 136350717116456))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 105564659515436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702699) (lf 14967054535) (lf 8523833403)) (node (node (lf 5436088337) (lf 1867971) (lf 5436088337) (lf 5436088337)) (lf 12953526441) (lf 1843297) (lf 3326223)) (node (lf 35736342749209) (lf 106115691389105) (lf 1925227) (lf 3211601)) (node (lf 11745435815) (lf 1695949) (lf 8855513644349823500462) (lf 12885426183))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 35737416605737) (lf 104576584825608357357961242) (lf 140754603065566)) (node (node (lf 29138736029715) (lf 131954818023496) (lf 29138736029715) (lf 29138736029715)) (lf 4362559541) (lf 9445746397715736690848) (lf 3391779)) (node (lf 1335331) (lf 811075) (lf 68727060930605) (lf 3318163)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 141303419363505) (lf 13422362648))) (node (node (node (lf 110512261111941) (lf 12482895930) (lf 110512261111941) (lf 110512261111941)) (lf 106114751766697) (lf 68725718556701) (lf 141304224686273)) (node (node (lf 153933775577108) (lf 16912449615) (lf 153933775577108) (lf 153933775577108)) (lf 8389042221) (lf 130857454854342) (lf 3506485)) (node (lf 29140078370853) (lf 8412670172896167502018) (lf 132507057627309) (lf 3309933)) (node (lf 102816082649251) (lf 1958095) (lf 811091) (lf 10469531676))) (node (node (node (lf 918820095555379332) (lf 123158187999296) (lf 918820095555379332) (lf 918820095555379332)) (lf 3557187603) (lf 8265136760400524181660) (lf 3285391)) (node (node (lf 86322065875085) (lf 139653010145376) (lf 86322065875085) (lf 86322065875085)) (lf 12953575611) (lf 128108608659657) (lf 3195205)) (node (lf 99517413499013) (lf 12101532530700077006856) (lf 69826572574767) (lf 3473785)) (node (lf 97318390243469) (lf 123709085524113) (lf 8121147495) (lf 105564391079976)))) (node (node (node (node (lf 13020446852) (lf 13892943916) (lf 13020446852) (lf 13020446852)) (lf 11745452199) (lf 14899937478) (lf 1711436586065690716)) (node (node (lf 10805715085) (lf 16107724912) (lf 10805715085) (lf 10805715085)) (lf 136902151184553) (lf 1585320401457348640) (lf 3375385)) (node (lf 35736342732825) (lf 106115288670369) (lf 7449960547) (lf 3424597)) (node (lf 15503581351) (lf 1794255) (lf 1974385) (lf 1867783))) (node (node (node (lf 7231862348606289805445) (lf 116560312827956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35737416572945) (lf 122060556427418) (lf 140203706269886)) (node (node (lf 46731190542357) (lf 14227767375) (lf 46731190542357) (lf 46731190542357)) (lf 3959857197) (lf 7181459491) (lf 3227943)) (node (lf 6644080675) (lf 46734412161093) (lf 13429788191944845393964) (lf 3440993)) (node (lf 8560118009301034123400) (lf 13758931085) (lf 9445818464107210014896) (lf 15033171992))) (node (node (node (lf 109962438189188) (lf 15302344762) (lf 109962438189188) (lf 109962438189188)) (lf 132504104607917) (lf 123709890977949) (lf 141303956119745)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 11658900732827557789724) (lf 130857387475110) (lf 3244349)) (node (lf 10773132750418740527108) (lf 12027628456416746422278) (lf 139104127393965) (lf 3342703)) (node (lf 1053944579064422562) (lf 62128917192777) (lf 2072825) (lf 13892812828))) (node (node (node (lf 647199) (lf 136352327729216) (lf 647199) (lf 647199)) (lf 3557187621) (lf 1826911) (lf 3449251)) (node (node (lf 121506840682637) (lf 16913301628) (lf 121506840682637) (lf 121506840682637)) (lf 17114341567) (lf 132506789404841) (lf 3227975)) (node (lf 8412490009117514285188) (lf 8560262142083443769540) (lf 110620845065368920025317422) (lf 3219847)) (node (lf 1062946280693907596) (lf 8265082710607389065360) (lf 206716307161192) (lf 11274936360)))) (node (node (node (node (lf 4630683653) (lf 126455380754476) (lf 4630683653) (lf 4630683653)) (lf 16040452263) (lf 16711950553) (lf 2089087)) (node (node (lf 11879456905) (lf 16913031292) (lf 11879456905) (lf 11879456905)) (lf 4228341787) (lf 141302345490641) (lf 3522841)) (node (lf 53330676293657) (lf 1153027620231119024) (lf 15906726059) (lf 3440987)) (node (lf 22542605918217) (lf 1925339) (lf 62129722499121) (lf 10469212184))) (node (node (node (lf 1122313) (lf 131953475846196) (lf 1122313) (lf 1122313)) (lf 91880723694654925561987088) (lf 68725718605909) (lf 141304358969585)) (node (node (lf 46732801187861) (lf 1867855) (lf 46732801187861) (lf 46732801187861)) (lf 8389091357) (lf 1892455) (lf 3457321)) (node (lf 87650737709102135901454371) (lf 117111747322053) (lf 139104127639781) (lf 3539297)) (node (lf 58827831894059) (lf 1695823) (lf 9445818463007429755056) (lf 16643981336))) (node (node (node (lf 86321394720901) (lf 138550948364346) (lf 86321394720901) (lf 86321394720901)) (lf 132503030800529) (lf 123709890928797) (lf 9482770506747171569856)) (node (node (lf 12483526811) (lf 136353669906516) (lf 12483526811) (lf 12483526811)) (lf 35738356244511) (lf 62129454243881) (lf 3350935)) (node (lf 99517413499043) (lf 1646665) (lf 9298226494919463764140) (lf 3482023)) (node (lf 7315267629) (lf 101553310987325458780586000) (lf 2072805) (lf 126454307012636))) (node (node (node (lf 1695889) (lf 13423370312) (lf 1695889) (lf 1695889)) (lf 12819308711) (lf 69825364451359) (lf 3178761)) (node (node (lf 990879889489084556) (lf 138553901154406) (lf 990879889489084556) (lf 990879889489084556)) (lf 140200551866543) (lf 132506789388489) (lf 3490121)) (node (lf 1368103) (lf 8560262142083443753096) (lf 132507192090799) (lf 3539325)) (node (lf 3288719399) (lf 51132995624981) (lf 17249018089) (lf 15302197288)))) (node (node (node (node (lf 11074084997) (lf 139649520484396) (lf 11074084997) (lf 11074084997)) (lf 62125695688749) (lf 1117015867454554312) (lf 14093884496544902398014)) (node (node (lf 14027202705) (lf 116561655005256) (lf 14027202705) (lf 14027202705)) (lf 12752216234) (lf 9445746397716005191888) (lf 3211553)) (node (lf 106113677893777) (lf 1153027619828400288) (lf 68727060930667) (lf 3162463)) (node (lf 10920940892388331929636) (lf 6241787981) (lf 13577312604388730732592) (lf 12482723864))) (node (node (node (lf 40134926082057) (lf 105565599039546) (lf 40134926082057) (lf 40134926082057)) (lf 106114751783085) (lf 53332555767837) (lf 141304358904001)) (node (node (lf 116560313417877) (lf 16107044943) (lf 116560313417877) (lf 116560313417877)) (lf 4362444829) (lf 108203214755541699262988326) (lf 3440943)) (node (lf 93469629776035) (lf 125907571875973) (lf 132507057823949) (lf 3359083)) (node (lf 102816082665643) (lf 909391) (lf 974899) (lf 94568469331996))) (node (node (node (lf 112711552868493) (lf 109964048269376) (lf 112711552868493) (lf 112711552868493)) (lf 8855301943827497287824) (lf 121510330736797) (lf 3187075)) (node (node (lf 6241394717) (lf 126458870415456) (lf 6241394717) (lf 6241394717)) (lf 69823216705583) (lf 66528037642281) (lf 3506497)) (node (lf 125905692598437) (lf 57729796874249) (lf 69826572574827) (lf 3375481)) (node (lf 130304007577771) (lf 114912724066449) (lf 1876149) (lf 139648446742556))) (node (node (node (lf 2214731785) (lf 14228676692) (lf 2214731785) (lf 2214731785)) (lf 12752191654) (lf 140202833862875) (lf 3211535)) (node (node (lf 4228128799) (lf 139654083887216) (lf 4228128799) (lf 4228128799)) (lf 4362592305) (lf 136905372803241) (lf 3260747)) (node (lf 10847144907794660253702) (lf 876623) (lf 140203773485287) (lf 10469212167)) (node (lf 4228243495) (lf 1531274456545771540) (lf 8389615707) (lf 138549740404776))))))
set_option maxRecDepth 524288 in
private def p2456843 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x70c4de80e508ca07cc00783a714d7007c5354a919352299a547c2c905661f0a546c0d905412a2e38686c507fe052c0a183f307e2246a52fc935038a297c0f74a8990ba2a1e4db8868950b047c5374a838c7e15e42d7469d8d3a01ca08dc07302361a7633e876d0d392a064db81f294ff150452d4a7d921a03ca355c6ad0ede1aaa53dc387071e11aa53cc65f0dc911a630583f508d201d408f824d00b603c4079842b08ca0e341d8890d12491b5636a80728d071d2c34140f181e217c253bc60f028229d628e81f281e31d843b9870d0ec61d943ba8431014a03c436283ff0282170c539c1f30a3a183a537ca6d14de29c61d8846494df295453684650766266c0f74a6d88560a8252ac387071e1192522ca4514a929ae05083b300b611aa1a5c329069529a6169831a94cf0bac18d4a65908624d43e14a63892a049438889850afa18b2530c98500f608fc18d4a5f81d60a9252ec51d0969296e0af84b4899b0f1c1e184cc94b313e425a4a57830e09fa52ac5b50b6e0ec428a839894a70b4c528c55b0c39293e214840e93c317944f049b589ea26d2526c3ab074e0dba49dc55b1275292e176807a9493051c3fb4a478902103a521ca4309c613643fc4a4586520cac1b74a438fda136c4524a418c820bbc4c74a3f84a625a251ec2f900f524661c6891894770f1c1e085b48ee3170c1fe466d8cda1dc251cc25300f528de29388ea946b0e241c9846494670e5c2324a31879e167a236c4df0bdd11a6236838b08d128be0c589c0945b14640e64a2b82a2070c0f5418582a206140e1813e945306242bd84c8944f01240d74a258bf6187a32ec76d0cba001a374c75d0dd1288e05a80b7023528863b187650ea5287e27384c6943b15e426346b38e7a1aca50dc92f07fd28662fc85cf0cb1285e1468274942b0af443947038e060e12348c0b5087a033434886c492271dc448985f094270f3c2fa866f8cde1d8a508c72f0925277e05a80cc8d2b061c0638695139a1cd426886c713be06a2507c2e704fd283625584ad1235282e21e83fe9413170c1ff4a07879e0d9a362c6c50e1a281613985cb07fd280e0bc84be94030c54487c24d047e01ea11bc2370d6f243c03946978222124a349c7650d2519d633a86968cff19fc03946718ce21ada4ffc17704fd27f603987050eda19f24fdc54f13a527e614189f7831609fa35ac7650d6927d605789e6928b251424949f3879e124a4f8c6fd070919b633687610be927be348870c93db02d44f5c117018d27a608880c693cf04444f149e5865a100a4f1c03f019927862f388f893bf050413949dd883e103a4edc0b5080127662f384d90be5275e12a85b693ab14042db46ff830609fa0a4c1490349199e1c286670dfd274e03281f293a300fc2fa89cf939203224e6c5f51397031c4e4c769138f1cd434a49c5838a07c24e1c4e1079e0d924e0c35309ce132a4dfc4e9035105d617382a082db05b40048174937b0ec428b8398937710ac06c42e580e60b9436ac6830e961b524dcc09b00f526de0b48159001d26be2f285f08f971f2c4d787d88f9717d426884df09a613743de87d70f9626d61a98938935f17d44d787cb0be213442f285e70fbe1f5c4d9c57913630d4c26349af8bea134427184d90f7a1f5c2f885e50fbe15e44d6c18b099126ae2bc897093530964122807a934f0d4c20746f98bca17ba106c09b041a01ea32fc65f0df20e124d2c3d50b3d268e150842d0c5d188e2e58400803706ac00d808d0099188631185b90c41268602d899c933f138c2fa470f8eca1c3a4cec07b132b06fc4ca499b837e01ea4ccc5630b31265e37d8384932b0bcc14f499391ca0b04409496b90f625aa4c8c633131f1204315498d86a620d24c5c151034d25de0e182a492d725ac27d897693130ba403d497b854225ec152498785720a9c402498585e201ea4c1c43d0925260615e87b892ff0ae415e881c92fb092c0af81b092f7084403d49798af218a2338c6710ecd25de1c383c107860d2c1b849758af616c24b9c93304e525c6177862892df082c03d496d8486061c0d7496b87820f0c1ba4969848601ea337c4930cde1cba4b3c541049e0f9432885b692cb247c182496386a6132a4b0c43f08051a663b7869892bf255c201495d848e056c14681a692b7256c123824b10d9256e4038255103125660af84fb03551aee3b786ba92af24743b0487f90fe003a4aac4d30bdd254e421800e92a31f9c3fd864d0ff9253e12a85ae929b20cc27b88369297208c41d864310711cae4a1872a929301cc1c2867f128f1dbc37d49458dbe1cce39a87328ea31d444a1c77b0ef125063b28762927f13a4264493d897a1cf43af493b88de186a49cc18b099524de2a0825103e6024c2db493588b6113c1cc49338cea1b22498c0c90d8a1a463b98690925f19cc363492d8eb2173233bc073008219f43b686769257016c0f946878de219ae039866b0d0d24a6221848e924f047c03d4711824a01ea339c6730e2124960f981ef0276073a491c7730ee124861f584a48e7b1dec39e491f8ec61d9436e4665800e199433146e18cea1b8248ec7730e19246e00383850cc61d7437e4919872e11aa48bc3eb04ae16d248ac77112271dcc3b049118ee61b12487c67d0eda1b02486c29b03dd242e090807a9213048c18d4395872a003a483c4d311d5) (q (ReplayFast.packedGroup 6 0x82c1698863013a17ac30582f510e603c403d85e510da19540488249013e03ec3f380a508da1d7c3b187610ef61d943b987790eea289423784a510ce10f45518a7a84832a5c16487c50482218c49a843d10ce04844ce49358f420b243e28935146a0904431885d14d605044f2895f03d6070c15080d501c20e6400783ad005e02544ce4a738bf61794489c9130c1d24d654b82410f420b243e2886305ea0bcc439807b121617ec2f2808f10ce17c421e876314d61d940a0877514e50906431885d013a0fd413682c90f8a090454b829d946a24d4553806503c20e6406a829c926b27944af89348483218c04e83f504da2a5c179807b00b60904553c0fb154b00a40604aa382821b1254fc4e30be52a4e24083e5082a127a53dc70d10c603c4436886110b61e1c21e8a0b0b86183c28e851f0a4a07c454581bf15261f9a49ac93501f603dc0f580d50a2e03041cc801d14cb0ea405049e583da07cc0e18061001d24b63bd892c83bb077414f499b83860a7a4afc1e5053d24d64cd81ea8df70f9c2504695870a15bc37d876f0e9119b64a1875e848303dc075c29b03d50276163809d100e03ac16487be81d7203c40584310482257c336879b016a29ac0a082b3100a1a5449a864102ea207c07480eb053e179410381cb0be201ec0078761012e1dcc017870d13c91a56336824105662014536880f14ca29ea336c95f08620904407880b101a20243c0879b016a29ac13782b3100a29b434a87e10cda24d432086510a0e207c40c85e509be2a7a336c4310f3629ac40a8141016a203c405880d10121e042f583f50c1611941cd83ab076212d426885f50cda1d7c3b0877b0ee61de43868a8b07fe17f42de860f0a3e142440c863f09ee139440f8a87883e0d5430d8a5588de103a34ac287062a041408f869500f5257e4078a5512be29ee51f87e092bf295421882410f3602d4407880b14d60504159880514da299449a817501d203ac14f89a9040e072c40c807b001e137c04b802f0bea0cb44af4a6588621e6c5358815028202d4407880d10121e041fa860b08ca0e6c1d583b1096a13442fa866d0ec21dcc54585fd0c1e147c4d4881894ab090418d80e5056605d4402424185ce0acc402409d87ea182c04e8a7b0482243c52a4a5f87620ecc0f74a55951e295430583f5086229b423583b1076607cc0a08a6b05921e5a52ac2e7151d26f631e898e8483027411fc2c90f890276218809d048226f41278247047e093452a807b078e0f1423486410c59295617382b3109201ea4dec1230862295448483150c8219441438469056626f2234c3b70f1621e446088cd0f561fc42f280b509be11b44ee87610a4a11a24dec44f01ba10c45438a5f016a1b140a089bd134210c44208785108e21643f28a650bca137c2838a9f88da27743b085250ee62a2a4dec43103e607ac28e89bd11321fac26f89dc94bf1e7c3d28a5e950f223c4298a5f946a24d252ac2b305ce113c21888491086292c02d879f016a1b140a081f3137a07aa120c09d10c6217449a8a5510c60274120820b10ba24d42188a5f04a2016c124886d0fce137c54b885d038a0bd443989dd0a3a2a1c0f84a5f90c601ea52ac2b3107e28d60e2829e84830274431885d126a090429c886893bb17ec37c8915922a183a120c86310ba297c54b409d813a0904126823f0c160fd452a807a88d31dcc51a424193ba027430583f514aa10c4120846915420c5408f807b14ae2a7a550c287153f286c54ec2b31099286e50d80b5056621043c288470fca137c2fa866d0ec21dcc54dc70d1416170c3078525146b147c5454a1b85661e7a4eec09d0c160fd452a890f013a286c2188469153617ec2f285f105661d8c3b088530eca1dcc3ba870d0c1e147430583f514aa28d421885eb0f3e02d4362840302820cb44e9884f08ca12d421484f709ca0d544ee4a9b8c160fd452a8a85023e29bc03d8a810c7e15f43144a89874e0ec42d94a85863629bc31f8a818566214a234c60b07ea29541778a4b08d229f62f28a6f85662162535c0b50d89286e30583f514aa243c120c60b07ea0b9c536826d150a0c541438a8508ca0ecc1d881ef13a604ec1d38a3514de2a0412081708d8b1b143b987610be216fc2de8a1b04e5027604e8a96936f179c4aa409d8c160fd453588730bca17ec04e886710c2216c3c38a55146a10c42f8875f0ec61dec3b287790eea183c292851f14fa2a24536846507560ecc10e85fb0bca17c43b187650eea183c434851f0a4a14743b586e30d721d843b9886110b61e1c54c87e709be2a2c0528271034a00dc4db802f03e2070c0074a99847a2a4e124807a951317ec16982f3144a187403d847508e2159c03e894894fb10c430583f514d621cc2fd85e50be21d8c3b287750c1e21a428e8a55146a29f4536846507662a0253ec51d05e601ec02d8a8094d7295451a82f5053e0a844ce8a6d038626f407280e901d6119400783ab074e09040ed8097005d090653581f2813b2a5c436860b07ea295404e80f184a2090403d409d88622a4c43985fb0bca17c43b187650eea183c28e875f0ef61de430585eb0cae21b41fa8a5501e2027453684651512274a04ec2d305e6187403d855b00b616cc04e8a7c952721b430583f515262a5e159883e952b150425a4a9394aa28d417a899d053e0a84536825100b6) (ReplayFast.packedGroup 6 0x34005873a8d9b0034005873e85a30444084811505a21b3433f49c38c8a18523a6c0b90e8107f6303861d053207f428880730e9a15ba4cbc0b901f522661e589489127045c4494897801a1c5a449c03f09c20f3c4f1836707f6124a42ec111087e21744fa437186a60dc2447c00d12a5222e0068734910f00fc4e14883801a21fa43dc72508f121de006874086630cc4201485d879e1a4c50847538452167a35ac59f0d6a1d4a343c3bb0d0e0d42413c57f098d202e02d81ea8fd70d14016855103e51f2606a81748f4b099413386648ef717944f0818d0e3d1dce17a829e8edf010c050476d9162070c0e2800b10fd1d960df81c30dae01ea033c02700cd1d760f781eb0a6a1504006800b02e11d6e43181c50016070c39f47578c7e2a421ccc4e313a10d561e1835486a30eec1a8434f87760d3a1a8c32306a10d3e191834e801b00341cc400b80160e62007c88f001d1d56441800e8e97225c00747438f4a003a3a0c893001d1cfe42e800e8e77209c00747399116003a39ac7c9001d1c9e443800e8e3f226400747198fd6003a38bc80b001d1c5643b800e8daf21ec00743938726003a195c32b001d0e261c4800e86530ca400740078dae001a369c6d70da51a9636b86a48cf71b5c33d46798dae19e21c2c727070901ce39380728d131d2c34444b18eba12c2357c75d0d5d1bbe3ae86ee8e031dbc4cb46618ede198237bc76f0e311b9e3b786e68d9b1dbc366467d8eda19f2371c76d0e3d028e37180a28d731b8c35c46f38eca1bca2e6c7730b9904de3b981368d031dcc340408b8e6a022a37ac7350ded1a2e3ab868a8d7f1d5c3aa46a78eae1bd2346c77b0d191a163bd86848b9b1d6c2e645138e82144a346c73f0a251a2e3a1851289631ce425846898e7612c2213c717084d1a1638a8426870b1c041c242058d7e081209bc6a7026d028e34680a28d031a2c051408b8d12022a039c68500e519f633e80728cd31a0403940078cd2001a4e2ca3b148926ee3288a628d2b0efc34a497d864e28324b7c4dd142519de018867692db13a452d49678a762712489c4f912f92106143896c8ef313dc4b34181806606020bfc03302fd12c619384b087b30ee41ec433386420cca2b7c3bf0add15c61df857088f70ef423d4479877a11e219ac32106690106018804086a300d41a8434f806a0d3a1ebc3b907ad1d8e2778a288eb30bd4317420d878e0832386c3c513710d26194834887df0f041f743ed87820fb22c3c3c70b0d12161e28484868f0ca41a34585878e16122c4c3c70b11162e1e3858a8b1b0f1c2c6435586560d5237ec213145903a607489ba853b0f141e08a7a83bb0a740ee8a8e8d930bbc31f831c88d3214426c884483bb0a740ee82c90f9d077616481dd05ce0c54143831b05260a743e587970f7a1d8c3b080b50eca1dcc3ba84690fbe17942fd87cb0ed61b8c36486b90ec61d943a987750ebe1dec3bc87590ec21dcc3cb80b50f9a1f1c3bf870d0dfa1f62386c5fb0f961d843b9870d0ebe1dec3bc8797016a1f343e3877f0f9217ac1fa86510fa610f412086cb0806050428e83a5065a2a1c3ea44698f9a1f1c3bf864108d21f4c42087d89087142430d46838d0601ca420c43d153511a631f8a66853b0a7423482b31091198e177862e88d30a743d580b510f21e2c1db83c5078e077414982e706360c5414387f10c5e23342fd85e50be21d7c3b1876b0ec21dec3b286e30ee61d643bc87750ea61ae43648841116a1944460846909be198c30686d490832794120429d83ba09b41fa809d053a286c421831b0c8229f40ee826d07ea027414e8a1b062a0a1c421831b0c82244c53782b30bf617c43b586e30d921ae43b187650ea61dd43af877b0ef21d643b0877310821e14423879f10a61f9405a86fd89be198c36a851f0c1a149454546d58c3a166c11186d48cc702d42fd870d0abe159c2b186630eba1bf44b784030c1e0e94545496f886e25ba331c0b50cc61abc52c85cb04ce09944ed8007030200e400c81a094b31ce433182730296050c00384b107e6173236ac61b0b36040c11982e38daa0b8a50dc2ed1496016c07b80fb0182036c0048029072e2a8a489c6510636292c02d892101ee10b406d4843853a077404e88430bca29bc177831b062a18fc159884d10a610f4550484394b22a5c159884d087a286c5428a810c2e17c43b087730e1a1d7c3bd87790bd60fd442188410f0a211c3cf884d10b21f9405a843d0482244c2fd84030282147419683a5109e2a1e54584b50a1213dc2728a86952f0fd413682ef14962a5c02d851d01f62a940f94a598bd6182c143831f062a0bbc32982b314b10a760ee809d07ea09b4173829d001603044d080fa93cb05042f887610ee61c3443d8a0b0b861b2c28e89e4928f11e41c289470e411986330800694b317c43b087730e1a1e7c42680b5087a244c12084030a3a05041968a59109d2a8e0e781ea953b010c0d34a9792262a7253dc4a1116925be222838492bf137c47549358b32167c2af82331291244e21e82b314e62162365c43d12251b163bd86ca848310f436241dd83ba090443185eb04da08fc04d895e847f026c4b741dd847e2a5c42e8935146a218c04e824103ba03dc06a839901f617ac1fa826d018200ac4af809f076a077c14f495f80f608f4104829104fd24d611f8a970482))) (q (q (ReplayFast.packedGroup 6 0xe641994a7b8a8a153c53745498a7a1524537c8c1001a002c0074a6391d622e42a1800d00161c9a34cc8370a7a20ca203c54515f50b5600085d70c2a176c47882d515c62ac447542d5854e20ca068c8190a7a2052000c5eb09be17d43af876712861afc53d85e50002029405a80af01a2176c3e08831105a185407d851d05aa208c2eb8407043a08a418d88030913016c52544078b1e167c2cd83c90ab6158c25484a5106a10542038505098d0b56303823105b2167c537861e81a302bc05a80a50bca137c2fa875f1286181c5688ac90ece1afc3b48aa70bb61e0c41287c101f603d430a8053019e2b54569867f159620cc2a588028003179426f85f50ebe250c3038ad115921d9c35f8761123a1dac33a868515162b64335872900022cac16982d90c2a147457180d105a3087418d400189be17d43af89430bca2b243b5867515162b643038ad10d0a19fc3b0891d05ae1d9c35f8aa9018e045c00082d30c2a1474531821d06362b8a000c5e509be17d43b586750ebe250c56c86070ec224743b386bf15162b2456886850cfe0b5c06382d50b962aa408886990002034c08b8acb0d761b1430f861d053212242af82d10376050c5354b2b9086187a068ca8b0cd61c2c33f82d70c0e167c2cd8afd07ae157c4f1870101a21a72594c5db164b175c4194a7b8bb6137c2fa87670d7e185428e85d711e229ec592886912e2156c594859a964b147411882a70b3e20c41e484a508fe0aa4401854f0a76274253dc8f114f621a45928b29843a2c9e177831a964b137c2fa8a7b10d223c43b386bf0b36156c4b84a7b89be17d43b386bf046229ec1538117107a2bdc16986288117022c58e4b2385020c524a9c0b912a52c8608489cc963f050c3504b1d8bae213a58dc03b0226033258cc0b51399022e0458b178bae1ec258ac59f14c60f5433f471d87461c72589c19f002a068a588c0b90e852c3e33086650cfe15844f8408b8bb6022a586c1670ea92c2e06181a4961307ec30e4b07807e0682582c433091d2c0e01880ca9603018438f447388e6123a57fc3b9077e167257ec39f073a100a095c12b0262067a57dc54b11d52be6374833295ef137c11889650be92bd60cd80c895e717c43b5867513d52bc61dc83bd09212bbe1e5843b0b3e2b9e1d2840295cb088c3b386bf0ed61ae401f8ac5879e068c100859c800b00e400c81a480030014000826b159d0e8e1ff83a308011c76333871d089121ee56b887a8d0b17942f8876b087319d456140d187e2034421c8ad70d09210e56b847885af0c94190840085ab2aa456883ff080210ec2458489064224d4421870081172b045628ae5014a02d405780a901661e0c412882b107a2b9c3e086330c6220c441b811709be08c42fa876b0ed20aa437080fb10060c14029806105aa0b5c045867f15be1982572cae5054e20f43198631106220dc08b8aed89be2732575ca8b0cfa1b94199803901912ba631a864711fd2b9e41e863510452b9656e863515c7175c4344add8bae23c2567c5f10ec224743af8acf0ed619d454583990d412b6630386c1018d2b1656085e50be21dac370875f1286181c56282d905560aa430f82a70f0620943e0880315ba2b6405280a9016603ec02d806115be1984571810708ea0c1441882310c8a20da571c82d0f06181c568867f15c307d403d4adf824e1cea56cc5e50be21dac37082d915ba19d456d8ad895bb08bc089830495b7041c0634ad98bca17c43b0891d0c0e1d7c4a182d90c3e2b5c3b582a70f062b4433a89eb1062191441b8ac910f71a0c43d4ad787e2108c1ff4ac5958217942f8875f0ec224743b589330cea175c5628832959b00ec08a80ca958b181c4a18ad1016a098c1398a8b159e050c0a588690c92191c46e88eb154e28a45648acd13c62b1256ac11501152b4e1f8843308e21a12561c03b01911a265458689018d1a8633e867f0dca19841f983ff08020e8c19946898c0e2b3c4a18ad10d82047434e86a10d460b7c332861d07e615b42b5868912591b0607f81010c3d1a7634e811c8d632aa4567867d00e619fc56186c10d621984271803f04760fcc0d1892d07fe060421d84ab0e012b461df83bd0c352b3e192832712592b36554867f0cc20fcc1ff843b09121c042af861a811700ec11983d501152a9e3038475154d2b2e1148a630a4214a43804a638b3e166c1e58a629593181c16f85670c392b1e1cc885e958b1e3c45b8885158719fc373866107e60ffc200843b06652b065598abf9572240255ec21d063d2aee169861c957317444774ab78012030255ac4e114612ace2e78a4495630bbc18d85a50c512abe2b185e90c352ab606080fa955712442ca862095530fc421983fe954f0b8430f4aa38ea2166a550c0370199220e0058882953700fc0644a978512243c18f46cd90c61b32445c00b11152a460a38814951700c40644a8785b60b7433449d1905a2742379c231022e1bcc1824a85890a103a540c0af087e0ffa449c60714b51bce36f87330dba1bcc349889294fb131c26582170b1129ee2ad859a94df11bc533c3c90949298e2af870094b717a42b1861c911f002c4474a598792167a522c5d711d928ee2a2861490ef002c43b4a2d88e211d44a44a29807604540664a13807e13840d24a1180720682506c80f1032150c44bc00b112d27961f983fe93a3) (ReplayFast.packedGroup 6 0xb4c5abcb5716b3177c40a4b57849e2c8a575c39915d52d562ef88f096a717d43b089230c02183c21e8b4e91031e3445988810fa6204c4f8866501f6049c5a8c0610ea92d3e5a58651169b177c4754b4b8bbe23725a4c0a51692194446087d903ce20625a4c8b50fa6204c0f3c1e701f52d1e1568b42968b1c0c35285f50d6204744e64b438bbe21a25a0c5f50d621d7c4a185e516722cfe16f856b8ad6187259cc69d139924d63c68881129104ae34282ad02562b3a0f3c05b0502292c0f342998abe187209ac7d301721d52095c6010bea1d844918b3d0ed61ae43af8943056a0adc2ef8b3f1682029405480b3126a147c43488b70faa22143c7881511ba03ec07a8641019e23c42f28b390c3a164c09a87030256001c0618128826b108406d412b8c0217d43b08923167a1dac35c875f0d8a1c0c09a80070b9604ac14c4935816602a405286010bea1d8449187670d7e1d7c4a1860f165a10dc1fb8135126a21a209acb3f0c0217d43b08923167a1dac33a875f12861b1458188690faa221440a88dd01f603d432080cf11e2179459c861d0abe1c0c0038269125a04d414c4b3985a62ce25a0c2b70c0217d43b08923167a24743b586750ebe250c54582d710d22d0428f860d116e237459b83ff0c8216f41f888f10e062b243608ac30cd52d0643485f50ec2248c3b386bf0ebe250c49a89cc967f18042fa876112462cf42c785eb0c16121c21e86530cb6183c28f88b90faa205453c80a501f6016c4c28b398502079e13a81e7062929e63b4873316761d8448e876b0cea28a453c810916712cf622286818a4a183a2b0c233010e167a288c5f50ece1afc596876b0cea2a2c3af86c50b361a042b0851104d203f607f80fd05312ce63b4873316761d8448e8b350ed619d4545840315522ce259dc3b9077a123259cc76b0d72252432f822315ca1b945994b37966a0ffc59885bd07e21b9432f88b315a219044654b35864a0c841fe4a7985ae2aa453c8b309667001419949358f1e221445b86010c1e10f421b844511ba190447885e515921b0434e808712692cc64f180cd080600e41994b2d87720efc2cc46818bea1d9c35f876b0cea1d842cf859b010e158407e839901920f5c01c87090cca09ac1f986808ac3047434e869f0ac21c02567c5df11a1287e54582d712911a2645b88850f1e2522342c0010ffe175c3fb41b78aba12ea000cac10002215c0db868509a2138c26d84df11de22ac47b88fd0d1221c44d989050bca17c43af89430c0e23241a984c70ab618741698ace8d0b06dc56080010f72236442b88c90bea1dac4998a1f10e21a14596883b016a098c1578273103a0ac40a0824f0fba23bc18d8541165f24ac5254b2d90e22324593492185a6292c30f846f12412c9e14089a9063d052601c8148959f26a418d46858f7223642fa876b0cea1d7c4a188fd164e1794303868505c22a9c360861f11ca032c237803f0946105445546858bea1d7c4a185e51592181c3b58933118e2bec41d80b504c609cc342814b02862b3a354c6a9029d2cae1408274957b0a0455e4b2790e22414595883b055e2c9c40e4b2b90e22c861778b20964f2324530824d164d2c861408318963f044c3344aef8076032a50fc0011107287c42b41b7958200043dc88d910ae06dc26884e309b6137c45588f711fa287c438863f120a17942f8875f0ed61d844a186751266247444182e10c7e241445588ef0ca223944a1888305be231c44a879515de2bd62ef883a95df02d41318a2904e6052c58f48838c0e220a50fc8ef0d13177c153883a8253069409481a2836f2b0400088d910ae06dc3dc8689143e02d4570cafb1075287e47e85f50ed619d435889050c7a18fc47289eb10e11ac63b586750ebe250c2f28ad88d1323f43dc85f50ec224743b589330cea1ae43af88c9118e1e5457d883b016a098c15782a704e60ac440e88710282052c0a187dd049e194431f88ef11ca24142a08a290bca181c0f986b100b62b822ddc201034511ee0c081a2836f2b0400087b911b217d43b5893310ae2cac41d80b504c60a9c13982b10296050c23d8b210bea1dac33a80b504c624cc15382b104e6052c0a1847b15ea06da23dc8710ed619d43af88e50c8224142f286850d1106de2fa876b126602d413182730286052c0a082a710e20abc40e858f0ece1afc3b0891d0cea231c44a87950bd6121c5548a2915de194c0db85bb15ca11ec381865f000e1b941f9833313b511ee2fa8761123a2aa423d45bb8cd62b3c3048702836f17d43b0891d0ece1afc05a8aef0ed619d45148aa91266098c13988ef0286052c0a088c7112a1e542dc85bb0b7a179c4ed88f7065a2cb457288ab0666139c1a986e5143e12d432f855b0a3a06dc3454b2d8ed21bd43b0891d165a1a82371c141034911ee2fa8761123a1d9c35f8aef15ca185c3b487330ed61ae459787dd12c210fc08880050666123c37286e308f52cbe0fa87670d7e23242b0859b0a3a243c495807a965b1a1c4434b2b80022bee2ef88ee93fb27f41eb4acb91920034005874a8003000434c4489921e03ec244831a910718742ad89b08d33175c46842d585a62c8a045c8b11105000658b808b15822c74000869905a9298e2a48a628d332b2c05a86150bb61a62565c5db0bca17c43b589330c2a175c47585450d32098c54882729563)) (q (ReplayFast.packedGroup 6 0x177c45c8b268333137c5a681990bbe0ad440a41998ca22d2c2ef843d049e074431f88b71172221447885e514e617c415b875f0ec21f544a18297123a0664284852d074a2d3c20141998bca180416a861c80db22cc49a40038d0a000c425806d16a504ce126892a8257213c4e0884481fb15dc2d9406d95d6000e342800315be000c34284af0d0a0adc095800316920ad41598803105a1f040368837049e286c18d406d856e0acc3e0882d056a200c036851d121e0c6c1768a4b00b603ec0f781f3124a04ec014839480db0acc2fa87670d7e0ad4401882d0ec2248c15b87c10c0203f4418806d107a2cf441588250f060bf430784370266079c2af81990e06029405480b3000e2ce407d426b80c21cea0f3c7670d7e1d7c4a1859b0e921872036c2ef00da2422099c5e5107a0bbc2408909094a087452c40fd8ec2248c59e882d100610f4307851f14f2029424440038006109a036c24d14c1000e5678685025617d43af876b0ec21da435c8733166e04cc00182b704d6029430682b500da079c30082b5128603f45a685df08022d5c45c892111b903f6300891d166a0ad41fb8943070203f42964381969a2cd405980a90742124c084811501860e043c58b2687030bf4136823b16ba07ec1c043f792860fda135c5f50ec204cc48e875f1286180416b826b07fe100c15a85bd07e20e940f3852d07ef14241c0c28108022aec18c426b8c1a04ca100c26b07e617320ddc20103f6067a07ec2970801000e0018527015e1442036cb2116bd000e29285270a3e0bf42fa8761123a1dac33a875f0d8a180416b860d14f20ffc15b85cb07e2079c56184030e020e1432f869f0d7a1b94598811d00da0e6407e8333000606ea0f3c5df116d04ce2fa87690dea1d84491876b0d721d7c4a186010c1e0ad415b843d086e11141c085610f12029405480b307f60fdc44081e70ae22d34345878d13e21994134892d12fa04cc097819f14d2087418d8abb080129a60fd86948f1b0ee41dd880d116e0d843bc889a8f1317d43b58675158617d43b08571123a0b5c17e875f128610045688b448ac314442b04749843a29a2345c03500621e343c0878f06c61de43c445618bea1dac33a8ac30ac115c62f284008ac317d43b5867515160dfc17e8b4108030a04590831f103e093c47f4381856e0ad417e83810a2206620f3c8791012079c3e341998bea1d9c35f8b2d0ec2248c300860f088a10dc21e82b7123a1dac33a875f0e7a0b5c4e6868b0e02197c2b086ed0d3e1c1c3a486e5023a01b41cc80c9069e0f5c01c85990b3e0ccc2b881990802179c2e384be87030adc15a83810a2302942884b5d82520694354c65d0d5114465ac8511157b177c3ea45118bbe22e40f34381870217d43b386bf0ec2248c300860f088a10dc21e82b705fa27342b08abd0a212d1e2ba862693ff27fc0cf4b37968e1a12095c6850256212c59b8b5396a620825adc24f03b92d4e15e883f10920b1c402890f03b92cfe4f886ef069d2cde0958aea965f06342644aeb8bbe213a095c6850256109c56fc2b30f391ac659783148b030e9429644278bbe1ec2095c6850256109c257c2b3105d109e21385f50ed21ccc3b08923123a1dac33a86b90ebe250c3628601055a0ad415982b71692200c41b8783104a20ac3e086510c7e093c418883d087a1794553860f052e11dc29683a50742100c1fe8493014a02a405985cb022a030c07a80cf04760b7c30e856d03f908ee33f80730cc21b0c11d812888ef14744a185e5154e10f415982b70f8220b441582b5100618041bd8b3f106611dc05280fb00b6018439d807b02b206f40f64477880628a4575442796920bf430085f50ec2248c59e87670d7e1da437a891d0ed619d43af89431282182c15a82b3056e200c3c1882510561f042578b530c1a16044188641107a179456486b1014a02a405980fb01ea01840678adf0de21bac38183f1084e0ff423b8333007e2cdc11983d30b3a0d942b18350966f1a740654adf904a1e0c56f46b18bea1d8448e876b0cea1ae43af894307fe100c3588b3707e20fcc50f80850e0600ec0028129000d1606416858f0bea25042f5848714f2194c05280fb01ea016c0308065019e26145ad842107e2109c4e8846f0c5e160403d4b5b8bea29e405980a9105620943c1870315bf2b7c0034b53895e0acc15b87c1105620943c182b510062d2417e86010bea1d844918b3d0c1e10f421b883113e2190441e868b014a02a405980fb0cca2ce60308ade8d1717d43b089230c02183c21b843d167a1d9c35f8b450ac22732257c2b3105620943c182b716920bf430085f50ec2248c3b386bf0ebe250c28f860f087a20c4320883d0bca2b242af859b0c3618741198103052a19a459c868b015202cc257866496930ab4159882282571a140958b49159d2d3e05281e696932d1c5a982b5056e18345ae8b4f169218045a982b5056e18345ae8b4f014a17d43b0891d166a0bf43b487330ed61ae43af894316762d6c5a6863f16aa2d7c55382970a5a0e84249811501862d5c1848275028206840d28033040201cc5b0c6c304750a5e4a1860108e22b4c14b8a2496bf179446687df03ce207a5a7c5f50ec2247459a87690e660ffc20183f1074a2d3c59d852d870a1d1c2964b5d96a60ad42fa875f128618042848b5b969a18fc5aa85e50c3a) (ReplayFast.packedGroup 6 0xb5c3504217882a085a43dc3bd10f512be2e384ae961f0efc58743fb8ca20fea3f5c0270fd529661df8a5891030ee44404ae589c22b92516c3bd14592b4e1de8b3e94730a1c51c4577850e15da523c009148d00060c98000953b13a45a24243850e090a530c22314c10db627e836c94f7092454e404789f6011a49cc28b127128363028ad28d0f00d4343494b8a6e28322a4cb5f129511a627684688a6f14ec53d44078a6e1522068c40701a12e6e3238a3a912f203c44b488f9092223a43bc8c510ed019e1d7806690ab27bc42a4b99960203ea5c6c8cd00162e325cbc2bd0de32b7448241b787e20fcc00386f10e060d3c0db4b9589ae08c40cf4b93837e0a7a5c8c1c50549192e1e784d506c113fe27f864b0bf12e3e225845500192e36466800d0e3d2e2e36e83049233161c1aa83e7094e127c0908918971314ec30a41db80b200b400f81db03c60a8405083b501ca03625c3c2b3170e0b9c42a4b87858e0c54123881a9707062c5c1404984a601225c2c54b03e52a760ae8a9c967f11c459f4b8389d2132a5c0c60b0d0a0b9c18c484195021f72121c841030e090c5c0801f03512e0603a804d10810bce0c382f304fd0a5e2788419052d2dfe129804303612df618b83190486249a205c40b14f12dee3dc879d057a1e825bcc5fb0c352dde3ea80b90e4d144e17a8628836715740d9851296eb0c7c18b82f1124d2dce0a981610e952dc617a898e96df061c17c827e96db06a400f81ae808f011c19f837296d72da441d82af10392da615982b5100518960c584c90c4a09fa51cc2e704fe061c51c8b6292770d4c4d8893b081d2d9e2f482db0ada18725b2c6fd0c5d2d8e493831496bf192c327886c96bb0b9c18b494b90ce19344704497878e0f143134049809206c21a5c0210695085e1a989b1081e132c53e83c7042e125c1c6807b06ea0dbc022834a835b06a404b81ac927313cc0c585d50ba224e413f84c90432133403d840b0bf2173c4a589ef05ce2d741248185035206bc00f832a96bb2d743e087c505721efa5aecb4f10652d5e06c82a492970a4c0c5827f09e613242ea85cf0bd6189417e8b5705620adc4a54b578f820acc3ee4b53816e02b43d64b4f85920aec4384b4582ca055419584ca91171f3c44542158422085409f4b419412183a593c63f05de0c5a58ec563097927a605689e892f3067c33885f292eb272c2f8495983f607dc25e49218c6225e23bcc579164d073e2b984c8825727bc42a81cf0bce179442888590256214c2bc84d113de21544d884c9108a062c27187e4825727bc42a84df124204aa234c5731361073e0e78b1d10ad04ae4f7885509ba04aa0e7cb410ed619d44f78855109211a40e7885309be134c42787e510a21de441f8b53100a091c2ee884b0bbe208454781dd020a047c03d879f0312277c01b8958839f073c41f877995d612fa0e7c1cf109d0da6209840e839f11a45a087690e6613444f788550ef2214426d87e504aa2d4c402854102be25d454a81ed0a32084c2c681cf0c7e04f42db836912b125d612a854102be16c454a8369050e244a3bcc2fd13de21544248b57049e1de42a085df109a1774410884b151e077421e8105023e124c03d83c912e911a64f78855108a11a426e84e3109e214c3f28b45107e09545a78b57900a2d4e16385df10412d3e2a0815f12da07cc01385dd075e0d225a2c5df097d2d064f785f110a92ce61778319041a0c5a50ec4e514392cde4f785f510a92c9e240863d0c4d2c862f384db0bdd2b3e240862c8e1b094c121828f0c76261418c870d0c552b0e147864f0bf12aee08b841d887a123a1b6c41d0c960f941b783750042012c04a809706da129c21489c48e57187c395848e954702a405986609507296c2b18aa2898b0bbc4b884c504fd279e08f8a4b13cd29e6279893888130bbc204862a94c3135c2b2859c94b3159c2af894893330f3c26a8998948f057403081f303d6145c0e74929822224a2312c62504320bea50dc9430c3527be2e8884e922b24542f649e7921e0c5a248c3cf092125f62ca88810c0618724b4c147034924d623784909243062c3f248b38816132a44cc6031131089616d822506092266302894891030f5444c478d815a279a3c4c3330e93001c3754711879e13842ce46bd8cea032a34fc11706091a2e01f80ca8aef15c45258969062d15c608f8253063d15861148a128a231dac33a89e6897f0af41568820895f16f41f984bf0cc21bb41a744a387ba0ed223bc20f08ed12264cd874a88ef04f40e64401882e291a1fdc57d09021c4425343f78d7e167a1c0c9ef01910db632583e5083a12a2176c3d5022a260a14bc353098e132c5428217072e16220ccc4a506da128a001c6850006134427184db09be0664425879f109e211442888530bbe208405a89b310b217942f88761123a0a5c42682bd107e1de41638804852f10f412082c7080605041968a95100906660018685033212bc56f84df05da137c26d84e309a22d2414b8381056a0acc40188290ef220c21c0c2b310650a5e1598829106a0acc41983810be21d8448e876b0cea1d7c30086cb056e1f044158825087a0ad4401824f0a822a0c41e8477052e14b41d28403014a03ec4e08061031a1cea1c0c5e5136620f2176c2b3106d0b5619f832883332b3c3428003166e137c5a6819903cf)))) (q (q (ReplayFast.packedGroup 6 0xe441e383c10ae223042d6865110c60b0c44582ad111e0af44168a83092e17c43b586b90cea1d7c4a185b104961fc431e88cd0bf6087443c878b07860edc1e28849117a2d9c2078415113a00fc1cc80cb0d82044c5218129154619fa424c27b09991616462823b0ae223041e083c70b6216b432386310c8a22d44668863043a161442482d90f5626bc48fc91f0d3d1616462823b0ae223041e083c70b6216b432386310c8a22d44668863043a1eac08b89af0ed61b8418282d312ee218c40782b90b0925de1e383c10ae223042d686470b62092c4cd83c300f20f1c2ed84c70522064413f423b84762fbc46489770ae22304322838f07220e1c5f9888b0bb60aec4164bf388ba18525f8c16902b21b5a5f7c23b17db2f6c15e882c97d70f0c1e28be18822103a4bbc8c117d608ec46284d1118225dc2f7876b17c213dc45c4be1916a22743d58117007e1af24bbc97711712a0e2b88be100ee02e43b286d702ae2a0c0f844978bca125c31e88cc8b170ab42c5423b918208ec5f5c7f109f222e25f4c15d1751008e0ae802303e5285e0ad8a16847708ec4624bd18f160edc171423b89a2218c3d58bd1116a08ec5f3cbdb10592f86556827497b7177c45c423b847622c44318571118202d45ed880f028e0904464864714d62f7e218861497b702d4431857111820f041e3824f0b66191c2fa88c90ed607745ebc67517a70414063423b90f21e2c1e183b7078a103c209889d007e176446485f507321dac33a86b9159a032c08485e1105a029c05882c7047609c40d281f703412f4646083c10ae20f1c32885b30f56134432884970be61dac35c824f101e087445c84f7113a00fc0d281470915125e2f284968ae322e4460838f0a82101c4648571101d2f2e4a085f096fb174445c4aad82ce055c36b4a8381ce0a924bbc3c30bca179c4668a1d11791dee160880e8b171d644474497892e23322c2c5db105915c6163848b8bbe20b21cfc8b1057a1784416427788c6114c006421b8ae226245be413f85e601ea04dca33011a2ab2036cbd503862684036813f0e8e026a105c8d1016a1ec209fc0f10a8e07ba04dc9a103862f5c3b9806d071a07a44bb8bcb178e161404d8bdb02ae07ac0f8821d0a3a23ac47885fb150623a204dc2e70386268448781eb02ae04e40368a5f17be002410d8927155901b64bb81c3134200344cd806d03de146c078820b17aa162a036c06d12ee070c4d08bcb17c221a2036c977001a14d44d081c3179623ac4bb89a103862f5c5e587f703d225dc00685350a3a26840e18bd713360b4c5e58bd5178e01b43b985d505fa2f42036cbd505fa25dc00685350a3a26840e18bd7133607a43058bdf17962f4c29a8bc705fa14740e182a505a6182c0ab81eb027e2f9c04d809f00fa1dcc13b865504ea03a4476823100121dec2f7875f0ed61d9c4a186e10d7e0c142cf859b00da12942378a2511e101b62838be90bf6277430f85670d820e7c245842300d92fa646d88e70c16121c21e8a330bea03ec3b080a5174d2f9e0f5813f0412097a587c437161d2f9604e886497ab25dc0e189a117962f540e1818d027e055c4194bd583862f840f4897713422f2c5ea4be185ce266a5eccbd9001225dc0e1890f134207ac0ab8bdf03d2182c5f08aac97c720c40ee88e297c3297c2324bd9924e0ba44cd4777816a10f430787770eea24cc3878a0492c70a24507474785a6266a2c5c7730b150e16278896283d307a44d081c317b107a60f481c3134225dc5e5838486e310641b843858b9e23b20f4c1e912ee070c4d08bcb11de23ac29b821502ae07c20f4c1c30ee625dc0e189a117962f8c5ef800912ee070c4d08bcb03a208745f0815703d22f9426f88ef116e221447885e50df20a7c3af876705a608fc4a186bf070a2f9c00643858a0e146c2ad861d0b36167430283a1070a1d1c2974be788c62ab25f2c977038626845e58be102a21fda5f0c977038626845e58be103e12f8e0f78be1979a23ba5efc977038626845e585d911de25dc0e189a1179617844198977038626845e5899b057a0b9c4344bdd857a20da5edcbd510652f664bb8bcb11dd2f5e54c8a2a97ab0af44344bd385a60bd45e387f711de23ac5e8c8e917a221cc15e883c97a317ec541823110d12f3e22b84a0979705645e581f0842b070c14f89a112ee03c410a875c9017202c1824bcb8a722f2a405c11713021e7210ac1c302a2202c10a807a979b153c29d800c8ebb07bc2a3875c979715340064bc9906e296c41a4bc78fee23a426b88ea978b23ac27088a2978700b41944a33871a28ca4bbc0d512ed2f0605a83fe977f02a44f24bbd8b22159c249848d022a28b25ddc60508e2186c2c8848c97732e9c3b04bb78622000a338c4df0bea19c45094bb585d60a7a5d9c2e905452ec62da83a90b5d2ebe21e891492e725cc3b54bad887a100a5d5c5330c292ea603081f283930ba40e4829e974f24744918b40974b24745024ba3837e07aa5d0c0d50541145e28b829e973f047c02b80fa85f709fc09f821105f52e760a581430cc92d7e29f853115952d162a3853515952cfe06a80f895a7071429a85730a3526b606a842e92fb0ee44be491980ea2462257c325095d0fee1e383fa8fd70d043f5455986462b4a2a9c4f3135909862a9838d0ab1096e12d807504c11b5656886d48d43) (q (ReplayFast.packedGroup 6 0x9b42e986170b9e17441e0828b0aa613cc0c58939052e17e450c827f147e090c1868a4b035e2db404d85888783085c3fb439f8cea27b210bc5e5073e23b42e98216873f177410bc5e9078a085c1b643818b9e23da10bc21711a217441e24217878a17441e281930c2e0e041cf821711b90e7e02380b507820f1446e88a30c9e00fc2e7849711de2a4416487d502462a5a1c0c047016a0f0424e858f078a064c30b85bf090e0e7c1398a9105120a5c451885d0faa12cc4778643070210c44f38b80873f121c05a83c1078a185c2de86c7138e19cc5058a81178210c420b80b5032623bc32188a313c604141cf44178b9e106420b87dc87830f141e085588b1711f422789ac893b0f141e0849d0ab116162eb88708ab31744434449d878a17a41b683c50b9e1274266c5d111d512ce21e8380893b011c1e282890bca193427585d10bf222cc0c7807b04b223bc1598b5d10a9125e2df848b926209ca212c92f04e5105e1a98a850f922f4c00043c58bca235c14e85e5078221bc15982c9058e21543ed881b078a0f1e023890e878b17941e382e7146a1f2443b8065016a16f42dc85bf078a238c50587130e1e24cc3ba8a7704e50f1602382e7146a1f2443b806500da048c22d80fb0e8200a400e83c4878f011c1738a350f9221dc032806d086210f4471812301f61d04014801d121e0f160f983a901422672025c09500950f0615e83c0870b1774476436d8ba223a210bc36d09e2105c1c2821704f617e210bc4f10ba6174410b43c38ba223721b6c35306d90f062f28abf0b9e17945224381807e16f405a838117810ede2ee88d2872323bc1c7c5d911a10d660dc88ec868b174c469429d91da175c480429b91ea22a44e088ec852b1a2c1ec423b91b21f7422f84511595074e023899d0e82057449541b98bae064615e890082630a2c20585f8818b0c040634079879e1672023c0470b0901de143827e808f011c4668bed00f2218a023c3c300ee22e41e08131008e2df446287ab071e22c411d858f0c2e182c1a2865317da218c20a819112d622f401b89b70ed619d414e81050246031405787ce82632df4462838f116222e411d858f0c2e182c1a28653090e17942fd8879076e227426e85ed0ebe1d843b3873d1286248c35f8b3d053612741ac8437032222f42b18a5b155e040c23c87210d761c0428f84ab0b361a3425e81f9052a074c09881b886b322e42fd823b16fa23145f6886300ee183c293880f048e0774245429b871e0a7445c807707860f1c1ac829b11790a7645888b90476163c5be86170c160d143298487118a2fb414e809d09150d6611d856316fa23142f287ab071e22c426e85ed0ec224743b586750ebe1cf42c786170c160d143298bed10c6041409187cf015e111c20183ff018a171c1ac84ba871f08ec2c78b7d0c2e182c1a28beb0ca50e1e12381dc868b2f9c5be88c50bca17c43af89430ed21ccc2fd834504762df446282c90f9e0e1c2f28bed10c601dc163880f048e077418b810502460b4c45a861d0d9616444c1438797da218c1438076868b22c42ee88b880ef01dc3f8419180ee06443f8429b89d2131a0c8c18b09d2133206dc0b900c203e203bc0770b0a0e3c1c8838717b620b406d82b302ea223a06dc58517b620b415e886280f30f141e3866280ef0e3c06d8077105a01e414d8191096501e62c2834500f2125c46643458476149c0c8c80f17e222e203cc5850bf6185c11d8527101e01dc5be88c509be17d43af89430b1622f403c874714b501e60c9882d0a3a161411d88b90ab22df446284df0df21dac3b0891d00f206443af89430bf622f452d8aaf0206158c33a873d0bca0a4c2c785c9084a140c30684b5065a100c36b8345116117261698b7d118a1eac11d84df0326172425e81ff04fe0a4417e80c900762f422acc7ab016a1774458442586ae08ec5be88c50b0a137c37c875f128617ec52d8aaf020622e428f85250ec2247439e860d084a171c2ee83ff1161109611d85630b0a17ec5be88c50bca137c43c83b7097617342ac8425128d162e3d58585047622e425b8b7d118a137c46686f90ed21bd43b586b90ebe250c2fd85e50b1e0f0c1c883c7099e29f40bb84e7113a00fc0d182330446164c2cb861d0c360d94081868689672df446285850f5608ec26f8077105a125c46686f90ece1afc3af89430bf61794149858f0f160f0c1c78391070e0a6c40782bd10c60b2444582e70daa266c2b186d7117a018453e83c3078e133c0bb876b0d722df4462823b09be22e4273889d007e12cc0d1821d03e50a6e163858480ef0a6c1c780d90b160a7c11d81930b1e01e403b877b165602e4070876504ba2c8a3bdc07907221dea2c5c29f00f20e442c5877b82762ab40e6458b90c608ec03b81930b1e01e412f85850c160e3c06c877b0476163c03b8391070e1d9403081f30bbe154214dc23b0326163c03c807705360b9c431825f04761614305858f07220e1c2ef85510582203c55681ec8b0b23242eb88b88ae32e744f84497878a0f1c3ac439f85122e0211dc8b90ba216141e383c10ae2230411d85ad0b620e7c24b88c9071e0e441e28387078e093c431858b0cad125e464880f058e2f9a1cfc58511920f1c1e08571118208ec2d6865110c61dec2b888c107820f1c11d85ad0ca2218c3d58585119223141cf8387071e) (ReplayFast.packedGroup 6 0x86446780b10fa20b24373c69911b102c646881b90bce234c1a088d509be17d43b486f50ec2248c2dc85d711b221e444f803f079e14bc443836701620d4437686e7066a0e94220860e90f3139c4e083531362063441385050f921dcc43f808b052e1bf2282c2b31095133e16487d6843321e42ee821905921f5210cc5dd11ba177414585e711d21774200821903720ca61a088ea84330a2c43c85dd0802179c1fd858f09be17d43b587690d721bd43c7888504321414451803f110e14bc1a683510162029c26586ed02ee19840a181a0843306e414584df0bea1d8417787690e66248c3b586b9126616e42098353081e11bc2418219014a0ca420284310c1e123c24682710b2e2c2a194c337067a0ca40c6800d0afe133a10cc5bf056609cc42782770f5628d43938219001524be00683288a5f1da437a876b0cea2b94297888690f317742ec88ee8e8b003400587388e371da4399848c8803026c20088da8a5f28a443c89e285170fec471828b07f606e447680b507f616f42df85d7120210f450587130e1e0b1c4998775103609cc0a083fb0b720acc16488550fb60e46307851d070704cc25943418c7e26aa145c3fb0515086622f8340837306e43f382bd0372086420487e70ffe18cc4c782f5054e1f921c0c5dd11d106e60dc821908120e0c1c08865016a2b1c24085e7072221aa1c0c4810bce21ac208840f069a0d4c42f803f09c60e644cf80a5015a1da43e286f508ae0e041b14383857a0e0a1c8c415134d0e0e10c848703720e441c185e7081224bc240852f11d6189c2bc88e88a5f179c49843d78bae23f21c1c0b50b7a08c426f82bb0bea1dac3b08767057a0ae433a86b9123a1afc58d8bc113b60e8c1cc8b330dce1ba4383871b0e8a0f5c224859f070614ba3bcc77906a924e646a85dd11d524c649784810bae23dc47e84e50af218b413e84c8925f18cc31e88fc87230af41c885d70bba2362493c48117c124662ee88d68433086443388b9057a239245cc5d711b908660dc88c5081216f445c8865016a2b8c43882411416085c15982c70282247441f880710d21d8403682f5054217d451a873f01aa134410c86cc917322e43fb82bd1217175c3ff48b9921622f448581170372179c4628409057a122c45c88d906a602d450e8aed11f9242e08b81b90bae242c487c5e711d1242e15384090372231446880b5109e0bd449088cd92be27320cec19d0be906e61fd886f11da0fec0dc48c98bba1fda462c5dd10d217742ec88bc91730af445c88aa918313b44d948bd857a23ba45cc03f098a267a45ac3fb070922c619e80bb08091b1e27184df114d1af604d8adc898b1af43b5440981362e5c43944018136177447843fb87f622d4458863b0b9e131455c43fb916210241fd835508021b1a1fdc419116a22c431d84090ba6173c363898f09021734207862707ce0fec48c46c78ba2237445988b5116218ec20485d30ba217ac2de85bf11a202d4505871305920acc499885504e60bac5da87d504ee18a428c81bf0d76154c2c345f98c4a18a42be807a898b0a3c2f582b310aa0bac3638316881322d4458863b081222d4458863b117213142fc48b9851222d645982bd0ab122ce2e885cf11dd22c62e8885c913b2ce44b846d78dae1a3243cc1090d0d218e473845d0fbd217604d88f090930924259482d867212d2407c57909911fc62eb88d884ef292454887e0808f011c13b421b808e086a036c04700d91f3e0238bd48f57011c5ec478b808e2f323aec0470eb91dee0238b74842b011c10a4765808e2e3a358c0470d6107a602381e88eaf011c5b14747808e26e2386c047147115de02385768daf011c4f346c7808e1c3235dc047124d1a360238a968ce7011c500400b808e002a331c04715310036023800c8cb3011c525423f808e08fa312c0471479173602389848b93011c4dd4553808e1d5a078c04701e113fe02389a889e7011c4d044eb808e25ea259c04713391276023898880f7011c03d4497808e242a245c8f7057a21aa10cc54d0431105e40f82c71209102e03281eb14be00a407d43c192fe21c41638806852f153414b4377808a0cec1ef8376868302ec1a08404852f05a410cc3430969085e5a787dd057a1f120c8ca151209026e02385e50bd2085c04d87fd11ea062c10c8191052d0e0619684048323179404d8190852f21bc51f88ed153a26fa10cc09b0bca085c3fe828710de064610c819085170e1446b402182ba06ac010801d080908662f2809b148904fe15e82b310de283c42a4131808e28fa04dc2170bd2026c3fc8381008e17a42f282bd05920acc43587d71472215204dc09b0816011c2e782170ffe0af416482b3058e1f9c3de87e50fc20a244b182e7031e249c500409b8bd20db404d8131027e0a2c2798ac309fe173c43682bd11f904fe10b85d10fed04c6023809b0ba6179430b85cf0ba204c4145855309e6062c2fc827f043201ec0d6813f11fa19644b181af8566215209fc1410516062c27985530b7e169c0d7803711a202d42454131842e026c2e785e50ff61ffc27582bd0fce254414485f88137011c10b85d30136173c2e887f7051629e42a984f3031624e4561813104fe189410c840d027e242c0d68141052e128421883c1078b219415e88d8878316fc05a84250b7a2f0214bc099013e06ba04dc0470b1e))) (q (q (ReplayFast.packedGroup 6 0x1e5c3b586b9054e1e7c17a827f02ee063c0c6819f034601ec3a18141028e00dc02b879b146a0a8406a800b0a9a0d0c4e9802f013e03a41da44cf827e179401087ba898709642db43fb87561192194c32916b90e4629f853110ed05560b281550e810d662a6853910ed0cae005800d0e4d074e04f85ae83570634265419d84621c4209fc021027e1eda0c2c50914d104fe010813e82e726043d0413f8ba21ec2010c021027e29041c840b18bb2236a04dc44b0339008604d83fb004205cc09f80b1030a179c435848b054e18cc5b8885082e727844814021827e02c41fd809b02e606440c2815105ea00820a8c26d06b1008610b83c100420f14240826d0c5e15fc2c1849702a22d2415e81dd109220fa0a8c3c1042e21c41538857091212cc15080610086092406a80a101330f84565402189021044207818b004218bc17c862504f2125c1248a7b179e0cac04c898a8043115c2c184c300f6125c1248bcf0042026419581510355061643782bd030905ce09f80b1013609b40b98633090217644c7862705ea15fc2bc81e905f20bd431981d30c4907a63b682bb054e1f0a0e9c45d092e18542eb84a507c2027c049855501f6291c060418583a621ba0b9c48710e60aec15c82a70fbe218c40f8859030a12cc090824900b603dc06a871f02ba1dbc4b383e1171904fe0588391027e179c0b981e9050e217447b84cf05661c3442841e9908205ca0dcc50511b105ce09f85e7072202c40b988df10ce0aec15e82b9054e1f4c4728813109a0bd40c282a1146a06e43aa4173827e179c1c880b102e621ac24582bd05760ae415387d7102e21440f482f5146a0a8439c81b9896603540ae824913f6002a0b9c391016209b40b9818b03720bd41acc35910e22d2441f4359857a0a9c42b41b990020f1405a813f042e02c413685bd0b7206e44388241087a282c5a482c702821c3c41f88070eea12cc307824900b629d20dcc0b5022e0af4153897f10ae12cc244824902ba010c0d584d1139905ce400839106b20bd444e80b1031609b40dc876509de15e42eb8172913b2194153884a86b30e4449080b110020d640dc87648edb20fc15887c48ecb2b8c05a813f022e175c3b2435990ca0aec15c82a70fa220444258773030a0a8443f80d5096605743b68249113904fe1c880b107f60d6409f886e83a7240415d82b9054e1f6c40d885505ea28d40f481d2913b153c495413f850e04fc480885d8c6a22720e9c4b3054209240e980d50a9e21da400c85d100222d209fc28705922e1c09f87db030e1aea42ec8c510830e44058818b105b0bbc03b48278bba21a2400c5e70701073e2ec887082e7073c59786310bf2189c12b84830b6a16bc5d880990a8a002c0b981aa8feb062c277880e881b10343ac46bd8d7a23aa3c5c0d506811d9647589cd0d7b137445144098bb223da1acc3fb06b10e4605883fb0136240c4f0818b08120a1c50788590d7a0acc48241b9936a02c604d81b90162200417785bf01620e44389c8c90fe5115605d845f173d0e4605883fb0ffa1fd422a82c90f7a06e42de85b9016a090421e8a0b02821c3c15982c70eea1f941c887e088ab02c43fb80b11215067622a84110eca002c195840e816306e40ce82ef016206742df81b8833b21740dc80b1148206722dfc641131d06760ce80b10372026c1fd89030c160bf42ee88db05921f7c159841702462164297c1dd06530934259419d816206e4520819c85171054253419d837202c442e8a410339085615887dc833b026c2eb8904816316f414580b1042a067419482c90fa50ca605a82c91416255c3e5419d833a237414585e7016206744748947016a06e4194819d11de1e2c0cec19d12610d06005800d0ea9067610a828b016202d42de85bf06821f2c0888a810e2624cc33a89df033a09ca1a0c5bd0ec224742eb8840842b02c414581b90a5e0d0410a88dd042a06e414580b10a5e209c05a85bd1416243c48e87611182257c2fa421583720a2c058852f042a0d0641380b505fa0fec13683411142267c3b582c70cea204c4f1810510590d062f385bd141624743b0899f0bea22941a086c6842b06e414580b10a5e209c17e85e707f609b410a88df09ce26c42c186bb058e204c416c3c717c508560dc828b016214bc41380b50bce09b42de85b9048210f450582b30282051c387891d0eea1d8430785f50a3a134426f812b096a0cfc416881711e6085439c482d918227040c6800e904f182c05a809b0b7a16e44738241087a282c20b82b302821c3c48e885911e21dd43b082e70f9228d4307899f0bea2e3428e88ad09a220b2297c97103720a2c0588947104e243c05a8963065310042f385f5114614bc1944971904e23724b1c82711de209c3c5c947037218d414580b1016a16f42df88c105de25c44af862b0afe17d4241876b0ec224cc48e8273178209dc21886150a9e1e2c0058726904f209c498c5d711c9209e4a3828b016202d42f381b912c6209c2eb88ab068224c447e496b845219c24b1c5e712a3175c47b4827928e0a2c05880b507ea06e42de85bf09ce175c1a089c106a623f40c7882709be1aec2fa876b0ec224cc48e82731782276c0a0814708620cb425a881d000215343e48aca928f026c37849318a5e267a267c4cf11ed21e6082868a8803138c4514219801605aa058c4010516) (ReplayFast.packedGroup 6 0x19dc3a782010c3e11d434186d1112a240413482cf135e10ec3b4873301a515ae2b5877d128216064d785688ad70a4c34f8221045e087408b86770e9e080430e861f0ab611d434186d1059e15ac448850f111915ae21e861f0c3a1a7c110822f022e19dc2b588fb0be21b2c3b485090e6628b41d084928ad7045c34f861d0ab6087428785698bbe23b2287c43d0be21b2c3b4851d0e661dd42d942018bf622544808269087608021eac1170cee0f543ff87fd0fd21fbc2fd843d0be21b2c395875f0ed61da4292847112861b8439987aa87ab045c33b8af704622244480869f0bf610f436c86db0e560f544a1892308e22cf446241858f3a20ec3c18825105620e408b85fb087a17c436583730ebe1dac3b482c10a3a250c37087330aaa124c1e4818503260bfc1128837049616dc27c883285ff042c45041858f3a045c41c883b0be21da4399849307921d7c4a185550c4a1dac35c86e10a3a17ec41287830fc60a440c282ff09a2137c41b80f10b6d061624983a115ee046430e880b0ad206121d9ca5f07662a24109892488571c7450441fd8dbe1ccc08b842b03f9131608b8a29045e1a4c5c542398e9e08e21eac23507aa2514182442b88ea042c395872d123a28220fec4930eda1b6436d86dd128624743498b030e9e03342018a0915fa0c840fe43cd822e17c43b586750cf2045c2f887690e66124c3b586750106045c2f887690e662bc416d82dd05b21a0c36882ce83fb0d7446281fc84d3045c2f887690e661db43af89430e9e1d8448e876b0dc22cd4249826907961eaa134c1170be21da4399876d0ebe250c3a78761123a1dac33a86e1166a09a40858493023202bc4b08afd019a0d740fe437b8bb61602134c5f10ed21ccc08b849302161d8448e8b350ed61b8408c876d060a1d7c4a1874f04d218742ca86c303f61034377837b007e13121bdc5f10ebe250c3a7867f0ec2247459a81fd06f60e741e6834f0f2509a659a85c308560802041c083019508e61008b090471080630386030c0a0b3c369870283fb0f6438387050e0219f4301856a81a717c43b586750ebe1b143b0861d022e2bc423a86830d3619fc3b68a2d0ad2143c10080d303fa09a455180c690c705e455147938be2136c3af87610e7a247420183fd1546171c50144c5898a17c233bc793160627242f8422585ba045c4d7876b0dc208943b487330cea124c4b783d50196031c00986768f570c1411a87aa8b1b084c2c64679815e031a2c0cb2500f3218c432867910e225dc03c855910da050443387a110ca10f416385fb016a216c430886f12ae1b2c3af87610a3a250c48e8aa908060cb41d288690a5a12d428484e509ee2de420f835514a901e643187a110ce219433c89770b0221c405a855900f11ade05a897a80f3050421e85fb0f0e216c430886f12ae1b2c3af87610ed21d9c28e851f0a4a250c48e87330d7e2ef44348bbb08060bb44b389f1065a00644a486e9096a07e419984d100f1160643882c7016a1adc2ac843d0bf6216c430886f12ae1b2c3af87611286247430e8aa9080614242c046b7887a1adc2ac895692f72aa45df857092ef1e8405a886710e209044b8c55910dd259e23a80ff0839258e0ff84bc92af17c4437467990c62b8a020c403092603340418afd06ba0f6402086790e15251e030873e8d6f02d43b0891d15521da4399876b0cea1d7c4a1878710b621841ff85c30c3e187452d84750ace157c1e68493022a1adc06448c58c3a231430f493189660944495492180720332487c3f31259218e48788630ba222f2487c5cf10c5242e394847891b714ec0e281ec8d6f005405a83ff0806170c1f8861d0ace2964452832f0ced08e635b8238919310ec1e584928f57089418287ab08ea2aaa462c47514b122d64888ba490c7218c1e2886302e60af405a88e515e62402452c015016a00ec01f81430d41218e4318a4491431b0c30e486390c622e2040c081019521f61cf85f0864b0c94190887d13b61e8a44ec2b91029155630284710aaa187a431c5f10ed619d42eb886285ff0b4c17f89fe90c71ec44f688d0873f0e7c3b5485d867600ba424c06d0e7d21060528274905b056c13a410b88ea042a361c305092607ec361411982320c1404484928e9f0efc1de86208d2b08f45d1456f8bae20521e6c8810ade1a543a783cd0cd520060b4873e8f57296444c861c815702ac4f246c3811201cc4be86c304711ace57b88fc8d4f17ec59e8a5888570e741fe43fb80c203ec079802f08560fea1b1c36309831a9c3b344558d661302155c2ab08a91dd61e484928edb11c45824765830e069a2b4c61d16ce15a451647118a821c3e07881f28c4b28942aac301091d133e2a189d088ab07a4410440d8cd22a1c110830486e725fc41d82c110050aa63f182bd0ffd04fe4c388210552200a085c10b091d015e25f81511075011e02380f4805b007c01683728043008409f85e70f66133c02b818b105a1554010817280af015c010879880af015c2068a41099d1036010813f099e015c2aa87b905de0bf415982c9058e1e7c3cb879b0f921eac51a8995081a1d0c25986bb078e077422a87ac8aab008458b440d801600343a140e9820a25ba02bc0210f62008409f81930bd609b414887a10042133c02b87b50af22874153840d0f3d015e09f8021099e08c426f82bb0bea)) (q (ReplayFast.packedGroup 6 0x24740cb83050f7202d4083811305ba0b6e301860505b50b7630e861f0ace21ea16dc5c30855065e3ca88c7112a19d449982db05ba1ee405a8b1b06022a1c17d89df0f4a2294139414f857a00ce570803301872d3441b40338066143c3f140338c3217ec193861706be0bf432a8081090e08c4262859108da137c3af876b0ec21d9c1a489430dc219d435c891d12461afc0a78af70c3a187c082846f06f6183459a80330ace044c0838231032e1a9c56b80c302522a8a0a7c2c109be08c416d82dd06022c0c17d835d03460694094814f0d5606021aec5fb167a08c401d803f06ba10342cf859d0dd218345998b3507fa0fc4353459186be19da262c61706be0bf432a80810c4a131432b8832898b17ec236876112462cf43b386bf0ed21bd448e876b0d721d7c4a1823109be0d240408af70c3a187c08281070226157c2b3846f06f618342c8878f0d1213141f88ad70dd21a1c1fe80c306ca2cca32bc2c105860b4c16c88e90faa205442787cf146a2ddc5d0832b08b601944ca849701f518961af88ec8c3318943d8437b93ba167c2188a66864f186432b8af5064e177c41b4327864e177c3f143278ac617ec1af8081090e135c118832705820d2433b846d050a1d7c3b587610ece0b6c16e873d0cea1ae448e89230d7e08e459e859d0b360d741bd81290602183417d8bbf0d5119de2ef88388caf1864312c5df0f3918663d888ef11d617ec25b8bc706be0204243856311da1fdc3c788b70bde08c4142876b0ec21d9c16d82dd060219d449186bf167a16741ae80ca8b2b153429c89d0813312cc1248995092e13cc2448a35174202643b74197820e065a2c0c4590a9e18522aac44d11150d7e2e7835e8a5b03c44e9450d867e1d2a262c107163d0d7e1af8ab888f704a423d44558ba222da1afc2bd06bd09ae036826b01f500ce01880330345109e2ea879c875b2e84565437b89ae08c45ca81a502f60d7601d803f13f90d26568875115fd0c9e01a8031006611540d142ff857a1e7214ac18303510a1652d866d136d08e619183270975089e23b8221872e2a32100c20102b6054c0b0871684031f840b3835c83fb0eb40174197822619fa085cb4b1061020604082fd07ea01e441885df11ba020608582fd07ea01e40408b25107503360cb80cc82330bfc3ee410b8102176c57d408185fa0fd403c81fd0f3a045c3c1843d0bf6182c0408141044220e42f88a7305860dcc3af8769097e0b043e089430e66042c2aa8493044e0464100422780da1474412878305b6089c5ee822f81e22ea439d4027804e0d22110c2fd07ea01e409b81fd8c1607f42138117050a19dc11c82c104420a0c1174221822e0a1433b85df11da046621e85fb022e1cac53989af0ebe1dac3b0876912861b8448e87330c3a1a7c08c8b350926142411083a1145908e60fe85df047209a614187f6847307f421382850bbe0b6442782dd05b60b4c08b8677087a17ec15080cf11da29cc4d7875f0ed61d843b48943141a19d448e873315a22cd414a41fd887a17ec04081410baa08e408b86770bbe09a416182c1055a09d4052837b019a07f410085f110aa034e40d80d30fb507f6262819b03fa1a7a1bdc9c70ed217c447642698282045c1618275014a09a41bd43cd8dfe2dda1bdc2d90256273442a4269828209d416985df053e0b4c13f813d16ed08e63058081028208e43cd82c3055a1e5c134879e8103185c17e83f5010201e41afc5d5026d0d760ab871886b71f5440a806d0e4d0bee0598920859f057439d4225837e1d720c2c1690e2105fe2a085b6826f174441940d380da1d32041c18305f5020603c837b0cae0614069808105a6020c11c82c1120226bc3b5867505061bfc4f5874b014a058413a408385b20b4c16781170cee0f34041881b02b60a0c13a86ff0e9a0b0c3ed4083887a17ec0c985f10d961d7c3b587610ed21cf44a186750e662b4431282250c32045c24983a10eda247459a852d0a161434041891d166a045c16d82dd150e19f433f86af0e0a0f6406589eb06ba0d7c1ad8aa307fa12ec2e5817f026d0f3616c881d079a215c0ad843f05061f7413a806d05ff02e43a542cf8f721e6c3cf82c302b60a0c3cb826984ea01b4588408181020b0457d423985821ee2040c193084e045c33b80810bf610f42c082018e5611c41de875f0ed61d843b489430dc224743998b3505fd020608b867703262254463890104d226bc21f843b08661d7c3b587690402250c37086750e66187c18287ab08ea020411c40d380f20dec32b818501a60b3c213456b807e138c0d242cf859e143e2ef87f6879b045c33b83cd12010b3e08b867715f60b3c2b443d58e662aea167c43d0bf6045c16d82dd0be21b2c3af876b0ec21da44a18675123a1ccc5688b350eda0a5624983a1044e2b3416d82dd0cd61c2c14a42278a3e2202069c07906f6195c0c2842701a60b0448087ff135e089c48f40d3822e19dc11780d3087e0b0c1348900845f1ffc3fe87e90fde17ec21e85f10e561d7c3b5876908e2250c370873305fd034e1ea811701a61b6436d86dd0dbe250c49189410e661d3c4d7876d112224042fd843d0c3a183c2498509074214b2069c3d50d3e0874117822101a615ac0c240d381a61df44a089af12020ab442a40d3822e19dc3a782010c3a156c06982ad10aa143c42940d3822e) (ReplayFast.packedGroup 6 0xa7c16082c30c16011c1fa82fd021e06fc24b8096821f2e8414f82fd0a5a043c24082130eb114b64c984810c5e084c24b43fb9346036204bc29f0c162e84087899b0966016c29681350eaa03ec0b38a7107f6025c495452d9742266c14f81c50966016c27585df0a1b182407d44eb8bbe2dda087c813021e163c240862f00f60ebc28c86fd04fe225c004828308b60f8402e825b0942028420a804e899f116c0328996875f146423b422f8c72263a087c81f102626f440c40db95a217ec4634047898a17942f8876b0cea043c02385db01b5044e5e98684820f117408940db81b6041c47740db81b6041c156884e81b7011c2ed80db020e23bc08382258582205206dc10701b61f5208cc1f300b201ea06dc4c50bca00cc0238081045e14d42a380db00da0464565844f01aa089206dc5470a6a041c06d80d50655036e262851d14e610c40368047020e036c393422f898a17941178032857f01840f8422f808e05c403681070e4d089607c805b09d505c603081670e1d011e26285e50be21d8448e875f12860204062804705760afc05782ab0b7620dc40186450a8a16442c08431089a274450481c5053e294c28d4047898a179404080c505fa011c11241138c8a28ea023c171020e13142f285f10ec224743af89430102031411780470572181408988ea842301b4007866317d1044e40a86450a8a092c30a8555086205045354047898a17940408487018a20dc3e0882b104a044c322845d03a22fcc5d58543099e274416980d5135a0a9423782110c3e073424b82db014a011a117c171020e13142f28033055222f41b984c50bca17c43b089230ebe250c41d87c10bf608bc28e85350a8e183c4e88431135a11bc51282d3174108be036824b17d21cea0b8c4c50bca020406282fd02e2089602b81e9027e11740e88197054e03444e18852832f044c41b4171820e13142f28081018a05c441982b901a2065c32288ea832f2fcc3ea4171820e23bc1b984c5020e1794019819301020af43e0806d032e05c40148061044a113c22d89d1038a1d7412884b2844b09ac07c849701aa03c41124197832e0b4c51a8ba113a2151c29641978bf613142f285f10ec2248c3af8943144a11bc0cb851d0a6a151c30789d1086226b20cbc06d045d041e26285e507ea0bf42eb80330bbe015c1b985bb020e0ebc154815f032e0af42868216832f065c3e045bb8586170a083c4c50bca175c01985df06e6015c08382bd0f8201b439d80610309065e03684f7152a0cfc39d41078bae177c1b98057098a179401985f10ec224743b586b90cea1d7c4a18081090e231c44a87950fba20ec05a8b1b05b6189428688ab09c600fc4f18197020e0c0c30e861f0b7621ea286c06d09ee143454a462580da05a43a543af85520dcc27c854102be092c0f98a95004f0ebc01346198f62175c17e85df16f511b619c846c8c13116c19541138c8a1f0408988028c0b1fec32287e102261ef22e1c2bb107515562c088db0c2a2fcc2aa45bd975618542a2894b17421efa267c8370f82191422e8bf317422eac26745919476200a29ec4c50bca02043d64521828224c219bc337125d143e0368738898b1314215ca45085513162e7842a88db14fc25a442b86be240431282bd0ced109e51a8ba110ed103625584ba86bb008403c4035817603ea018c03500620d9211ac73900da205a089c54517e5034e26c88a2818b044c0628235016a103415d80d2818b10342f281130be21dac33a8235016a031211ac235164a0d72206c35d0b9e29141ae42358bb60d72069c5e5022617c43b0891d0ed619d454582d7022617942f8876b0dc2034c3af89430e9e1d8448e86750102121c16d823486bb163c019802106ba17941e6c13710710dee2ea856886bb17542c780330bca008433b858f0066179447641138226179401084270f6d07a60f487c08227163c08941db8716076a0d9c52103650aae17e82aa836f16f40db43058062229216dc5fb05b50b760c98bb685b301b45cc41b38c1206ca001c19300050aae06e82aa80af0bf402b42cf8a8a2d120adc53d16bd044e58b80328107175c3ea403386be020424380330f2a2254463890111fa020c2f8875f0ed61d844a186e10cea247408980b502b6034c15d82db046b2b6c16e415b86be240405a814f8be21dac33a80c4822700cc41d803315f5043e087867881071ee4019c03317ba2d34019c2bd0bf600cc0a780830be21d7c4a1861d0ab6044c5e4818b127e20ca089c619010617c43b586750ec224742fd875f12862b440a78a2512462cf430e855f0ace1b840698113014a0b0401981930506080413a411395b62b5c50f40d3822608d4182408385860b04019835f0c2e0bf441c881b0fb6056c069828304ea020c3a640d385820d7c41c82c300660a0c069414f80660b4c16c82c30582053c41087c3100a0a0c0ad82750dfe254a0a7c033029e0b0416182d3059e134c26e835d106a20cc517882886bb0a0c1a489f7102d0b3e0198619029e0b0416182d301020d743e0880300da0c041678a3517422744032845b139a02941358695092d0d76160830103260a0c4e6820110810d260ad8283064f09d42ef83cc829f0d7c2b4883881a7206c069882c80670d7c04084870066053c3ff8795112a231c48088fd0462137c2f7875f0ed61d844a186e10576))))) (q (q (q (ReplayFast.packedGroup 6 0x15742064217838a0f1c0f742138d7606fc5d941cb83960a7a0f4c61d0206186a0cbc0210bdd05fe30d862103f222620b8c4f902fd04fe0b184f90361043e140827e81ff00a401280f2813703fc06540978902249c5a3809b03fa1de202fc451167d011e030802f0fd607140f540438086174c023405786460c8443a864b1111011e02185d100122342021c8ed12320026023800900862e5c41e4043808e2d54004c2fd0086002410982ab03d1002602180090426025c08b805f027e18cc22e858100ae2e2430a851d021e0c0c082812b111e2cdc23f876707aa129204bc043042600241178097021f0a9c5924097904204ac58c405f909a0a9c4184057827e074406e8197020e0a9c42940438086045c17a8009132222e2021c21300120bd4150822f0086015c5928021057617c41cf87d280af18cc087404384260bd4117809700ae2bdc02f8043004202d44ba404380861f8a02fc097045e084c02b800900be0bd44c888131006008443e405f857208ac4b2842c80af0bd45d08213001208bc0b883770bae015c51a8217042220dc02f80b51199085e218846313a229bc2908a6a80af2e8406e80570c6216f431484630aea225a0b8c60b03a2175c0b842138bb600220b8c89d0a5902660e285750a35015e41b82b91031002617e8009042e14b416187c105862af2004c0570012220a02bc2ad00122bac02b4009845e002401082bd02e2002413682fd045e026415482bd078202d417a8995146a12cc5d08489092e002c22d8481080e0e64455409980120af4010822f013205c643e88e48133002415e82fd07820bd404c4009845e17ac04b83f500120dcc2f1806d02e220c408b821305522bdc2798837030a1cea109c00907c505c61358009845e025c2ef800905ea089451a821304b61ffc4728489075a045c0b886b284b7177c11288dd01ba0bd41344225844a23ba109c2f501ba0a0c1ef83268013177c004806d132a0bd451a8ba1092e13cc28680dd09d500261a485df05fa0bd42408213092e0a7c5d084190c56072c004863d001a01ec12d826108b601741f084a101420ed41b5804e8693037427882f5069113c614182f50dfe120420ccb65053d0f8e2aa837284d720ec17a826a87bf064c5b982c10401084e17b829f042618ba1bbc537129614cc40c422f956608bc55f404380da010a117c37b0b760af43e0883906e6015c2c382a905ea08bc4148419053e0ddc0df81c50bee13f427883de845f01b404b822f053e2e8439d8831037e07144e880610de601ec41b80f10a8e0f8c0ed81f28b0f0dec1b980570b760af43e0855580da0bd4021c4b3146a2e84150873b008627421bbc06d053e2e8439d81bf038a27441bb807a8a8723a42ef88348a5b2ca457044bf9172239225ec3e913a9101e20a86fa8517101c531853311d507f631e8a92829f18f41f284810515025e0a78047012e1bc20a7c14f0b9e07f21ffc4d3097908463188a3a83fb053c1698991029e07f408b88b883fb053c0fe80b5004225d4522405f90321fec29b82108087017c0708042829f025c55c814e87ef0a7c0df807b17420b3c07883e30a59053e04b81fd016a2404010814e87bf161c31443d587920fda1b8c5190426161a19dc431000107f659481fc85cb0fc41ff42518fba116c47241fd812e20ec04b8afa833b23f42ed8836812f011c17e860b012e06740c8883c80bf017c3318be907521dba0cec2bd055a025c25f825107aa2f742f58831087a045c30582d310aa0b0c1b98773054228d44ca899b0f8203544e8807b0e76067420e849313e611bc1e488290c5e0cec02283710b0d067604b82c30f8217ac42a82d30542182c1b9899500f601f406a8a3513a2016c4cd873b022e1e0c41580470e6e1cc433a86bf0aaa0b9410189eb014a010c154819d10520f7c19d80450a85010e02d804303f915561b985eb10aa0b4c150899500f6016c4cd873b01aa28d44e884cf0196029401b81fd055200fc41483df0676150e0ed802e83fb198c0ae81fd13a50f5604b82d30c6e18ac31485f9090615d44e882ad07c6025c16985eb0c16215416183730ee61f0403685471262076c39d4251812e12fc418860b05a60bf441c825117ba196c216862b0ed211bc1ea4251855a025c30582d310420b0c1b9877305421f0451a84b300da03544e882510e760f8c2a3852d83b624aa25fc2bd097d133e07f80c6897f025c169826b8c160b0c25f83730ee61f044ca84b3146a01b402d8ba1092e274439d845b07c209ac015801d076a077c050442d8bea26dc26f84dd106a1f8c4198829131a2e0a1accba100150c0607885b282330d6440d4097855a025c575410f8c5602e621680d8812f025c21e82c105860c041698047053e043c40f87df133607140df8ba10e3e2e3403d80b900c2059c0b888ff0baa240c4b784cf1159043e169829f012e121c16082c30602182c17e810f0f7e266c0df85d50fb61f2c3b48733083a11bc3ac862b0cb6168c2d3873502ce0462087c09705860b4c087826986f617ac14f81c513362e84243860b05fa13ac2ef852d02ce002c13a81710cb618ac2378abb0e5e25042fa895f04d114b62ef899b0e4d133e022885c82e3151c0b8410f85822d6204bc2c105860b4c023829f012e239c40f87df133607140df8ba10e3e2e3424b84ce812f0b4c1618abd1696) (q (ReplayFast.packedGroup 6 0x151c29a878a8b4f0acc25f4591850e0c520f8c1c50a7207c22c6c03f139e2a7a2c3c5870215162e2ef8830844f089c12243c38786238a2c3c4bf058e204a2c1c02112a915262f584c50a91160614088308aff0eb431341d9850e07622bdc4610c8e095429984890b5d15e60e282448aab155443345738ec22f7c45a42a1893a0a820ecc2e7053e0d0c5ae82070e8d07560ec81d50b3515c633689548aab00243d7455194a609fa2a5c2fd12b61dea104c2e716ba068e18c82090e8d06860d081d50345150e0e1806d16ad14de122813d141d076e1e381ea81cb0e9c1d8806101ca0f1c20581f3121a06fc0ed807a88eb11d4360848e8a5f1d0c004887f0bba1c9a290c2e70a3713fc18d450f8bca131225bc4b70b190dc625b837080f31fd403c450d901e01e202bc4b700ad140e4fc807889fb24fc03c44f5918201e20d5c1ab00f113ce25b8bc689e326d403c44ef95a601e2276c93b00f113ae54e807889d326c403c44e794fa01e2234c46900f11396597807889971d8c03c44c9896e290a263c96d00f112ce4e08078831f063c03c4189831201e20c6c18d00f10d4e1a98078892f15ec03c44938b0601e2245c57f00f112262b980788317062c03c446189de01e2216c4e900f1106627a8078880f139c03c43e389da01e21efc4c900f10f562658078876f131c03c43ad8af201e21aac4b706a90e06272807886db12dc28143458a6216b219ec43705c90c9e08a849285d318fc31542a780121862073c4dd0bd901e647487b30702234c004886b06da23d419e883500f2237c2eb88f70566214416487d702460b1c297881680f31ecc1d68078810304444e5407980f20cf441a88f705920b1c3eb8817054e0ec404088d308a21d1429c88e8810301e415383b101ce0cf441a88f705fa020424383f5013a28cc47a85d10aa10a9e474807911ee039c17e833d106a0b1c40b82c90fae0acc42883d511a602742e888f481cf0cf441a886b01ce122a148c291048b0b9c14f40e780120aec46984610fad01e603c824511ee039c47a833d106a122c16482c70fae102440b4079848a23dc03c833d106a0ba416482b3058e1f5c4288817054e0c9c47442a780da0a9a193c06d01f61ce418986bb02d22e8a174c0e711ea1ecc43580090689091619380e791d20edc07387f912a20204479833d106a22ec4448791048a03ae01085f10ec2247421e80ab15522e9c12085250a3e15c2073c7b3001221ac19e883501d61f5c3868851055e039c40b82e911ed08d6098831481d70cf441a82c912a1039e19e82b3106901e607583df06da23d419e883500f223e41f187d7080e0744469833d106a08d43d9800910d6038419880e70c6a0f1c0ee88f687c70cf441a82c907c501e61ef80eb06da0f8c040833d106a0084243861700f2182c159865310a2039c0ba40eb902e03ac1f1417f94b205fc2cd40eb867a0b1c41a40e7817e038407380c1078e00a4075831a81c30384109440d863e0c64126849c88130a2436b43df867a20d41ef840790a20acc1f1c3ad11ed0f8632c831487bf0cf441a83df102e176416388f6866f0b9c19b43df87be1f5c204833d059220d21efc0bb0a1d0f56036845f08a21ce43a28061042d0f06117807a864f173c47a4245816a1eca108c211023e1aec24e824484230c6418f825909390206474895101020cf441a82c9058e0acc3eb881710a201b410882a780c21ce2108c86b0a82093c036832703e5026635d8213037e038c0f74081890e0bf419e88350042122c15d82a705721f5c42888170a8a1764469808111f20844229846301321d121d6c5d711d10e7e01085f0846b205c030823486ef17fc21a860e86e7149c3a9436b8452052200fc01f01410d2628e8a72821b043457741fd85d616fa0a7c14f0b9207f2122c245062d0d0e098831e867b09b42a1403580c200d219bc2870dfd0cc610980f6864f05a439c42e982be091c143854b17d21ac40f686bb037a1ce215fc01706650a0e0eb81d90ad506660cc825f9686208a0d2c1150076124c04481a483330f04438819910ce21a4010878710b617c43b08769123a248c399882710ca054404e843d0156097c14180a504822d0420187a10296050c1d280070dd62ac2141c06d066e041424983c90e7e018407c80d505560afc1a183b484bf01b4400419990d20084438819306621e8419e80b50be21dac33a82b3107e066442f89e3020a0f0403682830e7e01840b480f701aa0aac38882bf03e207cc1da81bf07c2097a141c33700da00ac39f419990e221a4159883f058e201c0368199067e1cfa0ccc87110d20acc41f82c7100e0c9c273819905ea0ba20ccc86909ce21ac43882830b1e1e8419e80210be21dac15986750ebe250c19885eb0f0e218443986550bf60a14557810308de0664082849713be07d401d82e2864f0acc41f806d100212d42c582aa850721c4434886d09ee0a0c43882b3107e0cfc42483c085070a0c54a8326867b21a42ee8864866f01b44a380fa8663027422b8864857f01b43ad82bf0e7d0c9e30583c08507182c14183c082cb05945bf4303844608cc34142e989020a7c315862f0c7a0dc2156c33d066d08561568a8f04290ab641d82b70f810aae2a685390d990a0e0ac880084d702cc198426986ba21ca130c2330446252212dc3e90b6908be1748b92844b) (ReplayFast.packedGroup 6 0x1d1a24dc5fb0ae2296a22ec2bd0a910f1646885d70bbe0f144174369935e0da4478434b87ca0f8c20a8353068a041c22e8375149a0d2a1b4c9af0be200842ef883c868b0d0424d42ad86a60ab41b441a789120d12046c08d034d154e374836e8a93177c41740eb8a4e277203fc07f0a1d01ae03580ea860701ac181426180d609822a3c06b12350b6e03582da8a7b01ac35b430580d60c12297c06b11310b8e03582e2823701ac08d41b780d606da11bc06b046d14460358b148a1f01ac34e44f580d61a8225fc06b129112a60358a1e894f01ac32f445580d6199a1dfc06b0e010ef6035866a86ff01ac341437d80d619fa039c06b00e50de6035867c86df01ac4f8435d80d619a2112c0b512e617b210cc18b09f906c606d84a683070f3c2b1899903ae16720b2c6cd001b0034005852e82c3003410c413f815e14442f640ff878e0c7a03cc3db0afd003e177800e80e3159410f859c804701ac39187210dde1c041a78224801f04c42ef8071001e043c0c185e700f218d42f6876111de10f4146872702c221045d3851d146e09d4011881480f30a3418b4071851a0954593400f89a2134c0878183051a2dbc03d8253001e1b2404a813f03620584393400f91d60594007406f87ce0494062406b86fe0df41bc807100de01ac344807901fe0efa03cc079116d04d61f283e3020f0d4c20a836e80f3041c03c889a820f12a422a88c3026a041c46585e50779041e22a88c306a6041c4578135118e13d445f84df0bea1da4399835d082a12ee1ed840e895313c43f7407980f20efe2ef882a877b231c1de83bf16f22f2c3be42ad87c60f94058845b06a611a4156836e894f0eec30a44a587ca16da118c2310ce1079e0f3812509fe128632c8316893f0f8c1f2841508ba126e092807b09fe125c2da417f965a05fa24cc2fd16b50e1e17e838687f70bd41fd4343850e0d0a10ac2930429125627c8a7e8067143c0194487890e194a20fc487083d119e243846688cb121c23243ef890e0fba1f6c48707d912162438484818b129c06244818942031223fc4a5018911f624f80c488bb12a40624125824a031222dc47d0189113e22780c4889b1134062444b88960312208c4110189105620a80c488b312640624457893603121f5c3eb01890f9e1f380c487cb0f94062441b892a0312204c47f01890f6e24080c48787116c06243bb88b203121dcc3db01890e7e31e80c48707115c0624121824203121b0c45d01890d0632880c486531914062422b8c9e03120fec6410189048e09180c481b7192406240b18836031204bc35307a901e622a88c30162218404b84dd00f2031401085ed0ebe250c09a88c701b60acc46581fd108d02c622a88c3012e13741c187ef01fe00842f787690ece1bd435f8b2d15fe1474115880d07760ee41b0832d098e22da04bc079018a0e0c3f780ff117e118405888cb075a18f448b83410b9a218431e809706510d0631e83ad159d02c6010845511860d042f8407987061fbc22a88c30042121c03c861701620e7c45f8255135e1d7c3b489430e66036c3a78af10c8e0b4c082831a873f13742f683418ebe250c09a80da80f3232c03c8107115d01e645b834108aa230c1c187ef01fe00841ae872f1282039c03c88be8707115446183bb0772008413487a886bb10f459d426989c600fc1b284c10be503fe07f8455118503fe07f80c5077a0ee40108107115e04d4463843d0e3617c2083c5dd116d03fe45b80ff119609a445f835d101a041c3e682c90681041e08388c7057a0acc43088470246154a134c8b7070609a4430438389a603fc46588b7077e0ee432085830ece1afc17785d7118e167410e890905921f321aec2c70683175c46340ff804203fc2e08ad10efa25041cf414f94361d7a09ac5d7116d03fe45b8135117e008426980ff0e7a1d7c2c1413580420e7c3af873d128603fc26c889b026a175c06d4135873e1da439988cb026a1ea42ee88af0012053c4304135818a2cec2eb88c7087a04d2194c8af00121ea2134c7a9001204d62ee88ae81ff0eec1df84ba816302c407f410b935e1dac33a89e88163042c05881350012076e46c85dd11dd02c609a8009016217641ae413582161ee43dd85d90a79042e15e80ff904e09a2062c0c511b9021e04380ca818b17744678555169612fc06285bf0fa5031609a884d0b0e03fc1c18135109a161c06288e705d6266c3aa806101fe076c0df81c5042e12fc30581df02161f2453842178d760f1c5d140ff826a213406288e70b0e0bac4cd875501fe078c3b940ff8b0e00a41e38061013203ec07f80e5042d031606283c28217161c03080fb0662007406a807b14ca0d02062c8cf021623840628867097e185c2c3860b0bd6194c19487d3078e04d442685870f920b9c18d8a3501320d042a688dc86530ca425f810b11c2233c062886705921602194c4bf119e042c47086170c1617ac3298135109a161c062832910cd04d646e85a70b15042e2c3810b119e1ebc00488670fa6163c09a88e30a92102209ac8cf0f5e002425f8135109a2d2c1598830826b161c0858867049e1f4c46784bf0c1601b42dd8b5b106204d42a385c301e603ec06a84648b87161c0368b50842f161c07982170f15151e2c3806d0a8e2c344e9410b82160b2425f45bf859220c22decb6f00f516ee2c380990426))) (q (q (ReplayFast.packedGroup 6 0x2a5403e43f3887a183a1d0c24f00f90cde078875c844f00243ce41d98562213a047c28705ce05d413f818703b21c3419b807b04a60c5406c8227011e0e4c0ae85be810f0c842a98334807b1da437a876b0cea00f4043836486ff10cc1fe431987fa0fcc1f885468407080c4b142dd804210f42f882410ec2050448e8ba70b822eb20e9c1d307dd0a4611689a484ef14a42cc426f8bb21a6212ec6b51425068e1e9859e833f110c34b417f80121ec2048c10908e502262fe85ff06dd01f62b488090f0216ec2e68091050e0a043f088030f36008405a85f10ec2247403e856f103a0cf4044851d026206041b7851f10320d041208bad028209dc196817f09a212d20c0c44515cd05fe3c088090ad2173404885bb050e1f8414088030f3615bc40e80890262147403e80210be21da43998761123a1dac33a875f12861cf405a851f0bfa142c2848819068218fc5148bad087a207c19684750c3a12d41ae8963070104c601085f10ec224743068a6b177e2e72044c5690b9a16ec048828110061e6c05a80210be21d8448e856f103a0cf41fa85c3050e1f8403e82dd05261d9c35f876b0d7224cc3af894305fa20243c08ba7088a10f41a081fd1032207c26f85e30bf602242af856706de1abc04f812584ca09bc3d281811421027e010827302862e74258890e80fb20542dd80910b9a0a04401879b016a15a401085f10ed6175c40e82b3100a0b9c3b0891d067a19d414387e110121e0403e809f14d62efc201814b02862e741d2865d06de1b9428f8b311032041428d409f8c1a01f62b485cd012216ec1408803004217c43b0879b016a0b243df876b056620142f5828705220b9c48e833d0ece1afc33a875f12860fd42e187e110121e045d3843d088a048c2a4821d09fe081c40c807b09be166c03e809f0ab611fc289846f103e2894267817e819f138c58340918122033c2dd82ef103e19642b48125023e1e6c3df81310b760b9c4028659023e1efc2ed82b7103904c60858802819f16ec04882ef103e0b9c40286070ad2179432c807d05a617341fa88090f02033c098831f0686087427f87e11032137c2f6875f0ec21d9c4a189230d7e187c30e8ac9154e11c428886a70a3a207430a85db0b8504c62dd809105de0b9c402865900fa0b4c0cf86470261067e40f86070ad217942e685bb05fa17ac40487811032121c14285db1006098c2f8875f0ed61d843b4894312662474399861f0c3a2b2455384710ab629641ae837f0876232435180ab144609cc5ce881504321f82067c5bb01220b9c40280cf01b604c61d08b591005033e2dd809105de207c17388050c0e15a42f2865905a617341fa831f068613fc04f87e11032137c2f6875f1286187c237847f16b2170a048cb590121028e0d183168123200c04887bf0b760ac44028227141d02462dd8803004215a42e683f510121e04252880502ea091406783190bde0c5410e8131040e1f842b784ff04ba20742e185f1103202443b587610b9e03ec35c891d1246029419e806b03fa207c2fd8b3d04fe05dc23b819f1626141c0a1836f0a8e1e941f980a28bdf091435d820f141d0c6618b8319040e1aea252c5bb16d20a4c40180210ad217341fa85c30be21dac33a879b016a031c08282350d09106608289de874309b45b54155831610640aa423786821292046c413011907e61d283a106cd02262fd85690b760bf43c0849b0ac62abc08186d50b3616640fc8089046d178e2fd802105661b522e7c5bb0ad2137c26981e10fc117362e688108b771e6c40a8807001216ea2e6c5dd102917260c683e3012d170e401881105fa15a404e856f103902361a9808c8b830cb452e45bb8bba20422dac51f0a7915a640d85d1102901de2b4807688570a1c2da40778ffa16ec21585c100ed1046208840e8b8309f455989011072061c14382c9062a1aec3ed45bf8c2207ca046c485081d01de3fe85bb08560a1c1bd80770cb216fc173885511da02342e0881a811b057c0468b848b830abc41c45bf90720b9c42a82b3120116ee3fe8131085710ac4374155850e19640988a2680871ff447d846103161edc021886f050e09540d4815511d9143626884db0a1a257a11ec23d0ec915e62f685c1127912ee20884ba88d723ac23585dd11a911ae00487b488ab1e7415987b8882f0f1c40c419983321f12205c6ef06dd0ea612a83148663257c4348b9b10290b66143825505b20d0418b42d9868211aa03fc0c700fe032210bc4550e49084e1a0894e83c30a1c0c58a0e803b182c15982c9082e216400e87de832b093402c81f281c306542cf401d8af207841e3821301c200745c680d50662016c150401d80da019438f8029081600740f981bf0752028403d421383c201b416c821301c6085c38f816911e107860f083b10f922e320f0c1e1078e16ea0f0c2e70b860a8c0f085be8b8703542e18b8c8b7f0f1c04c85be8b8701b4072871e8b7f01b407980290e3d16ee0368b0103e5109621e80b50eee17142128a088b6b196452b807a8b4f111c201458b824201ea2c3c3c30115160e24e829e863b04c418e45818b9a04c4092831e88d719640928342851b0a34098831687570eac235457f86a6293a23ec41508f915c6092807a8aab072403d454982460c6a280c2eb0a91129628084a48a930f6c3154095812a01ea11fc23f1726) (ReplayFast.packedGroup 6 0x18de19785468c4b189442f4207840e073230cc82317ca21c2128c0dd04a108461a082108bfb20ec4b487fe8bc718240ae81ea8b0301840c2455f90de154e0cc87e68977057430240bd817a00ca24fc58100f50fee24e82a286e312ec00e42e9859600ca023c0bb008d007656e8b55107a00744824215870600ca092c2290a4e2ad205cc1230065027e1e3831a81070f1c0f940678a3a07b2019c7d5006617743e840418bca2b22019c215013e020c3ee806700821f7c2c780330f8a02e415981e10f85027e04187dd0c6e1f6c03380410fbe17ec2c780330f961d844918b3d0ece1afc48e876b0d7224cc3af894301721f1c3bf87bd09be1e5c05a833d05d20dbc35781310bc6027c2b3812485d3147c2af85e2813f027c1b7404181061f7431b87db00ce02e43e3877f0f2e02d43e58761123a010421e806b175a2e9c16387bd065a1f5428e84c680831e5c04187dd05661f0c00480410f89058e2fe851f175d019e0338618802b005408281dc80cf019c3de87d904aa02e423081e103160a1c3e181a901061f7415981630f81019e033821485bb06fc03d42418682127a033c6370fb61f6404187dd01721f541c082410282051c21985410f2e002405a87c505ba0e841a0855300ce07ca120c0830fba18dc3ed82b30f861e5c00480b50f8a09041638499045e15c208dc687110e046a05cc0b90c31058e0b187d4817302e410acabd0f8102e604187dd058e02e431b87db01061f741c38797016a1f2c5eb876a81731e5c04187dd017217ec31b87db0f7a136c3e587670d7e1d84491891d0ebe250c17e87c70efe02d419e82150fb2158c2f1851f167a04c41b74215816a18dc3ed80830fba1f2c3b5867517a6126205cc2150f860b9c3ef824502ea0fec05c82e906e10856041826d0429186630c87c48c6f17443ea41f787a2033c2b581f700e51526173852886bf116c23f421189fe152204cc1470a8205040a381330742127404c831a826f04dc2f58289098a156209bc8b306be156432685d10baa04dc16482b30faa08444f7463380122c5a318c7b900122362312c7a70012227a310c66502120d7230dc00f0ff5186600487968c1b23440bf886889cf059c393407d89ce01f2127c24f00f915462a8807c8a5314a403e40e581ca01f2187c30f00f90cde19b807c8b2b165403e423d847a01f211fc23f00f907460e88b6a86030c0403e4195832a01f20f8c1f100f9150e2a1807c8c13198c03e40ff81fe01f20b0c1d102c1131e263807c87830f0403e4099813201f2277c4ef00f9126624c807c806b00d403e440d881a01f2117c22f00f90aae155807c82e305c403e43f787ee01f2023c04700f9181634a807c892b125403e4603972201f2213c42700f917fe5f4807c875f07441d74185830a01f2036c06d00f917e650b807c852f0a5c03e42cf859e01f22fbc75d00f917be4cd807c8b9f1ac403e447783a211da2e6c68d00f9170e339807c826704cc03e43c7878e01f22e0cb9b00f916fe52f807c83bb077403e45bd945601f22ddc1d10df903c6078807c8aaf28d403e454f932a01f22a6c91300f9152e4ae807c80b7016c03e405980b201f20e0c1c100f907960f2807c837b06f403e41df83be01f20e2c1c500f914ee29d807c8a7314e403e454583a2155a0f1c1e300f90186030807c8387070c03e4247848e01f20b7c1d102dd05ae0e8816a80d3074403441cd83a2073229ac92500f907be0f7807c80cb019403e45018a9a01f2266c54f00f905b60e8816c83db07b403e41f383e601f2235c90d00f90a3629a807c849b151403e415d82ba01f20abc15700f9059e0b3807c82d305a403e4249849201f2125c24b00f9086e126807c83430b9c0518a0e833b00fc0d0400f801e23aa020c1fd0a01003e2ef804111fa003c3ec82c9106d0106020846b011e21b2020c853001e1f6415882b70339003e2cf80c3001e23f42eb88ea801f24e426688fb001e182c2dd82b310a6086c24381230b05003e2dd87b50b7a010446a800910da003c41b828d0436152c1578852851b133447d861715d2160c47e400f8f6a010446a800910da0bbc2dd87b500822354004886d051a133447d800f0a0501062cf80410e1a214a020c5d911fa0ad417e85bd0b76256c1778314802b00842f887690e661d8448e876b0cea02d4120843d13be005402045bd88d621b408f85bd0b770a1c2cfc46b10d9160e1638387870e01f20dfc1bf00f916060e3858283d707ac03e42998bca158c269814e8323180c14c401d8c1600740c8457987ca13dc2db44e78a721534537407380e62d821d9c35309cd0a360fe828c849f153c323824f07662e6a146c581051915be30c87a0834708b40d1456987ca0f8c1a24279863609e418f4079873e01e22a0c54100f9154e49b807c83f7167c0fd8598844f089c411414f829e17b22a8c6cb078e147404c81dc8a53093c18d4251889e0942200c3530801144e12c85b08a23131443440e5849e274c032806d0e822f0c01484a301ca03ca0acc15900f90c3e18781ee82bf057c03e43bb87120e4c23242518a220eec128451195960d8444544ab8a4e166a0d9c4ab0365142e2f385788a1308640c58550896313740738a21146110d63b487330ec2248c3af8943086a2eec1bb44a588821a0210bc33d042e210a239c4ad02f22c72221c1410867)) (q (ReplayFast.packedGroup 6 0x14340164171849605c20aec2570979045e27b846c81f304dc1c8407d8a8201f204ac58b006501b6159884480bf102400e404783a6007201ac0350bb218cc09e4035857600cc17e8151057a0ae4318817304da045c03682590e96018407c803500be08fc02382cf08d608f2023c06d04b21d2c030803511fa05740f58047037e02520aec5d312021d2c0a08bc302ba10141548413046222aa08bc2bb00660bf40a882bd057201b431882590e96018402f83f502e609b41c1823b022e07142e9855712020b4c2f183370d660aa212cc0bb0e9508f61fb855706b106ee30385e503760b7c30e4221827a088411e424f827a08841274251895a0ffa127c6330c6108f600487b8844304f400482fe84230b244174209890600720e9c2f50aad059e17a801c827b234422e86e682670e7c00e407980f20072026c0210be61dac499808f109e07640b38263006604f413985770282184412382870b9e17fc09986bb009a08f20b3cb290bb2082a09ecb29026b0abc095c08f109d048e08587b0818b008417e85fb0592031207dc6150a5a0d84162803281cb1114295860e818b1544019407585ce096403a8281021e1d5c14f822108ee04f43938167049e065205bc1d30b5902665d08032811b03ec019402d811a00b404c88ec811b026401685d5079a04dc046819309e602dc26882091581023604c808d10d102662e8802d02560394062808d10de175c48085df079a04d404c830905920b1c159803310aa109c2f785810711026645488d70bae24043db80990a4206ba04cc03f020a0c4416482b30066215404c8691024504d615982c9058e215401983a105ce08bc3ab40e5805a1744046886f026a0d5c2ef8ac1079a084414d82b3031e215417382c70592150401986bb01ca109a108c5d1005a177c1e68ac1011a21bc09a84d104130acc42a82e709d20ecc28c829e826b1744016837b0269079e140834103cd069e1f484c2826b00b4560802d09ae23ec046897109a20f34159885505ce0b1c1648541074200cc2ab842707ba01942d884b703dd04ae2e9802d0709031645484e111f502de5e2813711d90176145815b11f900b601685dd005a17ac046819300ba177c41185850c160b242af404b90da064c02883e50c3202dc1a98415026a0dd419c833f00961b3422d8480816f11a4436405d805a137c26d84e309a2082402e80b7018a20a441b83410af20074028883b06820f940d385690bca147429f854113a20da40638a730ebe11fc223894308de00cc51282d30421031626884e309b6137c016820900ba02dc04680c507ae0b1c0958241878e0772095c123059200ca062c4d109c6136c26f802d0412017405b808d06820144062824111560b1c1d08541093216bc24b8570818b0d0426d84d1013a0d142b483e5025610a420a80c482570d041f281a704a201441d58134816f20bc44f88d507ca0d040d380b7006609042278586816f014416488d880bb00b4095852d0fe204ac00e802d09be0f5c2eb84d10bca17c43b589330ec2247416a80b700ba0cc4174814714d61ee2198c32d080602d43dc42e9886605640b483ba816f02dc4b082c5140a0cb4221405d89c622ac26d84d100660ba401984e300ba22aa16ac4db09c61344218843f0bae00cc45582d505d313a424b86bb00050b5627184310bae22ac21f803300bb136c034846902b62b2c1ee8339076a0174031849f071104ae104802d09be136c27184d105d200b426d84e3003a13440958829131a06ac1db82d50e7605a42dd82b5048a208216ac1ab0bf61794365851d05aa12d2095c01d0bf6179404682c9058e04ac01942e9905e227c46a85c905d2235430582c7037213bc045829707110ba616480330c161f240dc42ad87d2144a127c51d0d9508262ef802c818f113c174402d89be136c271808d114623ac434802d06820d2c15688ea805b0074046886904121ec44d7876b0cea1d7c4a1883309be23ac27188a30bca136c26882810802172429685fb09d2156c24b861d00f60b4c1f48259062a1c9c082802d1082031a104c369003a082447785fb011a21a427188a30bca136c268875f12860b24019824f11a20b1c095424f803a104c276412b85661544095420989b6137c475808d10d2191c27188a309a211a4127809704f60822127c4df11d621a442782af0662093c19582b107b7114c019434784a200ca1a2c4e30d8e0ca602888aa854f1144019408d85fa18f426284db09be138c17e82a70c1a228c47588ef08261724156808d05861c9c2bf88b100650a9e2ee81c785fa0a9c1e2416d831e0f7a07ec63110e1035e1ed801c80a304dc2eb805111d901a63e4803280a316ac07e838b089a18f42e0832907d601a42eb85d908fa0d1c2ed80bf01ae0914047807b038e05b4028802f0725035e07e844d08b610bc2d580d686530d1419480fd089a17641af81050b5600cc58b85db0c8a27321a2c32908fa03f4226835f0c7a175c26880d3068911f607e844d06520f9422d847c8c8b02bc056882e8b570ca407e844d0c7a048c30a835f07d616ac32c831a8c7b175c31e40fd8bae03f431ec5d90c1905fe0bf88d08af313fc2bc445789b61fda13cc5d7114503f631e84ff065214cc30a82790ae2115c07e46418bda02d42b9463d8c8206c431e46418b1e298a31ec5d7065518e63f380090fe5) (ReplayFast.packedGroup 6 0x2c443480c9061619640fe834111d617ec169828500b60b9c1fa80b90bca17b43af876b0ec2250c33a891d124608c4512819101da1fdc10085f903160d4c052854b02022a82076c5e50bda1dac35c80030862116453980a10a3a164c01b86e303e5032603a80b110d2009405c85c2818f018439340758baa23b40588869004a02e40d0834111d607f403a8315043a02f4281810f0fee06344af8b7702de09d205ec4d30ac626dc51084aa80eb02c443482e705d500e62ea88ed016221a40d0802514e607f2016c6bd0fee055428140258342182c2ea88ed016221a4012802d066209d42f088d1087a00e45bb8075056a14dc427407584ea0e8403a81f301da016c1f040758bca14742d185a904da031c22b84e4807300b42f088d103421754305833111da02c443485e50bf60b2c15b884f045e01d403d402d804a09d4058886905aa043c0bb81a1057223ac2ea88ed0f1e029401681270dfe06343fb84d3136e0e643af876b0ec2273439e8675123a044406480bd007223442578a0a805b02945bb8111139605d2012c025005200b40ab8726805b175401280a511da22143c781d7024e054c09c87f7005a17d4165876b0ec202f435c814911a1075e1658b76804b075c01284e682eb175447681a1016221a42f885f5135e179c15c82d50a06257c3fb40258c1602c443482cb0bc20ad44278245141e05d423b820f01aa0e341ca807b08ca009408f808c83af02c4434815702720ad4507884e8293248c48e843d175a0cf45df8b41074a075c29181490a8d05be0b780eb004a0a9215fc2ed097e08ec15f833c8613178446841a1861202c443481a1109e0adc07fc0ff023e0f1c2504371823e01ea1a9c2750bc202944688b3d042d0c26058886903420bae15a884e84bb0f3c12e427f85d609fa0bfc2f102fd0b0e06a832b0e4e071403081ee854b10c404642a1888e02e214fc5e504d212341a8847108150a5613e81e684f3035c17f423f807e08fc260899e803f01641d883a7003e07ca126c1690a0206520f3c2bb05720be20bfc1bf053d04f641d80211156039c3b5867513d21ee204bc4dd1156134c268809709be1ffc269818a81f3016c030849d0bde1d2a063c153052902c62f0817e801b01442c780b1001a0174477400d801a03e428e843114e502c61a5844b01f2003428e843100a202c41508a7303ce23bc41d82c50a8102c653988d88013002409e400d80a20034225834b01620b0c31840b1826609340068429089603e402882a5016e1862006c24d054a169428a85a1018e0f9409980f90762014456589c513a202c4045800d0139031e09983b106a614c4063827901ae0bdc16a816484f3031c2148278818f0d4c2a080510b1e0a9415d83550612031c29883b106fe0dc4045437f826610a422580b707890c2602e883b058a0d2a063c2a506a603e429885410762031c18489d086a70ec402888ef049a1454152832b10660b241a543098582027207cc13711da04dc02889010a82031c07c42e5977217c2150c56f00120a82152c051054a0ec428a85df0a890a960f385410a2a0ec40b2844b0c190a86539887084fb0bbc03d427982660c22136c5fb12290936099837e816f0b5417f40438c8e010c15d80a385aa0be2049c5e50125010e021835300860f8c1ea864704fa09ec05140938cde17c2021c5d90bae02dc13c8b290086093416283db04da1fdc2658093039b0abc4274093872e035415082a5023e073455b80f4808702dc13c8b2900860e2c32383b3058a2d4c1d080510042191c2eb88d10fee0edc1f7809303e605042b985f0808704dc2c7804284f309e405b85d7165204dc32382e507660f0c4768051004204fc3d843c387660ac442582e714da18521d9c3db0c290b9612682af058a01a442740b78bae228c09b85d711da175c46886470bae179402883b30a660e3424480b709a217b43b0891d0bb615ec2838bdf166a20cc3c787f701560f0c2b9840305ca00640a186368787176c10588328767176c1d943b788c2275a1d9c5d7106604dc32385d700a2163c476828b06560eb609183ab866e185212dc3e304b50e7e436805110e10e4602d80f6802f244448e862304e5004e00b8013047d03661cb80d882cf059c17c43858386150c06a82a481b3036430141e995361a3c4a181e88707035407a437f81ae0c221bdc46f05fd0dd606b816705fd0da603281f281e70b3c17c40dd81ba119a06cc0dd01b102fe06e80be806703cc01940f781ee00ca07ac0f500650486090803286c30d840194359878600ca1a5c44f0065016e02d803281df03bc019406180c200ca05dc0bb006503b60768032823f047c019406580ca00ca031c06300650d1622f8032866f118c01940d581aa00ca071c0e300650cc630b84868633185c24243118c2e162200ec62f00390c26313801c85ff18ac00e42f98c52007217bc62d003907f60fe801c85eb122c00e42f185ee0072177c2f100390bae17c801c85d3124c00e42d785d6007216ac2ef00390b3e2be801c857b15d400e42bb875a007215cc63f00390aa631a801c853718ec00e411b8236143a10bc2d7042d06de2e381b684b32cd418c407f951601fa12bc0210c81053e2f2814e827f138c09f423f89ba281a11ec5e908e508ee1f8837e846f0e8420b42318bf618720d0c2810341074e12a8236805b)))) (q (q (q (ReplayFast.packedGroup 6 0xc72014c029004a20cc00082c711dd00a60128833006a00044778025106602c403380a3006621a40148001004a00e41868313023e01ec0df82a301aa038c04185f70ba60cc201cc067014600cc0148001011e0cc401c80bb06b500e601988690072031c1538382818f0e8419581c5051a150c0f782c300b60fea047c5d30065019e0128833000223bc058886900ce047c1e04083897616f43934067800223bc01288330162028c0198869000223bc2068067011e12741838431054e0d14195808300b60714476834903dd028e43480251066000447780a3023e01ec0bf80b0814700044778025106602c4019886905ae17bc0638869006600e416b85ef01460a9c2ab832a81a3047c064c17f00f5019e04f8868806721a401488d100ce00cc00088ef004a20cc06280b080670004477802911a221a4012883311da03443d882b310aa00cc1868313023e01ec0df82a301c607ac06481ee80670b9c14485c2803f016c046803301aa11942df801f03860eea068c00111de009441980b1000223bc01488d110d2009441987b10106047c24e83c700f60c5c0df82a301c60c3c0f580c98a3a050421240838b9a21a2033c869000223bc012883300ce0ae447580b10052000447780c911da234421e802510660084442878f0f62082c53582e500d6050428e87f7070e091c08f82dd03d9019e00088ef004a20cc0588029000223bc43480c911da234421e802510660084041811f0f62082c1e3807b14d60b940df814100cd032600088ef004a20cc058813711d60a6c00088ef0052234421e8025106622143c782d700320bfc23787b104160324082820d083a0c5c396828f123a2e9c45a87f7030216d2064c29b0b9900a60128833006a00044778025106600a405840bf848e1642014c0bf0052234410a8869017217bc051c0a3018f02ec39340bf8052234410a800111de21a405c80251066023c058c2b3109d023e047849c805321a405c8029000223bc01282411065028e063808c811f016c1c8808d01aa02ec2a18726810721a4206800111de0094419809f060e0772014c8ed005208ac288402991da0094419802901721732000c02510660004014c03510d1000601480250002190c47680db0552048c4194029804a20cc01481350002190c47680251066036c154864700521ec44d7876b0d721d8447588850f1e1fdc524895f12d60dac1c7804d804202d41128a6b002e0994133843b0f1100a61c780010c8623b4012883301b60aa43d889af0ebe250c32388eb0052213c0208021154e098c3b0891d0ed619d4499860b110a1e3c05a827300861fdc1238287009a020c5e9831481070b4c4498154809b000432188ed0c8e009441986bd0099010e05a83f51452052c0a1830506ba277c3328105067602aa014c2450a9e01a41c281c500f60f1c393832b00b6047c19b804300520232021c4cd06d100be06a839101ee12740f282a2800300940008833005e0ac4095402f80020094419808f050e073407f401985ae0be2000c7f7003200944198021110a1e3c5598043000209bc52482c5055e213c3d880b50bda08943b587610b96099413386b9123a005c1d18069051608a4509836b0e922cca000c7f71566010c01288330032147430580210f1e034429d84cd0656176446887b1016a17b43af876b0ec21d9c4a18675123a1afc0418a290c2600bc42781d90002098c082811f044a277c17d89e300f6050c0cd81f50b3613d42ad8aa7014500be4688025106602d401082450a9e01a40f181e5038601ec05f813f12c21c9c451832d008a00ba041c0190a76133419585d90c160094419844d0106076405c8000810708bc12282e70ae2077c18d404392be115c02140198bb223440128ab30162141c4198021110a1e3c3d8820b003223ac0288bdf010603245248145029a034c2f68761123a0abc5df8aa90806213c2a38555065e057445140d3803223ac04180251066010c55980b109a2034c0d38555039903260218ab3004a20cc058857304ae26bc2688457057a253a041c01911d6014455988d10f620094419820b01620e5c1c685c10742037404181410ae6095c4d784d1057a16ba041c3a103da07cc0e0805380b601ea00ccab311a21ec40128833041602c42838397071a03245ef8a6b0282185406e80d9010600944198a6b004217c43b0891d080600643b386bf0ed21ccc2c788850f1e014c07783430fee257c29e814315aa0f2c1d288c9065e07ec08484f481b3009441982af02562922064c0c906c21852064c0b1004a20cc06482b101b2213a064c60b01f502c61c780b106560eac3058ac1019202dc3058ac10f6210fc0128833004217c4088876905621ccc427848f01db0b5c1bd40b781ae02da064c1b1004a0eb441940b18162082405b40b181620ecc30580251066048c56040b1889a185202fc05f016d029639986f513e6045408d4025804a176c47740258f6202c44348281004901fe05c851a80eb01ec08f831a80730d14032808c805b01fc36089cc804b175447680b110d20684012834103fa23ac2f280750bc2234422380af0072149c01685ed056e1dac427867505ce2f4c2e1402d8baa23b40588869120e257c0164075861202c443481a1004a07f42fd834111d6175447680c905a60a1403a895f0d7a05543fb40758baa23b40d0802500ea) (ReplayFast.packedGroup 6 0xa3a013c5e501f6014c2f88761123a1dac33a89330ebe250c0588087040206543ca889510761ee442b80b504c62a9c1578273045e050401382890ffe23f402080428403021c04941bb850e0802043c0fb00a6078404381bb10761ee445581f78ffe071605a839883770a4c14b80f50bca17c43b487330bf61d7c4a1843d08ea1d8448e8b350d961bd43b586b9038e1e0c3ce87e310520a0c271803f04320b3406186cf05121bbc0a0835103ee0d92043c0fb03c20b9c05885e501ea014c2f8876b0d722364417889f0f5a1fcc16384e30aae022c1cd819b01c606ec0ef833111aa0b4421a823f0962001428f8086837703d40e6838510fd02c62f280fb00a617c43b0891d0ed619d4499875f128601a405881950f2a225441d87b910ae02d41318aa7055e09cc0a08289066223f407f8041050e010c3ff41ad838a06b20cac43d01ea071c2f285f1049a1dac13f8675032a027415988450fca1e7c01f84190005065607a85e50bf610f42f8875f12861da439984750ec2247459a876b0d72093413f81c70f061e743f188211052138c10c80c3051205042b581bb034a01ca058c0fb00d2024e07a828a80a7179407a84f10be21d8448e876b0cea014c0f28357038e065414580b1087a17ec365824d166a147410e81ab013a0acc3f287850f3e04c400180b50e1204140358a2903020f6404941ab83ca26340d5873a843b069c0b48190832b03ec0f282e702b20a6c10e84e9032a078a10ec1e5045e155c565816f039a08740c8429b8bca17ec365851d052a0a5e16380c4852b07944c684e903c606ac39d81a7032205a40cac3af048905660f280f511b220bc1638557011605bc0cd81cd0322056443f405381f603d4029828d051e0adc0ca82c910410a3e085883a832b17ec17385e505961b2c2f7851d0a9e0e4c03d816903290a3610888d880a703d42788069051602c4029824d856a0b1c41040b183ca17943ca889510761ee43ff8857135e02d413186070ebe1dac3b08943126619d448e8aa704e6010c27482df14a1014e07a842100d20a2c1cb81e506ae179421e85fb00a617c4365875f0ec21da428e851f0a4a250c48e8733166a129c37280b108aa1e7a058c43d016210f459a85e50bf611d43c1882100820afa029c28d0bf610f40f285e50be21b2c3b0851d123a014c058ca6b016a05041268bac80a7030c05883a100a614d2146cadf0f3d0a2e0dc882e851303d40ef83a1038706340e142818ae2027a13fca730a3a009a13ec34b06b20d1c04e808a80331afc00c427583be0d041d0818d0636294c2d741b586960d644e8402f833606d4017808a84df0d041f283a1031a16da12dc0f5078a095e30481dc84a70ad44104251882a13b2017c34b005d08de15d81df07bd088621e87710d9501f617e809d10a608dc0ee80e3005e01f2101c2bb03be0ae40c683a10b5d0626174818881f7179407a83c50be21d8448e822110e2208c07d85fb058e1b2c28e8203065a2eb405a856e849b0cb40c8402781ea057c1238027040504ae04e8504805f0354017811f093a04aa0e1c1c3004f009c0f941eb905e1e7441489f50fc506260c481ea845f066c0da8aca813f07f416b809e841f0c84191820f10e908ae0568398843b05643a54219879e29cc292851f053d08563f1879d105208fc41b420f953e138c01f836282ff05fc007420b806a21ba104c0970df108160a38560800309340004117822e0002025c04b0001017602e800082d305a4000415f82be000208cc1190001080e263800080fb01f4000415982b20002100c509000107ee2ca800083eb086400041f183e200020f7c42d000107ae27e800083cb101c00041e3896600020efc38100010766155800082e305c400041d7892a00020c2c1850001073614b800082b7056c00041c589d600020e1c433000107062a68000836b14e400041b189ee00020d3c33f0001068629f8000833714040004191896a00020c6c541000105fe27c800082fb177c00041758bae00020b7c3390001057627d800082af1744000405f83fa017a07ac5dd0001038e08f83c7093a01ec0df80e303dd00ee356837d007608cc23d4061811a03d403080d50a861d02058c18f092e02c2016c5e505b600b20aac55b0601054e3c3885b14b21b542cd82230a5d05362f282df0ada08c20a4c329114d0516262897082730234030873e817f0b4c05f41378632103a09ac371017d04ae03d81bf0545042e08587b8824f0d0402880a3044a098c42b82e700fd048e173821d01b103b649480ed1041038e07182a2823723ec079c2d505720e8418d811f01e601ea08ac2b90742045207bc065076901d60bc82510b2625e200cc2d7003203dc2ad84ab043a01d2012c2bb09fe009208ac317063e047c13e403985ae0a1c01c402989fe0ae416b802900e903ce17780f2821f080c2b2817d036a25641024101822219e207dc55910462d3c2af40f785d20be2077c0c1011903760fe841b013d036e12380d981720c6a06bc2f505f1034e05c81fd05aa027a037c0d703fa1054037827d05fd031e0c3827e817718e43cc40b78ab6059a058c3e307bd028e58b87b8811f0e1439d402985e203ca012c2b904b60a52000c00111de009441982c90051020e14382e7017e0bcc2b8406783fa02da01cc2f300f6047c1298314806707f405c82d5050e)) (q (ReplayFast.packedGroup 6 0x22543ca806905ce2b2c28381cb0a8e00443a54027803201a42f383570be20b1c3b587610ece20943ce87e30d72247449186bf0096030c4a68027007205840d083dd048a04ec2dd82070b6100e617381cb0392145c122807b0b760ab2013c06905ce045c4e881cb0a2e1cec0d3819080370b9c01c828705e60dc41a183a90661000601283f500020b9c03485570035000601283f505ce01a42ab8027045e00045654027804e0314029402785ce155c03483f503f600044e8402582fa03d441781b901ea236441782c7003f0b9c03485570116066c000401982ae05f40ba801912020f341638019079a082c00c83cd1202007c17381ae803f00641e689010592006448080f5079a007c0d78021817201a42ab811910ee0d6403283c70126018200fc019079a082c48082b310aa0b9c2ab80f5059201a400dc11910ee0006071854f000201ea00cc17502fa03d400c83c501fa089c16480f500320f14113801b003e18940108025017605cc1e281c5044d009607a83c5044e03f40c4809502e603d400482c704b5008607a8019003e18941e2822701fa006c127843d0abe062c163823704ae03a42cf400b839a002a00fc01901ea093c278855e8033006c07a801911b220ec3dc8021004e007c05888ab0ffe04fc15881fd10ae059c16282e90501007e0f28025003e23f404b819705621dac42b8675058a27a4140402780321ee441d801b05aa01ac02f807903fa00cc47e80d70ffe025c56581970ed61ae401388ab040a034a035c7b9107601ac05887ff01ea236405a88ab00421632035c0f511b21ee444a879506ae009427888fd0ffe025c0cb876b0ec21ae4035804d86d6051c026406b83ca007c1b882d503c609ec2e1401f85d205b200cc01b00320b2416a801f03fa09e2013c1e501f5007e07a801f016220a43f181eb1392267a00fc79d022203d4322802509e220dc57687e28033006c013806700320b1c07a8019004217c43b0891d064a02c4101801f008f0acc035401f803203d40dc8069008e0324045811f0003086c00080c1003d006605882d50f3a20a43f1807d00be01e40fe80d7003101f627182d50bea1d9c35f807d024a079c061407d89c617d43b386bf0ed61ae43b480f5105e10f401f878305fa080c41b896f021202941118ac4807b01a402380c913a20004047402780360b54013803d00cd006605c81fd01ea1f8c41b89d109be0d642fa80030ece006404f403d89e2009407a803d004217c43b0891d064a0acc163806b80fa014c3cf87e50f0a02d4035405385fa0344120403d89e200940f28357104a1e743f1883709be17d43b587610ece1ae448e89230d7e012c01e88210c020fcc28e81e5020d00f6034803c8097137c21e852706d60dcc30783cb0b72022457c8220807b07ec10e808e8077014c0958002804f03d441781b900d2056200dc0f5038e006c01388710592208a013c01b0bca03d401380b1007620ec05188ab0ffe2d4c2c6403b816203d4164879d10521f8c3228398804f006c013803b107600f41588856807b0b9c0f282c504de155c0f1818f062213a201dc2c901ea20bc22382b714e6208428e82948037009c07a81c700760f1443888230ade02d416382b3107e00f442f801b07321f9a00dc18b03ea07bc12b815f012a083400d8604807b03d40e38823078a15bc05a85e50be21dac1598761123a0cf43b386bf124619d43af89430bf61e1c42d81e509e21f9c02584df167a10e401e84cf02a60106098851f06dd00f62f285f10ec224743b586750ebe250c1188567005900ee01385e501ea02e401d803d008202a446c80a3115602d4058858d0ffd02a607a80a90b060272054c0f50371010601e80b90bca03d441788250f0620ec3ce8821105217ec4d7875f0ed61d843b489430cea1ae448e86f503761f8c271803f000610c41a5835914e60ad45df826b13a207e413a8507106e010405480e50ad6165c2c9823304d21874170868681cb00fc354812d025e04a4496859304660fc41fc81e9095102162f2856b0d160214360850e815307e41b382590b2e04a201ec5e501ea0784017803d0152028c45587ff016a1632054c0b901ea071c0ca403d81ea07840178293038e1794412878310761e743f188290bf626bc271803f0ebe1dac3b08767128619d435c89230d7e02340ce80e50732032c05480b30d8200f40ef88370a4e08a407586d5034604a4587403d8ebe250c360817707aa0f7c1a6855b007a18740ff850e811b01a417380b903f6155c4e88359011900be0e388d9105e0b1c417806905ce02e40178557011609f4046c065078e0234049caa503e500ee01380b909e203dc04981ab01ea027405180b50ffe215c44a879503ca179434285f1055e10c43af876b0ec209bc53589430cea1ae448e88fd0296050c56c80ab012e0104330803a813b071c04e8003035b0acc3f241ab817213c407b81e501ea20ec3f18821000610c453982b50a3a041e10e81aa81ef03d40e380f7020e20ec05180b5112a17942f8875f0ec2250c48e82db03ca17941284107817203d40e38107032b0b1c120410780d20b9c0f282950a2e274407dc16f0772041a07bc0f511b220bc163805380d20b9c0178557011609f40b783b901ed009e07a80fb00a6009c04380b1831607bc1218287035a01ea043c5e50be21dac33a81eb0592) (ReplayFast.packedGroup 6 0x134c39e8239004a1dac33a804500020a1c01380fe804b006426985630bd200043c1883b10521e7401285fb167a2de40b182ed079e0a1c516859d04461f8a019c019003e17a400080430092008c26c85f30ed619d416387b9016a00cc026ca9b0ffd00ce01982c70036012e157885680930064021801f07ea17a4000800f099217b43b58675008b011402481f70f7101261fa80c5056602743cf87e5020a02d44f14045800222ac062806c8087006400f85e9000220ec414879d087a13642f9826d0ed61ae402182cb056a0a0c410801b0fc5010e00c801f000220a43ce883b087a17a426c85f30ed21ccc024875f0ec224741358bbf0bf6250c23a876b0d721e0c41283f5083e0bf400780870fc6010c01f8821029a0112024c3d1064d01161be807302521982021c01900020d54010c069026d003e000800f04aa008200fc17501ea236441782c9058e007c14540338596042a016c28314e5009e164813c804b0064000883b10521e741e78999033e149c07f4023858e22aa010c15f001e05fc0e1400182ea0002008cafd04ed003600c87670d7e134c0ea8a6a8003055c0be800d00ce006400080110f7220ec0568901112a00341ab80f511b2008447e85630412134c3af876b0ec20ac439e89430cea247442b80250ffe0b141738557004e2b2c1cd8023003202b42f385c51412142c11280df0199008e00c84d30bce0a1455784cf15ae008c421402785ce0f1c2f7854f072615c403d83e7008a016405040258002004415882c510ae00340414021802220ec0068001058a009a008c17d0021005e00c844709a617ec2f48285053226dc13681030ec2147c292891d015e085a008c011001a01ba008c00100220b241e64011802e004407a800d0002006426985fb0bd21be424d89dd0ebe1d8428f852512862474557810305921e744178645042d005e0068001002e0b2c01340178592030a008c0f50002111c108400d82ae0044480817d00021ee441d80ad0222003400c401182fa000407a8011059200641e6879d105e1f8c002c0af0009004607a8001032601dc14682c90f3a006408880af001b179c4ba400581022c82000c15702fa00040028901079a0b1c1e680f5000f06bc1738020800b006400083570bce00143ca88950f7220ec00387ff09b6003447e8011028e076c05a85ed044a1dac3b085cb04ca099c35c891d002e0dac1d1878880230014000800d11fa20ec06980190f72179c00387ff09b603d446c85ed0ec224743b586750ebe250c05a889505fa158c16d861d05a6004442b8ac90059004603480f90aae08bc1a38acb077205bc1da400d803220ec00387ff09b6179c07a802711b2051c093400780321ee444a85e70172001c47e84d301ea236405a85ed0ebe1d844a1891d00660a1c2b182db0c3a0b4c11a400787ca0d040e9800d06be056a002c001000a001c16380190002001400384db0bce02e42f987670d7e004441b83410a420092008c01909b608a405e84ab04a607f405b400781720d5c07a8027000e004401dc2fd0481004607a80b905fa00ea003c01909b602e441287830f3a20bc41b85f50ebe1d8439e891d124602340018821086206d43008507167a001c16a81fd01ba0bfa003c019177e136c14c8285047a040c10b80b3000e013412c40058002001416380b905fa004401cc0f504821fca013c1b104dd001600c85e700020bf441287830fc6001407a882f006617ec16c861b09a6149c05e8299050a26dc136822d043e040c1718941086e11140d984be800b00443f1400182fa0014000802703a2215a013c005058e0014000802583a22082002c001000a24040d783cc800b00640088001004a0d5c2f380050f2a22543dc883b0ffe215c26d82630bda08943af876b0ec21d9c0a581430e7a250c33a891d0d7e009c47e803900862f040db84af074a0e7407040438032179c26d85ed0ed619d405a83f50862044a01cc019016a100c4ed843b036d009e00c81430296050426d85e706ae06341d081b100960644553832d0086276c0bd84ae800b00642f3801106ae10f42f88761123a2cd400280ab05661e7c3f28785016a29ac5d38bad0302052c0a18788800b00642f385f10ed21ccc3b0891d0ed61ae43af8943087a00441ab82fd0f061e743f1882109b61804365851d0072030c4a683a1004e05040d2804b029a2a9c0248073077a2eb40c08005009b1bac199404b85aa0ae42d7831b059e0dc2024c019087a136c2f385f10ed21ccc3b586b9034a1d8448e8b350ebe250c0a68aa700e60df44318978807300642f386010d96136c2f88761123a10f45df8b350ed21ccc491875f0e7a25041768b3d007208ec554809101660ccc37283790cba01d4097810e807300642f384db02c610f42f88761123a2cd43b586b90cea129c1df86e50dda00e41998b3305f6042413040398032136c21e85e70be21d8448e8b350ebe1cf45d683fd01660d3c2e38a03036d009e1d081b103da07cc10e805b00f606f439d401182ba091c0af8287035201240c3865902690006000801112020b1c1e640118032000401283570bce01a400d80270f2a22543dc883b0ffe02d426d81470bda08943b085cb04ca099c48e88b5002e0e8c5548431065a004401c88fd00ba045c251824500c604ec0b540398032179c26d85ed0ed61ae402687608023))) (q (q (ReplayFast.packedGroup 6 0x5d4009860710ae01a41c282e70aae002c3a5401380320bf4051800102ea22ac01f879509b617d43b386bf0ec224743b586750ebe250c2b185e70c3a0a6404d80f511b202d44ef88430e4a1ca418186a50b3a0f4c08e4011801e004400982c51076014441b40138032003c00880a30002052401f819309b605d441d88fd032e0abc1a0876b10ae1ae409185fc802300040a4819302ea23f41a083a1002202e406c865907d6016c0508185009d004600c84db02ea20ec05181970ed619d41a080ad0562278c42b81050a91000e007800305920b1c07a80b90c1600ec01781b88007006400684db0df21d7c4a185fb00222abc23785e70936000439e823d003a1d8448e876b0d7219d4305800f06aa0bf43c188290f3a008c00b8411017220bc046882100060b7c218826b177e1aa4042401180220b1c008800d001e006c0098021078e007a010c22b0f69007e17e80b903ba24e2009c01909b61be43af89430bf6179c1a083a1002606341a082d30cb218741f58154803b00642f3820f0f45006e008800f0002229c1a083a100020acc42282e700270b2406c40118032003426d86f90ed61ae433a875f1286003c000878310521e7441b803f068200440ce802d02f6004c04d825305a60d0417e829305c6043403f4013803210c400088290bf6179c1aa861d0c3e12e4237826908220f2441782a108fd004600c800f106e1e740008829001a136c37c876b00220b4c1a0867510f214a2008c019074206341a080011052136c37c876b0cea1d7c4a185fb0bce0d5430e861f0ab611bc2d9841107d6196406c864515350036009801b001e0074162817501ea006426985630bce17b43af87610ece1cf448e86bf04720b1c3dc88d9016a0b6c008800d029e0a14211810308f2112437b8720803b006c0ba801d00420074007817500360b24158808310ad007600781750026006c17e80b9003a00e43ff401d803202e40ba800101ea007444a88ab0f7223644ec80b50ec2247416d801e803b006405c85fb003d004e007861b00a2006c0098021001e0b62009c013001e186c028801b003a009a009c01b0032004c007861b00a2179c01284d90bda1da437a80210682075c0b8832d07920d9c01b8287038100961a080010fda05c41f5842a8027186c1d0800f0682014400980d90ffe0b9c0d640238f06009441d401b801e008c00d80178032003c0ba883b0bf600041aa879d0532005c2378411105d008e00c801b000220a426c878302ea20ec01180258032149c2fd85e7017a0a1414c826d043e08b40818423077a242a011c175107617ec05c80190fc6007e05f828480371f8c30d80511076006c165801d868202e41a1401b80321f8c30d805102fe000441484d906aa06340eb8213065a156c0098019107617ec2f3879d0bda053c3b0846f123a104441786450b4d004e1a0817107d6196406d400f82ea006400987b7001e000445484d5079a007c48080770036149c114814704b9006e00c800100ee0b242c7819306da00940d7401382ea006400d800f000226dc3b587690cea1ccc0098045107620a43ce83cf033d004e00c8001001e006c2c7836d003e0074011801300520b1c3dc4029803226dc3b586b9040a009e16387fe8027008c2c780250026115400c89b70ed619d401380b505660132013c2b303b5004e00c84d3136e1da437a83cf0062000402b87670d7e1dac35c86750fca1e7c53080130732006401f80a704e2033c56680cb02f21882012c2d5000201a42a785570bde03240058371078e016c027838907da0282011c0011156008c03682d5000201a42ab85ef00161c5200ec019001e00044db87670d7e1da439986f50ec2248c3b586750036163c00f83550f0620ec414879d0fc6085400e83cf14c200f44108601094a004c01283f5087a107c52a848c804b00fc19a86eb0dd219ec02a8ad500660d72009c0130731006e0078001004a009c012801f003600a415782c710ad00a614382d5048e0c540638370804b00640078001136e1da43998287003e0b5441d88290f3a0f3c0cf801b10420ad41238315020a260c012401d80321e742f380011052039c3b386bf0ed21ccc3b08923079e1e0c41284d30a4e01c4129859905220ddc16b855b0aba00742378491091a042422084be801f05d40078901079a0b2400783cd12020b1c01440338212032a014c00f003e046a007c01f001e00a416280428053007c0078033058e23f4014804a8067007c007883b106e00a4129402581ea20ba007c0190002179c00f802507ea003c26485f30ed61d8433a891d0066010c022c021059201143c687b880670fd400782d500660c94079804711f9009601280f50519011616488aa808700642f38001107620a441b879d09b20ae42f687690e660adc07640258032007c16a80330086136c0cb87690e6624e416a82b9031a0e8418d8105004a0dc2021c61b022a0a1c38940338032179c0008829106e136415c818d074217b418d8769020a0dc43998025859e16cc17b83c91269008616487fe803f05d400c80251202000400f83cd07ea0d5420f82c90566008442a40258032007c2f480010066163c2b184d3136e0cc43af87610ed21d9c39e894312461ccc35f8239004a010c0c180228087006400f80330b1e0cc44db875f12861d8449187690e661d9c35f85e90ac6) (ReplayFast.packedGroup 4 0x1c00587e7001e0f14002839f02660adc1ba883e800b001400c400f8002002c0e780010ab221bc0be800e80170064000800910da156443785e70f42075c19680f5078a02bc2f88761123a25842018447073d002600081750ab221bc2a980010f42156443780f5078a21b40c9824b02fa208c0ba80fd02a200540084007800215bc00380f50011001e0be80030002208c164817d000e000c00082c10015001e00080f5038e097c000801901ea0f14003817501fa05142cf856f136e1d8449185fb167a1d9c35f891d0ebe250c2698563038e1e1c42d85e9016a0cf415980170176010436a4017803200040af80f5028a001c2cf89b70ebe250c2b181c70bd208c415982d3107e155c04c81d902ca019430481f2802705d4438400782fa00040a280f5078a071c113856f000e163c1cf82c9058e0acc41f80f10a9e02540ee4011800206342c7839f02be092c0ee81ed037e0252003c007000705d40014007800205142c7860b059200340078199000d003e000860b10460b242a9400d8002002e1638822800f092c00a4003800220ec01a8870800305f40ab8001053a00041e6800f058e03d416480068003003c0338019001a136c0c9800f0002000c05180110b1e0db42fa876b0d72002c0ba883b040a22aa005c001014605d441d88ab0456)) (q (ReplayFast.packedGroup 3 0x324090805b0722003409c80ef01aa0db40b4802b03b20642006c0010ab221bc0ba86190242016c1f3839101de03540d3816903b20ed40f886cc801305f400088230012002e1638012801300040038003104603d41e2817510e20acc41f80c9000205d4438855910de048412481dc8007000400c855910de001426987a10bea1dac33a80f5078a040400085590012000c00c8001000e1e842ac886f000a134c07a83c504be02d40ba800102be156443785f50ec2248c48e8871087a2d040a8851d0192016c12481f2801305d42af400382fa00340014005800200140ba887102fa0032002c001001221b42ac886f0f42) (ReplayFast.packedGroup 1 0x407a81c6800305f4000882300060b24009400382fa0004411800b003200044118009000600142c7855910de001c0ba887101ea1864159883f070a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456843 : (runProg 6 (evenMask 217) (s2456843,get4 s2456843 0) p2456843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h50 h58 h64 h75 h91 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2456843 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3998,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1148 7),(R (R Z2141 u44 44) u58 58),(R u57 Z3112 57)⟩,⟨⟨(R u7 Z340 7),Z4089,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u91 Z1421 91),(R u107 Z2414 107),Z3385⟩,⟨⟨(R u7 Z714 7),Z4165,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1609 30),Z2692,Z3668⟩,⟨(R Z943 u27 27),(R u37 Z1883 37),Z2847,Z3901⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4018,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1187,Z2276,(R Z3235 u64 64)⟩,⟨⟨Z386,Z4107,Z386,Z386⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2483,Z3471⟩,⟨Z799,(R u37 (R u1 Z1666 1) 37),Z2757,Z3752⟩,⟨(R Z994 u28 28),(R u37 Z1908 37),Z2886,(R Z3945 u76 76)⟩⟩,⟨⟨⟨Z164,Z4051,Z164,Z164⟩,Z1212,Z2343,Z3300⟩,⟨⟨(R (R Z490 u73 73) u76 76),Z4125,(R (R Z490 u73 73) u76 76),(R (R Z490 u73 73) u76 76)⟩,(R u30 Z1515 30),Z2619,Z3545⟩,⟨Z864,Z1756,Z2792,Z3805⟩,⟨Z1053,(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57),Z3962⟩⟩,⟨⟨⟨Z290,Z4068,Z290,Z290⟩,Z1234,Z2374,Z3319⟩,⟨⟨Z679,Z4149,Z679,Z679⟩,Z1569,Z2666,Z3619⟩,⟨Z904,(R Z1839 u44 44),Z2810,Z3859⟩,⟨Z1108,Z2052,(R u122 (R u121 Z2982 121) 122),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u71 Z1161 71),(R u107 (R u75 Z2203 75) 107),(R u57 Z3123 57)⟩,⟨⟨(R u7 Z344 7),Z4093,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1427 91),Z2439,Z3397⟩,⟨Z765,Z1639,(R u37 Z2703 37),Z3691⟩,⟨Z950,(R u101 Z1890 101),Z2856,Z3915⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4022,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1195,(R u101 Z2304 101),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z444,Z4111,Z444,Z444⟩,(R u30 Z1502 30),Z2487,Z3488⟩,⟨(R u1 Z814 1),(R u101 (R u65 Z1692 65) 101),Z2769,Z3757⟩,⟨Z1018,(R u101 Z1934 101),Z2896,(R Z3949 u76 76)⟩⟩,⟨⟨⟨Z186,Z4055,Z186,Z186⟩,Z1220,Z2353,Z3306⟩,⟨⟨(R (R (R Z570 u11 11) u28 28) u44 44),Z4129,(R (R (R Z570 u11 11) u28 28) u44 44),(R (R (R Z570 u11 11) u28 28) u44 44)⟩,(R u30 Z1519 30),(R (R Z2642 u113 113) u123 123),Z3570⟩,⟨Z876,Z1760,Z2796,Z3820⟩,⟨Z1064,Z2011,(R u57 Z2927 57),Z3967⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z4073 u50 50),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1253 57),Z2378,Z3327⟩,⟨⟨Z685,(R Z4153 u50 50),Z685,Z685⟩,Z1581,Z2677,Z3635⟩,⟨Z909,Z1857,Z2817,Z3863⟩,⟨Z1115,Z2056,(R u57 Z3010 57),Z3985⟩⟩⟩,⟨⟨⟨⟨Z35,Z4008,Z35,Z35⟩,(R u71 Z1169 71),(R u107 Z2250 107),(R u122 Z3195 122)⟩,⟨⟨(R u71 Z363 71),Z4097,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1446 u76 76),(R (R Z2460 u44 44) u64 64),Z3433⟩,⟨Z771,Z1651,(R u37 Z2716 37),Z3713⟩,⟨(R Z966 u67 67),(R u101 Z1896 101),Z2862,Z3929⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4027,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1200,Z2329,Z3292⟩,⟨⟨Z454,Z4115,Z454,Z454⟩,(R u30 Z1506 30),(R Z2511 u50 50),Z3505⟩,⟨(R u1 Z823 1),Z1727,Z2780,Z3761⟩,⟨Z1022,(R u101 Z1939 101),Z2908,(R (R Z3954 u50 50) u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u76 76),Z4060,(R (R Z192 u67 67) u76 76),(R (R Z192 u67 67) u76 76)⟩,Z1224,Z2362,Z3310⟩,⟨⟨Z609,(R Z4134 u50 50),Z609,Z609⟩,(R u30 Z1526 30),Z2647,Z3602⟩,⟨Z891,(R Z1791 u43 43),Z2800,Z3826⟩,⟨Z1076,Z2029,(R u122 (R u121 Z2974 121) 122),Z3971⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4077,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u30 Z1305 30),Z2385,Z3335⟩,⟨⟨Z696,(R Z4157 u50 50),Z696,Z696⟩,Z1588,Z2681,Z3651⟩,⟨Z914,Z1866,Z2832,Z3874⟩,⟨(R Z1127 u94 94),(R u57 Z2070 57),(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4013,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1175 71),(R u107 Z2257 107),Z3231⟩,⟨⟨(R u71 Z367 71),Z4102,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1473,Z2475,Z3443⟩,⟨Z778,(R Z1655 u94 94),(R u101 Z2742 101),Z3743⟩,⟨Z976,(R u101 (R Z1904 u69 69) 101),(R Z2880 u64 64),(R Z3940 u76 76)⟩⟩,⟨⟨⟨Z155,Z4031,Z155,Z155⟩,Z1205,Z2336,Z3296⟩,⟨⟨Z483,(R Z4121 u50 50),Z483,Z483⟩,(R u30 Z1511 30),Z2613,Z3515⟩,⟨(R u65 Z840 65),Z1750,Z2786,Z3769⟩,⟨(R Z1044 u5 5),(R u37 (R u7 Z1962 7) 37),(R u57 Z2919 57),(R Z3958 u76 76)⟩⟩,⟨⟨⟨Z285,Z4064,Z285,Z285⟩,Z1228,Z2369,Z3314⟩,⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z4138,(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,Z1557,Z2655,Z3614⟩,⟨Z897,Z1822,Z2805,Z3833⟩,⟨(R u30 Z1094 30),Z2034,(R u122 (R u121 Z2978 121) 122),Z3976⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4082,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u91 (R u75 Z1373 75) 91),(R Z2404 u43 43),Z3359⟩,⟨⟨(R Z703 u94 94),Z4161,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u91 Z1597 91),Z2686,Z3661⟩,⟨Z921,(R u37 Z1873 37),Z2837,Z3880⟩,⟨(R u7 Z1137 7),Z2126,(R Z3103 u123 123),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3999,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1149 7),(R (R Z2143 u44 44) u58 58),(R u57 Z3116 57)⟩,⟨⟨(R u7 Z341 7),Z4090,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u91 Z1422 91),(R u107 Z2420 107),Z3386⟩,⟨⟨(R u7 Z725 7),Z4166,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1620 30),Z2698,Z3670⟩,⟨(R u91 Z945 91),(R u37 Z1885 37),Z2850,Z3903⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4019,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1189,(R u37 Z2278 37),(R Z3236 u64 64)⟩,⟨⟨(R Z410 u11 11),(R Z4108 u50 50),(R Z410 u11 11),(R Z410 u11 11)⟩,(R (R Z1497 u94 94) u125 125),Z2484,Z3472⟩,⟨Z800,(R u37 (R u1 Z1672 1) 37),Z2762,Z3753⟩,⟨(R Z995 u28 28),(R u37 Z1910 37),Z2887,(R Z3946 u76 76)⟩⟩,⟨⟨⟨Z179,Z4052,Z179,Z179⟩,Z1213,Z2345,Z3303⟩,⟨⟨Z557,Z4126,Z557,Z557⟩,(R u30 Z1516 30),Z2626,Z3550⟩,⟨Z866,Z1757,Z2793,Z3806⟩,⟨Z1054,(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57),Z3964⟩⟩,⟨⟨⟨Z291,Z4069,Z291,Z291⟩,(R u57 Z1242 57),Z2375,Z3321⟩,⟨⟨Z680,Z4150,Z680,Z680⟩,(R Z1574 u27 27),Z2667,Z3620⟩,⟨Z905,(R Z1842 u44 44),Z2811,Z3860⟩,⟨Z1109,Z2053,(R u122 Z2998 122),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u71 Z1163 71),(R u107 (R u75 Z2205 75) 107),Z3158⟩,⟨⟨Z360,Z4094,Z360,Z360⟩,(R u91 Z1429 91),Z2450,Z3403⟩,⟨Z768,Z1641,(R u37 Z2706 37),Z3696⟩,⟨(R u91 Z952 91),(R u101 Z1891 101),Z2857,Z3918⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4023,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1197,(R u101 Z2311 101),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z450,Z4112,Z450,Z450⟩,(R u30 Z1503 30),(R u57 Z2499 57),Z3489⟩,⟨(R u1 Z817 1),(R u101 (R u65 Z1698 65) 101),Z2773,Z3758⟩,⟨Z1019,(R u101 Z1936 101),Z2901,(R Z3950 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4056,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1221,Z2356,Z3307⟩,⟨⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z4130,(R (R (R Z571 u11 11) u28 28) u44 44),(R (R (R Z571 u11 11) u28 28) u44 44)⟩,(R u30 Z1520 30),(R (R Z2644 u113 113) u123 123),Z3589⟩,⟨Z878,Z1763,Z2797,Z3823⟩,⟨Z1067,Z2025,(R u57 Z2928 57),Z3968⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4074,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u57 Z1254 57),Z2380,Z3328⟩,⟨⟨Z687,(R Z4154 u50 50),Z687,Z687⟩,Z1583,Z2678,Z3641⟩,⟨Z911,Z1859,Z2821,Z3864⟩,⟨(R Z1123 u94 94),Z2057,Z3052,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4010,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1171 71),(R u107 Z2251 107),(R u122 Z3201 122)⟩,⟨⟨(R u71 Z364 71),Z4098,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1447,(R (R Z2461 u44 44) u64 64),Z3434⟩,⟨Z775,Z1652,Z2722,Z3715⟩,⟨Z970,(R u101 Z1898 101),Z2863,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4028 u50 50),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1201,Z2330,Z3293⟩,⟨⟨Z455,Z4118,Z455,Z455⟩,(R u30 Z1507 30),(R u122 Z2578 122),Z3508⟩,⟨(R u1 Z827 1),(R Z1735 u50 50),Z2781,Z3762⟩,⟨Z1032,(R u101 Z1940 101),Z2909,(R Z3955 u76 76)⟩⟩,⟨⟨⟨Z247,Z4061,Z247,Z247⟩,Z1225,Z2365,Z3311⟩,⟨⟨(R Z621 u5 5),Z4135,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1553,Z2652,Z3604⟩,⟨Z892,(R u107 Z1799 107),Z2801,Z3828⟩,⟨(R u30 Z1078 30),Z2030,(R u122 (R u121 Z2975 121) 122),Z3973⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4078,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1312 u28 28) u58 58),Z2386,Z3337⟩,⟨⟨(R Z699 u94 94),Z4158,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u91 Z1590 91),Z2682,Z3654⟩,⟨Z915,Z1867,Z2833,Z3875⟩,⟨(R Z1128 u94 94),(R u57 Z2074 57),(R (R (R Z3076 u28 28) u44 44) u58 58),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4014,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1177,Z2260,(R Z3232 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4103,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1487,Z2476,Z3446⟩,⟨Z779,(R Z1656 u94 94),(R (R Z2748 u113 113) u125 125),Z3745⟩,⟨Z982,Z1905,(R Z2881 u64 64),(R Z3941 u76 76)⟩⟩,⟨⟨⟨Z158,Z4032,Z158,Z158⟩,Z1206,Z2340,Z3297⟩,⟨⟨Z484,Z4122,Z484,Z484⟩,(R u30 Z1512 30),Z2615,Z3519⟩,⟨(R u65 Z843 65),Z1751,Z2788,Z3771⟩,⟨(R Z1046 u5 5),(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57),(R Z3959 u76 76)⟩⟩,⟨⟨⟨Z287,Z4065,Z287,Z287⟩,Z1230,Z2370,Z3316⟩,⟨⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z4139,(R (R (R Z651 u69 69) u73 73) u79 79),(R (R (R Z651 u69 69) u73 73) u79 79)⟩,Z1562,Z2656,Z3615⟩,⟨Z901,Z1825,Z2806,Z3835⟩,⟨Z1103,Z2048,(R u122 (R u121 Z2979 121) 122),Z3977⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4084,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u91 (R u75 Z1375 75) 91),(R Z2408 u43 43),Z3380⟩,⟨⟨(R Z704 u94 94),Z4162,(R Z704 u94 94),(R Z704 u94 94)⟩,(R Z1603 u79 79),Z2689,Z3663⟩,⟨Z924,(R u37 Z1876 37),Z2839,Z3881⟩,⟨(R u7 Z1139 7),Z2135,(R u57 Z3106 57),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4001,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1151,(R Z2165 u105 105),(R u57 Z3117 57)⟩,⟨⟨(R u7 Z342 7),(R Z4091 u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 Z1424 91),(R Z2432 u79 79),Z3388⟩,⟨⟨Z758,Z4167,Z758,Z758⟩,(R (R Z1631 u28 28) u64 64),Z2699,Z3689⟩,⟨Z947,(R u37 (R Z1888 u5 5) 37),Z2853,Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4020,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1191,(R u37 Z2287 37),Z3246⟩,⟨⟨Z440,Z4109,Z440,Z440⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2485,Z3475⟩,⟨Z804,(R u37 (R u1 Z1677 1) 37),Z2767,Z3754⟩,⟨(R Z996 u28 28),(R u37 Z1911 37),Z2889,(R Z3947 u76 76)⟩⟩,⟨⟨⟨Z180,Z4053,Z180,Z180⟩,Z1217,Z2346,Z3304⟩,⟨⟨(R (R Z568 u11 11) u44 44),Z4127,(R (R Z568 u11 11) u44 44),(R (R Z568 u11 11) u44 44)⟩,(R u30 Z1517 30),Z2627,Z3564⟩,⟨Z869,Z1758,Z2794,Z3813⟩,⟨Z1058,(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57),Z3965⟩⟩,⟨⟨⟨Z293,Z4070,Z293,Z293⟩,(R u57 Z1244 57),Z2376,Z3322⟩,⟨⟨Z682,Z4151,Z682,Z682⟩,(R Z1579 u27 27),Z2674,Z3632⟩,⟨Z906,(R Z1843 u44 44),Z2813,Z3861⟩,⟨Z1112,Z2054,(R u57 Z3000 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4006,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1165 71),(R u107 (R u75 Z2214 75) 107),(R u30 Z3178 30)⟩,⟨⟨(R u71 Z361 71),Z4095,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1431,(R (R Z2456 u44 44) u64 64),Z3410⟩,⟨Z769,Z1642,(R u37 Z2710 37),Z3708⟩,⟨(R u91 Z958 91),(R u101 Z1892 101),Z2858,Z3925⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4024,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1198,(R u101 Z2317 101),(R Z3262 u123 123)⟩,⟨⟨Z452,Z4113,Z452,Z452⟩,(R u30 Z1504 30),(R u57 Z2503 57),Z3500⟩,⟨(R u1 Z819 1),Z1712,(R Z2776 u50 50),Z3759⟩,⟨Z1020,(R u101 Z1937 101),Z2906,(R Z3951 u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4058,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,Z1222,Z2358,Z3308⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4131,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R u30 Z1521 30),(R Z2645 u123 123),Z3599⟩,⟨Z881,Z1765,Z2798,Z3824⟩,⟨(R Z1072 u69 69),Z2026,(R (R u57 Z2929 57) u58 58),Z3969⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4075,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1288,Z2381,Z3331⟩,⟨⟨Z689,(R Z4155 u50 50),Z689,Z689⟩,(R u91 Z1584 91),Z2679,Z3644⟩,⟨Z912,Z1861,Z2824,Z3866⟩,⟨(R Z1124 u94 94),Z2058,(R (R (R Z3073 u44 44) u58 58) u64 64),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4011 u50 50),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1172 71),(R u107 Z2254 107),(R (R Z3208 u94 94) u125 125)⟩,⟨⟨(R u71 Z365 71),Z4099,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u30 Z1449 30),Z2465,Z3437⟩,⟨Z776,(R Z1653 u94 94),(R u101 Z2729 101),Z3733⟩,⟨Z971,(R u101 Z1899 101),Z2869,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4029,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1202,Z2332,Z3294⟩,⟨⟨Z456,Z4119,Z456,Z456⟩,(R u30 Z1509 30),(R Z2590 u113 113),Z3510⟩,⟨(R u1 Z830 1),(R Z1737 u50 50),Z2783,Z3763⟩,⟨Z1034,Z1957,Z2910,(R Z3956 u76 76)⟩⟩,⟨⟨⟨(R Z272 u5 5),Z4062,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1226,Z2366,Z3312⟩,⟨⟨Z635,Z4136,Z635,Z635⟩,Z1555,Z2653,Z3610⟩,⟨Z894,(R Z1814 u67 67),Z2802,Z3829⟩,⟨(R u30 Z1087 30),Z2031,(R u122 (R u121 Z2976 121) 122),(R Z3974 u50 50)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4079,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1335 u89 89) u94 94),Z2392,Z3339⟩,⟨⟨(R Z701 u94 94),Z4159,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u91 Z1592 91),Z2683,Z3656⟩,⟨Z916,Z1869,Z2834,Z3876⟩,⟨Z1129,Z2117,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4015,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1182,Z2266,(R Z3233 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4104,(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1494 u89 89) u94 94),Z2480,Z3469⟩,⟨Z782,Z1657,Z2753,Z3746⟩,⟨Z986,(R u37 Z1906 37),(R Z2884 u64 64),(R Z3942 u76 76)⟩⟩,⟨⟨⟨Z159,Z4033,Z159,Z159⟩,Z1209,Z2341,Z3298⟩,⟨⟨Z485,Z4123,Z485,Z485⟩,(R u30 Z1513 30),Z2616,Z3524⟩,⟨(R u65 Z849 65),Z1753,Z2790,Z3784⟩,⟨Z1050,(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57),Z3960⟩⟩,⟨⟨⟨Z288,Z4066,Z288,Z288⟩,Z1231,Z2371,Z3317⟩,⟨⟨Z652,(R Z4147 u50 50),Z652,Z652⟩,Z1563,Z2664,Z3616⟩,⟨Z902,Z1831,Z2807,Z3854⟩,⟨Z1105,Z2049,(R u122 (R u121 Z2980 121) 122),Z3978⟩⟩,⟨⟨⟨Z334,Z4085,Z334,Z334⟩,(R u91 (R u75 Z1384 75) 91),(R u107 Z2409 107),Z3382⟩,⟨⟨(R u7 Z707 7),Z4163,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1606,Z2690,Z3665⟩,⟨Z930,(R u37 Z1879 37),Z2841,Z3883⟩,⟨(R u7 Z1145 7),(R (R Z2138 u44 44) u58 58),(R u57 Z3110 57),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4002,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1158 71),(R u107 Z2201 107),(R u57 Z3118 57)⟩,⟨⟨(R u7 Z343 7),(R Z4092 u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1425 91),Z2435,Z3390⟩,⟨Z764,Z1637,Z2700,Z3690⟩,⟨(R u91 Z948 91),(R u101 Z1889 101),Z2855,Z3909⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4021,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1193,Z2299,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z443,Z4110,Z443,Z443⟩,(R u30 Z1501 30),Z2486,Z3479⟩,⟨Z811,(R u37 (R u1 Z1678 1) 37),Z2768,Z3756⟩,⟨Z1017,(R u101 Z1933 101),Z2894,(R Z3948 u76 76)⟩⟩,⟨⟨⟨Z183,Z4054,Z183,Z183⟩,Z1219,Z2348,Z3305⟩,⟨⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z4128,(R (R (R Z569 u11 11) u28 28) u44 44),(R (R (R Z569 u11 11) u28 28) u44 44)⟩,(R u30 Z1518 30),(R (R Z2641 u113 113) u123 123),Z3569⟩,⟨Z875,Z1759,Z2795,Z3816⟩,⟨Z1060,(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57),Z3966⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4072,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u57 Z1245 57),Z2377,Z3324⟩,⟨⟨Z683,Z4152,Z683,Z683⟩,(R u91 Z1580 91),Z2676,Z3633⟩,⟨Z907,(R Z1844 u44 44),Z2815,Z3862⟩,⟨Z1114,Z2055,(R u57 Z3001 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4007,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u71 Z1167 71),(R (R u107 (R Z2217 u105 105) 107) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z362 71),Z4096,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1438,(R (R Z2458 u44 44) u64 64),Z3432⟩,⟨Z770,Z1649,(R u37 Z2712 37),Z3710⟩,⟨(R u91 Z961 91),(R u101 Z1895 101),Z2859,(R Z3927 u50 50)⟩⟩,⟨⟨⟨Z87,Z4025,Z87,Z87⟩,Z1199,(R (R Z2325 u105 105) u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z453,Z4114,Z453,Z453⟩,(R u30 Z1505 30),(R u57 Z2506 57),Z3501⟩,⟨(R u1 Z821 1),Z1723,(R Z2778 u50 50),Z3760⟩,⟨Z1021,(R u101 Z1938 101),Z2907,(R Z3953 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),(R Z4059 u50 50),(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,Z1223,Z2359,Z3309⟩,⟨⟨Z599,Z4133,Z599,Z599⟩,(R u30 Z1525 30),(R (R Z2646 u113 113) u123 123),Z3601⟩,⟨(R Z889 u50 50),(R Z1787 u43 43),Z2799,Z3825⟩,⟨(R Z1075 u69 69),Z2028,(R u122 (R u121 Z2973 121) 122),Z3970⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4076,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u30 Z1293 30),Z2382,Z3333⟩,⟨⟨Z693,(R Z4156 u50 50),Z693,Z693⟩,(R u91 Z1586 91),Z2680,Z3645⟩,⟨Z913,Z1865,Z2829,Z3868⟩,⟨(R Z1126 u94 94),Z2059,(R (R (R Z3074 u28 28) u58 58) u64 64),Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4012,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1174 71),(R u107 Z2255 107),Z3211⟩,⟨⟨(R u71 Z366 71),Z4100,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u30 Z1450 30),Z2469,Z3439⟩,⟨Z777,(R Z1654 u94 94),(R u101 Z2736 101),Z3737⟩,⟨Z973,(R u101 Z1901 101),Z2875,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z141,Z4030,Z141,Z141⟩,Z1203,Z2335,Z3295⟩,⟨⟨Z459,(R Z4120 u50 50),Z459,Z459⟩,(R u30 Z1510 30),Z2594,Z3512⟩,⟨Z833,Z1749,Z2784,Z3764⟩,⟨Z1038,Z1958,Z2911,(R Z3957 u76 76)⟩⟩,⟨⟨⟨Z284,Z4063,Z284,Z284⟩,Z1227,Z2368,Z3313⟩,⟨⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z4137,(R (R (R Z646 u69 69) u73 73) u79 79),(R (R (R Z646 u69 69) u73 73) u79 79)⟩,Z1556,Z2654,Z3613⟩,⟨Z895,Z1818,Z2804,Z3830⟩,⟨(R u30 Z1091 30),Z2033,(R u122 (R u121 Z2977 121) 122),Z3975⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4080,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u91 Z1372 91),Z2398,Z3351⟩,⟨⟨(R Z702 u94 94),Z4160,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1594,Z2685,Z3658⟩,⟨Z917,Z1870,Z2836,Z3879⟩,⟨(R u7 Z1135 7),Z2124,(R u122 Z3089 122),(R Z3993 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4016,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1186,(R Z2275 u76 76),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z370 71),Z4105,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2482,Z3470⟩,⟨Z798,(R Z1658 u94 94),Z2755,Z3750⟩,⟨(R Z992 u28 28),(R u37 Z1907 37),(R Z2885 u64 64),(R Z3944 u76 76)⟩⟩,⟨⟨⟨Z161,Z4050,Z161,Z161⟩,Z1210,Z2342,Z3299⟩,⟨⟨(R (R Z489 u73 73) u76 76),Z4124,(R (R Z489 u73 73) u76 76),(R (R Z489 u73 73) u76 76)⟩,(R u30 Z1514 30),Z2618,Z3539⟩,⟨(R (R Z859 u89 89) u113 113),Z1754,Z2791,Z3801⟩,⟨Z1051,(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57),Z3961⟩⟩,⟨⟨⟨Z289,Z4067,Z289,Z289⟩,Z1233,Z2373,Z3318⟩,⟨⟨(R u30 Z668 30),Z4148,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1568,Z2665,Z3618⟩,⟨Z903,Z1837,Z2808,Z3858⟩,⟨Z1106,Z2050,(R u122 (R u121 Z2981 121) 122),Z3979⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4086,(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2411,Z3384⟩,⟨⟨(R u7 Z713 7),Z4164,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1608 30),Z2691,Z3666⟩,⟨(R Z942 u27 27),(R u37 Z1880 37),Z2843,Z3897⟩,⟨(R u7 Z1146 7),(R (R Z2140 u44 44) u58 58),(R u57 Z3111 57),Z3997⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2456843 ok2456843)
