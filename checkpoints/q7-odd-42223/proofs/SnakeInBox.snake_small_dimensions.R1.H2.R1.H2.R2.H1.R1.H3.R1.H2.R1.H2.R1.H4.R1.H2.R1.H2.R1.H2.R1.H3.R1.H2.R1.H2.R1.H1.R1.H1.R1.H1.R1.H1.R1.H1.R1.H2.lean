import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2478605 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 126459138850916) (lf 286725) (lf 286725)) (lf 11068532865974057410602) (lf 52232641372183) (lf 17249050845)) (node (lf 1812127763) (lf 34638307581975) (lf 69825498701855) (lf 3522835)) (node (lf 4228128799) (lf 1581121) (lf 62129454243881) (lf 3227973)) (node (lf 15369347235) (lf 8560262142083443769540) (lf 69826438324327) (lf 3539303))) (node (node (lf 40133852274697) (lf 12819243183) (lf 53332287348809) (lf 140203773386943)) (node (lf 47830836387863) (lf 35737953443865) (lf 1585320401457315920) (lf 3522845)) (node (lf 14966579351) (lf 140750441922736) (lf 1080992018976014504) (lf 3260747)) (node (lf 10847144907794660253730) (lf 5167947789) (lf 1974385) (lf 3482023))) (node (node (lf 42334217805837) (lf 62125695672361) (lf 977398781112287384) (lf 3187075)) (node (lf 31338296188951) (lf 1564735) (lf 6913040483) (lf 3522857)) (node (lf 53328528744465) (lf 11953940561512800755716) (lf 68727060930661) (lf 3359063)) (node (lf 57728185999399) (lf 53331750395921) (lf 9445818464106941382832) (lf 3539325))) (node (node (lf 3288473613) (lf 132504104607917) (lf 123709890928797) (lf 3326217)) (node (lf 50031738724379) (lf 106115691405495) (lf 61029942616103) (lf 3506487)) (node (lf 106113677861009) (lf 15436792007) (lf 132507057823949) (lf 3408225)) (node (lf 32438613270563) (lf 132506252353681) (lf 2072811) (lf 125355600674856)))) (node (node (node (node (lf 1327250) (lf 1884262) (lf 1327250) (lf 1327250)) (lf 1433647) (lf 103367511432038939215052822) (lf 69826438225983)) (node (lf 10403111059) (lf 93696104703966975552176150) (lf 12913288357382577635358) (lf 3326231)) (node (lf 6375596059) (lf 35738356162593) (lf 57731139051561) (lf 3227975)) (node (lf 1876137) (lf 8560262142083443769480) (lf 13503584176538450182190) (lf 3539307))) (node (node (lf 110511187435657) (lf 12819226791) (lf 53332287332377) (lf 141304359002305)) (node (lf 100615582834835) (lf 11584825526706189451290) (lf 141302345490653) (lf 3359011)) (node (lf 18144022470681) (lf 140750441808032) (lf 13355938164705535475754) (lf 3490125)) (node (lf 100617059377319) (lf 15906513101) (lf 13577312605488510992432) (lf 3424627))) (node (node (lf 112711552868493) (lf 35737416572945) (lf 1558297154224275482) (lf 3285391)) (node (lf 10330573015638421454856) (lf 69823350956091) (lf 6913024035) (lf 3326251)) (node (lf 87046200935750735069642768) (lf 125908377247941) (lf 68727060930605) (lf 3490135)) (node (lf 10920724719606218145800) (lf 62128917192721) (lf 974899) (lf 3441023))) (node (node (lf 5435957257) (lf 132503030800529) (lf 139103053717709) (lf 3326221)) (node (lf 10404369013426501148690) (lf 106115691372719) (lf 108203214782563847118569510) (lf 3440955)) (node (lf 7084274890716363292816) (lf 44535120453641) (lf 132507057627309) (lf 3539297)) (node (lf 58827831894059) (lf 5704933395) (lf 2089179) (lf 102266124582956)))) (node (node (node (lf 1170973287317045253) (lf 7449485359) (lf 122060287959190) (lf 1720444884026638398)) (node (lf 1286297) (lf 104465886920854) (lf 140202833862871) (lf 3473689)) (node (lf 86441664369572614550798358) (lf 11806208975238779568160) (lf 128108608659657) (lf 3375433)) (node (lf 30239321546787) (lf 1794253) (lf 132507192058031) (lf 3260783))) (node (node (lf 109962438312073) (lf 1450033) (lf 119311441764553) (lf 141304224686305)) (node (lf 100615985488019) (lf 68723839311931) (lf 123709890896033) (lf 3211559)) (node (lf 53330676293663) (lf 55531042054213) (lf 16040943787) (lf 3293521)) (node (lf 127005875364007) (lf 13758931085) (lf 132507192107217) (lf 3187075))) (node (node (lf 112161730035853) (lf 91882494582086001678942224) (lf 14967070875) (lf 3424517)) (node (lf 10330573028833030774792) (lf 34638576148527) (lf 13134568226422340206660) (lf 3457325)) (node (lf 123705863954589) (lf 1630279) (lf 59930162339885) (lf 3162463)) (node (lf 89464347826477860678582280) (lf 12396716473473078722576) (lf 1666396739890462770) (lf 92369177608216))) (node (node (lf 10805715085) (lf 8855301943827363070096) (lf 9298154428528259072156) (lf 3260687)) (node (lf 1286173) (lf 140200686117023) (lf 1071984270166769830) (lf 3350935)) (node (lf 1335331) (lf 99135754527523827993837576) (lf 9298240007368016167116) (lf 3457381)) (node (lf 10994736881380318601250) (lf 186922882998354) (lf 1144052859522465978) (lf 109963645616186)))) (node (node (node (lf 40133315338245) (lf 7449468967) (lf 1777753) (lf 141304358887647)) (node (lf 1237015) (lf 104465886920854) (lf 1144036915530088606) (lf 3277083)) (node (lf 14966595743) (lf 141300197744817) (lf 132506789388489) (lf 3490121)) (node (lf 30239724199971) (lf 1679437) (lf 140203773452463) (lf 3375473))) (node (node (lf 42333143965709) (lf 62125695688745) (lf 123709622493385) (lf 1157564759124345056)) (node (lf 819742003801809042) (lf 35738221912093) (lf 9445746397716005191840) (lf 3408169)) (node (lf 35736342732817) (lf 46734412128261) (lf 62129722712109) (lf 3424597)) (node (lf 31339370061863) (lf 8707854109071898083468) (lf 9445818464107210014928) (lf 3416479))) (node (node (lf 1433759) (lf 106114751783081) (lf 139103053766869) (lf 3522821)) (node (lf 972865490711134344) (lf 69823216705567) (lf 1603340847951945796) (lf 3359031)) (node (lf 106113677893785) (lf 179227241136199) (lf 132507057873069) (lf 3293535)) (node (lf 15637749927) (lf 132505178579089) (lf 7986798679) (lf 94568469331996))) (node (node (lf 11879587985) (lf 3959840803) (lf 69825498701915) (lf 3457297)) (node (lf 1279055281669775372) (lf 9371810785588751548590) (lf 62129454243941) (lf 3473729)) (node (lf 1400995) (lf 110514274869385) (lf 69826572574827) (lf 3408231)) (node (lf 1417261) (lf 120960776315076) (lf 25502392380) (lf 1638472))))) (node (node (node (node (node (lf 286739) (lf 131956697071716) (lf 286739) (lf 286739)) (lf 11068532865974057410572) (lf 103367511432038939215151174) (lf 140754468831452)) (node (lf 10109185075051814371347) (lf 93694038668630720082395158) (lf 69825364451415) (lf 3211543)) (node (lf 6375612447) (lf 35738356260921) (lf 57731273269289) (lf 3342661)) (node (lf 1876131) (lf 7969930299079227113608) (lf 69826438324271) (lf 3178857))) (node (node (lf 40134926082057) (lf 16040468655) (lf 53332287348761) (lf 1153061708313116862)) (node (lf 47832447000599) (lf 1531963) (lf 12986944728738332016672) (lf 3522847)) (node (lf 14966841503) (lf 140750441922720) (lf 1925227) (lf 3293515)) (node (lf 10847144912193109418018) (lf 12249124497688531337228) (lf 62129856946257) (lf 3506545))) (node (node (lf 9887797112474236461060) (lf 35737416605713) (lf 1008925627771322520) (lf 3195139)) (node (lf 48930482233353) (lf 35738356244535) (lf 7181475939) (lf 3195179)) (node (lf 53330676293657) (lf 117111747322053) (lf 62129722662989) (lf 3408215)) (node (lf 57727112241161) (lf 62128917192777) (lf 9445818463007429755056) (lf 3359103))) (node (node (lf 5435957261) (lf 132503030833297) (lf 139103322218701) (lf 3178765)) (node (lf 50029859659795) (lf 106115691405487) (lf 108203214782563847118798918) (lf 3522871)) (node (lf 123705863905425) (lf 1646665) (lf 132507057823917) (lf 3440993)) (node (lf 58826892337187) (lf 1080978823225868432) (lf 2072795) (lf 126455112319016)))) (node (node (node (node (lf 872488965) (lf 1966192) (lf 872488965) (lf 872488965)) (lf 3288719403) (lf 103367511432038389123694614) (lf 1720444884563640414)) (node (lf 1253523) (lf 93696104730989123407757334) (lf 123710025195735) (lf 3375385)) (node (lf 4228112407) (lf 35738222010417) (lf 62129453998121) (lf 3260743)) (node (lf 1876141) (lf 8560262142083443753096) (lf 132507192090855) (lf 3162479))) (node (node (lf 110512261177481) (lf 16040452263) (lf 48933972287513) (lf 141304358904033)) (node (lf 118207768879251) (lf 104466155389082) (lf 123710025212065) (lf 3391779)) (node (lf 35736342749213) (lf 1613893) (lf 16040960235) (lf 3178833)) (node (lf 127005875314855) (lf 14027432077) (lf 111225344864161882050265136) (lf 3539315))) (node (node (lf 112711552966797) (lf 62126769446953) (lf 14967087323) (lf 3326211)) (node (lf 10330573028833030774806) (lf 69823350956087) (lf 1876069) (lf 3375405)) (node (lf 87046201075363972919820304) (lf 116561924391109) (lf 62129722466349) (lf 3539287)) (node (lf 10920940896786848227366) (lf 12396644407632368042000) (lf 811091) (lf 3473791))) (node (node (lf 5436088337) (lf 132504104607889) (lf 139103053652125) (lf 3162383)) (node (lf 120407194837147) (lf 106115691372703) (lf 108203214782563297027211302) (lf 3473723)) (node (lf 8264866511433774596240) (lf 57729796874309) (lf 139104127590605) (lf 3375461)) (node (lf 58827831861283) (lf 5839151123) (lf 2089147) (lf 109962706092076)))) (node (node (node (lf 1122313) (lf 4228243499) (lf 118761685827734) (lf 14093884494345342271550)) (node (lf 1745049) (lf 12752183462) (lf 123710025162911) (lf 3490073)) (node (lf 10805829787) (lf 11806208975238779502624) (lf 132506789404873) (lf 3408201)) (node (lf 56627600613411) (lf 1925325) (lf 140203907735727) (lf 3285391))) (node (node (lf 1155085) (lf 26941189365801) (lf 123709622509769) (lf 141304224686273)) (node (lf 118208171532435) (lf 33539064438813) (lf 141302345441441) (lf 3227943)) (node (lf 18143888220177) (lf 46734143692805) (lf 1941613) (lf 3342673)) (node (lf 819750800968704162) (lf 15906611405) (lf 141303419363537) (lf 3219847))) (node (node (lf 148437157003280) (lf 91882494649641645491191824) (lf 123709890978005) (lf 3482023)) (node (lf 10805780631) (lf 34638576148511) (lf 1603340847951945826) (lf 3522861)) (node (lf 106113677910169) (lf 56630687899719) (lf 68726792233005) (lf 3211615)) (node (lf 10920940896786848227336) (lf 123709085556937) (lf 8523800679) (lf 102264782405656))) (node (node (lf 14026940557) (lf 3959873587) (lf 9298167940976408625308) (lf 3293455)) (node (lf 18143888236557) (lf 140200551866551) (lf 127558852591782) (lf 3375425)) (node (lf 2886000675) (lf 99135754527527676485877768) (lf 8855504637150434525356) (lf 3506533)) (node (lf 102816082665643) (lf 1531272257522516036) (lf 2072701) (lf 117660227125306)))) (node (node (node (lf 22541666164741) (lf 7449600047) (lf 53332287348821) (lf 17114718431)) (node (lf 17044108140563) (lf 35737953558569) (lf 1843297) (lf 3375389)) (node (lf 10671579287) (lf 141300197744801) (lf 132506789388457) (lf 3162443)) (node (lf 56628540137507) (lf 5436448837) (lf 1080995317913796782) (lf 3408241))) (node (node (lf 42334217707533) (lf 62126769446959) (lf 123709622493337) (lf 1157564759124213952)) (node (lf 963857191877664914) (lf 68723839311917) (lf 9445746397716005126304) (lf 3424553)) (node (lf 53328528777233) (lf 55530505150469) (lf 68726792478821) (lf 3473749)) (node (lf 26940786663433) (lf 1712209) (lf 9445818464107210014896) (lf 3441021))) (node (node (lf 11678236816) (lf 132503030849705) (lf 139103053766813) (lf 3547567)) (node (lf 1269787) (lf 69823216672815) (lf 129757943210180) (lf 3408183)) (node (lf 106113677893777) (lf 127008023060679) (lf 139104127639781) (lf 3318163)) (node (lf 1044931881915957384) (lf 132506252353737) (lf 7986798647) (lf 102265050841116))) (node (node (lf 14027202705) (lf 3959840787) (lf 53332690034719) (lf 3490065)) (node (lf 990879889489084556) (lf 9371810785588751548574) (lf 57731273498697) (lf 3506497)) (node (lf 11476983971) (lf 119311039013063) (lf 69826572574823) (lf 3424615)) (node (lf 26941055131661) (lf 1761367) (lf 208915598770236) (lf 1736788))))) (node (node (node (node (node (lf 141839281831940) (lf 1867876) (lf 141839281831940) (lf 141839281831940)) (lf 11879686315) (lf 103367511432038939215151126) (lf 2089087)) (node (lf 1237139) (lf 93696104730989123407855654) (lf 69825364418591) (lf 3227927)) (node (lf 2080595991) (lf 35738356260897) (lf 62129454227529) (lf 3162439)) (node (lf 1417385) (lf 8560226109437932765320) (lf 69826438291503) (lf 3228009))) (node (node (lf 9740205143287027277828) (lf 11745452199) (lf 48934106505241) (lf 141304359002353)) (node (lf 10256777031044749778962) (lf 11584834534455804051498) (lf 1585320401457315872) (lf 3178785)) (node (lf 8191210140627843104918) (lf 1153027620231053472) (lf 7449976939) (lf 3342667)) (node (lf 100616656707747) (lf 14027432133) (lf 62129722695761) (lf 3539313))) (node (node (lf 9887797121270329483268) (lf 62126769446957) (lf 1794139) (lf 3227907)) (node (lf 48932092911641) (lf 35738356244527) (lf 6778806307) (lf 3244331)) (node (lf 53330676293649) (lf 125907840344261) (lf 62129722662957) (lf 3424599)) (node (lf 57728186064937) (lf 53331750363153) (lf 974947) (lf 3383707))) (node (node (lf 2214731785) (lf 106114751733905) (lf 123709890863261) (lf 3195149)) (node (lf 50031738707987) (lf 106115691405471) (lf 108203214782563847118798886) (lf 3359035)) (node (lf 123708011454617) (lf 44535120453701) (lf 139104396091597) (lf 3490145)) (node (lf 58827831877675) (lf 5839167571) (lf 2072763) (lf 131952670539816)))) (node (node (node (node (lf 4630585349) (lf 2064508) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 122060287959238) (lf 1720444884563640382)) (node (lf 1286291) (lf 93696104730988573316399126) (lf 140202833862875) (lf 3408153)) (node (lf 6375596055) (lf 96716463925156082222497824) (lf 13282160193960349040712) (lf 3293511)) (node (lf 125355869667490) (lf 876635) (lf 140203907735787) (lf 3211631))) (node (node (lf 110512261243017) (lf 16040583343) (lf 53332287234073) (lf 141304358904001)) (node (lf 100615985504407) (lf 35738222026797) (lf 123710025113761) (lf 3424547)) (node (lf 35736342749209) (lf 46734412161093) (lf 1941739) (lf 3211601)) (node (lf 127005338427555) (lf 14832738501) (lf 13577312605488510795824) (lf 3252619))) (node (node (lf 112160656195725) (lf 62125695639569) (lf 1810651) (lf 3350935)) (node (lf 10330573028832560988168) (lf 69823350956079) (lf 57731139264581) (lf 3391789)) (node (lf 87046201075363972919787536) (lf 125358017413317) (lf 68726792429645) (lf 3359067)) (node (lf 10920940892388331929608) (lf 12396716465226405969936) (lf 811059) (lf 3506559))) (node (node (lf 5436219409) (lf 8855301943827497320616) (lf 8265136760400524181660) (lf 3211535)) (node (lf 981871590655615122) (lf 140200686117047) (lf 130857454854342) (lf 3522875)) (node (lf 8265006124671624773784) (lf 44535120437257) (lf 130307497500845) (lf 3391845)) (node (lf 10994736874783114616866) (lf 1744981) (lf 1925307) (lf 1409068)))) (node (node (node (lf 13745036271621) (lf 7449468971) (lf 999917878962077846) (lf 17249067247)) (node (lf 1745053) (lf 12752183446) (lf 140202833862815) (lf 3522841)) (node (lf 10805829783) (lf 11806208975238511067168) (lf 132506789404841) (lf 3424585)) (node (lf 30239724216359) (lf 1925339) (lf 140203773485287) (lf 3309935))) (node (node (lf 24740152582149) (lf 35737416622125) (lf 123709622509721) (lf 141304224555201)) (node (lf 118209782145171) (lf 68723570860077) (lf 9445746397716005191888) (lf 3309863)) (node (lf 35736342732825) (lf 55530236715013) (lf 62129722712165) (lf 3375445)) (node (lf 1035923583082487970) (lf 14832738445) (lf 132507057856689) (lf 3375485))) (node (node (lf 1302673) (lf 106114751783085) (lf 139103322218715) (lf 3490053)) (node (lf 10805780617) (lf 69823216705591) (lf 1603338648727339076) (lf 3178801)) (node (lf 123705863954585) (lf 179226167279687) (lf 132507057873125) (lf 3244383)) (node (lf 11879653543) (lf 132505178579145) (lf 8523800663) (lf 1245208))) (node (node (lf 10805715081) (lf 3691405347) (lf 1826911) (lf 3326223)) (node (lf 1279039888305635340) (lf 140200551833775) (lf 130857387475110) (lf 3408193)) (node (lf 10699552943005631823907) (lf 99135754527527676485861384) (lf 9298226494919463764140) (lf 3539301)) (node (lf 1053937981860438178) (lf 186922681647172) (lf 25502392428) (lf 1523770)))) (node (node (node (lf 40134925950981) (lf 11879702699) (lf 48934106603593) (lf 17114718399)) (node (lf 30238247673875) (lf 35737953558553) (lf 53332690018385) (lf 3391773)) (node (lf 14966579355) (lf 141300197630113) (lf 132506789159081) (lf 3195211)) (node (lf 56628540203047) (lf 7315529805) (lf 1144046262788374702) (lf 3441009))) (node (node (lf 24740957888517) (lf 35737416605737) (lf 123709622395033) (lf 1157564758318907584)) (node (lf 1253401) (lf 68723839311901) (lf 9445746397715736690848) (lf 3457321)) (node (lf 53330676293661) (lf 55531042021381) (lf 59930565189677) (lf 3490133)) (node (lf 57727649128487) (lf 62127843418185) (lf 8892402629997261095088) (lf 3473789))) (node (node (lf 1187857) (lf 132504104607919) (lf 123709890928845) (lf 3178761)) (node (lf 32437673631771) (lf 69823216672799) (lf 1892455) (lf 3424567)) (node (lf 123705863938193) (lf 14362935495) (lf 130307900350637) (lf 3342687)) (node (lf 1400875) (lf 123709085524113) (lf 7986667575) (lf 1277980))) (node (node (lf 7674638256168252833928) (lf 1499191) (lf 69825498701911) (lf 3358995)) (node (lf 1302559) (lf 9371810785588751483038) (lf 57731273498665) (lf 3522881)) (node (lf 1384611) (lf 128107132035271) (lf 62129856897071) (lf 3457383)) (node (lf 59926672416811) (lf 52232775721031) (lf 208915598770236) (lf 1753174))))) (node (node (node (node (node (lf 1335443) (lf 131956831289446) (lf 1335443) (lf 1335443)) (lf 1062946280693907596) (lf 103367511405016791359471638) (lf 69826975096895)) (node (lf 1269907) (lf 93696104730989123407855638) (lf 12913153249393756520478) (lf 3277079)) (node (lf 4228112411) (lf 35738356228145) (lf 62129454227497) (lf 3211591)) (node (lf 15369347241) (lf 8560262138234951729288) (lf 13503521126143666995246) (lf 3359083))) (node (node (lf 9740205152083120300036) (lf 16040452267) (lf 53332287332425) (lf 141304359002337)) (node (lf 10256777044239291965458) (lf 11584834534455804051482) (lf 1585320401054597152) (lf 3277089)) (node (lf 1318945) (lf 1153027620231053472) (lf 7449960491) (lf 3440973)) (node (lf 127004935774371) (lf 14832771277) (lf 13577312605488510992464) (lf 3359091))) (node (node (lf 112710479126669) (lf 62125695672337) (lf 6376087579) (lf 3252619)) (node (lf 10330428900450345598984) (lf 35738356244511) (lf 7181492323) (lf 3309867)) (node (lf 87045020344130017658339344) (lf 125908377215173) (lf 68727060930637) (lf 3473751)) (node (lf 57728185999369) (lf 62127843385361) (lf 974931) (lf 3408255))) (node (node (lf 3288473609) (lf 132504104607913) (lf 139103322218653) (lf 3244301)) (node (lf 10404368998033204142098) (lf 140200686117051) (lf 108203214755541699262988326) (lf 3391803)) (node (lf 123708011454609) (lf 48933703852103) (lf 139104396091565) (lf 3514795)) (node (lf 32438747488291) (lf 6107603027) (lf 2089195) (lf 1376296)))) (node (node (node (node (lf 4630618117) (lf 2080894) (lf 4630618117) (lf 4630618117)) (lf 4228259887) (lf 999917878962077846) (lf 1720444884563509310)) (node (lf 1745043) (lf 105015642742935) (lf 123710025195679) (lf 3424537)) (node (lf 6375858207) (lf 11806208975238779568176) (lf 132506789404901) (lf 3342663)) (node (lf 1368103) (lf 181426532859980) (lf 140203907735783) (lf 3244399))) (node (node (lf 92369178460297) (lf 8781505959783715651750) (lf 123709622509781) (lf 141304358772929)) (node (lf 118209782161559) (lf 35738222026781) (lf 141302345490593) (lf 3457315)) (node (lf 53328528793625) (lf 55530505183301) (lf 1958123) (lf 3244369)) (node (lf 127005875298467) (lf 15906480325) (lf 13577312604388730732592) (lf 3449251))) (node (node (lf 112161729937549) (lf 62126769446929) (lf 1827035) (lf 3391749)) (node (lf 84628054252200188107210760) (lf 69823350956063) (lf 59930430971973) (lf 3440941)) (node (lf 106113677910173) (lf 125358554316997) (lf 68726792429613) (lf 3490139)) (node (lf 10920940896786378440712) (lf 12396716473473078755344) (lf 679987) (lf 3539327))) (node (node (lf 82209907429036952849055752) (lf 8855234388183685070992) (lf 9298167940976811344028) (lf 3244303)) (node (lf 981886983952621714) (lf 140200686117039) (lf 130857454854310) (lf 3326271)) (node (lf 8265006124671490523280) (lf 57729796874249) (lf 139104127393965) (lf 3424613)) (node (lf 10994736881380318609451) (lf 1531272257522516036) (lf 1794235) (lf 1490998)))) (node (node (node (lf 22541129293829) (lf 4228243495) (lf 122060220711062) (lf 17249067199)) (node (lf 116558702772370) (lf 12282282134) (lf 1144037465621479582) (lf 3195163)) (node (lf 12819112095) (lf 11806208974138999439392) (lf 128108608430249) (lf 3457353)) (node (lf 56628540153895) (lf 15705260236) (lf 131407411994799) (lf 3342703))) (node (node (lf 24740957921293) (lf 35737416622121) (lf 119311441666201) (lf 141303419248833)) (node (lf 118209782210711) (lf 68723570860061) (lf 8302034753247350751392) (lf 3375401)) (node (lf 53328528777241) (lf 55531042086981) (lf 68727060930667) (lf 3391829)) (node (lf 1384489) (lf 15906480269) (lf 132507057660081) (lf 3391869))) (node (node (lf 1433745) (lf 132503030849709) (lf 123709890977949) (lf 3514795)) (node (lf 14563877001) (lf 69823216705583) (lf 1603340847750594628) (lf 3309873)) (node (lf 123708011454623) (lf 179227241021511) (lf 139104396091627) (lf 3277151)) (node (lf 11342766217) (lf 132506252353741) (lf 8523800631) (lf 92369446043676))) (node (node (lf 14026940553) (lf 3691405331) (lf 53332690034775) (lf 3440913)) (node (lf 1279055281669775386) (lf 140200551833759) (lf 1908841) (lf 3440961)) (node (lf 1368227) (lf 119310502125765) (lf 1957999) (lf 3359079)) (node (lf 1053944579064422562) (lf 186922882998340) (lf 208915598770236) (lf 1572928)))) (node (node (node (lf 22541666230281) (lf 11879702695) (lf 48934106603545) (lf 17114587327)) (node (lf 30238650343447) (lf 31339772715033) (lf 53332689952801) (lf 3440925)) (node (lf 12819095703) (lf 106115624206496) (lf 1049465172316979368) (lf 3244363)) (node (lf 10846928735012546469922) (lf 5436448781) (lf 1144045712696983726) (lf 3457393))) (node (node (lf 42334217674757) (lf 26941055115281) (lf 1008925627905638552) (lf 1157563658807279808)) (node (lf 18143619768329) (lf 68723570745373) (lf 9445746396616225063072) (lf 3506473)) (node (lf 35736342700049) (lf 11953868503918762827780) (lf 68726792478765) (lf 3539285)) (node (lf 31338833174537) (lf 62128917192781) (lf 9445818464107209818288) (lf 3506557))) (node (node (lf 1140957193) (lf 106114751766673) (lf 139103322218709) (lf 3227913)) (node (lf 32437539397651) (lf 96114251527134608588390430) (lf 61029942616135) (lf 3473719)) (node (lf 123708011454621) (lf 15436677319) (lf 139104396091621) (lf 3375457)) (node (lf 32438747504683) (lf 132505178546321) (lf 2089213) (lf 94569274638376))) (node (node (lf 1204243) (lf 34638441930791) (lf 53332690001951) (lf 3490067)) (node (lf 2214846487) (lf 9371806279240076607646) (lf 62129454243913) (lf 3547567)) (node (lf 1417379) (lf 128107668906183) (lf 69826572574767) (lf 3506535)) (node (lf 59927477755949) (lf 52232775720983) (lf 17249050861) (lf 1835104))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab41618245061d 0x20463fa87ed1016 0x129a409c34707f1 0x11ac1cb4815877e) (w 0x5f4004445b88b6 0x5740a8805a902f 0x19ac3d886d482a3 0xf8413485c082bb)) (q (w 0x19143d6871e8dab 0xe5a40cc005071e 0x1cda40dc45508c6 0x11a41cb481d8f72) (w 0x196c37e445988b2 0x1bf63d0877088d3 0x191600286470c89 0x3dc02280df0cce))) (q (q (w 0x1ecc336464781f2 0x199e00280530c86 0x3dc01e80df01ba 0x1ebc37b481f81f2) (w 0x208e003818c9043 0x240da8085052d 0x209e3e286d8904b 0xc3414288298de6)) (q (w 0x176c14d823d032e 0x1dde3e287769057 0x134c272882d8ed6 0x20be2ed84c1032e) (w 0x1eda418c3e10975 0x20d637a88338f72 0x20e618888378bf2 0x20e241dc8350621)))) (q (q (q (w 0x5e40fb483d8286 0x195c39e4179840e 0x1cf606d81248caf 0x19d6029864d0ce9) (w 0x1734144483f8e1e 0x1972420c5db09ca 0x14c013866b0f62 0x210e3d385d08cbb)) (q (w 0x1ed2422c16300b5 0x17e43d388478f8a 0x1ee434648498ba2 0x21363e286f29097) (w 0x1d12427c19709c9 0x21463e487458f5e 0x1ebc36e4853880a 0x2242ac7c90dbb))) (q (q (w 0x4d418b48578306 0x216e23e84a490b3 0x217608d80890171 0x217e3bd87af0f91) (w 0x1f0a430c2a10629 0x4f425248638f8a 0x1b8e32d86e290cb 0x1f0a3bdc7af0ef5)) (q (w 0x213630687c3909a 0x1e6a433c8630f31 0x1ee43b048699066 0x12943dbc7b710d7) (w 0x1d963b3876490db 0x20d418b486f8df6 0xa5c08f80ba90e3 0x1ecc38e48738526))))) (q (q (q (q (w 0x21d6029838f0cda 0x1b6636c87c50d15 0x1ada43bc2d50c1d 0x218c3af4879904e) (w 0x20ae161882a90f7 0x1702426c84d061d 0x10dc3fe487d84ce 0x1dbe3d7876e90ff)) (q (w 0x1742440c43d0ffd 0x1ecc361488387ca 0x1a7e34f80f88d87 0x21ae253886b0e6d) (w 0x1a5a366c7b90d99 0x22c42b46978f66 0x221e1f283f2910b 0x222630185e108b1))) (q (q (w 0xe241c383a5069d 0x1db63dc876c870f 0x16bc26c888b8f36 0x96612c805a911b) (w 0x1ef4368c7a10da1 0x1a8632d86a0911f 0x2246110811700b5 0x1cea449c7670f7d)) (q (w 0x16a44ac7710f42 0x1e843de42e585ca 0x80c44785f6912f 0x22662a785f6911f) (w 0x1c2a44dc35b0825 0x2276343870b8f26 0x1a7244fc2f70529 0xb8414a469d8f72)))) (q (q (q (w 0x183c43187b49143 0xf6c21e84be9147 0x229e2f18396914b 0x11f430748a98bc2) (w 0xb9617182e49157 0xe3c326c64d0e49 0x1c741c748ad8d12 0x22c61ad8416915f)) (q (w 0xfd22d3c57b0b4d 0xd1c26d48b387ce 0x175c16a8286916b 0x1ce63d78738916f) (w 0x172430748b98f76 0x22f61f284049177 0x5b60b6805502dd 0x5be2ab8565114d))) (q (q (w 0xf242d748a78c06 0x1ecc32148bf849e 0x190438d838e9183 0x1e4111805a8e37) (w 0x9ac12e805a9187 0x231e1a183f8918b 0x96c02d445988b2 0x232641387b484b7)) (q (w 0xc3a423c8470dc9 0x2b402d48cb8596 0x233e2c584ec919b 0x178c1a4c349072d) (w 0x16a468c3f90bc2 0x8c1e548d380f2 0x1904352872b0292 0x74c10b80530cd6)))))) (q (q (q (q (q (w 0x1d020a4c06b0396 0x21c42fb42178f8a 0x22a23a0c1430c83 0x73a46ac8a7075a) (w 0x3b246bc1970a06 0x3b615585ef0236 0x72a426c5c91099 0xc3a46cc4fd032e)) (q (w 0xb0c2fb88db906a 0x228e45185f691bb 0x237246fc2d50bae 0xa12470c2450a92) (w 0x13ca471c5db032e 0x206a472c35b0a22 0x2bc14b481b8bc2 0x142c1e1837291cf))) (q (q (w 0x21160aa884491d3 0xc34475c8210d1d 0xa4c04c82c10196 0x1d9c34948ed852e) (w 0x46e08d80ee91df 0x7de112817b03ed 0x23c60ca82d10509 0x1c82479c18f09cd)) (q (w 0xc3a324c38f0c92 0x6941494721855a 0x22a42f08458834b 0x23d613385c288b3) (w 0x3ea023c04701f5 0x34247bc0db024e 0x23ee21588f98046 0xa5247ec13711f1)))) (q (q (q (w 0xcc41fb48ff815e 0x221e19888869203 0x2402251c4750945 0x172c1f94901884e) (w 0x134a482c4d51207 0x46a483c4c10a8a 0x50c06540898112 0x141426c411b8852)) (q (w 0x1f143d349098662 0x17641f988830e6a 0x13423d3c4c107ca 0x1db435c48838982) (w 0x1cde42587369217 0x212e35e87a10d21 0xe3a486c1350621 0x177c407471f8e3e))) (q (q (w 0x2436157890c921f 0x129a488c0b5052d 0x208435d49138786 0x1aee3d786ba9043) (w 0xa52410c82103a5 0x209641282970452 0xa4a48ac007010a 0x6ac47649178356)) (q (w 0x1cac3d8866a91db 0x194c35e491980a6 0x3be08e80ee8ca7 0xd4c08ec4c109c5) (w 0x19b633680528d7b 0x1a3a32dc65b0d29 0x15042fb468f8f5e 0x1a4e44986928d2b))))) (q (q (q (q (w 0x244a449c42d11f9 0x225c3b8491b885a 0x225e09b84a68ee3 0x14a48ec77109a1) (w 0x95402d415d82ba 0xd4c273491f84be 0x28c2ee82869243 0x17dc43485ae9247)) (q (w 0x249e45c83f0924b 0xcc444149298bfa 0x237615888dc9107 0x24ae04f809d0ccd) (w 0x131e26384c91031 0x17342fe877109a5 0x24be3b184a6925b 0x24c61f888b90bf1))) (q (q (w 0x13f446c890b09a5 0x1c941c748d98982 0x1d406a802e8e4b 0x3563d6865e80eb) (w 0x1c0232fc0a30199 0x1eec2fa47018f5a 0x9a401581da9267 0x14c629881f4926b)) (q (w 0x11be239839108dd 0x16ba239c51909b5 0xf9420349378786 0x24ee2e383f09273) (w 0x24f617a82f700b5 0x14bc14981ab0b35 0x99412c493f8c46 0x250616088e284b3)))) (q (q (q (w 0x250e17582e900b5 0x25161d683a70701 0x18324a3c44b0819 0x252e16089498aee) (w 0x25360ac816508dd 0x170c1d9852b072d 0x6a4149494f8b82 0x254e1f2892892a3)) (q (w 0xfd24aac3e507e1 0x10cc20849578656 0x15642df49598922 0x3c4238495b8b1a) (w 0x2576160832488e3 0x19c24afc5690b7d 0xd6c20a46718f26 0x15c02a82fe882b))) (q (q (w 0x19ac3d886a492c3 0x51e02981470d4b 0xd9625083650805 0x21d2352c6a500a5) (w 0x16fa4b1c4850906 0x103a4b2c3a70766 0xed41034967815e 0x2dc14a49698766)) (q (w 0xe3c32686c892d7 0x1e324b6c1ed0c9b 0xe3c2c3871d0f66 0xbec02c82f88e3b) (w 0x98c12b805a85f3 0xbee3e2884284af 0x2242421c0b50529 0x1f14372407980f2))))))) (q (q (q (q (q (q (w 0x1bb637f86ec8dcb 0x12448c33106e1 0x28c3f946438c86 0x1446086828fe7) (w 0x19c633880529183 0x25be1f280a30809 0x13924b8c35b09d9 0x25d62bd89738982)) (q (w 0x22da298c2270a61 0x147449a48b784e6 0x25be20f896e926b 0x20aa417c4fd105d) (w 0xaec470482b855a 0x23f621388fc91c3 0x207a1b2c42106c9 0x192c002481f8566))) (q (q (w 0x192e3278010800b 0x42327c6550021 0x196400846518ca2 0x195633780528023) (w 0x14a32cc66b00a5 0x19ec03740538ce6 0x19be33c806e8cd7 0x20a037c67700dd)) (q (w 0x19f404146738cfe 0x20e34080828cef 0x5d2088c6a30221 0x1abc0ba46798d56) (w 0x19f635681748cf7 0xe3a0bac6a902e9 0x1ca41d1438f8e46 0xe8e39383a28cff)))) (q (q (q (w 0x1122340c74f0891 0x1e2429444498e9a 0x14a63c385288d47 0x1742354c7a90ba1) (w 0x1f1433b45d18f56 0x5d63e281748cef 0x14a2224c7c50891 0x1e8438b45298f8a)) (q (w 0x1ab63d0877c8d57 0x19ba357c7a10f3d 0x1e8433d466f8f42 0x1c5e3b387188cf7) (w 0x193a38cc7670e91 0x1d9c335464f8ece 0x19ce3b386728cd7 0x1a0233fc7670cfd))) (q (q (w 0x1ee437346818ece 0x192e3dc864a8dcf 0x1c5233cc7b90cf1 0x1ebc32847158f5e) (w 0x19f63d7867c8ca3 0x1b4a354c7af0d51 0x1bfc36046d38dfe 0x4637f80108d83)) (q (w 0x442041c6ff0105 0x1ec438241118dfe 0x1c163d887508dff 0x1962391c7b10f15) (w 0x1ecc33246598f62 0x190e3d986428ccb 0x1c22393c7b3115d 0x1eb434247098f5a))))) (q (q (q (q (w 0x1ace3d686b28d0b 0x1e42394c7ad0f09 0x1d6c38647498f26 0x1d363ad87588e1b) (w 0x14a398c75b0e61 0x1d6c1c740538eb6 0x19863788660871f 0x1a22334c6f10cd1)) (q (w 0x1bc436446898de2 0x1bbe37886ee8d93 0x25ba002c6f10009 0x9cc41546f18bba) (w 0x52608081488e9f 0x1f23a8c559072d 0xa523acc02907be 0xb8418f891f015a))) (q (q (w 0x1d7633a875c8eb7 0x1d9e1f0862b0b85 0xa923bec13d01ed 0xa123c2c27303be) (w 0xf1433547878bae 0x154137466b806e 0xa142e2867884df 0x9cc495819103c2)) (q (w 0x7c3f587f10f0a 0x32c068801b0046 0x1bdc41386e50d1e 0x1e2618886f30dea) (w 0x1e2e18b88eb01a1 0x1fa43f8823d0046 0x1fa23c4c7890586 0x21d23c8c2af0572)))) (q (q (q (w 0xab43ed47938a4e 0x1f423c8c7910fb2 0x183a3cfc29b053a 0x11d4248880f0bae) (w 0x26445b880e8f43 0x1e8425c840f0c4e 0x1ff43ff880906b6 0xb0c3a787f9101a)) (q (w 0x209c214841f0856 0x4d418b86f310c6 0x20fc1ac474f847a 0x16bc35d879c86b3) (w 0x1eae12085ae8f53 0x1eb61e1868f125d 0x1ebe3708719080d 0x22da3d8c33307ed))) (q (q (w 0x20ba36cc0cd0db2 0x24aa3d9c57b0a8a 0xa143c287b98322 0x6c13988270dca) (w 0x77c33347c5803e 0x32c49d87c48fa3 0x1bdc40e868f01a2 0x4d418786f30dea)) (q (w 0x8f43fa87dd0586 0x1f1614f84190f22 0x1f3a3edc0230db1 0x142c3d081d30d82) (w 0x1fe422180230976 0x12923f4c29f0882 0x6543dc47eb88ea 0xccc00e864a8f73)))))) (q (q (q (q (q (w 0x15bc1cb464b807a 0x1fc630185e10bc6 0x7c3dc893b0509 0x20ae06880cb0036) (w 0x1ff4404889b0ff1 0x248c47188fb010a 0x1bcc37b88270d1e 0x4d40bf890d0012)) (q (w 0x1fd43ee82730586 0x20fe3cf87fb0faa 0xd6c3ff87eb082d 0x1ff440487f90866) (w 0x248c47188fb010a 0x1bec413868f0eca 0x243400486f30dee 0x9cc161813502fe))) (q (q (w 0x1fec3ea87f50fba 0x1fae3cf883f0832 0xa7c45b87b90509 0x20fe16a85d704e6) (w 0x21e647188790395 0x4dc21487ad11f9 0x22be431860c8f5b 0x1bd2390c23d0e41)) (q (w 0xab418782a70dce 0xcc101492f847a 0x36c37a80fb0d9a 0x8f4156892f061e) (w 0x19bc1e484869277 0x1d4c2c3801f027e 0x1a6434b87490ce2 0x79407d80e70066)))) (q (q (q (w 0x24bc15280db088e 0x27c078823d055a 0x22dc306860f013a 0x9cc47189230bae) (w 0x243c16182ad0f0a 0x218c37288270df2 0x39e16187210de6 0x8c34cc5091121)) (q (w 0xefc43a474986a2 0x25be2a289089123 0x5fc4bbc08d0011 0xa923f5c7eb12f3) (w 0x7c495897b83c2 0x9cc08d80d10036 0x1b9415682c30f0a 0x103a3c2c4290286))) (q (q (w 0xd6c04c87ff0f42 0x1d3c3c480cb0f0a 0x39c3e287dd026a 0x248c47187fd1012) (w 0x1bdc41388630d1e 0x1fb415687210de6 0x1fec406879f0fd6 0x1fd416182730faa)) (q (w 0xa1442a860c81cf 0x1d3e2eb81950afe 0x20aa3c2c3e907e1 0x1e26214829f026e) (w 0x1e7e11f80370405 0x19de1f4809d0ced 0x5d23d0c01b039d 0xfc23e2c1e10992))))) (q (q (q (q (w 0x10a43f5c4d30b96 0x20ae3b587350a0e 0x344065801f1255 0x25e43ee497d853e) (w 0x11d4458497f8fda 0x1ff44c0c8090132 0x248c47188b70c1e 0x21d24c1c82710c6)) (q (w 0x18342bc84810792 0x129c36e84790f92 0x1d7c3c48815094a 0x10a42eb868b0e6a) (w 0x260c09b829f0e9e 0x25e43ee87ad0ff2 0x1ffc14f82730fda 0x175c319880b0c6a))) (q (q (w 0x1e263fb8629101e 0x142c276835b0ff1 0x127c4be47ad89ee 0x74c2d781910036) (w 0x1ff440487ad0396 0x183423e85770af6 0x1a2c2eb829f0c1e 0x74a24fc7990d6e)) (q (w 0x1fe44bec0230a16 0x1ff4404818f11ca 0x1b8c49188e3050a 0x20ac402849f0f9e) (w 0xa7c3a784290bae 0x127e12086b704e6 0xfc19c86510745 0x19d400d8725077e)))) (q (q (q (w 0xa7c45b809f107e 0xec01a8818807f 0xf2406886910cde 0xfc120801f0282) (w 0xa7c45b809d0852 0x18340c884790af2 0x209c43182850c1e 0xa7c3a785d7093e)) (q (w 0x504068403584e6 0x120443a403b803e 0x23a43fc403f88f2 0x63c00d835911ca) (w 0x20fc3fe8809013e 0x248c47188b7050a 0xfc30787cf0dc6 0x9cc14f874f0bae))) (q (q (w 0xa7c34587110076 0x23942218410893f 0x202404c818f08ea 0x22dc142860f0ffa) (w 0x209c431892311c6 0x14e42a58805093e 0x9cc3c480350a8a 0x175c319880b053e)) (q (w 0x1ffc2148629101e 0x1fec3ea87f70c6a 0x1a463f887ec893f 0x1a4401a85330c05) (w 0x1ff436e8922806b 0x1fa430784330f92 0xea425d84bf08ea 0x180c2f085e3072e)))))))) (q (q (q (q (q (q (q (w 0x1ffc2eb829f04e6 0x1fc43f68241006a 0x180a01ac7fb0faa 0x229c40547118ace) (w 0x127c48780350f13 0x203c3148322806b 0x1fdc01a82c105aa 0x139a01ac7f501ce)) (q (w 0x176c0cb84fd0982 0x1954384835681cf 0x18a640e83f0893f 0xf9420f87e98db6) (w 0xd601a880c9057 0x23a62e9857b0c19 0x1c9a455c5d51155 0x1f0c47449838af2))) (q (q (w 0x261e1648985861e 0x9042a283c31119 0x182c4288402911b 0x6fe0df83709313) (w 0x262e11581770365 0xd6c472898d89da 0x13cc115859c931f 0x1c04b499189da)) (q (w 0x265621483f09327 0x1a2a445c88b0b51 0x21405d4997842e 0xa4c14b811f1333) (w 0x267616488aa9337 0x24024cfc5d50c1d 0x23f434689a1903a 0xf3438d872a9347)))) (q (q (q (w 0xb3416786548e37 0xd442bb84ec934b 0x37c04d8672934f 0x63c04c82988137) (w 0x26a606f86428ce7 0x1ffa4d5c2c91219 0x50c4d6c80f0c4e 0xa8439083170592)) (q (w 0xd141cb49af855a 0x17fc2f085e309b6 0x1bdc35d897d0ff2 0x26c6150824b135e) (w 0x243a4d9c9871011 0x26c42888809130e 0x1bdc35d897d0ff2 0xa8412582ad135e))) (q (q (w 0x26d625b87fe9363 0x1fd40c589b10fd9 0x219c2d449b18faa 0x26e62bd88e9136f) (w 0x17543fe49bb8592 0x15dc1ad860d137b 0x72a4dfc4ef09e6 0x11d44cf49c1831e)) (q (w 0xdfc1ad84b70ffa 0x1ff4219840c86ff 0x183430885d508ea 0x26fc1bf84f50aee) (w 0xb241e989b31382 0x178c487863d072e 0x23ec3fc85df0bc2 0x1bdc431868f0d76))))) (q (q (q (q (w 0xabc09a83170de6 0x1fd43fd89790fba 0x16843ea82a10602 0x26c440285070496) (w 0x14c04d804286ff 0x1ac435a86650c86 0x172c260833d0346 0x18c0f081df0b9a)) (q (w 0x13640e585af073e 0x1abc101820109a6 0x1bec366876d0d76 0x151437a86f70df2) (w 0xdfc3f682ad135e 0x92c4d888050a0e 0x1f5415087f50ff6 0xcac1dd83b88137))) (q (q (w 0x3e41fb84a70066 0x1bec34e881d0eca 0x1f74157890d0dea 0x17842f1839712f2) (w 0x10a40a187f50ace 0x29c344873286ff 0x37406f8041079a 0xec07b80f9094e)) (q (w 0x50c15088fd0236 0x25da2b3c2ad0852 0x1d243fc499f8306 0x1fe23a4c9bf09e6) (w 0x13dc28981d30046 0xfa3a4c1af0e92 0x74c2c08585003e 0x174c27e860d0c1e)))) (q (q (q (w 0x20144bb87491012 0x178c1cb8399133e 0x26742b387dd0bc2 0x1a3c35d87150eca) (w 0x1bdc37d88630d3a 0x8f44d786f30dea 0x10a4164837f0fda 0x18c431287ff101e)) (q (w 0x1fec150809b1016 0x26e3f787f50faa 0xc644a1804902f1 0xa5c14a83970362) (w 0x17842f185ff122a 0x1260bf8009010a 0xa5c4a18089008d 0x11e4bb81770526))) (q (q (w 0x142c26d83450ff1 0x144426d408989ee 0x1d9435f437f868a 0x8c1e181cd094e) (w 0x63c044837f0ff2 0x21448a818d052e 0x1f7404b8137000e 0x178c2ff8397008e)) (q (w 0x1243f682410bc2 0x18cc3ff880b0852 0x1fec04d87f70c6a 0x1f72024c7ef0faa) (w 0x24ec49786b11352 0x77c00785cd0346 0x136426981cb03c2 0x1db435d82030402)))))) (q (q (q (q (q (w 0x1c8437a86f70d9a 0xa8416482ad1376 0x264a044c5070482 0x2243fb818d008e) (w 0x14cc2b587ed100a 0x243c3f786030fe2 0x1242f085e3072e 0x11ca023c7d50fea)) (q (w 0x11c3c44089868a 0xb6430740478092 0x15e429a85a88093 0x11ce1f383f08137) (w 0x14d42b3c4c309a5 0xd601a80468a6b 0x1832023c6b30345 0xbac46245ff8582))) (q (q (w 0xd601a880c8c4b 0x13ba358c2c911d1 0xd43f347498aee 0x136419b8726806b) (w 0x15fc30647898a6a 0x260a49dc2d7125f 0x260e2d785a9077e 0x52a4d4c4810091)) (q (w 0x40c307414b8d4a 0x1e1432141038202 0x43402446a58cda 0x230646080a68093) (w 0x26be1f384790891 0xfda4c7c511131d 0xb2439049b18736 0xabc09e83109367)))) (q (q (q (w 0x260c1e4866c9377 0x4ec25349838b5e 0x7c09f80d0937f 0xb7416d866c9383) (w 0x271611883249387 0x3424e3c56b072d 0x12ea4e4c01f0266 0x8fc0e949cb87ae)) (q (w 0x273623a860e847f 0x8644e7c9190795 0xa4a4e8c5a90b5e 0x150c39349d385da) (w 0xa1a3c4c5350f12 0x6c0e949d585a6 0xa143dc828693af 0x276e0c881ca93b3))) (q (q (w 0x276e4ed89d70c89 0x189619486250645 0x17d24eec4c509a5 0xbb414a49df8a8e) (w 0xc7c4b5891e93c3 0x27962bc860c93c7 0x279e124813f062d 0xfba2c1c5830c19)) (q (w 0x1b5c12949e987ce 0x1b5e16a860c84a7 0x2074482c33d1209 0x6bc27749eb8eda) (w 0xc3a4f7c51313db 0x21d24f8c237059a 0x27ce39389c3125e 0x27d638f84c50c89))))) (q (q (q (q (w 0x27524fbc5cb09cd 0x23c24eac273013e 0x3fc06648f184e6 0x27ee15b85f893f3) (w 0x86610c82110395 0x3fe07f810d0949 0xfda4fec23d0e81 0x19524ffc7bb0e72)) (q (w 0x23a2500c2d305a2 0xb544718a0390aa 0x1dbc26c4a0584e6 0x22ac42a8922940f) (w 0x3da504c2d504e6 0x129a505c0dd0252 0x283621483c90282 0x2162507c41f12a9))) (q (q (w 0x1aac39d48598496 0x28464ff85f48d57 0x2d444d4a138852 0x1f664bb87d8942b) (w 0x249250bc7190dc1 0x23ea50cc5490482 0x134250dc2a1026a 0xcc428489039206)) (q (w 0xfcc39b80cc943b 0x287e11581b28e6f 0xca2510c54f09a5 0x8c46b4a2384c2) (w 0x28964ff89fa91af 0x17e43dd87391201 0x282614f8a08944f 0x218c20189a70c15)))) (q (q (q (w 0x182a4d3c5d5042e 0x17da514c5d508fa 0x153c515c6fd0f7a 0xc92517ca21145b) (w 0x1a3c3b14a3184c2 0x17dc43485a89467 0x28de14f88d6946b 0x257e13183d912bd)) (q (w 0x28e613a82770c85 0x233229ec53d0acd 0x250c14982950362 0x233600d80d08acf) (w 0x1b7a1a6c34d07f1 0x45405c4a3b8d5a 0x114332866c947b 0x41e07b80f9020e))) (q (q (w 0x96a51fc32b0705 0x285c378425b84d2 0x1c1c1aa4a179246 0xf941f484e70c86) (w 0x20d42fb4a418b8e 0x9142a483131487 0x249e49389fa948b 0x271a410c821062d)) (q (w 0x604004455b8ab6 0x20a641483148303 0x23562af88d509b5 0x25f24e3c1370195) (w 0xfba523c7750d82 0x20743a14895912a 0xf941f884031493 0x99613283289497))))))) (q (q (q (q (q (q (w 0x29363bd87c91451 0x21820b7c16f1111 0x15142d448618286 0x293e1a984e29113) (w 0x29462e785c713b1 0x167a529c3510811 0x88e2e185b90446 0x101252ac5cb09ad)) (q (w 0x28c21189230b9e 0x22461e4889094af 0x2966166823b0629 0x10a52dc3e50805) (w 0x136a021c6590cc6 0x214c3084a5d8696 0xa4c14b82c10132 0x297e1d6834e90a7))) (q (q (w 0x2e24a4c8631291 0x104c2068121010a 0x298e15d830e94c3 0x20ee2fb82cb1075) (w 0x1af62ea857b0d79 0x4724bac4f912e9 0x47627c85d30af6 0x13a6474885f09d1)) (q (w 0xdd2532c6290ec1 0x4dc25246ab8d56 0x21b643685f894cf 0x21d2534c3e51261) (w 0x1cea535c57f0af2 0x11dc43a4a6d8d5a 0x20cc3a1447788fe 0x13a62bd84e888ff)))) (q (q (q (w 0x29be1248145062d 0xa22538c8330d71 0x26dc3064a739472 0x183442a828a936f) (w 0x183c43d84a494eb 0x29de21484a490f7 0x139a528c29f14a1 0x1b8c35682890b9a)) (q (w 0x1d1e2ed874b0e8e 0x172c1448a3b09cd 0xd4c3a384070b9e 0x1d1e2ed80a3084a) (w 0x199a05cc1210171 0x17e2333c1950322 0x13e44dc4a799066 0x29f60a1831694f7))) (q (q (w 0x17f253fc12701a1 0x17342724a819066 0x16a541c8e3032e 0x16fc31183e1092a) (w 0x2a1e4fb8402950b 0x287e4728a1f12e1 0x13ba544c14f00b5 0x162c4b84a8b8b16)) (q (w 0x2a260ad8a88951b 0x1392547c50f09b5 0x1952548c211041a 0x129c252806d021e) (w 0x130c4fa410f841e 0x27d623c84a4841f 0xa9a549c5cb09a1 0x10b40684a958566))))) (q (q (q (q (w 0x155c1cb4a978046 0x44c4694a998aca 0x1ed418388ae9537 0x174c2bd85f7146a) (w 0x2a760d78296915f 0x1952464c8c90bf1 0x2a5a0f4c71f03d2 0x195254fc1430542)) (q (w 0xa94189820b00c2 0x19143a984890592 0x2c414a4aa18c86 0x130427c84e49547) (w 0x9cc16a828c954b 0x15ec5268aa4954f 0x1ed43bb8aa4949b 0x20cc44c4aa98af6))) (q (q (w 0x2ab634980c89557 0x2a8e4a18aa300b5 0x2aa62fa85d31551 0x25d2557c81d141d) (w 0x15045544ab18ba6 0x299653284a49553 0x2ace26084f909a5 0x23c0044ab58a82)) (q (w 0x2ae62a68724956f 0x293255dca491179 0x28ac55a4a4d8baa 0x214a55fc541157b) (w 0x11f4526857b031e 0x13c2429c3e50bb2 0x2abc3b04a4d8aee 0x2262560c423094a)))) (q (q (q (w 0x8543c94ac38576 0x30455d83f08f27 0x22aa060c3e51582 0x11f40604ac185aa) (w 0x168c51440c18baa 0x1d8c3e485f50942 0x168e20d847d0f76 0x299253dc54114f5)) (q (w 0x16143064a65827a 0x67a562c5d3059a 0x14a435984eb02e6 0x21d432a853b0b02) (w 0x67e26085d30eee 0x2a92563c8690be9 0x1e641498777031e 0x13e453d85a90582))) (q (q (w 0x29ee2e9857b0a82 0x2a961dd80130709 0xa5a564c5490bed 0x108c0604acb8356) (w 0x27de4fb84068183 0x2b360d482f50525 0x4dc25387b70bf5 0x2b3e51588828f6f)) (q (w 0x1eec39c876f1205 0xf0c3db49038bfa 0x1c643b94ad1885a 0xa5c08f829295a7) (w 0x2b5619884d4823f 0x248627d84c11241 0x2b5e1e28145094d 0x13ba56cc0b5082d)))))) (q (q (q (q (q (w 0x21ac4804adb834e 0x1aac1f7486b826e 0x2b7604280088d57 0x2b7e4a1896b00b5) (w 0x2b863bd87c911d1 0xa4a571c0990191 0x2b640044ae585c2 0x2ba6015835f15cf)) (q (w 0x134a571cae3052d 0x2162575c4c109f6 0x140c3a348598542 0x23ac0654747832e) (w 0x28c21189c695db 0x2bbe36081ca938f 0x13ec198889509a9 0x225620e83e50982))) (q (q (w 0xcc42738a6d07e5 0x13041f28353083a 0x2bc6225849894db 0x248c2e8c6e30ba1) (w 0x1c46319871095e7 0x2a322afc55f151d 0x15840444a8d8a26 0x2a3e2eb8aa68113)) (q (w 0x1d1a441c4fb1105 0xaf43be4747853e 0x19de13b86768efb 0x27023e2c2790f89) (w 0xa844f349c18542 0x287e2888a1e93cf 0x1d4235ec4f90d79 0x4ec33547518ad2)))) (q (q (q (w 0x2a9e0db80348cd7 0x21aa57ac41b14d1 0x17544c4486b8856 0x2a0e2ed8a829313) (w 0x2b3a52bc5dd14ad 0x142c4464acf89f6 0x2bde20d8954911b 0x2762542c62b1509)) (q (w 0xa7c4ed49d9853e 0x29062e58a4093b7 0x9b6136805704e1 0x1964395857b0799) (w 0x195438483570736 0x42c25284a100d6 0xd94455821b117a 0x1ce41f787bf0eca))) (q (q (w 0x175423e84030f76 0x28a420d821707ca 0x42e2fc87b510c6 0x214a138c2bb1489) (w 0x175c4f943658836 0x1d260c7874890a7 0x74a4f9c73f07e5 0x22ec4714a458a12)) (q (w 0x2bee2f587f495f3 0x2bf62b08555072d 0x2bfe1f2841d1261 0x2c063388687014d) (w 0x17d2581c17f0011 0xcc44814b059066 0x7c06749038a9e 0x86c3054b078282))))) (q (q (q (q (w 0x153c4474b098c1e 0x2c361af84169617 0x2c3e2e083a90b75 0x2232588c04b040d) (w 0x15ec445488d8662 0x1e1e16a87869117 0x203c3ff862b1015 0x2c562a084d89627)) (q (w 0x1f843f284f90fc5 0x13f428388068fc3 0x200428088028fc7 0xe5a3f0c7e10fc6) (w 0xd822aec55d0ada 0x20321bec37d09de 0x15b6402880b0a82 0x1672023c0471349))) (q (q (w 0xa123f1c5ed0bd6 0xa4a3f2c5cd0b8a 0x17241414801835e 0xcf458a42838516) (w 0x195c35f428b8a0e 0x200e4458ab28b93 0xaec53188351131 0x222e15d8640900f)) (q (w 0x2c5e13b809d0511 0x232a06bc0d7005d 0x92418948cb9486 0x1e1e13987869633) (w 0x29f258dc1970505 0x49c25d4b1d847a 0x2c8615d8a2e963f 0x6ca591c0990811)))) (q (q (q (w 0x22e42fa417b82f6 0xcc42a083ef164b 0xf9423e8a64964f 0x25d60cb89749653) (w 0xa22595c2bd10b1 0x92c1874b2d8cce 0x2cc61a98402965f 0x2cce12285491469)) (q (w 0x19724dfc3c9137d 0xcb41f7465d801a 0x2cde2f2880c966b 0x201259cc7230e55) (w 0x20243fe87f911ca 0x2cf621587f89677 0x134a59fc81b0fe1 0x17142a28b418a0e))) (q (q (w 0x2d1622583969687 0x144c1ad840d128a 0x1ec0ed4b47951a 0x2c944ca407780ee) (w 0x145c1ad84f283b7 0x17bc1cb4b498356 0x2d3623a886c9697 0x13ba05cc0b90819)) (q (w 0xb041484b4f8b1e 0x2d4e04c8b51831e 0x2d562b283d50b71 0x2d5e2c785130b71) (w 0xe5a439c1af10e5 0xf7c4a7495b92b6 0x2241cb4b5984d6 0x2d761e684a096b7))))))))) (q (q (q (q (q (q (q (q (w 0x2d7e3fe85d91011 0x2236ac6d51279 0xd445264b619086 0x2d8e014805a949b) (w 0x25aa382c7050cc5 0x13ca4b5c05b127a 0x11741cb4b65835e 0x79c0f5887496cf)) (q (w 0xe8400781e90c8a 0x7a622d87dc83cf 0x16a0f5c7510fd9 0x223a8c16102a6) (w 0x9ac2e14b699002 0x227e056889e96d7 0x21ca4dec9bd101d 0x1f0c4ce4873800e))) (q (q (w 0x1dc426c47c39376 0x2db60458008933b 0x12921a5c34b0abd 0x11f452d4b6f8262) (w 0x1c3638686b496e3 0x2dce09581390ca9 0x21b24d2c2491349 0x1f725bac13d057a)) (q (w 0x24c3fd4b778122 0x11fe23f893896f3 0x18345628581007d 0x183c5a884e696f7) (w 0x85c3bb84030b96 0x2d460be8b6c8807 0x2012201c8630805 0x11f42024b7d8982)))) (q (q (q (w 0x2e0608587fc96ff 0x2bc4128177052d 0x24453287dc904b 0x1fec23e841b07ca) (w 0x209626e88250ffa 0x2e0e26084fd1441 0x20963fb80931049 0x2dcc18889a5062d)) (q (w 0x20943ff49a593e2 0x2bc54e8b6c904b 0xa5416088aa970b 0x85c43184050132) (w 0x106c1f284a50ebe 0x1fec04887dd027a 0x24c5c287fd08fa 0x1ffc3fb88251012))) (q (q (w 0x85c5918402904b 0x2c8e20d88648807 0x202a412cb511049 0x106c3fd436586ca) (w 0xa5c0548816970f 0xeec51f4b898356 0x2e2e0578410947f 0xdc2412c825101d)) (q (w 0xb2c3f74b8d8e26 0x209c4318af8971f 0x2e4619e84d495f3 0x2e4e2bb818f09e1) (w 0x298a4c6c98d09e5 0x140c3fc4b95847a 0x1fdc14d87ee972f 0x2e525cdc7e71733))))) (q (q (q (q (w 0x20943f74b9d88d2 0x2e860bf8b6c973f 0xc5411e8ba38fda 0x1fc3334ba5827a) (w 0x2e9e0c180090396 0xfbc1f486670391 0x1fec5d3836b06de 0x2684402436b8ff2)) (q (w 0x1fec11e864b06d6 0x2e8c1b5c81d0ff2 0x21942538ad70902 0x1bdc37d86bb0eca) (w 0xb2c20c8ba50dea 0x2e6421b87f9027a 0x2443ee8b9f104a 0x1ff423e887a86df))) (q (q (w 0xb2c3ee813d06de 0xdbe0488419173e 0x1f9a41cc2bd1071 0xc3a1b7c7f706de) (w 0x1ffa5d2c23d0572 0x13d21b7c09306de 0xa0c0c7860d0aee 0xd6c20a8ba78132)) (q (w 0x2e425d4c863104e 0xd4451c84e7105a 0x264052840f0d06 0xfec4718b1b04ee) (w 0x20b626084fd032e 0x1fb25d5c6670395 0x2ebe5d28bad8316 0x2942c0839b1159)))) (q (q (q (w 0x173c13b884d07de 0x209c16588e31636 0x213637a881d0de6 0x2ea43fc8ad706d5) (w 0x8f415c884d1012 0x1aec37a86f30596 0x129c4fa87fd0dee 0x21942408475027a)) (q (w 0x2eb437d87650ff6 0x2e7c1658baf017a 0x2ddc4128b9906de 0x92400b866e86d7) (w 0x1c9451c86710072 0x160434186870d12 0x9dc3068ac5014a 0x2c6c23c8481093a))) (q (q (w 0x263c4048af911c6 0x1ff41b584270ff2 0x218c41386f9017a 0x1fec09e8baf0de6) (w 0x20945cc8b9f0596 0x11f4591401796ee 0x2ebc37d8765002e 0x2e645cf82cb0ff6)) (q (w 0x21ea00bcb77104a 0x1fd201cc2cb027a 0x20344dd836b8bca 0x1276165813d1072) (w 0x20245d489a10ff1 0x219423a8481105a 0x1bd437d88270eca 0x1fec165849d0de6)))))) (q (q (q (q (q (w 0x2e945d1449d8ffa 0x218c307466f8596 0x2ea441688088d07 0x209c34184750902) (w 0x109c3fc866f0de6 0x1fec05e87fd093a 0x2e641b78b9f0596 0x5c4028b77104a)) (q (w 0x11f420d8038802f 0x2ddc5cf87fb002e 0xe6108860c802f 0x1e1a00bc0170fcd) (w 0x65c4b9436f832e 0x5e00b87f6893b 0x19be3c388550c1d 0x23a4501885f1505))) (q (q (w 0x244a341c57b0a02 0x29ac3064687884e 0x5e0498016904b 0x20b644d835b174d) (w 0x19d2426c13d1071 0x161c38e87970782 0xaf418843c19122 0xebc2b94891827a)) (q (w 0x140c1a98a868ae7 0x5c3ff44218842 0xa6c1658682802f 0x92c2a088ca8d07) (w 0xae418848ad8536 0x2d4400b48cb827a 0xc5403684a6802f 0x12045b74145828a)))) (q (q (q (w 0x1ff415d810a9227 0x1fb24b9c80d0fda 0x29541f7498f830a 0x1eec4ddc76f0e72) (w 0x295608c84969407 0x203a541c54f1075 0x1b443754017802e 0x1bae2408a6a8da3)) (q (w 0x942543c33707ed 0xfa417d415d82ba 0xc42d80a684a3 0x183a053c4290d4a) (w 0x1cca352c60d0dd6 0xf3401386618cc2 0x34403489b106da 0x9e21483f7094e))) (q (q (w 0x2d722dec5770b79 0x1bae33a803f0e66 0x41a56bc0170fa9 0x279c00783a1047a) (w 0xfdc18b831113e2 0x1a7440e86f701f2 0x27c6150868d0d1e 0xfda57cc2270b3d)) (q (w 0x2a7a58dc7730cae 0x144c4b84b238cb6 0x2dbe4bc87ec96bb 0x50c1508315047a) (w 0x8f45224b9f95ae 0x1c9c2c18658974b 0x160e1e6872d0e56 0x27d42d089b10076))))) (q (q (q (q (w 0x1a3c54f86f5103a 0x129c48986f310c6 0x2e7c37b84290286 0x26ea396cad70542) (w 0x20221cdc39b073a 0x2d74404439d9162 0x18345bd85771163 0x1da25aec47d0ffa)) (q (w 0x2c8e56b872d1646 0x20125aecb5d10f5 0x10a45ae8bad150e 0x2c8c3fc8ad70286) (w 0x207418a823d0492 0x1da43b0886308d2 0x50c150872d0ebe 0x2012396c7e715ae))) (q (q (w 0x23440b4b238312 0x116a396c72d16bb 0x1fc63f88b9f8bc2 0x218c25383c90d49) (w 0x1d9440a89f50de6 0xc5421481430df6 0x1f9a5d3c2450286 0x2ec60468baf902e)) (q (w 0x1fc43f68ba70542 0x2b5c396863d1016 0x1cb61b685828c7b 0xdaa3f8c1850fcd) (w 0x18f43ee8ad71356 0x1a44d8872c974f 0x3444fa8913094e 0x2074347876507ee)))) (q (q (q (w 0x2e9c37a86f70df6 0x168456b81430852 0x1cac11b86588e5b 0x26c41b683cd004e) (w 0x244c2538145001a 0x1d9418a80d107ee 0x1f34234865b103a 0x168439687cf0f8e)) (q (w 0x3656b81430852 0x50c18a824b0fe1 0x18340348a6a804f 0x27d448984a7102a) (w 0x1bec347876501a2 0x50c21480270dee 0x3440587ed15ae 0x1a1c125865c804f))) (q (q (w 0x3441fb8913028a 0x20743b2831514b2 0x1f1c3e684690cb6 0x3440580270f9e) (w 0x3656b81430852 0xdc1b686a50b05 0x27d448984a70742 0x1d9407c83f701a2)) (q (w 0x218c34e881d0d1e 0x1bcc37a86f70df6 0x10a400682b91196 0x18f43ee8ad70286) (w 0x1041cd869e801b 0x2b641af83630b06 0x219448984a708ea 0x90c12282b913ea))))))) (q (q (q (q (q (q (w 0xe845bd887a804f 0x1a8440e80f907ee 0x90c01387690ec2 0xdc5bd40278572) (w 0x3e41fb88650742 0x1bec34e881d0eca 0xae401383130dea 0x19b433d8642804f)) (q (w 0x90c01e81fb0b9e 0x3e41f88913046a 0x1a8440e87650626 0x1f1c3e687cb08d2) (w 0x202426080270f9e 0x1ff4488818f0356 0x62415c88051652 0x61440b87ed00fe))) (q (q (w 0xa7415087ef0fce 0x10a431e87dd001a 0xdaa006cad70286 0x3600680278592) (w 0x2762034c00b0085 0x25e43ef41459472 0xf0c435436d8fae 0x3600687fe8b07)) (q (w 0x33231ecaed0629 0x1a7e49c865d932e 0xed44b2822702f1 0x1d3435a417992d2) (w 0x20e44064227890e 0x20f21dac14312fe 0xed4352c80d0576 0xed600b800d0faa)))) (q (q (q (w 0xe6e2a6839b1265 0xcc437dca030be9 0x21d41e6853b0e5b 0x1ccc4fa84a70736) (w 0x1a14053439b8cea 0x269453788cd0236 0x1bd434687610e72 0xaf42fc8a790f76)) (q (w 0xb3c165897f101a 0x1f9c0a18429059a 0x46e43885f8814f 0x50c11e880d0576) (w 0xed43ea80a70fce 0x1f52053c017001a 0x20121dac98f0d4a 0x2d440b46858a36))) (q (q (w 0x1fbc4b986a5852a 0xb04165898f03f2 0x5c00680a7076a 0xed63f887ec814f) (w 0x17023a6cad70542 0x90c1dd839b0d0a 0x129c2bb8231046a 0x11a43b2860d0626)) (q (w 0x1ed43e087bf10c6 0x9c42fc84811016 0x20343f382bb10f6 0x2b5c21481430542) (w 0x1ff21cdc63b0e9a 0x1f9c060863b8d4a 0xb2c3ea82a10fde 0x5c053839b0582))))) (q (q (q (q (w 0x2d4208400d801a 0x8341088a74802f 0x6140be87d8814f 0x30615d82bd06da) (w 0x3630283010019 0x1f72106c5151011 0xa843ea421192ee 0xe6e00687fe86db)) (q (w 0x218c3c387490c19 0x4fc3364685904e 0x1d365d187d48e93 0x1da626084fd09a5) (w 0x77414a809101d9 0x153c3e086d30402 0x1fd442b88051132 0x22c18183070592))) (q (q (w 0x2e3c3ea874d0582 0x1f2e2a28802860f 0xb243ebcb370fe9 0x15ec51a4307860e) (w 0x13ec53647d98a92 0x258c20e8b348fbf 0x293430647f187ca 0x1ed410b88631272)) (q (w 0xf9420e8b3090cb 0x22bc18589b890d7 0x21c615e85f88617 0xc2a465c2bb1591) (w 0x2dda185c4f90a82 0x1f1c419891390e2 0x10d44b3496591d2 0x20142608ad492d3)))) (q (q (q (w 0x25ce48987bb0ede 0x259c14b835111e5 0x130426948f3815e 0x265e09c8b1892f3) (w 0x25e44cb854d12c5 0x23cc3fe8b77057a 0x16043f387f9087a 0x183c3068ac508ea)) (q (w 0x1ddc43184690ede 0xe6c3da87c10f76 0x20144b989130982 0x23cc27e87e691e7) (w 0x265c3f848f3900a 0x25a43fe8b77057a 0x2b1423a85810fce 0x11a439c860f0c1a))) (q (q (w 0x1ed43e087bb10c6 0xd7c18387d50736 0x1f5448984dd06c6 0x104195867e8fe3) (w 0xd844b183810aa6 0x1ccc1e88b8b0ffa 0x8f418981030cea 0x1fe41ed843d0936)) (q (w 0x183c23a839b1016 0x16045bb82bd132e 0x218c234860d158a 0x13743da87c10f7e) (w 0x1fe428c818b0fda 0x1fc43f389131016 0xc1c3ea88f312ca 0x19fe28187e687a3)))))) (q (q (q (q (q (w 0xf463ea8b5107a1 0x1ff41a981bf1241 0x259a0dfc419086a 0x6fc44a87fd139a) (w 0x1dcc3bb88630e2e 0x130419884d50ed6 0xd8c1af839b100a 0x22143f3867f09ba)) (q (w 0x1f520dfc7d5060e 0x6fe0df867f96a2 0x12d23f8c2430625 0x229244ac6311036) (w 0x11a418981271036 0x225423a860f0f9e 0x1f2c405863107b6 0xae421e880509fa))) (q (q (w 0x1f9c11e80910fba 0x1fe44428ba10fda 0x1fc244ac80d16a2 0x22523f8c2b90272) (w 0xc1c1cd83d1037e 0x28ac58a41bf8faa 0x26721e8c3310a82 0x13d244acac30a9e)) (q (w 0x221c0d787351292 0x1ff41ae841d16da 0x20244028b8506c6 0x2e2440448a5910a) (w 0x120c242879291e7 0xdc307860d0402 0x2c2c43186d30082 0x1ed43e0854f047a)))) (q (q (q (w 0x5fc15e88710fda 0x1ff44028b6d0fba 0xc1c3ea87e70122 0x244e5c288088f27) (w 0x1e4e3ea81bf0f26 0xf4322827b054d 0xc4c1018b7301e6 0xae423486ed0da6)) (q (w 0x12f430084b684f7 0x9ec3e7860e8c03 0x202c2a2860108ea 0x8b427a89ef06fa) (w 0x17943fa82fd0412 0x2a740d780ad01a6 0x2db43ee8b6902e2 0x181418080910116))) (q (q (w 0x8f45d087ed087a 0x1fe44068ba10fda 0xe6c40487e7100a 0x6fc3c98913114a) (w 0x1f5444283070faa 0x2b63ea81bf11e6 0x2e6a0dfc2451111 0x2b605682098602)) (q (w 0x153c3dd876f1105 0x19fc056427b9586 0xbf654983f4815b 0x6141e882bb0fd9) (w 0xef4535437d8a0a 0x16bc0708109078e 0x218c3578a950c1e 0x26dc37986f90dca))))) (q (q (q (q (w 0x180640d88a687a3 0x1f9c406837d1009 0x1f9c0c480ad0542 0x22ba1bec0ad0542) (w 0xc0e27c830b0606 0x20240d58b491335 0x1f9c402856d0606 0x203414e87ef0542)) (q (w 0xdf43fc85a1017a 0x6243f34303815a 0xc0c1bec2a10617 0x69456e4303815a) (w 0xa843f382c1052a 0x25e23c9c29d0fde 0x4240cf481b8a9e 0x1fc407c80f70082))) (q (q (w 0x1f043508469026a 0x2b0c3da8863158a 0x67c5ae87dc833f 0x183c239881b09be) (w 0x1f9c14e87930c1a 0x1eec3b787390542 0x203456187b510c6 0x205a0cfc7ed015a)) (q (w 0xb043078475002e 0x106420f87fd0d4a 0x2b0c3da8863033e 0x203414e87ef0fda) (w 0x61405682a10fce 0xa843f3880d0182 0x3064028809015a 0x1ff4561841f10c9)))) (q (q (q (w 0x2ebc0c289110fda 0xa4c14b82c10132 0x201406085150356 0xa743f782a10fce) (w 0x2b4181880b101a 0x2b415087e70312 0xa5c04288168183 0xc0e3188600833f)) (q (w 0x13e440144df9016 0x91440285450c03 0x1f9c0c287ed0312 0x6ac0cf47938542) (w 0x1e4c3f8c809033f 0x1f9c14e87ef1016 0x167a056c0ad0542 0x155e2e085c30aae))) (q (q (w 0xe6c06083030159 0x3061258984815b 0x21643c9c83510e1 0xaec599481b857a) (w 0x1f2e28087ca90b3 0x20e2432c4c11641 0x1a4c0654839826a 0x7c01189ce8d27)) (q (w 0x248601181d0915f 0x15042fa8aef0f81 0x30c4d888ae9293 0x22bc02381d0915f) (w 0xb2c28389dd124a 0x1ce436082cf059a 0xc5c4f387bb0ede 0x92c2fb87c108d2)))))))) (q (q (q (q (q (q (q (w 0x51433640478a82 0xc544eb812d027e 0x1f0441384690d82 0x14c35a81a30f6a) (w 0x4b409f88af03a2 0x1abc18a89dd0b5e 0x11a436087390ede 0x126c3e087bb0f7a)) (q (w 0x141c12580ad0736 0x5164db857f0bea 0x5ce15281730341 0x68e09a89f11435) (w 0x24242a1854512d9 0xa9c3078191088e 0x26c3c388f1054a 0x1b94431876d0d5e))) (q (q (w 0x1bcc37a86f9104e 0x9cc12580ad061e 0x1ad635d81d28137 0x1a4e09a869310e1) (w 0x3320d1c42b0345 0x258c20249658d1a 0x25a642a88b6880b 0x248c14182750341)) (q (w 0x1ed432a88270d66 0x201c56180a70486 0x2062053c0a30596 0x142c1e8864b0a96) (w 0x218c30685790dea 0x23ac4d542438de6 0x19841e542759436 0x16bc01e839f004a)))) (q (q (q (w 0x1abc3cf820303a6 0x1bdc37c86cd0d76 0x141c2a287210dea 0x1af21cfc23d0592) (w 0x221a1e8c8e910be 0x4b43a4454b883a 0x29c096883a8cc3 0x4d431e40a78a9e)) (q (w 0x1af64b486b08d67 0x1f9c2a0824b1005 0x202c26e87e1100a 0x21645d646cd901a) (w 0x202c3f3857b0a02 0x2522366c80d0d9a 0xc3c1608293031e 0x17dc3f787c108d2))) (q (q (w 0x1be6283824b115a 0x1c8615d82bd12fd 0x2b4402856d0df2 0xa5405488568df3) (w 0x1d2616082cb0fde 0x20cc43888cb12fd 0x1c84056830f0dea 0x92c37c87d50e92)) (q (w 0xaec4bf46f98fce 0x141c0a2881b008e 0xe6c24d88050ada 0x74a023c24b015a) (w 0x1f043608a19115e 0x269a0a2c7bb0e72 0x1eb41f387fd083e 0x16b42bb860914d6))))) (q (q (q (q (w 0x16b628584f70796 0xe643d6c5ed072d 0x19d439981450b5a 0x11a435789e7062e) (w 0x17bc3da87c10f7a 0x25fc15d88cb0a92 0xb2416682cf0fea 0x516404881b0496)) (q (w 0x2eb2167cb9512fd 0xb3c37a88331196 0x2b41cd849b028a 0x19cc06742cf9036) (w 0x1b3416780468b5b 0x203440587e70df2 0x263a167c67f008f 0x2ddc3ea4673848a))) (q (q (w 0x91446d88ca8d9b 0x19cc18b46f98576 0xaf443887c108d2 0x2afc59147e1826a) (w 0x245c404897f0576 0xb0405687ef0fc2 0xb3e16780470596 0xb3c37c898f008d)) (q (w 0x93c18a4047815a 0x11c405424f827e 0xb3e51c8286808f 0xdac023c0471019) (w 0x2dc02d47e18592 0x200e0078044816f 0xfd241dc5e5008d 0x8940bd48598b96)))) (q (q (q (w 0x8962ec886a82f7 0x25d23efc5d90fbd 0x17545b8485f8ba6 0x127627e849c90d7) (w 0x1a23e1c2c90f85 0xb54337405f80be 0x19be16d874e80d3 0x13a2210c5d90841)) (q (w 0x177457944e98ba6 0x221e2eb8ba88e9f 0x22b61d383a90c05 0x21aa457c63311a9) (w 0x176c24e486b8836 0x1a62eb8068893b 0x1f2a465c431168d 0xe7c40248d58482))) (q (q (w 0x126c4528ba3110a 0x1f8406087d50736 0x168441d87f5055e 0x1e42060c7e7015a) (w 0x3023c8c0f11742 0x1f841878245131e 0x1f5441d8791015a 0x1ac447947918b42)) (q (w 0x1e4437988630fea 0x1f542d0883b0182 0x19fc3f340c18d9a 0x1e462d0883a8cff) (w 0xbf619b854305f9 0xa1a340c3e70d01 0x209c08481051176 0x218c497483b90c6)))))) (q (q (q (q (q (w 0xffc4f58644914b 0x221c0f687fd0d8a 0x26c3fc839f087a 0x19bc3ea839b0936) (w 0x64437a86831012 0x209c45b80810f0e 0x1b941528527054e 0x183406087ef04e6)) (q (w 0x1bcc431860f08ea 0xabc056824b061e 0x16843f087910fea 0x258c19c83f68137) (w 0x49402d805d0cce 0x2cec11783ff108a 0x16840fc824304da 0x1bd440e81b704e6))) (q (q (w 0x12404c8191031e 0x18342bb860f08ea 0x20145d686f310c6 0x124283809a8093) (w 0x181418082f90736 0x1e1c33786830faa 0x77441388b70102 0x38406d82a50a4e)) (q (w 0x183413986e5054e 0x92c18786f310c6 0x16843f082af015a 0x3043f787910fea) (w 0x5cc3c340498cfe 0x124366409b84e6 0x30648989bc8093 0x4f4189886f0d0d)))) (q (q (q (w 0x3043f74173855e 0x175c2e986050183 0x1d02024c7d50092 0x25fc0a285490576) (w 0x206c150824b0ba6 0x1242d08047101a 0x51437c897e828b 0x124406881b0542)) (q (w 0x8be0c5856c828b 0x90e0d58911102d 0x20240a2826d8fce 0x11c2e98605137a) (w 0x11c2eb87ef0b42 0x5162f280478b42 0x1fd217ccb030fd9 0x2a9a19cc2c9028a))) (q (q (w 0x1f7418a8467024e 0x261c3e782af08d2 0x20240a287f50d62 0x11c2f980bd07da) (w 0xe6c02482a10496 0xe8407c439f8672 0x27242418a6b07ee 0x2074347860f0c1a)) (q (w 0x1bdc05088630d3a 0xabc31e86f30dea 0xa841258135121a 0x1bd21ffc049083e) (w 0x2a9c09383150c52 0xf941ff87dd08ce 0x2f41f687fd083e 0xa8412580470be6))))) (q (q (q (q (w 0xffe3fa839b0092 0x10cc30784750819 0x1bcc3fc886306b6 0x124150890d04ea) (w 0x5141ff87f50736 0x13d221ec339073e 0x23ec3fc462986b6 0x1834314c5770c52)) (q (w 0x1bcc37b88630d1e 0x49c0a883150362 0x10f43ee8467154e 0xfb41cf814507fe) (w 0x92c02385f3017a 0xce41cd80490542 0x20145a182f8873f 0x1db42198a1510ae))) (q (q (w 0x243413a86f50ff2 0x17943fa82a10fba 0x26f42e988090672 0xe7c3028049008e) (w 0x12bc00b8b0284eb 0x2cea1ffcb3f0966 0xffc3f68b4311f6 0x1bd437b876d0d1e)) (q (w 0x49c0a883150362 0x179413a8467154e 0x11c2f980bd07da 0x175402482a10496) (w 0x174c4048605137a 0x265213ac339073e 0x218437a83ff903a 0x171c19c82750ffe)))) (q (q (q (w 0x9d61258049073e 0x2a9c45b81271051 0x1f7423381450fea 0xfb420f80a30d66) (w 0x92c02385f3017a 0x1fbc16580490542 0x10cc416433984ea 0x218c3478a1b0ff2)) (q (w 0xc5437986f7104e 0x124150824b026a 0xe7e34188090596 0x1e1c306818f0c51) (w 0x1bdc41388630d1e 0x2a9c09383150de6 0x1f7423385e50fea 0x202419c87fd073e))) (q (q (w 0xfb43f782cb0d06 0x92c02385f3017a 0xce613a80490542 0xce41cfc5d70fdd) (w 0xe7c1cd433984ea 0x2c8a13ac2750672 0x15ec3088401023a 0xce447688088673)) (q (w 0xc54379877710c6 0x91409a82b90d66 0x1f9c01381850fda 0x12420f804704ea) (w 0x5c219835e8673 0x184423a881715b2 0x218c0cf88090af6 0xce418a87fd0de6))))))) (q (q (q (q (q (q (w 0x1fb412280ad0736 0x1f7409a8027030a 0x11c13a87e716ba 0x174c3f840278092) (w 0x9e13a87e7004e 0x20240a286bd0fe9 0x1243fe80a3053a 0x242219cc0270fde)) (q (w 0x209424f88050a86 0x93c408893b030e 0x1c6437987c91272 0x1b7424184850eda) (w 0x285c36d86e1104e 0x17943fa8273116e 0x107c051833909ba 0x1f9c02385a10ffa))) (q (q (w 0xb2c024829d04ea 0x11e01387ef0bae 0xc520c3c2cb11d1 0x61c3f7424f8ce6) (w 0x11a41274187804e 0x9d43f381870f9e 0x20243f782cb053a 0x61e0248135004e)) (q (w 0x61c127cbb10fb9 0x89c04d418784ea 0xa9c49d860f01c2 0x209c372886313aa) (w 0x9cc48682af0de6 0xa7413a81450fea 0xe6c24d82cb0092 0xfec01387ef0bae)))) (q (q (q (w 0x93c0c384dd008e 0x204580402784ea 0x23fc4de4049820a 0xb043028b8f0faa) (w 0x51615e8a688137 0x13dc28c8b7d09c5 0x89e4ab8380830f 0x10743fc83db030e)) (q (w 0x18240a2841907fa 0xf94013880b0736 0x1eec39c87b50eee 0x1464113414590e2) (w 0x29a43fc841907b6 0x2e0c0a28805044a 0x20241b08b510fce 0xf94013880b0736))) (q (q (w 0xb045d188ff0ffa 0x1ce43da8217057a 0x203443887bb0ede 0xb2c3f787d50bca) (w 0x920a2c2c90fea 0x1e7c01e81c915fe 0x153c585818f01aa 0x201414989a5047a)) (q (w 0x51448b87490fce 0x1f0423486d30d82 0x179440682bd10e2 0x1fbc5d188ff0ffa) (w 0xb243fa87d50596 0xc1c3ea8b770582 0x2e743f3409b8136 0x2ddc4388b510f82))))) (q (q (q (q (w 0x26c3ea80ad1746 0x26c181880c8137 0x26e013880b0736 0x2eba0a2c54d09a1) (w 0x3043ea41878116 0x181404d85d30bae 0x30627e88648137 0x26e04d8b790fa9)) (q (w 0x238a113c23d100d 0xfe213ac4c10ba2 0xabe2f685ef0692 0x22183c60909c5) (w 0x13fc271433996ca 0x114c5b343498af6 0xaec2a789fc873f 0xaec54143fd8542))) (q (q (w 0x10f632d80c68803 0x2a7a242c23d1041 0x15a42e1449f8d1e 0x138e2eb86848967) (w 0xf3a27fc89512fd 0x25fa1e7c6590e56 0x29c45224543826a 0xa8418485431586)) (q (w 0x13fa184c09b0046 0x142404d83310346 0x5fc55b44ff8e42 0x12142e8c7ed0a87) (w 0x1c8427f87fb0612 0x201428482a1101a 0x1fe404d87e70046 0x13fc2a187fa8613)))) (q (q (q (w 0xc2411387ed0ff2 0x2014406809b0542 0x20e44bf43098fce 0x100a113c227090b) (w 0x2b0c3da8777060e 0x10941a981850fda 0x13ec26085d30136 0x18ec16089171012)) (q (w 0xc1e40687f90582 0x2bac40481ab1335 0x153c56187bb0ede 0x26c05e81850fda) (w 0x1212201c80d0ff2 0x20242e9827b015a 0x2eba13dc09b0486 0x13fe3fd8485811e))) (q (q (w 0x1fe4183840304f6 0xc2440281b7101a 0x1dbc2a78aea84f7 0x121a183cac30f76) (w 0xc1c0538587071a 0x183c30687950eae 0x8d443180530ce2 0x201c3da812d027e)) (q (w 0xaec56184010df2 0x175c165809b053a 0x126c4068805131e 0xc2413d87ef036e) (w 0x2543ee40a78ff2 0x2022201c135060f 0x2b42e989bd0486 0x23c40b42438c0a)))))) (q (q (q (q (q (w 0x1bda314c7fb0c23 0x21344bf463d893e 0x1a0e04a87fa8ce7 0x10044c746858fba) (w 0xc2413d87ef053a 0x201405387ff0286 0x24c2053c80d0136 0x267c3ee427b87ce)) (q (w 0x29c39081a30613 0x26c3fd880d0fce 0x4d43c541a38ff2 0x1ff421280230542) (w 0x1a1e11e87f90136 0xaba0c0c08f0301 0x17b41cf42af885e 0x2543ee8687055e))) (q (q (w 0x6043f6880d0e42 0x18f453e42af814e 0x8f415782bb0ffe 0xa8440681810fda) (w 0x68c05387f90136 0x14fc39241818fce 0x20dc4d941a38aa6 0x1fd43f382a10562)) (q (w 0x2eb404d880d0302 0x60c55b4181814e 0x29c0c48180855f 0x68c24388a2814f) (w 0x8d433886750eae 0xc44187812d027e 0x137c1cd4181907a 0xe7e05387fb004e)))) (q (q (q (w 0x74231ec5e5014d 0x218c35d860d1726 0xc52343c6f30dee 0xf4440486870806) (w 0x1ff440585210496 0x26c01182a106ba 0x20143fc87e70a12 0xb2430289bd073e)) (q (w 0x29c181863d0fea 0x127c3b184a4862b 0x50c23e87f9084a 0x1ffc3fe87e70136) (w 0x11c3144315862a 0x29c18a83031016 0x1ffc0068628873f 0xc5430289bd073e))) (q (q (w 0xc541be809a862b 0x1ff421288f886fb 0xc4437b868f0ff2 0xb2404d813506fa) (w 0x1fec242863d0fea 0x18f43fa82ad008e 0xc1c05383031016 0xc0c40580470ff6)) (q (w 0x11e18a8bad014e 0x1ffc00687c30d09 0x18144de87fd008e 0x361be863d0fea) (w 0x175c404819f0fdd 0xa8424240478ba6 0xcac2a284d8833f 0x1db43fc88050a0a))))) (q (w 0x26c0cf890d0dea 0xfe42f287f50592 0x10bc04a87dd08be 0xc0c40580270ff6) (w 0x156c00d014e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224852409729028),(6,117661166985281),(8,1950096022852141061),(11,999917878961954963),(19,69826572361793),(26,66498742336053757865033852),(28,14093884494342120677423),(29,84628386437721898168295441),(31,38387305919409498479771664),(33,22971287808256118655918084),(35,11342438519),(36,3173083200348500451344),(41,222654191878160),(47,2804112281281264459785),(52,4685896365526550503462),(55,126940162754778232313184264),(58,11275608201),(59,1044950023857815697),(60,12819243169),(65,15975249690491451785235),(68,132506520756425),(77,8523358232),(83,138551887913025),(86,572022029566877753),(91,968374536876777616),(92,65289927250954462520598674),(96,4612149944718706712617),(106,3252489),(107,119308287082633),(115,13208332683067693391913),(118,7010605014608906477714),(119,1004422576154566802),(127,1585320401054195735),(129,1720444884563009567),(131,47189135469492971549588135464975597572),(133,4686035998007800537148),(135,119696643086573726415069216),(136,130869688240410236721250326),(141,4611978785392274309152),(142,13208440776058035019846),(143,12282282143),(162,107599010100150317097787460),(163,19344510362924130330935312),(164,402911604345648235855822991653678874894364),(165,29016581061176261829951504),(168,123706736386205),(174,33851730937318615227285520),(182,1008911880453062808),(183,140754468872405),(185,2292152471272627305893065981820957),(186,15237451985138181521443),(188,5192893616969020610720845159334061),(189,100067035119783),(192,3568292115978876520712897104002474029084942361),(195,1253416),(207,117102350901273),(209,1837537374759501869),(210,104465886945443),(223,111225344864159682825560109),(237,4612172460519162789913),(243,222850063218666273810692571149),(244,139103926198300),(245,132507057733676),(251,128655344099495),(260,100066832949305),(262,132506788896870),(263,3726688208735562776580),(264,1327132),(267,3383639),(268,10920972448373055807529),(273,633902075796053851399440351440),(274,12618036868861838139465),(275,37782658398028115436970009),(279,138554572644461),(287,89464347826476211410968584),(289,6752269509139414655033),(295,327708),(296,15237542083521893777427),(297,122105640140007374858846224),(299,132503030833310),(300,106114751733918),(301,132503030800542),(306,1153027618821636241),(310,127008022913064),(311,8855234388183685071007),(312,4612194960923569791008),(314,2393579379407392388913846813081641),(317,562999987106652220),(321,11437260579666835849238),(325,107599010140682712871411717),(342,8412728717487400034349),(343,1876181),(359,973114566983039885194119266308),(370,106115691405456),(380,1196076),(381,1860051523867394098),(382,107606942240636058320150605),(385,16980517089),(387,1744924),(388,1875996),(389,1876008),(412,1044962120432017554),(420,886403455877045606088843010118),(421,76473450461726245536760008),(422,8412706208291128705224),(428,3763523139640452431888),(434,594266531899166822252015181909),(437,2072634),(438,83567246254121),(439,93696436957031684236566569),(447,1062976521022054601),(451,70126110225840184923570312),(455,222658218901580),(461,1008876143438897217),(462,999917328266346598),(465,15495751454661412421644),(474,360488),(480,274854729019146898384798203934),(487,33853465088905123471802384),(510,37782658542144952042070041),(511,1878054376632369177),(512,314474552636884614641212563488),(513,117102350704665),(514,465527381835863706676182555875416408768528),(522,8523395679932774949014),(528,7261949420227588158694346490978342),(542,15975132587005468393480),(548,1860038329258098714),(556,139102718173385),(557,139103926198429),(564,3547457),(567,1135030266232471708),(568,9298154428528259072029),(569,186923084349525),(571,32040113316027771239383056),(575,115154538146259426014183446),(578,1744936),(590,13208364209366676987945),(593,12987512183940648140832),(601,77380144830929271703077037),(611,3800475185030400983044),(623,16980385904),(625,1022608598670229508854118809655),(628,38387564205356125449076774),(639,688168),(660,15237506060223909740586),(664,131403183644834),(666,1603343596932366437),(670,1603340298196131885),(673,1745069),(677,1531279404482338889),(683,5192925808548235067940539735605422),(685,139104127590618),(686,130307497607341),(687,1139543212379906244),(691,1040437629076840592),(694,138554573095021),(697,8855504637150434468012),(705,34155881083312061513179161),(721,126941897095542867908812885),(723,111225861386506744800010320),(726,5679545161548999289758971408359432),(734,8892393620597372223599),(740,2793769),(744,1744940),(767,1720480069539774574),(768,4685981960860659916848),(776,1745065),(786,1153054008711504032),(788,1384532),(797,104465886945366),(800,37782916652444047859122208),(801,216056316706820),(802,218255339962372),(803,47189135462065029008588937867175264260),(804,220459195646028),(805,126033652970105136648265733),(806,164384102629452),(807,1932081624342659077),(808,1896052827323695109),(809,3481897),(810,217706389553168),(811,3514709),(812,213858098855952),(813,3547417),(814,12654862782119964491784),(815,84628054391824972708519944),(816,1765446791144415257),(818,3219725),(819,16624242828372074685399044),(820,3350797),(821,1062181872851422762905601449992),(822,215507366297616),(823,38387563989156953713926185),(824,220455168622608),(825,4612122903329531953196),(826,224853215133712),(827,15237393441090730926099),(828,15385025937727857934371),(829,15680173842907210760227),(830,15532599890317534347299),(831,327704),(832,1932095923296051226),(833,1286228),(834,688156),(836,3350807),(839,3449113),(840,140754468700204),(841,37782178782678898641674262),(842,1711436585461653564),(843,3219739),(844,812119194395164532798566768648),(846,3416349),(847,2393542236975084175347634990661640),(848,3547421),(849,15938482335024872701994),(850,118210252169385),(852,1896080320886358066),(853,257518127675706450706294145032),(854,3481959),(855,3481969),(858,15532626915214236131336),(861,3449129),(864,3547433),(865,3219755),(868,3350827),(872,2580781),(873,3547437),(874,5192928280801425499390009832562857),(875,14093884494345341984823),(876,314463368523486144181328592904),(878,3449143),(881,3547447),(882,3383611),(883,3416379),(885,479138676391006790312927478226269904289808),(886,3547451),(887,3350847),(888,12617996332616766644249),(893,4612172462718387396676),(894,3481957),(895,3187015),(896,3252549),(898,2875661),(900,3252551),(901,3285319),(902,2679079),(904,1139543211641413805),(906,3449161),(907,3514697),(909,33853834064321745101848592),(910,33854018603831622046941230),(911,217710416576588),(912,8389140541),(913,3187055),(915,216061149134924),(916,3252585),(918,4612172462718387396681),(920,3318097),(923,217903139613466042903239507976),(924,3449173),(926,8191210140627843072027),(930,3449175),(931,3800421132487614603289),(934,360472),(935,242662544862056434120058617881),(936,106114550341785),(940,72845197015620544632070284),(941,7121285486199130292377),(942,192967377928208),(946,3514721),(947,77077913394053208400593041),(948,1603340847884836905),(950,3416421),(951,3449189),(952,3121509),(955,3383655),(957,3449191),(958,10478313637151122890778),(962,186922882998291),(963,11437553315291949621286),(964,118790096367881736891875413),(969,176480005398557),(975,90673421238057828771667985),(976,89464347826474012186451973),(979,31133566493744192247332914),(980,10957874945921974403120),(981,111225344855152482161369129),(982,14631403707),(983,93998336303003415255498774),(984,1531272257522442245),(985,38387564200851425303306281),(987,309517654397539374763851620377),(988,16624242828369326241873924),(993,38386973832963681618952221),(994,15237474508084322025507),(997,38387564200851424833544233),(1000,146090526637718666236546646020),(1003,1015866),(1004,314474553079782138634568073261),(1005,2576083919175749546769181778845718),(1007,3800484190580992712742),(1009,131957435883694),(1010,11437427216151650689062),(1012,170979964395602),(1013,107606942218118060183322709),(1017,7896044164967907401751),(1024,127006345191587),(1025,9887797135016103903245),(1027,37782658398028115437027373),(1033,1031445275444158665),(1034,12987016787981637361696),(1035,1384594),(1036,3911115109376611991556),(1037,4612194960922160373785),(1038,3416405),(1039,703167775667238447381385289744),(1041,125355869667475),(1043,3383607),(1045,170979897286681),(1047,4058770141607484645417),(1048,77380144799411771899379857),(1049,3416445),(1050,3121473),(1051,21542969404),(1052,4611978786491785781273),(1053,1022576860198207726905341501467),(1054,37782510824075526029115417),(1055,767561209928672056132652630020),(1056,7261870194180952373614738944606230),(1057,118210252169363),(1059,3121467),(1060,4612217497064990801970),(1061,2433305),(1062,4612122903329531953181),(1063,886400735498763035597200613417),(1064,3137879),(1065,7748194939520982107760326575636496),(1066,3137847),(1067,1876114),(1068,186923621195844),(1069,12987079838376420630560),(1070,100065961246871),(1071,108203546837467422882455593),(1073,3383679),(1075,3137905),(1076,3121521),(1077,12618144956902162473030),(1078,4612122919274195419168),(1080,208915598417949),(1081,1040449173949014168),(1082,3911115109377417396240),(1083,14093884494344268242999),(1084,2109625633168282999515621548695590),(1085,38387748641266718558634016),(1086,77380144857964063808299177),(1087,119310501748822),(1088,119310501748832),(1089,13134568225872584286281),(1090,1876121),(1092,111225344864159682825420845),(1093,37782916652441848298971168),(1094,34155881083312061513310249),(1095,4612172440175714344972),(1096,96718677692073663508447261),(1097,84628386370167903757770777),(1099,12986944725439259844633),(1100,1711436584656011309),(1101,1040450275608436886),(1102,2679063),(1103,140200014766233),(1104,106115422937238),(1106,15237582626915535536175),(1107,140754468872412),(1108,2072780),(1109,1720444883154165822),(1110,140754468610253),(1111,1139543212447015105),(1112,1085498366510047334),(1113,186923084324932),(1114,1062977070777934025),(1115,11437553315291949621270),(1116,3121493),(1117,1720444882952634419),(1118,103367511432038939215175702),(1119,111225344855152483302383633),(1120,25993897523213369436422148),(1121,131403519107230),(1122,132504104607902),(1123,990910679573176521),(1124,20871880764),(1125,8892371096552391483593),(1126,84628054252205136379322373),(1127,1085496718383702214),(1128,1139536614571835605),(1129,97318457319582),(1130,4685981958111746170921),(1131,89464311009555305910837273),(1132,32644797613768524266078249),(1134,37782916652443498103365680),(1135,38388006945223344514359351),(1136,37783101119884235198881837),(1137,93695551328666912121307177),(1138,1040457422434017446),(1139,118209782268057),(1140,1720444884228038718),(1141,2629913),(1143,3514649),(1144,93696104717478324525719593),(1146,77380144848956864553558185),(1147,990878239079800859),(1149,84627943648310134728556569),(1150,693275741587213894793495289881),(1151,118210252169369),(1152,1531279405153427529),(1153,309516445619293715474005065773),(1154,107606942200102011533959173),(1155,13134590744420611301421),(1156,13134590746619500208201),(1157,2924841),(1159,2072702),(1160,118209782268051),(1161,118209782161510),(1162,126456119492755),(1163,127006345191593),(1164,185270796533776),(1165,12987016787980630360089),(1166,14056905430107817787460),(1167,106114751766686),(1168,732891938021731965830582026265),(1169,93694961032856553415655449),(1170,37783101313563759798091824),(1171,4612082381929344098333),(1172,4612172455571360464956),(1173,16624427273292065200537604),(1174,4612172464368527048755),(1176,562998337637859388),(1177,28186746988),(1178,1085478022457639057),(1179,111225344855152483302449200),(1180,103367511405016791560798230),(1181,14093884494345543311407),(1182,140200551833744),(1183,633902377990552192321987133609),(1184,93698798140271469724581929),(1185,106115691372688),(1186,8560284664479895593158),(1187,995415928669397190),(1189,1720506462113882230),(1190,9298154425228448768153),(1191,77380144830936419401334960),(1192,104465886994601),(1193,4612172455571494707260),(1194,186922883014741),(1196,1148541614467653782),(1197,633902378027427675967910707373),(1198,1153027619291398207),(1199,9445818464105129156753),(1200,1144019321196298385),(1201,38387305910397901178519568),(1202,15348087416881559027720),(1203,8191327264457341984921),(1205,1148536114761810064),(1207,13134590742770135670829),(1208,1071984270166909129),(1211,1327261),(1212,1603340847951962213),(1213,94902964506261946789896227),(1214,89464679944436779632107545),(1215,360476),(1216,968384427649130519),(1217,61147063951932887628704169165414842398),(1220,38387453479847441721868358),(1221,131403854708903),(1222,1044962120432009384),(1223,1384492),(1224,9372026982013452738758),(1225,116559172567192),(1226,1531277205324840985),(1228,117658348617879),(1229,117660026454168),(1231,1876125),(1232,1878056576460955721),(1233,250093207523047756379608817689),(1234,980545229865356109741195337757),(1235,1022608598670229526448251265106),(1236,14093884494344469569567),(1237,96718751334931471333040153),(1238,141304223744096),(1239,15237582615369187237914),(1240,1531272257522507853),(1242,8191345279406278180960),(1243,314472437459624837383008534576),(1245,15532644954354441953348),(1246,17047404663),(1247,12987016787981636968465),(1248,10330573033781437079569),(1249,1765480877145907216),(1250,1153027620230922289),(1251,84628386433218299480481817),(1252,84628054252205136177995793),(1253,77380144799411771899748512),(1254,1720497661725818942),(1256,500914421643819637894367853433639535886352),(1257,140200686051494),(1258,93696104717478324525588505),(1259,89464347826477860678475781),(1260,6287839149721668752245907385352196),(1261,983013855540413912530955739154),(1262,1603340847951945763),(1263,208915598811213),(1264,140200686051478),(1265,7932969250889076678816),(1266,14093884494345543704638),(1267,11806208974137992618001),(1268,1531273906991308868),(1269,15385052987366256058373),(1270,1071984270166646947),(1271,8892402627246401446051),(1273,1945603423240601668),(1274,12987079838376621965344),(1275,59489889687644719326815724927050891286),(1276,84628054252200738265702408),(1277,208915598368797),(1279,209462871367748),(1280,1783460091014864912),(1282,38387564200828335626313769),(1283,1896074823731028036),(1284,38386973832960382815510553),(1285,10478020882282341179417),(1286,12987016787981435609105),(1287,186922815889433),(1288,563009332955488324),(1289,4612172460519162675225),(1290,8523368657784315240595),(1291,232759024658453856363122933785),(1292,37783101295536165806776361),(1294,881516070650809631075870515241),(1295,69823915659915026832359586),(1296,13134644787616005505069),(1297,1153054008711422112),(1298,4612082381928404574237),(1299,4612140935321771122748),(1300,1720444884026662999),(1301,196271215050812),(1302,1607853793226489901),(1303,4612154448320548798509),(1304,9445818439365110898848),(1305,2892057),(1306,37783101322573159686701104),(1307,10920936402533539455001),(1308,216057726263300),(1309,2941239),(1310,819743653069250706),(1311,7969898772228406386757),(1312,7261360160768445546277880891457540),(1313,176480005750844),(1314,89464237222579010602868744),(1315,107900798693559874546376729),(1316,2810197),(1317,4353854988144777797702),(1319,886400735498763035597200875593),(1320,767547911855336759653988171780),(1321,103370499912668569821437974),(1322,1144037465621479585),(1323,6937351636593147726148268479406105),(1325,103367511432038939215175750),(1326,8707908163812768448712),(1327,125359158362309),(1328,972895730301059224),(1329,96718677547956825762431021),(1330,29319919509904116838572061),(1331,12986944728738331598873),(1332,562998337772101692),(1333,38387564236874176417480720),(1337,973114566983012863045458378756),(1339,12986944728738130296857),(1340,27985420348),(1341,55313042283376089710239792),(1342,96717644530287598515912729),(1343,10330901809199625478152),(1344,229256563884092),(1346,631422266597888873911945658542),(1347,1531279404549447757),(1348,106114550341789),(1349,1085496718383702182),(1350,1085496718316462281),(1351,11437553315291882373142),(1352,108203214755541699262816303),(1354,94902964501753399024525338),(1355,84628386370167903757795353),(1356,139104396091610),(1357,97318457319579),(1358,127005875265686),(1360,1961829263682237775553143334990581817427066336558056579076),(1361,869295345074593936),(1362,8560194582591138570249),(1363,66498742336049359281422377),(1364,4686036006804967432230),(1365,1878069770868719661),(1366,14056815318527750881288),(1367,229254013558809),(1368,13208440776058035019814),(1369,1603343596999467109),(1370,1603350194404778085),(1371,1745058),(1372,15053106174030913511514),(1373,103065279977135281921499158),(1374,4612194984565821710396),(1375,563012082741321788),(1376,14093884482798926389303),(1377,1711436584656052269),(1379,24764194924),(1380,1711436585461317677),(1381,127005875314838),(1382,140200014897321),(1383,37782916823603375633932348),(1384,309519165960682791220285775897),(1385,2924887),(1386,13134550210374361849929),(1388,999917328065290387),(1389,1071984270166532259),(1391,968380035039084688),(1392,1616862092798517310),(1393,84631559629000938728136712),(1394,106115422937254),(1395,999917328065290402),(1396,569519521387187741719314702473),(1399,15975348772983265370150),(1400,1144036915731415198),(1402,563003285574426684),(1403,186923486994517),(1404,1144045712696983723),(1405,2089018),(1406,132507057823962),(1407,562997787881971772),(1408,25993897577256564964868112),(1409,1417362),(1410,27985420396),(1411,693275741697817789794676293649),(1412,1720444884563509295),(1413,4612140914978322751500),(1414,1035949974515941526),(1415,9445818464106941358256),(1416,8707786537483153784989),(1417,141295700803680),(1419,93696104703966974746763283),(1421,196268731834436),(1422,792310943992116007042155880473),(1423,9445746397716005126177),(1426,22885146732),(1427,37783101282029766649200713),(1429,96718677764131256136867865),(1430,421969742230852648525610293257810217140228),(1431,96718234826099057001693225),(1435,1532028),(1436,3006801),(1437,747653619948109896),(1438,109957136162841),(1440,13134590746619500314665),(1441,13134617770966043172905),(1442,128657827537100),(1445,15705145531),(1446,8227810860160101351456),(1447,1148550411701772454),(1448,1384601),(1449,100609542119447),(1450,77380587593335931865243849),(1451,77380661380311127124738249),(1452,633898146455031147735266369681),(1453,1085496168426455241),(1455,15436791927),(1456,118210252169378),(1457,905319193217540233),(1458,1044962120432017571),(1460,127006345191570),(1461,77380144848956864553558161),(1462,1327257),(1463,1286188),(1466,4612122919274195460125),(1467,1253404),(1468,1253460),(1471,846789374619841371450957774870),(1472,7895778489426351136828),(1473,13134644787066249257001),(1475,116554742833239),(1478,125732122559045669837373448),(1480,13134550210374361849861),(1482,96718677547956825762406441),(1483,109958210052137),(1484,105565330546729),(1485,105565331456057),(1487,16980353181),(1489,1253420),(1490,732891031327407791653662302216),(1493,49183545353306575972219338839082270724),(1494,1876012),(1495,1196072),(1496,1286184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478605,get4 s2478605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xab40bfc17f0fd9 0x202c01387fb156e 0x10bc46880a70606 0x202c01387fb08be) (w 0xab6053800d0606 0x37424088bb1529 0x1f9c12187fa8593 0xa74150819f0fde)) (q (w 0x196c47d43158136 0x10b40a1833113e6 0xd21bec7e70ffe 0x215c00b85e514aa) (w 0x157c1a58391075a 0x20243f7837d100a 0x202c2e385d30bae 0x1fec22180270736))) (q (q (w 0x17cc04d80bd0c0a 0xab4053800d0ff2 0x1a3c54b400d862a 0x17943fa89ab0dee) (w 0x50c18a87e70ff2 0x26c05382ad0ffe 0xe6a006c00d060e 0x3415687fb008e)) (q (w 0x3e2006c00d0c22 0x1994401404780c2 0x29e1a1839680c3 0x26c20f87211261) (w 0xab640687fd07ca 0xd6c50a85130671 0x31c0dd84e68673 0x3dc384804906aa)))) (q (q (q (w 0x1a844f38317134a 0x1f043bb84690cb6 0x25fc09a88710f6a 0x26c15084fd0182) (w 0x174c390800d06c6 0x1a943f340498982 0xce440480490183 0xb0416582cd0fde)) (q (w 0x1fec013880b100a 0x126006843307f6 0x26c2e980ad044d 0xb2e19e88b28377) (w 0x20e43ee81bb1761 0xce440485d3015a 0x9c40588050136 0x12400684330ff6))) (q (q (w 0x1fbc14e8226815b 0xb2c51c41bb8136 0xf9c2c384c11092 0x1e5c3068181071a) (w 0x19d443184690e72 0x19843da87c10f76 0x201c11a812d027e 0x9c15d84011132)) (q (w 0x263c2eb809b053a 0x2b43f781bb0fce 0x203415683fb0092 0x842024c7fb100a) (w 0x1ffc214860716ea 0x26f41ad8b650136 0x9c40585130c0a 0x20242eb87ef001a))))) (q (q (q (q (w 0x19ca056c39b0ba6 0x4b604d82a107fa 0x2ec4121884d0fb9 0x175c3f7812d0fce) (w 0x1243ff839b015a 0x1263fd880d100a 0x11a418b823d1759 0x1f7409a88710f82)) (q (w 0xc2c39082a1133e 0x12640680490136 0x2b6024819f0135 0xaec11e8403062d) (w 0x2b4024809b090a 0xaec44c87c108d2 0x201402485d1101a 0x4b644d8808815b))) (q (q (w 0x12605682af0091 0x25da056c8cb1011 0x2024289835b16ca 0x299423a8ae6827f) (w 0x2d9410883030ffe 0x174c404851306b6 0xc0c1cd843f0b8e 0x124006809b017a)) (q (w 0x10643fd80271016 0x202c18180488137 0xce44044181804e 0x67e30285d3137a) (w 0x8f42e1851d0fcd 0x6043fd41bb8462 0x6040cf839a8303 0x1fec013880b001a)))) (q (q (q (w 0xc0c1cd409b8136 0x12404d87ef0bae 0x9e3fd80271016 0x10e422f88c71151) (w 0x3402480270137 0x92c12283b48303 0x89e211885a833f 0x10c43fe87c30fad)) (q (w 0xc5401385f3001a 0x9c00684590092 0xc1c0c087ff0092 0x5dc4cd400d804e) (w 0x6740cd892a804f 0x1ffa024c285050e 0x83c26a409b8136 0x9e44bd418193d2))) (q (q (w 0x270447589e68337 0x90e23a86f0846b 0x29da122c5eb101d 0x41a156ca790ec2) (w 0xfdc033800b0742 0x1a8439c80d101f2 0x21c43e087bb0cb6 0x19e41988708017)) (q (w 0x2e0058793062d 0x842083c00d0489 0xa743f742cb82e2 0xb3639c83f0853b) (w 0x21d2181c2b11251 0x14dc11ac23504f6 0xa8458e43158a8e 0x14dc0a489248673)))))) (q (q (q (q (q (w 0x1fba0a4c7c10d82 0xd2e08387f50586 0xf941bec9270421 0x6943fa86a50ffa) (w 0x69420f863a834b 0x696160834b020e 0xe6e24889591619 0xe7e0a884651061)) (q (w 0xecc0dd801b0089 0x1fe418b80c701f2 0x11a432d86a1096a 0x1a4c3e084190856) (w 0xe7c3ee813513f6 0x2dc02e86590cc6 0x163c2c9839b0132 0xe641eb82a10c46))) (q (q (w 0xe5c40587e71626 0x3415885e70bd2 0x1ae200dc4910936 0x142c49040c794f2) (w 0x10440c784330ff2 0x8d20ddc4910532 0x206c16385010292 0x17dc3e08469062e)) (q (w 0xb14158824b0542 0x12dc093811a8293 0x106421587f907a6 0x1f74232824b0542) (w 0x2da4404411b9036 0x46c18a8149046b 0x92c06381bb016a 0x1f9c00d83990542)))) (q (q (q (w 0x17a41608491072e 0xb1c16282b10bce 0x6941a581070fea 0x15a4588401b8936) (w 0x46e118823d0fda 0x2fc40284fd03a1 0x11d422088bd0112 0xc5c09384bb097e)) (q (w 0x1f0410b84690d82 0x107c1f680bd0f6a 0x2fe1eb82a10ffa 0x188c25d859302a1) (w 0x20245af80be8293 0x2d5c2998302817f 0x49c25f8441017e 0x2f43e08469062e))) (q (q (w 0xf5c15082b107da 0x107c49387dd08ca 0x179c1cb87fd07ca 0x7dc08d85f90bd2) (w 0x179c1cb82b1031e 0x107c49387dd0bd2 0x2fe3fe83e50fea 0x16fc08dc5690fd9)) (q (w 0xa620fbc231047a 0x52424a80bf1332 0xf5c49387dd08ca 0x202c58983e5083e) (w 0x2f41cb87fd0fce 0x343fa85e70bd2 0xc5418140bf8936 0x1ff43f383e5083e))))) (q (q (q (q (w 0x69400d80bf0562 0x1fd416282c70696 0x191200dc2c1020e 0x1e14087800b0596) (w 0x1d9453e8339119a 0x1efc234865b0e72 0xa842fc87c10f76 0x1ffc3f381430852)) (q (w 0x41c3fa82c50562 0x1dd2005c01b034a 0x6e27e8b8315de 0x2fe1eb84650291) (w 0x16fa083c62b0922 0x125430d810f84ae 0x2c40741498c56 0x41c1cb400b801a))) (q (q (w 0x17a440587fd0fba 0x98c25941078bce 0x2c40641a587b2 0x64e0c987c48017) (w 0x243a12bc5070395 0x2e0058263801a 0x16aa158c90f1019 0x137c3ff42c58f3a)) (q (w 0xb2e0428bae858f 0x203a181cb610ff9 0x1843364315801a 0xce653c880c80c3) (w 0x11944e5434b8dea 0xf4621487fe8737 0x11a415388f70621 0xf663da87c10dca)))) (q (q (q (w 0x12c1ec822f0bed 0x168447084650fda 0x17a43ee8107072e 0x2bec00582730bce) (w 0xc42117c7ef0097 0xf6423483ab163e 0x16fa1ecc4650f82 0xe6e1cd83d700f2)) (q (w 0x202c2b688e11759 0xf642fb85330736 0x2c13987dd072e 0x8bc30e861f0fde) (w 0x1ffc57d85e90bce 0x8be406800b107a 0x2c41e804b0ffd 0x203411786170fde))) (q (q (w 0x9cc46489228097 0x12c00587ef15f6 0x2d442b404b901a 0x1aec2fb81bb0ada) (w 0xc3c37a86f71066 0x41c06085a10496 0x179c1cb40c18ffa 0x544418839f08ae)) (q (w 0x15245d6856c820f 0xc3c37a88330bee 0x41c0a8c80b0496 0x2ec406082f5127a) (w 0x3063fe84910fba 0x17dc0ddc5491759 0x92c18786f51066 0x20cc2fb856d0016))))))) (q (q (q (q (q (q (w 0x18ac125830f0dea 0x3424d80c11626 0x12c3ee8bb10016 0x50c1a583108183) (w 0x20220a1c00b0ffe 0x22428787f9044a 0x16e43f6854f100a 0x20cc2fb85330292)) (q (w 0xc3c37986f5042e 0xf5c23a861b03ee 0x17a42f38397017e 0x5260058150817f) (w 0x8c40fb895b0fd9 0x188441b830f172a 0x24f408383e1091a 0x18ac5d880bf05ea))) (q (q (w 0x2c0a180c10292 0x12e02587dd1762 0xe5c05fc5590fd9 0x12e025880c8183) (w 0x41e2b085190b71 0x28c13987e9050d 0x39a0a1c41f07ca 0x50a0a4c8e31476)) (q (w 0x140448341438bba 0x1394293867a82a3 0x243c02541f7898e 0xa84127404b801a) (w 0x1e4c188404b8096 0x177c09a800b101a 0x2abc34642258096 0xce437a8890845f)))) (q (q (q (w 0xc3e3ff800b101a 0xc3a1a5c5cf1329 0x7642e1430f921e 0x2a142c6839707ae) (w 0x75456685e90526 0x1bf426a439b8526 0x130419883f70e76 0x147428d87f9100a)) (q (w 0x24f412d876709ee 0x1f9c14e839b05ee 0x18ea1cdc2250542 0x79c1fb439f92a6) (w 0x1ce415280f91416 0xf9c1f486e50d42 0x1ed43e087bb0b9e 0x1fd402e85fd1252))) (q (q (w 0x14cc1cf82f3127a 0x4d4005880d0736 0xa843f3829d0096 0x126c40482c7044a) (w 0x145436a41e78b42 0x1f9c0f3858f122e 0x79e112829d0542 0x1ff45af8abb141d)) (q (w 0x24fc04c84750922 0x1821cdcacd052a 0x3e4505823b0742 0x1f0423486a10626) (w 0x1744fd8a2504e2 0xe6c179893d0fea 0xac440581350016 0x1f9c14e804b001a))))) (q (q (q (q (w 0x18611281e70542 0x4d40058271131d 0x202c0f3c2a10fce 0x6ac136899a8477) (w 0xa843f380bd00c2 0x1fb2030c225053a 0x201456781850a9e 0x1f9c28e851b0ff2)) (q (w 0x2a840b88ae884db 0xcc00787f500fa 0x1df407c82f30212 0x1b9435086a512d6) (w 0x1ed43e08a130ffa 0x173c1f383e907ca 0x170c29989290bf6 0x1f9c14e8acd04da))) (q (q (w 0x202418080f102da 0xc4c11882ad08ea 0x129c1dd800b0dea 0x203409a83390ec2) (w 0x1843ff80bd0542 0x203411d804b044a 0x2eba0b6c2250096 0x243c0b64017802e)) (q (w 0x1dc2e0416d801a 0x8ee2c7851504b6 0x205c1c580b5087d 0x145c1fb80770656) (w 0x1bd43fc881d0056 0x202c0cf831302e6 0xbcc49e87f50476 0x6ac48b8acb023e)))) (q (q (q (w 0x2f403087ff02da 0x12c09a800b07da 0x89415087e7053a 0x1ff424880168057) (w 0xac20c841f07a2 0x5e11282a1053a 0x1bd431380671019 0xc3c00581350622)) (q (w 0x79c589402b801a 0x189c406800d0936 0x18602580170056 0x282c10581fb02b9) (w 0x1b9435082a501f2 0x249c3da87c10b9e 0x129c0368afb13f6 0x168437a87610626))) (q (q (w 0xc04406863f0672 0xac15081350016 0x18413187ff07a2 0x1902005c0170096) (w 0x2c40740178a82 0x2e4068721001a 0x2a015c5770939 0x18a4005c00d121e)) (q (w 0x170a030c7e70097 0xc140a340678ac2 0x47e0bb829280ef 0x288205dc1150175) (w 0x90412b41478a12 0xe441ca857482bb 0x77c119820082db 0x1a84369879f103e)))))) (q (q (q (q (q (w 0xacc2a785fd0f82 0x8543064173826e 0xc5a0cfc2d7054a 0x1cb20d5c13d0572) (w 0x42430741e78a9e 0x1702084c2d9054e 0x1c0439741fb87be 0x89629d85f48417)) (q (w 0x152411dc2bf0bf5 0x96e48e85f484af 0xf9437883ff0e85 0x8bc4e3426d88fa) (w 0x9c63b18226845f 0x2cb2156c5031241 0x74216bc27313aa 0xe8426c42f3849a))) (q (q (w 0x1c0a182c5510406 0xc3e19f81f10d92 0x28f2188ca810db5 0x51a189c0d3010a) (w 0x37c3e84317945a 0xce615382a501ba 0xca4190816105c9 0xe7e5168b828737)) (q (w 0xd3a055c0ab0825 0x114407743a18762 0x129c03681d281df 0x1342036c141003e) (w 0x17da0a0c5410a0a 0xb221d8c2a7108e 0x109c48142c985b2 0x9c639c827085b3)))) (q (q (q (w 0xca419182eb04b1 0x81410e81f487a3 0x8763b68b42840b 0x13140c881e102e9) (w 0xfc612e832087b3 0x25f21ffc13301f1 0x32a200c8fb1096 0x19da094c09f0252)) (q (w 0x28c5bf440381be 0x116615a8ac888a3 0x275a24fc2db1149 0x15243d544b38482) (w 0x131e13582e4896f 0xfc226fc3230652 0x137c0ad8a8905ca 0xc8c12f82e487e3))) (q (q (w 0x1efc2fa44e78652 0xf2412685ae8a2b 0x149e03283728a37 0x3ba2a3c22d0b3d) (w 0x1c340d04559810e 0xeac1f141a186ae 0xf8e2aa85b88757 0x20222afc427164d)) (q (w 0x13741af450f8a1e 0x167e26e859e86bf 0x20221b0c4dd06c1 0x13b4404458f8b1e) (w 0x13ce279880889db 0x2022277c4ef1011 0x13d440444f189e2 0x166e26e859a89eb))))) (q (q (q (q (w 0x20220dac4dd0369 0x144440445138a26 0x147e26e851e8a23 0x202228bc5171011) (w 0x162c40445978b2e 0x16562ca88088b17 0x20222ccc5991011 0xd6c40445918b22)) (q (w 0x6be0d7880886b7 0x20220d3c1a71011 0x6b440441b18362 0x17ae4728808835b) (w 0x2022303c4dd1229 0x27bc404461793da 0xdfe1bf88088c37 0x202230eca151011))) (q (q (w 0x269c40445678ace 0x189e54588088c3f 0x202231dca8d1011 0x2644404463d943e) (w 0x19864b888088c7f 0x2022111c4dd0445 0x20044044415882a 0x19965b288088cc7)) (q (w 0x2022339c4dd16bd 0x2a74404467790e6 0x1a3e4c688088d0f 0x2022349cacb1011) (w 0x13742ab46b195b6 0x1ace46788088aaf 0x2022271c4e31011 0x137457c46bb969e)))) (q (q (q (w 0x137626e85468d7b 0x15042af85cb04b5 0x24a212dc5050662 0x2e420945478b9e) (w 0x104e218840c8173 0x157e24081030949 0x247a19cc2b30671 0x1b36273839b02a6)) (q (w 0xc8c10f811511a5 0x85c3bb89f68dab 0x185c4a582928def 0xf1c1ac46f9835e) (w 0xc8417487508e07 0xd74279470d8c4a 0x334099892a8e33 0x66c19c472581a2))) (q (q (w 0x1d06218812c8e5b 0x22ba055c35b0155 0x34c34347498a1e 0x1d24411818d012e) (w 0x6360a988c481a7 0x291c484470d8e1a 0x1d9e5928a0e8e93 0x2cba3bec29f06dd)) (q (w 0x28ac26c429b8536 0x1e4619885090f17 0xbea3c9c50f0d75 0x20cc11d479584e6) (w 0x244417481b48477 0x1f461ad8a608f87 0x5023f0c1150529 0x50619883f50b96)))))))) (q (q (q (q (q (q (q (w 0x13ca1fac2d509c5 0x15ac1bf44e386b6 0x10e621c87fe8ad7 0x1ffa31ac6350ffd) (w 0x18bc3ff415f82be 0x18c631887fe8c5f 0x1ffa22fc45f0ffd 0x18dc3ff443b8876)) (q (w 0x119e23387fe8c6f 0x1ffa230c4610ffd 0xf4c3ff462b8c56 0x118e23187fe87a7) (w 0x1ffa232c4650ffd 0xf5c3ff445d88ba 0x12a625487fe87af 0x1ffa248c4910ffd))) (q (q (w 0x123c3ff448d891a 0x125624a87fe891f 0x1ffa257c4af0ffd 0x12ac3ff44938926) (w 0xf6e1ed87fe8957 0x1ffa1eec3dd0ffd 0xf843ff44ad895a 0x12c625887fe87c3)) (q (w 0x1ffa219c4330ffd 0x10bc3ff4435886a 0x5960b287fe885f 0x1ffa229c4530ffd) (w 0x115c3ff445588aa 0x122e24587fe88af 0x1ffa0abc1570ffd 0x59c3ff415582aa)))) (q (q (q (w 0x58e0b187fe82cf 0x1ffa25fc4bf0ffd 0x12e43ff44b5896a 0x12ee25d87fe8973) (w 0x11ba25ec4bd0ffd 0x126c24b446f8936 0x11b624d846c892f 0x10fa0b5c49b02d5)) (q (w 0x126c221443f8936 0x126e24d86388887 0x41a31cc5d3101d 0x175c43b410787aa) (w 0x1b5e2eb86d68fd3 0x1f82055c4370155 0x174c1a447e1822e 0x1fc62eb883a8693))) (q (q (w 0x1da24fc5d7093d 0x150428a40778202 0x9d62ed82748203 0xb5a024c5db0091) (w 0xacc39642d7853e 0xe00181f68a2b 0x7de4408165097d 0x16c46285910b81)) (q (w 0x12fc08c81670fff 0xf6c2e14801896a 0x201e23186029007 0x22d2404c35b0825) (w 0x117425a48118a22 0x29c1c0481b87ae 0x10e4245835b0c76 0xf741c4482187b6))))) (q (q (q (q (w 0x10dc249805b16c6 0xd6c2198380904b 0xf740b384bc9053 0xca4175891e905b) (w 0x123c4da48318646 0x1c3638686249073 0x9ba41dc5e30ab5 0x1fcc3e9426f80b2)) (q (w 0x1fda3e9c7870512 0x20f648787f3801a 0x2a614a80a90469 0x1002422c6b912f9) (w 0x1f543f78241053e 0x1fe43f387ed1016 0xc6c04282950ff6 0xd143018035024e))) (q (q (w 0x241cb808b075a 0x17942f984db115e 0x20ec15785e30bc2 0xd60c581830312) (w 0x21e2200c2af0ff5 0x9cc16a8197053e 0x20ec30387ee9077 0x14643ea880b0482)) (q (w 0x1fb43fc808b0a22 0x17943fa88570fce 0x13dc0c58189121e 0x14e4351483b806a) (w 0x11cc40c81e50af2 0x192c0cd85150b9a 0x1ae436086e5103a 0x17412081cd0d6e)))) (q (q (q (w 0xb044a1818f1016 0xa5414b850f0566 0x13dc04286070422 0x1f54011842b00fe) (w 0x145229cc7e70116 0x10ac10889c90c96 0x23bc35b86e50d72 0x1fd416a82730d7e)) (q (w 0x22c3ea829f0bca 0x143c120880a8c0f 0xa7c30388d703a6 0x1f5401185390fde) (w 0x1f9c3f6808b0732 0x17943fa88571152 0x62c0c18189121e 0x20ec200803509ee))) (q (q (w 0x14e60b38942806b 0x12fa303c635100d 0x5dc0da464b87ae 0xd441e480785d2) (w 0x196032814a9077 0xc920a5c453072d 0xf8a41ec16704d6 0x1c2c3ab43e38b16)) (q (w 0x211e06f80f68e17 0xd6c20985131041 0x204e22988128827 0x18dc0b381570ffd) (w 0x12fc4a2834e8fff 0x10cc1ad87ff1052 0x1ffa1a7c3db0a26 0x55441c482187b6)))))) (q (q (q (q (q (w 0x6b41cb8b63128e 0x17ac31e8389068a 0xf6c31d835b1052 0x23fa0d6c5131102) (w 0x59406c80291286 0x6c4412463d815e 0x2bc2f5835b081e 0x6b60d6840f9102)) (q (w 0x16a401c51d1005 0x2102412c15702ce 0x247a414c8270eee 0xb8427383210fc2) (w 0x1f864fa871a89cf 0x251a41cc4330969 0xd6c290484186b6 0x1ab401585be9093))) (q (q (w 0xc8c0ab82588057 0x38440c484b8642 0x59c1e8484d81be 0x5f4102485b9286) (w 0x96408985ed0556 0x1122089c3210646 0x10c19c884d0c12 0x24ec007810914d6)) (q (w 0x28d42e685cb00c6 0x14f44ee830509b2 0x28645178b0b1686 0xad42a282410a0e) (w 0x23a2007c8630dca 0x12f2021c5a710ce 0x1220bec4b9074e 0x124c25e433980ba)))) (q (q (q (w 0x118c1cb45a782ae 0xe942dc460988aa 0x18dc511486189b6 0x250c4a88ade90cb) (w 0xbce00f82f290cf 0x2e42437c2e50649 0x190a438c33d10b2 0xb3c142809d0322)) (q (w 0x644392409d9472 0x2e0c48588d6859f 0xb6c3064725853e 0x32c03280cc90e7) (w 0xaac2f6820480cb 0x96419042058642 0x18d41e8885b02ae 0x21de03584a090b7))) (q (q (w 0x13c2292c5250b0d 0x161e0c7828114a6 0x16e243bc8770949 0x1ffc25d487987b6) (w 0x224631b83db110f 0x10e444ac3db097d 0x12e41ed84409137 0x138427748a38976)) (q (w 0x13860c784f70aee 0x12f20d3c1a709c5 0x16a452c16307ba 0x55402d48b387ba) (w 0x1a5c074415582c6 0x1a5e31b880a81d3 0x2b5243fc87f0ff1 0x2b4c45ac4c109f6))))) (q (q (q (q (w 0x203a45dc3531272 0xbb4147893506ca 0x58c06c43659286 0x38406e887482c7) (w 0x227e44f8314917b 0x8a402d8b6302c5 0xd7427a4163851e 0xb161dd82c4851f)) (q (w 0xb2e3f382cb0d25 0x1fda349c2b3049d 0x1843fb404b8096 0x205a463c1870faa) (w 0xa42058c2590162 0x96417580b103aa 0x1f543f3804b0fce 0x2ab42fc404b830e))) (q (q (w 0x11d425e40b1826e 0xa4642d880c83ab 0x24d41b2880b157e 0x26434988bb0ff2) (w 0xa4c14b87f51286 0xb2c4e9863915ca 0x62440281850fda 0x2ebc48887fd083e)) (q (w 0x61c3ea87e7118e 0x107c2a7895286cb 0x1f9c1b2862890b7 0x18dc55f880a86cb) (w 0xc7c17087f49177 0xc9e41283269193 0x231c4f081871331 0x231c3f382ed0d4a)))) (q (q (q (w 0x45418f48cb80aa 0xd940d489e100b6 0x231c3f382ed0096 0xb8435248cb9196) (w 0x1912352c7e7118e 0x160432a88750676 0x183426b84790b0a 0x1f143b789a90c1e)) (q (w 0xb043da87bb10c6 0x1a4c44c84c10a9e 0x1fb4402807f1086 0x63c0c28189175e) (w 0x174165863906ca 0x1fd43f388c710ce 0x135e465880f0d4a 0x13a22abc6330aad))) (q (q (w 0xd442ab880b09f2 0x104456c844306f6 0x18e4407887b08ea 0x1f543fd8429016a) (w 0x76430888430582 0x6245d78137100a 0x1f5426b880d049e 0x231c02582cb030e)) (q (w 0x1f9c1b281a9031e 0x1f7c3fc437b9196 0x18443fd843f070e 0x62440281d703b2) (w 0xdec1b087fd031e 0x1f9c1b282cb030e 0x76645d83d083af 0x209402586931191))))))) (q (q (q (q (q (q (w 0x231c1b281a903ae 0x12e3f381850fda 0x201402581d90521 0x6a40eb88250312) (w 0x1f9c16588c706ca 0x1a8c37682a48097 0xc7a0c2c58103ca 0x9cc39641a98582)) (q (w 0x76601e803703af 0x1eec369876f001d 0xad434a87b50f82 0x106c23e861e801f) (w 0x28cc506429187ca 0x22040b142cb8076 0x69e28b81a682c7 0xd960d7851309c5))) (q (q (w 0x226a1bdc42f07f1 0xf4631b815f08c2 0x231221fc6371005 0x45402d44d782ae) (w 0x13a636a8320822b 0x1ec4528af1097d 0xca417682eb1286 0x594440863d0646)) (q (w 0xc8c26b832080f7 0xb7424344d78c6e 0x27622abc60b0c1a 0x9dc12845859386) (w 0x187e23a89b484a3 0x172c1f481450301 0x17842b983f8828b 0x186425f41818c06)))) (q (q (q (w 0x2ae42fa4573936a 0x5c44954619844a 0x1fc424081108c73 0x10e4409409f813e) (w 0x161632185848c7b 0x117c32ac8211135 0x125445946938c66 0x1a8e41284b9097e)) (q (w 0x27a352c45d07f1 0x105204fc12f05ba 0x206236ac4750132 0xf1c2d7472d88e6) (w 0x1f7e02587ee8f8b 0x1f523d4c7a912f9 0x186c1474813885a 0x66c426428f835e))) (q (q (w 0x2062410c2b3152a 0x219e1f783e907ce 0xc8a452c42f0819 0x79a459c1650c6a) (w 0x106c1f741e7884e 0x17ec41a829a9177 0x4f609e86408537 0x10ac34c870306e9)) (q (w 0x1fb2320c0230a0a 0x20742a5470384c2 0xfbe0a283ee8a97 0x20743b689eb0289) (w 0xcc435583750e26 0x51601185090856 0x20743b689eb07dd 0xfbe284842b0662))))) (q (q (q (q (w 0xb744e1866714e5 0x215430946ab8bae 0x219a41ac2d506de 0x136c0e4832b0322) (w 0x14cc29f855303fe 0x1ed43d885f50bf2 0x7fe01186b70e6a 0x215613982d50549)) (q (w 0x149a433c1550979 0xafc494406b80d6 0x1f6612087d88a4f 0x24ac11c857d0b51) (w 0x1e84179854113ba 0x8e60cb8507053e 0xe5a179c41f0d3d 0x1aec405457d8d4a))) (q (q (w 0x13dc0c788050a0e 0x70432e45a9832e 0x2cec21180a30386 0x65c3c9880b0a16) (w 0x19760c785a90996 0x108c32e89390801 0x177427b84f306a2 0x202c2858b3b0146)) (q (w 0x16a426581970f26 0xecc1cb4401831e 0x204421c863d0d46 0xbcc3fd465d8c5e) (w 0x28c200865d0d3f 0x13cc1a881c30382 0x13dc27785990b2a 0x2cec2ee87f90fee)))) (q (q (q (w 0x65c3c9880b0a16 0x10060c785a90996 0x197625e849516c5 0x1004351c8850fa9) (w 0xa0423f44018b52 0xa6e20d829b0bf6 0x1c8423fc5df1019 0xd440dd829a8bbf)) (q (w 0x13cc15787fb0bba 0x1e4c405850b1676 0x63c20085df0996 0x11fc0cb84f70b52) (w 0xf4c32e838a8537 0x11fe4408155068a 0x1f5423f85e9072d 0x1fe414d86150016))) (q (q (w 0x10043c9880b0a16 0x16a427785950b32 0x100627b8197031e 0xecc1c580750ae5) (w 0x20441a383970752 0x10043fd84390c7a 0x202c28587f90536 0x16a43c984ef0b2a)) (q (w 0x13dc0cb818f036e 0xf8c1ed8a5c80eb 0x2214220429b8726 0xeb425d84bf0926) (w 0x170c46287ff09b6 0xe5c044863707ae 0x202c31b8afd0536 0xa6e00687f709ee)))))) (q (q (q (q (q (w 0xd1e3b3808b0fa9 0x203426d853310ae 0x183a1a2c3450ad6 0x218c4b1840b0502) (w 0x1ed40208037042e 0x175c15f8257111e 0x28c17943a987ca 0xea43ee80910faa)) (q (w 0x20343f684f106a2 0x14cc2ad855d0a56 0x203c2eb84f7031e 0xf9439b42f38a46) (w 0x22c3ea841f0146 0xcac0c784cb1676 0xbcc27b885709b6 0x2cec3fc8345072e))) (q (q (w 0x142c27b818f0996 0x65415787fb0536 0x70c0de81c1032e 0x203214dc075101e) (w 0x217415542f39076 0x183423a82c10822 0x110c0ff88630c16 0x2404585f10faa)) (q (w 0x62c0c187ed0a62 0x138421384ef0c4e 0x9f43fe8b3b0bd6 0x132c2eb84f7031e) (w 0xa6c3fd82f30be6 0x65c0e08075101e 0x7fc13686a283ff 0x1d4407829b0ff6)))) (q (q (q (w 0xf945c382cc83ff 0x202c2858b3b0b46 0x63c3fd82f303fe 0x132c03a880f032e) (w 0x80a0ffc2af0536 0x1b94369829b83b2 0x17ec166c7b50f82 0x19d21a2c2b505aa)) (q (w 0x19ac45b8a95020a 0x1f3437186ed0a1a 0x1c74394860d0f9e 0x68c29f85530e3e) (w 0xb5413985d7068a 0x1fb42f787f50612 0x6f40e081950316 0x11140cb84cb0386))) (q (q (w 0x1d440782f303fe 0x28c35141058b42 0x297429985fc8753 0x17ac2458411085e) (w 0xe4404c83a90ffa 0x1f7422b80fa8753 0x100616a803303b2 0x1004205c15f0fb9)) (q (w 0xb5400687f703b2 0xd8c55b8a5c8803 0x60c38f87290a1a 0x100410185330aa6) (w 0xa9415381e501b6 0xea445b86db0dce 0x1b2c0c587ed056a 0x6f40e084f7031e))))) (q (q (q (q (w 0x11141c881970996 0x4142d082f303fe 0x1d440782d504e6 0x22dc15a83a88887) (w 0x63c2218bad104e 0x7fc0cb81c109ee 0x1d4407810505e6 0x1419580108753)) (q (w 0x80c29981a309b6 0xa9c06d80810802 0x22dc0c587ed056a 0x1f0441386e50da6) (w 0x9cc16a83a90f6a 0x6f40e084f70322 0xbcc0ff84450386 0x460828075101e))) (q (q (w 0x170c25d848f1189 0x1fd2082c6370ffe 0x7fc008818b8bde 0xc241a2818a8023) (w 0x444058bad0a92 0x203c0de81ff05e6 0x1794237401180ea 0x1ffc26f41ff87da)) (q (w 0x1fdc07881ff07b6 0x11743d641ff801a 0xf4167842308a6 0x1f0432d86d30406) (w 0x20343fe854f0bfa 0x24c0b780ad0faa 0x65c0ca81ff0ff6 0x70c0de81c109ee)))) (q (q (q (w 0x14243fc85071016 0x1d44078011100a 0x196c21182ce83ff 0x1f0401e87d50ffa) (w 0x17f45858093015a 0x18cc406846f0a9e 0x7040cb81950c6e 0x141c40581c3037a)) (q (w 0x4440285090ff2 0x203c00687f701e2 0x2cda056c1ff00ea 0x802056c0ad057e) (w 0x26ea0ffc2a50da2 0xf945c382fb099a 0x22dc04c839d0ffa 0x175c36586cf104e))) (q (q (w 0x184a167c7fb04e6 0x1c7401f86e70f8e 0x1e7c101804103b2 0x112c0ff81e5059e) (w 0x14cc54c844508aa 0x6f40e08197032a 0x9cc28487f90bae 0x2b43fa82b305aa)) (q (w 0x343fb863302de 0x141c4058075101e 0x184a0ffc011100a 0x11f443582cf90a2) (w 0x181c3fe83510aee 0x22a427184f309de 0x18cc0b787fb03fe 0x175c27b8197031e))))))))) (q (q (q (q (q (q (q (q (w 0x141c405800d0fee 0x4440285090ff2 0x203c05687f505aa 0xb3444c41ff80ea) (w 0xacc0ff880d0a9e 0x6f405687f505aa 0x444028075101e 0x7fe2c58396815b)) (q (w 0xad444c83f50f69 0xfc43fb42cd900a 0xd6c27842f3801a 0x22ac30687fd0aee) (w 0x18dc2fa87b510c6 0x1fd21a2c00d0fee 0x175c1a282f3059a 0x1ff2166c8050a9e))) (q (q (w 0x13bc27185771452 0x28a42bb85868753 0xfc62eb847d0846 0x17d43da88630751) (w 0xb543fa82f30c6e 0x20140c7854f059a 0xb36407800d0fee 0x1f741668b9f1019)) (q (w 0x70427b8197015a 0x1fe4283880b00ea 0x2b600888050a12 0x1a7a166c8a71019) (w 0x1ff41a880a3012a 0x24427184f30faa 0x21b204ac80f0bae 0xbce09b847d0846)))) (q (q (q (w 0x1fdc42d87fb0caa 0x1ff21d4c2bf001a 0x20141d483f589c6 0x7de1ed81f68753) (w 0x1ff40fb810b16f1 0xafc1d487d509c6 0x1f7400687f7059a 0x2dda04ac80f012a)) (q (w 0x24c3fd810b057e 0x1a0a166c4e30ffa 0x343fb863704da 0xea63ee83f5101e) (w 0xd143e082810879 0x175c15f81371132 0x203416687d50a9e 0x343fb86370c66))) (q (q (w 0x141c40580ad012a 0x201428487f90386 0x70403a880f0022 0xea40c7819709ee) (w 0x18cc40682cd0faa 0x63c05680950c6e 0x70c0e084f7032e 0x1d4407800d0fee)) (q (w 0x14243fc85071016 0x1f5204ac011100a 0x2db43ea40918122 0x138c13687fc815b) (w 0x2c0c407808b0faa 0x1fdc31b85430ff6 0x65c0c7880f001a 0x1fb428487f909ee))))) (q (q (q (q (w 0x141c4058075012a 0x2d2a140c011100a 0x1fdc2f682e5034a 0x295a0d2c7ed001a) (w 0x209c10b886307e2 0x108c05180cf0d16 0x138c09387fd08fa 0x9840c781a5064a)) (q (w 0x343fb86cd0faa 0x2d2a0d2c7ed101e 0x6941ed85c30ad2 0x343fb85ed04c2) (w 0x1eba0d2c7ed101e 0xf940518923083e 0xd1604a82f8859b 0xd44166808f0ff5))) (q (q (w 0xbc1c243a98bae 0x12ec21c896114be 0xf6c3ff84bd064a 0x15dc309847508fa) (w 0x1b743e483a909e2 0x175c13e80bd1246 0x9cc00687f704c2 0xfd440787f505aa)) (q (w 0x6941a2808b0faa 0x13dc0cb818f036e 0x14243fc81c30382 0x202c03a80950fda) (w 0xa0400888050a0e 0x1d616083208023 0xf9423e841b1311 0x69616a8612812b)))) (q (q (q (w 0x1ffc0fb844b0979 0x13ba0e0c3db1102 0x4420e1c4f51092 0xb7407f87f10206) (w 0x22081c8630902 0x1ff405780ab0d0e 0x1a9c0a640ab8ff2 0xf6c43340af8ce2)) (q (w 0xf7c014838a8223 0xa0615f8aaa829b 0x68a1a2c5630fd9 0x257c3f643a98d12) (w 0xfd62b0886087e3 0x1ffa200c4631151 0x229a211c3db0a26 0x1eaa200c6310802))) (q (q (w 0x904444443d8a8a 0x9840bc87108887 0x18fa0bcc56f0c66 0x14c129426186b6) (w 0xf6c28c85c284a7 0x118e43287ec88ab 0x21406c446f82ca 0x17f40fe81ca81b3)) (q (w 0x1b9c4198653054a 0x65c47186db0dbe 0x1fb20fec2b504e6 0x2b8455841f383e6) (w 0x13864ff85fc88ff 0xce6160833905c9 0x2c1c33386ab0505 0x7e00f823e8a47)))))) (q (q (q (q (q (w 0x8fe40e876d0fd5 0x2c022a1c81d07ed 0x8c44b80b1078a 0x97e12f87ec878b) (w 0x7d2103c2070fd9 0x7e402741f583f2 0x154e0fc8574809f 0x1fb2028c1f900a1)) (q (w 0x7e4298425584aa 0x156e3ad87ec8a63 0x1fb22aec91f0fd9 0x288c3f6456193c6) (w 0x15a60fc88228ac7 0x34a0b6c1f902d9 0x20c43f640d383f2 0x9be0fc826e8adf))) (q (q (w 0x1fb2273c4e70fd9 0x7e40c0410f821e 0x7e651887ec8303 0xfe20bcc1790fd9) (w 0x19021fcc3af0766 0x28c36c45738662 0x15043b34575853e 0x162e1f786b88b0f)) (q (w 0x17f211cc2390511 0xcbc1e74595856e 0x92c00b40a18142 0x246c5198a96802f) (w 0x9c61388a0e8497 0x225a1e7c29f1345 0x15e41e087a30eca 0x168e21489b71306)))) (q (q (q (w 0xe6a281c503149d 0xe6a0c6c323031a 0x1e1a0c6c18d098e 0x15342fe439b8db6) (w 0x2c2415f8076898f 0x42c45584a510ee 0x2924378407788fa 0x16a615f885a894b)) (q (w 0x18c1e6819f1231 0xafc17945df81f2 0xb940b384de85e7 0xf142e7819e89bf) (w 0x1ed443186e51262 0x1ce43c287bf0eca 0x67e21685f90f76 0x19a0d1c6750345))) (q (q (w 0x434244406787ae 0x12ec2458440821b 0x124c22043c5897e 0x17ae25f84bb118a) (w 0x22a20ccc1990cf5 0x98c2f087f702f2 0x23fc0b188e682f3 0x15dc27a4163913e)) (q (w 0x5760ae8443031e 0x98e419854f0be9 0x5842f681f50ab5 0x22c0d881af01da) (w 0xb8457288a10ace 0x18dc26f84d681db 0x7ee28e81fa83eb 0x7e631b882503f1))))) (q (q (q (q (w 0x5e226fc50b126d 0x108c44a455b8bca 0x152426f45f18872 0x11843ee44df8482) (w 0x17ee25885c088c3 0x181e25f8af10979 0xfce2e584cd07e5 0xd6c1c080d70709)) (q (w 0x156c069862481af 0x38406e81a281a7 0xa9415385fd03be 0x1bda0d1c6e90f76) (w 0x77c45e460b86a6 0xca230ac2a5152a 0x64327463182ca 0xcc42a888210c2a))) (q (q (w 0xa540d881148033 0x79440c41158526 0x122c41c463d83c2 0x16fc28f85908c83) (w 0x16442dd46538b86 0x18dc3f98b128cab 0xb0c57d465d8b42 0xb0e3f9880f0fee)) (q (w 0xa9c0f680e10c99 0x7041cb41ed854a 0x18dc1ed83e30112 0xbc4208b588c9b) (w 0x10cc0d68389097e 0xf6c211863706b6 0x202c28587f8835b 0x1fe428488048cd7)))) (q (q (q (w 0x1fd233dc2af0a13 0xabc4024683856a 0xa6a344c4fd0d0f 0x1fd437286d305aa) (w 0x17f42f687b50f82 0x8c4381854f057e 0x114c22e894f072e 0x1a4c44d87dd101a)) (q (w 0x18dc21183db07a2 0x24c3ea429b901e 0x5be319816e87a3 0x2012349c3150fee) (w 0x1a4c40585071076 0x202c28386868d27 0x203417983068d0f 0x17443fe880f0d26))) (q (q (w 0xd9400446938faa 0x6ca05cc35b0172 0x164405c80070c3a 0x1a4c218866109c6) (w 0x1a1c33d84f7036e 0x141c40240b98126 0xa6c40243659016 0x13dc34387ef055e)) (q (w 0x19ec05c83150fee 0xbac09082948537 0x18dc2118607097a 0x1fdc14d86870826) (w 0x19ec05c8439062a 0x17c631b85f08537 0x2e414d83db0d0d 0x2daa05cc6890cf6))))))) (q (q (q (q (q (q (w 0x14e426b429b87be 0x1f5233dc6370c4a 0x12f439c8881141e 0x2bf42fe848f0f76) (w 0xaaa247c3db0a66 0xdbc07b87f501b6 0x1f0414f88270d42 0xa4c2fe87ef0f6a)) (q (w 0x1af426e822b057e 0x170429983450aaa 0x1f5446287dd08aa 0x5940ab882502be) (w 0x203c41d880d024e 0x12f20afc3db0c6e 0x181a26ec4330916 0x283c24787d51102))) (q (q (w 0x1eec39c84dd0ffa 0xf6c2998afd0bfa 0x88c29785b8891f 0x18dc41d880d091e) (w 0x57e3fd815f07b6 0xafc1a2870308a9 0x203431b830902be 0x2574306415f9076)) (q (w 0x1cf2111c5bb0aee 0x3dc3fa84750672 0x1df453388cd0b9e 0x10a44ca8137053e) (w 0x189404587ef0faa 0x1d9411188c50166 0x218c32d86a10e72 0x1f043dd87bf104e)))) (q (q (q (w 0x42c2fc87fd0f6a 0x20342e98bad057e 0x60c40782111076 0x1d430640b390ae) (w 0x10a4253875f10c6 0x15dc1dd808b0faa 0x1d609385c30b76 0xa7c53c839b0fe9)) (q (w 0x1fbc10282bf0022 0x54c55187dd0faa 0x1c0c54d8079029e 0x2cc03a88c504ba) (w 0x57c3fd85d30536 0x1fdc41d880d0172 0x203c280880b062a 0x1d627b88570306))) (q (q (w 0x4dc15f8b4d0249 0x84404280870852 0xc64381808b0faa 0x270a059c8c5063a) (w 0x3dc52880e981d2 0x24c44fa88cd1392 0x196c4138429026e 0x1ed43e0809f0d42)) (q (w 0x4962fc87bf0eca 0x4940a7c08d0fb9 0x17e43da88270efa 0xeec2de415380fe) (w 0x1d843e388970c1a 0x2eb410882bf14f2 0x60c41d880d0582 0xa7c0a942058852))))) (q (q (q (q (w 0x21415f82950fde 0x1f541028bad0422 0x60c05985d30116 0x1fec41d880d10ae) (w 0x13dc05c815f00ea 0x140440583150fee 0x201c14b4075901e 0x1df43f780b51086)) (q (w 0x22c3ea85ef0fea 0x209c0db810b0ffa 0x2ce40785f50f6a 0x215c05982b50315) (w 0x1d4299834515fa 0x202c41d880d02be 0x1fdc05c84f70ff6 0x17d203ac3150a02))) (q (q (w 0x1d7c3da84a10b4a 0x13dc20d847d0522 0x14bc5ad82608167 0x19940048ad9089e) (w 0x224205ac35b0cc2 0x1bfc1ab844d012a 0x14341cb8783089e 0x132c2d080890d66)) (q (w 0x13dc276857706c6 0x54c297863e82a7 0xc543fb880f09da 0x2d43fe80b90ff6) (w 0x13ba0a9c4f700ea 0x8420afc1b10b2e 0x1fec3ea841f144a 0xddc1bc882501b2)))) (q (q (q (w 0x1fd426d80b30656 0xd42f6852d101a 0x1fdc407839702be 0x1ff405c87fb062a) (w 0x1c27b8075016a 0xd1a0afc80b02a6 0x15ac1bf880d0a66 0x1ff405c87fb02be)) (q (w 0x57e27b8075016a 0x8161f2841f06f9 0x594440802901b1 0x2cc10287d50ace) (w 0x17bc3fa8035101a 0x1fdc407880b02be 0x1ff405c87fb062a 0x1c27b8075016a))) (q (q (w 0x113c2268886800f 0x18dc1ed83e3072e 0x14942fa40b38112 0x203404a88ab0436) (w 0x1f243a18833006a 0x1c8c059886b0e8a 0x1c2d0850d0f06 0x132c407815306a2)) (q (w 0x1fec18a87f706c6 0x1d405a87fd0172 0x22003c85709ee 0xd6c34740358c2e) (w 0x192059c1b7012b 0x1d0a032c2dd05b6 0x107c0518939155e 0x13dc3ea80b30ffa)))))) (q (q (q (q (q (w 0x1fbc2eb80b90ff6 0x1bfc1ab880f000e 0x132c2d0850d0f06 0x2032059c36300ea) (w 0x1f2441d8bad00ee 0x21ac10b87450ebe 0x175c3fd864d0836 0x198203bc0bd0fde)) (q (w 0x1dc3fe8b3b1316 0x1e0c37f83570166 0x13dc0db85a10a1a 0xd8c26580b9101e) (w 0x1c18a87f700ea 0x6dc0c181b280ef 0x1ff459d86610456 0x1d9a059c3630996))) (q (q (w 0x202c4068bad0a92 0x2cc3ea87fb1076 0x1d40038077110a 0x292003c0b909ee) (w 0x20406e82030752 0x2a5414f81c501c2 0x1b4c3c3828d03b2 0x175c00886e30dda)) (q (w 0x49203ac27305aa 0x1fc2e1865d144a 0x215c19583a50856 0x221426d8a5d0faa) (w 0x2eb415f87fb0ff2 0xfda03bc8af101a 0x8c21581c90b92 0x1fe426d832b0d46)))) (q (q (q (w 0xc2403b82310ff6 0x1e1c0c54077901e 0x2bf42fe87b5104e 0x2eb415f80770a66) (w 0x22bc4068309101e 0x1dc14f86a280ef 0x1fdc05c84f70022 0x1de003866b062a)) (q (w 0x171c3b080ff033d 0x29e457f80b10fea 0xafc3ea88a11262 0x8445b68085084e) (w 0x2eb40c1867b10ae 0x8c3ea407f8fde 0x20340c1807f16da 0x1fe440784f7115e))) (q (q (w 0x1c33583150fee 0x1e03b80b90ff6 0x229a03bc5150fb9 0x1fe2f0863308b6) (w 0xfca040c6370c49 0x1f4c3a786db103a 0xa7c20f83e5017a 0x1fbc008827305aa)) (q (w 0xd3c4de87fd0102 0x1fdc28486370846 0x13f405c87fb062a 0x1c40285071016) (w 0x2032040c80f0fea 0x1dc0bc407f80fe 0xcf42fa880d00fe 0xec3fa83f7099e))))) (q (q (q (q (w 0x1b9c40e883311de 0xb543c386db0dc2 0x203c008829f04e6 0x202c04084290fea) (w 0x1fec00388050a0e 0x1de18a87f70172 0x203403f863301a5 0x1edc24085de8167)) (q (w 0x21b437288630d42 0x173c2e384cf066e 0x4dc15b87b50f82 0x10a44fd8927144a) (w 0x56c1748114816b 0xad45c040d39512 0x6c41358703016e 0x2de149831f052a))) (q (q (w 0x22ac3e3881d15ed 0x2dc160813f0ffa 0x2cc05a87dd01a6 0x1fd404080770fde) (w 0x1fdc2848363101e 0x13f405c87fb062a 0x1c40285071016 0x9c41814077836e)) (q (w 0x6bc4bb87dd026e 0x1fec33d82e115ca 0x6cc27140818fee 0x9740b5831e816b) (w 0x7d405a805700b2 0x16417180b480b3 0x7d411787fd1326 0x1f743f780bd0ff6)))) (q (q (q (w 0x344552889680b3 0x2c14195868d0ec2 0x2d609b84291422 0x1d8c4e487e1112d) (w 0xfdc39f87390cb6 0x18dc1a740b7899e 0xa7c02c87f681a3 0x202c03b80810fde)) (q (w 0x142440284fd0a0e 0x203c18a80b9000e 0x7d202cc1b709ee 0x34e3f7880f04da) (w 0x72400482330c71 0xe1406b801300ba 0x17bc046839707aa 0x18ec1ad829f036e))) (q (q (w 0x196c360809f0a46 0x1ed43e08251104e 0x17d419584cd067a 0x1ff406884290df6) (w 0x443fd854f01a6 0x2043f7829f0bae 0x2e428484fd00ee 0x202c02c807f09ee)) (q (w 0x1fdc00388050a0e 0x1645b7880f062a 0x11b203bc09100b3 0x21fc1ad8841128a) (w 0x292a03fc3630ffa 0x8a4278408188fa 0x23612e83210b22 0x2e1c04083510d1d)))))))) (q (q (q (q (q (q (q (w 0x229c3f785d700fe 0x13dc40680b30802 0x2343a8407f8ff6 0x202c02c87d509ee) (w 0x1fdc40284fd0a0e 0x80a040c007062a 0x1b4c3c381d9038a 0x1ed43e088270dca)) (q (w 0x2042b1854f1132 0x1f5403f82b705aa 0x13f4283880b00b2 0x142418a87f7100a) (w 0x2e40db880f000e 0x20600880770fba 0x9ac3ac83a10709 0x159c1ef81610052))) (q (q (w 0x2e427b80810fde 0x6343fa84fd0a12 0x141c40580590faa 0xc543fb8007100a) (w 0x206057881e8053 0x8043cf81df03c2 0x3f411886a10da6 0x2264303894f0f82)) (q (w 0x22040fb81c10a9e 0x42c21183db08c6 0xadc014835b0ffa 0x13dc03f818d0fea) (w 0x2e43fd8509101e 0x2014283880b09fa 0x1dc3ee81b7000e 0xc543fb80590faa)))) (q (q (q (w 0x1fa436a8a8e8053 0x244c3f7801100ff 0x1ff443f882710c6 0xadc4fd810b0f6a) (w 0x1fec2848363101e 0x1643ea84fd0172 0x203432e80770fba 0xc543fb80290c66)) (q (w 0x1c40285071016 0x42c04a87fc811b 0x24415f8ba28123 0x203404687f501da) (w 0x1f74014865d0c66 0x202c02c87d500ee 0x1fec402850709fa 0x2e400385090fee))) (q (q (w 0x13dc0db880f062a 0xa64428364800f 0xa427b81770d75 0x1aa2003cb6d000e) (w 0xe5a014c5dd04e6 0xe5a02cc10f07ae 0x147c2c7407787e2 0x2c4c1f0810f0b86)) (q (w 0x2364058055101e 0x7aa003c4fd000d 0x246407880b0bd2 0x8c5d28aab0d71) (w 0xb6204fc7f70576 0xad426587f90a12 0x5d40de8200815f 0x13140f0827913ba))))) (q (q (q (q (w 0x1ff40d38b6c8173 0x7641ff851481a7 0x18dc41e40d784e6 0x99c31b863081db) (w 0x496248880e81ff 0x3e209fc62b101d 0x13a414a4153826e 0xf4426415f8526)) (q (w 0x203a07cc0f701f2 0x11741cb4161891a 0x1ce03983aa82eb 0x1ec20bcc29d0fed) (w 0x143c1f1418b8856 0x6f6133843e833f 0x1fc20e0c26903f5 0x10a444b41c585ba))) (q (q (w 0x7ee13c83d883ef 0x213a102c511081d 0x220408842238bb6 0x98628384428223) (w 0x140a134c5070879 0x104c06842798bb2 0xa4620f895281a3 0x20d214bc5dd0599)) (q (w 0x14043ec429d8ba6 0xb662ec860a859b 0x240a174c637110d 0xaf409e4303857e) (w 0xe616d8038827b 0x155a0c0c83b0301 0xacc0ec43098bae 0x75e15981d683b3)))) (q (q (q (w 0x68a081c5d70205 0xacc30a41a3856a 0xc662f3880e862b 0x203a18ec5e9101d) (w 0x188440743398c5a 0xd3e2c7880e868f 0x203a1b2c58d101d 0xbb440743778b26)) (q (w 0xb9e173880e85db 0x203a1bcc599101d 0xbd440742f785ee 0xbbe177880e85eb) (w 0x203a178c2f1101d 0x1254407437d8c5e 0xe86311880e8737 0x16721d2c6050931))) (q (q (w 0x18142cf43a98c0a 0xf6630284968757 0x126a17fc60505fd 0x3ac3ee43df8c0a) (w 0xf8e23587dc81d7 0x1f720acc1590fb9 0x115c3ee415b82b6 0xfce23287dc87e3)) (q (w 0x1f721ffc4670fb9 0x3c402640fb81f6 0x1460788050809b 0x5a204bc0f1012d) (w 0x3c40b5416981e2 0x2fe05f810e81e3 0x23ea0b5c3e51175 0x103e215802313f2)))))) (q (q (q (q (q (w 0xd32209c12107b1 0xa0418343f987f2 0x118221eca450d72 0x109432f443f8502) (w 0xd4c21283708887 0x115e2898878889f 0x116e21781250821 0xc521f1c3e30c05)) (q (w 0x9cc16a80f90276 0x1fbc0b885090a7a 0x2f43868b6d0cfe 0x156c15988050802) (w 0x83447a40f98c66 0x1a8437e80f88277 0x1cd439f873b0dca 0x3e640284011202))) (q (q (w 0x1fbc07c83cf0fa9 0x1fd409d80b30fce 0xf8c2f287f9100a 0x17cc1cc8565115a) (w 0x18cc3fd883b0802 0x5bc2f185e1072e 0x1d0420988088167 0x21ac16a82ce81f3)) (q (w 0x1fd43f785d508fa 0x57a167c7fb0ffa 0xd441ad82cf1286 0x5bc05986330802) (w 0x199434742cf8aee 0xa6c09d85b9059e 0x17841cb83d50aca 0x2cc31985130bca)))) (q (q (q (w 0x16e42f282ce8733 0xe5c1ea85650536 0x2cc28986330bc2 0x1c340d984f2859f) (w 0x16441d68385005e 0x2d5414d86030276 0x17841cb83d50aca 0x144c3198399059e)) (q (w 0x15a404b40b38166 0x2ce2f180b2812f 0x1f4209dc25d0ca9 0x2cc48741b38862) (w 0xa6e341880c8167 0xe5a167c40b0651 0xf3e18e83998632 0x1fe43f381450fa9))) (q (q (w 0x12c41944145900a 0x1ff414887d487ab 0xbfc07643e3901a 0x1f9a02ac05700aa) (w 0x3b640687f503fa 0x7f63fe841f0fa9 0x20343fa82b707c5 0x254a218c5330827)) (q (w 0x7f440687fd0536 0x1004205856316ee 0x7d431b87fb0a66 0x5b4442843088cb) (w 0x1fec20081170ac6 0x119e26b81f50c6e 0x2314194894d0861 0x10041f6847108ce))))) (q (q (q (q (w 0x11ae0fa83b30c6e 0xe2e1ed85130715 0xa7c3fb867b0fdd 0x1f54150c7e70542) (w 0x1236049847088db 0xecc246448f8896 0x11b4200844d16ee 0x59424784bc88db)) (q (w 0x10d42338470891b 0x23142db848d0876 0xecc2008b770652 0x12a233c1650c6e) (w 0xe82246c46d036e 0x5e43ea448f86ee 0xf6c31b887c82f3 0x2d4423644918a3a))) (q (q (w 0xbc4177805a892b 0x11c4308846c892f 0x5e431b8267059e 0xecc2008395092a) (w 0x154a0bcc48d08da 0x123620084630312 0x12560c48553131d 0x125224ccb450741)) (q (w 0x10041d9846d02f2 0x118e412846282f3 0x126e3ea800b0fed 0xecc295844d072d) (w 0x14b41d9814a8943 0xe24049802e8963 0x18dc1ed843916b2 0xe5424a402f88a6)))) (q (q (q (w 0x100413382cf08e2 0xe2625886370766 0xf5631b85b707a9 0x2bf224ac44d08e1) (w 0xecc200849507e2 0x142448144958962 0x1f9c40287f90536 0x48c25e8419101a)) (q (w 0x1c0c462849509ae 0x7d41ea85c10ffe 0x12c43fd84a10802 0xfc21c4c3890c6e) (w 0x7d432683970862 0xecc20085550cc2 0x144c25084b10ff6 0x5b4238846487ab))) (q (q (w 0x170438183d501a2 0xecc20083db0a26 0xf5625886370942 0x12561ca8471059d) (w 0x1f9c3fa87db0ff1 0x7d421844c58faa 0x154c23784b10ff6 0xe2428784010766)) (q (w 0x8c5c6443187aa 0x20143fc83ef0662 0x133e40687d50fce 0x2592271cb3d0fa9) (w 0x105c1f780230132 0x1f543f388050ff2 0x10c440684cf06a2 0x83427b844b07e2))))))) (q (q (w 0x154c23784e302f2 0xe2428784010766 0xe5c25887fb07aa 0xe242da84950766) (w 0xecc20084b107aa 0xcc458d43898c6e 0x14cc40287f91106 0x12321eac4e30712)) (w 0xecc3f382670bf6 0x13dc5cb86370942 0x10c61ea85550712 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,4739395658645471614633780871412543817129418756),(2,224852409729028),(3,84119686783017),(5,5704785945),(6,1040449),(7,38388006967745190874685481),(8,57728051781671),(11,309519165702284251853182279712),(12,321044594821625692974093784932372893589709044523966476),(13,309516143387694676285791215654),(15,89464347826476211411034129),(19,117660026429592),(20,15532599910661183987767),(21,70620430169690623809192061025626021929),(23,4888635185459291740634892631081056),(26,1071984266945118310),(28,14093884494341650915375),(29,84628386437721898168295441),(31,38387305919409498479771664),(33,38387564223371075929112638),(35,10478020876784850149393),(36,6287802011520527106848753769906180),(37,1499176),(38,112159850864669),(39,112159850864685),(40,112159648751645),(41,222654191878160),(42,72844901912763455643836512),(44,5192893617573557366058394686586924),(47,2804112281281264459785),(48,4362403865),(50,381137354393213383361074151707152497188886),(51,77380144830940816575168608),(52,4685896365526550503462),(53,99135754527523827993550865),(54,7140141072424295309030387215441937),(55,126940162754778232313184264),(57,131955422724237),(58,589390163537059698116874897606029726785565),(59,77380144857965163990622252),(60,12819243169),(61,9445638295379546153056),(63,63476924880561949099239906713815932966),(64,386576720856355818947518267406025551446032),(65,15975249690491451785235),(68,132506520756425),(70,39216850760273865480493221884027732012),(72,130300584525868),(74,8560257634634250387558),(75,8412670153101735731229),(77,139102516748384),(78,7971754532725062739510226304835588),(79,475406757744020079174446555161),(80,152463283831353964195324634165003885404176),(83,1053962173867958469),(84,104465886814310),(85,824242851294134344),(86,1327128),(87,495213798372694265907747594281),(88,309514329519367912377387499528),(89,139104395731046),(90,38551689132354932773772779985521844249),(91,6378222002728342569702667002159780453390966744770501278933017),(92,68628616563011850228200275941207121955),(93,963858841145106578),(95,77380144857965713075453996),(96,1085497816955584556),(99,19932356668),(104,72846193315463453087678560),(105,905316444102508630),(106,3252489),(107,52177959192408086021519725078671204356),(108,972865490711109768),(115,13208332683067693391913),(116,2576088867913555241248216557174800),(117,120407194820636),(118,5111627784593556918783576960852013),(119,122608030015634),(120,5940563244048148340765),(124,65894390228326215200850017),(125,990879889287643164),(127,1085473624411021408),(128,235303877877861),(129,8783306003243781053655862208815135),(130,4888645092304410363104644838506592),(131,9445818464106740031689),(132,945881095376874730880709836831),(133,4686035998007800537148),(134,12913288357382577635351),(135,77380144857966262831267884),(136,77380144785889425058111584),(137,1153027620231143593),(138,855784545320042598),(141,132507057627180),(142,13208440776058035019846),(143,12752183459),(146,122609975935072),(148,84628054252212832893640729),(150,972895730502123622),(157,77380144848956863546777702),(158,37782916796561984714047517),(159,141303418437728),(160,107606942294684201650921545),(161,26297272802366331422171161),(162,68916151172351655450157136),(163,107599010086637867270250537),(164,255046176052557030302132092969),(165,1053963823135424608),(166,72846340893919642593206417),(167,1204252),(168,13134590743870720811049),(169,10478187516018175451148),(170,95668317397088),(171,106113677910112),(172,106113677860892),(173,106113677795356),(174,61150491889607222596817505316189347881),(175,140750441922743),(176,122610244370528),(177,7933005275835791048769),(178,106113677860960),(179,106113677795424),(180,7084274890716094791709),(181,1531277205459083332),(182,1135037413527871533),(183,139104395894977),(185,2535551293663022493948916749541401),(186,1053963823471042656),(188,1085497817156026425),(189,100067035119783),(190,9445732883617581105248),(191,1335340),(192,77380587588822435559546925),(194,21103685198273035725521273528028381229),(195,1253416),(197,1531270607449300997),(198,1153054008711536793),(201,15237474508084322050083),(204,128451984143618267335180323),(205,11584834534455804010531),(207,9445818462457472614502),(208,30830265051100523125858338),(209,1039907414219244393085784006672),(210,115457101777677043888513079),(211,968384432145981542),(212,106114684551231),(213,96717644530285398955761693),(214,4888635187877217166837695361368160),(215,100616522457190),(216,100617059360870),(217,7933059328928870760550),(218,783718705347706983),(221,125902470914157),(222,8892393603553935302752),(223,111225344864159682825560109),(224,9445818464104860688529),(225,72544330853995760045047910),(226,15237582592826782507035),(234,9445705857618749947999),(235,777445085198386362807048339460),(236,94902964501756147803594765),(237,4612172460519162789913),(243,4612140935321771122733),(244,139103926198300),(245,132507057733676),(246,427412266665259512823777056977336614010909),(249,102816082649132),(250,132504104689760),(251,12986944723789992402969),(252,8892199942721368752172),(253,124825317383255969222696995),(254,117657945448533),(255,1085498916467212390),(258,69218936178213356043026528),(259,1062946280492335148),(260,100066832949305),(261,2761029),(262,132506788896870),(263,3726688208735562776580),(264,1327132),(267,3383639),(268,10920972448373055807529),(270,15385120547958608470057),(273,108202919607636519910039593),(274,208915598762085),(275,12987079838376353071129),(279,29319661241960341291900953),(282,104465886756966),(284,2256099855300922881576612084002815529795087621131348525081),(285,1878069771338358813),(287,15385071003414905421909),(289,12618577296968697438233),(290,1532030),(293,34155733401257135713812505),(295,327708),(296,15237542083521893818387),(297,33852284353152725176008720),(298,106114751782956),(299,1711436585461194781),(300,106114751733918),(301,4612194980717128228937),(303,106114751537196),(304,13577312605488040747049),(305,229256563826733),(306,1153027618821636241),(308,13577312600538829135913),(310,4685909891720541560857),(311,1080961228623568941),(312,4685909891720541372441),(314,255046176495278888071161331753),(316,108202919603130170765549609),(317,562999987106652220),(320,1878069770868596765),(321,11437260579666835849238),(325,107599010140682712871411717),(327,8892402617899344486502),(328,4612172455021604470809),(331,215427259092146402988661293081),(333,138550947848237),(334,314470019238978642115173998633),(336,1085459875615940633),(342,732891635790277062173288349721),(343,1876181),(344,1032316),(353,12885418039),(354,126944922307526112217727024),(355,16979460192),(356,945881095376780154737839562781),(357,279803768576631390614973521937),(358,38388006967746290453422121),(359,1153027619290873884),(363,51509978307092269850572739081467461636),(364,1022569908321459731210250272790),(370,106115691405456),(371,106115691405438),(372,596757224824436216000735395936),(374,106115691372670),(375,106115691307134),(376,106115691176062),(377,38388006895679899315707929),(378,105015642808446),(379,105015642677374),(380,1196076),(381,1860051523867394098),(382,107606942240636058320150605),(383,7047494005754975993983),(385,309516445619293715474004942877),(386,881503981245039526145455161389),(387,1744924),(388,945891975709215253539553198135),(389,1876008),(391,17613974854745491238333836469593194500),(392,170982447611964),(393,12215132311),(394,6368939081806831248420678647652368),(395,37782658546652950722617385),(396,1925246),(398,1794174),(403,9445602264932790157408),(412,141303418986622),(418,132507057823788),(419,131406606360702),(420,108203546837467422681276486),(421,1531277205324587033),(422,8412706208291128705224),(423,132507191197798),(428,3763523139640452431888),(429,118210990497894),(431,13423403111),(432,14362927207),(434,132507192090750),(437,2072634),(438,83567246254121),(439,93696436957031684236566569),(443,132507191599230),(444,131403384602726),(445,990910129817288800),(446,141300197212256),(447,1062975419899781222),(451,70126110225840184923570312),(452,8892398118148678402144),(453,72845750530552536670978144),(455,222658218901580),(460,14631403646),(461,122606217838688),(462,999917328266346598),(463,4612149944718371168297),(464,1153052361390276734),(465,15495751454661412421644),(466,1004422578033639551),(468,1080995317913337983),(469,1076488965479981159),(472,37782916638933249178353690),(474,360488),(480,274854729019146898384798203934),(482,5192841618348624176098336503431264),(487,1671294),(488,1744920),(489,114912724066400),(490,4888647566975599922162070872391765),(491,132505178579040),(492,1004422574275289185),(493,132505178546272),(494,114912455172192),(495,1157563658806485089),(496,132505178087520),(497,9298122867040003465276),(503,126035128835753815358906393),(504,121510732496924),(505,121509792972828),(506,9445818464106941554893),(508,8744783632614144254152),(510,37782658542144952042070041),(511,139103052759068),(512,16980516960),(513,124824727087445609443172371),(514,465527381835863706676182555875416408768528),(517,106113677393948),(519,84627943648310134728548377),(521,76170222679938286517657629),(522,8191327264457543041126),(528,7261949420227588158694346490978342),(529,8892235973166782791776),(535,119311441764448),(536,4888647564859204943037633481408597),(537,119311441666144),(538,119311441272928),(540,119311307448416),(541,119311307055200),(542,4320462761115697567501607992893448),(543,126038671115041117970366509),(545,84628017435286430506229768),(548,1860038329258098714),(551,812120101642940573180854738952),(552,6936898556885740514926246092005401),(553,121510733455456),(554,77380144848955214816215136),(555,77380144857966262361047136),(556,1711436585461309485),(557,968391027940376672),(558,121510330736736),(559,139103053717600),(560,121510329843740),(561,1085473624746098732),(562,72846525352359227546140700),(563,8892398118148678819936),(564,3547457),(565,596758735944790216289173544989),(566,8892398118147000631353),(567,1085473623336812588),(568,9298154428528259072029),(569,186923084349525),(571,32040113316027771239383056),(575,4685981958111746310182),(578,1744936),(581,122610245099616),(583,9445818455308029517950),(584,8892402610753190043744),(585,122609976205408),(587,106115691053182),(588,77380034159479175459094654),(589,12886147157),(590,13208364209366676987945),(591,1860056472676130863),(592,16040960221),(593,12987512183940648140832),(594,12581102844469347541017),(596,141302211256416),(597,122610378874976),(598,122609573568608),(599,141302210764896),(601,732894659248524229666949767173),(602,9445732885817342951520),(603,111225787599528249327460393),(604,9445732885817342558304),(605,9445732885816805687392),(606,9445732883617782431840),(607,9445723876418527690848),(610,4056942485205441052270080718987286),(611,1711436584656150588),(615,5111731781230624851584610340610118),(619,132504104714336),(622,77379333097628834548940896),(623,111225787599524400567001129),(624,4612172455571360350268),(625,109961364054101),(627,1153027620029784108),(630,130857454583910),(631,130857454321766),(634,130855172620390),(639,688168),(644,125357748199465),(647,132506789388390),(648,128108474212454),(649,132506789159014),(651,128106594902118),(653,111225344855152483302187025),(655,1049464070926041191),(659,37782916756040584928796701),(660,15237506060223909740586),(664,131403116462125),(666,1603343596932366437),(668,869299743725199456),(670,1603340298196131885),(673,229254080667716),(675,4612172455571360284723),(677,1878056575789867081),(681,9298226494919463764013),(684,14966800539),(685,16980516908),(686,106114751643692),(687,115465402853047008081149983),(688,7932969250889076572204),(691,869295343665283174),(692,125355601059885),(694,138554573095021),(695,1153027619761160236),(697,446469242814767595456099678278477804716057),(698,314463369556517323109019361288),(702,8634058129976388517984),(705,34155881083312061513179161),(706,421971238869857301982370894341530389184516),(707,4612194980716457140249),(709,89767354247314940117721113),(714,1711436585125765149),(717,1080995317913337959),(721,778596043165852219341383260751622443466745922813341966361),(723,77379222417164391754752096),(724,37782658497119950884544537),(726,5679545161548999289758971408359432),(744,1744940),(757,348489191183069069428713506585020611100768),(760,72845898158551074480111712),(767,1720480069539774574),(768,4685981960860659916848),(772,139103926198368),(776,1745065),(780,1837677563565875290),(781,8892402610752518905958),(782,7969961824275611672678),(783,8117540284311662231647),(787,1085496718383169638),(788,1384532),(794,141304224292960),(795,141303418986592),(798,27203635112165480195047428),(800,77379370009135229238321248),(801,216056316706820),(802,218255339962372),(803,47189135462065029008588937867175264260),(804,220459195646028),(805,77380144776890474221011040),(807,1932081624342659077),(808,1896052827323695109),(809,5192893616968799191242416038731944),(811,3514709),(812,213858098855952),(813,3547417),(814,17248952416),(816,1071984269093052518),(817,104465886896230),(818,1044943977483362406),(819,16624242828372074685399044),(820,3350797),(822,215507366297616),(823,38387563989156953713926185),(824,220455168622608),(825,14362271847),(826,224853215133712),(827,963870936511217766),(828,15385025937727857934371),(829,132504104656992),(830,15532599890317534347299),(831,327704),(832,1932095923296051226),(834,688156),(840,140754468700204),(842,1711436585461653564),(843,141300197097568),(844,812119194395164532798566768648),(846,3416349),(848,3547421),(852,1896080320886358066),(853,51510160858682525777925392121121079300),(854,3481959),(855,3481969),(856,1071984266005733478),(858,15532626915214236131336),(864,3547433),(865,3219755),(868,3350827),(873,3547437),(875,1720444884026351671),(878,3449143),(881,3547447),(882,3383611),(883,3416379),(885,479138676391006790312927478226269904289808),(887,3350847),(888,12617996332616766644249),(892,115460975886695637946646630),(893,4612172462718387396676),(894,3481957),(896,3252549),(897,132504104607788),(898,2875661),(900,3252551),(901,2875719),(902,1153054008711504025),(906,3449161),(907,3514697),(908,1044952774717259878),(909,33853834064321745101848592),(912,8389140541),(914,309516143387771241327747211289),(915,216061149134924),(918,841831266495288179329465466884),(920,3318097),(924,3449173),(931,3800421132487614603289),(932,2292179710789637620600897236443161),(934,360472),(942,192967377928208),(946,3514721),(947,563009332888379417),(948,1603340847884836905),(950,3416421),(951,3449189),(952,3121509),(955,3383655),(957,3449191),(958,93696436957031684169343001),(962,186922882998291),(963,11437553315291949621286),(964,118790096367881736891875413),(965,4612172464368527114300),(968,37782916814587379480756265),(970,15237542083521692524599),(975,90673421238057828771667985),(976,89464347826474012186451973),(979,31133566493744192247332914),(980,2292179711696147517871132021956633),(985,38387564200851425303306281),(988,16624242828369326241873924),(993,532372554610990411323010080871),(994,111225344855152481691631633),(997,38387564200851424833544233),(1000,7969961824275544604774),(1003,1015866),(1007,442408),(1009,131957435883694),(1010,11437427216151650689062),(1012,1720444882952609847),(1017,1572991),(1024,5192893615759578259755803716927584),(1025,77380144848939819975647328),(1033,83569393999945),(1034,12987016787981637361696),(1035,1384594),(1036,3911115109376611991556),(1037,77380144785897674012991584),(1038,3416405),(1039,703167775667238447381385289744),(1040,6368939081806831248420678647652356),(1042,106114550341728),(1043,3383607),(1044,1022571721747150178252203802646),(1045,170979897286681),(1046,77379443782593027605930080),(1047,4058770141607484645417),(1049,3416445),(1051,21542969404),(1053,2072805),(1055,767561209928672056132652630020),(1056,8154447287659701805158),(1057,118210252169363),(1058,125732454532875654873292825),(1059,10478020882282408288275),(1061,1153027620230996064),(1062,32039338390617948640468996),(1065,7748194939520982107760326575636496),(1066,11585127268431583174698),(1067,1876114),(1068,186923621195844),(1070,100065961246871),(1071,108203546837467422882455593),(1073,3383679),(1076,3121521),(1078,4612122919274195419168),(1079,9445602263283522601104),(1080,13135613061535890055173),(1081,14093884494345341952047),(1082,3911115109377417396240),(1085,38387748641266718558634016),(1087,119307279974472),(1088,119310501748832),(1089,13134568225872584286281),(1090,1876121),(1093,37782916652441848298971168),(1094,34155881083312061513310249),(1097,84628386370167903757770777),(1098,77380144776890473952575584),(1099,12986944725439259844633),(1100,1711436584656011309),(1101,77380144776888824685133920),(1102,2679063),(1103,100615985504321),(1104,106115422937238),(1105,5192893612737263701714228334493792),(1106,999917329072046176),(1107,140754468872412),(1108,2072780),(1109,1720444883154165822),(1112,1085498366510047334),(1113,1139516821348753504),(1114,1603338098971418697),(1115,11437553315291949621270),(1116,3121493),(1119,111225344855152483302383633),(1120,25993897523213369436422148),(1121,131403519107230),(1122,132504104607902),(1126,84628054252205136379322373),(1130,4685981958111746170921),(1132,32644797613768524266078249),(1134,37782916652443498103365680),(1135,38388006945223344514359351),(1136,37783101119884235198881837),(1137,93695551328666912121307177),(1143,3514649),(1144,93696104717478324525719593),(1149,84627943648310134728556569),(1150,693275741587213894793495289881),(1151,118210252169369),(1152,1531279405153427529),(1153,309516445619293715474005065773),(1154,107606942200102011533959173),(1159,2072702),(1160,118209782268051),(1161,118209782161510),(1169,93694961032856553415655449),(1170,37783101313563759798091824),(1171,4612082381929344098333),(1172,4612172455571360464956),(1173,16624427273292065200537604),(1174,4612172464368527048755),(1176,562998337637859388),(1177,28186746988),(1181,14093884494345543311407),(1184,93698798140271469724581929),(1185,106115691372688),(1193,4612172455571494707260),(1194,186922883014741),(1198,1153027619291398207),(1203,8191327264457341984921),(1207,13134590742770135670829),(1212,1603340847951962213),(1215,360476),(1216,968384427649130519),(1226,1531277205324840985),(1228,117658348617879),(1232,1878056576460955721),(1233,250093207523047756379608817689),(1238,141304223744096),(1239,15237582615369187237914),(1240,1531272257522507853),(1243,314472437459624837383008534576),(1245,15532644954354441953348),(1247,12987016787981636968465),(1250,1153027620230922289),(1251,84628386433218299480481817),(1252,84628054252205136177995793),(1254,1720497661725818942),(1256,500914421643819637894367853433639535886352),(1259,89464347826477860678475781),(1261,983013855540413912530955739154),(1262,1603340847951945763),(1263,208915598811213),(1266,14093884494345543704638),(1269,15385052987366256058373),(1274,12987079838376621965344),(1277,208915598368797),(1280,1783460091014864912),(1282,38387564200828335626313769),(1283,1896074823731028036),(1284,38386973832960382815510553),(1285,10478020882282341179417),(1287,186922815889433),(1288,563009332955488324),(1289,4612172460519162675225),(1291,232759024658453856363122933785),(1292,37783101295536165806776361),(1294,881516070650809631075870515241),(1296,13134644787616005505069),(1298,4612082381928404574237),(1299,4612140935321771122748),(1306,37783101322573159686701104),(1307,10920936402533539455001),(1311,7969898772228406386757),(1312,7261360160768445546277880891457540),(1313,176480005750844),(1314,89464237222579010602868744),(1325,103367511432038939215175750),(1326,8707908163812768448712),(1328,972895730301059224),(1329,96718677547956825762431021),(1331,12986944728738331598873),(1332,562998337772101692),(1333,38387564236874176417480720),(1339,12986944728738130296857),(1340,27985420348),(1341,55313042283376089710239792),(1343,10330901809199625478152),(1344,229256563884092),(1347,1531279404549447757),(1351,11437553315291882373142),(1352,108203214755541699262816303),(1361,869295345074593936),(1363,66498742336049359281422377),(1364,4686036006804967432230),(1368,13208440776058035019814),(1369,1603343596999467109),(1370,1603350194404778085),(1371,1745058),(1374,4612194984565821710396),(1375,563012082741321788),(1376,14093884482798926389303),(1377,1711436584656052269),(1379,24764194924),(1384,309519165960682791220285775897),(1388,999917328065290387),(1391,968380035039084688),(1393,84631559629000938728136712),(1394,106115422937254),(1402,563003285574426684),(1403,186923486994517),(1406,132507057823962),(1408,25993897577256564964868112),(1410,27985420396),(1413,4612140914978322751500),(1415,9445818464106941358256),(1417,141295700803680),(1419,93696104703966974746763283),(1429,96718677764131256136867865),(1436,3006801),(1437,747653619948109896),(1440,13134590746619500314665),(1441,13134617770966043172905),(1448,1384601),(1449,100609542119447),(1456,118210252169378),(1457,905319193217540233),(1462,1327257),(1467,1253404),(1468,1253460),(1473,13134644787066249257001),(1475,116554742833239),(1480,13134550210374361849861),(1483,109958210052137),(1484,105565330546729),(1485,105565331456057),(1489,1253420),(1493,49183545353306575972219338839082270724),(1494,1876012)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478605 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27245808a910d69 0x1eec51b80cd081e 0x1a3435c85cb07d2 0x24a42fe82910ef2) (w 0xfc401182bf1502 0x2bf43ea87f90fce 0xd142188189101a 0x14cc20084e307aa)) (q (w 0x3361c485d302f2 0x7ac26082bf062d 0x203457e88050ff2 0x1fec2298461090a) (w 0x119c1c48401019a 0x3b607687ee819b 0x100426b82c11286 0x59c06084f703ea))) (q (q (w 0x12441c481790766 0x16d419484530942 0xd8401740c18c6e 0x18dc2e088c50b4e) (w 0x30421c849107b6 0x3b2017c4a10712 0x12441c481790802 0xc42060c1f50942)) (q (w 0x1fbc3fa877d056e 0xb3c177880d0faa 0x304237870308c6 0xb0431b83890802) (w 0x128424887e703ea 0x13f440240c18a66 0xe2433d80c10fce 0x1192060c4a10922)))) (q (q (q (w 0x48c25e843308d6 0x14642e088c500f2 0x1fec1ed84a10182 0xe5a03cc637005e) (w 0x7d420940c187e2 0x11c422584dd0222 0x170412e88250182 0xf6c01785190ff6)) (q (w 0x18dc1d985330802 0x1262060c4a10aaa 0xecc25080c1019a 0x2092060c5550c6e) (w 0x33631b84ab091e 0x11c400d840b1389 0x1fbc0cb844d03d6 0x3043f388050cf6))) (q (q (w 0xe2401780790922 0x18dc0bc83b30942 0xe5a00dc401101a 0x1e61d9844d0a5a) (w 0xc52060c1251149 0xcec18a40ed85aa 0xfe20bcc2d503ae 0x14143fc41d7885e)) (q (w 0x81a177c80b100a 0x3bc07d404d809a 0x1ea2077c14f0976 0x59c132414f8786) (w 0xc8c12a882484cb 0xbb40af43118642 0xe2600980c88677 0x7cc0bd83a90385))))) (q (q (q (q (w 0x16fa0bdc2ab0bda 0x94a0e1c325095a 0x1e42df40398072 0xbc446243d58976) (w 0xce40ac83230652 0x15bc29c83108863 0x11961ff860288c7 0xe92233c4970649)) (q (w 0x120443d446b8866 0x10a4165412f825e 0x11be17383228597 0x2002246c40b06fa) (w 0xf6c289845700f2 0x125603c84b4891f 0x144c24ccb0f079d 0x2c3ea44a18672))) (q (q (w 0x12b617a83a08957 0x12c65bb849b0d09 0x135e3fb8ba306d9 0xe5a26ec8811129) (w 0xc6417b810f0236 0x1da087c3a1063a 0xc741cb4077817e 0x10bc40d83ce817f)) (q (w 0x46c1dc44e9824a 0x1dc1b28397014e 0x4640b4816100e2 0x12b2038c89b07b6) (w 0x1352088c11106ee 0x14243fc833110b2 0x25bc4e84119900a 0x1b4c3b781cb060a)))) (q (q (q (w 0x1f043dd86b90f36 0x95c13181390256 0x8f415e8507002e 0x107448140178a9e) (w 0x115c1d785528237 0xd3c289838b0c4e 0x1fe4440839f0257 0x74c0c780130236)) (q (w 0x17cc14086b90396 0x201209cc8051746 0xaf43c84007800e 0x1fba0b4cba30a9e) (w 0x1fe40b1812b032e 0x10d40c7801302d2 0x1ae43fe81cb03a6 0x202c00382810272))) (q (q (w 0x20145d1823d002e 0x1fdc25882bd0be6 0xeec25e412b8ff6 0x4ae09582b08273) (w 0x202c5d180171019 0x12c409589ad027e 0x5e40287fb0fee 0x8541e58b390b11)) (q (w 0xc1429e896f02a2 0x1b4c3b7879f0402 0x6fc56187c10f76 0x8f41408a190f36) (w 0xac42a285070572 0x12c45d187fb100a 0x55426e412b8fee 0x1704277846d043e)))))) (q (q (q (q (q (w 0x2e8c1cf851308ae 0x5461ed8401101a 0xd8432583ad0705 0xd3c1cb815516c6) (w 0x5840a8836506ee 0x1fe444083db0222 0x2e8c5cc87fd0236 0x244a088c401101a)) (q (w 0x10d40b1896706be 0x2c4c0038111024a 0x227c15c812b1016 0x201400b8b991746) (w 0x1f543fd87f70962 0x5e3fb87fb0016 0xb1c40641118126 0x1f545218b2a8237))) (q (q (w 0x5a095c2bd0a82 0x4451041518ba2 0x248c0aac2830b9a 0x1bcc37a88270eda) (w 0xb0c3fe830d0146 0x54411e880b09d2 0x4ac3ea8135057a 0x1fdc0888805002e)) (q (w 0xa3c55b41518962 0x202c2748163869e 0x1620b4c0171626 0xc7418c839b03d6) (w 0xe6c25e40598742 0xa6404789990176 0x1fe40c7843907b6 0x202c589827909ca)))) (q (q (q (w 0xab2047c6730ffa 0x2ee01184250b5a 0x1c60b0817500e1 0x10e4038881b017d) (w 0x1b0405d87f900e3 0xd9404787810cb6 0x1f5409a80590aee 0x2c4c40584e90ffa)) (q (w 0x1dc0b0810e811f 0xbd417b805b07c2 0x206c0a584b480ef 0xd1c13c87f90872) (w 0x1ddc03b857706ca 0xc3402d86f307c2 0x23c16082f705ea 0x13a43fe87d5026a))) (q (q (w 0x162047cb131016 0x2841b9405980ee 0x10941a9844f019e 0x1dfc32d87170046) (w 0x9e411b82490f02 0x1c427e87f9011e 0x130402c857706ca 0x202c27487fd02d2)) (q (w 0x4d400b88050fde 0x12c43fb81110faa 0x58c3f740599626 0x2c4c0a8880b09d2) (w 0x1fdc40281110256 0xf3a038c0170962 0x74c00983830686 0x1fe4360843907b6))))) (q (q (q (q (w 0x2e0c1b0809f0eea 0x202c274807109fa 0x2c4c0a88059047a 0x2014088812b0faa) (w 0x12c43fb82bd002e 0xac43fb811106da 0x12ac3fd40178fce 0xf6c24a880280b3)) (q (w 0x1de5a8801680e3 0x6dc030c0610fa9 0x5e03b87f7002e 0x1bc41ba84750271) (w 0xcc42a587430e26 0x2f43fc84410046 0x1de28387fd083e 0xa7c047c82b1245))) (q (q (w 0xfcc1e984ba813f 0xe6c18e8319072e 0x27c16083250aba 0x119a04fc40b06fa) (w 0x202c0488703011a 0x20143fe809f00ee 0x1f9c00b840b06fa 0xbc42ae82ce80ef)) (q (w 0xb1204fc01706fa 0xfcc2b984bb0e2a 0x74407e8397032a 0xc7418c85770b36) (w 0xe84118855d04aa 0x8c2c5809f064a 0xfec14f840b0ff2 0x1fd41398077024a)))) (q (q (q (w 0x5c1be87fb048a 0x20342a085a10e9a 0x27e3f388050a0e 0x12e41e983f10731) (w 0x102c1be8433097a 0x1e425d40a1824a 0xc9424b83e1011a 0x28404f880b0e06)) (q (w 0x1fd41398077024a 0x102c1be87fb048a 0x1fba03bc74d002e 0xdf403b809f8676) (w 0x123a03bc307002e 0x1d2205dc80b069e 0x4943fe40bf853e 0xeec3fa83d50286))) (q (q (w 0xdd416082e7069e 0x90438b83251016 0x13640e987730462 0xcc4392842b0b16) (w 0xdf43fc85090046 0x2014406854f002e 0xa6c49440cf853e 0xf94406854f091a)) (q (w 0x2843fd87fd083e 0x1f9c5bb87d5019e 0x5c20588050ff6 0x5c1be809f00ee) (w 0xb440404077860e 0x1fba040c1fb05a6 0xc5416080810152 0x1e7c29e84d9066e))))))) (q (q (q (q (q (q (w 0x1b9435086d30ede 0xe7c3da87c10f76 0x24b423787f50bfa 0x153c15f8165000e) (w 0xc04402874d0faa 0x1032040c01706fa 0x1c3c1aa80e706b6 0x27743fc80050866)) (q (w 0x49428381410516 0x138c50e40058ffa 0x332067c7fb0ff2 0x20b425e84b5092e) (w 0x202c067843307b6 0x100c39c876f000a 0x1ed43dd81250eee 0xdf414885fd0ffa))) (q (q (w 0x1615b87fb017a 0xeec24b8653064d 0x1c0c1be8145011a 0x1b8c4a040cd802e) (w 0x12744128781064a 0x16fc289857706ee 0x1c0c06683db0b86 0x1429985410ada)) (q (w 0xa7c12287f504e6 0xdf4402833b0fde 0x1fec04080bd002e 0x33603b87e7101a) (w 0x1407ec2450fe9 0x20b456f40058a9e 0x1ff40d881250866 0xbb414985a9073e)))) (q (q (q (w 0x1e443fc80050fde 0x204066854f057e 0x20143f3880d0ff6 0x1603b801706fa) (w 0x49422d83130971 0x117422983988103 0xc42040c42f0102 0x209c49182c106fa)) (q (w 0x9143fa82730f6a 0xdf413e80810ffa 0x9143fa8595053e 0x1ff2066c7e7002e) (w 0x1fe41af87470182 0x28c22d87fc8183 0x70c1d0410f8132 0x244250808d092e))) (q (q (w 0x202c381837d069e 0xac36f408d802e 0x65c060828907b6 0x15b404687030bb6) (w 0x43c06685330a82 0xa7c12287f504e6 0x1dc00b837d100a 0x1d3440687e7000a)) (q (w 0xae00b837d013e 0x110a046c3d10009 0x8c14f86bf11de 0x202c1a784f48123) (w 0x73c522818f0482 0x14241ae80230122 0x1ff414f88050ff2 0x5c1be827d0102))))) (q (q (q (q (w 0xfac06f8082813f 0x9143fa827305ae 0x1b4c360879f0966 0xa7c3b58775104e) (w 0xc642be40838bba 0x20c26c832b063a 0x43c15f854f0a0e 0xdf413e80810ffa)) (q (w 0x27c21c80bb0872 0xe7c00b837d100a 0x20615f88050fce 0xa4c041c1af156d) (w 0x1fbc1cf801705da 0xac15f808d0102 0x1dc00287e7101a 0x11743254005900a))) (q (q (w 0x141be82648057 0xc8403bc017092e 0x5c1cd825906fa 0x30c3274005800a) (w 0x3cc19b864307ee 0x77c40f83150cda 0xa9c50581e103ca 0x1b9420186a1054a)) (q (w 0x1ce43da87c10f7e 0x153c13981a30bfa 0xc840ab88c28103 0xcc4270408d8646) (w 0x2341d0409f8856 0x5c1be800500ee 0x5e1ff80ee800b 0x3f2002c90f0009)))) (q (q (q (w 0x1d3411e854f11ba 0x1f9c402880d0fde 0x1de3fb82090fee 0x5ac0e4833700bd) (w 0x23fc14987fd031e 0x80c10082c10426 0x1b4c360873914c6 0x1f043dd813108d2)) (q (w 0x2b0c3ea813d1116 0x1d3411e854f0576 0x1fec0028805101a 0x1dc02580770fee) (w 0xd3c130880a80bf 0x11ec340408d8aee 0x19143c4867501ca 0x16243c7878d0f2e))) (q (q (w 0x141c14588bf04c2 0x1da43de86af0f7e 0x1eec3b787b50172 0x1b4c10081df03ca) (w 0x153c11e8ac30f82 0x186c5b640bb8576 0x1fd405780bb1016 0x1dbc3b4808d048a)) (q (w 0x1ef4357854f0f76 0x1f5440280051586 0x1dc3fb84d70ff6 0x1dc025880d00be) (w 0x1fea02fc7d50126 0xff400580778ba2 0x17c3fb8005100a 0x22c202fc7e7101a)))))) (q (q (q (q (q (w 0x243c02f408d869e 0x6dc0308b5100bf 0x195c480405f80be 0xe22030c8830ee6) (w 0x17c3fb40bb8132 0x17c218880a80bf 0xac4159839e8183 0x202c19c818d0fea)) (q (w 0x30402f88050fce 0x95c5bb40c196a2 0x203455a876f0f76 0x30640280c1121e) (w 0x125a061c7850e59 0x336190832902b6 0x1261398a010091 0x125c1dd84a30741))) (q (q (w 0xce428e81c10b82 0xb4443a40df84ce 0x18f404085770a52 0x1fe419e803701be) (w 0xfdc0a98a871416 0x1ed4214809f08e6 0x1efc3b287bb0e72 0x17f43e086a1108e)) (q (w 0x13fc15f81370a9e 0x1f7c19c8267019a 0x1f54487880d0fce 0x1402f84c10182) (w 0xb9c08940df900a 0xce43f380df0fea 0x191402440df80be 0x1e8412287f50326)))) (q (q (q (w 0xa7c0cb801f162e 0xce419d87ef0bb6 0x1dd4360882709fa 0x203406f8b830ed6) (w 0x30402f88050faa 0xad455f4049921e 0x306405880d01fa 0x30206fc76f1265)) (q (w 0x12648788050092 0x106c3fe835b070d 0xb420c800507da 0x83413384988183) (w 0x1f9c0248339069e 0x69c10840e580be 0x1ff2079c7e701df 0x3ce14d80f315ea))) (q (q (w 0x3ca087c6b10421 0x96c3fc83790fc6 0x12143fd880d1016 0x96c3fc8517021e) (w 0x201440684850ff6 0x1f9c4878049000a 0x2552079c0e51016 0x1fe428b80d30182)) (q (w 0x1ce4024880504b6 0x13fc00282570f76 0x202c3f3890f101a 0xe12060c0f301ca) (w 0xcac1ad839d0176 0xfdc1dd87fd08ea 0x10a42538a0f14ee 0x2ee56887f9026e))))) (q (q (q (q (w 0x1ce43b2851709fe 0x1eec3df87f90cb6 0xafc12b8ad10f82 0x1f9c2a2880d0faa) (w 0x39440580f30182 0x243c0248005100a 0x396059880a8183 0x296a079c04900be)) (q (w 0x77c1a8841b08ee 0x23415484ed0ffa 0x2bc19b884d0a26 0x1d0c496834f10e2) (w 0x1ce43da86e50502 0x14f43e086d30f3e 0x134c2e284d913ba 0xafc2fe87bb0ede))) (q (q (w 0x1c3fa8b790a9e 0x1419c8431031a 0x2014060804900be 0x236079880d1016) (w 0x12402f80e51019 0xcdc0f280c281cb 0x26ec10080b9067a 0x8c436987390ede)) (q (w 0x12843da87c10f76 0x153c21480af0bfa 0x9143fa85f30536 0x140608685069e) (w 0x39402f8049100a 0x5ca057c08d0faa 0x1b4c3b780b98172 0x17f43da87c10f76)))) (q (q (q (w 0x9143fa829b015e 0x2343ea80c1000a 0x2014072854f0be6 0x1dc429e408d9016) (w 0x8643c785890bea 0x98c35c829f13b6 0x30e0d78210815f 0x2bc3f782ed0526)) (q (w 0x2ddc3ea84290f0a 0x4043cd865704c2 0x151402487fb04c6 0x201406082410a0e) (w 0x17c04680050562 0x1fe414f814e815f 0xc1c05740e58faa 0x73413f82de815f))) (q (q (w 0x1124012847b03a6 0x7c40708995054e 0x1b0c39386ef067e 0x1e343cb870101aa) (w 0xf42e585890f1e 0x14d426c89dd042a 0x98410082031682 0x195c37286d30ede)) (q (w 0x1e6c1e183c9077e 0x1ed43e087bb0d72 0xa0449689250202 0xac405782bf04ae) (w 0x12402f8301000a 0x90440285070a8a 0x1282012c0c1011a 0xed2024c34f0e06)))))))) (q (q (q (q (q (q (q (w 0x13f4024408d804a 0x9402f88050a12 0xce438180cc815f 0x33619885428183) (w 0x11206ac0250e99 0x282c0a984890e0a 0xa443e0833d0d42 0xadc4fd8a2504f6)) (q (w 0x10a4582876114ce 0x27ac3568a4081e7 0x9d436d86df019a 0x33614f819711c6) (w 0x9440580c100bd 0x131c00187268183 0x441986ad0e0e 0x1b6c36f83e706aa))) (q (q (w 0x238c13a8149019a 0xb9c3fa82b704e6 0x8bc4d184290582 0xc840cb85db053e) (w 0x20144d187f90092 0x2bc38182b1000a 0xce419d87ef053e 0x35402f80251016)) (q (w 0x9403b80c1011a 0x1dbc35782388003 0x1eec3de88270d82 0x65c2ed87b50f82) (w 0x126012897e8007 0x1d8440a80f301f9 0x150421482cb160a 0x27ea03bc29f026e)))) (q (q (q (w 0x3f414f82730006 0x35404680010092 0x1ff2001c8050562 0x3063fd80af8366) (w 0x3044e38b050d19 0x150405e824b0ff2 0xc14f827d026e 0x2014012808d00ee)) (q (w 0x35402482b10002 0x21417c4001800a 0x43f782ed052a 0x1fea000c05f004a) (w 0x1ff2001c80b02de 0x17bc07c40058486 0x2db40b88a40804b 0x2084374877b0d52))) (q (q (w 0x1da45c8853d0aa2 0x19fc27e85d30982 0x1260008805017a 0x3741aa889d0149) (w 0xa3415380e707ca 0x1b943bb825105f6 0x1304024876b104e 0x9cc15985d3100a)) (q (w 0x19fc0cb800105aa 0x160400c4049817a 0x1b94111806103b2 0x26843b587730ef2) (w 0x9cc16a8049116a 0x13f43fa87ef0566 0xc0c6870d0982 0x201433f86330166))))) (q (q (q (q (w 0x2f4000800d0fee 0x16cc0c6400396ee 0x19841ad87f50702 0x21fc3fe80ed0a26) (w 0x79c08583370ff2 0x1e7c1cf87b50dca 0x14f449687c10da6 0x153c00384d90656)) (q (w 0x20142fc87bb0ede 0x201200cc2bf0002 0x2de2024c00102f2 0x343fb81870032) (w 0x2ddc001880d0002 0x79c08580aa8033 0xe7c5bc8001100a 0xafc00c87df0fde))) (q (q (w 0x20145bb8003101a 0x17840f440039016 0x15c0784019914e 0xc842f2811705fe) (w 0x1f9c02582670652 0x343fb86330032 0x6dc04b4057901a 0x5bc319801900ae)) (q (w 0x400687f7101a 0x78c33e40198006 0xb6c01d86eb1256 0x209c21482850512) (w 0x4426685d7053e 0xcf419b87bb03ce 0xa7c081865b0df6 0x10a43df87650f82)))) (q (q (q (w 0x17d43da80030faa 0x15e402854f0002 0x15c4ee806d0b09 0xcf414f85d70696) (w 0x1f0436088270df6 0x1efc3b284290f0a 0x1ce400187d50f6a 0x153c2fa87bb0ede)) (q (w 0x4402824f0032 0x1fbc332821080af 0x144c3fe835b00ae 0x1ce43b78b8315ee) (w 0x17d40f387bb0ff2 0x93c00c88050a9e 0x17e2eb845080af 0x66202bc0570d09))) (q (q (w 0x1cac322865903c6 0xdc1e6871b0e5e 0x151c54385cb007a 0x7dc4fa87850abe) (w 0x10a4293809f02a6 0xc3ea81370a9e 0x1a843da88630f7a 0x1d943dd87390f82)) (q (w 0x15c15f88990f7e 0x42eb88050032 0x2c201bc7df09fe 0xe7405a81c70132) (w 0x11d4289835b1442 0x149c53b80cf0b96 0x4dc2a783ed0852 0x1dbc39c82f30ffa)))))) (q (q (q (q (q (w 0x22643df87650f76 0x201400082bf073e 0x1dbc05c87b480c3 0x1f04369854f0f76) (w 0x1de40282bf1132 0x1fd401288930ff1 0xbcc3fe829f00ee 0xe7c44c87c10cb6)) (q (w 0x1fec4028001057e 0x6402b803700c2 0x2b92012c0030faa 0x1dc3fa80838106) (w 0x1843fd80250fde 0x15c15f8037073e 0x343fb88050032 0x202c00187d50002))) (q (q (w 0x1fa44c088b68007 0x46a00cc863104e 0xdec1d240258006 0x226c25a80a702ae) (w 0xbc21c816d0a56 0x41ed8491037a 0xbe00186370802 0x3fa01bc7f30001)) (q (w 0x5342b340578006 0x1fe43f788810a26 0x136419583310092 0x1b4c3b7879f0a7a) (w 0x1ed43e087bb0dca 0x153c44c839f125a 0x17cc0c6829b0fea 0x943f38007100a)))) (q (q (q (w 0xc31b805716ee 0x1e01b87d516f2 0x12631b8267059d 0x5b4091846b097d) (w 0x16fc19283d500f2 0x20bc46c85770462 0x942a785f30002 0xc1ed80370c6e)) (q (w 0x7fc22b4057900a 0x18dc03c83f307e2 0x192030c003006e 0x55414340658602) (w 0x196c371876d00ca 0x11d4378874b0e86 0x7f4051806105d2 0x15c28980d10ffa))) (q (q (w 0x175c02487e70542 0x201433d840b0fde 0x1c05e80250002 0x15e00183db006e) (w 0x7d42bb81a50fe9 0x1f7c038849108ea 0xe7c46288630fce 0x10cc2d387b50ba6)) (q (w 0xafc1f185fd01a2 0x20142a785f300ae 0x1c05e8001004a 0xc1ed80370c6e) (w 0x102c230889a80af 0xe7c40240618c6e 0x18415f802f0fce 0xc01b80570ff6))))) (q (q (q (q (w 0x114c0ff402f804a 0x108c2f8848f0056 0x15c3fd8439005e 0xae00180370c6e) (w 0x1b043f78a370fcd 0xc0c3ba867b0092 0xbe2a784fb1106 0x75202bc40f06b1)) (q (w 0x15c1fd86f10882 0x1c5c1ba86990776 0x7c11982170cb6 0x29143b587750ee6) (w 0x142401184d90b16 0x12415087ef0fce 0x18dc2a7867b0816 0xfb4271802f0662))) (q (q (w 0xdc01587f9017a 0x20140018025000e 0xbc15f809e805f 0x1c01288050a9e) (w 0x1a14017c02b0ff2 0x15e01786288093 0x201402b839f0fcd 0x15e0128049057e)) (q (w 0x55c41288c50ca5 0xfe41a6864b07ae 0x198a030c42f0c6e 0x20fc41087ef0582) (w 0xcd455b85ed0fea 0x1dbc3cf84d9065e 0x1f043dd86e50da6 0xe5c36d84c30f6a)))) (q (q (q (w 0x10fc18b85fd125a 0x153c030845308ba 0xafc3fc80070002 0x142440280250092) (w 0x1fec02b86110fce 0xac0018037005e 0xde32d84428007 0xdc3ba40618e96)) (q (w 0xde14f8023028e 0x1012032c32f0f15 0x1842e584c30466 0x28c01b8a45003e) (w 0x1754011829f0122 0x415f8065084a 0x2ada00fc8050a9e 0x7c3f780bd0cee))) (q (q (w 0x1c02480030ffa 0x18443f380250a12 0x1fe401787fb00ae 0x93a001c80b0056) (w 0x641b540078a0e 0xc40288d5053e 0x1e640ae401f8002 0x23541ad801f0d6e)) (q (w 0xa7c0008003100a 0x10a42a2823e803f 0x1ff41f2805f0e86 0xc0008805003e) (w 0x8743cd401f8852 0xb042bb8261136e 0x6bc08f835b09ea 0x7c3f782110cee))))))) (q (q (q (q (q (q (w 0x23541208b770faa 0x151440687fb049e 0x20140018001000e 0xedc00b4007860e) (w 0x11942f288a907a6 0x1c205880d0c6a 0x1e000800d0fee 0x1dbc0018ab51009)) (q (w 0x3bc3fe40178f76 0x1ce43f3801715ee 0x1c3fd85f50f76 0x7e40280030a8a) (w 0x1f52012c1590645 0x183c160802503b6 0xefc2e5857f007e 0x288428d82610a7a))) (q (q (w 0x7c28384b71686 0x1ef4431876f0d5e 0x1fec2fa87b50f76 0x201400687f70a8a) (w 0x1c2f9800107be 0x7e18380030b42 0x2982012c4330fa1 0x10cc1ad8b7704fa)) (q (w 0x201412788d5003e 0x1ff200fc0030002 0x1f542a2801f0ece 0x1c001880516ee) (w 0x30c572401f8ff6 0x3c3fa801f0fde 0xc402824f11aa 0x400687f7000e)))) (q (q (q (w 0x67401f4007860e 0x11fc43d83c9077e 0x9cc15981850086 0x42eb854505aa) (w 0x201400184f90982 0x7da00fc7df06d6 0x54c1e0869d0ec2 0x76436b893b13ca)) (q (w 0x4bc15986e510c6 0x10a416a887b08f2 0x1b5a015c5d7026e 0x76453586e70f8e) (w 0x1d7c0a98a87137e 0x11e4015869b0e6a 0xb54159812f10f6 0x10a400f85e50fea))) (q (q (w 0x175c0018805026e 0x121a00fc0010fbe 0xf9c06e83550e16 0x1e54153811d0c26) (w 0x175c372877710c6 0x1304000857b04e6 0x1dac559402b900a 0x15141b183fb0056)) (q (w 0xae40282b30006 0x1ba419e83371041 0xf9420f80290f4e 0x13040c2802b0ffa) (w 0x440280030a8a 0x1c15987df04e6 0x101c0ef81a08053 0x85c54788550336))))) (q (q (q (q (w 0xae2eb88270dca 0x28c0158735141d 0x943fe83e5083e 0x17943fa82b30052) (w 0x7c31a884b0582 0x1fdc3fd8b510cfe 0x20340038363001a 0x43ef804b0fce)) (q (w 0x218c03f401f890a 0x4c51f4029904e 0x1e640e684d904d2 0x63c01486b70ed6) (w 0x15dc1ad843709ea 0x90428382d5136e 0xc40285450bae 0x8fc3e340138002))) (q (q (w 0x15145c38ac10053 0x400188050a0e 0x4e009801e8057 0x21ec09784790b45) (w 0x26dc2bf81370852 0x4c01587fc805f 0x175c16a802f0faa 0x18043fd80070a0e)) (q (w 0x7c00185450482 0x22aa009c001100a 0xb043fe8b870052 0x15a404b82351226) (w 0x141c0db80130fde 0x90430087fb000e 0x7c00185450002 0x25a009c7d7100a)))) (q (q (q (w 0x2012014c63500f6 0xae00180010f66 0xca4137822105fd 0xbe31a81651166) (w 0x411685e10751 0x1ff201bc0030b42 0x1f5414f808f004a 0xa8c16a8273005e)) (q (w 0x6dc01487ef0056 0x168400f87fb000e 0x343fb80130006 0x20341b5880d0002) (w 0x9043e588048027 0x960008003003e 0x2ba014c0930025 0x7c01487d51412))) (q (q (w 0x440680130136 0x20341b5827d004a 0x19dc2f180f8803f 0x7c3f78093156e) (w 0x2034009809b004a 0x34c3ea40138002 0x42c00b85170176 0x1ce43e0865b0a8a)) (q (w 0x1a543df87650f76 0xc4028007057e 0x1f9c3fd80130002 0xc55f8804802f) (w 0xb406c8816803f 0x1942012c1651102 0x2040ec833d002a 0x1b943dd82d501ae)))))) (q (q (q (q (q (w 0x1a543e086a10f6a 0x40018805057e 0x18342bb8660802b 0x6a4257840c8053) (w 0x343fb82c11096 0x217429882aa8057 0x96424984150cc2 0x1fd401482c10056)) (q (w 0x10cc0d3835b002a 0x943ea85a90ffa 0x175c00b801f0a2e 0x1fdc3f387df0096) (w 0x1a543da8863001a 0x40018805057e 0x5600380130ff6 0xe3c07189af0795))) (q (q (w 0x1b1c322873100a6 0x14f42bf81f10d8a 0x27741308201060a 0x3c50c879f0516) (w 0x1fec00a82410a0e 0x1b4c3da83630a8a 0x1abc3dd876f0f82 0x1c15f86950f7a)) (q (w 0x4c0008003100a 0xc3a00bc485002b 0x1364182857f007a 0x98458582010a7a) (w 0x904283800f13ba 0x1abc00a83ed002e 0x1eec3de86d30ede 0x4c15f86950f82)))) (q (q (q (w 0x201400185450002 0xfda003c00706c6 0x195c198867f0856 0x1fe43fd88830ee6) (w 0x20140018545000e 0x16ac1b383f68027 0x1e741a480130482 0x1dcc3b787770cae)) (q (w 0x15ec26088830ed6 0x168417780010a8a 0x1fe43fd83310006 0x19fa009c805000e) (w 0xc402824f0b06 0x563fd80070ff2 0x1ba00bc3bd0745 0x4cc1238021078e))) (q (q (w 0xa940f2801701da 0x1ba413982b303b2 0xb941608a070fea 0x93c33f82651096) (w 0x1f9c3ef80150c6a 0x400687f70a8a 0xcc400185a105de 0x201400387f90ff6)) (q (w 0x17940174015901a 0x5c05f87d4802f 0x1fdc2a285a104fa 0x444681b7001a) (w 0x90440280070ff2 0xdc01a40178006 0x5c3f7815f0ad2 0x6dc44685210c6a))))) (q (q (q (q (w 0x20144068013002a 0x343fb80030b42 0x1fec00387f90002 0x4c06f896e8027) (w 0xc40285450ff6 0x1214009c0070ff2 0x4c04980e4802b 0xbbc00a85450482)) (q (w 0x201400380030b42 0x8c09b8ae2802f 0x2adc3ea881302ee 0x5c3f78093060e) (w 0xf0c2d787a50cb6 0x168417788050a8a 0x90400980070ff2 0x1fba00bc003002a))) (q (q (w 0x1f540118575004e 0x106421d8ab70ffa 0x180c0c087f503ae 0x5c31a845f0bca) (w 0xc2d0880d002a 0x1fe4000800d0fee 0x10f200bc013000e 0x1fe43ea8023053e)) (q (w 0x5412080130126 0xc4028007002e 0x1c04187ee800f 0x5446a800f0fea) (w 0xc4028013002e 0xe000800d0fee 0xc1da40079746 0x2b6416089cc801f)))) (q (q (q (w 0x9dc35540139086 0x1f1200ac2890506 0xc2e84017849a 0x94c0998046803f) (w 0x10942ba40219416 0x4a443a40258046 0x2a9a013c9c9093e 0x452014c2e10636)) (q (w 0x144a015c56102ce 0x16fc2e18577093a 0x24b40f6402d87b6 0x279449d82b7100a) (w 0xc12f831f0582 0x6e453d402f8002 0xd600088051562 0x18d42f086090d21))) (q (q (w 0x1fdc0018037901a 0x7b201fc001001a 0x1b9447887870322 0xb542eb8003104e) (w 0xa72021c2730002 0x16fc24380d10aee 0x19241eb87570232 0xa9c0ee80e1009a)) (q (w 0xb54381869710aa 0x1a6c505876b04e6 0x10c39a8a0f0ffa 0x343fb867b0fde) (w 0xc3a682b70002 0x275c4e4892a808f 0x84008819109c6 0x23c445b8787005a))))))))) (q (q (q (q (q (q (q (w 0x11c37486dd0ef6 0x10c345869b0d6e 0x19ec02a87ef0bae 0x15342b686970e06) (w 0x201429985410a76 0xfc15b85f3001e 0x400687f70fea 0x62008c0030e9a)) (q (w 0xc3a680010efa 0x187417c4021904e 0x1fbc33d880b157a 0x1ed43fc84330042) (w 0xa442fe809f0ffa 0x1fdc001874d0022 0x3c0008805001a 0x463fa803f056e))) (q (q (w 0x343fb81f50ad9 0x3d2010c0010be6 0x5ec10380db0066 0x20942ae82e303e6) (w 0x1fdc001812702ae 0x21ba019c001001a 0x12fc24983dd0aba 0x183a021c4330972)) (q (w 0x169c23a855d12ba 0x210423883a702fa 0x1fe421980330086 0x1ce43b7885f0282) (w 0x1eec3bb88630d42 0x17d43fe87b50f82 0xc402880b0b0e 0x17cc00f800d0fee)))) (q (q (q (w 0x6dc00085d704fa 0x13440ca87e48087 0x110c16086fd06b2 0x7e439d89c90252) (w 0xfdc36d868d0a3e 0xcc41f785c30ca6 0x1fe426783bb06d2 0x20140a284e30a12)) (q (w 0x3c0db803f0be6 0x1fdc00187030faa 0x25e2023c001001a 0x1de427b85130eda) (w 0x11c1ed802d0b86 0xc40280430e06 0x84000800d0fee 0x4401f800f0faa))) (q (q (w 0x183c1ee861e805b 0x4b2021c2c105ca 0x1ddc42f827d10ba 0x1032023c8050002) (w 0x11c0bd80430952 0xcc3fc843306b6 0x1ce43b7885f0282 0x1eec3bb88630d42)) (q (w 0x17d43fe87b50f82 0xb431b86970ece 0x343fb8003100a 0x6dc00085d704fa) (w 0xfc00787d50042 0x2094021402d8022 0x5ec2b882e30766 0x1fe421980470bda))))) (q (q (q (q (w 0x1ce43b7885f0282 0x1ed43dd877710c6 0x202c2c385f50ffa 0x343fb8003100a) (w 0x42eb827d0be6 0x29fa019c7d5036e 0xda41f783c50d1a 0x14243fc84cf0776)) (q (w 0x17cc402814509c6 0x343fb8637036e 0x7ac03c8001003e 0x3c3ea80210066) (w 0xb40018011007e 0x11d409384ba8087 0x85c32d86f10196 0x283c05187350e7e))) (q (q (w 0xf6c32081fd0ffa 0x18dc03c81eb0086 0xc010802d0066 0x44000800d0fee) (w 0x863ea800f007e 0x63c3fe8aa90055 0x1a5c2b68ae50ece 0xc40284e70cf6)) (q (w 0x1fdc17087d50be6 0x1fbc016c001001a 0x46010803f0022 0x44010c00312fd) (w 0x249a008c0031746 0xbc32385c7018a 0xac4a1831b00ba 0xd443889dd05fa)))) (q (q (q (w 0x218c35087390ede 0x1eec15b86e50eee 0x1fd43fe87b50f82 0x8401687670bea) (w 0x118c405856d0a0e 0xc14f87ef0cf6 0x44402800d0fee 0x42f980070faa)) (q (w 0xc01b8003076a 0x1fec000800d0fee 0xe45d54011803e 0x175c008800300da) (w 0xae35c829f0002 0x20142a683371425 0x24ac00a402d8022 0xa2c28d89dd0cce))) (q (q (w 0x202c2b68507093e 0x1abc3b788270be6 0x1eec39c87850f7a 0xa7c08185d7100a) (w 0x43df8765001e 0x1ed400387d50852 0xaa00ac0110f82 0x20cc00683f7067a)) (q (w 0x1eec39c878510c6 0x1d94007829f0206 0x1f043da84290f7e 0x4400088050bf2) (w 0x542fa402b8b42 0x72a00ac5f30ada 0x32c46680390f72 0x1a3435c89c90252)))))) (q (q (q (q (q (w 0x4dc214800d0006 0x4414f80010bae 0x854439402f801e 0x1b240c8867903de) (w 0x186410785cf1032 0x1e144ca8473044a 0xbc40e883313d6 0x10a400788050006)) (q (w 0x42eb802d0022 0x89438d81f6805f 0x20cc3b289c908e6 0x1f1c3e6865b103a) (w 0x268c01684290f9e 0xce402800f0022 0xd6c05a853b016d 0x10a400084f709fa))) (q (q (w 0x444d1802d026e 0xba01ac805001e 0xcc01a802b056e 0x268c3fc80150b42) (w 0x1ff400787ef053e 0x84402813704e2 0x1c3ea80110002 0x57c53585fe802b)) (q (w 0x1d843e3855f137e 0x76c58285c707ce 0x17cc40583df0ada 0x8400a802d0852) (w 0x1c3ea80110002 0xb8442182f88057 0x9c43fe82b70fea 0x440008021026e)))) (q (q (q (w 0xc00a80070faa 0x19a419e8044802b 0xfdc03183cd0e66 0x1a8439c81f702a6) (w 0x29e43e087bb0ec2 0x168400a8a270bf2 0x10a4010802d0056 0x4440280030faa)) (q (w 0x1e003849b000e 0x1a200ac0030e99 0x19b4333878908f2 0x1dac0368785120a) (w 0x141c35b87350ebe 0xa7c139866f100a 0x4421482d5025e 0x1f5a015c0010bae))) (q (q (w 0x64015402d800e 0x9c43fe802d140a 0x268c3fc8001026e 0x4400787ef053e) (w 0x660108015100a 0x64015c55b1015 0x66003880d0006 0xf6422580290d21)) (q (w 0x8a40da82eb073a 0x5fc04289111086 0x6dc2c187f905f2 0x1fdc003880d001e) (w 0x2f400183ed001a 0x440282710ffa 0x540088021026e 0x2034001802b0032))))) (q (q (q (q (w 0x741b84001800e 0x400f87fa8007 0x2003c4cb0003 0xabc000400d8616) (w 0x465d68000801f 0x200ac1890001 0x136c0004019868a 0x7e0038340803b)) (q (w 0x2010c5190001 0x22400040298306 0x1e0038b3a8057 0x2016c8570001) (w 0x41c000402f94ba 0xd61bf80008067 0x201bc50f0001 0x67c00040398a22))) (q (q (w 0x10e41d8000807f 0x2022c2050001 0x2214000404787ea 0x1360dd80008093) (w 0x2029c4550001 0x19c000405795fa 0x60d6800080bb 0x25202fc9110e31)) (q (w 0x3ac07d40618072 0xf3a027c04f00b6 0xce1a783390066 0x1fec13680610ff9) (w 0x1f5202dc7ef001e 0x16e02d80658092 0x2b1a033c0290421 0x23f2034c4df0a92)))) (q (q (q (w 0x1fe402487d5053e 0x17e43e0865b00b6 0x1fbc0088067057e 0x1f9c00787fb101a) (w 0xa6c57a405b802a 0x4403087fd048a 0x1fec00a805b101a 0x11c1e7406d801e)) (q (w 0xd3c01b8339008f 0x1bc034880a80df 0x16c008806d0ff2 0x16e40680150fce) (w 0x8f45bb88370355 0x1d3400a87e71736 0x1fdc00587210faa 0x3c3fd880d00b6))) (q (q (w 0x4fc023405b8086 0x642e14047869e 0x6631b83db0e06 0x1d72001c3330005) (w 0x279400b830905ba 0x5e1c685370af2 0x11a034c0390001 0x1ac41f4047806e)) (q (w 0x1d9a001c42b0006 0x5c013406b809a 0x1a343cd87c7093e 0x284458287b5065a) (w 0xa7c2eb85f50ece 0xe5a00bc50b0856 0x1a5c1ed802b007e 0x1ff2013c05b1016))))))) (q (q (q (q (q (q (w 0x1fec013806100d6 0x5440687f3001e 0x17aa035c5ef0faa 0xf5c02e83ad104a) (w 0x15c017801d0276 0x3c4058697006e 0x22e4239401d80b6 0x7402680170bea)) (q (w 0x1ac3fc842b00ce 0x1fcc3f7805b0bde 0x1f9c406800f0ff6 0x1c9a00bc7d5002a) (w 0x1f2438389df13ca 0x1b6c36e83571066 0x1843fe8923052e 0x20342eb800f0ff6))) (q (q (w 0x543f387d5053e 0x5c3fa82d504e6 0x1ff2035c3630fde 0x1ac4058069011e) (w 0x3c3fd805b088a 0x1f9c3ea829f0fe6 0x1fd416a8273002a 0x285a034c7ef002e)) (q (w 0x1ac03087fd0906 0x3c3fd8069004e 0x1f9c3ea829f0fe6 0x1fd416a8273002a) (w 0x13a013c7ef002e 0xc9427783910452 0xf1402a85b70b62 0x1fcc34b80170816)))) (q (q (q (w 0xdc01780790022 0x202c0138391001e 0xd44001404f80b6 0x1f0420b88fb00ea) (w 0x1b6c34687130132 0x8ec26285fd0916 0x14cc0278413004a 0xdc008802f0536)) (q (w 0xa7c406805b1016 0x1fd400a87e70fde 0x9c3fc842b002e 0xe4400787fb0faa) (w 0x15e443188528007 0x1ed41de83c7038a 0x116450c83b1146a 0x9cc14d85490482))) (q (q (w 0x142c40687f505aa 0x11140018011004b 0xa7c00b80270ff2 0x1fbc00a87e70faa) (w 0x237c22383b08007 0x9cc14d8549004a 0x4440687f505aa 0x9c3fc8003003a)) (q (w 0x1fbc3ea829f002e 0x12400a87e70fe6 0xb0419140038086 0x1fec05087fd0286) (w 0x1fbc14f837d001e 0x1fd420580150fce 0x5e02d8003048a 0x1cc07d80870059))))) (q (q (q (q (w 0x102c1be80470976 0x3ea00ec05b0006 0x110425f80730ab2 0x11c007801d024a) (w 0xc122840b06fa 0xfcc1e7401d80b6 0x16c0018017003a 0xc18e40178faa)) (q (w 0x12ec1e983ce803b 0x96001805b06fa 0x209424b83790741 0x16c1be802502ce) (w 0x129450740258006 0x9e23a81250ffa 0x9423883b30069 0x1f5400b8027003a))) (q (q (w 0x3c3fd87ef0006 0x8ec422401d80b6 0x1fe402680110482 0x1f5414f8017003a) (w 0x2034023880b0fde 0x16c00180150fce 0xc12240178092 0x23845a88b9a803b)) (q (w 0x1f543a6801d0fea 0x203400b87f70016 0x202c3f7800f0ff6 0x10c02d8003008e) (w 0xf34105801e8007 0x218c37c8008802f 0xe404585f90f6a 0x4a00ecba3057e)))) (q (q (q (w 0x1f5400489950b8e 0x1ce4489835b035e 0x1eec3fe800710c6 0x1fec2fc810b0f6a) (w 0x19c15f8363001e 0x1ff2003c0030022 0x210c2a4842912a6 0x2a411a880b0faa)) (q (w 0xafc00382ed0066 0x3c3fd801100ce 0x2c03240078006 0x1fec00380098fee) (w 0x322003c80d001e 0x4dc011818b1182 0xb240cd80ad084e 0x2d8416082e10fea))) (q (q (w 0x196c39c87850052 0x1eec3fe86e510c6 0x17e408587b50f82 0x1fec213804b04fa) (w 0x4403382bf001e 0x21a426f400b8006 0x2c037880b04ae 0xc02580670022)) (q (w 0x203400380090ff2 0x8d2003c00f0ff6 0xc17088a1010a 0x113429981048017) (w 0xfc00083970826 0x202c34b83db0056 0x12c0db800f0ff6 0xc0338039000e)))))) (q (q (q (q (q (w 0x187401640018016 0x152414887fd0866 0x3c3fd87d50002 0x4403382bf000e) (w 0x72000c80d0006 0x402287fd0baa 0xc0338007101a 0x152414887fc8003)) (q (w 0x8d440587d51086 0x417680470152 0x1fec0338011057e 0x1c4068003001e) (w 0x600787fb0012 0x9ac03e805d00a1 0x6c44128aa307c2 0x1974016803100be))) (q (q (w 0x1c02581b7006e 0xc00880670002 0x29ac37281088027 0x171c19687c7078e) (w 0x286451a827b0f6a 0x24a45088b050a8e 0x1524120850b0bee 0x1f5421580131016)) (q (w 0x1fec00087f90096 0x4403382bf001e 0x203400587f50006 0x8c0e6400b8092) (w 0x1f04360850b0482 0x4e15f85490bfa 0x63c00980a90fa9 0xbb402382931016)))) (q (q (q (w 0x12c03380110016 0x1fe4003880d0006 0x3c3fd80090002 0x8400c40018086) (w 0x12ec21980048007 0x161ed865d097e 0x1a8447180e901ed 0xfa4240836f0076)) (q (w 0x1b6c34687c10b9e 0x17e4498827b10da 0x4dc00882bf14f2 0x40338429053e) (w 0x132410d84ea800f 0x191404e867106aa 0x1d543a987570e12 0x32c0948a67021a))) (q (q (w 0x1d8458b803b119a 0x9ec36d87790d1a 0x1c00882bf14f2 0x176c09b83fb06c6) (w 0x1fec2148197053e 0x1fbc3f3800100ce 0x1e00780150faa 0x26c401e8063002d)) (q (w 0x1ce444b815307ee 0x1f043dd87610d42 0xafc16685f914f2 0xb2004c0010852) (w 0x1fec00482ed1086 0x1f54008827d0fbe 0x19c1b18007001e 0x14fc1484007901a))))) (q (q (q (q (w 0x9143fa8193109a 0x54c07b803d0082 0x1a8400882bf05e6 0x4dc50787350e7e) (w 0x1f543fd87e70ffa 0x1c0338015001e 0x1e024880d0002 0x170c00d864100ad)) (q (w 0xf6c21985a7118a 0xa543f740098042 0x228c00281210246 0xeac1c9839508e2) (w 0x85c12e88c5104a 0x14cc39a80530b72 0x243fe83e3141e 0xc1ed8021057e))) (q (q (w 0x1c033880b0d2e 0x400787fb0faa 0xafc166800c8007 0xa7c3f740058002) (w 0xc00280108017 0x249c07e400380ce 0x243fe81fd07ca 0xc1be87fb1016)) (q (w 0x16033800f000e 0x1fbc3da81971051 0x13414985010bfa 0x5404c822b0fce) (w 0xc642bb84110b36 0x125c3fa83a1056e 0x10cc092882d048a 0xc033800706fa)))) (q (q (w 0x2600080050b42 0x8ac3f382930015 0xe8418c859b002a 0x494004882d092e) (w 0x1f54003837d0866 0x400285a10006 0x1ff420f8a68800b 0x9143fa82b7000a)) (w 0x3c00187fb0faa 0xe406804900ce 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,102),(1,16913080513),(6,40),(7,213),(8,44),(20,163),(22,146),(33,253),(36,153),(44,14228324417),(51,28),(99,19932356668),(175,140750441922743),(267,3383639),(275,12987079838376353071129),(358,38388006967746290453422121),(364,1022569908321459731210250272790),(374,106115691372670),(446,141300197212256),(528,7261949420227588158694346490978342),(829,132504104656992),(955,3383655),(993,532372554610990411323010080871),(1007,442408),(1073,3383679),(1109,1720444883154165822),(1307,10920936402533539455001),(1449,100609542119447),(1456,118210252169378),(1483,109958210052137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478605 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x1600087c316c1 0x22aa001c0430005 0x218c210840916a6 0xd4c23e82170eee) (w 0xc3fc40078002 0x1f540638a368013 0x2400882bf0fde 0x1240008067001a)) (q (w 0x2e021880c8013 0x1c3af40098012 0xb2003c7fd044e 0x1f7c0db8029000a) (w 0x1c002c00904fa 0x10b413e87df0ba6 0x1f5409b80030ff2 0x1e000800900ce))) (q (q (w 0x400882cd1015 0x1e0248006801b 0x1ff416c868b0191 0x10b409b8023000a) (w 0x1f7c3ea87f9172e 0x63c13e800300ce 0xbb414a80990526 0x1240008009000e)) (q (w 0x433d80088003 0x9f400687de8007 0x19c15f80030012 0xdf40af40038022) (w 0x4004800305da 0x162000c7f70016 0x248001001e 0x0)))) (w 0x0 0x0 0x0 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h46 h58 h60 h61 h64 h89 h90 h92 h94 h122 h124 h125
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u82 := (R (R (R (R u90 (R Z1336 u89 89) 90) u92 92) u94 94) u122 122)
  have u74 := (R (R (R (R u90 (R Z1337 u89 89) 90) u92 92) u94 94) u122 122)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3933 u60 60) u124 124)
  have u67 := (R (R Z3934 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u39 := (R (R Z4126 u60 60) u124 124)
  have u103 := (R (R Z4127 u60 60) u124 124)
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s2478605 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4153,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1098 u18 18),Z2188,(R u125 Z3187 125)⟩,⟨(R u1 Z398 1),Z1358,Z2392,Z3410⟩,⟨(R u7 Z713 7),Z1606,Z2654,Z3635⟩,⟨(R u82 Z897 82),Z1865,Z2817,Z3792⟩⟩,⟨⟨Z159,(R u71 Z1163 71),Z2228,Z3257⟩,⟨Z500,Z1411,(R (R Z2456 u46 46) u64 64),Z3458⟩,⟨(R u71 Z749 71),(R (R Z1654 u92 92) u94 94),(R Z2699 u124 124),Z3666⟩,⟨(R Z940 u3 3),(R u37 Z1912 37),Z2859,Z3830⟩⟩,⟨⟨Z267,Z1195,(R Z2273 u124 124),Z3318⟩,⟨Z552,Z1553,(R u57 Z2490 57),Z3515⟩,⟨Z776,(R Z1735 u33 33),Z2764,Z3716⟩,⟨Z979,Z2026,Z2910,Z3879⟩⟩,⟨⟨(R u7 Z337 7),Z1223,Z2368,Z3359⟩,⟨Z609,Z1580,Z2601,Z3578⟩,⟨Z801,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2791,Z3759⟩,⟨Z1028,Z2057,(R u125 (R u121 Z3136 121) 125),Z3993⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z4159 u60 60) u124 124),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1129,Z2195,Z3231⟩,⟨(R u65 Z424 65),Z1365,(R Z2408 u39 39),Z3430⟩,⟨(R u7 Z720 7),Z1614,Z2663,Z3645⟩,⟨(R u90 (R u82 Z905 82) 90),Z1869,(R Z2832 u39 39),Z3809⟩⟩,⟨⟨Z185,(R u71 Z1172 71),Z2236,Z3294⟩,⟨Z522,(R Z1472 u61 61),Z2464,Z3477⟩,⟨Z759,(R (R Z1658 u92 92) u94 94),(R Z2722 u61 61),Z3677⟩,⟨Z948,(R u101 Z1934 101),(R Z2881 u64 64),Z3837⟩⟩,⟨⟨Z289,Z1199,(R (R Z2299 u46 46) u61 61),Z3324⟩,⟨(R Z568 u10 10),Z1557,(R u57 Z2503 57),Z3525⟩,⟨Z780,Z1755,Z2768,Z3722⟩,⟨(R Z991 u18 18),Z2031,(R u57 Z2922 57),Z3883⟩⟩,⟨⟨(R u7 Z341 7),Z1227,Z2372,Z3380⟩,⟨(R Z625 u5 5),Z1584,Z2619,Z3593⟩,⟨Z805,Z1825,Z2795,Z3764⟩,⟨Z1038,(R u57 Z2074 57),(R u125 (R u121 Z3143 121) 125),Z4001⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),(R u7 Z1139 7),(R (R Z2219 u105 105) u123 123),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u90 (R u74 Z478 74) 90),(R (R Z1388 u89 89) u92 92),Z2414,Z3436⟩,⟨Z728,(R Z1629 u64 64),Z2676,Z3652⟩,⟨Z919,(R u101 Z1891 101),Z2839,Z3822⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1182,Z2251,Z3304⟩,⟨Z531,Z1504,Z2476,Z3500⟩,⟨Z768,Z1726,(R u101 Z2742 101),Z3694⟩,⟨Z961,(R u101 Z1938 101),Z2888,Z3866⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1205,(R u101 Z2317 101),Z3332⟩,⟨(R Z572 u10 10),Z1564,(R Z2562 u58 58),Z3531⟩,⟨Z788,Z1765,Z2772,Z3750⟩,⟨Z995,(R Z2036 u39 39),(R (R (R u57 Z2929 57) u58 58) u61 61),Z3940⟩⟩,⟨⟨(R u71 Z362 71),Z1234,Z2380,Z3386⟩,⟨Z652,Z1589,(R Z2643 u113 113),Z3613⟩,⟨Z811,Z1842,Z2800,Z3780⟩,⟨(R Z1049 u5 5),(R (R (R Z2140 u10 10) u46 46) u58 58),(R u125 Z3155 125),Z4053⟩⟩⟩,⟨⟨⟨Z154,(R u7 Z1148 7),Z2223,Z3245⟩,⟨Z493,(R (R Z1393 u89 89) u123 123),(R Z2434 u103 103),Z3446⟩,⟨(R u71 Z740 71),Z1641,Z2685,Z3658⟩,⟨Z928,Z1905,Z2850,Z3826⟩⟩,⟨⟨Z262,Z1189,Z2260,(R Z3311 u124 124)⟩,⟨(R Z540 u67 67),Z1514,Z2484,Z3509⟩,⟨Z772,Z1730,Z2757,Z3710⟩,⟨Z975,Z1957,Z2906,Z3875⟩⟩,⟨⟨(R u71 Z330 71),Z1213,Z2361,Z3338⟩,⟨(R Z597 u92 92),Z1569,(R (R Z2567 u18 18) u58 58),Z3572⟩,⟨Z796,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2783,Z3755⟩,⟨(R u82 Z1000 82),Z2053,(R u57 Z3013 57),Z3961⟩⟩,⟨⟨(R u71 Z368 71),(R u57 Z1253 57),Z2385,Z3395⟩,⟨(R (R Z678 u10 10) u46 46),Z1601,Z2648,Z3617⟩,⟨(R u82 (R u65 Z843 65) 82),Z1848,Z2808,Z3786⟩,⟨Z1076,(R (R Z2164 u105 105) u122 122),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64),(R (R Z4111 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4154,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1102 u18 18),Z2191,(R (R Z3210 u94 94) u122 122)⟩,⟨(R Z410 u10 10),Z1362,Z2394,Z3424⟩,⟨(R u7 Z714 7),Z1607,Z2657,Z3641⟩,⟨(R u90 (R u82 Z899 82) 90),Z1866,Z2821,Z3793⟩⟩,⟨⟨Z161,(R u71 Z1165 71),Z2230,(R Z3262 u123 123)⟩,⟨Z503,Z1447,(R Z2457 u46 46),Z3467⟩,⟨(R u71 Z751 71),(R (R Z1655 u92 92) u94 94),Z2700,Z3668⟩,⟨(R Z943 u3 3),(R Z1931 u46 46),Z2862,Z3831⟩⟩,⟨⟨(R Z269 u5 5),Z1196,(R Z2275 u124 124),Z3319⟩,⟨Z564,Z1554,(R u57 Z2493 57),Z3519⟩,⟨Z777,Z1749,Z2765,Z3718⟩,⟨Z980,Z2028,Z2911,Z3880⟩⟩,⟨⟨(R u7 Z338 7),Z1224,Z2369,Z3372⟩,⟨Z612,Z1581,Z2615,Z3579⟩,⟨Z802,Z1818,Z2792,Z3760⟩,⟨Z1030,(R Z2060 u103 103),(R u125 (R u121 Z3137 121) 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4162 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1132 7),Z2196,(R (R Z3232 u61 61) u64 64)⟩,⟨(R u90 (R u74 Z469 74) 90),Z1366,Z2409,Z3432⟩,⟨(R u7 Z722 7),Z1617,Z2666,Z3647⟩,⟨(R u90 (R u82 Z908 82) 90),Z1870,Z2833,Z3818⟩⟩,⟨⟨Z186,(R u71 Z1174 71),Z2238,Z3298⟩,⟨Z523,(R (R Z1494 u89 89) u94 94),Z2465,Z3479⟩,⟨Z761,Z1712,(R u101 Z2729 101),Z3689⟩,⟨Z952,(R u101 Z1935 101),Z2882,Z3841⟩⟩,⟨⟨Z293,Z1200,(R u101 Z2304 101),Z3327⟩,⟨(R Z569 u10 10),Z1560,Z2541,Z3527⟩,⟨Z782,(R (R Z1760 u66 66) u97 97),Z2769,Z3724⟩,⟨(R Z992 u18 18),(R Z2033 u39 39),(R u57 Z2926 57),Z3884⟩⟩,⟨⟨(R u7 Z343 7),Z1228,Z2375,Z3382⟩,⟨Z629,Z1585,Z2620,Z3594⟩,⟨Z806,Z1830,Z2796,Z3775⟩,⟨Z1041,(R u57 Z2080 57),(R u125 (R u121 Z3144 121) 125),Z4005⟩⟩⟩,⟨⟨⟨Z141,(R u7 Z1143 7),(R (R Z2220 u105 105) u123 123),(R Z3237 u61 61)⟩,⟨(R u90 (R u74 Z482 74) 90),(R (R (R Z1389 u89 89) u92 92) u123 123),Z2415,Z3437⟩,⟨(R u71 Z733 71),(R Z1630 u64 64),Z2679,Z3653⟩,⟨Z921,(R u101 Z1892 101),Z2841,Z3823⟩⟩,⟨⟨Z247,Z1183,Z2254,Z3305⟩,⟨Z532,Z1508,Z2480,Z3501⟩,⟨Z769,Z1727,Z2753,Z3696⟩,⟨(R Z964 u67 67),(R u101 Z1939 101),Z2893,Z3868⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1206,Z2356,Z3335⟩,⟨(R u74 Z573 74),Z1565,(R (R Z2563 u18 18) u58 58),Z3534⟩,⟨Z790,Z1773,Z2773,Z3752⟩,⟨(R Z996 u18 18),Z2048,(R u57 Z3010 57),Z3944⟩⟩,⟨⟨(R u71 Z364 71),(R u57 Z1248 57),Z2381,Z3388⟩,⟨Z654,Z1592,(R (R Z2644 u113 113) u123 123),Z3614⟩,⟨(R u1 Z823 1),Z1843,Z2802,Z3782⟩,⟨Z1051,(R (R Z2141 u10 10) u58 58),Z3158,Z4057⟩⟩⟩,⟨⟨⟨Z155,(R u7 Z1149 7),Z2224,(R u125 Z3251 125)⟩,⟨Z494,Z1399,Z2435,Z3451⟩,⟨(R u71 Z742 71),Z1642,Z2686,Z3661⟩,⟨Z932,(R u37 Z1906 37),(R Z2855 u103 103),Z3827⟩⟩,⟨⟨Z263,Z1191,Z2262,(R Z3313 u124 124)⟩,⟨(R Z541 u67 67),Z1515,Z2485,Z3510⟩,⟨Z773,Z1731,Z2758,Z3712⟩,⟨Z976,Z2011,Z2907,Z3876⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1215,Z2365,Z3339⟩,⟨Z599,Z1571,(R (R Z2588 u113 113) u122 122),Z3574⟩,⟨Z798,Z1799,Z2784,Z3756⟩,⟨(R Z1021 u92 92),Z2054,(R u57 Z3014 57),Z3964⟩⟩,⟨⟨(R u71 Z370 71),(R u57 Z1254 57),Z2386,Z3397⟩,⟨(R Z702 u94 94),Z1602,Z2650,Z3618⟩,⟨(R u65 Z849 65),Z1849,Z2811,Z3787⟩,⟨Z1079,Z2170,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R Z4137 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R Z4155 u60 60) u124 124),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u82 Z1103 82),Z2193,Z3211⟩,⟨(R u74 (R u65 Z415 65) 74),Z1363,Z2401,Z3425⟩,⟨(R u7 Z716 7),Z1609,Z2659,Z3642⟩,⟨(R u90 (R u82 Z901 82) 90),Z1867,Z2824,Z3795⟩⟩,⟨⟨(R Z163 u3 3),(R u71 Z1167 71),Z2232,Z3292⟩,⟨(R Z515 u3 3),(R Z1469 u61 61),(R (R Z2458 u46 46) u64 64),Z3469⟩,⟨Z754,(R Z1656 u94 94),(R u37 Z2703 37),Z3670⟩,⟨Z945,(R u101 Z1932 101),Z2871,Z3832⟩⟩,⟨⟨(R Z270 u5 5),Z1197,Z2276,Z3321⟩,⟨Z565,Z1555,(R u57 Z2497 57),Z3521⟩,⟨Z778,Z1750,Z2766,Z3719⟩,⟨Z988,Z2029,(R u57 Z2920 57),Z3881⟩⟩,⟨⟨(R u7 Z339 7),Z1225,Z2370,Z3373⟩,⟨Z618,Z1582,Z2616,Z3589⟩,⟨Z803,Z1819,Z2793,Z3762⟩,⟨Z1032,(R u57 Z2067 57),(R u125 (R u121 Z3138 121) 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4165 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1135 7),(R (R Z2217 u105 105) u123 123),(R (R Z3233 u61 61) u64 64)⟩,⟨(R u90 (R u74 Z472 74) 90),Z1367,Z2411,Z3433⟩,⟨(R u7 Z723 7),Z1627,(R Z2668 u60 60),Z3649⟩,⟨(R u82 (R Z913 u66 66) 82),(R u37 Z1885 37),Z2834,Z3820⟩⟩,⟨⟨Z187,(R u71 Z1175 71),Z2241,Z3299⟩,⟨Z525,Z1502,Z2470,Z3481⟩,⟨Z764,Z1723,(R u125 (R u101 Z2734 101) 125),Z3690⟩,⟨Z956,(R u101 Z1936 101),(R Z2883 u64 64),Z3854⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1201,(R u125 (R u101 Z2310 101) 125),Z3328⟩,⟨(R Z570 u10 10),Z1562,Z2544,Z3528⟩,⟨Z783,(R (R Z1761 u66 66) u97 97),Z2770,Z3733⟩,⟨(R Z993 u18 18),(R Z2034 u39 39),(R u57 Z2927 57),Z3885⟩⟩,⟨⟨(R u7 Z344 7),Z1230,Z2377,Z3384⟩,⟨(R Z647 u69 69),Z1586,(R (R Z2641 u113 113) u123 123),Z3596⟩,⟨Z807,Z1831,Z2798,Z3776⟩,⟨(R Z1046 u5 5),Z2117,(R u125 (R u121 Z3149 121) 125),(R (R Z4014 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z152,(R u7 Z1145 7),(R Z2221 u123 123),(R u125 Z3239 125)⟩,⟨(R u90 (R u74 Z485 74) 90),(R (R (R Z1390 u89 89) u92 92) u123 123),Z2418,Z3439⟩,⟨(R u71 Z736 71),(R Z1631 u64 64),Z2680,Z3654⟩,⟨Z922,(R u101 Z1901 101),Z2843,Z3824⟩⟩,⟨⟨Z259,Z1184,Z2256,Z3306⟩,⟨Z535,Z1509,Z2482,Z3505⟩,⟨Z770,Z1728,Z2754,Z3707⟩,⟨(R Z966 u67 67),(R u101 Z1940 101),Z2898,Z3873⟩⟩,⟨⟨(R u71 Z320 71),Z1210,Z2358,Z3336⟩,⟨(R u74 Z583 74),Z1566,(R (R Z2565 u18 18) u58 58),Z3545⟩,⟨Z791,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2780,Z3753⟩,⟨(R u82 Z997 82),Z2049,(R u57 Z3011 57),(R (R Z3957 u60 60) u124 124)⟩⟩,⟨⟨(R u71 Z365 71),(R u57 Z1250 57),Z2382,Z3390⟩,⟨(R (R Z674 u10 10) u46 46),Z1597,(R (R Z2646 u113 113) u123 123),Z3615⟩,⟨(R Z833 u18 18),Z1844,Z2804,Z3783⟩,⟨(R Z1072 u69 69),(R (R (R Z2142 u10 10) u46 46) u58 58),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64),(R (R Z4062 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z157,(R u71 Z1158 71),Z2225,(R u125 Z3252 125)⟩,⟨Z496,Z1400,Z2440,Z3452⟩,⟨(R u71 Z746 71),Z1652,Z2692,Z3663⟩,⟨Z935,(R u37 Z1908 37),(R Z2856 u103 103),Z3828⟩⟩,⟨⟨Z264,Z1193,Z2267,(R Z3315 u124 124)⟩,⟨Z546,Z1516,Z2486,Z3512⟩,⟨Z774,Z1732,Z2760,Z3713⟩,⟨Z977,Z2023,Z2908,Z3877⟩⟩,⟨⟨Z334,Z1217,Z2366,Z3351⟩,⟨Z602,Z1572,Z2594,Z3575⟩,⟨Z799,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2786,Z3757⟩,⟨Z1023,Z2055,(R u57 Z3015 57),(R (R Z3977 u60 60) u124 124)⟩⟩,⟨⟨Z386,Z1341,Z2388,Z3401⟩,⟨Z705,Z1603,Z2651,Z3619⟩,⟨(R u90 (R u82 Z892 82) 90),Z1850,Z2813,Z3789⟩,⟨Z1080,Z2175,(R (R (R Z3183 u46 46) u58 58) u61 61),(R (R Z4144 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4158,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1126 u94 94),Z2194,Z3230⟩,⟨(R u74 (R u65 Z418 65) 74),Z1364,(R Z2404 u39 39),Z3427⟩,⟨(R u7 Z719 7),Z1611,Z2660,Z3644⟩,⟨(R u82 Z903 82),Z1868,(R Z2829 u39 39),Z3801⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1171 71),Z2234,Z3293⟩,⟨(R Z519 u3 3),(R Z1470 u61 61),(R (R Z2461 u46 46) u64 64),Z3472⟩,⟨Z758,(R Z1657 u92 92),(R u37 Z2716 37),Z3674⟩,⟨Z947,(R u101 Z1933 101),(R Z2880 u64 64),Z3833⟩⟩,⟨⟨Z288,Z1198,(R u37 Z2291 37),Z3322⟩,⟨(R Z567 u10 10),Z1556,(R u57 Z2499 57),Z3524⟩,⟨Z779,Z1752,Z2767,Z3721⟩,⟨Z990,Z2030,(R u57 Z2921 57),Z3882⟩⟩,⟨⟨(R u7 Z340 7),Z1226,Z2371,Z3375⟩,⟨(R Z621 u5 5),Z1583,Z2618,Z3591⟩,⟨Z804,Z1823,Z2794,Z3763⟩,⟨Z1034,(R u57 Z2070 57),(R u125 (R u121 Z3142 121) 125),(R (R Z3996 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4166 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1137 7),(R Z2218 u105 105),(R (R Z3234 u61 61) u64 64)⟩,⟨(R u90 (R u74 Z476 74) 90),Z1384,Z2412,Z3434⟩,⟨(R u7 Z725 7),(R Z1628 u64 64),Z2674,Z3651⟩,⟨Z917,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2837,Z3821⟩⟩,⟨⟨(R (R Z188 u66 66) u67 67),Z1177,Z2250,Z3300⟩,⟨Z529,Z1503,Z2471,Z3483⟩,⟨Z765,Z1724,(R u125 (R u101 Z2740 101) 125),Z3691⟩,⟨Z958,(R u101 Z1937 101),(R Z2885 u64 64),Z3861⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1202,(R u125 (R u101 Z2316 101) 125),Z3330⟩,⟨Z571,Z1563,Z2553,Z3530⟩,⟨Z787,(R (R Z1763 u66 66) u97 97),Z2771,Z3739⟩,⟨(R Z994 u18 18),(R Z2035 u39 39),(R u57 Z2928 57),Z3886⟩⟩,⟨⟨Z360,Z1231,Z2378,Z3385⟩,⟨(R Z651 u69 69),Z1588,(R (R Z2642 u113 113) u123 123),Z3612⟩,⟨Z810,Z1837,Z2799,Z3778⟩,⟨(R Z1047 u5 5),(R (R Z2138 u46 46) u58 58),(R u125 (R u121 Z3150 121) 125),(R (R Z4047 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z153,(R u7 Z1146 7),(R (R Z2222 u105 105) u123 123),(R u125 Z3241 125)⟩,⟨(R u74 (R Z488 u66 66) 74),(R (R (R Z1391 u89 89) u92 92) u123 123),(R Z2432 u103 103),Z3443⟩,⟨(R u71 Z739 71),(R Z1632 u64 64),Z2683,Z3656⟩,⟨Z926,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2845,Z3825⟩⟩,⟨⟨Z261,Z1187,Z2258,Z3310⟩,⟨Z538,Z1510,Z2483,Z3508⟩,⟨Z771,Z1729,Z2755,Z3708⟩,⟨Z970,(R u101 Z1941 101),Z2901,Z3874⟩⟩,⟨⟨(R u71 Z321 71),Z1212,Z2359,Z3337⟩,⟨(R u74 Z587 74),Z1568,(R (R Z2566 u18 18) u58 58),Z3550⟩,⟨Z794,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2781,Z3754⟩,⟨(R u82 Z999 82),Z2051,(R u57 Z3012 57),Z3960⟩⟩,⟨⟨(R u71 Z367 71),(R u57 Z1251 57),Z2383,Z3394⟩,⟨(R (R Z675 u10 10) u46 46),Z1598,Z2647,Z3616⟩,⟨(R u82 (R u65 Z840 65) 82),Z1846,Z2806,Z3784⟩,⟨(R Z1075 u69 69),(R (R (R Z2143 u10 10) u46 46) u58 58),(R (R (R Z3180 u58 58) u61 61) u64 64),(R (R Z4076 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨Z158,(R u71 Z1161 71),Z2227,(R u125 Z3253 125)⟩,⟨Z499,Z1402,Z2444,Z3454⟩,⟨(R u71 Z748 71),(R (R Z1653 u92 92) u94 94),(R Z2697 u124 124),Z3665⟩,⟨(R Z938 u3 3),(R u37 Z1909 37),(R Z2858 u103 103),Z3829⟩⟩,⟨⟨Z266,Z1194,(R Z2272 u124 124),(R Z3316 u124 124)⟩,⟨Z551,Z1520,Z2487,Z3514⟩,⟨Z775,(R Z1734 u33 33),Z2762,Z3715⟩,⟨Z978,Z2025,Z2909,Z3878⟩⟩,⟨⟨(R u7 Z335 7),Z1222,Z2367,Z3353⟩,⟨Z605,Z1578,Z2600,Z3577⟩,⟨Z800,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2790,Z3758⟩,⟨Z1025,Z2056,(R u125 (R u121 Z3132 121) 125),Z3980⟩⟩,⟨⟨Z387,Z1346,Z2389,Z3408⟩,⟨(R u7 Z710 7),Z1605,Z2653,Z3620⟩,⟨(R u90 (R u82 Z895 82) 90),Z1852,Z2815,Z3791⟩,⟨Z1091,Z2177,(R u125 Z3186 125),(R (R Z4150 u60 60) u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
