import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2051553 : Store4 := (node (node (node (node (node (lf 17314365444) (lf 35737953558553) (lf 12913153249393756520478) (lf 3391789)) (node (lf 47832447000599) (lf 35738356228145) (lf 15638257865) (lf 3293535)) (node (lf 14966579355) (lf 1679437) (lf 1007699) (lf 109961632350236)) (node (lf 7181131819) (lf 9076798002144061571222) (lf 140204578824415) (lf 7181131819))) (node (node (lf 5167620109) (lf 1548349) (lf 1585320401457250336) (lf 3277119)) (node (lf 31337759285257) (lf 869299194305052832) (lf 16040943787) (lf 3211631)) (node (lf 35736342700049) (lf 15906480269) (lf 17114783975) (lf 136351656640566)) (node (lf 4228243495) (lf 123709622493337) (lf 141303956119745) (lf 4228243495))) (node (node (lf 5435957257) (lf 35738356244527) (lf 9445746396616225063072) (lf 3293511)) (node (lf 50031738724379) (lf 179226167279687) (lf 69826438324327) (lf 3424633)) (node (lf 123705863938193) (lf 1080987069898653840) (lf 136905708339416) (lf 117661166649416)) (node (lf 4362477585) (lf 14967087323) (lf 3227913) (lf 4362477585))) (node (node (lf 1220629) (lf 106115691405471) (lf 131407143297191) (lf 3391829)) (node (lf 8117288054694580748428) (lf 12101532530700077023240) (lf 62129856946225) (lf 3408255)) (node (lf 1324114369164197927) (lf 121510599237843) (lf 1144052309766652090) (lf 139652339056726)) (node (lf 1499191) (lf 105180088500219139439820828) (lf 3490073) (lf 1499191)))) (node (node (node (lf 4630618117) (lf 1405189058732695606) (lf 123710025195735) (lf 3178801)) (node (lf 10671562903) (lf 35738222010401) (lf 16712016073) (lf 3408225)) (node (lf 1318945) (lf 5436448781) (lf 679987) (lf 1277980)) (node (lf 7315267597) (lf 123709622509781) (lf 9445881521099733975230) (lf 7315267597))) (node (node (lf 13691486349) (lf 499771) (lf 141302345490653) (lf 3440961)) (node (lf 10330428900450345598984) (lf 1153027620096835744) (lf 7584194667) (lf 3342703)) (node (lf 87045020344130017658339344) (lf 62128917192777) (lf 16577781943) (lf 116560715481146)) (node (lf 11879702695) (lf 136904298930377) (lf 1157564758318907584) (lf 11879702695))) (node (node (lf 10805715081) (lf 35738356211743) (lf 15772475619) (lf 3490121)) (node (lf 12550643867) (lf 14362935495) (lf 13503584177088541573166) (lf 3539321)) (node (lf 123708011454617) (lf 6107619411) (lf 1007723) (lf 117661971955796)) (node (lf 12953460911) (lf 6510321755) (lf 3162383) (lf 12953460911))) (node (node (lf 1243008891927830532) (lf 140200686117047) (lf 9076870068535266164902) (lf 3359063)) (node (lf 2080595991) (lf 8560262142083443769540) (lf 13577312605488510992432) (lf 85772107743256)) (node (lf 126456052433063) (lf 972894631594852500) (lf 208915397312572) (lf 139653010145376)) (node (lf 30239992635415) (lf 123709890928797) (lf 3277083) (lf 30239992635415)))) (node (node (node (lf 1188989885118226436) (lf 94905178124558541550665754) (lf 1008928926708973726) (lf 3424567)) (node (lf 12282224791) (lf 11806208975238779568160) (lf 7449960547) (lf 3539297)) (node (lf 53328528793625) (lf 14027432133) (lf 2023635) (lf 139648446742556)) (node (lf 1351139265865924620) (lf 123709622509769) (lf 141304358969585) (lf 1351139265865924620))) (node (node (lf 1433745) (lf 4362575901) (lf 123709890896033) (lf 3547567)) (node (lf 119307817394313) (lf 46734412128261) (lf 893005) (lf 3457393)) (node (lf 123705863954589) (lf 12396716465226405969936) (lf 25233924200) (lf 131953878499386)) (node (lf 12819226795) (lf 9150593986187843240136) (lf 3252619) (lf 12819226795))) (node (node (lf 14027202705) (lf 69823216705591) (lf 61029942616135) (lf 3260747)) (node (lf 33537319477275) (lf 44535120453701) (lf 140203907735783) (lf 3391869)) (node (lf 8265006124671624773776) (lf 1745107) (lf 8523833435) (lf 131955623329876)) (node (lf 16174817457) (lf 6510321749) (lf 3293455) (lf 16174817457))) (node (node (lf 1286293) (lf 140200551866551) (lf 66527500755017) (lf 3539287)) (node (lf 6375596055) (lf 8560262142083443753096) (lf 132507057660081) (lf 116558433779736)) (node (lf 11879637129) (lf 47834326425623) (lf 69827243663423) (lf 2080894)) (node (lf 11437233557518980268054) (lf 1826911) (lf 3178785) (lf 11437233557518980268054)))) (node (node (node (lf 13490135177) (lf 1126004373065261226) (lf 53332690051105) (lf 3277113)) (node (lf 18143619768341) (lf 106115691421873) (lf 15906726115) (lf 3506535)) (node (lf 53328528777241) (lf 15906480325) (lf 17114800375) (lf 117659958689846)) (node (lf 7449485359) (lf 119311441666201) (lf 141304358904001) (lf 7449485359))) (node (node (lf 1140957193) (lf 12953559197) (lf 9445746397716005191888) (lf 3162439)) (node (lf 972865490711134344) (lf 13691846853) (lf 1957999) (lf 3424627)) (node (lf 88521223381137) (lf 132505178546321) (lf 141303956299993) (lf 1572928)) (node (lf 16040583343) (lf 6241869907) (lf 3449251) (lf 16040583343))) (node (node (lf 1728661) (lf 69823216672799) (lf 13208364209916567371846) (lf 3211601)) (node (lf 85837127663781805736280084) (lf 57729796874309) (lf 1144046262788374702) (lf 3506557)) (node (lf 1368103) (lf 1531274456545771588) (lf 17114816731) (lf 1753174)) (node (lf 3691405347) (lf 6510321693) (lf 3227927) (lf 3691405347))) (node (node (lf 14295441557) (lf 9371806279240076607646) (lf 132506789404873) (lf 3277149)) (node (lf 10805829783) (lf 1794253) (lf 9445818464107209818288) (lf 136349643374616)) (node (lf 1400875) (lf 1540282755446259734) (lf 1720444884831944766) (lf 139654620758136)) (node (lf 104465886920854) (lf 53332690001951) (lf 3227943) (lf 104465886920854))))) (node (node (node (node (lf 872488965) (lf 66524816023607) (lf 12913288357932669026334) (lf 3440941)) (node (lf 1252030385236410391) (lf 35738356228129) (lf 136905372803273) (lf 3318163)) (node (lf 12819095703) (lf 5436448837) (lf 1007667) (lf 116558702215196)) (node (lf 15704899755) (lf 9076770979996205891734) (lf 140203773386943) (lf 15704899755))) (node (node (lf 9887797112474236461060) (lf 35738222026781) (lf 1585320401323032608) (lf 3350935)) (node (lf 10330320810210796666888) (lf 1153027620231151792) (lf 15772442795) (lf 3244399)) (node (lf 53328528744465) (lf 1712209) (lf 17114783959) (lf 139650191573046)) (node (lf 7449468967) (lf 136903762026697) (lf 141303419248833) (lf 7449468967))) (node (node (lf 3288604689) (lf 35738356244511) (lf 1859683) (lf 3342663)) (node (lf 1270064574955225115) (lf 179227241021511) (lf 69826438324271) (lf 3449251)) (node (lf 123708011454621) (lf 1728595) (lf 140754200363224) (lf 1638472)) (node (lf 7583834161) (lf 14967070875) (lf 3326217) (lf 7583834161))) (node (node (lf 46731190542357) (lf 140200686117051) (lf 9076870068535266394310) (lf 3424597)) (node (lf 8117414157133615939732) (lf 119310502125705) (lf 62129856716849) (lf 3441023)) (node (lf 12282355879) (lf 121510330671253) (lf 8255283293) (lf 1835104)) (node (lf 31339772796951) (lf 123709890978005) (lf 3522841) (lf 31339772796951)))) (node (node (node (lf 4630683653) (lf 1405189058262908952) (lf 140202833862871) (lf 3309873)) (node (lf 12282175639) (lf 35737953509409) (lf 1925227) (lf 3440993)) (node (lf 18144022470681) (lf 7315497029) (lf 1666398938913718322) (lf 126454307012636)) (node (lf 1351112876781551628) (lf 119311441764553) (lf 9445881521099197104318) (lf 1351112876781551628))) (node (node (lf 385041) (lf 4094124061) (lf 123709890961617) (lf 3473729)) (node (lf 10330428900450345582600) (lf 1613893) (lf 893035) (lf 3375473)) (node (lf 87046200935750735069642768) (lf 53331750363153) (lf 16577650871) (lf 117660227125306)) (node (lf 12819243183) (lf 123709622395033) (lf 3187075) (lf 12819243183))) (node (node (lf 14026940553) (lf 69823350956087) (lf 15705358563) (lf 3162443)) (node (lf 12550660251) (lf 15436677319) (lf 13503584176538450182190) (lf 3187075)) (node (lf 123708011454609) (lf 1522266157846528083) (lf 1007707) (lf 123159530176596)) (node (lf 16174686383) (lf 6241869909) (lf 3211535) (lf 16174686383))) (node (node (lf 10537345173) (lf 140200686117039) (lf 1908841) (lf 3408215)) (node (lf 4228112411) (lf 8560226109437932765320) (lf 13577312605488510795824) (lf 100065759117336)) (node (lf 1450151) (lf 990909030104334484) (lf 1711434935858593852) (lf 1884262)) (node (lf 34638307581975) (lf 123709890863261) (lf 3326235) (lf 34638307581975)))) (node (node (node (lf 10268844169) (lf 94905178124558541550600218) (lf 1144037465621479582) (lf 3506487)) (node (lf 14429905047) (lf 11806208975238779502624) (lf 7449960491) (lf 3228003)) (node (lf 53330676293663) (lf 14832771277) (lf 2056403) (lf 102266795671606)) (node (lf 1351139265865973772) (lf 136904298930391) (lf 141304358969569) (lf 1351139265865973772))) (node (node (lf 1433759) (lf 499741) (lf 141302345474209) (lf 3178821)) (node (lf 720660063086346376) (lf 1459208065542299652) (lf 16108069098) (lf 3482023)) (node (lf 106113677910169) (lf 114912724066449) (lf 206716307046456) (lf 116561118134336)) (node (lf 16040452267) (lf 8265118743802991411352) (lf 3285391) (lf 16040452267))) (node (node (lf 7674638256168252833928) (lf 69823216705583) (lf 61029808365639) (lf 3293515)) (node (lf 33537319477269) (lf 40136939708425) (lf 132507192058031) (lf 3416479)) (node (lf 2886000675) (lf 1761491) (lf 8523833403) (lf 136353669906516)) (node (lf 16174686353) (lf 53332555767837) (lf 3326223) (lf 16174686353))) (node (node (lf 1745045) (lf 140200551833775) (lf 66528037642313) (lf 3359067)) (node (lf 6375858207) (lf 745549) (lf 9445818464107210014928) (lf 117657945423896)) (node (lf 1450121) (lf 1540282755446358086) (lf 69826438225983) (lf 136354877866086)) (node (lf 11437260579116744491030) (lf 53332690034775) (lf 3211553) (lf 11437260579116744491030)))) (node (node (node (lf 109961364504713) (lf 1126004373065261210) (lf 53332555735073) (lf 3359035)) (node (lf 31337759301653) (lf 106115691421857) (lf 16846266603) (lf 3342697)) (node (lf 35736342732817) (lf 13758931085) (lf 16712130791) (lf 123157516910646)) (node (lf 3154468903) (lf 136903762043033) (lf 141304358772929) (lf 3154468903))) (node (node (lf 2214731789) (lf 105565801365660) (lf 9445746397716005191840) (lf 3211591)) (node (lf 972865490711117960) (lf 14228750533) (lf 69826572574827) (lf 3252619)) (node (lf 106113677893785) (lf 132506252353681) (lf 1153058410315186392) (lf 136352327729216)) (node (lf 1450033) (lf 6376087579) (lf 3547567) (lf 1450033))) (node (node (lf 1269911) (lf 96114251522628260181950494) (lf 13208364209916567371814) (lf 3260753)) (node (lf 85837127663781805736230924) (lf 44535120437257) (lf 1144045712696983726) (lf 3539325)) (node (lf 56628540137507) (lf 1531274456545771540) (lf 17114816699) (lf 126458199326806)) (node (lf 3959840803) (lf 6241820749) (lf 3277079) (lf 3959840803))) (node (node (lf 14295474325) (lf 1581121) (lf 16175145191) (lf 3162463)) (node (lf 12819112095) (lf 1925325) (lf 9445818464106941382832) (lf 100066027552796)) (node (lf 3959808043) (lf 119311441649815) (lf 1720444884026638398) (lf 3959808043)) (node (lf 135252682399910) (lf 69825498701855) (lf 3309863) (lf 135252682399910))))) (node (node (node (node (lf 1409359877) (lf 66524279136281) (lf 12913288357932668993566) (lf 3457325)) (node (lf 1252047977422454807) (lf 35738356162593) (lf 16712081641) (lf 3342687)) (node (lf 14966579351) (lf 6241787981) (lf 811091) (lf 117658213859356)) (node (lf 7315267627) (lf 9076798002144061472918) (lf 9445881521099734106334) (lf 7315267627))) (node (node (lf 112710479126669) (lf 4362575931) (lf 123710025212121) (lf 3375425)) (node (lf 10330428900450345598996) (lf 1153027620231151776) (lf 1941613) (lf 3285391)) (node (lf 53330676293657) (lf 53331750395977) (lf 17114783927) (lf 105565599039546)) (node (lf 7449600047) (lf 119311307448473) (lf 1157564758855909600) (lf 7449600047))) (node (node (lf 5436088337) (lf 69823350956091) (lf 7181459491) (lf 3375433)) (node (lf 1270064576834289691) (lf 179227241136199) (lf 69826438291503) (lf 3473785)) (node (lf 106113677861009) (lf 5839167571) (lf 2056315) (lf 131954818023496)) (node (lf 62126769446929) (lf 1810525) (lf 3178765) (lf 62126769446929))) (node (node (lf 46730922074117) (lf 106115691372719) (lf 8781695141208057757862) (lf 3490133)) (node (lf 4228128799) (lf 128106595131529) (lf 62129722499121) (lf 3506559)) (node (lf 15503581351) (lf 990910679573217476) (lf 208915397443676) (lf 131956428636256)) (node (lf 34638441930775) (lf 121510733455517) (lf 3195163) (lf 34638441930775)))) (node (node (node (lf 1122313) (lf 1531963) (lf 123710025162911) (lf 3359031)) (node (lf 14429659287) (lf 96716463925156082222497824) (lf 7449976939) (lf 3490145)) (node (lf 35736342749213) (lf 5167947789) (lf 2056439) (lf 131951865233436)) (node (lf 1351139265865973802) (lf 136903762043093) (lf 9445881518900173848766) (lf 1351139265865973802))) (node (node (lf 148437157003280) (lf 4362575901) (lf 141302345474265) (lf 3506497)) (node (lf 119307817394327) (lf 46734412161093) (lf 7584194637) (lf 3408241)) (node (lf 88521357631641) (lf 62128917192721) (lf 9372063017957162926262) (lf 123157785346106)) (node (lf 16040468655) (lf 136904298930329) (lf 3195139) (lf 16040468655))) (node (node (lf 11879587985) (lf 69823350956079) (lf 1892455) (lf 3195211)) (node (lf 981886983952629915) (lf 15436792007) (lf 132507192090855) (lf 3219847)) (node (lf 7084274890716363292816) (lf 14430150867) (lf 1007675) (lf 1736788)) (node (lf 132504104607919) (lf 51133398294557) (lf 3244303) (lf 132504104607919))) (node (node (lf 1253525) (lf 140200686117023) (lf 66528037642343) (lf 3424599)) (node (lf 6375596059) (lf 8560262138234951729288) (lf 13577312604388730732592) (lf 102264782405656)) (node (lf 1368201) (lf 990910679573102740) (lf 208914457788476) (lf 1966192)) (node (lf 11437260579666835947558) (lf 1008927827197264028) (lf 3522845) (lf 11437260579666835947558)))) (node (node (node (lf 110511187435657) (lf 138001528627387) (lf 1144036915530088606) (lf 3522871)) (node (lf 118209782210711) (lf 11806208975238511067168) (lf 109412288176133265261609002) (lf 3359079)) (node (lf 18143888220177) (lf 15906513101) (lf 1859795) (lf 105565330604086)) (node (lf 1433647) (lf 123709622509721) (lf 141304358969537) (lf 1433647))) (node (node (lf 11678236816) (lf 12953559227) (lf 123709622460577) (lf 3195205)) (node (lf 972865490711134356) (lf 1459212463857246212) (lf 15906717900) (lf 3359091)) (node (lf 123705863954585) (lf 132506252353741) (lf 25233924152) (lf 117660629778496)) (node (lf 12819226791) (lf 9150562459341049888920) (lf 3350935) (lf 12819226791))) (node (node (lf 1237141) (lf 69823216705567) (lf 56631493189671) (lf 3342667)) (node (lf 51131384602653) (lf 57729796874311) (lf 140203907735727) (lf 3441021)) (node (lf 6644097059) (lf 1744981) (lf 8255135803) (lf 139652204838996)) (node (lf 132504104607889) (lf 6510321741) (lf 3195157) (lf 132504104607889))) (node (node (lf 10537345173) (lf 140200551833759) (lf 1621361844068098150) (lf 3391835)) (node (lf 86441664369572614550798358) (lf 876635) (lf 9445818464107210014896) (lf 1245208)) (node (lf 1908873) (lf 1540282755446358038) (lf 1720444884832075870) (lf 136355548954736)) (node (lf 135802505322663) (lf 69825498701915) (lf 3359011) (lf 135802505322663)))) (node (node (node (lf 1946296333) (lf 1126003273486385306) (lf 1585320401457348688) (lf 3391803)) (node (lf 31338296188951) (lf 141300197744829) (lf 16040943843) (lf 3359083)) (node (lf 53328528777233) (lf 15906611405) (lf 16712130775) (lf 1490998)) (node (lf 4228243499) (lf 123709622493385) (lf 141303956250849) (lf 4228243499))) (node (node (lf 5435957261) (lf 1564735) (lf 9445746397716005126304) (lf 3227975)) (node (lf 1269787) (lf 1630279) (lf 69826572574823) (lf 3375481)) (node (lf 123705863938201) (lf 1008921229187940496) (lf 140754200477928) (lf 139650862661696)) (node (lf 4362477615) (lf 6107586587) (lf 3383707) (lf 4362477615))) (node (node (lf 1728663) (lf 106115691405495) (lf 13208337187768711561254) (lf 3195219)) (node (lf 103914654638235) (lf 57729259970569) (lf 1974385) (lf 3359103)) (node (lf 1324087980348203042) (lf 1531270608053633044) (lf 16846250171) (lf 131955757547606)) (node (lf 1548437) (lf 6241820701) (lf 3375385) (lf 1548437))) (node (node (lf 1237015) (lf 35738356260921) (lf 136904835915977) (lf 3211615)) (node (lf 14966595743) (lf 1925339) (lf 9445818463007429755056) (lf 102265050841116)) (node (lf 3959775267) (lf 9076798002144061571270) (lf 141304358887615) (lf 3959775267)) (node (lf 135252682399894) (lf 69825364451415) (lf 3326247) (lf 135252682399894))))) (node (node (node (node (lf 4630585349) (lf 66524816023577) (lf 12913288357382577635358) (lf 3522861)) (node (lf 1252047979033116695) (lf 35738222010417) (lf 16175145161) (lf 3375457)) (node (lf 14966841503) (lf 7315529805) (lf 811059) (lf 123155772080156)) (node (lf 7315365937) (lf 9076798001593970114710) (lf 9445881521099734106302) (lf 7315365937))) (node (node (lf 13691388045) (lf 4094124061) (lf 123710025212113) (lf 3408193)) (node (lf 10330428896601853558792) (lf 1153027620231053472) (lf 7584194667) (lf 3309935)) (node (lf 53330676293649) (lf 62128917192781) (lf 16577781975) (lf 109963645616186)) (node (lf 11879702699) (lf 136903762026649) (lf 1157564758855778496) (lf 11879702699))) (node (node (lf 5436219409) (lf 35738356211759) (lf 1594332549051342882) (lf 3424585)) (node (lf 10671595675) (lf 127008023060679) (lf 13503521126143666995246) (lf 3506553)) (node (lf 123705863905425) (lf 6107603027) (lf 1040507) (lf 136352864600136)) (node (lf 11216124835161333678096) (lf 53332555817045) (lf 3326221) (lf 11216124835161333678096))) (node (node (lf 46731190509573) (lf 106115691372703) (lf 9076843046387410583718) (lf 3539285)) (node (lf 6375612447) (lf 119311039013001) (lf 13577312605488510992464) (lf 3539327)) (node (lf 15503646887) (lf 990910679573217428) (lf 208915397443644) (lf 136354475212896)) (node (lf 34638307680279) (lf 123709890928845) (lf 3244315) (lf 34638307680279)))) (node (node (node (lf 40133852209157) (lf 94905178124558541550665770) (lf 140202833862815) (lf 3408183)) (node (lf 118209782161559) (lf 11806208975238779568176) (lf 7315742763) (lf 3514795)) (node (lf 35736342749209) (lf 7315628109) (lf 2023651) (lf 136349911810076)) (node (lf 1351139265060618252) (lf 119311441764505) (lf 9408965512754617893054) (lf 1351139265060618252))) (node (node (lf 1302673) (lf 532541) (lf 123709890961569) (lf 3522881)) (node (lf 88520954912905) (lf 46734143692805) (lf 925805) (lf 3441009)) (node (lf 106113677910173) (lf 12396644407632368042000) (lf 2039929) (lf 1523770)) (node (lf 11745452199) (lf 136903761928345) (lf 3227907) (lf 11745452199))) (node (node (lf 14027071633) (lf 69823350956063) (lf 57731273482311) (lf 3244363)) (node (lf 1286173) (lf 1646665) (lf 140203907735787) (lf 3375485)) (node (lf 8264866511433774596240) (lf 14698586323) (lf 8523833451) (lf 126458065109076)) (node (lf 12953460881) (lf 6241869853) (lf 3260687) (lf 12953460881))) (node (node (lf 14295441557) (lf 105015911309487) (lf 62129454243913) (lf 3490135)) (node (lf 4228112407) (lf 8560262142083443769480) (lf 132507057856721) (lf 105563317338136)) (node (lf 1908903) (lf 1761367) (lf 2089087) (lf 2031736)) (node (lf 11437260579666835947542) (lf 995415378645057692) (lf 3522847) (lf 11437260579666835947542)))) (node (node (node (lf 13490069641) (lf 855787295844155546) (lf 1843297) (lf 3211577)) (node (lf 1253401) (lf 11806208974138999439392) (lf 16040960235) (lf 3424615)) (node (lf 35736342732825) (lf 14832738501) (lf 137455464104146) (lf 116560447045686)) (node (lf 4228259887) (lf 136903762043081) (lf 141304358904033) (lf 4228259887))) (node (node (lf 1187857) (lf 12685107357) (lf 141302345375905) (lf 3227973)) (node (lf 972861642219094152) (lf 117111747322053) (lf 16108069068) (lf 3391859)) (node (lf 123708011454623) (lf 132506252353737) (lf 206716307046456) (lf 123158187999296)) (node (lf 16040452263) (lf 6376104027) (lf 3416479) (lf 16040452263))) (node (node (lf 1269909) (lf 69823216672815) (lf 61029808136231) (lf 3178833)) (node (lf 85837127537679366701088780) (lf 44535120453641) (lf 1080995317913796782) (lf 3473789)) (node (lf 10699552943005631823907) (lf 51132995624981) (lf 17114816747) (lf 123159664394326)) (node (lf 3959873587) (lf 53332555702301) (lf 3211543) (lf 3959873587))) (node (node (lf 117108525703317) (lf 9371810785588751483038) (lf 136905372803303) (lf 3490139)) (node (lf 10805829787) (lf 181426532859980) (lf 8892402629997261095088) (lf 131951596797976)) (node (lf 127555161342088) (lf 1540278906820018198) (lf 1720444884832075838) (lf 139654083887216)) (node (lf 135802505322647) (lf 69825498701911) (lf 3522851) (lf 135802505322647)))) (node (node (node (lf 1946263557) (lf 1126004372998013082) (lf 1585320401457348640) (lf 3522875)) (node (lf 31338296188949) (lf 106115557105825) (lf 16846282987) (lf 3457387)) (node (lf 53330676293661) (lf 14832738445) (lf 16712130743) (lf 131953610063926)) (node (lf 7449468971) (lf 136904298930389) (lf 141303956250817) (lf 7449468971))) (node (node (lf 3288473609) (lf 35738356244535) (lf 9445746397715736690848) (lf 3260743)) (node (lf 32437673631771) (lf 56630687899719) (lf 69826572574767) (lf 3408249)) (node (lf 106113677893777) (lf 1080978823225868432) (lf 140754200477912) (lf 116561655005256)) (node (lf 62126769446959) (lf 104576584825608357357961242) (lf 3178761) (lf 62126769446959))) (node (node (lf 115459056910484) (lf 106115691405487) (lf 13208364209366475784230) (lf 3375445)) (node (lf 121508719763613) (lf 12101532530700077023300) (lf 62129856946281) (lf 3383707)) (node (lf 1324114368627269666) (lf 1531274456545656852) (lf 16846119099) (lf 136353804124246)) (node (lf 1540244) (lf 6241755165) (lf 3408153) (lf 1540244))) (node (node (lf 30238650343447) (lf 35738356260897) (lf 16712016103) (lf 3277151)) (node (lf 12819095707) (lf 15705260236) (lf 1007715) (lf 105563585773596)) (node (lf 7181000739) (lf 8191327264458147414166) (lf 141304358756543) (lf 7181000739)) (node (lf 135252212498582) (lf 69825364418591) (lf 3375405) (lf 135252212498582))))))
set_option maxRecDepth 524288 in
private def p2051553 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1b0c32346538da6194a2f7c6d30bdd1876369861c8beb1a3c2fa466f8d1e19ba324c68f0c9117de35985f68cbb1acc35844958dbe12521dfc6df077d174636f85d08a171ae428546538d6e142a24ac69d092917de34f8494888f1a4c22343bf8ce60efa2fac677077d17be33a83be869719741a542f78ca60bda0abc5f702ad17462fa815681eb17bc07a402d8ba200b22e4c5c9005917362e6802c90ab08bc42a4895890e225221bc04f086d20ce0eb88329107167444141b3836622623e7c8810ad1118e29382c708c519f61a2808106e9173e2e7802c8b5b0bdc3e7867c800316b4000461f8c62187a30dc6df0c351ff602687fc917f151c2db85648c87024c0fe45e78dbe190a2d7c0c3000216bc2f3464d85ee131c32686cd0d4122f63df86bc812b14ac04a81fc9177102c2c748b990fa15a245bc08f06fd22d600c80ba9167133c2c348b18f0215922f8c46d0a610ff61ff83fd0fa10e161c2802c85a310741688372825300b409483858b921b2c2f84279806200bc13c437f86fe14441c248af8a8e15a22e7c6a50b9d0fbe06783ee9053148c205839110521622456c07d03e122ae0468380901b0d141ad46d1901a1b42454c08b0165229e27d84fd063a125c17f47ff862e0c4c174426584ce099401a47f7839e1fda360c6690d79163600980528b171634286858a8ccb19943ff856c8cc31b0435f86c30da61b5433088a58ad2228e280835891430d141bb489f895e1db244ec547113716dc2b448998942060a44bc0c901c522560e98893802e05da448c34907e60dca3f8c5470af118de35d86368d5f00640bb46358d821b0c35745f3825218d436685f28b831aec2e047eb8fd60d62336c41f0fe219b23fac7f50da1223e2a6888d87b215a232ac65505ed222e28f81fc911308dc40f45e18bc21a3c36385348ff707fc0fe81b50ff516de2db86d0910f05b40fc48358f2a20d42b448858a1a07ea176c3af09120064176479587a20d6a146c201047e075c146879510ed220e24183a90a852206280835a90ff15ac43ec83506b521ee1c9853e90f3159c3e184ec90ef02040f748758232108a2f1c7ff0bc116ee2dd85e290e70e7c29f45cb8b9600b2438c07903bd21be03d81de90db0d1429b87eb06b521ae02a81de90d30ca42114867812607fa327c64f05ed219608b82908f5b1eb43304863868a0d62430c489075e150242fc125014921761cd853e90b70eb429f4859811e07f233cc4710a6d194633c85b385ee16cc32847a7826a1e9a42bc08f03fd21560e184af10a920762a68251103a159a42ac54d047e159c3cd828e90a7151c1fb83d10af2206c2b448518f2a0a3a427c1250f96159a334c6df0cd12136016825b0b9e1a94310484b8f02159a07ec0fd1093013401a484782120a42422c24b051d1eae3d5861a893f127c28b4843839600d2420c48709f907360ea81cd0069192e02681ad006916ae2d5864b05ed20fe2a38566820304041e18412907b0d141ba483b8aa6083a41cc5030af120de0db81ad02ed20d636a86638d86198a21bc0f9086d20ce12881ee9063140c2b4482f897a139a416c64d05ed20ae20585230b1120a6289838084c3097c130482787ee15e2407c0f70436087407d880e904b09c40fe482382c609bc0fc48218912204240fc07103bd16de2db86bf0a6920762bc881b8f7e1b3a40cc26b04da00d240bc3d1084520560b180349027072c0bb4811875e150a407c1b1006916e62dc86c10a6118fe352863e901b16dc35f85309017156c10f48098c021afa403c2970c5318a4402c5b90d8214d2401c5010ad1200628d851d059910de21b815084c3098401a47f982c61fe23ffc68f0db11ff60d587fb81f600d23fcc26503f117b62dd85ec8c0b1b5c35986048fef072401a47f58b6e1a2421147f385de0bb418882ba8fe316e434547ef8816148c1c047ed87a60d7a2f2c6cd0bc9180636986008fd71e3435f47e986a2017a3f3c739029305243b147e58b72198c1af47e383a21ce23f0c079074a02da3efc74b0eaa164c3a947dd875e0e643af47db83a213ea3ecc51f0a7d1f5e2ba87d58f7e1a1a3e9c51d071a14fa3e8c02d05ee172c3e7c6cd0c991f361f483668f971e6c14b468d8d1e1a323e4c3a70a811f1e20f87c58da21b4c34447c38f321ab23d8c07303bd1b763d886dc8d2f1b0c34b46158b761852380c7010f830f4c08f841e8f7f1b7c36e47bd8d861b023ddc3510a2d1ee61fb841e8c231b0c308446782ce07ec2338469089206e426c47b78dc61ed6361866c8f670d3c28b47b18dbe18922dec5350d7a1afc2de86c08f5f0d341be47ad8da6177a35ac50b0ad21ad43d5c6df0d9d1ea61ee85688f4f051c01a46438d6a142a2dfc02d0022172436585be8ba7190c2dac02d0b6a174a3d2c3d9083d1e8e09b814b006916f62de85b70b72186c36886290f43083c2b38185051d1e76092879c8f3f1e6c148479d852215a43cdc6270f331b4c3684797874e14fa34ac6df0d291e56312860d8dbe18323c9c4850a791e4614886c10d8618a22d8c0010b5f16c42d7478f8a3214f2317c5bb0c5d1e3636986608f17000417b85af0d76193a3c4c16902ed1e1e2a685668f0b0cec0e984fa8f07159c29987818da21b4c35f41418aae156417f4131828204c401a477f864e0f5c211477d88da1db23bdc06d03bd) (q (ReplayFast.packedGroup 6 0x26461328990933f08e411a871110fb21f4397499d875216a24c8c9910069266e2f180a2933313f427d81b7132f125c26d499583ae09440f94991812207f24c7c1c30e3d223628f851d0e320804379486b8a4a14ac3bc83f70ebd1a762a384bd107e242c36782810d3913661ee880c893f0f643e344498a8e22321bdc1fb037215f40ff805d06f6127c26c437b889207ec2be84d885c7059c234837b03fd09be0b381fb03fe040c23f85410d32015404981df10d626444c7817705c611a4137894e85c70b8c164426f88fe059c0ff86990116024c43581fb00aa077c4c8898f02ee040c1378035002e0b24234846709721674384877103f608f42a3857713271b9434686f50ec61d6408c83f70f492646138823a931f059c0fd81ff0206210c049869908fe119c164847d0b5124e628d89388d2f0afc1fb869709fe141435d48eb840614d412588ea931b089c108482f879e20ba4c5c1670a5207ea266c13f1315118e266844908c5262e0978034807f00fc02084ec9313102c2cb8584930f13e42c5833b081e00d24c2c48709f5260e00b82ea8feb1fd42b64981871a15024bfc5490956159a4bec125052d206616985be839f16cc33f84068393147429e40fd839e07240e885190b2a206415280fd0b12162c2ab869909ad200e3cc878d07a2200c3ca46dd8dba235a4bdc5a10a8525e6092897787a2107a4bac5790faa107a4b9c081057e22823e6c07b0f9925c6032800092df14744a4496d8a3216443c9496b827601dc05a49698a220da24b3c3c9105f152c2b4430f8ad2159c18783c90c9d1f0e2a385650f8620ba4b2c28f052e246c12381270fa1258e28c85950f2d258628c85950a7d257e3cc866a922f08bc092891692bb03e40fe495b8a3e24624acc48912b11a0e253895a837f06fc34187d112b715242b349598746150225fc4bf09761f4241ac34507a220d23e3c7c70ad1255e3df87f08f8b1f142b44955865211bc417495390de1ca24a8c1190f4911a623f8468929f15f40dc8276929b189c3cc856c9297024c1a9838681430b6c050835e92930e5c48c494788de0afc17049458d1a0b441ac49438aca1f1420e4941916214c2494c22f051d184e18b82ba8c23184c308866f0dc624a249fc2cd072e0b2a49ec16703fd24ee2e485c5004524e623f8540926702e402a80ba8a9f153c4994937868a0dca49ac34d06c924ce2a887d09263141422c492f89120b2a193c32d064d24b604088770a120dd2495c51f0f2506b627e84f3035a136a494c3750a02209a34fc51b0d3d1a6628d847f0a791a5e22c86990d2e19bc37183730a02241a493c1cf055124963c6866a8f5b045c1ad87ad0149248e08c80a492430d9c18b82b8923f01f41f8837e923b1534389491b8492044c14849198912150248bc1c3095e0a4c276865d0c5521f603183dd10fa239a48ac79b0acd244e28e838d0f5d06be0d781829223032410d484383a6210a487c63d0c9d07660ec8000916715742cb82710a4a22ca336c66d0cf91f2e3e5856c921b08e437e490b907e24263e184e8920f0fdc2ba49058ace1f0c27347e580c60f743f288e692071b6434686d50cc61b3c33483d1068a026440686cd0e220184480c23903bd23fe28e83930a75123e1078211091e030c2f586548faf1f5c20e48fd8a3e150247cc8e70f8a23e247dc32d0246205a47cc32911ef046440b409987a20d141fb879506ea026420f478f8b2a1e3a3cec3d10f3923d63cc856891e70f7444e47e58fca1b52425c84b0a6923c6114889c91df1b54331835891db0f4444d48eb917a15e2474c3d90e05239e2a6822b0f512396282845c919719cc46988cb0fa1238e2f280c28987130c2bb48e18eda19463b185970ee10f8632883e091bf03a410848dd80e21c1a46dc4ad0ac923661f8857891af049414848d580fa07f2469c25904ae172a468c30506060d7a1e6c30b06bd035606a835a877f0d1c06083cd119a0efa467c10f01e20292466c347076e0d6a073c0e501ce15e2465c4bf0aed21ee28e887a919309142bc447d875211f2435c1fb03fe0a74435447d88fa1502463c4bd0ae90f1e1a383c706b523160c2883a9187064c0c68023030216ac2e248c18a3e14f244cc5190a3e1c8a416c24d049e1732405c3310b56195a36fc553048a209a369c125022e1c1a2eec6690bb91b3603183d306b51b2e02e85168d87154c35946bb8aea1edc1b946b98aa6091414786dd0d651ade19583250d491ace25e85768d63173431e82c28d4b0fd41fd87d0864f0c9c3e8469f88ee14f234ec7bf0aed174e1f8841e855f0abc1af42c58ba60b12349c51b0a3a1d6a347c3d9023e0362341c1bf094e1f42340c33b0b2e13f233dc5470d7a1b2435f87bf0c5e1e643f88291051e15a407383b70802010c2da86848cef01bc04580cb0166208c009803486ff0dfc1c085270595188e138880a8a1f0c7418c836a81970d4404480cb00bd1196232850f08d1119e29484668bfb188c2fe45eb8c4617aa2e3c6230b8d170e31185c285ef1a0c17b402d8d0600b233ac6830d01190634186408cb71a9432d44478d76111a2fcc6bb0bf1176635d85d88c7b1aec31e434b8d9a0d2a339c6cd1059000636680008bab1b342ea45c98d96172231cc6cb0cf518c6365863882af18c40ab40f58c6203d2303c6310c0d142e361850a8c8f) (ReplayFast.packedGroup 6 0x1c24397854d0c7e1d642518763073e1d34349c34507ba018c43f463f87260e343b188f90e99188e0b781fa8c33112c3d944a38652128a302c06103bd016602c86f48aff1e343cc88a486f702642b3432d92420da202cc059006615fc196847f0b26165428c816f03fe07ec138872f00aa077c110854d06f515fe2ca82c080b31654019832d00b20b02251c11907b21fd2160c6cd0e71016628c85410b2616542bf81ff00b2024c02e81df0592088416084a28aff164c28c8167127e18141d9809306a6222c2bf83868c0b1ec41a8822102ce164c2ca84a388be0dee1bd874288bf14642a2854d0a2e1cbc22582710946222c02d862286f71d8c3b58723065212bc139c46f10f101c60b1827303f501662c9851900e6016402a80710766222c137857f127e0e1a196c5910ed90b062c8851902ce0dea143c8e506ed09e6257883e820707ec0ff8103129d087612684c50aed082618c84fc806700cc37a40998a9a1cba019c09900661a4a04fc605031900ce244809f0a3e00cc26e856f133a0264297809f03c2082430c863f091223f41d488c10a3e2564019896f059e09e41108239046a0a74137872f03f6154c0ac8735043a1d243a78703050e0fdc25e83d904a609543eb832d0b9d087611a872f0aa608e4110821d07a21d6c38282c10ad212bc25e86650d9e141434a845e8e6b1d5c3a58707068a1bda13cc489013e15bc47e83a912de077c40f8055111609e411e8763134a1d6204fc09f01321a4e39c84890f1e1dc212fc5190ee1027e38e80990066027c12f8738850f1c0c3a581191341097e2b7896f0912097c4ac853d0b420a1c3a5425f84be14e60ef80730e9909e61d1827884bf15bc4b78489047208d4397825104be0e8c1d48279935a1d2a12fc51b0a8e25ec3b1825f0d261c2c4c9882684bf1b0c4c98708813f02644b78489013e1cd404d8737075214e204fc48912de027c2a3825f0eae0d1413c89a90e0d09e611986f684bf1d6404dc3f70135027e1d4897a8133080404c827912b21d3204cc96f0eb2027c019809907a204941a284af045e19942b686d50db2198c346879506b223ec40b897900c2019418183f304be1cce39787090e2b08dc0ef425f87a208bc257856d0db6181c461409f813e146412f466580c60f74332835a8def018c1ee88b8851712bc2b3409f8402027c14546cd84021c72145c25f04f3147c38e425f923206c61d48762813f080413d803309ba122436688991339027603887088067122404e85430a7a23041d183a90a3200cc13d888d0dea080438a871b0d9a1c5a019c09d013e1bdc01986ee813f0274244854307520e8c4b781b100661cd439b809f0e6500ce244853d0a32150c1d48699118200ca0d8c4890a860ea41d1896f0eba1d9404f87508067074412f8177112a0b9c27d84fd092e136c01981b90361097e4cc8169067200cc0da81b1854e0a8c11c814e813f122429e85190a861a64460834501360fdc39e8777133e0744151827904c2097c0b48894813b240c145409b868a026c04f809d03621e52481c76d120625264b68770924b0a0c3e349038dea1384100871d0eda147c44189590ec61d34366c12507ee026e1e8809a89c325bc3ac40998dea1b3404c851f129213843ac848911fa0ea428f89590ec60a2c3b6874d050225b44d287708137107c34386890cd21e3441e809b101921f618c82ba906b070c39944e18d9a026424488fd0752147c4a489590e4616543b887630e9a13843ac472383861ce21bdc37b08c90a2e39c859f0ed906c6492883c81331bd404c81b104f60a0414582010e461c5c441896d074625641a8871b0e2a22340c383f70a8e0f144ba41b181321b3424486f50362168439c41b183620e8c1cb87330e96165414341b18a82146428d851d0ec606c43998287935226b20d8c7710e3a1dac39c87b10b3e08e411a876d0e121cbc4c982510d85061e039836681331b3437a848906aa06c42a082870a72026428e875881331ce43b18099030d14e64bd8738850f0a1c3918883136506c636686f507520e5c29c81b10eb20d1404c871b04021cdc11c823510fa1c1a04cc22107a2087448185690d9e1b5436c86690cc61a3404c88349207151c41ac71512da1ce4391c201131d1c5639e82010e4508761e883450442165448188af133d06c63ac8763030e1c540ef8061106a15142a6872f00ae016410d821d0a2e128c0d881828e2b0a1c11981df00e21bfa0c3c3450b2a077c03087950e2a061c119885380e21c4238ac8350a8e1dc2366c4890dea150c1d183a9072e1b344d889a911121cbc29e8519103e08844d987150e6a1cdc399873d04a2214a4d9c5190502080444687170e36214c39149b1891223024d7c6870cd220f2366c48911821c7437a82010e7212242a1839707520e8c3b1878f135a1b341a28758935b1d543a487031357151c1fb811907b208cc3e346cd8e121b343b881878cc61b541e885470ad2061c2b249a98472207a469c8d30b960fec2bc427985460aa413c80fb006a06d40dc817705ce13ea272c3f70cd21efc41e81e5104d13861e8854707ee139448384e309c2250a272c6e10dca1e64346856509ca10724d3c7370b3e1d924d2c54707ee0f4441389750dc2027c3c6880c93471ccc2cf875093431d2c38183f707b225d2474c07111d126762a0899d0a79))) (q (q (ReplayFast.packedGroup 6 0x169c4ab823d049e09340fc81fd02de144433b80cb02120544027893f083e00dc1e2836b0572153c17d850f118e06b43b6470b870a26dc29847018ed6044e238874282032684295838f073207f4165810102260fc439e4113847a1c043a7873f0e0611c429883d902251c06380870b023e0f4c2a389748e031fc437286e30d1a1ef429884710e01040603a81008e4f19a434a83730a0214142bc895f08b915ee238857a8c7f15e42a987270e560afc31f49bd802604e405948c98f7e16e240ac83d0d831b0429a4277902a07e20d5c277035605da352c577043a130435245b98aa62322069c0d3083d15ee2dc86e288331064148427f85a20f4413f44c58ebe0e9c3a4427f8fe209fc20f41138d8e1a3419586bd0f7e107c20e85790af6044c19284c50a9d26ee11982d093730fdc3abc11f0ead26de35e87bf0eb226d636f872e936708942a688ec8e6b047439a49b187ee24da4d6c2311139269e38286df0df92696089841e9347151c47647bb8a8e1eea4d0c1670a52230a4a2c3450dc21b943c6866f1289237e09c87fa82030d4c049805f02021cf2247c8df091d04ce0a281330069267e04680b68b1f16442c98764802b005401a44118822163a484c9090acd18c616186310c6524be23f892e933b0f141ec836700ee1c3a4ccc799115d23be47788ae932703cc42649898eda261e239874293031dc44bdc5930ec5257e0ac823d03f125760e1897c80a3012c0288176929f11fc47e494b8906150a31ec59d0c7924fe20f8305084124c623f851b0f9118461fb86108ac30afc2b04923840a21da490c2d308b1245e1a8832c8f870ca423783d10f85240e0e184af1215240615f837291f712b42b648f9895a03561ef856c81a7034c06a48e980fa0de2472c28904fa25d246bc3d904662272461c08b03fd2166295885891570dc422e48a580f6240244cc1c10fa122561038117100d223e33981bd0382172a446c1170519217628e885c869f1dac1a7876290ff0ea41c982c890f308bc1e887ca90d7151c41344f58ef21d9c2cb8774862b13ec18a84f490cf0b2c1c348178b3e205a109c17b0425206e0e882a0902f0744154480f86a622aa3fac5cf0bb6021a3ebc77104961c723e2c8d712ae18923ddc3d9023e0fdc4ba47b387ba0d1445c438580ea1c52095c385025518f6242851d0a7517361d68514896f097c29d44b3802602ca171c47f05c509d6292827485a30f442a385690d9e1efc4838669068a0fdc1b986d50cc60d6436c868d05a2209c0d2883d01de107c20e80450b9a18f416183030b92195c25e8330838b12cc17d84b6837f07140df45558b2e261a1dfc555077d1eb6115888e84eb09d44ae468f84621a3a038c52500e11e8e291898888d3146c234447d8a3611f23c4c02f101d1d7628f886a8eb714ac433473d8a56252a231c47908c5032e03780ca8d87018c1ee87ac8d2f12142a14437803202ec1778437016d186604089228ac30ca423782de8a2b12142ce854289ef16d43428402869f1d0c1a7875889171d4c1a6875e886b19a434a893106ed0f963db8906812b099404a8034869f11bc25e869684df206c3614103882e16a200dc01b0dea040c16042158a3a2602081c73d0dea10d42ce801b090a016401988fd0766147c164848511fa167403981df0442085411b810304de0be41a783e505720daa137c72f0a9a147c13783c506c213dc24587630e72049428a87710f8e15a41fb86cf0e821d6c3df821d0d6d14562a681250f8a108a27bc5610896145a137c26f09ee15843dd44f785f60ae41a8836a84df1454225836b05f60ae2081c1670206119210ac51f090a09bc11d83510c3213dc1b582b905f60c64188821489ef13dc1f6461985fa157c30c44f785f6143c18982158896145c10a81fb02c605ac26d84f68eaf08c424f473d8a3e1bd421a859d090a137402c803313021cf43aa89a30e96151c0928353012607fc0fe8167047a0b2c4a583f1020225d4474805e8e7b147c37a84350b3a006c02c80330eae1cf43b48353012607fc0b382cb12960fc4080897900be08bc344806110051d5e3ab823d0126222a3abc51f086a167400d80590eba1d5c1ee870711ba077c11b8353012607fc0fe805f02c603fc13b4757886a16743ae84dd134e00cc11784850a8e147c2b486cf0f7e1d5a3aec54700360f443ae86e10f3215a43c2c22f0e711d762a3851f090a00cc3abc73709720b8c1a98093059623641c347378a8e15da171c51f05c61502195c32b024e108a39ac32b084118fe1fb88270a020dca21ac4850036230416086f48037121402c80330b3e07442a18699125610d400d84f509f60c5419e80310e69006e31f84fd0036136c17d833d0e6b012c3c4463f892e136c00dc031003620da2bac5470ae910d60e8843502ee006c01887850676136c24b84fc886b07444cc8435054e117e0da816880b3016407ec96d0ed9016637a851900b200cc29e853f0d3203f43a1876b0e72080438e8735073e21ec3a687590c7e0afc110816f03fe01f402e84af1142117c4af85668e6b1d0c23585190ec60ca40b781fb047a245a31fc5190a7a077c0b7805503fd0dee110823706f503f628c80590a7e1bd401980fc899b0aa4151826b099903f63a184af0c7e03f415482a304d6098c3d184cd0e5e1d8c3848229094518fe1108239046a) (ReplayFast.packedGroup 6 0x10de1ca88b687db151c35986e10f3209e61178278841708c43d4417f8dea078405080470a5e147c1d689190416185c023851f10b61674117817f0ed90ef61ed867282ff05fc3a142e3868a2402144c035037213ea13ec47f129e21fc233417f8a8e11bc359869d0dc212b425387990ce6032e1e58568818b167423b88c08143092c38e86f50ef61bd4122823d008e09ec0508709046e1cba050c1dd019e08ec04581f9104605b43d380b2810f12bc3864069877a0312023c0470ec5013e09085ca808f15bc13d804f0dea011c1e885470ade09ec1aa80cb009e04941448069045e15a436786db0db21efc317868d0aee0a4c21184e300361db2034c27b0582147c09283d10a8e15bc11e8281048a09f42b981fd0e5e15a403e86db0daa1b5c36c85bb0cc61974346842300d2137425784e90b5211ac460406980d20284051806100c6077c11b801b0e1901a6019801b0e89011e2b7827b06aa032c0278069047a092c02386eb0a3e07f411782d101261bca023c06907a2151c09283ed0846021c02382e2810f25e41fb83d1024a108c127824d0496151c11785690db616ec303882d0b9617042ec808710be02a4031806512e2004419286b7000612ac0bf819087db0f443448799045e22ba171c22f0ad21e6c4be406987a2151c2b7827b06aa032c02783ed045e0b442b486f30d9e25bc3df80690fe215dc37583f109720b8c165873c87031edc41c40f186a6024c1c040cb81e2032a20cc52b0c8503c607883f5840e1dba078c04f0de9032e0278419047a092c1fa81250a8e0f4411789a30f8e03c4065875d0c8510661f683f58ae21be21f6c547045e1e721e0c1790319029e45085dd014d0da602b81de861f1e344404003800624ea0f9c97f1131066e1a380c282bf15441fa857882a7246c4478964809f013c3b841278406246c4bf889912c902de24687d0809f1d8c39c8127009e01e405b8153074e24c4166815f0a22037e0ef832d01be0d9a0afc7970c7e1f2206fc8210032122421b80df0175054e117871d02a6092c2a0875f06a221ac4ce89990dc1054e1178355074a151c1258369040613143a383f70f7621ac144870f0dce1b8437283d507920e1430a861f0f3219bc397883f03ae123c4bf883b03e60de4187819b02a60afc0af4369849617e420c84c50e1e21ac1c286e70dc21cbc317861f0f32075c49488c5107d02de03c838f069a0da41b38151062e077c06f83ed078202da2ebc2150c7e1f4a0a8c07902a202ea2d3c2b91269068e00c84890345049e093874c8a83080c20cc4190a690a5628e891884ff122400c83af0347246440087f2824f049c3bd81a304420b443ac4069849617e403441a38736147429f863f0a81049e3bd804f0b4e1ce411082d104fe049c2eb829503461d7a14ac0190529175e1e882d101e21c642eb828884ff0884168812707321f7438c81a38406268a093c0970e3a08841e888af0d9e1efc2a3824b0aee12e43f886d90d1a1b6c3178127023e09fc14984230e8e06ec02381c306460c943ba86a509f611ec3b9412784420f4445786cf0f7e092c3f883f50db21a340d185470c360b4403482030e8e1c3c19582370e5e075c41d821102f6238c469406987a222bc36c868d03461b54331824b0a8e1b3c3df85770db618bc3068845024e066403485cb0a1207643ca800b06b1175e1f880b684ff080c13f40cb81961d7a2eac22f11d915c611789a2852b07744cf406983da01a40f741a387f62692093c127052a0216023842280d301a41ad85010e1615dc2ed81a30b9d01a604285d70bb617542e780690346002c2b8437f8a3a0d4c0468541125e0e0a05bc06d06a6023405b801906fd1cfe3c885348bdf0d242f74729923e15e2013c31b004d1c9e08f8231052117e608f83d90bf110662a3824b0d9218bc44e841911d51c2e1a280848513151c144827d12490a262a387f112ea1b8414488f48e03151c4dc45f984621e7c4574571914615da0d6c0430359057e2fc815e88b7194c2b8845a81e31c844d1871681070d1423882bf0a621af435f86690f1a0ddc1b9835b06b203c4005808300d217542eb46778386201a31fc4850b51153e1d881518032037603c8916809f153c009804f0c7e1444036808b00be02d40ef80f701ba054231fc54f0026013c036808b0ff602d22a7c04f076301b404580b6869f0d3c3a1410188e20afc080434f88e20afc1fb81018a621af433488e9020109fe11888f284ef14ac04781f5816e02d402487fa835b011c210404f809e1dc20d5c6d10ad1013e3b1804f035601b41d381df04420b443a641ab87361d62096c34f0ed9013e027876282570a441478043037a04aa080c7bf0e4d013e39c808b009e1dba065c22f05a1013e0278101019600641d2827f0a6214d423583b1025a06ac384874d136a1f543e041ab835a1cac4648686825b01d44de80b3025a237c13b81f503550ec61c2875907621c0c2a387568763151c1e888e505a109fe35e86c70f7e1a3413f83b1035a269c36f87c10e510ec603a89bd016604b43f8823d04ed09fe363868d0d7e1e641c281ad04fe1c0c117844884ff1b1c34686bd0f7e09fa0d6c7490f821c12027c10113421dac02780cb87ee1d62027c9a10e0214c408086bd0cd21efc027863f048a1cba027c1010d7a1b1c34687bf076201e44d087010e16)) (q (ReplayFast.packedGroup 6 0x642184c6550b8e0c221abc2f700c21312186c1b30b890c26011819085ef0ac40ef42df92221c3a000c1970382070c002804304920bdc0f986cf0db61b5433485bb0cc600041a28081101a0ddc1ac80a900ca2062000c6d90d1a1b5433182b1000225dc2da8685080e18141e341f3816e07cc162c4b10ad90ac611b87110e1a25b438740018db208f4185824d0b6a086c34280bd080a11fc214800082af097c0aac58f0b0d000e0aa81f0800308f4185824d04321b5433186db0006055c00041eb8ec21da43bb85710ef1055e03282b0800308f4185824d043205e42da869b0b961b5433186470db6181c2dd81d900020644184830d06b214140ab815b03d611d416280a905be16fa001c1790c0e16ec00180651276064217bc249032e07040e1800500860f441e583db03e61b3c36d86d50cd216ec30382f709ee19f217bc3d105ee0c2e286855b0ed21ddc1fe877885ef16d42e583db07960f4411e824d04321954214854905ee000e0bc80ab0006064217bc06506ae25c40ec84450a1500162d988070086070c0e0830b0b6e083405b897f0ac615a42b684ff0962061429a884d0d7a1b2433080ef0d2a16ec05480a505ee193c002847d0bf61a9c31b82b302c2132416e89208ac71784106823d109a03bc07988150ac517862ad87708ac7158c2f080a48ac70f6c1e880b700ca158a2eec55b0e2a1c422b1c97f049a08640d985630ace1dc42e2c89f0ec6165c3d185870a4a1c622b1c5630a6a20242d585c500461772126c20d046e09e4388870d049a1c1a2eec21902f20642185c2490a6a1afc3cc80b712fe1774330856d061609f22eec1c10baf0f6c3e845d1852e189c3c687991102082a2d9c197100d147e28f85010d851676401868912ed15062c9882a88ff152c1e5859c88fb02dc41883a98ba21e2a1c0c799016e15a42b6857f0a920c2c2d9424d8b2e20aa065c3db11f502de2a580ca808708bc06282070a6a1b24317824d0522043c14780430d7a1efc35f87990a8e227441f857707960f6c0cc80b6849b03141038535049a093c11786bf0f321b24317889d12fe0f2c1ed8295852a04843e8429592fe226414b40a183b605f441d408384421dea023c0c50106028402342798e5608dc38240a181421d32062c0c50edd09160408244818b150406287b0848b0fdc1c041a3856e0bfa062c0c503460e8c14a80c50912068c1d188fd01be025c0198221075209e43b141a3818a037c04b803312de09e411080df03461d243a582450e5e08dc3808702875315bc3eb85dd0eb109e62a08279018a0ea413d823b0f9a144448c4279846e1c2411080df022e0314441876d018a11fc0e182970c4a1efc13c847d0ade151c3eb86b30ed511fe06280df012e00ca122c24508fd0e063088877070224b228ac07b112d11fe36e86de885312c42558654842b0f2c1a388b8818b03143b7412d8f7e18342a98729106503162a0856f04f603141c6834d0bae08543e9892f122610a40c340c5845e1d6406f854108fe1d8c1fb856f04f603143eb82c10f8903163ac80df0a8211fc3b183f7012e15bc13d87010e1221bc11b872f048a1f1400d80c5025911fe1cf89390ed61d0c28a847f0ed9178e11b886e8bbb0fdc3e2454183461d3206fc76f0dea15041d3827b01be256406e40df874e01e4288880101bd176e00c832c8a8315043a640478a6a08bc02340e981d21fd22d4c5291279031606285a90d31176628181ee8b9b1af429a42b185620d7a2e0c7bf0c1a03b4074883903dd16761a385f484fb06f411781f2824f08bc09340038072000a062c0c504f9088e111888c86ff0e6c1bf4571872618f2259c145096503c629580f087ff149441243ed82360a5a023c5470d7a1efc2bb86bf0f321b2431783ed008e105c1ff828f033219ea1ffc8af07960f6c2a383ed0a6a1af436487bf0c5e1fc42bb828f07fe06640f94551919e23343e8454183461dba10ec52b10ad068e02381a30b9a1bd4242859d0d32230447f88830ed61c743ac8743045e08721fec59d0f2509e61d4895a809f043c02741a38eda068c1f680470ade09e4397822f07fa1dac13e88550e390ff613d87230d7109e613d8723045e09e436d862f052e045c384809d0e29068e023835507fa0ea40d186f487fb0ff449c876d0ed61d0c23fc4bd08de11fa1fec3ad0de90876125854707da25cc338866b0f6a18bc3cc86e3051e0a4441f88af0fe215dc10e8043091a0ff228fc11700c6131410544e3870a1c22262c5e3014911fe1178902886f1e6c10540c78122031c02f43ed8106081c3b78083012e00cc3a1856f008e020c13d82c1012e006c13e876d07da077c110876b0e4611bc25e889f12150fb6041856f008e09ec1608097003609f41f6839311fa11ac117876b095e1a721f6c0610a8e1d6421b809c8107020c23f804707da1bd41d6893887db020c1f6847f8e3a080c3b743ed8dea02843b583ed008e17343b64477802602ea1fec3db07f9020e37a808313421daa233c9390ed510de11887b282ff1acc45e85f081071bd404180470e860eac00c83b08107113416782cb0a8e1bd40f080a1008e05fc23885310d7a1b2435f86c70cd21efc31787990c921fc42bb821d04160fc426084370e1204f403a8759068a0afc1bb808300fa0f6c059800d05c20ff40e08045045e0a4a0bfc17f0edd) (ReplayFast.packedGroup 6 0x1c7a0b0c025040e00ac2ab8559000208f40b082250482090c17f80bd860214d436486bf0c5e1e6405b80bc82f3134428f807d014505862cb82070a8a1c4c0a085350d7a1afc334879904161bf40ab872b0cfa0fc409841578b2e102c098c33507d602a2090c12103f502a62c5843d09aa04c2051c40b0a1a144c4148866804b00ac11e80a300021cbc1218241044a155c2ac850d06aa09ec04b898b00e207ec0fe807d00b6055c0bc82cd0ede016428f816103be05bc0b6823b11fa024417f83b3006a0b3c19982eb006e0094155831701c204243b183d10afe177c054885f00ca16fa0bcc50d0c85058603088dd1006177c42f4157847a028c015850d03f61dbc090c59302de2302051c00101461cba015c02b01d602161208243010903be1f880ee810b0214090854d044a081c2da85350d7e1e6405b84290acd02161128207100e153411280850d7e1e642b483db0d7e1e640aac0b704f902161038534802304941038155032e0214079801112ed05560928207100d02161e88125040e010c426825b0c420e043138689010a25f2077c8d5102903ae000872e819708fc4d9871a817b081c4bf8294814708fc38e409f8a9a089410384af109500ae015808780861dc202bc96d0e3d00ae000872f047e08f43b780570ede00ac20c804300bb222c12f898b00ba024428b844b05fa12742084057847a08fc015804304be153411286cd0e3604941e887c70ad20fc436d85890c5e16444c782968057010c12f85930e3a188c4604011900a1a2a002c6c1126d000611780430bc200140008283050a0494090810f022e083411e8043002214d435e86bf0cd21e6405b897f003a0b744268195033a00ac027c2370e1100ae0218771043214d43648607022e244436986fb030606344598086802300140008283050a0494090810f022e083411e80430056013c1268535095e2134364819d0021013e0218771047a08640bc800500020a0c1428117009e1b4c382853510561b242cb86070e1a12bc0c6404f847a2442015c00500020a0c090810f048e14d435f8799016e25fc011c7d1003b0f6c162400580020a140928121021e045c02180050039007e11b8910803b08f40c284af041a21340d0819d003a02dc4bf80cb0ace19cc28184ff0a0219640c685ff0c06180433186ad00460d7403283a8803b067400f400580020a14090810f047a091c00e8005005602dc4bf80cb0fa100ae12381250242043c02186cf0cd219f42e7867f08060bcc17a804e800b08f40008285048e00740218117000a048408782b1043205e401584b10956013c05b87d0809f02041a282470506049409086cf0db61b5430686690b76198c33e82dd0aa2013c2a583cb00ca25c40ec80030d6900ae090810f013e02dc4bf85d70ad900760218117000a04940278057095e062c10c81790039007e257809e803b027c05b897f077a15b2008c60703190006106823d0086025c0008201040e1b34015806307ba0074401859d0bbe1a24079875d084607f403e80a3008221340d2819d07ba018c40186890846177c05180410cd6167405e8345101a0fcc3328667085217b445085c301b60b5c00f8010817b018c02180bd096212ac07580b7039d03ae36d86d50bda198c3478795078e01a42f58428817b0f74031856d0cca1b5436b85010a0a0d1c33185f7080e23442d6401d812e010c11e80010402081c366802b07ba018c140820d017a15142ae855f0616082c17f84af0db60c042f680d901b603ac0aa801d109902f61ee8063047a03bc1a2880d0dee199432f86670a92152c25784b10cd217b406c80bd01d6087c0ab888b00fa0b4c41e41578ef213d429281b30b0d03be1ee8063041a08f407784af0ada1b6c2f680d901b603ac00e8021109a055607583dd0ada1b5c32e86d50cc6018c332835f00d2008c32d85e881df07ac29283ff03f603bc0aa805b043d055625081ae81df05540c8402b800a058411b871100b21c3a011c02b034a13ac27482d9065d00162ad88530bb9000600083dd00c617440cb81c100020f74106800503e603bc28f4005832e0f7403186db0bda036406d80eb0312172c2f280690cc9000611e8043000a000414b86250c4e19a43008799016e25fc0ab8023095e21e42b3854504f20b7410d82370e221c1c37d870f0a4a222c2c9807d0b120fc441e421b847a086a16ec043049219f4169c5ad080509e614b86270c0208f4021818b04370f0410c41918ece1d7c29188ba8317083411b82790e221c1c2a0870e82af0f6c25887ca8047000414b86270f3225fc05b862d0d1a1804002823d00860ac40ab83d110f2200c2b4857f096210a403285450c9e171c10c863702f20acc19580230315055e11e80430309015e0f582b1061608640d9815705bd0006002820d047a010c0e181c1032e000402b818507a20bdc0f980ef01e626bc4bc418585620c2c0b0c3690435015e00081970382070c002820d0086064402b82f7016e25fc2b4856d03e613fc25880ef01e625e42ce86870d221a2403286950b7615fc05484290ce6170c2fe86a10022132416e82d308b206140b0847c85ef1b64346899312ed015e158823d0616086c02b82f683230ac40cb820d047a0f441e583db061607ac42680ef05ee0d5c030821902f202942ef86010f1a0c344bf80610ace14041ae83090012)))) (q (q (q (ReplayFast.packedGroup 6 0xe3e217876287130e243b14383872a1d8a1c0c3910ec50df61d5876286f710c43b1436988561d8a19dc33b0ec50cde19b876286bb109c3b14357881a1d8a19cc40f0ec50cd62058762865f0cd43b1432b87ce1d8a18dc3e90ec504f609e8762862f10943b1430f8b461d8a186c42d0ec50c2e1d0876286130eb43b143058b421d8a17bc59b0ec50bd61c9876285e70e7c3b1414382861d8a173c39d0ec50b960e886ae84030c941ea84228313153410087810449055e0eb8156828b051423b40b783a20622020c3df0589007629a86bf0f321af430d860d0a8e075c1148251008220cc41f80b7003a123a16fc7f9096604cc132888701650b76368856c83230a340c842db810220ca143c6690d2a0a1a0d4c2a5035203e442440e787f6039c20f42d787160df2169c4870672260a166c3c51359086e226821a80931134024420d889a0832165c69f0ed50b1e2d4876a8567262c3b542b192621daa157c4630ed50aae234876a852b1a643b5416582ca1daa147c4610ed50a36163876a8517134c3b5416782ce1daa144c5210ed50a16293876a8507146c3b5428188f61daa13cc4810ed509d6294876a84b711e43b54255889a135a0b4c44d02d1094e232876a849b13443b54247889a0b32122c44d05950906226852c80230f2c0084237846a077a105c079041508962398530843f1534100421b8372136a10ac54b042903ee15282a903aa0982024c48703a20a8c154804908be05da024c0fb00920b9c144420d867200c424384fb132e02f2105c34d071e0d9a0d7c3d1035e14d2100c2290515042e03f810b014907ce172832c83d7081442541d987b2226a020c3dd04562272003c3d3040a018c29a86bd0d921afc36387bf0b761e3434680ab014a1fb41e38881083e23dc16d804100fe001c18182b30c6618e42e485ab080e095c26141cf840a14d20c1c1a7030506fe15482a504ce1fda0dec06d1151011e000804681df081c07786290e4d06ce10887ab0acd015e29986c50cba1afc3cc84af0d061e0c2b684ed0a96106c02b41af8f0215b20d0c00b0565067e18d82ba83230d4c046838283170f640a6418985520a8c0a28260830b120c408417980f20cb20b0c683105e23e43e881bf07d9007e000801f0eaa1d843e98778825b094409641578a9a179a091c065055d000e1e8854707ee0d1412280810cda19f412c8257024619c433585cb0c2a1e343ca80650005055611b86fe810b1474042414d895e08cc2b641418f1a1e643e7413187ee0de2076c255042203b42bc412184a6083c0cf8576821f0be417e84b481fb022403680b281e70f640d540ef840e14d410382310c5225f40e0819707b21afc36387990d1a20bc2b6897f12a212c407987d081d70e9c48c832c813302642b440cb857e11c422e40a9845a19da04fc54d03ae08fc2de4087848e06f4494408592b20e341a6805d80e60cb200fc01f0ede021402e870904620f64257894d12b9017602e80010e99021607e876e80870a4431286270c1a1e642ec8566803f1dbc054876f003e25b40218545045e01743b6891512b90176077876280871dbc021801f010a0494077852512b215bc03d886f06a20cb4117838d00ba08f40438290810b010c3b7801f12da000411780cb01de25b429289590ade01ec40f8351065a027c1c6823d00b9007e3b7896d00861dbc000822f04f61d4441a80850e96213c2a6801f0e5d02163a8822f0a4a207c04f823d0241015e18283e08087010c3b78085045e015c44484af0386247442740858ede010c0428125045e0a44313879911121cbc2a68567015325b444f4085847e2224397404380860004444872f010a1c5c077871a810b02144b688550ec9021600085930ade097c3c988550195010e3908767010a1cbc0eb823f0002010c0f7854d045e183c306861d0f3218943d0408580021d9c3a983e9010a042411b8514810b2224397822f015215bc117872f000225b406580eb010a03be2b7825f0b2621ca075c00104f61f7c38b874b106a21ec1468748819715bc12f858f0ea221cc3b240a980021d4c3908767047e075c1f482910c4a183403d88770ebe122c1c483668147070c02cc4af09d1010e3a9807d01021d7c24583890fdd000611780430ee2025c0548059000100ae03184d8800300ac031811700020f7414880a3061e189a05ec339108102a61fa876f0056045c000873e814710dc148402b8056025c02c83f50055007e2ad8271003d00ae384802b103e00044b6876d013f227c0e1828f010f1e6c1bd408590aa1c6a02ac05503f900ae000876f0a6a1b24317828f0522043c35f8799005501c6092873e805700740aa402581022052008c34706b5000e4b881d90006194a000c0870002009404f80ea8003009404280710056078401280010e5a08bc008402b804a081c0158001019615142ea872c80e30094103802b000205840388731045e090412180bd028101c6015823d004a000407782250146081c29785570ab215141aa827b012e01c429a86bf0f3215a42b383c5094a04c4054833505fd02a62cb858b015210f421c8275029a192c1da84870d0104c6207858110861552051c5970816162c2688093014503be2cb82070a8a14340a081570e5614d435f879904161bf4077813082af05042cb840b02ae162c0bc86fc82c300040b08731047e) (ReplayFast.packedGroup 6 0xadc177834100de0512018c4fb062a0cf4028803102d1035649481c1045e25fc09585b5105e10a406a865482a708bc0d78535096212ac36482c30c5e054a093c22f0a6a0b0c36486bf0c5e1e64043812707aa0b121b9c3d511b50dc60eb825110750bd628e82f50a750c1e2cf894a856b0d3418340e581ca0ad2193c3890f5d0c9621183b708410c1e1c4812c84b3089c2a9898d01420f2a088c1650d5d01fe088825900fd0b5e247883285ab0f6443a40f7846a03da161c54b0792226a07ac34d07120d9a03fc07f0b820fec07a42af80f2103a0bcc34d02f109e62a4854b0c9d05ce3fb817301f9034609e830f01a109de1ed83cc826f0c3c1528137054506a60d482a2826f04dc0e641a182ce09e40d0426f861e0a2a12bc7010615087611c83c0841b097420c41ff861e0eac15341f184ca0a7410641e7861a0e3c15341e584de087a0f1c4fb09fa125c10d41ad8232266c22441a584ea059c13c81fb0343099c13287f7112502be24380ae831f12e448440af80320df416b408f818202fc3e8406b8eb2023c29580af073201ac122816703fd01ae3ac818f0eb6058c036806a815f1d640d08277015e0ec20d0c18f0eb2023c05c8019002608740b18167006a041c12288b6831f21643ac406b84ee0e0c047835300d6017c39e80ff07860abc1ff80cc82ab01bc3f44151874a153a0a3c149061602ea0a0c01906fa02e2094c3dd0281034e0a381350069034603a82a50552038c07f81cc808b0b9c19b839c80770df445a402586160542002c1e304b2092c1fb80d101a604a41a28025000a079441e866b0cd21a1c3c683d1008a107c2f981a0800b0fdc094803b0009009610280248253034c0f182510496055409482050102073c01d86bd0cd204c20aac155031e21c4381418f870a254a094c6f10dda178c374403b87ee14d435e87bf0aea078c33481e70d8e1a3435f86c90c0e18342a380d1034a011401d81ad07aa0f2409483710ca61014248890f058504a60f88457058618ec3398493091a063a069c3d901a614d435e87bf07ee15d40f1825907ee034c29a86bd0cd2095c363868d008a172432b841f0232107435f80d104960694448812906620c1c45f41a587ee19a40f386950c1a095c12c86b106e6114422b840881a708140f181e501a2095c12c824b07ee151c1ec80d30d0e1a2434586690f7e1e643de83790aea1594298848d09be114416181a5098d034e1ec854707ee011420e80d30cd21efc1ba83790aea17241a486b10cae04a422883310a620c1c45840d38d9e08cc45740d183c6095c12c832501a2034c16a853881a70f642a383f7068a0b44272865f0d0e034a068c3f70a6a034435e42d584420c940f183f70a8e0f6422488d701e61b3c36c81e505a9034635f86c70f7e1a340688574864b1c240f182510496207c0aac325046a0552192c90d0e4903463cc854707ee0f643d284490e6a22fc20e80d1091a0c942f787d085ab19a4346837905aa1072022c045083d04a625d84bf064e24fc20e83d70251079e28481e706e9102620481f086e71efc33483f70a0a10141b944099156116a202c4ff08a6241a0f1c54703c6103420482050406209c37386e30af618543de85310dea1d0c00c877d0e9a1ce417287e102b201f43d88995046a1cba0f1c1e30a62101435e41e38a8e0d14206840907ee209c37086e50cde20f44d881e3089e194a206c547081a10241fb882709ca1b9432f86870cde26c41e88345128a18c40d0c35b06b2107418181a0881f00641d280ba881b1d3420482030e721ec41fb89a904421fc4370879908921c22205c77b0de9102620285cc880f06040bd87d0880b1efc435403b807600f42104045808a1072201c30f02920a9a0d6c3f703590ff60e883fd061e0a8a1fec30f07c50fd64d486fa8597167c16543ed80e6061c1b582e705710256295809487d70cdc45342178b6e085a1f4c487066e0bc216fc1651025031e036808b05bd01ae045806b137a031c01a40578a661b243178057125108662a38531035603cc35e83c506761efc46c83a083f3098410c409184ce02440fc43e7826e0d5c1d4420d83a6083210bc2290f0d060e24481b10a8503de15182a50fee1e2407b855d0306085a1f1c265029606fa1e5c0c10f150f1e15182a5026e1fda1e0c13b099a0a9413687f6877b08c443243ab826e052c01a4071840e01c216bc33705dd0a2e243828a8577210c27d42af87860eaa146c33704b60e04146809b055e0e743ff82ba81370c3c0a581370135069632086a683470d34142828d05ae096c0d1416185e614fa072c6370c9d015e117829701ca12bc35f86c50f3219742748057034a05821cac3090a7d07a61fb88c68197141c0f480ca85d319a430683450102179c1bb845503e1025604a826502c607ea157c28d07020ba20b8c4fb02e2094a0d1c33705ce0e5414682af03460ba21dac51d05ea14fa145c33709f9026e01a81cd051613ea003c119000d000e04d8002836715340d941218aa60482076c55301d90b9624382e483230e640c841858b3e06121d9c4170b49053e20b814e875b105c1d9433d882e0cf21a0c41706810eae20b8412875310fc3b143a1887a1d8a1cfc43b0ec50e762208762828f051c3b1414b82961d8a09ac1350ec504de09b8762872b10243b1439388661d8a1c8c3e30ec5)) (q (ReplayFast.packedGroup 6 0xf440684185853a06120d1c22b03b105c61408170831b068c0c6419d84d207c20ccc35107d9007e062801e807b07441374027807a009a06fc52f01bd05de4b1802680bb0d4402e416980061dba094c76d13120122074c1fb035207f2073c32f0411036e0c3805d07220faa06cc3350ee102960e8830f0289019600c839900da267a01fc771043a1c241ec82290a9a031c38e81d70ede000c06a896310ba1e3c3b6889f029a1d0c3a6875908d61b3c36a86d70db20ca41a285e70c8e198c32e868d033a1074482849106b206641fc82ad007d00360a386f5008e0ff40f0856f0e9a0b443ac8095001a0834397400d806e0f442a385690daa198c36c868d0d9e1efc073861b00121c2409f881b047a057c006850903b60d6c4b880650b9616bc109400d8242003410840098a8e0f442b486d90d1a1b3c3df80e70daa198c36d85ed0c361f9437b80630232142405280d901b6048407480090251011e0a3874d0a8e011c26e8221047208d4384872f11ce1bdc36786db0a120d1c1a2861b0f7e181c07681210eb2025401b85c90b6a182421481c70041026638e8147061e1d341a2823d03a2067c37a80990e860b9400c848702ee06d40b4419f8e3a0dbc0a38205039e1af4306801b030502660a381d1061e1d340a280678442151c11a823901a21cbc384809911de22e40eb80670d9e0ab430d87bf041e09642498576833b0d2406083f30be9064e0cf82ea831b0c3c146418584ca0a6419d84fc8043064c0c68021080d006e11a801a83071cbc3ac82db0e3905de1408337015e006427d828f02ed051e39c80470e9905160a482a88287018c1df408f841e26340bd808e827b0d7442184f8826f031439d407b80f61c22098c4af103a09441fb81e5060a0a0c0b04083857e0a1a020c6c90d7e020c317879904920a5c417804104f904ae3c5838702b622b2094c5bf0359038635186a70b6219d4033880d0801035601383af12c101d60308075101a0f4c38440a587a604a434486bf084614c416c835e810708c436486bf0c5e1e640438291077a043406a404b827a1c22013c02700061dc402583af07360c243b680778e861d6419483f70a8e0f4425789428097009c025835504fd015e0d380348097000c3b687710a5e031439c804b0506015c052404b8ee2015c2a380270a5e031425e8739060a217429780c50e72000c18287e70e861d641a282bf0d760fc414283a9009624ca02bc467004e1dc40288743095e1f0a013c027074e1d32013c7710a5e031439c8027060a150c3a6879700f214440a381f312d10146001876c804f1d343b8852f018a1ce400187710eda009c2578051010615b2028c2b100061db436786d70f7e197402b895500a2016e4b7874280a30ac4001824700a21d02013c3c507b204ac3848077027625ac0a2805b004e0382095c3c507b20db4061c0770e1102c618d8708814f050c38440a5860a0e52037c3050769006e187801b026d015e2a381e88093070c02b401d840a007201ec51912f60e52018c38107cd003606185e50b95000e00180b10de9000e0c287390596000c0c287390b3e24aa001c949001a000c2a382cf030a1ce42cf80b1090a150c01e83ad114a00c4119812b0eb100c616787050df60afc04081d1006204c425c83e4807b12140c287390b3e0722006c00d030a1ce40528708803709840a580fa8007061439c859f0e86120c03784dd030a1ce43a1830707461d3400d83650906167c05888c10596012400186f313761ba2001c03d00060fd2024c1850e72167c24182cb11820c1c11c80488007000c382403d8a8e0f4408c823300c611243e388b90252085436786db0daa0fec28286890dc217b433182d501b60d7c181803d0662202c32b84c1095612542e4819d0aed02960a18239102d006e0c281b10e7100360c28739059602c437a859f090a006c34b81d11256060c17a82f30e3a1d0c3ac874d010225cc15f80630ce2029c2dd800d014a05dc0b48109036a0a9a0c2c96d06e902c64b6852f070607842428771018a1ce42cf81850d2e074405882950612080409981d102d2078c009833d05f6086c18a40b18b3e1a5c18481d1030a12141c181e1035e0a9c05882df106e00c20d7c59f0d2e0c240e88185090a0e0c0f081b9006206ba1bac52f06e90e0e1c180c70e390e0e297896d0e720dd60628770816f08d405b42d185a21dc20b4c16902ed0d961cb8306817b02f443e82d283c7078c153436386c6184a1a5c0010e990d06039850e8003000439c41b183620c1a18cc319063a0d9219fc54712810c4e099829f022107662a681d885d3081401582e90cbd06964c4877d03490bbe44f821685db06844c442d78406049a0a9c20302a50b1611a87b0850b0c241d4839f06260cfa01fc4e70ce61f44350803f128e132a0c8c2850321080609982a681370cdc12d809a83e307c40d0419b85e20e04123419989da066427340d1878a0f74384823901a105e61c18178823b001412881d70452153445781ab0d9e1b6423884730c361efc34680a1041e0844076815f0aee04840c0864d098e080435186a10d52111c2f285b50bce04740cd834a838308140e083d511e10706114825103ae15340e782050d7a085c161860d0c360b5a0d7c2830a7904ae2a3811907ee127a000c0010de901be12f853c80a30e8c24482ed0032) (ReplayFast.packedGroup 6 0x1bd403c820b0eb20d4412b836680bb002c1168895113a14d41ef83cf0d921afc3178799077a093c13e4049801608b41e2807100ba0c2c0428049115e1b6c3178079001608b42a783510e3a176c125884701750216038805d0616080c2a7871c809301c402e830b009206a406c880e809301741e28355001608b404281c3095e01244c387cb02120aba042c071065600bc02e830b07220bfc009876d11c2078c04281b1048e02bc06e4085843a083409e405d80e20e4419582ff078a002c116827b0dea081c08b8085005e14d444d8677008215343b688e10e3a1cbc0f1805c810b002c13d8207059901ee37a811704f6081c11681a70e3a010429a4071801601c407786f480e3002c13d807905ae1c740ef806b019e022c3808051834e07240fe404f81fe0332005c27b00160d2c03d808503be0884027872f0a9a01c4062876f034e000c0288959113e070c3a1891705e60e3419482c904e6040a038c27b001601ec0ef804f0e5e088437a8207013e049403882170586201c0cb8243095612c444c409f84f6002c103807b0696077c027872f0a9a08841a88001016203d40cc836b0eb20c042878311056e1d0c09485351136085c35e84ab0cd21efc1f083b7077216e448082810475021600586f50d9a1c7413d834b00f6077c3c2804f0e5e075c11f809f0ede021402887590386214443b400b84f601ec061822f001621c41a880ad009e03ac38e80db0e5d002e13d807b045e030c3a680df0ede000c01384e300a2066c056889f07a21cbc10f87430e3a15340eb823f0d9e1b54194837f0366186c33189430eb20eec1078863101a05f40c0800b055a1e2a06fc27b00f6030c06f871d015b022c46181f502da02b40de40df840609ec03d822f013e1cca061c27b00f6077c110804f0e5e030c0a381a704be1c7406dc1050edd030e28880c301b6069c12f871d05ae1dba06dc511018609ec03d81df009e1cbc110809701be04dc06d871d020b080c04f40db82a201ac1a7827480f701b403d834a819706c405c802f019502b605681390ff5004e00981c48197076c0dc8214814b07a410482a681230444099404b87120962009c013009605a425283c5117d012e0258651063a024401781348123024419b865101b6029427d80cb03aa073405c820d0425032e24d8651020e024419b865109f6091c05783370ca2092410682130ffa0ea4173834a814b121c048c04b063a00bc082874d0e86059c0b48651002612941e281350eb221b41a281410a6e002c15686bd0d7e183433486950f32029417182bf07e20ddc1098091047a1c7406581ed02b616c413c856482cf19440b4831d022600bc0834141868a1fac29b413581b206a410e4105816205a4328831d094a0f1425a849b092e08cc083811305b902d606c81a9064d0296328810680bb069c0b3405381a6012e24b80da80270c7400984970969004e06d801300960c7400182fd0936126405280b5061e0744044802907de01741c7836903ce0e241b084fb0a2e05d4118805301710226053823905510176025808900b902963bd80a508d6000c3b78221094a0f1416e40b9840207cc01a40a58096022417e831d01720c3c0e880a509f60da411c80dd07dd02e602581690e72080c38e40898006121c06980b5011202e2069c487066e0c3c3ed40b986fa006401d836307d102d616086ef0dd6080c37c4089826a0e4c1bd82ba8027012c14080b5061e0c341c982c10dea004c00c803b06c6064a009c2c10dea02240098932816b036c24d82fd0502012c18e8107017213c41bd833b06d20cdc04482a9047201741f7408985821bd403680b50112023401a82c902ca094a05cc28109f607440e5884305821bd406981f7075204141ab814101720b240b841f785821bd41858146820f0a040d8821d042a0d7408382ba81b70c7425a40918ca2086a025c31d096a012c1fe831d05fa02441f782388123012c1fe8499092e126c17e81d1061e006c1a881dd0a2e0244277836901b5024605881d1061e096c27d8091090e0334196805f03ee079a025c04b00061dbc103c739040e1bd212dc16f02d613ea025c31d04b6098c08783ef00da022c02580b484c7153c12dc0c7063a0c5c186830b096a051c24d84970437069c10e41d98a8e06aa0d7c1a703d2086a0c9c33704b60bc200ec72f003a1bd2017c1af035a0bfa00ac02f026600540c9805281870c2c06180b106cd059e0e482148207000c14a81670566040c0ec82aa84b30d3418c85a684a31ee412f424d8972084a0cdc02700062184410810304bd005e2438337006a210c126801701ce066a126c843090e039c16942499086261211dc65103b613ca067c0cf0475053e067814e8053033c01440cd819e0332071c0e30e1104be0978708827f04fc384413982721c2209dc13b0e1108e611c87088193032438442418ade0eca081c56f020508c62b78240844f15bc20a421d8b0a1dc210dc5890ee108562c387708427162c3b8420d86721dc2104c2f70ee10806136877083e709ac3b841f184c61dc20f4c2690ee1079626a877083c7133c3b841db849a1dc20ecc57d0ee1074e2c18770839309c43b841b98b321dc20dac5950ee106c61448770835f15643b841ad8aae1dc20d4c5230ee1069e29287708043089c010408f844e023a098c229026102f60e980bc81a3))) (q (q (ReplayFast.packedGroup 6 0x195408a85eb015601a401c80d6801f000c3b780010e72002c007830f0a9a08a444f81ea801f000c3b782050016000439c81cf03461afc3cc800f043e1db2007c1c10371002e0008739001608d4397801f00061dbc10282ef003e003c0008739001608d4001876f03a2005c1408013003a076c27d83150676032a00ec20503c21cbc04b801d0a6a1d3435e82b50c1a060a009c1e100061dbc000873901a600f40c6809b03b6004c3ac8045033d005e0008739003e003c0058239046a0884001876f002e1cbc0eb820503c21d0c08982450cf21af4306866900461d3401387590306020449182bf047a0de421a83f10499009e1c4834d025a02d2011c2050e8619e435f87990f1a1af430682450e5e075c2a68097003a0f7403182e90246050c2b5827706b61d64255834303520364095401780021ce40e8872f0a9a025c001876f066e034c243803d092e1294009810f05fe039c011874d003a1a4c0f287590062005a011c2e700e60db200fc71d003e003c00580030ede000439c8023004e0acc3be811303a2011c14582e706a2014c0c3402788d6000c3b780010e72009c3be82ec804f000439c826704ca0a6c023819d030a0cec009810f0742012c113402380061dbc38e80010e7208d439782390442076429883cf0d7e1e6410f883f0eda129421481d1051617f43a18023047a0a6c10c82648047000439c81d100061dbc29886bd0c361c7415982a703fe052c0ca87f9012a01f43ac8083057e04040ae84350ae6028200fc00f00021ce400582350e5e153411080030ede07a40d381fb0566058c1d580a503761fdc0e8820d0eda227c3be818f0425003e0008739001608d4397854d0472088404b80030ede0f6408c87ad0f8e1b5436c83f10f7a1a340e782d50e3a0c8c00481af03d2069c28981ad005e221410981b703fa000c3b780010e720acc12a80f303a211ac08982a709fa03e41a0814f017a1064123400980061dbc0008739047208d439787ad0daa1ef40e7871d0a9a088408c83d90f8e0fc44d581d90eb2025401b80090e9a03c4049838b02260b1a005c0030ede000439c800b001e151c00f823d00461cbc12e82610e3a00dc10281cf11ae1af436486bf027e1efc03f879901f6057c39b876d06e612fa011c00f00061dbc0058023040a235c0e04023803e000439c871d04ca00dc11480030ede003c00581bf027e26ac0048538803f000c3b7800f0a8e002c000873905460a9400f872f0452008c102871d05661fdc0e8877d01e604ba00fc00101ee1ce2007c0030ede002c0008739001e1c7410281cf0d7a1afc306861b0f32007c15182a5009a008c39785e10f12015c0fc40238346085c09781cd113d007e001876f00021ce411e81f10e5e08a42a681d70346085c4b381ef0962123a007c1e9034e03a2005c0010e720f1c005871d012e000c3b780010e72003c05c8261003a14e2007c14b124d002e0008739078e00041f187388007000c3b680010e72003c110823504721cbc00581770dea007c037830502c20bcc3ac87d904be04c438e401f8006227c3b6818b07b2046425186d90e861a344b7895904a21d62005c0010e7208d4397854d04720884001889f0eda14bc3a683dd0ad61b5436b86630cba007c00586f501aa1d0c0118077036a00fa011c39b10ba119c4aa81b4803f000439c806f004e1d6401586f4801f000c00087390ef61bd444f87b103be1d3404e8233001601bc3ac83450cc9002e001876d094619943a1834509c10006011876f00061db40e180c5001608b4000800f0dea045c36682970c4e1e640208033003d0106001876d03162602019c023018a002c3b780030eda070c00786f500021c74111872f0bc21b3413d834b010208b408b80030eda070c14b862b0cba189c3cc825f113e062c17984b708d6028c25c8215047a010a007c0230ede002c013811f00061db413d83d903161b64346886903361d0a000c023001600043ac806b0ede000c3b680c5045a09ec37a834b0fa6260444f84a300b50006011876f00061db40e180c504be002c116827b0002003c37a834b022e0a5c3138799006626040b040338016008c3b7800303161db2007c0230ede000c3b6800b004e0104313879903150006011876f00061db400580010c4e1e64007818b004d003e011876f00061db4005827b069600cc1a88073065a062c179400180461dbc001876d0386031412f800b045a09ec02086f50696000408b8293047a00cc1598351111607ec3a1807308de0cb403e8159057e0bcc04183290c8a1a1c35584ed064a0b842b0877f0952003c072404180461dbc001876d0386002c1168027023e0a4c11e80230ede022c4454023801609ec024834b0046033c3bd40238092002c3a6804f0e3a080c0a983dd045a14d4314889b0d7e0104043854b0a921e6408d810d0045013e13d80490696051c04580508093002c02786f5022e01c402e8049045a01e43b6853501de201c03d86c9008223840dd862f0e3a0a441a8823d00e607ec0cc836b02de039a03cc00b009e1bd408b80710151013e024807900e20174005835106d60d9c1d2830b009e049c38e404f834e013a038c05d0092002c13d8203040e1c7403c835102a2069c1b5804f85720be4045815500a2013c0fe405d801609ec02e8203040e1c742a7825700d50176024800b00ba) (ReplayFast.packedGroup 5 0x228401782bd06660052007c29f02e5002e00386f500da000439c80070dea0524001876f00121db400682350e5e087c36a87bd007608943a1400980021ce4007830f00120744044400980021ce400386f5001e0524005800900061dbc06380130eb2009404c401380021ce400386f5001e006c39780c70e3a075c0e8830f028a08a4005823d00061dbc004854709ba01943a181790e9a0344473806703561b3c36a83470226186c3df866306e2028409085790e6e03b40c080e1098d003e00480010e72001c37a80030ede031c38e80050eb2003c11c806d00ca1d0c04687b106a6017c3a680c907a20474397400f87b20024001876f00021ce400386f5018e1c740028759001601943a1811d0e5e0984036808d0965002e00480070dea000c3b780010e72002c201800d046a08e439783d9018e1c74002811d0eb201943a1400d800e102a005c0010fc50026000873903a2003400386f50012000439c81b9016e1cbc00587ad0db21a341ec82a7021204cc0f285d30425003600386f50012000439c81b9016e1cbc00587ad0db6181c367861b0456153426e823d03d202e438e803703ae083c108818102f6030405f808f005a12c430581c70041002e0dc823902760a9415482010399002600087390372002c05c800903aa0222005c0010e720744201400980021ce40a481b90172075419d858d00520c8418f84f903a60e82003c0010e72002c004830f0eda003c003874d07ba12bc006401180061dbc00081a50e71001e00087390016002418780070e3a000c3b787b1053a00443be82b28023000439c800b00120824001876f0f620884187889f0da220fa007c0030ede000439c82390012029c005830f0eda0824003871d001e0a840dd82b308da12f42f8863500b1003e001876f0a8e000439c823d04ba05fc397818903421d0a006c0030ede000439c800b0012082418780070e3a069419f4009800e1c740008739001200340f481a700a900360058003048200240ee80070e3a025c001876f013a1ec4119800c8013001c38e800b001e00240ef400f80061dbc0008739037207a40d3876d03f60acc0b1816b0be2264435f8799031608e409f82a0800f000c3b78011039e1b242dd80010e72003c39782350026000c3b7820500c2027430c80070a71004e0008739001e08dc397401180021ce4007872f046a000c3b7820500160c3c10485470022029c29a86bf0f32004c44f8565078a03240714013813a0046000873900160824187876d001e1cbc001876f00221d3400082c50e7100462a3820507ba018c29a88bf0d7a1b2435f84a7095a1efc2dd85ed0f1a042c008835b1196)) (q (ReplayFast.packedGroup 2 0x1bd4004876d044a1d0c29885f108d61dec18982ae800b000c3b780070dea00243b682250e8614c42f8846b00220644004876d0016000c3b783d100021ce400386f50ef608e40a686d50cc61b3c33482350e5e1d0c00c871d06aa1d64002834500ea06c40ab8443001e1abc0488165016603f403e80350d96) (ReplayFast.packedGroup 1 0x873900121db400580030d7e1e64006818b0471000e002874d00061dbc0008739000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2051553 : (runProg 6 (evenMask 217) (s2051553,get4 s2051553 0) p2051553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h58 h59 h62 h64 h82 h84 h90 h92 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u22 := (R (R (R Z4011 u50 50) u86 86) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u73 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u81 81) u97 97)
  have u9 := (R u73 Z387 73)
  have u89 := (R u121 (R u90 (R u73 Z1271 73) 90) 121)
  have good : Claims4 f s2051553 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u33 33),Z1400,(R Z2404 u39 39),Z3528⟩,⟨Z503,Z1611,(R u84 Z2683 84),Z3755⟩,⟨(R u71 Z746 71),Z1905,(R u57 Z2924 57),Z3968⟩,⟨(R u22 Z1032 22),Z2219,Z3251,(R u22 Z1032 22)⟩⟩,⟨⟨(R u22 Z267 22),Z1500,(R (R Z2460 u44 44) u64 64),Z3610⟩,⟨Z560,(R Z1653 u92 92),(R u101 Z2742 101),Z3820⟩,⟨Z775,(R u101 Z1941 101),(R u121 Z3036 121),Z4047⟩,⟨(R u7 Z1146 7),Z2262,Z3309,(R u7 Z1146 7)⟩⟩,⟨⟨(R u7 Z341 7),Z1555,Z2487,Z3649⟩,⟨Z609,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2817,Z3860⟩,⟨Z799,(R Z2061 u103 103),(R (R Z3102 u92 92) u122 122),Z4106⟩,⟨(R u22 Z1196 22),(R u101 Z2304 101),Z3353,(R u22 Z1196 22)⟩⟩,⟨⟨Z440,Z1582,Z2639,Z3708⟩,⟨Z700,(R Z1843 u44 44),Z2863,Z3882⟩,⟨(R (R Z942 u3 3) u20 20),Z2144,(R Z3155 u126 126),Z4146⟩,⟨Z1341,Z2351,Z3437,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z1416 u20 20) u26 26),Z2409,Z3545⟩,⟨(R u73 Z520 73),Z1618,(R u84 Z2693 84),Z3759⟩,⟨Z758,(R u37 Z1909 37),(R u57 Z2928 57),(R (R Z3974 u50 50) u114 114)⟩,⟨(R u22 Z1092 22),Z2250,Z3260,(R u22 Z1092 22)⟩⟩,⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),(R u62 (R u22 Z1509 22) 62),Z2464,Z3616⟩,⟨(R Z571 u44 44),(R Z1658 u92 92),(R u22 Z2757 22),Z3825⟩,⟨Z779,Z2028,(R u121 Z3040 121),Z4056⟩,⟨(R u71 Z1161 71),Z2266,(R Z3314 u126 126),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z365 71),Z1559,(R u121 Z2525 121),Z3658⟩,⟨(R u73 Z631 73),(R (R (R Z1813 u67 67) u97 97) u103 103),(R Z2830 u39 39),Z3864⟩,⟨Z803,(R u57 Z2076 57),(R u62 (R u57 Z3110 57) 62),Z4132⟩,⟨(R u84 Z1213 84),(R u62 Z2332 62),Z3382,(R u84 Z1213 84)⟩⟩,⟨⟨(R (R Z461 u9 9) u26 26),Z1586,Z2645,Z3716⟩,⟨(R u7 Z716 7),Z1865,(R Z2881 u64 64),Z3939⟩,⟨(R (R Z969 u67 67) u81 81),(R Z2167 u122 122),(R (R u62 (R Z3181 u58 58) 62) u64 64),Z4152⟩,⟨Z1355,Z2368,Z3446,Z1355⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z1470,(R Z2430 u103 103),Z3575⟩,⟨(R u73 Z531 73),(R Z1629 u64 64),(R u37 Z2712 37),Z3764⟩,⟨Z765,(R u101 Z1932 101),(R u121 Z2937 121),Z3979⟩,⟨(R u22 (R Z1101 u18 18) 22),Z2254,Z3295,(R u22 (R Z1101 u18 18) 22)⟩⟩,⟨⟨(R u71 Z321 71),(R u62 Z1516 62),Z2476,Z3620⟩,⟨Z590,Z1730,(R u62 (R u22 Z2773 22) 62),Z3829⟩,⟨Z788,(R Z2034 u39 39),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4061⟩,⟨(R u71 Z1169 71),Z2270,Z3322,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z370 71),Z1566,Z2600,Z3666⟩,⟨Z655,Z1819,Z2837,Z3874⟩,⟨Z808,(R u121 (R u73 Z2100 73) 121),(R u57 Z3117 57),Z4136⟩,⟨(R u84 Z1226 84),(R u62 Z2341 62),Z3388,(R u84 Z1226 84)⟩⟩,⟨⟨(R u90 (R u73 Z472 73) 90),Z1592,Z2655,Z3724⟩,⟨(R u7 Z723 7),Z1870,Z2901,Z3951⟩,⟨(R u84 Z1002 84),Z2185,Z3226,(R (R Z4157 u50 50) u114 114)⟩,⟨(R Z1365 u59 59),Z2382,Z3469,(R Z1365 u59 59)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z1495 u89 89),Z2439,Z3585⟩,⟨Z547,Z1634,(R u101 Z2732 101),Z3791⟩,⟨Z771,(R u101 Z1937 101),(R u121 Z3026 121),Z4042⟩,⟨(R u7 Z1139 7),Z2258,Z3299,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z335 7),(R u90 Z1538 90),Z2482,Z3642⟩,⟨(R Z597 u92 92),(R (R (R Z1761 u66 66) u97 97) u114 114),Z2806,Z3837⟩,⟨Z795,Z2056,Z3084,(R (R Z4073 u50 50) u114 114)⟩,⟨(R u71 Z1175 71),(R u37 Z2281 37),Z3333,(R u71 Z1175 71)⟩⟩,⟨⟨(R u73 (R u65 Z422 65) 73),Z1572,(R Z2615 u59 59),Z3690⟩,⟨Z675,Z1830,(R Z2856 u103 103),Z3878⟩,⟨Z917,(R (R Z2138 u44 44) u58 58),(R u121 Z3143 121),(R (R Z4141 u50 50) u114 114)⟩,⟨(R u57 Z1250 57),(R u62 Z2345 62),Z3425,(R u57 Z1250 57)⟩⟩,⟨⟨(R u90 Z482 90),Z1605,Z2679,Z3746⟩,⟨(R u71 Z736 71),(R u101 Z1891 101),Z2909,Z3957⟩,⟨Z1023,(R (R Z2195 u44 44) u59 59),(R (R Z3234 u59 59) u64 64),Z4166⟩,⟨(R (R Z1388 u89 89) u92 92),Z2389,Z3501,(R (R Z1388 u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1401,(R Z2406 u39 39),Z3530⟩,⟨(R (R Z514 u3 3) u9 9),Z1612,Z2690,Z3756⟩,⟨(R u71 Z748 71),(R u37 Z1906 37),(R u57 Z2925 57),Z3971⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2220,Z3257,(R (R (R Z1072 u69 69) u81 81) u86 86)⟩⟩,⟨⟨(R Z269 u5 5),Z1503,(R (R Z2461 u44 44) u64 64),Z3613⟩,⟨(R Z568 u44 44),(R Z1654 u92 92),(R u101 Z2745 101),Z3821⟩,⟨Z776,Z2011,(R u121 Z3037 121),Z4049⟩,⟨(R u7 Z1148 7),Z2263,Z3310,(R u7 Z1148 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1556,Z2488,Z3651⟩,⟨(R (R Z621 u5 5) u9 9),(R (R (R Z1788 u3 3) u33 33) u39 39),Z2821,Z3861⟩,⟨Z800,Z2064,(R (R Z3104 u92 92) u122 122),(R (R Z4108 u50 50) u114 114)⟩,⟨(R u22 Z1197 22),(R u101 Z2317 101),Z3359,(R u22 Z1197 22)⟩⟩,⟨⟨Z453,Z1583,Z2641,Z3710⟩,⟨Z701,Z1853,Z2869,Z3883⟩,⟨(R u84 Z948 84),Z2161,(R u62 Z3166 62),(R (R Z4147 u50 50) u114 114)⟩,⟨Z1344,Z2356,Z3439,Z1344⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1418 u20 20) u26 26),Z2414,Z3550⟩,⟨(R u73 Z522 73),Z1623,Z2700,Z3760⟩,⟨Z759,(R u37 Z1911 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3975⟩,⟨(R u22 (R Z1097 u18 18) 22),Z2251,Z3261,(R u22 (R Z1097 u18 18) 22)⟩⟩,⟨⟨(R u7 Z305 7),(R u62 Z1510 62),Z2472,Z3617⟩,⟨(R Z572 u44 44),Z1712,(R u62 (R u22 Z2762 22) 62),Z3826⟩,⟨Z780,Z2029,(R u121 Z3041 121),Z4057⟩,⟨(R u71 Z1163 71),Z2267,Z3318,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1560,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3661⟩,⟨(R u73 Z637 73),(R (R (R Z1814 u67 67) u97 97) u103 103),(R Z2832 u39 39),Z3866⟩,⟨Z804,(R (R Z2086 u9 9) u33 33),(R u62 (R u57 Z3111 57) 62),Z4133⟩,⟨(R u84 Z1215 84),(R u62 Z2335 62),Z3384,(R u84 Z1215 84)⟩⟩,⟨⟨(R u73 Z467 73),Z1588,Z2647,Z3718⟩,⟨(R u7 Z719 7),Z1867,(R Z2883 u64 64),Z3943⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z2168 u122 122),(R u62 (R Z3183 u58 58) 62),(R (R Z4153 u50 50) u114 114)⟩,⟨Z1358,Z2370,Z3449,Z1358⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z1471,(R Z2432 u103 103),Z3578⟩,⟨(R u73 Z535 73),(R Z1630 u64 64),(R u37 Z2716 37),Z3769⟩,⟨Z768,(R u101 Z1933 101),(R u121 Z2940 121),Z4034⟩,⟨(R u22 (R Z1102 u18 18) 22),Z2255,Z3296,(R u22 (R Z1102 u18 18) 22)⟩⟩,⟨⟨(R u71 Z330 71),(R u62 (R u22 Z1520 22) 62),Z2477,Z3632⟩,⟨(R Z593 u92 92),(R (R Z1735 u33 33) u50 50),(R (R (R Z2801 u86 86) u114 114) u126 126),Z3830⟩,⟨Z790,Z2050,(R (R (R Z3074 u58 58) u59 59) u64 64),Z4070⟩,⟨(R u71 Z1171 71),Z2271,Z3324,(R u71 Z1171 71)⟩⟩,⟨⟨Z386,Z1568,Z2606,Z3668⟩,⟨Z664,Z1822,Z2839,Z3875⟩,⟨(R u1 Z823 1),(R u121 (R u73 Z2106 73) 121),(R u57 Z3118 57),Z4137⟩,⟨(R u84 Z1227 84),Z2342,Z3390,(R u84 Z1227 84)⟩⟩,⟨⟨(R u90 (R u73 Z476 73) 90),Z1597,Z2664,Z3733⟩,⟨(R u7 Z725 7),(R u37 Z1875 37),Z2906,Z3952⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z2191 u44 44) u59 59),Z3231,Z4159⟩,⟨(R Z1367 u59 59),Z2383,Z3470,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z1496 u89 89),Z2450,Z3589⟩,⟨Z549,Z1635,(R u101 Z2734 101),Z3800⟩,⟨Z772,(R u101 Z1938 101),(R u121 Z3027 121),Z4043⟩,⟨(R u7 Z1141 7),Z2259,Z3300,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z1550 u86 86) u126 126),Z2484,Z3644⟩,⟨(R Z598 u92 92),(R (R (R Z1763 u66 66) u97 97) u114 114),Z2808,Z3854⟩,⟨Z796,Z2057,(R Z3099 u122 122),Z4076⟩,⟨Z1182,(R u37 Z2291 37),Z3339,Z1182⟩⟩,⟨⟨(R u73 (R u65 Z424 65) 73),Z1579,(R Z2616 u59 59),Z3692⟩,⟨Z678,Z1831,(R Z2858 u103 103),Z3879⟩,⟨Z932,(R (R Z2140 u44 44) u58 58),(R u121 Z3144 121),Z4142⟩,⟨(R u57 Z1253 57),(R u62 Z2346 62),Z3427,(R u57 Z1253 57)⟩⟩,⟨⟨(R u90 Z485 90),Z1606,(R u84 Z2680 84),Z3750⟩,⟨(R u71 Z739 71),(R u101 Z1892 101),Z2910,Z3963⟩,⟨(R u22 Z1025 22),Z2205,(R (R Z3236 u59 59) u64 64),(R u22 Z1025 22)⟩,⟨(R (R Z1389 u89 89) u92 92),Z2392,Z3505,(R (R Z1389 u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z1404,(R Z2407 u39 39),Z3531⟩,⟨(R (R Z515 u3 3) u9 9),Z1614,(R u84 Z2691 84),Z3757⟩,⟨(R u71 Z749 71),(R u37 Z1907 37),(R u57 Z2926 57),Z3972⟩,⟨(R u22 Z1080 22),Z2221,Z3258,(R u22 Z1080 22)⟩⟩,⟨⟨Z288,(R u62 Z1504 62),Z2462,Z3614⟩,⟨(R Z569 u44 44),(R Z1655 u92 92),Z2753,Z3823⟩,⟨Z777,Z2022,(R u121 Z3038 121),Z4050⟩,⟨(R u7 Z1149 7),Z2264,(R Z3311 u126 126),(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1557,(R u57 Z2506 57),Z3652⟩,⟨(R (R Z625 u5 5) u9 9),(R (R (R Z1791 u3 3) u33 33) u39 39),Z2824,Z3862⟩,⟨Z801,(R u57 Z2067 57),Z3105,Z4110⟩,⟨Z1202,Z2329,Z3372,Z1202⟩⟩,⟨⟨Z455,Z1584,Z2643,Z3713⟩,⟨(R u7 Z713 7),Z1860,Z2875,Z3885⟩,⟨(R u84 Z950 84),(R Z2164 u122 122),(R (R u62 (R Z3179 u58 58) 62) u64 64),Z4149⟩,⟨Z1347,Z2362,Z3443,Z1347⟩⟩⟩,⟨⟨⟨Z141,Z1447,Z2415,Z3572⟩,⟨(R u73 Z523 73),Z1627,(R u37 Z2703 37),Z3762⟩,⟨Z761,(R u37 Z1912 37),(R u121 Z2935 121),Z3976⟩,⟨(R u22 (R Z1098 u18 18) 22),Z2252,Z3262,(R u22 (R Z1098 u18 18) 22)⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u22 Z1514 22),Z2473,Z3618⟩,⟨Z579,Z1723,(R u62 Z2767 62),Z3827⟩,⟨Z785,Z2031,Z3050,Z4058⟩,⟨(R u71 Z1165 71),Z2268,Z3319,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1562,Z2594,Z3663⟩,⟨(R Z649 u69 69),(R (R (R Z1817 u67 67) u97 97) u103 103),Z2833,Z3868⟩,⟨Z805,(R u121 Z2093 121),(R u62 (R u57 Z3112 57) 62),(R (R Z4134 u50 50) u114 114)⟩,⟨Z1217,Z2336,Z3385,Z1217⟩⟩,⟨⟨(R u90 (R u73 Z469 73) 90),Z1589,Z2652,Z3719⟩,⟨(R u7 Z720 7),Z1868,(R Z2885 u64 64),Z3944⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z2169 u122 122),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R (R Z4154 u50 50) u114 114)⟩,⟨(R Z1363 u59 59),(R Z2379 u126 126),Z3458,(R Z1363 u59 59)⟩⟩⟩,⟨⟨⟨Z185,Z1477,(R Z2434 u103 103),Z3579⟩,⟨Z538,(R Z1631 u64 64),Z2722,Z3784⟩,⟨Z769,(R u101 Z1934 101),(R u121 Z2942 121),Z4035⟩,⟨Z1129,Z2256,Z3297,Z1129⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u90 Z1527 90),Z2479,Z3633⟩,⟨(R Z595 u92 92),(R (R Z1737 u33 33) u50 50),(R (R (R Z2804 u86 86) u114 114) u126 126),Z3833⟩,⟨Z791,Z2051,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4071⟩,⟨(R u71 Z1172 71),Z2273,Z3328,(R u71 Z1172 71)⟩⟩,⟨⟨(R u73 (R u65 Z415 65) 73),Z1569,Z2610,Z3670⟩,⟨Z668,Z1824,Z2841,Z3876⟩,⟨(R u1 Z827 1),Z2117,(R u57 Z3124 57),Z4139⟩,⟨Z1228,(R u62 Z2343 62),Z3413,Z1228⟩⟩,⟨⟨(R u90 Z478 90),Z1598,(R (R Z2669 u20 20) u50 50),Z3735⟩,⟨Z728,(R u37 Z1885 37),Z2907,(R (R Z3954 u50 50) u114 114)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R (R Z2193 u44 44) u59 59),(R (R Z3232 u59 59) u64 64),Z4162⟩,⟨Z1385,Z2385,Z3477,Z1385⟩⟩⟩,⟨⟨⟨(R u22 Z261 22),(R Z1498 u89 89),(R (R Z2456 u44 44) u64 64),Z3591⟩,⟨Z552,Z1636,(R u101 Z2738 101),Z3801⟩,⟨Z773,(R u101 Z1939 101),(R u121 Z3028 121),(R (R Z4044 u50 50) u114 114)⟩,⟨(R u7 Z1143 7),Z2260,Z3307,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z338 7),Z1553,Z2485,Z3645⟩,⟨Z599,Z1765,Z2811,Z3858⟩,⟨Z797,(R Z2059 u103 103),(R (R Z3100 u92 92) u122 122),Z4078⟩,⟨(R u22 Z1184 22),(R u37 Z2294 37),Z3341,(R u22 Z1184 22)⟩⟩,⟨⟨(R u73 (R u65 Z428 65) 73),Z1580,(R Z2618 u59 59),Z3699⟩,⟨Z681,Z1834,Z2859,Z3880⟩,⟨(R (R Z938 u3 3) u20 20),(R (R Z2141 u44 44) u58 58),(R u121 Z3149 121),Z4143⟩,⟨(R u90 (R u82 Z1331 82) 90),(R u62 Z2348 62),Z3432,(R u90 (R u82 Z1331 82) 90)⟩⟩,⟨⟨Z493,Z1607,Z2681,Z3752⟩,⟨(R u71 Z740 71),(R u101 Z1901 101),Z2911,Z3964⟩,⟨(R u22 Z1028 22),Z2217,Z3246,(R u22 Z1028 22)⟩,⟨(R (R Z1390 u89 89) u92 92),Z2394,Z3506,(R (R Z1390 u89 89) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z1413,(R Z2408 u39 39),Z3534⟩,⟨(R (R Z519 u3 3) u9 9),Z1617,(R u84 Z2692 84),Z3758⟩,⟨(R u71 Z751 71),(R u37 Z1908 37),(R u57 Z2927 57),Z3973⟩,⟨(R u22 Z1091 22),Z2222,Z3259,(R u22 Z1091 22)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),(R u22 Z1508 22),Z2463,Z3615⟩,⟨(R Z570 u44 44),(R Z1657 u92 92),(R u62 Z2755 62),Z3824⟩,⟨Z778,Z2025,(R u121 Z3039 121),Z4053⟩,⟨(R u71 Z1158 71),Z2265,(R Z3313 u126 126),(R u71 Z1158 71)⟩⟩,⟨⟨(R u7 Z344 7),Z1558,(R (R Z2511 u33 33) u50 50),Z3654⟩,⟨(R u73 Z626 73),Z1799,(R Z2829 u39 39),Z3863⟩,⟨Z802,(R u57 Z2070 57),(R u62 (R u57 Z3106 57) 62),Z4111⟩,⟨(R Z1207 u20 20),Z2330,Z3380,(R Z1207 u20 20)⟩⟩,⟨⟨Z458,Z1585,Z2644,Z3715⟩,⟨(R u7 Z714 7),Z1862,(R Z2880 u64 64),Z3886⟩,⟨(R u84 Z952 84),(R Z2166 u122 122),(R (R u62 (R Z3180 u58 58) 62) u64 64),Z4150⟩,⟨Z1353,Z2366,Z3445,Z1353⟩⟩⟩,⟨⟨⟨Z156,Z1469,Z2418,Z3574⟩,⟨Z529,(R Z1628 u64 64),(R u37 Z2710 37),Z3763⟩,⟨Z764,(R u37 Z1913 37),(R u121 Z2936 121),Z3977⟩,⟨(R u22 (R Z1099 u18 18) 22),Z2253,Z3263,(R u22 (R Z1099 u18 18) 22)⟩⟩,⟨⟨(R u71 Z320 71),(R u62 (R u22 Z1515 22) 62),Z2474,Z3619⟩,⟨Z583,Z1727,(R u62 (R u22 Z2768 22) 62),Z3828⟩,⟨Z787,(R Z2033 u39 39),Z3052,(R (R Z4059 u50 50) u114 114)⟩,⟨(R u71 Z1167 71),Z2269,Z3321,(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1563,Z2597,Z3665⟩,⟨Z652,Z1818,Z2834,Z3873⟩,⟨Z806,(R u121 Z2096 121),(R u57 Z3116 57),Z4135⟩,⟨(R u84 Z1225 84),(R u62 Z2339 62),Z3386,(R u84 Z1225 84)⟩⟩,⟨⟨(R u73 Z470 73),Z1590,Z2653,Z3722⟩,⟨(R u7 Z722 7),Z1869,Z2897,Z3945⟩,⟨(R u84 (R u82 Z1000 82) 84),Z2170,Z3211,(R (R Z4155 u50 50) u114 114)⟩,⟨(R Z1364 u59 59),(R Z2380 u126 126),Z3467,(R Z1364 u59 59)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z1494 u89 89),Z2435,Z3582⟩,⟨Z546,(R Z1632 u64 64),(R u101 Z2729 101),Z3787⟩,⟨Z770,(R u101 Z1936 101),(R (R u121 (R Z2945 u89 89) 121) u122 122),Z4041⟩,⟨(R u7 Z1137 7),Z2257,Z3298,(R u7 Z1137 7)⟩⟩,⟨⟨Z334,(R u90 Z1532 90),Z2481,Z3635⟩,⟨(R Z596 u92 92),Z1749,(R (R (R Z2805 u86 86) u114 114) u126 126),Z3835⟩,⟨Z794,Z2054,(R (R (R Z3076 u44 44) u58 58) u59 59),Z4072⟩,⟨(R u71 Z1174 71),(R u37 Z2278 37),Z3331,(R u71 Z1174 71)⟩⟩,⟨⟨(R u73 (R u65 Z418 65) 73),Z1571,Z2613,Z3689⟩,⟨Z674,Z1825,(R Z2855 u103 103),Z3877⟩,⟨(R Z833 u18 18),Z2124,(R u121 Z3142 121),Z4140⟩,⟨(R u57 Z1248 57),Z2344,Z3424,(R u57 Z1248 57)⟩⟩,⟨⟨Z479,Z1603,Z2678,Z3739⟩,⟨(R u71 Z733 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2908,Z3956⟩,⟨(R (R u84 Z1021 84) u92 92),(R (R Z2194 u44 44) u59 59),(R (R Z3233 u59 59) u64 64),Z4164⟩,⟨Z1386,Z2388,Z3486,Z1386⟩⟩⟩,⟨⟨⟨(R u22 Z264 22),(R Z1499 u89 89),(R (R Z2458 u44 44) u64 64),Z3596⟩,⟨Z558,Z1646,(R u101 Z2740 101),Z3806⟩,⟨Z774,(R u101 Z1940 101),(R u121 Z3029 121),Z4046⟩,⟨(R u7 Z1145 7),Z2261,Z3308,(R u7 Z1145 7)⟩⟩,⟨⟨(R u7 Z340 7),Z1554,Z2486,Z3647⟩,⟨Z602,Z1773,Z2815,Z3859⟩,⟨Z798,(R Z2060 u103 103),(R (R Z3101 u92 92) u122 122),Z4105⟩,⟨Z1191,Z2299,Z3351,Z1191⟩⟩,⟨⟨(R (R u73 Z436 73) u89 89),Z1581,(R Z2620 u59 59),Z3707⟩,⟨Z694,(R Z1839 u44 44),Z2860,Z3881⟩,⟨(R (R Z940 u3 3) u20 20),(R (R Z2143 u44 44) u58 58),(R u121 Z3150 121),Z4144⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R u62 Z2349 62),Z3433,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122)⟩⟩,⟨⟨Z499,Z1609,(R u84 Z2682 84),Z3754⟩,⟨(R u71 Z745 71),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2923 57),Z3965⟩,⟨(R u22 Z1030 22),Z2218,Z3247,(R u22 Z1030 22)⟩,⟨(R (R Z1391 u89 89) u92 92),Z2401,Z3527,(R (R Z1391 u89 89) u92 92)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2051553 ok2051553)
