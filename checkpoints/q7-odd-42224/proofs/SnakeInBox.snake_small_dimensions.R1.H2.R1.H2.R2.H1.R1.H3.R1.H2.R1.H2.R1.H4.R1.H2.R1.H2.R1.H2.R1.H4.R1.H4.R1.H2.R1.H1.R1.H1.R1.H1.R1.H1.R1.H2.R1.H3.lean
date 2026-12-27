import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1565983 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3375425) (lf 141839281831940) (lf 141839281831940)) (lf 56628003282983) (lf 125908377247941) (lf 1044962122311188646)) (node (node (lf 82209907429036952849055752) (lf 3375473) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103915460059301) (lf 5839151123) (lf 139654017663206)) (node (node (lf 48930482233353) (lf 125356540198966) (lf 48930482233353) (lf 48930482233353)) (lf 11437260579116744491030) (lf 14967087323) (lf 16846250171)) (node (lf 53328528793625) (lf 35738356244511) (lf 53332690051153) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3260747) (lf 11074084997) (lf 11074084997)) (lf 1035927981531660455) (lf 15637995657) (lf 15638241449)) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (lf 7449485359) (lf 12544200348022960848916) (lf 1007735)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 101717107875993) (lf 68725718605853) (lf 1153060609606910140)) (node (lf 88521223381137) (lf 140200686117051) (lf 8302034753247350751392) (lf 3326231))) (node (node (node (lf 92918464454789) (lf 3539287) (lf 92918464454789) (lf 92918464454789)) (lf 101716168335497) (lf 5436448837) (lf 59930565189677)) (node (node (lf 117108257235077) (lf 94568469331996) (lf 117108257235077) (lf 117108257235077)) (lf 1450033) (lf 122610110882003) (lf 1728691)) (node (lf 88521223397525) (lf 9224227824150620029098) (lf 139103322218709) (lf 141304358887615)) (node (lf 87650737709102135901454371) (lf 35738356260897) (lf 15772442787) (lf 3227943))) (node (node (node (lf 112711552868493) (lf 3457381) (lf 112711552868493) (lf 112711552868493)) (lf 10994520702001000833058) (lf 8707854109071898083468) (lf 139104127393965)) (node (node (lf 10256777044239291965458) (lf 102266124582956) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 106114751733905) (lf 119311441764505) (lf 2056315)) (node (lf 4228112411) (lf 106115557187741) (lf 53332690001951) (lf 3162371)) (node (lf 55528357404677) (lf 7121298999747529801888) (lf 1892455) (lf 3277107)))) (node (node (node (node (lf 10872832132) (lf 3506497) (lf 10872832132) (lf 10872832132)) (lf 10847144907794660253730) (lf 1026937276964839556) (lf 7047274597)) (node (node (lf 11879456905) (lf 3482023) (lf 11879456905) (lf 11879456905)) (lf 130304007577765) (lf 14698602707) (lf 7449976937)) (node (node (lf 10330573015638421454856) (lf 138550948364346) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 11437512784544503480342) (lf 14967070931) (lf 68726792364093)) (node (lf 53328528777241) (lf 69823350956087) (lf 53332555735073) (lf 3162383))) (node (node (node (lf 13221601413) (lf 3211601) (lf 13221601413) (lf 13221601413)) (lf 22542605918217) (lf 1044953874766020804) (lf 16040960235)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 7449600047) (lf 117112149942421) (lf 1007715)) (node (node (lf 50029859659795) (lf 139653278580836) (lf 50029859659795) (lf 50029859659795)) (lf 12953526425) (lf 68725987057741) (lf 2089087)) (node (lf 123705863938193) (lf 140200686117023) (lf 9445746396616225063072) (lf 3473689))) (node (node (node (lf 11342520453) (lf 3318163) (lf 11342520453) (lf 11342520453)) (lf 6789194545579406164104) (lf 7315497029) (lf 7315693613)) (node (node (lf 954846693886673028) (lf 123155772080156) (lf 954846693886673028) (lf 954846693886673028)) (lf 35737416605737) (lf 122609976533143) (lf 8523800631)) (node (lf 103914386186389) (lf 9224227823600260169882) (lf 139103322218653) (lf 1153061709118554302)) (node (lf 11476983971) (lf 1441187619047702576) (lf 59930430971941) (lf 3375401))) (node (node (node (lf 385041) (lf 3408231) (lf 385041) (lf 385041)) (lf 102815948431523) (lf 6510223377) (lf 7449960551)) (node (node (lf 118209782161559) (lf 1523770) (lf 118209782161559) (lf 118209782161559)) (lf 3959873587) (lf 14564384921) (lf 8389615675)) (node (lf 10805829787) (lf 139100906021021) (lf 12913153249393756520478) (lf 3252619)) (node (lf 125905424130211) (lf 9445602263833815416992) (lf 108203214782563847118798918) (lf 3473719)))) (node (node (node (node (lf 2483101701) (lf 3227973) (lf 2483101701) (lf 2483101701)) (lf 100617059377319) (lf 15503909063) (lf 15638257893)) (node (node (lf 14027202705) (lf 3391859) (lf 14027202705) (lf 14027202705)) (lf 8707709976289488486564) (lf 1744981) (lf 7449747505)) (node (node (lf 101715094462601) (lf 139650862661696) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091735) (lf 16846119067) (lf 14020088513050138345532)) (node (lf 53330676293657) (lf 34638576148511) (lf 12986944728738600452128) (lf 3293455))) (node (node (node (lf 7231862348606289805445) (lf 3424597) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786647049) (lf 1044953874766004360) (lf 16846282987)) (node (node (lf 46731190542357) (lf 3383707) (lf 46731190542357) (lf 46731190542357)) (lf 16040468655) (lf 990910679573102740) (lf 811059)) (node (lf 102814874558611) (lf 94905178124558541550665770) (lf 68725718556701) (lf 69826438225983)) (node (lf 8265006124671624773784) (lf 140200551866543) (lf 6778806307) (lf 3277083))) (node (node (node (lf 756688309946753156) (lf 3440993) (lf 756688309946753156) (lf 756688309946753156)) (lf 8560118009301034123400) (lf 14027432133) (lf 68726792429613)) (node (node (lf 17044108140563) (lf 116559507521576) (lf 17044108140563) (lf 17044108140563)) (lf 4362477609) (lf 999917878962077846) (lf 17248887001)) (node (lf 8117414157133615939724) (lf 68723839311931) (lf 139103053652125) (lf 17249067261)) (node (lf 8338730055520019054755) (lf 1441187618913386528) (lf 13134568226422340206628) (lf 3506473))) (node (node (node (lf 1433759) (lf 3539303) (lf 1433759) (lf 1433759)) (lf 1053937981860438178) (lf 123709085556881) (lf 7449927727)) (node (node (lf 819742003801809042) (lf 1835104) (lf 819742003801809042) (lf 819742003801809042)) (lf 3959840787) (lf 14564368537) (lf 8255135803)) (node (lf 10671579287) (lf 139100905906333) (lf 140202833862871) (lf 3326211)) (node (lf 125905424130181) (lf 1459212463857246212) (lf 108203214782563847118569510) (lf 3391803)))) (node (node (node (node (lf 2483200005) (lf 3342663) (lf 2483200005) (lf 2483200005)) (lf 127005875298467) (lf 15637995717) (lf 15638257833)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (lf 8707709976289488437388) (lf 51132995510293) (lf 13577299093589848621104)) (node (node (lf 7969714099905612644488) (lf 123159664394326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 828762948696850582) (lf 68725987057755) (lf 141304224653533)) (node (lf 106113677910173) (lf 96114251522628260181950494) (lf 123710025179345) (lf 3522833))) (node (node (node (lf 22541666230281) (lf 3408215) (lf 22541666230281) (lf 22541666230281)) (lf 10920940888539839889416) (lf 1925325) (lf 1941613)) (node (node (lf 117108257235091) (lf 3506559) (lf 117108257235091) (lf 117108257235091)) (lf 12819226791) (lf 103366625961301253300994070) (lf 2056403)) (node (lf 1286173) (lf 105015911211163) (lf 139103053766869) (lf 14093884496544365527102)) (node (lf 2617548835) (lf 9371810785588751483038) (lf 15772459235) (lf 3424547))) (node (node (node (lf 9887797121270329483268) (lf 3539297) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 32438613270563) (lf 15906480325) (lf 139104127639725)) (node (node (lf 47830836387863) (lf 126455112319016) (lf 47830836387863) (lf 47830836387863)) (lf 106114751783085) (lf 53332287348761) (lf 17181769912)) (node (lf 2214846487) (lf 68723839311901) (lf 1826911) (lf 17249050849)) (node (lf 55528357404707) (lf 141300197744817) (lf 1062977070778040516) (lf 3309867))) (node (node (node (lf 3288473609) (lf 3211631) (lf 3288473609) (lf 3288473609)) (lf 90673421238059478307651596) (lf 5839167571) (lf 13503584176538450182190)) (node (node (lf 1253401) (lf 2080894) (lf 1253401) (lf 1253401)) (lf 12282388627) (lf 1794139) (lf 16980598971)) (node (lf 14966579351) (lf 1135012671898615964) (lf 1008928926708973726) (lf 3547567)) (node (lf 1368103) (lf 13758931077) (lf 127008828350631) (lf 3277117))))) (node (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (lf 56628540153895) (lf 117111747289221) (lf 1071984270166769830)) (node (node (lf 9731940489) (lf 3408241) (lf 9731940489) (lf 9731940489)) (lf 95119232770189) (lf 14430150867) (lf 131407344877742)) (node (node (lf 10330320810210796666888) (lf 126456051843126) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11437512784544503578662) (lf 14832853203) (lf 16846119099)) (node (lf 53330676293663) (lf 69823350956091) (lf 53332690018337) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (lf 1035927981531652258) (lf 15638077637) (lf 1908905)) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (lf 4228243499) (lf 12544200349672429617172) (lf 974947)) (node (node (lf 32437673631771) (lf 126458870415456) (lf 32437673631771) (lf 32437673631771)) (lf 12416639145) (lf 53332555767885) (lf 1153060609606779068)) (node (lf 106113677893785) (lf 106115691372719) (lf 9445746397716005191840) (lf 3375385))) (node (node (node (lf 9731907717) (lf 3359067) (lf 9731907717) (lf 9731907717)) (lf 128105521160359) (lf 6241787981) (lf 68726792478765)) (node (node (lf 117108525670533) (lf 1277980) (lf 117108525670533) (lf 117108525670533)) (lf 35737416622121) (lf 119311441748167) (lf 137454121795762)) (node (lf 88521223397517) (lf 9224227824150620029082) (lf 123709890928797) (lf 141304358756543)) (node (lf 11208532131) (lf 35738356162593) (lf 1053968771944571042) (lf 3260711))) (node (node (node (lf 95118293049477) (lf 3506533) (lf 95118293049477) (lf 95118293049477)) (lf 10994736874783114616866) (lf 1712209) (lf 1135037413930598604)) (node (node (lf 100615582834835) (lf 123156845821996) (lf 100615582834835) (lf 100615582834835)) (lf 864788446912544912) (lf 15101272279) (lf 8523849851)) (node (lf 4228112407) (lf 139101174472891) (lf 69825498701855) (lf 3187075)) (node (lf 10773096719422698307588) (lf 9445602264933595545776) (lf 61029942616103) (lf 3359031)))) (node (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (lf 10847144912193109418018) (lf 1630279) (lf 57731273498665)) (node (node (lf 14026940553) (lf 3506545) (lf 14026940553) (lf 14026940553)) (lf 130304812884133) (lf 14430134419) (lf 7449976913)) (node (node (lf 10330573015638421438472) (lf 123158187999296) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 105015777091763) (lf 16846151899) (lf 1711436586065690716)) (node (lf 53330676293661) (lf 69823350956079) (lf 53332287299617) (lf 3211535))) (node (node (node (lf 11074183301) (lf 3342673) (lf 11074183301) (lf 11074183301)) (lf 57727112241189) (lf 972891882010476680) (lf 15906726115)) (node (node (lf 15944596496403) (lf 3506557) (lf 15944596496403) (lf 15944596496403)) (lf 91277957943850287122169894) (lf 990910679573217476) (lf 1007699)) (node (node (lf 10404224882845128286226) (lf 138553901154406) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12416524441) (lf 53332555702301) (lf 69827243663455)) (node (lf 123708011454621) (lf 105015911309487) (lf 1859683) (lf 3490073))) (node (node (node (lf 10268844169) (lf 3342687) (lf 10268844169) (lf 10268844169)) (lf 8560118009301034123428) (lf 5167947789) (lf 8389501005)) (node (node (lf 954848892909928580) (lf 94569274638376) (lf 954848892909928580) (lf 954848892909928580)) (lf 3288703017) (lf 999917878962176198) (lf 7986798679)) (node (lf 121506572230805) (lf 1548349) (lf 139103053717709) (lf 1153061709118423230)) (node (lf 12013854883) (lf 1441187619047702560) (lf 57731139018789) (lf 3408169))) (node (node (node (lf 148437157003280) (lf 3424615) (lf 148437157003280) (lf 148437157003280)) (lf 129205167038635) (lf 1513262256791060496) (lf 8523735147)) (node (node (lf 118208171532435) (lf 1572928) (lf 118208171532435) (lf 118208171532435)) (lf 3691405347) (lf 15101272277) (lf 8523833451)) (node (lf 10805829783) (lf 106115557073053) (lf 12913288357382577635358) (lf 3260675)) (node (lf 125905692565667) (lf 1613893) (lf 108203214782563847118798886) (lf 3506487)))) (node (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 15436792007) (lf 15638257893)) (node (node (lf 7674638256168252833928) (lf 3424627) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707655931444491223180) (lf 51132995624981) (lf 7047094321)) (node (node (lf 88520954912905) (lf 123159530176596) (lf 88520954912905) (lf 88520954912905)) (lf 101717107859607) (lf 9224371956933029675162) (lf 1711436585126035516)) (node (lf 53330676293649) (lf 69823216705591) (lf 12986944728738332016672) (lf 3326223))) (node (node (node (lf 1122313) (lf 3473749) (lf 1122313) (lf 1122313)) (lf 57727112224777) (lf 876635) (lf 16040943787)) (node (node (lf 46730922074117) (lf 3408255) (lf 46730922074117) (lf 46730922074117)) (lf 11745452199) (lf 1761367) (lf 679987)) (node (lf 120409073885339) (lf 94905178124558541550665754) (lf 68725718491165) (lf 14093884496544902529118)) (node (lf 8265006124671624741008) (lf 140200551866527) (lf 7181492323) (lf 3391773))) (node (node (node (lf 1155085) (lf 3473761) (lf 1155085) (lf 1155085)) (lf 8560118009301034107016) (lf 14832771277) (lf 59930162339885)) (node (node (lf 30238247673875) (lf 117659019165736) (lf 30238247673875) (lf 30238247673875)) (lf 3288670225) (lf 1777753) (lf 17248886969)) (node (lf 8117414155484147122316) (lf 68723570860061) (lf 9298167940976811344076) (lf 141304359002337)) (node (lf 1351717) (lf 106115691421881) (lf 13134550210374361710628) (lf 3522857))) (node (node (node (lf 11678236816) (lf 3359083) (lf 11678236816) (lf 11678236816)) (lf 1417261) (lf 15101206673) (lf 8523735087)) (node (node (lf 963857191877664914) (lf 1867876) (lf 963857191877664914) (lf 963857191877664914)) (lf 11289668611578869858322) (lf 1843417) (lf 17114833147)) (node (lf 12819095707) (lf 864795044787617948) (lf 140202833862815) (lf 3350935)) (node (lf 125905692565637) (lf 1459221259950268420) (lf 128108608413863) (lf 3506491)))) (node (node (node (node (lf 4630683653) (lf 3162443) (lf 4630683653) (lf 4630683653)) (lf 127005875364007) (lf 13356277897) (lf 15638257833)) (node (node (lf 10403094675) (lf 3449251) (lf 10403094675) (lf 10403094675)) (lf 1433647) (lf 12544200349672429731908) (lf 1657385143260282928)) (node (node (lf 7969822186296669536392) (lf 125358687682646) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855785096552431766) (lf 53332555816989) (lf 141304224653501)) (node (lf 123705863954589) (lf 106115691405495) (lf 123710025179297) (lf 3227925))) (node (node (node (lf 1188963496839159812) (lf 3424599) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 10920940892388331929608) (lf 1925339) (lf 7315742821)) (node (node (lf 117108525670547) (lf 3539327) (lf 117108525670547) (lf 117108525670547)) (lf 16040452263) (lf 103367511432038939215151126) (lf 2056371)) (node (lf 85837127537679366701088780) (lf 138001528610971) (lf 121510733455517) (lf 14093884494345342271550)) (node (lf 2885984291) (lf 9371810785588483047582) (lf 15369789603) (lf 3195173))) (node (node (node (lf 9887797121271134789636) (lf 3375461) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 58827831877675) (lf 15906611405) (lf 139104127590605)) (node (node (lf 47832447000599) (lf 138549740404776) (lf 47832447000599) (lf 47832447000599)) (lf 106114751783081) (lf 53332287332377) (lf 17181638840)) (node (lf 4228128799) (lf 68723570745373) (lf 53332690034775) (lf 17249050817)) (node (lf 24741763391493) (lf 141300197744801) (lf 1062977070778040484) (lf 3391789))) (node (node (node (lf 5435957257) (lf 3285391) (lf 5435957257) (lf 5435957257)) (lf 90673421238059478307602444) (lf 6107603027) (lf 140203773485287)) (node (node (lf 18143619768341) (lf 102266795671606) (lf 18143619768341) (lf 18143619768341)) (lf 12550824099) (lf 6376104027) (lf 17114816747)) (node (lf 14966841503) (lf 1564735) (lf 1144037465621479582) (lf 3383707)) (node (lf 30239321546787) (lf 15369674949) (lf 131407143297191) (lf 3326269))))) (node (node (node (node (node (lf 1335429) (lf 3440961) (lf 1335429) (lf 1335429)) (lf 56628540203047) (lf 125907840311429) (lf 1071983720075411622)) (node (node (lf 10805715085) (lf 3441009) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 14698586323) (lf 139654017663150)) (node (node (lf 10330573015638421454868) (lf 139650191573046) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11437512784544503578646) (lf 16846135515) (lf 2072701)) (node (lf 18143888220177) (lf 35738356211759) (lf 53332689952801) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3342667) (lf 10000375941) (lf 10000375941)) (lf 1384489) (lf 15637979273) (lf 1925227)) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (lf 4228243495) (lf 119311307530437) (lf 974931)) (node (node (lf 32437539397651) (lf 138553498501216) (lf 32437539397651) (lf 32437539397651)) (lf 12416639129) (lf 68725987057749) (lf 1139548160517701820)) (node (lf 123705863938201) (lf 140200686117047) (lf 9445746397716005126304) (lf 3408153))) (node (node (node (lf 92919001325701) (lf 3391835) (lf 92919001325701) (lf 92919001325701)) (lf 101716168319113) (lf 5436448781) (lf 8389501029)) (node (node (lf 702645114753925252) (lf 102265050841116) (lf 702645114753925252) (lf 702645114753925252)) (lf 3288719401) (lf 119311441649815) (lf 8523800679)) (node (lf 121506840682651) (lf 9224227824150619963546) (lf 139103322218701) (lf 140204578824415)) (node (lf 11476967587) (lf 35738221944865) (lf 1876069) (lf 3309863))) (node (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (lf 10994736881380318601250) (lf 6510223437) (lf 1067481769849749676)) (node (node (lf 118207768879251) (lf 126455380754476) (lf 118207768879251) (lf 118207768879251)) (lf 864788446912512144) (lf 1777879) (lf 8389615723)) (node (lf 6375596055) (lf 103916399599773) (lf 69825364451415) (lf 3195139)) (node (lf 10773348923200854310916) (lf 9445602264933595545760) (lf 57731273252903) (lf 3408183)))) (node (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (lf 100616656707747) (lf 21878194247) (lf 7047274537)) (node (node (lf 11879587985) (lf 3539313) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 14698569875) (lf 7449976881)) (node (node (lf 101715094462613) (lf 125357211287616) (lf 101715094462613) (lf 101715094462613)) (lf 101717107957911) (lf 14967070875) (lf 1711436586065690684)) (node (lf 35736342700049) (lf 69823350956063) (lf 12986944728738600517712) (lf 3244303))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (lf 26940786663433) (lf 1044953874094915720) (lf 15906726059)) (node (node (lf 46730922074131) (lf 3539325) (lf 46730922074131) (lf 46730922074131)) (lf 11879702695) (lf 990910679573217428) (lf 1007667)) (node (node (lf 10404368998033204142098) (lf 139653412798566) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 864792845495894168) (lf 68725987057693) (lf 69826975227967)) (node (lf 123705863905425) (lf 105015911309471) (lf 6913040483) (lf 3522841))) (node (node (node (lf 11342585993) (lf 3375457) (lf 11342585993) (lf 11342585993)) (lf 8560081976655523119240) (lf 7315628109) (lf 8389500973)) (node (node (lf 954848893111279748) (lf 1376296) (lf 954848893111279748) (lf 954848893111279748)) (lf 4362477613) (lf 999917878962176150) (lf 7986798647)) (node (lf 6936696433977169445004) (lf 35738222026797) (lf 121510330736797) (lf 1153061708313116862)) (node (lf 15235080355) (lf 11806208975238779502624) (lf 59930162274341) (lf 3424553))) (node (node (node (lf 1302673) (lf 3457383) (lf 1302673) (lf 1302673)) (lf 102816082649251) (lf 15101206733) (lf 7449960495)) (node (node (lf 118209782145171) (lf 1736788) (lf 118209782145171) (lf 118209782145171)) (lf 3691405331) (lf 1777877) (lf 8523833435)) (node (lf 12819112095) (lf 139101174472877) (lf 123710025195735) (lf 3285391)) (node (lf 95119098552453) (lf 55531042086981) (lf 108202919607636519910162470) (lf 3522871)))) (node (node (node (node (lf 2483134469) (lf 3211591) (lf 2483134469) (lf 2483134469)) (lf 100617059360931) (lf 14027382981) (lf 128108608659625)) (node (node (lf 1812127763) (lf 3506547) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488486540) (lf 51133264076869) (lf 1657385143260479568)) (node (node (lf 101715094446217) (lf 125358553464916) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552530086) (lf 1810525) (lf 141304224768237)) (node (lf 87046200935750735069642768) (lf 69823216672815) (lf 12986944727638820388896) (lf 3457297))) (node (node (node (lf 22541129293829) (lf 3539285) (lf 22541129293829) (lf 22541129293829)) (lf 10920688686960707141640) (lf 181426532859980) (lf 15772442795)) (node (node (lf 10182728842672787832836) (lf 3441023) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 12819226795) (lf 65427317907479) (lf 13651140118577370775602)) (node (lf 120409073868947) (lf 94905178115550791936065562) (lf 139103322218715) (lf 14093884496544902529086)) (node (lf 8265006124671490523280) (lf 140200551833775) (lf 6913024035) (lf 3522845))) (node (node (node (lf 15944059559941) (lf 3490145) (lf 15944059559941) (lf 15944059559941)) (lf 1400875) (lf 15906513101) (lf 139104127639781)) (node (node (lf 47830433718291) (lf 123156577386536) (lf 47830433718291) (lf 47830433718291)) (lf 4362477585) (lf 53332287348821) (lf 17248755897)) (node (lf 8117414157133615890572) (lf 35738221912093) (lf 8265136760400524181660) (lf 17249067233)) (node (lf 24741763391523) (lf 106115691389089) (lf 13134568224772871192612) (lf 3195179))) (node (node (node (lf 1187857) (lf 3391851) (lf 1187857) (lf 1187857)) (lf 33538393350181) (lf 123159329734800) (lf 69826438324327)) (node (node (lf 963870386419859607) (lf 1884262) (lf 963870386419859607) (lf 963870386419859607)) (lf 12550856883) (lf 15101272217) (lf 16980599019)) (node (lf 14966579355) (lf 1135012671898730668) (lf 140202699612375) (lf 3449251)) (node (lf 774711505958748292) (lf 14295867589) (lf 131407143526599) (lf 3522875)))) (node (node (node (node (lf 4630814725) (lf 3195211) (lf 4630814725) (lf 4630814725)) (lf 819750800968704162) (lf 15638077639) (lf 1908965)) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 12544200349672429731860) (lf 1657385142991847472)) (node (node (lf 7969822190145161576584) (lf 126458199326806) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855784546461073558) (lf 68725718605909) (lf 141304224522429)) (node (lf 123705863954585) (lf 106115691405487) (lf 141302345474257) (lf 3227927))) (node (node (node (lf 1188972292932182020) (lf 3473751) (lf 1188972292932182020) (lf 1188972292932182020)) (lf 10920940892388331913224) (lf 15705260236) (lf 8389501035)) (node (node (lf 86321931657349) (lf 1245208) (lf 86321931657349) (lf 86321931657349)) (lf 16040583343) (lf 103367511405016791359471638) (lf 1859795)) (node (lf 85837127663781805736280084) (lf 102816351084699) (lf 139103053766813) (lf 141304358985967)) (node (lf 2886000675) (lf 1581121) (lf 15772475619) (lf 3309861))) (node (node (node (lf 95117487743109) (lf 3391845) (lf 95117487743109) (lf 95117487743109)) (lf 58827831894059) (lf 14832738445) (lf 139104127590573)) (node (node (lf 47832446984211) (lf 139649252048936) (lf 47832446984211) (lf 47832446984211)) (lf 97318390276241) (lf 14564384981) (lf 15571026104)) (node (lf 6375612447) (lf 11658900734477227884572) (lf 69825498701915) (lf 17248821441)) (node (lf 55528357437477) (lf 141300197728441) (lf 1044961022799544484) (lf 3522861))) (node (node (node (lf 5436088337) (lf 3309935) (lf 5436088337) (lf 5436088337)) (lf 97318390292645) (lf 5704933395) (lf 131407411994799)) (node (node (lf 13745439023113) (lf 117659958689846) (lf 13745439023113) (lf 13745439023113)) (lf 12550824083) (lf 6376087579) (lf 17114816731)) (node (lf 1318945) (lf 35738356244535) (lf 1144036915530088606) (lf 3178761)) (node (lf 56627600613411) (lf 14295801989) (lf 1071984270166999238) (lf 3277119))))) (node (node (node (node (node (lf 1335443) (lf 3473729) (lf 1335443) (lf 1335443)) (lf 10846928735012546469922) (lf 125908377182341) (lf 1908841)) (node (node (lf 10805715081) (lf 3457393) (lf 10805715081) (lf 10805715081)) (lf 130303739125901) (lf 14295916691) (lf 139654017630382)) (node (node (lf 10330573011789929414664) (lf 105565599039546) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 11437512780695877238806) (lf 14832853147) (lf 68727732019261)) (node (lf 35736342732825) (lf 35738356211743) (lf 53332555800657) (lf 3326221))) (node (node (node (lf 11074117765) (lf 3178833) (lf 11074117765) (lf 11074117765)) (lf 26940786663461) (lf 15638077577) (lf 109412288176133265261609002)) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468967) (lf 121510330785989) (lf 974899)) (node (node (lf 50031738724379) (lf 126459138850916) (lf 50031738724379) (lf 50031738724379)) (lf 12953526441) (lf 53332555767837) (lf 1153060608667254972)) (node (lf 106113677893777) (lf 140200686117039) (lf 9445746397715736690848) (lf 3424537))) (node (node (node (lf 10268778629) (lf 3277151) (lf 10268778629) (lf 10268778629)) (lf 128105521160357) (lf 6241755205) (lf 7315693645)) (node (node (lf 954848893111279762) (lf 116558702215196) (lf 954848893111279762) (lf 954848893111279762)) (lf 4362477615) (lf 118211661586583) (lf 8523800663)) (node (lf 86322065875085) (lf 9224218816401005428890) (lf 123709890863261) (lf 1153061709118554334)) (node (lf 15235063971) (lf 11806208975238779502624) (lf 59930162520101) (lf 3326247))) (node (node (node (lf 918828891648401540) (lf 3359079) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816082665643) (lf 53331750395921) (lf 1957999)) (node (node (lf 100615985504407) (lf 1490998) (lf 100615985504407) (lf 100615985504407)) (lf 1466419) (lf 14564384921) (lf 8389615707)) (node (lf 6375858207) (lf 139100906021037) (lf 69825364418591) (lf 3227907)) (node (lf 95119098552483) (lf 9445602264933595480224) (lf 61029808136231) (lf 3424567)))) (node (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (lf 127004935774371) (lf 21878325319) (lf 7047258153)) (node (node (lf 14027071633) (lf 3359091) (lf 14027071633) (lf 14027071633)) (lf 6936768500368374268044) (lf 981902380739747986) (lf 7449944113)) (node (node (lf 119307280507029) (lf 126456722931776) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091751) (lf 14698569883) (lf 1711436586065559612)) (node (lf 53328528744465) (lf 34638576148527) (lf 12986944728738600517664) (lf 3260687))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (lf 57727112241161) (lf 1044953874766020744) (lf 16040943843)) (node (node (lf 15944596496389) (lf 3359103) (lf 15944596496389) (lf 15944596496389)) (lf 12819243183) (lf 972894631594852500) (lf 811091)) (node (node (lf 102815008792731) (lf 139654889193596) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 68725718556749) (lf 69826975096895)) (node (lf 123708011454609) (lf 140200551866551) (lf 7181475939) (lf 3195163))) (node (node (node (lf 11342651529) (lf 3408225) (lf 11342651529) (lf 11342651529)) (lf 8560118005452542083208) (lf 7315496973) (lf 68726792429645)) (node (node (lf 1237015) (lf 100066832859176) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 972895731106496662) (lf 7986667575)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 139103053717661) (lf 1148555359906676926)) (node (lf 15235113123) (lf 1441187619047604256) (lf 13134568226422340206660) (lf 3457321))) (node (node (node (lf 1433745) (lf 3506535) (lf 1433745) (lf 1433745)) (lf 129205167022243) (lf 14027432081) (lf 8523735143)) (node (node (lf 118209782210711) (lf 1753174) (lf 118209782210711) (lf 118209782210711)) (lf 3959840803) (lf 14564368537) (lf 8523833403)) (node (lf 14966595743) (lf 139101174472861) (lf 140202833862875) (lf 3293443)) (node (lf 125905692598437) (lf 55531042021381) (lf 108203214755541699262988326) (lf 3359035)))) (node (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (lf 127005338427555) (lf 14564253893) (lf 1908967)) (node (node (lf 3422740499) (lf 3539315) (lf 3422740499) (lf 3422740499)) (lf 8707709974640019669132) (lf 51133264076821) (lf 1657385143260479536)) (node (node (lf 101715631349897) (lf 138552693194836) (lf 101715631349897) (lf 101715631349897)) (lf 855785096552530070) (lf 53332555817045) (lf 141304224768221)) (node (lf 88521357631641) (lf 69823216672799) (lf 141302345490653) (lf 3490065))) (node (node (node (lf 22541666164741) (lf 3359063) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331929636) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 86321931657363) (lf 3473791) (lf 86321931657363) (lf 86321931657363)) (lf 16040452267) (lf 103367511432038939215151174) (lf 2056419)) (node (lf 981871590655615122) (lf 94905178124557991190806554) (lf 123709890977949) (lf 14093884496544902398014)) (node (lf 1335331) (lf 140200551833759) (lf 15504023779) (lf 3178785))) (node (node (node (lf 9887797112474236461060) (lf 3514795) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 32438747504683) (lf 14832738501) (lf 130307900350637)) (node (node (lf 30238650343447) (lf 125355600674856) (lf 30238650343447) (lf 30238650343447)) (lf 97318524526761) (lf 48934106603545) (lf 17181769944)) (node (lf 1302559) (lf 68723839311917) (lf 9298167940976811278492) (lf 17249067201)) (node (lf 55528088969251) (lf 141300197744825) (lf 13134568226422339960868) (lf 3260715))) (node (node (node (lf 2214731785) (lf 3457387) (lf 2214731785) (lf 2214731785)) (lf 90673421238059478307651620) (lf 1728595) (lf 69826438291503)) (node (node (lf 963870386419851410) (lf 2064508) (lf 963870386419851410) (lf 963870386419851410)) (lf 12282388643) (lf 1777817) (lf 16980599003)) (node (lf 12819095703) (lf 1135012671898730652) (lf 140202699579551) (lf 3482023)) (node (lf 1026915284114751620) (lf 15369609413) (lf 131407143526567) (lf 3195197)))) (node (node (node (node (lf 10000343173) (lf 3244363) (lf 10000343173) (lf 10000343173)) (lf 1035923583082487970) (lf 14564253833) (lf 15638241449)) (node (node (lf 10403111059) (lf 3219847) (lf 10403111059) (lf 10403111059)) (lf 4228259887) (lf 12544182333624451366932) (lf 1657384043480219696)) (node (node (lf 7969822190145161560200) (lf 138552827412566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12953526455) (lf 51133398294557) (lf 1153060609606910172)) (node (lf 123708011454623) (lf 106115691405471) (lf 9445746397716005191888) (lf 3277079))) (node (node (node (lf 84122371432581) (lf 3490135) (lf 84122371432581) (lf 84122371432581)) (lf 101716705222823) (lf 1679437) (lf 68726792478821)) (node (node (lf 117108525703317) (lf 92369446043676) (lf 117108525703317) (lf 117108525703317)) (lf 8781505959783715651750) (lf 103367511432038939215052822) (lf 1859763)) (node (lf 85837127663781805736230924) (lf 7010609527555859234970) (lf 123709890928845) (lf 141304358887647)) (node (lf 6644097059) (lf 35738356260913) (lf 15504007331) (lf 3211559))) (node (node (node (lf 95118293082253) (lf 3424613) (lf 95118293082253) (lf 95118293082253)) (lf 58827831861283) (lf 15906480269) (lf 130307497500845)) (node (node (lf 47832447049751) (lf 1409068) (lf 47832447049751) (lf 47832447049751)) (lf 106114751766673) (lf 14564384981) (lf 140753059381432)) (node (lf 2080595991) (lf 106115557187757) (lf 69825498701911) (lf 1157564759124213952)) (node (lf 55528088969221) (lf 141300197695649) (lf 1062977070777794724) (lf 3359023))) (node (node (node (lf 5436219409) (lf 3342703) (lf 5436219409) (lf 5436219409)) (lf 130304007577771) (lf 6107619411) (lf 140203773452463)) (node (node (lf 18143619751945) (lf 123157516910646) (lf 18143619751945) (lf 18143619751945)) (lf 1499191) (lf 104576584825608357357961242) (lf 17114816699)) (node (lf 35736342749209) (lf 35738356244527) (lf 1843297) (lf 3227913)) (node (lf 30239724216359) (lf 15369543813) (lf 1071984270166999206) (lf 3350935))))))
set_option maxRecDepth 524288 in
private def p1565983 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2a570c6e915bf14b43874825904a10d23bdc77b13ed2b763af86da95b708d40fc831c95b3042454583d094fb16b43058a7d1552174256bc2cd15992b562a784ac95a7120c26e84ac94f3150c53c4ad1959e291c3874acf8a4a1272566c37d05d20f1c565c95b13ed2b260198abe958f1aac24e4ac581ae034c4aa4a8386a22a0a561ca4709392b0627186da957f07e411d4abd8e1a2aee4d6869e93ef036c367830493d71c342e7886193ee21823d5c9eb0f551eb6322870c8f4f226c3d347798ef21eb23c5c78b00d51f8e27686d68ef71f8c3bd880107952ae62d685e892c30cac4b04ab7900a1f9c5424ab58c2e1b5a559c065052d1f3e074811a8eef1ddc3e74ab184260c524abc95704791f3644d87cc955f26d42ca4aad847a0f3c4abc9570f992aae1a78aaa903f207c21a4aab830e0f2a4c1c7cf11121ea2417c983105d2aa642e87ca954f1bcc47c4aa589b606440824aa38b5a19242e84a1d89e62872550c0e9062d2a7e1bd8314953b1d6454dc4f31533187436b4a978cc21c9a54ac20d06292a4e0ed823c90430d341e4476d886a1db44104a9183f217ba547c06505310e3e0ff838f06052a3642b87aa9517255c3d341ad86ce09ac14b419d833a06b2544c0e906312a1e2db84110c261802529c61714a52a1636682030605286637483930d9228643864a838dd20df43868a8192ce0f2253fc5d10d521c3253ec60b040608da4d3c6ad0d4e269a53dc19113721c3253cc4eb096120de458883694ef0bd41cd834294eb116c316843c94e7026c538c507026d0a9603e8237054a1d8e03587890ec6209c2354a6f80d60e643c7887b0ff929b630f8a6b83e2093a534c08d00e5299e2db83fb0c261772532c389079118c631886c294c716e42ec4a61818212ba52fc08d056201ca40dc3f3103622744074a5d8ec6206c21a4a5b8cde157c39c4a5985aa11a434f4a578dc61c3252ac6290d0a0af415b834094a710444ff8a518d7a18020dac6c9071219bc306893c836306c403681b4949f01e403b83ce82eb05d4286857a8e7711e425d47398e761a8439c4a4d8dde0cc2525c6a70d5a1cda524c2bb05620942523c8a71063226c4184a458d920e4c1824a438c720a52520c6ad0e1d28fe51b8073147b04bc1d68342946f099c51b4a3b87f6176251cc66f0d29207640e8434946f0eac1a04a358ea21c8a519c3b1076601ca518c753145f15c43a54a2d8d721332515c269068d28a605f854f090612b23d0c7a1086a1dce3b98824873f0e741cf4a278abe1cda507c16906860d1c0b68a0e944b0b5c0394a2386d21c8a510c3af062d287e27780bf0231287623685a894371bd437b843c94331cdc4ce88a087530e9c1d48072942f09440e18252939314942ca48679392219a50ac21100e5284e3a886d694230bf417d8008941f0ad40394a0d8b6e1762505c65d0bb51ece45287b294130edc18b4a0788b2115c38f46df89ea1b7a502c6f30e3d280e216842f07ee11d2500c6ff069127fe20884ce93fb1b8c328870c93f71aac38749f193e211424f3c32b13cd27e627686dc93ef222445449f587f617724f9c6230db927c6217842d07ea11d24f7c75b0db527b61d28748873f0e7c03943a387460c6a4f5c857115527a6157816d00e5279e27b86dc8f6b1de43da49e591062176452885c88a310bc216845108111dd63ba885093b71af42dd89db095d278e23c849e8f5f227c3d747db914a1f6a4f0c61d0db9277e0f7862104991f5644f87d493bb1af42ee496d92da1eca36fc7590dbd276e05c800893b3121c053485f9136217a3ebc87b0fad275e475875b11ed275637987468f8721ec3e149a7934e0f224e9c6110dad27464ce884c939f25643e449cd82ea04da4e5c4df0db527264588880938f19c433489c580d610d43c5889f1039270e21d855693830c5418c817701e526fe2a184ac937b153c39149bb8c221b624dcc96707a126de2c789b59012215642b8854936713c436e49b18b1e228e45188a5109d26be24184ce935b259444149ab8d2e1ccc4d4c99d1101269e4578734930f0f3c457c987115d21ae44d886a8fdb1de43f649a58c3e176a4d1c5270316163a4d0c18b0799267e42d899d916222ba4cdc86b113622d24ccc6f90d85265e0b8809f01e126560c383d0932715643994991916a1f9e44d87e6931f12ec4c6c8b51317226c41d4989890a1b0a4c3c8b11001261624184ca930722943d2488f8d6a1c3c44788b111412606298870e835b06b4039497f911e1ad24bec06b007a1e2444e877c92f71b342f586b1060d25e628a870a92ef20643c9c06b0ee61e4a4bac52d0b1d25ce0e4822292e306441e5496f92ce0f2a4b6c8a5100525ae0c883cb12d31c3c4b3c80312cb22944514963864a258627886da891b1234361495f90b62576458886692b720044acc8b10fc5255e44d880492ab00040358765113e1e2a3b4c13f027a016409287850ecf00043b4876692a722244304951878e202e3bc880a929f14e42a5843c929b0e941d78372929722944174949800210d43b38899103d251e0998346928b0d9419c829492871bec37e843c928306a40cd8072927f0dac0d583e6927b080c2f586b1060524ee36780db09b212f249cc2050ce217aa49bc0df0ac20e1c49ac4bb0d660c12499c4650a56165228dc51b0ab6163a498c3fb0955) (q (ReplayFast.packedGroup 6 0xb4c234878c96fb1a7c34b846516f929361f787648f872f542eb83ed101913f637786c906fa0ba41e5880112b21fbc4ce8a45060629341998be10e6e1cd406980d7054e06f427e812d04121f0c3d84be187062e4a5efc4f316f12f7630e84e50db92f6e3e0820a97b319bc362873297af164c348873897ab18ec2d785d097a711ec28b849c97a319ac31d8696979f0fdc30985d89357183433789aa979b174411b85ab03f217fa5e5c07100da0b925e4c9a90d2d2f1e019810a978b1bd432a8724961f2c3c1f84bc384f609dc02b825b178329743c04bbf83f2033c18e4bbd863e1b625ddc4f30dad2e765ce84ce9773102c33385fc976f20044ce8738976b0e2c1c6876e9767196c32a843c9763191c34f4baf8dde0e0c5134bad83ba17425d5c6290d052ea604c80f2919306440c388c8974f2d8447a4ba590062e8e4a58b9a974311e426d8aa509762e7e41b87a293cb279434b4b9d81de15ec2654b9b89b602c4293849c97330ae410f4b978dde289a5cac5b70c22176a5c9c6ef16ed2e4635b86b90c020c4c2674b8f8c2216dc5bd84e508222a1c2fe8313043608644ff8685091600243148b8d87fe17625c5c5fd0c020aec3424b89882216dc54385fd05761a1410e86290386176a5c3c61d0db12e164c684b69707145c291882497031bbc1c18b7f879222bc5bb45a588c616925bec66b1019289e3638a2696f713945bcc6170db92dde362866f0e692dd63b78817081d2dce36682030c1616b42f74b7189ca2a62013c02702a92dbe2ae856313892db601c818f02152dae085810500722b125b4c03704712d9e23e849c96cb1b240ff86730606264439a4b6385a20f225aec4d1099e1cfc5ae4b618c2e2d7e27286d696bb1af42fe4b5b8c2e17fa5acc46513892d5e20584d096ab27dc4774b0d860623bc58688f496a710442fe8b518d7a132a554caa9047920861648820969f10442154b4d865a1b6a5a5c7230e4e1bd437b8b498cc210f25a0c1ff16812d1e4fb881d06f615643a54b45905a21345a1c4a30b2a0fac2318430968307ec5624b3783ba29f2551c1dd1545231659b88c1069a231259bc34f06aa2382586c0cf03f2294a51fc6c90605289633d85fc940705c404f80f694030d9402f828e93e31ae425649d9858e18f44e248b18cf616f431b48a58b521d0c2d0489f85ba289244ec269165210f244dc473012522663818512912f16e4361489585ea0ebc500486d8e0621b41a14893825e0eb419f489185ea0ebc444c6ff06810b7e020809285b30d7c16c82df10f5221e17e89d890f70e7c039812f067d1486389870d0a4214cc372881e90e7141c381887310ef0bec1a348758d7212ba439c703001221b417e834690db04d400442a582b60a9242bca0313e121261b28b0c908b0d9451f481d8d9e2cda3ffc2bd16811dc63ff87708ff71ffc3fd47c78ffe1f1a3c3c7ff0f0d10d6424843480d721240354001909200023b5c87b0ed51f0644c87c08f3b22643ce479b91321e6a40bc899102d203644f881c8ecb227c3b247f7913e1fda3c1c89f0f051e2644e87888103203404047d3901a1f4a3eec80d0fb91f7e44d87de8383226c0e047b9914a1ee23cbc8a50f2d1e5645287948fe322943f8478d90ae1e3241fc857107d1e6644487988f2322243c848439112221a411c88910d9189e458862689ff22c427f42ab91620aaa35ac8950d691f8644b86b48fbf224c35a47b991221ad2313c8730c4d1e6643b86268f2f21d431344ff908613fa3cac84509fd10d6411843485e71f8417942ab8fbe0aaa0e0c7b9038102063cc80808f231e54040478d8f2e0202035c79100d51e263c4806a8edf1e3403540018ede00023b5c76b00011dc63b8800096831d043148684947f0bd451f49378d9e24da59bc4d7166d2cfe17a831692731b3449c4a5389ca294a0d6c659035928de17a8a36948b0ba45224b33875e2cca4b9c2b312e52bd615b8af494e7052c5394b3d8cde2cee2d685ea967310442fe4b3788f2036c25d478f8f1e01aa59ac6670e9d2cce37f874e8ecb1d940004b31822a024a3fac80d0fe91dce21a87730f8d1fbe45887ee93d302344f44b2f85ba01ca596c703068525fe458897e965709a41a04b298e020d02593c3eb09352c9635e85fe96470ce41474b2181de0c5a282c5050a021d2a22ec45b08ba0a5258fcac30e1d2c6e17a836516352c7617a8b1b8e0209ac1a04b198e0218a43a445658ace15944e247b780d61e2444e87b6962f07bc2ef4b158cf61d222f8c2030cde17c2589c6e30e1d1eee44f87ba96231044268481b903610d2587ca5d101d1e3e43d878e868b114c23a433f868a1aec19f4b0d8a0e2c2c0a6806314212c2e282850706852c2602f814c960f0ea403982d907cd2c1623c849c9327199c4c94b0387d610a2580c3b5076e01ca57fc0e902392bf638786ab09352bee23c84bc94d701245354af9819e133257bc0cf0ab2133257ac63304e12bce0f885da95e3079c134828e95df09a40e8447f88fe156c25b4aed8dc61cda575c05f034205523b0c89d0ec20002408c89910211dfe44c877e95d313dc311804f08612b9e2df86c290771aec18587488eeb163c3ba883a94eb1ae439187210a0629d2496c4cf09a212242bd4113810e007c0898050920b24b4366890492432484367890495cb138c2664ae39016) (ReplayFast.packedGroup 6 0x352663c878a8d671acc25e49d18e6e27442c74d478906137c64a89af19ea05e425685010af52f265e48734991719146454d45820e350e05680b30ec9350628e89c49a7f02a40814d3d96ee19bc5e44d3b817e12c2695c9650f9511fe373847f1a561c3a69cc61f0db934de30c86dc9a6b192c3894d2f8d3e2aec55e888d0a3214a4372880b1a5d34ce16882369a6319142eb4d2f87920f4464c838503262712696c6110db934ae4b288389a5315842ad89c494131aec0bc8a089a4f0c8c692c61f0db12aee55d87129a4719343894d218646332a68fc311099934761c5838d1389346e1918d169a33036425d4d178c4627e2689c63d1a25345616389d9138a344e372870c9a2319cc33589c495a311e42928ad0936326c43874d0f933a2bb2686c3cb15160422685c18912e9342630c860287731d0415e83b8998b33144274d0789ca27ca451c8a30e2534162668319057205ec1dc4ab98c121b143378ab8967b182459e4d0387f612c2680ca57071225ba67fc5250e2533f61ab83c899f70bdc10c831c99f30d5c2d68c6899ef1c9435b85da99eb133c2658179013203c2667cb770d5217a2348c69116b21bac39a444d900a214444288b5079e1ce45138183032619cc33586ed138a2df45ac844d0b192c863f587e7107e22d4667492d89a2133c49686c102f62c824c7c31506320dec067898f0e7133ce27284128d1f213442c899d10161ce434783ce99e32d642c94ce98cba33a2677c3cf18561a6a676c4c50c01337e3758cde99d711e425b4ce983de2e52673c38b058e0f3a672cbfb04c1338e24184aa99c319bc5bb87390dd62dba66fc6ed138933763c587f706b9092601982c10491336e2de86c28047030425780230235336629c84ac99af0ff42554a6187fa29825acc46916b1335606d84d913ee1acc25d4cd392ba17a2668c4d912e2200441b899d199f12ec3558a26999b18040e18c5e9997186436c4cc98c921a5a498c4ed1261331e2768ab4969720bc55248e196962382662c94b0939330e0c883ce99830e9c34140cd8d563192063c0c70006033265fc1a705c20fa265ec7230e4e1bdc5d94cbb8d1a174265cc3270db132de29e843c996b13cc55a4cb389d61b5a658c459087932be0c3849d105e0412656c7590db1101e203802b0bbd2e7e25d8b9f020932ae3ac8c5c995324e45624ca78de61b0a652c1890209256e542895b079d328e3a88748994315043ac8722930708f44c18108993f2f246324c9d8ea21b6a64dc1eb03e600224abc95707a132661c38c9783060f2a61ac35111d1032e08e811b0342032a615c843100d2b0e0588531158630d2483cc2b120d325626f898499270ae415d8748991f0acc6474b2b85f62caa648c2fd02620d0a647c1c904e1323618f86da991727942e74161827a04fc0b080590f061e2a54fc1f9153d322640b881e990f17ac2f48201190532165468855020a2bdc2c74c8392ee1032640c037015e042a61cc6ad0e6919063208c3898ff0bdc17c800898fb036406a895498f70774165864914f931e617582ed0ec931de1fd85dd18eb1af42574c738e161b9437388248eeb136c3ba881c98e326e43894c6f8dc619bc3628733135326a434a4c6d94ae31ae4d6869698d331843288c6792a622a43864c658d8e157c3994c418c8a3102631c6c7106e267425b8bb90e6531863288bac98bf18042fe82bb0439317627186d698b7156425b4c5989ae149438588a1114e22ac41b883110aa2b3c47c436b91860dac46f4c5781da122c4ff49e389ae278a62ac755153526561688994960b135c5824c5389b611a40c789c8938f1a7c34b846908ca271a621c5251885314620885fd0c022e7415d843b0d092b3e29284790d8e157c56784bb01f6163a627c39305d22e5c4c889f6989b1d5c36c4c4b8c2e23d2624c4db159d311e292896a988b0ba41c98a8513222e4a621c6e906a2064416889b90e1d31063748351187f0b4453d4c3d859229ea61dc0fd060d30e62d78bac986f0bbc2d887b8854f0a9c1508236986b1ba41a98980986716bc2e7438f85d20e3a1c8c2e901ae0e42618c81f0b621d9a19ac2ef06690b0e161838b079130be3ea878a985b16fc10c85fe98570d444754c07980e0cc2614c2e91509309e23d849a984b0b3c611c18d07a130861d28316983f14bc325870a97cf2f9c1f94bfb8b622fea60ec2cd1195306e41b84bc952730643b38037152530660ea81fb046d2d061818b410609305e0c6876e982b16ec0044c13806e077c11e4c1180c600c2607c23d037208ea5facbf50bfd303601c8c0b841608ea5dfcbbf0475302613b827903b6015a1c8c39106091f0e5ea87c30c8e203231dc6470c761734412877108fa02b424f4c0785e21d9a602c5590e6d061601c81850215300e3308c018cb210f25ffc37b0e912ff61cb83950f152fee0eb85d097f300e40c6810a97ef06e41054bf583f2074c11b4b7d8d3e2df4234878a97e70d3c0c583ca97e308dc008823a8cdb1d943b3878b0cda207a410c38310412fbe28b858e8b6b16d42f74bed888611042514beb858a1a7434f82a70b9a08da5f3c037003a08f228fc4650a461632223c49d088e127a27fc47b024e147c5f384fe9713184c5c44be985860dfc1e44be788f613ec24e4be3831e2f8a5f2c47b0a2e157427f415d82b6057439b4be38072))) (q (ReplayFast.packedGroup 6 0x85e0e181c9042e280443d4e0b87fa030c2574e098c3a2d7c2728a87171e0c4c5ae4e078ea21bcc702c72108b61c8a5b3c8f91ada23c251fc14f02a602140334393872628fa4e1c4391385186e1b281330e06284451542db815a2d9a125c20f0c36074412585ff05b618cc3424889874222224f2c66f13c9380e2a48aa70e45380619480c89bff018c14c4dfd8e6e0aa43994dfb831e00e40844d81929625946c048778e0221da6fcc267051d37de381813306852ca63168b289beb14f43914df38ebe2dc26f8c78f0f3e0382687cd0f100137761688d708f6f37745c043a78c0617f435b85bf13da0e9c10e41958f6e06526f7c37b06fa1d2c6f6c6ff11d137ae5258a8495df0bec2df81e715dd37a6043824c9bcf1fb44324de5826622626f1c6bd0bb1033626a80cc9ab700e46ad4caf816232ba668c6c719a1330637e8cc0898b18642624de18a4a1b8c38788a1133a319426a883708f21b1c2af84b71156215451382a90e76058c2c7858d00fa1dbc40b866f081d11362af844c9a2b0b5468a4d5b88d2356a668c55f19a12b3e26a8ace97d7183c5f545138d4a144a6dfc6c71b7d330621d8cc0926b1b3c49a4cd58d9e335249ec6cd127926ae36289aa89ff1bc427f4dc98d7a3722568c4d515a121ee1b0887a913b0bec44e44c586461312570c35315c104d638181349bbf0c8c69b40a38646028a483cc35120d2f963768be4979f16dc5e74ddd86a223da507c06d141d22c637d88b0944b16f4512489b80be226a6edc1c9043d34ce3068d329a9300e401b8d48995f14c46574dd98fa608da6ebc26b068d37561fd84ae90af0cac311804f023e215c047842e9b8319643904ca581b61364652486d9516041215ac64d1b8109f640283ce80bb0174001802f00420a0413e82850686024c2308145026d05ee0bd85090af504d609a82fd000e000c21d886d056a0d1a6e9ca710e4937461cd82f5062926a64d4873894d718845354a6387f618845314dcf8186373605d800894ef0e6c37c8a7684230bd410883ab0629372e06180089b9312ac256802d0132002253bc36305ea29dc1dc83169b8f0dbc39187211b8b14f45d94dc3862a0f9636084ca87c70f8c1f282db033137064b28712898b131436e4dbf8abe289c35584b69b7b1b8c3994dbb8dfe0ebc3a44db985f203ca6dbc6a10e192bf63a3817b0af1228e4a5896515f9221e098888685c7062429688a30b2907de12581f705c536d610883b50629319e3228c671b2936ce31786c2952b0bdc54a486790ce1a5a6d8c6390bb136be47a8d9511e50f663268a568773027c1ec4177842617fc18a831902ee0ee26d6c6c50cde19143048d690d2e0dec440831512ba07e45364dab916636a617387b8935b19142928697135a1c2a4c9c4111672264c2654c9f8c1219bc64f46778d8a0e2c33b87349b4f115423a4cc58316149c6624d698dc619146b4468b89aa14942af86e3114e214445a870b0b1a1a2c6324da58c12368e3228c6c9b4302c42988b1e9b3f14543914d9d80f625f24c7c4590811033623c86cb0abe033433781f9131d35963228d651b29033633786c714da033443580cf116a0c5c1bd8a5a9b370f8415f81989b3322cc4b2870a856b0ad41384d978ea21b626cac6451b21364e3648bfd0f16158c39b4d918b5a18242e84cc5998a163a6c7c52510df1914371886e9b1b1b1459e4d878dba361c36c4d8b91da23c447788f31b13191462c486f8e161b144374d8789e61d7a437c66f1142257453640cd8abe19bc536886f10d620fc45a80cd097529b62d686090bd5246626d84d712310f660b880f284bb02fc27784b084a3207c12e876e849f15bc37e874a83ef092c044824e8147084c30c8ccb0dba2dec05181f707b20c5418d86bf05ee0bd4300800911d2107c27b8d1717be093c1288a4901e607b403682e3077a1d5c53688f111f2237c47988ed13ae22f447786ef0c9231621ecc6190dba07dc6658213057a3424300841f09ee093c12883d91381342666582131b0d07de10986190bfe1afc27b89c08147186436e82130006001c17c8319062a05dc0518d090bfe107c2db824f04a207dc1578b2e8147084c0518cca8c631b8c56f40a385f20c5415e87410632028c6c386310d090f6617b82f507b200241dc81ed00da0b8a6c3c6bf0b7a0c543a08684898b084c30c8d090bfe131435f83189b0b0bd42db86110c022e2c2fe82190e0218a431986c3172a17641a480a514d300bc004416982d229a2602c61b0822180a289c4770d5630142894d83856a0ae40e84d579aae0c1a6c0cac70e1535fe372863f0e1935f635785ce986316bc61844e181d213844d74d7b8d5a1c323b0c761101e0fc21d3c67f074e1d226bcc29f0b2a163c03f81670edd35de2b884ca8333069c0cc8072998314042828cc10e8d01de03d80770b2535d640089709ae7137c36e46438dca190c3864d6389d6358a6b8c19107a135be2718d629adb1d5436b4d6b908e15aa6b4c6091a79359e3ae81ab07d135964308a5693f725944a5852513f631226b1c7551ac3188c36b4d5f8ef204226aec8af12e1276616a864b13b1356e0c782d302121a7c42187a892ab07fc0fd89549ab320dc25f4d578452041a6aac17901e1354e1f580330859354632283f296bb10445ae4d4f99ea165c2564d4d8322352e26d85250b1d) (q (ReplayFast.packedGroup 6 0x9a41b28297038621e21cec117051d0cee27986170861045e0e181a3022d085e2df8145000a186c17d8007043224441b282690b7e086414682951126224448587051219068e17d8269051a0d94002814505b20e740d18295042e22242df80070eba359c49f83290192053419d899e873b068c0a28005000e09a41b2828d05b2186c4858705073a05540648295042e16fc487845507ce0f843ff8b5a87cf0f9c1f48b31073d243e002826906ca0a3416c861b052a085c2df843d0c522d6a1cec45d0aa5068e1b280050c3609a416c8423051a38c40a28295131e0bec444890b0356068c0cc81a71b4e01441ce8b2b0dc224046c588bc87c3001400381551c020f8208bc28d028a242c0e381e706ca001430d82691c6221e414489a9131e1c1430b85ff0c0218a4208843d08ba11544878b2b0dfe361c19684f71c6a045c08a8154921f001430d8145000e123c17d82bd121e2b9a4d4c70504d20d944488893121b26a400386170bfe180431484110d0a0af46c38cfb064a03ca43cc36504d20a340e3890b052a0b0443c88910c8a183c47c86e3121a0dec30b85ff0c02199c2088bc9143b1b1c477490d84d2224458e890d0c2e30b2458c269051a0d9414a80050c3610f444e88b11c19280e480848f15cd21e6307890b0c8a09a41468365052a0b042f08145000a186c0e381d305f6239c50187290dfe22c41a0843d06f627a421f8a1d0d5a1a8435486e70dca1744406885b10be21e44ac888506061a5c0ff8678943b23b430b85ff0cce1d044d688f10a8e2872501c269051a0d9414a82d903ce2f2c0e38e0d16561c044868b5a897b135c25e49a9863e37424cfca5516b5242e002861b1216300c47b492f88b6054225ec47901b612f248ec6b10d460c0a485c90b11ed244630b85ff0c020ac4208848f0d86243e38086ff0d092436158868492170d9437c872506ca09a4146829505b21be414b81e705f60d0415782e5012202240e38145000a186c71880070aa2102421e86370e421d0434386c3091e24062728b4e91bb0c94544489b97b62ed2146c0050c360d94032828d1139108e1078aee87b7227c578423f847e23e21eac6f9137908fe3718b771a7a22cc168885d1b2a24320a2c2fb04d2001430d83651c3238842768e150d7a1ae41a0834706f60a340b98e31047e38cc0e981c31c6e0a5431c88db113605f40a2814109620fac1ed86db0dae0f5448084230afa23bc2cf88f11216383c46e490b91ee23d470d88ea87b70d9417d826909da385435c83470d7a0d0471981c3051a38840b98e37052a236c44d823f000a186c718863903a60f6c48583af1c75242e17d8e1904d20d942768e150d720d0435e828d047e38cc0e18e21068e05cc71b829511b6226c48589f907b6001430d8e3106f623ac47b88f911e6312c7158d6892170f6c480875f034a25041d5832c920328cc1d781a10659236e30b8cc70ffe17fa44dc89b006609a417d836509da385435c8341051a38cc0e986bd047e001430d8e3106f6384446d8a33074238bc025890f1199236e002861b05f6386471084ed1c2a1ae4134836506820d1c0b9828d1c621af411f8e3303a638dc14a889b12220dec2be892b1202235446988d711b6237446c8e23133e3652480c4ed000a186c17d8e191c42385435c826906ca0d041a38173051a38c435e823f1c66074c71b8295113624442be892b006618e41bd890b073638440e988f9125e247c48e86e312022dda497c8f70dc624047118b771245240645d88b30fa6217447a82391b2a080c480492b8a861682488c08b1c79242e708837b1216243e47582d1047a1f344028e1f11e1242e7138e3a91370d942768e1505f609a435c8341051a129c710834702e638dc14a86391c66070c0e986bd047e001430d8e3106f6386471a846308aa10f43148e39085a18143038e3d1136280c448839b11de31bc4858925125624ba485ce3f121624444d4890e9c7f0b4434f888111e223e44ce8e2294070dec5018a1f1c7e0e8446688eb05a223c434f8c2b1c3d38fe47c8e3f124a247c495c92b1353157c33789a89c7f23bc47886e3144e22dc4218a3911e931be46a88d311b6237446c855f18dd38f631c839f108a38ee71488ea9c7310742ff84129c6f13b44f482af00e6022404884a71c6b10c42158617082538ce1b284ed1c2a1af417d82690d720d04146823f068e05cc710828f1b0607444f482d900e602240488e3313f2185c209842b094f12a425381549c670c3c5018a1f065908fe13482fb1a2e079c578823f03a138c60f58e17052d38be2a184eb0eaa0ec41d786db1282055405f83a1065938b63718b769c5338a4715c2d1119938a647988e7119a29f447a4e2792c622441cd875e9c4b05cc4f482af00e6022408c811f0622280a711c6e3144d388624184df1c29387e70f83ce9c2f195c70b4e1f832222f270ec2d119dd0a3613480050c360d9417d806500be10f41cf8a330b8221dc3808173108a0eec6c182bd051a18da70dc2d1079e2004401899d10ba296c6ca89289c33001430d83650df2153c60187249c2f197c21e4e15800a186c17d8a01087a170438086c29c272ddc47a4e0f9c22383a706c2af1c193846708860f0c1a249a708c8d70c122362707c8d511a6235c46c85d7133e296a706c2d90775052e255814b095d28061fa854d0955) (ReplayFast.packedGroup 6 0xda403380c98eb215243914083857a1a1a033c2fb0df20da41de80c9034e09bc1a08877025e1704361843b01221ca400280070caa020c247898f00ce050c1dd806f1b4e188c5af8ae909ca1c640e840678e520ef4002806700de0eec0a1c3231a0d020e1de80c9034e09bc1b48877025e0bec37c83410b821b0c21d80910e520014003854f090626f40e380670106050c0a3806f07760c8c10689c109e2047a0e3c4830826071c6d3804d011e188c27684a70859071e2418413077a001410b84a9094e1294311842f10ae01340d940c986d21be417d84371c0a15443ac872508be116422a82170d8607340e381cf06820d1c09780c909561b5436889f881930ef400280070c462ba40648155036627a46f44217800e085c68b8d07091d085e1de832b0da61b540e88483082610a20e8c2fb000a001c0648155141e06cc0438430834f02441b486f905f60014003843d026614f41a38725147e072413681cf0cca069c4c4832b0191068e47b83690df20bec00280070122074410b89290b7607a430f86c30bb6196c32a843d1312068c4f380c8842f1be41b482fb000e1d4470383d50e421c8c29e843d0b8218a43618747091e13046b041d18b8a23dc1b486f905f6001c47c87511c0e0f5439087230cca14f42e086290d8607443a3848f09821b5c12186da83a323dc2e286f905f61b0c1b4800711f21d4470381f707aa1c843918a750cca14f40e88629091e091c3a384c10dad07de3a886230db1069e0f4861f03ed05661b08cbf073e0f8a08bc5bf041e18642ff811702b20c8c47b81158b7e0bec00286f906d21b0c08a87511c0e19ec3918a7510e610f208ac3690df20bec08a41a3886e04cc2818a3e82b3045c2df820f0c3218042ff82fb000e23dc37c83690dba1b0c66584f709861d444e0811594aa045208bc3270c32313436e85bf041e18042ff82fb083e092c50b8a49038a0b8443d41158b7e0bec35c87250a06154421e826f10ee18dc33e8341025e0eea087c35719fa259c4fe410d8c2e2ce2048c08908462334044821703460d941f383e111ce23ac048837b07122cac37f88f8811b058c082408992160d94134815911220a34449810d000a186c71883db055e09a41b280050c360a3471881591122224c1ed8117021a051421c8681022a069c1bd8b2b0d6e0bec00381d3052e0a244c7845b08aa0224046815501920c9459f80e9021e38d2157ce1105820a5647988f511f21914110c9e51b2104361b28269051a045c0ac81a706f62cac370843911221a044858145000a186c71882fb051e11740e18315063a0afc0868155128209a414781d3052a18e411088f10a4a23b2110c70b114e217c6d7410d800a001c08680c8834f0d94146826902b2224c1ed8891022e10e448580050c3638c434081150442069c11fc64511e508861b281d3051e0b041ce41a79c2208fc4664115873604520acc117087205141b2800504d20a3417d800702b20b64444829508ba11543408115073e069c04981550096032208ac26906ca0a3416c828f0386045c14a845508ba051400280071b360afc43d81990126055408a80c882b3045c1b28269051a08840ac82af13d20c240f383db052e04bc497430984422332157caf111990566110836504d20a3419f812f02b108864858365000a186c134828d1c620abc11088f505a223cc473830911f20e246b4430986ca001430d8269051a38c415788f505f6242c11088f311ce1b34101814511da16b408b81d3052e115422d898f0c7208941478bcb05a2384400386ff06820d1c1bd89e91466055404480a901920c24478852509ee10ac20585ef10e221a44ae880b1b0222041e7858b0d3d0abe1b280050c3609a41468e31121623ac1688878822f242c1b280050c3609a41468e31087a22742e08701022e0a5c14a863703a60b0415783e90ffe1a1c448887991e623d4473864514f91ffe08b826906ca001430d843d10ee04bc10b88b087d309a41b280050c3610f443b812f051a05661ed88cc822f0a34134811702b208861b281d3051e0b644754159822e23ac002861b0c720d941468269113a0dec4858e3105f622240d188f302b2364447a415990b6267447a8e2d11f1045e002861b087a0d94146826910ee04bc1ed88cd1216001430d843d06ca0a341348877025e0f6c44e837b0b8238c417d82d1022e05640e88d83044222441cec8f511e635a447c423f847e23d20acc365051a09a4002861b087a21dc09783db1c62045c708890b077a18e444e837b03a623d411f88911c51045e002861b06ca22741bd809182b20bec13483650dfe0d04519828d07ce001430d8117051e051404880891c6200144c7800714050c26002800714e6032427a88a48603183c0ef83ef1a610ab618486a7060105661f381a3084616fc146826906ca0bec0ac811705130a3c0e882ad05c9056600283650c3609a4146814512160f9c10b81a305f601bc03683bb16562274370843f073a01d42df828903a207e40ac88e682cb202c66141598c8a0b4430781590fca1fa44ac87e712ca210c40088b50e161a5c1e788f917a21b24339873702ba13ec4e2415991da056436488f882b319143078303061223e41688bc90ce60564688878b0f26147463c8c731a562fc20acc15902ca343c1e743e786ca001430d8269051a38c447943e1851a)))) (q (q (ReplayFast.packedGroup 6 0x292c39a85590cce071a0bdcb1113fe05d4360817a85b302f416c4321808e0c82515c07b0b29039605b80e492df16cc2f5441b86b2106a0d1c1830345106e4b78b1281cb0bf4072841a93e31b8c60f8d1093730bf420d49ab82da0eea4d0c2c919f9261e0998bce925b0fbc2e948fb80c605540a680310a0e26e2310c959133a37aa260c389070623ea20dc48b15dd008e01188f886430ffc0f984c0863325744ce85eb0d522f62011c4f700460c844f9416f87f61884216411d817e2b52011c02311e1032e26a89a2804723ac06589630ebe233406584f70046047419286171365047619289b311ea23bc715855f0c3a23cc08e88e917de1bbc1c188bb1356202c31c864911be02e4461834f1341047619289b311ea1874479866f1c5623bc30382f50df20474461818b02de0c644008881079a1a5c1bd864918220f8e1b388de863319bc4ae899d14da2a7c52d416f864a23d408e88c30df20bd44d9861d11e619bc71588ef0c0e0d2c1aa8c1111be0dec1d583ad14b629d445b8823108629b434b869d03f218e423183190e4a38d40718a7107fa28ac004411d85ea1be405f811c817302fc20d4023864a03a4241816f004602e41f189f0819713dc1928b79019623d419286dd125a23a437788ed11de2fbc23c88b30c3a23cc2d68da9019924b617a88ed11de033430e88f2823b0da451e8c11075629cc03940cb864a1b7407480cb125a23a421086ef070604740be8e2b130e384a496c32501d224b25f9c50f091d2fbe4748baf11dd231e2488adf118e12b20bdc17b06852e660978bf293e303a42418c7f1a0a0c5a1f1c2f501d2120c1f18009039a26624a7c5ad0c163182065c2f501d22e641f18317000e001410a83ad00e629d4065441b8a9e0dc44f8872482df03a44d78483099a12b42578501083615ec0b78118918f253c4634bcb85ea2f2a471c55d17dd0d3e1a788c2832f065c4714a15942a0c6a33ac7350cee19d45b7472b8d521cac2f54b9985ea0f8c5cc8316917f1be445f45f38be62f82608c2f506820c54600c2b31bb517ce1c185f311752fce0cb814c97972fcc5e54b0982622c240394bf3863a07241a04bdb86aa230a5e7c53d029d2f2e18e83410566087a5e2c0bd00112eb61b8893e972f0e3464b4b4f96ea2cfe2af8cea966b23dc1ab88de966323a41a688de9643060c2c74b15986a23da585c6f90e412bc62af8b97131a1cea457cbf3115e2eba444c21b07560c72053c2f9091603b444480a695bf1bd466d45bf8b7e2b7a50eca1d11f12bbe09880a694d7084c5358c7e807f02f401f81a102312a1e37d8b14899313243a74a0b8dfa15d43a749b988ae154a260c0bd1821083e0f78a0a809f18542738411009e2a1c5ae842d041e03942604929870a0b1c1e448e3834201ca465c18b1372227245fc3670e411a9e45f89291195094660088e2824b1bcc65141238d421a9c1998331024a049c091876704a12ba62a78d3a8ee71dcc1054ae7966a1a6a56fc2190c012a267048b7a94e7012c5394a75809601ca539c1a1023d2926635870c948f0cac69b4905920a1b143648902947f13a42088a530c06180407281110b7a16fc004842f085a1a141fc892180de11d247ec9210d921b1c47e48dd8c460e7a270c0e909c235ca2f9c80b16c5138624184e1004617cc63f88dc94431bcc3a98746942f0ebc17a831c941f0da41a14a01890613745004a038a7210f24fec48b0d85196e2a2865a93f3197c5e74401880210f232dc65b1409279e200865f0bbd27961fe80088807153420149c185ea28824dec7c5041526a63bc80cf0211267e37f82f50d85092e292824a931f138c6bb4241848210ba4c2c6a10f5924fe55389bc925314f460049118b6e07bc2ee490f83860872486c2cd1ae11e165ed87849217145425848b19aaa132a452c3fb1bc624c244ec6a115bd224e2a184a6911305d426648798cbe215a43bc04307f211bc21844038186100c258485783e610142ef47ff961610f23decb1d08791e762a7894f04d6230231bc01f09610f561b483d48423084c19184c50c320bd41088d090c6d00a6016802902a51b462db8bc51715092e1258c488a17142c361468787c21a1a22fc48309be117a343c411135e0c4c3004681863e1b722b6c56d0a6e19f62448de48c6f33b418c46058d46181230dc60f0ba11816324860f175913ee1f58db089e310446968a87061e3612261c75916c113061ff80088953373c56944a7890624c2252c4ed1a05117e1f08c508887163c221859288bb1be4392441f8f3a03821f4c54d07cf14ec21e43e385ea0c621f0c5bf0d7a104426e89ff130a2e742808dc887b7157c590439f86461b7210bc217079d0e762e186c287371f045da439383260b541e84309802225f20f1c0010f7a078a170c2cd0c9a31b216cc06302a50afe4aa8306855f1934386428d86b22652144c203167909be27a832513c109b63bf803a84d311e42af8cc48497291c385424783920872121c6e31102220c4ce89650e6613ec387421798561a72106c647104907461ab8c68838f2d4430241a7859235c20d1c1930f25056610182ac828f07b46ff414385d20e4a08bca6512ce295a041c2ed01a60c1a033c8f700ce23ac193875b02b1019e47b811703461ca41de86f906d20bec03387250aa2069c2e0826f0c6e020c1a040678df2) (q (ReplayFast.packedGroup 6 0x251e40883f0852319641358290841b1e4c4a38b7d17a208324a3c60f12f91ef637c828705ea283c09987bc928b148c2328594836b34443fb81b5058e1604677490b99ce0f3c3fb856317ad22be2b18d10898b199c26248218b72176a3fac22304991a4666f89c51a2216bc3cb42878aa21984392416d826607d40a9805f050e06cc0b6833e843b087439a4249821609241e74023804623e21ffc61d0bbe176c1ff8c148ceb1d7c69246559932037c2b08d591001030606089da8c43080c69945bd8cde25744ce8cce8a5716e432a8af2898f121466c44c18b7627d2219c0910011100e68388ee877726741c486ad149619d42ac8a9f11e90a862b18b20843b0f3c2ca82a10d21032e4da80ca828b237c0a288c283eb0da44c341c7865634e2011c4f700460cac4f9417385ae37e20a2c18b06aa0f2a011c02311e103961688645022d01561c4821d135500d64ce8959019e131c0e340278ebe2a62011c8eb119a00d4013802311ce0e2447b8a3f1185009e01a802311ce0e2407288f7004e20044ce8e2311dd009e27b80350046009c473838901ca23dc371813913420514474835117d20f245cb82cf05d20e244778bef0abe1e2c45d81f50f5e1f543f687f503f62914198833301ba01520a2c6e311de237c71188b312ca05141b280bf02e612b425785150a9a14ec1f4870b0e0209ac31c81c90012018c017829682e705141b280bf0d821ae42428487023a00242018063087a09ac1a38e25128a0a3c31c802f12161c2a072c02309ee009c01a88e7071202fc2418ad30a9a14ec21e88f701ca20044ac899d0c422bb447a85590b7a2b5452686c305d21c0447440e5817e2b4c29d854d087a14541c489a111be2d8c37180bf090612bc1c4834b186a03940a2870104d60024031802f052e18e4315870b0d8622841738a4c823b05141b286c10d72121424380090682100c135843c817326745ec4055825a10cc1314035919a28a401384f7004600d447484c100aa23bc45788c280ab23a408e848517de22ec405882111be300c05c403591de239c2af838902e62c344618801100e20240c58959133a21545258a270e720c0c18286eb0dda19cc16881fb01ba037c5ac85910a56344440f876700aa00d20b9c8e70df20474574854f06d2251c35e86c1090a1c945d98a5508b226ac33288f5165218b41a3817307760ae45ad4af786ce1be43608485090e04dc3ce826b16921c9209bc341026e0d1a4a3cae9028a251c4f24a29804e13dc51484830046239c1c48b0d100225644ce8621133623d2310c9590c422bdc0ac4b0d9186062c71583ce94e3062c1ac83ca949b25644ce830515ee2bb251fc18b0a5a106a4cdc9ff082229c24aac2ed12a90c663378318804f009c47549218c2e2d6c300866708162e1439c47f79a22337c39a4027804e23320dac7390e6e1bb4688402789ee009c63087f70abe15640c58921071223d44778e2b036a0f3a490c38904391fde47689ab0712062c16883cf100220244ac899d10aa292c3c88b0d060904de0b981368e5719bc168855f0ac60f3c10b880108d211944ae899d190e1aa433a444d85a219bc5db83ce843b087422686ad1509009e461802711d906d654f8800804f009c63081b509ee158c2ae838905a21d7c47b86e30a4a113408888f30c1e19144d6870b0ce622a44218b7c889b19bc3068b77043a266c49e41b5804e06d463041f58dde050c4c88736836b0e2427b89ab0ebe23dc47a86e30a4a2bb4459896513a608fc385411193a623d2013c8ed18c213dc01180270222157c47788e905d20e243778b6505a2158c2ae81b503ea1fa44ac87e71086200445a83cf0e6a064c2c2866b11e627143078bb083eb311452280cf0ab22c4447a41b591d231145c44111804e157c630838909ee008c1b486f911de07d40da821d022106d61b486f911de06d408841f58abe23bc1c481f5171208763f388b50fd2208c101860d0e562dda0facb89036b0e242f08a85036a1ab44358135916a384a013cc61004e04d447441ad86e2237a09ac3890dde1cdc45d87ed028607e452280cf05d22a141c788b9107e202c16883cf0306064c08a88ef09aa2d3a08aca5311e9009e3828c61071213dc011832f06d238ac4d588f5043a23bc26a802711e6183c22687cd0fce262c42f8935167e037420788150fee045446f835d0122251c1e48009101221540d641158c1e07743248c19149a175a013c3690b6e009c08a8947000e04d40fa8bb3172904561b486f9022a0022013c6110b6e274c05e83ff008e283471a85dd0e32369c0478026843b1be463489ab022323d4625841102f628fc5bd811108a210bc216800507f2248410e4c6993562e265c488f493570e243378739117622dc3f688230369251e37c8369016e0bf40988c91068e09ac13389ab029a053c0328cb683930bf40988dd70879045617d81150d862d6c24781c9128d06b637c8369035a145439282d90cc21964099843c835b011c03180bd06d2163c2c6817d08c6055408f85510a7a06b421e4a3f96f6185c51f41ad8cb206b445f802f0da610c2630c02311cd314613380729677080c59d4bcf8406050a57ccc3906051e462af80ca806b00d43c84aef88a200bc216492d83be24b254fc99d12b22a7a56ac2e70d822be41824a9f88222c44538c0cf038f0ab418281f90d5a) (ReplayFast.packedGroup 6 0x21bc47a40fd91ee22f44668983070623a41c488e705ea0e2c1c6837b11ee1494371819109b6213442c884f106e1de43e9894b12ca0b6c387870b06b20efc07e82351bf6307c31e878f0ba21ec409540fd89b603f24c1cd4d0abe23bc71587fb121503f62af8479160a12ec07e80cf15b508d606780e1063a1e7c0fc878f007208d24b6c8f70a4a1b8c01188bd0322136c4e8855d0ac61d7c436c86d11ee1b8c42c884f1016259470f89d90e1521b647b86e3117a136c292819113a2157c477894510da242e5b888f291c3122c07684cc81df0bd451e80ef145921b637189d10aba1e543228d99115d1fee29286e30c8a183c38589ad11561cc442a8d4c843b0a8410e47f790da0f3a3e1c7c30d1b202442a81910d190b3e5a0867d0d5a364a13ec19116da0b3c3d3827c8f87201440487a710aa28ac085479585aa11a455783ce8027004c168803c8e6f1bbc4e8855d128a22ba349c56305422744427868f92962b1a346c4db0b2a238c4008803133a252c26d8ac717da22ba33ecc79168119761aa83d112da04f22e8cb6f138a337c2c7847b0f2a213a2dcc7230df2238227ec7790f6a320402c813a8873293c08441158dde1bac376835d0ff62092063c43911e2031c46681150696083c1bd83890706239c474832305ea0da41b383171186237c06784c581620b345528a8b1ae1083e1a588cd0322083c4618177136a0f2a107c34b119a064409c8369035a23a437782cd121a13f45c0880111ce23d44ce8735098a2fba08ac0c7119a008c08a837b07120e0c47388e906460bd40a2c6f9062e0d0c68383b8822b23c421c80c7119a064426d8115118602c42938177109a2164427899d1016252c1e7814509460b541f5820f11e62e6c5e983ed0d5622ba107c61f0cba2c5a0bbc5270162064426d88e313461e441508595128a1564477840308d21394191862311ce0eec3d18bc7168904564788439018e23340c8820f0a2a148c28b8115109a2164427899d101621741e78ce7059a0b543fb88df115e158c13486a90d1e1ce465d88f2822b23c421c80c7119a083c28b85230a2a04e40c884db083e23cc2dc88e902e222ec40587ed079e0454477855f15e2164c06c869302ed04560c88d070646239c1c88a45028605dc06781f90c1204522dcc8f10322136c382832f0df2117431c85b91002200c41b899d10ba364447a803511de157c23c84bb144e164c39c80d90dd619cc5ac4035933a256468384e50646239c0bd8035133516e60c88971079e0c4c16682d511660d74295885d0ff2158c3b685930d262f5220fc8cd0c4623c40c884db04d2019c46f82cd079e200441b899d0e7219bc47a8adf0da105de1e78ce706260b544e288b310ba2f52033c8f10abe23bc2ac8139119a064430f806711d209a446f8b31059a13f45c088e711ea0c8c0bb8d2084d307bc51140678c3e1c140338269083d083e09c819109b61c14107884d10b2213c4ce880b10ba0f3c16682d511be05c4197852b0ac61ce44e8868f0cde1a3435488f50ba233a4479420f8322136c38288e30542163c2ca89450ab2157c234840311de188c272832311ce0eec400885b079e339c189852b0d260b343c588bb05d2237c3e187ed060a23cc067820e877725644ce83bb153e1fdc181820511e914ae0c88971079e339c1668cdc883f1be45d987250aa210f42dc852b00120bf44fe4313879e0b5448542698a7a19f2063c43911e2064426d8225018e0d2c71583d11002200c4028809133a1ecc3d3885502e20da446180b10a4e06143c88aa515d204f41508389176a025420f417191d22fbc37783831726139439a8e130e6e312c3338411167215645a8401781621e943d387b31296201409f84a307a20f2c1618c25002e112c1648160818f10e411288f109b6008c56a80c7118602c42938e2b15d20dec1c4838311ce23a437c82f5068605d44c188f304d2183c47784e5014e05c430b841116f605ec265831314a105c637c82f5068623d45e5822102e218e46e9498391e2064411285271c5602c426d898304d223ba4c1c61d044a23c426d84e5171e23d45e5860d019e260c08280330f4a1e9c4a5885116852ba639588f095ab10e411288f109b638ac56a85150a46145c574837b07120e0c1c6838b11ce23a437c87bd08ba0bd431c8b29141e0d040998255191e2ecc18e88f3019e183c6ad8b7d0d22220a574c515044a38ac0c884db198620044028837133a1f340fa88f518962b7c36888f30c1e08dc0fc86030cce085c2c0873895bf102c2088b3f11dd2b5601188f108720894715872b06f60e241c188e711d20bd437c8c91141e1ef41a081750266237c52a88f30c1e192411088f518962b545358b7a95ab0bd424783b915be33ec444827094d713942088b110b7e132c1898af51649295630e8bb30e4a0ffc2a881c5087a002431a8b8c8e570894715819109b6330c4008803101226744a5885511c616542c7846308ca11a42af872b115e23bc47a8c4b0d5613942088b03093510e601188bc881310e42048051011610a2526c62316bd28a630e85da82ef16dc53581769447187c32e8cf693e722bc01e86eb14ba1df24edc6f9144522be39a88af0e6d26ae03b8108883714c420d49a1806e042a4c3c38311d107d6395844c836704cc0fa815300be06ca107c4cd0d7a083a395c60d0e55))) (q (ReplayFast.packedGroup 6 0x2440a241b38736081a0bbc2f51b5a23ca0b8c2d116fd05b66be84a082af0b346644145816e2f1209dc4f51a5904862058a9081fb0d5c1ec40d186b22602063c4f31bbd025e28e870e80ef026c1a440678cde369201ac1dd0c92088200bc1dd0c822fec13b8c2f04c9000600088f0802711640184011831a1e2a000c3bd0e52008c45e84db0322000447b80c703a6005c06888cd041e004c04b82cd100220144038809133a1e9c421885511c6251407e85150242019c085801113e611a403b869b0abe19bc47788f502e21ca437c8034824318e4324872511e61adc4d24067877a1ca401188bd016602b40c884db0002031c47b801701a223341078013012e2004404885501fa14544038843059a0484461813b08d21a6c2c9866b00ce2e0c47981d90ee104ee1de8729004622f405980ad0322136c00080c711ee005c06888cd041e004c04b88011012215407e8515128a238c4ce8121118622bc3758b830ee2076420f88f281fb2514471879502ae163a009c729077a008c00088f7117a0344063801709b6051407e88e90dde004c28b852302761bbc4668191079e339c16a88af11761de43f68105021600444be839101b2239c08ac3230805004e26d81910d26004a07ec1450e520ef446f80c7004622f400088f7002e0344466820f0242230c26d8191065e1be414380fd0a2a145c291845d04d218e432c88f3087a04cc08a880110062014403899d12961e9c42185130216127c00885cb14b227ca08ac19112e20f3c673835d022a0b543fc88af0fae1db4459866b0b5e1e5c0dd826081fb136c0c8869301fa1e5429541458e520ef446f80c7004622f400088f7002e0344466820f0242136c0c880a9015a02cc0a288e90dde05b428a85170a46124c13488f303c630dc401884f11660c4a0b6c4db03221e540b688011012267442a873682db1bbc26d819113a215742b18795015a339c3c587af1a8604b417781bb066e1fcc3f88855116608720a2c729077a031c01188bd000223dc00b80d1041e048446186f9050e051428a845d0cb205b421e414580021ca41de88f7018e008c45e801701a22334107812111861be414384db0322074c3ca81451002202442a88e30b1e25140abc2a10ab2157c477840309ca0c8c1dd88e6828b0cbc46188bd032223dc1de83cf0a560b040ab8291087a14f40d94121919a136c0c880b10a4e05dc349884f0d1e004a068c3bd0e52008c063800111ee005c45e8121118603440d68369012e04ee400899d02e1034639483bd000223dc01188bd018e005c11284db032238ac0fa8cc311ea312c4008805100e2ba441b899d0f4e210c28a85170a462b7c0b8812b08ba1b4431c88f303ae183c5e88a59170606d43b880ad01a21fda090c22509b604e40588527161a09f43464017917a0dec1c1838911d2239c17a8017119a0c8c18b80cf02420d2c1b483671186131446f41218712239c4668323070623a417a837b0289005e1c188e9071a0e2c1c484db032204841a5836906ce230c46f80b10a4e005c0ed82c903aa19745b68105012a31f46f841218712239c1c188e905ea1be41bd872906860d04090817502760b240ee88f3041a230c648813314a908360c880b10a4e197209dc37b070623a437c838911ce0bd41a18121044a0e341c584db0322237c3de8b2b118638ac05885270426213442c884f10a62f943bc87b50fa6252c421812b16da042c09d84a3176a08cc106844b10222f9a109c0b10a4e0e24473838d0716136c0c888e30f2225142ca88ef08d22d642728bb50f1623844088783001213f40058835111a128c1f9860f17a103f626d81910f85025e0c8897104ea0f3a009c4db03221e543468ce70f121df41e789d10aba025c42c884f0ef2252c08580130945025e0c884db0f2a1a346738945062622ec3bc83090215000639483bd0e0a1d7c39483bd0a4a1b8c01188bd0322136c00089d10aba158c382886c80031ca41de838911ce084c01188bd018e074c19188cd000223cc26d85250dc61c1439483bd0ebe2dc430e88ef18b211e4345863910622c9c2ef400187120e0c26d81910a4a1b8c39481df03ae025c3b582f30002316423c855f0b8e163c42a86b48003075c0ef86e3012e1d9c5da876b0f3e0e341c484db0002216407087791bf5025e26d8525015a11f416d80fd105a20c404b88a712fe171c38540019a9a1cc429284db0322165447181d703be0e241c5838d04620efc37187710ed600043b388190f3e1f145da80e11bf6119c2e487a3081a30c4105822b19a5084e39483bd0b9a233429286e3004622f40c884db042627442af84028b9b1ca41de8525004622f439582138e520ef41c188e90712239c17a837b062a031c01188bd0b9a233410988f503f2149433a886f11e519d63828729077a19d22e6c38311d20e2447382f506f60c5c067831503f20e341c586e30e0a08c41df85c90b9a23ca2e4c4db0a4a075c07e8d430f1637ec01c87a50f5225943bb870b0b9208ea07ec4db0a4a03f22e6c729077a1d7c5c3423189b606442928de1162622b4453880b0ef220c46128d7105b608c46f8810881fb2a943d2894b1b02173425140c78e520ef424880c701f917462728adc846b2634525412b8166268207ec8f70a4a008c4b6837b07120e0c47388e905ea1d7c07e83231a4e0c5447981f90426) (q (ReplayFast.packedGroup 6 0x183c16880010afe22b445388a910161f4c418885f10860f3c5fd869f02fe0634080823b00d61f1407d820a82a3183c400880312b221741808bfb0ece034c176830481f72284456895910161f4c1e78c1302fe063433e878a80cb00740ae802f04260d44474834b0dc6076416880010e5203ec30885b703ea2cd4461809100ca18042ff840b09e6199c39a88bb1172202c41f83cf02fa086431c85d9172a07cc00484f1082a08740a842198dc61cd445b8843117220fc45989650e521c2c34d84f10a2a118c0a8c8ef0b4211e426b8c5a80cb024417a821b061e25046fb8b1b087a151c032865f10ae05540a8819d8136002207dc23f05fe084c1a888e90dc6076416885e1000215fc59a88c311e6183c5e486670cd619cc07d8c1f0e16147452e882705a206744e2846b02fe1a7c61583ce833b01d40c68039108a0f3c35b880516b61f3455f40fb8c1e0b4445688a71016217c1e78bfb02fe063403589bd043100be0ae801d071203ec473834b070623a41bd86e303b2000417a823d0c7219144798611172a28340178b351186024458d8df7001210f410e813100ca067419f423d870623a417a834b06f61b8c0ec823d11e62cd44618b1b1bee27e421e423d870623a417a83c106ae0d2c1c6838b07120dec37181d905a21784000857f0c1e2cd44618229183e1c2c28a851d03ca01d401c88450d6e1ae411e80a9015a02cc24c849702aa30c44a085cf111226a4432423d8072183c16886e30bc208f40fc831d019e040c3d287a910ba210c5fd8bd10ee508f601c85e1000208ec3e487d11896267454684f313262fe426b88ee8453183c45688a704321de442f81f917f60c7410580cf0f7e1f146a1806b0072040a10cc60f115a229c45487d31062217c4218c1304762fec34f803904d21e2c29783ed1a861d9423e84a081f70e2447380010afe17840ca838311d20dec37181d911e6230c07d86390c9a2e5446f81f303d60d94004821d02620cfc141819d84ce25040a840fb8e520004371838311d215fc2f0819511e616dc308838d07160b4438688a1115a229c4548837101620c44218c2507a21e4c5ba84f309e220ac477847909ae318c57d873101f61a6c223846a832b191416886e30e1a22b440583d1184a229c42f88310fa60e341c583890c1e2fec55e8101113608ea080c10101fe2fb4134415d919a0074000857f033a22f4109834b06ae0d441ac88e9032a230c0d288df012205140aa8515043a0574004860f064223ca0aac09102aa053c03181310011065631c864511e618445ca8a0d11be230c0178091034a00240a28131043a053a0aec6e30e160b445e48673114222b4454899d1016210c1e7869f02ba01f40ca421385a21b8c1e48801100620144ce89650f9a1cd452b86670c72191434488f303c718442db8bf5172906761c4801d000206741ab88e7070623a41bd82d10dc60bd445e8325062e0c5409d80e703f2086c0398075176a1dfc47986450c1e078c297851d03cb0e2c1c6878b0faa0e0c1688d1d1a222f442d788811106189c42e8ce483c7191438588ad0fa62fc401dc03b047506761c488e7033a0c9445e419d870623a417a837b05a21b8c00e8001062e0c5410d8219117a13d409d80e901c6067447980090c8a183c0238abd023e118c0168e34803b007447b41db9296278a00ec01d119905de235869a81df1b8c60f838914ca24a41e5870f1a260b540bf8d40803b23d40bb8213064a0b4437180010afe183433787b703b623a40f18b35117a03bc5bb8d691a7a22ec45988b70c7a192c384880b0fa6252c4118843079e1a740bf818d046208a4607823b04021e2c4e287bb1a8611ec0f2801d094108a608080ff0452127435785ea846318341688d33047a080413440ef91d2078c1ac88c3011222f41a586e305a2183433782f500021ca41de837b07822c7411882430c7218f4325827d03a60a1c34e8881111626745ec80ef00ea00e43c6805304eb0a6414b826705c903be2ac837b163a0e2c68e82750aca13e4477843d09c603bc559847118a10a1e1438075108a1adc5144287871a0e2c2bf876284fb22f4337860d05a209f434e8881111a26743e98bd9047a00e468e827509f211b421e427d871a0e2c30682d10afe118c134823d0f9226745ec827500ea211435b87030c3a17641fb843c84eb15641c58d1d0aca13e4477843d09c623842a3806508c21014004426980721d8a121c37b0dc60b44306866f03b61a5c440888d110625743bc87d312ca307c385851d048609a411d81f9063a033c0848497020509a601c822912de3472121c38d071619bc30682d11a6608f40fe80391a3a1e2c2d987970faa0982118c60d11e60a5432285ad0d2e2204446888312ba1de442e896514da173c3858229092a126408541e3917a0b44033860d0cde31b4371817111e6078c0ed88df0c9618f431c823110062594387851d1a3a01d40c68039108a255c35b81d3145108c6337860d05a231b4371817107160e34325863d000215fc6128d1d0f26090c415846b0d39087629b854703930724380843c82ef23340bb821391ea0154473420f8c9a045a0bbc177119908363d5810482ef05dc47a4207830e106a0bbc2d10f6e23a447b800102ee07d627989e083c71b8c0ec88c282ef0b440bb41db86ae0b820ecc359132a06ee4b380d0836b) (ReplayFast.packedGroup 6 0xbd43948a1d0d8a23d40ca830111e506561c5838d00021cb41bd839b05a21b2447388f70d8a1a8c35086450ff6065430781d10d2e0f04446888304521de442e8c1f0e16173c28e8499092a2fe40f243d98e52000450e86c5078b2dec47a43bb81da26e21cdc72900021b1436488bd11ce23d450e832516f5050e3568304805f0ba4377802f02850d764ce89590ce607fc57c416d87da191c0b6405d886e017211ec61d047907d630e81f4866f064c3ca40558d8a0152150c6cd05410a46192829080bb01b402e423d86ca08f20fac36503e90cc636786548633137434343138a3211fa184c61714d50c0627284f082ab0d940aa42f38d8a0c62176c6c50b790b961b28b0885c30d6446542b386d21ef2150c60b16750a5e22d86a6852313a427042898d8a0a22141c2f5147909a62778a6083930d940e442618df2283a123c3591139090630e88a484331854488420f85ea2222103c7530cb5076e159824681fb2ecc39240ef98f20c12035c18701620412032c18d05aa0f3a01ec357059a2a0407e4029816600f4084401d8cde368c1688034800303bc000826103b603bc00e806b0c3e000410c88e7071223d447b85b7040e230c032834b186a2cd421181ef12222e5422c8657087a14dc09980290e060024508848c80cb0074000806b01de076c47b88f50432239c30f857f00ca09040f788df059a083a120c5b707122e542ee863908b2295c08b8d0111420b3416a82c702fe267446f879315da195c425843d09f215a2032c01d000201ac07781db11ee23d42db87290432239c1c4861f08f2135c06d8065059a237c0f78b950c72195c52b8b8b1142102c60d4219818e23d20edc001003a06e4077c01d00d6187c00080ef0eb232ac69388ef03b6135c473838901b60904474821917c1076e30f81b30dbe22f2077c5e1003a01ac30f80010112076c27186dd036623dc47386e30712384c10388bb1166230c405896501fa03bc46f834b186a07bc2b6823d9c2e07d62ef83ff07ee07220edc001003a01ac04485e10c3e104c0fa88ef09ae09a447b88e70dc6036c2798e13117622e440587790fda20fc4fb82ad103a0bac1028567047a22ec3bc80db09ae076c6a9810683b7076c4594269811209220fac1b303e901ae0358001003a1d643118bba84c31d64121ccb511e90906121821b11860b340c380b10fed08f66a1801108721e2a10ec6231955086e1f18268837b188c656406b80d62c5447981bd11ee00741128035052e0c8c10e41bd91ee00741128001006a06e645e88f509ea291a035c8f300d623da044c4f311b901ae044832f003a089400086e30c8a06e4191823d052e0d5c47a88e707120a0c45d88b3117222dc40587ed12ca20fc4218c1f0e16145428e824105aa0b1c10d806b01ae0c1415686b105d608243df87d5101a09843cc406b80d61a443ec826105d606f4181421b8cd6344440680d70f7e086c18242418dc6307c19188e707121864322857f0e520f3c0be817f031a27c434d846308d613cc41488270b4220343c485590c4a0a6c40e868511de301420882408507239c1c4801d047a23d430c86450dc6000439a8aed0cce19ac33985590522307c385851d101a2054008828305aa159447784e316a50a0e1c488f500020f3c4008837081e0a0a008c17f00210a462ac867311ce0e2447a8001114222b440582a1079e0b542798291153e159c47742a19142239c1c488f5000205fc0c68290852f08f432286e30002295c45088ad133a202c124873515da0f241e586730ab20b540bf88f5052320dc4738b75050713cc54f84bd11dd09261c488e6847b1914371801d000219bc30485ad11ce0e245bb88b3116e217441188430b9e2ae434a83eb0816118c31184f3085106e604481b9043b00045ef88f483731914371801d044a178430485ad006a06e46b48e13078a22ec45988b710161de442e8965104636542e7870b167a074c24c849503f209220dcc389077e239c17a8dac8113007404481b3865622f2044c8f7003a0004022801d000223d469b84f51179011611285e1006a0d2c1ac8b35117a230c27a8089034a051408f8155008a087400440358cde19143718a571aca019c45082d5058e25744ce8b3d0e6a06e41c481b2803b2334000801d0eb22a6c00e80010eb213cc55a8e11006a23a4377838305220d2c1a6823d0a92032439386f50dee18e41688d3d11ca0a0c21e429180021d6427982218be60a1a01ac7590df200d439082690c720b2447981dd0c1e0884143403586ce23cc71588df0c1e00d4143cc4b0dad08f61a588c50506286c391823d0e410a0e2a28a9684fb0d2c1218bdb04d3237c19786f9117e16e4702823d8cb208f2121c54913b508f629a843c84370ab4175820884332644522421390161de43e98c25181e1e2c63e8d44841b061c058820d01a1082e19286da82bb05fc60b40fb981e302a032c3c9100220dc4ac84d701b627dc57d8bb9134d007647b801d119900be19881bd041100760ae80f9003a178400083bd005e019407d832d03e9054645688a711521f4c41888430476040434f40fb85a21b8c47986450c1e05445e483cf0ce605fc0c680fb13e21474385415185a2183c40388430d3e200c42e8bfb100a1f343718bc90ce603ec385851d183e19ac000857f104a203440f87c710520544606846a81f7))))) (q (q (q (ReplayFast.packedGroup 6 0x1b5c110c71b0e3a090210cc001042200d40c88491026a0d2c46688ef11e60d5426c855f11d20da41f188c303ba0b241e88803100a201c404885d0f4e210c42a8c810a36110c307864917a22c3c2eb4211805e23c2000c729000107463af8b5e82e32004401895912ca29044fb41658c2e0c6209ac729005e0ef43af81350c3a1f8c0e44135806a04d43118729005e0ef43af834b16be0724276839f022d04d6394802f077a1d7c01a834b026a331c276816511d2088446641659c221ca40b28139083623dc47988cd1c56077414a41658696384447888f711e638ac47a88c305c2007209ac03d122e245448988d10dc6191461f410f92ca1eb2017c1c9005e1d6466388f5153a23cc27980350cde1824087821d011223bc4738389026a0594474888102ae0f8a087c34b006a233411088e906ce0da41f188c302ae30ac0e8402f8696072400b88f70dc600d41de802f0112239c1c4810f11ea384c14888bb11d20ddc3f682e911262d52087c3fb09e6299c10c81f103d20de4004848702f500be1a581c9002e187447b86e30afe0ef4466810f0a8600bc498824106ea1af414589f4821f38ac46683fb11ee1b8c1a58035077a230c1bc8995100226740b888f51c260e34087417187f6299c1458a0c821f201c42188050f9a19bc30686970d3a18e432585df03a608c2017c4f304220fec30e834b0a8629e449882410186052405d86bd0d8200244fa81c503860d241bd88db02e223d200bc8f711e61b8c27980350f5a228445689590fde202c00b8225011203ec473838904de24a4087802f11d1005e37188f30f5a229c42f88ad0fba202c3228035119a38ac4ca860f184a0b0c1e488c307060e340f5801711bd098e1f885d303ae098c603441b91860d9446f435587060d5220ac38901b608d61ed89f7046a3352202c2c903ba2ab209ac13505d22d5209ac6ef0fce04d213ec75904f90d566ae8bae85670d5447388ed11860986159826087b30da4064426185ea1be42a7836904c21c941a083b91652323c18e439b8e02225a195c7790fa62efc08343098a3a11ec58f41e583ba07920ecc72911fa1b8c47388ef0712036c2af81d9144d0c062758483192a353c62e422986b208a459a426f871209ba0f1c0db03c50a461c486e316ee22ec405826f94ca0f2c166818711be08a646181c786ca071a10dc05511e9078e4ac883703c5084638080678e06019c29f843c800323b450e8000827704ec25641eb86f60e0c47481b9823a06e20f2c2c912ad078e35989f683b30f6c4c68cd4838f0244275854302f6121c08e8009018607b4031815502a627a459141b9812205ea0d2c09109522c741f4417b8a8626fc09dccd71b99045e47788e711e20e2406d8cd0818f1b8c0638b1307d622b425787791a7d043e32281171a020b1c0ae40e586ae194461e40c181ee0462022c9f5018231da01ac729077a22f40bd8035038e00d40e480451179019e35c87010e0610042554045877a1ca40bd8045119a008c03388f50276274c19287591c56239c47b80e5034a2cd2072c6e3071229944008805133a1f3439a8667022e18e434481e280cf233439483bd008a008c02a826f11cd00d60e488bd077a1ca44798045004600d447b875912c21ca41de8045004600d447b875900ce331c47a4067877a1ca402280230eb2258c0ec88cc808b1ca436286c9143a23d414888e6806b1c140338225065606e43628035008a30d2033c8cd00ce239c1c4810f11be03940d2cc3506b2230c0d280bf0a8605520ecc05511cd019e1de8325136638ac6258dad00ce0bd448341c9807a23b20bdc4e909ea2874011415f8a760722087c2c9021d03ee3628034818f182c2d685d310c21c3a051c60b19f100f600086c70d92239c08a80010d92239c36288f50e52287435180a3073638ac466803d11e2064426d8cc31896200c4028807101213945448411129621743d387cd1086215407d88f2807b000436288f50e522874261803c8147261c39480010d8a1b2450e88e711ea028c19182111a6d028e1cd8001007a1be405188c306d2032447881910d8a23d436488e70e5228740638e2b119a0f3c4018b7b09ca2a2442e817b11e60c4430282b311bd031e051803d0df21ca41bd838900021b1450e88c311ce23d41b482b305ea0d041a180c902ea0c245bd409582be02546f840a3818e000436286c911ce028c47a40c7818e00f41cd87291006252c00086a50d8a28745cd81d911e1031e1cd8187007a000471588cd07a2031c1aa88f10eb2086a0eccc4b195507460c38995183a0f420cac635039e170a017c7c1005d05963648959133a30e44fb40fb82562514471860f17a220343df80fb0b9e174c0eb863a81f7183c1f5842d085200cc2318beb01f5031e1cd84db0d4a0b440588b9b198a20d43978164814b135c57d810900722dd2047c0a517e500f639483bd00021b1436488e711ea00f44668d21018e1d7a01ec7290002287436288f50d92239c47b839b05a2023c4748b150706310c1e4803d11e2200c46f84e312ca36dc4c2863911e62e540f981eb18ae0022047c0010e52287436288f50d92239c180800107361a8447b81d91186065401e88df06ca02441ec8729143a1b1447a86c911ce124462584e50822315c5c88009108a010c2178aef085a11cc047802d11f5065600086c911ce) (q (ReplayFast.packedGroup 6 0x19c0008d17198e00f401a808b11e2005c1fd8a6703e207a412280090676121c2ce8930802f00d401e801d0002022c47888f700a6005a033c0a70712019c394803d11fa00d447788f501b613642af8a5b07b6263449a40a7807a239a033c02f0002019c01588f080cf00f401a806711e2022e47b88ef09b20762033c00109da104c00e862300ce0fec0b7842907f613b431186d70dba167412289dd1261019e00088f511e6007447b8055844a03ec029c229186901462af8234807b08c400ec03501f21ca41de803d039201540338d470816104400e88d5119e0e24028832d17b901460c888d911ae384455c82ed10d6200444088b500ca339c67084650c8e28e200ec055006a03e401e81c90e52019c6a3841108160074276802f077a01441968bdd1ae61064671854f00a623a41a7821880a706441248e110e5224141de82d1198620044028807101225644ce82ed0f9a210c481892718260d74167807500722f8c52c8405155a014c31c88e503a609d2033c1c900aa00f4394808b00ce2332045c16516f5019e0e48055090613b400e80670c3a2dc42538dd50a9614e438c8717080e10f463f889680cf00d401e801d00aa072424184ed005e03e4394806711e2022c47486ef05a2330c400899d1c25022e24182f51332022c2a78a0108ba04ec31580910cc9022e17a86f90116170c0038005039e0314263813681170bd421d8635026e0d1c04d80a680cf0dec1c188e90df20bd44cc8195068101560e484ed006a03e41de8067065a2de401a8067007a015412480ec80cf23340e480e5198e185c00e802f00ce0fec50687190e2a24c424280fc80cf00d4045819100ce03942f082d1198620044048837133a2154055891b09b2157c6df8a270886103c37580c68157019c045803505a2330c400899d101221544038843106e064407285e10c1e2f4447784d90abe36fc5138443018e103a045c03d11e1019e072861703920074017803501f20dec1c188e90df2019c1fd8a67041e2832033c035007a072400e80e501f20dec1c188e904c223c417a802f0df20d0c1dc831d03f233ec464834105fe13b447788f30e52287426c82d107160e341bd849101f2022c6b882b300ce23043ce8af7118e335c0ce40678c1e13642af82d107160e340338c13047608dc01c81d7176a31f43b380ab09022e7a033c55f0fa21f3442a888500cd022e307808b1185039601e801d005e039446680ed91e200d41688cc3100226744778a5b11e9039601a80f906f60e0c47486f905ea0d0c1dc8bca818f1bb4644408b8abe201c404884310aa019e5e8851b19e1015639488fd11aa234c46784d90abe1052010c4ed0c3a0082028c92300aa23fa01ec01d005e0724015c4f30a82328435c86f50dee12ac013c3f50879007647b801d09ca00bc01a80f90e520ef401381c9090617441968165005630d41ac8b351186024470581a500120c4405d89b880570ef401a80f9003a009c39481c90ba20cb40158df3119a13942418491006a00f447889711002200c3f7899d10ba2594589851519c604ec1f588f31626146429486e3006a03946bf88f511be207c21a860b0b5a19dc04888110fb2174c47481df04c500f624184e51c162804017837b070623a417a8df7087a1c0464886c30b820022015c03d0056233201ec027077a00743948df2805700d401388c9077a03e400e87290ba20cb447988c30392120c272802f006a1ca44788a3f06f60e0c47482f50056102c47886310a5a2284456895d101635c447a86c50c1616b42f781f9044e08b418e80cf018d00ae17a8483192a2e740ba8b2c804f0074272803501f20ef40e48027005600f41ac8b351c5623d447988c303d635a2015c4e50906185c663841113fe045c18085bf01da2792013c48309ca18745ee8b7107f6129c449832d095e165c2ce88e10862007c062401d91ee0ef439480350056000401384ed143a00bc371801d186a23341ac8b3511de23c446184d90abe064404881d915ba01441bd830f13a2145409d86bd08ee248422688f480a3024458e811d07d204ea013c4ed004d00861fd842d0852022c0288021003e31da00ec02b00021ca41de801d0ebe331a00ec729143a384447a801d11e500ae01a80f9077a00ac1968bdf119a086c473402b91ee07242798729005630d41ac8b35118606e404883ad075605ec0398941090a11cc2be892a805707242798729143a00bc09a8617007a0fec5068067005638ac1e4402b8c2e0fec506863914ce1b8c4008803133a259439a87130cce145461689310962121c015800880cf299c01a80f906f60e0c47482f51652019c107c2f516520d0c1a083b9038a0a141078270826b0724279803501f2104c01e861d07f62a6c08bc42d0852022c028859d0c6d00f600b81c8805f00d407c8729069600bc09a811709ca0844311839f16be00f438d871d11da09046a3840b082223c410cc8f311ce23d41c4860905da35d2108c11709ca04d4017803501f21ca41de803d11da0864108832d1a8e272c6b9871d0832338a108c135022e00bc01e88ed042200d41a58729044223a41c18971100226745f088f51896117a110c483006a1ca417a899907c238441a588f307c623d44868c2b0cde055a10cc22116e1045e017834b006a045c10c823191ba13b40004219826a000427682190c3a) (ReplayFast.packedGroup 6 0x211458e809100be32446fb8941087a00242a3847102aa00b400f846104fe024a00ac57f00220dec00a86bb0dc21bfc474837f0702014c4778089119a016c01580ec80a71d542b88c5d1ade1d343038e2b0cce2924015cc55047d00562bf801105fe0dec000849101f200ac0c3817f031a0f0c02986e50dce1ba44748a6f0536022c00a864d00ca01a2029c02b078606340c3837b0eaa00443a48667012a23bc2bf849101f2014c14d837f11d2022c00a82ae81171d543a5857311861d2404a824f11be106c58e8c910d06123c0798a17010317dc4cf4053831a05fc00882ff000229bc029807b80aa344c03289c480a70f0c3aa857f002222a44218053119a016c34b864b0115016e307805a80a70c8c69388f30c8a292430386d880570dec04a88ef09ae00443aa874b0ab21d2412782ff000200ac35686a10d521b9437386e911d200341e888011006201441b89650f4e1cec03280cf02c603543b68a1713821ff40fc8c9306460e6446682a3025625240db81c1043e074c0eb81d5150e23cc46f843d0cbe2e52006c37b053e0b34006808080570dec04a88ef09ae11e43aa80110e92199c3a580f91b42230c029802b053e01ea029c37b012a23bc23c84d71b42230c00887550e9615643a4838102c623a404083d11002200c402883712ca1e9c39d870f0e1a041436585150c9a23d4029867f1281020617a82cd1c56237c20d8323156228dc58e8682805715cc3aa802b00f70f4440189650f5a016e62a88f2805723bc16082cd05aa38ac46f83231a4e2a5404b88f31142257401582f90db60024079859b0b32018c16f8a1480572ac418a88f503f21b2c536401180220df447340118e0a0dec00088e90dfe00444738385070e01ec1a583bf07820d641ab8b351656230c4788c9109b61494004800b00561ab435086ab0dca1b9c3838b590b2a213442c884f10a625644a58d811086126c34d869f0cce1d3c2ac877511de15d402d843f07da10f44798657193607d202dc9c514ba10d43c0887d00b619e404085e3187500ae3828b3506b2230c37f834b16563244004800b11e21494473802b0e1618e432288f303e60ffa015c52509b6000445088a711562564418885505b6352c2ca894518a6156423187930f161d3c42588130eca31e4333802b08f2036c36780c70fbd00ae477856b09ca00ac1f583f3135a181c304802f085101ee00888e7070e0e1403d86e70dca23c40c884db0a4a2d642ca8859109e202c4b2806501f501ee00888e7070a23a437f837b11e2064426d852513621c3c2ac88ad115637bc3a7880b10aa35c44868595058238ac46f800d08c6230c20d8623012232440048063009207b41478253049a099c36a82230bf610ba008c8e90dfe1c141bd807b0d5a1a84008834b077e0f041ac8b350e0e230c4738b2b192202543aa8385070e0024477874b0e92002c26b80db0ab2199c40e8841107a1de43f6884302120c1c34b869b045e3672008c8e70dce1b94350837b070a0e1c00840fb8dce1b9407d4011812a1d54477874b09ae036c2ac873b022e21040328d1510162034008407b91d21bfc382837b025a0d2c1df83c106b22cd446188e7165602543aa8c91070a0e1c00488ef0e961d24005806308f2135c06d86cf0ab215cc333873b173e210441c883d0ef21fb44218109026a1e2c03a807b00e61a6c15b82b1148504d66a18c79018e1ee2096c8e911ce0dec1c283870eaa1bfc517874b0ab2045c689806500aa1c34477881d1082202c40689d9002300441e84097812e23ca08bc8a1106e20744774101905e2c1207fc60b129e07746ec886481fb04b412f833481170dfc0ae87c10786135c1be838106a222b407e808b016603fc10940fd915a1f4c31e8a49157a05443348bf7054903ee4e28d15184503b6168870d115a202c1e888a71062135c55e8101065602cc109408b81160c244e240e58a1a2732034c2a3104a29743c3882701a21f6c4418068802b0a8c154864d115a22a43ee884304f209dc34d8015088a015c3c1882900d1034613c8277002a015a034c069055205da063c6a3037e0c1a03cc1e10ba9003629880b1001a0f44401894b12ca2b1c068400d8a6202c406388ad114e1de43da8831021604fc2518079001a112c0b040c78a6202c40688713158e20d43bc87b5021604fc03c800d089e0582055c20d0d5632ba053c9fb109e352a04bc0551afe2714297864f0e2502563aa8a2e81172fe45458c2480cf259402a870f0e26228c37284490ed901962978d3480ab1b9c04b40538152230c0aa88de807b1c046eb403586b223da017c8f5082223ba015c51d184d007604a813c802f2c7c44782ef1a85000600e8623000207245af80170056129c2a585390e32298c21e402b800200d407c801d09ca072446e8729002e08746a38411081623d447988e711e20e240c8866f0c122ae4176886b1002220445a806519ce338423286470d29005e394801d0002188c5af83bd0ebe007400084e511ee1b8c01583890392120c46e803501f2005c1fd84af19ea10444498e13118622ec0c3835915c500ae00084e5003a237447340178002007400b8729077a188c0e84017803a188c00081c909ca237401a80f9060223cc20888f700aa23d2000c001002e00bc0158729007a23f401a80a7071223c4477805181b613640284017803a))) (q (ReplayFast.packedGroup 6 0x3ec4018805100e21744b287a7108601540328d13101a20a404488cd1c56016c62a88f30c8a16b438985cf0d3e126424a8bf908d503ee00583c9011238aa04ac7551582138c2b8898f09a21ae4188809481db0ef407c808b11ce019c47840e18eaa2b046b7832c81171d542798d6d011a1b6a033c08b00cd032e3068aa2818f036c4fb8937055a37ec4aa406789b6019a056c3af062902ae166864d07922004401895912ca029e6bd89f68117002c0c88c4707961ab4565404d809a277a033c00b000206442928c4707961ab435086e71002200c404895900ce215418288471a9a035c2b5407f800223e2005c001001623e200ac7510e96049400a8097077205e41b3889501e6001c57a40158ea21d2c09282f51382285c04b8323002a0d9c03f8af50bee022a046c623065900a6272890108561a0c2648bca802700a40a0801280a711a42ca40178c12271a006c7511bea0032005c37b0002014c553800b06961d4404b400d81260492005c00d00a6005c4738001154e0dec3a8874b0ab2002c4788069011a230c71580cb1ae102360068053002e239c0058069119a23c40c8837b00022a9c3a8874b0ab2135c23c8139011a0b4456c83d1007220044018805101220dc3ed87a710aa1cec25c8aa50886163c365840f0a2a20544ed87230e3e1e0c6a188e9035a18e412c8c08811b04e40068053002e239c0058069119a23c40c8837b00022a9c3a8874b0ab2135c16883d11006201440487db0f4e215409584430b1e164c28a851708d2276c391871f11d206b431c837f1786075463e4069864607da005c00d00a6005c473837b00022a9c3a8874b0ab2135c23c84b3049e01a446181870162002c0358b9f0f4a1b2c4a5885d11ea2c14543808d0a2a10f4466871f040e1984479860511bd002e0298751196a0034029837b002e239c0008aa70ea212cc03488c30162033c05388cd00b604941278093030e135c23c8491077a01fc17b82f905ea0024474837300160dfc13980ab140a145424e883510661de43da8953030a058409f8c5518fa113c5fd88f2815718a45a440938ea2381c049407f8e9601fc18e40a7864606f2034c001154e1d443a58573049e049407c854901921c7c1b881ad0c722ecc31482cd11e61994503845500d2233402d81dd09e62ad471a88f500662aa46c84069811a01a43414017801a014c1bd837d11d2029c47880db0d9e000455387510e9615645d080b111860da44ed853d002d029e06d8001154e135c3a9874b0ab22074420877900d60f6446140978e921c8c2828e0501271c84314843c811f18cc15b868280ff324c10f8015800e07343618509091d0036006837b0002005426d88f7154e01fa00ac01511dd00763a98e02802b0dec0008053154e28c400a88f103220df4473837f0ea204943a586670ab2023c46180b10a4e268c42c880b0ef21ed41c9801c811f06440008aa7022a38ac6b8880710122dc45b0884310aa23cc70881570b1e06b46cf408188f6127200ec01d00d5018630781dd046d014e00688f6802b00341bd801500a6136c030807f91de28c44784061923e02544924053801a005447788e906f6003447b8a3111e21d443a585590aea005c1b483e3118624344da89a2802f1d447038721163210f200ac6f30dfe2422006c001001a23e2008c95f0b9d0036382800d0dfe2c5437d86fd0dc2005400882ff11e223a421e819109b614941bf8381087e26c438788a1115a229c45587ef10161de4418885505b616541e8801700fe11e4568855b0f1e1e2c6948ac31a861ec407e401789b606441e8807f1be2041408480b3188625f2006c00d09ae11e400a88f10322149402983510dd20dfc1c08ad113621c3c05680b3115a229c45587791062215424d85950882310c629897d0ede1e2c08488110ece12d41f985b1002d014e00a88f1001a135c259801106f6124407c88e905ea014c1a583590686230c09983b9011e04bc18b8a170af20c8c3a780811795014e292819100a638ac6b88c711006192c322863d12ca27ec45180550166206a029c2f501f20c8c18b80cf077202ac1a1841b059a1934638402980c2227c0a3845505bd003600a88f10a4a136c0c8801105fe00341a886e906fe0e04621870f115a229c455880b0ef220c442a8d7107260b6c6bc8df10efe00a4552400d802a23bc478852509b60644008870506f623a417a800d06960d6459a889106862c7451b8b2b118604cc0978131087a01cc00480531a9616542ac84630e9e0fe402189010d05014e1ac88c311d20dec17a834b068604bc3828b35146e01cc0998b1d087a10fc02f81311656002426d819105fe2164427877900a6025c054846f07f2010c049401380be0104009409789b614944a582db154a2f4c6c080e10c7a1e82029cb3511d20dec17a834b068604bc51b807300be04c4595800902662c7421e816300a60424054803308de0fe4049c05d0061004e44f81ed00262a3a006c01511de23c429284db032200441bd8001012615640b3874f001a0f44401896500ce01546b540938a4a06446a680a710b2213c05480b1101625944618d71121a1c4c1dd82c11c56237c20d8639028e10ca046c7551a41022e44a808f133d01a603783231b6a36e450a405382b6023200ac01106f60054015c70506960d6461a8b351122230c37f82f5146e) (q (ReplayFast.packedGroup 6 0x1c4c6db870d0a2a14a428c80330d52338c09d882501a60fac0db80790ee1007600e81910796200c4b284a70a2a348a00bc015008201241c380f909be120c486802b0c9a201c16685150a32210c5698cf5082223d400b88f280830104024c8ef09b2036c367837d11d21bfc1bd890d0056200440188070c9a0b3441b896510861c3435584bb0ab216045734041894e1454015c90d056a200a014c11511e1007605588ee802b23b4005c001001623e2009c029119900360a98085029d002e006800b00820072006c00b0002004c553801d06961d4439087231c0e005424883bd01f209f42aa85010a0a1d1c1d883af17560cb42f08c4b1b2d002e0098001154e00741a587510e4614f406481390e421454703801500160034474834d052e09440c884db05a20f3c40488550b1e1564024400d80260004553801d06961d44391853d019200341d9802b0af2012604987468057004c0008aa70ea2025c02b401580260074015803d00820004553801d06961d44391851509220ef407c8015011623c447388c311de02c40334041869e23a201ec751149900ae0098001154e00741a587510e46032429e8a4d001a024c57e4029812232441a08df706860024133826b087a04bc031807305ba051c22a845905be0504020401391ee007458a86ff006a2cd41a5800b01f2230c048803d05ea0ebc4488a37108a0a0c0158b1b192237dc1a1805f11e210f40048525002638ac70f880308de0fe4021894b00ba00c401480a9160a23ba01ec00b077a03e4473803d044a0b44196811511e2064426d8e1f100220144ac883712ba1e9c3e6812b018e02241e288ee807b239c00583bd01f200f447784d701b61b3c04588f10322149419b877500aa1584059804912b203ec15680ef102a1e2c102840e8093064407c87a3100204240348e1e807b0074466803511862c5437f8b35069603e4272803d05ba0b5c0398a330aee04bc1a1833f0e9e0f9413584110d0500f62728623149a02440658997009200f400480f103da018c0a3816b051e18b44978662807b1bfc648805b00790126272809103de025424485751132132c208804d00c601240b9822313bd013650888731bee25cc0268a32819713943118a4d01221bfc5ae808d012a00f400481ed00c601240b987f4807b0bf401e409583de08f2046c4890aea1332044c2d1040618344ad8159123a08ec1758039195101fe38586a90c3501a6163897c80b71d0c3a08b52807b0244098848b007a0e72020c04103da00c202acb4b1609007600e807e80672004401895912ca0c1435687ac803b00740588187001600cc02a805b1232032c47b806911e223bc7158479174a0f1a02dc01d00b6139429384db0162061c04488031012252c5cd8477190902260c3800b0795016e01988f080ab00cc00e80b1030e002c02a88f1079620143d388ef194a239a02ac3bd01f201543a8805a80d726dc1e540678202329202ac03311ce23c403388f680671d5465a803309ae23bc01984d30eaa01ac00086db064631546b68607003a02c40c3800b012a15c4205841d0b3e145402a88f7154e28c451083af1602199c474807511ea38ac46688f3078e16b440088030fde25744a5885d0bd217b40b6892d03fa048a035c7550066134c36d8d6d077a03e404640338eaa32d408a8755003a02c40c3800b0002124407c80ed096611e40448c551c22045c553801511d2233416883c71002200c4028807129621743d38843160a278c22384ff00d6042c5fc812b11e614541f580d901aa00cc2798a051c6a18e42318bfb0cda1a6208bc8f7003a02c40c3800b019503b64778115011200043aa84f30db635b400e80b1030e002c04a8571083a167c28a80cb11ee2a9c518831115ca11dc24e88351c562542044c0890229032e29883cb01961a3c40140cb83760f2a04bc369075e025a00ac3af0029015e1de80f900b500760768751118600040768aa700160074478819109b6045c1e588011006202442e8855128a015c28a85510a7a0cdc2c7843d0ab218943a3874b0cce024c33d83af035a23d447482cd019623bc0348d29119a095c10082aa80af007447884db022e002c0c883cb100a202442a8945100e210c3e687a7100621743ed82ff118600040768aa70e4628144ed81ad0c7223a416680cb11de01a423c88cd025604b4479860f14b2015a096c2cd0c7206441e588071086200c3ed8801106e2ecc30e84f91b2e04b447a85b7026e199c70e869708d22f0c11981d50456343463e8257055504de3a4830f16b504b630686cb138e158468c40cb921629345af88cd0196312a08bc01d11e2136c0c888c3000203b4553800b077a03e447383cb100220244ac8855128a045c28a85510a7a0cdc2c7843d0ab2189402d874711de19ec06d8d2911ea0814156411791ce06441de80f90e46276c0d688e9059a2b34477805b89ca29345a6401d918603b408a8001003a06b4166800b0792000400e81ad059a152450286391006201c42e88430112233402d8117176623cc0658242822f15242b7824f14420ed433389410b4a1a6208ac3bd01fb03e404540578c1e077432480cb00c2055c13d8bfb054e1e1402b40fb8d9e078a076c8f700aa002c478819109b6149462383cb0dca1b9c401896513f6228c38980b3089229744078d5080ab03b43aa82430afe) (ReplayFast.packedGroup 6 0x15bc47841bd8ae223c20ddc53f11e106a60d488f08373150447841b78eba23c20d5c4e311e104ee0d588f082431d54478406d80e201b443d40c589e623c204ec091023a04ea04cc099013a0c7409084ce800f001c00280c4836303ec0918bbd02d5050e42f8142834b04c40a4800702e10676549823b00721dba056c2f50159065662586dc831f1b8c306864d059619bc5e4418d86b20b44322899518e2200c402853310ba25943e685cf0a42304c4a3408581f6048c080816b028204140a4873d0bba072c0424187844a00320a8c32702a106161938d2482ff080c54289cf1a65007608e801c82f700140038e0082ef03ec09185dc82eb10342da417389da12ba0b8c8b1099d023e2f0808e80c31784030416f96a623d20b6c5e1182105ae66688f4809f013c47a4169950e23d2086c10d11e9059e2f08c0082cb2d6c47a41638bc238420afc3a711e905762f08cc082b717846794159971623d20a9ca0d11e9054666588f48293317c47a4147972a23d20a1cbcd11e9050651288f48273299c47a413793fe23d2098c41111e904b633f88f4825719ec47a41238c2623d208bc5e1043d04562f086828217180c47a41098bfe23d2082c60111e904062fe88f481fb17842e140fb8b6e23d207ac5e1082503c64dd88f481df013471a40e9874203a2076c18f135503a637f874880ff22ac431807e81c30db46e040df8b0e162c63840299a2200a434b405586c6015206cc4e715fd035637c83630eb61c8a011c273065e0d9c01185b8808b0fec277804481a71b9c28c870a81971d5c3a540238eb61d640648022804b259442e81dd004901de296807681931bcc51a40c78df636cc3a440c391ee0d4c46140bb9bce0c1a057c65304f6112c2eb40ab8cce2ccc2868016814f0b4c11d409b864a03a44e040938b5a080c049409785d20e4415f409588f2016c5d187a481271f843f683068117149436486e30abe11e402880db0eea20741cb8395031e210441c878b0fda252c6248089816604d2042c989080101e65ff815880ef19341ad871280d31b9431f870a80cf2004401895912ca290418140618dfe0d04047874880bb0d8c585405b8162329202bc1491129015637c8722809b137c6714049897612dc06f8b7480830b2c030403d92ba26746c68ab916ee2f640fc840b06f615646e1402d92ba2564337860d040625ea014c7330e720a7c66f40258ca229fa00fc37d1851005e3a787550af10056500848307360f9c253400d919a005c0068015003e23a468d87290ea22eb4461803d11ce23bc174837d13ee25644008aaa803f1d443798367117e381c39186591405007617a809106ca2c6c09d854d0ffd003600688cc8027195c410400d802a346c00a801d015200344748013162a00b2009ca4d15a61d5428a88e711ee2c54478837d0dd225aa006c01d0152005400b80f911ee007c00688c3015e0d6447788e7077a03f4478852d002605c4538401391de13b41c3838509b20d640c380db002e188c009864511e607bc63b40138a5a0b8c3898469115a25f46af400d8dfe02441b28013076628cc07a82dd00be003414781ed110e0022006c36504d60ce41f4800c803f23dc07c8041003d007600a801711ee0094014837b002e03e41d883b311ce01cc03a804111de036c02488f10eaa32cc0e3861f118623cc0c383590c8a0072024c0db0d9e064426c87f7020a1e8c3d287a912b220dc0f18965108627dc49a8937055a1ab4175855b053a1dbc4ec87c10e1608242c085e50bce1a52020c8e707660dec1de84df09062934070874311e2133406780f101322b4c257851508ae057c461835914e22004401895912ca29041238304804b005400b8025005323a461a8029005b358c47388f111de0df417481910ef500a661a8a4d0eaa00b447388f10052230a016c6e9005a2b4c28a88e711e20fa41be81910796200c4b287ad0e2623cc31c8a62805b1ba406180bb11ce23c4311800906fa06440f383cb100625943d684c111e5009600a8017077a1bfc473801f11de004c461818706b203f447884d9194a14b43d187a50f4e256441b8965100a214449b871307a2146c4ec401381220d946488041004a004c004815503da018c0b98153067a05a4147401f877a137c07c80e109061bfc00f8ad3095e115c01289c30aae15d45058507192a00b41fe8a10805b1b0c1a485f504ce1a0a012c09106ca32441f4800904d607b4031833f051e05cc0978b2e803f137c07c80e109061bfc67a8623008206c402480c519ae007c016802500da0d142184025818a00942418cd7009a03c4039808d05ba0b7c229855680931bfc24184df000e0bf404c809b00921b0c0468343050209ac21e89e70b8617e4529404d89061bfc16b82670092031407881ed19ae0094046855708b60a4a024c2fd00ed010604883651922372a014c37d15c2259c5384017919a005468d88cd002e005427686231425005e00b8029118623dc1ac852d0056237a00ec3cb1002200c4ac89651b6e050c3864017919a005c68d8014802f237c00580170ea21ca4020801d11cd01061a5893f11d9007600b8751002a0f544748751077a233407e88f10322293456b88ee802f239c46f8029166a23dc0c8801707962004401895912ca005400e804111e623bc32880a68083137c241880312ca190c42e88f30ca2)))) (q (q (ReplayFast.packedGroup 6 0x31945bb840d0ac60e544bb400f805a1e8c03088df0dc619bc30682030d9a00e4037886b116a36f46328b770ab2158c477839517fa01e426680cf060e31e46a4800f020e160c08140798d821ae4244848b06822cac004826b10f210f2037c66f0c1a080c366822312f624f406b80db072a320a016c60d04061b344ae802d05e6084411180cf0ab22d5c47740618cde183410186cd0c9a0b2c0c78697072a0e5c440888d12b21f4c041819c8083013419388cd000600f44738329117a0ef403088f713ae01bc42e804111f22a9c0348c7b11bd01a61b680e11c0e1c8c0ae843c80831834101866f051221c44ae87790fda1f4c4408bcf0212010447488df07c61be406a80e11c0a064c21e853d039214e446188ed031202c434b84db17f60b145b54061809a0c9c4668003007a239c63d88df0c8a16b430682030d9a0ca445e806911da01bc42e89650b9e0fac04b88e906be01843ab81b707ae23e443785150a5a027446140618c8a080c03088f910de06a428a8ce311dd018603c83a10e961d24030808f0d820bf419f814b01c9025e4b286e905d21ee423b8979095501e638286b90dc21bfc37d84ab11d214541f480c30e2101be2d6860d04061b343f288690f96020c14489390072042447c81750eae025c6f6807880d3013419388cd000600f44738c7b0b5a183410186cd065222f4037886f00d223e43f288690f961d5c04189390072042403c81750dfe025c474406f8a4a06dc0e3806f11f101a64b28645040621bc47c875700d21b84385406980d2136c26b81ab11dd01e62d6860d04061b343f288690f960a8449c80390212199c0ba807880df237c28a85250a62067c461836b00de01c409d8b0680d31834322885d12ca252c16d80688007312c00180d391f21d5c36b40698e161b9c034409f8c8a183c23c84d700521f9441c893b168e103c35682eb102a350c12540298a4a252c42e896505b6034c0344003877a312c014804d064e0ca445e803d11ce1ca436486e3000623cc07d811102d606dc1ee83d7081600bc627855f0116136406d88e911da12fc1fd89f5108220dc4c587ed109a22d46858c651186199c0b281f903b6070c1838dcf05ce21d41a0402993ae1b5a001c04d065222f401e88e71896000c19388cd0c1e19140e786e301b61b24028855f09b20e541cb8d5b16ea12fc41c883d1316259442188b50e16034c294802880071714394832706520ef4477802f174e000c3ad89d7036e0f741ef83d70c8a027c35e848302b21024228409f8e52239c0b881a5026e33d4265809f01d61adc35f855903c20d0c28088e9029e030c50c404d832a1b6c3ab88f90cde0ef44eb86e3036e00f447381d111de100c5ee88cd02c623cc10185ad0c8a0a2443788690a2a149442e88ed0b9e0fac02641d198ca22dc41181d10db9075e45e8021103a23b20e8c6230c3a233414488f283530a2443588b50cde1b8c63281a8838f080c6c781a8807b1a0462586230c3a23344798c8d063e27bc47b86450c0e1d5c0db88f90dc619bc01e88ef193e319445988b710ba208c6ca82271b1900f637185ad0c8a00f442d88a10b9e1c2c1f585150a4a338c47641c1864e365a0c9c6390c921c841b688de8307060c0c9878a8337145c24d4129833604a20d5c1ab037a07d40eb83a8837706ec255419f833e07440e681c1038d07560e6874303a908164ae8959127208141c2891c80a7064c02942298b760bec36140198b9e30cc2d68678801f003c00c8238838b139c3e7412f8dfe0d0c1a0812f038a2bd400b42238c1a17c20b5c0fb020205640b58629028d088637286691491087e06f8aba8353080c322860f0dc60a24437895d10d6145444088b50351032e1d280cb0e9a1aec37d811505760c5210ec463085d086e1d289ed0e9a1bf40ec42198dd22922109c6090b5a191437489ea8423157c179420f8a020762106c6c30e9e12140ec41c7838e01ca104c1c7039902de37f8365016e324451983b107660684172407d80fa11e402441e586de230a03ec58f00fa16320bac0db01ae1dbc562881702e901a60348bfb0e161aa42e7892d07da25220e7c1b70dad04260ef8b68814f048c07d8108807300e4053400583721c7a001c003000a05c435e8148835319bc5ec86950ab2118c0e74129835201ca085c10b159210ba057c1910c1a080c1bd8a3312b6330c03a86b105d62004402895912ba1f341568bf1195100de30781dd069a0b3432481911ae207944008803100e00e401b87ef0fb621744218277015e175c0ab825904b6095c3b083f10cce0bc4407812514ba1e241bd86f102520cca103c025100508061a882e906fa07de55b8b62835f10dc21d8662833f067c0d7807282871f340a1411786360bdc08b41f5837a1d2a0f9cd1301a62d620f8c2011a5107be284850a83db143c28886c283af071c0d781d6809f04c4027812301f60504265816b0bb617742448cb083d7140428484aa83d3048c07d8a3a834b312c0d240498d9e0122049c6cd012501fe322807e83631d5c0d8402b86ae00aa028c6cf00a1063e362818e834f0d5c0d341e78afe154a0f1c57f08e907862bf857a83b315fc2bc41d78b4e23c20eac5a111e107462d188f0839f167c47841cd8b5223c20d7c1af11e1066e0cd88f0833f067c47841c98a6a23c20e3c47311e107062b988f0837f) (q (ReplayFast.packedGroup 6 0x259404c8713001218e4203400f800623ac00088f9000a1d4447b8121001a00b4466860d0b5a004c1d7800f117a002c0c888ed031a230c00e88df166a081c0d3400f800623ac00088f9001a004c1d786ff05ea16b4002875111ee048401688cd0c1a38ac192809b015a27040b6816701ce225400f8463001e0fac0558c8a803f0d2c322869f1576220c29680250835004e00188eb000223e4002875111ee1914090800d005a23343068e2b11d2241c3748c41042629243d68c67157a028c45e83eb0ce222b40ef846308ca11a4192880b0f6a004c007837b076a0edc1e68a7502fa036471a4013801a0c9400188eb000223e4002875111ee04840168e2b0d820be417b8009008e09a40378e3511da0f340e28525015202f40b088c2801f0c945508315062e38d407180e7008e01e2002c00d000623ac00088f9005a233454c820b11e622f400588ed000a23dc00786b90dfe1bec37e88e9004e10f462081ba801f000c475800111f200b4715800d153223cc00288f7000e191410588bd001623b4466860d0e92199c34b888d1106202c42e828d129e230c46f801d11d2241c10c400791d6000447c837b075e23a448386e901060f22002c00311d60004006820b117a002c4768a9911e61b6c47c802d119a18347158aa7000e189400787470e96199c317862906f60c2c5808ca70e422814002807509060d2c28a81911bba23bc10b88010d961364232895d14da07c4035400f800e189400188eb0002003410588bd00162a6447986db0dae23e401688cd0c1a1564007837b06160ed458083af076e0c4403a88e900262814064865911be253401b81290411004e2ac800311d60004553800b11da23e40168e2b119a14540dc854f0322083c01b88c3069e0f2424184cf1006201440486c308321ecc3e6885518ea304c2c880a908ca04f409f812717820162007c007000623ac0008aa7001a082c45e800b11da2a6447985ad0db61b5c47c802d119a183471581250cce18a43908a05000a0d2c28a854f03223774461880110062014403880912ba1ecc3e6884310aa304c34b81570d3a163c323801308d2136447488ef0906031c18684cf081610642f6817303fa02a43b44007800623ac0008aa7001a082c45e800b11da23e40168007022a01c464982bd0e96003c013843d0a96281467184b108aa076471a81130399003e28485010aea131c66b8c7f17520c72003c00311d60004553800d041622f400588ed153223cc36b86db11f200b446681251b7620ec3a38b01076e0c44474800f003e10f40df85011312131c01b80c901fa06b4003401f940e152c23780ee801f109c2128087084207ac4d7843d03b2152c0ea400d800623ac00088f9005a233471588e7001a23dc3a88aa7153223cc00788e905d20df400f817f0fd225640ee88231002237c15086670e8e00ec60180230e4100ee28080c900470d2c1e4400f800623ac00088f9001a23dc3a88a9911e600b464e832d154e239c466860d1c56004c0118667001d008e3a886cd0e8e2cdc46f83e3117e008c70386590079004e31c8649117e237a006c00311d6000447c802d1c56000c47588e7000223e401688cd040223a410186cd001a23cc30e86dd16ce0cb401f804d0c72193446f803b118614b40c583d11002200c402895912ca1f345208621060e074c0678013008a177c47683eb07ee228c21e84d5011a23ba026c60d007e017c10082210099017e49482051001013601f8d2f08ca11a402188c30076237c02685150a4a23b41fd825c809b010c3898c71115a060c3ee87d30f061f5460c826501a1010e2968040807f1c141ac8b35118600ee1908091016e0022006c00311d6239c00088f9005a23343228609001e199c006402d8c46061c0d986dc801b191400188eb11ce000447c8671005a1b745b38a8311d200ec466800d036500ee37f864511d61c14473822518f629f419688df03a603e401d834b06b2230c01f8091016e28cc0a280090342017c0218aeb10ee00c40a683fd0266079a01fc6090b5a2cac0a28c910012018c023803107d6173c42d885f12ba22145b9869f0816087201dc64514fa077c1018609012e34bc1c381f308d222b43b787d300c100b633886690c1219142d6800311d6239c366800111f2188c4668203040203fc53e88e911be074c0ef86ff005a0484369803f009a025c697838703e611a45ac88ad0ede1b9c3e9877f14f600ea026c8df06960d6459588c31922002403180af11da002c29288bd028a011c08f811b0062065c06783eb009a173c17380ba815f0474705403f86f628cc0578097117a0d6446181b514e500b600188eb000223e447388cd040223a437f864514fa074c10180ff11be1c1436d87490e8e00b4196837b14660ecc025809706b2230c0cb80b700be02440048145007e00c40aa80f707fa0fe428081e70379025e0fb8b630d5a020e087880280f3002410a8a7480df05f40c5811f028a230a030c26d0475013646f826706820d2c20d8041831631c201ec501087900e6389896716c500462178431081604c41f58b730b5a0042016c60f07621d24333812d001f219c1504003808223cc54c8003008223cc30e80d30cde013419388cd0c1a00f447382030d9a0ca445e83bd13ae06dc1ee83d7188a1b8c474802d0f9200e400787e90fce208c45a82231b7a) (ReplayFast.packedGroup 6 0x1b8c6c44005800a22f4004c4f70005001e28a852703ca1c8a002c003018a134c27684e511da23bc23c80091896003c47380db0d9e001c20584171276210441c88370ef21fb44a58965109a0014466800b1bf61b8437f86f311d223dc1c8838f189202243c54005800a1d5c0a8400b91ce1b3c06d8c4b08f200143ab88cd00b637ec461800d0e9615640b4801111ee027c00588f280231d5c1b780170191002e00680fb0bb218e400588f70a4a31243858d4b05b602cc3568181057d002e1b78cbd0a0a2eca003c8e7189623b40028757028200440c280f101f6001c0058105029204b41fb817b087a072c4a1809503da1b0c0f788c30a061d2c0cc83d3029d0046625814111ce1b3c06d88ed000a1d5c479801111ee1bcc0e08193119a057c3078667003223a41748013108200545a3401381b61de43f68dfb002500663ab83a106c6035400bce070a0a10f200ac4790fd21fac4218a8d107e1a5434b84bb0b0a0b142b080a480270ba436780db07220e3c1838b470f1607e40fd8841107204146a1877910ba16ac6ab861a80231b3c06d8c4b08f200143ab864500220c9c466860f013e00a46ad86ff0fca20e44748391071e2dd449d4011989a0012007c0050eae2ef2004c4e509da134c002875702b600243118cb8801323bc36588ed08f200143ab80f9119a0024333808f0022239c06d8203012a230c00788e90dfe0e841b0806d067e1d2c28681d8801f1d5c17483070fca1fa44118a6d11e6187400788f70de6371a008c757063e0e9406587450022076421d811519260e8c18a80a101e500461d2807102f2045c6104009919a23bc4768479000a1d5c07488e9002223cc00480050eae036c174809318f61b8437488df00d223da008c0050eae03a447488cd0d9611e407c861d177a239c06d820305d20c1c3f287eb107e075c007855913aa23da007c9651296149437487b909361c2c2d584fa80171d5c0c2800a801b0dec1d0830505d223a2005c1b102ed0026473831f13da086c50480ca800f03ec0918100800b23ac00588ed09da000e00188eb000223e401688cd1c5600146258195050e284c5b388f7000e239c196800906f61d0c3a0816f11de1b3c00688f30c8a004c54188c311d20ec451983b3032e012c0078b35012202dc0a280c0801f19145b18039006614940678a1f11d900361bd88cd000223e400880a716c60ae44878803028e04e44b2863919fe23b2004c00311d6000447c802d000a0654003832d01f2239c6258a1311ee2d9c466800d11da00242e28011002a23bc26a800e802b03ec143804f0e7e0432007c5250d9e0054007884d10b2213c4ac88371016259449b839300f50056494838503fe019a007c52500a6003c42088391016259464c807a801f149402984790d9e01242b0855b16ea1dbc3c58afb10221e6c06e800f1062229c68980651019004601f8c34801f126c24e801b016a0fcc0c589328013000c4758001000a312c5b388f9142623dc00688ed0a4a001c473802d1c562334479860f0c8a002469780390e2631c410f801508c60e1445088ab0b0a0fac214883710aa01f40174009800623ac00088f9000a312c50988f7001a23b400388e7032a0a1c0168e2b11e6191454188e90dfe2d9c00988c3119a183c292832d06962cd45958c91028a002402380631732003c218842d0062118c098802f03a603dc26a807f023221540be89c8801f018c5cc80470dfe32445958a1314d20fe40078aeb05b201cc0f18133025a004400b400f8dfe079c0d7850110920a6452f874e801b000c475800111f200b40028195000e0cb44738c4b142623dc5b38e2b119a003c4798645150623a437f8013118600341a58b35165632440578008801b19143078d2f01be00341f580150a2a162404e83d1040e237a00ac6450c1e00e43898c71070a229c45481a310be210c43f80190d2d00362318429001a0974205802f00720fa43678331070a18941898b58802700d4021400f800623ac00088f9005a00140ca8007065a312c50988f716ce38ac0f483fb0c72003400788c3006a0102007c005000e0a1c00188eb000223e40168085026204e41fd80fb032a0cb46258b6704ba02fc1f48875095e04ac36080a7041a01c4487400d8a2a14b412e88c2800f000c475800111f200146258a1311ee0a1c0ca8b67005a38ac4668325117a002c4768007001e07a431c800d11d2241c3748a7a801b001400188eb032a0c9445e800b11da000447c802d119a38ac6258a1316ce0a1c47b8007001e04e40e98021026207a431c80fb05ea1bfc4c4800d10061f6c4b28e1711be2cd4015807704ee14544618255094a015c097400f801623b40c888f7000223e4479860f0c8a3104474800d100a201c40487cd1086215434b869f0cce118c5998143021615640ee802f11be136400e89751185003600588ed11ee0a346ee88c3003a2cd2003c8eb000223e43a0830f000e029c4794005800623ac00088f9005a0034002800f11e6187436e8325117a002c476802101ea120c00987431a3d004e00188eb000223e400281210ea223dc006800f11e6187436e8325117a002c476802d004203d4253851507f6120c0b988cd1c56004c47489070dd225a46b84013801623b407a84a70a2a120c47b860d05ea1bfc00a8229133e230c2d58035051a0b84400880312ba))) (q (ReplayFast.packedGroup 3 0x1447c800111d6002c47b800d0dde23a400388e7063e29da003c00511f20004475800b11ee00344eb800309da23b406286e1000e1bac37684e511de11e42af8009117a134c06d881d108220e441b87791296213424d83ed101a01440768bfc801b000c27688ed09ca23bc23c80c5000a23e42af8a1d001222f4269800d11ce036c40e8841107220dc4c587790fda252c42688b500a2147c63280ed1bfa0e5c5fe866b0f2627145c1819b01020fbc09a400d800a23e4000800b13ae000c27688ed09ca23bc23c80c50abe2874475831f177a312c2d680cd1b562f62005c00309ca23bc27688ed001222f4062800511f2) (q (ReplayFast.packedGroup 2 0x13b427280c5117a23b4477855f000e23cc00588e70116036c40e88f713ae21043bc87ed00b6291446188e900aa371402e400b800e23cc30e800309da23b427288ef08f2031400288f90abe002445e84d3000223ac5de89d70d161b8c29288311316316424d8acf0c720fac42680b902a5001e00184e50012) (ReplayFast.packedGroup 0 0x511f2000447580030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1565983 : (runProg 6 (evenMask 217) (s1565983,get4 s1565983 0) p1565983).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h56 h58 h64 h90 h100 h122 h123 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s1565983 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3614,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z924,Z1755,(R Z2644 u123 123)⟩,⟨⟨Z360,Z3826,Z360,Z360⟩,Z1107,(R u57 Z2080 57),(R (R Z2853 u103 103) u120 120)⟩,⟨⟨Z564,Z4044,Z564,Z564⟩,(R Z1362 u28 28),(R u101 Z2304 101),(R u121 Z3149 121)⟩,⟨Z765,Z1556,Z2437,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3666,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z968 u67 67),(R u100 Z1854 100),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z427 65),Z3873,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u7 Z1139 7),(R Z2142 u58 58),(R u57 Z2919 57)⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,Z1428,Z2339,(R Z3206 u122 122)⟩,⟨Z795,Z1583,Z2483,Z3430⟩⟩,⟨⟨⟨Z179,Z3724,Z179,Z179⟩,Z1004,(R u37 Z1906 37),Z2760⟩,⟨⟨Z481,Z3961,Z481,Z481⟩,Z1182,Z2197,(R u121 Z2944 121)⟩,⟨Z679,Z1495,Z2367,Z3246⟩,⟨Z833,Z1609,(R u121 Z2532 121),Z3501⟩⟩,⟨⟨⟨Z289,Z3780,Z289,Z289⟩,(R Z1044 u5 5),Z1957,Z2799⟩,⟨⟨(R Z519 u3 3),Z4001,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1225,Z2253,Z3105⟩,⟨(R u7 Z719 7),Z1529,Z2389,Z3317⟩,⟨Z883,Z1653,Z2594,Z3559⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3618,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z940 u3 3),(R Z1763 u97 97),(R u56 Z2648 56)⟩,⟨⟨(R u71 Z366 71),Z3830,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1115,(R u121 Z2102 121),(R u56 Z2860 56)⟩,⟨⟨(R Z571 u28 28),Z4063,(R Z571 u28 28),(R Z571 u28 28)⟩,(R Z1366 u28 28),(R u101 Z2313 101),Z3178⟩,⟨Z771,Z1560,Z2450,Z3382⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R u65 Z68 65),(R u65 Z68 65)⟩,Z973,(R u100 Z1865 100),(R u101 Z2729 101)⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,(R u7 Z1149 7),Z2152,(R u57 Z2923 57)⟩,⟨⟨Z612,Z4157,Z612,Z612⟩,(R u124 Z1439 124),Z2343,Z3211⟩,⟨Z799,Z1589,Z2487,Z3436⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3756,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1017,(R u37 Z1911 37),(R u56 Z2766 56)⟩,⟨⟨(R Z490 u90 90),Z3973,(R Z490 u90 90),(R Z490 u90 90)⟩,Z1193,Z2214,(R u57 Z3012 57)⟩,⟨Z684,Z1499,Z2371,(R Z3259 u123 123)⟩,⟨(R u65 Z849 65),(R (R Z1628 u28 28) u64 64),Z2554,Z3508⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3786,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1054,(R u56 Z2031 56),(R u56 Z2807 56)⟩,⟨⟨Z529,(R (R Z4018 u26 26) u90 90),Z529,Z529⟩,(R u57 Z1248 57),(R u124 Z2259 124),(R u57 Z3112 57)⟩,⟨(R u71 Z733 71),Z1536,(R Z2404 u39 39),Z3322⟩,⟨Z894,Z1658,Z2615,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3635,(R u1 Z38 1),(R u1 Z38 1)⟩,Z948,(R u100 Z1799 100),(R u124 Z2675 124)⟩,⟨⟨(R u71 Z370 71),Z3835,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1124,Z2117,(R u56 Z2869 56)⟩,⟨⟨Z580,Z4078,Z580,Z580⟩,Z1373,(R u101 Z2322 101),(R Z3183 u58 58)⟩,⟨Z777,Z1565,(R Z2459 u64 64),Z3388⟩⟩,⟨⟨⟨Z87,Z3710,Z87,Z87⟩,Z982,(R u100 Z1870 100),(R u101 Z2740 101)⟩,⟨⟨Z453,Z3881,Z453,Z453⟩,(R u71 Z1165 71),(R Z2169 u122 122),(R u57 Z2927 57)⟩,⟨Z631,Z1469,Z2348,Z3231⟩,⟨Z807,Z1594,(R u57 Z2497 57),Z3446⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3760,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1021,(R u101 Z1932 101),Z2771⟩,⟨⟨Z494,Z3990,Z494,Z494⟩,(R u56 Z1200 56),(R Z2221 u123 123),(R u124 Z3095 124)⟩,⟨Z702,Z1504,Z2375,(R u124 Z3291 124)⟩,⟨Z859,(R (R Z1632 u28 28) u64 64),(R Z2563 u58 58),Z3514⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3792,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1072 u69 69),Z2052,(R u56 Z2813 56)⟩,⟨⟨(R Z540 u67 67),(R (R Z4027 u26 26) u90 90),(R Z540 u67 67),(R Z540 u67 67)⟩,(R u57 Z1254 57),(R u124 Z2265 124),(R u57 Z3124 57)⟩,⟨(R u71 Z742 71),Z1546,Z2414,Z3327⟩,⟨Z906,(R (R Z1734 u33 33) u36 36),Z2619,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3651,(R u1 Z43 1),(R u1 Z43 1)⟩,Z958,(R u100 Z1847 100),(R u124 Z2682 124)⟩,⟨⟨(R u65 Z415 65),Z3854,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1128,Z2135,(R u56 Z2882 56)⟩,⟨⟨Z594,Z4140,Z594,Z594⟩,(R Z1391 u123 123),Z2332,Z3198⟩,⟨Z787,Z1579,Z2466,Z3399⟩⟩,⟨⟨⟨Z158,Z3718,Z158,Z158⟩,(R Z994 u28 28),(R u101 Z1892 101),Z2753⟩,⟨⟨Z470,Z3885,Z470,Z470⟩,(R u71 Z1172 71),Z2192,(R u121 Z2940 121)⟩,⟨Z652,Z1487,Z2361,(R Z3235 u64 64)⟩,⟨(R u1 Z814 1),Z1603,(R u121 Z2519 121),Z3481⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3764,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1028,(R u101 Z1937 101),Z2788⟩,⟨⟨Z500,Z3994,Z500,Z500⟩,Z1210,Z2230,(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩,⟨(R u7 Z710 7),Z1516,Z2382,(R u124 Z3302 124)⟩,⟨Z871,Z1641,(R Z2588 u122 122),Z3524⟩⟩,⟨⟨⟨(R u7 Z340 7),Z3820,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1100,(R u57 Z2067 57),(R Z2832 u39 39)⟩,⟨⟨Z546,(R (R Z4033 u26 26) u90 90),Z546,Z546⟩,(R u121 Z1277 121),Z2276,(R u121 Z3138 121)⟩,⟨(R u71 Z749 71),(R Z1552 u90 90),(R Z2430 u103 103),Z3339⟩,⟨Z917,(R u100 Z1751 100),Z2636,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,Z926,Z1756,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z361 71),Z3827,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1108,(R u121 Z2093 121),(R (R Z2855 u103 103) u120 120)⟩,⟨⟨(R Z567 u28 28),Z4045,(R Z567 u28 28),(R Z567 u28 28)⟩,(R Z1363 u28 28),(R u101 Z2307 101),(R u121 Z3150 121)⟩,⟨Z768,Z1557,Z2442,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z969 u67 67),(R u100 Z1856 100),(R u124 (R u100 Z2693 100) 124)⟩,⟨⟨(R u65 Z428 65),Z3874,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1143 7),(R Z2143 u58 58),(R u57 Z2920 57)⟩,⟨⟨Z602,Z4148,Z602,Z602⟩,(R u124 Z1429 124),Z2340,(R Z3207 u122 122)⟩,⟨Z796,Z1584,Z2484,Z3432⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3733,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1005,(R u37 Z1907 37),Z2762⟩,⟨⟨Z484,(R (R Z3962 u26 26) u90 90),Z484,Z484⟩,Z1187,Z2198,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z680,Z1496,Z2368,Z3247⟩,⟨(R u65 Z840 65),Z1614,(R Z2537 u97 97),Z3503⟩⟩,⟨⟨⟨Z290,Z3782,Z290,Z290⟩,(R Z1046 u5 5),Z2011,(R Z2800 u120 120)⟩,⟨⟨Z522,Z4010,Z522,Z522⟩,(R Z1232 u120 120),(R u124 Z2255 124),(R u57 Z3106 57)⟩,⟨(R u7 Z722 7),Z1530,Z2392,Z3318⟩,⟨(R Z885 u26 26),Z1654,Z2601,Z3572⟩⟩⟩,⟨⟨⟨⟨Z35,Z3619,Z35,Z35⟩,(R Z943 u3 3),Z1765,Z2651⟩,⟨⟨(R u71 Z367 71),Z3831,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1120,(R u121 Z2106 121),(R u56 Z2862 56)⟩,⟨⟨(R Z572 u28 28),Z4072,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1368,(R u101 Z2316 101),(R (R Z3179 u58 58) u64 64)⟩,⟨Z774,Z1562,Z2453,Z3384⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R u65 Z69 65),(R u65 Z69 65)⟩,Z974,(R u100 Z1866 100),(R u101 Z2732 101)⟩,⟨⟨Z441,Z3878,Z441,Z441⟩,Z1151,(R Z2164 u122 122),(R u57 Z2924 57)⟩,⟨⟨(R Z620 u5 5),Z4160,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u124 Z1440 124),Z2344,Z3225⟩,⟨Z800,Z1590,Z2488,Z3437⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3757,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1018,(R u37 Z1912 37),(R u56 Z2767 56)⟩,⟨⟨(R Z491 u90 90),Z3980,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u56 Z1195 56),(R Z2217 u123 123),(R u57 Z3013 57)⟩,⟨Z685,Z1500,Z2372,(R Z3260 u123 123)⟩,⟨(R u65 Z851 65),(R (R Z1629 u28 28) u64 64),Z2557,Z3509⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3787,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1058,(R (R Z2033 u36 36) u39 39),(R u56 Z2808 56)⟩,⟨⟨Z532,(R (R Z4019 u26 26) u90 90),Z532,Z532⟩,(R u57 Z1250 57),(R u124 Z2261 124),(R u57 Z3116 57)⟩,⟨(R u71 Z736 71),Z1540,(R Z2408 u39 39),Z3323⟩,⟨Z897,Z1712,Z2616,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,Z952,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u100 Z2676 100)⟩,⟨⟨Z386,Z3837,Z386,Z386⟩,Z1125,Z2124,(R u56 Z2878 56)⟩,⟨⟨Z583,Z4133,Z583,Z583⟩,Z1375,Z2325,(R (R Z3184 u58 58) u64 64)⟩,⟨Z778,Z1566,(R Z2460 u64 64),Z3390⟩⟩,⟨⟨⟨Z141,Z3712,Z141,Z141⟩,Z986,(R u37 Z1885 37),(R u101 Z2742 101)⟩,⟨⟨Z455,Z3882,Z455,Z455⟩,(R u71 Z1167 71),Z2170,(R u57 Z2928 57)⟩,⟨Z635,Z1470,Z2349,(R Z3232 u64 64)⟩,⟨Z809,Z1595,(R u57 Z2499 57),Z3452⟩⟩,⟨⟨⟨Z247,Z3761,Z247,Z247⟩,Z1022,(R u101 Z1933 101),Z2772⟩,⟨⟨Z496,Z3991,Z496,Z496⟩,(R u56 Z1201 56),Z2223,(R u124 Z3096 124)⟩,⟨Z703,Z1510,Z2376,Z3293⟩,⟨Z864,Z1633,(R Z2565 u58 58),Z3515⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3801,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,Z1076,(R u100 Z2055 100),(R u56 Z2815 56)⟩,⟨⟨(R Z541 u67 67),(R (R Z4028 u26 26) u90 90),(R Z541 u67 67),(R Z541 u67 67)⟩,(R Z1256 u26 26),(R u124 (R u100 Z2266 100) 124),(R u121 Z3132 121)⟩,⟨(R u71 Z745 71),(R Z1547 u90 90),Z2418,Z3328⟩,⟨Z909,(R (R Z1735 u33 33) u36 36),Z2630,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3661,(R u1 Z44 1),(R u1 Z44 1)⟩,Z961,(R u100 Z1848 100),(R u100 Z2683 100)⟩,⟨⟨(R u65 Z418 65),Z3861,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1129,(R Z2138 u58 58),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z596,Z4141,Z596,Z596⟩,(R Z1392 u123 123),Z2333,Z3199⟩,⟨Z788,Z1580,Z2468,Z3415⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3719,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,(R Z995 u28 28),(R u101 Z1901 101),(R u56 Z2754 56)⟩,⟨⟨Z473,Z3886,Z473,Z473⟩,(R u71 Z1174 71),Z2193,(R u121 Z2941 121)⟩,⟨Z674,Z1489,Z2362,(R Z3236 u64 64)⟩,⟨(R u1 Z817 1),Z1604,(R u121 Z2523 121),Z3489⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3775,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1032,(R u101 Z1939 101),Z2796⟩,⟨⟨Z503,Z3997,Z503,Z503⟩,Z1213,Z2236,(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩,⟨(R u7 Z713 7),Z1520,Z2383,(R u124 Z3303 124)⟩,⟨Z876,Z1642,(R Z2589 u122 122),Z3528⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3823,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1102,(R u57 Z2070 57),Z2843⟩,⟨⟨Z547,Z4034,Z547,Z547⟩,(R u121 Z1279 121),(R u37 Z2278 37),(R u121 Z3142 121)⟩,⟨(R u71 Z751 71),Z1553,(R Z2432 u103 103),Z3341⟩,⟨Z919,(R u100 Z1752 100),Z2639,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3616,(R u65 Z22 65),(R u65 Z22 65)⟩,Z935,Z1757,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z362 71),Z3828,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,(R u121 Z2096 121),(R (R Z2856 u103 103) u120 120)⟩,⟨⟨(R Z569 u28 28),Z4049,(R Z569 u28 28),(R Z569 u28 28)⟩,(R Z1364 u28 28),(R u101 Z2310 101),Z3158⟩,⟨Z769,Z1558,Z2444,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R u65 Z66 65),(R u65 Z66 65)⟩,Z970,(R u100 Z1860 100),Z2700⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1146 7),Z2145,(R u57 Z2921 57)⟩,⟨⟨Z605,Z4151,Z605,Z605⟩,(R u124 Z1430 124),Z2341,(R Z3209 u122 122)⟩,⟨Z797,Z1586,Z2485,Z3433⟩⟩,⟨⟨⟨Z181,Z3735,Z181,Z181⟩,Z1010,(R u37 Z1909 37),(R u56 Z2764 56)⟩,⟨⟨(R Z487 u90 90),Z3964,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u56 Z1189 56),Z2205,(R u57 Z3010 57)⟩,⟨Z682,Z1497,Z2369,Z3251⟩,⟨(R u65 Z843 65),Z1620,Z2541,Z3505⟩⟩,⟨⟨⟨Z293,Z3783,Z293,Z293⟩,(R Z1049 u5 5),(R u56 Z2025 56),(R Z2802 u120 120)⟩,⟨⟨Z523,Z4012,Z523,Z523⟩,(R Z1233 u120 120),(R u124 (R u100 Z2257 100) 124),(R u57 Z3110 57)⟩,⟨(R u7 Z723 7),Z1534,Z2394,Z3319⟩,⟨(R Z889 u26 26),Z1655,Z2604,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,Z945,(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),(R u56 Z2654 56)⟩,⟨⟨(R u71 Z368 71),Z3832,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u121 Z2109 121),(R u56 Z2863 56)⟩,⟨⟨Z575,Z4073,Z575,Z575⟩,Z1370,(R u101 Z2317 101),(R (R Z3180 u58 58) u64 64)⟩,⟨Z775,Z1563,(R Z2456 u64 64),Z3385⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,Z976,(R u100 Z1868 100),(R u101 Z2736 101)⟩,⟨⟨Z444,Z3879,Z444,Z444⟩,(R u71 Z1161 71),(R Z2166 u122 122),(R u57 Z2925 57)⟩,⟨⟨(R Z621 u5 5),Z4161,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1441 u90 90),Z2345,Z3229⟩,⟨Z802,Z1591,(R u57 Z2490 57),Z3439⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3758,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1019,(R u37 Z1913 37),(R u56 Z2768 56)⟩,⟨⟨(R Z492 u90 90),(R (R Z3981 u26 26) u90 90),(R Z492 u90 90),(R Z492 u90 90)⟩,(R u56 Z1197 56),(R Z2219 u123 123),(R u57 Z3014 57)⟩,⟨Z699,Z1502,Z2373,(R Z3262 u123 123)⟩,⟨(R u65 Z853 65),(R Z1630 u64 64),Z2560,Z3510⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3789,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1060,(R u100 Z2048 100),(R u56 Z2810 56)⟩,⟨⟨Z535,(R (R Z4025 u26 26) u90 90),Z535,Z535⟩,(R u57 Z1251 57),(R u124 (R u100 Z2263 100) 124),(R u57 Z3117 57)⟩,⟨(R u71 Z739 71),Z1541,Z2409,Z3324⟩,⟨Z902,Z1729,Z2617,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3644,(R u1 Z41 1),(R u1 Z41 1)⟩,Z954,(R u100 Z1845 100),Z2677⟩,⟨⟨(R u1 Z398 1),Z3840,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1126,Z2128,(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z586,Z4134,Z586,Z586⟩,(R Z1389 u123 123),Z2329,Z3186⟩,⟨Z780,Z1571,(R Z2461 u64 64),Z3395⟩⟩,⟨⟨⟨Z153,Z3715,Z153,Z153⟩,(R Z991 u28 28),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u101 Z2745 101)⟩,⟨⟨(R Z461 u26 26),Z3883,(R Z461 u26 26),(R Z461 u26 26)⟩,(R u71 Z1169 71),Z2189,(R (R u57 Z2929 57) u58 58)⟩,⟨Z644,Z1472,Z2358,(R Z3233 u64 64)⟩,⟨Z810,Z1597,(R u57 Z2503 57),Z3458⟩⟩,⟨⟨⟨Z258,Z3762,Z258,Z258⟩,Z1023,(R u101 Z1934 101),Z2784⟩,⟨⟨Z497,Z3992,Z497,Z497⟩,(R u56 Z1202 56),Z2224,(R u124 Z3097 124)⟩,⟨Z704,Z1514,Z2377,(R u124 Z3296 124)⟩,⟨Z865,Z1638,(R Z2566 u58 58),Z3519⟩⟩,⟨⟨⟨Z334,Z3803,Z334,Z334⟩,Z1087,(R (R Z2061 u103 103) u120 120),Z2817⟩,⟨⟨(R Z544 u67 67),(R (R Z4029 u26 26) u90 90),(R Z544 u67 67),(R Z544 u67 67)⟩,(R u121 Z1274 121),(R u124 Z2268 124),(R u121 Z3136 121)⟩,⟨(R u71 Z746 71),(R Z1548 u90 90),Z2420,Z3333⟩,⟨(R Z911 u90 90),(R u100 Z1749 100),Z2632,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3663,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z964 u67 67),(R u100 Z1850 100),(R u124 (R u100 Z2687 100) 124)⟩,⟨⟨(R u65 Z421 65),Z3866,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1135 7),(R Z2140 u58 58),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z597,Z4142,Z597,Z597⟩,(R Z1393 u123 123),Z2335,Z3200⟩,⟨Z791,Z1581,Z2475,Z3425⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3721,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,(R Z996 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u56 Z2755 56)⟩,⟨⟨Z477,(R (R Z3942 u26 26) u90 90),Z477,Z477⟩,(R u71 Z1175 71),Z2194,(R u121 Z2942 121)⟩,⟨Z675,Z1490,Z2365,Z3239⟩,⟨(R u1 Z823 1),Z1606,(R u121 Z2525 121),Z3495⟩⟩,⟨⟨⟨Z285,Z3776,Z285,Z285⟩,Z1038,(R u101 Z1940 101),Z2797⟩,⟨⟨Z509,Z3998,Z509,Z509⟩,Z1220,(R u100 Z2251 100),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩,⟨(R u7 Z714 7),(R Z1525 u26 26),Z2385,(R u124 Z3309 124)⟩,⟨Z877,Z1645,(R Z2591 u122 122),Z3534⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3824,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1103,(R u57 Z2074 57),Z2845⟩,⟨⟨Z548,Z4042,Z548,Z548⟩,(R u121 Z1280 121),(R u37 Z2291 37),(R u121 Z3143 121)⟩,⟨Z758,Z1554,(R Z2434 u103 103),Z3351⟩,⟨Z921,(R u100 Z1753 100),(R Z2641 u123 123),Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3617,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z938 u3 3),Z1758,Z2647⟩,⟨⟨(R u71 Z365 71),Z3829,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1112,(R u121 Z2100 121),(R (R Z2857 u103 103) u120 120)⟩,⟨⟨(R Z570 u28 28),Z4050,(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1365 u28 28),(R u101 Z2311 101),Z3167⟩,⟨Z770,Z1559,Z2446,Z3380⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R u65 Z67 65),(R u65 Z67 65)⟩,Z971,(R u100 Z1863 100),Z2722⟩,⟨⟨Z436,Z3876,Z436,Z436⟩,(R u7 Z1148 7),Z2148,(R u57 Z2922 57)⟩,⟨⟨Z609,Z4153,Z609,Z609⟩,(R u124 Z1438 124),Z2342,(R Z3210 u122 122)⟩,⟨Z798,Z1588,Z2486,Z3434⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3754,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1011,(R u37 Z1910 37),(R u56 Z2765 56)⟩,⟨⟨(R Z489 u90 90),Z3971,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u56 Z1191 56),Z2211,(R u57 Z3011 57)⟩,⟨Z683,Z1498,Z2370,(R Z3258 u123 123)⟩,⟨(R u65 Z847 65),(R Z1627 u28 28),Z2548,Z3506⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3784,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1051,Z2026,Z2806⟩,⟨⟨Z525,(R (R Z4017 u26 26) u90 90),Z525,Z525⟩,Z1235,(R u100 Z2258 100),(R u57 Z3111 57)⟩,⟨(R u7 Z725 7),Z1535,Z2401,Z3321⟩,⟨Z891,Z1656,Z2613,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,Z947,(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),(R u56 Z2660 56)⟩,⟨⟨(R u71 Z369 71),Z3833,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1123,(R Z2112 u97 97),(R u56 Z2866 56)⟩,⟨⟨Z576,Z4074,Z576,Z576⟩,Z1372,(R u101 Z2320 101),(R (R Z3181 u58 58) u64 64)⟩,⟨Z776,Z1564,(R Z2458 u64 64),Z3386⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,Z980,(R u100 Z1869 100),(R u101 Z2738 101)⟩,⟨⟨Z451,Z3880,Z451,Z451⟩,(R u71 Z1163 71),(R Z2167 u122 122),(R u57 Z2926 57)⟩,⟨⟨Z628,Z4167,Z628,Z628⟩,Z1447,Z2346,Z3230⟩,⟨Z804,Z1592,(R u57 Z2493 57),Z3443⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3759,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1020,(R u37 Z1915 37),Z2770⟩,⟨⟨Z493,Z3982,Z493,Z493⟩,Z1199,(R Z2220 u123 123),(R u57 Z3015 57)⟩,⟨Z701,Z1503,Z2374,(R Z3263 u123 123)⟩,⟨(R u65 Z856 65),(R (R Z1631 u28 28) u64 64),(R Z2562 u58 58),Z3512⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3791,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1067,(R u100 Z2050 100),(R u56 Z2811 56)⟩,⟨⟨Z538,(R (R Z4026 u26 26) u90 90),Z538,Z538⟩,(R u57 Z1253 57),(R u100 Z2264 100),(R u57 Z3118 57)⟩,⟨(R u71 Z740 71),Z1542,Z2411,Z3325⟩,⟨Z903,Z1732,Z2618,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,Z956,(R u100 Z1846 100),(R u124 (R u100 Z2681 100) 124)⟩,⟨⟨(R u1 Z401 1),Z3841,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1127,Z2130,(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z589,Z4138,Z589,Z589⟩,(R Z1390 u123 123),Z2330,Z3187⟩,⟨Z785,Z1572,Z2464,Z3397⟩⟩,⟨⟨⟨Z155,Z3716,Z155,Z155⟩,(R Z992 u28 28),(R u101 Z1891 101),Z2748⟩,⟨⟨Z467,Z3884,Z467,Z467⟩,(R u71 Z1171 71),Z2191,(R u121 Z2939 121)⟩,⟨(R Z647 u69 69),Z1473,Z2359,(R Z3234 u64 64)⟩,⟨Z811,Z1598,(R u121 Z2516 121),Z3469⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3763,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1025,(R u101 Z1936 101),Z2786⟩,⟨⟨Z499,Z3993,Z499,Z499⟩,Z1209,Z2227,(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨Z705,Z1515,Z2379,(R u124 Z3297 124)⟩,⟨Z868,Z1639,(R Z2567 u58 58),Z3522⟩⟩,⟨⟨⟨(R u7 Z339 7),Z3806,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1098,Z2064,Z2824⟩,⟨⟨(R Z545 u67 67),(R (R Z4032 u26 26) u90 90),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u121 Z1276 121),(R u124 (R u100 Z2269 100) 124),(R u121 Z3137 121)⟩,⟨(R u71 Z748 71),(R Z1549 u90 90),Z2427,Z3335⟩,⟨(R Z915 u90 90),(R u100 Z1750 100),Z2633,Z3599⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3665,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z966 u67 67),(R u100 Z1853 100),(R u124 Z2688 124)⟩,⟨⟨(R u65 Z424 65),Z3868,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1137 7),(R Z2141 u58 58),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z598,Z4145,Z598,Z598⟩,(R u124 Z1427 124),Z2336,(R Z3205 u122 122)⟩,⟨Z794,Z1582,Z2482,Z3427⟩⟩,⟨⟨⟨Z178,Z3722,Z178,Z178⟩,Z1001,Z1905,Z2758⟩,⟨⟨Z479,Z3960,Z479,Z479⟩,Z1177,Z2195,(R u121 Z2943 121)⟩,⟨Z678,Z1494,Z2366,Z3245⟩,⟨(R u1 Z827 1),Z1608,(R u121 Z2529 121),Z3500⟩⟩,⟨⟨⟨Z287,Z3778,Z287,Z287⟩,Z1041,(R u101 Z1941 101),Z2798⟩,⟨⟨Z512,(R (R Z3999 u26 26) u90 90),Z512,Z512⟩,Z1222,(R u124 Z2252 124),(R u124 (R Z3104 u122 122) 124)⟩,⟨(R u7 Z716 7),Z1528,Z2388,(R Z3314 u120 120)⟩,⟨Z880,Z1651,(R Z2593 u122 122),Z3536⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3825,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1106,(R u57 Z2076 57),Z2850⟩,⟨⟨Z557,Z4043,Z557,Z557⟩,Z1341,Z2299,(R u121 Z3144 121)⟩,⟨Z764,Z1555,Z2435,Z3353⟩,⟨Z922,(R u100 Z1754 100),(R Z2642 u123 123),Z3613⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1565983 ok1565983)
