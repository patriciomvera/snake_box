import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (lf 155653) (lf 106114751766697) (lf 1826911) (lf 3178833)) (node (lf 117108525703317) (lf 8389091357) (lf 128108608430249) (lf 13422878792)) (node (lf 35736342749213) (lf 56630687899719) (lf 1974385) (lf 125355600674856)) (node (lf 1384489) (lf 1744981) (lf 139654084690112) (lf 16107044931))) (node (node (lf 1630343) (lf 12416491669) (lf 6510223393) (lf 3424615)) (node (lf 1253401) (lf 34638576148511) (lf 68727060930667) (lf 17046683655)) (node (lf 123708011454621) (lf 745549) (lf 1007667) (lf 126455380754476)) (node (lf 10994520702001000833058) (lf 122060220711062) (lf 3244303) (lf 14362992726))) (node (node (lf 112160656195725) (lf 105015777091735) (lf 13134568226422339960868) (lf 3359091)) (node (lf 120409073901723) (lf 140200551866543) (lf 139104127639781) (lf 126454038577176)) (node (lf 55528088969251) (lf 7315529805) (lf 8389615675) (lf 138550679928886)) (node (lf 792728653582860428) (lf 14832853147) (lf 3227943) (lf 126458065109076))) (node (node (lf 927837191354318982) (lf 106115288604825) (lf 62129454243881) (lf 3383707)) (node (lf 990879889489035404) (lf 680003) (lf 1957999) (lf 125354795368476)) (node (lf 1026915284316102818) (lf 1712335) (lf 17114718399) (lf 12885549120)) (node (lf 26941189365801) (lf 121510733455517) (lf 3277117) (lf 131956697071716)))) (node (node (node (lf 1335431) (lf 132504104607917) (lf 69825364451415) (lf 3277149)) (node (lf 1237015) (lf 8388976669) (lf 132506789159081) (lf 14228185172)) (node (lf 35736342732817) (lf 1646665) (lf 13577312605488510992432) (lf 139649252048936)) (node (lf 10920940888539839889416) (lf 120960574849172) (lf 3252619) (lf 13893173320))) (node (node (lf 40134926082057) (lf 12349374612) (lf 15101304993) (lf 3309933)) (node (lf 101715094462613) (lf 69823216672815) (lf 68727060930661) (lf 94568200896536)) (node (lf 123708011454609) (lf 876635) (lf 974935) (lf 102266795671606)) (node (lf 129205167038635) (lf 712777) (lf 3211543) (lf 15302516836))) (node (node (lf 647199) (lf 104465954168982) (lf 1892455) (lf 3408249)) (node (lf 2214830101) (lf 9371810785588751548590) (lf 132507057823917) (lf 92369446043676)) (node (lf 55528357404677) (lf 7315628109) (lf 2072701) (lf 12482895930)) (node (lf 1062946280693858444) (lf 68725718605909) (lf 3522857) (lf 123159664394326))) (node (node (lf 5435957257) (lf 105015911211163) (lf 7584161893) (lf 10200743943)) (node (lf 6375612447) (lf 55530236715013) (lf 69826572574823) (lf 139648446742556)) (node (lf 56628540153895) (lf 1712209) (lf 17114833121) (lf 123158187999296)) (node (lf 35737416605737) (lf 123709890928797) (lf 3522881) (lf 138553901154406)))) (node (node (node (lf 4630814725) (lf 8855301943827497320616) (lf 123710025195735) (lf 3318163)) (node (lf 30238650327059) (lf 35738356244535) (lf 7449960491) (lf 15033491552)) (node (lf 53330676293649) (lf 1044949476249747652) (lf 16175194289) (lf 11543273516)) (node (lf 128105521160357) (lf 120960574849172) (lf 3350935) (lf 125357748158536))) (node (node (lf 110511187435657) (lf 34638307680295) (lf 1876131) (lf 3285391)) (node (lf 828750302635278484) (lf 106115691405471) (lf 68727060930605) (lf 10201096216)) (node (lf 2617548835) (lf 1925325) (lf 8523800631) (lf 12214460470)) (node (lf 1053944579064422562) (lf 696345) (lf 3522841) (lf 16107823216))) (node (node (lf 1302673) (lf 12416639145) (lf 15638257863) (lf 3539321)) (node (lf 86322065875085) (lf 4362592305) (lf 139104127590605) (lf 105563585773596)) (node (lf 11342749859) (lf 15906611405) (lf 16980476124) (lf 123157785346106)) (node (lf 7449600047) (lf 68725718556749) (lf 3326257) (lf 138552827412566))) (node (node (lf 10805715085) (lf 104466155389082) (lf 7047258153) (lf 11274616839)) (node (lf 10805829783) (lf 117111747322053) (lf 69826438291503) (lf 105564391079976)) (node (lf 88859811120685952352403462) (lf 62128917192721) (lf 17114603713) (lf 138551351017536)) (node (lf 62126769446953) (lf 139103053717709) (lf 3293509) (lf 139654889193596)))) (node (node (node (lf 581639) (lf 3691405347) (lf 140202833862815) (lf 3391845)) (node (lf 118208171548823) (lf 69823350956087) (lf 16040943787) (lf 16107044871)) (node (lf 88521223381137) (lf 1044949476249747592) (lf 8892402629997261095088) (lf 116559775957036)) (node (lf 8560081976655523119240) (lf 14899929286) (lf 3211529) (lf 139651399532616))) (node (node (lf 1155085) (lf 11437512784544503578646) (lf 128658297356450) (lf 3408241)) (node (lf 1269787) (lf 140200686117047) (lf 110016824881924623630434348) (lf 116558433779736)) (node (lf 1351843) (lf 128657491869900) (lf 25233899624) (lf 123157516910646)) (node (lf 7315234853) (lf 1794139) (lf 3277089) (lf 17047347326))) (node (node (lf 1433735) (lf 101717107875993) (lf 7047274597) (lf 3391869)) (node (lf 121506572181645) (lf 12953526449) (lf 9298240007368016167116) (lf 13892812828)) (node (lf 11611218085) (lf 663631) (lf 14093884496544902529086) (lf 138550948364346)) (node (lf 16040452267) (lf 123709890978005) (lf 3359035) (lf 131956428636256))) (node (node (lf 11879587985) (lf 4362559517) (lf 132506789404901) (lf 12214919222)) (node (lf 14966579355) (lf 125358017413317) (lf 140203907735727) (lf 13892911144)) (node (lf 127005875364007) (lf 132505178546321) (lf 16175079617) (lf 14362001475)) (node (lf 97318524526761) (lf 9298167940976811344076) (lf 3195211) (lf 97318524526761))))) (node (node (node (node (lf 286739) (lf 97318390276241) (lf 69825498701915) (lf 3244369)) (node (lf 14295441557) (lf 4362444829) (lf 132506789388489) (lf 1105999)) (node (lf 35736342749209) (lf 98530627489893313900199942) (lf 62129856716849) (lf 126455112319016)) (node (lf 26940786663461) (lf 6241820741) (lf 138554573062336) (lf 16912449603))) (node (node (lf 1122313) (lf 12349374612) (lf 12986944728738600452128) (lf 3457383)) (node (lf 1677910025) (lf 69823216705591) (lf 62129722712109) (lf 17046757502)) (node (lf 106113677861009) (lf 745551) (lf 1666398940255895602) (lf 131952938975276)) (node (lf 102816082665643) (lf 712789) (lf 3260687) (lf 15033172047))) (node (node (lf 112161729937549) (lf 105015642742935) (lf 1603338648727093284) (lf 3391859)) (node (lf 119857371906203) (lf 140200551866527) (lf 130307900350637) (lf 131951596797976)) (node (lf 55528357404707) (lf 5436448781) (lf 8523833451) (lf 139650191573046)) (node (lf 1062946280693907620) (lf 14967070875) (lf 3309863) (lf 131955623329876))) (node (node (lf 1187857) (lf 864792845495894168) (lf 7047274569) (lf 3408255)) (node (lf 1302559) (lf 1613893) (lf 62129856929895) (lf 126454307012636)) (node (lf 1368103) (lf 1695943) (lf 17114587327) (lf 13893107776)) (node (lf 35737416622121) (lf 139103053766813) (lf 3326269) (lf 138553766936676)))) (node (node (node (lf 1327238) (lf 132503030833297) (lf 69825364451359) (lf 3162463)) (node (lf 30238247673875) (lf 1423172670513840156) (lf 1080992019110461640) (lf 14362001415)) (node (lf 53330676293661) (lf 44535120437257) (lf 13577312605488242360368) (lf 100067101294636)) (node (lf 10920940892388331929608) (lf 14765695124) (lf 3285391) (lf 116561655005256))) (node (node (lf 79791760533807327459983364) (lf 1343636) (lf 1013431976714698912) (lf 3211631)) (node (lf 88520954912905) (lf 69823216672799) (lf 62129722662989) (lf 100065759117336)) (node (lf 8265006124671624773776) (lf 12175328519692063703106) (lf 974903) (lf 105565330604086)) (node (lf 129205167022243) (lf 712729) (lf 3227927) (lf 15435874383))) (node (node (lf 647215) (lf 101167352037526) (lf 13208400242012188368966) (lf 3424633)) (node (lf 6241394717) (lf 9371810785588751548574) (lf 139104396091597) (lf 94568469331996)) (node (lf 10773096719422698307588) (lf 14027432133) (lf 8389615709) (lf 13893058618)) (node (lf 7449485359) (lf 68725718605853) (lf 3260715) (lf 125358687682646))) (node (node (lf 5436088337) (lf 104466155389082) (lf 62129454227529) (lf 10201653272)) (node (lf 4228112407) (lf 55531042086981) (lf 62129856897071) (lf 94569274638376)) (node (lf 56628540137507) (lf 62127843418185) (lf 17114833089) (lf 125357211287616)) (node (lf 62125695672361) (lf 139103322218701) (lf 3547567) (lf 139653412798566)))) (node (node (node (lf 73735) (lf 8855301943827497287824) (lf 140202833862875) (lf 3342687)) (node (lf 47832446984211) (lf 69823350956091) (lf 13355992209000642732074) (lf 15301640199)) (node (lf 87046200935750735069642768) (lf 936859236700815496) (lf 16175177961) (lf 109962706092076)) (node (lf 128104447385737) (lf 1761367) (lf 3416479) (lf 126457259802696))) (node (node (lf 110512261177481) (lf 30239992635415) (lf 1925351) (lf 3309935)) (node (lf 828746454143238280) (lf 140200686117051) (lf 62129722466349) (lf 109961363914776)) (node (lf 2885984291) (lf 1794255) (lf 7986798679) (lf 13893025846)) (node (lf 1417261) (lf 794697) (lf 3195163) (lf 16912449615))) (node (node (lf 1433745) (lf 12416639129) (lf 1071984270166769830) (lf 3187075)) (node (lf 121506572230805) (lf 1441187619047604256) (lf 139104127590573) (lf 10469531676)) (node (lf 11611185315) (lf 14832738445) (lf 2089087) (lf 125356808634426)) (node (lf 12819243183) (lf 68725718556701) (lf 3359031) (lf 139652339056726))) (node (node (lf 11879456909) (lf 12550750362) (lf 7584161833) (lf 11275395112)) (node (lf 12819112095) (lf 125908377215173) (lf 110620845065368920025317422) (lf 11274838056)) (node (lf 127004935774371) (lf 101553310987325458780586000) (lf 16980517089) (lf 139650862661696)) (node (lf 62125695639569) (lf 121510330736797) (lf 3211591) (lf 62125695639569)))) (node (node (node (lf 1122439) (lf 3691405331) (lf 8265145767599913156766) (lf 3424613)) (node (lf 118209782161559) (lf 69823350956079) (lf 1925291) (lf 16107233392)) (node (lf 106113677893785) (lf 1044949476249731208) (lf 1007735) (lf 117659287601196)) (node (lf 8560118009301034123400) (lf 122060220711062) (lf 3227913) (lf 14227767375))) (node (node (lf 95118293082253) (lf 11437512780695877238806) (lf 1876069) (lf 3441009)) (node (lf 10404368998033204142098) (lf 105015911309487) (lf 110016824868412175078228012) (lf 117657945423896)) (node (lf 11476983971) (lf 1679437) (lf 8523849851) (lf 125356540198966)) (node (lf 90673421184014633310388236) (lf 6376104027) (lf 3227941) (lf 117661971955796))) (node (node (lf 1433759) (lf 12953526441) (lf 57731273498697) (lf 3416479)) (node (lf 720662262378037388) (lf 869299194036617376) (lf 8855504637150434525356) (lf 116558702215196)) (node (lf 125905692598437) (lf 647239) (lf 14093884496544902398014) (lf 139650460008506)) (node (lf 12819226791) (lf 139103322218715) (lf 3178813) (lf 138553498501216))) (node (node (lf 7674638256168252833928) (lf 8389140539) (lf 128108608659625) (lf 12483354682)) (node (lf 14966579351) (lf 125358554284229) (lf 140203773485287) (lf 116559507521576)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 139654890127584) (lf 15033172035)) (node (lf 106114751783085) (lf 8265136760400524181660) (lf 3244363) (lf 106114751783085))))) (node (node (node (node (lf 548883) (lf 132503030833321) (lf 69825498701911) (lf 3342673)) (node (lf 14295474325) (lf 8389140525) (lf 132506789388457) (lf 1695879)) (node (lf 53330676293663) (lf 127008023060679) (lf 62129722499121) (lf 131952670539816)) (node (lf 22542605918217) (lf 12544200348022960848916) (lf 3195139) (lf 17046683715))) (node (node (lf 22541666164741) (lf 1507492) (lf 15101321437) (lf 3359083)) (node (lf 10330320810210796666888) (lf 69823216705583) (lf 68726792478821) (lf 85772107743256)) (node (lf 123705863905425) (lf 876623) (lf 1040503) (lf 138550008840236)) (node (lf 102815948431523) (lf 5839167513) (lf 3293455) (lf 15034081376))) (node (node (lf 385041) (lf 855785096552431766) (lf 13134568226422339960868) (lf 3252619)) (node (lf 119859250970779) (lf 140200551833759) (lf 139104127639725) (lf 138548666662936)) (node (lf 55528357437477) (lf 6241755205) (lf 8523833435) (lf 105565599039546)) (node (lf 1062946280693907596) (lf 122060556427418) (lf 3408169) (lf 138552693194836))) (node (node (lf 2214731785) (lf 1531963) (lf 7047274537) (lf 3441023)) (node (lf 2214846487) (lf 55530505183301) (lf 69826572574827) (lf 131951865233436)) (node (lf 30239321546787) (lf 1827023) (lf 140203706269886) (lf 116561118134336)) (node (lf 62125695688745) (lf 123709890928845) (lf 3350935) (lf 139653278580836)))) (node (node (node (lf 2483101701) (lf 106114751733905) (lf 69825364418591) (lf 3211615)) (node (lf 30238650343447) (lf 1423205655862673436) (lf 1080992019110461608) (lf 14362402902)) (node (lf 35736342700049) (lf 110514274869385) (lf 13577312604388730732592) (lf 102266124582956)) (node (lf 10920940892388331913224) (lf 14295793812) (lf 3293443) (lf 117661166649416))) (node (node (lf 79791760605864921497911300) (lf 12349374612) (lf 1892581) (lf 3244399)) (node (lf 101715094446217) (lf 106115691405495) (lf 62129722662957) (lf 102264782405656)) (node (lf 8265006124671624741008) (lf 1695949) (lf 8523800679) (lf 12214362166)) (node (lf 1053937981860438178) (lf 794709) (lf 3277079) (lf 15436734566))) (node (node (lf 9961593105864873607174) (lf 104465886920854) (lf 13208400242012188368934) (lf 3449251)) (node (lf 6241361941) (lf 9371810785588483047582) (lf 139104396091565) (lf 100066027552796)) (node (lf 10773348923200854310916) (lf 14832738501) (lf 1711436586065690716) (lf 116560715481146)) (node (lf 4228243495) (lf 68725987057749) (lf 3440941) (lf 126458199326806))) (node (node (lf 5436219409) (lf 12752216234) (lf 62129454227497) (lf 10469212167)) (node (lf 6375596055) (lf 55531042021381) (lf 69826572574767) (lf 100066832859176)) (node (lf 56628540203047) (lf 62128917192781) (lf 17114734817) (lf 126456722931776)) (node (lf 62126769446957) (lf 123709890863261) (lf 3195205) (lf 138554572243056)))) (node (node (node (lf 188423) (lf 8855301943827363070096) (lf 140202833862871) (lf 3440993)) (node (lf 84023517438318590189256710) (lf 35738356211759) (lf 1941739) (lf 15301927012)) (node (lf 88521357631641) (lf 8560226109437932765320) (lf 16175177905) (lf 11543371820)) (node (lf 6789194545579406164104) (lf 52232641470487) (lf 3482023) (lf 131954818023496))) (node (node (lf 110512261243017) (lf 11437260579116744491030) (lf 1892515) (lf 3342703)) (node (lf 828750302635278472) (lf 106115691372719) (lf 68726792429645) (lf 10201194520)) (node (lf 11208532131) (lf 1925327) (lf 7986798647) (lf 116560447045686)) (node (lf 3288703013) (lf 794649) (lf 3522845) (lf 16913129596))) (node (node (lf 1695889) (lf 106115288719529) (lf 1908841) (lf 3219847)) (node (lf 121506572230797) (lf 12953575609) (lf 130307497500845) (lf 109961632350236)) (node (lf 125905692565667) (lf 15906480269) (lf 69827243663455) (lf 126456320278586)) (node (lf 11745452199) (lf 68725718491165) (lf 3424567) (lf 125359358771296))) (node (node (lf 14026940557) (lf 104466155389082) (lf 62129453998121) (lf 11543085063)) (node (lf 10671579287) (lf 125908377247941) (lf 110621361574202983892762670) (lf 109962437656616)) (node (lf 127005875314855) (lf 132506252353737) (lf 16980517057) (lf 1695811)) (node (lf 62126769446929) (lf 139103053717661) (lf 3227975) (lf 62126769446929)))) (node (node (node (lf 1237127) (lf 3959840803) (lf 9371954918371161129118) (lf 3539301)) (node (lf 118209782210711) (lf 69823350956063) (lf 1941613) (lf 16912449543)) (node (lf 123705863938201) (lf 647245) (lf 974899) (lf 123156845821996)) (node (lf 8560118009301034107016) (lf 14899929238) (lf 3162383) (lf 14228774996))) (node (node (lf 112710479126669) (lf 11437512784544503480342) (lf 1603340847951945796) (lf 3457393)) (node (lf 102815008792731) (lf 105015911309471) (lf 139104396091627) (lf 123155503644696)) (node (lf 1400995) (lf 5436448837) (lf 8389615723) (lf 126456051843126)) (node (lf 130304007577771) (lf 6376087635) (lf 3309861) (lf 123159530176596))) (node (node (lf 1695903) (lf 12953526425) (lf 57731273498665) (lf 3441021)) (node (lf 990879889489084564) (lf 565315) (lf 9298240007368015970476) (lf 117658213859356)) (node (lf 15369314469) (lf 778319) (lf 14093884496544365527102) (lf 12885450816)) (node (lf 16040583343) (lf 123709890977949) (lf 3195197) (lf 139653010145376))) (node (node (lf 1220629) (lf 3959791645) (lf 132506789404873) (lf 12885426183)) (node (lf 14966841503) (lf 125358554316997) (lf 8855513644349823500462) (lf 117659019165736)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 139654890127552) (lf 15301640259)) (node (lf 132503030849709) (lf 9298167940976811278492) (lf 3260747) (lf 132503030849709))))) (node (node (node (node (lf 9518817198302440767492) (lf 106114751766673) (lf 69825498701855) (lf 3391829)) (node (lf 116558702772373) (lf 8389140509) (lf 128108474212521) (lf 14227767303)) (node (lf 35736342732825) (lf 1035941177416278150) (lf 13577312605488510992464) (lf 138549740404776)) (node (lf 10920940892388331929636) (lf 14765695172) (lf 3227907) (lf 13422420040))) (node (node (lf 22541666230281) (lf 1507476) (lf 15101321425) (lf 3441003)) (node (lf 88520954929301) (lf 69823216705567) (lf 59930565189677) (lf 92369177608216)) (node (lf 123708011454617) (lf 745539) (lf 974951) (lf 139649520484396)) (node (lf 129204227498147) (lf 794711) (lf 3326223) (lf 15301640271))) (node (node (lf 647185) (lf 104465954168998) (lf 1062977070777794724) (lf 3375481)) (node (lf 1286173) (lf 7084410014100092207262) (lf 139104396091621) (lf 139648178307096)) (node (lf 55528088969221) (lf 7315497029) (lf 8523833403) (lf 109963645616186)) (node (lf 1062944631225090188) (lf 1810525) (lf 3457321) (lf 139652204838996))) (node (node (lf 3288473609) (lf 94905178124557991190806554) (lf 57731273269289) (lf 3473791)) (node (lf 4228128799) (lf 55531042054213) (lf 62129856929839) (lf 138548935098396)) (node (lf 30239724216359) (lf 1958095) (lf 17114833137) (lf 117660629778496)) (node (lf 62126769446959) (lf 139103322218709) (lf 3440961) (lf 131956831289446)))) (node (node (node (lf 4630585349) (lf 132504104607913) (lf 105784551419033653416149022) (lf 3277151)) (node (lf 47832447000599) (lf 1564735) (lf 7449976939) (lf 15033171975)) (node (lf 53330676293657) (lf 114912455598217) (lf 16175194345) (lf 105564659515436)) (node (lf 101716168335497) (lf 120960574849172) (lf 3326211) (lf 123158724870216))) (node (node (lf 92919001391241) (lf 1499191) (lf 1925349) (lf 3260783)) (node (lf 720660063086346376) (lf 106115691405487) (lf 68727060930637) (lf 105563317338136)) (node (lf 1335331) (lf 1794253) (lf 8523800663) (lf 109963377180726)) (node (lf 1053944578930204834) (lf 696393) (lf 3326231) (lf 16107044943))) (node (node (lf 1187975) (lf 12953526455) (lf 13208400238713586106406) (lf 3473785)) (node (lf 85837127537679366701088780) (lf 1581121) (lf 132507057627309) (lf 102265050841116)) (node (lf 95119098552483) (lf 15906480325) (lf 16980484317) (lf 117660227125306)) (node (lf 7449468967) (lf 68725987057693) (lf 3178801) (lf 131955757547606))) (node (node (lf 9731940489) (lf 12752216218) (lf 7047258185) (lf 10470088732)) (node (lf 6375858207) (lf 97926090784102505085681668) (lf 69826438324271) (lf 102265856147496)) (node (lf 88859811084653856798556166) (lf 62128917192777) (lf 17114734785) (lf 131954281152576)) (node (lf 35737416572945) (lf 139103322218653) (lf 3227973) (lf 139654083887216)))) (node (node (node (lf 319495) (lf 3959873587) (lf 123710025162911) (lf 3375461)) (node (lf 100615985504407) (lf 35738356211743) (lf 15906726059) (lf 15436144742)) (node (lf 106113677910169) (lf 1044945627757707400) (lf 16175145137) (lf 13892943916)) (node (lf 8560118009301034123428) (lf 52232641372183) (lf 3547567) (lf 138551887888456))) (node (node (lf 756688309946753158) (lf 11437512784544503578662) (lf 1925283) (lf 3375473)) (node (lf 828750302635262088) (lf 106115691372703) (lf 68726792429613) (lf 13892780056)) (node (lf 11476967587) (lf 1925339) (lf 7986667575) (lf 117659958689846)) (node (lf 7315267629) (lf 598041) (lf 3178785) (lf 17046683727))) (node (node (lf 1302663) (lf 106115288719513) (lf 62129454243941) (lf 3375485)) (node (lf 88521223348365) (lf 12953575585) (lf 139104127393965) (lf 10469629980)) (node (lf 15369281699) (lf 1695823) (lf 14093884496544902529118) (lf 131953878499386)) (node (lf 12819226795) (lf 105180088500219139439820828) (lf 3473719) (lf 126458870415456))) (node (node (lf 10805715081) (lf 4362559533) (lf 7047028777) (lf 11543830572)) (node (lf 12819095707) (lf 116561924391109) (lf 140203907735783) (lf 11274936360)) (node (lf 127005875298467) (lf 123709085524113) (lf 16980385985) (lf 14227767363)) (node (lf 91880723694654925561987088) (lf 139103053652125) (lf 3342663) (lf 91880723694654925561987088)))) (node (node (node (lf 1368199) (lf 3959840787) (lf 1843297) (lf 3359079)) (node (lf 819742003801809030) (lf 34638576148527) (lf 62129722712165) (lf 16912539772)) (node (lf 123705863938193) (lf 630851) (lf 1007699) (lf 125355869110316)) (node (lf 1400875) (lf 14430027926) (lf 3211535) (lf 14362001487))) (node (node (lf 112711552966797) (lf 105015777091751) (lf 1603340847951945764) (lf 3482023)) (node (lf 120409073885339) (lf 140200551866551) (lf 132507057873069) (lf 125354526933016)) (node (lf 1351717) (lf 6241787981) (lf 8389615707) (lf 131953610063926)) (node (lf 130303739076749) (lf 14967087323) (lf 3211559) (lf 125358553464916))) (node (node (lf 1695919) (lf 12416524441) (lf 7584161895) (lf 3359103)) (node (lf 990879889489084556) (lf 581699) (lf 9298226494919463764140) (lf 123155772080156)) (node (lf 15369347237) (lf 909391) (lf 14093884494345342271550) (lf 109964048269376)) (node (lf 1450033) (lf 139103053766869) (lf 3244349) (lf 126459138850916))) (node (node (lf 10537345173) (lf 8389091373) (lf 132506789404841) (lf 12886007872)) (node (lf 1318945) (lf 1630279) (lf 9372022478413690945710) (lf 123156577386536)) (node (lf 8486322024707295297670) (lf 5704933395) (lf 139654889996480) (lf 15435874371)) (node (lf 106114751783081) (lf 9298154428528259072156) (lf 3342667) (lf 106114751783081))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ae23884730fc11766283850d09ca07cc41e44d5834e070a261c6610bb101e603c887483fb082c0fe80608597198432042c989aa130c19c405b8596016c16445f9865613cc2fc86550c5525b61ba842a92d7197c323496988020e624b3c3a307621aea4b2c09d04910d4e1a883530389258e1d886c692c30ec4357461f8cc2187c225495f81360e6a122c01d003e09124aec47311c1256e1d886ac81eb03d40584959806a02da405c53b11c2202c2a649578992111a4aac3af0e25254e159826c92a31034204883c929f0bfc1cf494d89c215922cec59d009916de1d783ad0f1d16762ce86530b6d252e1d886a8909f007400d884e929313a42264947865a0ccc1ff4945885a1c7a2d1c6310b45250e1cb844e928310b43a949018a4a240249fc3ad127b0ec435e493b81b60d4c0214919875a246249cc3c104dd24de1d1871a922b1bc429c847108ca245249ac163032d114e1b3836308a524ce34b800a92630ebc3cc492f877e0e62496c42d0d7d18262928608925700d405a4929835609ca15ac2b7056a0182493c4150731249633984770d0121c6106887091cf10544734923813602d248ac9150ed524861d7875e923f0b1448b491d84920074005491b88e614e248cc3a30f91245e04b8248922b10b43b6491381122446200839c921f12640d6464d829e06940e0419b8066066a325c53b0ab517be32285ee8b37192c326863a815719142cd403780ee02ac01b490d84b6088a2ffc5ff0655171622e88f30b8a10fa484c291121121ce125824903b621ca186c30d0719242e046808b0b110b9e173843c9213023c29b823884d702f413543018602113a2e7c20703f601822d8c1f70b9e01322cbc5970b61167e2cf804c9107021411345c79106171a2cac5950b8d180602686010ca61672483c175048d241630c843e9207057c11549018a561d0a2fdc5fb0655171643685c488d70b9c235844491ff058c0c348fd81360922304c5270fd517f6304858b8656162c2fe48fb8112220214fc167053e08da07ac0f5018923e60d481c691ef026c12548f58a6a05a411b48f388ba05a40c348f187be0e3a477c2ad04dd23b61e080c291d7097411248e5812e018246ec8dd0cde239433788e9886a002a472c6e308b2204c37048dd91ca237436f48e58a72238437485270a5214ac37186dd0d9a105447286a511cf026c1ce48e5876e1b54471c30507312386292853891bb237446fc3b50d49237629c85270a5214ac1d986e30dba1b3436a88db8136220246cc1f506e2143246bc26f0786159246ac53109d21184400455f80ce0194169455d8abe146c2ae48d38a3a14842ad48d18f8615cc3de48cf8a620a8c11c4819903208aa466c80304d9232e0d2826c8577068c15d419f833e09b2464c4e90a0d231e24e8550918b0c141d048c387de1a92460c5f906552276042889c85770aec13648bf84ee1d6245ec7db050a1c7245dc25f044d22e616082c300c122de1518772916b069413948b381022272458c39f0d1922be166826e90ef0abc43b48ad880a156a40ec81d04d9225e137827301e6225a455c1f900c122a612f88a780fe089a452c2c104d9228e0cd81350339210e421861e914306940e1489f857e092244ec3f50715226e21b833891330a3c137489783ae018244ac46908be224e380842d0e0522460a9822a911f054c112488d8a72222e234888988be206e40d86be910f0564102819c910b149c29486c1060a1aea441c5950c9d2206182839e8b27164c43d487f87461aea43ec3a30ecd21ee22c844290f307040e18355008121de158806090eb074c439c0f300c120261b08363063116d62cb85b48c33202430c487183fe0182437c63910db196c30c486b82a208921a5c319062e0d2c17e4869826e058240dc42d0d81164e30c85930c9221722f4c46905a617a440d853890cf11a429c45b38caa16ca432c69b0015201633f880483330f1c1c3415b82b6121c0cc46778cee002a431c0830719218635f866b1025217e269855090bb116429c485b86ea0c6242cc45f0a71215e344879d00c1215633f800a8c37193430d467b8cf6002a429c5690ed121460ae82248b9718c42e5439181060e42427c1270169213612e825f0de1212e04180b2909303e40614847869a0be2422c1390449210e330863690830a8c2ad483f88621e4241ec04d0656167c41dc6550bf120e619b83fc906f0b8c1c6483587d20e2a419c65f0c6d20c60af8224905f020c113482d87ce0e2a32fc6610cbd1886310864d0cc920ae326864a90532054323482781ea027a412c4e90a11208e1fa85508bab19342ea478d87561e32320c6410a452086042822a903f14d4226481d834a002a2d3c3c70a9908b6041825f0459164602685910b4d05fe09d817e9037165c32841c98392071409b81b08cb3196c32c481982a6002a40bc5d30c8d2056330861e8ba719842e948138862002a2c4c007009a161432a859e8b0f001c2c485869023165c2f4480f8742022411c46078cb6181a406c0070656161c32285fa8b1f001c2c8858e90171964404c65b0c91173e2ce86530b9d201e0ac8224900b05440054803826e002a400c16908991ffe1f183f706711ff60b684eb08991fee1d383b50d751fe63dd83a70f791fde39e845f0e7d1fd617983868fe71fcc3ef845f0fc11fce23484590fcd) (ReplayFast.packedGroup 6 0x291610b88f494870ad416d4a4184f61d9251fc2a30ab1099e1518266947328e43ea46a18d421e1441e4a3d886218fa51dc43110c928e621886828d13078413d83b10d1128de4488654937f0edc3c5496589ca1562344c27f0e321d942a083b50f7a15c43e3852511c2191c32f83b707561e2c3dd86890ab626fc20088e30f811a26344879d051e0a8c39a824f0bfb0b6c4b285ce87af17f41eb44af87a212bc2a64a3582be28ce0ab86768efb04fc21f46938f4e1df4349883c83c30784518c6fb07621a9a517c13d038128b6086858c83c30784515c6c507621f12513c18d0262062a4eac9d5044905c60b8818a89cf139c2844a25827e0632126c24d03152846293844a93f30a8411c42b9849e0ae412349e98a1214340e786018c020dca4ddc7b50671078650886b903c211c423289978f7e10b43e04475876a23420f0c74d0aa207843df84d30e3209dc3b285770549078624e8a250f8e14943cd86870a72191c32886490c9e197c2e4886d0c46265c38c8277028a1d940f084450aee15d43de87c313d207ac286847513f20db41b882ef0bde16324cbca250f8e149429c864f0c46192443686470cbe174c24e879b0eee1a1c26684d7098a1f0c4f38a270eca15dc3de89e914520ee44dd81f3087e1e6c3bb813f028e265c50a873494531e7419c4a278a4a14e4323865f0c9e188c2a382cf052607c42c0855b0a1a10041b4842a944b15a4152c3b50f7907862a382a503c215640e781869447133426b8a1e9443131c2688a1f8f620ce24fdc4cd13f5287639184c70e3d286e0f581f10e1d2846508895a85530aac154859e9433050421f4a15849e0892508c3b11422285250bc0c7010d28563578577127d26ee28689bb06e2167a509c28f05461aac12782250cc204d41234a1194221b0c2b9893e9423284414985470a4a11cc29c86470cbe276c2ad86c108020ebc4b388e30d6528463638569127d00360c3800d0315283e097866085c30b8410b872c941328243934a0d831a282e09f822a9413224431f4a07849e089a502c56b0aee1f72429c8530ee5280e50087ef0ae61f72500c5690ace1f624ffc35906be142a4fec3730a1927ee26987e093f30094008818c93ef15dc2ba87d893eb077c0c349f38f4615cc3d749f193e21dcc2b3876e93e315ac2ba87ee93df07bc08682d2843f087c4f249cd8a8e03b44e649ed81ce03a42ad49eb86be0d742ab42e185c20b2a4f4c547080e27324ddc50d0a120db44dd49e78a8e0a94276855893cb0dfc16549e38df20ce24f0c8910c79277e25585fa93bb0a4c2ad49db852626fa4ecc72513af054c33749d582ae19ba4e9c4e90a5a155a4e8c49f087d273e272849f0a112736153855a939711b44ca49c989821542126c163011209324e3c763067122b62a3829311592716399833890df21bc28449c382ae21524e0c86d088526fe2a389b8937b0b8c22149bb89ca182a456c52f115926e629684e90ab126de29a816908ba113a4dac0f701fa0f124d9c403080e20f223ac02908ea06324d8c46d087d26be012818888d712b423549118cbe24442ad49ad8d8210d433049ab911e21924d4c88f0d05269e4478654934b0bfc1cd49a3827e08924d0c1f105a5267e1aa84da932f0a8c2988217119e265c11b499d911e19824cdc88f0cf526664478644932f059c0b2890a932b051421f499383d614324c8c9910d9609dc367499184f20a0c386498f8a6208da4c6c7d508e21bfa48bc2ad04ae0b6c48b85ce9317080413082da93131e941da86b692ff25fc3d249878f120ecc3d249858cc20eac3294983876a1aaa4c0c683076a19823e4c7fb0f920eac35e497f874e1e824bec6c712f70edc3cc478d92f61e34359497b87520edc35d478f92f61af41db878e92f70ed41d986b284eb0afc13a437980620de403d41778a4a18240bb863e84e302f415e827084d70afc13641fb83f6081c13549798e0212a4382426b90ee09ac0304977878209ca4bac1a50ca923060d181a50bca0182341c691001519be34f800a8cc319ac005465b8cf2002a32ac6890015194e346800a8c8b19bc00546438d2a002a31fc6a3001518f6339800a8c631a04005462f8d0a0ce2313c68300151846010800a82ff007c0bf430786c60c1a2f2c68500150c0e1ad82df0605178e2f285e28ba317942e845af8bca16ba026c6110099001e30880068be318442f846258c6218ba2e0c6450b8116ee32285ba8b5719142d545f58c8a17d2305c6551181161632a85848bdb19542f645dd8caa17722f5c6530c1517262f585c88a47196c29146238c7e18f22d2c63f0c45168633085a08a47190c29144938c4e124a2d0c625092501362d2804c8b1b168402640078b1a001a485c015121517e61af85f892e7149c42c49718a4e21723fec5350ff923e626288f892df116421f48cf842e233a0b8c01702e105be00b816e89e70d7c27944f586be13d2207c35d081d0bbe16e82ee805b004c016402b802600aa181c01906050dce1ac8372812b005404a4919857e159204fc01d013d05fe0ea817e82fb007c0be44fd86ce13f20bdc01f02f51fe648c87f8883b0d9420e441b86ca106a27fc36709fd243e0ec890e806f006c01b487581a623b2413c01d104d20ee1b2836110e9168e2d1804c86570cac41d860c8b0b1614003487588561e92320c43109b1)) (q (ReplayFast.packedGroup 6 0x6c2489c217131e205e40b853890df096c435477d829e002403080bd1275166e27488e104e3166c28441c590de2a920a7c009034a2bd444d814f04e21df40fe84cf03891df60d2814f04d605542a4877d0af907ee07f82d2829f00240d28af503f6053a3bec1a515ea00240fdc1fb15ed053e44d8009034a2bd44658aef00f22bf40a7877d038e02f44894afd8012232c57a889b15de01e40d28139038e0d44070807f04c60892577c1a515ed226e577889a8a3b01fc111423d88da051c1768af0846b08f428e823495f31bec23887be92270d4406f48ab9226156a0aacaef02aa22ac53284050fd922ae0d28af515f1055657781a515ea05544558aff0fc522ae45581a504da2bd4161877d051e09ac57780c715fa2bfe5328af895fb11a40d287070e82288c32386490ba621b457c87830d3a06cc132812f093a10fc0a3828d0bbe161c10d88f515f922ae57781a515ea055445581df02722bbc0d28af502aa071c24e8a650fc61fc429284690a72193c311850909d22bf621a87e8915719340e28a650fc61fc4383847111552bee254880a91572384324886d0c311df6004864d040622aa30cc1c5038212743be42c98a7218644b7415582aa0b240e34af98272071a57bc13903812bd65778af494cb135c5324af5807e226a579c15310412bc62548444931f0a8c4c74839866220e2577c0bf11692bb64e4855109a2271254fc473153d2b8e571822490df13a443742f988760be2575c9010a712ba605f80de95cf0eb439a4ae584ba089a397c3b30e5d2b8e09c865a95c302fc1374adf892e09b24ffc085071d251e4ba826c9077251c41d459d8b3a044a4f4c2790eb112fe46988f4880b133c25f89ba85f7005c17d421585be1012108c21100a6085217dc9ff13d10b9616e82e485ef0bdc17d4add84b6201a540c35f1501162600b8588900314d4400495186ba2542202c35d08091a863db86a08b1f1b5c2c74873958221ca511c52b0a71116e22d82e682ef05dc4804a21810a195250ec07f0cc128162628a22898313045104853940a214a4fdc9fb14392b6e38b833895b31d2c19c430780420c1a09dc13b02f92b5e23081f1030d2b562e4818695a706a41394ad182a618fa567c7b906712b36435863e95970abc1398137035920ce419855c94af127453d4405880a100c52b4ac98cb21532563c4a90a992b1600e8021073d0ba6560800a85cb0b94174880c958721ac3374847908e0e32560c01d003e092a55fc2810da10a6e296829b09e2156255ec1510cc12aee4028224957321ac3414ab7844a2ad60a88676956708940a8865a956305443414aaf869e0bf2556c76503da1c62555c1510cdd2aa62548aa4954f14c4154859f080e156a552c457087d195e254853b0cad2a8e29689488caf153429684e90cae205422b844c95430cb41b0836305fa0c4254fc61b087d2a7636c833895371d6c14086e887430d8c1b283a08c5f18bc00544d5897e135254cc551093a10f254bc8c7152b29ec1c34a839506110a549c3b50d592a4605b80f10165083e107825b032d24ee49d80dc80cf019c034850c951f149c2328538951b21b4508458982ce05942c4494f8ba6205411d844f0112253a545c9b90c43188446a4a898cc62a1e436843c94b712a452d4835810a20d2542c86d14f52a0e171838e950313b4272883c83330b8c0cc4a7388ae14b4539494988ae252253fc085071529f6041822894f70b8c21e4a7988ba200217bc2f709a20d342a84a7789ae154253ac39f073203ec04f4a7389d2112a538c083071529be2a18a6e93bf0a6c0f382d2893f127c4ef49b389d226e42ae8543136529be2a2883c94b3110c0118a5894db0f7c1c545578a8a155a421c8430a1529ae256850894d321b44ca4a67821e0b4a421c84308952996262833894c7055c1124a61869a111a33dc1510cf5211e423838a942709ec5094a5d83aa297252fc8cb0cdd297609d81ac94b721bc21e4a5985c60c4a52bc3030bea17ea52ac08107150be617c838694a714842ac48e584ae0ad4123824902f22392253c4a713292946129824a949f05140f584ad0b89293610c821b0b09292e17785ed0b312926041822a948f0bcc1c64a438aae20ce4198506948314ec14c85310ab5284e142899b0e19284625b899492af057c4ab4a0f82a61a0a4fcc15310a9265e232895a843f087c2328471132e087c23284710762206a4adc42d086224ca442c37d0a45072e0e781cb030d087610e85228f57072c2fc46898bb21a4a14fc217053d023610b808d13f1139e0f284e68bb30d7c1ad842d14221eaa2c7c66d0da620f2250ca0b08850a9604489a4843f087c4ad874c843f078415286b91482087c44242a785da051c221421f843e1b0c2bc893e843f1a24250827f0a82192432c854d079a1af42b886c7141e1ad435885410c921964257854d079217fc323865f0a4a279c30583cd0d7a1aa42e986b70cd219ac10f858f0bb2038c15389cd0b9e156c46783af08021aac359842b049e0ddc52145d98c9e188c32885c90d6a19a435885d90b3e01b40348509031a13a40a3881a843f1504292821f0c8d128632486590c8e197c2a084a10a9a0f3435e85710d8e14942728a130ab1221629c83af127e259c29286b30d8e22144934a4184f61aba344c4a910c10a960f0868907621f0c52085790549) (q (ReplayFast.packedGroup 6 0xe5438b44798a5211e222dc213006e23bc3a5827f0e2e281450a439595fe09ca1b3c121043e01fc06e42cb85d610f2109c33300ba084c0614269872a0b2a109c775006e029c534807f066a0ccc196878915b2152428082690456116c50284dd014e00dc0c0850100be01543b18213050a0d9a3baca6900fe0cd4199832d0f122b64115877504d91e26199805d04ca03123bac05f066a04dc50281ac86cf1c5c50281c2806f1ed401b83670ec5116e199805d066a0974453822501862814565826e86cf20242bb87a486cb0974417436382d225221b0c4db0aa106c608d82da806f00dc19a8333065a0a3c3d887b905262b640d8826c8463031c06140378f6a08c4399845b14d20d9c1b289190f72149458f80a703e206041b1836106ca21743d083a907461e243ce83e7085603fc2f487a905e60e2401b831288b71ed41188733163e0ccc19a836106ca0cb43a5896f0d6e21743d083a30f3a0f9c215811d04f22a72118c0a7059e1ed428082310f72160414c845b014e07c4328881105a603fc1b0836508560f9c3ce83a308f1116e295891b014d08c629580a708e6205c11843578c8e14e2118cafd0f6a14ac2b487a508b614ac05381f108e61dd41ab821b0a72194432488110b9221b4407813f030e06340b482310f5a0b4c2af81050b1210b400784430f51203e11782cf030208ac112826301062c1a404c41f02591ec61b283670ac9137e055802a82f704e40b040a794d2029c0bd812c862b01fc115417b8d0a05ec4098aa082f705ec37c8b17062911e623c87a082f70d9c1b0817b0f622c5428c81df06c60d941cc87a107521e24404831105e6008c3d484710a7219442e4818b031a058c09f84530f5a020c0b4873304a608a222dc80f12fd04b61b1836515e9029e57b87b5014e15cc3d840a78f622bdc3da80a708aa2c8432385d30cbe116c0968b130e660b3c02f805d0aa60b340bd87a50f6226242a884df00ba22b41378875163922b63a58217115a145a4c4c2991625145e40787a08393232c2f2412d88aa2c8432888110f621ed42b387b90f4a0b3c0bd833300be017402a8335065a145c3a5827905262a7450282250456208412982510d6e04b453381e103be03640e4451782f61ec4342805d00aa145a22dc4551642116c328498780be017419a826d04de06b443a81370455116e3d88b1b0b921ec40538717130e1be40a2845a930f2bbc3d8445b930e262423e848908b61eb437c873303d223ca590ca230e662c7e22d898896371ea424189868a2f2c6c58e82211182145c0e14b1d940a08aa58dc88f0bc92c56292856d0f712c460418b0d84a6089a583c3ad0f392bde053817b0f62145c57b4afd86ca0d9c5884af786660cd4196828504f61c5c56c8a050d0a017402a88c103852bbe2448986955f05a411a498f84a6229a053c7b10ec6029c37c84890af2261a47fc1591219029e3b187b1014e15e43d240a78ec61ec405385750f69101610b898e814f107c55789890f621d8c47f873308aa101429585390c8e174c1d387a104ba0e840448235051e0b6c0538226955f23fc3998169163111e61b183650731101622a852b0a7219442e482090e2e2abc0b487ad08f21ea425b8404955f082438b81df08aa061c0c5813f028a1ea424188eb0f1200a435b480f86c60d9440748ff8ec623fc534c96f0d6d28160a985e492df0d8c1b28afc91ff1ec42bc845a90bb0d8c1b2895e88b70d8c1b2845a8a2701fc50344df8a4a2c4a0bdc7b10a2605ea202c52b08aa14e41e6ca690c9105ee3d8836306ca05ec2bc8af4831f149c164417b831e1d8c1e687a9030212743d8833300be0d941b384df140a101442e87b911fe1eb422984350aca05ec11f8919142523fe3b18527059204fc577856d0f4921763d88333031e0f3426f8a05080a1d8c3d48471093a0cd419685250a720a1c3248a9d10da2c644b7813f10422a8226fc7630f5211c424e8335065a1c5c26f814503d2159c3dc8525059214e43d6865108a6172447f43cd8f620ccc26484c10e2e1ed41e685790f4a0eb43ce871706660cd41968289153a021411581570bc9116e4af897e879b0a143b1418f8f621be4586818f09921ea458387ad0a4e127416481b10df21ec45868205027e07040c78333140a101402a8335065a144c43c820f0ec609ec56c827301a208aa18ac78906c60d941d48af6831f1be43d88b0d09920ccc50284050362063c32483150f5221743d681730bc90c56293852b1629063e32c886d0a261324102849d06660cd41968159031e1d2c2a0854d050209ec54e87630af224343d28085079a1e720c7c15900aa070443c81590f5212741b1836110421e74557827301a217941118173031e1eb418a845b0f112c663d684350bc92c3637c87b10a262c343da8573130e262458bc03510112c362898335065a152426f8b0d0f122c5c12f83b70d6d2c5e0ae83b7075e1adc53e879c961b0d8c1b08809006a1adc1d88b0c962b1eb40ba87329627159c3dc4b11851e1592587c4310bc92c363ce82f306212c2e43785e4859311641644b098aa60b32583c47f08a506c602f833503622c1609e81ac83632bfc0d84b0384362c06045823a95ff06942f24afd87562bde1cc87a095431e741d78aa10f112bd61cc897e95df0eb43ce8333066a0cb41438821153906c602f8335027a) (ReplayFast.packedGroup 6 0x269c38c4a698e42299e447893294cb26ac39140c381ee030a2aac5551516148447a45d793321b2a2eac099073515562ea86650bae16940b484610aaa26e2310c29909d218842ae4627829e189a529c14f0c85207e0b48465103d26960b48465155e02244d2844e937f26fc47749c182d210124dfc9bf138127e6529823689a7134c31e88a182a622824dfc9bf01420eb44fc87f8940b20943a649f9872627e42168af9140922ae2a388ab119d281629c86470532281420087b9118b197c2e988c4940b14e4323865f0ba6234c11c808911021ee24fcc4070f8125a603f89030456055c33782850ced231618288c5011225a24e1c0ff03de0b4a4e0c3ad0df5101e2038a8e91f70c1447d8969847225a446949bf826a2b9a4a1c8cb0cb51e261ef87889273223c005480183de0424169468593f21c3a00ac015002e08d2222c6850dd50d261a4844480d701ac2ce44bf902a174c0b48465097e250c55744f1902a174c14c816911ea12fc55788010432086c07684f1012a16a42d689390b09261e4c3871293131c3c4fc822a808703842a883550085162611b823901261622329c1530ca5261e0a7863092ff0bb401544bf8ba6197c25f440788ca0a64203496f85320a4c3944949938608aa203c6510b92191c32f88150ba605a447a8aaf1002113c10d88d3002a0d7c27882df080e02542d485ad149a24e62d181ef00192466115891782ae18f2478c081148d23be1d6876491cb20ac4b840b3803602ca460c3df07e2228a45cc083108d22d6390814f126501561c0843300aa0e2a457c077115904d658680830269184622e8a10826b094c3fc809b073e026c308824b026a089203bc09b016602c403b834a915b0e9c3b346fd874e1bf202ac0550db5228e21783388c3f13a430f489b82a2195208cc8a30ca9045608a81188aab1554226489788621f5243bc1570d05075611380830caa1b6c44782830e3104ee12381d502750196032859c8f63006c3d842e984a60ba22c6c10102121632439c75110e3053c341432d8d461d6c196872690bb1d3441dc8250e311ed640b83df0f6920960a78654902f15442668580901f2b44393403d807a0382404c8cb0cc11ffe1ee83ed06711ee61d9878a8f6b0fc40bbc4330671048e04d81770495045e091811700c1123e24784f48233046403047ad80621eb23d8c03100c11eb608c80b68f53106c2b247a58eda10d442a415582aa19823d0c4d707ee15423cec3b1137d04b609687d68f130fc419c477d817e0ce2188c3110eeb0bc419c4763887a0ce417188f088ef11dc238879085eb0bd419c474b87ce1fd2399c703086a18f238bc3b50fad1be61d887c68db31ef41f786da8d6f053c32d4685829e18f2317c14f0c7d00de01b87fe8bfb00dc3be414f806e053a2f2c0371135173e01b88708a2f00dc5324155806e055223cc03711c9116e01b85fc874b00dc2e74339806e0ce21d0c037122d0ad601b82b480f300dc03c4367806e22e20fec03703f90d2e01b8872866b00dc44b4333806e21da030c03700c10cb601b814f00150b1e254843e84d324e43174213886a196a0e4c4ad1395064e21a8864825b10d434140d193f61c9426487ec814f10cc3f4405f860a0d2a02ec7c50dce0fcc1f089ba80ab0fd41ef83f1153900de23c80a70426191c02f805d08b61d8c02a83a50e6600dc163874b0326174c14882170472022432f85470ab60e8413487a0806f0e9406887b500be01742a88037025a0b340e4412d81a21ed42b4812c806f00dc199825f0d6e127406887b5065a1d8c053864f0c4619444088501066a1c5c26d81ed06ce1ee42b487a5021e2bf41694367814e1d8c38b81ed00be017419a8553059a09b452e83670f5a117c412436786ce00da199c0a70a0200dc19a832d100e0cca1d2c0d10f6a029c2808037066a0cb412888070aa20cce112815d09b5015622d876300aa1d2c19982770e2d0cce01b845b00aa1d2c2f2879d0ec6191c2e9880704a2097c39986b7074a0a4410b851680ab194440885e501a21ed43b183330e2e153c02a4333814e07b4342405581a21ed419680370666017c02e880702b20154128822b07f621d42b488ae8d0b03443da80370366261c14782d305061b641f787a5021e22a435b45e581a21ed41fa86d90ec6179413c874a8bcb03443da83f50db21d8c2f282830e2d179601b805d02b208ac2f28875116916f64e0864889bb0fbc2c041938f621ee2068c1930f7203443b185710259116e585803683272c3c05385010aa615242bd841f01a21d8c01b825b08b625bc35b8193010602dc23dc035108d064e0688763006e096c2a48aa1107601fc28e8193016d116e0688763014e14042a985490af6049c5344453800e16f40a540d1961e029c2808335065a152426c827b050a0a1c3a587170db2015601b81590d0a017402a822b118209cc06881c6806f00dc37c439588d2288a1b3c47b08a5084e29c845f163100de22d871706ce1d8c109803706660cd4196827b072a2b6222dc3670ec60a1401b4367866a0d9c02f8b0508b50d9e1b3868500ba0154460845b86ce084c1394367806e029c22d87330a56246c3248659042606041998335065a1d2c2a0827f05021c5c54e8a05161e1ea4254854d078e20843ce83ad06ce1e9222dc213006e0ccc19a832d08b61d8c13d828515b2)))) (q (q (ReplayFast.packedGroup 6 0xb44147829305910bee1d186dc85930b2422642d190120a4c16886ad131e1b3a168c809051e2c9c0d389e30a721944324864f0b9221b431182d1051e0a74544826f083e1a9435383ef15c2154424e8adf0a1a1df419c86a90676134435f8145030e0634235806905f5278e23984690d921c041f7826f134a27244f1480990120a641498729051e250c141870a922f004c00b867103e211cc0c542c984b2241c0c08917044a21ac58d8643027e24cc25682c8889b0944226480990120a4c147874f8d5a094c47e83a30e9d202614788091513094c136824510060892404c28310121aa2516c3eb145920261478808889b113411243978aba187c290854504720e5c2074213842614e2086c10d03ea0b4a3fbca891371084e10987f6900f097c45388070d952cae13d86ac943b1aa40ac8a1c94d700d45354ac5965612ac2568ac496572654286843d067a2b12594c3af0f2d22d645a875480cb004c0324445888a1bba593c553059e15f2592c3d1096a1532591c07f01612c8612985bf850e0a14509898f0bad040e30585bf02dd036608180d8963f0a1c3f44a2d87b60ce245ac8b50dc5289e0818a2c82e3289c0b84b1d90da0b9a47dc8fb0fa1180616e843c849b09340524029804e00a43004b1b927e0892230ca631265071623081c4810f02840434a6b823a01fc05b405f806a120402f411383da29aa022c04502252c661d187cc962f0a1c3714917922e089258ac3a30fa12c4e244885a946b28d41124a87950e192231ec63d026e09b2226c44d0d5907160a284ad0389245e0ae8916961f11744ca4aff845224fe49f8ab582b22ad249fcaff0dd5069e2a982cf00aa24fa06cc10d0b3d034e0698928806f03641f180370a2e069c0e349e3817e278a585c74104a21c1a50ec14f143a08aa583c9d904492bfe0a9863c956f201c55b4afd886219da509c2870d4a0a14509822703761aa257cc14f0cc106ee0a78a1c833f067c0dd49a587ee2692577c70b0d6e1b32222c4450d912ba6128822695af09444034ad1898e121428c4ac58a8e150c2a2828d0bc617fa559c86b143928262638550889b09b409b8660839b073422649bf89ae271a4d2c4d10aa125a614386de929313140d481c2923321c436f491587c62ba247cc8cb0c891df63d0877c869324fc3de41558d5215240aa4345868a0d22466c3b5127e1ae2460c2870dd1132e568822480ab01543b984cb0fe20a1c142827b065a1ba2317c62f0e4d21ce12f8acc899701542658872917f11c451144cb81061dcc26586e905062822265c08307ea132a45dc16915ad132e2a88581099612f45368ace90e701543ee83ad0f8d1ed646087f480ab1ed4428805490d309e436f485184be2ae23dac05510321ed241cc4c5035223e40e182030081206604188ba8f6b01541d687368f4710bc514473784be1cbe43586548dfb097c428465386be0d742ae462184be201a09ac25f1565015602a8769026a1f6c2dbc285050e1c7436f827b10e5119e13b871c826b119c02a81350fae16dc3da871c8b6f01543b484671166155614186de826b01543b486ff026a1ce4347877b0f46028420344f185321554310446780aa02843d1877b0d1e04d439c86ff0ed21ef420387d7085a263423387f888ef224434144678ed214e4323865f0ba60a6447d85b6880f0a642328a8f0c8e194425f85c909e10c06233830080ab01544df840708ee1b443b880830cfe0e2c1c6834d07fa0a041e087451492200c139447780aa22b44df80550de204d4395808307160f7c1f889c70ca60a3c1518745045609b423b81a910d1194e041838d05c604d4395822b027e11dc3b5884708e214e432386490ba6197c43688fb10f61db223bc0831291101e09a8055137e22cc456877101021bc433f872b122a191c203828f05461d14466822a880f197c40a85d30102192c20089a512921db44628846877f020c4488644818709b4061827280ab26fc02a83bf074e1f44142871b0ca629221dfc0550dfa0efc02a89bf0142101c041838b07be0fc41d381770f990efe39b8055937e01541df8707050e1b2441081390c790efe02a89bf026a028423b84070e5e031c14387e901060e2c1c68839069a26ec1df8399060a2bba397c0a1080e0a64041838b071a0d3439786e707fa237437183bf0c8e0a1446286cb1206211a397c08307160e341a680a1080e0f844b4872f0a7211c419c84330fbd1cbe05084070c8e197c2e980830532211c47d87e912660a1457987208bcb0a1445f44a18e4a09ec38644778e82020c1c5838d069a19e4143827b050a1b34394870b0bca002a02ac9bf00aa020c1c583df07e2278c23b84330e0511de041838d05c611dc38089710c9221b443d813f149111de041891885eb014c1664055826a26fc050872f080e015417a84a10a7211dc23887df01062204182838b01320e641ef841c89431924436828301060e341718ac50942020c40c44a18e3e11c425042f58e5e028420383b301060e2c1c683df05e60bd4219879280ab22cc371808300a91cbe041838d05c61cbc39d84710a72192443684a08e5f020c3974af7874e1f4239bc1350e6d101e14c8407151e12fc3234737874e1cda57ac4710a712bbe1d987968e5f0e34179872e95cf2a045378558959715742ad854515010dfe1bd837f01292a8614387c49517) (ReplayFast.packedGroup 6 0x18f411540e98002010c36480ab0193097c44640ab815603242f3882b0a720e5444440038cbe11a435a8669009a16442d185c30c2616b4165816f00060e8c04a40c98a022c9c00086a502aa140459380010d4a069c1f7866901560b2420f81ed05a6154424e888b11c2191c32786230a12197c276806b91c2191c32785d30c46017c035850c815707ec02186ab026a1bb2021c001034e107c28082c9164e0e040f88043015613c423988e10c8e194432785d30cbe030440885c90c46005432982d301fe017c03580650a1a063424e813f01920c54371855107d60f6c2198a9c8193230c10f40ab808607c400081fb034e107c28082c90d9a1cc435581030e5211cc32386510a8e197c40885c90ab6279c16980e900ca01fc506404383e200040d3841f0a020b24593804308e6238432386510c9e174c32f80c11022188c00a82d300be01ac286849d0aa20fbc1f583db153a030c0d5864480bf03944f685210471010e2808b27000207ec0d38553059e1b34355811d07de0b44002c07f0aa2038411580dd037e02f417a804280030004002827905061ab437786210e19001602f800103f614040d3841f059207c423984f111c2191c32885d30cbe030440880150ca6200416982790192032c080858d0eaa02ac2d585c1000a250202fc00103f609e439440018002179c41583a30a7211a422f84730a02206c1d78381021210b438087cb00be1e42084c7030dfa1fca081c1fb0a02084a060c65f0ba613b40b389f880030a0c0008665105614e4239845f08d205c440d400183f6140416480c102060b4c084800082071404593828303be07c40a6810305d105361b08396820707c40b888e10c9221b432385d303ce267c1b086ed0de6040c2ae84e90e65040e329840b01da08e411a8521043215644dc84e5020500060608283034e107c28082c905a603240658101000205340b8c45f02e1053647083a30c92193c3038623029a13a40b8c3610e65000608085010592069c20f847311c20e8c324864f0c0e188c0a684ed00010536329855d0ab21424285851f0a8615141a08385081e0b741954001830211cc47086510b92245c32786230c8e174c1d181010a020b2432980c703f62c9c2a481a7083e16340268591015616ac2dd85c10c52184c30281bd000a05c412c88d3046e08e40b28095075e0004015814d03190966207832106520ebc25d89fc82e31cec42f83eb07b6030c32d81ab1389001632985910c26167c23988e10c9221b432385d30746267c0b8825911a62b2c11c800501290966303840f064e0df42a2838505da2934291417188e62384324886d0c0e267c32986510b921cb4537853313720df41d7817112fe0e120dec18108e6238432885c9122e1924436864707461404164865303f61c4438584070e4206f4565899f128906f638d8401097e2552060c2830a022c9c06381fb034e1aac35480c103ce13b426986a702b220e4516885f0aa21afc24e839508d209c2060c501164e0a0c35481fb0d56069c06081df03ea07c4353825902b2038c4a48a2d10be154435f849d09ae0e5423483390c8e192443682e70d6621fc208809f11020e6c36082ff0c3d03062808b2705061aa406381fb0592069c2a982cf05a6040408484d30d4e09640ac81f9107228b42a884d7037a0ce4139826d01820b32269c1fb059e0604131899c872f1bac269870085d307b4174836184be2ada174c6530a022c9c0f681f103ce07d40ef81a7083e1bb433886eb0b22134c3098701072a11a432387330597174c2748397137109662808b2703f60b240d386ab0cd21ac435386a902b22524516885f0aa21afc24e84d7072a11a419c86470c920ee432f886d059614ca0fdc1fb05d20d8412c898f111b21ac322436186c20ba40fd898f0efb24b44c843618a0222541b0444d8e4210d433b42e98a0207ec17480c704f22644129899a83f7069c28082c9164e0e0422688c50d4a0fbc44686ad0a92194440881fb04ee1df20fdc6a703c207c40fd48c5889a09e4356444d9116140459382e905922664226458995f21a92009c359002507160f581c48a5b12a454f44f18a5a13c229bc53514f114ce3298ae68a5f14dc2c444bf8a622312014c52f097d004e0098028860314cc180445b8a62244a122c24508b501ae1ac806a90730cc441c461f8a5a187a10fc181043d2aee12982249567097c55d43638a5a0d8a1f1c3e310bd233620f88cc81a310ec06849e384ba14724ccc6a504a2250e559822686c30ba459382c906c21132221c2dd08850d861b0892d931e094c4cc4361931e094c5448225057a191409b8a6304e6030c476832f066e0d82226c1a7083e1a9435383ef03e214e432386510c92193c32f881110da188c16986b50d6219a42a48551093a142428684e909da01ac36089ed158a24b2174c2e9050611340c088090ef911362268473101122562398894889b11cc35342e9964e0b2422682e91285267e25582ca85d3094c44782e892870a0c12988450ced20261298b1a889b113435382830efb2b5c354444d8a72193c31186511022031c0d381f105060b4c35480ff07461aec22683db145a11ae0d480c2889b154424e84d7098a143419c8369082210aa164cb27034e0a3c149829910120b2439482d18d9a1aac570811d07de250c03f855115da038456f899e8593)) (q (ReplayFast.packedGroup 6 0x1e7c0b2421988ba18440a28ad50c3907561e188488377232c34141a791f21b2a0b2c7790d1620f20aac49914b904064f5853b0f6503b60a8822a818324a433b40a7927e08aa035c5e5094101960008007034e1b0c2b986c502aa0a1c142827b0d4a1aa40dd86ac800f001435c80070e6e1bea003c00500ca1c6400386db0d7201fc51b4065800a1efc29284710a7219442e488110c8e197c2e980070db61ae419581a7083e01944c78734808b086438c4007800a1ae400386fb05060d8200ac25f0912102a003c0c7000a1efc343879b0d720cac0d3841f0a4a11c429c86470ca21924327881110da188c14188010e320a1c3e2800703e20b4c13c81010e9a07541298735018216443028045093a00542868373067a10f2022c55107b625d406140158eee1a1c24e84d7098a14242868a2906d60ee454040078ae61f0a002c00500021f840d38573000a001c37087e3050a1c7c13d8a530ea5001e00281a700021f8414385730fc5001600280010656069c1c28007002a01142b9806a8123097c43588a90c8901ae37288a90e09011600a832b000a001c1c28001034e0a0c2b983610e0900561958005000e0e140d38015008a1c1c45486e6808b09ec1428b27075e101c22280350912097c53588870d9500561438707050618843924007870a149400081a7083e11c429c86470ca219242e9865f1022172443680450a92001c035801500ca029c04885590aba14842a28547047208dc1538165051a03b42ef85db0b0e17ac049840e812314940d3800108e214e43238385008a001c20f85d30cbe194440885c900d6019440a8653002a0b7c2a480910a420e5a053c5730f01024629284710a72191c32f855b0802069c2e98385008a01ac40a8653002a0b7c00083af014d019632984710a4a05140f4818705a606340b3805f00c9001e0d38385008a152429284710a72191c32f86530c9221b43288811102a174c000841f05062004035801505be001c2ac855d0a42150c2a28239046e0a9c07681670b4601343078629081e14bc18f84b90c01001e165852508e214e432385d3002a194440888010cbe194c324886d000214842a18239046e0a9c0b3816509e618d431985910202024416980070306110a165c52508e214e432383af0cbe00042ad8401014f15cc1d187e7059612fc3e7406b800210e2022c52508e214e4323865f0ca620542e98b27092e12ec00a82df008a1b9c08e83af0f2e01ac2ae840112da0f741f680a7137501ae2928b27008a0ebc3cb84710a72191c40a865f0ca6174c00a82df083e194440885c9000201ac1bd855b11a60e5e2a18547046e0a340b385e10c4a13ca1bdc7e90c8e10041cb406b802a194c2388525028a07a40e5818d05a6157c03540458a4a11c429c8647102a197c32985d3002a0b7c142864b04f610041d78407008a1dfc25f83a30ef1011629284710a72191c2e9865f102a194c00a82df050a09ec1d784070c96100445a84bf008a1b7408e84330ffe25b2022c41f0a4a11c429c86470ba6197c3288811102a194c00a82df050a09ec1d784070c96100429d85590c921964592886d06f6103402284a509de15341538523078e29344b689c30b3d101e36a89870e8d0116323865f0ca619444088001081210342c587ab0bf216e402282d285bf149420382df136d12ee24b87410d9a0a14385827b0d6e1ca224bc52508e214e4323865f0ca6174c14387830d3a1d0420387e9075e1e5c1d188fa872f12fc58a4385870a069c00086c30ae61b1414386a50d4e09ec1428a1d0d590e1600086c3034e0b3c0c082630ae6284c3624005800a069c2b983850002094c4c786e5050629921c2c005034e00041c24005800a06fe36281bf16550cae147829305320cac35c874d15121cd2195c32b0532069c0008397087315cc39f4397851e0a4c1cb8a890e9d0e5e000832b034e0e162b986c2834f14942a982cf00aa069c35c432b872e0cac142828716420a641c2440b806a221a1cbc2930d5a06fe3628285050e06fa1c2caef12dd0cae14c86c50e820016129800486530ebc359416d84a623f20b5c237047205b40b5890a82b305641314327827224ca190c33905eb10dc00542e989d2044a173c2870d950b7622b87f685a3125c13942cb8f1600043ca42c98ba6233a138c827078909660a78a21120508d632f85d31155086613d8a048427053c510419383261f9a0fdc71903eb209436d41bf8b121aa20decaf90d5905c628b855082ab0a1448186a8829b09ec3a9414384f61b3a002c005028616fc0a64143850e0a0c0a18724829b229c37340178032005c227414393ae2aea09ac7d101361b12084c143087d00061d880008207094448340e9893604f421c40c984a221ac48e404382b208aa000c525000100163628ac1050a24e435440038f620c4a000c0010086000c2f3882b11ba14e4081839508be224c454881a8007010c00080c9000622a4002406b80be1672002c00100860014064800301d21bac03f89e08007222c00286ad03f61aac2808b270592010c0d3841f0002032433483ef11c2191c2e9865f080a233c4f389db139a1b0421686bf000607d403582d281d309dc35686ef00fe097c33d822281931a94055c0c90d9100162808b2701d2069c055855303f6010c16788a9000901ae463806a800b0fbc08e807f000a) (q (ReplayFast.packedGroup 6 0x10ca22ac0090b9d1036004840c874b00241d243a180120e8215ac009056901e6004807886cf00241b341fd801207f219ac00906690cce00483328893002440940618012018220dc00910050cae20d87c2817302e444c400b8012002a0eec44903b904ee224813a81d31124074417788920caa002c1770009114622485a2886b238c002410382060012219c8e9000910b646d8004881b11e400243a9910200120bcc179000905ce0b98004860b0c14002439b89f60012193c435000905d60ba8004862f11fc00243078902001217ac47d000905fe224817e82fb11240be42cd88921fca164c4f700090a8e2288004816710cc00240598892123202bc4490915013e224830680430d3c1a88386803f1784145401d84b6089a00dc18f002210f2004c0210012007402b802100120074166804f0d3e002400d801d003e020c057811d0c8a02cc12e828710a9007e027869f003e14ac0108009003a19541d183ad07620bd434686910cd614e41cd86470802105432f86a30c960a6433f825d109d013e0108009003a013c32a83a3075a1a34348839b082a1a8c15185770cfd013e010801d009e1a041d488b0809f01643a58695009e0c9c2388672809f013c02c83e70c9221b42a883e709e501660108009003a015e34183a71161013e00f852b00b2015c02780210036002400e853908aa0bd442b82c90d060e9c1d9868d0d02220418b82f3092d0b26027805900ae007c295853905ea215c16483270d02118c2378697085a1a52193c4550042006c18b82f316261a54234869a85eb1154010801b003a0e8c1d683af0d1a1a44340831911020dd4002845f0d350b2600f852b0a720b242c48924859b0e7c4c2401f8cf2008400e839f003d0b1e22c81b5087d007e00e801f14a20b1a164c6730a4a008400d853912ba1154492885b0d350b1e00489848547002432a80010ae61a6a0eec1dd09fd074e324886d058d001615185ab0fd20c9c3b681d3000a0f7c1f883f506721b8c141846b0e4100160e980050fae16fc1c541d3800a0bd43e040058b561fa4193876d081a1b8c14187210ae61f9c00287c1000216e2002c2c9081a0a8c2d587e9064e0014360815907621f0453383e70442154442f89330ad2135c2d688cb034a03dc166805303a621e2206c5ab0fd20c9c3b6840d0ae615a43f387eb000220b43e045ef851e08e22edc90507290b261648a488b570c9c3b685ab081a2c5a2d5c3270eda0a142d5822a85eb0eb43eb42a385ea1f5c193876d0eaa09ec15185db064e1db43e087e9000215cc3f345db8fd216e62b487ea85470c9c3b6827b0b72103404186c10fd20f9c002873d076e1e4c15185888b730c9c3b6827b0b710bd6193876d0eaa09ec3f48697076a0ecc1d686c10f261f040418a6d05ea0e32193c32704ba1b042ed87168bd7151c42045e5895a2574324886d1395176e2ed85770fd1176e193825d0d82176c37183b1106a1f022edc32705120a04390875505aa1a5c40e4461878e29c21cbc3970c9111761e98afa827709b4064813a800b24cc0028321849e2112002c3210f820ec4360800508ba1f5c473832116321f02190c76d088a1b8c58f80050aa611743eb8589060e1e4c49383a90f9900163f5876d06421f041d886c1000a094c230432192660c84128886a86431db419080830d821034371893308ba1f5c3818431020e18243ef828708e21fa429c8651102209e414187550e42232c2b9828f13421f9a190c321161a1b022dcc82d0fd10c8622e87d706420e2a22ec76d08ba094c4c785b90dc516fe041845c864f0c9c11245b9850629a22d5c2c90e411036042807f0f820ec436042c982a624ca151c7e901421a5c1d583b70b561f343c9838700160bc420685ad0eaa0a8c2b987f30b72238404482c90c8d16e62a385250fe6238448886468b5b15441398929034a15cc26d440d845e1032190c3b10f821a5c1f283d9064116ae1da83b70fae1d2c3c942c188b214ac0c785390c8e19242e9886d087a0044160816a8a5f14bc47744df89be18b2180c169060114be0428181076616ac3af876b07160e341f082e30eea10cc3b685270a5e12ec2c945ab876a0ecc35788f10ebd0bd617a877481d708ec11b80eb0129168e38f85930e4114ce299870e8b1b0eac357458987ce107c1c387f505c6280c2b486a300161f9423483e70aa212745438539086a18222c3c5390c9221b454c455d83e6062a11ac2a3046915162a38a3e8a6713144df40f981f209ba297caf310a9147e0f981e51079145e29e84a50a9913f62f7860289e7127454a406580ca1ae20dec6a9037a1a92278c8210d4913be2348af089a706ac13641af895a063a0d6c42f035e06b40eb826e8393186c0e4431f83d60c7a25fc81511a902ce00e80b289771dac38781450de112e61488a4489430eac3b34445888a29fa035c06b0ee21c3c13f8744892f24cc22c864288bb0ed43604445904204e40428b0d07d2260208bc125022e0152221c217121110e61d587ba883712a43df413d827a09cc206c82703aa0e72205ca7b0719102614287c4880f239430a4143850e050a160c21b08a50766160826d03b215921cbc86d13610e1624a833886f721ac432415984560564113436b8c76044a0a4c149087d0cae24c81d909f90c7e2368145030d0b7e52f8724859703e41e1841a82cb) (ReplayFast.packedGroup 6 0x1a4a27cc4770f6e0d5c3d7832506460c740258049008e191c32788150c4612fc34984f70bb112fe0b587b306be0d6425484690a0d11de3b08477064a0c8c18e804b0092011c25f86f708e2265c34944bf88ee0c94191831d0096012402388190d6a0edc1d5878702ca12fc12884d7089211643d344bf864a011c0258049063a0c8c0b587b3044e02141ad447782d6149423b431186ea104418280b3062111de080842792d62382211c32506460c740258049008e149429484770f6d0d6e143858e82d705ac1ad89f2880f0dcc213435b82d60d6c14a87b686b710cc22f84070ec2149c0b5835d06be0d64000879b0596002c1ad81f10dee21ac12887310532231c419435b86be0d6c1ac8842880f092c0b5c433064a0c8c18e804b0092011c1ae835902d60ecc1d683b50f0e1e6c35a88b30106163c1c5838d02160f1c1798423080e1e9a0b5c16b0ec1120e1d3879e88ef0f9c0b2447387621ad2233c95b000d10ae041842985960e2a213c3db067100161b983db000905ae1da83ad0d6a0d943cd40e78a6a05aa02fc0e700bd10962988544883f14c42f5400980a6002220ec2cb0db1106e20f857a8833107c2bf412b883e04aa1fec41f07f90fee20f83fa87f3107c1fc4417883e160220ac41f083900962158024824b0494012412982520092208c41100490f761ee802487b70f6c0124413885200921ecc3d90049049e093802486ef0ddc012437586ea00921f7c41700490fb6213802487d7106401243e9882600921f3c41500490f962128024872f0f94012439387da00921b9c3eb00490d5e2b6802486930fa4012411d823a009208fc11f00490d1e1f78024862f15e401242cb87ce0092164c57300490a562b4802484eb15c4012412182420092125c577004908661a88a60841f0ccc136413d8c4e1b5a096c81506ad02a61ad835f089501a655687c280ab10dc005402f9122002a012c12d005e283c02a802514921f22012c05500d21f54017802502be29243c74069804a1e3c02a843b1172009602a80a90faa009404181ba804b04f437f8a8f0ca2015405487d506120e4c2e48647102a174c232852707021dec34786bd00d21ce40b489b7060617cc2f6820f0b26063c0c48347004a0bba107c147028216145268b0080d304f437f8a8f01521f54324886d00d20b8c43d813f142a083a034c02f141e015450a838d00d21da2054c02f01521f6402a848305e6255a034c06900aa02144b4420f8ed201a414a8054837720dc2938a0b0b2502a6017847700d202a43a88055010a0a0436f417b872e246a054c17b0ed204f437f802f0d06054c0d28a1512a61ce43ee80a912b905ee2db806880ab00bc0bd8751123201543b4828700d101560bd875100aa1f7401782b30375015603480550aa615242bd41f9841e256a0bdc069005e05ec3b482810dbe0d2412e8a0f0a3905ee13d806880ab0d240fc86df00aa09740bd405580d21da402a827b0ea1083e232816908b507e603482870ed207e42b787dc83f300bc03482870ed2082414087510f7a0f4c09e86ff0a76083c0fc8a8e841f00bc03482870ed2082414087510f7a0f4c29d813d12b6263447081f98c9219642a6849d11421a0a0bdc9a9005d05ce10181f900c10156438802f80d21c7401782850ed100be02a87bd005e24f202ac0550dbe20840b980550dbe08640bd417390ee015441086de82a305440b98317041d086612d888282fb0cf417784fd06e505560c78432805f00bc38e80690a9209fc14488bd0ea21b7c3b489e30836254a02ac71d051201a2017c0690e3a11cc01787390a56015412e88a6805f12fc01787dd0a4a0152017c253005e092c04d882f0ff100be0178751097e119c3b4402f897e1da412980690a92227c15f816d012e055413a82cb0aca160c287851109f20b24030817d0dfe2ac4017819c82fb058c38e8069030207a40be8219112d055652e8155066e1ea225fc71d00d2144c239c2890dbd0c8642c895a852b11144b44069827a1bfc03487690fb6214c4fb852508e614e414a8739027a1bfc03487690fb627dc42980a98d0602a4323429580d21da41908682815312fc1934069852a1d4405480690e3a11dc0428868852b02a43ed80690e3a0b3c09e82950d06223c465848104c60afc1ef8816852b02a4034871d010611da054c0690e3a11dc034871d0f7a0ec435e807f0dbe1a0c44780a904f21d440d2827303aa0e743fc406980d228e2089c139001501a60348739022615520e7ca8f0865044e4c78445069101a62aa87db0a5608bc09e86ff028a07a4167829500aa13fc2e287db059e14ac09e822f052a015427f855301421bfc0a2847103d2280c51181c90ca2192431d85c910da1434089818d030e129c22080690616073c27a800f09bd13fe2568a00852b0b3c35e82630762220c3de413d90a204f20f3c1e7052a0b4a09ec13d0f9113ee22c8432827b1a0c35e83b10f7a05444108ab904a213ec09e875089f71b7c27d82790ed113ee437868289ef117c4ad44d7860a29d224bc86d152906e6199826e836b06e40da8508891b25ac42c448b81d209aa23fc08f119d11f623e847e890306940a780c288ff125443280210c8111f63b789f706ca11e61da86c288df28ec3f0446b9196002a08bc3f107be287a004c009022d0456004811488c7002449c44338012))))) (q (q (q (ReplayFast.packedGroup 6 0x15441ef83f115b6140416782cb082e172437581d5044a08ac041826283ab04fc45d81d507351576041825f12b1048e12f8035024514f61d88006824b09ec3928265132207e41328719129622a43758125091f1c9c243c3ad0529120e44a850d091e142a22ac38d05c6164a1cdc39b0ac90d764ff86ca84e31044138839c85e30bc41db8a710d510bc61db86a907660b2c1a487250d960a1c1b2870e84ab14f429f81648487142412a850683b7086c4f240f181e201820bac1db0486285207ec175060e03f212ac06d06b908a61da86a883b7076c38c825504520edc389425596221aa2114c00b03b61c6458882290d520ed416587f5070e0bc421b85510592136a121c1390ced08a6387872505ce076c38c81f9822620820edc3ad1296094c38783a3075e1c6c389819d91fa23dc04bc0970161060e18283a903060e620cdca33108d060e07d841482bf060c284412b87be0e1a092c70d0142001c4c8898f03f21c2a091c487033903f612a82b7056a11540cd40f3890608a204dc09b16221f1a04dc09702460ebc3cc809b0ab902c612181db00c21ec4092409b84a605b447b809b03b61ec2004c0090255025e04b825304920af407e8253016208940508083000e01fc0af8990816303cc04b8253016103f6129891f012e03f43e38083049203cc05840fd84a6025c1248253123e03f404b839d0abb0e8c3e94125824a02d228fc127016d119e1658550877f0d2452a402980520eac35240ab88e22842014c029015504de12f83c48053147c36888dd0c8e0a641df80a10052119c115802f0d9609dc367800b026e055c0618a6d000d119e050808308cd15564378644877f1b9c05088dd0c8e147c3688299050a1b2c2aa825f0d9200a41df84668aab02844178831000d147e12e882f0a3d151653186448a5f191c40a881e8a3f0e8c36d451d8a5e1b4228dc6c911061bea0d8c25d036114661128513909a1abc12d86a6812302444a186a4899721bc00543ff81061984357886f0d4d0fde4358642878b21ac005436f84ca087a1a6c26d04e60ac4476434b828e26ba19acaf300150cc62658726804f009c2ae42d185a222743e342d1875a0b22152c2a504a22b32152c2a5066a0b3c198854908320b4418587c6866b230419842a5854a1dca198c44905a21f1c3f888730d8e1d0c3f283310c9221b419a82cb140611a454b433590e60ed43634331872a0ed4501430b810a127a168c87312c50a9612d8acc839701fc0e5409b9246026c004834a83af251c38c41cb823a02da064c0c90e6906460a281e912e2171c479417b8ca219242e4886d14b206320b0c7370d7104b62f28a4f03d605142958469095a288c0e480df0ca2192431d85c910da1434284818d0396129c220836f06da003c27a82ef0be218ca06fc46901be14e208ac46911c2037e0e486510c9218ec2e4886d095a05140f5818d08821434033800f061605f206bc34d07fd034e12989a6815309ec3a64079865e0cdc26c4075860a24ba039c2a50259016e254852d0cba153428d817a806f02fc5708073006e0cd448a403780e600dc38c82850f8a01d406d805b01a6037a03ac053022a233408f4073806e1c6413b874d00e601c419a4073806e1c6413b874d04e601e4198833703560b4424c8a21044e08ac3d1813f0f7e24ec0b0807300ea064428c80b3035e1f0a03cc0370e3209dc3a6827303ae2c1202dc91501be0fdc5144037904a1d3413d87c5146e01fc51089a702a600dc02d8251015201e406b8a2e80b70b3c02d8563078a05c2288c4b7031d03e60b982c301f215920fac1f50e31143e29d848d891a26e20fac28703e913fe13d8719050e07d43a640318136095c09380b500620ad447e41238a521f4c4808253024513f63fa842f09f30e5c1ec8ace897f25f43e987ef06230c141cc82f50621127e1a4838a8907055c0054477880210d2016ca4b005911ce0418890858312c440540d381a62882023c0470581113e023849e885b011c28f4423808e2032073c04701cd036602380d887af011c513435f808e16721aec0470b610b9602382e486b7011c5534359808e26ca154c04705510c9602383d68647011c2c54321808e182a18ec0470bfd08ce023859082d7011c2cf404d808e01320b2c0470bf504f6023890a825b08cc227410186ee0c4a054c54903c1026603f8961009701fc4a5838107620194363804b0d8a233414a404b876201fc330814f1655012604c8454808f011c3b0816b0f660a1413d82870e2a04f43a44047864a011c025831d06460124054879b075a0c5c3d7816b075e1e1c09682750f6e04043338623097e1a4c332882b064104b62938325008e012c024831d064614a40b283050a561cc4054879b0846257c23940a986b20c94191831d0096012402380a90a4e14a429581650e620ecc3c3842d025902a61ac80a907661e1a054c35909060d6c1ac80a9025b0ed435a40a988921e9c041881907161bdc238835d025a02a21aec305016624bc3ba40a988b202a21adc359076a218c35a435982d61ecc1928323063a012c024804706ba0d7c1ac835b04ea0c5c3db87af0a76149408084fd1486199c25485a50d110d6e0b587b3064a0c8c18e804b0092011c3b084770a561cc4222835a88ef11dc3db83570f5e13f427c853889fb0c94191831d00960124023846909ee) (ReplayFast.packedGroup 6 0x14e20d8c29511a213a43e3402f810600ba051c3b5119a22743624027804e07dc0d882970a5611940b48647042e174c11d8089075a0ecc1d380a30db61b5436e839f04ba020c186884a814705a432382170ba623d414786510b92028a14bc1b1004e191c2e984b90a3906c601383ad036207dc14b856b03ee14ac0b48647102a009c10b85d30476022425c876501060a84523876b136e0bfc1cf88ac8543013c3af8301073e1d9a14bc2810f8a085413e800e842b11cc33741b183ee191c10a81690ba610143e3821711ea0d940d84215875a009a0fbc0270c8e11940b48217052e1fea04cc3b50d89009e01382170c8e174c47a8169080a02640d8813d84961fc204cc6470ba612e40b48405004e214c13a8770804f085c29586470ba605a447a84b90ca217242328027013204f414082170c8e174c11d80890ca2172413a87650da201fc08e80af06ae008c005876f03162bcc50d413d851e10140d8828103ed0266013852b045e150432382e1042e174c47a81690476101432786230c9221b432885c904ca026436381b10f8e2a6c1a483170fde04f43f287f512f502663238169042e174c11d84b9013209d435740998112023c13a876707ce0e72013c52b045e150432382170ba623d41508169080a0a7c25c86490cb219440c08281042a0d2c257827f004e09d413186d10132089a013c1d509c617240b484650a561b1c01388850d410d2e1a581b1062e1fba1a5c27506ae1dba10ac21504ea14ac0ea82170c8e174c25c822f11ea0a842a082e1042a0284324865902d208ec1ab876f09c612bc291837d06fe16bc18e42158502191c10b85d311ea0a3c0b484050ca2172423281b103ef028c37441b1852222da0a0ca0b10f5028e4f181b1027e27d200cc34b1606006418185f3149a161411d8141014606220eac4650a5614bc29c412588ca14dc40a821481ab21842ba856b0d861b1c1b5830900ca1abc092818301a90496179818309ae049206ac4690d560354511882906c5035623482f30d560e9c29882cf0cd21ac443384e90a62191c32788150cbe188c53987fd03aa0c0c06a85f70bea174422785070a120dc40fb413b857e04ea0c1c2f3119a060c35f87b506d5060e0c18551069e1abc1c9849d037e219c1b6800f06ba1a9c23883cc83070db4007835d0d4e0d3c1b586af07be0bcc2b586c70aea1b0c0e281830ff50e4e2ba86c286db0d3c1b686ae86d70dac3594391895a264a1b6c24f13390dae1d982f286bb0d3c357818107fe281a1a7c34f04f20d3c03286c70d5a0afc141835988d6003a1a7c2f30d4a11141d686b885e70a5412586c70393019435741bf8a4e26b20b2c1c906d505660ac800e80cb06fc032816505c60e1c3c484370cc1059603281bf069e06fc4d680650a4a05941d983870d660bcc35f84590b0d05960df816505921b0a1a7c0550f110cee447800e85e30a1c278416582ca06fa177c85f001d05962808553059e105c4d684490d7e117c03282ef03da003c0b282e685df119c24e845f0b350b9e165846714ee12742628339087a0b8c09542c78992003a155c3e3001d07961d886be827b05a4236834b004e12a450c813d03ca13ac28442978a6a253a114c4b10a1108563238a228413198c333886d0c4606dc2844199833210f20a5c209001d04ce099814a83f302240fc42118b4e0e1a0fcc28f155d079e1db86d483b30ed412541058d8a1ae408286a483ab100c2ab41b7836e0b1a0e8c7070d4e1b2445986fa839b1b0c36285670d8d066e0e881cc82eb0d1c42f416590da00f2092c3a70d7504161fa89fe81ab13a418185f70bea0354464850900da0db411982ab06b1035625184b3042a155c0b2403d8c922382007c0d50e3200f438d800f0e1e0eac1b286a881ab24dc01ec0d5075a00f438c40d5801e1c3c18b872304ea1c9c0ba870b0a561134274845f01aa0bfc22588150c8e238206ac44d0732003c38783170e46117c13a872704961c9429d8401084e274a060c37700660c6201ec00f0e1e0d94114400f801e2bf4092870d059e041438c83af0762252c1d183ad01321c4c003871b023a1c9c1f381d9007a0b0c1b387b10f5a0ddc12f802506ae08441ee839300f62b6c06a80c0807b049438682cf020a2bf438c83b1000e1c9c1d1871b075a0f9c0ec894b001e047404c8ae10aca09b424c890f15b617f41c9803c820b07e4007c00f05ce1c92016c52b020a0a5c2f4400f801e00b4000848e805b1c8c007838107622bf400385670e4d003e38c800f010608ac1c5838d14da04fc1f88adb03360b8c0ba870b0a560bcc22880b2801f003c39182290591003e57e871903aa153c1cd850109b60d3c1ae871903aa153c1cd82f10a02136c1a7833b093a05d4385871f072a192443686510b2e204423487110722079c00786eb06c21aa4177810d087e10f409f8011005a08ac03e800b014a04bc09e42ef82ea1c2c14c872702d70ed414a400f82ea1c2c38f83950ca220440f385010e3207541cd84db06760bc424e864f0c46192443685c908d219d40f882d305320a5c393829511b205ac2f6843d05de051c007818c8723041c1c886a8873712540eac1750e161c7c1ca86511022208c36585510596042c0ea82d303e20e6c37541d58aa20b2c0ea839b86c208a20eac1250e1a05d4385871f072a19444118899051e)) (q (ReplayFast.packedGroup 6 0x21b42198459161e10fc364813f045a237a023c0310da20a1414a86e68063039436783ff01ca1b3c04a80630d9a0d2c36486d100621b9c46e86470cbe1a9404884330a760a6c22486e1008e12d425285d70ca2204429386d30cda27bc2ad840112a21b741ce8241034d039601883930dcd024637480310dce112436884330142018c366848b0285018e01886e708921b8402384a90dca12742eb86d1045e09ec13186cf01ae03e400540478bae1b4401886e708921b8421986d30cda063c13d813f0d9e0244352800b025e069407286e904d60ac43668263051e0d9c0c08063008d039600686db00621b9c22486e108662374324865908b221b421e82e30a760842018c0e511ba045c0bb8030822f0394006841d0aa103961da86a5012b003436d84490dc210cc2938083012204fc22a4091801a292436d4031852a003436d864910da1124370843308b2105c173402b88d22c72006c433001a0ec404886a4801b00c436883b10d4a0e0400686cd00561a94129813b044a1ba43228157000d00ae3be86d0801b00c436886c911ba19442e488110c8e197c40a85d3022e1b9c369866d0972067447a8521001a07c40f481e303de1b942b3828d0dd217741ad82c8801b05a4232800d031623d452685a90b32086c55783b105a6157c072802b060202520cec0310da2045c3738299090e1ba2048c25f0121045e1d682fb089600c436883b10d4a015c3668285033a045c40386c8833b2374323865f08020f9c52086e8822f0754270846511ba191c40a85d30a4e01cc14782990aca1ba202bc253033900c6227803080930a2c2f1831c806300c42a286e08063045c373845f08a20eb4018844d07460ebc36e86d5024e0c5c37281c500ae1b24147892b00920b6a02bc4590a7613a410489b88063113422881170dce117c29d85450dc20eb409383170dca0e8c1d786dd0daa00c4366823b0d9209f40e18ab500ae0a3c0b182dd0706195a228c1170dce118c37284b108a1118e1d6831688bf1ba41d6827488a312a451a86e0889f0974226c3b10d49112e1d786d4888b08841c644378676215200cc3b500310abe131836c80330a9438482c90fe2073c324886d00320abc05587e4855f1be405084fd12f9006600c82c90fe1006621b80190e86203c50a40198c7e14ac1528709039e191c2e98437029619442e488150df21e14050850102a60abc27c83ab076e25f425f87f508ca05a43f28019136d10de3b988c106161be2213c0d10e09100e0fc8ae510a90ffe147835887db07e432141e583ca1efa170c7f100160b8446043e3836618fa1e6c1f900150e96041866087430e5c19c439b834a002a1c9c27b157d0dfe0d280c2805f054c005400f805e003a10ac215001d0cd619a800e85cf0b9c007417582ea003a12cc259001d010e021800e86fb2b7400742138426003a1bdca77001d034e069800e86e311cc00741b38902003a034c1b300d105ce0b9800e86db118c00741ad836606b20b8c171001d01ae0d9806a86d706cc25d435d95a6003a00ac015001d0d4e3d0800e869f20e4007434b95ae003a0a7c14f001d0c3647f800e85c32bcc00742bb8c32003a158c8cb001d0abe26a800e848b091400742a18366286a13ec98b001d082e1d2800e840f0d4c00742058742003a101c64d001d07f60fe800e84030aec00741f99122003a0adc15b001d00ee01d800e8397082c00741a98352003a0e3c4c5001d06960d2800e838708040074197838e003a01fc03f001d06260e1800e82f7133c0074177899a003a0a9c153001d0406101800e81af081400740b5840e003a04bc7c301a21c1414b86c302ee1fb41d683af07461e543e780970e7e14ac0cb81010ede097409380b504ea256c3f787e10c5614ec470817b01ae1d5a0bdc8e10c8e174c14088cf0dca022459140d78c8e197c182812704ba035c16d839903be0fb40bd40d7824e097414782af06660ac42ad87b106ee10040e580d7004902d6093825d01a21c14232816904ea1fbc47086470ca2174c2e481870312077c01182db03f202d2080c2970d861f0c0bb83ad075e1e541d187cf012e1cfc29580d10e0a2c9c3f783e702020a3c13e8465151e191c2e9881500e723d40398aae84fb1f0c0bb83ad075e1e541d187cf164e1fbc1f3843482030f9c21a80d10e0a25340ea40d7860a01d406b8100812f094c0b6803111ee025c3b741a3804e256a0cbc13f032e23ac3b74197832e1b9414387ec832f04fc18a4193801e09744d5417788de10ec3e183ad0f86092c501853d0edd03460c980d1032e1b0a08bc3ad0495034606887ed03461b9415082870edd03e6450800e81a3219421880d104fa0b841bd81a30dca1fbc08b828f10ca04bc1b380630ac2094439f81810f021a643f08283001e011c07c849d1141045e13e83b10f8609b40bb85510936045a0bbc0d104fa1fbc136817711ae130407442e18fde15ac3b740d18aa60dec2a481a30dca0b8416783b10f86094420b84670506003c06889fb059a2bac324886d05cd0b863b783b513ed0a8612d837a84fb0a8412d875703461b9413e8ab685431dbc0d186e504f21d5a14bc3b10f85068e0cb86c307621f0c04283b5093d065e12f837a832b068c0074057832a065c01a805683830704007423b89d207520fbc54312c903ce041825d01e5009e232852b004e) (q (ReplayFast.packedGroup 6 0x1f1400280850f7e001c23480a1012e23341644085800a1f1404284c709ee025a042c7c500261bec051874d0aa21cdc46680c2800b004c37d80050e6e2332002c7c50a4a0b2404b85390c9e188c286850b093a13a4002407d82ba0bbc12c834f080d004e3e28525010a14e4327862302c605d446880130a1a142c24e81b1000b00142a840138f8a11243df817511a2045401787c501461d3404284490f7e001c29285390ca216d4324886d0c9e188c0b1817511a2045405c85c90b2e20440508181059e0894115826300fa084c00481070bd2277c147829d0026093205cc5250956143419f8343021a04fc115807d0426002408385e90172033a0bac449076a001a0b1c7c50892001c0f88474821b0cf41a084408187101c1ed8347018606ac32a40a384ee028c03280070e6e034c37d81a30e69028e13b827900120b3c13282930a8e1f1429285530d0e058c37d834b0e6a05d43df80a3052e105c24683950c8e194432485d30cbe20440468443080a27744f3810d0466013430985c3081e05bc1de821c8147028405182c882eb0aac4d288a282c7060405087c50e9a0a4c2928553059e09e413b800903de14040f8841702c605d40f087bf01fe17a20f7c4750f89079e04b82c903ea1f120f1c357003107661f3801883ab0b3421941cf84c20fda0e2c24b0ed5069e1d687be833b0c5400440e181c200220c5c411004902162328432809f0f840044021876a1e74042802107b20ce405983b5010a02843c6804f031503961a480e4810b18c441f802105f21e72010c08500421d7a042c79d076a0e5c19781d900160e2c04280090f2e0a24140837f0e8d00861da879d072e06743cb80210aa106761da879d072e0e2c04280e483370f641d0418b87ca0e620bcc30b00110596144833a82c70d1c1a48a2a82af0ec421c40f1848e09240bc80f082ab14f4490414f8ed614f43df414388b21194380413d83d20a843b7413b8a3a1bc2000c72b0e6a000439f41218cb210ec4bc854d078e109c2348496823b0e3c11582e3027e13ba079c38b01df021400440bb842e103c30685b3064202ec248826681bb208400440ab8df61bd41db86a701e622e204dc11d001102460cd80ef0485020652a800880c70204004405992e6256a025c14f001100a61df8008803328f400c802912f900c60838008805300643cc83af005200643cc87c701060ecc214402980521dcc02586c7013600c43a1404b803225ea018c2a50e121fc40e786490fca11c40148773151a08bc01887c700c60aba018c019126100a615287090fe2073c32487e508e200a45468058805325f400cc7e50062012c152870900521b1c00c8090805302ac3e38031005102ae1d687e500621dcc025813d054a1c240a28471096e24140e74091801a1fba025c773009601640ec86c68097012c02c89630f8d019e09080088097012c3f8863f054a1c240e7864910da11c41b886c700321fbc2548a9480970f1c3f8804b15360d340d2863e80970a9438481cf0c921964317875b0a82012c00c86c700b30974198404b958e1fba018c2a50e121f9423882cf01221f1c1d886c70062019c327862301561fbc0f880590012012c06e87f104f60cb206ec7ef06a613742a8849d038e105c2868acf023a0da406e83c3004901663f280910f8e0eb401887e501221f1c1d886c7054a1c2405587ef00ce0a1c0f882790fe20cc43ad864f0c4611c408b82fd0276154424e850d06d20f34056831b06260164151413b87b60f8a08bc37306f502ae05587f104f61d6c31780e5850e0022055c2d102ee154400482790eb6002c1bf81a512ed019e15283b10d8e026c3a188bf0e1100c63f282a50e1207a40a280910f8e0ec4363809b0e860c242388aeb0ca2192432785c910da2a34311818711e606343f8816700ce00c43f7406788e2129c0a283b1095a0594220806709ea0bb426f4091854a1c2403186c700321fbc006809105c1025614383350011024603186c700320a9438482cf08e2105c165855106f612740e38acf0256002c1718327150e2a3a031c2a50e1211c404d8743144619244368083008f2924113813f137a1112018c2d105060022014c3650ee500360a284ad02a9002600480290dd2025436482750012112437080310dca003402386cd025a018a023c0290dd200c437284490dc2237432885c90012093c15c8163063e175a014c009008e175c12786cd00521b7422486e1012a1b2401886e511ba191c40a836304ba1a9426b81e6808f112437080310dca12b423488dd0c9221b404a89950d9100c601880950d9100c6004804705aa00c2023c0ab0bad00c6023843300621ba436680290dba112437088dd0c8e20544db82ff01ca0244413839e8123024413786ce81cb097400440478156011c00440ab91ba192443684490dc2039404a80ab0d91024604880e5801215d437340958aaa0022048c0310dd2149446e8647001209fc2eb824f0d9a00a411a86dc80c7175c12e88de808f093c2eb40318ade002636884490dc2011c374803111ba0a14373800908661164327862305d20b24372400991be112437084330da200c400683b30daa1b6c0238527010600243648191161a1b32004c08304be157401a8a910011011e36884490dc200c414286e7008e12b42b386e4808f003436d84490dc200c402388dd0c92) (ReplayFast.packedGroup 6 0x3fc089822a8097036c1828020800f001c025814c81db034c075404b8c86001c143804a800f1f8c00a80a90fc2041c00381e50c860cec129825f0e761c0444a852b03e214e4328881104f21d4c158828f008a03b41694007879a1f8c00a8083000e1afa083c3cd01ff01fc07781e481db042c08786bf00fe0fb2040c081060503ae05e826e810317cc2fb8a4d0b5e03aa03dc0190ba90196141805380fe088a021c1310101005600a800500a6020c0214053908e0012021c02100c9005600a804300a5017e098807a8087017c09b804280bf0014076805f059603a4041800b00ca21ac128828302e209c41d587ca81db03bc074c0ed0015017e29282c901a211a429c864910da0b2c279846680a70054292805f00a60b240748af50a7211a421340e9800a119c24e82cb00be1924436800b070e0b8c19381430879014e00a8053008501ee2a881770245017e029804300be193c3118701000a0b24233862b0fc212740f8850909d210ca02fc05300ca0ed402f4069828610ca02fc7010a4a0b24315853880a7017c0298005010629b4167828302620e242a88775097a048a02fc42b0009014e0078004802b149400287e302de005438385390c8e194440885c900a61e5c034807b00bd037e588874080f70854041828301f62c343a083a7032201ec3e8405f8142197c2e9869d0702149410a81e9028a037c0c681870fda053c12987410532059c14182d30abe017a038c283042901a602987970a4a05bc00a85390c9221b432888110e0e1f8c00282cf0d8a0ed408387ed01fe0dd43e8831102f209e41418759055e080403480e900c207f415d827300e206ec0058875031606ca083c381022a07c40bc810704f20b4c3ac828f05bd03fe1d586c4810b2764115405380a60edc36240538612014a02fc05f06bd014e45c800480a3060458583c4802b00541e2825f01090056292816f0a7219244368651102206043f18005078a097c585829900a20b4c0ef8015084e07b40b0800b01de09e43ac80f900f206ca00ac1df002a10ca028c6c501fe043c0bc4015859e06dc00a834b02c2002c07782790eb203e4101817b0082014c0288b09056105be27d87e282c32ba4167815881ff03fc083855d0d89053e164882f13aa0012042c0210d8901d60b081e3093a0f1c16483d9029205bc18b851500fa1dc40b5853b0a9a0ebc1d1865d0ebe1d9c415807511c21164232814f010a1bc20bac79d065105be0028283058d05ae1d881c882c711c421f416186a20e12063c0c701ba0fe203dc3a900f610d20aec76f05921dc2084c30501b503de0d4833706ba09b407b823081f7013c1c5407b81f60422019c03306ee00ec03d40db83b20e62063c0c707f9010606380408013036c004411f823e00220adc347001105261ee8008807700ec004411b82360022098c3f5001101fe03f8008807f00fc004412f87e6002205fc0bf001102f605e80088247154c20b41178aa6106a088c553083104362a9857c8213154c20a401987d6006206cc2750031034e1618018819f0b1400c40c985660062061c563003102e615f8018816315bc00c40a98ace0062051c56b003101ce29a807280bf14c402f409d88da0e42043c23f016102160ae812280430edc01040058a7a001203ec0050ec901b61f4801880d302741f7839c80b30fc41bd404d800a0ec400982f2808b0a5400c4031830211a40978327154a006c229402d809a0062009c3ad000b11240098097005a001400c82850ace1f12009c02d081200c437d801302c100c601687bf000a00640968735050a1f1414a88cd0506263c004402d8f7e00c4034806d012e01640048045107600b2026c195114900b637d81f10d72001400c86870e9a0a544c787350a56009c1ca8291005a191c32785e90ba6188c088829f009a18cc210848280b301a437d806d012e1efc01886b9154201f4002801903e2034c14a8735021614ac02c85e880db001400c808500da0022042c0050032159c022c0450f8901f613c874c80db159c550406980621ae412f8a8a806313fc0184059851e075a01bc85d001100c63e28013800a001e0b58018800b001c1428004800f0b3c00285490aa615f4280841903ce02a2002c7c5010a0b2404b806d0f7e00142f3882b00b100163e280a30e9a01b43df82cf00261bec04280c31392154426883390e6e019400382c9000a01a41698037006101b63e280130df61cdc0328007010a0b24167800500d2025c29287770d0e11a425685e90a72191c324864f0ba621b4311872f0a120ba412884ed0e6a03641eb85c100da04240b7406d846e052452640058f8a02141648097000a004c37d80a30e9a14943438087001202e4003873706962ad4032873500fa0d3c08387bf145217a42348395077201b428185050c8e19242e9865f10da15640fb8521046e08e421f843d011604c400882e502f902e63e28085022d021e051885c806f028c3a680370f89021600986fb0e6e010e1da8064800f004c37d828f05320322002c7c5059e0014042800701720014042800701461d3400986fb0086084c04340b980d20ed416440858f8a077c00986fb01461d342a982cf010a14040f6841700f902160ae822504a208ac04b88d1098e256c2188485141210bc5108219088e09a41fd81dd12ee0f0417b8ad102fe06b4187815a800b)))) (q (q (ReplayFast.packedGroup 6 0x20c3768a230c9221b4023400f801a0144378400d80060ed4022800f05060174003800f0a920034039813114e20732039c0a9012d003e02e807300fa003c0c182ae80e70e04028804580061abc039804500fa020c03b807984a622ba03bc05d000e1cac09689f080e71abc001802d00da1cac038c083071a0b8c505800708e216f4511406d84a610da035c07f131101961d6804300f9017602e8061876a000a02ec007009e017438386a7010608ac09f80610a2210ca030c083014d0176030804f00060194362808300ba094c03b8af680bb01c400384710e82288c324886d0106003c0a28191070202cc02e8a8280cb0184027800700ca11c40df85390c922a3404a406580c2013c142800e80c3013c00187710d5e01841298083115d0186378800708e21cac5118649151a020c20140518026000a027c07d008b0eb4001403382d226dc0ed8080805b0eb403e400381b20114001803300a20184016404986960122019c02d009e0a0c0bc8032809f00b40278065045e0284019800303c6012455a82790eb2002c1ac81a50366034c03c817303110196016804f00660a14143822f01420122027c02d009e1b14030c03300af0a1c0bc404f8066000c12f808308f60e2c20980b6809303bc0ac4033808a00b403e803300920ec4142809c809300cc01680030092097c55580648097026c03f895880930a140164033809200b4001807d07620274143827b02ea00cc356404986c2000a01cc287100d00ce024811f020200ca016c039009600b400180ef100a08aa025c04505121dc201cc06b0072000c55a802d000e015c357804f08d2018429c897300950186254875d0cfa191c32485d310da0a043a2834b10aa1cac01882b10a56086c04585ee80af000c0c0803f909a29f201cc003156a0374016c07d00062acc4b0401980fe21341114003800600e4001802d0de1000e00c80030506015c01f80030032011403089e880af0064001805705060aba030c0b906b1015e02b842b000e015c01f806103c61fb2030c0610856037a030c083072a1924436838b071a066c17181410165015e001807d0762015c00c82870139015e003807d0006006402281e3012e0a1c03081d900ae0514256818f086a2ca202bc00700c2025c143846d00f6015c03687410c8e174c40a82790eb20b7c0ec828f00e501ee1438b2880c30a1c58a403f800600b61438018800701ac003847100061abc1d8807d03c61dbc254802d078e16343b381d9070e0b8c1db875f007e10d2016c019000600b2025c52900961d9a016c00700b60dac09f828110aa08943a281a504c602e413640038006020c0f1876f08c2001c505805a80470a043a24003800e006403e83d303c61dbc02d84a9075e0dac3af83a30ece000c1b48377004612a41e984710eba19f451182810c92193c3a2886d0cb2188c016843d0a9a145c286806105d614fc071842c80071d7c3b3800300471cac12988f702da033c04340038ece1d7c1e984710eba288c14086470c921d1440a886d0cb200b421e854d05c60bac12a85f5060626dc182807b000500660118019010a0a1404e83b1004902be1d8807c810b006401180850049027617986c4810b0e041d882f3145609ec0de4023803225840124019803200e40f18045010a006404d87710fda01fc011802900f9008e00384ad028a008c0b140858032011403f808480db0e541d1874100ae1f42011c1f108e2028430e886d0b9219240c683950746008c3a08135015d01ae022877080730114383401980720a1400c802582f201f200cc007070200640f1809712f2009403f806b0dda094c57f406b88d2176a00cc1e3000e0e0401c809b0032025a01fca8712e5006603f8019004b04fc0ce4019895207c4238818f00b614b41e3863b01c209ec286803b007e0da4012801900da018401680b315b1012601680ed00c100e6378804906d6078c00384b70a92026c3b7813d00b614b41e3863b0b9a01fc035809d06d2038401280390186067a024c6f10092013e0f1876e809305e403e8007075e11c4254807f009e1cac511864910da286411e86470a561d7433e804907920f442a580bf024a076c2718422817f1d7c084887c809f094c342822280931964436843d0a9a145c175853f0a820122004c0e10012013c062406f8076038400480bf07f20e6c103406982360b6c075820a800f01a43f1806f000e0712037c0070ed60eb41da87bf06ca1afa034c0f300de01a435f8643000e1dac12e816480df001c3b580690d7e049c12e807f016e001c3b580690d7e049c12e810705b6040c0e787010c5601fc111813f0fc2008c037873b144619442e4818d03d60fb2037c127056a0ab4037800901c2052407a4107820601a435f80070ed6073c380862b00fe077c0838023021616543278a23161a1cea085c0070ed609745128222820f01fc12e851e8207001c3b580f3062d036e12e80da81e7001c3b580690d7e097441781a681b701fc1134069800e1dac06d825b00d2001c3b580db05aa03ca039c073086903ce07980070ed60ed418b40f3876a036c003876b05b2152406c83b10f7e03cc0bc83cd0442190c08182810ea5040e07c81a509a607041aa84d881e70ec43df87e105820f1c14480f281ff03bc50340fd81fa040a05ec1b9017a018206dc2250272190a003c0070506) (ReplayFast.packedGroup 6 0x6c0068021006a0c5c00384710006238432385d30e7e21943ab89c1064d00d618b82cf10ca11f40d280f9016a083a010c24f062e2992009c0130042006a016c00708e2000c274818f02be2a8a010c007095211c400188e10c9221b40cc880a8027004c04e80210036000c4ae86470ba60034016824b0e8208ec02388cf0eb22764337822505aa0ac2016ca150496276200dc003000e006c01680350de20054254846911c2202c3248287078e21b402a40358036000c016824b0e0e14ec003850108d2048401e402d805a006c01c803480470a1c0114039800614042a4810c806b006c0038469000600b400680150ee20b2c2a8849d0a66238401c812a805b00341be402180420272014c433004b001c001852510ce193c31186470cbe205423484a90a760034274850f0122274a00dc01b004a007402b86f0804b206400d8003003a109c0e480250052015c250402980ae000c003831108b22384324886d001a035c0bc82810e8a215407c849d00ea2a52012c003003a00840e4401d862e109a00dc02d084d003e21383ad0df61ee403e8261001a052c244803502310036003800d00061794014801d001e0c241d780aa801f006c00e800f076601c200dc00f003a00a41db83af05121ae444d801a803b0094039801c804b0144014800f076a0a24022401d80a200a45188003001a14040ea800f00b2096c02d878b0d720074144827f11c21d34323865f00ce14940ab80650049007602d825b00060034280800f00b214ec00e865f051209fc4dc80670e9a0196147806480b7000c0068501001e01640ba825b001e0a2413f806700b601da032c06505b501de183806704b60ec44b386ad060a019416d80c10665019610681ff0179016e001800f0a76003428081d5000e12b4274801d0cbe26e414782db03be08a452d863907062b22028c02900a2003a02cc549022d00a602d805900520194039c00f00e30a240bc40658006018605781c88053016c02c800f00c20a24014406180b6000c0028ab280b7003c14286f080b3000c027800f050a2aca007c007001a000c2f28059007e0164007824a80b3000c00a8771001e003428081d50a4a001c25685390c9221b402c807d05962a5202cc059001e005a02cc003002a012e55986f0801f003c003800d0bca000a007c00f00060034018c501022d003e0258031001d012e0508003002a10cc025813f0a31003e0018015001e1bc2025c00d035e001a012c4770c950076003800d08ae000c27486170c6e06d4554400d801a0a2400e802502f2025a012c01d062e0034144801d004a0ec400e831700060724219800d000e12dc025828506d6063a025c04b00b222e403e405980060e040aa404b84be003400e82890095003600e8003002a0574006801d005b000c00a831702b9007600e8479003a00b4142876f00a30a2406d402d803a11e400e8003002a00b43b7401d803a0a241da805100b60eb42ba83650f89014602883ad0006005403e81c90de2020c03880790e5501462658003002a2acc0e4401d876a01641d6800700a212dc001852500ba007403080db0d4e11c457a864910da102a030c3ad00b2036c35c401d803a017603f80ef0d7101661d6805100fa03bc0748285027501461da805100b2016e2ba86c480b3036c028c003002a1dc403281c8809f0ed40e4401787620272009c317001b092c3f6400380060ed40068017000e004c001804f00b2014405886c3119a0f3c02d8281027e1ab411580c905620e92028c0b100a209741e789a300b5016600b800d059e144c1b6405581de0472027c055009e001c00985490006016446680ef071603ec1e3812f018e04fc02d405980060eb40068017000e004c12e8053027e054c02d83c714e2195202ac017001a02c4028c1930d85013e0018017001a0eb4026c04d0d4e1ae4077830c809b24fc00d401380060ed400b8013001a1b14024c25d160d011e044808f07521f4200bc4330006001c00b8013008e05142888098808f004c00b8003008e0a2404c40478006003400b83b5008b1a9c1d686b901de2af4486403f8e0e096c5614031876a035200dc2cf0031005e0038031095a006c00b80130e0e0a2400b8003001a09741d6851a80630034058802d86ca025a00dc145031d005e265800c8027028c006c00d0089003e1da80130d5d00360068283001d00360068003002e23341da8abd09e1005e001800d00272064016400f801a003c00980a901a1004e006800300260d841a58982802701140018047001e003413c803f0026016402a833907be154424e8a93000e11a41ca864f0c46000c46c864910da18041ef8647102a174c295822f08660ffc1ac8017003626d4061800b013e00c41ce821b01ce08e404986ba807f00fc0094047801a011c05083b1009201f2023c00f008a1524003843308ae011c1ca864910da01341c081310aa2295c0824047800e115c007804f072a192443681310aa2071c24e8059000e018c3b1404580060ed43578ab3001900e65428648801f000c1da800d0072003c362803f956a2922007c0030026003a01cc00f0006003401c8013156a0bc2007c003001a01840c086af075a01f455a803e801b000c1da800d0de201742a48003001e01141c0828303a1011600986f0801f003402e800f0152109a007c00d000e1a9c234800f1012)) (q (ReplayFast.packedGroup 5 0x400980110006002c002800d00d5004e001816b0023002c0108013000614ec003801108e223843248659164a193c311886d10560004033800b000a12a4405860114320f1c1e4801700320dba00dc07f01c200ec206401980060004008800708e2004c4708649095221b4405825d00a604fc1c184ee802f003400f800d0006172c19184e50926139c0d040138026005a008c00300220004006800b000a1bc4403816a8023007400680010006002c0028011127e0062008c0030016001400d800708d212a44708649002200ac1d886a70cd21acc01280fc8023000c0058005003614ec2928007001a000423484a911c2191c40583c907a2192443680110516180432f84c30ba6008c12d85130dda11fc04688cf083e109404580ba8047000c29d8007001a11a425488e10c8e0f241e8864910da0044145826500462b8a008c0070c02003400185df0bc216ec19189d1087a13942d080110265008e00384690006238432484a9001a00ac1d886a70cd21ab435981c3156a009422d83071269006e125803e8003006c005800104961f1418b87c3005e008c12e89a30069008e00d800b0002092c3e283170f86000c2928007065600bc2388af50c9221b450c864f0c46191c40a802d1016032c1e583d5078e033400687770d0e1ae40ab80230e6a093c01980388047000c292800715ea19442cb864f0c46191c32f85d308e200d40a3802301162c0c0c280a4805f006c0058001001a0df437d401b8002002c00d8021862e025a00dc02f000e006c23880208073091409480f080670ab416b821e8037006c00080330039006e000824b0e0e0034000830d0036002c50b4033800e11a4010402f802e006e000800b062e025c0ea80210002004e006824b0091000600980030016001402580130016000c002800d003614040368001000608ec3d240238006001c211858503ee273c0f982a88043000c22e80068037001c23880130142000c00580050cfa1d7403e8525001a025c0ae85390a76191c324886d054e0a043a283af07461d7c3b3837500361cac01082f5060a100c18c802f015a0892010c8150ba600ca00dc25302da23dc15e80868027000c030800b82f200e4009800d00160f641cb80e50502271c07b8744801700e4143801b002600e40018525000e2bd4324886d007a11c43b78023001a0e2c1b682210016001c01081a5070e0b8c21e849d01f2065c0e58040807b001c00d80390952000c4ae86470c9e2054311802d086500e60098003002a1dc4165815d003621544ae86470c9e20543118551064e1274016401386ca004a01ac00708e2000c0e988e080430cbc0d940138026) (q (ReplayFast.packedGroup 4 0x4c0018007001a003c23882811016127400586c30d5a052c002400f801200041e78013001a109c1da86a7061a05441d240098022002403e8001001a000c02f80090006044400040098012002e1da80008013003c004800b030500260078011001203fc35c4009801e003400080030236095c102801700c6002200bc00d001e046c12b80030022000408b814b05b60ad401d83790f71003e219800d0022000c00780170d5615d4361823b0099005e0078043002d003e0068011009a003c3558433001a009c0de400f8866003c031800d059e100a007c00d0022000400186b90e6a046c007823b004e1f0c3a6814b00ba0974034806f0665002608b814b05b60ad415b803b0011005e008800d00ba07e432a40138006001c2348afa801f00040018031001d00461d68000801701fc503400581f21982000c001001600440068037002e001c00284710002002c008807d00ce1ddc006800300261f1447086470c92193c40a865f10da188c12e83170042014c195813f101600b44e883c7068a006c19287350776107a00bc0010016004400681fb000e001423880010016004403e8067000600643e2821f078e005c405401980fa019c0ad821e800b002c00880130f8a01f43438003000a0c5c01487c2802f0c5c195401380160044125807c8023) (ReplayFast.packedGroup 2 0x89200040018009050e0052000c0050002004403e800d04ba2a2a002c00101060034201400180060004027800500160352002c00101320004001804f000223340048001079e004c0018007001a001422c82811016127400586c30d5a052c07c83a5037500160048001079e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h66 h73 h90 h113 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1219,Z2382,Z3689⟩,⟨Z479,(R u30 Z1510 30),Z2683,Z3916⟩,⟨Z761,Z1773,Z2859,Z3993⟩,⟨Z970,Z2117,(R u128 (R Z3315 u124 124) 128),Z4095⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u90 Z1328 90),(R u44 Z2453 44),Z3787⟩,⟨Z546,Z1565,Z2755,Z3937⟩,⟨Z800,(R u37 Z1875 37),(R u57 Z2925 57),Z4012⟩,⟨(R Z1044 u5 5),(R (R Z2222 u105 105) u123 123),Z3385,Z4117⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1373,(R Z2564 u49 49),Z3833⟩,⟨Z641,Z1594,Z2784,Z3955⟩,⟨Z868,(R u37 Z1908 37),(R u57 Z3112 57),Z4048⟩,⟨(R Z1123 u94 94),(R u101 Z2311 101),Z3501,Z4135⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1437,Z2654,Z3881⟩,⟨(R Z704 u94 94),(R u37 (R u1 Z1677 1) 37),Z2806,Z3974⟩,⟨(R Z913 u66 66),(R u101 (R u71 Z1988 71) 101),(R u128 Z3246 128),Z4068⟩,⟨Z1183,Z2362,Z3602,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1223,Z2394,Z3746⟩,⟨Z493,(R u30 Z1520 30),Z2692,Z3922⟩,⟨Z772,Z1818,(R Z2881 u64 64),Z3998⟩,⟨(R Z994 u28 28),(R (R Z2165 u105 105) u108 108),Z3322,Z4104⟩⟩,⟨⟨Z161,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u128 Z2477 128),Z3816⟩,⟨Z575,Z1571,Z2764,Z3941⟩,⟨Z804,(R u37 Z1885 37),(R u60 (R u57 Z3002 57) 60),Z4034⟩,⟨Z1058,(R u60 (R u44 Z2231 44) 60),Z3424,Z4121⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z1390 u89 89) u123 123),Z2594,Z3859⟩,⟨(R u30 Z664 30),Z1601,Z2792,Z3960⟩,⟨Z883,(R u37 Z1913 37),Z3158,Z4054⟩,⟨(R Z1128 u94 94),Z2335,Z3515,Z4140⟩⟩,⟨⟨(R u7 Z341 7),Z1487,(R u60 Z2658 60),Z3895⟩,⟨(R u7 Z714 7),Z1728,Z2811,Z3979⟩,⟨Z926,Z2011,(R u128 Z3293 128),Z4072⟩,⟨Z1193,Z2368,Z3619,Z4160⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1230,Z2409,Z3756⟩,⟨Z505,Z1554,(R u37 Z2716 37),Z3926⟩,⟨Z778,(R Z1865 u108 108),(R u128 Z2894 128),Z4003⟩,⟨Z1011,(R (R Z2169 u108 108) u122 122),Z3328,Z4108⟩⟩,⟨⟨Z185,Z1352,(R u121 (R u113 Z2523 113) 121),Z3823⟩,⟨(R Z595 u108 108),Z1582,Z2768,Z3946⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),(R u57 Z3012 57),Z4039⟩,⟨(R Z1075 u69 69),(R u60 (R u44 Z2239 44) 60),Z3439,Z4125⟩⟩,⟨⟨(R u71 Z320 71),(R u90 Z1422 90),(R u113 Z2623 113),Z3864⟩,⟨Z683,(R u30 Z1608 30),Z2796,Z3965⟩,⟨(R u90 Z892 90),(R u101 Z1939 101),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4058⟩,⟨(R u7 Z1149 7),Z2346,Z3551,Z4145⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z1497 u94 94) u125 125),(R u60 Z2662 60),Z3899⟩,⟨(R u71 Z736 71),Z1749,Z2824,Z3984⟩,⟨Z943,Z2031,(R u128 Z3300 128),Z4077⟩,⟨Z1200,Z2372,Z3639,Z4167⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z1250 57),Z2418,Z3776⟩,⟨Z526,Z1560,(R u101 Z2742 101),Z3931⟩,⟨Z795,(R Z1869 u108 108),Z2908,Z4008⟩,⟨Z1019,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3352,Z4113⟩⟩,⟨⟨Z247,(R Z1364 u28 28),(R u113 (R Z2537 u97 97) 113),Z3827⟩,⟨Z599,Z1586,Z2777,Z3951⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64),Z4043⟩,⟨(R u30 Z1094 30),Z2276,Z3472,Z4131⟩⟩,⟨⟨(R u71 Z328 71),Z1428,(R u60 Z2649 60),Z3874⟩,⟨Z696,(R u128 Z1650 128),Z2800,Z3970⟩,⟨(R u90 Z901 90),(R u37 (R u7 Z1962 7) 37),(R Z3233 u64 64),Z4063⟩,⟨(R u71 Z1171 71),Z2356,Z3589,Z4149⟩⟩,⟨⟨(R u71 Z368 71),(R u30 Z1503 30),Z2674,Z3906⟩,⟨(R u71 Z746 71),(R (R Z1761 u66 66) u97 97),Z2841,Z3989⟩,⟨Z961,Z2056,(R u128 Z3310 128),Z4087⟩,⟨Z1209,Z2376,Z3663,Z1209⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1220,Z2385,Z3691⟩,⟨(R u90 Z482 90),(R u30 Z1514 30),Z2685,Z3919⟩,⟨Z764,Z1787,Z2869,Z3994⟩,⟨Z971,(R u44 Z2128 44),(R u128 (R Z3316 u124 124) 128),Z4099⟩⟩,⟨⟨Z141,(R (R u90 (R Z1335 u89 89) 90) u94 94),(R Z2459 u64 64),Z3789⟩,⟨(R u44 Z555 44),Z1566,Z2757,Z3938⟩,⟨Z801,(R u37 Z1879 37),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4013⟩,⟨Z1051,(R u60 (R u44 Z2226 44) 60),Z3386,Z4118⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1384,(R (R Z2565 u49 49) u58 58),Z3835⟩,⟨(R (R Z647 u69 69) u73 73),Z1595,Z2786,Z3956⟩,⟨Z871,(R u37 Z1909 37),(R u57 Z3116 57),Z4049⟩,⟨(R Z1124 u94 94),(R u101 Z2317 101),Z3505,Z4136⟩⟩,⟨⟨Z334,(R Z1445 u124 124),(R u60 Z2655 60),Z3882⟩,⟨Z705,Z1712,Z2807,Z3975⟩,⟨Z917,(R u101 (R u71 Z1997 71) 101),(R u128 Z3247 128),Z4069⟩,⟨Z1187,Z2365,Z3604,Z4156⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1224,Z2398,Z3750⟩,⟨Z496,(R u30 (R Z1521 u26 26) 30),(R Z2694 u124 124),Z3923⟩,⟨Z774,Z1831,(R Z2884 u64 64),Z4000⟩,⟨(R Z995 u28 28),(R (R (R Z2166 u105 105) u108 108) u122 122),Z3324,Z4105⟩⟩,⟨⟨Z163,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z2483 u108 108),Z3820⟩,⟨Z583,Z1572,Z2765,Z3943⟩,⟨Z808,(R u37 (R Z1888 u5 5) 37),(R u60 (R u57 Z3003 57) 60),Z4035⟩,⟨Z1067,(R u60 (R u44 Z2233 44) 60),Z3425,Z4122⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1391 u89 89) u123 123),(R Z2615 u49 49),Z3860⟩,⟨(R u30 Z668 30),Z1602,Z2793,Z3961⟩,⟨(R Z885 u26 26),(R u101 Z1932 101),(R u30 Z3168 30),Z4055⟩,⟨(R u7 Z1139 7),Z2339,Z3522,Z4141⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1494 u89 89) u94 94),Z2659,Z3896⟩,⟨(R u7 Z722 7),Z1729,Z2813,Z3980⟩,⟨Z932,Z2023,(R u128 Z3294 128),Z4073⟩,⟨Z1195,Z2369,Z3620,Z4161⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1233,Z2411,Z3757⟩,⟨Z509,Z1557,(R Z2722 u49 49),Z3927⟩,⟨Z780,(R Z1866 u108 108),(R u128 Z2896 128),Z4005⟩,⟨Z1012,Z2170,Z3331,Z4109⟩⟩,⟨⟨Z186,Z1355,(R u121 (R u113 Z2525 113) 121),Z3824⟩,⟨(R Z596 u108 108),Z1583,Z2769,Z3948⟩,⟨(R u1 Z817 1),(R u101 Z1895 101),(R u57 Z3013 57),Z4040⟩,⟨Z1076,(R u60 (R u44 Z2240 44) 60),Z3443,Z4128⟩⟩,⟨⟨(R u71 Z321 71),(R u90 Z1423 90),(R Z2645 u123 123),Z3866⟩,⟨Z685,(R (R Z1631 u28 28) u64 64),Z2797,Z3966⟩,⟨(R u90 Z895 90),(R u101 Z1940 101),Z3211,Z4059⟩,⟨(R u71 Z1163 71),Z2348,Z3572,Z4146⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u60 Z2665 60),Z3900⟩,⟨(R u71 Z739 71),Z1752,Z2829,Z3985⟩,⟨Z947,Z2033,(R u128 Z3304 128),Z4078⟩,⟨Z1201,Z2373,Z3644,Z1201⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1251 57),Z2430,Z3778⟩,⟨Z529,Z1562,(R u113 (R u101 Z2745 101) 113),Z3932⟩,⟨Z796,(R Z1870 u108 108),(R u57 Z2919 57),Z4009⟩,⟨Z1021,(R (R Z2218 u105 105) u108 108),Z3353,Z4114⟩⟩,⟨⟨Z287,(R Z1365 u28 28),Z2541,Z3828⟩,⟨(R Z621 u5 5),Z1590,Z2778,Z3952⟩,⟨(R u65 Z849 65),Z1905,(R u57 Z3106 57),Z4044⟩,⟨Z1099,(R u37 Z2278 37),Z3491,Z4132⟩⟩,⟨⟨(R u71 Z330 71),(R u90 Z1431 90),Z2650,Z3875⟩,⟨(R Z699 u94 94),(R Z1653 u94 94),Z2802,Z3971⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),(R Z3234 u64 64),Z4064⟩,⟨(R u71 Z1172 71),Z2358,Z3598,Z4151⟩⟩,⟨⟨Z386,(R u30 Z1504 30),Z2677,Z3908⟩,⟨(R u71 Z749 71),(R (R Z1762 u66 66) u97 97),Z2843,Z3990⟩,⟨Z964,(R u57 Z2067 57),(R u128 (R Z3311 u124 124) 128),Z4089⟩,⟨Z1210,Z2377,Z3665,Z1210⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1221,Z2388,Z3696⟩,⟨(R u90 Z485 90),(R u30 Z1515 30),Z2686,Z3920⟩,⟨Z768,Z1799,Z2875,Z3995⟩,⟨Z973,(R Z2142 u58 58),Z3319,Z4101⟩⟩,⟨⟨Z155,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R u128 Z2464 128),Z3801⟩,⟨(R Z567 u28 28),Z1568,Z2758,Z3939⟩,⟨Z802,(R u37 Z1880 37),(R u60 (R u57 Z3000 57) 60),Z4015⟩,⟨Z1054,(R u44 Z2227 44),Z3388,Z4119⟩⟩,⟨⟨(R u7 Z305 7),(R Z1388 u89 89),(R Z2567 u58 58),Z3854⟩,⟨(R (R Z651 u69 69) u73 73),Z1598,Z2788,Z3958⟩,⟨Z877,(R u37 Z1910 37),(R u57 Z3117 57),Z4050⟩,⟨(R Z1126 u94 94),(R (R Z2325 u105 105) u125 125),Z3509,Z4138⟩⟩,⟨⟨(R u7 Z339 7),Z1447,(R u60 Z2656 60),Z3883⟩,⟨(R u7 Z710 7),Z1724,Z2808,Z3976⟩,⟨Z919,(R u101 (R u71 Z1999 71) 101),(R (R Z3263 u123 123) u125 125),Z4070⟩,⟨Z1189,Z2366,Z3613,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1225,Z2401,Z3752⟩,⟨Z499,(R u30 (R Z1525 u26 26) 30),(R Z2695 u124 124),Z3924⟩,⟨Z775,Z1848,(R Z2885 u64 64),Z4001⟩,⟨(R Z996 u28 28),(R (R (R Z2167 u105 105) u108 108) u122 122),Z3325,Z4106⟩⟩,⟨⟨Z164,(R (R (R u90 Z1340 90) u94 94) u122 122),(R u121 (R u113 Z2516 113) 121),Z3821⟩,⟨Z586,Z1580,Z2766,Z3944⟩,⟨Z809,(R u101 Z1889 101),(R u57 Z3010 57),Z4036⟩,⟨(R Z1072 u69 69),(R u60 (R u44 Z2235 44) 60),Z3427,Z4123⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1393 u89 89) u123 123),(R Z2616 u49 49),Z3861⟩,⟨(R u30 Z671 30),Z1604,Z2794,Z3963⟩,⟨(R Z889 u26 26),(R u101 Z1936 101),(R (R Z3179 u58 58) u64 64),Z4056⟩,⟨(R u7 Z1146 7),Z2341,Z3530,Z4142⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2660,Z3897⟩,⟨(R u7 Z723 7),Z1732,Z2815,Z3982⟩,⟨Z935,Z2025,(R u128 Z3298 128),Z4074⟩,⟨Z1197,Z2370,Z3633,Z4163⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1234,Z2414,Z3760⟩,⟨Z515,Z1558,(R u113 (R u101 Z2732 101) 113),Z3928⟩,⟨Z785,Z1867,(R u128 Z2900 128),Z4006⟩,⟨Z1017,Z2183,Z3335,Z4110⟩⟩,⟨⟨Z187,(R Z1362 u28 28),(R u121 (R u113 Z2529 113) 121),Z3825⟩,⟨(R Z597 u108 108),Z1584,Z2770,Z3949⟩,⟨(R u65 Z840 65),(R u101 Z1896 101),(R u57 Z3014 57),Z4041⟩,⟨(R u30 Z1087 30),(R u60 (R u44 Z2242 44) 60),Z3458,Z4129⟩⟩,⟨⟨(R u71 Z322 71),Z1425,Z2647,Z3868⟩,⟨Z687,(R u128 Z1639 128),Z2798,Z3968⟩,⟨Z897,(R u101 Z1941 101),Z3225,Z4060⟩,⟨(R u71 Z1167 71),Z2349,Z3575,Z4147⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z1499 u89 89) u125 125),Z2666,Z3901⟩,⟨(R u71 Z742 71),Z1755,Z2832,Z3987⟩,⟨Z952,Z2054,(R u128 Z3305 128),Z4082⟩,⟨Z1202,Z2374,Z3645,Z1202⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1253 57),Z2432,Z3783⟩,⟨Z538,Z1563,Z2753,Z3935⟩,⟨Z797,(R u37 Z1873 37),(R u57 Z2922 57),Z4010⟩,⟨Z1022,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3382,Z4115⟩⟩,⟨⟨Z288,(R Z1366 u28 28),(R (R Z2562 u49 49) u58 58),Z3829⟩,⟨Z628,Z1591,Z2781,Z3953⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1906 37),(R u57 Z3110 57),Z4045⟩,⟨Z1106,(R u37 Z2287 37),Z3495,Z4133⟩⟩,⟨⟨(R u71 Z331 71),(R u90 Z1432 90),Z2651,Z3876⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1666 1) 37),Z2803,Z3972⟩,⟨(R u90 Z905 90),(R u37 (R u7 Z1973 7) 37),(R Z3235 u64 64),Z4065⟩,⟨(R u71 Z1175 71),Z2359,Z3599,Z4152⟩⟩,⟨⟨Z440,(R u30 Z1508 30),Z2679,Z3909⟩,⟨(R u71 Z751 71),(R (R Z1763 u66 66) u97 97),Z2855,Z3991⟩,⟨Z966,(R u57 Z2070 57),(R u128 (R Z3312 u124 124) 128),Z4091⟩,⟨Z1212,Z2379,Z3666,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1222,Z2392,Z3708⟩,⟨(R (R Z488 u66 66) u73 73),(R u30 Z1516 30),Z2689,Z3921⟩,⟨Z770,(R Z1814 u97 97),(R Z2880 u64 64),Z3997⟩,⟨(R Z992 u28 28),(R (R (R Z2164 u105 105) u108 108) u122 122),Z3321,Z4103⟩⟩,⟨⟨Z158,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R u128 Z2469 128),Z3805⟩,⟨Z573,Z1569,Z2760,Z3940⟩,⟨Z803,(R u37 Z1882 37),(R u60 (R u57 Z3001 57) 60),Z4016⟩,⟨Z1056,(R u60 (R u44 Z2229 44) 60),Z3390,Z4120⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1389 u89 89) u123 123),(R Z2593 u122 122),Z3858⟩,⟨Z652,Z1600,Z2790,Z3959⟩,⟨Z880,(R u37 Z1911 37),(R u57 Z3118 57),Z4053⟩,⟨(R Z1127 u94 94),Z2329,Z3512,Z4139⟩⟩,⟨⟨(R u7 Z340 7),Z1473,Z2657,Z3884⟩,⟨(R u7 Z713 7),Z1726,Z2810,Z3978⟩,⟨Z922,(R u101 (R u71 Z2000 71) 101),(R u128 Z3292 128),Z4071⟩,⟨Z1191,Z2367,Z3616,Z4158⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1226,Z2404,Z3754⟩,⟨Z503,Z1553,(R u37 Z2703 37),Z3925⟩,⟨Z777,Z1857,(R u128 Z2890 128),Z4002⟩,⟨Z1004,(R (R Z2168 u105 105) u122 122),Z3327,Z4107⟩⟩,⟨⟨Z184,Z1341,(R u121 (R u113 Z2519 113) 121),Z3822⟩,⟨(R Z594 u108 108),Z1581,Z2767,Z3945⟩,⟨Z811,(R u101 Z1891 101),(R u57 Z3011 57),Z4038⟩,⟨(R Z1074 u69 69),(R u60 (R u44 Z2237 44) 60),Z3430,Z4124⟩⟩,⟨⟨(R u71 Z319 71),(R u90 Z1421 90),(R Z2618 u49 49),Z3862⟩,⟨Z674,Z1606,Z2795,Z3964⟩,⟨Z891,(R u101 Z1937 101),(R u128 Z3198 128),Z4057⟩,⟨(R u7 Z1148 7),Z2345,Z3545,Z4143⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u60 Z2661 60),Z3898⟩,⟨(R u7 Z725 7),Z1734,Z2821,Z3983⟩,⟨Z940,Z2028,(R u128 Z3299 128),Z4075⟩,⟨Z1199,Z2371,Z3635,Z4164⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z1248 57),Z2415,Z3775⟩,⟨Z525,Z1559,(R u101 Z2736 101),Z3930⟩,⟨Z790,(R Z1868 u108 108),(R u128 Z2903 128),Z4007⟩,⟨Z1018,Z2188,Z3339,Z4112⟩⟩,⟨⟨(R Z188 u66 66),(R Z1363 u28 28),(R u121 (R u113 Z2532 113) 121),Z3826⟩,⟨(R Z598 u108 108),Z1585,Z2771,Z3950⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),(R u57 Z3015 57),Z4042⟩,⟨(R u30 Z1091 30),(R u60 (R u44 Z2243 44) 60),Z3469,Z4130⟩⟩,⟨⟨(R u71 Z327 71),Z1426,Z2648,Z3873⟩,⟨Z689,(R u128 Z1642 128),Z2799,Z3969⟩,⟨(R u90 Z899 90),Z1958,(R Z3232 u64 64),Z4061⟩,⟨(R u71 Z1169 71),Z2351,Z3577,Z4148⟩⟩,⟨⟨(R u71 Z365 71),(R u30 Z1502 30),(R u60 Z2667 60),Z3902⟩,⟨(R u71 Z745 71),(R (R Z1760 u66 66) u97 97),Z2837,Z3988⟩,⟨Z958,Z2055,(R u128 Z3306 128),Z4085⟩,⟨Z1203,Z2375,Z3651,Z1203⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1254 57),Z2435,Z3784⟩,⟨(R Z540 u73 73),Z1564,Z2754,Z3936⟩,⟨Z799,(R u37 Z1874 37),(R u57 Z2924 57),Z4011⟩,⟨Z1023,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3384,Z4116⟩⟩,⟨⟨Z293,Z1372,(R (R Z2563 u49 49) u58 58),Z3830⟩,⟨Z635,Z1592,Z2783,Z3954⟩,⟨Z864,(R u37 Z1907 37),(R u57 Z3111 57),Z4046⟩,⟨Z1121,(R u101 Z2304 101),Z3500,Z4134⟩⟩,⟨⟨(R u71 Z332 71),(R u90 Z1434 90),(R u60 Z2652 60),Z3880⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1672 1) 37),Z2804,Z3973⟩,⟨(R u90 Z908 90),(R u37 (R u7 Z1974 7) 37),(R Z3236 u64 64),Z4067⟩,⟨Z1182,Z2361,Z3601,Z4153⟩⟩,⟨⟨(R u90 Z478 90),(R u30 Z1509 30),Z2680,Z3910⟩,⟨Z758,Z1765,Z2858,Z3992⟩,⟨Z969,(R u57 Z2074 57),(R u128 (R Z3313 u124 124) 128),Z4093⟩,⟨Z1213,Z2380,Z3670,Z1213⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
