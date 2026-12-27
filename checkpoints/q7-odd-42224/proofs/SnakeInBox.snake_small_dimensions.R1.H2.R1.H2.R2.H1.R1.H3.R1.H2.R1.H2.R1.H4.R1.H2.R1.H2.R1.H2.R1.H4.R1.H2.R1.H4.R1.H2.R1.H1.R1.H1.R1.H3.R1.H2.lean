import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 13087473688) (lf 286727) (lf 286727)) (lf 11216124826914795126800) (lf 1761367) (lf 9224480056518695862450)) (node (node (lf 14161240211) (lf 13893058618) (lf 14161240211) (lf 14161240211)) (lf 68723570860077) (lf 9298167940976811278492) (lf 14093884496544365527102)) (node (node (lf 51129237069845) (lf 16107823216) (lf 51129237069845) (lf 51129237069845)) (lf 106115691421857) (lf 131407143297191) (lf 3309873)) (node (lf 2886000675) (lf 1053962173398220994) (lf 69826438291503) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 10469531676) (lf 110511187435657) (lf 110511187435657)) (lf 1466515) (lf 712729) (lf 17114783927)) (node (node (lf 47832447000599) (lf 123158187999296) (lf 47832447000599) (lf 47832447000599)) (lf 1564735) (lf 140202699579551) (lf 141304358904001)) (node (node (lf 4228128799) (lf 138552827412566) (lf 4228128799) (lf 4228128799)) (lf 811075) (lf 7047258185) (lf 3547567)) (node (lf 1450121) (lf 663631) (lf 62129856946281) (lf 3539325))) (node (node (node (lf 9961593105864873607174) (lf 548908) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 93696104730989123407757334) (lf 14832853147) (lf 16980599019)) (node (node (lf 7896026205551489900678) (lf 15033983072) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106115691405487) (lf 141302345474257) (lf 3350935)) (node (node (lf 8191210140627843104918) (lf 139654889193596) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 127008023060679) (lf 15906726059) (lf 3211615)) (node (lf 11068532865974057410602) (lf 132506252353741) (lf 132507057660081) (lf 12483354682))) (node (node (node (lf 10805715085) (lf 13087719478) (lf 10805715085) (lf 10805715085)) (lf 94905178124558541550665754) (lf 123709890978005) (lf 139105067180253)) (node (node (lf 50031738724379) (lf 13422592072) (lf 50031738724379) (lf 50031738724379)) (lf 9371810785588751483038) (lf 128658297348290) (lf 3277083)) (node (lf 106113677910169) (lf 647245) (lf 68726792429613) (lf 3457383)) (node (lf 11745452199) (lf 14698602707) (lf 13651140118577370775602) (lf 819207)))) (node (node (node (node (lf 13020315782) (lf 116558433779736) (lf 13020315782) (lf 13020315782)) (lf 12953460881) (lf 122609976533143) (lf 2023543)) (node (node (lf 86321931657363) (lf 12483067962) (lf 86321931657363) (lf 86321931657363)) (lf 68723839311901) (lf 69825498701911) (lf 140204310388927)) (node (node (lf 103914654638235) (lf 17047347326) (lf 103914654638235) (lf 103914654638235)) (lf 106115557105825) (lf 8781695141208057757862) (lf 3522871)) (node (lf 56628540203047) (lf 7315628109) (lf 140203907735787) (lf 3408249))) (node (node (node (lf 1155085) (lf 13892812828) (lf 1155085) (lf 1155085)) (lf 1548467) (lf 696345) (lf 974953)) (node (node (lf 100615582834835) (lf 138551351017536) (lf 100615582834835) (lf 100615582834835)) (lf 35738356211759) (lf 1843297) (lf 141304224555201)) (node (node (lf 6375596055) (lf 131956428636256) (lf 6375596055) (lf 6375596055)) (lf 1859779) (lf 15638257865) (lf 3195211)) (node (lf 1400875) (lf 1712335) (lf 62129722695729) (lf 3441023))) (node (node (node (lf 1302663) (lf 1695788) (lf 1302663) (lf 1302663)) (lf 855784546461073558) (lf 9224371956933029675162) (lf 17114816731)) (node (node (lf 2214797335) (lf 15436636262) (lf 2214797335) (lf 2214797335)) (lf 106115691372703) (lf 1013431976714698912) (lf 3383707)) (node (lf 53330676293663) (lf 1646665) (lf 15772442795) (lf 3318163)) (node (lf 3288719399) (lf 123709085524113) (lf 9445818464107209818288) (lf 1597575))) (node (node (node (lf 11879587985) (lf 116560447045686) (lf 11879587985) (lf 11879587985)) (lf 103916399583387) (lf 121510733455517) (lf 139104664527037)) (node (node (lf 102815008792731) (lf 139651399532616) (lf 102815008792731) (lf 102815008792731)) (lf 35738356260913) (lf 1603338648727339076) (lf 3277089)) (node (lf 106113677893785) (lf 745539) (lf 139104396091627) (lf 3244399)) (node (lf 16040452263) (lf 1744981) (lf 2007251) (lf 16107044871)))) (node (node (node (node (lf 319495) (lf 126454038577176) (lf 319495) (lf 319495)) (lf 1466419) (lf 1108003719927611542) (lf 974903)) (node (node (lf 14295408787) (lf 139650460008506) (lf 14295408787) (lf 14295408787)) (lf 139101174472891) (lf 105784551419033653416149022) (lf 9445881521099733975230)) (node (node (lf 121506572181645) (lf 126458065109076) (lf 121506572181645) (lf 121506572181645)) (lf 1153027620231151792) (lf 1908841) (lf 3522875)) (node (lf 15503581351) (lf 15906513101) (lf 140203907735727) (lf 3539321))) (node (node (node (lf 10470162573) (lf 10469802012) (lf 10470162573) (lf 10470162573)) (lf 134153036513428) (lf 12691792315561036808216) (lf 8523849851)) (node (node (lf 118209782161559) (lf 1695811) (lf 118209782161559) (lf 118209782161559)) (lf 69823350956063) (lf 6510321697) (lf 1157564759124213952)) (node (node (lf 12819112095) (lf 16107044964) (lf 12819112095) (lf 12819112095)) (lf 55531042021381) (lf 7449976939) (lf 3342667)) (node (lf 58827831877675) (lf 1712209) (lf 13577312605488242360368) (lf 10200743943))) (node (node (node (lf 1695919) (lf 819244) (lf 1695919) (lf 1695919)) (lf 1107989974220062870) (lf 51133398294557) (lf 9372081034554964132026)) (node (node (lf 720660063086346376) (lf 16913031292) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015911309487) (lf 1153045214430625952) (lf 3260687)) (node (lf 35736342700049) (lf 110514274869385) (lf 68727060930667) (lf 3375461)) (node (lf 7449468971) (lf 8855378520966094717072) (lf 974947) (lf 1105999))) (node (node (node (lf 1204243) (lf 126456051843126) (lf 1204243) (lf 1204243)) (lf 9224227824150619963546) (lf 123709890928797) (lf 9445872513900345000124)) (node (node (lf 120409073868947) (lf 14362992726) (lf 120409073868947) (lf 120409073868947)) (lf 35738221944865) (lf 61029942616103) (lf 3309863)) (node (lf 123708011454621) (lf 1679555) (lf 138554371817676) (lf 3342703)) (node (lf 35737416622125) (lf 12544200348022960848916) (lf 2023635) (lf 17046683655)))) (node (node (node (node (lf 1368199) (lf 10469343260) (lf 1368199) (lf 1368199)) (lf 3959840803) (lf 712789) (lf 7986798647)) (node (node (lf 14295474325) (lf 12885549120) (lf 14295474325) (lf 14295474325)) (lf 12953559197) (lf 140202833862871) (lf 141304359002353)) (node (node (lf 8117414155484147122316) (lf 123159664394326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1153027620096835744) (lf 7584161895) (lf 3440961)) (node (lf 1450151) (lf 15906611405) (lf 8855513644349823500462) (lf 3391869))) (node (node (node (lf 647185) (lf 139648446742556) (lf 647185) (lf 647185)) (lf 93694038668630720082395158) (lf 104576584825608357357961242) (lf 8523833451)) (node (node (lf 118209782210711) (lf 14228676692) (lf 118209782210711) (lf 118209782210711)) (lf 69823216705567) (lf 141302345490653) (lf 3252619)) (node (node (lf 14966579355) (lf 138553901154406) (lf 14966579355) (lf 14966579355)) (lf 116561924366530) (lf 109412288176133265261609002) (lf 3490135)) (node (lf 15704899755) (lf 62127843385361) (lf 132507192107185) (lf 360455))) (node (node (node (lf 3288604689) (lf 17046683692) (lf 3288604689) (lf 3288604689)) (lf 3825655833) (lf 68725718556749) (lf 1711436586065559612)) (node (node (lf 87971199107208) (lf 13893173320) (lf 87971199107208) (lf 87971199107208)) (lf 140200551866527) (lf 6778806307) (lf 3227927)) (node (lf 87046201075363972919787536) (lf 8560226109437932765320) (lf 62129722662957) (lf 3539301)) (node (lf 11879702699) (lf 5704933395) (lf 1007667) (lf 14362001415))) (node (node (node (lf 14161191059) (lf 105565599039546) (lf 14161191059) (lf 14161191059)) (lf 35738222026797) (lf 139103053717709) (lf 2089087)) (node (node (lf 981886983818403986) (lf 1695844) (lf 981886983818403986) (lf 981886983818403986)) (lf 11806208975238779502624) (lf 108203214782563847118569510) (lf 3522861)) (node (lf 123708011454609) (lf 1925327) (lf 69826572574827) (lf 3457393)) (node (lf 62126769446957) (lf 1098999269653364884) (lf 2056371) (lf 100065759117336))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 109961363914776) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12953460911) (lf 6376054867) (lf 16980549845)) (node (node (lf 7748434236364146507923) (lf 116560715481146) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 68723570860061) (lf 9298154428528259072156) (lf 14093884494345342271550)) (node (node (lf 85837127663781805736280084) (lf 16912449615) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 141300197744829) (lf 135805189808295) (lf 3359031)) (node (lf 3422904355) (lf 1679437) (lf 110620845065368920025317422) (lf 3424627))) (node (node (node (lf 13490069641) (lf 13087506460) (lf 13490069641) (lf 13490069641)) (lf 12550856883) (lf 794709) (lf 16577781975)) (node (node (lf 84023517438318590189256710) (lf 12885721152) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738356244535) (lf 8265145767599913156766) (lf 141304358772929)) (node (node (lf 6375612447) (lf 139652339056726) (lf 6375612447) (lf 6375612447)) (lf 1614019) (lf 7584161865) (lf 3211591)) (node (lf 1908913) (lf 647239) (lf 62129856946225) (lf 3359103))) (node (node (node (lf 1187975) (lf 1597484) (lf 1187975) (lf 1187975)) (lf 93696104730988573316399126) (lf 14967070931) (lf 16980599003)) (node (node (lf 7896026205551422750854) (lf 819267) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106115691405471) (lf 123709890896033) (lf 3416479)) (node (lf 1318945) (lf 7896134315035445444742) (lf 16040943843) (lf 3244383)) (node (lf 11068532865974057410572) (lf 123709085556881) (lf 9445818464107210014928) (lf 12886007872))) (node (node (node (lf 14026940557) (lf 109963377180726) (lf 14026940557) (lf 14026940557)) (lf 105016045559979) (lf 139103322218715) (lf 139105067180221)) (node (node (lf 10404368998033204142098) (lf 126457259802696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9371806279240076607646) (lf 59930430972003) (lf 3326235)) (node (lf 123705863954585) (lf 745549) (lf 59930162339885) (lf 3457387)) (node (lf 12819226795) (lf 14430134419) (lf 2023669) (lf 1106020)))) (node (node (node (node (lf 4630618117) (lf 117657945423896) (lf 4630618117) (lf 4630618117)) (lf 16174817457) (lf 1108007568553951430) (lf 1040503)) (node (node (lf 10268876947) (lf 126456320278586) (lf 10268876947) (lf 10268876947)) (lf 68723570745373) (lf 69825498701855) (lf 140203773386943)) (node (node (lf 121506572230805) (lf 117661971955796) (lf 121506572230805) (lf 121506572230805)) (lf 141300197728417) (lf 9076843046387410583718) (lf 3359035)) (node (lf 10846928735012479320070) (lf 100344827939109294114897932) (lf 132507192090799) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 116558702215196) (lf 24740957921293) (lf 24740957921293)) (lf 1548437) (lf 794697) (lf 860217)) (node (node (lf 118207768879251) (lf 139650862661696) (lf 118207768879251) (lf 118207768879251)) (lf 35738356211743) (lf 6510338141) (lf 141303419248833)) (node (node (lf 6375858207) (lf 138553498501216) (lf 6375858207) (lf 6375858207)) (lf 1613893) (lf 16175145161) (lf 3244363)) (node (lf 32438747504683) (lf 1695943) (lf 13577312605488510992464) (lf 3473791))) (node (node (node (lf 1433735) (lf 14227767340) (lf 1433735) (lf 1433735)) (lf 1107989974220161190) (lf 1810525) (lf 17114816699)) (node (node (lf 84626873552489231146975240) (lf 16107044931) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 140200686117047) (lf 1153045214564941984) (lf 3162383)) (node (lf 35736342732825) (lf 4899528773) (lf 9224444023324234498218) (lf 3342687)) (node (lf 4228259887) (lf 132505178546321) (lf 9445818464106941382832) (lf 13422362631))) (node (node (node (lf 14027071633) (lf 117659958689846) (lf 14027071633) (lf 14027071633)) (lf 7010609527555859234970) (lf 139103053766813) (lf 139104127525053)) (node (node (lf 102814874558611) (lf 14227767375) (lf 102814874558611) (lf 102814874558611)) (lf 35738356228145) (lf 1603340847750594628) (lf 3293473)) (node (lf 123705863938201) (lf 876635) (lf 139104396091597) (lf 3260783)) (node (lf 16040583343) (lf 6241820755) (lf 2007219) (lf 16107233392)))) (node (node (node (node (lf 581639) (lf 131951596797976) (lf 581639) (lf 581639)) (lf 3959873587) (lf 1108007568553853078) (lf 8523800679)) (node (node (lf 10537345173) (lf 12885450816) (lf 10537345173) (lf 10537345173)) (lf 12685107357) (lf 123710025195735) (lf 9445881521099197104318)) (node (node (lf 6936696433977169445004) (lf 131955623329876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1153027620231151776) (lf 62129454243941) (lf 3350935)) (node (lf 15503646887) (lf 14832738501) (lf 140203773485287) (lf 3187075))) (node (node (node (lf 13691388045) (lf 126454307012636) (lf 13691388045) (lf 13691388045)) (lf 1499191) (lf 6376104027) (lf 8389615723)) (node (node (lf 100615985488019) (lf 1597519) (lf 100615985488019) (lf 100615985488019)) (lf 34638576148511) (lf 53332555735073) (lf 1157563658807279808)) (node (node (lf 14966595743) (lf 16912449636) (lf 14966595743) (lf 14966595743)) (lf 117111747322053) (lf 7315742763) (lf 3440973)) (node (lf 10994736874783114616866) (lf 62127843418185) (lf 13577312604388730732592) (lf 10201653272))) (node (node (node (lf 927837191354318982) (lf 15435874348) (lf 927837191354318982) (lf 927837191354318982)) (lf 9076653868811560468630) (lf 68725718605853) (lf 2072701)) (node (node (lf 720660063086346376) (lf 17046683715) (lf 720660063086346376) (lf 720660063086346376)) (lf 105015911309471) (lf 1859683) (lf 3293455)) (node (lf 53330676293657) (lf 114912455614601) (lf 62129722712109) (lf 3391845)) (node (lf 4228243495) (lf 1728595) (lf 974931) (lf 1695879))) (node (node (node (lf 1812127763) (lf 131953610063926) (lf 1812127763) (lf 1812127763)) (lf 9224218816401005428890) (lf 139103322218701) (lf 9445872513899808129212)) (node (node (lf 837756402579759250) (lf 15033172047) (lf 837756402579759250) (lf 837756402579759250)) (lf 96716463925156082222497824) (lf 108203214782563847118798918) (lf 3326247)) (node (lf 106113677861009) (lf 1794253) (lf 138554573168844) (lf 3375473)) (node (lf 62125695688749) (lf 121510330671253) (lf 2023603) (lf 17046757502)))) (node (node (node (node (lf 1630343) (lf 100066027552796) (lf 1630343) (lf 1630343)) (lf 3959840787) (lf 5839167513) (lf 7986667575)) (node (node (lf 954848893111279762) (lf 13893107776) (lf 954848893111279762) (lf 954848893111279762)) (lf 16980123837) (lf 123710025162911) (lf 141304359002337)) (node (node (lf 8117414157133615890572) (lf 14362116182) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1597507) (lf 7047274569) (lf 3473729)) (node (lf 1368201) (lf 14832738445) (lf 9372026984762365821102) (lf 3416479))) (node (node (node (lf 385055) (lf 12214255660) (lf 385055) (lf 385055)) (lf 93696104730989123407855654) (lf 14967087323) (lf 8523833435)) (node (node (lf 6715326495144419672198) (lf 14362001475) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 69823216672815) (lf 123710025212065) (lf 3285391)) (node (node (lf 12819095703) (lf 139653412798566) (lf 12819095703) (lf 12819095703)) (lf 1630279) (lf 16040960235) (lf 3227993)) (node (lf 15704998059) (lf 101553310987325458780586000) (lf 132507191877809) (lf 1105964))) (node (node (node (lf 5436088337) (lf 102266795671606) (lf 5436088337) (lf 5436088337)) (lf 4362543129) (lf 68725718556701) (lf 14020088513050138345532)) (node (node (lf 87971199090824) (lf 116561655005256) (lf 87971199090824) (lf 87971199090824)) (lf 140200551833775) (lf 7181492323) (lf 3277079)) (node (lf 88521357631641) (lf 1044945627757707400) (lf 68727060930637) (lf 3359079)) (node (lf 11879702695) (lf 14430150867) (lf 811091) (lf 14362402902))) (node (node (node (lf 10403111059) (lf 13087752250) (lf 10403111059) (lf 10403111059)) (lf 35738222026781) (lf 121510330736797) (lf 14093884496544902529118)) (node (node (lf 981886983952621714) (lf 15435874383) (lf 981886983952621714) (lf 981886983952621714)) (lf 11806208975238511067168) (lf 131407143526599) (lf 3178801)) (node (lf 7084274890716363292816) (lf 1794243) (lf 69826572574823) (lf 3482023)) (node (lf 62125695672337) (lf 1098995421161226388) (lf 1859795) (lf 102264782405656))))) (node (node (node (node (node (lf 1204359) (lf 10201194520) (lf 1204359) (lf 1204359)) (lf 16174686383) (lf 6376054807) (lf 2072821)) (node (node (lf 1220629) (lf 117660227125306) (lf 1220629) (lf 1220629)) (lf 35738221912093) (lf 1826911) (lf 141304358756543)) (node (node (lf 85837127663780156267462668) (lf 16913129596) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 141300197744817) (lf 9076870068535266394310) (lf 3408183)) (node (lf 1368103) (lf 6241787981) (lf 110621361574202983892762670) (lf 3252619))) (node (node (node (lf 13490135177) (lf 109961632350236) (lf 13490135177) (lf 13490135177)) (lf 12282388627) (lf 6510256153) (lf 16577781943)) (node (node (lf 84023517546408279781031942) (lf 126456722931776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 35738356244511) (lf 9371954918371161129118) (lf 141304224686305)) (node (node (lf 2080595991) (lf 15033204832) (lf 2080595991) (lf 2080595991)) (lf 1630403) (lf 132506789404873) (lf 3227975)) (node (lf 1908873) (lf 778319) (lf 62129856913457) (lf 3383707))) (node (node (node (lf 1302673) (lf 13422362668) (lf 1302673) (lf 1302673)) (lf 105015642841239) (lf 16846151899) (lf 16980598971)) (node (node (lf 1253401) (lf 1597540) (lf 1253401) (lf 1253401)) (lf 140200686117051) (lf 141302345474209) (lf 3482023)) (node (lf 35736342749213) (lf 8486430125394151096454) (lf 16846282987) (lf 3277151)) (node (lf 1433647) (lf 132505178579089) (lf 9445818464107210014896) (lf 1597447))) (node (node (node (lf 10805715081) (lf 12214460470) (lf 10805715081) (lf 10805715081)) (lf 105016045559963) (lf 123709890977949) (lf 141304224653501)) (node (node (lf 10404369013426501148690) (lf 131954818023496) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1581121) (lf 13134568226422340206660) (lf 3522845)) (node (lf 123708011454623) (lf 745551) (lf 68726792233005) (lf 3309933)) (node (lf 16040452267) (lf 14698569875) (lf 2056437) (lf 15435874311)))) (node (node (node (node (lf 1105927) (lf 123155503644696) (lf 1105927) (lf 1105927)) (lf 16174686353) (lf 999917328870719638) (lf 974951)) (node (node (lf 117108257235091) (lf 131953878499386) (lf 117108257235091) (lf 117108257235091)) (lf 12953559227) (lf 69825364451415) (lf 9445881521099734106334)) (node (node (lf 121508719730843) (lf 123159530176596) (lf 121508719730843) (lf 121508719730843)) (lf 141300197630113) (lf 9076870068535266164902) (lf 3391803)) (node (lf 10847144907794593103878) (lf 14027432133) (lf 140203907735783) (lf 3449251))) (node (node (node (lf 24740957888517) (lf 117658213859356) (lf 24740957888517) (lf 24740957888517)) (lf 2007229) (lf 794649) (lf 206716105719864)) (node (node (lf 100615985504407) (lf 13422362691) (lf 100615985504407) (lf 100615985504407)) (lf 69823350956087) (lf 6510338129) (lf 1157564759124345056)) (node (node (lf 10805829787) (lf 139653010145376) (lf 10805829787) (lf 10805829787)) (lf 55531042054213) (lf 131957033582792) (lf 3260747)) (node (lf 32438613270563) (lf 1827023) (lf 13577312605488510992432) (lf 3506559))) (node (node (node (lf 1433759) (lf 14362001452) (lf 1433759) (lf 1433759)) (lf 1107989974220161174) (lf 68725987057755) (lf 16846250171)) (node (node (lf 88520954929301) (lf 16107724912) (lf 88520954929301) (lf 88520954929301)) (lf 140200686117039) (lf 9445746397716005126304) (lf 3211535)) (node (lf 35736342732817) (lf 114912455614661) (lf 1941613) (lf 3490145)) (node (lf 7449485359) (lf 132506252353681) (lf 9445818463007429755056) (lf 13422878792))) (node (node (node (lf 14027202705) (lf 123157516910646) (lf 14027202705) (lf 14027202705)) (lf 9224227824150620029098) (lf 123709890928845) (lf 9445872513900345131228)) (node (node (lf 120409073885339) (lf 14228774996) (lf 120409073885339) (lf 120409073885339)) (lf 35738356162593) (lf 1603340847951945796) (lf 3211559)) (node (lf 106113677893777) (lf 12175328519692063703106) (lf 138554573168874) (lf 3285391)) (node (lf 8781505959783715651750) (lf 5704933445) (lf 2056439) (lf 16912449543)))) (node (node (node (node (lf 1122439) (lf 138548666662936) (lf 1122439) (lf 1122439)) (lf 3691405347) (lf 9076798001593970114710) (lf 8523800663)) (node (node (lf 117108525703317) (lf 13087801408) (lf 117108525703317) (lf 117108525703317)) (lf 16980091067) (lf 140202833862875) (lf 9445881518900173848766)) (node (node (lf 8117288054694580748428) (lf 138552693194836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 9445602264933595480224) (lf 7047274597) (lf 3375425)) (node (lf 127005875364007) (lf 15906480325) (lf 140203773485231) (lf 3219847))) (node (node (node (lf 13691486349) (lf 131951865233436) (lf 13691486349) (lf 13691486349)) (lf 31339772796967) (lf 6241869851) (lf 8389615707)) (node (node (lf 118208171532435) (lf 1695939) (lf 118208171532435) (lf 118208171532435)) (lf 69823216705591) (lf 12986944728738600452128) (lf 3195139)) (node (node (lf 10671579287) (lf 17046683748) (lf 10671579287) (lf 10671579287)) (lf 112163609419970) (lf 7449960547) (lf 3244369)) (node (lf 129205167055019) (lf 62128917192781) (lf 132507192107241) (lf 10469212167))) (node (node (node (lf 1187857) (lf 16107044908) (lf 1187857) (lf 1187857)) (lf 35737953558553) (lf 68725987057741) (lf 1711436586065690716)) (node (node (lf 87971199107220) (lf 17047249022) (lf 87971199107220) (lf 87971199107220)) (lf 140200551866551) (lf 6913040483) (lf 3326223)) (node (lf 53330676293649) (lf 1044949476249747652) (lf 68726792478765) (lf 3424613)) (node (lf 7449468967) (lf 5839167571) (lf 974899) (lf 14227767303))) (node (node (node (lf 10134659219) (lf 138550679928886) (lf 10134659219) (lf 10134659219)) (lf 9224227823600260169882) (lf 123709890863261) (lf 9335178535360133824700)) (node (node (lf 981871590655615122) (lf 15034081376) (lf 981871590655615122) (lf 981871590655615122)) (lf 11806208975238779568176) (lf 108203214782563847118798886) (lf 3195179)) (node (lf 123705863905425) (lf 1925325) (lf 1957999) (lf 3408241)) (node (lf 62126769446959) (lf 1098999269653364932) (lf 2056419) (lf 85772107743256)))) (node (node (node (node (lf 1122313) (lf 102265050841116) (lf 1122313) (lf 1122313)) (lf 1499315) (lf 794711) (lf 17114783975)) (node (node (lf 1237015) (lf 116561118134336) (lf 1237015) (lf 1237015)) (lf 16980091037) (lf 140202833862815) (lf 141304359002305)) (node (node (lf 2214846491) (lf 126458199326806) (lf 2214846491) (lf 2214846491)) (lf 565315) (lf 7584161893) (lf 3506497)) (node (lf 1908903) (lf 8707854109071898083468) (lf 9372022478413690945710) (lf 3441021))) (node (node (node (lf 647199) (lf 12482723884) (lf 647199) (lf 647199)) (lf 93696104730989123407855638) (lf 14832853203) (lf 8523833403)) (node (node (lf 7895918115861830975622) (lf 14362894422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 69823216672799) (lf 141302345490641) (lf 3318163)) (node (node (lf 14966579351) (lf 138554572243056) (lf 14966579351) (lf 14966579351)) (lf 56630687899719) (lf 15906726115) (lf 3539291)) (node (lf 59926672416811) (lf 123709085556937) (lf 141303419347177) (lf 12214255623))) (node (node (node (lf 5436219409) (lf 105565330604086) (lf 5436219409) (lf 5436219409)) (lf 1531963) (lf 68725718491165) (lf 1711436585126035516)) (node (node (lf 32437673631771) (lf 117661166649416) (lf 32437673631771) (lf 32437673631771)) (lf 140200551833759) (lf 6913024035) (lf 3293463)) (node (lf 106113677910173) (lf 1044949476249747592) (lf 68727060930605) (lf 3408231)) (node (lf 12819243183) (lf 14698586323) (lf 811059) (lf 15033171975))) (node (node (node (lf 12013723795) (lf 109963645616186) (lf 12013723795) (lf 12013723795)) (lf 68723839311931) (lf 139103053717661) (lf 14093884496544902529086)) (node (node (lf 1286173) (lf 15436734566) (lf 1286173) (lf 1286173)) (lf 11806208974138999439392) (lf 131407143526567) (lf 3244337)) (node (lf 8264866511433774596240) (lf 1925315) (lf 62129856897071) (lf 3539313)) (node (lf 62126769446929) (lf 9003002017000365523092) (lf 1859763) (lf 105563317338136))))) (node (node (node (node (node (lf 1597587) (lf 13892780056) (lf 1597587) (lf 1597587)) (lf 132504104607919) (lf 103367511432038389123694614) (lf 2007253)) (node (node (lf 46731190509573) (lf 123157785346106) (lf 46731190509573) (lf 46731190509573)) (lf 68723839311917) (lf 69825498701915) (lf 140204310388959)) (node (node (lf 85837127663781805736230924) (lf 17046683727) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 141300197744801) (lf 9076870068535266394278) (lf 3424567)) (node (lf 56628540137507) (lf 6241755205) (lf 132507192090855) (lf 3375481))) (node (node (node (lf 900803498022609030) (lf 10469629980) (lf 900803498022609030) (lf 900803498022609030)) (lf 12550824083) (lf 696393) (lf 16577650871)) (node (node (lf 87421443301523) (lf 131954281152576) (lf 87421443301523) (lf 87421443301523)) (lf 69823350956091) (lf 9371950412022486253726) (lf 141304224686273)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 1728707) (lf 16175145191) (lf 3342663)) (node (lf 127555161342088) (lf 909391) (lf 62129856716849) (lf 3408255))) (node (node (node (lf 1433745) (lf 647212) (lf 1433745) (lf 1433745)) (lf 105015642742935) (lf 14967070875) (lf 17114816747)) (node (node (lf 1677910037) (lf 15435874371) (lf 1677910037) (lf 1677910037)) (lf 106115691372719) (lf 1153045214564942032) (lf 3547567)) (node (lf 35736342749209) (lf 8486466157489704943750) (lf 16040943787) (lf 3293535)) (node (lf 3288719403) (lf 132506252353737) (lf 8892402629997261095088) (lf 1105987))) (node (node (node (lf 14026940553) (lf 13893025846) (lf 14026940553) (lf 14026940553)) (lf 138001528627387) (lf 139103053766869) (lf 141304224522429)) (node (node (lf 87421711769747) (lf 138551887888456) (lf 87421711769747) (lf 87421711769747)) (lf 35738356260921) (lf 1603340847951945826) (lf 3178785)) (node (lf 88521223381137) (lf 876623) (lf 110016382146554406048989228) (lf 3211631)) (node (lf 12819226791) (lf 8043744303020015894674) (lf 2007267) (lf 15436144742)))) (node (node (node (node (lf 188423) (lf 10201366552) (lf 188423) (lf 188423)) (lf 132504104607889) (lf 1108007568553951382) (lf 974935)) (node (node (lf 10537312403) (lf 138550948364346) (lf 10537312403) (lf 10537312403)) (lf 106115557187741) (lf 69825364418591) (lf 9445881521099734106302)) (node (node (lf 121508719763613) (lf 14227898452) (lf 121508719763613) (lf 121508719763613)) (lf 869299194305052832) (lf 9076870067985174806694) (lf 3440955)) (node (lf 12282355879) (lf 14832771277) (lf 132507192058031) (lf 3473785))) (node (node (node (lf 42334217805837) (lf 123155772080156) (lf 42334217805837) (lf 42334217805837)) (lf 2007189) (lf 598041) (lf 2056315)) (node (node (lf 118208171548823) (lf 13423370312) (lf 118208171548823) (lf 118208171548823)) (lf 69823350956079) (lf 6510338081) (lf 1157564759124345024)) (node (node (lf 10805829783) (lf 15435874404) (lf 10805829783) (lf 10805829783)) (lf 55531042086981) (lf 1925227) (lf 3293515)) (node (lf 58826892337187) (lf 1958095) (lf 13577312605488510795824) (lf 3539327))) (node (node (node (lf 1695903) (lf 15033172012) (lf 1695903) (lf 1695903)) (lf 1107986125593821334) (lf 68725718605909) (lf 16846119099)) (node (node (lf 88520954912905) (lf 16912449603) (lf 88520954912905) (lf 88520954912905)) (lf 140200686117023) (lf 1153045214564843680) (lf 3244303)) (node (lf 53330676293661) (lf 128106595147973) (lf 62129722712165) (lf 3514795)) (node (lf 3154468903) (lf 8265082710607389065360) (lf 1007735) (lf 1695751))) (node (node (node (lf 7674638256168252833928) (lf 12214632502) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9224227824150620029082) (lf 139103322218709) (lf 9445872513900345131196)) (node (node (lf 102815008776339) (lf 14362001487) (lf 102815008776339) (lf 102815008776339)) (lf 35738222010417) (lf 1892455) (lf 3227943)) (node (lf 123705863938193) (lf 1695949) (lf 131957302051020) (lf 3309935)) (node (lf 1450033) (lf 6241820741) (lf 2023651) (lf 16912539772)))) (node (node (node (node (lf 1237127) (lf 139648178307096) (lf 1237127) (lf 1237127)) (lf 3691405331) (lf 5839167561) (lf 8523800631)) (node (node (lf 14295441557) (lf 109964048269376) (lf 14295441557) (lf 14295441557)) (lf 139100906021021) (lf 123710025195679) (lf 9408965512754617893054)) (node (node (lf 8117414157133615939732) (lf 139652204838996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1153027620231053472) (lf 57731273498697) (lf 3408193)) (node (lf 1035927981531652230) (lf 13758931085) (lf 140203773452463) (lf 3375485))) (node (node (node (lf 385041) (lf 138548935098396) (lf 385041) (lf 385041)) (lf 34638441930791) (lf 6376087579) (lf 8389615675)) (node (node (lf 118209782145171) (lf 14227767363) (lf 118209782145171) (lf 118209782145171)) (lf 69823216705583) (lf 123710025212113) (lf 3227907)) (node (node (lf 12819095707) (lf 131956831289446) (lf 12819095707) (lf 12819095707)) (lf 116561655931074) (lf 7449960491) (lf 3424597)) (node (lf 12483674283) (lf 62127843418129) (lf 132507192107217) (lf 10470088732))) (node (node (node (lf 3288473613) (lf 16912449580) (lf 3288473613) (lf 3288473613)) (lf 4362543159) (lf 68725987057693) (lf 1711436586065690684)) (node (node (lf 84122707067016) (lf 13422420040) (lf 84122707067016) (lf 84122707067016)) (lf 140200551866543) (lf 7181475939) (lf 3162391)) (node (lf 87046200935750735069642768) (lf 936859236700815496) (lf 68727060930661) (lf 3457381)) (node (lf 7449600047) (lf 6107603027) (lf 1007715) (lf 14228185172))) (node (node (node (lf 10403094675) (lf 139650191573046) (lf 10403094675) (lf 10403094675)) (lf 1548349) (lf 139103322218653) (lf 9445872510601273245884)) (node (node (lf 981886983952629915) (lf 819279) (lf 981886983952629915) (lf 981886983952629915)) (lf 11806208975238779568160) (lf 108203214755541699262988326) (lf 3457325)) (node (lf 123708011454617) (lf 1794255) (lf 62129856929895) (lf 3441009)) (node (lf 35737416605713) (lf 990909030104334484) (lf 2056403) (lf 10200907800)))) (node (node (node (node (lf 10268844169) (lf 105563585773596) (lf 10268844169) (lf 10268844169)) (lf 1532083) (lf 712777) (lf 17114783959)) (node (node (lf 30238650343447) (lf 117660629778496) (lf 30238650343447) (lf 30238650343447)) (lf 1135012671898730652) (lf 140202699612375) (lf 141304358904033)) (node (node (lf 2214846487) (lf 131955757547606) (lf 2214846487) (lf 2214846487)) (lf 581699) (lf 62129454227529) (lf 3522881)) (node (lf 11879637129) (lf 1695823) (lf 1974385) (lf 3473789))) (node (node (node (lf 647215) (lf 12885426220) (lf 647215) (lf 647215)) (lf 93696104703966975552176150) (lf 16846135515) (lf 17114833147)) (node (node (lf 7896026202252887867526) (lf 15033172035) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106115691405495) (lf 141302345490593) (lf 3326211)) (node (node (lf 14966841503) (lf 139654083887216) (lf 14966841503) (lf 14966841503)) (lf 98530627489893313900199942) (lf 16846266603) (lf 3277149)) (node (lf 59927477755949) (lf 132505178579145) (lf 132507057856721) (lf 12214919222))) (node (node (node (lf 9731940489) (lf 12214362166) (lf 9731940489) (lf 9731940489)) (lf 94905178124558541550665770) (lf 105180088500219139439820828) (lf 141304224768189)) (node (node (lf 32437539397651) (lf 123158724870216) (lf 32437539397651) (lf 32437539397651)) (lf 7084410014100092207262) (lf 15772475619) (lf 3522841)) (node (lf 123705863954589) (lf 1044949476249731208) (lf 68726792429645) (lf 3424615)) (node (lf 16040468655) (lf 14295916691) (lf 679987) (lf 15033491552))) (node (node (node (lf 14161207443) (lf 12482895930) (lf 14161207443) (lf 14161207443)) (lf 33539064438813) (lf 8265136760400524181660) (lf 14093884496544902398014)) (node (node (lf 51129505521691) (lf 16107044943) (lf 51129505521691) (lf 51129505521691)) (lf 106115691421873) (lf 127008828350631) (lf 3260721)) (node (lf 8265006124671624773776) (lf 1925339) (lf 69826572574767) (lf 3359091)) (node (lf 11215908654132681342992) (lf 1098999269653250196) (lf 1728691) (lf 10201096216))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7a549c279111d2a464958287109d2a3e143881890c321840044a8d85ae0b640294a8b8d362a2624c861f0d212a1e04a8a8588fa180c541c3db07f128ce1608a329503122433f4a7f825a297e13782730262297a53ec2970ce129ee2f1867094f30b541264a77831e0b441244a758bf60fe2400c7b310020022539c2a105f129c61de84d094df1904321838094db11dc0b58a028d8b1b1451c4a6b8cfe29a64e6879693cf0b3416780528eb7279c3ad4a67857e0932532c18f00a5298e10281a694c305ac06c4a5f83c6014a52ec54d0b8d296e14287f694b3131c268813302f5295e31082dd049929561ca83930cd9294e31f866c94a31874527c58d0d1d1b163ab862d0d8a1e3a179c2a305e52936325827494970d0431184109493265c17e4a478c62158432b4a458e3e0bf2521c6370cb129061268a3f8bda09ba37bc1c30dee195a51ec77b0f3d28ee18c8131062128e626a851509d128de16586210d1d28d6510800894670b0c0294a2b831e28ac1638a318be60942517c1dd145b04c40294a2b858e0922514c3a907560d72372c6c70dc91bde3cf877b0ded25964b28752944f080c0294a258eea288e3cd875294430c8c192835a943f0b141374a1d851609fc44746dd87ba0fe235ec6bd0db9286e1ae835b071a0ce250cc61f081d285e28e862d1367265c17d471f8e3e26cc3164a158682142a509c09114012846302829b0461283e110808b0461283604680d68deb1e5437a4a0b8a2a18b245cc8b9001128261e3835c940f14643164a058fae23b40294a03878e1342500c3df01051d563c6875490f721ec3e0800893ff1a6c45049fd82ee03624fdc20b0b8927e6202867e93ef1814303891493eb025c06b49f38c3e1a324f8c20b0b9527be04b83f893db13c433e46d78f261b5a4f5c13901e927a604b85f30461279e3d2877293cb0ad433f49e380820db436687950e5127861bf8480915f1f34457800893bf0cac1fd499f85ee267c11e49dd88e20fe24edc47d0ce1276631f866e93af11bc1fc474d934a0bf238ec71d0e9e1d324eac3db0821274e4d1877493a327343b949cf8442024411849af935e1e8a3afc78d0ebd1c263638708939b1e943d149cb812200224e4c78d0f51271e3c6878a938b04d403d80ba9387121433d49c187b6103a383c7a90f1a1c1a4dbc21d0326092c285850d09be07ac2cd49af8f4a1c524c5c42111b926261ed840a8eff178432c877f12c31e943cb468992c216344c4868892ef02341ef83f892df116c32c46d582ea014a344c96f11ce25842c688e30f9a236445783450b1216444c588630c321b5412c82571006225c10589b70d120b3c162805310fa26bc31b821311c21354422856112ed26fe1cd803492ef195c4bb879708161b241e989bd8efe178236ac96f11ce25842c6898b0da926de4db83169377084c151823c8dab238c43186190da926e630c84f50bba08fa36ac62d0f121b0c3a988e30daa21124d7c27705060c640b688248dab238426a89ae8d83010436086d4936f05840b98052936b05940bc805292ef23743e688d9115e25dc4ab841900a6236c0b284cf09960f04230838093671b1c3c849b184be195c0de82f4931725bc47389610b1a238c3e688d9115e0d142c8862113161a424d7c56109cd26b6230846d070126ae17b89a58e2e268e3cd87989317262c470499b879a13324c5c2cb112e183416a887d04fa18dc46c87cd05ba014c310898b0f121b0c3cc86570ac221124c5c7cd115e18b412d8803003e262c12380d9082605d44ab498b843a266a4b7c60512c2163447185891316269430486210d12218c4d1854d11c216e44b749a391b222bc4d1866c92df26ac4b7889693570a6c188496f89aa095c4b749a592c2163446c88af0b12164434889a50cda19c42db856b05360a541c089ab10c608743e688af09c200241f28600935708cc16f8131026e133422488df07ba108c46d49a989ea1d444d3c7a50eb5269645788d90b12268e4c788db130e268621188de933f1c544cec7a50e05266e12780a90011266617b89978f161e3438c4995820e040c01680df01ba1ae600180410d6a1e5436646b780061ae435b49938ef61d5a4c8c6c70e3d263e23384790701263604e823c931725842c68989930a238a4c3c46308e60e024c2c51511c12586346861f12c2255a4c1c045008e0b7a4b9c4d509cd2586346897311ce187c46e85f10bc6236445789610ad215ac1c084630832236c19a83f49303000c1b686b70f0a1caa4b0c68d0bc625cc473869311b222bc337866d08c611cc1c0896112ff078c13181b692fb11bc336497b853619ba4bcc57106fe120a4b9c68d0d26187c3e688d912e6225c16782cd00a625de4ab83cd02f2133a4b9c68d108a1874471862110c618244b988e092eb18dc32b497384ae15844b8c4d50a2a25be316896d8f121b0c3a984e692d7195c4b4c62d12cf1e644b2c79b0f11258e02082010df71b2c3c986fa92c316242a585ef0d19257e0b7815f00a5257628a819311c5256e2938193034d25660dc837d86fa00222bec1890afa13d24abc957083a10ac46e49579232255620f88de92a71074216880a92a3242c20e890c929f21c428c8872929b21ac20e886c9297252449785191261252628e8515126d251e437851d10e52516118808b0011250e3df82570f85) (ReplayFast.packedGroup 6 0x2e361e484c88e530db42c187290f2a1d9a5c5c3c7099126fe4e687868dff1bfc3b686e88d2b26fc34a4b89890a102a5c3c4190852202a05cc6270172093207cc07701f12e162fc8690970710fc21d869097032cfc348818f0bf2092a5bfc0b108191f0644087c096fb009406d4b7b8b121a3a5bcc631158a259c32a4b77871e0e642e44b758a3a139a5b9c185034d2dc6350858d0b8926862ba85aa8d971b2c0204793884e2682365c6cb0f261b9a5b7c047008a0b8a5b6c5930d1d2dae057849b08192da61d683a9099d104e00b801513f9103620685f108252d9e318865896cb188c1a084128da30dbc1bb848284e31db4368426b84e217e41354af18c162bc25b1c42316c310a44064b5f8846106448c4b5d887e11041374b5b8c1e18444354b4f910e2244244888496872d0c5a7433986460ce25acc5250b1a172a5abc0fd09052d5625d8179136a279c2c8869296a702ac2074a65849a092c0568a64968f0cec5a34b51815203425a7c5cb0b9a0e6429d8380887b10f421d840a95d3182c5744b4d804a03625a5c393071e0d524e1c5751385289e18983190276289a5a4c2c9058e014a5a3c32b06a92d162fb868c96870c8c1928354968308245134b3f8c421a4c34883af0bf2151412581930b312cf616d82dd00a52cee1e484ce967302c406c4695803e01ba349c6950bda1a4a59bc5e30d192cd61d783a90b952cce2b0855d12612cc60c885970a0d1f063e08052965f189c3004b2d8a8e06e2595c0eb022d2ca61068b278046069a592c6310cfd2c8e0e4823a9643064c58fc025034d2c7630e858d0a092c6e2f685e30ad619b258cc41108260f842524b1780ca033c0134b158c6e2c4e22b86588e631cc41b64b118a76172a3a9c79b0ea52c3e2a68674961b0f7c46a4b0b81320fe2584c5f107e92c1e23e83f8960b145449a4a2d849e09340f38a2c9607066c12443ff8bf6143a1fbc3f70bd20ffa580c5ed04952bfe3ab84e695fb00941ad4aed865a2bb246ac7f311aa002257dc65713a616ca57cc0a10c3608f237dc561126907fe0ff86fb008128f62728757947a1d5a4e5c5570cad263e11583f88dbf1fcc46a89ca8d8f1b1c36f473f8c7e263c40b865f122e10bc39f88e88d9b1b340204a7189aa13ca4c7c63f0cbe245c2f285f71212190446a898f13dd29be14d8987812e08c24a2c099046103ee09c80fa8cbf18fc46a890914de109c47487f30c8a190c32085f90bca108c2148419125a205c4918987128a0a7432f8a7102c603dc2fc85e5128a17dc004822b0156020a57bc19304952bd605b824e95e709ec5774af18c2221da395c72b06d92bbe0a582f695db13542724aeb81621042574c60d12752b9e058824c95b70a840f7830e95b3082c2e6473f8c7e23544848a6f0c8217dc2f28ad88e5b1cfc35dc36d0d761cb2568c5f70bca2b4236ac1630da92b5e058824e95ab07e42ae8ad494d718dc15a861714d6195a56ac6370546195c563c9a505e92afe312862712222aee20c891c8f3319fc53486588ea71d4c3cc8a9789ce175c32b49f984460afc13749d980ee110407a49ad82e6082418b4823826601a402947b785362762046cabf011a2b1a3d1c0af081d023655f8adb01191b262c485690b85023641785111052208c56a808d105a0d043118add106a0f1c1aa835d0c521b241c087038b0e137c28246c9866620ac21480250fe918a624983e1081502360468add1069023620c882b08421fd456a8629105e144441488230f6e2a5c04685e709be26b456b40d3815a014a046c82f08421fd41e38829083220ac411802506ba1edc54b808d135a025c06946c382860bda069c60707f1023641487b70b0e2b8c04680d30a0e06140c9819110361b0c2e5869f0d562aec41c881f055a1c0c2e386a50d92153441b879710320a1c32b47038e061e8c4fc82408d870834029816301b5034e046858710521edc2f1861d0c4a140c1fc88391036112c23788370c62034c2a6865510321e643618717034e07bc105881f050e2b9615682f481a7170c2e384c5041a081406980a700a52b8e41187b7001125864b0870a95c30f741fa4adf840a014a56ec51d10612b6e55f8add15b6209256ecabf0a4220c256dc423105610b420e87f5105a0f6c41187b7106214544198a4b0156002256cc98f15a12b5e1fc808d00112b56419851510612b1e418852110492afe5638abf105d293e31f8a4e958f2b1c3164ad38a561732568c33307e92b3e14d8670959b083c103805295970f2c0294ac7958a20e4304860d0c1e1844419882d1036126456387f50162103c20983db068220ac564c42710492b1e2178429104a20ac1a08988958b182c3164ac380d2077c0294abf957e2b0621687f4957f18b4304860d0c1e1844211842b106620b440d882b104a0f6c058834108212af61a3852906852aee352869f106e18c441c4ab98c62195a55bc341149617ec2854ab58a6214d427246838272111c25246818d06173c3404ab38c7a097a558c5d50bb219fa557c9130d4a2432556c591040a172a555c16902d62282554c1e903be069a39bc78d0e6d19de30b82b5047919ce33985e50ced0bce12b82f2954f176432c4aa583ce069a551c57b0b552a86313824c93b31a744ec4a9f8682105254ec2870fed2a6e394836c9533084c1518260952f0f7c0044a9593fa)) (q (ReplayFast.packedGroup 6 0x14cc07186e30e6130e640c8c3797621d3a61ac0b707c6292a1f2c3e504421802619c8df068224623b3c48516490476152811d05ed1bd637a87670b051cee24885830e761d12618c08f0f0130be31b828312dd047608e82608e53073439442b389ae139204fc213013e0aca616c5890c8e1a32395c72b09b21ada615c7b51042278a3b2c2b50cf9159e2b3836d0ec930a63f888d313c505460a882fc984f24c4492869f12691cb621788da88bf1cb422f4c2585322062611c12504c1308622c855b0ca9307e02d85b2983b08843c14c1b91ee230c3f089e29833265c17a4acf8c0a2b3a54fc623153d305e2bb84f2982b084c11e4c13867e13da608c14705ed0ace159823c981f24140038778981b121433f4c0b82a60bda3cdc8ed0f3530265db856b114d301e1e084cc977324c447c856b17712e9640386410c862e92602c27b029e0bda601c08f1001300614d829d103d2ffe10e823097fb1a74354892c93ff27fc4554bfb97f224fc352892c97f31a6c34c892897ef0a7440c4bf5864e0ca43004bdf91e61a9447f41298c7a04a45ef4bf38242048c33f4bf1874e0e9433d4bef8c7a0adc2bf867c97db0cc435a4beb8aea141a5f4c2a70cfd2f9e1538bc297cb26bc17b4be385420c3a5f0c57b0c2619ea2a7c54f09ae139a5efc2b90cfd2f7626984e697b727442d64bd9854e2bca5ebc2a10aea1a3a5eac29d0ce12f4e2128926976f226c5db4bd1855e0ac435f4bcf8c7a0a9c5404bcd80ea02f25e5c153029620ba5e4c867000e1e0a5e3ca250b592f1631e8a80978718f45df41e98a0a142c0f4859a9783077c2cc4a818c2a2a025dfc6130af619f25dec3b10b65121e243848b13c50ffe1ff84149777212442a856b17592ee60038760976f001c3b64bb580821dbc2c14bb38ef62ec6110808f04612ebe04e8676969f2d3c5584bad800e1d3a5d5c3410a0a2ea62fd840a974f273433e4ba5800e20025d1c00710f52e860038ae28d7306ac35c4b9396be206413c881c96bf09ec142883c96ab185c11d4b438c3a164c2824abd826a01ec0614a9b8bca17dc1fc4a75879a1a7c2684a4d83ea15444f14a3f8c621e1c3c88789139a26444d18b2505ee0bd432c81230866124402c86c10e9528862c984df0a95287e2f38a74936f23d42168806917322e447a498b91b210ac47a48d1900210843b548cd90da10b43fc48c98ef610b440048c592a62464210880c9183193c22448bd925a107449148b9883a23c245ac863085e1fe2459c817085e23a244ac8951316200a44ac41f085e202a430c843101a10bc46f4843885a10ac40147d7881a103c31183448fa3088c16a8a4c872f0e5c1fe47c987320e541fe47c78c96287a3e2c5f3147d1eee2f285f707f5142628485ef0a1903c6078837a8f37001c3c0479586460ff23c6c625136d1e160248a2080131fac004477b8fbe1dea3bcc7ef0ef11e0e3df88608edb1f0c3b647818fae22e23b5c7db0ed51d8e3f387628ec31f8c3b0474f8f761d3a3a3c3ab15790e063e983808e271f443a3400d801a1c4a192c01b06490c6e3e3831a868f0eac1a3434387560d0a1a2c3ab06891d263e98748867f0e8c18f833e87031f241c04007800e0e02004c8cd00111dee46080088ef32344004476d912a00223b5c8bd00111d8e46480088ec32314004474f908600223a4c8b500111d1e45980088e271f14004437b86f60022192c32500110c6e18d8008864f0c9c004437186e20022191c32300110ca6194800880071c4c00146f38e261bca371c7130dc50db63a4836c80831d2402046eb8e921baa39ec7490e8d1cee3b6876a8e731e1439d46ef8f0a1bba36cc7850db11c963c287248e431e5454d46b58f2a1ad237cc7210df117863c685e08d9f1e6c367470d8f361c32399c74f0e7114e63bd85388e5f1dec3bc46d38ef61d822f0c7830bc11b3e3c085e08a731d8c29c44398e7a10e21c5c73307150db6397836c80831b4c02046bf8d9e0102001c6bf0005265613f8994944f005c5134ad5966a2d0a55bc6ab16a91ca61d3872894ff0a1c56a4a21809e29fa50dca21143529063118ab69417088c52046198c1a282a2bec6190af92ca62958b289663187459846c98d321b224b9c51512e52af61928abc94ef088c53b4677842619da4aec52112b9062e008818a831b00440c64583874e160a2c2c3a70b0912461d28490867f004c19f43bb87420eea052c00f0149028e00780a293af180c4eb4b2d85aa2e4a561c3af1585208e1d68822939f181c4e74027802a009a1e8c3a907a10f3e1d483ce817b005c05e40c3802e030a05dc0170175030600b80c08b330ebc2cc41978032065a4a8cb5f12a112961d684a487cf0c9c1f3433586460cd219bc323066d166e1d7859a89c30ca427044a7875a129a251c3ad09450d1e192834686870c941a1459d875e16721a2c325068902fe00b80be962f079459649d9802a2c5a085c10b13b11a0e1d68682938b005c4e247a5875a0ea43d24b9f8792014a5cec2cb0d420c5a5cdc57b09aa13d25ccc49909952e5e31183410a092bf61a08afc84e309c40204b958aea1a5a5c9c6210c961a5a0f6c19103d91ad635a800293931c343cd87a68f4b132447a478b8f16272433e47118e421c42385c7a50e1528be0348a2e972317d42834b8f89320f1c26345bb8b761a4a4dec7a51379) (ReplayFast.packedGroup 6 0x270e31189c2994f149c6704b8386fe2e0a30dc3a7194d101e30d8406973f2da45cf4c958c0e3462614c907185130ae4138c2a945b351c5164b1585062c525c2c61119292bb616e8b848a2f145c5764cfb8c2e33ea687c6a11a1d35163108d449993187c6644aeb8c4e2baa3c2c0450f092bd63138af499b3189c6ad4c318a4a3362601c09918612ff60498c0293ff2ff44ff4a218c8e28825a1c4df16852eb64248bac974722045d14ced8c9a33b22efc21f0bbd1d1e00d8746868f006c1a3434580360d1260bc5ed0bde078c0f5854a87b30f5c1ec80030e4e1cc419f8c169b03338c0614c9399260fd26bfc54d0cb935f6022801f018603626bdc38d07a135e626a851709cd35de0dc82729aeb09cc16081b89ae7016c02c85ae9ad30afc111824a93a327443404d138c4e33d250ac5290c4a064c1a08a150a1608241018d68942b064c2948a150bfa17bc0c985291a2535c64d186549adf15640f985ac9adb358463a8b489ad71d7c3d48bc29ad317f46b3434380360d0a6b3cb490172014a6b2c223031e0b441254d63849617fc2054d6186220c4c1018cd49abf18c42ab865499ff33fc3d34d5d89c218026adc3e3016e10526acc5610fed355e127813b049535562a685c49327264c2734d538c960b543474d5186320c441668cd49a9f273c3bc4d4d939e20023adc75b0b55352e347868d027e128a6a4c3df064d32661fd83f90656112c64c84e498df31bc1fd4d47802e00641274d45831e0b6c1254d43812200226a0c5571326342a69fc193049d34f62ae8ab899eb01ec67a4d139a26092c0d380231691270e1a08b971386102a69dc613055e160433e4d39872a173269bc9cf11a92f1615a8bc49a6b155c6204a25944a139a699c287109534c658b86969a5f155c4284d2d852608c2695c645043e0a541374d2990360a7440d8bb10f05349e3fb8d25850e291a691c3950671348644f81f91099347e44e81f91095347614c8bfe996b155c65a8d0a9a371d5c6854d1987f20fd404883229a2f1d543ce8a469a2b22ac12a88769a27005400c81a69a230afc1884d0f859a34362c8868e9a17155c684c4d50a26139a683c237177d34160cb81a69737184c5cd4cfd8c2633f2681c3af075a1a32680c53b0b3933fe4d18a4699fb15ec3cb89a709e933ee10982b5048513d626a851309e933e61b783a907560ce41aa4cf783f21fda67ac135017933ce04a83f6895b1e7c3978797139a144c2bd8aa3095a19ea678c6310c2615ec55c8c410f2e0bac5d34b138c622c4a57ac22515e92e862fa8bf4946320a45d0424994620922677c6a713e12f563028bd48a1b188c29483410a1933b6322864f181d33ae448828310712d161d583ad075e187c5a2841499d309fc1304ce78702001c193832519ba1daa395c4d70e55094610482031692014c056825095ff2bfc5234cad8c3a339a229c4531959034e31280d292cf259c55c4ce78b2e0b343474ce5815a0362671c0db025e035a670c193034e036c06b812f15bd337e37786be92fb180c4be4cdd8932336e30f840a949f1a6430e8a4e99ab05b466a4cd98b0e137c5cb4cd78b0e137c2834cd582ba014a1cdc11702260e6c0194cd38d5633461e385ca95972d646638aca999f14744444ccd82d20c6263bc2cb0c420c4c1888b8515852e0e21d8b8318ee1a32665ccab0cad332624c869f0d19331e2c6861d0d1a04fc3474cc58a56172a661c52b15a933060118358997f29a433e4cbd83de069a65dc6330aaa195a5b9cb73047d32e62ab8ab8996f20f42b08888996b1d5c55c4cb38932102c20685f707c602ec09d86908bbf088443d440781422be42ef84068e0f19f4383824093bb02644ee4bdb97b619f2658c7a71446139262ec55718b932be5df857b17b511362268cad8c6a19620aac2f505fa0524154815513c532ae2eb84e4970b04bc0998b849953175c32a45518aa232a2526c1f5149a278c654c6330cad329e2bf857913c532964e68b249947268c32e4ca18aae147c57d4c9f93462ae264ec5130c2615ec5384b9b8a262e6a64dc4e719331d5c32e4c9795720ab44d54c9584ae18b2649c32b09c92e165c2824c99230a1c17a4c8f8822102c09e8075017532361c9833896332efc2eb84f28c7710342088b190bfe04fc05c46398c7218ea645c3db07e9121e2bd8bbf0d0218e4243463b8c76278a644c09304611dce3b985b0990f137c3004c85844a0c92641c46707f132064d384f298ff17342e181df0b3931f63ad85b098f715642d64c798c86119c338475b8eb613ca63bc2cd0b3131d60b68c7384120c62638c133094d31be1fc8393066931b652a833498d7027424287d698d317fc1fc4c678bc21e720a4c2ab02920bda61ec27d18793196397871a98c707e42ae82f9134a195a630c1e10371317e11380eb04dd2b7e1068ade98bb2f1c2724c5b850a215a62cc21d0495299e1118a6698af0f1c1af4b9f8996134424e8b9e98ab1eec1c98a9a832b176433e40d39692092c126819501a5314e10e824e98a3189c05889d48d6b085410b86b4989f187c626c4991311312e3a6865c98930a6440e4c478bee102a622c67b13a327442d54c438b2a1a3a620cab913a7274c2d64c3f8c620ab430b867e987b0a1c41e499393261e7c32b46158c2a122433d4c3b8cae274c2d546e384c201cc071c25f04c2))) (q (q (ReplayFast.packedGroup 6 0xeb41b78ced052209bc2ff8227017610523d2c3ab075a271420644f5834606944828c6512120e7c47e857b0f0e269c62c818509ea23e21cfc3ab075e064c12585fd0a1d06960d28909073e226c1d588b90d462da46db87cf1b7d06960d188f90a3a155c2cf86790ca622c435684a90fa636ec3d2844b16f236d440381a50c0e025c06d80250da3352463741a58ca633e43688093034a036a6dacdb504b2219a6ddc39f1136068c2cf86790ca622c435683ab009e0eb40bb830b100e10a42108db511da23c44e780bb081922c61cf889b116236ec2118b6911e9373621188f49b93147447c4dbb9162307e2148806916323b447c87cf11e20f6c305863103460eac1d6851d1b921e5c3ce89a7139a271c562840b0c46189c47e88670af6341c27a47cf88020e7c6dd889a8ae73184136439f9b9a15cc43388f90346155c45887cf073e147430882571bb225ac3c887890f1e17642eb86330c6a264451189a30e5e13946ed865d070e0aa41558a4d13c6307c17e4ddf8b520bd26eec70b1322268c13082f5023a196421a8a4c9bb7068c2ab857310ce22c43e7839f04ae14746ec87870f221e244ce89911446268c11e82f505ee332c32e811f03fa07d41c389e29bb314745c24ba383f21574620457391f2068c5d185570cae1e743aa8dd911fa18942b94dd983462e8c6a04bdd8c1a25aa2b9c3ab075e064c2b9850f0a222f726e8c55b0cb9373e48088f09b8b156c6d9c45d0cb936c62ae865687ff0eac1d683af07fd369e1d683af05420ad46d389089a27092c68982489b5f18140498bfe98cb0eb41d7863f0c421a5a514c6451ba922e645c861f1bb124061d583ad16fd198e63285b08347198c48083a9075e068c2e38a29100e36bc12d8dda9b5f28a46d789b6928b181c4a24daf9452201c6d88905075e0ea433189010346170c2e381ef0d561a7c44d8909109236d44338dcf0baa23e2514cdb1120a068c6d78cf9075e0ea433189010b861a7c48486ab113637442e381ef10920a1c51488d9083e23c46d98dc510ce23f412b8ae50a361c7a6d7c1a31b5d376e105889a9bb323d41d583ad1172108c4c488ec9b9702a41274db1834624041d783a90cc636c42e1498b8c4e2b9a0d1c66312020ea41d78dcb120a262c35281a29baf0a8c6024dd5843e01441bc8dd49317262c4804dd5837209b26e9c295046136e66dc89b69b670eac1d68db29b9f0eb41d782a1055a242434f869297532ea42874dcb9b9e372c48088f50a4e14ac47c88fd11b2374c48488490ac234943ce87551af1374e331890107520ebc34f81a3834617226e8c60b048e1a7c4844dcf920212a44c5c52b1315373614388489b97198c48083a9075e226c295820b0b921aac4c54dc99b9209dc52388489b93273c3a44dc7865a28e25aac21316a937161d583ad0c46262268ec0990c0e34726dac3ab075a10842148db49b87181414d809b17fd37062f1866e9b730eac1d68db8968b181c5ff424787560eb41d786090c161834308860f121223f443388f10d26340c5a285f5048e143a6dfc8f11967187c6594db7875a0ebc6db4dbd88de131a6ddc42111722da44034db996fe22e25b4c17716d12e8e1bb8379075a0dbc1d786370c622e8c59689089b6f0b2c3494db591e223b46d9c627131136be514898a8cc7240433185bd1b5e24146d8c6a5131626dc514c02514512cd60fb89e28cc72404331819d03322cd26d7c37906de194c2b8466386f20dbc33185709b5b096c17a4cef8e4207c40fb86cc9773095c6d64663920236bc47e8db10a9a0ddc1bc8bb91b6633bc3318db510cd198e3318db90c0a08746db82309b7317cc2f1862711e21064210823111da025c403466399de36bc47e854d0cca198c6da8867043a340c4848db911b214ac59a81a11451340e3108d029b730144027867905c2092c313841f11e136d628a889b170a1e24511897299df0ea41d78cef0a560a6c3028db49b6f093c03a87489b6b23643a48a0f085e201a6d9c2950c8a087c30282730e9201dc1184db180a20de40dc4daf8a4e15ca6d6cae5134a2ae267cc8ed084e33e446c43ff8c460ffa6d5c70d0e0936a61628da78d3a1a4a6b0c69d1a0531d61478c75146635825e3cd571aca014a2eac287192226945234241978e342211cc2410baa08e22e8c5dd0ba208ea5c4c9a7139a32745f0833b17113696326864b0b35077e0ef859a9b47288c51c496792ce2b126d0c6450c06276a540c6311501367e2ab84ec9b3b0ccc23d83f49b3719bc1cc86709b33173c32b4061822e0464030803296ab0ad45aa4d97843e08c24f0c37513c136466cb88690c0e36426cbc42310da05c421484270ff2218c6cac09316f92f1e2bd8bc69b2302646c84d938bf2343a6c8cc1d0461363e2e583910b8936362b48672836b0b040da826c9b170c64189820f13cd2dee3238b7a9b13082c18c40ed8c9e03b41374d879aea09ba6c2c5690cdd2d4e00a89cf06f91b6e1f18b52814b09c436d80a48abf0ab443744558abe115432e46d18da21e92328cbf506fa0dec3284d2d812634b2365c6cb02ad360e1ed8c8f18dd2fae0c28bea918303b44604d5b8c06119c3364d19803e0342256c61309592e0e3248b8298c70a1c6314aed8c422bb24ebc3db13ad338632586470c922e8a2b9c3ab075e14222b6c56d06ea15ca526c1fd1499) (ReplayFast.packedGroup 6 0x1e026f7c605052a2ffc045876a9bdb26144718521125d261628d89849bd70df46304795864e1e526f4c01f02ce03426f3c1bd09cd2fa631e8be8930f181c4c34de58832213219ec33d104933e600a8cf89bc718940c98c53015202c410e8d570496351c3028bff052a0b846f0c32903d631da6edc145029a1afa044c0950111374e3028dd29847191433741df8a16142426f81de811302243c049af980a26bc5e748c187ba2302089c0eb02251b8e61186e29bab181c63743ad844a0f8c05b83ad0105373e3208c86950b02645424dcd81222fd26decdbd0d21372623c8d8a9b7f0f2c5ac4a57815a295a128c19304a133463248cd096db191c5b64dbd8942014a6ddc20f0b9936e6324849f0d2d36de3258c5e9b6b05cc0b080529b5f008406c4da98042036a6d3c649093e1a326d0c0ab01ad36760c880529b17001c4004d7581aa036c057801f00a535b615481f505e9359e00387609ac3226c4ad4d518b2e31da036c5c300da17125cacb950b5d02e602988490171340e6a388490f1933b60108cec99f300840294ced82ce036a673c4a30d2d274e4e9865699b3184c30b88708e53348c2e345318a621ca266ac9a316cd334624f8690996714ac6684ca78c7e1a6c3464b918b1a2e42396c4290e592e462938b9098ef143c3a38506969311845a44c758a4e16342844b9197223322636c5fd032632142854c658d3219c2587c479161d307e10889310a422392129c2d50446094a108c5230a3a23820d2c3e9034a0842604c29704dd2f1e1ed8d9c96d30f8c3004b4988da001c192898896830d046594b3d800e1daa587c0070ef52b9e1c08adf800e0c8a566c0070ec52b2e1e58ad4956f16346644a79844629e2546c69b0d3e24f2539c58d0a4a170a532c5251639297e3258a3784461802519c8a70ad23022517c56b077e170a516c01700361042513c59100a5285663b8a3693cf0ebc5cf49db802e006412449b78e7e276a4dac90d08ee20aa4afc58d0a0d013e0278c749213013c5e34905809e2852480c04f168123f60278d5091f3013c6c54251809e094247ac04f19cd23c60278d6691db013c6b648d9809e2b2a31dc04f0c7522e60278ca69163013c66a40d3809e034a44dc04f15bd001e02780069103013c5a44867809e28ba424c04f167920a60278a8c900f013c4f347d3809e2ada3d2c04f144d1e360278a648e93013c51646d5809e2b32341c04f0da9198e02789b48af3013c52f4573809e28ca27ac04f0f19014e0278052875f013c4af43ad8d06103a1d5c2971b410ea663683f4873f155c61d437980ce01b40d342f3961e1392123c525078e0d52108c915106e11ec2348c0e834b11f423384791461068e111824e809f013c0d28905048e182c308890910ce1a6c6dc404f842223b46e681a31b9208444768c1f042223b402781a311f20bcc5b4889b1bb2219c20c8dce85e70844476804f034a2414354862d1136106412b88f11202219a108c04f034a24140d187d30c060bcc23782110d521a6c44d890906f2236445888f91bb22b14433825b100e009404b80d707f202a41934379834a2414179846f07520eb4217841f0992201c4788579019a275a179c9b70346013c1d582f311e2314443388f91bb215cc44d42f3883a23d2108c1a5120a0ea41d68dbc80a3198c17d404f8f2226440d1821111360144027886705e62204424836f83f209e451442f3834a2414302836f19da0a5427a8674809f069448286050346167c1bc836f009e220467682950ade19d2027c1a311360694482884903f21e444c88787139a097413c804f05e6242431f8d030d3623d40a781531052201c1bbc29d1b5d01460d289050c0a068c108889b0f2226443c389cd06ee0dbc1d788ed1172220442481f904f21e945148867043a013c4848d030d36199c23f8231011e1d22027c8811136068c028804f0cf22f9c17088fd0c4a0e7a514c25705460bd23d2c8810346226c3c889910f0e27340d2890500a2013c2f6863f0cbe1e941708be705ea23f412b839f10cd22e60d28905052a087c1b78ced0c0a01440278379046206e40858272875f069448281a311360dbc23e846f105223d40a783af19da0a5445c43af9052068c440827b05e607e442442f3834a241417982f9075e219a45cc8491baa07e41428a72916337240d147a5834a241431f864512120a9c440457987560eb4206435986560d6229cc62704462b9a1ffc5790a710ebe15082a718ca2422108c787133a069448283ad075e084415087a5121218fc6d482cb1ac22204433861f042623c41ff87cf84b22be23d2c2110cf21e9447881a5120a0144027837906de0a6c30287cf05c633b410f82311aea01dc3a447cf87560eb466c87488f4b15cc210880687ff15cc4034211834a2414108857307fe1aa44db43ff87fe17b42f181a5120a19bc27ac1a30b3e0de41b7856e87ff069414d8904842308440d2890511020a445144211842213d44338787139a26740d2890503460eac1d683af0426369c2b9880704b22be411e88f1013a10541ff85f711fa1a5c5e189088ae706942b98904842313d43c3899d034a241410885738536181450787488423061443381a5120a0de41b7880704b222c44408ced05221e9447880a1047e08442b947a58f4a1f3a458c1a5120a084c6d3823a8f9f069448283ab009e)) (q (ReplayFast.packedGroup 6 0x1c40458a470ac21e8437b86f9005207040c1881b052605ac08941838c620ac4157845b005a00bc0158bd10d6e13640d7818313c60f5c3bf4d1783520a9c150821d13b6345c72e8e6717fe178c2f2824b1bd609b443d4d17835218c473082e7054e0a8472982e51cd218947388d17052622244458e6d948e1d5e2b0875712e5345e1158653053e20c468b8e6c9ce308ac32980fd08b60a7c32c879d0eaa39b64ed8e6d14ef02a41248a77033639be34180d09cdb1d843b18e6b8ac225ca734c22b043a276c3c6801f02ea036a733c21d0542022c20c8e670c4e1daa733c24d01621daa0d4c6311cc20b9c15682a705421fec3fc821f03520a4c3fa845b0cb21e743aa880f0ac225cc4088af78c4a2bda0d4c2a70ff6087c15687f905ce0bac150880f148e15843d0879d0df21d540e089730352204413581931a25399614a88569cc70ab441d4e61855a1fdc41d82a7107a0a8429c8de49cbf1d3c72ec21d0152283c2f1824c9c6320bc5e58e309ca719e41728e5297d726744e68b5517d619f2052c25b1029003e00780a49cb709dc143828918711c1e0e481cd0e0d395e1f180b7081d29762ba8a5c94d329a432a4bb3853a2eca729c1c516c539361a0886a9c8f08843a74e218a9206e270fc56b0ce537f6695807710010eb631383ac99ef1ddc5de4cef99ee0bd253ec64514f92cd665d8b349907116c70f48bd8c8a0a5c710463b8ad2362a0aac42d16c620220a4c14919de05520e2c1c50c76320c6fe88bc990707144968423122d18ee0e2892d0846245c20e8e4d124512ae50788d4838b18ec25588a1190624ac0e28dfd1522025c436825712ae009406d89250286213c716c561192d27b63d389a316ce112c1fc41c58956320c450863b10da24ac48682ad04ae10643c98951004a2a440e2882f08b6387c0a18df701b5071612b8631055a1f7c3ee88f30126391c06d80d7038a050c04e8a3f05ee2e1438a8e2d133a273449389ed0471320e31d84ab10da320c44382131cae2284729809717260ab412b86d101b6035c0a1809d133d3966110877a963315ec4d389cd1631394e255890d114218ec4368c83110e1e4c72980251436254443682ad1906221c109879304ae395c417827b109e249431e8341124e135428a8b850f0e1e443c4870b137a26445118ab307da0bd40de84e49caf181414e84ae990718146414e538a2214a42958b85124e24a43c389cd17cd320e14a84af941e1dea255c4ab095e394c6fe8c829ca712ac2578e4d1907107444f4b078c060f7464144af895618ec5838dfd095d253608780da895f025c728894d1ca60ab4303809704ae255c257802513ea2d9c00b844b1cab35241fc4e53883a2482728c60704ee353c709c2771b2e30f26fec607012e0f6c1fd83f91c960e4c6fe810f090210ec7294dfd8c0e0f6c1fd8231139e39425a7c0970da2384c1ef8dd4960f12ac31d8dfd04ae12ac04b8e191c9a18ec5838dfd055a395401289f501b602740a182f70e2a26744e6823d0cee2d3a72ac4ab12ae393604b860307b60fe42338e4b1c9a394e71a8e4e9ca317cc51683229c9f1b447094e35800a38d2726c1330949266612b89990119392e04b86d101b537f64a68dfd1c9300944fa80ab1c2537f62158862960f180c13b8097046217fc10f8b0717252f9619a8c8a8957108c44e863b10d237f448a8d3304ae18c415684af0cb212ac2588be51649391e0498ced19c6014a257c7970f4227344c884af164939165078ae29c87283c3c14e41941e1daa71fc0d71c6f02ac3bc4bdb8ab22f6a6fece370ca6108c44e82ad04ae10ac4a888db13ee38f413b829d052a20ac441863d180a37f438a89cd0cfe1214558890f0c322442538c51514e138f650787809c77283c3b64c898c0a3222340c3a7074a1a0271cc1f9107538de31d842310d138d604583e30156035c01287d69c47087c7114d298c0a34a2719c14f1c630a1417b4e2f8db2028a716c2ad0e2a2734592848515621e4a635cc6b0cfd38ae51c88a4826f09b409b82729c53349441d4e27829e115c70f4e2590ae09f441e461b8c3618e433e4137826e03d2711cdd301161e0a696c21f1a5938863388d9b0cde11ac5d4c5690f3506560e481cd032a08ea558c9cd133a0d045b2809d0c4608e411e81850bb22ac433e84850aea2ea2587c467161d387e14489ab16cd387600780110471386e2eb896c9c33087c6e94e178c62308430d405b80b61b2a70ac007115d3846377818c9c0703ac62f85f70105378615682a710b5314e3688e0d1c2518ee10e8e11002a007c368863b0c4a380c0c9878d18a6355c0548de100a51b460128015012e181c368463b8c76189c4a8463b9c2200941a2863b12a1384e04b860701ae005c193832307f538467068e110c4e384a708ce0d1c22384e3bd841d1c1d3846192863a9c1f1dac706c08b0152035a506ca0d0649382e3018b069c13226c0d34e07802a035a583c095160d38162958e048347005c00c80490096276c0d182e080bf017c0194e0587960d7231dc0b10c75380e10e8625016237fc31d8e0181160c926ffc6270162035c06a80650e9137f63c38791139a264433f84af895e0bda387c5e10e1d32162ff8c8515d537ee04588d499471e242ab8ca29bf302a43bd4df781161dea6fac2f705ea01640f886ca9be729a46924df18116) (q (ReplayFast.packedGroup 6 0x60a62dc14d05f92dae21482b3856624f440a8e5316d6316c667c837084e3a844734b6b902a333c3f789030fda09047298e5f10ea1064213892111ce009473b88371ce224e4294834106ba2dac1e48053155206442844e718a3218b43c387911632264419f82f71ada1c946ed4e6581161de272fc8150cf20b946d18d16999f205415082a7055a223c43a85391a2d32c67328e5e85670acc6588cce947f18c43c389cd0cfa1e444c882411ca612a420c82f5039a28fa658ce53056618c465884f5106a39dc0128ddf884e2392658ccb105661e5c4e68b25090a106448f8e35001132c61598cb1199f10a44094cb185660ab4439867905ca368c74b478b82860ec426742b388520aca2d0cbbf09aa32c2159c6310cf20b943578241199e3a8c56382b31c4a1e2c6b286570b42377a6b2c7970f4227344c8867d0b4a0bd23c5c6310c5a39f43c542b384822b1c1598bd18a3a2142563c28703f22b1c37b42b3848218c47298e950c5a1e1c4e6867d1cfa15fc59284850f12268c61086f7177e2fc4511899d10a2155c18e8b79089e359473882b3065a2f4472dc0251cee20626b2c21f1cb6178c7298e9f1aca351c21382d30d06014c59d8bd09cfb18b43c889911cfa25aa751cea31d4b14744074ea3848218b43c489a30dee1fda74ac63104820a2427a87970f421e744e68991138e19f417a85a50c59333e72982a1054e0ab46678e950a32147443784271d3a203c40e887d1d43009473b4e95848218b43c489a30dee39c474f82411d2a18b274fc2771cbe1fda74ac7891346090474a4ccf855a0a9c1508631048213d43ce89c70c5a146428e8ccf10de3a7620c83e904462afc40785391d37092c0c9891c8b431c5438c89cd138e19f42d0862c9d330e3c2414e978832247a74ac6f70c6234bc4b54e938c4e2b5a748c2950cde19c46cd876b0ad2118c0034e8f8a7a1382159c4e5056613642e88e8d8e421bb40c64e8b8c82190c5184e8985423784322821f1a5609b4338866f1b3611042a08bc89d0f19bc3388d9b0ad2118c6b34e858c8a0a5433786711b3615a4741c4631b153a062318a3094fb11dc53e457982de15e2091c1230d9539fe5cb88e69cfb168c17a4e7b84be37f60c0818c863b0c7419084e497470a1c5d1424184b60baa0ccc18f0332090252aca55067109062e585cd0ad21672073c5590a260902059c0b301ce020a45cc4730cd90bbe01288b885d70bac1778dfd174132f60a1868305f2064465e4e798b1e014a73bc16b0126036a6fec4271bfa0fa473a8dd38832374a73ac0250a5239ce1a08a1a9757188c5d54e718dee20ea63dca0f0e9d0bbe175802918f60bbc737c25710e1399e1a38a0885df0bbc7378e530cf20fa42138e671bfa31fc6d24e6f84ae21ca63fc0250a560f1c3528c571a460ce41ba8c7e9ccf109c6fe8e5305de095c7334e69815e0362733c02510e621bc29584d50a2a315c41d832b1a4a158451e42ef85de369412b857b0b3e21bc4a38e2310b62f0c3d5872f07ce20ea6fec25710c5374e12b886a9b4b095c43a4d57941e1d8263dc2eb1743095c3fc496f803e036a1f3c1f918f50bae1758e530cf20fa4172821d12de109c6d18bdb0c4a064c0d1824b049e355c0548ba118ee07ac34182e100a6007c6b0859b1b4a0dfc1f384a70c0218143578b3b1a792f6e17286791b462aea5d0c5e7174125be175802912de109c33c82e51b462f6c31e8dd3083237f2730c74f001215644b94e018a9a25ca6fecdef110937ae302887d052a283c4574dd391ce009470687789b4708746ff8e01195d2f6e2778e5305ca0d1c69e80251412252c20c84ef12362f34426857b1a422f6a69ec41911b92986142814d14c1345e20c892099e317bc2a54caf843a189c6ff8aeb0346022c1934a6183ee0be24b7c2eb00520bbc213863109de394c172896f09ea2f440128e0d001228241a380b114c22b8a5e8c8e11a4a21124b7c4ef0cf21e5c4e68b25090a10644b780251c1a2f3431380b1081e068c1934bcd868e247c504c52b141125be1a28b7f11b90bbe3188bbf0f4e268c37b88510a26155c17746f7850e34f227ac28912dd0bbe3188cf105de32ba18fc31f064213ca175ce530cf20b9417588150dee204427a875d8c4a08740c98d57049e092c0d186a50a4e358453b8bcd1c320b840238027078e2f4237bc80f1ca6044c409867905ca145426a8427100614ac1e38b870c4e068c53b8185031e1bdc1ae8c5706760cac27b8da30eb92f460d1824b1aae226c02981eb0b95044e3fb8519101e07e408942eb85d62d1e408819314ee2e1a27ac427100614a427a8341170d0f5e19684ec85d70bac1eb88128def008c37b880087af394c54e8b87084e200c4078a770a2a0f5a53bcaf510010f5e1e3852b030a35641eb46f780a6126c72b43d789aa2ae43cb879d134e1d5427b8b4709c90bae28c8a9d19e215743fb42b1889e1962157c57b0a2634d20d4c57b188100a61568029035206be6f087f91c4621d20d4c029054e0a8472981830352397443d8e5d13b608740d78dd30ef106be049877906fa0dec3228d2b04da03d402681b883530a844ed82a7045606a443d80a90492066c0c78e6e835308ac4ed829514ee1de20c1c7fb102a37f470c41138ab20902014ce6105ce0bac1568e530c6206a468b8de10f7a219442f878310de) (ReplayFast.packedGroup 6 0x144c2d04e8988de3252742c3db192939c66a18e189ccf2ec43c04e2d8a8209ca713c8db00b623926acc2951d111cc620a89c5089114c655c8b67071210cc29845558aca15543984d3f81221dea26dc4db09e5019e03383d097d7185c5f54cef82861c5417b4c6b939a267431e8c6b0ced33964e78ae2995f087c149894497b70ab47134bcd9a92277257fc9dd10692b1e1438e2c94b7158457f49c9958e212a3bfc16319c91dc6012853915ee399a39bc56b17491c3e26a8c988de7009463746e18122200229ac09307e3022c57142ef843a19e41f482e50832109c55f81a317b60fc46ff82ef11b90fc633c808b064a32bc3b5436b953a28fa0eac1d50c160b9433c805b1ca613bc1b543d58a563a121b5c419084e368c46e80251799004e009801109ed075640a880f153a18c430582410a2a35645ee4105810e1c5453082f705ea05140f886c100821d2c3b886f101ca1ebc38487111cf5039633e867f0b060dac29b853509222acc1ea870e810f084c4ce870b139a2d54559867d03aa14dc73d85830de61dc2005c6311ca612a4120805b0512320c22d84f5028a05343cb87a10f3a27344c886e50e6e19f433f8ae5039a09c402086cd0e8a1b843b7858306d614d424883d50efe085c35a80e5010e0fc40058104928f0094504400f824a01cc007405b8852016a2d2c6251a7d0b46550862713b602dc5fa41f58a9213820c1c645052a087c1368d2b0c0a060c11889db00ee0df20c1cc610491016e305805a8253088c4c58e9a80b7167c1208b6b0306169402d81f50e2a1c644ce870b139a271c04684190c5a251c6ec8519101e0a744448c8904f204a20fac05b0b4a0b4472984a90b3e060c5b5824114b633bc0fa8c89139138e635e86ca9913391c64449c98482167c5b5818300b633bc3fb41f584ee0bd417b8847107a1ee441d81fd03ea084c31e86cb13923a72677c1f905ea09dc13c87fb0c0a283c43d4a5b903620741b7881880b70904677859f16d6296c02d8297852e087c6444a5b80b609042cf8b6b0306169440c81f905ea09dc3028e4480b7296c02d8be78e32271c6ec880e80b71fdc2cf8b6b0b4a1fd414b8e5308ee1ec452d82410306191425481f905f6181433a854d1d4a2b143c3878f0e5e16b44e6857f158a1e1c3c7899d0e5e1af402d85b294b7167c5b582d11c461fe235ec11f17e6176411e45a58b3e060c1208a5b1c722d7c2d287150e32267438589cd138e387434084191bb2109c73888890253084c31e867717de39ec09486f10d7a098403980a28b4b38e452d859f0306090417a82f71ada07e441e81451c72167c0c18241042618f45f38787083218b428c85a50cfa1ebc38487110cee098473d80730de21af40514be7933a1c2c4e68e1d0d02376c3778be71cf7084c31e8e7b16a938e652d82d10b3e060c120894710b61e4413d89911c720bd252dc24114b633be38c89c7083218b428e859f101e109c1f4894b123639d4470494785a2167c4a34b2184ee39f252dca5b16420a1413b859f1cfa2daa52dca5b1643167c0c1824105ea07e43fb859f1d2a2daa168ccef16420b4438c89c70b3e2dac1208eb09d3b1a0441e87b91d590b461688cef0b3e2dac7558e9c95af064c31285f50bf22b5c63b4e9d85a22c84677859f03062dac1208e9d0f52271c758c37701193a7617a81f91d393ab631e81230cfd0b46677859f16d609047568719138e0b445624eaf81522b8a756c2410b3e2dac0c18cef16423a0c0fc82f504ee18141bb8e449393272408e4eab86ee2e4a590ccef16421c644e38241158a106428e867905ca3aa66d1891a964333bc2cf8b2116be060c12082f503de0b4c1208ac50f0e27340fc859f16d63a7633c82e5107a2f9c4298de31d0f022c3a74cef9ca612a42cf818304823a1c6778e9d1d473a943164e9d8ff618f440287b10f0e1e444e6899117de19fc09182790fed048e17b82f500b2048a677cea51d0e1fec13d859f030633ba743c59f16d62c846f787f487b30f541ec4b3583e22cd20ccc19d03313a160128e849633181458c48bd844622f2681c6211a052bf62948afc8ba70e3c1c8867287b3174c1ec4b35850e2cd230dc6810c352ac630b8ab08333064c0cc4e8598a6286a1d4c6030751016e1d0805a9b9b1a947434b198d4a3a12395c61316310c86190872a9213181c6e648bd9a8e24221d5c3ab117926be15389ae9c07089c70142518c4a0942636c5f318d92e4630f8b9092e318344b848f98d4223e2059c225016539de0ba8b3a9c0b008c7024c658c7e3192604c645181126de30189b694bf188452f4d918532364268cc1731a31395e3138e5682ab12a40aa4b0f88de2c3a6dcc61f1b71369e30f8da684a718841294a798c4229e25b6c61d16d9307610e8c1c9bdf2ff470c4b219cee2dac75282d18a32147416842d38a22252c5908c1e85a3088c72983e908323a7455f82d305a2351c0298683003e03640588dee9cef2dac0c18e771d463a9e13b82851cf93a8e5b581831cee0904316879113220bd474ac1f91d070a5473ec60518f539de52d8cef848218b43c8899119dd060e15682a716d6060c658c7f91c46216a4a3c241128e18b20c1c2a716d619e417281830ff6368c20c888483070a9c15082410306088c57b86530c0a0a546588a0f0ec21d8c2ac89709cbf11cc74141838ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x41602d860b0c7a084c082421b8d4a182c28a862d0f22264417a82f714c207bc0f88143028a1dfc30585150c5a1e1c4e68681133a38743c48a2309de22b41a2821b0cfe34f4242840d175e37aa159c2f505ee07bc0a182179406118c56a42018052066402d836b0c160bac0728937084e389c02d8e751d2d039602d860b0a2a18b43c887891322288c17b8dc70286389c01281df01b5002e020802903320dac30582eb02520acc00580e5199d053621388e681cb039414384271cb62112072c60b05660bac25480e504021e444c8814c840318b428a85210ac5053630582eb05ee1fb44818787133a273435e8df510ad039630582eb09520394316808d0a4205ac0a687150e2e27344d18b251a4a2d9c242844b171621120a6c60b05d6039420c862d0a2a18c402d82f505ee01640a682ef0f5e1e9c38489a316ce2ae41f584e30d9e085410b820100761c1c0ab80a30dae1b9a100c05904021bf438086ef0dd606340ab811f04710bbe02c867d17e60734177414d85ea0bdc02c860b148e07c43cb899d139a38743408e3881cb18c430587870f2226744e689911c3a1a04592867d12ba0bd2005c0e50a221454290836900160a2442b400b8af212a417a82f7029a05142b1860b0c6213d40058797039a2e9a1b4c3690af31c5c4d184f50ac724e44738419004a35644904369850a12a453082f505ee07bc0f88145001624e447383c7004a28240d38c570a021ca2005c60b09ea10643cb899d139a38743408b2504e2002c3a2836909210396305862d0f12268c27a80e510ad06563408e1d0c160bd417b814d028a06544b140e58c1618b43c489a309ea233c3c389cd0d02267470e8a230f2226441428a6105ea0bdc0f8814501ca086e2eb8639065e158c27240e5939a182c33f84851a2e38d43bc4041805206641b5860b05d6016c094887300820394694821a81cb18b428a80e4843721d43c489a31c51010602d88730c1619e42bc88751c46216c31e80410cfa1e9c3d48a23138e18b437f80e58a4210644388de110c501062bc887500b621cc3528575008214442908863078e00942e18d2318ad01062bc88751c46216c31e883b050a016c439885f0f7a2194254860b0cf218b43c387910f1227344c88a2314c20bd417b81cd028a09c402086cd0e8a1dbc37f858301ca2ad410d821917d91bfe2778dc718fe218a2bcc05b10e60a242138e4d10c513d631884f486d7016c09487f910260dac35285790fea11dc14e8bd50c531cdc339457982520b9430582eb00b6204c1b580fd0af21e24511879113221e1c3858b190ff62d7c3fb863d0426021c55984d50a2a379c17a45798d4a18b428a8521170e20443b8880286d7205430582eb0f621ffc402800b0fea0dac02d88130c160bac31685110a2a14845c388111006188c6188341078e381431482471412362c00a8475072a2a742bc8715139a1d9c558457985ee0bd40a181ef0992171c24d8e78801718c402d860b051213d451f87970c5a1454043800a834703ac2bc419985ca19e43ae819903450dde63f81d5884e23820d1c4191d5106663ae81d50c160bac02d8029025219e4172819903461bfc33c82e506ee368c55f8347084e0f544124abf8a6a378a37fc79113221a9430582eb1d4e0bd417b81ef0286109c37f877f94060f1c2318cc28dff19e41728da31a790b4e2b48e8083471d7433c82e51b46068a0efc08b0011068e02d8e96833318b428a8419157e077c35285110dfe068c1e380250efe066470441df8a22252c60f891f05a6064c1a081de8ebb07540148129101e016c40986a50c160bac33c82e516321fec3fb863d04f22d1c31687870f221e244e68991144619f417a857503de1d744088dc71966200a5a3c5150eba20424aec1cd02451bfe290895d11ba2bd445742ef84021bfc0ab41d5968e182c15981d505dd262e002880080530a8415382ad0052262c404888301e221a24c5c029055a04a402d898b10e61a946954de190d600946acc341141134ae6f082ad0c0a35624c5c029054e0a84695898a94db1a945364d2b81e2106475a40f193b60ddc14a8d2b1cba03c40c180ad01e9262e02d8029054e04a43fd8b1910251dc61a08c311cbe3a52014c0290253182c33c82e5038a394c4044029855a0a9c150860b025200a4407890f10de222415982230ee100a64c58029050e3a7c7314029931618c401481291d720ab415382a10c163aec4418869043e3af44b5856110953af628a8af712213aee156860b05663aec726c83b0c62182c2b0896b0a2a21c401284191c9a282275cc809055a1fe45a3c1d5168d04a609488e11d6f109c4874129855a04a44c582871076262c1438e9f85423a7a4c5c2ad0542245443a821d03aa3ae2094c029055a262c41d898b1096106415087f705ce0754094498b855a182c7598eb71d76218c4c588749d770a840ea82e7083204a275ccaf7127104a615382a102523ad275bc60b102a262c40141299016247431281289d6b1fec17388849d67182c48a88db131718c429cc5610a4225aa173c21d131500a615682a70542182c01482e71012243c4418869122a14e41118af71216244465a89130ee23ac620f88da990332043c34ead8a263a6a755c645052a19d25e6c60717993a961fa8ae786662b9a74ec5fb19293a6e2bd83e69d2b0f1c7028a588b43) (ReplayFast.packedGroup 6 0x180416b854309f6166207ac49907b6286430f8a2d189a30b45a48b990eba131c0978345079a36745c840b9885224540f2856308520ebc434869f152610a424c884b122615741728d1f0c420a1c10e86ff1cae351405c80450e62195c317863711060b545968af70b322c5c1bf80f48e6308743d0879d1322271c64882a115ee24442d7c60d140d0ebe214884b05ca10b4486869f1226347c210890b085229fc441864b0aba0a1c30f8499075e1a5c1508c910e5a1c644e38b850a2214645d58910875f10a445b87d511d615d41d787910f121e3c4c889a30e5e35b417e86570cba16bc0a38385870a05421d7c4291bb2243a0f2c1e508520ebc2b1c42d12190ebe2148a930932395c3c041e588522454425828705ca21a4216890d075e347c53f8883043e158c0a1814b10560a4c549864b0852187c24c8a8903ca0b645028b3b0e59158e2148869018a0bf438c84210e5a271c4858b41170a146448843af885224344348611122a212c14380c512260ebc441863704260a8c4d88af90476242c0c2861f09322e446168aa115e60bdc41581430ac61cdc3cd83450c9211943984aa18e2e268c32c844b0eba1cb21d7c4291226243448a884b050e0ebc549c42112150ebe200864b085212645448cc905420b5c16c8a05008608341e683af1056052c17b871713461cb426387bd089635fa545c9cf0e9d0b4629583c708e20b42536c19318e929860ce8af494bb01ac0bd4a3f865613b24cfc213133d289e2c484e093d70e1422f49e785ae35da4d8c637050e1c144ce870d13461c544d842d1955a279a0c1c605044609bc168818293570a2454742b385661de20f2c2d704da079434b499b9a6209b24bcc83b050e21d24aec00505661fba47acbbb0ad2215245dc443094d03d63e8826d052603d245cc6051271217e302892090b7014c4148d0c8fb317a42f1840e8e8f1d1c1ab47bd87962b4a3c5c53b0add1dfe29586c884cb2a2c24c861f194e07ac6168ab70efe09943b382df0e6e04ec1a284150bfe0f8435742658efe187c24c8c2d1516100447a846307c2112413286708eff15ac45c47719a460d7a398c3e1093e1cc23b3c13105bd1d7634f8b8e8e6f1a7c1e38499099d1ca616a824a8e0f0f5432b47019356195a37fc21d1a8d158e23a8c06875f0ebc4cd84650ac6162447a46fd8682252a375c887054621b2373c5110a2a148473f89388daf151c0f285988d5f0e040038bf48c7320dc23a892a830733d40c146339b6e1dea0a8c6350c6605422bcc8ef06ed158e1d78475133513d634f86910d1e1274513415193c629340a844e3816e2a8222ccb1704e90fae22389ea87ab1584492437791761f644f1436b8a8e31821b4c4591ba10ac631a82b085df2fc43188902843308640d68ab285a71a94322866f0ce2366c53e82d285d715a451842b3850e1d3a14bc64d1c59085e0478e02833338941438a9282531064091c42711b9010631887a10f5e2ae452e867c8053002c4048041105600a401dc605053a38f2014c00b122a34cc005884b00162454020890f0faa23ac4048029025212a43058a470f2e1e844e68991164a0664091803b1be901060058809005204a40208ea71096243c02081990436244c30586790c0a38f414a88830c7a085c434829711b614ac1598715010e13bc63f4297842618f410d860b0a4218b43c387910f121c2c043899114462acc17a81bd1af1085e10d89130cf20b946d1890b042e0d1c1ea8eb08437182c28e81f9183218b210bc21d0b4a08060548780808303f448a828910962454318890f0c16291c3cb87a1139a2644592867d090a15d402081991d66175417b83c70a5600940f7814318ae171c5c5839512f1066633c82e504ae21a46d1890b083e236c01281059c1a1e02020c9150c16291c3cb89cd164a12143cf872f0ac218c433c82e50d5e244c28e8c6303f21e2c2d9400b8252002c0208831101e109c75088e08083002c428800b025200a430582eb101e0664437804112660a1402d893111ee1f8425486790402222408284ef06ed08063028645052a3732020cc8302861064213891b11c2009406c80ab0ec1002e0cc802906d6002c1008041164209dc13c80e58c0a283c571829710f50106100800b008200a40cc836b0c160bac09484a901ca085c10d862d011a148453688448437182c175805b0f0e1e444ce89cd1322387434082f505ee016417786bd0bb22c8c365421780b62152072c20100160104014819906d6182c17581290952039435282170c5a023428885150a4210640b5847714da238c26584d111ba1f34249849b079a0f0431180530322335c70a42178f0e26744e68e1d0d02085a072c201008200a40cc836b0c160bac02d812909521fa447f80e5126e085c3168511183e10640128e73123d085e30587870f2226744e6899105ee1af46fa4201801600a40cc836b1d4e0104014819906d6182c175805b0252080410b821b0c5a144428a8521083221141e3802506ba214c1a0884c84371e1c3c8899d139a26440ca42178402002c020802903320dac30582eb025212a4213821b042e0da2159c3c70d4a0aca10bc52b078e00941ae86a5095219e43028c7f0682085c38a899d139a38743408105083222143228e90842f14ac1e3802506ba006c35282f5197a07bc10b43698c160bac46b87cb1bd6)) (q (ReplayFast.packedGroup 6 0x74433e495f8a4e18744af4a5186e60dfc2b74a2d8c8a19c2502c64d026d279e1b989bb86fe15c24bcc0910ed92536053808b01a1138e23783f4875b269c4e68b9b193a2efc5f0818506760a842428d6282a30874271410d875a231207ac10d1a9e02cc08681510c22095c04c860701fa03d46968a0f0462394461c887b0ec20c942fe863714fe15844b580090a222c7437540f5816604340a88257028e181c40087f7101e08841ef856112e2204430e83b9129a277407a494d8c96317c07589e681eb095c0a3880f0fee15844b88811050e184407a87fb118a0a8c1098a4b136226320a8c9cf0f05043617280b30132181c1498151021a0fe41ed83df12f20c9a086c15104520a4c13b80b30132112c238810d1376253404e8a010f06200412b81469377281440a494d87661e5c4ce894d0ff2096c08b494d84ae18440a389bb0ff5054672780990c0e0f7c0a88025129a0fe20a8c3df0132375207ac0f504b62e8207ac0f5102a1fdc40788030ff21fec31b85610a4218444b540f5822e054407a4a278ac22a5a4bcc9430fde1efc3e1898b0fb621ec3a78213054626c43e7494f9b02035a466c0171c0d1eee0c88d508e0f21b412b88a08167026410e86070c42351c0598e548dfb386c4b540b38c4208740598d471a911bae3b185150ec102ce3038099043a1884234847b01660ee400386af07020c8c3dd4633885a20421d9c6590cba18dc65b40b38c0e02641fd8633021a11ec234847108fa188468e821d18de351c0598323000e28046a28647016e014c30083470766381435985430d1918ce303854981322ffa059c04901660c8a22cce2b11450ee63238c868767128c222837f1ab9071e13e86370c5a1e1c3c88ddd0f1106f631b862d12d61e1c3c8870b1322097c08e82f5038e06f44b14385812e036a1bbc1751b6a0712168c3b30772186a159c22115ee064c536884915ea2ca41a1415188522454159893902a20792159c93310ae25c42ac8a8d1409068e1ed81a2837f06fc4b94151940a187c6268341085e239a08bc0f5017203140a381170c1218345ad88710c0e22d41ed852906822d0c2058c8f093e0fec1fc83931791045e4bc883b018a054434f811710e6187c1ed81f9189a068c40d814b05fa22d438c8341138e253c3164151818a23320a3c1470e62051c07a80b9050e18cc34f8116828f02e430f83db028e09dc0cc82870512192c30382b2828f02e407a814702a210b44274151908e21043dc861f0d3e313442a842f108a0d044298519170a1e443c489911446268c1d78d6d10a2272c2ab84d502a219741c384e48347181c4ee4147817203d417281470d66051c1ed861f0c220314303842d10c210bc0d18bcb06ee02645e3888707f2177c670829308d218043bd86af01d6152413941a38e0e14ac17b82a10dd6192c10f89250ac2068c4b882d08347181c30f83db0c0228b4200858d18662d0c74e8db916961aba0a3c3db018a1a7c24c8a19138a10bc24c83db0c3e184430389dd08b2052c0a38377011a2bfc413881d10421ed43c887890f1e07e42ae864b1322268c3978c910cae19740d184f50709116624c861f189a184422c8719138e18b437e83db0c3e28b40fc855d1896112c64a46fd8dfa239222cc2f705fa0a8415181f9111a192c10f84590d2d068e15082ed172903d607a81a3140b10b449541a381ea031446680f5034618ce06288c4875f0aac60841a381ea02e41d7842d109e2a44494870703f229fc64882fd03460a845e582930c650ebe05c860707b6187c30880f5018a10b44308a2d109e2a4429583af0e0e0bd417b8e3103de0ddc04c81a307f20a4c2348ad50ef60f2c4148db68e0f1c5c4d18a05110e18dc3834a0587b6187c51686070c96087c30089250ac219742258e9c875f0f6c30f860705421bac325821f0d1e18042c68a268567087c40c8601056603ac6db827305ae3882168c42d124d068e216888681eb068c05c82e5018a03d40f2c4211241068e05c81e503460b44398811796b60ebc2cc814b028603141bb84fb0ac602642388293022e03ac46843af8b320ebc3c8899105fa07e44aec421123d0ebe210891f1bb2246a0d1c2770332257414382890c96087c40c84710566068c1d742d185a21cc6210884c8acb084c15187ce875f02641498b2b0e9d0b465ad83af05a216641bbc213054626c4064823c85a32d6c2cc863705ca031410982a305ee26c438a87170f9e027c38589a311de1f6c12f82611976196432b81ab086a112c2b2889506ee0f1c168805514b10ebe1d78143029603142b184711406225227ac2a903e232421d7c4f5075e1666210886a89eb031421088950fb6221432582d905ae20a444d88d9068e38121d7cb5b075e13d427dc421110913d65ad864b195e13d427d82f70e32271c316842112361454528891c89f70aa415584fa89eb192c02a81f705fa1c6421089c70fb618b427a891b0c3a145448e44fb997613ec2b085650ac6114c60d44fb8cae197431a84fb0ac7108441644fb884211742bc43af818a1e843ce8991138e18b421088950fb60f1c168882d0296246c17e851503de2d6448e41e585ca031407ac0f509320f6c50c861f145a313430389dd03ca0ebc5a4864715121a344c1813b03d6014a1d7c49907b628645cc84c7025e29720f2c4990c3e192c10f8a890d1a) (ReplayFast.packedGroup 6 0x24ec318892f0d5624dc2ab89490b6621c430886071222109415082130d0620cc33182830f2e1bd4535899d0e16273420c80dd01c212145598bef123a12443ec8743013a1bbc6fe8cfa8d071a0c5af4b8f965a181c21189108cc71aa435586a3127224dc49d845b1abd109649787e7171e198c5958911120205944938b9f084a2042331cb9f10222cac4888b8f0fce198c1888b9f165624445c78853175e05c45a84baf809a011c40885b310e220cc0be86a90d561a8c49c8949127609642b08ba78516259a5cfcb2b12222e3c0bb8b50972b187c3474207840e0c425c7cb2b171d2e46308825912d52e3e488830f17171f9c4808427083210a4471891d102200947344b5f8aae16cc438861112d6096421388111d42238a5a8c423124d2cb65968810837307640dc4077851a2ffc03b8958969303c43228182968f0c6418982c91201198e3318bd28b6716cc48e8419084224446298810964302a40458025145636d406846838502214a2d9c683102216cc21489108b672cd42d94a5f8ac225aa2d9c3db0b663474303821d0fce2ffc1fd83f9072600d452f80b70645297e313824d13aa220417f8301068a0d341a8806e8d0708746ff808b0ec518ce1438561199516ce52f8911085220442d98633124e08743f38d451a061a0c00f876315d3022c5a84a5f8b66297c2d986210cf218cc49386af068a238c626841f123916ce3b18b47085224440488607018a24ec5748633124e1f9c5ff810d10a609dc49788a508522444303825b018a24e431885610b6625ac6f68421042a2c8448e4b47927622944088b4198a600a259dc429001518ce25486330cf227aa59ac0910ec518ce49d8633043a340c00f8e0d0ec5297e05986070ec6273c1ef829f14f2297c03d81f50fa12cb650787629657273c3b149b1815208946f48d0292c30fa42148419084e00a448e88e30e6e24ea2d4c25711f6231c3f282130546072406489b110a5072631b827d023a1e42064c63704fa095c308862d023a1e8432b865907120a8c109823b01921c54385826104be10d40e781810a663a32064c2a30426095c308823b047a18dc13e86570cb20e2451482f7039216a402c80c9023e12c44b186cb08a62cd208ec2a30426095c30889910e121c4451482f70476097c08e81c900b2337c6fe46f584c2258432b41b38dea06ca591c7e708423a1448e4b218a560f1c318842912221f9c225846108e2196441987a10296264436386e505fa0bdc59081ef055a2b5443884b91cae0c8a590c3c711f6315c1aa801d004a0d1c408840107b6052c1fd82fd05ee02140e582ad020e040c0658057001d27ae5748927038a18ca2d9c9371292155c4b344b38c5a1e3c3978789134615742a8896b0cba16cc31a84b313d5147e2ab851f09c92c7630e83b8941b0f6c04b83fb069e2c341914447804a02c45068c5087ff18f40d883fe81f7111c07d4b198a4e31b457b4b0d87c602ac2084b0985960b9a57fc4570a5d27a62f189e895f30c6418881730ae51ae631e82611566037406f86b8950333fc5404195832a204256fc0911ba902fe03a80be954335b46e28a4d05562a82526c55108a637144f18a4d18b52ade323869112fa12dc5cf4a9d8bc62c22501c33315bd25f63238c428d5f1cfc5018a9d08de180c1fc85f10d360fdc19985ff0d5e25f429d868f0d1a127433883df159e0a5455b82df00961e52569c8510d8a214a55bc3f907be17c42ff8d470f292a762378a030c062c341fc496592ca18b2501c46f0e7e180c36f869b140525964b284e487030e040038323064e0fd2501c22b0ce11abe3018b0707f217c43574799856a31aa3b2c63d0ec9078e0f1854a8b470a4c40f452f8aba0a2c32e42b98c9609b436b868e84730f2c2e54195956e00a417286790f66065412b87f90c0e08745e682b90c4a1b846a48c6f10020fe41fd8333021a11846c5829f09be07363268600832b00a455b819508de180c11c4195902a00a455b8607032a1fd404c8471042906560ca821d039a0a8457b41cd851218c4014860b100a1ffc3d881cd0cfa1ebc3d3899113460bd417b845316ce0514225845d0b462cd4048874e839b00a455b860b0ffe13bc14485310c5a18c440287b10dc2168c225846108da19646c587a11aca14bc4c882f505ee073402c81451769168e30387b31ca914c6318860b0f0e1e443c489cd1322268c592867d05ea2ae42d18530832b06543c489a3101e1e6469388148f3300a43038ab708de08e63708214832b1fe4305862d1406205440785211bb2200c54e86310052181c156860b0dc2085422581950f3108561fc83db07be23420cac8130c620ab455b84ef005220143d8844b08c211c423686591b161fd43cb87a1186226744e689911016065417b840515a613d411c82151c22376a501c80f00522adc23782ad09de182c2908dd91006204c58c86a50fee1fec501863d04f2021c6774ad3855a182c4ce89cd047a10145924abf88de0f1c3528a03098e22ee09988ba956f218401486790f662ad6462862307b60d045258989027a129421d8c948573181c53f412785720984093867e95630a44611457788ce372226dc57709b52a8622982f505ee05145264a8d829e0a1417e4a7f8dc208c2086c3df1d12043252ec51d1b3d1b1628a86c494b315644b842b78a3a18b20e8c2b704be))) (q (q (ReplayFast.packedGroup 6 0x27542068a4b0bda187c24284a500061fcc0e28467069e322c3e0832b0fc61bac14884d505e51efe12986110032005c002862d0a221efc3bd841d08561f6c3e68a410dd51efe12986110c5a1d8c3e685210fc51d8e00d801514121f8c28e87ea8dff144400d8019002a005c20c8423084e1f6c3ef87cd06ba29041e380030a321faa129c7bf0096094c12e86ff0c4201243b182e113b51d8e3df86ff0c4e1f6c00288d1002a005c20e8a948dff1efc60e8d4684a71efc37f87bf002e0064024804300961f0412987f3000a189c3b182bf0eda1f9406287d900511f9600288d08fb3025c46647d3800a2cec3c0476393b61efa3aec51917b91d2e1488af9062608242b947458aae25aa39dc64b0d1e1a4458b826d04d6089c1f543058c6e0c1239bc1eb0b391a0e01280b1167228ac6da466387e6036a2d9c2bf044609b221fc16916f9081e14782ff02da22c42b9820685ff0c4c17f8318884b15cc02980e918110bfe1078572852f119c47a41478c3e201c6de4087856a021a005c3cb008e14ac2e58d010f79000e17f891116a2000c45282ff122210a4014893b1022002c0a389390c8a0a5445c821f052e1a6c5168d9b0cde118c5668541141e04da17fcb350016051c70c893885a735243e442978016051c49c82951172000c45280fd14fa0b4c34d89371276016c48881a305fd051e2d98147087e24dc2128683124d051e0a38833084a249c40884291222068c14b4147828e16ce2128927087e24dc00188a5122210a4014893b0d3e002c32588110fce10644b0891d02ea20a4544414780062294144843f126e109449386530b6639bc43886630f222644341881102960bdc156814712751a0e04b8b4f0da2393c39b8a088cc710fc49b8425124e000c45285b310e21844737862d125e198c4088683012e1b4472787379b420d1a331c003114a24bc0a588530ca6000c45285b31cde21c45638117127510fe00188a50b6621c43088e6f11f6231c3f2859f087e198c488800b10660a4c5954663800622942cf85b310e2184473788fb118e1f94331843f8b7610fa331c4291022109449388331d42109c47145bb8f12268c3c8899105122a822d4c2a10479109600188a5084a000c45285b310e21844737800b10a610b440884231222181c69688330ec6115c49785610cba1e744e3862d083a37b448e8025015627d2212c28710a5099634c8a528017000c45285b310e2222c2d488b9127216ec4938663122210a4497800b1276197c34d8425126e099455d46838a42251c4714425800622942d988711bb21e444c884248cc7000c45285b310e216a43318097102224e42378b228cc7000c45285b310e216a445c893913ae0bfe48e82ff08de18ae4bb8e4e8b77000c45285b310e2222c2d488b91272095c30882a304261f9c254842d13d610742158423102224744718911012e187c54383db160e20cc1fd8c0514061c5438c892f141a26744e38dd9047a24dc04e86c9069a275229cc221142510961b78852869f18f44f24305850236c2001c003060a0d3c0bb841f0832238c4888385804a0e121a7c927083a000a182c00305ff10844084003923a000c49d861f060a214c14d893905fe24dc2ae828d111618dc14c82770cae1e744e3834f124e1a8c24c8539102205dc5cc8425099e2e0c1a2838f189e120a29cc5b310e2184412c843f929618b2212c4990d46187c3f381771cee2e64267880717060e3c55b8acc869f0c1414c829b05fe0d3c254891d000624ec30f87e7084610b448888110c0e0f6c04b83f907f62784501843b17062624185835101b5000e48e830510a60a6c49c82ff126e0a3444585b310e20a64419827719b2000c57f879d0eaa108c21689111022181c1ed809707f60cac497894b1b3d0d3e21588e2800723ec46387e5056a157431b8213157229ac37a87970f42037406f80e10e16273437c8491043207443a2874b000609c4016830783f6070a17fc305051a222c14d89390b6621c41098853053220cc13b87e70b3e0c1c40882ff124e05dc308834f123a109449d82b5087e1e5c523892e887f18dc38589cd1566049c0e88ce9164a19f40d880e10e75109624c8424869f0d3c49d87e7060a0a64183881105fe249c3558177084a127436a8317100e0f3434a8a74869f0bfc493830510a60a6c49c828d111609dc2d98871125e0ad43088637148e1e5c4e6820b0cfa107c2ba88e30a56334a17fc305053624e414c883309520c1c408859f10a60a3444582770b6621c43f38b150f3a1d54211842b083a2444471891d0c0e025c1ed83f907f627841958393140615c4497843f087614e449d86a10c3e2624348834f069a0bfc2e645398ac214b431584ec860f10b44938307125d109635584cf079a201c2dd8316860f16cc43882590c22167c182828d11160a6c49c863710a609dc3f382970a5a24ec21283068a5b184431b82b5010e1e5c52344258e6e1f4c3ae43078a72238a14bc4211239042e10f8e190586042c14b8d86860b0c145958910860b10a44088b2d0c0e24441828b5102ee2e2c18c43058b662cb430388b9102224bc21282a10fce0c1c1828b8f124e1aac341888b0ae60b043318833003e3a842968d048cc71a8c49d86310b6621c4308891101fa198c3cb89cd0cfe109c24288e307921a545c64683965a22e45c789270d46) (ReplayFast.packedGroup 6 0x24ac537880d0852243453689290c0a08ac3bd894714e62fe431f86210c02104c452837f0b1228245308d4a94e72034214890d021a24aa537c92b053629b44868b63095f24ac30284ae94db273c3bd4a658c062c3c7524a538c82100c2c3854a8813102406c4a4f8a4e1a9c10585690b0e1712525c01f01b129064a180d8947f111c1798c50946b18846a94a2d8b122822510c59f17f218fc50ac61d14250a96152814505ed284e27e85271411283615b892894131a3c34685c500da04fc41181dd10520b7a501c0bb027604bc18a49fd8ae609ba4f5c5110a2a1eca4f2c20f06220b1c4a149dd8522252a4edc8fb003e219a341c9510d061e4a107c3130632083c43349d7900e1a42056c0ad0491270e4df8a06936f02b402941db8626076c097806900a526864e78008931715344b8497b8c0629ba4b0c3db0b3a18024afc607046100160028b468e9700143a54683800a1a0a103c005040d0bfe00282fe884b00142124147800a051a169c00505a501de002807692b700145904377800a0dda488c005122125660028e84856700141594799800a1e62086c0050219252e0028af890b7001442d4949800a3a724a3c0051a911e56002879484a300141284943800a36d249cc0051ae920ce0028832926f001450a4909800a2422027c005009d1f8e00287e29203001448048fd800a23f2328c0050ca123e600288f891e3001464a48ed800a23c2464c00511d91f4e00287d281a70014069489b800a226a191c00506450ca6002832886f700141bd4881800a28d21bec00506f90c9e002832686e300141b847d7800a1f5a433c005110121260028866905300144244823800a20a2403c005100d1e36002878c8dab001456146c7800a1b5235cc005104515ce002857280a7001402941cb800a2562081c6d70c39032e13f86b8811300143c18c1d0c422fd202bc00507d20df457181a501121e5200ec00505ca003c400860b0cf207141b8837b06fa181449b8028801f031400784e30ef1003e002825b08521e0430380c5064e1c4c191842f0842232449c8c9507f622bc4ee88d508960214571860b0c62052c14486590f421e744c886c70dca271c17e82f70206041c31681cb055a015c288800f146a00740654939800a0c9c1928939119124ee14a8a2c92733374468493789522c3c1c0492f8a560f2c66049278a4e16340c9850a923b0a6c18c44e3800a20041918327085223243c0860309c51cde2c882cd0d2513be2778736801713bc00547bb89de2f020fac4ef03e91b5e27786d680071eec0014911956a000a482cb1d00050ae627782b891f72c6400142b38566000a471c95f00051166277845887730ee400148d989de2b4a466ca6d0005231e5f580028e071c0c00148b99756000a458cad7000522962778e8e8b4b1694001488b95ee000a438cdcf00050946128800290a736fc00148339ac2000a408cb6d00051fce53980028fdf299400147eb95fa000a3f3cc7700051f965b280028fc7241400147df953e000a3edc9c30005143628680028fb332b400147d391b2000a3e6cb97000507a60f480028f8f30c400147c399ae000a3e0ca4f00051efe663800281a7034c00147b7986a000a3d9cb7100051d8e51080028dff2d0c00141ed83da000a375cb3100051abe5ac80028c4b290400146239496000a0c8c19100051406280800286830d04001458f8b1e000a2cbc5970005164e2c980028b0f161c00141938326000a281c5030005187630e80028b3b188c00145278a4e000a294c5290005163631280028a4b1494001419789de065a287c50f0005142628480028a0f141c001450b8a16000a282c505000513fe277894a89fb163400144e189fe000a26fc4fd0005104e27784e08807137c001434789de0d1a1a2c4ef0b390bce277834484a7256c00142478ea2342a0d1c21f051a1f1a025c6050cd901262b480438c0a25ea00dc6050f6d005e14e89b6802b1a7456740058092006c00b8005048e00543bd88c9083a1f6c4ea840d0bc6187c252843b0033025c5414015848e005400c87ef04a6184402580490086006c00b800505e6262c468842f13aa10343e685f30bda187c24287f30ec618b43c389cd164a0d3c15082ad0f821f0c0d183eb051a09ba179c7d9048f005400c87ef04a6184400d8017000a1e0420c842308521bfc3ed87df0f6618b42068787090a12644e687f3164a0ab420987c2802b094c1198015002e001412c89430f6603643ec81770f02108c3bd40198036005400b800500321e0420c842308521f6c3ef87b3081a12643f987d313fa1f0a00cc7bf05e600643e6841f085e1f6c3d9809713ad00663df82f30fc61d8c3df82f30d5e11bc301878f0e5e1e245118787139a26741298611000a1bac3ed84030fce0064755887b069e101433b401988de180c2a68a3f0036006400a8a9d07ea091c1ab85fb0fd60ec44d0850e88071e1c4e6878914461bac3ed86af0cf211bc301878f0e5e094c02580490086006c00a84d508061f04755854d09ca0cac1fa8357157e0ec455187ea88071e1c4e68789042618f41a784030d9d1bae357846f0c06094c02580490086006c00b83db081a322c52584850656000c1a784d50f8213942a68eaa85e7180c3c48a230f0e2734129861100960124021801b002e00143bd88c9083a10ac3ed87cd07b6)) (q (ReplayFast.packedGroup 6 0x2d234fc69f016911c623880b482d705ac05a416f82de02d223bc47701691aae35580b488df11bc05a46a58d4a02d234dc69b01691a8e35180b482e305c405a46a98d5202d245fcb3b11d522860038712910f17dc320864314c9142e2ce83410a1521b61d283a7074218c46224861920e2734177475b8aae13543ad485384162c7a340c2ad0d01213e1d183a709e520be68f8912901b0ad446347f3877e1fca3eec27d14511c8e3918c128ef71a844aa472993b6094a2ecc7bd1c02214a2a4c12f025a282a15cc59d0682323a111c22305aa188415c4229815229e20ddc2251b9502d611486530376203405a88a104b610a448685490e52176414f8a6c8e531dec0dd880d0852243448888608bb3194c05981168a9306ec40680b51142087c3bd85d904b608a43298549125a187439481168a931dec2a489248f2718c4306851514bd1dee0dd880d016a2284114825b109e1c1c49245d9924a06ec40680b511421764114825b109e1c1e2b089708bb324942a4892d0376203405a88a104b608a43298193022d1526114884f0ac206ec40680b5114210a4486825b050e19e4305843f0a42244446f450f8b1a35a21eac6a10fa502d605a8549121902d605a882f053229b205ac229109e0f5405a443f8c6225aa07ac40b0d260bcc27e40b59a7e213c114828b01fa181c07a81bb101a194c4628861042a0f6c22589e107f6197457383230f3a249472c89e7087611044e38e57140221b405a861104b21b1c316851513d6244207ac84f045224a42ae8549121a181c69f877b07be24942ec80f5105e143c450843f0d071e743aa89df14b9143e07a882f0bb224a42a4890d1a7e181c114884f0aba06ec406825b0a1d03d62ec8929124a14743bd82210a922434114884f0aba06ec40686530d06228412d80f512ce24b2341c299128917663bd82210a922434495884e8a9306ec5b0450f83f2052c625844b0429085e2ba850e838b147437e862c837737dc4278229124a15840e2822903760b9410b89190896152406d8aab105e116c48684eb8c0e08fe4a383f8842f06ec3ce87550a92035c06d8ce3128624044b981910a92069c294877b0156255a0b9c17312dd06ee27581c503761a0c4368611045223cc45f87dd11421c1c10b87a10f3a26444e38b85141a144428a85210c3a032446f8887004a192c10f80d701b6338c0a1889b05ee069c150877b05a601ec53a8274842f08a430889190cae176410b8789170a2834288854901ae338c04e889b16e5085e1148637110e175c2ec8a23042e0a4c417845b0f26243210bc21716ea24a210bc21f0c2208a4118877b0bce181c4b988e3121a061422d823b047e20bc150809d042d255647c831102e6201a4a8c28d129513ae38289a3038a08a43c9890d0cba1c144d18a230452195c1f784ea9233197411447939346288c1148607128e0fec1fc832b0896196c275c5d709d510fe11486570cba18dc22d8887121a087c146895e838b06ec42782290ca609dc140828b1522221c41788a10c960b1462f877a83771a0c4368611038a06ec41782990ef6273c4868093087e109c46f41bb8f2624644aa892d109e08a414581bb0452213c7368924837700943c98a95045203f4341886d0c220714329852912a2025c4a38e5907f2036c11889e10602250c184828d03762aa40f6479394fa167454f8793004a0d041698e4f14352a7e53e85290f271e4c5a7890c94fb08a44968631109e0a2c54a8a7d0cb21e743aa8e6b12492a56427822905161a0c4368611125a18c42f385e90c0e24344928561148e1e5c3ce89cd0eaa25443c98973151314a43ed4a7d8452112c22d801912191a0e3418a7d125a182c0e24a7d8c42087453e8df9049d29f653e82290d0622844278287043a06140c98d03124a158432b87970f3a269c3aa851509aa183400f84f709ca0cec195834b11be314c1ab895100d62ce253ec6830452173c31b81c5110e37e453c4a7598c20dac1bf8ce68d0737e434188cd843a28ac68c894310ce2c0c0684683812e1a0c4864833919a20cc012834294e7064c594886711f529be3238b9494c30e4c1c7835e9443187427e868e93cb363c2b8499786460fea495c22904ee0a2c4a2882e8da319bc6cd856e895f27940b086c685a70d0458642b389fa1a32114c92b14de228415984af052a221c4278925045221b4169836f079f265c6ec42d394de0acc114886d0c22071449584af052a1dec11582d312520f3c2a480d701b6338c055817f12ae0d1c70245498da200943c9890c879f2fe4494863f1442149c3e084fd0f7e15ac4c182df1136079c55681a70a120d4c1e74229856612bc114877b14de02a42d2860d038a340c00f8e0c85a724ac3028bb28567213c15989250a3a29bc450859f101a096c0fc82d3105e2f2c1428861118a0bf438c871b138e1cbc5068dd907ce1834436857503261432169c925056629bc450880d085224344958605013211f414e854910da37643c8899106de221c755877b05a603ac0304a2d8a4e1422159c80d085224345368947056621b453788a1101a24ac14e882f052a221c13b8929124a021c4968bfb0e7e29bc4068429121a24ac43088c511e214ac30f8b0f0cd628b2043c61104b618f45ec87150e32021c4e3851517090ace4068429121a34fc494877b14c20acc5394a61843a) (q (ReplayFast.packedGroup 6 0x23bc1b3836506c200fc01e8039074e0e8430785ab0eea1ddc4d189c70c5a10842228805113205dc2658847089611c42978c2a80a3181c47f836706ca0d8401f803d00720144304859d0a321caa028c8ff06ce0d941b0803f007a00e44c4840700a21834395cc1b00cf0ee448183a707460e843ad405191fe014444c834111ae10bc03388048e3b0244389406782ee025c26580b501b611b403345a9988a157442340518772240c1ed83a5074e014448386310c1619ec3d489c7088a2b1450384070b3a102a25ac3410815014630f8989080e0f6c50c809d0772240c1b3836506c200fc01e8039088a0144402809701622a0c432844b08da11842388611170a228461587870f12191c144899d13461a4455385a8880f1464291834111ad014620384450c3e12d402845b1899601ac26344b583f2211a028c3b912060e9c1d085b100a21df415089910d220bf4325827d10fd101e0a1814b099611c441343b9880e226425a892d0e3a23fc5ef83b908de1cac45f89070ee7187c24c8c2c877312d42038899125a0ee424c8907117e12d449683b90932124c24d871d17be23fc30283db128a20143d6870994ca221c2b4866c877312d438e8bdf11fe101c49683b90c0a132c263806b078e0bcc206812f0e120f6c54283f9012e05ea384c4b50e3a23fc5ef84c7078e1c22395c4b508e6249238ec3b90c1a101c44c836706ca0d8401f803d00720e9c1d183a10a32211c0fc87ef18f9101e25a83b90c0a0a6c354871d11c623fc4d7840711ae24444758429100a05dc1d383a307420c4c18c82a103de1cac3b948e3896a1aa414d88e30c8224aa494c4730ce5238e25a86a9053618146c289288e3b12d4354829b125a1814483873f00361264494853b13e512d625a88e3113112d649683b90c0a0d9c1b28361007e00f401c83a50742108c21688eb100a2a1c04b8a3f088a30ac54188651c32053c225887f096a1c746eb492d91de107449649af87720d9c1b28361007e00f401c89ae925b24b447749b5884220124d7c515183525be23784c7078e16dc1d485f10d19111612b844492bf135428a84e492af107c46b492d8c0a106421088eb100a23ce237862a90e30f1c2e647ef89aa306a3d7c4990af11eb621788d68e6710a4402470991ae1a0621388ea888b096c4328c53100910466c4817702ca05e440286c704b20c444338864880f10bc213880511d605dc237844487730ee446b836706ca0d8401f803d0072109c20f88eb085615e41ed846f11e10ee620385290771101e30288f311320e941d185f10b3a18742c688ef120e219412b8681055a10643d787ad11d61c243998407100a025c1fc841d08dd0ee6479889907721fbc475841111de24b4210880510e2095c629886490e323cc44c86050fde23ac2108805160e0d9c1b28361007e00f401c89571c160fe41fd8c2b08de2b9c4d785df10e1255e1ef8e4e925b0ee43f788eb11e62264048801c882323cc44c83b90fde23ac33c860506820f6c2088989027a2514402892d12ab0244007492d960e24b41fc49458c0a025c5418b07125b129423747ef91e622643cac3e916750ee61dc879511d610a4402808b0e250ee61dc82210e250ee6483879511d61fbc31f86050772180426988f70f2a23ac483863f11e62264423892d11fe1a6427e8a090ad61a344508423092924b628e892d0ab228923f7c8f3113210a4402836706ca0d8401f803d007217ec2ff84190af20d043f788ff11ee24b43bb89c71bb237fc432492d8a3a0e9c1f388468f2b241c3028945012e2c1c49688ef083a1e52496c34107b61bfc496479588de25dc3ca4945900a10b42378959084223ba496cae707f524ae32188a108e6387a494c6711b36249623188a091e723cc14d860506ce0d941b0803f007a00e41d283a70742238c48888eb08521064402857902ee167418982a1088a11cc23188a10f8e190447f866f11be153429d89d1120e246624c868c888b0a6c56784d10996111432085d311412446443890d88de19c2471c29b0c0a0d9c1b28361007e00f401c88e291e70a6c302836706ca0d8401f803d00721aa4471c42d083a108c402857911d6025c50783db132d237e1b3836506c200fc01e80390a3a306a463c0530d8e163c2e548c582ee13420dec27d037907162ab81c48deb0ad473d46bd8c6e1bd21d7c63114bd074631e81d0824f18f4093418382421af2078c0f103050a9613d82a484ab09541d748538a56214a2a4c1310a911d9630b8764869f185c1a747378d421cda460c46911810dde02383768d67182c5b546ad88de26d2120c60b048112a625486ac8d6312a4358417d895205f20bfc4a902fd1206254848088ff12a423f44cf89521aca252c4a90949128e25484a2816b133c05a44c9899202d2266c4cd0169132e26580b4898f131c05a44d189a202d20bac175016905e60bc80b482bf057c05a416382c602d20b2c1650169124e24980b488cb119405a446388c602d2262c4c50169118623080b482ef05dc05a44c1898202d2261c4c301690f0e1e180b4879b0f3405a43c9879202d21e3c3c7016912ee25d80b4896f12dc05a449b893602d225fc4bf016912f625e80b4893b127405a4497892e02d224ac4950169126624c80b4897312e405a43c1878202d2236c46d016911d623a80b488e711cc05a43bd877a) (ReplayFast.packedGroup 6 0x187c24c8690909f127434588479136172a413c9130f5e2722402c6310fdf270c5df47af84b600a23d6c29d10551df635686708ebf118c23982ee8eb7118c3cd4741812e3752399c3c70a4a0d04390844509a22d2c19c47218d5605e40b288c68e3b22cc491893f08230f6c2ce834108161494208439785322ec2159c21d0b1a180208cc61d05650186030839702311b3624284b58b3a0f6c25a40158c7e0052259cb370cdd075e14382fd024215743c4878f13461cbc6cc85ad0966075c366471388da11845e446e3950625dc4a746b78aba2de21a2c6b70771047602383450b9100e601c811c8b7700e42dd40c9807203220e4c039039112ce01c84b2819700e406541bd807206f2366c0391499071e01c81c68aab00e42aa46cb80722602360c03912c5052601c8148864300e419046bf8072376a35dc0390d950f6601c83d883ff00e40ff44878072121a340c0390dc5038e01c80e28b9f00e44f145678072159a22fc03908bd0db601c836c8a3700e435d44db80721c82257c0390d8109c601c8270888700e436643b980721afa1c6c03913290d9e1e184d086cb0f0426843618d5224a2177cbb7000e0072107c4af041d02ce049806788521fda028c807059a0b2c28a851b09fe23840cb8b28807f00e43a187410e4a1c8419f84da807301444758423007100f60b28052807301444758039083223ba01cc38d0c1a0ee40338499120e0bbc3d586d3071a0d9c01c803f06c20d9401e860d0d01019e02888eb00ce109c46b406786ce0d941b0803f007a00e4221886500ce226412b8c1b071a18340598515134e1e1c3164067871a183403383b906ce0d941b0803f007a00e41d185cf100e241c17787ab0da61a060598c1a8b9f019c02888eb0e6616a6012817701b20c5c057c0af1201110e72b8712874f23b4433818f18b10e8e1e4817901690e3647b806700a20e8c46b844311fe0e9c29283391a460e4c1c685c30b9a163c033805111d6108c26885798d72131a221c3b91206014447584430aae14743ba8a231346367c27383ef19510e9e1d188d70a4a0144475836706ca0d8401f803d0072106421183a70af111161a08354874f0d041d2c3c706a90e8e028868080cf0d9c1b28361007e00f401c8c1b00a223ac21183a70d3e23fc1b38039007e00f41b08365083215e424c83a51132109c46b83a308522014221851d0eee019c4e38341170a2dfc43243a7874a226402888bf120d0e9602888eb0846109c46b83a306ce00e401f803d06c20d941dc86a30d56241c47f82ef0e3a1eaa1d1c60d06ce00e401f803d06c20d94307857906821844432805111d61d6c5bf873287430e7c4a4405180a20d9c1b28361007e00f401c842b083a10b446b85791c9220121cfc59d06821f1c21e8ae6816714543af40518772240c1d283a70742014405986a30d56241c47f86310c16237c2d440b38772240c028836706ca0d8401f803d00720e9c1d088990746241c34f88ff11be11142e7861110ca02cc6158289073e23da222c0510746241c34f88ff11be2264222862d00a20e8c483869f11fe0d9c1b28361007e00f401c878f0e3b1cbc60d84438772240c1d383a10aae14742d543a391320d9c01c803f007a0d841b283b90c160bbc48183a3100a10842bc83db0e3a181c70989ec8747181c04b8e13128e27b2028c0510eb623dc1dc89030746144446f85210a2a23fc46b83c70886161c2e5820b1136226424e8847120e37cc17744438efa0f1c30380510886172c44d8205092e1eb4573835e88871df41e3860700a2163c3d6835f15ce10ec22188f08f5b0144011835100a61eb409988a108da13423bec3c700a238141aa835d0666067c2c7858700a6125c450419f8b96067c2844411878e124c1a087c715ce0d521d1c0510eb623dc1dc89030f5e23fc1d18499120e0bbc3be87a7088a268c44c841104ee291c42343a391de0e8c4ab46af82ee03521d1c7af11fe01443ad88f7078e0e8c44c84450c5a1df43c38907134e12743af889b0d5d1d7e26a884e87471ebc47f80510eb60ee447b83a707461fbc26a84f30ebe1ea41778907093a1b1c2108805012e05dc06d83170042201a3f7c7af11fe014429289b5078e025c0bb80d509a204f423086c715a91ebe028875b0772240c47b83a70742155c43685ab00ce241c3ba8777093212744d189c711de18b420f8421088a235c4028899012e05dc06d8cf9108e1f641828c5519c11eb621d844307e91df61dc82ef137e2b123adc36706ca0d8401f803d0072182c30787af120d1cae1ee846111e1014647b872b09aa0ee41b3836506c200fc01e80390c1a1454427875f0f520bbc483805111ae107c179857907b6336a028c3b90e56183447b851509aa213c3af87a905de241c0288407078e131c05a846111421624349884919891cae1dc890300a2101c3958525078e131c05a844b08c2228456a87c70b0e212447785c30d26183c2a689070c6229a4177472b80a2101c1b3836506c200fc01e80390e561824305860f120e15e461684fd1b4e2282395c8d711ee014430385210772101c1b3836506c200fc01e8039083e15e42ce8be508c21cac4508787185a2182395c051080e0ee4481844b08c22284616890705de2b143d38445134622645b382770821101e1e0846d098d014647b83b9120623fc2ab88df00a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x95c47742af9226192c434851d10961564111889d105e2e1412b87910f1e264439785ad055e0e36434825705420bd414288df10550abe2ba884b0ab21a3c4b8861c84470a3416284ac820b027c441810504460afc68883130a922402111c913113a20bc082809f1106087c487851d1096156411189170052096c56287890f1e268c3978d250b5a24542bd8e190b4a01d43c04223843e0b54111888a820b027c441890f04ee0a54149828d122a2274417810505420b544138916820b087c489888b055e245c51a862114f22e0436b87d100f60faa04fc09f020a0554215841d11b6242c012822b01ae0806055878082e70c041c64105813e09dc489890f1096156408281730536245418287970f3a27343aa820110d20874685888a840318dc28e8b91101205dc18b81ef12022bec1d880b5090a12741a7891682e7041404f82771226243c28e884b113a20bc0b98609122e0e4c404845d054621a410e8a59111505ce12b825b10d22024014821d122e1884100824c820b027c13b8913121e147442582a102e6227441782c7122e0e4c404845d04ae21a4414801f0209117617a8719138e2e1431688690c1a183c10e844383263a4c48543939096096c24187ad01710b1e014825b043505ce150827712261474425855905320a6c180882b122a18dc1828797139a0b1c48b860b12ce19fc4928485101202d4265838f02e60f44012838d8456036a0b9c22b02e50b1e18287a10dca1e5c385863705ca0a8428e85590faa22dc165880710d201541098b910d7a097c40480dd01c206b40d881ab02e609c422184db010a1ba422e81590719027e48782c7072612b404f8425859e201c48081790631027e48984ad000a21a410982a10a3a212c48b863d0c1610944fb88a11012399c415827f04b22b143c3899d0e1627343e7809f03a22f0c21b867e800b219c0bc8004886f084c31e86f504c21bc421b873d0921109648989170c1618f4150825d0a3a1564140830512ce1e5c3ce89cd138e19fc4928485101205dc0028319099602d44348b6f071e10941e846cb81be038436544ad86220c4c0b2890087270b1c4878913109622744178279072612b4404825b0c121d1c1b78dad10d20a84464879d060a1c6c48a48c9843a14744e3862d0c1a222a3a3c84b04b6182448b871713460c1405c871b93ee1cfc3be460984f20a9c10d44ad921e03142568029122d0e4e487884b01fa120c1c98808890709e428e825b0296108417e890b0e2e1c6438d89a3138e1cbc1828ac50c5a0f9c48a89170e7e18242ba89188727212c13c890f0a3a15640628e3d005217ac2f185e513ee181448b8637060a274c57d87a10aea0ec44c8868d0d1e0dbc24a849910d2242c414841f120e007c46d848307261d1c53042c79226243c28e884b0ab2055406282c7113a20bc0148279122e12b40a78e3d0bc617944fb863713a62f5c63144ad84f214742ac882b012600ec48a87810dfa26c443442c782aa244c12e88fd0cf20b1c415816901260c6418988c916de1e940d080d0858f243c425827f1142182c31e867910961564182879d085612b420e89c711b6242c4a282c710d1251610e80d301620ddc6d748fd82aa244c487884b122e23f4415827f128a0c143ce89c712c610744348b091215258e21588db058f10941634945922e24544fb894491fb05a447e831312af0b3c48049458e7e005400d8d9b125b15bc3f9c37f08fd1c3627e85250fe6282432486470f350e4e1c984828acf163c27e82e08a670f1c46d44b18546095c30882130c6e1c5438b87190e16268c4e3825f096219645038b850a660e2428a856689630a0c22940ff842618dc12b827d0546072406480390e0a26743d0870d0e2a196412f826105ee0e2421a8533096203fc22f492b8932102a494c4e712e6134c1594925922e0964210872d10d2242c3f183ad8c4e0eb2483c421083a202426881751a0506f613e81bc920716741a0843c91ff0a2457741038c961a4413681030d2523e63058b2491ef05940bc805291df16ec6ec48eb922a00a447588e308421cb4216890b078e23b624984c691d723ac48a89f70cd923ae48a864311c619cc3d689150c8618bc305891511c619cc14a89f7110619b4153864100521e6c062825b17b2055438a83c1139a303426348e38ad62ea23adc913155e19bc3388d9b0ad21d6a46fc84b050e24546018e1891af16340dd46fd8c22095c37e8b84918f1f5410f821d110621a40e48b84914324544fb829b1c791096308842504b220244808541804a37c46714425856e082c48942c7929633341888319110620ac1508943162a07ac16381e7059a1e5c4348917139a2a043b2890b0856236c28688530af6244a0f6c3cb077e245429585c50ae214fc2a0842503da135428a8a5b122e228445fc41d121507b63e381ed0fb2242c1508a81122d109629f854d00a6109444186370cae1e5c3ce89cd0eaa25cc3e387bf14e6242c48b8bc510d110962a080530ae60a34135812d062906d614885691b1a19bc23f85eb036a1092450cda7100e29bc3cd4899878e0d72443c3c1079a014c3cd858b0ad2171243fc61f11b610ac396880902ee126447c840b099602d414c83e11d3121c61e680b487570eac41541bd8426184431682a30f2226443ee82f700b206f2436c96916292196295887090c3) (ReplayFast.packedGroup 6 0x251c46987f1004a27d4053897707f6036c225832b0286043c1bb883902fe11bc23084c3098a25040f6839303de24fc362852715a90eae3038097128e0e944748025012e23544fa80ab01b6248c20e8176874b0d246374339811602a446643018c0611bc33642078a560e920ebc62d0f2226440eb8c90833f05bc02940a388d62f5204fc28d1105021e2a6843e809f212c027809f010e194c051889d0756067c48b820701722022103c09f121e028c44e8087040e231c425804f07560a1c2b083010ea61e22180c62d170a183c2218868840f013c04f884b010e028c44e83ab033e245c30e890f0ca6144429080b911b620243868207117e1fac3e383950ae1081e01283c70ee1067e143890f0c1600a46928631075e1e5c2888521139a236c21683c70842242c1a0844506ba067c19c8575169619ec24284c68147021c04f890f009e212c051830110120f5448b860b040e0ebc29088db085a1ccc54942079096013c103808687ab0c04043809f009e082c32981550a4e1ecc27e8d8f0b9615c41e6880710210c0605180870ca6027c487804f0b3e212c103852704161ca44a888691106184429689170c3a13f43d9877b1b1e0a642b8882b0a7a14fc61686ff0dd61f4c1a188db09321484436420785160a044158207110502de30583ae8147212c487804f013e021c05b88090ca6149c105872912a221a444180a3122e187427e877b0f66363c2b8853d0a7e30b437f88110dd6201c18083d5003e10241a140a38c6e0a0410986110ac2167c15a8a470d7a1e5c4ce870b139a074410c825f069e1d9409381b10aea160c2e587690db21bbc0c68cfb00e6028c20f84890a6502de12c8869043a29cc2d288db0f0202dc20f890a8757096c12b8809005221a448b81b9843a0fac2d280b11065021e48a8087101206e41d5873e8373021c40481b9122e0eae01488a1113906e60dc89f7122a027c027861d02320eac14d841d1216127c4718a128373021c4fb8915013e013c2cf81b90eb60a6c44e802908ba245a0dcc04f0e7e1904321802911c61e6c44e829b06c1021e4fb8915013e013c2cf82c308ba245c04381b90eb62274320875f11d5021e027809f122a117448b85270b3e243c13b829b053a0a5444e882b110623ac043875f10d2100c2c3858d0326141a22ec5270c7e1f0408c87bf092a213c44d8886875718fc63281190cde10ec47141b98b3e06e2161c0c502a909ae23184730f3507b62b08287189503b60b2849b016900f61e3849907461cdc01e80b4813f07b4404804f01da0b0c1d5889d013e0964434821d173a3514576805302aa05e204fc2c3009e027c46d852b121e09ac22e43ab83da05541d5445d931617321d5c0ed0cf207b4404825b01721cfc30282c3009e027c46d859f078e21943ad88e30cd6125426342c381da07b4404809f11b6243c28a860d009e212c0f7889b0416227412d80b90c0a0b0c522814302a6052c1e3849d0d5a1332161c279050a0eac44140ed83da202404f88db009e243c48b800b058621a412c845d03de082c44e82ad01da18640a989b288bb07b40aa81ed1012013c04f88db00160b0c4348259122e14ac48785150c1a212c1e380ed10ca172c44e853b09de12b413b829b075e2452005c20d00150b0e48b890f0a2a135442582c301da2274433845d095903b60f68809121e1454306804f0b3e212c172825b0c5a1e443c489911346349448a89f711d603b43af86410eb50b0e0f6815484d707b404f88db009e05541e341ed813e236c02782c3079607b410e84831a06245a0f6c869009e027c46d890f0906245c0f6889d04ae09ac2a0889a84d7009429581a7032e25c42c88d5483db120c48b809f11b6013c161826b121e212c105885311421dec329819704ee16440f64483809e0314487851509aa212c014889d041622844a888830502296a161c0c5013e236c02782c3122e00a444e852b004a082c42985cb0f022aa44ad819688bb09dc14d8a5b12290b0e161809f0a82236a1f5c21d14ad0b0e04f88db121e145426a860d009e14ac012889b071a172c0d380530aea06144d485d884d7031404f88db009e0f1c135889d0052245c161816302ea014c1c6c52b15590b0e135889d009e027c46d83c7121e145426a884b09a2112c16182870ac2326a161c0c504d622740148917009e027c46d83c7016a134421d891508e61dfc3cd42af83ba0764678897c84d7013c04f88db078e05dc26880b5087604e6295820b15a9027e487851509aa013c425834905e6107c4858139113a082c04f88a112a2194c441828110fe296c48b41b98eb6190432188e306c21e6a0d1c28112e904e620f890b06920bcc21788090052245c30f8b0d0f010416265838f016903b614e829510562f64441409f885e2022027c90f1096244c2ac851d013e220c08288690c220fac0768917009e227441782ad04ae00a42ea82c7142e24544fb828502a619143be404f9096013c4158103058624044a5880904b22e9c48a89f70c8a2ac40858ace8207087c188831312021e14096864d037209aa076c91310d20fac10f851d1096156415780ed113a068c1628103062204e448040ed9226192c434821f109607e45c282570f221e3c4c8872f151a0e342d6882b020609bc2ba80ed02722e5425143eb8faa22dc14a8293051a2454415889d0727)) (q (ReplayFast.packedGroup 6 0xd5e1e384c885cf1c7c17b411182ea007c03780db0d2a044426842498bfe17c43c640cf804a2262058c2490c4e02c45758b0d064d02c612482e7016237fc0678e0d06490b9e642824881630b9c12480b101b2009400f8c851d26063c0c9835700a50ce617382490c4e02c46428e93031e064c19c874900a62d341abc13f05e62dfa19cc01f02ea0362173c2e704930ce41248d03003e383a19cc2250ed50926056889f124603145a040d3915e08940568897018a034c00f8d03168223a2069ce0d115d02b60568249016202a401286fa815b02b405886f0815b0ce4211817701b61bc405480d3068e0d6c056890106720c8c3b58417115e0d5c1e4859a86b71bfc06980b1068e02a4191819d06b61bea37fc18f148102b616480ac8df722bc20f876a8673314c19c87808d2b1a5426846f582ee036a378ca2b1481166e433822b061d09260cd801f10ce0922065c2190195094621d84a281a7094439481930b1a034c023821d11160ce474982cb06fa0ca42cd87e681a7087406946eb87b6187c49546df82ea058c029465f88520fa4014865e8b03187c430868d0b62160426546d98c06243236bc3c900a51a062f186258d1a1a442c0c829104607ac3b341f782ea0f2405a41f183ee07c41dc45318a2213fc3128c1e891f180c014426d878e1342077c0ef08421fd2077c41d018a03bc302826d103e2b8c01483d788de25da136c0ef0397181414d8e4481df1074077825707e2207c0bb8b7d083e20920c1c177012e251c5be8adf15c503be41b818301de2a3c40f40ef83060f5c20e818302ee14c441a8277011a1e245118401046620740e582a107e20c3c10f8987105608c42f2826f10622af428e8d9f065a034407780211049072e20e818302ee14c441a8631011a1e244d18277103a087c4c3882b0f0e27343da88210c222c9433e848f091a385c02a83f10ae60c3c077c21f0462179413681d901de072a298c2e50d560f5c2c04183811a1e244d18787139a1c2c4ce8631018a208420e8b6715720e240c1881f02ee14c441a86ab0b020ad41098677069e12343404581903e20742d182fe8a63272c4184183811a1e444c88787139a267431887b510421844156853115ca266433e85810306016435d46b1855a14c233ac3c70b85182640487fb195e1fd204fc09f11391766672882a8b47176414685a28bb3312443c45d58406250a2d9c295053621e22aac41f11cd039607287f51bde1fea2a4c8a11011143e04b880089130a7449e44838d5605dc18b445d98a61fd2221ca49011910fe04883708837108c1cbc6a9072d001610580050d560c42002c6ab00090f5e140881887ab364440d43a78d5627ea113c1930a1d03fe1108b6881df089c4fe80ef00a5029e4a180da80f30f1c0b584d080ef14042e34061814e205c214891700c201dc4a08483021a235203bc93510b2158446a80a7102e01dc030825b12e2064c57a848880ef22ac0308077014e205c68e8429122d01de455806100f2250407f828d00ee17942f68bff14ce01d446a407780c2087415f828d014e27e42d98d13031e01dc2f18a6700f6235203cc8ab00c2087405388170c0a0f5c14d89171b862ffc32f807900ea16941d3841b1246189c30088a5082619d41ba87f2874f0a6c4ff8397800a12b207fc8ab19d603fa12ac627074d03fe12a893f01fe1aac05388170852245c3038d370456117212ac061014e205c2cf88590aba10a44598421122e248c30383db0fc624d427f84d50dbe326207fc0a7085a205a030c0a707aa245c3038443087e018445583971a6e20e41468859112221dc40b8af104b203fc3ce89c7085a1aac49f82b7126903fe1828b150d5624fa030c25508860b9421f86530d620f5448b8877014e11c407f80611121095612a843e8a83158432e443f887e2502244c421124510fe053881707aa245c1eb8d151156110c43b8d37087e0a74448883905462bcc38c89c7126a37642168bfa88870f5448b84431a6e122414d89408913029c1ea89170c0e110c241845d091114ce1e38ad488bb205c459842d08ba12ae1e384610271122622183d5122e34dc14688910c6e216413b8877014e205c49f855d1722147449a448387aa1b7c48b406180c20a4c12ac85904aa20e2030c3d5122e181c2418839013223541ef80eb00c1120e455825510b103fe40b89170c0e03fc41c809908bb10841fc83db124503fe13e80fe888722ac1ea8917014e205c221894109061174216846e89070f544a3891688bb22ac22189410e7e0f5448b8607131e19c2221c87708862244053881707aa245c3038c3d085a03fc41c8453813211c411f40ff8c6e0a8c40b825911a61fc40a58af30e0203fc37d84b088870f5448b8caf1072216421f8255128110fe14a8d3684ab21dc053881704b22bc41ea8917085a095438c89c70c5a108449a8dd90a2a1c7212ac877014e205c21682850296096457883d5122e0bf412a84f503f207dc21f879d138e18b42108b050e3910fe3f884af11a632ec22985551b6630a21ebc29b1a6d0f560538429102d0e5e1cb88d4814f029c48b841912460f544748dfb07ad102629583c706bd0fae0c88a6287af009406b80ab11a90f560538427122d0eae29083d683db149c0c987c2814f314c3038097128e31bc43b8af1075622ac12b893510b2235430384ab012e) (ReplayFast.packedGroup 6 0x1da442c4189831220620ccc7531076038c42b828904ae06620c4c84d019a2114071885705121d4c41d8257083a06240ccc2f711fe050c1c287f683131ee43a9883b10a2038c42b88410726215412b82a1055a216434f8a21022e0d1c06787f6824b1a7c3b9411b90c207dc4114115934e26742be818905521742071c0e300ce01cc741883c81c7212c301811501c62154352841d109a0f6c08d809715060fec5838479175a31bc19587531076095c30888d90f8d046e425811501c6215423486a481c701cc41e821f1096045407186650a9a1d4c41d88511bb21e245118787133a147430186451cfa1fdc08d84e70ea620ec26985dd09aa1f3c4b0884c82371d4c41d884b022a0ab442c842d0d35038e039883d0c063aac237829501c50456039883d0c8a0a5436c80e39cfa11a2039c11b04ba038c5c987b910821d4c41d819900e6045442b411b8ea620ec0cc87b9108201cc42b80e304ee09745c98605024a046c0c0c69510b1046e31f811b052e108c42541258ea620ec0cc8719138e0492071c7531076066438c89c701c604966ec885081c7038c3dc88410ea620ec0cc807310ae0a8c109861104ae1c544ce823b139a1c2c17288550302216431f869909fa046409288f5092a369c0ff418184261d940e88ab30a6e06040d941258c7e1a6450a40e38ea620ec12b81990c221c644e387c10c5901ce12b86110546084c38a899d047a1c644e3871713461c2c31b827d0192098432b8659024a01cc25884350712038a0dec6370546084c12b8611037a25ac2ad81c683331d8c0cc8351819a21120ccc75310760d443b186070546095c12e819905ee050c1c287f7085a2bcc22988188ec71d4c41d82a306a2095c12e819905ee050c4258b3b0846109c033841910b22114426849910a21d8c42a869f07870f1c05a43518ea620ec12b83511bae206408a83c288d310b43fb4115853a04521e1c7531076095c1a88dd71032212c033829d19110d461a881ef04ba0f0c231847308de11dc5d6884b1726019c59d88590d3611a4428876310aa23d42c483c70b911d8e3a9883b0546084c12b86111bb20bdc3c38143133a26345a644699096109c42243c3878617dc32f86410c86212c0668a6510890f0e234885907861a5659d884a87870f0c42a86a50ea620ec15182570db2033413b884505ee050c13643c388d2216431e875310760a8c12b861100b6212c06688450fde016c42586030c7a1d4c41d82570a5225244ac8851109a37643c3899d101a0f0c2f889ef0fed11a631f869b08d211ee302867088d311a4425869b0ea620ec151825704ee0bdc0a184cb09323792234c69b0c7e1b64301875310760a8c12b8bf715e623cc3fb404b8c7e012a1a8c75310761f7442b825d145209dc5c9811510963224033411b88ee1a5208ac607186d03ee07d884b0c0e114a07dc171085236543fb405f8b261a5a019c11508d20f6c0b4809501aa02ac06d80cd07ee017c541884506660d442f18ced081600cc08d80fa822b05a404a80db01fa0452234c169012a035406d80fd0ea62af402f811588d211ec5d68c2516a5017e04a80cd07ee0454422833300bd159637783b887871d4c41d82590142159433b83c310b1148e2f58c688787005441f428f86922d3a08dc28f023509a61ed8740819b107c42683db085e1fdc1a4874080c7109c425841f109a10bc3fb842b0692194c3a9883b0c2221043dc84990c3e262417987f110aa148c06686a3107e095c31685bb0392206441e847102d6025446083f7099235ec03183c3022a046c5d6856d04d21d8a066c499019a165c2c986df099611b43f9c461175903361ed861f0932103c6d3868d0c8e2eb42368c55019a132a3f8c61f09321a7c61684fd080e369c5d647eb920206844a6405d8b5a01742d5403f807e12423e9c29b0c0a2ffa3adc6ab06261f4c18847538ea61d6a0edc1db06211f4e0b286c68eb71d6c10e80ad0fee1f4c12a87308fa721443ad8209008e212c545829b10ae0a3441e8637043a1f4c4458277015a1fdc21684210e1a1c6c426885910aa0f6c31387f08fa71d6c42582cb057e219c42c883d0c7a1ecc13b829b0606215c3e983db0c4e1fac42282c90016214442a87f193962e243cb47eb8eb602b421787f68fa71d6c05687d18e621fda3e0c51510a11ece545884a8593064c29482c88f5b1aac432472987b61ca20ffc41d1099017602e81fe8efb2404386477b8d421cdc47b84cc87fb0cac4a383fc8eb71dec422877d0eb61fda3bec77b085e21123bdc83f0ea6212c629877d0ef51e16237894711e10a5e31f88550d32319414b866e8efb1fdc303877d085a11bc10a477d92aa1fda3bdc83f0ea6212c62987f704b62a2c3bd842d04560874303894707f20fec230832b15ce1df430688d88efb16340e6477b8ea6212c545860718a61fdc14f8947085a11c458547718d3e21823b4c69f14411d6e20f80b08ea7019c3a4c41901611ca61a086230e5226220e6c40303991d1e3038733928e31ba394c13d09490ea6233864307ba0ea238fc46715c1032e335881112fe1d8a015c02d0056084c065471d8d522472386c6a30e191c6e355870d91ee0c5a37fccfd19711bee09a84488de316340c9852918b20b26164886712022c9a067c52b019d1a5634d86708bff2fdc41b459b86ee05fa1adc6070051))) (q (q (ReplayFast.packedGroup 6 0x212c0438857008220fc21184290fee05dc0108277017e2064141883d12960c4c07dc2090ae502fe020883f084603ea043c0870fee020405f41358bea100c36840cd8baa1d2a02ec05d0846212c040c02104ee2a2a02ec041107e1aa435186ab10ae216442a80810a5215ec28880410ea620ec30887b910a2155c0668ac5100a1e3c15e82bb0e5e0172066c041107e1d4c41d82590fee05dc01280d901561d3a040c0cd0102010441f86a910ae1aac42a86a310b205bc09b840d013a17b42f985190af6008413b8041107e1d4c41d861102822b14402878705420ad44ce89a7107a26e41378185026a27144808b1e82df146419d81810283178c01082770ea620ec12c8140819b0204020883f0d56215435188590ea620ec0b7833b031209643fb81770199062628c8181958a1e1c4d38c9d10a105be040802104ee04dc20589890bd2212c214814198f61fda09bc041107e1aac42a85190d46216435488570c621d4c41d8485097a2f841ae87a9138e2b1412c80250fed0206020883f0d52215c35586a3004209dc2ce834101f62064141883d043e050428587cd03d20dac2a2837f04e604dc040807b0c4505061a0859d0bf6102c25c895910961d3c21482d30fed046e1e4802306b903e60c88b1e81c7126443083a3100d0086020883f0042212c21184290fee05dc2138845019b3a1c5be40bf8852212a059c3e3064d021e020883f053639f2010c02106a101e61ef83db01850086020883f00f200843fb8063812e018a010c7310ea620ec12c802110aa01e41e38041107e1aac303861107b610440c480ed10b21b1c4288515016609b464584c711ee0ccc2498bad0e12162c42b80870b9102ce010885500f2010441f86ab095501e60108855083a213403c8a8a814f10f4541407987b6181c020883f184a0a6c1468857107a2c543ce8755085a1fdc04b8a8307f60cac1cf8a3910a100ce1468102804300cc3fb842d0c0e010441f802110ae0a6c039c6a9122100865e88753107600cc3fb802110b218c46978b908067010441f80970066018e0bb8b7c80671d4c41d802110b2010441f8e47130e0a3441e82b512f6215c31880331032025c303841d162621343cb8a83139a2efc48180628043010441f802100e61fdc723898706160e12039c7531076010441f80210d3a215c12c8611038a2142010c041107e01cc40382cd00f2010441f8469012e00840534079808220fc039880702f20e8c0c084990fa101ce30380730bee19243238bad15ce01e423683f480f3315404b846880e7181c039861f07b62e5403c86910a86127c5d68ae7087e0fea039c041107e213405981ff019a05bc2ca88f700e617c4348849d023501ce020883f03fe02cc066816f0b2a23dc2a1854701c611c4408837f17a201cc42b86070ea6391c30086870746014c0fb8097012202fc0a080f9051a28120fbc60710a2155c387416f808220fc05981ff019a038c4268693093a12ec0b7811b80a6046c0c0c0971b5105be020883f055e0c5a08dc4210fed038e033897d0be223c2066c72b008220fc5d68ae708da0ef403383f7073a011c04c8030816701cc2cf856c80e7181c020883f0536005400d863f1b36119c5d6853d00e601e6303861f07b6391c3004073808220fc14d863f03fe1b62033c8f70996134424e86d680c71674394404182360604039883d008202cc071885700c62114033804110a21d4c41d82570c2207dc4258471019a213421087f719e60cac0b788550d3e01e20b7c2b70aae14743c4896b144632aa066c1f7109605bc071885700c62114039883d0c9621443a9883b04ae18441ed861f09320334205869710aa0cec1a08575056e147426a8c8083ef05bc039883d0c96019c42880e310ae1d4c41d82570c22106442688610d3e21540ccc2b70aae14743c4896b1446268c2eb865d07de13920b7c0e310ae018c422806700822144039883d0ea620ec12b8611104606640b783c90366112c238846508ea212c5d68419109a049442a81c799460ada0d9c4d10d0a13220ccc04100e620f4059c423195e212a033c04100e620f408d884b084e10a403380b3108a00a442c819919da208a0ccc073107a046c4258429005221643258419109a187c13b821f084612644cd411b808201cc657883c819b0f1c0c44041823601043dc8753107621440718857108220641c9828904ae0b9430880cd108a06640a7842d0fee2f6c42c81b305ce291415582a90d820154012838513ea04bc0bf41b38c3e1454169874e8333046c066884500821ee43a9883b10a2038c42b884110320e4c42a82570c220f1c20885150c5a1e444c8818910b20ab40cc41898d3e126409284070fe6131a08dc0410f721d4c41d885101c6215c420881907262154039883d1096109c03384231676211442c864b0d3e126408d4041909a010420c884a80832134039883d008217942fb864d0c9e2eb420e846d019a3a944224041909a1ee43a9883b10a2038c42b884110320e4c42a828904ae1844066884503121c5438b8719132227344d189c70c5a107421085110a2a0f1c3fb8025081206cc020844b08c22d9c32e8ae710b215342c4869f0b8501063dc875310762144071885710820e4c42a83c7051218440e38859164a010424282050dbe13220e3c3c70d3e2ab436f826c83671d4c41d82a1055a) (ReplayFast.packedGroup 6 0x203c2ac851d005e205c183829b0ffa0a8402482570ff220a402a81f9052a1fec14e87f504ee1cfc30287b10ffe200449480710eb2264437c82f90382070c0a281ab035a00b41a240cb82120874017873f0c0a005c18089470c0214f4089856e8093005c4098021060e0a6c3fe81f904ee0bd438c89c70092202423789591016183c7514049802e204c0108109060e0a6c3fe81f904ee0bd438c89c7005e1cfc40b86050832202c24c868d009219b425e85af01950126017881709320424183829b0e7e19ac29d8048860f0424017873f102e181433786710db212f4404853b060e1a3424c8b86860f187c20c880a82831094256402f821a1ff414d8397021204343fe829b101e005c40986050ff212b41508141089611cc23b846f097a2e943fa88090cde09cc010810b0a7614f43fd827f0c7a182c3d887ff07061d443ac8755060e273437c832f005e19f40e185a707150e0e21388031a1214a43e68b86828304343fe8109053612b4150880f002e204c28e860b0c0a1ec43ff8acf127619cc2fc862f174a1fec2a682310706174c1ca821300421b845fe880110121fd4038842710060c1c2a78d0909da139c29483310bb61364190844502821b2c228880b0e22123421c430784fe084c3a887590e16273437c8ce9024e074401580e1060e186a1c8c0910a1d042634d86a9102e012e08687fc80931ff408688170996131c2d883911b1618942f88449025a04240bd40178d4a005c40b810d0ffa012402543a98c061c7a13ec3c70a4a1c82025cacf053618a2024c017102e04343fe86a508e612f45d28048802f0ea400b846f097a202409286c910160f1c13e40178c7e1a9423d86a5009615ac2b48d8b092a131c2b585691b16125431f86a50b3e0f342db868d0d26188440387f9002e1ff2025c6a500950ea635283a909ea15a402544f587521a942cf84f50bc6188458d826518ca1fe46c585bf002e12543bd87fc89eb1a9431f83a909ea1a342da804a89eb1a941d484951b1615ac02543a988de202425e8125101614ac13ec4171005005e086881710261a6412b82330ad615a4334866b1b16203c13e880909ea0f7400b87910c32254c1d482b90db9005e086881704ae204c13e84f50ca6264400b829509ed09f6211827c89ef375c3fd427d8ad215ac6c5866b021a205c24a827c89eb15a42b58d8b10121a6431f849512dd09f62138389100506f613e81bc899306140c984d506ba28e4195835e86bb1d444d384f706760d7225ec46308e6362a258c5250f9912ae3038960891f18fc30280fe88d31834307880b040f064c53b41958ad215ac17741138dc21f22086c469091e044c409819500520434195820707b61b841fd410d88d200a433c84ab04ae1fe4370810d09c512ae0ca880f0c161b12234c815101e11a423ac561004111a60ca851509aa18c42348992840f22541a38953040d044e089819488d30a1c01044678c0e25e411844658c1a29c21b5c3c706d509c624c858082b309c4374815888a70f1c462443d8c62084c15a82810cee36ac13044358cde178c3e1441b85020ad432e87970f421c2c37c802b03850fc6003832485771a8c324849505750f66214880e87ab0f54239863887ab303c23b8a30877315742d6439f82ee1a8c18b4389878e1a7c26341f19c5e07c21b5c6df01690aae0fc855d050e1e443c4878f1322268c39784f519220bf465d836905620a8415586970b9e15d46b9435184260ad45594333878e23b4384432d869a131a185c7a70f56288c39781bf0b590bde24e877c822b35b408a871483bb077434742bd8e4a0ee215dc3a313ad0aa60ff83d483c32c5c0db81e10a0d09ce2ac802084df1354196832f07b107de41881f7106e09cc154881b056e09ba154c6370aae147415487f517220ade140802085530aa42ec42af87e22df4564427383ee20dc31b88310aae147413b826f10362e443fa827310560aa6211842702ee20941f88b7c84e7181c0c18097083a251c379882d01ae02ac571426f8aae147405687f5084210a4217882d105620941ed86070fc613545718091193107de1728c0103ee206c0ff808d0f0e27342cf826f107218fc34e8605002a006c6cd8ce504e60aa41888807125a05e2154c90114a211fc0b242738626255c18c41ff84b207fa137c26f03ee206c077882d056a19e410986110b3e09741a78bc30eca12142ba82730fea09640468787133a08ec0c2850d052f10bc41242738d5205dc2658313016a11cc5b783d10f4a1f92137c42d03ff072c3fa41f785ca300457189cf083620aa0cfc2bf033d03d620f80f483d30c04320864305de1cfa07ac42708561834290834903d2291417381f9085e03d20d7c5610345067e14a8b4881eb0bcc0cf80f5054218340d781f7169e242a0fbc61f0932262420589130bee1dc20d7c1f710ee0ebc0d741f7855a018207ac2a10ff220244058813055a0f6c40b861f09321a7c07a41e984ae096c0cf88b5169e21a20cfc3391012202c40083db15bd062665888748303268c5118561050e2a5a00bc813102a202440b87f50d32005a0b7cd2910e9050613f863d19d20864365413782be067a05fc22106f9021e333860312f208fa040c947125101ce2158896808318f440640218042211404084271095008601082770f6601046f2405d8c0601ca020c05d0102)) (q (ReplayFast.packedGroup 6 0x3360fb881c8093012421186a8809320c40fb881d019a067c3fa881b04b202343c48a2300910c260f586de85ff168c67242c987ea0cd41b983c1080e31c426842bf8ae605e417f427b89de2dda137c0b110d506ce2388137036508d6401842911b5065e0cb81a684531ef4691892e83bf0fcc646415987b2243a0a0c33104dd041e04886508203024400740c7800e003e0078800810b08843b04059857e35a4533828d03b500ae30f891880130024409845100b2229c199802a80b3016449e8009102602140158395106a096c0a58289043e031c439888b01860a8449f80210c622ccc38040c78012204c214891300b224f41ca883504b602141198117127e0ab447f8715085e10844e688e5123e1b3447c40598012016440940c385aa222a004c0c311ca02141038009083a247a061c349084e0e0a004c02b0042040449e8395106a021406188a7018e24fc30e810312260a24004822912622ccc43986fd183e0b4c74b4103843e181c04b894707f62d3c1fc81cd08c22b9a063c101127a0e5441a82890d6610e448980970042251c62986f301b62ccc439814304ae325a061c101127a00ac10f8085072a20d414680ad068a261c1c788731226179c2f285e91262184422d80c7028205dc49f86310caa1e5c3ce89cd0eaa0eac4728025169a2a240d680c281f70a344a880fb0205031e015821f051a261c1ac4085818e0214409860d072a20d446587e9020224f40ac8607126213fc48984d508b6041c439834503be24fc31886550f2e1e744d3875509ca0eac1f68331083226f411a86b50e45077e063810710e6095c453802b051a0564303891308460502083c0851026056405688a706b6041c49f4159810a204c080802b018e0e3c14688a704ae21cc083893f0d66314c4894107810a10944094101820200aa063c085102600ac063893d0203181414a838e81930f4405a40c780421c1c4984085810a24c402c893d0e0e0082042c02b04b6229c146839a80b300ac2148e71122500ae01581df019222341ca883513420cbc49e8021162a1e743aa8059102624c4599842b12e623941c2852912860c2407c4059885a00ae015887300b208940044059819200ac43980590326222c16488e500122bd420f891e80b3077c44680c9005621cc1ae80590fa6181c4a3893d004224c413d8b330e1d01666a181de8057077c6a181df0c0e251c01583a511c900ae0ef86070192104c4a3832f127a00845998931111a18dc22282130c220b941ca883511961fa447883fb08961184573865b0f2e1e843ce870b139a1b943aa8973120a24fc15a80850a5a00ac20d812703a20964083805902b102160ef8607019202144a380c704b2204c37986f4818f021406481df00420cbc49e8445111a0e5441a8101013a1abc0638812820319dc21e8705020233520efc1df10261146214891283bf0d6406481df02ee244c5be8dde888b0d744464413844200221cbc29b02810bde35182cb1a8a0bdc59f435d872a20d413f802084f7307c27f82c9111503264538395106a03240a7888d04f60d7420988730c22095c15182e7072e10b420e8c1f1026081c48f441398a610b4409435d81920d66211891280d701ac1ae835909d10326453888d0826032449f84510873181c59d891281930e5441a8439127a11443038913085230bc40987970f3a26744e3844511961fa40de84ff019111461c7839b102510e6302863f0d361b644898429071e204a209c4131226229c59d8439127d11163a48872887310a44098419123e187c24c86db0011109610e8d03003e38340044413872a0a7c2378d4309d50e5e27f82e6872b0e541cb8812873710a44d08912872f10a44898607013210b42388a8312b90e56049839702d6036c00f8b7d183e03541ca8413084a17ac21c839b00f6002221cc91311961fa414c8293114e223459d81bd127e340c43944259226232c3f48d2d111a0e3c14c88a7167606f449f8873183a340a209c47109d50e5e21189130c0e251c1fd83f90de6198c08789a0872b24f42448605071f283c004438b843a35121c1cb4f12250d16599802086670a344d0432f85362682183c0b505f3132c1c783d084e702ac06a424f8516008210bcd6b1735033606689dc840f16741698025038714a4440418b8e4a1bbc19f818b09f1030e55e80c3008a27f20e0c3db0c3e126420740a18fea028441641ad81b201d406d419b878e1a94237809704da131c5838163094d0516237860307b60cca0a0c6a30281044e00b815502130a6c6a640cb8bf217940658809053629fa065c423002d01fe4ce89cd16aa19f40c2821680ab005c0168154809309cc4b9400b8d4e002c539402d805a1ff414d802d0ffa1f4c4e7850e805f07e428e8a44805b005c4a9820705ca008408688170c7e005c2348801101e123c57a842b082622940c2819d0336200c2a1802d10261a64504402d89aa14540fc85591a121d5467b835c802f042402487f9005e1cfc40b801710260084183827705361ff414a87fb00aa00b443080cb170e2022024c017102600bc40b8021060e09dc14d87fd052a1fec02a82570546012202ac1f90c421fe45f38a28805b0c1c14d82a100921ff412b87f90196202401788171052005c409880f005a147410e84691002109c03f8803049e0f24011819d099100b601080171026) (q (ReplayFast.packedGroup 6 0x95c032881a8113183428c807183f2075a032c0031056096c22e405b8d360c0201bc58d00ca206a013c0970201002e001882b103e20843da8ce504ee00840138295106e002c40d825700ca02343c887890d6226444d188391976045c3fa8103089a20c422a81488017000c415860719ca009c14a8837043e002c010883504ee1634061888b032620e413388bd128e1804594883109a620942908a5a804f207c001882b19ca002c41a8527103a0a7c32980271036163410e888b032616940f6813b0ace06944a48506805b0f6c3114027800620ac329852700ca095c15182130c2202343c3899d047606143e181a50c0e18ac30882570546084c0468787133a08f404e800310561fd405083db0c460a5a005c021004e194c56e80031056339440f88210f6a0a7c0fc800b1036184412b81d6804f20c456e881f000620ac6728277106e17fc14a855903f2207400d881b0b1a087444581930542009c38c87771b5a16b4016857511ae3a4c19487e6804f08742d2813b0b1a000c4158607103e1d544e38081011a18fc12d82e1005a07ac458401b879e28a2005c0031056181c6728295106e00842ae821f103e030c445883904ce1bdc3ce88310eaa147404040038016009c001801b103a087c01b881f00b6095c41c80c3103500de57180370036207421487f5001603ec21388250a5200940d3830d0fd500de21487f5001606444a182ae8037108c00180270036206c12b80cc8037006c20c833880070084214808d0f1e1cbc3c489a30f2226440138003106e002c4108071107200dc044881e806f157414381f905620da42a88c9105fa108c28d836d02421ba43b78157006e16146b94089801618740018837004e268c182881d051a0b1439d84230d4501c60018837004e02343c489a30aba288c3da86311842195422788310a3a13b42738331064201c45714027804e207c21487f5001620d42938003106e1ed43ca88390c3a06e4211881b0d3e095c04681c9103a192c08c87bf1442216c1e6884e804f002c41a85270416009c41c84fd0d42363c2e5806b100e108c1e64027804e206c077882d08521fd4211817715c6022c13940758c1618c42ba858f0cfa0a8438d40278c16000c41b8631106a082c0058527044e02b40c98a73103a209412988fb004e0a841bc842b0d5600842e685cb0a9a15d465f81a280d7288440886491461019630e859d107203bc41640038112002c1f48003180210a459d87f51072187403282571036064c057406580060fa46008b3b107210a43fa865f0ca617fc14d881d001602343c8899100ca206c1b788350d3228843df82df0016149c1f580251591019621487f50016087475785a480071814001881f00ea0aa40058003103e034441a881d00d620e403a881b011a1e1c4ce8b55030a1a9c0e585270416069c48e831100ca009c098817d04f901d6001881f01a220d4353820f00160fa410e8bff1b8601d42d240d1903a000c066c1f7103d01ae005863f00d607dc41a400387d2197c59d883900060334337400387d22cec41c8003019b108c34d40038016197c1f48b3b1072187432986711b36000c34685931462108c23140af83762b8a001c00b07d22cec41c861d05ca10ec23f83d50932127429d881108061f9c001819305bd01ae34c811918ca19bc6cd843b05d5002e005881f00d62e4c0578837011310a412e80d080d7108c005881f00d6095c05788370852183404488350a320454066881d01a30a5407240cd84ae02343c889910f0e26743da82a3042628a411e899903fa047c35d408981121534005881f00d6095c046878914460fa459d8839015e20dc2b4856b106228c428b8463092a0e244124089815e20dc302800b103e0fa459d88390d3601ac12b808d0f22264432f80210cde19b414a846308e62074518836f106a0494066406b8016207c1f48b3b107201ac05788371036002c40f84290fea0874302865f0716340c36f801f15d20222035c81b0016207c21487f5043a0fa459d88390c42183405884011a060d1c00f883115c6145426a842b011602a40dd882501a206140ce806a815f108c05780cd883220b2057cac90016207c21487f508020334058881b04ae02bc143897110a102be005881f019a10a43fa84010162206c12b808d0f12268c1f488210f6a2cec32e86571072112c317861f09320e2436d883505561d3a005c00b1061012635584528017002c41b8049033e145421184d50042006c20c8427105a2094057827714b502be0bb827b106a07fc1508b4d015e0c3a13dc6ab078e0c6407686c683ff1454318857b177e1e9c1858c9e833f002c41b80cd88ea20c2024c83908460122028c21d05ed012600d8049106a1a8c07d80cc80931a8c005883700920b1416788070596207436383cd103618dc010828100a220c42b08b9102221fd2024c20b073e006e21487f48017002c3228291009220d435386051276087c5588d9b0ad228c40858b5c8017012441a86a705ca082c0cf8c010016006c33983110c8209ec745419f809220d42b58e8b0017067c024883504161a9c1728c01000a24dc18888670856002c412419f809220d435382e5033e300456786730ad63a2a0cfc81b03fe02343c48a231062380400d8049106a072c10586a70ca60b946008605123a0c443378b6f0262190c320817d07a9) (ReplayFast.packedGroup 6 0x11bc1368709098e051445d411d8d4a00c401b806100b6167c0278b3b14661a940278429002e04741a380ce823b1a9443282051136126c1b5403180b600dc030814705de15ac3528031009e0c042fb86030ebe19cc14e8149003204720a4c603006e1a9416440318d4a016c01b8061028e0bbc2b583c10ebe19cc30583e9053a047419b839d00620ddc1b3411d878215ac01b80610ebe1a941b284c70266226c08e817a828f00dc03086a506ea15a40f4804f024b2cec2138896823f228c59d890e80b71a9402d85690c82010a08cc5e90bc6126c3d141178b16078a04dc1770631016e02d86a50c0a0a6c337867306c217e423b846f000e082c38e823102ee026a02dc56b000e138c0bb86a50536362201bc397023200dc2398146806f00dc0a481170c7e046402d879b0932106459e4117806e05245db8125022e187c08f841f0246385208bc63f006e052408c805b0f36001c08b4125823218fc35281248293046431f86a5092a118c092c4cb0b621a041324123800e031c19280ce823315ac01b863f0d4a0464091896f0712118c13580070832045c30f876a8247126424a8007167a0c9c20c8a650f3504662b580370232126424a8b3d083e385208cc0370c7e1a944b78689083e109c1358271121500de2c486a502461a4c08c8037100d046631f86a5024616242b4805b0d2612cc34685ef0a96098c0278119182e18843b380b5078e105c34441238ad2162409241198d4a18fc0158123078e1dfc352863f0056047c1c483c70d4a18fc015849502322cf2092c125028f181413241258ad21a9424e8121896e226c2e4411f88c611cc59e41198d4a15ac23985c906ca2c6c0ee86b8822f0c9c192841912561daa08ac58f0be617f40c885270a0d026604c800282070cac2b0895e82031e244d18a23144d03be52a835481cb1dbc39e8419092103463638482814317a43ed409582d6000a046c01f035a35f2035c095000501962388002808b1b7c06d80d5003e26da01ec1710005002e1418a428007000c415800b00ca20d201bc17910e1002e0358045103a00f441c8831006e02343c489a3001609dc1488021148e20da022c00b05ca011441b8c01001620dc35380031056180c050866f0ce215a40d240a1801620dc35380031056190474581a51c3d01ae00185d8808b00dc0468789134620c401e8839056e291c010403d807a011420e882c808b187c00586a1000620ac050806b0c1a0404072882516f6034451880ef077e0134022813915a2051a068c61f19a101ae050800b0416187c35084fd0a4e369c0688d8f032601ac40d861101c90406215803c81cb00dc0468787133a002c15082c50596207460a881a8143187c001882b07b60274207800b0d42187c04e80a116f6082c001882b093e128451880ef01ca13f42938d8e81df14ac57383bf155a0d7c011805281cb187c04e800301ca20aa050c00b0416187c3508037011a1e1c4ce800310560a8416288070596207440d82130c2208ec0c280a1093e1a2c06180d101cb0bcc4ea40d18016082c2938d8f0f8628c2061c52b0471028630f89c0807b00dc0468787133a002c001882b0186206c308803d05420b141668807103a23dc109823d013a292c0e080a0807b002c105839f0fea00f424c8562819b1a841e3838d0272019a01ec00b0d4220c401b808d0f0e269c001882b0e6e1a4c47b857509fa119401e882d07860cf2061c00b01861884165871b1b263512061c20b001500f6375803d05e501b635582bf0eb500de01b8021000620ac005860705ca339417f8c01106e030c3fa8097128e01b441a88310ac2068c3ce8755085620944298b7d07f6250c1958a390321030e21680378016000c41580371072060c3fa825910360e2c10e82cb0e1a082c17b4037801600dc355883500db000c415806580160b940fb82fe806f019441b8021106201b43ce87550f2e27342b080031056002c172818305fe07dc3fa883504b2082c40d8973006e149c0f6807513ca0e9a036c561000620ac00582e503460bfa032c0031056002c14d8ce48017207c032881f106201b441c8021019a1e244d18d25106e030c00585150f1e1cbc74d88350d4a03943c389cd0c1a000c41580d10cfe18bc31e86d9052a2072068c00b00da20e406180d10286207c4188021019a1e244d18d25106e14543c7872f1d3620d435280030d5a121426540e5903e20c40368839004203343c489a31a4a20dc153881d0c8a0ab440d82a1052a03c2068c81f019a1e444c880d105f6110c0368839103e0ab440d82a11062008406687891346349441b827716922e4a068c003103e20c40368839004203343c489a31a4a20dc06186ad1056180c511800b0a2a18340df81f905ce20d415386a512762072061cac10016000c2158825105601b43068097070a0094671859a80db0084418881f000620ac07280ef085603344128789134603ec41b80d10a9a15640618835034a1a642c4842d0fea025c2958385004a01b4671817e81df039401088310016135428a881f000603343c48a23134603ec41b86ad01dd03ee143854081df030c27340e58896030c068c8310016135428a896d0199030e01088310ab2030c41a40cd9062002c28a881f000620ac0468b8504b6117440d40c3804220c4001882b0a9a158441b860304c902be1c3845e80cb))))) (q (q (q (ReplayFast.packedGroup 6 0x189c51b417d8d3601820a3c21d18b2076c1264145878234e2078c8f115be118429940b98c162fa201dc293000500a601d8009121e0084014806101e221a412b80b90a2a051430c40b981e221a412b803b001200a4030861d09fa051c05c8809009e1a7c45f817d030310ac46d417d85a60ca4258414780760024014814700c103c601d80f1001105163c48181028e2452078c02900c2051405880f10371051601480611012055412d8019017103c62008421083a107c1a38145101100ee010890f00520184172859f0a3a013c01d84cf01e2095c12d8869101208741c58d030dbe007c574878081e324540fc802900c222dc3ea80b903ae20243078611016221a201dc17d01e2000c01d880881e300a4078806082fb00a4030818302fa2024078c2c301e1060e0108285121e00a403082570c2200bc0a780f082fb00a403080f110d205c620e80b0828f1a6402740f18d36013a014c02101e200a4487825b0c160a1c69283af0f261e5c29089cd11b6016c2ce83410f020f8c3db840b10d2121461f4145819e236a078c90f122a0514441829513ee03c40a38019004200243d7821b050a399c00141578ba2139a0a4c42d021903c648a814511060a5432282a1055a03c44344145828a09e40104145828a051e2168028828b24540278aaf054e243c1638020825b1a7c030412b98ce195a083c49900c103ce5be81d48137082c355809a81c700943b0808b1b4103362fc8b0081771064487407f8852243a03ec58f03ce1422036c3cb1b75019e48d86cd121d017e054876080b311ac00140518646251c1fd403f851a01b2015c5f10bf618f403f4015856a19dc5aa812703a21d941a7840509e210da005c06711ce00ac44b801500c210b4396807d08e2000c22580c5112a002c2ce8627130a22d412c8ac50f12268c1278b6680171cb4303800b0056225c00a842d0e5a01f402884611c2a019c062889507b600fc0e681071ba900fe470806711ce00ac44b801500c2182c216872d00fa11c400180c5112a0bcc4c48d83090a126c25d84b90002239402c80210d8e21f413f8a47062e1e5c1508ca480171cb406288950bd6002c179821d1b05002e2fc85eb0bfa019c473802b112e0054030860b085a1cb403e8471000601442308e150896031444a83db00161e5c159821f116a21f412c8798805710b4396807d00a2118470a80c5112a0f6c01580610c3e12643758a190c8e0bcc201805f0c0e00fc300402b885a1cb4062889500ce239c03e844b00a2118470a847100060a2412d8b6701761e7443189c70c4e00aa05dc28904b60ab45b389a511fd01f63968607018a22540288be50e59019e02880c5112a1cb4216846f0c062f92028c42d018a225439683db08da23c2015cac5130a07b460f400b88062d9c005802b0c9a21f201fc13b048a01f405d402b850621f410f84aa802b10bc21686a3002a126401f872d0dd60bcc015805108c211b470a40518d4616c4265880711ee165c349402b8c8e164c015403f885a005424c861f0d4610a407182bb0bca17dc323840b006e0fc4236804e806f131c1de83810f350056062889500b610b43518421002a0b3401f806708de248200ac421018a225402d842d0d460054230846d08de2cf40288920802b016c01b8015018a225402d80cd15cd00562108015124210b435180c5112a019c02d8607153a0fd42fb87d91a1e000448f40cd88420054490842d0d46031444a805b00a3204400080cd123d00fe21080f3110a18dc062889500b610b43518807059a0b2c1e483a316b621ac0d9849504b2000c14180cd123e028c48d4001800200fc0284001884210bc21680c50002014602880608003146430686530cf218c42bd812d04ee00842ae81a90cae05140fd81f30f2e000426e89a7139a13cc5f08bbf067e04ac15e412d8c0e2d144e7843f06fa0dec192894711a20e04313812d0972102a01fc519084210bc21681470b5e1e1c3c489a7139a268c01f8277139e052419388f08293112c35b8020828f09643c189cf04ee32d443741459a3a000c119857b0c6200842ae828b035230ec32b81fb03e61e5c4d389cd03162f845df87350e8604ac1dd8363092104b6048832507b6181c647821d00b2041a028c429085a1a8c027860700a20f6c30f86eb05e6038c15d864715ce0fec048832480a310842cf80511236155c4b84051884210b412c805110d503ce21686a3044500fe28c860d0c621fbc2bd896717c22d9c18f855b086604ac01f40e38d46038a051c51d0e8900c631684210a3a246a00cc6a50062190c2318acf0031016e2148a9280330064352805b0852013a02dc03108c600de1ee88f080331814352803108c600dc00b805b07ba00640cd82c880b7005c01886430d4a118c30280a3127600dc0308029009e016c24983e11c6a1124265812d01e5016e352805b084e225c06783470a4e0f1c06780250b9614040d3405b8d4a00c4231864300b6181433685c1099a125c44d405b80d21a9401884630c861814051866d0b82016c0bd8133098d016e10286de806300dc030805b032a00dc030805b00621a940a282ef0782051c29385cc828f00dc030805b028a0bbc3af86a5040a0f042bc8364828b181435280310c8219bc29386a50062161c52985c503b20a540db411d8b3a0d0a018c0370d4a00c41e38605023a) (ReplayFast.packedGroup 6 0x41c1068988836714ec29f80050a9a06cc3ce89c7059618344c2862c859704b40a342bf83fe0b52078c37f01e109fe10e8b2e84a70e6404d801913cd090609e81e083ef1cb4213880283bf077c35583990032082c0b189bb16ad077e09e81df012207843a341df86fa03c2003c461012e181c003805083931b7c21380b508762b5470a413d8a7603c2002c3990032001429d8570800b001407840d988c21c4c12c8d8a800b00141cc801906fe03640db86ab0416058c09e8b5682c700f414c8318827b00140e481e306f903661cc800503920dfc00c80d902c6025206cc39906fe00140e480d90b7a16fc04d80b5169e028c09e8107025106966d288a88137006404d41a1852209fc02940d9800a07241bf83990032036404dc09b0532058e5a78b5681b300140e480d9025a2d3c09e40d9800a072406c84b706fa078c71a80a30352095c0d2413d824a028a06cc1630b96226c05a813d034203620e4c52b03c206dc0e481de83c314ac1e386ab13e1077e0128b7d03be10220dbc1b917421ff20b1c163036d07260b184c5036f130c42341478a4e088c03082b3096e04fc42340f180320e642b840a9901e096c4514005873200642b880a9000a0e6400c837f01e22d5c14c40f18152001429d820b0d56181c4a3822b06fa051c2df80f0828f082c35585cb0a5631ba081ce6d101d02a605483990032040c2308065036a072c0108147036e096c08641b79152228c1458e6c836b031c5db414783fe04b429f853b0566018413d84b7059a08740db410381520e6400c80a30ae214fc29d8103025a07fc0308107170d040e120810281530e6400c8c530ae2279c1be8b57011602a404a80d48267086c1078d66826307fc13382b680db1a9c03682230e7e09741598061052209fc363805302622b3c021843b0ad20fc40038329059504c62b583c50b9101b614d806c82170d341d440ef827a1bea036c06d0c861a9c02180ef02161a9c1058319062204c429281470b960d4c0ea8132828f163c2808b2900a504ce1e585c11476014a077c60501de1a9c0a3810b032204cc0fb80528267082c353813302622472099c20b0d4e0c42077c06d0d4e190c33781470216149428485b701dd01b608585250d4e04cc03682bf0c8215a46e0870280db051c08585250d4e094c280850309c228bc1f886410ad2072403681b503c1094e099810b0a4a1a9c12982bf800e0efc2b582ea84a719042b484348267042c353832706fa0ca4192832306e2094c2ce84b10b1e249c497820b040e014c5018415027e04cc18a4253857e00620a3c10b00321a9c301825305de11e40a3866f0ad20afc016c02d05a612d20a3c6a702160bbc23c82530a4a00642f686410cc2001c0368147083a082c3b5802d040e280a0a3c6a710ce051a177c2530c0636343388ae70bee0fd215fc41d1679094e3018c78822b082c17b410b85de190c353820b05362b3c021891d022a0c444ec81310216094c0ea82be85ef05a418c411584161a9c14d87d31c3224745088311022a04c415f42ef949e0064177842b1c290bbe353829b0ad6174c175c52715b10b8e28e83e685c3083408389c085bb121404e87de85b7149433a42d980d601941fc42d788c21b7216ac24505650af61ed802d096a0ae409e8b0705790b4e09e82bc859f178c2f5878d04fa014a166c89b19890b2e2938504853f0f1c136852b098e04cc0ca889b16222b9a07ec0fd053d05fe07e817e859303f423f417b81fa12020afc0fd02f500d607e803481ef03f407b400382be000a163c4770005056e0ad800282bb0574001410f821e000a0b6c16d0005059e0b3800282d305a400142c588fa000a14ec29d00050a6614c8002811f023c00140e981d2000a075c0eb00050b0e33c84a8857f19e417142bd8cf2129215dc679094d01863468060856f1a4403042b38d1e0182158c69300c10abe24e806085571a8c03042a98b2a018214bc2d700c10a4e16c806085230b3c030427f859a018213ec2db00c109ee16e806084f3127c03042718b2e0182135c2c500c1099e165806084cb164403042638b12018212ec4fd00c1093e3458060848b0b5403042398d420182114c69900c1089e34e806084471874030421b8c920182107c64700c1083630f806083ff188403041fd8c9601820dac1b500310676172819c83ef0834114410b8522042a09ac5e7026907b630987ee83d318c433e41e78c1a1b120f1c3df15bd07762a983fe8187083406141db84161eb20ecc8a10145075e2a480a283ab149c1f541cf841a1ef204fc029013d073630183d6839716340f641c98ad2294a0e0c1cf1bf906ee10e888a8373096c0dc400b885e002a0b5cb3b0051028e014889c8127217444e82770126028c081c4290ff9024e44e80210376024c44b40a388b62d9c21387970f3a225c4e687550832227c211860b0c62040c45380a3040e18c468386fe8207009406780210812040c1a0409384ee10a43fe80030b46024c0e0841d02d62df20e0ca470f2e27341a7848508521ff444f81bf9c6a1db20cdc19b115106ee213889c8373096442e41b7928e24246ea41b3889611c44d5865c8353106444f41a590d6107c431419f84ae07e460c8dd8833b247c4358d21110a006c48d419b8032002209bc1370005065624a806083171bdc0fc874c8307246c437888907b6)) (q (ReplayFast.packedGroup 6 0x2a40fc855d00e208446258143070902a6097846d026602242308d6708de00144988c2704c602a41118347019e2d3a054c061055e0482044c12f08c211b46b3846f1266112c303802101e60b9440780a90396062c099800f07d2230c3f0800b0842246c1ed8107096a18040448543184e094a0c5c0f3101e052c17280a9025e11842368d6708de24cc01080050896181c142860b16ce062c00584210f421e7449883c7123626444e383db11fe2f6417e862d055a22240f7851110de19342e3854304fd072e17280a9101e0a140e58b6708421e8448d89910c4e157c47f41cb901e08340d9c421123504be097842d101d0696629886e831307fc122824c825f025c0c440f381e6203c0ac8607025e10b4032821481e704bc0798607128e0b640c4c41d1236038c3a340f3805204bc211809501e5060e02f824c825f14d404c815881a3112c2654079804a314c1c289f50c0e025c052812f126601e4068416f885a2052002c0050ad9003e0628221001d055e13181b4823b0974159410d84ce0aac18b40f981f2250a06bc28d1a9d02e63038d96803b05ac17286070172007412b825b0096025c4a3810d004a314c1fc80d708de393c055841d10d504360b582e504b6060a00ec01d02d6047404b800b021905261428e3305ea00640fc8008823b1d1c0b5401d817205ac08e8157017205bc08e816b0292062413b801c8313145430c87911322069415682a7085a06220d2c60b05ca0b9c6058143070a012a0a4c11d0c1605ac43782ad083a246c0d28149029e025c012801d1c3227d413b8889013a267a0d2c607058a0264541416f823a05ac0b781a5083a246c10382bc834b181c30582e5085a012c04b8385004a00744a383f90286043c67182770042199c335817f005e073c004401d939e00720b7c11d02d6055e629814882a3025c01281cd129d04763c2816a8223181c04c8065150503d604c806509d503461fd832b03cd02e60b580a5023a24cc0b580b911ce03d4305862d0f1e1cbc3c88991027a291417a82a70222223c010842b1d5a24f406888150296069207ac0b911ce24cc0a882e902220bb407a802082a302e40b58b4f02d6047405c815105e2239c305862d0f22264430388151816052c032809915060b520a8c60b027a0b9a05cc11d02d602e409ec0271ca102e630580b902ae0b9c15082ad10ea314c40a877902a2079205cc60b0172314c1c2816f02860ab417340b9827a182c316879113221e1c4e68815034a223c15380b917860b9c6058485127a050c0328356834b02640a9c607043e00ec118413d8c16181c08882e70286055c1c2809902790476499816b0a3a1454290811d001104f640a815300ca08fa08ec13d11cd029608e80a482af050c0a58385102904f609e841d085a24841038814827b0b2c20881e51029044615082ad037621d2068c019126600640b5811d012e03141ad80d107be25dc1fd832b022104761728c53034904460f3811d00410346727816a813700140ed813d013600640bb86ab04160c5c00281db01a212dc1e6805303d6171429382f31c6e1032068c0d10d8e1aac00285c903d604440294147800a02d42e4843b0576093a09ec0190aaa248204dc1770d56082c18b800503b604fc09d80b501aa0f0404d808b06f5047600c8005023a245409e825d02d622a421381db11cd04f600c811d122a00140a3816b11521aac09e41478032047448a8005025a04f616d814c823b00642368461181e161c08e812d041e051a08ec01900ca047450e8285007e22a208ec01908da11846078587000a04744548527074d047617280190c1611b42308c0f0806161c29381cb10ea0ab407881ef05ea1c644e3862d0a421b9c47382ef124103c600285c50982171a002c0190a9a001409e8123126603c40ef88a902d6047402589710822079208ec0f1024600642a68005027a24cc0ef88a902d614ac1e3860b004a0d7c19582cb0a2a13544b240f180320e640788123181e14ec499813d000a15340ef801911ce148430588a90c5a1e1c3c4899d144604740c2815710ea25cc0e54157855a055a08ec60b0032239c290862d0f12288c4b98527145a04743e1412383be04f4091800b0366060e5a7804a824706cc0328005027a153422586310caa1e744e38ac50f4226443cb89cd01e20e6412081230a2a359c451853f0a7a0a2469d82f70096052c5ec8421192e181c0c142f785121f841a483e9018a033c1a38401088e10c443787390d7e325a091c4110246227c177c42105dd048e208854d0246072c17582ef8596012a175c2890296108464b886a859700941c281d50dbd06ce1cc813d01e200142a6844b0c6219543ce89c7158a077c0518427083206cc0b5811f176e227c28a87c6836705ac44b413d827a06ca0e4c5f70436083c0e441b3859606cc1e3812d0b960f1c09682cd055e0ac442480b4859714ac0d94101820218b20e4c3f1020e083420541b383660b2c1cc82eb11b604b420c81f711ba094c2da853b0b7216dc13281c885d7086c1078e14859706cc096800b083e109c404890b014605dc08380b50b6e0f340d082b084a7041c1068060836700641cc85710a7614fc0d982eb05960bcc169889f04a62252175c1b30802107c44a8253112d06ce00c83990ae214ec29f812d0366239c0a382f305a60b5620f892085a7) (ReplayFast.packedGroup 6 0x5403280990192002409680e311ce031c29583c707ee098c14f85c281c710bc00140c98132181c2ac851d1bb21e2451183fd09d902be30880450006096c00a8021050e02bc0a5802f0012002c0028515019100161e3812d04ba0b6c1668005055e131a057c0f50121001e14385611346195c31a80fb1976288c18e80af0c65000e0488045002a001c40a80030ff207fc0108561050e181c10e894700e2033407e81fd048a18040dd84d3004e145464c40cd8c0e009c5ff40718c0e019404c83f88007001c3d887ff102a005404883e9008a184412b80210c0e01c4004812d000603bc44a80c90a2a097416d8005004e0852064c2870201000e1f487ff0f62184412b8071001204b43038065013203241e3826d018e000c13182cc81930a1c2b088030177148437e40718a3a01c2003c0910c0e025c4a386f307f2036c00386df098a12ec10782a9056201840028c16812b048c14f4091808a0054051842901221cfc0be8019002e002401080bb0802083408380b1056e047c15082c7050a067c04a40bb812200540108045014610a400b80bb083209ba05dc019001210a400b8dd90f2226441b784190ca6217c44282951c81025671181330191024602280a3085200540108091084e08d404a81070176395c40040bb885203cc14385610ff206dc0668009025a0f1c05d80b5098e07bc0a1844b189503363088287033102560488b870145024601080a30122083408386db0ef2024420080b1020e011400a8427012a0024096814501c600e405d820506d500e614388630f9622b443e81af037a18dc3d085150071025600a8045084e02441438561041a041c36d840101620254090845b0a5e1e744e38dd90f05025628e86fd10c5024668b8045002a1d2404a8009025a02440944095819a025429a8b7d025102461e38091019e0b341a3825c828f02ec0fb414582ea21c205dc3c701762192066c45b05122d6c6e981c6808b01140668159020e395c3b640cd808a20fc00a885d036e0514066817d025a22a40a38008819b0334022814908de180c0a88159020e0b4c1968c8a82b304ec3fe4151808a002c3fe4149828a033402281b710ba1ff441f80151152051c45380ef0275051e1458611038905160668065008a1ff43038099150604ee210889e819b01143fe804d8852028a022c145027607fc4bc8045008e01340c7827d059e03343c682490de6148c06d84bb098a0ada09dc145028e009409d84010292181c04b8385098a1b8a0a4c121004a181c04b8151070a38ec37180fd0dbe001c25d829705520ac20a3cb4f0289032600c817d0e7e0834083811f04a60adc23981eb0ece260c06441458146106409dc89f020e06fa071c107041a07f412980e3056d04e60128e0d0ed904ce106810704a60adc0f5876705be04ec5a6412f87da1392090c0950a6a2df2063c2d7018e2b9c23683f681d315d4074400788da001a077c10705c20f6c2038121036a086c23080ef099616c40af4121841e098c1294091809a024208fc17d0e7e041c12984cb06120ada079c017102903a60fe82be81c707ac1498052817b099c15580ad03fe059447b818f1456092c06682250262041c05e40bb8246131a048c2af06d502262fc820f0f76222a042c5fb0a1500a63218d5a802b021400a89330052228c5088761011602440ac406784ee0a341d940158052228c00a880f00ce05dc044891b1c9602ea044c015101e038c47082691d6d01fe0a384d080cf0054407841d0856246c07188e0802b01fc01488a3002a10b404486ab060624c4033886f000206ea06fc9fd01d2014a033c067111210a4487802911460a340444067802a00a4451842d0d560aac06f8283004224c412c8637056a07b40628b3307b2002c210806714d5037e21680c507b2108448781111235005601488a301be0a34444811f04260964308842d0c6e008413b812112622ccc0798305084225ac3cb891b001610a44ce870b139a0d04487801505a50486216800b0052228c10580c50ca6078429581db0a7600144f38d67028a056421f83f6823f10b401488a310de087400584290842243c48d83db04aa1f8c1d183c9000223c42498139126103ce4988b330eb9037e06283d90112243a054c17918e502264e7876080bf29441644029804203cc14287e1011200a40ac80a91266116c02f888907661e5c3d0899d0e16264406f874910dd037e31b8429050a095c30882a30426106454c8a29054a08f406f81f080bf0224172811f02b200a40fe84230832246c106810700be24c46138253056e07ac14986df10e2014a02fc0890fc2230c0798029015224cc02f886f0832246c12b81590b76109c2d7820711c1017e172808902b2087c08f805f031102a604481590152222414a86051aad02a6044802901e60084054886f04ae1844151821302921c5438c899d138e08ec11e8419170a108c0c2809d1236006429840a985ca022408f8159043a07fc0c1808905ca056408f827d04f6014c00f8e0d0ec102260448607015218ac40740a983662564044c02101e60a14225812f08de24cc044812101522d9c3d08991012e181c01080f3050a314c4a3886f0de60ab436180da8243022412b81a4815304bc04480970c0e02a41ed820d020e1b6c4cb40a9811204bc237893308960fa401080f3050a230c3f0891b0c1e))) (q (q (ReplayFast.packedGroup 6 0xdc18b40058006001403980050006006e21687fd004a108c05189f5083a227c0558e4e802f00940048097070a2c1c6718a3300bd001600b80051086000a00bc00500f2108c00140058006005400d8021050a053c00b859f0ab210b401387ff0f620014267881500620e4c0aa879f0ff21cbc06682e301d203f2002c00501121fe4308802e804f005c2cf801b0042000c00a8025004e133c02382230a52108c05180970c0e0e14629820719c61b8c530894f04a205fc0bd806904360f940d384df00c1011e28e8559050a053c26a860d084600bc05180970c0e02040524027802e006c0108003004a167c14284230146025c62989f51c32393c055841d0339005e0018015003600840048017008e009c2b0816e804f014c051806504ba009c03d406580a6028c303828509aa14540b78707036e03344a3822b1931014e1f48154808f005400180210036005c00480670053009429580970c0e0e146298ce30dc6298444d817f02f6069c02383cb1c0a279c0cb8076802f00242958285029e1cfc302822900fe108c0518089002e14543068971148a15340f780290cda171423c8156802f08a439f852b0446097400b80610186009c09f805300ca0b3403e810b0945022612d8005036d01fe11486050a56009421180a3012e0e144a38b0707f2338c44d8acb02fd01e65a780a280bf073c0bf4037954a065a00dc0370036000c3028155058a026410a40578c0a0a7471d40378036194c0018605053a283c1bd837106fa015c211879a8037008400180150036002402f803702de1584143807902aa181c04c807f09aa1454040c947193101fe04c825d00f701944a9407980f202643a3407983ee028a032c60707b612c41d083fa806f000c02f801b0012019403d807f004a01e41c281d5006d01fe21588e680f7019c0014065800614d421180a30c0e251c032807f00ca000c215807a80cb0054001802100be14d421180a30c0e0a1c2b0823304ae0204012838502861b8c032810f0bbe261a040c233002a000c010805f0a6a108c0518153050e158405d803880f7034c431405f800601ec02f8002803700540108003003602040b7851d0ab20a1c0aa80990112054c21687fb0ff2200431b8d4103262bd44a94089850e1bf2040c01b000601ee21687fc8037000c01080150ab2017c0fc853500ce04f403d8153111e006c0b8887480f714d44a38607002a01ec5a7807f870a0fe460e810f130d01ee28e86fc80cf108c051405f8846028c0358607128e017c71d4065854618dc380405f969e01561c2810f07f100de0b3815b00a500c622b82890cb9007e6cd866f00be19c200bc223023900160ff80548007000c002829b055602a40d0873f05560c4c04082b1056612ec53d400f8cde366c3c54007802a1474004400580060aac0028267017a04341058901055e0ac40448130800b000c00782ab000a005c40a84211242083408382b70bca086c1078006802f0aac0bb89ad062e082c48082af00ca2484183838508322452002c003001e0aac0d080a9002e041c00f80051029007e00f8172802f06840bc892108420234079400f8006003c05e810d0042082c0338008801f00c400182ab002e0024105871b0906099400782b1020e225200bc03100060aac00a807b00fe0084145806702ee23dc04882b10aea09c41548017041a0adc2fb862f13961e5c4d3840b0676119200bc60d05160aac5c38017009e00dc0e2409191ee05dc14582ab020e12ec00bcb5b0aae14745c3804f0c0e005c26a80010ff21fec1098637034604ac3ce83d30eaa324a033c0150a3a00c400182ab062e0c4c0f78901055e0ac42ba83b90eea268c068806680ff0aac019403180060aac0d0817900fe00c44388008806f11b406c40318062008414580150ac201fc00181a102f20a44133826b05561474048801502f200dc07b84410995024610685b1020a02d422583b10cba1e7c39785ab0aea0724030407f800606840bc82911202099c13580150556041c0ca803101ee008401b8009079a01fa01bc0a90ac209dc28e803701222e442cc40918c6e13ea01bc1790122013c01b80c10a722002048c419011a202a018c003055600c2040c3130622059436a407b855600f414c831280cb05dc18b820b135a03b42d482f8808b097c13081ab038203742b2403782f20232018c2911202058a00bc223129209c40c887e6801f09940f04007981e10a4003846d1229001e01b800a800b0e8c0054003802a011404880030e7e05f400c846f0c060c0436c80090a9a09dc28e8005004207e4007801704b6052c21082fd000e1c5c4ac8a23010221aa007c1cd1c9d001e0fc851d0c22095c6ec802f0f1e050c3978bbd09a1001639f817d053a1b62001c091008a000c00780af000a21d430381ff128e033407a80fd03fa09140c48601037607d4194807b04e900160038003002a011412d828902960084018800b0e0e0012018c5610012038c0fc874d1b31001e00180c501220fa402280650042181c04c8a83000e0024005812d0132181c032826d018e01c41fb8a9b143e04dc13185f1012a045c159400784b6005428e81f9000e1c5c3c48c91006216bc15081bb16b502be022800304b6031400a80910c2202bc01080c9050a052c071812d01de0792071c02f001103260108091008a000c0578607018a) (ReplayFast.packedGroup 6 0x3400280030b3e001c305801911ce006c48a80d7111e18f415a806301e60964210862d03da003c490401b8032239c008800d003605dc7328b7c80330044006829b0d520074027805d00310076008800d00360a6c35480a90c0a05dc50787a5169a22ba008c00d000600744548897002200e40798429006100e6001801d02722172008c003003a22a4006801100631e1405140118022003400dc42901e500461198003003a22a43028897001a009400880a308de025c37140118006007445486051c7616cc44b88930022081c0d4400d80060074006801b115221d4056816e8037003400d8605053600e40568e4280370034001801d10ba010c6298066801b0034473816f083a248446787ed006100360068039003500ee2bf8d6e807310b4089400d8c0a006c14d8a0f083a0c6c00688af0ed600c601882068037000c00e801b112d00de0028003002a135c0ee4031800a000c2cf8007002a15644b880e71a1207cc0fd87510eaa269c4e6877717362a8c11b83b5090d0066473829b139e22ba008c015000a000c15a821700220062017c631164a19f42428575117100a60018631000a350400a4019802a001428984d50426000c31e86170ab22f0c10b85a10f4e1eac0c386cf0da6050200bc015048e0012004c169005d001600480290016001400b86ab006e013c3038018802f00a40058017000600a400a8561000a00dc0518031082200e41458a470f42264409d825b11fe0a840dd82ea806300dc0518607002e000c01480150a2a00e41458a47016e1e7412d81b90eaa00c201cc005006e03d40514037885200a600b8003000a00a435580150416058c1458a470f2e273401b8039009e181c00c8803083e202c1ed803b0a4e01d407888f08077000c00b828b020500e60028029006e005400b80030d56082c0b1828b148e1e743aa8797139a182c318856107d20eac40181e10aea19ec2428146806f005400b800300520014355820b02c60a2c5238797139a00fc3058177015a120c15081e90aea078401b8e4b009d00de001860b002a005c1458a470f2e273459281e90f3a1d5438586310ac20014213887d10c6084c1a88261024e07440d880e101ca160c26a8515025e1782014c003009600dc0148003000a0b2c06780a302d60d040d44029802a145426a8029006f01e400183e9024900a600a80170ac200140018121004a0a2c2048a47065628f200bc009000a000c00e819b005227dc01c80190016005a00cc0050d56006400183c703c2076c12089e70a7609b42638ae702ca322c15d40298852005e0028003003a066c0798177002e27dc01c809701b6025c4a386f2802f000c002801d033603cc00c809b00920532002c009000a108c00b842d00520054145800316261e743aa842b0ac200ec020802d872210744a38607000631bc3038037101616740168341014d010600a828b00061d5c589403b802a202446d841d12e600da014c003014610b4025865300522d3a01cc04f0d4e2452018c94700620fec1958458806308741158466802f10b421189f703ae005c018829b139e0e440284031902a025c4a3841d12421bcc71f40178006007421181d713ee0014454804b1c76021c00b80728057022c45782070ed5003e3c38341001d001621680050846007c14c802b003e20243c08169083a09cc485401f8a6a0264404400588460014051801f0086000a00fc031003e02645a28607000600542938e3b1a4a02e44e789e90f2e0ca443d878304ae0102018c0030086000c00a8277148e10ac3cb89cd007600c444b803910fa2f3c05840318132251c3038054803f026400f8030808710b40254031813200ae3038947139e265a00fc0150a2a1354303856104ee0202002c42d0009003e4e6899d056a0d3c33b802b05b900160028299001e205430286a701962b3c6cd804300b218ea007c005001e14d40b4841d124209cc3bc400f85321a9c08a40058006007445480570095000e010800f0062007c0018005108614a420e842d02aa202c25a834107b609e44788b4b02f50016002801f000610742118037169e0602029c0970e6500de0138097040e242a018c005000601940018535084600c42158036806300c4002404584260114121400f803e088c0028003044e1cfc3028043159e0a6c0368399026a003c2b782b300c20a4412880ff06f9011e0568868804f00942948b7d19c6240407c401f802a007c01380050006011c004806900a605ba034c003000a009c032c42d00bf0a642118d4d1011011e2168239008e145426a88150ac20a2c0aa89530c0e0f6c1c88c9880a7346c57f40478532011c104890103420574189404785320c440298318803f1cfc002829b044e18146cd80430006009c02f856f008e007c216810880bf089c39f80430ad210b4113873f159e15dc0aa405382da0682023c047017e2842023c08f06f9009e001842b0006009c2118b4f11b500de3a388da804f005400280030062009c0048037084615640128d090eaa10743ce8aff13ee245449089f5012e251c0558996806f001400182270e7e18140218acf05360e6400f89cf06fa15ba013c003000a0094056820b047214ac0138037032e058418882650b8a363c15888a5053608b44f385710946083c1be820d01fd00c601281690a6a036a017c06b16f9009e10582390a56)) (q (ReplayFast.packedGroup 5 0x202c070840519f601140c681fb0dda2bec1db84da80030fa4006800500520a2c14080010c11004e007801b00260fa4216802c802700240078003001a18c4002859f000e182c00a85590af6135400b89a7139a32745cd80130c2a2f845df833f03a6122c39384af03f63104216828b00bd006e004800f000600142cf80150ab2001c00680190c62006c46d8809003a1bc44348b9104b209dc1458281158a220c3c3821f139a00f4294860b00b616741a0802f00462f8a00ec01b1012000c002859f002a003400c8631002e00a44d389cd04ee0a2c140805b193a2f845df803d11060eb419d84850542087c206830f138a1f14011401b800600142cf800d003207dc006801b04ee0a2c140803d003a14a401e8429170e1fec2ce8341043e008c187811b0ae5008e10489010406126c62380de803b000c0068631000a167c00380150ab215ec26a8017139a2efc150830f03de0ee462e877507de35c200dc003001a18c4002860b002a272c3cb8429170e273400d85290de216741a0802f0ff20a8415a87fb051a00cc00e88f7097e0644042840a803b000c0068005002a18c44e58797139a182c294802f0542007418785751202126c45c401b80520032004c00f0036181c04b800d000a167c00380150ab2251c3a08027001213541458c98803b0054001800d0c6200144e58797139a167c003860b1a6a2b6c0f4401b801e000c002859f001a00640bb80ad0036236c00e827705160a0429a887d0bbe08c445785e50bd203ac04189fd0156023200ec17700360034014841911ba00ac13988ae803700340908025051606b40e1801500060034318800513961e743aa859f1cc1006632984230586013a007c003001e0064217804a80330a3c21380a2801f003c001800d000a167c003860b002a156400c804b00360074011800b0842227c088828b038a1db43db81b880470a1c12d8966803b0034002859f000e000c2bd802917460a2c2108111113d006e001804d009500660078003001a18c400280150032181c04b894705b20fec145832b13961e743aa8a5c8033003c001800d0c6200143058015014605ac44b8121051610644e580b1113e1e5c0498029139a38ec29485e70141003e0018043001a005400285590006108c0518607001e38ec0668a0f050e07e45dc8782801f0054002800d000618c421180a3012e251c30382770d06272a006c01b001a003c00c401b801a0d2421381d913ee014a00cc42f01e5004600280030b3e001c01d8014801f10ac006c00f0022003400c88e710ea087405680f3085224544a3842100e2248412a817904120f2401188f100de11b401a400f8022) (q (ReplayFast.packedGroup 3 0x340028003002a135464e834b0a3d0026404801f04020352003c01500060034318800513961e7c39780110ab2167c003879d0eaa0c743cb89cd0e16267400083490c1629ac15a8213090a1af409387d701c20b4404e8ca103f60112000c0130036003407a828b001e002400d80010c0e000c0068631000a167c003860b002a15644e58797139a005c005842117221bc443583db05722a242698c98802f006c007801301ea002400088030a521bc43fc80170ff60a341c880b8802f1ec400a8003001a18c400289cb0f3e1cbc00885590b3e001c3ce8755063a1e5c4e6870b133a182c53582b5042600dc01782190d7a) (ReplayFast.packedGroup 2 0x21000600041a4842f03c62d3c4004003800600142cf800d00320004007842f084e107c404890b02ee0024145800f000210bc213841f1216000c002859f002a003400c880902ee002402387d50c62272c0058007013e220c71e811912020c3c160822f1271001e059800680171e743aa8797134e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2226918 : (runProg 6 (evenMask 217) (s2226918,get4 s2226918 0) p2226918).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  intro h44 h58 h60 h64 h82 h84 h90 h92
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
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
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z3947,(R u1 Z10 1),(R u1 Z10 1)⟩,(R Z1205 u20 20),Z2170,(R u121 Z2945 121)⟩,⟨⟨(R u65 Z431 65),Z4055,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1509,Z2379,(R Z3235 u64 64)⟩,⟨⟨Z659,Z4125,Z659,Z659⟩,Z1635,Z2639,Z3550⟩,⟨(R u1 Z823 1),(R u101 (R Z1904 u69 69) 101),Z2824,Z3835⟩⟩,⟨⟨⟨Z185,Z3966,Z185,Z185⟩,(R u121 (R u90 Z1271 90) 121),(R u60 (R u44 Z2233 44) 60),(R u121 Z3038 121)⟩,⟨⟨Z503,Z4072,Z503,Z503⟩,Z1553,Z2427,Z3299⟩,⟨⟨(R u7 Z713 7),Z4145,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1678 1) 37),(R u60 Z2661 60),Z3620⟩,⟨(R u84 (R u82 Z1008 82) 84),(R u37 (R u7 Z1962 7) 37),Z2860,Z3879⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4003 u86 86),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1366,(R u101 Z2311 101),(R u121 Z3136 121)⟩,⟨⟨Z544,Z4090,Z544,Z544⟩,Z1581,Z2475,Z3328⟩,⟨⟨Z754,Z4167,Z754,Z754⟩,Z1799,(R u101 Z2736 101),Z3752⟩,⟨(R Z1098 u18 18),Z2051,Z2901,Z3908⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4037,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1470,Z2356,Z3192⟩,⟨⟨Z609,(R Z4108 u114 114),Z609,Z609⟩,Z1603,(R (R Z2537 u81 81) u114 114),Z3446⟩,⟨Z790,(R u37 Z1873 37),Z2771,Z3789⟩,⟨(R u71 Z1167 71),(R u121 Z2102 121),(R (R u57 Z2929 57) u58 58),(R Z3927 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3951,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,(R u84 Z1225 84),Z2214,Z2999⟩,⟨⟨Z467,(R Z4059 u114 114),Z467,Z467⟩,Z1516,Z2388,Z3255⟩,⟨⟨Z681,Z4131,Z681,Z681⟩,Z1646,Z2643,Z3579⟩,⟨Z935,(R u37 Z1913 37),Z2834,Z3859⟩⟩,⟨⟨⟨Z247,Z3970,Z247,Z247⟩,(R u90 (R u82 Z1319 82) 90),(R u60 (R u44 Z2239 44) 60),(R u60 (R u44 Z3060 44) 60)⟩,⟨⟨Z522,Z4077,Z522,Z522⟩,Z1558,Z2435,Z3306⟩,⟨⟨(R u7 Z723 7),Z4149,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1704 65) 101),(R u84 Z2683 84),Z3663⟩,⟨Z1023,(R u101 (R u71 Z1988 71) 101),Z2872,Z3883⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4007 u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1388 u92 92),Z2325,(R u121 Z3143 121)⟩,⟨⟨(R u44 Z553 44),Z4094,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1585,(R Z2483 u108 108),Z3341⟩,⟨Z768,Z1818,(R u101 Z2745 101),Z3756⟩,⟨(R u7 Z1135 7),Z2055,Z2909,Z3914⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4041,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1481,Z2362,Z3202⟩,⟨⟨Z628,Z4113,Z628,Z628⟩,Z1608,(R (R Z2565 u18 18) u58 58),Z3472⟩,⟨Z796,(R u37 Z1882 37),Z2781,Z3821⟩,⟨(R u71 Z1174 71),Z2117,(R u121 Z2933 121),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1235,(R Z2220 u108 108),(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u90 Z476 90),Z4064,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1530,Z2404,Z3260⟩,⟨⟨Z696,Z4135,Z696,Z696⟩,(R Z1654 u92 92),Z2647,Z3596⟩,⟨(R u84 Z950 84),(R u101 Z1934 101),Z2841,Z3864⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u86 86),(R Z3974 u114 114),(R (R (R Z294 u66 66) u69 69) u86 86),(R (R (R Z294 u66 66) u69 69) u86 86)⟩,(R (R u90 Z1337 90) u92 92),(R u44 Z2245 44),(R u57 Z3106 57)⟩,⟨⟨Z529,Z4082,Z529,Z529⟩,Z1563,(R u44 Z2448 44),(R Z3313 u124 124)⟩,⟨⟨(R u71 Z739 71),(R Z4154 u114 114),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1732,(R u37 Z2703 37),Z3670⟩,⟨Z1032,Z2011,(R Z2884 u64 64),Z3895⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z4011 u86 86) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1392 u92 92),Z2336,Z3155⟩,⟨⟨(R Z593 u92 92),Z4100,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1590,(R Z2487 u108 108),Z3386⟩,⟨Z775,Z1848,Z2755,Z3775⟩,⟨(R u7 Z1145 7),Z2060,(R u57 Z2920 57),Z3919⟩⟩,⟨⟨⟨Z387,Z4045,Z387,Z387⟩,Z1497,Z2368,Z3207⟩,⟨⟨Z644,Z4117,Z644,Z644⟩,Z1620,Z2601,Z3505⟩,⟨Z800,(R u101 Z1890 101),(R (R Z2804 u86 86) u114 114),Z3825⟩,⟨Z1184,(R Z2142 u58 58),(R u121 Z2937 121),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3961 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1253 57),(R u60 (R u44 Z2226 44) 60),(R u57 Z3014 57)⟩,⟨⟨(R u90 Z485 90),Z4068,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u90 Z1538 90),Z2414,Z3292⟩,⟨⟨Z703,Z4140,Z703,Z703⟩,(R Z1658 u92 92),(R u60 Z2652 60),Z3616⟩,⟨(R u84 (R u82 Z997 82) 84),(R u101 Z1939 101),Z2855,Z3874⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3979,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1362,Z2299,(R u57 Z3116 57)⟩,⟨⟨Z538,Z4086,Z538,Z538⟩,Z1569,Z2464,Z3322⟩,⟨⟨(R u71 Z746 71),Z4160,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1763 u66 66) u114 114),Z2722,Z3722⟩,⟨(R (R (R Z1072 u69 69) u81 81) u86 86),Z2030,Z2889,(R Z3901 u86 86)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4016 u86 86),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u60 Z1404 60),Z2346,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4104,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,Z1595,(R u57 Z2497 57),Z3425⟩,⟨Z783,Z1867,Z2766,Z3783⟩,⟨(R u71 Z1158 71),(R u57 Z2074 57),(R u57 Z2925 57),Z3923⟩⟩,⟨⟨⟨(R u65 Z422 65),Z4050,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1502,Z2372,Z3211⟩,⟨⟨(R Z650 u69 69),(R Z4121 u114 114),(R Z650 u69 69),(R Z650 u69 69)⟩,(R Z1630 u64 64),Z2619,Z3534⟩,⟨Z804,(R u101 Z1896 101),Z2808,Z3829⟩,⟨Z1197,(R Z2166 u108 108),(R u121 Z2941 121),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u84 Z1213 84),(R u44 Z2171 44),(R u121 Z2978 121)⟩,⟨⟨Z436,Z4056,Z436,Z436⟩,Z1510,Z2380,(R Z3236 u64 64)⟩,⟨⟨Z675,Z4128,Z675,Z675⟩,Z1636,Z2640,Z3572⟩,⟨(R u1 Z828 1),Z1905,Z2829,Z3837⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3967,(R u84 Z186 84),(R u84 Z186 84)⟩,(R u121 Z1274 121),(R u60 (R u44 Z2235 44) 60),(R u121 Z3039 121)⟩,⟨⟨Z515,(R Z4073 u114 114),Z515,Z515⟩,Z1554,Z2430,Z3300⟩,⟨⟨(R u7 Z714 7),Z4146,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u101 (R u65 Z1692 65) 101),(R u60 Z2664 60),Z3644⟩,⟨(R u84 (R u82 Z1009 82) 84),(R u37 (R u7 Z1971 7) 37),Z2863,Z3880⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4004 u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1367,(R u101 Z2313 101),(R u121 Z3137 121)⟩,⟨⟨Z545,(R Z4091 u114 114),Z545,Z545⟩,Z1582,Z2476,Z3331⟩,⟨Z758,Z1813,(R u101 Z2738 101),Z3753⟩,⟨(R Z1102 u18 18),Z2052,Z2906,Z3910⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4038,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1475,Z2358,Z3193⟩,⟨⟨(R Z621 u5 5),Z4109,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1605,Z2542,Z3449⟩,⟨Z791,(R u37 Z1875 37),Z2772,Z3806⟩,⟨(R u71 Z1169 71),(R u121 Z2106 121),(R u121 Z2930 121),(R Z3928 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3952,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1226 84),(R Z2217 u108 108),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u90 Z469 90),Z4060,(R u90 Z469 90),(R u90 Z469 90)⟩,Z1520,Z2392,Z3257⟩,⟨⟨Z685,Z4132,Z685,Z685⟩,Z1648,Z2644,Z3589⟩,⟨(R Z938 u20 20),Z1931,Z2836,Z3860⟩⟩,⟨⟨⟨Z261,Z3971,Z261,Z261⟩,(R u90 (R u82 Z1331 82) 90),(R u60 (R u44 Z2240 44) 60),(R u60 (R u44 Z3072 44) 60)⟩,⟨⟨Z523,Z4078,Z523,Z523⟩,Z1559,(R u44 Z2436 44),Z3310⟩,⟨⟨(R u7 Z725 7),Z4151,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1712,(R u84 Z2692 84),Z3665⟩,⟨Z1025,(R u101 (R u71 Z1997 71) 101),(R Z2880 u64 64),Z3884⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z4008 u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1389 u92 92),Z2329,(R u121 Z3144 121)⟩,⟨⟨Z567,Z4095,Z567,Z567⟩,Z1586,(R Z2484 u108 108),Z3382⟩,⟨Z770,(R u44 Z1820 44),Z2748,Z3757⟩,⟨(R u7 Z1137 7),Z2056,Z2910,Z3915⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4042,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1494,Z2365,Z3204⟩,⟨⟨Z631,Z4114,Z631,Z631⟩,Z1611,(R (R Z2566 u18 18) u58 58),Z3473⟩,⟨Z797,(R u37 Z1885 37),Z2793,Z3822⟩,⟨(R u71 Z1175 71),(R u44 Z2118 44),(R u121 Z2934 121),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3956,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u57 Z1248 57),(R Z2221 u108 108),(R u57 Z3010 57)⟩,⟨⟨(R u90 Z478 90),Z4065,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u90 Z1532 90),Z2409,Z3261⟩,⟨⟨Z699,Z4136,Z699,Z699⟩,(R Z1655 u92 92),Z2648,Z3613⟩,⟨(R u84 Z952 84),(R u101 Z1936 101),Z2843,Z3866⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u86 86),Z3975,(R (R (R Z296 u66 66) u69 69) u86 86),(R (R (R Z296 u66 66) u69 69) u86 86)⟩,Z1341,(R u37 Z2278 37),(R u57 Z3110 57)⟩,⟨⟨Z531,Z4083,Z531,Z531⟩,Z1565,Z2450,(R Z3316 u124 124)⟩,⟨⟨(R u71 Z740 71),(R Z4156 u114 114),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1749,(R u37 Z2710 37),Z3674⟩,⟨(R Z1046 u5 5),Z2023,(R Z2885 u64 64),Z3896⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4012 u86 86),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1393,Z2339,Z3158⟩,⟨⟨(R Z594 u108 108),Z4101,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1591,Z2488,Z3388⟩,⟨Z777,Z1851,Z2757,Z3776⟩,⟨(R u7 Z1146 7),Z2064,(R u57 Z2921 57),Z3920⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4046,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1498,Z2369,Z3208⟩,⟨⟨(R Z646 u69 69),Z4118,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1627,Z2615,Z3506⟩,⟨Z801,(R u101 Z1891 101),(R (R Z2805 u86 86) u114 114),Z3826⟩,⟨Z1186,Z2161,(R u121 Z2938 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3963,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1254 57),(R u44 Z2227 44),(R u57 Z3015 57)⟩,⟨⟨(R Z488 u66 66),Z4069,(R Z488 u66 66),(R Z488 u66 66)⟩,(R u90 Z1539 90),Z2415,Z3293⟩,⟨⟨Z704,(R Z4141 u114 114),Z704,Z704⟩,Z1659,(R u60 Z2655 60),Z3617⟩,⟨(R u84 (R u82 Z999 82) 84),(R u101 Z1940 101),Z2856,Z3875⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4000 u86 86),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1363,(R u101 Z2304 101),(R u57 Z3117 57)⟩,⟨⟨Z540,Z4087,Z540,Z540⟩,Z1571,Z2465,Z3324⟩,⟨⟨(R u71 Z748 71),Z4161,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1765,(R u101 Z2729 101),Z3727⟩,⟨(R (R (R Z1074 u69 69) u81 81) u86 86),Z2033,Z2895,(R Z3902 u86 86)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4034,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u60 Z1413 60),Z2348,(R Z3183 u58 58)⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z4105,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,Z1597,(R u57 Z2499 57),Z3427⟩,⟨Z785,(R Z1868 u108 108),Z2767,Z3784⟩,⟨(R u71 Z1161 71),(R u121 Z2093 121),(R u57 Z2926 57),Z3924⟩⟩,⟨⟨⟨(R u65 Z424 65),Z4052,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1503,Z2373,(R Z3232 u64 64)⟩,⟨⟨(R Z651 u69 69),Z4122,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1631 u64 64),Z2632,Z3545⟩,⟨Z805,(R u101 Z1898 101),Z2811,Z3830⟩,⟨Z1198,(R Z2167 u108 108),(R u121 Z2942 121),Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1215 84),(R u44 Z2177 44),(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨Z440,Z4057,Z440,Z440⟩,Z1514,Z2382,Z3247⟩,⟨⟨Z677,Z4129,Z677,Z677⟩,Z1641,Z2641,Z3574⟩,⟨Z917,(R u37 Z1907 37),Z2832,Z3854⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3968,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u121 Z1277 121),(R u44 Z2236 44),(R u121 Z3040 121)⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,Z1556,Z2432,Z3304⟩,⟨⟨(R u7 Z716 7),(R Z4147 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2679,Z3645⟩,⟨(R u84 (R u82 Z1012 82) 84),(R u37 (R u7 Z1973 7) 37),Z2866,Z3881⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4005 u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1379,(R u101 Z2316 101),(R u121 Z3138 121)⟩,⟨⟨Z546,(R Z4092 u114 114),Z546,Z546⟩,Z1583,Z2477,Z3335⟩,⟨Z761,Z1814,(R u101 Z2740 101),Z3754⟩,⟨Z1129,Z2053,Z2907,Z3912⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4039,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1476,Z2359,Z3199⟩,⟨⟨(R Z625 u5 5),Z4110,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1606,(R Z2562 u58 58),Z3458⟩,⟨Z794,(R u37 Z1879 37),Z2773,Z3816⟩,⟨(R u71 Z1171 71),(R u121 Z2109 121),(R u121 Z2931 121),Z3929⟩⟩⟩,⟨⟨⟨⟨Z88,Z3953,Z88,Z88⟩,(R u84 Z1227 84),(R Z2218 u108 108),(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z470,Z4061,Z470,Z470⟩,(R u90 Z1527 90),Z2394,Z3258⟩,⟨⟨Z688,Z4133,Z688,Z688⟩,Z1652,Z2645,Z3591⟩,⟨(R Z940 u20 20),(R u101 Z1932 101),Z2837,Z3861⟩⟩,⟨⟨⟨Z264,Z3972,Z264,Z264⟩,(R u90 (R u82 Z1332 82) 90),(R u60 (R u44 Z2242 44) 60),(R (R u60 (R Z3074 u58 58) 60) u64 64)⟩,⟨⟨Z525,Z4079,Z525,Z525⟩,Z1560,(R u44 Z2440 44),(R Z3311 u124 124)⟩,⟨⟨(R u71 Z733 71),Z4152,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1726,(R (R Z2694 u114 114) u124 124),Z3666⟩,⟨Z1028,(R u101 (R u71 Z1999 71) 101),(R Z2881 u64 64),Z3885⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4009 u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1390 u92 92),Z2332,(R u121 Z3149 121)⟩,⟨⟨Z573,Z4096,Z573,Z573⟩,Z1588,Z2485,Z3384⟩,⟨Z772,Z1845,Z2753,Z3762⟩,⟨(R u7 Z1139 7),Z2057,Z2911,Z3916⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4043,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1495,Z2366,Z3205⟩,⟨⟨Z635,Z4115,Z635,Z635⟩,Z1614,(R (R Z2567 u18 18) u58 58),Z3500⟩,⟨Z798,(R u37 (R Z1888 u5 5) 37),(R (R Z2801 u86 86) u114 114),Z3823⟩,⟨Z1177,(R u44 Z2119 44),(R u121 Z2935 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3958,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u57 Z1250 57),Z2222,(R u57 Z3011 57)⟩,⟨⟨Z479,Z4066,Z479,Z479⟩,(R u90 Z1533 90),Z2411,Z3262⟩,⟨⟨Z700,Z4138,Z700,Z700⟩,Z1656,(R u60 Z2649 60),Z3614⟩,⟨Z961,(R u101 Z1937 101),Z2847,Z3868⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z3976,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,Z1343,(R u37 Z2285 37),(R u57 Z3111 57)⟩,⟨⟨Z532,Z4084,Z532,Z532⟩,Z1566,(R Z2459 u64 64),Z3319⟩,⟨⟨(R u71 Z742 71),(R Z4157 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1761 u66 66) u114 114),(R u37 Z2712 37),Z3691⟩,⟨Z1064,Z2025,Z2886,Z3897⟩⟩,⟨⟨⟨Z334,(R Z4013 u86 86),Z334,Z334⟩,Z1400,Z2343,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z4102,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,Z1592,(R u57 Z2490 57),Z3390⟩,⟨Z778,(R Z1865 u108 108),Z2762,Z3778⟩,⟨(R u7 Z1148 7),(R u57 Z2067 57),(R u57 Z2922 57),Z3921⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4048,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1499,Z2370,Z3209⟩,⟨⟨(R Z647 u69 69),Z4119,(R Z647 u69 69),(R Z647 u69 69)⟩,(R Z1628 u64 64),Z2616,Z3519⟩,⟨Z802,(R u101 Z1892 101),Z2806,Z3827⟩,⟨Z1191,(R Z2164 u108 108),(R u121 Z2939 121),Z3939⟩⟩⟩,⟨⟨⟨⟨Z141,Z3964,Z141,Z141⟩,(R u121 (R u90 Z1265 90) 121),(R u60 (R u44 Z2229 44) 60),(R u121 Z3036 121)⟩,⟨⟨Z493,Z4070,Z493,Z493⟩,(R u90 Z1545 90),Z2418,Z3294⟩,⟨⟨(R u7 Z707 7),Z4142,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u37 (R u1 Z1666 1) 37),(R u60 Z2658 60),Z3618⟩,⟨(R u84 (R u82 Z1000 82) 84),Z1957,Z2858,Z3876⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4001 u86 86),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1364,(R u101 Z2307 101),(R u57 Z3118 57)⟩,⟨⟨Z541,Z4088,Z541,Z541⟩,Z1572,Z2469,Z3326⟩,⟨⟨(R u71 Z749 71),Z4163,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1773,(R u101 Z2732 101),Z3741⟩,⟨Z1080,Z2048,Z2896,Z3905⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4035,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1447,Z2349,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z602,Z4106,Z602,Z602⟩,Z1598,(R u57 Z2503 57),Z3428⟩,⟨Z787,(R Z1869 u108 108),Z2768,Z3786⟩,⟨(R u71 Z1163 71),(R u121 Z2096 121),(R u57 Z2927 57),Z3925⟩⟩,⟨⟨⟨(R u65 Z427 65),Z4053,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1504,Z2374,(R Z3233 u64 64)⟩,⟨⟨Z652,Z4123,Z652,Z652⟩,(R Z1632 u64 64),Z2633,Z3547⟩,⟨Z806,(R u101 Z1899 101),Z2813,Z3832⟩,⟨Z1202,Z2168,(R u121 Z2943 121),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3950,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1217,Z2196,(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨Z458,Z4058,Z458,Z458⟩,Z1515,Z2385,Z3254⟩,⟨⟨Z678,Z4130,Z678,Z678⟩,Z1642,Z2642,Z3575⟩,⟨Z932,(R u37 Z1910 37),Z2833,Z3858⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3969,(R Z189 u66 66),(R Z189 u66 66)⟩,(R u121 Z1280 121),(R u60 (R u44 Z2237 44) 60),(R u121 Z3041 121)⟩,⟨⟨Z520,Z4075,Z520,Z520⟩,Z1557,Z2434,Z3305⟩,⟨⟨(R u7 Z720 7),Z4148,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 (R u65 Z1703 65) 101),(R u84 Z2680 84),Z3651⟩,⟨(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1974 7) 37),Z2869,Z3882⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4006 u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1384,(R u101 Z2317 101),(R u121 Z3142 121)⟩,⟨⟨(R u44 Z550 44),Z4093,(R u44 Z550 44),(R u44 Z550 44)⟩,Z1584,(R Z2482 u108 108),Z3339⟩,⟨Z764,Z1817,(R u101 Z2742 101),Z3755⟩,⟨(R u7 Z1132 7),Z2054,Z2908,Z3913⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4040,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1477,Z2361,Z3200⟩,⟨⟨Z626,Z4112,Z626,Z626⟩,Z1607,(R (R Z2563 u18 18) u58 58),Z3469⟩,⟨Z795,(R u37 Z1880 37),Z2776,Z3820⟩,⟨(R u71 Z1172 71),Z2112,(R u121 Z2932 121),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3954 u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1228,(R Z2219 u108 108),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u90 Z472 90),Z4063,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1529,Z2401,Z3259⟩,⟨⟨Z694,(R Z4134 u114 114),Z694,Z694⟩,(R Z1653 u92 92),Z2646,Z3593⟩,⟨(R u84 Z948 84),(R u101 Z1933 101),Z2839,Z3862⟩⟩,⟨⟨⟨Z267,Z3973,Z267,Z267⟩,(R u90 (R u82 Z1334 82) 90),(R u60 (R u44 Z2243 44) 60),Z3105⟩,⟨⟨Z526,Z4080,Z526,Z526⟩,Z1562,(R u44 Z2442 44),(R Z3312 u124 124)⟩,⟨⟨(R u71 Z736 71),(R Z4153 u114 114),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1729,Z2700,Z3668⟩,⟨Z1030,(R u101 (R u71 Z2000 71) 101),(R Z2883 u64 64),Z3886⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4010 u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1391 u92 92),Z2335,(R u121 Z3150 121)⟩,⟨⟨Z583,Z4099,Z583,Z583⟩,Z1589,(R Z2486 u108 108),Z3385⟩,⟨Z774,Z1847,Z2754,Z3763⟩,⟨(R u7 Z1141 7),Z2059,(R u57 Z2919 57),Z3918⟩⟩,⟨⟨⟨Z386,(R Z4044 u114 114),Z386,Z386⟩,Z1496,Z2367,Z3206⟩,⟨⟨Z637,Z4116,Z637,Z637⟩,Z1617,Z2594,Z3501⟩,⟨Z799,(R u101 Z1889 101),(R (R Z2802 u86 86) u114 114),Z3824⟩,⟨Z1182,(R u44 Z2128 44),(R u121 Z2936 121),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3959,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1251 57),(R u44 Z2225 44),(R u57 Z3012 57)⟩,⟨⟨(R u90 Z482 90),Z4067,(R u90 Z482 90),(R u90 Z482 90)⟩,Z1536,Z2412,Z3263⟩,⟨⟨Z701,Z4139,Z701,Z701⟩,(R Z1657 u92 92),Z2650,Z3615⟩,⟨(R Z969 u81 81),(R u101 Z1938 101),Z2850,Z3873⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3978,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1346,(R u37 Z2291 37),(R u57 Z3112 57)⟩,⟨⟨Z535,Z4085,Z535,Z535⟩,Z1568,Z2463,Z3321⟩,⟨⟨(R u71 Z745 71),Z4158,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1762 u66 66) u114 114),(R u37 Z2716 37),Z3710⟩,⟨(R (R (R Z1070 u69 69) u81 81) u86 86),Z2027,Z2888,Z3898⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z4015 u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u60 Z1401 60),Z2345,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z4103,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,Z1594,(R u57 Z2493 57),Z3422⟩,⟨Z780,(R Z1866 u108 108),Z2764,Z3780⟩,⟨(R u7 Z1149 7),(R u57 Z2070 57),(R u57 Z2923 57),Z3922⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4049,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1500,Z2371,Z3210⟩,⟨⟨(R Z649 u69 69),(R Z4120 u114 114),(R Z649 u69 69),(R Z649 u69 69)⟩,(R Z1629 u64 64),Z2618,Z3531⟩,⟨Z803,(R u101 Z1895 101),Z2807,Z3828⟩,⟨Z1196,(R Z2165 u108 108),(R u121 Z2940 121),(R Z3941 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u84 Z184 84),Z3965,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u121 (R u90 Z1268 90) 121),(R u60 (R u44 Z2231 44) 60),(R u121 Z3037 121)⟩,⟨⟨Z499,Z4071,Z499,Z499⟩,(R Z1550 u86 86),Z2420,Z3298⟩,⟨⟨(R u7 Z710 7),Z4143,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1672 1) 37),Z2659,Z3619⟩,⟨(R u84 Z1002 84),Z1958,Z2859,Z3877⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4002 u86 86),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1365,(R u101 Z2310 101),(R u121 Z3132 121)⟩,⟨⟨Z543,Z4089,Z543,Z543⟩,Z1580,Z2471,Z3327⟩,⟨⟨(R u71 Z751 71),Z4164,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1787,(R u101 Z2734 101),Z3746⟩,⟨Z1091,Z2049,Z2897,Z3906⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4036,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1469,Z2351,Z3188⟩,⟨⟨Z605,Z4107,Z605,Z605⟩,Z1600,(R u121 Z2525 121),Z3439⟩,⟨Z788,(R Z1870 u108 108),Z2770,Z3787⟩,⟨(R u71 Z1165 71),(R u121 Z2100 121),(R u57 Z2928 57),Z3926⟩⟩,⟨⟨⟨(R u65 Z428 65),Z4054,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1508,Z2377,(R Z3234 u64 64)⟩,⟨⟨Z656,Z4124,Z656,Z656⟩,Z1634,Z2636,Z3548⟩,⟨Z808,(R u101 Z1901 101),Z2815,Z3833⟩,⟨(R Z1203 u20 20),(R Z2169 u108 108),(R u121 Z2944 121),Z3946⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
