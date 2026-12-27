import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1724058 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 138552693194836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 33538393350181) (lf 53332287332425) (lf 3440961)) (node (lf 927837191354318982) (lf 1384601) (lf 1843297) (lf 11274616839)) (node (lf 10268893333) (lf 1581121) (lf 139104127639781) (lf 100066832859176)) (node (lf 11208532131) (lf 1794243) (lf 70927023611969) (lf 13893058618))) (node (node (node (lf 13221568645) (lf 139654889193596) (lf 13221568645) (lf 13221568645)) (lf 7449468971) (lf 15101272217) (lf 3178833)) (node (lf 1812127763) (lf 68723570860085) (lf 127558718357668) (lf 14362001415)) (node (lf 1286173) (lf 55531042054213) (lf 13503516619794991923246) (lf 100067101294636)) (node (lf 125905692565667) (lf 663631) (lf 3211535) (lf 125357211287616))) (node (node (lf 22541666164741) (lf 106114751783085) (lf 68725987057693) (lf 3440993)) (node (lf 117108257235091) (lf 103916399665309) (lf 57731273498697) (lf 10201096216)) (node (lf 10805829783) (lf 98531217785703672605851654) (lf 827477) (lf 105565196386356)) (node (lf 56628003282983) (lf 15101206729) (lf 3244315) (lf 15436636262))) (node (node (lf 112711552966797) (lf 34638307581975) (lf 139103053652125) (lf 3252619)) (node (lf 47830433718291) (lf 69823350956091) (lf 15638241449) (lf 102265050841116)) (node (lf 53328528777233) (lf 8560262138234951729288) (lf 14020102025498287898684) (lf 13087719478)) (node (lf 10920688686960707141640) (lf 1540282755513507910) (lf 3391797) (lf 14362001487)))) (node (node (node (node (lf 1597573) (lf 126458199326806) (lf 1597573) (lf 1597573)) (lf 97318390243469) (lf 123709622509781) (lf 3547567)) (node (lf 5436219409) (lf 1414164371881811994) (lf 106390194929469984315408416) (lf 12080701492)) (node (lf 7969714099905612644488) (lf 11806492703664705601568) (lf 15906676941) (lf 13087604776)) (node (lf 1351717) (lf 5436448837) (lf 3252619) (lf 125356808634426))) (node (node (lf 11074183301) (lf 16040468655) (lf 6376087579) (lf 3391829)) (node (lf 1220629) (lf 35738221977629) (lf 61029942616103) (lf 15301927012)) (node (lf 121508719730843) (lf 117111747322053) (lf 17114718439) (lf 13087637548)) (node (lf 125905424130181) (lf 1712335) (lf 3326223) (lf 13422362691))) (node (node (lf 40134926016521) (lf 12953460909) (lf 139103053766869) (lf 3539297)) (node (lf 117108525703317) (lf 139101174472885) (lf 1621353597059760200) (lf 13892780056)) (node (lf 12819095707) (lf 8486430125394151096454) (lf 1900760) (lf 12080242740)) (node (lf 88859811084653856798556166) (lf 51132995510293) (lf 3522845) (lf 17047249022))) (node (node (lf 647185) (lf 1396149973036613654) (lf 53332690034775) (lf 3391869)) (node (lf 47832446984211) (lf 69823350956063) (lf 15638012073) (lf 109961632350236)) (node (lf 53330676293657) (lf 630851) (lf 2089087) (lf 116560447045686)) (node (lf 10920940892388331913224) (lf 122610110881991) (lf 3359031) (lf 15301640271)))) (node (node (node (node (lf 1597587) (lf 126458870415456) (lf 1597587) (lf 1597587)) (lf 8707709976289488486540) (lf 14564384969) (lf 3375433)) (node (lf 10805715081) (lf 855787295844155546) (lf 1013431976714698912) (lf 12885426183)) (node (lf 50031738724379) (lf 12953559217) (lf 15906480301) (lf 116559507521576)) (node (lf 24741763391493) (lf 14832771277) (lf 3482023) (lf 12885450816))) (node (node (lf 188423) (lf 16040452263) (lf 14832853147) (lf 3473751)) (node (lf 29139004497941) (lf 68723839311901) (lf 1612345848116068390) (lf 17046757502)) (node (lf 8117414157133615939732) (lf 125908377247941) (lf 130857723297968) (lf 117659287601196)) (node (lf 125906229436549) (lf 1712209) (lf 3211543) (lf 14228676692))) (node (node (lf 6198790635083801870468) (lf 1482805) (lf 139103322218709) (lf 3539303)) (node (lf 99516339626117) (lf 139100905971885) (lf 1908967) (lf 125354526933016)) (node (lf 18144022470681) (lf 44535120437257) (lf 2072763) (lf 123157382692916)) (node (lf 1384489) (lf 119311307415701) (lf 3424553) (lf 117661166649416))) (node (node (lf 1187975) (lf 1581239) (lf 69825498701855) (lf 3408255)) (node (lf 6715326495144419672198) (lf 69823216705567) (lf 16040960235) (lf 117658213859356)) (node (lf 7084274890716363292816) (lf 876635) (lf 1720445434923302974) (lf 126456051843126)) (node (lf 32438747504683) (lf 118761685827734) (lf 3506487) (lf 16912449615)))) (node (node (node (node (lf 4630618117) (lf 138553766936676) (lf 4630618117) (lf 4630618117)) (lf 3288719403) (lf 14564368585) (lf 3490121)) (node (lf 14027071633) (lf 35738222026781) (lf 130307766132901) (lf 13422878792)) (node (lf 120407060603027) (lf 581699) (lf 1957999) (lf 126455112319016)) (node (lf 55528894341157) (lf 13758931085) (lf 3383707) (lf 13893107776))) (node (node (lf 1237127) (lf 35737416605737) (lf 68725987057755) (lf 3244383)) (node (lf 46732801155093) (lf 106115557187757) (lf 130857454854310) (lf 98966247473176)) (node (lf 2080595991) (lf 8412634141899923931268) (lf 129757943038128) (lf 138550008840236)) (node (lf 1368103) (lf 12396576851988690042896) (lf 3473689) (lf 15033983072))) (node (node (lf 24740957888517) (lf 12685058197) (lf 139103322218653) (lf 3285391)) (node (lf 6641530511650192507012) (lf 9298023808194401632412) (lf 1908965) (lf 92369446043676)) (node (lf 18143888220177) (lf 99135754527527676485861384) (lf 1925307) (lf 139650057355316)) (node (lf 26940786663433) (lf 118761551593620) (lf 3195179) (lf 138551887888456))) (node (node (lf 1302663) (lf 1482921) (lf 140202699612375) (lf 10200743943)) (node (lf 10330573015638421454868) (lf 140200551833775) (lf 68726792429613) (lf 138548935098396)) (node (lf 1335331) (lf 1794253) (lf 17114718399) (lf 12482797626)) (node (lf 102815948431523) (lf 48934106603545) (lf 3522875) (lf 117661971955796))))) (node (node (node (node (node (lf 1106053) (lf 139652204838996) (lf 1106053) (lf 1106053)) (lf 90673421238059478307602444) (lf 53332287332377) (lf 3473729)) (node (lf 2214731785) (lf 864791196094234776) (lf 70925010329681) (lf 11275395112)) (node (lf 10805780629) (lf 70922862469153) (lf 130307900350637) (lf 102265856147496)) (node (lf 11476967587) (lf 1925315) (lf 70926889394241) (lf 116560715481146))) (node (node (lf 10000375941) (lf 7449468967) (lf 14564270233) (lf 3211601)) (node (lf 10134659219) (lf 33539064438813) (lf 129757741613220) (lf 14362402902)) (node (lf 51129237069845) (lf 46734143692805) (lf 13503584176538449985582) (lf 102266124582956)) (node (lf 125906229436579) (lf 647239) (lf 3244303) (lf 126456722931776))) (node (node (lf 40133852209157) (lf 11879702701) (lf 123709890978005) (lf 3473761)) (node (lf 99516339626131) (lf 139100906021045) (lf 57731273498665) (lf 13087473688)) (node (lf 12819112095) (lf 98531217821735768159698950) (lf 827445) (lf 12080144436)) (node (lf 56628540153895) (lf 14027399313) (lf 3277083) (lf 16912449603))) (node (node (lf 918828891648401540) (lf 170428463505446) (lf 8265136760400524181660) (lf 3449251)) (node (lf 30238650343447) (lf 35738356211759) (lf 1908937) (lf 105563585773596)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 16980484285) (lf 109963377180726)) (node (lf 10920940892388331929636) (lf 1540282755513507862) (lf 3473717) (lf 14362992726)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 130304007577741) (lf 119311441764553) (lf 3227973)) (node (lf 82209907429036952849055752) (lf 1414164371814563866) (lf 123709622460577) (lf 12214255623)) (node (lf 1269787) (lf 11806492703664705503264) (lf 15906676909) (lf 109962437656616)) (node (lf 24741763391523) (lf 6241787981) (lf 3326211) (lf 126456320278586))) (node (node (lf 13221666949) (lf 11745452199) (lf 1558297154291458074) (lf 3359063)) (node (lf 29138736029715) (lf 68723839311925) (lf 61029808136231) (lf 15436144742)) (node (lf 88521223348365) (lf 125907840344261) (lf 9372022478413690945710) (lf 109962706092076)) (node (lf 99517413499013) (lf 1695943) (lf 3457297) (lf 13423370312))) (node (node (lf 40134926082057) (lf 11879686289) (lf 121510733455517) (lf 3359079)) (node (lf 99516071190661) (lf 139101174472877) (lf 15638257893) (lf 116558433779736)) (node (lf 14966579355) (lf 8486466157489704943750) (lf 2089213) (lf 13893009460)) (node (lf 127005875298467) (lf 6241820693) (lf 3326247) (lf 13422420040))) (node (node (lf 647199) (lf 12282290327) (lf 69825498701915) (lf 3416479)) (node (lf 84023517546408279781031942) (lf 34638576148527) (lf 1925227) (lf 10469629980)) (node (lf 53330676293649) (lf 745551) (lf 70927023726687) (lf 117659958689846)) (node (lf 11342766245) (lf 119311441649815) (lf 3408183) (lf 15302516836)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 8707709974640019669132) (lf 14564384921) (lf 3408201)) (node (lf 11879456905) (lf 1548349) (lf 1013431976446263456) (lf 12886007872)) (node (lf 10404368998033204142098) (lf 12953559201) (lf 139104127590605) (lf 117659019165736)) (node (lf 55528357437477) (lf 15906513101) (lf 3514795) (lf 13087801408))) (node (node (lf 319495) (lf 1450033) (lf 1827035) (lf 3490135)) (node (lf 46731190542357) (lf 33538661785629) (lf 13208364209916567142438) (lf 85772107743256)) (node (lf 8117414157133615939724) (lf 117111747289221) (lf 1071986469257216176) (lf 123156845821996)) (node (lf 6641602578041397330052) (lf 53331750395977) (lf 3375385) (lf 14362001475))) (node (node (lf 7379454313395251101828) (lf 33538661720085) (lf 123709890928797) (lf 3211625)) (node (lf 117108525670533) (lf 139100905971869) (lf 15638257865) (lf 126454038577176)) (node (lf 35736342749213) (lf 99135164195684672269221896) (lf 2089195) (lf 125356405981236)) (node (lf 26940786663461) (lf 121510330671253) (lf 3457321) (lf 123158724870216))) (node (node (lf 1302673) (lf 1499305) (lf 105785658223678075989245982) (lf 3441023)) (node (lf 1253401) (lf 106115691405487) (lf 1941739) (lf 123155772080156)) (node (lf 8265006124671624773784) (lf 12175328519692063703106) (lf 14093889002892771967038) (lf 138550679928886)) (node (lf 32438613270563) (lf 999917878962077846) (lf 3522871) (lf 16913129596)))) (node (node (node (node (lf 4630814725) (lf 139653278580836) (lf 4630814725) (lf 4630814725)) (lf 3288719399) (lf 14564368537) (lf 3539273)) (node (lf 14027202705) (lf 68723839311931) (lf 128108474179749) (lf 647175)) (node (lf 120409073885339) (lf 1614019) (lf 69826438324327) (lf 138549740404776)) (node (lf 95119098552483) (lf 15906611405) (lf 3326217) (lf 116561118134336))) (node (node (lf 1368199) (lf 26941055115281) (lf 53332555767885) (lf 3318163)) (node (lf 83418980840616371454885892) (lf 106115557187741) (lf 127558852591782) (lf 100065759117336)) (node (lf 4228112411) (lf 8412670172895966150788) (lf 1024101) (lf 139649520484396)) (node (lf 30239321546787) (lf 14027432137) (lf 3490073) (lf 15301640259))) (node (node (lf 9887797121270329483268) (lf 12148056213) (lf 139103053717709) (lf 3309935)) (node (lf 7822230218758660702340) (lf 1564735) (lf 15638241481) (lf 94568469331996)) (node (lf 35736342732825) (lf 128106595147973) (lf 1794235) (lf 102266795671606)) (node (lf 57727649128487) (lf 120960574849172) (lf 3309867) (lf 139651399532616))) (node (node (lf 1433735) (lf 1482905) (lf 140202699579551) (lf 10201653272)) (node (lf 10330573011789929414664) (lf 140200551833759) (lf 15906726117) (lf 139648446742556)) (node (lf 2617548835) (lf 1925325) (lf 140203706269886) (lf 13087752250)) (node (lf 129205167038635) (lf 53332287348809) (lf 3350935) (lf 123159530176596))))) (node (node (node (node (node (lf 1204357) (lf 123159664394326) (lf 1204357) (lf 1204357)) (lf 130304007577771) (lf 48933972287513) (lf 3506497)) (node (lf 3288473609) (lf 1531963) (lf 106390194929471084095537184) (lf 11543830572)) (node (lf 14563877013) (lf 11806208975238779502624) (lf 139104127639725) (lf 105564391079976)) (node (lf 11476983971) (lf 1053962173398220994) (lf 3195139) (lf 117660227125306))) (node (node (lf 11074117765) (lf 11879702695) (lf 8265118743802991411352) (lf 3342673)) (node (lf 10403111059) (lf 68723570860077) (lf 1062977070777794724) (lf 15033491552)) (node (lf 85837127663781805736280084) (lf 97926681079912863791333380) (lf 16040943847) (lf 105564659515436)) (node (lf 125905692598437) (lf 778319) (lf 3260687) (lf 138551351017536))) (node (node (lf 22541666230281) (lf 12953460911) (lf 139103322218715) (lf 3490145)) (node (lf 117108525670547) (lf 103916399599773) (lf 57731273269289) (lf 109961363914776)) (node (lf 14966595743) (lf 127008023060679) (lf 696373) (lf 13087703092)) (node (lf 56628540137507) (lf 8265082710607389065360) (lf 3326235) (lf 16913031292))) (node (node (lf 139271) (lf 170428463505430) (lf 9298167940976811278492) (lf 3187075)) (node (lf 47830836387863) (lf 69823350956087) (lf 1908905) (lf 10469531676)) (node (lf 35736342700049) (lf 8560262142083443753096) (lf 139104127525053) (lf 12214460470)) (node (lf 10920940888539839889416) (lf 1540279456911376406) (lf 3506485) (lf 15033172047)))) (node (node (node (node (lf 1335431) (lf 139652339056726) (lf 1335431) (lf 1335431)) (lf 6936768500368374268044) (lf 14564384981) (lf 3342661)) (node (lf 9731940489) (lf 12685107355) (lf 1013431976714764496) (lf 12214919222)) (node (lf 32437673631771) (lf 11806492703664571285536) (lf 16980484301) (lf 11274936360)) (node (lf 55528088969251) (lf 5167947789) (lf 3350935) (lf 138550948364346))) (node (node (lf 13221798021) (lf 16040452267) (lf 14967087323) (lf 3408215)) (node (lf 46730922074131) (lf 35738221912093) (lf 1612349146718330950) (lf 16912449543)) (node (lf 103914654638229) (lf 125908377215173) (lf 16040960177) (lf 13892943916)) (node (lf 125906229502117) (lf 1827023) (lf 3490065) (lf 647235))) (node (node (lf 79791760605864921497911300) (lf 12953460881) (lf 139103053766813) (lf 3457383)) (node (lf 117108257235077) (lf 139101174472861) (lf 15638257893) (lf 117657945423896)) (node (lf 14966579351) (lf 1646665) (lf 2072811) (lf 116560312827956)) (node (lf 6715398561535624495238) (lf 12544200349672429617172) (lf 3375401) (lf 13893173320))) (node (node (lf 647215) (lf 104465886920854) (lf 69825498701911) (lf 3359103)) (node (lf 118207768879251) (lf 34638576148511) (lf 7449976939) (lf 13892812828)) (node (lf 123705863954589) (lf 876623) (lf 1720445434923434078) (lf 123157516910646)) (node (lf 11342749833) (lf 122060287959238) (lf 3424567) (lf 15435874383)))) (node (node (node (node (lf 873787397950718084) (lf 139653010145376) (lf 873787397950718084) (lf 873787397950718084)) (lf 8707709976289488437388) (lf 15101272277) (lf 3424585)) (node (lf 14026940553) (lf 35738222026805) (lf 1013430876934635680) (lf 1597575)) (node (lf 102815008792731) (lf 869299194305052832) (lf 130307497500845) (lf 123156577386536)) (node (lf 55528894308389) (lf 14832738501) (lf 3522821) (lf 109964048269376))) (node (node (lf 581639) (lf 26941189365801) (lf 1810525) (lf 3539287)) (node (lf 29138736029701) (lf 68723570810925) (lf 128108608413863) (lf 92369177608216)) (node (lf 8117414155484147122316) (lf 125908377182341) (lf 130857723101360) (lf 125355869110316)) (node (lf 8412490009117514285188) (lf 53331750395921) (lf 3408153) (lf 14362894422))) (node (node (lf 1155085) (lf 1387141674136010772) (lf 139103322218701) (lf 3211631)) (node (lf 117110136348821) (lf 139100905906333) (lf 15638257865) (lf 138548666662936)) (node (lf 35736342749209) (lf 99135754527523827993837576) (lf 2089179) (lf 126455917625396)) (node (lf 22542605918217) (lf 120960776315076) (lf 3506473) (lf 125357748158536))) (node (node (lf 1433745) (lf 1499289) (lf 123710025195735) (lf 3506559)) (node (lf 13745439023113) (lf 106115691405471) (lf 1958123) (lf 125354795368476)) (node (lf 8265006124671624741008) (lf 1695949) (lf 1720444884026638398) (lf 139650191573046)) (node (lf 58827831877675) (lf 1777753) (lf 3359035) (lf 17046683727)))) (node (node (node (node (lf 78582687194285503361908741) (lf 138553901154406) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228259887) (lf 15101272265) (lf 3195211)) (node (lf 1543675923) (lf 33539064504365) (lf 129757943210180) (lf 1695879)) (node (lf 981886983952629915) (lf 1630403) (lf 69826438324271) (lf 139649252048936)) (node (lf 125905424130211) (lf 14832738445) (lf 3195149) (lf 117660629778496))) (node (node (lf 1630343) (lf 35737416572945) (lf 53332555767837) (lf 3375457)) (node (lf 86321931657363) (lf 139101174472891) (lf 130857387475110) (lf 102264782405656)) (node (lf 6375596059) (lf 1630279) (lf 1024085) (lf 100067638165556)) (node (lf 56627600613411) (lf 15101206733) (lf 3522841) (lf 15302418532))) (node (node (lf 95118293082253) (lf 103366241058964) (lf 121510330736797) (lf 3342703)) (node (lf 1237015) (lf 35738356244535) (lf 15638241449) (lf 98966515908636)) (node (lf 53328528777241) (lf 119311039013063) (lf 1144052859522465978) (lf 105565330604086)) (node (lf 26940786647049) (lf 990910679573102740) (lf 3391789) (lf 14227767375))) (node (node (lf 1695903) (lf 1581225) (lf 9371954918371161129118) (lf 10469212167)) (node (lf 10330573015638421454856) (lf 7084410014100092207262) (lf 16980484331) (lf 94569274638376)) (node (lf 2885984291) (lf 1794255) (lf 70927023841377) (lf 109963645616186)) (node (lf 1053944579064422562) (lf 53332287348761) (lf 3375425) (lf 125358553464916))))) (node (node (node (node (node (lf 1335429) (lf 125358687682646) (lf 1335429) (lf 1335429)) (lf 103915728511141) (lf 53332287234073) (lf 3522881)) (node (lf 5435957257) (lf 1414164371881812010) (lf 106390194929471083827036192) (lf 12080021511)) (node (lf 10805780617) (lf 11806492703664705601584) (lf 16980484325) (lf 11274838056)) (node (lf 93469629776035) (lf 1679437) (lf 3227907) (lf 123157785346106))) (node (node (lf 13221601413) (lf 12819243183) (lf 1794139) (lf 3375445)) (node (lf 84672462880915) (lf 35738221977645) (lf 1892455) (lf 15301640199)) (node (lf 85837127663781805736230924) (lf 97926681115943859833552900) (lf 17114718443) (lf 11543273516)) (node (lf 125906229469349) (lf 909391) (lf 3293455) (lf 139650862661696))) (node (node (lf 40133852274697) (lf 106114751766673) (lf 123709890977949) (lf 3514795)) (node (lf 117110136283283) (lf 139100906021021) (lf 57731139051561) (lf 10201194520)) (node (lf 10671579287) (lf 7896134315035445444742) (lf 1908953) (lf 109963242962996)) (node (lf 56628540203047) (lf 1744981) (lf 3391773) (lf 17046683715))) (node (node (lf 253969) (lf 170427993604118) (lf 1826911) (lf 3219847)) (node (lf 47832447000599) (lf 69823350956079) (lf 15638012073) (lf 13087506460)) (node (lf 53328528744465) (lf 647245) (lf 139104060407996) (lf 13893025846)) (node (lf 10920940892388331929608) (lf 12617996333166656798742) (lf 3522869) (lf 15034081376)))) (node (node (node (node (lf 1335443) (lf 125359358771296) (lf 1335443) (lf 1335443)) (lf 8707655931444491223180) (lf 15101272279) (lf 3342663)) (node (lf 10805715085) (lf 12550758555) (lf 1013431976714764448) (lf 12483354682)) (node (lf 32437539397651) (lf 12953575601) (lf 16980484269) (lf 13892911144)) (node (lf 29140078370853) (lf 14027432133) (lf 3449251) (lf 139650460008506))) (node (node (lf 73735) (lf 12819226791) (lf 1810651) (lf 3424599)) (node (lf 15944596496389) (lf 68723839311917) (lf 1612349146718330918) (lf 16912539772)) (node (lf 8117288054694580748428) (lf 117111478853765) (lf 130857723298000) (lf 116559775957036)) (node (lf 125905692565637) (lf 1958095) (lf 3227925) (lf 14227767363))) (node (node (lf 110511187435657) (lf 7084346957107568115856) (lf 123709890928845) (lf 3506535)) (node (lf 117110136316053) (lf 103915996946589) (lf 128108608659625) (lf 123155503644696)) (node (lf 1318945) (lf 57729796874309) (lf 2072795) (lf 117659824472116)) (node (lf 8486285992611741450374) (lf 121510599237781) (lf 3408169) (lf 116561655005256))) (node (node (lf 9961593105864873607174) (lf 1499317) (lf 53332690001951) (lf 3383707)) (node (lf 118209782210711) (lf 69823216705591) (lf 7449960491) (lf 116558702215196)) (node (lf 123705863938193) (lf 876611) (lf 1720445434923434046) (lf 125356540198966)) (node (lf 1400875) (lf 122060287959190) (lf 3473719) (lf 15436734566)))) (node (node (node (node (lf 1089541) (lf 126459138850916) (lf 1089541) (lf 1089541)) (lf 1433647) (lf 123709622493337) (lf 3457353)) (node (lf 11879587985) (lf 35738222026797) (lf 1876069) (lf 13422362631)) (node (lf 102814874558611) (lf 565315) (lf 139104127393965) (lf 125355600674856)) (node (lf 55528088969221) (lf 15906480325) (lf 3547567) (lf 12885549120))) (node (node (lf 1122439) (lf 35737416622121) (lf 53332555817045) (lf 3359067)) (node (lf 46730922074117) (lf 68723570810909) (lf 130857454854342) (lf 94568200896536)) (node (lf 8117414157133615890572) (lf 7822338331541218279556) (lf 130857454665904) (lf 126455380754476)) (node (lf 8412526037914533249156) (lf 53331750363153) (lf 3424537) (lf 15033172035))) (node (node (lf 24740957921293) (lf 12685058213) (lf 123709890863261) (lf 3260783)) (node (lf 117110136283269) (lf 7084401006900703232156) (lf 15638257833) (lf 139648178307096)) (node (lf 53330676293663) (lf 99135754527527676485877768) (lf 2089147) (lf 138550545711156)) (node (lf 57727112241189) (lf 120960776315028) (lf 3522857) (lf 126457259802696))) (node (node (lf 1695889) (lf 1581237) (lf 140202833862871) (lf 3539327)) (node (lf 48929945346057) (lf 105015911309471) (lf 1941613) (lf 126454307012636)) (node (lf 8265006124671490523280) (lf 1679555) (lf 17114718431) (lf 105565599039546)) (node (lf 10994736874783114616866) (lf 53332287348821) (lf 3391803) (lf 17047347326)))) (node (node (node (node (lf 11074084997) (lf 139653412798566) (lf 11074084997) (lf 11074084997)) (lf 7449485359) (lf 123709622395033) (lf 3342667)) (node (lf 1812111379) (lf 33539064504349) (lf 129757943210148) (lf 14228185172)) (node (lf 981886983952621714) (lf 1613893) (lf 69826438291503) (lf 98967589650476)) (node (lf 99517413499043) (lf 15906480269) (lf 3162383) (lf 123158187999296))) (node (node (lf 1122313) (lf 11215841098488869093392) (lf 68725987057741) (lf 3408225)) (node (lf 99516071190675) (lf 103916399665325) (lf 1908841) (lf 105563317338136)) (node (lf 10805829787) (lf 56630687899719) (lf 1024053) (lf 102266661453876)) (node (lf 30239724216359) (lf 14027432081) (lf 3195163) (lf 15435874371))) (node (node (lf 95118293049477) (lf 1499191) (lf 139103053717661) (lf 3482023)) (node (lf 30238247673875) (lf 35738356244527) (lf 15638241481) (lf 100066027552796)) (node (lf 35736342732817) (lf 8560262142083443769540) (lf 2072701) (lf 12214362166)) (node (lf 57727649128457) (lf 1761367) (lf 3309873) (lf 14228774996))) (node (node (lf 1695919) (lf 1581209) (lf 9371950412022486253726) (lf 10470088732)) (node (lf 10330573015638421438472) (lf 9371810785588751483038) (lf 15906726061) (lf 98967321215016)) (node (lf 2886000675) (lf 1925327) (lf 70927023841345) (lf 12482895930)) (node (lf 1417261) (lf 48934106505241) (lf 3408193) (lf 126458065109076))))))
set_option maxRecDepth 524288 in
private def p1724058 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x153412648eb8662128a474c19103d1239e14b830691cb018410a422b837e0bac1314185845606140fe45bb8c8e16ea471c30511c320ec2db48df8826219a222c5670a9a111246ec1c304c5236e018803304cd236626181c303c5235e0e184c503c9235645483951155234e22483da91a3114420a83dc8c5719bc31548cf835e068400a48cd83520cd425048cb89fa14ba464c525096d11d623a83ec918f0b9418344a9895215ba462c0cd07b10936418832907a9091612682450101230e04b8229010122a62b3817789fa1434454417382e601cc0bb4083810a020c18548c185de099245fc32d093922f608b80a6917718741b948b9852e1e3245bc813055e1cca44bc295112d22d628387a091670bbc3d348b18192117c1eb42f38aa2155c410422785e6089a457c46d0ae122b6271854891571534454c54f0709107e1e0841f0929229e15382950e4522962a288a38a7e2002450c2a705561ce244fc8990e9a15043a9489d833e09722e3c66b0b8d226e283849e82e3123424a814502e122662a185450ff9225e16e830485eb0d141f8422785ea02020a1c227028602022e4c5970b9122562c78640912722542b345b18b6216fe33385be8bbb19ac2ee45d98cce17623d8c7b1002921d61e0836290db1a7c3ef80808b271dec3478014851b21641834147908a051c3e785410faa164c43387d70a7a1f6414682d10e560b243ca82790e160b0c3be82d30dd20a4c431815b04f61b12433c4cd0a91218e16e88428b27051c3e7853d0fb20a342a087d504ae151c2b1849e851b051c3e785410faa14f43ec87cd0f560a342a3854d0a9e0e142898567072a127224cc8690c790a360a387cf0a821f5429e87d90f9a1eac146854d0a9e0e1412d851309460f4e1ca8566851b051c3e785410faa14f43ec87cd0f5609740d681a70e561c2c13b827b04de1e5436287630a9615342a885490fb61df4266849905ca0a5c3eb8567108611140b487d2828f164c1e98147051a224a2c9c3d304de1d8c13c870b04f61b140a3828d0d321f343d583f50a8e105420687d30fa20d1c2c987d90a761f54431825c8b27039c43382670be2164c31983e308da21d2433c1b9038612ec3eb4847907a17321e9c26f0ec609ec362825b01aa1ba41e98547081a0f443e880e710ce1f6429d84a10fa90f4e3d5825b0f9a211c1e9886d0faa14ec3ec88958a9a20c2436c86d0945211e0a385490f9a1eac1ea88470fb2159c2a6854f072e0e12449c6990f5609741eb83d910c60e54016833890cf02a41fa84150fa605742a580f90fb6219c2d9489184721caa447c26501f222262f4866f0b6521de03783730b42199c30e4147828e09dc3ca4147908a051c13d86c502b605a437487d305a6105443b414791121cac14982790e1608e40a3888f05ba1df41618876911f210c446c7d7111713442a44881863e0f620a3c27b0d8a0a4c20687d101ce051c3ec82c30efa0b744408304828f10343e884150fa6160c0a3488985260b4416782bf0fb21ba43be82dd04f61b140ad8877082a10343e987d1110f160c07388858612220641f826490ef1f6429d887d0fa921ce281887189b2127a146c0c704ee09ec13c826f0f2a1b14385876310ee097414988710fb214ec3ea8885051a1cac15f877d05ba21cc2cc85fd11020c22442c15b02d21ba43e984151107114c1eb428d847214ec3ea8293051a16642fe830d1103160c3e9887f882a21f626c8548851b0a4c439877d051a0b942ab87da851b0a4c439877d0bd2099406e828d014d21ce2fa85e905ba21ca438c0c710ee0974149826f0ec609e438582770f2a0b4416982c30e561ba43be823910e20b7418285fd0b3217a42fa887384ca21cc1444877818e1f343d5825710ee1f5429d87d90a9a153c418838507b621e61cb856690ef09bc3b182790e1609ec36282770f2a031c0d6872b047221e443b87d30937105424d487782d221dc24d840d028e1f4224dc49b0a9121ee20a886e90f30abc14b87d90aa21df243bc5830b021f6443ac54b0fb5051e073830d0bfa16642f4814704ca1f6c16e85570ef921ce08580dd014d21c60ad81630d8a1f4c20d886f88a20f5a322c6470c89126e24d83d890db0f54279839b085e0e1242cc56f0cdb216433645f38b2e17ca435c43d02c61212434c66f0cd9051e17285e9028e099420680e70fa1051e33685e905ca09942b880dd01ce119c1f787d0814b051c05280f090cf11b4432c5990c560f8a431c1a303620052430c2e501ce15c4132885f8ce617b633185ec90bb19cc331862e90b7141c198849c90b319bc2fe4857881a0fb22f3c5970bcd17862f0866b0b69215606a825c8b53183c2c6c06f0b1a16a2429c4410909214626c884a909f142c0d6849e909b160c424484b8a16127a424c1690611060e10a8211030607f2334c66b0cd1211e26c853b0fa9211613787628c9719bc32548438472070c182884184c620fe2fe883d8cde17a241dc6630c0120e6093812500b2043c0868837800201bc2c286670b41162600085878b12161a41ac5430fa9181e2cb8606906715143a348318892116c1c2482f81ba0992314c66b0c5111162228455070920b6039807505f920ae33585e082df154c2aa838482db05bc0b6808087070e0c00a4829838612ba413c0e707fa0f92412c44d08c20e12411c32d07a9) (ReplayFast.packedGroup 6 0x1a4c32f46598d121962333c69f0f61195e35186568c9b1aac32646478cfe191a31dc6a90c7518de35886368c671a0c31946198d0a18622fdc6990bf50e1634e8384863b00f418e434b87560d2a1a3c3ab068d0d261d5834886870e8c1a1434187460d021a1c31906850d0618c8340870b1a541c2401380260e12004c009070900460088384802b1ee400a46658f8a0052331c6c3002919863b080148cbf1e4c00a46598e8a005232bc7b5002919363e080148c8f1b9c00a463b8f7a005231bc7c9002918ce38480148c331ca400a45fb8f5600521c0c38100290c7618e801486ef0ddc00a431b86360052000c5fb0001172e2fd85ca8b8b17ec2e2459b8bf6166a037c63b00dd185e32c86568b5f19842d746098cce22ea2c2c6670b091676333859c8b2b19942ca401d8c1200722ebc6090bad185633186148bef19ac2fb459f8c8e167a2d6c6470c6516ae32386188117197c04545a78cbe19322d1c65f0c2d10ae33786370855022e2d5808a8b3f16b4045406f8b4e01ba2cac59f00dd162e2d1806e803b165400e40018b16000241cc2a310710bee3bd82fa888b00c42224373874e0dca482c4011209235618d88d490c70a5c431493187f224ba48dc44f1235230e20882f4839300cc0e44523874e148a1dcc3a107710c9618b83248a430e9c2904473874a11ca193c317064d0136017804c868700d41a14341806a0d02075c03101d50cde1d788c280a70c6c19b4037806e014a028c03700a10f161d483c481e300e407841cf8076073a0e6c03b039911f61d6847c86730c6c19c447f875a11fa1a5c31d06950d1e18e83468a570ebc2954349863a0d22052c039014924be07383e28b4b1694037492d81ce1e122c2c585000124ae19083548cab070c0f245f98c1217e22fac66f0be9050e04b81428c3b092c12180808b0f044c00085870b810dce1b985210c3a199c32a492987360e74108492787220e6c29a4925875a0ea424943f3868a0fca2d2c6590b4924763c3878f08da1e1217dc2fb12390cee18d833a9247134c29485369243149c27f8534923f03b41f7491d8a6e14e41cd84f10709241e1ca839106bd06660cc818f0e2d0bee18d831d06bd0be617c82fb01011dee1d783a90a6d05be2ab877b02dd240e06e88fb88ce0fba0d4c1a9093d066e0cd81f9041923c623483e0915715f42b8460b8cc2182a454c529096d22561f0862b0c21224e073815d07c6216e242862f912a18ba418c64b0b99209615587a68c3f187c1b945e9907e0c222e8c2bf04b916f6271841d0a9116de07e88e1061916861db83568b330b7418284b5907e105a222c0e301be20da20bc0e704c90cce19f84b085ff101c478424d8cc616da0bbc54b082e20541e9880310f6152c3e487f707a6200c0bb8893088a105c40a88250a9a20c445586b10aa2153c2cc824d07aa246c199838f025a036424680a3028a11fc1f883490a920c4c26b84b502e20a0c17f826c8b33152c20b881507a6105440141778a961f243fb8176888b152c1e98803082e20543e487f7115614342cc84448b2f165c2de459984b221ea20bc54b082e1c7427285988b1f168403744178a961fdc3e488ab0a1a17a42a588250dae105c1e988030f921fdc45585510f1e224c149885b06520cc43ed881b0096150c3ac82c905a21e9c39d8239032607a42e8858f0c020c1416e889784de1dd242dc54b0f921fdc1e98803112617a441286d7082e153441883d507b60fd420c80a90fb6216c481804b0526225c3ac82c905a60b443d386fb0e7608e44788193120e07a244bc1950bc309542f080fe90b7127412c881b0a861d622f4c54b07a6200c3e487f7115612fc2a484190fb6166438e84c710b6206a2ccc54b07a6200c2a4840d101a0fd441286d7082e1fdc2a687c9106222ac2a8878f04e609e413e87750eb21e9c16e80e704ca17a42cc85b30bfa03e444b80a904660f6c1cb88fa904b152c490854b104a1d6418088a9119f150c40d48a9904a152c3fb854d0f920f4c401883111561ac42a885130662224c1ed84a30192030446782d6904b152c3fb854d0f920f4c4018831019e22a220bc14f0a961fdc2a687c907a6200c41888ab082e1c74140827d1049105e2a584170eea09c42a587c90fee22ac1e988030a9a20c40a784170eea09d4412c6d70f4e05a448e441783a2053c2a587f70a9a1f241e98803106222ac12f88250dae105c40a891f0df6058c490c27f0f4d247e2a587c90fee0f4c401854d10620324454c41b07ad105e20b891a904b053c2a587f70a9a1f241e98803106222ac07988a90ac6209437d815d123b205420a891b892a0e3c1ea482585a6209414148a98a961fdc2a687c907a6200c41888a8923318042f688dc922f13542a445d3882222b22c8c5910ba50cae19584df0939245641d81e89227198c2e84911835a0972487c4cb093d241605988f087a7152c2a0881b120a1f243fb88ab09b20f4a486c2dd0386237442381e687a7144c24f849d04ae0f4a485c3f50a9120ee41d85d092130a640ad830885ff01d417f49078ba6197c2dc49058a9615143ac490389b2206a480c40302d203e247fc40106420f32412c82511fb0b342b348fb871e14e2478c15d11e123e618f83cc91ef107447ac4df0a9123ce20288f1809603fa477c2cb0acd23b628b8566849b152c3e487f71156)) (q (ReplayFast.packedGroup 6 0x43e15180b307ea08e40ad830d0c021814126864501fe012c3b1841d08221db43b5843d021d0bae3b0869f05d61b5435e86b90d6624d41a7c2dd054608e418386050c8a0fd41a7841d08221b3c366843d02c6043e0878484869f0b741518239060e17f441e88dd0da617d434186050c8a21a41fa86c5069e1b3c207834704c606e41e988690ade146425e43658a821b421a7c2dd05461b0421e8163091212141d983d3050e15bc23581f506e50bae34f869900b108d60df879280b307c445d823503e20fd437c86ad0f861fc40598059083a1044409880b087a057407380f90b6616d4313883d0b8e0bac1b28266846b07c41fa823500b2107420889370fda10f4449810f88da0f4a02cc15101660fd402c83f5126e103c3f68691021e057421e80b301fe16cc2da85b9049a20f42e386290b22190409383cd090a122402b8317074a09dc3a38687069d1a460ae843d01661a443c887970f2a012c17f85b30b6a16e4126883d0b8e18a42c88641024e0f342448057069f0d3c446822b107124de3ce82770e9d1a6611c877f07ea1a6420e8411126e1b8437986f102d2166249bc2390166056c18685fd0c02093407f80f901ce1e143d987e105ba1ee234cc2390efe0fd43a286e10cfa1bac37286e905ba012c18385fd0c02181441e85f510d209344898645082e1a0c378840f0de605a439480fd015a02dc07181f30c731a64239c0e3088a16241db86390912121c21b847283e70a1c144857103e610a42c347c98b82044a3b0c69f0ec224dc49c893d0f92250639e893f84ee1d723e4c7c9080a16a645685a8927b1bfc49dc2770e0924e638f893384ee1c923e4c9330f9124de35c893584ee1afa499c1f111770a8c11a47c9915a0562313c5b30b6a20f42e382630d060d9609381bb00ae20e201fc2ef007e0d9441e87b911810d96313863d079a122418f83b106c91ee60228041107a1c223c9c1bb08890d6625f81e703861e4a18cc0fb11122302130c323079905660f88159046b1b7413b86e283e31ddc13b873e82b300740a8c7a504ee1d5a09ec5f10b5a0f9200ec0b3003a016607380590b6603ec087c04b0b5101660738058803b02cc2a485a90096043c0ae815102b21fb424a801d01f616cc02cc83d0f9100761d884bf00b2007417783d280b3012c2e68611111a0d5c1ac831907460c8c22281bf046a079a00ec031009602cc41e85f50d0623741a183570c36175c446813d00b20c8c0c8801c827b04f413b87430e9207c209ec7910f2e07c2087c5a90096152425f80b301fe16cc2da85b9049a20f42fa85c70c52164432082610fda10f4244848511fe0f3409283b7027a0c5c191810f022222343dc88c108e618e42c484d90d4d1ee6059843d079a0c5c24483a10f720bac0f8488d8376062c0f242618166012c07f85b90b4616cc41e84bf092a0ec41ac832304c21f2646083d284c3168c025835707460c642c8803101c61f24175826103ce079411d818b08891f2634188dd0f911fb63a882770f3d1f262d18357068608ec02b808a8b531e5413b874686870e8c2d483428ec31a7c3bf87610e421c0435d86df0f9210143e047c98472056c1868601049a02cc07f804b0f8322b43b147618efe1d843e486db0dc21acc36c823905ba101418387c10dd11f2635186b5080a22b438546a38d461c8c35b82dd121210142fe872b0f8b20f446e854909aa1cda351c2390f8a1a8c35e47c58472056c202830d0c02244c07b877d0a9223d426a87890f16064c46c40f78472056c1868601122617f441e840505ba218c446826501ee15243c9c4bf09aa137c0f48193102d1dfe3c986db052e1b823b0c7610efe1b6c37086d904720b7418387c18bfa20f446e89170ded1dfe3bf88f50f7b150438b477f8d861de439182dd121217f441e88dd11161cda3bcc0b302b608e41868601049a03e407f80450082244c3de82dd05c609843bc877f088a062c2a484bf03c51ef6373815b1086245c3c546e782b602cc11c830d0c02093407f8045008203e42fe883d10c61a0c373854909aa1fb43df84448f7302cc21e8489079a0e8418b84448ec31d8436d86e10db208e414b82dd060e17f441e88dd0f6b222c37b47b1899a1eae250849f072e014a3b0c7610f270a6415687228ec31d8437e87030e1a1c1c38586b505ba2424059815b0bfa18042fa824d01f203fc021804703e207cc14341f1888a07c414347618d861d16059815b0e531ca416e87230efa08e4025830d11c203fa394c3090bfa180441e824d01f203fc020804b008a1ea43e587098d061114373c1bb04c51b0e35b86bd04721a8e16e83070bfa20f446e888b0da51a7e3c1874d0d961c443b486ef0e5e1a8c34f86a587ea0a8c3ee87af05ba24240ad82390bfa18043028599107a093448987f90d06104420787cf0ff6012c17f80fd015e167c34c84448b3f015c1db859e8d471cbc37787110d961a5434fc2770f351a5615182dd1212056c11c86011086244c3ff86950096152443384bf0ffa1a760c981e88d3306ec0c581e08d2b245c3e74683837e098a17bc55900250ae6217845d0ab20042123c39b072e0f6a120c11505ee0a42113c2b90482091c1138081022a0a42337c0110ccd0836108820d09fe142c0098009036d19ae008865e802b1a9400a46658d5e1992331c67b0cc5198634686608cbf) (q (ReplayFast.packedGroup 6 0x17f4300883d049a105c46e88f3101620743ec80a589aa027e208854880ab0b3c1a782cf10020b7436a87f10f861ab405283f5013e105c46e880b103a104420787d91026012c0b48055104203dc268852902aa04dc05488f30b72168c42788a910320cf4263835482ab017403083c50a6e082c29740f7863e0c8440c84cd035a128202ac16900960b7446080f704c60c2c0df81bb0c02180c12680ff015202dc09b844500aa022e1db808a813f0fd416782dd0d5e1b543f886ad0bd617c42f685f70b7616b4339809f1026103c20e880b0fb20d1c073804b07ca03ec07e833f015205540b2881d0262042c2a381191152208208cc56f05160884277806f0cb6148204fc83d0bfa17c42d685bb0bde169c1fa812105ba1b543f987f10f861ab4400848102d20c2c119823d046e027c0be83df01ce24c44138425120203f4237834d015202b405b81d903be01bc2c6858b026204dc2c4865b0c1e01840bc83410cca12bc08c801109d6148a0bec821090219142dd83f50fe61fc43e186ad101610443ec804b11e603f405480ad016e04c409b847300ba01840bc83c50cca248408c8010813f17b433985f10b7617bc2c885eb0bee0fd43f887c30d5a15c42b7846d08e211ac405806f0b4a104432d85c30fb2027c02588f3051603f405b84ef088a14840be88d6814b0b3c0ff82dd014a076e46e888b1039029616e86d50bde17c441e85910b4e16ec2d686450bfa0294410854903b6204c247846708ee24c440541db897e1fc43e186ad02d2100c185823709a2138c26c881d0fb220640e1804b11e612c407e81e5015a02dc19f818d08e502962f6867305ba02942b8881308ce123a07bc40500960b7413181bf1182038c46e8417047a076c3848343016e0baa052c5ed0ce60b742b884670ade20f42fe85f10b7617ac2fb81210daa1fc4356825f02d2100c236847108d60c2c405823d046e01bc2d285db0b86027c14584ef03ee05e40528664804b009419180f6869f017c068813686470b5410140a5818604c405283ee813f044c04f80df01f10bae07f83230b72168c1aa42a3898e24aa101c50f0acd03de012825f01ee1e04101873e81ef009412f80f70d721b24101c2d1023e1d8207bc2dd004a097c07b83f504061d8408f82d10e9a1b74059815b121217f4300883d049a105c479893884070eb41d487df0dda12443db40f7804a0c0412f80f70ec2047c1688282823f159c2a6854f0a2e002207bc7df0dda24943f384030f6d009608f80f70406009439f420384060a8c38f802585a6034409b802504b90a8e16e867f0bfa21a42fa883d0bba05da07bc77f01ee1b8439187830d7a056c34c80b30d461de439440f78efe047c00b800301ee1adc36586b3069e1b0a07bc2dd0efe03dc36d872f02b6242417580b30d4617f43e2872881ef05dc16e867f0bfa21a42fa883d0efe230446d856f0ae2037c07183a708ce0dd407b86990d4903de16e867f0bfa20f446e8601122608e4247854901ee13541ac87bf0f7103de3bf80f70546100c3a243758dca07ca151c6950ddd03de3bf87fb0de603dc3a2411f8546185c1ba807700fa0df43a5806305a604dc09980c3023d185e30b873f05a6159c2a6854f0a1a224a30bc61704071adc35c86c10cf20b4c16e867f0bfa21a42fa883d052e04842b3817709ee1a7c4608203014204e40c881f28c2f0c0412f861705a60a0a2eec2dd0d062374460856f0ae2037c07185dc8c2f0b742b3854d0a9e05dc30b883d0bfa19fc28686198022004c30c461785ba2374460826301be038c0dc81bf0c2e1cdc41cc4d10a1a12ec008801306391e4e26884b88c2f19fc2fe85f510d215bc2b885dd82420a5c34f8287085207d408985c30c2e1482101c239052e1a7c183810b0bfe04cc2ee805504051a7e11c8297060e0a242fb85fe8d0b20f446e467f8472239a151c25f0d3e0a8c3bf86850d1e19fc33d86e785ba1a6407b86e70e891c26177870911811d863b089350f2620e437c878d01660a640ad82dd061217f4300883d049a105c479880b08221f6241cc83911751ede16e815b121217f42ff86010c0a20f4314824d0c8a1eda41cc93710721b7249bc2dd0166056c48485fd0bfe1804302883d0c520934322841711e624dc16889398e8e10443a74937816623cc1fa85670a9a153c28b87b70026004420e85fa8f271d3440082d10d211d863b08793126b1b5435c82d10ace15342a785171267004c00886628f271e4c3c688bb8e7e0b442b3854d0a9e145c449c0130022164a3c9c7930dba1be441cc2d10ace15342a785170fdb004c00886468f270b74059815b121217f4300883d049a105c46e88f30f251ede05980ff01f2010402287b7087a12241e683a1062e1c223dbc7b70fca1c223c9c3010a920a0c3c9881d09aa1f623c9c2d10ace15342a781770a2e2304009801101ba195c18e83f08ec31e0c36586ef05ba24242fe883d11ba222c3ff46918ace15342a785170cdf004c33742a38d3e1d8415186ff0e061c0436c893b097b1ad405983f505ba056c48485fd0bfe1804302883d0c520934322841701fe1c4c208840f0e161c5421e848906a20f32151c7610d3e0a8c38f86b70e4224cc175c6db01661c8c1fa877f05ba1d14484841d082218043998731049a039c48042a38ec21a7c175873d0ee61aec3ad86df127e) (ReplayFast.packedGroup 6 0x1c8c4a6878d04ee09bc13d87770eb61af4157823909361e1c2c18169061a17f430086050c560934322892f0832151c2068953068e08c43c5492f8f0e1e041ec83d7065a0cc421a877d080e012c0b780fd090a240c49749538836106435e877d02d2012c2628915922a0c324a6c781129a11244a8c45b129f15340bc494d8f0215341ed854f066205e24a5c45b02f124be3c2891d125d226e26e889a82af055c184494985560a6c39f494784de0a543ab49458eee09bc3f64893882e224c49848498a92134427183488b3b1604424413b85ca0992092c0e701f1016e09281270276016c2ce858e9287054440c49418b4e17ba49fc3d507ae24f6015833892770f641ca83d6815f010405780fe906f039407088369273064c46cc8d90d0a173249bc4c5038624d62588651126717cc46e492b865a1282492c47707d92486126864091ff131419f8357076214bc28c84ac91cf22a429488e691d311b42b6488d809613140e188d7111a099c0f3819104761112118c4bb096e08c40e648e787d215ea46dc3c1083a125245dc0b302b623ca09ec13d04cd224e2d685f088570bbc457885f082d0446088842a90730344061866685db038c176482b846e0b9c18347ed85360a843a0451d8a3a15ba0b2c23d02ca0c323f3c6f3059e1cca3e2c8db0d151a9e3f487bb0d4e21da3e0c62b07c9078e0f18589008223a20f1c18b0376078a3dcc263046a0992301c60301f905ee0f4817b03cd180e30181e685db0bb413247b78fe6004c00480110cc91e4e2a786198fbe186236dc54f0a9a1b2400486da8ef315342a7820a82b3141c0ac47618a1a082a0acc7eb0a1a004c00481588e8b141c3a947298a0e1cd2373c54d0a9e097a36dc6c90a9a153c49946c385321a960b183088d470b8433f4437886e121234fc031005e03f21c5c2c905a61b8a1c4c38b07120f3234cc2d105a61b6a335c3a1074a121a31cc8dd02310b7e11b82df060d10ae21b846b085512f61d383a50ad90bc623882f0803b007438187110e3618e434c87010d221a7c25e866b0a911a7e36c82d30ace15342a7850d021f1c3c08746998e221c1413b86908d2b1c44348c5450dfd1a0e28c84b88cdf230444489008c7318e413786fe8cd713643de46398a8a1c42087c00900260044319401d803a043c3b988010a8a189e13787568c1f150440c42f185e215c2087c01d021e1da4137860f04e21e6a30fc2cd0ddd183e307889e8c330024337461785c22422307c3010f061f7c26c85070ace15342a78177093e1274170802d0c1e1cbc16b81b30d3e003c009810b01b60e64097460f805a1f7c10381a10a72199c1c78010821f1514087460383720374136420b8f32082a2eec0090fd903be07783f0851b0b9c174858a821f0074087873f0e7a0a342d4c2710e810a3614684eb89b2227a146c89f05160a4c283854d0a9e05dc24e825f05c20e3c29785390a3208cc1464151816610f42758904821f043c1378940821f0544137810e83bf143c0ef44eb8b6a18a447f410f8eb613ac14982d105a61c8436f8239021e056c059830d0c02093447987c089d7159c27e850d0a9e0dd2239c2e1115d097e3a5825e873f05a40ad86f286eb1d9c0098009002219821acc3e3069f18ac2d943438c520f32077c0ef08fa0fb21a0c8af0ed505462a28150864710dc21d861e82a31aec13786b8804b0edc1d9803e803b009400e88010a8a0542190c41111e907c626c8530803b009400e87830a8a07c20bcc009112500fe235847110ed008e022816701fd00760128179003a00fc02c802302ed0bae445881080471514175872f031e008c2f5867111ba098c2b787ff037214643c9402385d61cbc14e87df04a220ac2fb8255004602c437742eb8fbe0b2c08f869083bf1cb428680090c3106d628788ee82b3004431d40598a8a1e6a00ec01d007f0bbc0bb401d83be06d413b874d07a609dc38f874d007e1d441458293059a1b7402c849507821d1c202801c807f09dc38f874d0e921d0c343840305160a4c16686dd00b20564059815d087a138c313803f01fd0a2e3a5856709fa14342a7825f802600440048658836b077c3cd83d3036a1e7c3cd825f082e23743ce80670f45097e3a087250bda19cc2b88467091e016416985670a0e08862a087a0836b1e6c1e987250e821e6c1108799036a237413187a30372222c02c82d30ace13f4286854f001220e20dac7410f321e6c2f885ed0b7619cc2b8846d04be241447986e301520b4c09b8567073e13f4283854f04ba004c00481b484bf1e742d484110f2908863cc815d0dc60b4c2b3854d0a9e1434105c0130022002432f41f38bae186a0efc1df0e821d2c16588ef023e141428b854f0026004432c41df85a209dc2a785670a2e14143cc811f002619aa0edc85f0add05e635f827700aa1ae2011c2cd0ace15342a78289021604c40998023073e004406d402582f200920bec40f0a9105e612f830101ef09441414067881e222a02ac5450d95009601288010daa1e343ab80550e720a5c03386e70df1019e36a82dd0cfe17f441e8417101617d414b86830c0a19143008913049a21a411c87f10f861ab4400812101ee0fd4208840f0fb2204c025816901fa03fc06f80b700ce18e207bc2dd0cfe17f441e81da80cf07cc033870880ab0b7436a880100aa1be40ad80b31212)))) (q (q (ReplayFast.packedGroup 6 0x11742258008931b0f641eb839506710a961528757053a1ce2152c2a1054a1c7a4c5c2e70a3e15ba4c4c53f130f14ec3a9498587ae0f54063831a930713c4295497f92fe26043fd83fd0ff1260620183f9100925fe36586cf07ee1b324bec581115d25ee2d285c302260a2246ac50711aa128a4bcc16912e9010e05a804301fd25de204886e8677008419d41b7800a003c0db46ed856e0aa43d245dd8dda177206dc33f07f611b406d493f8812114449f49758096101c07f49738aa2156c3db497191ba105c3694129838604a24b7c2cf10a925b6265849c92d7132c42749698a4a12e24b3c4cb11512596029837b0c19258e20683d692c305a42c1830c918f15fc463495f882a25624aec279129121de28d887692b719b42ce495989ca15224abc889082d25561f1826692a7053407844938492142c24e849f0a7206bc1c780528253039c1ff812885f713444544091883a0f041af836300420144048809311b6124c21682fa92a305a445780fd0b2e19da4a7c22f039925360e18266929715c424c8484926f103442b83f1014605341eb892f885a11f248ec0ad016e1612441c0d51105242e17185f30bae07940f38197031a08f4222826683b712ec25b81b90a32076c13148d381920f72468c3ff01f9233620c88ac90e70b9c174887690cb21a4455485d8612238407e485382ba214a421c57110ba0f9a3c4c4d909411e1613789488efb0abc18340a387e20fb40a680a301e10f8e2f885ad07c5190e1a58411069111fe23f849c8c2312b432586108c1b136424e838f0bcb14e429782290a55164e1fe859d10ca17f20cec4e30339123625d8181046111fe01680528003000430642d98832245a0cec4230a9105be2008488828b05a418540db895a193c2d683e0819f10342a440cd899a05f2065c50d0acd030620a8548817f12340a2847e814f02fc3be84e3014e1cfc29f85450a861e343c18789065a2182053c0bf0efa138c0538781033a1e0c29e854110861e3205fc0bf0d7a029c3c080db0f0614f42a285410f1a1cfc3c484d904b2140205fc0cf014e02fc39f85450f0603340608592817f033c05380cb017e164a06dc16f0e06012c06780a70152067439f853f0a861e343c484d90a0e036c14982d90b2603143708785031206cc12a82cb0bca1ddc2dd815b05fe190c07f4785833a1cfc2a1849f0f110b6619a80290949067606780a7018e035c2c940cf819e06743c6853b05b1067606780a709b21e242a185410e7e1e0c12c878101b6143427e854f0025036e2b3854d0339033e053878101b61af43c28873019e032439f853f0a861e343c485010a0e0b5c0d0849e90e7036c35e87830a8a09ec39f478581b609fc35e468f87c60d3c07c40db8a921a3c3c680f3000e003c05387810f0a1e0c06d85411087096428087888f0b1524347878d121605bc38180a7081a10541e883cf08321e143be804b10861cfc2a1878910c3141c24e4843814e09bc13b825901aa1d6c3bb8567073e039c28689548d1f029c29e853f0a761e0c39f878907a2068c250464387fe1e1c0be878482df13940b787890a8609e439f419d8f0211244a5416f84f21cfc2a287830a7e1e3413e80a70f0223340b781a5033a164c06282d70a0105be13c873f0a7e226c3c6411d82ba03e2053c0a70f06151439f816f014e1e0c2a2873f04f6047224dc33f126d047624d80a70f0614f43c685410f121e0408e85018a0e235424e411d814e1e0c29e878d0a8a1cfc2a08789023a09dc3bb850104de1d6c28387870d7a05a414982d104ae1c8c48788430f151406137875b0f060b941e9449b814e1e0c2a082d989b21e2208ec0a70f06151439f85410f1214f43c6811d05a61b84168872305921ddc14983d311ee1df413d86bd02de08e424d82e505b1126e45d815b11c5110e3008304823b1e042a7854d023a05e418fc4550acd05be13c8702814f05bc05387890a761e343c088d312a20f6a0b7c0a70f1214ec3c6878102de106419483d70892253a0b7c16f063e222a218c5a30c850c7e206878508361af405387890a761e3443d87870a861cfc2a5817704ee24743bb858110c20b66137875a82df1df418f80a70f1214ec3c6887b0f0e150c39f87810d1e1e2c1a484c102de0b643c283fb067e152c2a6891d02f20f8449d86310836168c35e835504f2012c38142d9881a0fb41f883d7029a0e5419c800504de09ec078416f814e1e2429d854f0f19029e053873f0a7e25343c6414b89b2127209ec1a1035e0e0a08ec7810a02144c0bc40a78f02126c053841504ee097408e88d107ba114c221844f09460b642818178823b126c053825d04ee0472094c33f0279047619884150f020f5c43d888308860b644398178814f126c137875b0f021e1c497827704f209ec3bb87030d7a05a412e8953065a0cd4198877d080e012c4ab859307ae05bc06e80e7014e1e14094843107de052c08e49578d1e126c3c3892f04f61af413c870312a60cb43be804b080e0cc413b877702d209bc3ad878107ae255406e80e70f0a0fc41f78349085a243c27d801292ab1e040b7c0fd0b6620f413282e502de1e3a4a9c3d9125f24bc13b8776925f09bc3ad841b0d7a10343c280e708321a3c1a3877d02d20fd413c85470e06012c07e85b3107a099c0dc81c309761e2a24dc68f0312069c0d681a30e06) (ReplayFast.packedGroup 6 0xde039803693db14f43ec466d8d8619b423949eb8896117412f49e98aa6155400949e7886a1212462c3351189279623d857a93c7026c1e249e180120044009863a93bf133425d48d388be234a4eec52f013614c20e5c1cb0975276e233857a89af135c27483488f9b17d4143476784a21f321bac76705520a543704139889a11841ba40eb827203aa4ecc45b13a5275e2aa89c90941023e09881350282023c0ba49bd881626f21eec3dd0929275600480110026195a4e9c0110012004c00a49cd802606ca4e5c0090365272619a8331138f0e14008801306351936008801300121932269c52909a614ba3b0c0130bf51c0e14a870289fb13f43b0498f807200f41f849618ff6116437749538302073246ac2330609212e29484b8904b1e7c138876c90471f5c1ff8808800b00141f847f792a60fb23f7c1a5109501de03b89c6833701dc0cd42f780ee0bda3f6c077131d141603b8504828701dc0a147eb80ee2352280c0770a01002603b8008802301dc008411f80ee047a15cc0770571089e03b8226802701dc00942f980ee0be230ec0770c39091603b8244810301dc040416d80ee05b23f1c50b117d1f7e128854b0aae1f3605382950fda1e92376c8a10f4a0ad439242ab8dda1be415586e28f33209441047678dc60a7c053474b87aa00ac1eb426b868a09aa2d8c40b104509ae1f8826b097503ae05081130b6203aa387c4d902f91b26405890b1026103c40545358e52142c39c45039012258c3ff44b592c6201a1f1c1d901f90ebe40086f908ba112c3db43ad85c20a5418443ab88da0f8a1d4c33f07c10bf625a814480fb20f420b407787520ebc03b89610fd627243cc83ab0d920a0413d82750e1e1d2c3b382fd032a1fbc29a823300fa140c3fb43ab92c21fac03b83a9075e14bc27284d109c61c3c3f787cd07561f8c09489cd0ecd0eae4b087eb07560eb43ef49c992c227243f542fd89a2274a03fc33f126901f603f807d075a0ebc2bd855705f9258603b83a9075e1364297493985ca2192463c02100a11fce0c782548ef70b7436146a585521a92396c1ad0ba10dfe11c896086fb070c13440778fe607441be837f0ef61fac0ac850b133e136439689390ece01dc3fb88c70a7e1d2a03bc07f00ee0ea41d683af0af614dc187824e918f13644e987ef03862754420c239055e0b9442088c6927313640e8807f00ee09c44e5477b8fe6275c3bd8939139b09bc4e647df90ae1f7a49cc4d10fde273439689390472275613b879892731d9c39683ad075e27243cc893905b60b944ea477b83a21dea4ebc37d0a1e14ec4a247f38fe61c3a4e9c3ab075e12da4e7c2e504c51fce4e789d30a7e1fca4eac57b0fed273e1be837f139e05624e9c2790e9527460ad859893970ea41d789ca8ef701fc03b85430e961dec13b824e939f09e44e6c5430e95272e12785368fbf15043ef49c98a8609dc3a549c788c2113400949c5883a103c1a349c38a7a26fe29d87fc91d714ec38b42f78c3a1444108419b85ee0b140fc89c303361444109419b82860b142ad81f91386066c0cf889e85ef156c17b45158a861d5a281c2e511b10a4641e8869027608364818570833706842818212828727040fc800d0ab60b140a182f70522018408a861d033608320a4c1a10a2a23aa0a1c00d138627140a189bf029218724dfc55b058a04cc2ac845d0025140e28189be938b270c4e081f90ab60b144e2820c9387156c4e149c58ab60b140cd89c380c20bda282c5170a0a004a106c2110a220832421c7150e161c4c38d87010e321ad4236833f0afa039c42149c1833e25ba4dfc51500250d061a0876c937b0ca422e83d4865f0cbc06983d89377104c2118346809301242d049b985de098a4dbc44908b60dd21eec38f07b90e4e29b83930a6126d626c89a6936714341ba49b189fa159a0b3c167008a03f232dc06f0cb526be0258762935b14fc39e49ab8a7e1dca4d4c773134f14ec3b749a585ca0b843ad85510ee615a44d2853b1345269617282e10eb615642ad832b06e9268e40d82e50edd21962ce88650bf926862ad80ee933f142427d87b6929f222413248e78a521ec44738007129e12e2221c9130885267616e89998aae029a49ac1c3098624d24c7c3d7131e263234ec4c70d3924ce07e888904d1242e4cc854909c613642688349103226743ab827b04de00142a0880081e3070c025890b126500161f680a3029a263400280f0933b152426c899b8a8620624ccc8ad07e225b644583488d0706e434149458a2213fc3db411b823604d2306c5090c1905e62ab85530aaa05e22c9c46d0b2500961d28024906f00c441b403f874a00fa473c4cb11cd167e0e8801c82c305842cf409189c60242424c03d10911e163c289448657142419544738b0211ca4a3c29b128d20e6283896c8f03035441c47298a1e1ca20bcc78102f125ce2ac89728c8700f4321434b807a0d2a1a4c03d0691255e16e895701f107ce0f9835692cb06c44b2849c910302a4440411d81ce0ff408e45e98bd2098a27bc4f70ac11f063e085b2932f1804185499588da224a267c0610305083e26784ba83fb07f41074347807a0d1a4c9c2cd127b11842b3442d86f210b44b1893d07a926461db816b091118be31783e689831304199456d8afa15b204cc5310a6e0e4c04c83c4930714e44c18536931f)) (q (ReplayFast.packedGroup 6 0x7de2b281f6889b0b8404dc5510d79021e04d8058809b100c1e6848901fe021c1c48351077201342cd8624878b1184226820a86eb0a4c2a8854f0a9a0dd427e893d0415026e04d88a486e3010407f409b8042151436587fb02d216042a880a705c20eb42fe8869115e15bc3fc85191132136428383210a5e14c404d83c5066b0e3c24e42a781ce2922148c8330de507de48786d2804300840ab827b0eb105ae19683d882af00840ab841b10fa233a0abc0211401050e172883d10d212a44e7402185020082044c16b06160224244413d874e0e942b9413b82c60ab41844021804228dc01086950a8621f4407412f8a7e1d02085c675006f16b401b41098a7e1e92076c96307b20cb41a4885707e20534497402180421a5413d87410a921364064c5430f4100de1fd83a8804300dc01080c881d301bc38d40c98e3609ec037c53f0dfd00de01085810d2a09d4037803713fa0b9407680c905ca160407440ed84ea27f41728581011a03a6521858d148d02f629d86f4806f01bc2c0827513fa0b9401b80bd019317f443488af146502f62c0802100de09d427589fd05ca00dc52181210efa02f4053829b05be0c1c0ab823d04f60b942c0874f0d0e1d240af846d0b1e19dc52085bf0bb217cc2fc81bb11820a1c14480e9021502f613d874f0e3e22bc0a186770be6262446e8755099a08c43f18346806f09d434a84eb004201bc4fe82e50b0209ec3ab8037011b293c2fe40378192258c225845d04be0f644c782e50b021df438f808d0612053c27f80371311023606483d9131e252405e8143063623144c4406f804209d44d582e504ea008403789ab0d2a02342fe87b50b020a42046c5810d4a14fc37c406f804209d4076808d09d6008434a8275135601bc3da85fc80df04842c082a70a7e1ab43f8880b021211b4053876713e6290416f83ad060e055c33b81bb03a605ac2f385f30bf209542d2806f02760a1c144809d0b86176c085c11306e207da084c0c907ae11744b9408d804209d404680ed85ca26aa046c4eb0192258c225845d0d2a0f644c78121004216041e38275135602340858767052217f42a183090a7e053c1d78819133e00de26c84db066a127c09e80ed123e042401b847c821703241ec898f017a0b140a1831b00be002401681fb09fe084a046c5810eb6160415380638a7e1ce2010c27509621c04275869511621c4c010827b0dfd008638082e50b02008436c86a5147217f2010c70104a20b942c080c911a6117c2a880a700e611cc33b86070be617e41d6813b0512053c06e810b021204c40978021011a0b541cc806291630b942c088b104f61b6437f86a50eb70a442fe44b1896213ac34a82750eb615440538a19116228cc1da8a4784f61b724fec27b0e791d6e258858109d61a543ad82e50aa2029c45887b50bfa1a94378846d111629040e186f68f6b150c1728581107a21a44e788dd115e15bc0dc8809148e201a3adc4b109d61a5413a875b0aa228623adc76b0aa2029c1da88b10dbd12c613d84eb0d2a22c42c0827509621cf4172866d0bfa1a1451e466d8dba15444fe44b189d61a54458858104ea19b417284b1052217f435287b485230b9414844b185ca160425381c311ba17bc2f685a70ce615c42338857067a0d2425884bf013d19b645885810dbe150c3b7855114321d6c2fe88690ae2119c42b866d10ce1dc2336c4a70692141c26d458d82c60ac418443b58b0219b21b9c52106e619741da858c949f20f4434820d04c9278e29789e30a6129363be86a30f191c8e39c829b0e451d6e2c08a190d861d6a525c5450e8129261d58264948f1464522c4cd097113ae34a827b09d5290e13d8756948326e442f857089d713ac2a44a3f905e27ee4fd828a947b222c3aa482f85a60b5438f45df868e289211fc06f0bbe08fa1fbc46d07ed0fce41e882f07e528ee0d5825c9443021c24440bd817a28824ecc44913b113060e184c0947321a44574a3784f61d42506ca0d146b13642804a3384f61d3a34ac41b0d2928c60138338945f14ec4074a2d8a7a1e92515c8a50e9928a62a28a278a7a1d5a512c4cd000d288e29e8772944303b445e49fb88c21b9a419ca070e651df611c877c8fcf0a4c4fd87e68d2b09d42098423137609ec2a386950f6301643a046958d2a20cc3b487f90f9e0b9424d87b10ffd20ce41987b1913e001e11884bb000e06043d8483390660b9450f4833943a287c45f849b1065287e2a2873c943b15143a74a1b85a2244250cc2e505c21d6a4fcc9f904b9285e4c6802d07b128560048052906320c4259486b901614ec40343f787ee21aa45fc7550a8a1ffa0c3c1ef030d057e39f84730e9d054e41581530612057c18644db89b622fa21bc46b086d22ae43488ab12fa202a01fc5810ade262c28d803e9427150440d4a118a7a204a507c53d0ff528362a0880e9417106c02c4a098a8a1fea503c2d50a1e15342a7856708c2274a502c53f1041280e29e881c9403151440149ff8a9a275201ac031006a0f9a4fec1630d860c241ba873e854f0a9c4fdc239060d27e60d181b10cbd27de4058657055e06ac398415f847a0a320a9c15302be162a0abc2e902ad27d6434897d0f6527ce40584730f1927c639884730e4527be4348472914322843ab82af0e3d229e453873f052e1c7a381c9490ece1d5a039c7030dfd) (q (ReplayFast.packedGroup 6 0x151c0038239047a1ce402680a702560072026c2cf0099001e38d87d9009616043b9840302d21f0c3f8830b0c02059c489861500460edc46b81e907920d4c40e84c7067a001c40c405b8e361f0c137877303be2654405890b0a8e016a0efc1690806160431e8649107a21a43038597028a06fc044412b8b0203d437c8739059e1fc43e1816902ce05141198541103214d40d68911025608520b3c4030bfa18040b3824d037d016e35687c300b608e439c8541109e2062044c581047a0222026c19b009a066c2e881ab0cca023e08b808f117906fe05b837082cf20f43dc405b88060c940b48581091210dc18585fd0c0220f4434891300b602dc0448045132206fa02dc601049a17fc31485fd10d205a420185810046016a09ec02f004204e629e86d482330c843a3404d81860344332402f80421004026802f0272049413c8118824b0b94137876c82331c54059815b04de1db408c8733055a08e41828601049a23cc3e985d312fe049440241198e2a056c09082d1027628d440785510f0e0a6408c88d905d504ee119850f0aa2153c2a6856708c624a41ce8927045a060a09cc02f009a1bcc1698a0c82330fd418285990c02201412689130822046402587d2824f230c408411981fa07a40f080dd01ce070c402881111861f4c2638a35101d00be0268401005e0b0c053811301eb10f405982e102d2100c2c080f51211044e169867d0dca1bac34c82c3014e0b8414981690806160418485fd0c0a20f42fa88690c8a0bc42b7843704de1b7c46089b901be0a1c144822302fe07d408985c10b8617142c485a5064602dc10d4077887a02cc0b484030b020462019c0770196004a017c401009a00cc04181690806160401780b3087a046609d80f5843600c2017c551014e09bc0b4858108060a5c18486050c8a10dc300824d0d3e17f4434856f05e204f42fa883d013223044dc82870512088c0fa802f01be044c2e185c50b4a086c01180f5064500be0b48581052e0c242fe85f501320a1c41e89b902fe21a414484030c0a191421b8601049a1a7c17880b7015a044c1e585c1005e162407ac2790e0d02662a7854d136604e2018c6050c8a05a42018581061a00c2044c13d0f7100be0b48581080608e418586050c8a1804489824d005e0224022816703c2264406e80e7038606fc3d987a911861efa044c403064a05a405b858104720c2c2fe86010c0a20f443489130c8a04f407a84370f720da41b78a350a821a9a019c03301070b84275402382d2008c11e824d132d00fe10b828502d21604185823304de049c017803f0cee165c2f980ff03b226e201fc2030b0215bc28c85710e4e27c401f87370ba6134404c403388020134019843500cb153c2a681df0acd00ce0b484030b020464032821b010600cc044421b8c0218141268645144203fa032c581080605a403280a9016609bc13c8217008a08f418586010c0a244c3228991024e0bb40df42178db21bf428785670a9e1534230810e823305a42018119005e09bc34541278a9e15340ef8138823309e420181690b02154410b80a706a20c2c4a58471074a09bc08c8701047e087c10d856f10be26e208cc58102d20d4430b830b0806252c238846b074a08dc2d285c30a9e15340ef81390cde037c0898a35070e100c2c081691296049c08c4387808203fc2d9883d0bea21a431c421784f2100c0b4858104de029c1a8830b0466185c4a58471074a153c2a681df146a04e41c3823f0db21bf40878217099d0e1e05680b70152100c2c08169129611c423583a5046e16942e1811305da046623883a50b021c242f585ed0bee19cc08c803f070e15044f043518806252c23883a50bfa181441e8645006202a405980b704f209bc2a7854d05da077c09c87090db224f408741398dbe04e42b34033924203fa018c403091210dc2fe85ff0c0221a4314824d00b500be018802f006624ca192c169061b1604238894a837f07a40f081c30376247432985410991016e201869f027a03fc1e68389062e016a07ac1bf03c203d413442ed8e4e286c093c5410f75016e1a883b90c461884304851d0b29013620080870ea2016c37f844d00320b94139873c80330a4c2c0804d0dba10f4059816908060c242ff86010c0a171c314824d0c8a049c00c83cc809b0a4c37f8121058e20bc0538169080616043a487430d0e0c2413985fd0c0a1cf441e85f510d2191417688c11372037c2b7815f086e0a2414382230ba6044c0fa87470b86171419189910b49006600c804c82a708b4295405b8802021c3a8844d052605a420185810e921a1c27f86dd016610f402d88bb015e1d1c2e9874f07ee192431f85410c0e17243148153024e0f34305838d0649016e05985b5049a171c3148601024e0f3418683091056059400c838d0472016a27fc581058e20bc053823905c219fc2fe860110d2244c2b7815f0a32174c3a3804b03d2078425f84c5037212e43aa444d946a227a200c021010e1ae420082790d69100620086cf09621acc21e844c89d7154405344018d9e25fc20085d30d8912c616984a8889b113436785810cf21b042af84b105a60b0c18381730d66029c2cf85fd0c0a058c1da856510d219144a586cd0ade12242e9851907621b1429789910766134401f86d2896328d41b244a98db61184065430785260b4418382390d6d) (ReplayFast.packedGroup 6 0x86c43342178b02085a10dc32111cd03c626380f0842f0ff44a84201881609aa044c2c5011107de2c1858c83eb0b841da41ef898620a20f6c44f07b9078e14c89d083bf15fc48541dd89961fba0ebc40f121507562be88ae83a70c0438141a988a227620bfc4970a6905ce287894482bf141c4cf40f9938a2122032c399146100660ad80b301f1001e003806502be006413c8173113615143aa8a3d138a07ac10741738a8a05ca00cc545094e01940af84e1092e001c2b483c70e1e0d2c13c81730e8a226c01181a9027a014c20e81ed003105ce0328279144d057e2a0815f0a8a1d4a0b7c2790ead057e13c8065800e15a41e3830102be01940278091026705bc0bf404f89b2141c24f8a35084209ec424817f0782013a032c7bd000e019447b8132809f0d8c2978539009e081c114824e8267001c032841d078e04cc04840678dce145c45340658a8a001c0af8569078e01940bf8569078e05ba032c173000e057c03287470aa2029c170806705260a5c0eb40678aa2029c0e980670dd211642b389b10a9e14340ea406783ae154405380671089075e395854d0a9e07240eac01100121d82033c15b0472218c4e8806683a70b4c16886e90e56056c11c83050bfa20f4137876313a22374033c7d100ce1f5a032c00702be0f1c44f8551014e075414c82970526074c22c806483ab154405382e10a8207542a6854f02b20c7c4f041d585a60b4437a873502b622ec11c88e283a70a4c3bf81c90a9a153c2ee41c988aa23b20d9c8bb11c2185a0b9c54502e505fe51a84d90a0e1c3c1a3849f093a00b4029837b077a183429c85df040e072c0d94173800e05cc210887d0a8209ec3a94173800e057c2b483c70d720d940b7c4d90a0e1c3c13785df12ca127a0b6c2d50acd033606685de82bf15140af4167825220720afc0070a7a058c1ef815f0daa1c6c1e3875701221f641378773025220742ef860e82c71204364415f8a7a1514521413d86f6183209dc0f3012104ce42483c1083a138c1af8363020e0cec48388da812310744248090824f213c3904027835a0b3c01341258356174208cc1290edd044e1e3889e82230a1c0bf81c881eb05b40994089822e016c09840778096079a02dc44708ae01362ac8010807f0b9448c40318ad612b2011c4dd10c100662738874800f001c00c87150ad20c041e38087003b09e43a84019800e0c042b480210d9e0f1c043875100320074011873304720a4c29e881305860b4c05386f3073e0c142fe8601107a093445d87d304de1db446089d110c60374093880480470b44508401d800e00740118193101e14f451a8812805f20f443489b90d0615ba011c0070ad20c041e3801d0312006401086cf0e6614f44098a070a1e1bcc1cf813b0aa2159c2a780a708c60a641ce8305042617f40f787cc803b15a418083c7000e00bc508401b8bd616d41f18268803315a418083c7010e001c0928750800f0c042b48021078e021c00d86b90a7a1d5c01f800700321132003c3010ad200841e38087000e006c29e8757007e1ae420181690e861a1c2c080230dba00c44178293058e06440c9818b003a029c3a985fd0c0218142fa8869049a19140af82f1086e01344ba8118809b02b42c382888063006c2b48301078e021c29e875700421ae401f802313f61b72011c4030b020c0409080b3087a19b40118030807f0b842a8873e8067037c2c3401d82d216042ce82010615006e02d853d04f2044400d871b0066007416980a701ea1b62019c0070312097400d8279022200fc05380f50db214f438d80c301a218cc36c854d0a9e00ca01fc279003614f42a8871a80370444201816904de016c29e80070b02006c149859d0c02181412686450d3e06fc21b801d014e03d4089401d85860afc160873900ee1be200dc00703120974088801d014e03d4026840302d209bc13c805b0a7a001c2c083010ad200841e380a90132006c21a843b0b3e00fc2fe8601107a09344dc81d501fd00fe2c080230cfe00fa00ec5510099006e2018169003a006c07f8317068616d2026c11104de016c29e800703121f0c3f88773009a029c04480a904b902260b485810806008c0b3814503ba074c07f88891371013629e85810222016c137877302d2100c3e187f1000e06241808569004209740548023003610d421e86f902ce01342ce814504021ce200dc5810806008c0b4801d006203fc0a285b30b6a20f443486290112006c1e6411184de09e402d853d000e06242c083010ad200841e386d50d6a1aec08882c3060e0b4416985fd0d6e05cc41e81930b3e23740fb86d082230c042b480210a7a1b5408884a90d6504461808569004209bc35d82790d6a1b1c360867900b616040b1843d027a029c14c86c3076a17f430286cd107a17d443481110c8a230411588dd050e0bc42b780dd0da613bc461837302de1b1209ec3010ad2008429e85510da9044e0898581052616742fe886905e2180448985f5107a1f0c37c877301120b3c46089b90e720a2406f81d703c61f2202dc53d00b504ae322866a80b70b9417080a704de15443b940278a16136425288e5042a009c029401d8806160401181dd00620512003c56906020f1c043802f144e14f413c826f000e0b943b94007810e00bc513813d0042016c21e86f9086a16041378773132a202c38d85d31216))))) (q (q (q (ReplayFast.packedGroup 6 0x128404e856f07a219dc303877d0b3a0904428853f0e3d09063f3825c842b0a6c17081cb0b3a21942fe846d107a1dac46e880881770a6c170853f0176219423683c8817714fc16a40178a7e10341a38017011e0fd407980bb1086005c05d840d03960854236897d10ca19dc14982af056217cc1a184170e7a1c8406a8910842b103400b81cb017603cc102c76b0e9e081415782b10675081640489190b39072e3e988050eda04a440840bb87ea103409583470afe0b9417482e70e021d8c3af868b0ed61db40258169009e1dc4047c4cd096e123448784a109e2156c4e4404f88da0cfc2628241064a036c1d983b710ed005e29f840d068e0fd42bf80f30602081426681cb096e12ec28c803b002e027416a8169077209bc3a386ff0e9e15bc236867710ca252c2cb8293114210d44bc850b0152023c027409d8afe056c15888590611005e20683f5078e15fc10a82d502d20ee413786870e921d1c37f874f009611b447486770cea165c322897901fa121c054809d01ba0edc14685af0176005c45e8658842b15fc16a8215079309bc3a7421588da23a424c8852840b10342bf8215079209bc16a86890e8e1bfc3a7875502d2012c262846d10ca0a4c10288a08793085420683f5073e0ee42bf82b1061217f42ff86010c0a19a412686450d3e0b542bf88690ade15c4158844113ea07542b0848910121f44276898b004908561fa840d025615fc16a816904de1a1c3a187470dfe1d3c3aa804b098a11b419f80db04820c9428d83b304290ee613786dc834b0694428438983620da643f809a836315a41808369010e0e241b4857f013600fc0d880a705c20a6c003874d0ff61c440b483090bfa20f4434826f0ed226e42b788dd0372146452287fe83630ee400387cf0e9a1fec388826f0ed213640d882af109e1cba0d8c04b080e05a43d787dd0afe167442e85fd0c02181406e883d049a25e4054872d0e5e0f2437782c1117a09740d181b10ccd0f2611c840702d2012c05781610f710ee617280070e9a0ed6137876886d3026c01f88a506d20e2613c822c86d30da41c4838d800e1c421c4c70f019a001c3e787690ff204a43ff436984de08b204dc09b06d2266a191c32307ad08162368407067e036c1928519076208121b9c40706150da629f809a869f144429c412b8afe12f43f2867502d204aa10ac3b710e500d634f834f006905161d083a30649026e1b48757070e00fc079809b06e60da43ab826f05da0cf43b982e5081a077c3ec8819098e075c4098169071218043208145061208cc11c82930e720e3421a896307aa1d2c12d80650672144410a438d880e05a402582e5090a119c1f780dd129e03f21c4c4070096093430a897911020d52106c869107a0834460437386d21d5c1b9838784f21c6a1b9c3690fb200fc405809b00960dcc3b98387020e204a1c3c7d9101604a4183881c86e70da43134371847224521b4c53b0ea60dbc04d8369081a1f5401f80f30ad2012c13789a305da03e4407840706160a6c15880a70dea156406a87ec861705a42bf830a86d3026c1b4836f84f21c5a1b4c7d5007e012c4038369101e041c137876e86d31f5401f880704de1dbc0948307102d0d961d5841685fb1d2c4c241d9820e0eac17e81d904d10d46149885501aa0c0445b819b035608ac00a43438dbe1ba4379804b020d0cee14983010e621bc40cd896f01aa08ac4fb424191e210e442d42058a8e14bc29b861d040a0902192c48708620d5a191c3d50e96031418d43218e2a1c4c380846d12710c7e3a7873d0ea20c5e17280e70b250c36272817c86172194481885c860f105444542ed881a0012175c40d10ae10b407742d584de1d42163c46d10c909ae20383ff1009085e0f281bd106d041e17280e7042d040e13c874c8137001c4df8800809f132c487849d039600b418d403f813600fc2b48301044621f201fc03f0136013c08382c70ad20c040ab826b10321144111854d0a9e0f5c4f0810312350b1e01f809b009e150c083426b807e026c027853f020f1d4c1408569060214ec3ab8223020e28f2033c2930aa2019c2b34107860215a401082750dfe1cf42288223038603e4135874f0aa21cfc4dc85ef0b4e13043a384e3083e0f04083836284d725dc080c10107e1013e1808569013609ac0ab8007058e14fc40082810ad20c0402742c7800e0ae62a187fc84d700fc116c0070e99088e2108020813700fc04d41db92ee05f426b80a28137026c35a895901361ad435c80070d9615a420a840d08321b3c1a38581045a1b5413986bb05ca150c36884e10db6076c09e409b8d72026c43e8222845b14fc35c409b8d72001c3658415081a1b3c36685810a7e1b5404d81f508e61acc33b86070d461adc16a84a88447150c368403f800e09ec365827b045a1b3c2c082230daa09bc35d82e504f21ad415c826b111600fc36942b989621acc361809a850b143436d426b8bfa103451c86cc845b09ec11186d5082a1144116825907ad08b62b386db072e0f52111c26f04f61aec17282790d6a15fc11186cf0a761b44116896b0d6e1df42fe886903aa1b342068a4e845b1b4c11686b7035a2142116c1c3108108ae15c808e8447105443e827b0a761b42088c83d0bea21a44dc82870ade088c27781110a42172c32e421f92321a8a00cc94f0031044608889b88437) (ReplayFast.packedGroup 6 0x12fc207888b007e0104137800703261f3c2a887ff0ed21cbc02580a704722432007c977127e11443a583d506f6246c1cb8065071e159c09680d902e20b5c00781b700ea025c0fe404192ee24fc22883d504b221e2018c083002e00fc0188551014e010438980070e2228d4149887f021d01061a38569060201040038099013a019c51a8293017e02842c0859d008a17f44f787d0817f136441c88c90a9e2722050c54d0a9e04f44e94045946a0a4c022810b0096141c26c80a10bfa180432588690c2a23fc2b788110a3212da050c6170cfe0a42022c04b0f661a843a7880502d2167442e85fd0c0217d4434824d051215c41788979008610a405080b10b0e03ac0dd85e88083026404e84d90a0e28d4137829305a20b4c07f85810b3a02fc2fe804b008a010441e89f50f961c243b140ff900a1bcc399876d0472078a05fc39f061221742fe86010c0a17d4434824d0c8a15bc1a080ff0a32039c2978289100a1bc41d88123091102662b4887f026501ce1618a348063020c00b803f0aa2029c04c8031106a1d1a018c5690132001c2a880310e261c4403980bf021f1c54085c95b08e502fe20a84510a9a153c05f810e80630264018810b03e716040f9410b821605a40f9c75102db150c407410b82160eb42fe88690a86201c239880e82171d3c3a881f5011b042c14b808c80cf15a4043874c8063012c04c800700ce05b420a8451060e032c1ff8031029e056c1818495091e0ec423381f30a86205c262833f042b22541ab41f38ea628f408584c7067e07cc34e40318ad2001c0b68415060e032c1ff804b042a150c40b84c5067e21ec05480ff0b6618ac325803107c10856228854f0dce02fe1de80bf123505b615c874c80cf012c04c889f082a114406583ff00ce053c0ad848f08ce15c433b86070d46042c10285430e6a1ca40b642058a861bd2085ca3f0db9019e2288205075a019c18440cb900e150c3a740998216026438587d101961f4c2c0842b1089032e22880cb04062242065c26f02561d8c0f186e88133042c065809d01321c4c38a81690b0211b4239894b0cee10d430382030dfa0a5c1844099809602641cf82150b02203c379829902be1ccc10181078a9a06a204cc12108be0b4c4d8856704de153c286809913a6041c4ea4215809602741cf826f042a0d0c14c81f510ba039c3b642158de20a6410a820308b611244ff40cb821609bc20a845102560c1c10182170a9a153c1eb810f04b2032a10bc04b041a056c14c8215042e04a42cc82390e6d085e3b7815f0e410856403815f0e61080e1688202841b1bc436f81290ded081622884150c02093407f80a907ad04ae20a8882821703cc0d8812b084a042a0eec5810393001c3fd410b9116001c3fc87fb0ffe11b408584728363001c3e7412b8902001c38887fd0096064c397829702be056c377896105a604aa0c9c2d1039215343c9415f8472110c34e412b8a9a153c2b3850d0c31049e05885e081df150c38b40db869224da041c083002d02ee4b6800481371dbc2a1873c811b1bfc3a984c70096064c1b840358582215200bc03f0136005c04680bb09c200d400380cf100100d63ec8813080e202c13980350ee502ee00b808d1026160404d803f01e615a4180871b0176036c05382e101de1dcc0038801081a24dc10683490bfa2934141896b0e7103be17087d90096204c203858102d215a41808947061221742fe80dd10d209bc3ab80870ae2103447d40db81e615a406d8007100224dc077834881b7049c266800701b62002093c569000e20042068240817700fc00b808d1026160404d880b0176029c4f982e1085619dc3b98607128e167205dc0071002204c05d881d01df133406dc0db093a156c0af40db866225ca05dc80b08da1f6402584070b0205a435687c30fe20cfc2628129064a036c3b983b107660edc28c851b0a3e13641378757017622ac2d985cd0bfa25e407e80430b3a094c10b40bb82d20b6c439842711e2057c31a85330b2e175c1198602811b005c00383691001005e04d803f03620e2400b80f30ad209cc05d840d126e09e41a481dd114203bc29f857f0e7a0b94046859c81df14fc3a840bb84e6027400e853f04f21cf43a7803585ca0a9a00ec53f003900be284849c802f0e240d8857f013600fc07985690602005c01a80a705c20a6c05d80ef126e0d24266828312d6049c2ce85fd005e1c043b1804b06e5049e170876d0e2a1ccc01785fd0d4503be14d832110ce085205dc0bb04de03bc29f8747080e1d42077c53f05360b8437f87470ea2012c185404f90ae10cc077403581e615a41808035009e24dc1a484cd050615642ad89c907b2096c250404f806a219c29f809d01e6013c42181cb025611b44be88650cee0abc2f984170e7a1364093412b813a03cc0278843040a072a027c09d025615fc17282e905ce1c043b1875f0d161dac3b68771009605a402740358ad200d412084cd04de15642ad89c9093a0f6425085090a1600a44e642418692268201ac867006a01be137806e806b14fc01a409d84d602743e9403585aa027401a83c904de11b44be874702161d5204ec26b07fa1f4201ac2e705d20b540b4857f02560f24236803504de1d0c3a387550096013a00bc389036215fc04d803f081a0d1c00b80a705c20a6c05d8321042a133425b848d0a32)) (q (ReplayFast.packedGroup 6 0x14f440e817f11fd036e06c80f900a6287206cc26f002f001c1e980168033039c00c4017945209e429e801681a3222446e401b8136006c51440cb8a8a1d5a05ec4d1109502b607c82fa804f15143aa401b84de032c29e86f9017a204c20181690ee61fc4356809901a21e3401385d31016039c2cc8893082e08f411b801b08d211bc2f885f70b762404056897a804f1e340e88813080605a41e3830101e6009c44584d10a520bec212855507d215ec2a9882d097206143db822f072607341278181059e05540b98212804f1f6402587730f861fc43568099078e20740e184c510c62374499890d0e7217bc2f880e301be08cc11e8237004e16442dd858f1032235c0df818d0b09034629e800705e5032e29e8386817b09e400bc71b0ee603cc0b180f9002e0bec0b387d881430ec43088356809f09e4021804f0e2902660038099013f14f404ec3d3104102662a28098812b0b7404a40998132026e00383d2813314f43ab809905ba09bc3b940998a7a02562a585570f1901961df824b069d014e207892480a309e4380404f881e03e4492404d81a228ea021c2790e2500fe2a780108067082412180f4805b213c39182af1171008e23f849e801f0a142b34007801e008c274809f000d009607380a0800f00b40198007007e03cc3b487f905ca039c01281c912fe0d92019c2730045007e20c84df003d008e011802d919a003a011c00f0ba600fc011802d039202642c0826f000e1fe43b4842b09d500c63a583d50652271a011c0310ad2003c011804d00a21d5c0038801060200fc0798283008600cc027899a806700c40078023009a01443ab80071002150c019881880a300fc018871b001e008c0798569009a09bc3b982e5000e200449b833d068a010440e89351031013601881d7004500c60078023007e03cc180802d006202641418043060200fc0798031001e008c016856901320a0c0268989009f104419789bd0b62013c076844b018a0c7400984fb09b501360188989005a00c40078023013200ce2d8800f085e0cac2324031805a003c011803f01e615a41378031126e0104019829b055e0ac4053800f082202f406a89bd065e258c225853b0e6a066c026863a80830d14208832d01da096c3c44033801e008c208802d04de00fc0ef8a2f02d200cc18488650bfa119c41e83ef01ba14ec132876e80672694007403180620a6c05382b1055e014c003872f0dde066c3c08911138500c601f800f00461044016826f03be001c38887fb0ed205a417280650611008e0078023005a026403380310a2a2062018c00f004600b404c80671311007e196836106be0254028801f1255008e007803105b2003c0188419004609bc01f805301e60d2c04e8041013600ca04ec8130e36202c40e877307fa070c17280e7075609a2020c03f01e60a6c15782b1014e0cec02082e501ce0274050c3fd06c902761a886f2808303cc18087210dbe035401a89c1035608ac3304033807e00cc02088128137137c196836106be02540b580d700a100c601f80f3006215fc13780070ff21c443b482e501ce008c4bf81d90391014e00785d3001e014c20c854909c6003a04cc5690602021c116408d88ce279a041c2791311019e20c88f480cb21942fe846707e61a143ff4053804a0a4c01f8301000e1fe43fd8067062e0ed2021c4d50401010640583170ee500ce01f8a2f0a7615a44d182c7100d00c60038800805b00fc09d800e804b16f40074023807e03cc007801784f20242007c017007e03cc2b4800f00460094206802d04e625b449b402d881a09cc0ed40258062008c0078083002e00fc1a3802d006602742a880a7146a02fc1398293063e01043e888050b020092020ca35052615a408580a0804b1f843d986a1100a1dac40481690b3a17a42fe8601038a071c41e88690286093430a88c10ade15c4021851b09560094222804706ad00ce016887f004500b6018800f03a2020c00b803f005a1544053827303e602740298065052a0104090816d02d216742fe8601107a17d443489f5049a1f14144834105e215c402184290bd2044446081c5006501963a7875108561cf2020c09b0196039c15380410de5014e3b1809d0fa20a9c3e9402d8046257c0074023801e0c040188023000e0c3403340238062003c00b8569068e227c011889b005a07ac029820f027901060ad80b1111d00c613c800f8062003c0208007008a1c42020c00f00620104022c40d10f90106007803106020104387800700cd010600780310106005c3878507146a09bc16182d104ae029c48780070ff61da439787ff0b02087a007c031002e00fc07985690602011400780410dfe02640434041808a00fc01880f3000e1c44206888b069209bc002400f81e60c042078041000e003c3884041881e01041c64045806200fc079856906020114032808d01331034445828306920baa046c065008a005c01f8301036202640b485810aa2029c03381b30a8a023204cc80f0a821fea032c045006200fc079856900ca1034445826f01b501960228083002e00fc2a880a703ba06c402580070ffa1f743d787fb02d2101c032872f040610d4217854d0c32118437786c30bfa1804302883d049a191405789910e120ed2032c29702bd011600b8031007e03cc180840f008a227c007c551001d011600b803102fa) (q (ReplayFast.packedGroup 6 0x4dc09a811502e904862a480f78832016206fc189031e21443924093812601d41e1898281230dd43b3402980521e54271854900521e5420c87b100521e5420c879b01221e8412c8a35145902460148795083204aa015c2fb0f4500a604887a109b200a42a480df0f4100a604887a10052041443e40298f3600a40158704805302443d0812103a203dc3a084d9069a00a412d87aa82431e6c071c26f14950246071826f01221e7c1a680a90eba150c3a0827b0d7e04843ce83470a821e6c06a86e3023a16cc434812304f21c12091c27b0d7e1d74048879f02521e8c268888b11520f3c3d384b704b2032c23685190ada1e92090c5430e8209ec24b834d02560306176840d12d9008612880210505024606087a1012209ec071409181221e6c0608220812303043d0809104de038a07cc3750dd90246060841501f20d343ae82ed0f3a257c04840c189b20484060879a824300ac1e3870f0f3a03e41a68705149609ec13786bf0eba289409040db884221f2015c279149500a6015802901b61e94074812301ae04ae2a0879a8247036c3d280290056038c074c7a1116a136425240db8a7a1e6c06b812e810f021c3d3409d8ab2082a020c0210d7e1ddc074879d0eba0bbc29d840d126e1e84020809d0f2a293c05480d50b66036a074c42b0eb9037e06f83d10f11027613c870501d209ec35f806704de219c3ca83490eba1e8c094879d126e0fb41ec8479013903a607482790e0a09bc3ae827b0d7e019c43387950f4604a4387879c81231c1435f809111161e54090c1290f4503a613c826f060e1c143ae827b0d7e1e8c04880f90f2a0bb4074411b84f61b2a089c1290ff1044641e8266821f17e42f98263050e06e40c3410b83f6089c10841038ca2186c24b88b509b223fc05f87a281db019c2f38255015203b44b1854b068e1de405f813c81ff02cc08e40f5800e200c00b86d681db02e4058879b08be1b8a075c41b081a1afc074c1290f39037e07487a101be1e94075854d0a9e272441c40eb8a9615342a7813d041503a612d80e38a861d0206fc25b025d036e17f86e281b3159c2a7850481a310341a340cf88120f52065c5670a9e13f2061c0c70ba102f60e8802c81770b7446e4085874e196c291407d81ce01f2016c54b003b00b400e80e8810314fc38d401d84de00b405d87130e36155c053829b01020c04079870105ba105c41e85fd109a1c5400e828302561b6200ec081005a1c6c2ab80a705361c0416e80bb0e26105c41e85fd109a1c5420a85eb0bee0a2414385f10b76039c340870d003a07fc0ad81e3021a086411f88ad010a234438540bb805a1c6c4758045010100b600e81a5010600b2056c2c504550256225811a810714fc4cd402d84e605bc0408557014e2574016895f04f21cf43a8874f05ba05a44434081802e1c44400853f002e040a03ec2dd110901be4e484a280a7182c193405181de1bfa00ec01d04e6014c00e827300dd00be4e4802e803b007402880538a961c6a028c081003a1b6438080170e2203cc026871300a217f402984150e2a26740fb405390fa23aa028c99d00f90136466840d10fa02ea00ec54b0102005c00e8169009a20043b986f904f225643ab83f5081a02c4405809500a5013600e80bd00a2020c158858302d209e443e804d081a14fc4ce8309015a17f205ec08104f214fc36e40818a96020405e806f0e3502f613980818a96020204dc5430e690206040877300a301444d640818102026c45080bd0e361d5c04a899b002e2004016880b082e17c42d688cd0fb20d1c4b3881d067e209a05ec99d009a160c0b483090bfa20f429f84170dfe00b43a740ad80fa1d3a04dc09b013f09e437e409b870e005c4ce81690b060abc18485fd0bfe20f4334809b01aa105c04f80ad09f20dba056c561086a14ec25a409f81aa09e4389840d12c60f64225809d8aa6272204dc2790e21020600b801d0e221c6c38a80c109b223aa00ec081003a204a040c27912be013600b8a2a805b13940674017800e00b400b804d0eb20c041e98798809b001c0168017009a1e3c14d809c809b00b4003804d0df6005c15882f2809b001c1e9802d000e005c1498821055e1cec0cd804d0c6e030c3968a1280bb060c02e808081330ac414d86e0805b001c1e9802c80a7039c447402d802e00b42ab81d2805b150429e881909b2005c2ab802c8067081c0194017800e005c04f404f82521d1a00dc17b03ce070441b4017802e14f40658019800e05da00bc26f002e013c00c80070036056c04c83c701e6222c21282fb06ba248c11983050bfa14f41e9877300fa202a027c00700a6013c00c801b0602134444580bd0a52174c13c855505f6152c2ab855307d214f43ec80d10f6e15ec4b58393045e20b4127404f87be006400b801b02b6026426885290ba6013c2aa87d31176154c12689d30c0223541c94019815a026c00b801b143e260404c80191439026e00b80ad003609e404d8a03144602cc04c8a110a7a202c38d80e7023a22241be40ad800e0f4c2e98a03015a27b2068c9430e3502b605680171422288c00d80b3013214f438d80d105fd02b6003827900a70f4c5144017802e0fe420280f90b7a014c3e84017815a036408985bd01b6036400b854b09b209cc00d869113da056c04c88bb009616cc2dc824d0c96168c30083050472) (ReplayFast.packedGroup 6 0x129c09e40ff8462009a07cc90f004d03de4458026814b029401340ed91be009a075c2f5004d03a6433802681c70d1401340db894e073a067c4b7004d032e29480268193129c1a540b3894e0d22056c4cb004d02762688026810f021c333403b807a00ec4ef4095801a000c005827d012a197c00386b0810f09dc0434095801a000c00581d104fa197c01682810cf5022e02586548113022c00680030016197c0038089001a000c00580918a9618da045c2710d190226357868d04de14fc34440878a8a1a2201cc03d007210341f840278192205c013808901b62042013c0870eaa022c05980ad0112204401387ff082a09f438c86d3012a1f5c025827108a2152404883df10461dc407385510f160c64054886e812b009c04488110ffe09c422884150a9202441ef834b04fa021c3aa801f0129024604488110ffe10544048503019e028c1ad83488113021c3aa8543102e032c04e87a3010e1d54044881d0122154437b829f0f150226149809d010e1d5415b82b505421bdc39b878b0aae038c030808881c71aac3d1850b0492042c108815303e1032e04380cb117d024628389930121032e06586f7102e02743d180870eaa022c06fc45f0a0e23f2065c81701961f5c04387550a8a019c3ff40cb813a1e8c065827d0e31033616587ea819702743d184d904fe1b4c0ae809d0f46021c3aa80b7031e14fc39b881d05961402064c0870a861d5205bc4070096049a013c087004d0276003881f010e1d542a5808a812b150c40b408b8a7e2072043c08704ee1e8c0038557103d021e13d878b04ee1e8c04a8007103e09bc3b882dd0da6021c04e8811082a0134404841701ce17c42dd88cd0fae208c02580fd01f6053c05481ed01150276137877104ee1e8c3698007103e021c3c580b7103a0a6c04a82dd109a17f441e8971013902de13b80b38f46001c056c54b103d02760268808812b09dc3d187ff002e09ec36940918a9e1534326408b8aaa154c32640898ab615643264087805a1b4a02fc4df1255016e0ae812680af0fb423a847902ad01060828100806f14ec400403388da00dc2f8402b870a004c004801106360f52014c54f0a9a0f6c123800906710086044870500521d0413d826f0d7e1d7402b8795004200cc3cd80c10f3a0d1c01581290f4e1e8c26883070f3e1c143ae804b07fe04a43d188c900821ddc02d86e3091a00d202dc46d01ce0ffc025815d06b203f2020c0e7085623042be85f10f4a16ec04e815d01f900ce110802180521d0413780890e0a09ec35f80570f2a13642a480330f4601043cd80cd00421e7a020c27b0d7e1c1420a840d0f3e0d1c01580bf011e1e9c3d2857d008100a604487050052016c2a187a109b215241fa85450f36233420d840d0f2a1afc3ce834700bd00a6014869305260dd407c8091055615642ad820b00c2155c0438135051e045417b408788ae1174043408984f213943a08549011203dc3ca408984f21d0408482790e820324044879d05021afc13c87410a961e9c272854904e61d742a2879b082a1e7c23680e7069a0d1c1fa80bf0f460cfc1f386350be623042a88776811313942a4840d04f21ec203bc0b1023900ae3ca875d0e0a1e741a381290055015e3ae84e30a9200cc1fa8411083210743d1879d0f361e7c03b86350b2e03fc2a28741145a0274464852506ba232a010c48104f60d3435f826f00661e8c05680210c36165c482808880431d741e384810a9203cc1a684250096008431480330f4607441fa8283015a02cc02b85511459015e3d3804b0f2e1e443bb8089087a24140ae8151012a16cc2dc87a1107a25ac38487250476015c04540b3878e07442a483f50a520bec425833d07d20a8c2bd87a1045e086c0d181cc815b0dec29284f313c5022604e8a2c8043120401987a303a215241fa80290bd618b42da86130ce2038c3ae80890f4e008403b87410f3a10443ca804b120a1b8c056877713720bbc0dc89690972027428c87a50afa15ba056c1d107ea0b0412e848d067a0fac15188bd13f21e82044c0330f4618b4071875d0b9e0f1c2a482fb067a209c3ce84110f2a012c2a484110f2a00cc3d1852903a2154c2aa884b041606e41c98233044a254c10d87a1098e079a03bc75d01ce0f94498833d08da22a43d340338a9200cc3a0826f0eba09ec35f80890f2a04a43ce840f0f3e03ac3cd807707ea02b431485410a7a1e843d28a35013a095c21e80b311f203a2056c75d04f61afc3ca879b009613140e180290f2e1e442f585b50b9e2374482806503ca08743718189111a1c94167825c813b1b8c1c583c50195025605b8260811301dc2a484190f36129c29e87a50a961de42a784fd0776179203bc0330e8209bc3ae81c304f61afc2a4854d0aa6156427984f50f4a1e9c3bb853105de26e411985ef0bda164433980650f2a1074208879f03aa1e72032c4c500ed00ce019805b832a037c3d040338a9200cc20a80588067152450581210a92016c1ef86bf084a032425381210f2a1524019805b0c860fd402fc109009603b4081403382421524019805b8f3a103402c403386ea1d9c07c82ab03361524014869300be10543cd85410f42142c42881af0cbe022408b805b091600cc29c405f86ea1d9c07c82ab05261524014805f0fbe088a02fc3df03361094056865f00be025404e845d00ca)))) (q (q (ReplayFast.packedGroup 6 0x4940c781950e5e124c3fe412580b6044c138876904fa1c4413f86cb00d6200c09282ef0f061544451413380b609f438882710ed209fc36580ed0289024e099835f06c6024c46340ed824e028c0764145822621f415c405b81ee044c13e805b04e2049c02c811d05710296051854880b7044c452809d00b61cbc124850f036a15342a785390722186202dc0f707ea09c43b4806b10060514177827f0d96016c3e780a5054e1fe202dc113053a09f4388827f0d96012c02d82b8828b044c1288783028a200415e844c828b14fc08941258386022c423826280d701ac089c2770e9901ae2a588a480b709dc3a6827d0e2209fc365806b146a016c30f40ed82261f3a036c4fb0a12186202cc12701460d1a01fc03f01da048200dc17700da052c003801b034e09f402c8144803705dc003802104ee05dc0038021003604061658a348037052c2a6854f00d20494283854b020202b424e8395071e159c18885388003000400d40f1800203c20b6c001106d059e00087b882c7000411a415f8002162a0acc0010889036e0c080da8297153c2a6849702b201b40a5854f0a9a128c24f856709be0e5450a414b8ac621c20a2c27d0e8104960bb8007004103364dc8267125a1af2036c54d0a9e125c0ac89c9029501ae0c4818f019a1cba034c01313950006000874900d21f7413b827b02d901a609287f102e200043a480690b06057a034c0690fc201ac0b986c680d7000413d874880d323343e580010e9205c4034840702cd01a6000874904f600043a486c702c6103446687cb06da0dac1b3806d00d601a40258145098e21f43534145919a1f2c000874902e20e940a2816902bd05ce0b883fd00021d241d283a304ee09bc3cb876502d2039c317866a82e305bc00a854900021d2413780f704f21c34271827b0f961d9436380c102521f820b7c01510f9058e13c870c824b058c092416d8f2e005c363416784f61b1a0b1c0010e92001c0afc2770f2d022e262808a805f0de40174047880e011a0abc2af06fd0556240817482a712042324151890210920a1c48108f90036248800c827b1254006413b88120032099c3c1001904ae23b800c822f0ef4006410788aa0032082c453001902e6210800c8147103c0064015882a0032000c0a3013a028c00a86c700021e5c00b87dd000e1fd405ac0d1021102ae095800c800304cc13880010fc2028c08b4001802a1b1c083870d020a1f2c02587650f5a0d9c34d83a507460e841ff80e707ce18d431885970be6168c07d826706a60d5c05c80ab016a06ec2638001064d041605181050265049e20e800c802b09fc3cb80070fea028c00a410785021b1c0e8827d0f2e001c01687f4814714fc3f8810707ea04ec05987cb024e1b1c203840507fe00343ee87e10a9625dc3fa80a3000e09c43cb4127827a049c099413d82761f2c059810707ea0e9c1d1800d07f61f8413a83f105021d942a480dd0e1a070c25f84b31282099a09dc10707ea22b2083c107026715143ee41078fe2041c092c54b0fe9041e2b481070266106c20c840d0d8e1f2c3f08125074a0e8c1d0804b098a0852099c54310fa1fa2093c87f0a861fa2092c27d0e19047e39788cd0e55034608280d10a91045e20680f6821f0ecc21f8488820f008400380191409036629d8820812b0bbc08740918776045a043c0d70249003600680870ea1003629f800c810f021c0068a0f0122203c29d800c812321f4048840d08320d1c05680cf04ee09bc13c879f0246001c07c881509e2275a048c87d08321034137827902661c52043c27b0d9d0036006879f000e021a006c00d04ee1d42044c107036900360068a08807f108c093401581ee26ec081400d9026021c003879f0a9a06a400a873302da09fc36780670fa6153c4e989c90a26264c24e86f3001a02b200ac2cb01b2047c47780150a2e00fa006c00701621e7c13e8715031e003402585e30b22235c4124087902a152c4094047808e168202ec7c101f9000e001805c80f7000c191407980060bf2038c003063500f600183808077000c1c1403980060dda013c00305f1007e0018336803b000c122400d85661fca005c0070c6e002c2a58664801714fc32c826f063a005c33380f30abe001c31b801d03a214ec31d801f0bf6002c00683ff0cad003600b8667000e157c31b801d001a106401385fa801b000c330831d01e6005c33380070016195c073853f0cb20c6c1ec80a90f02191c0ad89570019002e206800a804f1984079831d009a00ec081400d800618dc1bb817880171fdc1f84003812a002c001800d00e2009c46685fa804f00340058003007a1994048800d0016000c003865f004e09fc3314027801a002c00180070cbe01c401c86570c660224094802704ee150c32c403d80160034001803d000e197c13b853f0cb100f6005800d000601c401c86570c66022401e8637020604a4331841b04f621f44c4407180e201ec03c886d0016000c00680870cc609ec09d40878016000c006807100f601e44368017010e197a09dc5450cb100ee0948656804f1aa401d80268127129c0494133894e072a097c4a70419023e0478026817f02fc013412d9192009a095c307004d049e48b80268247123401341218bbe009a08eca25004d045e2698026821725ac01341099152009a082c2d9004d040e17d80268203) (q (ReplayFast.packedGroup 6 0x1fe26c88cd0da201fc36240438202041c092802301fa00540968131014e026443e8569002a152425f827b04de04cc059809100861b343d986a10ed61bc43e8880703860b7405d804b01e217ac4868651095e17dc11e8237050e0a24277810d010904ce00a88ac8263155c083412d824a02ac011412584ee0494095c27b0271049600b8020814302843d041218a7a008a08fc0e70631041e137827904f6040400380f50e3a00542a481070fb61b5c3ba809d009a04a44064107820209ec082c8cd01e9040613b802081fb041406a801507ad00ae1ea8079005615741cb839901f2041c07e403b820200ea01cc039007504760ff82a480db01b401d4087810e00ea044c089007501a60ff80688237227401d4003800600ea08ac8510075044e488803a8223270401d410f829200ea085c1b50075041e0fc803a81fb084c01d406180c200ea07dc511007503e615f803a81e7067c01d40eb835600ea072c2cf0075038e16e88b280ab008c3a6400f8a961b5c00386bf01c6039435c800f0626015409e81170db5015600a8054801f038c00740e58592003a071c1070db503860d6803a81a7142c01d40d18a8a0092062c6e90fa202c40ae846d01ce1a3a035c06b01d1030e46687da816b206c00387a0815f05a407383fd0b6d028e0d0803a8143005c368409f8106009203dc27700cb150c0124039857e174404380c3079e00e40fc855b02a60e6c1ce821280bb0a6c16e877b123217fc07c866909ed014e01686b4809f23344c640318daa00c43b94047935e1c02018c16900fa21aa012c04f0ea6150401880010eb2001c3a0804704fa1bfc13f86b900960274138873d01ee0fd43a6801501a21034096874f08da039c1ac80fb01fa02a40a7815d0dba00a44f587570afa009421582db014e0aec03d8314808f00043ac80070e82014c07980010eb2001c3a08271009e00c41a680470e9e030444f404780021d64003874104e21cf40188129008d013e0008759000e1d0413e80010eb2001c3a0804f00a709fc35c404f90fa013c3a7840d0e9a006c513404f80021d64003874104e203cc37f887d009e1cf4018834d07be04a41a38151017e023c3ab873f0afa10aa027c87d00021d64003874104e21cf401880b901461ae43a7810b008f09f437f403180021d643a38031008e106420881270d721d343a7846d009e1cf429e80e712621d5c31a85f3118213aa027c0010eb2001c2d4403f850209d401f40478e8e108c0184001800221f44c380ae805f08dc0e0806505bd000600086b9015e106c05a4001809e1d04062874f0a8e0fd4079809f002e00b4141874d015e005420c80ad02d21d1c262833f009600bc000805c805f160c023861b0aae181c3c2816480031d042c18169005a005c3a680ad098a0cfc02580d300a6149c28c87430d0e000401780a10a7100be3a082330aae15543c2825f122a00bc0cb875280a714bc4ee83b1004e276c192400180960cfc26281690b06005c07081bd095a194432785d70b5619140f2800106aa043c0c6805281c305b407081c11061034e3a180d30a162622070c0e10b120006072815f046e0002069c04b067e13140b485830abe00ec4508157047218042db8915122618540c880470001031620684130e9a005c35c404f815e013c20680b4809f09c439e827f0d7209f437f874f018a106402780ac818b02bc05ac53d0e9902be2a58756813f09f405e8740806322b43a34029815e027c014845f003615342a78835083200c2057c021059a09dc4fd40298052027e02d879a805300a4166802080530d3404f845f05160354014409f869a027c014c45f003600a42b3409f88be006c2b3854d0a9e027c2868012813f031406985430c7500f6205803c8137056c057403d81c603ac01e83ec80c710640b5403d829a050a01dc03b013600f201dc0630e3e027c39780630e3e00ec05a873102221c94003873b023e02b4094826f0e41044608880638136018a05ac09b0e72103443e853b0e6902b604e80b4813702b404d811184ee1c7a04dc01b0135042e0e883df069a04a40748015024103b600a8548815b0064392403b8d6e09ec38f803b0a8a1cba01ec53d0e7100ee35b803b09b21cd413d85430e3d00ee20d8548807300ec01e803902a600aa048c13b024901ee0988115003901ce0bb882080db01cc13d86d701ea056c37d810500d901ce0b4827b0dad01b600a89c100f501ae02c8127023900de16e80bb107e19fa011c3b5006e01cc3fc802309b20292011c0730ff2174c3e78091100201b43cd802300d61cbc13c827b0e221b2c11c81c302ae019641d80648123006c01b40738236008c036879b0122200c01b806b0e5e039c01684d90a9203b40e1816910c61e0c039880102ae04442fe409184a2042a011c023023501b61288112804703cc01b805b0f3603d4011855500d9008e0658037015a024424e852f071e008a01bc05b0f36001c40187fd0a9600da048c0910aaa154c30c412582560fb2035c25100d6200c085c007024901ae128812500d61e0c137876905ba152c400829b04f21c444e1810b10fa09ec46e86cb107a03b42fe884c80d70944035812582261e6a035c557000e200a02dc27d0e2209c43b4805b038609fc365806b100604cc0a283f5024a10443fc846d01ce2552092c1450a8e09f438881130f9e) (ReplayFast.packedGroup 6 0xac002800f0ede1dac060804e801f00e40088035005e00ac13b80250332003c00280010386022c2e6883d007a21ac4068551019900f613b80b304e20014176889e807300bc015803784ee0142008c02f005609dc01280ef006a00ac13b8025106a0f7c13b802504e200142a18010806b02ac018c05b04ee0342016c02b000200b40128277006100be002800109ca09f401080ed01e900b601c802b800a13640528019004209c413e80230192004c00d8277002a009e03f871a804703b40354019800a00040b780f4802700140008012801f001400786d500021b5c0038021002f09dc00ac53f0049004e09380928013063c0ae82b3016d0016000800509b209fc1118548800b09fc00080b504f60192000c005001209ec00040098a8a0022006c0a302290026002801300120084006841b04ea09ec43e854901ee000425f80b3002a00f43b787d50aae029c05d8019100e154c00b40198bde169c0e18332802f106c020805712c60f641ca89e0802b001413d805c801b00141408023113e0034053800900421c4400987cf000a21f401f827508261da43fc82dd093500362a88014800b152c002800d002b229402a400d8012008400b80050d960024010854b0a7a0032002c013003201341a38103000a000400c854b009a005400f4005803201342ab80a70a96004c0028009004209e400180ad052e014c03f82390b0600dc3b186bb0ebe1dac0238407098a05a40ab802f067e16dc48a86010316064430a804902d90066137854b0002006400fc53f0da900661398009004200040298557014e152c00c853f0012008405685430472063c0028169128e004c3ec8819080e012c262887d122a07a420685cd0baa202c31585ab067e0d5c24183a8803309cc00480210002014c056854b0026001400c887d09b2034c1fa840d0a7e1f64405804b003e25e42d985b90c96168c47f401f8aa60f1c05480b1075e0f6c2aa89c8803300b40004015801200842a58013017a014c01a807e802706740048021119a152c00688a50a7a0152006c6d5002e2002002c01d000a000402180150a8e0014004802b03a20184141801f001a009c00080210aa615542bc8543002627742848018803f027407b80590211003600280010a96003443e8082801b002401080610aa61554009811700d2001401581d10506151c00a80190a12127429c849f0a5e0e5411480db0aee00341368141003d01a6002805c80c3001400080b9008721f4016c54b010500ae0048021005a0014000802b00c2150c02140618d961ad400a8958805700140154043850202e443e8716807b13642728716800b051c002827b04f209bc09080090042014c0568015009a21f429d8010800b152c13d82790012008438d86d5002e008c0568015016609bc43e800500fd002613b8008803b049c45640098002152c004801d0002152c46688a480571514000401d8a7e1f62004c0090085004640381190da100262a1801d005613640048509066a14e2004c5430056136413e825100c2149c2aa89e9007a0024008807101a61272030c27d003a150c01584d904a214c427d80d3007b15544f48009002201a403884a0803b09f413f82710a860d34187801d06221554030803d146a020426c8553069a01bc2bd852d093a2724452406f88f601b629f807e807b00f438b40618206032c4f2834680bb150c000404f8a82016a021c277000100f63b786d10252201c0268898807309444c440358a7e0002015c277000214fc2a588188027004c078400384ee008400381770006008c00b812a803302843fe400b8856029a001c1010006001c00c8821001603e405380e50df6225c02184410b06001c13c871d0a76206c070805c8017001c001801910420c04005840d101a09ec36b82790e3a09bc3ba84190fb604a41a3806d0086160c03e80a7011e00c2005c003000e09bc3ba82790e3a010c00c88210b060c04005802b01e6044437d84410ab6029c02e80318a7602d2015c00b085e01e2005c003000e09bc3ba8019008600c4053800b006a00e42ac802a8017021c001800704f61b5c07080f30016031c0274031800e000c00c8821053609e438e827b0dae010c2c1806d060201f4071880d109a17f4300883d049a02ec01e87db12f202a412e8113142d000e07d85550aa6000c030825900610186070806e8063010c2a585550006039401882930aae02b413780988063258c2068153072a0f62001c557014e154c07d827b0aaa152c0568301008600c40898279023609bc12e80eb00a60214008893b081a106403f829b013211740308137026a04fc0aa8075012e000a018c557014e09ec056804301ae031c06a808513d209e4137810f00a601344668091053200c207dc27b0aaa03ec2a989e901e3004400480848133029c13d88cd04f2014c018c0990062160c03f4031812200c43bd89a6813317f441e80bb135101fe3b9807f0da90246374812f0d650216005866280fb0a6c03e4043820e15a40bb810104f6010c36a8107024a008c137877304f2014c00a80f71216233403fc80b02521f62021c10713320494011801501ee040413d826f020e09e40928023002a03f4021807f136a152203fc29b00a6152416e80bb0bd617bc2fb85a7050e0a2403f887d0ad222b409486970dd21f5408681e303de08f411b84ef0109))) (q (ReplayFast.packedGroup 4 0x14fc405400d8062011413e800500ce0d1c00580df09b2004413b8271001e11b400b807f011e03fc0678123014e003428c811d05de025433b8574801700c4008827d04e2003c00280010026019c022834700321acc36f86fb01221bc405f86f9011e15f400540198062004c0028067002209dc0128271001e006435d87630a7e002401d8772803300c40098045000a019c0088277004a09c40078019003a006c3e88009007601b200ec013003200c4022827d00ce0d1c26c801104ee0094138800f000203a407f83f5001a002406287da803300c4022800500ce0d1c0088277004a09c400780010dae006405f801e80331b3436281c3006603342a8806c802700c400c88cd0025006e073807711122532009c031000a09c40088277004a003c00986bb0ec614fc0048773021615344db4013806200141388013002209dc012800f000201ec368881b100e1f54058853f07fa012c08f84eb1031006613b82050049004e2e980c0802309f4008801700361c6a008c27d006d003e00e802f0022004c26c8271004602940078003004a001400d853f004d004e0078003113e004400780890006027a008c00f000600940008021000e0064467400f800200b40078021000e01ca007c02f006a003c27180130ba60322007c277004a00ac41a801104e2) (q (ReplayFast.packedGroup 3 0x9bc3ba8003055a1f1c220858302ae17fc334856109f202d400987db00c6096c02f40138b060ab40ab8601122609342fe883d0c0a08e40b484070096058404d85b702ce058c17181e103160562006c00f001600840008005000e1b5c0b480f502ee20842c1800d016a004c13c800304de035438e8239055e1dd403181570fb61814203804b0c8a16dc05780dd101a10344b1808d07dd004e000800b0042001c008c177002a2082006c00b00420004003817701b1002e13b80250062002c00683c7060200a4041400d84e209dc012800b0062037c4d580310016037c13b8025000228140188045001a09dc012800b01be) (ReplayFast.packedGroup 2 0x2c01080070002000c38e82790021000e000800b0042001c00686fb001e001436b816900060094154800900261f6c05b8189032a045405a4013800a002c000810500410026000800b0042001c00686fb000a1b5c0018025001e03d400480c2800700040058021000e003437d800f000a1b5c07a8073000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724058 : (runProg 6 (evenMask 217) (s1724058,get4 s1724058 0) p1724058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h92 h120 h122 h123 h124 h125 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724058 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4138,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1087,Z2234,Z3616⟩,⟨(R u71 (R Z333 u69 69) 71),(R u124 (R u92 Z1440 92) 124),Z2435,Z3899⟩,⟨(R u92 Z575 92),Z1606,Z2784,Z3982⟩,⟨(R u65 Z840 65),(R u101 Z1898 101),Z3274,Z4055⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4167,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u7 Z1145 7),(R u124 Z2268 124),Z3689⟩,⟨(R u1 Z398 1),Z1507,(R (R Z2591 u113 113) u122 122),Z3923⟩,⟨Z652,Z1726,(R Z2829 u56 56),Z4000⟩,⟨Z897,(R u37 (R u7 Z1962 7) 37),Z3384,Z4073⟩⟩,⟨⟨Z155,Z1210,Z2345,Z3760⟩,⟨Z470,Z1532,Z2650,Z3946⟩,⟨(R u71 Z736 71),Z1788,(R u58 (R u57 Z2954 57) 58),Z4019⟩,⟨Z924,(R u120 Z2054 120),Z3445,Z4094⟩⟩,⟨⟨Z293,Z1358,Z2375,Z3854⟩,⟨Z497,Z1557,(R u124 Z2688 124),Z3964⟩,⟨Z773,Z1868,(R Z3182 u61 61),Z4037⟩,⟨(R Z991 u28 28),(R (R Z2191 u41 41) u59 59),Z3564,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4142,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1114,Z2250,Z3620⟩,⟨(R u7 Z344 7),(R (R Z1470 u25 25) u61 61),Z2461,Z3904⟩,⟨Z594,(R Z1629 u28 28),(R u120 Z2791 120),Z3986⟩,⟨Z864,(R u37 Z1906 37),Z3322,Z4059⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1165 71),(R u37 Z2291 37),Z3708⟩,⟨Z440,Z1512,Z2601,Z3928⟩,⟨Z688,Z1749,(R u120 Z2837 120),Z4004⟩,⟨Z906,(R u101 (R u71 Z1988 71) 101),Z3390,Z4079⟩⟩,⟨⟨Z160,(R u120 Z1223 120),Z2361,Z3764⟩,⟨Z479,Z1539,(R (R Z2668 u56 56) u60 60),Z3950⟩,⟨(R u71 Z745 71),Z1814,(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),Z4023⟩,⟨Z940,Z2135,Z3458,Z4102⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z1366 u28 28) u59 59),Z2383,Z3874⟩,⟨Z509,Z1563,(R u124 Z2693 124),Z3968⟩,⟨Z777,(R u37 Z1874 37),Z3211,Z4041⟩,⟨(R Z996 u28 28),Z2201,Z3572,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1126,(R u124 Z2257 124),Z3652⟩,⟨(R u71 Z365 71),(R Z1494 u89 89),(R Z2485 u128 128),Z3909⟩,⟨Z609,(R u92 Z1643 92),(R u120 Z2795 120),Z3990⟩,⟨Z876,(R u101 Z1933 101),Z3335,Z4065⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1174 71),(R u101 Z2311 101),Z3721⟩,⟨Z452,Z1516,(R (R Z2618 u49 49) u59 59),Z3938⟩,⟨Z701,Z1755,(R (R u120 Z2907 120) u128 128),Z4009⟩,⟨Z910,Z2011,Z3424,Z4086⟩⟩,⟨⟨Z188,Z1288,Z2367,Z3792⟩,⟨Z483,Z1544,(R u124 (R u120 Z2678 120) 124),Z3954⟩,⟨Z759,Z1831,(R u125 (R u121 Z3138 121) 125),Z4027⟩,⟨Z970,Z2158,Z3510,Z4106⟩⟩,⟨⟨(R u71 Z319 71),(R u124 (R u92 Z1427 92) 124),Z2392,Z3882⟩,⟨Z540,Z1569,(R u101 Z2729 101),Z3972⟩,⟨Z805,(R u37 Z1885 37),(R (R Z3234 u59 59) u61 61),Z4045⟩,⟨Z1025,(R (R Z2220 u105 105) u123 123),Z3578,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4156,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u7 Z1132 7),(R u124 Z2263 124),Z3658⟩,⟨(R u71 Z369 71),Z1503,Z2580,Z3916⟩,⟨Z632,(R u37 (R u1 Z1672 1) 37),Z2806,Z3994⟩,⟨Z882,(R u101 Z1938 101),Z3341,Z4069⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1193,Z2332,Z3753⟩,⟨Z456,Z1528,(R (R Z2642 u113 113) u123 123),Z3942⟩,⟨(R u7 Z716 7),Z1761,(R (R u120 Z2911 120) u128 128),Z4015⟩,⟨Z917,(R Z2034 u56 56),Z3436,Z4090⟩⟩,⟨⟨Z264,(R u92 Z1326 92),Z2371,Z3823⟩,⟨Z487,Z1550,(R u124 (R u120 Z2684 120) 124),Z3960⟩,⟨Z769,Z1844,(R u125 (R u121 Z3149 121) 125),Z4033⟩,⟨Z976,(R (R Z2167 u105 105) u122 122),Z3519,Z4112⟩⟩,⟨⟨(R u71 Z327 71),(R u124 (R u92 Z1435 92) 124),Z2420,Z3895⟩,⟨(R Z569 u28 28),Z1597,Z2771,Z3978⟩,⟨Z811,(R u101 Z1891 101),(R u125 Z3252 125),Z4051⟩,⟨Z1054,Z2227,Z3596,Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4139,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1102,Z2236,Z3617⟩,⟨(R u7 Z339 7),(R u92 Z1441 92),Z2443,Z3900⟩,⟨(R u92 Z584 92),Z1626,Z2786,Z3983⟩,⟨(R u65 Z843 65),(R u101 Z1899 101),Z3280,Z4056⟩⟩,⟨⟨(R u65 Z66 65),(R u7 Z1148 7),(R u124 Z2269 124),Z3690⟩,⟨(R u65 Z415 65),Z1508,(R (R Z2592 u113 113) u122 122),Z3924⟩,⟨Z659,Z1727,(R Z2830 u56 56),Z4001⟩,⟨Z899,(R u37 (R u7 Z1971 7) 37),Z3385,Z4074⟩⟩,⟨⟨Z156,(R u120 Z1212 120),Z2356,Z3761⟩,⟨Z472,Z1533,Z2651,Z3947⟩,⟨(R u71 Z739 71),Z1791,(R u58 (R u57 Z2955 57) 58),Z4020⟩,⟨Z926,(R u120 Z2056 120),Z3446,Z4099⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1363 u25 25) u28 28) u59 59),Z2377,Z3861⟩,⟨Z499,Z1558,(R u124 (R u120 Z2690 120) 124),Z3965⟩,⟨Z774,Z1869,(R u125 Z3193 125),Z4038⟩,⟨(R Z992 u28 28),(R (R Z2193 u41 41) u59 59),Z3568,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4145,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1118,Z2251,Z3635⟩,⟨Z360,(R (R Z1473 u25 25) u61 61),Z2479,Z3905⟩,⟨Z599,(R Z1631 u28 28),(R u120 Z2792 120),Z3987⟩,⟨Z865,(R u37 Z1907 37),Z3327,Z4060⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1167 71),(R (R Z2299 u41 41) u61 61),Z3716⟩,⟨Z443,Z1513,Z2613,Z3930⟩,⟨Z689,Z1750,Z2858,Z4005⟩,⟨Z907,(R u101 (R u71 Z1997 71) 101),Z3395,Z4080⟩⟩,⟨⟨Z161,(R u120 Z1224 120),Z2362,Z3784⟩,⟨Z480,Z1541,(R u120 Z2674 120),Z3951⟩,⟨(R u71 Z746 71),Z1817,(R u125 (R u121 Z3132 121) 125),Z4024⟩,⟨Z958,(R u58 Z2136 58),Z3506,Z4103⟩⟩,⟨⟨(R u7 Z315 7),(R u92 Z1375 92),Z2385,Z3875⟩,⟨Z519,Z1564,Z2700,Z3969⟩,⟨Z778,(R u37 Z1879 37),Z3219,Z4042⟩,⟨(R u92 Z998 92),Z2205,Z3574,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4151,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1127,(R u124 Z2259 124),Z3653⟩,⟨(R u71 Z366 71),Z1500,(R Z2486 u128 128),Z3910⟩,⟨(R Z621 u5 5),(R u92 Z1644 92),Z2796,Z3991⟩,⟨Z877,(R u101 Z1934 101),Z3337,Z4066⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1182,(R u125 (R u101 Z2316 101) 125),Z3722⟩,⟨Z453,Z1517,(R Z2619 u59 59),Z3939⟩,⟨Z702,Z1756,(R u120 Z2908 120),Z4010⟩,⟨Z911,Z2022,Z3432,Z4087⟩⟩,⟨⟨Z190,Z1305,Z2368,Z3794⟩,⟨Z484,Z1545,(R u120 Z2679 120),Z3955⟩,⟨Z761,Z1840,(R u125 (R u121 Z3142 121) 125),Z4028⟩,⟨Z971,Z2161,Z3512,Z4107⟩⟩,⟨⟨(R u71 Z320 71),(R u124 (R u92 Z1429 92) 124),Z2408,Z3883⟩,⟨Z546,Z1581,(R u125 (R u101 Z2734 101) 125),Z3973⟩,⟨Z807,(R u37 (R Z1888 u5 5) 37),(R Z3236 u59 59),Z4048⟩,⟨Z1028,(R Z2221 u123 123),Z3579,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4157,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1135 7),(R u124 Z2265 124),Z3660⟩,⟨(R u71 Z370 71),Z1504,Z2583,Z3917⟩,⟨Z635,(R u101 (R u65 Z1692 65) 101),Z2817,Z3997⟩,⟨Z891,(R u101 Z1939 101),Z3359,Z4070⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1194,Z2340,Z3756⟩,⟨Z465,Z1529,(R (R Z2644 u113 113) u123 123),Z3943⟩,⟨(R u7 Z719 7),Z1763,(R u58 (R u57 Z2951 57) 58),Z4016⟩,⟨Z919,(R u120 Z2049 120),Z3437,Z4091⟩⟩,⟨⟨(R Z270 u5 5),(R u92 Z1328 92),Z2372,Z3824⟩,⟨Z490,Z1553,(R u120 Z2685 120),Z3961⟩,⟨Z770,Z1847,(R u125 (R u121 Z3150 121) 125),Z4034⟩,⟨Z977,(R (R Z2168 u105 105) u122 122),Z3524,Z4113⟩⟩,⟨⟨(R u71 Z328 71),(R u124 (R u92 Z1436 92) 124),Z2427,Z3896⟩,⟨(R Z570 u28 28),Z1598,(R u120 Z2780 120),Z3979⟩,⟨(R u1 Z814 1),(R u101 Z1892 101),(R (R Z3262 u123 123) u128 128),Z4052⟩,⟨Z1058,Z2228,Z3613,Z4133⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4140,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1106,Z2238,Z3618⟩,⟨(R u7 Z340 7),Z1447,Z2458,Z3902⟩,⟨(R u92 Z588 92),(R Z1627 u28 28),Z2788,Z3984⟩,⟨(R u65 Z849 65),(R u101 (R Z1904 u69 69) 101),Z3319,Z4057⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1161 71),Z2271,Z3696⟩,⟨(R u65 Z424 65),Z1509,(R Z2593 u122 122),Z3926⟩,⟨Z675,Z1735,(R u120 Z2833 120),Z4002⟩,⟨Z903,(R u37 (R u7 Z1973 7) 37),Z3386,Z4077⟩⟩,⟨⟨Z158,(R u120 Z1217 120),Z2358,Z3762⟩,⟨Z473,Z1534,Z2657,Z3948⟩,⟨(R u71 Z740 71),Z1799,(R u58 (R u57 Z2956 57) 58),Z4021⟩,⟨Z932,Z2059,Z3449,Z4100⟩⟩,⟨⟨(R u7 Z303 7),(R (R (R Z1364 u25 25) u28 28) u59 59),Z2379,Z3866⟩,⟨Z500,Z1560,(R u124 (R u120 Z2691 120) 124),Z3966⟩,⟨Z775,Z1870,Z3204,Z4039⟩,⟨(R Z994 u28 28),(R (R Z2194 u41 41) u59 59),Z3569,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4146,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1123,(R u124 Z2252 124),Z3641⟩,⟨(R u71 Z361 71),(R u125 Z1483 125),(R Z2482 u128 128),Z3906⟩,⟨Z602,(R Z1632 u28 28),(R u120 Z2793 120),Z3988⟩,⟨Z868,(R u37 Z1912 37),Z3328,Z4063⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1171 71),(R u101 Z2304 101),Z3718⟩,⟨Z444,Z1514,(R (R Z2615 u49 49) u59 59),Z3935⟩,⟨Z690,Z1752,(R u120 Z2889 120),Z4007⟩,⟨Z908,(R u101 (R u71 Z1999 71) 101),Z3397,Z4081⟩⟩,⟨⟨Z164,(R u120 Z1228 120),Z2365,Z3789⟩,⟨Z481,Z1542,(R u124 Z2675 124),Z3952⟩,⟨(R u71 Z749 71),Z1818,(R u125 (R u121 Z3136 121) 125),Z4025⟩,⟨Z964,(R Z2139 u41 41),Z3508,Z4104⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z1393 u89 89) u123 123),Z2388,Z3880⟩,⟨Z523,Z1565,(R u37 Z2703 37),Z3970⟩,⟨Z788,(R u37 Z1880 37),(R (R Z3232 u59 59) u61 61),Z4043⟩,⟨(R u92 Z1010 92),(R (R Z2217 u105 105) u123 123),Z3575,Z4122⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4152,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1128,(R u124 Z2261 124),Z3654⟩,⟨(R u71 Z367 71),Z1501,(R Z2487 u128 128),Z3914⟩,⟨Z628,(R Z1656 u128 128),Z2798,Z3992⟩,⟨Z879,(R u101 Z1936 101),Z3338,Z4067⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1183,Z2329,Z3724⟩,⟨Z454,Z1518,Z2630,Z3940⟩,⟨Z703,Z1758,(R (R u120 Z2909 120) u128 128),Z4011⟩,⟨Z913,Z2026,Z3433,Z4088⟩⟩,⟨⟨Z247,(R (R Z1309 u25 25) u28 28),Z2369,Z3820⟩,⟨Z485,Z1546,(R u124 Z2681 124),Z3958⟩,⟨Z764,Z1842,(R u125 (R u121 Z3143 121) 125),Z4029⟩,⟨Z973,(R (R Z2164 u105 105) u122 122),Z3514,Z4108⟩⟩,⟨⟨(R u71 Z321 71),(R u124 (R u92 Z1430 92) 124),Z2409,Z3885⟩,⟨Z548,Z1582,(R u125 (R u101 Z2740 101) 125),Z3974⟩,⟨Z809,(R u101 Z1889 101),(R (R Z3237 u59 59) u61 61),Z4049⟩,⟨Z1032,Z2223,Z3589,Z4130⟩⟩⟩,⟨⟨⟨⟨Z61,Z4160,Z61,Z61⟩,(R u7 Z1137 7),(R u124 Z2266 124),Z3663⟩,⟨(R u1 Z389 1),Z1505,(R (R Z2588 u113 113) u122 122),Z3920⟩,⟨(R Z649 u69 69),(R u101 (R u65 Z1698 65) 101),Z2821,Z3998⟩,⟨Z894,(R u101 Z1940 101),Z3373,Z4071⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1199,Z2342,Z3758⟩,⟨Z467,Z1530,(R (R Z2646 u113 113) u123 123),Z3944⟩,⟨(R u7 Z720 7),Z1765,(R u58 (R u57 Z2952 57) 58),Z4017⟩,⟨Z921,(R u120 Z2051 120),Z3439,Z4092⟩⟩,⟨⟨Z287,(R (R Z1339 u89 89) u122 122),Z2373,Z3825⟩,⟨Z493,Z1554,(R u120 Z2686 120),Z3962⟩,⟨Z771,Z1849,(R u125 Z3155 125),Z4035⟩,⟨Z982,(R Z2169 u122 122),Z3528,Z4114⟩⟩,⟨⟨(R u71 Z331 71),(R u124 (R u92 Z1438 92) 124),Z2432,Z3897⟩,⟨(R Z571 u28 28),Z1600,(R u120 Z2781 120),Z3980⟩,⟨(R u1 Z817 1),(R u101 Z1895 101),Z3267,Z4053⟩,⟨(R Z1075 u69 69),Z2230,Z3614,Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4141,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1113,Z2241,Z3619⟩,⟨(R u7 Z341 7),(R (R Z1469 u25 25) u61 61),Z2460,Z3903⟩,⟨(R u92 Z589 92),(R Z1628 u28 28),(R u120 Z2790 120),Z3985⟩,⟨(R (R Z859 u89 89) u113 113),Z1905,Z3321,Z4058⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1163 71),Z2276,Z3707⟩,⟨(R (R Z436 u89 89) u105 105),Z1511,Z2594,Z3927⟩,⟨Z678,Z1737,(R u120 Z2834 120),Z4003⟩,⟨Z905,(R u37 (R u7 Z1974 7) 37),Z3388,Z4078⟩⟩,⟨⟨Z159,Z1222,Z2359,Z3763⟩,⟨Z476,Z1536,Z2663,Z3949⟩,⟨(R u71 Z742 71),Z1813,(R u124 (R u92 Z3098 92) 124),Z4022⟩,⟨Z935,Z2117,Z3452,Z4101⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z1365 u25 25) u28 28) u59 59),Z2382,Z3868⟩,⟨Z503,Z1562,(R u120 Z2692 120),Z3967⟩,⟨Z776,(R u37 Z1873 37),(R (R Z3210 u122 122) u128 128),Z4040⟩,⟨(R Z995 u28 28),(R Z2195 u59 59),Z3570,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1125,(R u124 Z2255 124),Z3651⟩,⟨(R u71 Z362 71),(R u125 Z1493 125),(R Z2484 u128 128),Z3908⟩,⟨Z605,(R u92 Z1637 92),(R u120 Z2794 120),Z3989⟩,⟨Z875,(R u101 Z1932 101),Z3333,Z4064⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1172 71),(R u125 (R u101 Z2310 101) 125),Z3719⟩,⟨Z451,Z1515,(R (R Z2616 u49 49) u59 59),Z3936⟩,⟨Z700,Z1753,(R (R u120 Z2906 120) u128 128),Z4008⟩,⟨Z909,(R u101 (R u71 Z2000 71) 101),Z3415,Z4085⟩⟩,⟨⟨Z185,Z1229,Z2366,Z3791⟩,⟨Z482,Z1543,Z2677,Z3953⟩,⟨Z758,Z1830,(R u125 (R u121 Z3137 121) 125),Z4026⟩,⟨Z966,Z2156,Z3509,Z4105⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u124 (R u92 Z1424 92) 124),Z2389,Z3881⟩,⟨Z538,Z1566,(R u37 Z2716 37),Z3971⟩,⟨Z799,(R u37 Z1883 37),(R (R Z3233 u59 59) u61 61),Z4044⟩,⟨Z1023,(R (R Z2219 u105 105) u123 123),Z3577,Z4123⟩⟩⟩,⟨⟨⟨⟨Z35,Z4153,Z35,Z35⟩,Z1129,Z2262,Z3656⟩,⟨(R u71 Z368 71),Z1502,Z2541,Z3915⟩,⟨Z631,(R u37 (R u1 Z1666 1) 37),Z2799,Z3993⟩,⟨Z880,(R u101 Z1937 101),Z3339,Z4068⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1187,Z2330,Z3733⟩,⟨Z455,Z1519,(R (R Z2641 u113 113) u123 123),Z3941⟩,⟨Z704,Z1760,(R (R u120 Z2910 120) u128 128),Z4012⟩,⟨Z914,Z2029,Z3434,Z4089⟩⟩,⟨⟨Z261,(R u92 Z1325 92),Z2370,Z3822⟩,⟨Z486,Z1547,(R u124 Z2682 124),Z3959⟩,⟨Z768,Z1843,(R u125 (R u121 Z3144 121) 125),Z4032⟩,⟨Z974,(R (R Z2166 u105 105) u122 122),Z3515,Z4109⟩⟩,⟨⟨(R u71 Z322 71),(R u124 (R u92 Z1433 92) 124),Z2414,Z3886⟩,⟨Z555,Z1591,Z2753,Z3975⟩,⟨Z810,(R u101 Z1890 101),(R u125 Z3251 125),Z4050⟩,⟨(R Z1046 u5 5),Z2224,Z3591,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4161,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1139 7),Z2267,Z3670⟩,⟨(R u1 Z392 1),Z1506,(R (R Z2589 u113 113) u122 122),Z3922⟩,⟨(R Z651 u69 69),Z1712,Z2824,Z3999⟩,⟨Z895,(R u101 Z1941 101),Z3382,Z4072⟩⟩,⟨⟨Z141,(R Z1205 u56 56),Z2343,Z3759⟩,⟨Z469,Z1531,Z2647,Z3945⟩,⟨(R u71 Z733 71),Z1773,(R u58 (R u57 Z2953 57) 58),Z4018⟩,⟨Z922,(R u120 Z2053 120),Z3443,Z4093⟩⟩,⟨⟨Z290,Z1341,Z2374,Z3830⟩,⟨Z496,Z1555,(R u124 Z2687 124),Z3963⟩,⟨Z772,Z1865,Z3158,Z4036⟩,⟨Z989,Z2170,Z3550,Z4115⟩⟩,⟨⟨(R u71 Z332 71),(R u124 (R u92 Z1439 92) 124),Z2434,Z3898⟩,⟨(R Z572 u28 28),Z1603,(R u120 Z2783 120),Z3981⟩,⟨(R u1 Z823 1),(R u101 Z1896 101),Z3268,Z4054⟩,⟨Z1076,Z2232,Z3615,Z4135⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724058 ok1724058)
