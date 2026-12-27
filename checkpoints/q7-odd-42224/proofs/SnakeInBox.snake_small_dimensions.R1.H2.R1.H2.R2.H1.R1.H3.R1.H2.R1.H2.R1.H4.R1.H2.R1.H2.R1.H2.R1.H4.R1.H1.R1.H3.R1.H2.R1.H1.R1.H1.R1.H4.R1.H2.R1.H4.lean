import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2226918 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 116558702215196) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226795) (lf 122060287959190) (lf 7986798647)) (node (node (lf 1220629) (lf 13893173320) (lf 1220629) (lf 1220629)) (lf 103366643761306) (lf 123709890928797) (lf 3408153)) (node (lf 103914386137229) (lf 97926090784102505085681668) (lf 1603340847951675428) (lf 3473749)) (node (lf 56627600613411) (lf 647239) (lf 132507057627309) (lf 3473789))) (node (node (node (lf 1630343) (lf 123156577386536) (lf 1630343) (lf 1630343)) (lf 11879686313) (lf 5973385289) (lf 1711436586065690684)) (node (node (lf 84023517438318590189256710) (lf 16107044943) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 2072765) (lf 69825364451415) (lf 3309863)) (node (lf 14966595743) (lf 57729796874309) (lf 7584161895) (lf 3375457)) (node (lf 1384489) (lf 62128917192721) (lf 110621361578709332567638062) (lf 11543830572))) (node (node (node (lf 112161730035853) (lf 138550008840236) (lf 112161730035853) (lf 112161730035853)) (lf 1540260) (lf 1008925627905638600) (lf 140203773386943)) (node (node (lf 88520954912905) (lf 139652339056726) (lf 88520954912905) (lf 88520954912905)) (lf 12819325087) (lf 1843297) (lf 3350935)) (node (lf 15100813471) (lf 647245) (lf 132506789159081) (lf 3539303)) (node (lf 96218878664867) (lf 6107619411) (lf 13577312605488510992464) (lf 15435874311))) (node (node (node (lf 5435957257) (lf 13893058618) (lf 5435957257) (lf 5435957257)) (lf 104465886920854) (lf 51133398294557) (lf 3514795)) (node (lf 119859250970779) (lf 12752224432) (lf 1013431976714764496) (lf 3244363)) (node (lf 11476983971) (lf 6241755205) (lf 62129722712109) (lf 3424627)) (node (lf 130304812884133) (lf 990910679573102740) (lf 1085497268139327664) (lf 13892780056)))) (node (node (node (node (lf 4630618117) (lf 131951865233436) (lf 4630618117) (lf 4630618117)) (lf 16040583343) (lf 53332287348821) (lf 206716105719896)) (node (node (lf 46731190542357) (lf 126457259802696) (lf 46731190542357) (lf 46731190542357)) (lf 68723570860061) (lf 121510330736797) (lf 3195163)) (node (lf 8117414157133615890572) (lf 1630279) (lf 13208400242012188368934) (lf 3408215)) (node (lf 88859811084653856798556166) (lf 1695943) (lf 1080994218401956012) (lf 3383707))) (node (node (node (lf 79791760605864921497911300) (lf 139649252048936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 132503030833297) (lf 6510288921) (lf 16980476124)) (node (node (lf 118209782161559) (lf 17046683727) (lf 118209782161559) (lf 118209782161559)) (lf 16980091053) (lf 123710025195735) (lf 3457325)) (node (lf 14966579351) (lf 99135754527527676485877768) (lf 925801) (lf 3514795)) (node (lf 128104447402149) (lf 123709085556937) (lf 132507192058031) (lf 12483354682))) (node (node (node (lf 647215) (lf 109963377180726) (lf 647215) (lf 647215)) (lf 1499191) (lf 6241869907) (lf 140203706269886)) (node (node (lf 972865490711134344) (lf 139653010145376) (lf 972865490711134344) (lf 972865490711134344)) (lf 17114325175) (lf 12986944728738600517664) (lf 3227973)) (node (lf 15100813469) (lf 12175328519692063703106) (lf 1925227) (lf 3244399)) (node (lf 26941055131685) (lf 48933972369477) (lf 132507192107241) (lf 16912449543))) (node (node (node (lf 11879456909) (lf 131953878499386) (lf 11879456909) (lf 11879456909)) (lf 171527438139416) (lf 53332555702301) (lf 3211529)) (node (lf 15944730714125) (lf 12617908384) (lf 1013431976446263456) (lf 3457357)) (node (lf 24741763391523) (lf 100344827939109294114897932) (lf 8389533805) (lf 3408249)) (node (lf 4228259887) (lf 990910679573102740) (lf 1007699) (lf 126454038577176)))) (node (node (node (node (lf 1105927) (lf 100066832859176) (lf 1105927) (lf 1105927)) (lf 26941055115281) (lf 53332287348809) (lf 8389615675)) (node (node (lf 14295441557) (lf 14227767375) (lf 14295441557) (lf 14295441557)) (lf 12685107357) (lf 9298154428528259072156) (lf 3178785)) (node (lf 2080595991) (lf 127008023060679) (lf 16040911047) (lf 3359067)) (node (lf 100617059377319) (lf 53331750395977) (lf 62129856929895) (lf 3506559))) (node (node (node (lf 110512261243017) (lf 109962706092076) (lf 110512261243017) (lf 110512261243017)) (lf 16174686353) (lf 119311441764505) (lf 2089087)) (node (node (lf 963870386419851398) (lf 126458065109076) (lf 963870386419851398) (lf 963870386419851398)) (lf 34638576148511) (lf 123710025162911) (lf 3178809)) (node (lf 53328528793629) (lf 110514274869385) (lf 860201) (lf 3457381)) (node (lf 792726454291169416) (lf 132506252353737) (lf 140203773452463) (lf 1105999))) (node (node (node (lf 1433745) (lf 117659958689846) (lf 1433745) (lf 1433745)) (lf 4228309015) (lf 14967087323) (lf 3227907)) (node (node (lf 50031738724379) (lf 138554572243056) (lf 50031738724379) (lf 50031738724379)) (lf 140200551866551) (lf 123710025212113) (lf 3260743)) (node (lf 15100813457) (lf 1794255) (lf 16040960235) (lf 3342703)) (node (lf 59927477755949) (lf 48933972254741) (lf 132507191877809) (lf 85772107743256))) (node (node (node (lf 11879587985) (lf 14227767363) (lf 11879587985) (lf 11879587985)) (lf 94902964506261946789871642) (lf 68725718556701) (lf 3244303)) (node (lf 51129237020685) (lf 1613893) (lf 1925283) (lf 3244369)) (node (lf 2751766533) (lf 14832738501) (lf 8389500973) (lf 3506553)) (node (lf 4228243495) (lf 103367511432038939215151126) (lf 1040503) (lf 92369446043676)))) (node (node (node (node (lf 581639) (lf 11274936360) (lf 581639) (lf 581639)) (lf 132503030849709) (lf 5973401625) (lf 8255266875)) (node (node (lf 47830433718291) (lf 15033172047) (lf 47830433718291) (lf 47830433718291)) (lf 16980091067) (lf 53332690034719) (lf 3522851)) (node (lf 6375858207) (lf 44535120453701) (lf 7584161895) (lf 3277151)) (node (lf 127005875298467) (lf 62127843418129) (lf 69826572574767) (lf 10470088732))) (node (node (node (lf 24740957888517) (lf 117659287601196) (lf 24740957888517) (lf 24740957888517)) (lf 3959840803) (lf 123709622493385) (lf 14093884496544902398014)) (node (node (lf 84628054144109948558278664) (lf 123159664394326) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 69823216672815) (lf 140202699579551) (lf 3359035)) (node (lf 10625756950164884619280) (lf 8560226109437932765320) (lf 7047028777) (lf 3408231)) (node (lf 1044931881915941000) (lf 8855378520966094717072) (lf 62129856946281) (lf 14362001415))) (node (node (node (lf 1695903) (lf 138550679928886) (lf 1695903) (lf 1695903)) (lf 104465886920854) (lf 1810525) (lf 3293443)) (node (lf 102815008792731) (lf 12819341489) (lf 123710025113761) (lf 3408201)) (node (lf 10699336765825203077155) (lf 1679437) (lf 16040943787) (lf 3457393)) (node (lf 90673421238059478307651596) (lf 12544182333624451366932) (lf 1085498367919587536) (lf 102264782405656))) (node (node (node (lf 1812111379) (lf 16107044931) (lf 1812111379) (lf 1812111379)) (lf 94905178115550791936065562) (lf 139103053766869) (lf 3522835)) (node (lf 85837127663780156267462668) (lf 4899512325) (lf 195720318353444) (lf 3277139)) (node (lf 11611218085) (lf 14832738445) (lf 132507057873069) (lf 3375485)) (node (lf 11879702695) (lf 122610110881943) (lf 8523800679) (lf 10469531676))))) (node (node (node (node (node (lf 1335431) (lf 117658213859356) (lf 1335431) (lf 1335431)) (lf 16040452267) (lf 118761685827734) (lf 7986667575)) (node (node (lf 15944596496403) (lf 116561655005256) (lf 15944596496403) (lf 15944596496403)) (lf 1548349) (lf 139103322218701) (lf 3473689)) (node (lf 121506572181645) (lf 117111747322053) (lf 1892455) (lf 3490133)) (node (lf 56628540137507) (lf 778319) (lf 139104127393965) (lf 3506557))) (node (node (node (lf 1122313) (lf 126455112319016) (lf 1122313) (lf 1122313)) (lf 132503030833321) (lf 5973385241) (lf 1711436586065559612)) (node (node (lf 84023517546408279781031942) (lf 16107823216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 16980091053) (lf 69825364418591) (lf 3408169)) (node (lf 12819095707) (lf 48933703852041) (lf 62129454243881) (lf 3408225)) (node (lf 2751782949) (lf 101553310987325458780586000) (lf 132507192090855) (lf 12214255623))) (node (node (node (lf 647185) (lf 139649520484396) (lf 647185) (lf 647185)) (lf 1540244) (lf 1008925627771322520) (lf 17114710238)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 17114325179) (lf 53332690018385) (lf 3547567)) (node (lf 10805813401) (lf 745549) (lf 131957033582792) (lf 3359083)) (node (lf 102815948431523) (lf 5839151123) (lf 13577312605488510992432) (lf 15436144742))) (node (node (node (lf 3288604689) (lf 116560715481146) (lf 3288604689) (lf 3288604689)) (lf 450601) (lf 53332555767885) (lf 3522821)) (node (lf 1286173) (lf 12752224416) (lf 8302034753247350751392) (lf 3260747)) (node (lf 1368227) (lf 7315497029) (lf 8389501035) (lf 3506547)) (node (lf 6936768500368374268044) (lf 120960776315028) (lf 1007735) (lf 116558433779736)))) (node (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 1450033) (lf 48934106603593) (lf 8523849851)) (node (node (lf 46731190509573) (lf 131954818023496) (lf 46731190509573) (lf 46731190509573)) (lf 68723570745373) (lf 139103053717661) (lf 3244315)) (node (lf 2214846487) (lf 56630687899719) (lf 13208400238713586106406) (lf 3473751)) (node (lf 96218610196643) (lf 1827023) (lf 1135037413930401964) (lf 3408255))) (node (node (node (lf 92919001391241) (lf 100067101294636) (lf 92919001391241) (lf 92919001391241)) (lf 11879653521) (lf 5973286937) (lf 16980476092)) (node (node (lf 118209782210711) (lf 17047347326) (lf 118209782210711) (lf 118209782210711)) (lf 16980091037) (lf 140202833862875) (lf 3522861)) (node (lf 14966841503) (lf 99135754527527676485861384) (lf 7584161865) (lf 3375461)) (node (lf 97318121824393) (lf 132505178579145) (lf 140203907735727) (lf 1105987))) (node (node (node (lf 9961593105864873607174) (lf 12214460470) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228309043) (lf 6241869851) (lf 140203706269886)) (node (node (lf 972865490711117960) (lf 131956831289446) (lf 972865490711117960) (lf 972865490711117960)) (lf 17114325167) (lf 12986944728738332016672) (lf 3162439)) (node (lf 10805780625) (lf 1695949) (lf 7449976939) (lf 3260783)) (node (lf 24741897609229) (lf 51132995625029) (lf 132507192107217) (lf 16912539772))) (node (node (node (lf 10805715081) (lf 138550948364346) (lf 10805715081) (lf 10805715081)) (lf 1531963) (lf 68725987057693) (lf 3227913)) (node (lf 51129237069837) (lf 565315) (lf 1013430876934635680) (lf 3490125)) (node (lf 2751766563) (lf 14027432133) (lf 7584194605) (lf 3424633)) (node (lf 7449485359) (lf 1761367) (lf 1007667) (lf 131951596797976)))) (node (node (node (node (lf 73735) (lf 102265856147496) (lf 73735) (lf 73735)) (lf 62125695672361) (lf 6510288983) (lf 8523833451)) (node (node (lf 14295474325) (lf 14228774996) (lf 14295474325) (lf 14295474325)) (lf 16980091067) (lf 1826911) (lf 3277089)) (node (lf 6375596059) (lf 963883583378350214) (lf 16040911015) (lf 3490139)) (node (lf 127005338443943) (lf 62127843418185) (lf 69826572574827) (lf 10200743943))) (node (node (node (lf 900803498022609030) (lf 11543371820) (lf 900803498022609030) (lf 900803498022609030)) (lf 8855234388183685070992) (lf 123709622509769) (lf 69827243663423)) (node (node (lf 1253401) (lf 131955623329876) (lf 1253401) (lf 1253401)) (lf 69823216705591) (lf 140202833862815) (lf 3277113)) (node (lf 53328528777241) (lf 128106595131529) (lf 7047028777) (lf 3506533)) (node (lf 1044931881915957412) (lf 123709085524113) (lf 8855513644349823500462) (lf 1695879))) (node (node (node (lf 1302663) (lf 123157516910646) (lf 1302663) (lf 1302663)) (lf 3691307031) (lf 14832853147) (lf 3252619)) (node (node (lf 10404224882845128286226) (lf 139654083887216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 140200551833775) (lf 123710025212065) (lf 3293511)) (node (lf 8264866511433774596240) (lf 1925327) (lf 1941739) (lf 3375473)) (node (lf 59927477723173) (lf 51132995510293) (lf 132507057856721) (lf 92369177608216))) (node (node (node (lf 14027071633) (lf 14362001475) (lf 14027071633) (lf 14027071633)) (lf 94905178124558541550665770) (lf 68725718491165) (lf 3260687)) (node (lf 51131384569877) (lf 46734412161093) (lf 15705358498) (lf 3260753)) (node (lf 3020201989) (lf 15906480325) (lf 7315497005) (lf 3539321)) (node (lf 7449468967) (lf 103367511405016791359471638) (lf 974951) (lf 94568469331996)))) (node (node (node (node (lf 1122439) (lf 13892911144) (lf 1122439) (lf 1122439)) (lf 11879702697) (lf 53332287332425) (lf 8255135803)) (node (node (lf 47832447000599) (lf 15034081376) (lf 47832447000599) (lf 47832447000599)) (lf 103916399599773) (lf 69825498701911) (lf 3162407)) (node (lf 10805829787) (lf 48933166964805) (lf 860263) (lf 3293535)) (node (lf 127005875364007) (lf 62128917192777) (lf 69826438324327) (lf 11274616839))) (node (node (node (lf 42334217805837) (lf 123156845821996) (lf 42334217805837) (lf 42334217805837)) (lf 3959840787) (lf 123709622493337) (lf 14093884496544365527102)) (node (node (lf 88520954929301) (lf 126458199326806) (lf 88520954929301) (lf 88520954929301)) (lf 69823216672799) (lf 8265145767599913156766) (lf 3391803)) (node (lf 10805829789) (lf 8560262138234951729288) (lf 132506789404873) (lf 3424615)) (node (lf 32438747504683) (lf 5839167571) (lf 62129856946257) (lf 14362402902))) (node (node (node (lf 927837191354318982) (lf 139650191573046) (lf 927837191354318982) (lf 927837191354318982)) (lf 12752183462) (lf 53332555817045) (lf 3326211)) (node (lf 120409073885339) (lf 12819341473) (lf 123709890961617) (lf 3424585)) (node (lf 11208532131) (lf 5436448837) (lf 1925291) (lf 3482023)) (node (lf 90673421238057828838834188) (lf 12544200349672429617172) (lf 1085498367919587504) (lf 10201096216))) (node (node (node (lf 5570207763) (lf 16912449603) (lf 5570207763) (lf 5570207763)) (lf 855787295844155546) (lf 139103053766813) (lf 3162391)) (node (lf 85837127663781805736230924) (lf 5704884293) (lf 1603340847951675428) (lf 3375445)) (node (lf 94569275629730) (lf 15906480269) (lf 139104127639725) (lf 3391869)) (node (lf 12819243183) (lf 122609976533143) (lf 8523800663) (lf 109961632350236))))) (node (node (node (node (node (lf 1327238) (lf 123155772080156) (lf 1327238) (lf 1327238)) (lf 12819226791) (lf 122060220711062) (lf 974953)) (node (node (lf 46731190509587) (lf 117661166649416) (lf 46731190509587) (lf 46731190509587)) (lf 33539064438813) (lf 139103322218653) (lf 3490073)) (node (lf 121508719730837) (lf 13691846853) (lf 61029942616135) (lf 3539285)) (node (lf 56628540203047) (lf 909391) (lf 1135039063399416012) (lf 3539325))) (node (node (node (lf 40133852209157) (lf 131952670539816) (lf 40133852209157) (lf 40133852209157)) (lf 11879686289) (lf 6510288969) (lf 14020088513050138345532)) (node (node (lf 100615985504407) (lf 16912449615) (lf 100615985504407) (lf 100615985504407)) (lf 16980091037) (lf 105784551419033653416149022) (lf 3506473)) (node (lf 14966579355) (lf 99135754527527676485877828) (lf 7047274569) (lf 3440993)) (node (lf 3288670247) (lf 101553901283135817486237712) (lf 140203907735787) (lf 12214919222))) (node (node (node (lf 385055) (lf 102266795671606) (lf 385055) (lf 385055)) (lf 1343636) (lf 1794139) (lf 17114710206)) (node (node (lf 972865490711134356) (lf 131956428636256) (lf 972865490711134356) (lf 972865490711134356)) (lf 12819292335) (lf 53332690018337) (lf 3178821)) (node (lf 123705863938201) (lf 745551) (lf 131957033582760) (lf 3457387)) (node (lf 1053937981860438178) (lf 102157552558725185994768402) (lf 13577312605488242360368) (lf 16107044871))) (node (node (node (lf 5436088337) (lf 123157785346106) (lf 5436088337) (lf 5436088337)) (lf 450585) (lf 68725987057749) (lf 3547567)) (node (lf 18143888236565) (lf 104466222547104) (lf 1013431976714764448) (lf 3342667)) (node (lf 1400995) (lf 5167947789) (lf 7315742765) (lf 3252619)) (node (lf 8707709976289488486564) (lf 118761551593620) (lf 974931) (lf 117657945423896)))) (node (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 26941189365801) (lf 5973401685) (lf 8389615723)) (node (node (lf 10537345173) (lf 138551887888456) (lf 10537345173) (lf 10537345173)) (lf 1548475) (lf 8265136760400524181660) (lf 3277083)) (node (lf 4228128799) (lf 98530627489893313900199942) (lf 108203214782563847118569510) (lf 3490135)) (node (lf 100616656707747) (lf 1958095) (lf 1135039063399170220) (lf 3441023))) (node (node (node (lf 110511187435657) (lf 102266124582956) (lf 110511187435657) (lf 110511187435657)) (lf 16174686377) (lf 123709622509781) (lf 16980345020)) (node (node (lf 819742003801809030) (lf 117661971955796) (lf 819742003801809030) (lf 819742003801809030)) (lf 1564735) (lf 123710025195679) (lf 3359031)) (node (lf 1318945) (lf 114912455614661) (lf 7584161833) (lf 3391845)) (node (lf 97318121808009) (lf 132506252353741) (lf 140203773485287) (lf 13422362631))) (node (node (node (lf 1187975) (lf 13893025846) (lf 1187975) (lf 1187975)) (lf 3691405335) (lf 6107586587) (lf 3162371)) (node (node (lf 32437673631771) (lf 138553901154406) (lf 32437673631771) (lf 32437673631771)) (lf 17114325151) (lf 12986944727638820388896) (lf 3211591)) (node (lf 123705863905425) (lf 1794253) (lf 7449960491) (lf 3285391)) (node (lf 59926403964965) (lf 46734814781461) (lf 132507192107185) (lf 17046683655))) (node (node (node (lf 11879456905) (lf 139650460008506) (lf 11879456905) (lf 11879456905)) (lf 34638710399027) (lf 68725718556749) (lf 3162383)) (node (lf 33537319477269) (lf 581699) (lf 1925351) (lf 3178833)) (node (lf 3020202019) (lf 14832771277) (lf 68727060930605) (lf 3449251)) (node (lf 3154468903) (lf 52232775720983) (lf 679987) (lf 138548666662936)))) (node (node (node (node (lf 188423) (lf 11274838056) (lf 188423) (lf 188423)) (lf 62125695672337) (lf 53332287348761) (lf 8523833435)) (node (node (lf 116558702772373) (lf 14362001487) (lf 116558702772373) (lf 116558702772373)) (lf 12685107373) (lf 53332690034775) (lf 3359011)) (node (lf 4228112407) (lf 1035941177416278150) (lf 1071984270166769830) (lf 3211615)) (node (lf 127005875314855) (lf 62128917192781) (lf 69826572574823) (lf 10201653272))) (node (node (node (lf 900812294115631238) (lf 13892943916) (lf 900812294115631238) (lf 900812294115631238)) (lf 3959873587) (lf 123709622509721) (lf 14093884496544902529118)) (node (node (lf 1677910025) (lf 138552693194836) (lf 1677910025) (lf 1677910025)) (lf 69823216705583) (lf 140202699612375) (lf 3309881)) (node (lf 53328528777233) (lf 8560262142083443769540) (lf 7584161865) (lf 3539301)) (node (lf 1044928033423917192) (lf 132505178546321) (lf 9372022478413690945710) (lf 14227767303))) (node (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (lf 93696104730988573316399126) (lf 14967070875) (lf 3260675)) (node (node (lf 10404368998033204142098) (lf 139654889193596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 140200551833759) (lf 123710025179345) (lf 3342663)) (node (lf 1335331) (lf 1925339) (lf 15906726059) (lf 3408241)) (node (lf 59926403915789) (lf 12544200349672429731908) (lf 132507057856689) (lf 94568200896536))) (node (node (node (lf 14027202705) (lf 15033172035) (lf 14027202705) (lf 14027202705)) (lf 94905178124558541550665754) (lf 123709890978005) (lf 3293455)) (node (lf 85835946946058649289785356) (lf 5167980613) (lf 7315726405) (lf 3342673)) (node (lf 11342749859) (lf 13758931085) (lf 68726792233005) (lf 3187075)) (node (lf 7449600047) (lf 103367511432038939215052822) (lf 974935) (lf 100066027552796)))) (node (node (node (node (lf 1237127) (lf 116559507521576) (lf 1237127) (lf 1237127)) (lf 132503030849705) (lf 6510288981) (lf 2072701)) (node (node (lf 47832447049751) (lf 15435874383) (lf 47832447049751) (lf 47832447049751)) (lf 1548461) (lf 53332690001951) (lf 3211559)) (node (lf 10805829783) (lf 57729259987013) (lf 7047274569) (lf 3318163)) (node (lf 6715398561535624495238) (lf 53331750363153) (lf 69826438291503) (lf 11275395112))) (node (node (node (lf 112711552966797) (lf 126455380754476) (lf 112711552966797) (lf 112711552966797)) (lf 12684927125) (lf 119311307448473) (lf 14093884494345342271550)) (node (node (lf 84122774184073) (lf 131955757547606) (lf 84122774184073) (lf 84122774184073)) (lf 12819325111) (lf 9371954918371161129118) (lf 3440955)) (node (lf 10805829785) (lf 8560262142083443769480) (lf 132506789404841) (lf 3457383)) (node (lf 32438613270563) (lf 6107603027) (lf 62129856913457) (lf 15033171975))) (node (node (node (lf 1187857) (lf 12482797626) (lf 1187857) (lf 1187857)) (lf 12752183446) (lf 53332555816989) (lf 3350935)) (node (lf 102265185861787) (lf 12685025441) (lf 123709890896033) (lf 3490121)) (node (lf 11476967587) (lf 6241787981) (lf 1941613) (lf 3359091)) (node (lf 90673421238059478307602444) (lf 121510599237781) (lf 1085498367919390896) (lf 109961363914776))) (node (node (node (lf 1812127763) (lf 17046683715) (lf 1812127763) (lf 1812127763)) (lf 104466222637226) (lf 123709890928845) (lf 3227927)) (node (lf 121506572230805) (lf 46734412128261) (lf 195720049623076) (lf 3391829)) (node (lf 1368103) (lf 8707854109071898083468) (lf 139104396091597) (lf 3416479)) (node (lf 16040468655) (lf 122060287959238) (lf 8523800631) (lf 10469629980))))) (node (node (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 16040452263) (lf 1777753) (lf 860249)) (node (node (lf 15944596496389) (lf 123158724870216) (lf 15944596496389) (lf 15944596496389)) (lf 68723570860077) (lf 139103053717709) (lf 3522841)) (node (lf 6936696433977169445004) (lf 14228750533) (lf 13208400242012188368966) (lf 3359063)) (node (lf 88858040197222780681601030) (lf 1712335) (lf 1135039063399415980) (lf 3359103))) (node (node (node (lf 40134926082057) (lf 138549740404776) (lf 40134926082057) (lf 40134926082057)) (lf 16174686381) (lf 53332287234073) (lf 1711436585126035516)) (node (node (lf 118208171548823) (lf 16913129596) (lf 118208171548823) (lf 118208171548823)) (lf 12684992669) (lf 105785658223678075989245982) (lf 3522857)) (node (lf 12819095703) (lf 99135754527523827993837576) (lf 7047274537) (lf 3490145)) (node (lf 89464347790445215167578120) (lf 101553901350691461298487312) (lf 140203907735783) (lf 12482723847))) (node (node (node (lf 647199) (lf 12214362166) (lf 647199) (lf 647199)) (lf 12617810068) (lf 6376104027) (lf 17114579134)) (node (node (lf 972861642219094152) (lf 138553498501216) (lf 972861642219094152) (lf 972861642219094152)) (lf 12819292319) (lf 12986944728738600517712) (lf 3195205)) (node (lf 10805813393) (lf 876623) (lf 128108541313192) (lf 3211631)) (node (lf 1417261) (lf 1744981) (lf 13577312604388730732592) (lf 16107233392))) (node (node (node (lf 5436219409) (lf 126456320278586) (lf 5436219409) (lf 5436219409)) (lf 335897) (lf 53332555767837) (lf 3178761)) (node (lf 18143888236557) (lf 12752126112) (lf 1013431976714698912) (lf 3440973)) (node (lf 1351717) (lf 7315628109) (lf 68726792478765) (lf 3375481)) (node (lf 1433647) (lf 120960574849172) (lf 974899) (lf 123155503644696)))) (node (node (node (node (lf 78582687194285503361908741) (lf 94569274638376) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 62125695688749) (lf 48934106603545) (lf 8389615707)) (node (node (lf 117108525703317) (lf 139651399532616) (lf 117108525703317) (lf 117108525703317)) (lf 12685107373) (lf 9298167940976811278492) (lf 3522845)) (node (lf 6375612447) (lf 98531217785703672605851654) (lf 131407277777063) (lf 3539287)) (node (lf 127004935774371) (lf 1712209) (lf 1957999) (lf 3473791))) (node (node (node (lf 110512261177481) (lf 11543273516) (lf 110512261177481) (lf 110512261177481)) (lf 132503030800529) (lf 119311441764553) (lf 139104060407996)) (node (node (lf 963857191877664902) (lf 123159530176596) (lf 963857191877664902) (lf 963857191877664902)) (lf 34638576148527) (lf 140202833862871) (lf 3408183)) (node (lf 18144022470681) (lf 128106595147973) (lf 860233) (lf 3424613)) (node (lf 128104447385737) (lf 123709085556881) (lf 140203773485231) (lf 13422878792))) (node (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (lf 4228309031) (lf 104576584825608357357961242) (lf 3195139)) (node (node (lf 32437539397651) (lf 139653412798566) (lf 32437539397651) (lf 32437539397651)) (lf 105015911309487) (lf 123710025212121) (lf 3227975)) (node (lf 15100813465) (lf 1925325) (lf 13355992209000642732074) (lf 3309935)) (node (lf 33538393350181) (lf 51133264076869) (lf 132507192074449) (lf 17046757502))) (node (node (node (lf 14026940553) (lf 13422362691) (lf 14026940553) (lf 14026940553)) (lf 34638576050203) (lf 51132995575837) (lf 3211535)) (node (lf 51131384602653) (lf 680003) (lf 1892515) (lf 3211601)) (node (lf 3020234789) (lf 15906513101) (lf 8389501005) (lf 3473785)) (node (lf 7449468971) (lf 103367511432038939215151174) (lf 1666398940255895602) (lf 139648178307096)))) (node (node (node (node (lf 319495) (lf 109962437656616) (lf 319495) (lf 319495)) (lf 11879702701) (lf 5973401673) (lf 8523833403)) (node (node (lf 1237015) (lf 14362992726) (lf 1237015) (lf 1237015)) (lf 12685107357) (lf 69825498701915) (lf 3391779)) (node (lf 6375596055) (lf 1646665) (lf 1908841) (lf 3244383)) (node (lf 100617059360931) (lf 53331750395921) (lf 62129856897071) (lf 10469212167))) (node (node (node (lf 24740957921293) (lf 116559775957036) (lf 24740957921293) (lf 24740957921293)) (lf 3691405331) (lf 119311441666201) (lf 14093884496544902529086)) (node (node (lf 5972959257) (lf 139652204838996) (lf 5972959257) (lf 5972959257)) (lf 69823216705567) (lf 140202699612319) (lf 3326265)) (node (lf 10625473221738958618640) (lf 7969930299079227113608) (lf 7584161833) (lf 3359079)) (node (lf 1044931881915957384) (lf 132506252353681) (lf 1974385) (lf 14228185172))) (node (node (node (lf 1433759) (lf 131953610063926) (lf 1433759) (lf 1433759)) (lf 105015642742935) (lf 122060556427418) (lf 3285391)) (node (lf 10404369013426501148690) (lf 9371806279240076607646) (lf 123710025179297) (lf 3375433)) (node (lf 2886000675) (lf 128657491869900) (lf 1958123) (lf 3441009)) (node (lf 90673421238059478307651620) (lf 12544200349672429731860) (lf 132507057660081) (lf 100065759117336))) (node (node (node (lf 7674638256168252833928) (lf 15435874371) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 94905178124558541550600218) (lf 139103322218715) (lf 3326223)) (node (lf 85837127663781805736280084) (lf 5704851525) (lf 195720318353476) (lf 3227987)) (node (lf 11611185315) (lf 15906611405) (lf 139104396091627) (lf 3219847)) (node (lf 11879702699) (lf 122610110881991) (lf 974903) (lf 102265050841116)))) (node (node (node (node (lf 1368199) (lf 117659019165736) (lf 1368199) (lf 1368199)) (lf 16174686383) (lf 53332287332377) (lf 1711436586065690716)) (node (node (lf 84022336846697872777953286) (lf 15436734566) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1548445) (lf 69825498701855) (lf 3227943)) (node (lf 12819112095) (lf 57729796874311) (lf 7047274537) (lf 3342687)) (node (lf 8486322024707295297670) (lf 62127843385361) (lf 110620845065368920025317422) (lf 11543085063))) (node (node (node (lf 94568470151309) (lf 131952938975276) (lf 94568470151309) (lf 94568470151309)) (lf 12617810068) (lf 123709622395033) (lf 115457101795695841518534718)) (node (node (lf 88520954929289) (lf 138552827412566) (lf 88520954929289) (lf 88520954929289)) (lf 12819325103) (lf 9371950412022486253726) (lf 3522875)) (node (lf 123705863954585) (lf 8560262142083443753096) (lf 128108608430249) (lf 3506535)) (node (lf 58827831877675) (lf 5704933395) (lf 62129722695761) (lf 15033491552))) (node (node (node (lf 3288473609) (lf 109963645616186) (lf 3288473609) (lf 3288473609)) (lf 12282282134) (lf 68725718605909) (lf 3416479)) (node (lf 119857371906203) (lf 104466222547104) (lf 123709622460577) (lf 3195211)) (node (lf 1351843) (lf 7315529805) (lf 7584194667) (lf 3391859)) (node (lf 97318390292645) (lf 120960776315076) (lf 1085498367650955440) (lf 10201194520))) (node (node (node (lf 82814444134824463330082835) (lf 13422420040) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 104466222637210) (lf 139103322218709) (lf 3277079)) (node (lf 121506840682645) (lf 5704818693) (lf 195720318058532) (lf 3424597)) (node (lf 30239321546787) (lf 663631) (lf 139104396091565) (lf 3441021)) (node (lf 11745452199) (lf 999917878962077846) (lf 7986798679) (lf 13892812828))))))
set_option maxRecDepth 524288 in
private def p2226918 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ca550c3bb07ad2a7e04080c48ef71dec3be876915292a763e18004936326c43bd491f923e29d254dc02f150a096a54cc5df0bc20ddc2a88356952f108454ac52f0c112a4e290853511112a463b48a5a951f049c02d4a8d88a20ff250bc5f1142d2a2e1b8836d06692a262068a5c950f0b8c1748127130d2a1616382c500b52a0e25783fc95032a0429c852510452a0640b8527111129fe115898694fb095c0d84a7b85a60b5402d4a79876613a253bc0a9019129d6015807691eb0d3c47a4a7385aa29a2538c38d070e177a302c60509f1264e29484f88e071c0c4c9862694df1dac3b4876d0efa1dfc37e86230bd20f52536c3bb07e529ae12d819100b629a6052825c8f531ea402d49eb93d6188a533c559038929961178a63805e06da24ac3c1092a0fba530c60b0c71297e2fa86088c9b1dd432680008d931d943644a5d8bea296e294860894b300c40db4a578ed61db43ab466b8eca19aa4bcc9790ef5030603580c1006529563088a5388d6188a372c6e50691294614a8246949f10bc1f1498f84be0974102898e935b1f3c4d64a4d8322096a525c29f047d29262f58625148f1cc427c433b80620cea522c46507ad290e2f483d694830bdc27b44058926101251fc625147b27841eb4a3b8c4228e649f85c6928b06344a2427b81b209ea51bc30b0a1528d6112821700b528ce39884f6934704cc266473193461cc2513c427144d1a164c986848d0f15a431046658cca1a1a337c66f009528c60488242945f024c121472d832a096a32fc56b0cbe1cb2516c609145723ac27c4a2992c60f5a513c39b099928962fb885a8dc31b841a44a23877617fc1ec89110df61e243ae4a218152100a50fc2f70a56140250ec4671431286e2b584f89433106c50c497585ee25d250cc2f707b5285e2f988ce942b02a412e40bf817e06c2509c5410bc11b8e0c6825a8caf0d2432b86e2924304fc4904a118152097a4e2c611056617f44e286208e5b1cb427c4a0f88f20f9a383c7890e0d283615e827e9417114c06f4a09829608ac1734a07851a0902502c5290ad21824476862094070484500c07100b527fe052805a924b249435c49fd843a016a4fdc4ef000927e6118821f00b527de165864493eb0ed402d457d8afa0d5a4f9c07103fa016a4f8c0a9135527be1d085c693db182c31049eb8eda1dfa4f4c54b09ed18f61dd83f080c30c9c03083248c7718f42f1863a93cf185c13949e58bce17ac31c49e38b5608742ef49e18efe1bfe3b686fe93bf053c17449dd838609f24edc205036d27662ca85c093af025412149d58dbe0d224e9c4af0c8d27460e1828093330afc4cc49cf893618e2100c11b04fe0a0408f8200939b023412149cb859e09624e4c2a50c59271e1d8843f09d5271631c89c38f0e1de24e0c2cb059a016a4dfc1b702b606e24a5c94b0e6d26f615e825c9377070c0f249b989e20d5a100c20100b525860bb8960936f116431449b582f2088c0dc49b382f22582368c74d0da126c632f89af8ed218224d6c8e7048926ae18884029353182c2b88620934f184431149a585920972354c1dd0d5218824d1c75b0f0126860c581b0933f146c27e499d859219124cdc17912c92666160805a932f1cc43ad8700931706444c54995831a09624c9c7290f0526460fd898f823e016a4c6c18d04bd262e16282589313086c0c881b68d1f199434746a98f021d6c35448eb91d61cb24c3c21b00b526163aa89838efa1cb24c0c175048125fe161827e92fb0a2c142886a92f70a8412049798cbe1c8c266436b867a0cec1b5830692ef10344bac3bb07b125ce2bf862a92e3119c20e83da8d131ddc344496f8f8e00124b6c221045a20fa4b5c22102f206c24b4c7a10009259e04883e492cb0a74120496391f61da24b0c2a90481257e3db889300b51cbe3b6872e92bb1ea400243e981220fa24adc14f0191256611685da92af053c4104955845a177a33dc7750cf5254e3c3872092a3049406f494f86e20c124a6c15f0481252e3c4875292930acc31c45978b2e16444a3c04b069219bc3bb86de891f0d54247494584b6097c09380ae9287124c32347278e521c9a4a0c4c90ef61df4391493f921a1d5249ec7870ea51cee3b6873a9277024449cc2a104851e1e3c48786926f1db43b549358e6e1422499c509126324143b3492f89361322496c55d0c5524ae20c888492530ff444249278bde188c3ae89258f121de2491c4710c4524860a6805a91e70b24479491f86f2010248ec75d0bdd246e116813d05cd199e02580290cda1dd43334677852e091a32ec04b0cba19da48cc46b099123ce166822d00b600ac479491785e20f6248ac0810485244e164864692230eec2f746618cc21c0a487c47508fa0d5a486c77d0ef5242e15082e092130a8431649078a121cac482c7890e6d1ab63c486ac920703ec07b8039019e0334480c0010096193c3bb866e8ca70004328c6530ca123fe3ad873091fb08b42f048fb8efa1bf247cc001069219443b286e091ef0a8431548f586aa1242479c1b70372056c0cf48f18c22188232dc0010cba196a477c2830c4123b63bd88eb8efa1da2474c5ab0c89239e0ba800491cb14f40ca81b691c70bdc1ea48e182ba00120c2c1850b2e142246fc39508d2133246ec41308521f9246dc8ad082622ba46cc52110ad235e294851b1195) (q (ReplayFast.packedGroup 6 0x2d9e215888296cb164c31b4b63853e0a743f94b6186fe0e0c2634b5f85de0bac1ea4b5986fe0e142e049178102245a594cb5916512d762c8850696470ba459182e296b70b241714b5992122d5e13387ec96ab0b2412d4b53914e0d5a5a8c4930c71160e44983568aff15fc2c18b4f91460d5a5a6c5f50c792d2e15d82b90cdd05ae0b584f89693038c04a4b47826a13325a2c15b04b52d0e11d83bf0dcd2d065998235108d2cfe1bf83850b892cf61ae835b07b52ce6372865b04721a2a1b1c36307b50d861eb836107b103be07783d6889f0ef406884611672113a59dc2ef05d60f6259cc3bd088e0f5a59bc3bd08b6125c227410f854a18ba086c10d021e18e259ac385070618d2599c2ef0d152c5e30b849f162d2cc630b82b5165f166431b4b2b8abe2cac27e4b2d877e1a2a595c2fb0d952ca64848826964f206c1ab4b258d161bea581c2a316052c8e16389f896431c842644b1f82fa096a58ec5950bf218d22afc55f09f12c6e1de845b07ad2c662c9855f0b852c5e15b8638962b165457f8b13927a170a588c0cf04f12c0e17482e3058e28d2193cb03064d2c3e39a84fc961b056c0bd4b0b8aa216ca584c25b04be049c0574b07909a0d5a4c2c9850b852c1620f808908ce0f5a581c6d9130613f2580c617139d2bfe30b8afa95fb07f42d949cf8bf6273a57dc5f90b2a18da57cc6590d9e0c3a57bc29f04852bd624b849f128d2bce29684f895e306f43384211842200dc0ee457d906a15f441f4a1f8ad6287a577c17704812bb63f484ef0eb52afe1ca8946920306ec4804a9982de13e2543c2130b8d27560b78a1a9257013c11948f38a6220823e7c819102a24023dfc3b709d51ede11082de8f67226c21487e08f331e6444d47b19102109444d47ab91ba22e420c87e68f33104c44b47898fde10ac447477d8efa24ac3ee477d882e10ac3f247778eee1f9c21588868eef10a421287dc8eeb00b41da80768edb17c450b81990e851d961478217044a09ea32ac6550d2a1a2a13dc99904f6016a3b1c2cb11e5016602980588ec31efc002475f8f9600123adc79500091d663d280048e9b1edc002474b8f7600123a2c79900091d0e3e780048e7b1e7400247298f5e001238ec7b10009004600880048e37008400247138f560012189c38906250c561c483148d831ecc002430f87020c3a186c38106190c3e176830e861b0bb418646b78d821ada025c71d0095000638e80008e231c7438d46d38e3a1b4a32ac74d0ca91c363a6874a8de71d3437943c58eca0f1234fc7650d3d19f63b2867c8d9f1d9436746cb8eee2752327c7770c9d1b1e3bb86c68cc71dd4331469b8eea1a6a361c7750d950566361815880ff1b0c03f400f8d86003a353c6c30d4d1aae36186aa8dd31db437446db8eda1b6a373c77d0dcd19b63be866c8d771df435d46978e521a5a33ac7290ce91be6394870c8dbb1ca436e46998eb61a6233cc75b0cf11bde3ad87588dd71d6c39e454f8f12153a227c789089d19c63c486708bdf1d8c2f746e98ec217ba373c75f0bdd153e3a1854e8d331d142a7444f8e22113a34bc713089d0f1637b83c48d2b1be41e243698dce0da233cc6e906d119d6375836882b31a640ac46718d2a0562336c69702b101fe33c807e809719d402546638cda012a32cc6710095003e331800e8003196400046558caa0002481c285120529c62088abe8ccf0074543434994e22a62100c3850691016602c82008027004c3334a5f8826297a0c2c601030929962a08a64938f053c4e34aeb8a3613e20c3c017030d027e00a809e8313005c0c443c585de0f122d0c3850b410e961bf83a48b3f0e142cf44a78706129a252c38309490c0617583008053004c014430f80320c3a186c01906190e8e1bf83a2874f0dfc1d340a3802a028a050c01501412ab6168864a93e70e344f94a038716280a01ac01b006900ce00d803287730e1c1dc40af803a02ba058c01d016102b600e80ac8b670e342d9419d803e06720cfc01f033d236e55688da897b0e2c25e44bf871612fa25dc38b097516d61c685b494cf080c53340c18036030207ec0fd14151dae1d9805a8dfb1dac3b4876d0efa1dfc37e8ae99486188a573c2c905cd0cee188833a8ce719cc02549918592192a327c64f000124763b788ff0a011afe36186be8d731e2435c474780e2264236fc4e70453174432442198452086402d468b8f122472328c15f0009035606a80010ca21a2a1a4c3490b3e1b7c3bb874695cb1e1c3b349eb8ed6182c4f54ae389260ff2570c40d08461f9256fc0ab04b92b762288646958b10845624adb947a188a39bc7890e6e141a56cc0a907fd2b5e00e801f04b11ea643087a895ab00c40654ad38aa2190a568c8ed0c3d2b3e2d38514959b0b244644acb86da0ddc2ee4ac98be614843044ac781be09fa562c5350c11128e161827c8943128c250894695870f341ea4ac18b4e176a348c69100952afe263831907dd2af63dd849307fd2aee210841d110d04de02581370d2319b43ba86909573014402782d6956f0e2c1c384e8956b23b43114ab38b2a1422558c60b0c4519ce3a68672944b17c45124aaf883a108c3f34aad883a103445c49118bea17dc428475d8f121d744884aab8a76169c2ef49358f1224d2554c0e309212a9e2d285790bb90f361e684fc954b14bc40b4aa3837e) (ReplayFast.packedGroup 6 0x263a4a2c003128929561448a5485ab0b545fb4b818c362e02578c23915e1337628e8a4098a717f46294b378c2a2cda5a6c40d169915f62bf857c8edb1db45124059809e016266dc08d0eb515fe2bd857e99b320d41ab4cd790c20d5a18ac021062933561de83bf0cb61b54372830d16b9334e14f8c7e98e311c46384bfb88a212fa1ecc3bb0616102c17b850b17f60f62668cc1f0161333e3988624999b05dc3a14ccb853218b2664c04f005602c406443fb8a3a13e21fcc3fb07f20cda15fc2bf050205740e24cc78456312a662c2f707b12f862ae8be095372a6c115821b15bd2e9624d849717492a6e0ca853f1535330e486861e998315ac10785c2997f1cec3c68afe862700841894cbd80a200cc4c44adf950a2b7c02d4cbb857a096a167c191059e096a65cc2a5130d32de17082e30436306a65ac16718d1270e4e18afe98ab31543c54cb3837e153a654cc3d195132c60ba8a9c873b0e742654a378a3a28da657c2ad0dc61d6a656c39d0655094e129850a99570bd417c88f8995300cc0da4ca784be049c12d4ca58c1618d2651c5e118b2177a336c2f7192d180611a8601030606f40b6850b0cda1ce2650c3f30bdf1be42f74c9f93021b0264ec2e905c20b2c60d4c9b816a0fd264cc9810ebd109e213839b12f1325e51986249297252c2e04bfd87ca0f8c178845917f9253e4a783e4992b007400f825e92f304cc235897885a70644169825a972715a45c98c6898e3184451f4a9b98e22a6a649c1750eb5324611a8926991f0a7c1204c81853e3202646c2b31601322e2b48b9899130904643c17512d1321614b82428e070224238870307ad320e044847115b53206639824098ff090463ec1750e8531ee14c827e98f305d43ac44ff8e5e13fa63bc24118eb05d44b74c5d98ba096a639c1750ec12a6e54d81b698e3006c00f81b698df0af41704c6d82ea1d7a635c2c904b60b9c0c88c1a91d30b2c4744c698ad23192633c5fd169619bc24f863898cb146427c4c638bf6126c38387870c7a09444e74c5b8ad2182c62d4ab38bf22aca630c18d0e95317e486892298bb06343af4c5b8c3e31462fc8c50854f0a9c11f46858d0a02e262cc5510b69315e23581331281315648689a898a316543bc890518a1314e11a82b304a9314628c8508989f0d2c1c38389060e0cd2626c0310371312e01781b8989302a44d24c478f021bdc3bc87870a3216544ec84c30c6931160cc825e988700d40644c419386298261fc471081d30f60d9806d036930ee235894094a7182c52947ff8ffe0d5a500c11b140130e629f83110a2930de4368289101930d6142827498670e341c586429863290c30f4c2f85920b8222ec45d092e1322616c17d036130ae1cd84c698532f841ef4261814a0982613c0a90862100a523ca471351309622e8497098d308e32686c5060127de2d889f698430c4421b8a20983f032c08e80c69837051c60d4c1d845a06ca60dc13b00b5306621783fc982f0ec42ef49f5955630344fa4c158aee18aa609c14305d130464ce8c0f85920b8c1708bf713e52f262288add1792190a606c5a70c8604ac3224c0b8ed230264c18b8a92f325e43134c078c1a159c3104c058ad227b2601c57110591a0e47f868292a718e44a984c896272c4c31b4c018f162ffe4c184f6975715a45d54bfd9466189a5fdc6eb0e012fe60b3824497ef047412e4a399472189a5fac5990b26251a4a0c9410c452fce3c38a6097e328bc4314bef826624625f6c08104892fae2b4852b14752fa648689ec97b714642fc8bda956714645594be795a218225f2c7310c4d2f8e048824497c30bc427b4bdf8b2a2e625eec39b099502b620183fd025202b25edc5950a0d2f6604883e297a7184c5e94bd787760fba5eac59515f618ec3098af497a718544a34bd18ea6171255fc3a1157d2f3e4c18a98979b16245e5c3770c59252e4a5850697930b2c2d94bc78bd22e425c3c4590c59261e5e28b87150a04ec4c382e0978b051c5e1c22b05d12f061508bb904812efe0408938977b0eec1eb83ef11f61c225ddc4f7132f265c1ea4bb982ea25725dbc5570c89253e4a783e2976b24142854bb3908a184442c4bb18dd21dfa51ec08908e228f44914baf8bca0eec1df850b0c9e1b341864bad85ee14cc50c89970a0107fe0ff8161038927f611789fc9757261427b4ba982f20a541204ba785e20cda5d2c30d0d9e1b825d1c11d01592e8618283de8ed7139427584b30ed527fe542825b04ba066c4ff4b9f8aca2a62363c3c1078623e2334c3010d8e19a2528c09114a12e7621d8a8297370a7c3fb493d8c6a24f42e045af8b5e19125ccc9ed127f24fc2e14b1f855a2c7a5cbc24102ee1d325cacb8b0ae22e4e47f87810c412e462fd849b0c692e3e310893f0b812dfe044847116fe248a5c6c227053a0ba25c5c57115312e2612081770ec12dee2b6821314752a8614e8b7a881f103c550412f819a04bc07b45978b8e170c1d083950b2d2e1e54282e2970b09045c1c17712dd2e060688b3696ff1dfc37f83da96fb24545224b7b85c60ba411289c096f3098c3eb410b8216045c264470d894a167c386871892471844144892296ef08e43734b758b4a190a5b9c16709f92dc63cb87f9128d2cbe3658b4b165e251a5b7caef0eb52db64c1817185fe05c427e4b6b856618da5b4c20b0b85))) (q (ReplayFast.packedGroup 6 0xc0c1ab4489885e122254dc3a5098d067618885a70a760672541c4af15052a3e0cc8b08950b208c277873c94ff0c541fe4a7b933a32546074a6b99ba230a51ac8af090a200212cc17d055a096206dc0db178900f606d803c9403036c54749ff81b62a6a4fec0db14fd27e606d8c9c93eb036c675490f81b6243a4efc0db1401273606d8cb89383036c56f498781b6261a4ccc0db18d5263e06d89f49243036c60d48ab81b62a82453c0db13fd225e06d89fc9127036c591488181b62c0a430c0db146909ee06d827a86af036c1ab484d81b62a123a3c0db0e8d20d606d8a7a9037036c4e0466781b6199a3f0c0db14d5086606d82188f67036c4c7476381b627e234cc0db1241114e06d8998871b036c3b1405b81b6016a070c1070212114c070438b85e20f821c4c4ef12dd0d76264835d09950d2e21086088447164c34c41a987422d1a06dc0db114e342411140db8352036c455838b071a17dc4c8884c83530e240d487b301b60d2c45547b38c2228141118283193d0e2606d88ab0712101c5d487e10f651ffe018894e81b71ffc44b85f10352088c1c4838b0a52277c3bf893701b618223ffc2230fc21ffc3b4890d13bd1ffe52e81a88fc30fac55642238446206a360c3bb15b500ce01981b0870f0c2c1f743538776249a111c38704c6213411181a90a6e1b04120896505062e5441a435185f613da1a5c35306a20d2c66b838b071a0b0c32542bf8ada1882079c2bf04fd03b607980ed09910e1e45382a106a20d4c1a582670fc20e1c4e687fe870f099c3f088a7186622ac2f881a90b6e0d441a9834b01c60e1c12082431102024424685890c5d0e1e0d48537070e0e2c430814f080e10ec21a84e71126225c22c83bb0c121da447d891507ad2eb60a182de81df03b4077452d8a5a2e52360c15f0d81228e0468a4a8bab025c1fa41a9871a0e1c0d488a30baa17625d4c3890716340a55bc29904852a0e21683fc8bab06a44518387071a175440d822d0bb9277e64f8283053a26a441a48ef82f208fa44fc2930c55226e0498af6910305dc36047998542275a2eac7990baa229a3d8c08d15ed1e660d488f68bab098c426822304ce1f8428b81a911460e1c1c685dd044e20d45ca835106a60d2c141828b050e1ffc66b8143057a0b8a0d4c8a31752175428b81a90aba0d441a987b10afa05bc55b8799113e14ec440835106a60d2c13387e10542090c4ef8081011a024444d87ff1126119c5d64799989e22ac2f8816f07120e2c57589830ed2099c3f088ef0c120a841218799080e0ba405d83fe8f63228c5d481a90aba229c3d88ab68f672a0c44b47b18a2e313c45585f10f62227c3d988ef188e1da23d9c2230712226c67d8893188e1da43048799184e1eca623c2231306243465b8aea8f63313c45585f10446145c29d8c470f6218243b48983121a13e465bc62102ce0a0c1204c47989e22ac2f88c46989f0e2c1c68990988f311c477c60904ce101c4774c4784460e1c1c58769121a187c22c84e71a02099c3f04ba98352228c298855d06a60e1c1a5838d0bbe089c41a858b02de313c44f85f315d6311c4c18ba9135d313e0d084ef054205ec1204c478a620e242f98aeb1306098c1338769109a1f843048c4f184e1e625d4c3870716101c627847f09c12ade131884c955b101c20c879911df1f84430c14f156d06a64518d0b03520a7440d8179196d088e1a8835307160d2c1c686110c16335c55688aa8353228c68583510afe311c40d855d04460e341c385df035234143b4890d1752218430888ef04813416111838d070e177c2a088810a2e34341c4838b0c12101c20b8d049a1b17cc2fb8d0c9a17342c40d4d0d913e06544264d0b9a120d4c1a5858a9a130a8464f4d07882e1822682c3fd112d313e44984070842313c4404d03880e0ff43cc4d0186a20d4c1a5814f0286226c23587fe996f307411f896b0a8203045c64bc585222f144cc8cb6930b261463246a58cc21a925e5c08118611d96298881c853707cc0f581a681b7101c1fe403d8536070c01e80db0006070c3b249b9920a1e1c5ed8b1d06122b8a0f1c60b139d036e0af81e2807b036c01e89b88a0315a42804489860612241ef4bb5979618aa4e8cbb50ecd123e1a7848e81b70a6c06d89d0930b16544c2436f8bbe0dbc2ed4cff91da26a267ec51b0c1133ee232841d17cd33e62a98b0699ef0ab45304cf58a5e2902679c46507b533c649b860899df18e40fa863499db012c3a74ceb85d20b8c11889c08cdb15c43364c3191f624346184ce9929a1d62673c577160d2a3e00d82e905c607ec0368a8e99cb024c1f340a38ce619fc0514c85811a32120cec51509de26744fb819c99c712bc21a84e499c31b741924c478b0215e45a94baf8056030a597c5fd165d2e961778bae967f17e4623458d85da2e9208ac4650c16188c3bc87871722102438383bb0bf6126c1f7877f0dfe0f543c1872714e2273c0fa863d022a0e1400a84c9098e019432c86cf061e0d6c33186ed0b2a0e922c3c587069e163259cc2eb16712cbe59a8b2e8b2f2cfc2cb4cab85d632aa631c40918c52f261aa8bc897eb0e145fa4abf86fe2afa250c38309411dae55b876a889f186c2274af587062bd266fc5ff0e6d2e961c18ba498470bac61146c785de1b1a5b8c7fd16e109ee148827a8f9f1e6c3e7498f992a) (q (ReplayFast.packedGroup 6 0x44c31c41ef856a09cc0f786369afb0d341aa8588841b04cc23582850ae2184431287850d1e1aac1088903037608340eb4d7b869a0d542c54d478ad626125c5c3f107de02745614b1f920a1e1c5598b1f15f507a631a863b03d22f4a299c533171533462358d14818f33440634d29803a34a2676c5311729339e30488ed1807188c313861118052ad63088b9492c3024421d80ca873f2ad4564439387260e7c4b04c3f8846296a2d0c38519da1682567c479164d1b6e36d83288aff0654567457d8afe15f42bb883e95bb022461f4a13876a284a231c4631a8d27562a98356896f12dc32342d18a4627520d7c2d104b503860d7807680d301a407049d3855631fa338c6190d151566338872a8303060431642038ab2080c2d94951976a339c3154873877a0f5a0c0c9d3176a2b74246416982d2060457846f3912a1bca3dcc45512a11bce43987b9128d1a36379868c8d2f183c22f86969af315a429484f6966b2cd430588a49a0f08e40de89e6936b15044da4b038a5e341a50cc9810e8a2c0c0468a189aef22342a08031137e1d7a4dac0311369357e0ad8b08925f10544974d37970e132266ac15f153930062cd863693cb146460046e58c2e033424f89e5186915562aa82808acf15d42b386e49853117c1de8ada96831cbc6144af380de0ee214bc297145d291e2b88a46921f13c448743898712232a54cc62d090e11e460a835690bb15a4310877f0e5e2bca00cc019002e142a2b7c56f09ed044645f80a90fd90056088807d0029156e42e8617168105962ad816509e528665dc823e8d2f0ef434b408787763352007c087001d17ee1098a988837106c50c4409881217ea19dc53f06752a6e5b08a9a99ab179466a49619a6e2582129c5ff04a5003e17c800e872f0e141cb4cd78342357a4c2c51913090bbe2f282ee926b17e449a47378bf21cda65bc5ff196d2be60938cd68bf717ec57c433b886e0cea1ecc5ff07b129e60a68a78870f17fc1c34ac380322b0a691c02f1a4528de2ff8a3693770a544dd49f1885e27c26bac29f19d12ebe0a58bae955f13045574d7385422602477c29d11dd35c61ba830495eb2bd455b446f88de00ec07c4c0198022bea56bc09714d91f8656b87e09adf11b42b7861e9adb154c2794d6b96e60912295c52b09ed25d620589749ac7358c4444d698b12155406f4d33930629020abc15703110bae17584f6970734cc3f94b0f9a9a090254cc523153100965c1883e801f00e40b98025001e2c3a625c541112e312c0c881b29897150444b8c4b00b5359e0c681b29acb00ac0654a79887e29e2328c65104891a6621f8699018a032c05281069ac713bc3944d6195f62b945644d5f82ce353463a856b15d535762ae8aea9ab711bc17d83d49ab32d0c47c42a782f20a9a1c3c3bb08160e1a6abc42105ee18245ff876887b314741ec4c8b8b2a146464541ff83fe2b1e1aa8ac6953305bc2b58984924f0ef44934731935215c43988aea8a3f147c54c4d55877610341eb40d7889a0efc06b4d5382b625a26a6cd4d190f05e46434d4d9a9a203a6a8c4a11171028e1e38094802b00540514d4f8dc625a26a6c1770e79352e0af876095eb0aac4c08cda9537197457a86f5153535260f8850881eb00dc07a4d4785f60f6a6a2c615092e18e2557c429155e1f8a6a1c611046a1ba2153c08d054d328636e832884a70c2c28e86e719421ce41294d418862239a69fc9810e8934f628d85069a7726043a64d3988ce1d1269bc385070618ea615c57706ad104624d84111855037e13e80df05010e5e55f859f04021d441cb865c9a6b057c39e49358b2a24d24b0cbf517a618da091c9611539037e09180de9a6709040bb874494ff140c53f4b03811a2ada4ddc1771375277641589dd0eb1019e23c8b0280c7018c0334d3185ee20c2697c2f7133d239e4738d2780621752473c091018e091400e88e6996f18f4693498d8152263465b42598a4a0c2c12c4d2d899234ae68586089a53006c0634d2787ea0c2c4414d238a82348a498c9310c11096630482590ecd349624982ad0c711756048894e84b31c1c2ea82589a470ed419e4a29877628a43044d2193a2182268fc51f171534760b1825e85330a641204d1b8152031c062806b0f65019e03384ca9a330e3c2664d1782fa0c2428547378b2a1cda68ac9b10c45344e327869d030d09663c382589a23146c4d84d0f848a34360ba874c9a171c9c3b842598e0e24141f785e90c7209642854d09931a1d32177c5e905dd03be07784c8932f265c27e4cf199e21e324f5c9eb0c1110160ad824085df101431c42ed85da0bbc439849b07dd340e68188389837005400c83f4820f006c60d40e181c2048c0834d058a621822681c49b16993406141823e99d71d9c304439d826a0e7257cc49b17ad2b0e1c08af894330bdc4c188fb1586286266bc04f023e00d40614ccd903e045440e49cb8336272a65ccccd1085100e5048c32817b06c405e8402897312e43234cb78e36309a64fc4ed06ad1db6054876d04bd32761da8aaa897312e402d4c6b829604f402d4c4f805a0322623c0a9137930ce64a88350fc1306e016805a927f24fc3104c0f8bf217f442a4bc5862a28825b3c42316cd2b3e29e8ace97531b8c54e4b478be617d445d4b238c8612d41ab4b03890e0d5a56fc5290a5e222a556c3351543) (ReplayFast.packedGroup 6 0x72c465828d10ce1844141812310aa17dc5028cd505060a7c40382a1119a0a3443386110396232c09188550bee0cbc260800d119e101c20e842911621fa404883e307ca123c5e48aa0801b335414e883d054223340e588cb0ada0a3443386110246215411a829f100e0a0c44e88770f82303c159822908d6361c3bc877f0d721e1c39786e513ce07bc61a8637037e03441cb800d080e107421488b10fd202441f282f111ae14040e48a38801b18446c387790d7230d406887870c6e341c37287830e4e1e14355846b0ada345426685bd026a039c5fa800d12010cbe4448a93084a3342114c89d10ee1f04100c2b30ada184411a89ed138a24943bc87850f06033406780d10d721e1c35584a513ce341c0f787150e321c7c0df865b0d9619cc01c8473042a0e64006c675001a07720e5ccd5051a219c15088cd0c22048c42a8235053a20f414f880705061f0c2db865f0fd2072c461814f0bee080445d84350452233c159832f0ef2248c31188b108b22f62197c6110d721e1c4f3811303de30d45308637037e03443864229895e08a2100c1cb1186197c3f4814f19aa0a3443382a1119a0a7441e829f100e0a0c09188550f860cbc4678371098610ec458820105b20e342aa86de871b133c323420188e222240a7861105ce08043e1838d0c0f098c41144c38f86335414f829d0cbe1fa40e588c306e2053c11484b30ec60b9c40d8641076e1efc48f85470bbd0dc60a7843f138e08a4259876305ce206c320877515960102197c12310aa3354141828d10ce0a84466829d107a072c46182b30bee18444d482630ef21dfc4118787126e08b431b8b030b1e22242a08c16865b11c433642018a2e19b20e5ccd50542233414f880708d6130432f87e90b6e0a7441e828d10ce0a0c091885510ee29543bc877f0f021ae43c3872f11c2101c20e8425082622c444488bb01220f8c1f2848f05e20dc4550858b088a11440e588cf07fa191c197832d05b217820e5c5710bee184411a82b313ce29840f786370c0e06fc26184fb0402072c33c48e194aa1e0c39387790f0e1ae42fb846b0b6e184411a889d10ee1f0c3e08d1504c6145c41188e1119e0acc37289e714c207bc31b81bf092e167c1cb8751099a04d432e48e1845a0e3448d8a0905ce016c0968d1913c5197e091826510a908a627483b7103608a4173455589ae12cc6c140fd8cbe1da2079cab705320b0407e855501e5194609884c8889f119c4d1412382461942106c8e1140d048e10688cd05420904091844f1abe2a72487c2e905c60b1c4fe46998dfe24ba227c20d0d32233415087c31822233c30b8241048602040918b471176227443b87c10f62024440388b11b1a32c454e83bb107a208c0aa85311a0a1d9c3b488fb13062db41b0844f173e356234cc8cd024622ec2068419116224ec3f4420d824622ec3e1820d0826103420c8417118622c43f4888901221a6412282c51b2108360918b47041a1dfc37f89370c12145c4878a831046235c60e818d15392a0e09188bb04ce1fa44518245100e020404888b1146711c46aa490f82462d1c106877f126e32c46828822841b28cc308820d0c4236344874a338c222a746478807124622c41228a330122208c13387e8946726044b282830c42243e2b8883c841b0a1c6c7412382461fa410688b10846227443b87c30f82243c1218af705060a34150829d100e219c466883d08e228cc15682c9109a233c02e8ab1147a2dfc3bc85ed0d72341c17f89009467243c6c946518ca2219a487ca9d02461fa41068095053e243a106c1230fd21944433820d119a0a8454e890f9302099c4114651857a3644503420d841a10b4461889b100e11ac09187e9085e101c30882890ca2345450b826705922ea441146518a5e2222106ca9d19aa34740558651153a020444d880702461fa4141828d05420a7411e8867119a20f451983df1506285c106890f118508363088155113a21dc3e187c10852083466888230a2e06344fe81b29507311c54e420d82de0832519c2a1119a0a344338611053a20f4141889b100e048c3f482f1178a0c0c18a888907fa10ac29784931466233c5418c5711852f1654e8bc5119e311e164816304b52f16178829d107a0a844668651047a0a0c05587c3060a28cc46b85311896208a519c571146626a2328c7c30ca1048e09188b108622c360488d1a82472f1421a88c3086e101c6248a17119e311c43387c3142a213415680a904be1ec44038d97119a0a84120812319622c326cbc465062a185c52a82890ef21dfc66887870dfe2a0417783d701022eba5e2c7c3142a21340a580a9019200b45e24cd599aa09026cac2b70dc9364e1228d91968a2a726c7c83d1b1b05dc54e492584ea2494310432b80460caa295c5690a55362e47686269b1300c429f81b48447185c0df822286eb0dd41834d8788d62ba23b5c76b1a3d361617482e10296114a480c61704ea279c06680cf1201360e3b182e6999f052c1744c5598aa078a299c5330ed715c466746c786660f922b7c3c307821b1c655856e8b5f191c2d784d10ed52e8e05d8ba296d7185c5b54d8188e2187c3c180890cc20f6a1fbc3f70625328e0368051076a328a497c725125d2ec65d886249aff02445fe4ae98ada0a2c313460d8c1a158c30f46c98d921bc215ac8fb121a2ba2089c2b704ea)))) (q (q (ReplayFast.packedGroup 6 0x268e4d189f9827a1d8a05dc2a10482090c0bd879901761eba4fbc26310410d464c18350918f231c1508d4b048127d605487af000927ce2188d1a93e30dcc32149df880e349c0188abb115d05960b2827c939b14f427949cb8a361efa25bc81b096e016a4e3c31101592706164872c9357341c4444995858e265246bc45304fd07de14982bd04fa28340018c6f03ee235a4d1c89305c20b144804999852624ba4c7c72d005621324c3c84d05cd100e164840283a7206c32341cf83a6073c2e1497f85be09fc06c88e492c30244197495f8aba15c447b88d092b731d4503411d85c607e408e807100b525261158a74804b2524012403d838600f406f4025848200940e38586929321a42a98ccb121f121c23c8b4e8007000c487465f8006197a2e2c0030b89089600182248973000c25c438d80060e32106c003041924be0018d849243000c62547bf80061efa480c00318d5036e00180da8f2b000c3ca48e5800627f2471c00313f1238600189f491af000c4ef48cf80062732466c0031381232e00189869187000c4cc46df80061b7a45dc003124122ae00188aa8b67000c2d948978006225a449c00311252206001888090c3000c430427b800609ea426c00310991d1e0018746906b000c41a481b8006206a10cc003043122c600189f28ec7000c3b148a78006280a229c00308a5016e001805a913b098c4124889850a240243bc49f021a1322433c2130b85215615082e8800b000c002483d8b560b2c324482394861892303c5eb0bda28fa152c2a50ebd140e281860686e3140c1b848078a062bf20b2c50302c91f2e2818ca28407140c101400d993e00323e3cd8900191f0e2818b0a8aff15fc00647c18a0635b23dfc9fb00191eee4f8800c8f73272c00647af988a00323d4ca8f00191cb6396800c8f4b140c53547a1993a00323cec503142d06760ce800c86770cec006479593fe00323bdcc2100191dd661c800c8e1b27dc00646df931e00322dacc0d001916ce453800c8b632b0400645ad8a062a022d4caab0019169e4d5800c8337066c0064193832600320c7c18f001906660cc800c86230c4400645a38b520032287c50f0019151e2d8800c8a8b16b400645438b460032288c511001913be277800c832b0654006453d8a7a003229fc53f001914ee28185468a2b14ec00645138a0616ca0cfc503033d13ce28a800c89db140c46b43738b4e003219cc51300190c5628184f2838b13b400640fd8a0616d202ac5030a89014e2818542809b140c18a402191ca003200fc37306ee0f7a00ec28d12fd006e22f887280071c34001801b003e013402a8053003a257c3f4814f12c10076386801f00421eec00187e90036007421a895a8043000c01080fd051a0a8414f876912ba1f2c62f874480431c3400180fd0ed223ec010874510461fa207ec7b90e1a17dc3d2860880431efc3ca801f029e006c00e80c301020eec3dc83d714662e1c3e5401f8f721c342fb8021003e006c001801d0ec21dd43e0877b0e9a20f423381c505e2098c3d2879d0c1225ac3b487710f4223ec48687270f861b7c3dd84411aaa0204061823f025a059c26680fd071e1f1c2a083388dbf000c3a6843705ee1eba0e2c6df0efe07143e580030ef61d343b0883d0f721c342fb82a10f4a18243b488fb130625c40408b73047d1e9638682630f3a007c00d8517036e08b43d246df80061dec3a68761107a119c3e087750f721c342fb801f00361bfc49b83d50c120eec13185170f761e7436f8807036d0716001877b0e9a20f449188550c161d0c029804d00aa1ea4161883d01c6000c3b0870d003e006c131879d0f86128c4b58ac703892156001877b0e9a20f43b084670e1a007c00d8623051625a44b582630f3920f600187450f82208e0a1801b003a0234061477b8f821dd421e87af00061d843dc870d0bee208c3bd87c2904728c43e0c0030f81201e11687c68fd309943ad47c380060a34150829f12ba1f2c52a87448eeb000c3ba87c18eb61efe132870c8eeb000c3ba874d0ec21ee438685f70042007c00d801d019234a4096814301021d1423387bf0c12098c28b879d036e08b41b58ade8f7f1ee4010801d0ed21dc447d87271aaa2af426447b9880e1c3400d8003003a09943ca80c90eea053c3a6841d0ec11e9629487c68eeb0244694471f88e23452386cc950f491b9628d81cf09f11b7e0018431086e1d3456287ae8cbf0a4c6c282e30456114a32dc7b904fd194630881228c0f08242da45c5806202a42aa898b18d50e7623289a683d30e6c6128411093611a4265839d02622fd40f485c48b5f119c3284555886e29da112c2e905c6089422945018c1e30a2261c2bd04f912e617182e90462114a247c4790af90e3640d84b886e30ed402885410bbe3164509432f88620f8a15fc3bb11c508a62b68a868397185c4a44123850e0afa006c12310aa3354141828d0542219c46686110396232c0068229065e053c1c68417081a2224458837112c10e363018a04865f230c197841300190dc601886068453197c3f4400d917600344678cd50542072c14f8229118612bc19784070cbe1fa40a78ce306e213a45e4831506da2e742484371895e1f0c0a78a7919c613a440d8bc906da16bc1ab432f99aa0a8446681cb11960a3443386110506048c42a85f7140908a666a82a1119a) (q (ReplayFast.packedGroup 6 0x1521d9c3b300a90ec61d8805489a7134c02a44d189a20152258c4b100a912ce2598054895b12b402a44ab89560152257c4af00a90eb61d6805488fb11f402a4483890601521d4c3a900a912062408054828b051402a4485890a0152267c4cf00a910ee21d805488ff11fc02a41498292015221cc43900a920ee149822d125d208e149862e904311945b0480589de1c723f3c383070a0dfc305893c8f7b15a44a5451d8a3a1dda3d2c22d14b11e86482877787020e142834761832a2c2236fc5dd0b1e337a27fc431129d09ee113889880ab285c02a40bf9202064405f898a83ff263c01041af942635743d0416184420a741704159838e0a74587410d8a82313202ac1af00aa04343d58760821b07fc040810d0fce2084457842300aa231c41d81af02b215c428d88650dbe1da44c184ff148213e44028761110e059c2a08cc7183a05840c5827a8dbf146c2f9810d0fce208445784230c1105660d7815918e6146c463883b0ae206bc02a85f3021a1f9c41088af084630742a088870f4a19b64c189ae82b3146c463883b0ae20a1c36f81af03fe020408687e7104222bc21180550f7a05f40ac88050ec21ddc0c588c9117623820acc571050e184423884ff192e19b451f86250c0e1ce417f8785174a06f40b681588dbf208414f810d012a07fa27fc90d11f60a2c238882283ff04343f381ff10a6201412288c7104222bc238883b051604343f3805502ce15c436f877f0e5e13fc57582f7110e290c45c485398e6292a410c82111362012410c821118e15c441d4821800a20ec463828b00aa04343f388c511921ddc0ff87ab82ea063c29e8c1c8eef231c4f6877f126e1cbc2f88055021a1f9c41d851b1a3e2bac304882102ce09943d5877710a624840558994918b001408687e7035e05d432d88c5031a22e2462c055045a04343f381b1183a15040608ae71173099442946c983322d5232dc1750489192e1ad83010d920e8a251c5e31459048e28b8521032a1cb461e884c80ab1d84462810d00aa221c3bb8123104231cc2518c8f1009128e091882118e614d4463883b0ada04343f3828b04820a3443286110c421dfc49b8ac90c1209940c785f110a62b3412d4055821a1f9c02a8c7303ff099c410405580aa06be4108123821a099c3f3405580aa32044024055821a1f9c02a826710420994429818d198e213412d4055918a048c02a84ee824720ec463828b035e14fc08687ab080e231c41d87e7140e219430881230ef20994429818d04b626e456641af918e04343f38267104214fc2f98a05048218441468864821b1d8408688531172098c4108c73035e077e0c787c6835f06bc46381ff011a201404888af03be20ec2b8847111b62314313877f021a214c49b85f70a52182439784f70792080c6a1886484070a34161865b0946080c32548db91721d84086885313ee00c42a0822d137d22e6463883b0ae207fc04888af011a2014238808103be221c55d82f707b6278436f41ff9076231c2b881fe86d7184409188ed158907fe0ff81df06d507fe0d781ff11b6043442985f70efe24dc304877f0e5e101c4ef80cb183e240447288b90326277c63981b091e7052c6b248db8a2e146c2978529110e2314018822d036e1e840c9881b1236016a45ccbf915d516c61b985b091332384170814b103521d6146892e8dbf189c46346a782ce281a348c8e9120116d647485b50ec61b7a1b5c8c70c4218444328201851a090a0efc1af1076231c14182870516219440281df114506be0ff81af100a31cc45141af821a214c2fb88c7119220ec14581af1172299c0ff81af1076231c145810d10a62324100843d11cd080645c88c70c1622bc46d847107762b6c04085f7118e090c1468c9110c906be41d88c7051607fc464860b021a214c2fb81af0c461dfc49b82010d221a9c01884370622239c1b546a7910e350454b88ae8d23080446388c90c1620ec14581af0c461dfc49b81ff021a214c2fb85170a7e18242038abb0d21080646388c90c1620ec14581af0c461dfc49b87790f0e24140ff810d10a617dc35382010a82287c46246a7910e1494304834b080e1a4647388ae8403231c464860b10760a2c0d786230efe1cbc1f581ff021a214c2fb889910ea1ef42b88aeb02ce281c6268865045a080446241ff821a27dc42941af918e11642388961115d0436463810d014a1ec434886110c16219446482bd051a06bc0ff84c28d2320ec46387b1100a0a2c348824518e623ca348c83b118e1ec4402828b021a02a453b88b88537302c682410d9076231c0868287137a2192086c8c7134a23242f8860b107621d43de87b1100a097415682bd058a2134432890100ba043453c8245018a030c4108167080e008c01688870a72182468a87670ee61da423884730f0e1a9c48688af0c6e2984603843105363542086c8c70be2182c059883b113221d43de808101221d8445781550f5e11c449187790f0a1e1c34786370b3a240c0868691027129de0408091115e236c53b4a79975e213412e4a7788e21b02535c5270b6523ce41088f31729299e4438a6599fe2c0a521c19514ca213439645b1838a16c41b7858a947302946214a1f95f6093c55941fd83fa08ca0efc2c309460b84322815d03be299a50bc29d1711280e0b78a1e93ff04ac17149fd8aa618aa4fdc8930f32) (ReplayFast.packedGroup 6 0x344488d2b10410c0e2598648836b0c442198334824301542598762801b0d1c1a283410092011c021800d0be217cc2fa85f711521bcc4258c4905921f7c396826710310036006838106fe06d443f84250a5e1824090877105e233820dac1b5120a087440241b5801a06d444a841307060dfc3908303098d06d619881b513960482198c00d06621f7c21487bf0a3613ce498821c86630bc4217809111ce0f8c40c85310652087439c89831ad50ca618881c5151a2a82181c00d016a2294235889b0ff9087628d8776836b0034203842912ce1f7a090c0b5114a00341c1837f0c121dc439384c708b211ac67287fc801b06d428b85290a6214bc28d88a1103221fc1d8800d0a862552006c303076210e400683290bbe225c10e84ad02422a8419f43298a220c0a090c439001a00bc198805b065204841ab847d09d50c0e1d88439001a348c19a833d060613cc2d1854300b612b41ab44f38bbe06ac27943f7876210e42548311038a2ab20dac00d036a02d4452870d11420fdc25788a9166a1e2c48689ab05060a744d4883287ef1c34450800d036a02d41c18381112a1b5c203843b08720fdc3ef887f0a3a099c40c8b030ece1c1c3c383f5166a026c454857f10951b5e44a873b10fe1b5c3df473b8e1a228400681b5016a0e141c087a10a0e1cfc39d86f90f1a2cd445484b30ec61d1c3ef8091029e032c3dec2e7005a206a3a3c383070210641fa809701361d1a3d0c70d1142003428a87370fbe099c13288191486212a3a3c9a510951cde1d88091029e0314275812908ea1d8c1a4470d801a06d405a88a5070a0dfc2b487e70b821ef44548757095e12cc49b88950c122c0c203841910fe1f7c048814f01961c34083432988a20f7a0dac347068a0d040248047008617c42fa89df1151009e0c781b4801b00340138347068a0d04024804700860ca443f86d7009a0ff437946d78a3617cc3bb89050ece2c0a194c0b5001a17cc28d87770e761e3459a88a90e72260c39b8027065222941d884e100aa11d41ab85a50c921d1c55385df1066150468f8818801b1cdc01383290dae0ec400684e08daf1cdc0138329068e0d141a08049008e010c36b85f10bea22a43798b7506e62c8a36bc0270e6e0ca45d08737004e0ca405a88a508b211d41ab8b7511522cd43c5890d15620a0c4d54329875a11f427040278e6e02d41c1838106fe101c216843b087222543ef887f062617d4297851d0dae1d9c3b887070f0e1b741fa8b350652026c4548027109615fc40c46d78bea2c0a28ec52f0bea0e0c1c0837f0f42147436b873f06521be464d4737816a229445085690a521cdc44a8347068a0d04024804700860e141bf85f50fce170445487550eae243449b8a5d080e10643ef814f11561394419845909022ba45b84737914210b41fe873711b617cc3dec0b5114a0e141c0837f0f79236e45087370622236c48d88a8801b11d4006491b885a246c3ef82651226212a48dc14f0122139402a80cb08fa2bca46dc0b5114a0e0c1c2837f0c1617c42b4893c91930c4460c47378a4214d4188887e80e7139403984e08bf3120c4a440b591b61efc15080b5129622844e585f91236224421187df029e0e141c0837f05d2082c39b8bd08bf31efc4a588a1016a23242fc898e9297236c1508c15129502d646d82a1016a22a447b84af15a6252a46dc8db1ae61c7246dc7bf11b617cc40c890908b22d846858d04816b225405a84130f7e17fc4e589fe931f272c30440b58f7e22542ff8383070202d4150898f0fbe10644ca889117ae1c2c3758a0f13562282507c7bf0a421dda4c7c7bf0bfe263c203843f10fe14944ffc7a119d5263e3df82a1029e0b8c17481fb0bfe0e0c1c0890900aa116423f80751122016c2068127153e2ef24b0c51b09ed02d605a82a10c5a11dc26989ff097d02d644a80b510fe272c4b08407081a1064448898f0fbd25863df85ff07060e044b087390e7e260c37c8bd7112210e423f862917c20f7a4fbc3b10bc125863bb87be816b12cc3df88950bfe149405a870b0dd61dda05ac37f0f7e149444a841707021e8436b832505e20ca42ff838307ea258405a87de92c31efc44a85ff07060e045eb8891012225823d0c5ff0f41277e25786f292c3283c25d843b12c126ae4d5814f028205443ef876304ca0b84426884a93570ba4449822d1096098c40c499588fe2422464c2a1125a23224c7c09112c311fc1f1494b8c5a2ed44a4c47706ad24962578642923711fc31648db885210743ef893b112123263b786f70a522d62463c4e109d604840a888c580b61d8c2d185de917710fc0a784ea91730a144d542598bf20962301c603171522be308892483df185c0f741138c2e044a00bc0171a251e962a087a4910f047c5fb486582962522429c5fd16d5072e2fe81ca89d3014448044c188fe28d2220c4c10881110e260844282a713040a9448d8982123225ec4c1097912ee26084ba80ab13a402a44e389c60152273c4e700a91396272805489c3138402a44eb89d601520a6c14d00a905460a88054827f04fc02a414182820152254c4a900a911de23b805488eb11d402a414f829e015226bc4d700a910b62168054886b10d402a44338866015221fc43f00a9135626a805489bb137402a44db89b6015226fc4df00a90ebe1d78054876f0edc02a44d989b2))) (q (q (ReplayFast.packedGroup 6 0xa8416d82d9100222d430886510ef21e1c0d688b70be22bfc31c8a051206124c20387e300aa13941b68473077200c429f80cb047a06e2239c2d9157200ac4798195047a06c20d6c6510f0a1a3c3bc86b90c220ab42b587b510e20b2440d884f00ba08d42fb8265115e09cc50287e3019a03440de81bf0376101c47986730cde1b2c040869308e604e436b4027804e06b2450c2cd103623940a882e880d321340a88002804f22cc013898504d614a449888370342099c13187e3109e0b2445b86170bf601a44008285114225ec277817a931f033c068875c930b238c40e826705c6053c3f148e385c20b8c0a088e491470b8c0a48798870b285445641ad9a762072013c9a3116609ac49888370ad60e1431880271002050c04688a305d20b8c0b3820b03f626140348ab90466199c0d680c280d3050c17182e9011a01a42d940278be2185c2948931106e0a1401388b5118a20742fd8263109e25ec2d984e902f60b8c0cc82ad142222b42098cf1139d009e2f88617126220dc2b58651140a101c2128b3f0826220c45688e3004e213a471c5b3015213a46274385934622cc1358529126220dc45b88e310020a144c786110ca21dfc49b838514be213c62488ac870b17dc66882630826207445688b911ca0b341c2498f9262263a471c143011a238c17180691035268e4d188010fc6099442788cb1255268e55780e3134617c42fb88b7109e2d6c16482d505c201c40a949a381c622cc2948931106e18243b4890d0ca2263e45a8967921223dc5da858906aa12324a5c4b30c8d25261d88882928f2abc668493d84c6213a498c29d172d24ae133881c923709944274903916e0994133841916ce213c40e88ad163e1e522c2c34d06aa161247cc3111519239e13287e2843308642ee48db8282054402d48d995ca18d22c1c8b30c5618b45da85770b05231645a82a11a75009e1318265103a1f8c29f80310e9a343401348b9838e1ed4438892f18260b84174886310020ab409689010c2211ac52a81e704120b1410282cb0ef21e0c42788b7144a1ae43c38727046a315413a88531b2a279c45680d1037e22e421288830eea1e942ca88b29173339c266851b072d0eae1da83ab038e22d42a08c4d0bb6059c2c581c50a36291c45b881b0c8922ae4418407084a22a625783fc914f0edc02a48a5854222d226fc3b709be261a450cb95116922262a089f6851f12bc3234225851e0894170815108a51306260862c8b0711dc2c14819809e28e23d7c2670fde1ebc3b68d048f5f208440c82670fde101c3d78889116e103446088958152053c0648891805a213450a488984ce1fbc2988a31053a0a341418843156a21b23d7c82104ce1fbc44784170842230445b80a9184e01343d7874290ff0244062484b850620ce308876a9033099c3f788191a0a101c20e8413116e2304586882184c6216a40cc2670fde1db62fa88c10eda2892402c29f0292224a183c3b10a2a10cc18887fd036a13ac54583068ffb05440a088c48da71b4c3a743f78622306428a83f68fcf124c46447df9ae61d623e1c9c710a1091e15082468cd319a401447a188fa11d4583400d801a22e20f4c00d03d115be006856e8eef00344444567801a159a3aec00d11f1005600680148e8f00345e94137801a04da043c00d010d1cee0068caa8e3b0034633470d801a2f52385c00d16951bf600689468de7003459c46eb801a2caa32bc00d0cad1b2e00686ca8cbb003432e4673801a19ca337c00d0cdd012e006804a8cc7003433146e1801a1b8232cc00d0cb1004e00680128daf0034481457f875a13aa1b0cb3b07760d84250451d82a22132288c057125513ce4d18892866f0ecc19b43838bee1d720c0c465083a18742f9818105920b0c6ba87f5108a2ecc28d82891a2906060c084f3071906062888383059213cc0c045118506060416482c31aea1fd41448844830306041dd841d0be613b4304876911f62df21c1c5f311b20e0a279c28d053a0a0c2f9851b00850e3611682e0870b0b84115821b0719087615088f705c20b8c116821b114e1f0c3244181843a0f1c4288d75070a21641508180870b146c6ba87f50be610743048769121a248c422828d07060a2c4ee43839aea1fd420e86090ed2243423383810c4e02042b888ef105508764d2821d11ca04a43234381883a119437e8608843b146c2f9821c8663189c0b38d00843b10740b0864705ce0b844618493025a0a0c150828d0086202c2338d2c808710742328ce6801b003444888050be6010c20e851b0661010e40285f307020e0c0068891008622542068bd7070a1c2a05ac14100b5010e40285f3016a010c25788a9166a1e3c37588050be608721bfcca10e7d010e402800d112217cc021887f0842149427940438086212c21988050be602d4024826310320dfc40d88a9166a1e3c1c2c6eb04390dfe021884b068e09943ef4347886600c40a780c905ce0d1605388e4808710cc021881900920d06466884d149901261d9815100a9011e0ba818d0dc6329c42688e5005e06c2021c8050a4e0dfc40285f3016a0e141c080430ef224143c3850d166a05f45aa88a8808702d4452800d112209041a380430092011c1a08345053e2dc423882831562244c454437f900a17cc05a88a5043a1ce44c18d1f106605dc38e433597460912198c0b5114a) (ReplayFast.packedGroup 6 0x23ec32a88b7084214bc17b8765108615c452047658caa22dc15388ef101a020423883da8e9b195445b852f0e7e0d2a3a0c2a118fd1cfe2f985f5144a065450888c0879b23ec4c183d507b60ef41df808b079a1b7e0b6875c8d7f14bc699465598fa2f8a2d8cc7d021a223c66e87ab0e85160e37b88ff09f6192c2e34303900e0c0c472456f8c220a1c5bd40b5886602d2239c94b0ec50fee30586091a2a33443b38459076e1e1c5a884e68757116427342d5851a224c63788870ec507fe2098cd0835f0514065407d895627c2013c931106e0b540d7802707561f8c03e881d0eca098c42784f305060a3455a886280fb24c441b8027035e0b541d587e30c3a068429e822d03fe21d4427886300fa16c445b407d8c220a1c11a85f70ae216dc15989a9115e1de435686b90f0e07bc68382730396214c08981bf0b1e167c2ef87490cfa1a7c0c48c5300fa0284532849b12910eae1328267109e20740ca853d1a1a307216ac2d50fc6231449542d5916a009c15088c509e624f440e41af835e1f8c13382d4870b05042588054816b0ec42578049107a02d402a42d5835e1f8c28d85f3103a0e141d58265109e2b9c16488c3185e0b4c16a821d10020a0c146805b116a218c0a88611128d0eae40e822d004d0e1640e81af0fc60fec4418027045e0e1448d422f845e0dc21c2c8b707f6220c28d8027126220dc1c2822d109a238c173856f0282059c4904385916e06bc28d85f3155e18243b4890d004e24c441b822d109a0b8414182a1135222d20d7c3fb1106009c0d783b507560e1440e8473186622da1c2c3ab0b0622dc53983848757213c1d5826310390eae23988b707f6220c01880270a8206bc4988837045a1e9446289bf113218740cf82830b560eaa239c02707f6220c2a0851b126220dc11688c5189a21d40b38863050e291a0d7c3fb1106009c0d788b70b0611cc40e45838a36009c498883702de15bc279893c8adf0a0c1508a47116906be0d7856f103a098c539884e8adf0fec441802708e708b4686810c835f0fec441851b0be6009c1c2881d0a8200c444b856f0bbe06dc0dc805b0b1e05f40b38907035d0e161c2805b0296009c131884f0ec62b9a1c2c931106e11cc2c1851b0be6347c4c1876904c6182442782cb0709160e01388b50ec60a8444c456f8a82278a239c0270b6e160c4988837004e0fec441843f0762053c275805508a20d2440e816f08b2146c2398763025612cc17188b70506291a239c931106e21d4174884b10c50d262a0822d06910fee28d85f3004e24c441b87b510e20c5c02683fb115a11cc4278263103a08b42b788c510ea15c44318287046a184435f8435029e0b9c17482ad053e200436f88ab116e291c31088af02e605b43bc80cf01a2195236fc2ad106e218c143851b0be61b7c272845919cd1b7e24984af116e33c453046bf804e11cc4278263103a15bc462822d10ea218c3088931106e0a1c28d85f3084a22e4668829f1001160e45a82a10b0515be23988e7109d13f614388f088e70fec456851b0be6009c23988b709fa22d4150897b09e61f8c1338d0d103913f61fd88ad062e013428d85f3126220dc30584fd0ed21e2c304840708561f8c50a8d2515b113f62b88983121a347c310881d05060a2c465880088e7269462480ab0fc61d8c2158c2f15ce0a0c14682a1053e218c45a88010c2233442578151107a23321fdc317082e0fec23988b7134a0b2404b825b02fa28dc39f86f9128632da239c5f307f611cc0598027126220dc12c8805100213f4296c28b14c913f601388b50542224c28e88a284b3105c24d825888e7009c49888370fc613cc14182a114ca22d21fdc5f3004e24c441b884f04c620741fd88b7045a09943f188c510ea2994143886287f7213c131881d0616105c23983fa85f305cc17c84fc88e705f4427851b0be6009c498883704ca1f8c11688c5113221d42b88283053e218c400861119a2053c173881b076e00ac43281b102ce0104575837b0dbe1caa1fdc263103a0c2c20b851b004e24c441b87b5146e09943a08739120a1f8c35f89830ece08b4462889910ea15c452f828310c60fec0a78611046a18040b982e704a60ab4551856e80e30a1c305852c804f009c4318071109e098c40e828d00b20b04472892f11cd016617082e300b2239219ac28d0586238a038c02710c624c419a82bd18de0b8c443807111ca08cc0fc825a866b009c0d6c28d10c5009e4598931106e009c0d682830a520a8455a88b4835b009c4598529126220dc40e81ad114a213c11a85f708e618242038aaf084a104c4628883115a194401887790d5a23cc0188d0f047a1d3419a80c905ba26844804335814e0cd447282e691e70ab416d82d90192032c04b823d185a0952452c8b3035a20740138529126220dc47988a50ca21dfc49b8a5f115a240c30485f1059222da481caaf01523422479c529126220dc39685f3070a1824239c769121a19444524385955e104c1c241ad903a009c14188b3126220dc2b581ad054222d430886510ef21dfc3c3872f126e11cc427872d18d22b240b388f304160b9c05f814102a21f8c02d82d3120523ce294893f1916163c4ce88b688e7184429485f704ca28143f18407029e0b9c10588e514760e3c02a84930966072c45b41ad903a009c156828304d622cc4988837053e)) (q (ReplayFast.packedGroup 6 0x16444e40ed80ca0acc08784130bee14d430487710e4e03b2087c28d173503b6209849b17ba04b403282ad05c5027610d890080c7119437d8721148a0d7426480ed026d009603282b3055a126c20985f704ca098c0ae86090ee21c9c031810f004a204c4128293121231ec6428a0b023612e2012c4130936019415682b3013a099413185f702ba18243b887270ece1c1c031810f0ed223ec3c382b905760094150838c804b126c60d83eb05da0a4c41d8165098e0d74025874f04fa22cc012862f121e15242cf8b910bd21d1c1c8860284fb0d741dd83d514e2180a0b2c83b052611641ad880908ce22cc012862e821f1f643e987eb052608b4172812d1a6d018e20985f702ba18243b786f70ee21c9c132809d00ca0ae415d82b309360594031835d0742116426585c7026a1574411855d021e1fda0f1c2991782204a0aec26304ca019415982ad04a2078c37d815d0eca1eca0aec2a10a520e3414c8ab704fa05740408cdb1a7235521c6c813071a21a20f1c49b0e0e2d340f182990f9a1eca1aec6550991059624d87670e0e306c1f582ed0ee21c9c3c381651586180c24a8bc703d3164c5fa8abf06ba131c234813682cb126c3b3870718360fac176876f0dee1dc4393878703d204dc5ee409d84ca098c20985f7013a0594032849b0e0e09445a6435b828625fa140c577159d059603282b3055a078c150816483c7218c3ec80910e81019603287bf04ca098c20985f70a3618243b3878703c50936048880480cb0194131873f0776126c2fb824c80cb1efc1328263082617dc032828118c60272032c5f708261efc032809d8ece33f2032c5f70826099415083bb0f7e126c1f587070f0e318c1768c1b169a1024646863b013a216c2ce850508ce18243b4877111f61c9c1ea84c7099201941ad874690db23ec6aa42818fa6185c39f88130542321414c873d02ba0a04484473f8c16185c39f485b94321f4457a87d8849b273c3c587910df22d3412686e690970eec13184130bee209c305846518c61bec3b3877907aa182427a861e900f00c421e80ca8823104c29a8d2b0821201612287cd82ea00123d9c7d30f1324ec40e47659ae600120f1cc8d03c61cfc3a08765118a20723b2c0910e9b1d6c6b987d28e832adc4098bb9048d1cfe4138c6d140e21aa36fc1bf03761bf2336c9810009195603284c68c1b053c17340638936018a034c00300d2050447282e08bcf08b403482e08ba7266c3f845bb8be217cc4e0880c8b6335d43fa45a1884a18222c2c1951975148e2f9852302de15ac5158d0489872404065428184fa0a041608a0a864b1094153c52f1a2900f6669874111aa00f4153820d851a0834261403d901a21b461b83250c220a9c2c288d3045a266c2d888c1007a0d040a883b705ce17842ee853d0aae140a01ec5a1054e00f42dd83b70ba632f446645bb8b420a9c44788430c3a14bc19688b718fe10b43a186e305b613ac23e84f10b1516c61f582a7007a25143a145a1845a0a9c2a08a43076222242ef85510a06293407e4585854e00f42c28789008e1d0a2c2c6111336210c328877f126e1cbc3bc86b90ada0a9c3e68ac90e5a0ab42948a05132629742f3816d118230d413984f70f2a034406781bf0e76223a192c1a10b0a0c940ac88428b0b234c30882a7007a1fbc2148585111e16840ca853d18fa30722d0c79d0a4a33422c2c03d0fde10a41538a430f3a146c6684325854e00f43f78d870ada1dfc2138937111e10a4564879514ba2302155caeb0f7d0aa621683e2854f216c01e82650fdd06be4c18d7880c30c2c17b87670ed21dc4383890513061b741c38a6d146e141c66e8061064a045c0f989e90b76168201ec60d0552223c3368655116e0aa44478031054e101c20e81af101a11c430e82ab1246189c43682830516210c4da82210e8600f42c289ba8557195445b82a7081a2304154888f080e1d3420e80310e7e1de43bf89050e5e1d0c63e814f0192029c4728c4d036214fc0be818b0a16016c27b830907662e9a153c2a9111e0a9c47d87690e7e1d3430442a78552223c0188655116e16c415381af101a0aac238860d8e8223520d7c08d035d0aae154888f00620aac17885b1054e1834469874d0caa22dc17f82fb0e7e21f43e686090ece241436f80810e8635541eb81551182021c19d46df8552223c2d88031054e19de0a780ca8c1b15041d8833e854f0aa4447874d0caa22dc15582ff05f61cfc153880d08ce1d0446a86090ed2260c486860d0cee0cc42b888ef108519de43e87cd01021d0c43983d702aa0efc3ae44e98aaa02a427445b18552223c32a88b7087e10dc46085b1054e203423386df1aa913a627487b28cdb15c42b48843136a234a198c33109f10a9e39f8655116e023415389d311aa33ec30884a310da059c33b45b18552223c155852909ea234c2d8866d101916c64da88430caa22dc21f84670e82235414586270efe1cbc11685b085570aa444782ab0e9b146c3a6818f0e851d3628d8c7d0f8d19b60468c7d14950aae15584f70e7e19b2155c655116e0a9c40682ab07b61b7e04089ac854f0a9c421857113a62352314c5730aca1b7a155c55d0caa22dc22c84710c522352154c655116e21f43e682f70a5e10843a6876913061d9446a8c7f05520aac421880d19ea15742b98565136e0f323b2c7691306) (ReplayFast.packedGroup 6 0x169e05f87d508562a522cec0bf0faa0b2442185f110721064304859d0a5e20c22cec51b0549164e2a5883711361fcc42682c910860af441683670be2099c3ea809113e620e4298860914be105c080802d1061152e41b852d946232243ea84a184ce203a1b3c2ad0be2185c3b387870c72124c31b8769121a0174417879f05060a8416d884113da188c52a854b08b20d9c2738073076e10b441f883916621282152c1950a7e0a921fec42f07f9141e29b85210e5a203a18cc59517b613dc18c85c08a0b10b41ef41f38a0e142c0f98186891f18b4247862a82bf057c4b44503968a25a226fc25b02c625a225ec8fb048602044ba4405942210144b44495881a10843ea8839112a20c21fec3110b4e0ff409484bc89072d8c517444d8926244a225c0a90862309c0268401142a284427482050256041a075c2870c2213e439587350e5e1ae4355877f04f2076c075862487eb00e401b823507e911262248275089611345d844498d7a1ae4374877908921892220c8db05cd1046117884c880710b41fe43f198a230121dcc9c30ca10e862ef85e10aa2140a1afc1330d0a294a177c1950a7e1cb4152c2c7109a2394531427791aa302c3d7411580b6041c0a6833701920c2456b4103829a00ac03b80cb022a040c275427184e217ac13b4297897e11444268261876e13aa12bc2c704c106ae0a7860d114e213208ac91f09d504060a7843b019502fe3e6811504ae02fc0d580c9080e0d7c0be87bf0be60bbc14b81010b8a222c29083a082030404630835e852f04041af818d0e961efc29282ef0be6045405f82570356030c04080c9080e0d7c0c6817d00060a0c4c68435142a0ab41dc8381054a0a5a1dcc5f3074222ca14bc317009a14942f9834b07421d9c3b4829710110bbe1af818d08061d0a08ac403007a1efc20180bf00060d7c0c6825703560324061822d021a0b9c0dc85170f3a01341568081080e0a0c17783b9022a110444183810c120a943b38769052e1fea177c0bf06be063412b81ab0192040421a874a822b1e740268081080e0ee408a8440852f1e1c47d846705de0f5a08ac6090ece1da43c388fb05de33140134101817e095c0d580c301020d7c0be84030f7e04541b8841102020f64447410187e20d7c0c6896f020210440d580bf00061efc201835f04ae030c0648407022a0dc412e82d90372145c42682ad0bfe0fac040817d0506137c53a829707b201043fd82a307f62232080c3f1017e000c1af82570356030c064811504ba0b64426818d0202219426f896e852f0de414b4411835602fc12b80c9022a10ec01343f59a0e1dda1f8c0bf04ae06ac00187bf08060d7c064840704ba0b640dc85170bfe06340be83f087431654499860883570d7c05f802b0356261a1b8c031087e032208ac7bf04ae02fc001828308060fd41d080310192101c21e837105ce08b446988b3022a25ec46843718bfe0ab442682bd05b20dc466388d310d2145c204c60915ca2c021d0c3a106bd095e1af819104ad0d7e05f800306be239416c8260874306341d04257814a095c504805a87430fac20183a10f7d0fd620187bf08120d7c0be818d08260fd2204c0bf000608ac16c87e087eb14842ff83f18c121d9c49a8742817f027405f43c1882e0c2c29285f31a410ee60268c2707431d2c39482590e850e3623882b486bf06c405f802b130d0d6e21688a8827f053409f805a863f0ecc02d42ed890611dc5a742e5829a0ecc02a42bb89ce139421f83b8857310e41d884ea852f0d341d684e7025612fa125c2650fb107a613287d082f31fc409bcd730e89036e21f8ad480cb024432d874480c70ec42ec4025804a0194159849b0bee018c09b83bb049609444258b4d0e12036c30586e681b721ac06d880a826f018c03282b3026e09940774137821e04dc0b2ca31100104de6428bf081df1f8c3ec82970fa1018e012806505660ab42098063109603bc43580ed851a0162031c26500ca0944125826300c6009415c82bb056617dc09b886b104e22d414680ec826f126c209860b08d604dc39087230e4a1c1c3c3890d126e0fd4652861f0c12152c2dc8505061e1b4c2cf413788d6182c24d841306ba131c09b87070f0e2ccc60d83f107ea329433183c115861bb40f48505074a18241af8ad0826f182c3b387790c122ac430f85bf05160d7c1d286ed0cc61e7c3cd87b50f261e9c0bc8a5080c7104c031816501de0b9409b40ef88d6182c24d83bb022a318c37d872101dd0596031802500ca0acc156849b082617dc435828d026e119c20888d104a2212c5a681650e0e04b459042e580c6009403282b30bee0a0c146886b0c160a662358324826f009c01280ed026e09f61318826826f018c03282b30bee098c4098a070a5a3532076c981048602443f4406380ca0acc08780631a7e09fa031c0650566043c517806501da09f409b86330566043c156829902ca050c012806505720aec24d841304ca1e4c3f187ed0776018a14cc02504c6212c40e427f84c61fc2031c11518c6018a13ec0ed00ca0acc08782ad0936104c2fb87910f1a1be439389370c12098c1288b4d07ea0c7c265812d02ba059611682de82bb204c3f88297103904de03282b3021e0094156849b0bee3294435880b04fe03643b18bad023709943f640ed80ca0acc076886901da0194159810f055a))))) (q (q (q (ReplayFast.packedGroup 6 0x496150848e81bb01bc092882a803b01bc41582a700de20ac048801d029e036c091401d80de20ac00e8843087a28c4146882d056624ec420860b066a1fcc048802514a620e43bc832f0f0e2bec47c83fc803b01bc415801d10360b2c06e8125887a0a9a06ec06f10560a9c01fc091005a130a00ec39f108216dc037882b0bee0074217828f0c8a191c2ab84b519b22a8424483df07ca116404887d5138e080c214852119cd007600e8483176e10e401f84ab08ea0f8c272864908ae024c0a088b101ba0a34170403f88723364550847d07520c7c1f0837d00a2024c01f401d9072104c1cf884100de20ac2fb86470a5215a450281250c22115400e882c89070e7c2db8586824b20e425d8a5f024a1da400e890d11e220b21cfc2a1121223dc5da8479073d0c7e46d84e509d612cc18f441b883a006a202c5210b2d0e7e2a98cd886cf2d743ae4363890a272219dc091100d0cd60718482846f1a7c32c420188561f5420383170ba90436210801b80de20ac09181a10036020408687f31a9a292a0bfc52f0b42106c3b4410d80360204100801b01121f54238806f105617dc4168289021a339a00dc06f105617dc00d817f046e119461887690c1209943ea810d834214a4297883f12da20c46a6810c846f006c037882b0bee08dc41f833508e230c4548433580de20ac3f982a702fe0cd411b883f00de20ac2fb808d01b614a4698860905e706bc3b44237846e210c305817f003601bc41585f7105e08b419a82e705d20ab4141828d16c627b4280838d105a11c43bc877f0f1608d442981cb147e345435c86ff0b1e0eec28b89e702260f6c2ef854d094a0ec438a883105e61b2a19ac06f066a20aa11bc06f105608dc19ac14f054f09943ea423782fe08b411b88390776006c17382e905860a0c5b18c71105908de257817f00de20ac116883d11b6099417387d5103610d41db810282ff01bc415812384c6203a00dc5690ac6006a054c2371659006e091860b107e041c3ea855d00de20ac2fb8263101e25b400d814f11120ba4418828316c611c4153401b80de20ac131880f0246041c3ea85f7105e1e7c012883902fe006c0548cf3148a1b8417882f705fe0efc36784f51062194c18686090676060c4e8417f80de20ac23282630c161bfc3bf862305062c3a091c83f020e1f54037882b1086048c0bf86ff0efe098c407896d113221d4141839d105905fe0918465108620fc08387d500de20ac2fb882f0f3e006c0548cf3148a355437082f105ee0bfc27a83bf10721b3c41886090ca60c343b3890502fe142c131833b101d05fe037882b02fa05fc0c1880f06e61dd2091c843107e041c3ea855d00de20ac131880f12da0cd40a7888905ce20b440d82350c220edc2f081031a6214f421a8a231071041e0378265105502a6236836280df01bc09180a90b8901be091806f108617c4083883106ce02fc202880f107214e41cf412389be01bc42185f1020e20c41b385ff02461dfc3ea8937017e16fc1a5439f869612f43b44123820e048c1b38b63051a0a8441688411a622dfa037c0a90592048c12d89a5023a0a0c14682a1105a2104308806f0faa0e7c2818a05107d01be16489a504b604745b18367054221042388089020e20c4091806f02ce0d9c17b83db04ce1c0440788ff1a5e0652281c2c90b7102a6091806f0152210c1648502873f17d450a883881530e7c2f8810710620d9c283880f0a720d2c3b387070152164a283c123190e01ba1cfc12300de354c12f410789be0e7c091806f058a0b1c28381070faa099c6a641079202041a283c2c9108617c415e882d055a048c41c8b010f161e3448689370bfe1824301859d0faa203c2798537107d12861ba833e820f041c2aa439f89be0b2442182bd105a185c42683b3058a236c156850708660e7c3ea8123009213ac22885eb1ac220fc1a484a08bd70a942504507873e1f542f587690a0e0d9c41c83bb02462d8c150828d108228f441645079072141c301c59d0941141e2d3883f0bea048c28386088bd720e41cf87d50bd623ec1b38b6305422b7442045ff86ce0af44168b630542248c42045eb873e17122d3c2e30b4e0b822e2c7d500d212821cfc39f092904561dd843f00a200b408a8917019512560a7843f112a0b8c17482c9058e213403a82e517f613aa1cfc43f112a20e42fa814f050602fc407812300de0d9c5b182a1051a08f4420882d019618442388d15005a29aa091c367080e108c20e849480df0d9c1cf82ad05920af44268843105a17c430b824105060b645b1897b1082248c2388d150ef21e1c31b858f00de20fc0918537101d01be28b85df076a01bc41881b90b7f14e4407411d823a0b822d3c1410ec502a61b380970152340a1cfc24112f621041b3828316c60a34238882d0c220e7c3ea8a1510720eec2d345b98c1a29cc3b145a792f621041b38bed15b50e7e1cf872d0941152e1b98763025219221cfc36716c625ec420828d105a18442388283073e20fc2a5822d0941152e2f9897b10820a34416861106ce2d8c238828304ce345451e880f0a2e14941dd81b9106220e4017834086cf0d9c281854b101e20dc12280910b27099c3ea454b9a9e0d9e41b889b0fe60b2415e884d108620b42f886170a960a0c15083671082164c407859d0b4e20c421782a5045e20fc34389b90ef1) (q (ReplayFast.packedGroup 6 0x12420e850d045e234430884ed19a108be150822e809305fc10e804905420a8a024c86902fe08d412488b3040220244688611054a1494445801d117a0aec3f5814f06e210fc02484b3016101260a780491036183427288f506050aee56e83830df50a96100880911a221a4308828902fe08d415282650fd6053c3068a0911ca0c0c259834f11ea0aea152c507053a006c45982011012206c15288bd096a0cb444542a58402202423885f70776257c5d8421d84ca1faa0bfc2a50be60a94100880910d222cc42b80bf0fd6125c2868089066a05f40bf82c9043a23441c082d282ff08044048869017e1fac044842311a6185c2b1897b0542059c0348467026618240bf87670ed21dc448288fb0e4e142428584630992166c2c645638402158c40443358402202443488b310ae02fc3f584970a1a108c5aa88d30c2e1e642b142a5840221a44598857017e1fac39682a511160bdc3cc8423040220245bf88d085a70b2416983348ac71c7c468450d840220241428289003626cc468449795be13b4177444b98ea091203fc23b019e020c1e1807f0e1e0fca1a4cd7312dd080614f8c76830f32fc559409d813a2662029c1b1036600c402940d3817e207440f881708961eea03cc6cf0d3e0c340c3850c80170ef424b86150be2123c30485990ece1da43b88787166e23ec393887706922c6c100835d09921964344800b01ca01e43298b7701a5155e3098b648aab000c3f6452d8ce61c5c289c4a706b913d602b82cd0a2211021ffc14f07df2e3400d43158d22238205dc2630fa5000e00180ba845f266c4b340ff85422a6205dc7d704c61d32035c52f06960bdc3b4898303fa13da033c5ef07dd000e26287930fb612f403387e3155e000c3f5806b03ee1f6401080ff017618243b387690f0e260c11787ef16622c5c39682ad109a351402e86eb0cdd08be117806a81ff01ac07f87ef045f0b2418a40ff80061fac2628067155e2b243b3878700d607dc3ec8caf15fd02ee29a851280d7000c1508a7b0fde2dbc27a400380ce000c01082a100d624e4449890901fe25cc05d406b8fa6131455784bd1a0a1da44c1892d15d500860b3897a8007019c3f184c5155e12f40fb822d119e1f643e884670542000c53d82e1025a1fbc156884d0c2e08bc03589530fba110c0108493093605fc02687e502ce29f41ff406780ce2422117c22f1485144e17787dc862b1914169872d0a26169437183148a2719145db85128a0f228447144f58fa61fac00d84df8bf61efa265c8eb0695131648482a113fa17e2261c3b10a2a1ff2208c411054912f62f98aec80cf019c278875a8977281c3ec41eb8b8e07ac2e044b5886612bc02444ad8be634f209fc3b1027d123e46c8608827319cc3498138891310d42ea4483880e1392230c3b11175105630581330936105461d44578d761e2c31f44558ffa178427384ad0ec5074e25581d2806b01b401a4447937e067a20dc29d15de00121fec28b0e050f862b685c282430ec4090433588820cd432343cd8be234444d443a98a6a168209fc13f00a90e7e11a82b313cd0df63c5878f13061bdc0e885c2844b089400d434999de0d7433743479102006a19ec8e90881094e1dd8252844f089c00d433589662392197c83504b50be61ae8cef15350a9e327870a83a701240e942a3854e2404165821b05c109ae26280fa836b0ec428a81b482cb0a840a782e2826f0a8c00d408785ee0bec0434043826e202c0218611034205943fa85d305f20a1c00d416583d205942fb86110ad214a467d85f70a5209ac3fd834b05e70bdc179426b829e0dc4135804f0ccd09ae47282e8808704dc40586110a5209ac14186870ef21ab45b1829d05f21fd42fb823504ca28143e8840700ca2004021836b081a1fec4018329806223cc1a3431f85660ee217cc0bf0b761f44502842b0ff6011c3a242a785c60ba416688e4851f14bc17c4203899a111c26541d183a21b92100c45b07a907d60fa8d4883fb15cc2b288fb0a5e0bdc5af83cc83ab0a1430b8c351a0e263a0c9c3bd08c20f5207cc2f708420f6c38287010d1e23fc6978cdd02e605b42b981d5131e03e20afc21513dd04960e28bcd0c55027604e865e80df0c44571401b80360a0c037882b04c62c3a091c3b3005e0cf2086c19314b1007621984af051e012440d401b803a20dc0928841021a006c20d8831080e108c20687d51072053c0918843016a12bc024881b068e0b9c0fe86488247007441b81251082106c00d84230faa053c2068839080e0434418806f1056057c41f83b109d6015425483490245057e00e8837024a210420d801b08461f540a7840d10720434418806f1056098c407803106e2029c6a6896911ca06c40be83f1031d04960af897a820f10fc33b401d80de20ac00e884105420c7a00ec125003a20c4100806f105617dc101882d0c22041c3ea833501221fcc6688539101e196c4b4420380de20ac146831e824b0074037882b054e037621d85d4803b007441f80dd024a0ec408387d50122053c08080550d8e1cda092c0dd00de20ac092883904060c7e51882a6840701bc4158b6305420a34420882d14aa1dfc39782650faa0244197824507ca059c178899f0651049600e883f00de20ac2fb8413024a21042968b63051a20b43088cd104ca098c3ea880f06761e94480851b0325) (ReplayFast.packedGroup 6 0x18c404e88010342099c682851f00e21f4420389f5101216cc0d5803f80a200fa0f2c571013a20044d484fd0506121c12187f10122085a0e0c09d054213020c0c4f909ee05cc0b68c2282f317c45984177896e124209bc5291a6504763d5800481ab17c4305858f0b4618dc1568440814712543cc409d8f7e05e409b80a3013a202c08e860b0be6146c67d814f01aa0f34141828702ee1fdc25c880881ab0274405811d0c16028c2f9851b19f605e409b87f90f2e101c206842110061fec44a87f503020a0c08789ed148e0acc11a877902e605b422488af0d721e1c054811301a906060a781c1101217ec0c087f1055a0dc41a282de83830ec417483850ec5060628d860b0b2a2bec3c5837d17d105e609b80a3013a202c08e860b0be62d8c28d8cfb029e0fbc4048177080e103421088030ff622543fa82630fe20c0c1108c8700a60ab40be89e5079e316a0bbc5950be618246b0876f055a1bdc5b482de826f1f441e38137021e275a09bc42301460274405811d0c1617cc3cb851b0c121d9c3b48787130624345a184f70c42187c6b782ff0796117c34586f304da3002051c0a3013a202c2b882008147027440580a30ad22022051c1370146090a09bc55d013a202c2b882270e8a05dc0f281c112020fba08ec09d1016203408e8465083a04dc3e8817903ee06042b681e883ef17cc141810f0c22146c68a4181826e1f44406818103d30c544044181901a047420e809d101611945648769122a30c20bcc1370fa2203408e841d013a202c2328b6304f608bc2908ac90ed224342b482a2826f203408e809d101609940c082670fe1047609b88090a42027440585f302f21fd41648b55134a0b4c106811d0fe21fdc10086510efe099c49b87d10c123124206880282f307a413f81371012016402187f6826f027440585f302f20b0c166881b05921fdc3b183b702a21fd430883ef04c608d414387f10a3604dc13286090fa2101c081417983ee05e43fa41f784c61fc4116860d03d105e61648473067904de3b4890d13061d9c2f9851b0ae213dc34583cb0c4902760bc809d10120f1c16882a113f5027609b87f100861fdc04e81f70fa209943fa4137826e0b4613187f4842f099c3e841378a36099c3e88137042605bc2b582d11a8e1cbc4068757133a163c4334137826e0d1c48082c5042e0b82243c10f1a7d11de666882888c72d140bd4295852a0d5a0c7ccb9031d112e32e8566888f114c0a884b8865b0a2c196441b85161052207c28b17290a06140848712110a061508909050218aa1ebc11d04b90a5e14683d7125e08c422941ab829e20643b1860d052e06aa1ebc2e313f224ba1d0c29d06ad0e5e2508076836f111c0db407b80f61a521c4c3a108810e0e024882480030224045808504d2000435a4381877e02141eb43638d32103a043c2ff010d0876048875a838711f41ab40df843a070c06f41c7838e13d200dc41b00350d3e0e38d7c824b071c0924103838e040a10cc21900350d260e3851082b3056400d427b84f6006a0b0c161003503ce0e380f2866b071c6bd4331838e300a194c8ef00350c0e3db801a85db218400d42dd92d6006a0e0c1c10035085e10b801a8083071c02042bb838e162a152c1c70b11070e0e1801a8443088400d417b838e05ea119c1c7046507960f2801a853b15e400d42958b02006a0f0c1e10035087614a801a82ef05dc00d4201853a006a0bfc8b3009220940bf87eb043a08bc15284070842103444588bd112a0802152c7eb05761da44688049104a14c460482a485770124412826310ae34142f885f50eda312445e422f91a210743f5822f0ed2243420e87eb00922094298822f08ca1da41518571054b006c14e8b848547260c5e58330845f0124412853114be098c68288bd10ae17c462488d2843b0e240bf87eb11660874150822f02ca053c17481fb0c56012443c87c512120d8c5da845905da11dc40485490af615f46b4823310d22ae41428939092a020407c888a845f01244128a7b040108760bf88b3083a17cc02488250a4e1fac10e88570f6225ec49c8809010225bc233815b0c1228443b4886d11790876024889c8403098c42b418f92ca006a0bfc04904ce2092086c4210a5e0bdc537834a80b30a3443a80590456114a024c95b045e05fc02488690402202463b8349053a234400d861108d629543bf872f031e1fac05f809110ae09142fb81670ae20c94575888b067614fc48082dd0219063e4348201101205fc1a488d114aa1dfc49b842904ca215c24b86090be217cc4e088d282ff112c0bf8857031e222c169896f18ee08f41a488d111a621a428680bf0fd610ac2f8818d1952145c3048769121a27b40d081590ae2006a0c7c17f10ae011c4b7417f8092112c048821c809305fc10e822f009205fc2fb88b310d20d24468861118ea25bc0c787c715be222c2108562845f1434434413588ce08d43bc87830d721e1c5c08727073e07bc08988530a9a167c1cb8751099a04d432e404990d205fc2fb88b30402202402488d30c2e08bc233841d0692234414484ed1a2908be0bf821d045e22f40248c77050613b421a886911a6185c0bf82350bee22cc1008809054223442b1892308421de444586ad065108be434817f0092234c30b85f71166103428684ed0692158a024c17f0bee22cc43482011012))) (q (ReplayFast.packedGroup 6 0x2441f282f10ae22582072c2a1104e0a344098001103a0804025809d082606ac2da40b584ca2fbc2268810813b027405a881f083206ac261812103c902d63e9809112ae032c09087bc813b12bc04e89f08143194429a89b08097000440e82010542209c1468813009610b440f85f50872205c2b88b0311da13f2025c2830002207401482010542209c146881300961f4c203861108d604cc08789410f06124c3938265102202842178817144e0e0c3088325035617c401e83731321028615088270506000440e8029051a204c02587d308d60994408881f082a00f416484070c2204cc4a189408097184421d843d086211ac40b881f0bea0c92014c29f0085000614182a104020a7c14688270086204c23886110002108c04486c1103e012c050801d01420c5c02586310112108c308847102660e7415a850112821e14340868f04ca04bc07d8811094e00dc01c89a50e2e025c33580290171028604484230c22205c0508133073a278410b40a1902e012c40f8611013e0994408409f895e0b245aa8649040e163c4668441041608c41c1856d0a6a24fa025c08908461844238803d0be22ac41328c8316fe0ad43bc85ed05e21e2c35c811303de012c17b8816809700f455887850d1e17c468a85171022207c18b804b013e28141c1409f88660ec419f83850ec606d43e583890bbe2134103825a809704cc07d80f7006e00e400a801380260d7a000c2a1104e0a34409829f00860804141809f083a06ac1ce87790f0e1ae420e87d308e21e6c40a8115103e012c01e85f117023654050881104d2285435986b70b660ab42b3805d1a0e19cc000860703dd028620e86110be233441ce879b102a14a409a404b903e1074238839d0efe1bfc1c087830e4e1e1435587790d721ab43e986110f3620543188c49102217dc11a8cd10142012c15682af056205dc13c80d1016a2464263835d01ca039c32e8971167a1bd42b383210dfa07641d285bd0a9d02d63188493094e1c6433981a9016a0e0a0bbc471073a1dfc37f83810f0a1a3c3c186110f3620540de826f037e07fc49384a70e2e1c5432981770d9507fe39384710f36205434b835d0f9e1bf40bbc08b08dd012e11a827304ea09540de81bb01a203340c486a10e22144c02540a1846a094408580a104e609d433f867d037603442964115883a11c41ce87790e0e18441e383eb0bea0eec0ff8477154a0c5c08a8c911021045612489a504d2025c35983f30da20c3a04fc7d30542209c14688130c220a7c021847104020a0c3cd881512ae05dc01e85f115621de43bf86b90e0e1bfc1178811046627d42d9881f009e10341dd8a33022a34541c083d504d2000440b86b11a0e0c7433d82b7013e29b2119c827007a08bc408847115621dfc49b85f104660e0c1b58ac9102e101c2068895103d08ce413803d0466207c20683cc846700f42f88a15031e0ab442688170b5a10841fd422f88e22ac43bc87870d721e0c2f886110f36205411a82b3073e072c08983f504ea341c0df849301a2033c117881f094a10d438b871500aa194c365838f05fa15d433a422f8be20d4a113c7490e9e194c388808b1aaa12920e9c7630c1905de1508827051a204c14f804304020f1c0e98503102205dc113881f077608d42fb861108e20a0c3cd8815055a206c02e86e90c221af43bf827304ea18940dd80d1019a112a113c47305cd05de257843500aa139441e83b7075a05da0e9c827008611c41e3838315d21dfc49b8a89103e312425784351022015427285f706da124456281d3102d07f60fe8cf48443059c50d8d4c842f119c1c68adb0e461da42f284cd0c120c841ed419780b6065c197406180c218220f4c4130811028e1b980a282f713bc0bd41e5876216a203ec07d0079063e44884e8828b0514021415b94020312051c4eb17f60152047c08f008502562408042807b063c01e882902de028c0ad8095111e108417b82a10a6218b431584590aba13ec3998661177e0f6a0adc0a3054222dc11082268147235401e81e51051025601e88290a62063c13b803d10520a8404a82670fdd025604a8a31116d025601e882910420f1c10b8043031e00f4414853103d20a844bd893901460204233841d02f602540ad8a11118217d4514422794621fba110c03d04ce20a20a4c1490085085e14f894d0e8507de3d8804283d323540f2c7af0a62302c0c7410f8512269a05ac3730c9102761ad80b5009901c622385a680870274400810f00e2010c3f8826704c61f443fa8091127227cc40588030bea104c0e0c5310535019629785a080870274400804300ca1f42021c4870382010c40441c184ca1fd403884291a7e0a844058487021e15c40d584fd032a14f4521877f183a1fec397893702ce14bc3028608835717cc2b8851b136213f2038c09d100201c440681ab0fe201943e8826505a61fd20d5c071101a043c04e88010342099c13187d10fea02440a7850305922d5408082e703f201b41194071821e027440081ab0fe2099c13187d10fea0244038824283570704405810f03ca1dfc39787790f0e15c404e880100ca121c02187d1101208b40d5824502ce2bac29e81c501aa25641b782ba835709943fa822d1a7e0a0c087823d0e8a1eac0c683cd036610ac2a087fa821f2d8c5c14071821e070440581e50efe24dc39785710be2) (q (ReplayFast.packedGroup 6 0x66420384cf087e0b24424833d8a720cba0ccc14f00aa1144094887f15510416279814f098a0aa442682c7076e015422882d11a3604140cc8aa8863b053c18e8475087606640e980a510fd066621d814f0552213416383b700aa0b4411d8a21142201340cc871a863b0ddc26283ff043e0c74554432f8be227aa14cc299135d0c762628334843f053c01485a705d2087c18e876286530b7419484c5016a1f5c0e1833504010ca61bb89d485bb02d413388110002070a060c54105760ca406082dc8643169c262811f066a0fba05ac26301690c76095813f011a2be218acb4912710c1e2b9846900760bd433c4303943a258c03242fd8a7a23f2035c46700d5018e28a806285cb02541f1401f803e2e8214ec127080108662c7803c82a70a7410c40e381c6054a16cc0e309190106071804080871214021413b8276010a082c1050085051e0a380428287050c02142d78916010a148c29100850236046804281b3036402142d38c620b5a07ec63101f90b4631884be807b190c01e42cd8c8e00f2165c64500790b26324803c858712cc01e42b78a8a00f215ac2cd00790ac6165803c855f0b0c01e42a9859200f2151c5ab00790a7e1b9803c8537190401e40f9850a03e2097c285025d0a6648682a280d7108403542938c1e1122075c57101d50a2614283f481e70a4c07940a38b9e028a13fc5f1091d07a62fa81e880ff026403f427b8a6e15ba0fec46703f909de1fb830683af18640eb413f887e04fa137c2c90821001e003866884db182c31b4251883e113a111c561044508f62f88c3e847710fc44a41ed887e0b920abc1ed02ad0076215801c846717742ec88970a7508be21d83e8842f12ac01e40fb81ee03ec01c898e83ff0f5c12d41fd811204cc07d405f80be32b2090c4af0079005627687be802708b4090400b88b6002a004c60b0846119431187830e4e17c43bc878710ee1dfc37f87850d1e1ae41338b7f1906022409985ed042e03dc07d81ef002a002400941e58cb21bf432981bf04762c420eec2f70816288a084c1090085075e2b28cb2838f213416c83b70bc1070e449851d0b4d04be0ee81d700761b7a08ac43d0229037e23d804280e30a340384093973e1d7200ec42916ce04bc049847506ae071406f888d003a00f42f8842916ce04bc240804301661df4203804d080602b424984b109a601e4445820d07de1d8c42f828513520b9c3bc82ad17e504be0498b67080e2e8206fc42916ce101c049847f1741024e2038b6701661df4214847d069a007401e812f111a001415483df01260bc406f801b0ae226a43bf872f12c21efa06fc043111a0a2c14480df10bd04be5b3842908fa242200ec429080e071c257801d16ce0d6c02681c3025e01cc272881b11b6151c32441c38a8a249200ec429003a071a0acc26510a104be23a81c280f301e40f2803c80f3001403c826704ca20442d88c79140e04ba03cc1550a4217cc20c842b0852099c44d80430492165430581590ada0a2c5ef8b8f0c4208541078779120a1e1c03c8b1d15f61bc438b811907460d0c252412f82aa1064215826704ca20443d1884513020a24097820083cb108c2148027038e0d6c00e804c838f1064214826704ca207c1698850837b0a3417141b5847608e40078652833b06fc39d419788322142078c3bb05ee108427d87350e661aac33089771ab60f54045808501e2076c0bcc1bd037e1d720bbc421130607f209ac1730c5104860a782e881cf08b444440e58aca13e2069c90d07061a1c1458158813f02d4408409d8126010a025c001129a1cf2000c001103a0a0c01482a104020a3441388130c2202741c186510efe24dc02588170a6a02dc30485f10bea00f440f809f0bee204204fc56d013e312421387d2816f205c21280e480970a84413809d0706080414688130ca21dfc49b872f0ef21e1c0258001103a0a0c05b81211592039c06987d308521cf440f8249062e0e0c3cd8155025e00f40e384b5032d04be29085f30ca21de43c389050ada0ee40bc859517be0adc03c82150cb1048608a8121103e2324249873d0d92066401e825b0be233da090c3eb0f521cf208ac03f0b65034e56484190fa6024465a8244816f0a84413809d0706080414688130ca21dfc397804b0002207440882650fa6039c54240b584ca1f4a04ec7bf016a0c5c14688130542209c1008001016e027440881ab082610a406987d2813b027401e804b0542209c1008001103a0a0c4d482650efe1f4c39780e6816f027401e82a1104e0a3440982010052000440e82830f3620542b881ab1352146c3c2877f148e1a3c397816702e605b427b824505e2020404887d3083202dc40f850508b211f423a80fb01ee2c9c1b28549131d02d604e803d0542209c1008001103a0a0c40b80b501ca043e1e687be81cb205c20b842b103e12243e940b5813a00f42f8828d10260a84413861100520a0c14c409d8002207405a87d3013a012c2ea40b5813a205c14688130542209c1008029085602d41b9857109fa09943c188110e4e0b245aa89a5033626442a5849317de110205ac81708560a3440982a1104e18440148001103a0a0c2f985ad009a33441ad881f04ca20445aa817d07810276025828d10260a8441382010052000440e809d14aa1dfc3c1872f0e4e039440f819d01ce1f4c21480b481cf) (ReplayFast.packedGroup 6 0xd40a7802905c500d6083816f0a6202c415782a9060e2ecc01a82ed029a217442b42ed880e10ec21f802703662122083c0b105da041c3eb40c991b602ee15182c0816309f405d85f70492098c3e9814f006a030c000828b10260b8c1748611056a06643b1807500da0e0c502840700aa032409080b0829b0ad43b1814c85970adc16540bb81760bb6100814f05d90df623e857e829b053c15a8199076e053409081a4837b053c21d887f009e00fc24480b0820f08040ff40c3855e06f201ac029029202340f0810705c62be401a80c286ef02c41b84353880e0d4c060414d829a229a1a9c3b106a622221bac28b08460ff423885e5022d023e047880686e71efc030c4210a520182196c52906bd06ce238832d0bd206ca1b6c6bf0ed10dae1e484f6828b051404680da86cb0004518435f88e20d7a0d9c57103650d7e20685f50ad20a621aec4c50fd90d3e1a7835b8552293446d435380661382031c3b10a2a018c01988c6869f0aa41a6c2e706430c844724347845a14f40c5434583320b2a176c2e905c60ad4176434383062bc2079cccb01e6227a021c04316510cc615a81990ec6333a0adc28304020a341984107829e10fc0ad8106840f024419d8206834b0694275403f887a00fa19fc02902860b8c17482b50ec50cf616482c303a50ce629085951592295c1f04333828e0b7a197c8d701b2016a0c5c29f0bbe0edc0c5432b808e00120ffc2a903fd0ca60a88bc285b324243158bb5069e0b62190c2c305990c76304845909050be60a7805485b71d9c3c387710e4e21dc17c418b83320b6a094c14f017e10fc1b880b102521392053c435029e00c41b884ef014e2394029818b00b60ecc432804106ea0de41fc84e28627023411f430790b20a1c42242fd87220c1a172c23105cd0b6e14f82ca85830aa416542bf85520b9a15dc0bf104e0aec52d87691306280a15dc5f10bea0aa450a88be85630a3464c429d880e253a12bc09d0485025604e8095149d089604e82e4840f10ec4a74127804a13fc45f4109812a0f9c6b88108820b0a0c33641038a821d7c062c1751acd01f608184c50066039c446810500fa108424488b480fb04142628739024e1b64357803301ce223429780bf10b217dc0a7822d05ce004c1ff82970912031443588b500fa08d417b838f038b0cac47941058e72049c01980e70209049e262803301ce223411684db086a177417e88bf0b1e0c2c2564103898a00cc073888d08b223ec0818407087610d445a82bf117d040e01980e70206041608280c507fd040e0a7822d05ce040c095829c820702fc0a7822d05ce00cc073807d09a20edc02d82090bb629fc29e407d83a61d8c0a784c5006601542ee81210412016c1698225020601f2082c14f0ec60b9c26281a5075a049c0828858834b00cc02a85dd08a20b4414d41278492053c1db81270162310a093c763029e0b9c1db805b04120664262845310d6185c11a8205117e0c4c4e6888d082e175412988b4818b053c051822d05ce131405f88590066039c446812b056a0b04093886b018a08d430b80810baa001445a84010f56077445f40a3898a1164413853102de07140a7826310b2028c1d8843f0476015445f81a5025604a412b860d10fe0314064817d041622d40408023034e1a946aa41a588a21d8c16881a4814713140e2882704c621640e1816f0a62116444680a3080e10ec21a88b5117e0bdc1dd89968147053c01988190ec6074c08281c7159614ec2878a110145071626282dd0fd9068e46d82b1034506ce17b8bba8347134c0d188da827f11d41bb813f0741067e0e282ba81832d9c21087dc80fb209c1318858806703042e485cd00fa13141bb855105b606cc1038033063a067c14f431d8aa217242e684c505b606cc10380fd0671067e0b1819e85b70aec64340c18aa601f41bb84c5045a0b6c46d84dd0bbe030415d820502c10b6e26282bb07dd07860a4802905d1066615a82b100b506462a083b112a9030e06580c3086a02c20c6c60b17cd045e6c586088067066408b807d06ee1164262822d0bce0a0c0d28033055a0b6c13781950322124c0c685f1003a1fb46208ab0832b14f40ca81b2832301f42f38117033200cc16d884d076e015420384c504de08b40d2828306ee11640c6c191031a1ca43af8525065d064611681b30a2e0cbc3af83ef09e20aea019c22d05ce11040a881410322248401941a585520b9c22084d303470a8c164419980fa179c0f08377027f13142a982ba825f1cc43f64117817e01f6194807d029e0ddc262821f00020ba43b185d7033210ec1908aa880fb0ca40a78459098a098c18e88590b620ffc145833f027e01f4203811700aa0edc1d88849188610840588489004d045e1bb845119f101f622c832904c60c742d884c510b20ffc145833f027e1d8c0a7837700fa045c02a8451160e2aa42a880910bbe04041f283330ba9045e2628859076e0ec402d8849067a0ac203ec4590652098c18e85b1098a21641ff828b067e04fc2ae8297176618943c286ab0ef224143838845108e1e8c1bb843b087e10d44278aa91092244442884450a720eec197807d05620e1c185805b0a160fcc02e81a3034a045c097413f898a21640a78057009e0ad40958127027e21246218539080e0cba19fc4c510b20ffc145837708b218340e985cd0bae)))) (q (q (ReplayFast.packedGroup 6 0x24ec013402b803e00b42f985190ad600c40158827007e0a2c03b8407083a35fc40e403f806200ac4138001003e00b428c856b0626059c11080670e5e10743bf84fd02b900ae0188001003e00b42b585b7121200ac01f806180020c4c16b8167103a1074033403f85b200fc1a2402d803e0184016807300be2344043c571051611ac5f28d1e80bf0a5c131805f01072164041884480e7242415081ff04c6215c4a8845106620b8c17082c9027a22c2016c5f30a3600c4030801f07060a5c4098285005a209c01ec57100ee101c20e8d7f004d00b60188383000213cc408829710261e6c40a85f300c2007c48488f7176a11642ae8577164e114423c881d083a09040b380730776207c21b82cd007a06642e485cd0b96052c016839681070a14235883280c30cfc0148a3102fd017e05d82a912020b94534805a8063007c02f81a100620e0c3b2806102ce2f8c00f805f034200c41c18765062e02fc01a802680c30c5c05f80350ad63194397877f1b0e093445a40358be614642b58467083a2b2403380770ece1da43b8816d02e61f2443d88590e0e241447d8bff0e4e06141c082fb0352193c366866f0b5e00d424c830d06cd00c601880bf045a15040db89bf05461f042ed405f806202fc0d0814300be0e0c2b58029011a0c4c0658167080e019a02fc22d0a8201841734049877a064c30d8b2480770bdc2338cdd17761cac39a87330e5e17a41de83bf0d721aac3308a1d011600ec0bc827904e6012407480cd03ea05b40ec805f03c900ee01d839106d101260ed80e904f1001e2f985290ad610a40998ac900ce1d9c3b987690ee21dbc0b68173120a199447d89830e4e1bdc27b88df02be021c0c08301000e020c36280b90d861a6c1328048810f021c58240778ae20a2c235811680eb107414c40738a362eec17f82fb046a2bac39587330ce21a2c330861b07020d0c3ae40678a3617cc516406193b606da024c1f301320c3201ac10b093a18f2017c0df1855007e262801e805718ac5da85510549007e01a834f006a007c42c802b0236053c1a6402b806a007c42c82af033221ac1948235018600bc090811b0402054442c85f70f9200ac21a81ed11e613940de888d0d5e11640bb88b4805f0664194820101860a0c15a88e5005e2164157886b02a217dc132835d00560ddc664814d111a22d40338073075e01841db804880c322fc43d87c90ad6018401e82b716a6111407881670362143c0dc407382a2219427383790081019e45f88b504020ad4472819902a21f2414d84d5020e17741b98048805f14a40528048803f00d4017801f06b60c8415f401f805e00d40338049045a0294220860d05ce015c15180770292068c164812109ae13643be85dd00e601d4132801f109101d63ee801f8366007c0134073845a1774164821700e9019e017803500ce03b40b08073059a053c145812109a6135c48880b1140a18441258bb2816315a42948ae1004e1efc03c87d909fa2d043bf4073851615a4294802f006a0b9c171820b11ca0b0c164858f07c224fc3aa87570bc6243449b831d02b5019e190814905cd00be01a82b5033223940a88067020202c42b8828b005e01241a380a5076e17cc02a84e7080e116408b402f820202c4145857100ce06640a882b505520abc01a8529005e01cc2038435086610b4013837503661f72039c07300aa11641c786270f021bdc10c85c080cf06640a8805d006a0ad447282a9055e0ab42498121042e0a6c488832905060404058802f00920d1c05283b7032217740d28407020e019c0ac80eb04ca212463c830b001e01fc42387a303421f04278816302aa2c1c0d8864d0c9e0d6401186ed0d3a0e9c1bf81f281d7099442240678ae201743ed87930fae1f643f287dd0c2208d41858c930526180403383c30eb613c40b1835703620d6401180eb02e61d7432781bf0dde09cc1d386db0d7903ae075819d064d041e4728a7506f60102017c329050624440178107140a09940cb410784ca2eca017c571122205444728107004e05343ec8153087200ba0a9c77d01421f720a6c1510299041e2948911065a11c43f281070531053621d8cc8820f101c6644101818600d2064c27304ea06ec0ab80cd046d030e15a88e503c101de1518190805f0ecc01784eb00ee11f402040b1833200d410083288073099c4134035806a00e41328811000207fa052c5170a36062a03ac153052900e613380358162041c01a835d10b2053c15482e70072234405180a480730aa40a782e7104e16dc2b5834904b6285412e81f9117e025c02d807500da030c02a84930071030e203843b087e22d415d888c807314c40658091116a2d345e78708806b041c05880350fa61f5c15480390fd607fc10682830fb2184406482e70ec60b0c164829f0ba20eac3b54039897a0aa40b785310ae2084c0ff820d04b600a414187d902fa30240e086110ca209ec351893f0d521e040d3858f007200dc19182c90b06048457040358162053c01a88110552000417140a583a60cf416185d109cd00d60a78107016214c401a814d018608a4173825b04ba07e4052805b03a601b40bf8091020108a642b82ed0c1a074c19e82c30ba20be2061c16f0a6215c41098c090eaa08a42e1838f0b1e0b2409082c10516053c42882ed01860d7c2758bb3004e1e845c982ca829b) (q (ReplayFast.packedGroup 6 0x1ae423585f10c160c942b8851b079a2bac00c82eb02ce281c5f182450fb21f74040821d0a8203143eb82b303960a241354037845a1f8c4418541189a059c15540258012009401b802704ce0a044134037804a002401080370f7d012e3d5875e806f09940998429003e17c428d86090ece1dcc3b8876f120a1e1c34787270032117401b887b10b20ac44358b1700c2012c4464061845a040a01bc429003e04cc2f8851b0c121dc4393845d0ece241400c876913061dcc34787870ede08b405982a11ae600dc030824105aa242c4ae8167055a1ca43898b1701ca07a417e807480c308b41508076806f150411682a100e6215417083b5023e038a018c285006d0096004802500f6018403580310f7d01ee3f180ff0fd900c6004807b006228c445a407b82de146c0048021003e17c414682a10f9221ec45a808310d6024430b89f3117e126c209825904fe1824033888d0b361da42b9843d05b6260c22c838b133d01ae40e83650fa5018613187d300731e244134025801223143b2801f0fda02fc42c80251a8222fa01bc23505660e7c03088528013008400f85f1083a119c035813301120c0c1b180390ae2182c1458a531b020ff44a0897904ca1e1417d849f0d1e07f407b803700120e9434680d6807301ac010803901660f1c1338315104d00e63df806b003e008401c813308ce02241b185f1060602cc20e83c70a3618243b8872704a21324249807b08860134494407b871e007c2a08073845a25542f082e10aa2082407e40398042007c2f8806b01120c0c150888d007204cc233808906c60a8445f854104ca21641a08c6d198d01ae010806b0516007c20e810e80d71554010807b00d61efc279829704861074233801f0be2146c304876911f60e043b389050032011c4c1855b010225c458d82ff00e620444228169012501ce20e8467003e17c428d86090ed223ec1c08767120a006402386b900e6098c4094073850a05e41cf406b88ce107400f85f105060a34150800110d61f2443d85311a0a185c03587670ed2223435c8b8111f6260c023838102e22e7c0bc807305b60e7c0b4849b10b21dec45f407b803e17c411687650f9201ac6bb4021804200a403d80850486027449540858052090c0148021013a34ea03dc0290042090c017c08d013a1f8a010c01f0042182c2b885f1083a33ec0e0851b0a5e00a41218029011a00bc1328ce909de1cf45218728805f1f4c3d5875a80431efc010802f0ebe00a44c08038804300bc0108429005224b4033402f805207dc3f68909176a00bc47b407790aa0b84079811f05a60144071404b84b20bf40258075850a007c30b87870d721b8432b81b50d1607bc1e2807b0dfa033c07a4073803e119c5c0817107021d72030c54d03a9012e2cd81d6808f15cc1a8401f803e006a01fc5310ae205bc21284a3051611ac299403b85162ff201ac23501920952016c81d017e213a015c36f033e176a00fc7bf003e00ac01a802d0076021c5ab403b805207fc1318ce8805b17cc28d80350056007c01f83830ad600b400380771b0e0a2c23584070852109455788dd0ef21e143bf87810fa61f6c3c987dd0d722414347872f0dee2ff4634815f010208740b3816d008e02b425d87d70612184411a81850a161b5c1278131052609cc0e48404800f15ac28d87c90fda21ec2148133000e2b24033839b001e1d9c3b8876f02ce05b435c87270dee0bf45038bdd0406057c2e085c703d625f443585910392263c37e811904e100b600f802b006a00fc1c1856b0be6146c024805f085200ec0d5816700c200b4025815c805b00a411f804b0b620274016886280c3146c00f85f304ca017e01487d300961f8c04e8c93047d012e2328074809300a464c8826807f17cc28d803f009610a403b88270092017c42c40498be6146c21480770091017e132804b807e17cc28d87d30fda15c403b828b08d6101c2128aaf11ba189c3ee87790a822ff4482821d008e05d40568d17183900fe014803f03fe027a024c2a918b900fe014803f045623940cc813b05c500fe01482e1007e0ba201ac02b054207fc01a826716f100fe0a38198806b1d94025402d85220abc1678a0d01b20cbc47283328057007c015803f005a05bc01a84250a4600ec468805f067d00d60b7804d111a15c4033841d0826098c4418885184e2122016c03f0056007c28d85f3005a205c4138001084a15c403b806702ce0c4a016c5f30a3600fc015801f005a0e0c2b58035084a0ea41cd80670ece1da43b78167120a260c37b8cdd0b8e082c029817d146e00f403b88b5009222fa01ec029062500d600f802d070615ac05f85f30a3600fc015888d007a00d403b8883080e024402487ff018d00f600f8029011a0c4c0b38067083a0a74441402d817e17cc28d803f0056007c19f8297007a109403b87c910f62164435802d004e024432d85f30a36109403b875e809310c42ea403d92fa00f4446403f803e0a840ff803f009224ec16c82630b6101263b282a1007e23dc2ae89090056007c40b8061084a0b64033809102ce091a01fc33105c227e4171403b8ae2019a016c235050a10942f9851b08ce0bdc0bb80490e721b6401d85730aca03e4042808b026a1d740bc8d2f03061562015c01f005a15ac015851f0a461cbc20e841304c61dfc01881f71b0e22fc0c788588063) (ReplayFast.packedGroup 6 0x25ec0b38d730022000c2148032807f019c3b0403380ce1e543944011817e1d62005c00b104e046c43d87c90f7e0164019886b02ce00fa005c00b002100c62cc8cc080230994001400b803e00242db80150be2004440a879b03ee00e420e800b0c12059c0b987670ed2078c35c8787008e00c2008cd730e2600443df803302ce00fc0f1404d8012007c2b585f106da0192012c01f0be200242db80150c121dbc37b8769130615ac2ca80670b8600942e0404b84ca0d72022c5b7002a286a020c0090446007a01fc01f001216542db80150be215ac30b82b3030e2c4c01bc17d0416014a019c009003e16dc00a856b1a8e319410782150e561cbc48287870eae2acc4ec824f072a1c32005c0090ad616dc00a801f0be21074304876913060bac005876f0dee057c02387670f0e128c2af86eb165e011438e402f851607da00bc01701e60592015c01f0c160024343877f0e5e15ac2ca85191726322c5c7802589ee05cc10a864a804701bc5304021803e17f430580090d0e1de43c38b9319162bec054816d02e6085415340178542053c0b282e9069207ec16940138542125418a400f8012146400f85950ad61cac3a9877918d2073c4f6400d8286023a004c009001a005400f83830c16103c004838303ee0092004c00d0ae21874004801f002602cc00785f1003a008414589ed079a1de43bf8787126e182416e8517045a0354015400f8012004c059800f004e005c16e400f801a007c010828b002602cc0048423079a003c16e40218012004c05982dd045a0782009c01f001a182c01080230fa614c42078009001a15c401080230fa605bc298801f0be200cc3ee8013004e0524014802f021100ce0198009098600dc01384390572018c1be84750a860d5a01bc009006609dc01080230fa6003400f85f115c20702019c02100461f4c0b7800d003e1874004812f0506098c0e18ce8804700840048297043e008c01980dd004d00ce006801f051626a43bf89370e5e1e14355868f0ef21e1c35c85f10ae20024238810d0f5a21bc42f881702de14c46828211173e05ac27d8a4905f60f4408981ef027203ea011c00d003e0024010821f051626a43bc8787029e17c4305843f0762118402a84590926298431a82ad0b1e169c031876b0001008600481a1045a01c40f080210fb2008c01380170fba047400f85f1001a0a2c4d4877f126e14bc30487db0f261cbc3bc8787120a1ae42b8861d025e0a3c27b816d05ea0c6c01881f304d21a6c3584023801201c401087d9001a007c11681e1051626a43bf872f0ef21e1c2f8860b0ae20f1c67a87dd0322003c2c781ab0c6a124c1a94021801a007c004822d03c20a2c4d487790f0e01c42f8814f017e1834156826d0b1e06440108207004d008600f85f1001a0a2c4d487790f0e2984136855b0efe1cbc37f86b90c1615c40048471021a1eb442f88491a0e08d41cf8275022607bc0df80cf01a2089c2cf851b03560dac374401385ee24741a5400d801200340bf899511a10036004801301660b7408e8009098a00340138017002602cc026826510b20084011814111b602bc4c540238012070c11681e1098a007c173884d058e0b141db81a500460b44273803308fa0f740e3804101c20912011c01f06aa0cd407e8232804313142168403068212a40a8875f06fa13c45a940178012131400f83b10322039c09f8439066a154415c84e11542050428282d0801b0024262822d00260034132885918da0652007c071045a0ec4261819101ce290c17380330b46139c09582d2801b002400f822d03c2004c0448423098a01c4435861712fa068443d87c90be2146c132885900422234007800d0682213445f8441061607741ec81e700fe08e400b400d85ee146c02e8051009e05441db8441055a003427b80230aca124c1d580f8801b007c39587330d72198400685ed1989008e28d801f0c2e17c427b899f0aba15cc2b2816d039a08cc4c7858f08ae09c2010c22d03c2022421180e70a8209bc2ae844105ce015c4c58989025a248404b802302ce02e43418aea802700241ae814f0026009c21d809106fa032c69380a308c20c141174013803e0024262835d052e21ac30b814f0be2004c051882708c205bc01b827d10b216cc0108051009e0edc11883eb0882139c156849305a20cd422a85dd0b1e143c31f825f0f22025c37c8b4c806f131444688270a62007c2f884cb1a5d00861ae84c5117e044421a82611885004e00f84c5052e21ac30b85f10096131403e8461111a108414b886b017e216411a801304a622fa009c07d08c20134262888d05ee1084297829710d602fc42c8235045a1834009814f086a13ac272838f076e12c402d80210e561ccc35686dd0389008610282f7133e059c05e8244801300241c18025001200840bf838303ee021c01f82631116045442b402180120e0c010802584ce1faa010c00911a224ec0bf4009803e17c40108009004a182c145846b14a60c943c18727006e0184214841b04ce0f345f7881d102e1f9c40f4061806e0a2c00f860b19da01aa01bc28b003e294c3c1872708d617c43058325006e10a420d8265079a2fbc3d5849300c21ca452188c910a101864418a43109d00de145801f14a61dfc397846b0be2182c1928571006e1efc116828b003e294c3bf872f0f0a1a3c3bc8787120a))) (q (q (ReplayFast.packedGroup 5 0x1b419b400d800a027c003c00711061f8c00682ef12350036003801f001216dc2b5801500060044305800f00561e1c141828b050e2bec0a48863055a009a003c01f001216dc2b580150006004430585f1000e1f740608375140a00a40a482870042217c2c282651091001e001800d05060a2c0a4802105de16c41328003001a0a0c14582870292008401780070fb1009e01382de80630ab422985570c7201741b04007803e17c400485b7002a18243538006805f14fc0a4840708462b843ec8311004e0b7c0918452804f08ac10d832e8043007c001860b001216dc00a856b0b2a003c3c38afb055a0b7c105833907c22eac3aa83cf1985003600f80030c1600242f88687140a1de4203842315c21e1c00682ef00461f5c15682b301da1f62006c01f0006182c2f88009140a108c3c987db0d0e1de40108b1f0fad00160028365017e00242b585b7002a007c0018091001a212402c885f063e1efa006c43d00760032002c003001216dc00a856b003e00440028817103a00bc3cd8815003e000c30580090be22814206881f0476204401087be800b007c00485b70ad600540018011000a220c01780bf000a212443787ad000600846b14005800605141458027000a05d40ef4027803e000c30580090d0e1dfc39785b707e2322c66b80368023182c2f88cfb004d002e00f80030c1617c40048a0503a20ce2001c009003e137c0018009003e16dc00a85f10066002c01887ec801700cc0018009003e16dc00a85f10542002c1ae842b0c120044092400b8006007c2f8806500221d94005403380060c5c004801f0b6e00542f8856b006600e46ab80dd116900e6019814f0012007c2db80150ad60a840b282e9055a03cc105876500162c54409403380060c5c00f8033104e013405f88c510b202440934033801215ac00f85f1000601943b481370eca00e2018c42b002f182400887be8027002400f85b7002a00c2008c76f0dee1da44c18767120a002400f85b7002a15ac18c400b854205ec12040038012007c26f80030016004440b8827000220444ca8013092a010a008c00b0022223419588588023002c00182a100d21f7a005c0030016209c4468011116a012c0a7833a8023002c44688270006007c00485b7002a17c402583c70b6e053c0a280db01021d7c63680a7117e1034304876911f6355422c81288017000c12480090b6e007c00580170169002e001804b05420ca46b9814f0cce0dc439440078ed2260c02280088007000c00484df003d000e004800b0006209c446885905de02fc00380488007002c0018d3512f5000e004856b1ae600443ef897b02ce000c46e803e8007) (ReplayFast.packedGroup 4 0xa1c0ae4001800a002c3e98001102e001c00f80030c1600242db85f1085201e420c881f012a2324069849304ca1e2c530824110220ab4231400b800e007c001860b0be200240058a0505060a2c12b400b8016001c0018407044a0a2c2038005000e002c006800f003a106413282ef0f85003e003800b080e0894002800d0fba0bbc3eb800f09761f640ba828d043a090a007c793003e000c30580090d0e1e0437b80130ad616dc00a877f0e5e0bac3bc87870d721ab420385f1138a0acc11a80410046341c45787e501a20fb462980350312085434e8a3b07321b2a006c3c700060024015802505160a1c03c80ee80171efc002801f0006182c00485b7002a17c42b58595001e24143c38bdb156600645c88b1d15f60c340f8849f0daa197410a8339173210a4145805e800f001400f80030c1600242db80150be215ac0088007102a1e6c000881d0fa6108c1ba823d031a28140a487670ed21dbc22f846d050e1c1c3c388fb13061bdc0d788130016004c1e9800d103e00c416f820b0692171c58c86cb0d9a1bbc18783a314da017404b809b00b61ee4408400d803e00242db856b002a000c0088005000e20743e985f1084608f43b481af05e2260c005860b140a0a1c40983750292000440b84330622003465d82bd137a02ac0cd82df00b6)) (q (ReplayFast.packedGroup 3 0x2814145815d000e0bcc3044007862e108405b881c800b007c001860b001217c40028105140900160028001003e000c3058009080e1094112828b0d0e002c3df40058002007c00485b7002a17c400b8003000210ac21080070516101c000842b0842105c456801f0012000c3f18007005a1ed43058687001600140d68d3a80171dfc3978779120a000c004801f17b60c6c29540078fc6343401e4005803e000c30580090d0e1e0437b80130ad616dc00a877f0e5e0bac3bc87870d721ab400085f1138a0acc11a8493115e044c20080d10726025c5f582150069000600f80030c1600242f88007078e002c0008a050516) (ReplayFast.packedGroup 0 0xd8009003e137c00f80030c1600242db80150be2000400280070142))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h50 h58 h60 h64 h66 h73 h90 h96 h113 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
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
  have good : Claims4 f s2226918 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3971,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1169 71),(R (R Z2219 u105 105) u123 123),(R u57 Z3014 57)⟩,⟨⟨Z440,Z4104,Z440,Z440⟩,(R (R Z1498 u89 89) u125 125),Z2368,Z3433⟩,⟨Z695,Z1734,(R (R u50 Z2567 50) u58 58),Z3712⟩,⟨Z921,(R u37 (R u7 Z1971 7) 37),Z2795,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3992,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u96 Z1219 96),(R u60 Z2237 60),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z515,Z4124,Z515,Z515⟩,(R u96 (R u90 Z1539 90) 96),Z2394,Z3505⟩,⟨(R u71 Z740 71),Z1830,(R u60 Z2652 60),Z3758⟩,⟨Z970,Z2031,Z2830,Z3902⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4015,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R (R (R u90 (R Z1336 u89 89) 90) u92 92) u122 122),(R Z2270 u124 124),Z3257⟩,⟨⟨Z583,Z4146,Z583,Z583⟩,(R u96 Z1582 96),Z2435,Z3613⟩,⟨(R u96 Z794 96),(R u37 Z1873 37),Z2692,Z3792⟩,⟨Z1050,(R u57 Z2076 57),(R Z2880 u64 64),Z3929⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4055,(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1392 u92 92) u123 123),Z2336,Z3337⟩,⟨(R (R Z651 u69 69) u73 73),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R Z2482 u128 128),Z3665⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),Z2757,Z3837⟩,⟨Z1120,(R Z2165 u105 105),(R Z2911 u128 128),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3976,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1175 71),Z2224,(R (R u60 (R Z3073 u58 58) 60) u64 64)⟩,⟨⟨Z453,Z4109,Z453,Z453⟩,Z1510,Z2373,Z3443⟩,⟨Z704,Z1765,(R Z2616 u49 49),Z3718⟩,⟨Z940,(R u101 (R u71 Z1997 71) 101),(R Z2802 u114 114),Z3881⟩⟩,⟨⟨⟨Z164,Z3998,Z164,Z164⟩,Z1224,(R u60 Z2242 60),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z529,Z4130,Z529,Z529⟩,(R u90 Z1544 90),Z2409,Z3531⟩,⟨(R u71 Z749 71),Z1843,(R u60 (R u50 Z2658 50) 60),Z3763⟩,⟨Z1000,Z2048,Z2839,Z3908⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4038,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1341,(R u37 Z2281 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z597 u92 92),Z4152,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u96 Z1586 96),(R Z2458 u64 64),Z3635⟩,⟨(R u96 Z800 96),(R u37 (R Z1888 u5 5) 37),Z2700,Z3821⟩,⟨Z1077,Z2119,Z2886,Z3935⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4061,(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R u28 (R Z1415 u26 26) 28) u32 32),Z2344,Z3352⟩,⟨Z657,(R (R u96 (R Z1658 u92 92) 96) u128 128),(R Z2486 u128 128),Z3675⟩,⟨Z865,Z1931,(R u50 Z2764 50),Z3859⟩,⟨(R u7 Z1137 7),(R Z2169 u122 122),(R u57 Z2924 57),Z3955⟩⟩⟩,⟨⟨⟨⟨Z88,Z3982,Z88,Z88⟩,Z1194,Z2228,(R u57 Z3112 57)⟩,⟨⟨(R u90 Z482 90),Z4114,(R u90 Z482 90),(R u90 Z482 90)⟩,(R u96 Z1529 96),Z2380,Z3469⟩,⟨(R u7 Z716 7),Z1799,(R u113 Z2632 113),Z3733⟩,⟨Z948,Z2022,Z2807,Z3885⟩⟩,⟨⟨⟨Z187,Z4005,Z187,Z187⟩,(R u96 Z1228 96),Z2253,Z3211⟩,⟨⟨(R Z545 u73 73),Z4135,(R Z545 u73 73),(R Z545 u73 73)⟩,Z1565,Z2415,Z3581⟩,⟨Z762,Z1848,(R u60 (R u50 Z2662 50) 60),Z3780⟩,⟨(R Z1017 u92 92),Z2054,Z2850,Z3919⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4042,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u28 Z1347 28),(R u101 Z2304 101),Z3321⟩,⟨⟨Z609,Z4163,Z609,Z609⟩,Z1592,Z2463,Z3647⟩,⟨(R u96 Z804 96),(R u101 Z1895 101),(R u101 Z2729 101),Z3825⟩,⟨Z1091,Z2132,Z2895,Z3939⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4085,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1468,Z2348,Z3385⟩,⟨Z670,Z1712,(R u121 (R u113 Z2532 113) 121),Z3691⟩,⟨(R u50 Z880 50),(R u101 Z1936 101),(R u50 Z2771 50),Z3863⟩,⟨(R u7 Z1146 7),Z2193,(R u60 (R u57 Z3000 57) 60),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3988,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1212,(R u60 Z2233 60),(R u57 Z3123 57)⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,(R u90 Z1533 90),Z2386,Z3486⟩,⟨(R u7 Z725 7),Z1819,(R u50 Z2648 50),Z3754⟩,⟨Z958,Z2027,Z2815,Z3898⟩⟩,⟨⟨⟨Z264,Z4009,Z264,Z264⟩,(R u57 Z1253 57),Z2260,(R Z3234 u64 64)⟩,⟨⟨Z568,Z4140,Z568,Z568⟩,Z1571,Z2427,Z3589⟩,⟨(R Z783 u32 32),Z1867,(R u60 Z2667 60),Z3786⟩,⟨(R Z1022 u92 92),Z2060,Z2860,Z3923⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4048,(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1388 u89 89) u92 92),Z2329,Z3325⟩,⟨Z628,(R u96 Z1634 96),Z2470,Z3653⟩,⟨(R Z833 u49 49),Z1905,(R u101 Z2742 101),Z3829⟩,⟨Z1100,(R Z2141 u58 58),(R Z2906 u128 128),Z3944⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4095,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1472,Z2361,Z3410⟩,⟨Z677,(R u50 Z1728 50),(R (R u50 (R Z2563 u49 49) 50) u58 58),Z3703⟩,⟨(R u90 Z901 90),(R u101 Z1940 101),Z2783,Z3873⟩,⟨(R u71 Z1161 71),Z2203,(R u57 Z3010 57),Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3972,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1171 71),(R (R Z2220 u105 105) u123 123),(R u57 Z3015 57)⟩,⟨⟨Z441,Z4105,Z441,Z441⟩,Z1500,Z2369,Z3436⟩,⟨Z696,Z1749,Z2594,Z3713⟩,⟨Z932,(R u37 (R u7 Z1973 7) 37),Z2799,Z3878⟩⟩,⟨⟨⟨Z141,Z3994,Z141,Z141⟩,Z1221,(R u60 Z2239 60),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z519,Z4125,Z519,Z519⟩,(R u96 Z1541 96),Z2401,Z3509⟩,⟨(R u71 Z745 71),Z1836,Z2654,Z3759⟩,⟨(R u28 Z972 28),Z2033,Z2833,Z3905⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4016,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u90 (R Z1337 u89 89) 90) u92 92) u122 122),(R Z2275 u124 124),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z593 u92 92),Z4148,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u96 Z1583 96),Z2440,Z3620⟩,⟨(R u96 Z796 96),(R u37 Z1875 37),(R (R Z2694 u114 114) u124 124),Z3801⟩,⟨Z1054,(R u57 Z2080 57),(R Z2881 u64 64),Z3930⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4056,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u60 (R u28 Z1403 28) 60),Z2340,Z3338⟩,⟨Z652,(R (R u96 (R Z1655 u92 92) 96) u128 128),Z2483,Z3666⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1911 37),(R u50 Z2758 50),Z3840⟩,⟨Z1123,(R (R Z2166 u105 105) u122 122),(R u57 Z2919 57),Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3978,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1182,Z2225,(R u57 Z3106 57)⟩,⟨⟨Z458,Z4110,Z458,Z458⟩,Z1520,Z2374,Z3445⟩,⟨(R u7 Z710 7),Z1773,(R Z2618 u49 49),Z3721⟩,⟨Z944,(R u101 (R u71 Z1999 71) 101),(R Z2804 u114 114),Z3882⟩⟩,⟨⟨⟨Z184,Z4000,Z184,Z184⟩,(R u96 Z1225 96),(R u60 Z2243 60),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩,⟨⟨Z538,Z4131,Z538,Z538⟩,(R u90 Z1545 90),Z2411,Z3534⟩,⟨(R u71 Z751 71),Z1844,(R u50 Z2659 50),Z3775⟩,⟨Z1002,Z2049,Z2841,Z3913⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4039,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u28 Z1342 28),(R u37 Z2285 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z598 u92 92),Z4158,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u96 Z1588 96),(R Z2460 u64 64),Z3642⟩,⟨(R u96 Z801 96),(R u101 Z1889 101),(R u37 Z2703 37),Z3822⟩,⟨Z1082,Z2122,Z2888,Z3936⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4063,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1447,Z2345,Z3353⟩,⟨Z661,(R u37 (R u1 Z1666 1) 37),(R Z2487 u128 128),Z3677⟩,⟨(R u50 Z868 50),(R u101 Z1932 101),(R u50 Z2766 50),Z3860⟩,⟨(R u7 Z1139 7),Z2170,(R u57 Z2925 57),Z3956⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3983,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1195,(R u60 Z2229 60),(R u57 Z3116 57)⟩,⟨⟨(R u90 Z485 90),Z4115,(R u90 Z485 90),(R u90 Z485 90)⟩,(R u96 Z1530 96),Z2382,Z3472⟩,⟨(R u7 Z720 7),(R Z1813 u97 97),(R u113 Z2633 113),Z3739⟩,⟨Z950,Z2023,Z2808,Z3895⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4006,(R Z189 u66 66),(R Z189 u66 66)⟩,Z1231,Z2254,Z3226⟩,⟨⟨Z546,Z4136,Z546,Z546⟩,Z1566,Z2418,Z3585⟩,⟨Z771,Z1860,(R u50 Z2663 50),Z3782⟩,⟨(R Z1018 u92 92),Z2055,Z2855,Z3920⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4043,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u28 Z1349 28),(R u101 Z2311 101),Z3322⟩,⟨⟨(R Z620 u5 5),Z4164,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1597,Z2465,Z3649⟩,⟨Z806,(R u101 Z1896 101),(R u113 (R u101 Z2732 101) 113),Z3826⟩,⟨Z1094,Z2135,Z2897,Z3940⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4087,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1469,Z2349,Z3386⟩,⟨Z671,Z1723,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3692⟩,⟨(R u50 Z883 50),(R u101 Z1937 101),(R u50 Z2772 50),Z3864⟩,⟨(R u7 Z1148 7),Z2194,(R u60 (R u57 Z3001 57) 60),Z3961⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3989,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u96 Z1213 96),Z2234,(R u57 Z3124 57)⟩,⟨⟨Z503,Z4119,Z503,Z503⟩,Z1534,Z2388,Z3498⟩,⟨(R u71 Z733 71),Z1820,(R u60 (R u50 Z2649 50) 60),Z3755⟩,⟨Z961,Z2028,Z2817,Z3899⟩⟩,⟨⟨⟨Z267,Z4010,Z267,Z267⟩,(R u57 Z1254 57),Z2262,(R Z3235 u64 64)⟩,⟨⟨Z573,Z4142,Z573,Z573⟩,Z1572,Z2430,Z3591⟩,⟨(R u96 Z787 96),Z1868,Z2679,Z3787⟩,⟨Z1025,(R u57 Z2067 57),Z2862,Z3924⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4049,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2330,Z3327⟩,⟨Z635,(R u96 Z1635 96),Z2472,Z3654⟩,⟨(R u65 Z840 65),(R u37 Z1906 37),(R u113 (R u101 Z2745 101) 113),Z3830⟩,⟨Z1101,(R Z2143 u58 58),(R Z2907 u128 128),Z3946⟩⟩,⟨⟨⟨(R u1 Z396 1),Z4099,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1494 u89 89),Z2365,Z3422⟩,⟨Z678,(R u50 Z1729 50),(R u50 (R Z2564 u49 49) 50),Z3707⟩,⟨(R (R Z913 u66 66) u114 114),(R u101 Z1941 101),Z2788,Z3874⟩,⟨(R u71 Z1163 71),Z2214,(R u57 Z3011 57),Z3968⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3973,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R u71 Z1172 71),(R (R Z2222 u105 105) u123 123),(R u60 (R u28 Z3061 28) 60)⟩,⟨⟨Z447,Z4106,Z447,Z447⟩,Z1508,Z2371,Z3437⟩,⟨Z697,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2600,Z3715⟩,⟨Z935,(R u37 (R u7 Z1974 7) 37),(R Z2800 u114 114),Z3879⟩⟩,⟨⟨⟨Z156,Z3995,Z156,Z156⟩,(R u96 Z1222 96),(R u60 Z2240 60),(R Z3183 u58 58)⟩,⟨⟨Z525,Z4128,Z525,Z525⟩,(R u96 Z1542 96),Z2404,Z3514⟩,⟨(R u71 Z746 71),Z1839,(R u60 Z2655 60),Z3760⟩,⟨(R u28 Z975 28),Z2034,Z2834,Z3906⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4034,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R u90 (R Z1338 u89 89) 90) u92 92) u122 122),Z2276,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z595 u92 92),Z4149,(R Z595 u92 92),(R Z595 u92 92)⟩,(R u96 Z1584 96),Z2442,Z3632⟩,⟨Z797,(R u37 Z1879 37),(R (R Z2695 u114 114) u124 124),Z3806⟩,⟨(R Z1072 u69 69),Z2086,(R Z2884 u64 64),Z3931⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4058,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u60 (R u28 Z1404 28) 60),Z2341,Z3339⟩,⟨Z653,(R (R u96 Z1656 96) u128 128),(R Z2484 u128 128),Z3670⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1912 37),(R u50 Z2760 50),Z3854⟩,⟨Z1124,(R (R Z2167 u105 105) u122 122),(R u57 Z2921 57),Z3952⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3979,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1183,(R u60 Z2226 60),(R u57 Z3110 57)⟩,⟨⟨(R u90 Z478 90),Z4112,(R u90 Z478 90),(R u90 Z478 90)⟩,(R u96 (R u90 Z1527 90) 96),Z2377,Z3446⟩,⟨(R u7 Z713 7),Z1787,Z2619,Z3722⟩,⟨Z945,(R u101 (R u71 Z2000 71) 101),(R Z2805 u114 114),Z3883⟩⟩,⟨⟨⟨Z185,Z4001,Z185,Z185⟩,(R u96 Z1226 96),Z2250,(R (R (R Z3207 u122 122) u125 125) u128 128)⟩,⟨⟨(R Z540 u73 73),Z4132,(R Z540 u73 73),(R Z540 u73 73)⟩,Z1553,Z2412,Z3572⟩,⟨Z758,Z1845,(R u50 Z2660 50),Z3776⟩,⟨Z1008,Z2051,Z2843,Z3915⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4040,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u28 Z1344 28),(R u37 Z2294 37),Z3317⟩,⟨⟨Z602,Z4160,Z602,Z602⟩,(R u96 Z1589 96),(R Z2461 u64 64),Z3644⟩,⟨Z802,(R u101 Z1891 101),(R u37 Z2716 37),Z3823⟩,⟨Z1083,Z2126,Z2889,Z3937⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4064,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1448,Z2346,Z3382⟩,⟨Z664,(R u37 (R u1 Z1672 1) 37),(R u121 (R u113 Z2525 113) 121),Z3689⟩,⟨(R u50 Z871 50),(R u101 Z1933 101),Z2768,Z3861⟩,⟨(R u7 Z1141 7),Z2177,(R u57 Z2928 57),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3985,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1198,Z2230,(R u57 Z3117 57)⟩,⟨⟨(R (R Z488 u66 66) u73 73),Z4116,(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R u90 Z1531 90),Z2383,Z3477⟩,⟨(R u7 Z722 7),(R Z1814 u97 97),(R Z2645 u123 123),Z3752⟩,⟨Z952,Z2025,Z2811,Z3896⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4007,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u57 Z1248 57),Z2256,(R Z3232 u64 64)⟩,⟨⟨(R u28 Z554 28),Z4138,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1568,Z2420,Z3586⟩,⟨Z773,Z1865,(R u60 Z2664 60),Z3783⟩,⟨(R Z1020 u92 92),Z2056,Z2858,Z3921⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4045,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1367,(R u101 Z2317 101),Z3323⟩,⟨⟨(R Z621 u5 5),Z4167,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1598,Z2466,Z3651⟩,⟨Z811,(R u101 Z1901 101),(R u101 Z2736 101),Z3827⟩,⟨Z1095,(R Z2138 u58 58),Z2898,Z3941⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4089,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1470,Z2356,Z3388⟩,⟨Z673,(R u50 Z1724 50),(R u50 Z2553 50),Z3696⟩,⟨(R u90 Z892 90),(R u101 Z1938 101),Z2773,Z3866⟩,⟨(R u7 Z1149 7),Z2195,(R u60 (R u57 Z3002 57) 60),Z3963⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1215,(R u60 Z2235 60),Z3158⟩,⟨⟨Z512,Z4122,Z512,Z512⟩,(R u96 (R u90 Z1537 90) 96),Z2389,Z3500⟩,⟨(R u71 Z736 71),Z1821,(R u50 Z2650 50),Z3756⟩,⟨Z964,Z2029,Z2824,Z3900⟩⟩,⟨⟨⟨Z293,Z4012,Z293,Z293⟩,(R u90 Z1331 90),Z2264,(R Z3236 u64 64)⟩,⟨⟨Z574,Z4143,Z574,Z574⟩,(R u96 Z1580 96),Z2432,Z3593⟩,⟨(R u96 Z790 96),Z1869,Z2680,Z3789⟩,⟨Z1028,(R u57 Z2070 57),Z2866,Z3925⟩⟩,⟨⟨⟨Z334,Z4051,Z334,Z334⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2333,Z3328⟩,⟨(R (R Z646 u69 69) u73 73),(R u96 Z1646 96),Z2476,Z3658⟩,⟨(R u65 Z843 65),(R u37 Z1907 37),Z2753,Z3833⟩,⟨Z1102,Z2156,(R Z2909 u128 128),Z3948⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4101,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1495 u89 89) u125 125),Z2366,Z3425⟩,⟨Z685,Z1730,(R (R u50 (R Z2565 u49 49) 50) u58 58),Z3708⟩,⟨Z917,Z1957,Z2793,Z3875⟩,⟨(R u71 Z1165 71),(R (R Z2217 u105 105) u123 123),(R u57 Z3012 57),Z3969⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3975,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1174 71),Z2223,(R u60 (R u28 Z3072 28) 60)⟩,⟨⟨Z451,Z4107,Z451,Z451⟩,Z1509,Z2372,Z3439⟩,⟨Z699,(R (R (R Z1763 u66 66) u97 97) u114 114),(R Z2615 u49 49),Z3716⟩,⟨Z938,(R u101 (R u71 Z1988 71) 101),(R Z2801 u114 114),Z3880⟩⟩,⟨⟨⟨Z161,Z3997,Z161,Z161⟩,(R u96 Z1223 96),Z2241,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z526,Z4129,Z526,Z526⟩,(R u90 Z1543 90),Z2408,Z3515⟩,⟨(R u71 Z748 71),Z1842,(R u60 Z2656 60),Z3762⟩,⟨Z993,Z2035,Z2837,Z3907⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4036,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u37 Z2278 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R Z596 u92 92),Z4151,(R Z596 u92 92),(R Z596 u92 92)⟩,(R u96 Z1585 96),(R Z2456 u64 64),Z3633⟩,⟨(R u96 Z798 96),(R u37 Z1880 37),(R (R Z2697 u114 114) u124 124),Z3820⟩,⟨Z1076,Z2117,(R Z2885 u64 64),Z3932⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4060,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u60 (R u28 Z1414 28) 60),Z2342,Z3351⟩,⟨Z654,(R (R u96 (R Z1657 u92 92) 96) u128 128),(R Z2485 u128 128),Z3674⟩,⟨Z864,(R u37 Z1913 37),Z2762,Z3858⟩,⟨Z1129,(R (R Z2168 u105 105) u122 122),(R u57 Z2922 57),Z3953⟩⟩⟩,⟨⟨⟨⟨Z61,Z3980,Z61,Z61⟩,Z1186,Z2227,(R u57 Z3111 57)⟩,⟨⟨Z479,Z4113,Z479,Z479⟩,(R u96 Z1528 96),Z2379,Z3458⟩,⟨(R u7 Z714 7),Z1788,Z2627,Z3724⟩,⟨Z947,Z2011,Z2806,Z3884⟩⟩,⟨⟨⟨Z186,Z4003,Z186,Z186⟩,Z1227,Z2251,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R Z541 u73 73),Z4133,(R Z541 u73 73),(R Z541 u73 73)⟩,Z1564,Z2414,Z3574⟩,⟨Z759,Z1847,(R u60 (R u50 Z2661 50) 60),Z3778⟩,⟨Z1012,Z2052,Z2847,Z3916⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4041,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u28 Z1346 28),Z2299,Z3319⟩,⟨⟨Z605,Z4161,Z605,Z605⟩,Z1590,Z2462,Z3645⟩,⟨(R u96 Z803 96),(R u101 Z1892 101),(R Z2722 u49 49),Z3824⟩,⟨Z1087,Z2128,Z2891,Z3938⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4079,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1461,Z2347,Z3384⟩,⟨Z668,(R u37 (R u1 Z1677 1) 37),(R u121 (R u113 Z2529 113) 121),Z3690⟩,⟨(R u50 Z877 50),(R u101 Z1934 101),(R u50 Z2770 50),Z3862⟩,⟨(R u7 Z1145 7),Z2191,(R (R u57 (R Z2929 u49 49) 57) u58 58),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3987,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u96 Z1210 96),(R u60 Z2231 60),(R u57 Z3118 57)⟩,⟨⟨Z493,Z4117,Z493,Z493⟩,(R u90 Z1532 90),Z2385,Z3479⟩,⟨(R u7 Z723 7),Z1818,Z2647,Z3753⟩,⟨Z954,Z2026,Z2813,Z3897⟩⟩,⟨⟨⟨Z261,Z4008,Z261,Z261⟩,(R u57 Z1251 57),Z2258,(R Z3233 u64 64)⟩,⟨⟨(R u28 Z565 28),Z4139,(R u28 Z565 28),(R u28 Z565 28)⟩,Z1569,Z2424,Z3587⟩,⟨(R Z779 u32 32),Z1866,(R u60 Z2665 60),Z3784⟩,⟨(R Z1021 u92 92),Z2057,Z2859,Z3922⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4046,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1384,(R (R Z2325 u105 105) u125 125),Z3324⟩,⟨(R Z625 u5 5),Z1605,Z2468,Z3652⟩,⟨(R u1 Z823 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u113 (R u101 Z2738 101) 113),Z3828⟩,⟨Z1098,(R Z2140 u58 58),Z2901,Z3943⟩⟩,⟨⟨⟨Z386,Z4093,Z386,Z386⟩,Z1471,Z2358,Z3390⟩,⟨Z675,(R u50 Z1726 50),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z3701⟩,⟨(R u90 Z895 90),(R u101 Z1939 101),Z2781,Z3868⟩,⟨(R u71 Z1158 71),Z2201,(R u60 (R u57 Z3003 57) 60),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3991,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u96 Z1217 96),Z2236,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z514,Z4123,Z514,Z514⟩,(R u96 (R u90 Z1538 90) 96),Z2392,Z3501⟩,⟨(R u71 Z739 71),Z1824,(R u50 Z2651 50),Z3757⟩,⟨Z969,Z2030,Z2829,Z3901⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z4013,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R (R u90 (R Z1335 u89 89) 90) u92 92),Z2267,Z3237⟩,⟨⟨Z577,Z4145,Z577,Z577⟩,(R u96 Z1581 96),Z2434,Z3596⟩,⟨Z791,Z1870,Z2683,Z3791⟩,⟨Z1032,(R u57 Z2074 57),Z2871,Z3926⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4053,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2335,Z3331⟩,⟨(R (R Z647 u69 69) u73 73),(R u96 (R Z1653 u92 92) 96),Z2479,Z3663⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1908 37),(R u50 Z2754 50),Z3835⟩,⟨Z1103,(R (R Z2164 u105 105) u122 122),(R Z2910 u128 128),Z3949⟩⟩,⟨⟨⟨Z410,Z4103,Z410,Z410⟩,(R (R Z1496 u89 89) u125 125),Z2367,Z3427⟩,⟨Z691,(R u50 Z1732 50),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3710⟩,⟨Z919,(R u37 (R u7 Z1962 7) 37),Z2794,Z3876⟩,⟨(R u71 Z1167 71),(R Z2218 u105 105),(R u57 Z3013 57),Z3970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2226918 ok2226918)
