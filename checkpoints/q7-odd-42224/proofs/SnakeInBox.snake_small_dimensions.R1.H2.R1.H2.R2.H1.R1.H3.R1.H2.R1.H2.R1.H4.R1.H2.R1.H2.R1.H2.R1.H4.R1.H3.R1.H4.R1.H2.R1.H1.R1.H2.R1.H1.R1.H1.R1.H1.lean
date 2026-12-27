import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s1724139 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 53330676293657) (lf 1597504) (lf 53330676293657) (lf 53330676293657)) (lf 11584834533905444192282) (lf 12913153249393756454942)) (node (node (lf 24740957888517) (lf 3514795) (lf 24740957888517) (lf 24740957888517)) (node (lf 30239724199971) (lf 1015904) (lf 30239724199971) (lf 30239724199971)) (lf 46734412128261) (lf 57731273269289)) (node (node (lf 46732801122309) (lf 1695751) (lf 46732801122309) (lf 46732801122309)) (lf 11068532859376786292772) (lf 5436448781) (lf 1908913)) (node (node (lf 1269787) (lf 14362673192) (lf 1269787) (lf 1269787)) (lf 12148170915) (lf 972894631594852500) (lf 3514795))) (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 1753155) (lf 11208532131) (lf 11208532131)) (lf 103916332548268) (lf 6913040483)) (node (node (lf 1433759) (lf 3195245) (lf 1433759) (lf 1433759)) (lf 1384489) (lf 1630279) (lf 15638241449)) (node (node (lf 99516339626117) (lf 85772107743256) (lf 99516339626117) (lf 99516339626117)) (lf 8707709976289488486540) (lf 647239) (lf 2056371)) (node (node (lf 10478164982626875818004) (lf 11543511084) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 99517816152213) (lf 53332287234073) (lf 3178773))) (node (node (node (lf 1105927) (lf 3539273) (lf 1105927) (lf 1105927)) (node (lf 55528894308389) (lf 13422559304) (lf 55528894308389) (lf 55528894308389)) (lf 69823216705591) (lf 13134568226422340206628)) (node (node (lf 14026940553) (lf 3391869) (lf 14026940553) (lf 14026940553)) (lf 101716168335497) (lf 99135754527523827993837576) (lf 16846250155)) (node (node (lf 118208171548823) (lf 126454038577176) (lf 118208171548823) (lf 118208171548823)) (lf 16040452263) (lf 1728595) (lf 2023609)) (node (node (lf 1302559) (lf 125356405981236) (lf 1302559) (lf 1302559)) (lf 11437512784544503578662) (lf 6376087579) (lf 3326235))) (node (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125906229469349) (lf 1695868) (lf 125906229469349) (lf 125906229469349)) (lf 175926222913568) (lf 108203214782563847118798886)) (node (node (lf 14161207443) (lf 10470088732) (lf 14161207443) (lf 14161207443)) (lf 102816082665643) (lf 876635) (lf 130307497500845)) (node (node (lf 10330320810210796666888) (lf 10469769244) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 11879686313) (lf 46734814781461) (lf 1720444884563640414)) (node (node (lf 12819095707) (lf 12214829110) (lf 12819095707) (lf 12819095707)) (lf 9076653868811560468630) (lf 53332555767885) (lf 3424553)))) (node (node (node (node (lf 1106053) (lf 3359031) (lf 1106053) (lf 1106053)) (node (lf 88521223381137) (lf 14227767360) (lf 88521223381137) (lf 88521223381137)) (lf 138001528610971) (lf 122609909481630)) (node (node (lf 9887797121271134789636) (lf 3424613) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 88859811084653856798556166) (lf 15301853284) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 117111747322053) (lf 15638257893)) (node (node (lf 86321931657363) (lf 1753095) (lf 86321931657363) (lf 86321931657363)) (lf 130304007577771) (lf 7315628109) (lf 974931)) (node (node (lf 10404224882845128286226) (lf 11275305000) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12282388627) (lf 119311441649815) (lf 3227913))) (node (node (node (lf 4630683653) (lf 3506497) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 15301640259) (lf 15235113123) (lf 15235113123)) (lf 1564735) (lf 7181459491)) (node (node (lf 1187857) (lf 3285391) (lf 1187857) (lf 1187857)) (lf 26940786663433) (lf 7896134315035445444742) (lf 15638012073)) (node (node (lf 6641530511650192507012) (lf 100065759117336) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3288719399) (lf 1695943) (lf 1126035161941164210)) (node (node (lf 121506572230805) (lf 11543756844) (lf 121506572230805) (lf 121506572230805)) (lf 103915996881045) (lf 14564384969) (lf 3227927))) (node (node (node (lf 581639) (lf 3260747) (lf 581639) (lf 581639)) (node (lf 55528894275589) (lf 13422805064) (lf 55528894275589) (lf 55528894275589)) (lf 69823216672799) (lf 130307497681061)) (node (node (lf 7674638256168252833928) (lf 3506557) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8560081976655523119240) (lf 119310502125765) (lf 68726792478765)) (node (node (lf 118209782145171) (lf 94568469331996) (lf 118209782145171) (lf 118209782145171)) (lf 35737416622125) (lf 12470404363979179180050) (lf 15638143161)) (node (node (lf 6375612447) (lf 102266795671606) (lf 6375612447) (lf 6375612447)) (lf 101717107957927) (lf 14832853203) (lf 3522845))) (node (node (node (lf 110512261111941) (lf 3359067) (lf 110512261111941) (lf 110512261111941)) (node (lf 125905692565637) (lf 14227865684) (lf 125905692565637) (lf 125905692565637)) (lf 811075) (lf 128108608413863)) (node (node (lf 29138736029715) (lf 11543830572) (lf 29138736029715) (lf 29138736029715)) (lf 129205167038635) (lf 1794253) (lf 69826438324271)) (node (node (lf 10330573015638421454856) (lf 10470015004) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 1466419) (lf 12544200349672429731908) (lf 3162371)) (node (node (lf 14966841503) (lf 13087752250) (lf 14966841503) (lf 14966841503)) (lf 101717107875993) (lf 68725987057693) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1204359) (lf 1204359)) (node (lf 88521156264080) (lf 15435874368) (lf 88521156264080) (lf 88521156264080)) (lf 9224227824150620029082) (lf 53332690018337)) (node (node (lf 253969) (lf 3359079) (lf 253969) (lf 253969)) (lf 100617059377319) (lf 125907571875973) (lf 15638257865)) (node (node (lf 117108525670547) (lf 15301640199) (lf 117108525670547) (lf 117108525670547)) (lf 130304812884139) (lf 14832738501) (lf 679987)) (node (node (lf 102815008792731) (lf 11543248940) (lf 102815008792731) (lf 102815008792731)) (lf 169328347856932) (lf 9076798002144061571222) (lf 3162383))) (node (node (node (lf 11074084997) (lf 3227973) (lf 11074084997) (lf 11074084997)) (node (lf 29139809902627) (lf 1015875) (lf 29139809902627) (lf 29139809902627)) (lf 69823350956091) (lf 15772475619)) (node (node (lf 5435957257) (lf 3391859) (lf 5435957257) (lf 5435957257)) (lf 57727649128457) (lf 44535120453701) (lf 7315742819)) (node (node (lf 17044108140563) (lf 13087473688) (lf 17044108140563) (lf 17044108140563)) (lf 7449468967) (lf 53331750395977) (lf 7986798647)) (node (node (lf 121508719763613) (lf 12080144436) (lf 121508719763613) (lf 121508719763613)) (lf 846776247694688404) (lf 14564368537) (lf 3408153))) (node (node (node (lf 1630343) (lf 3178833) (lf 1630343) (lf 1630343)) (node (lf 125905424130211) (lf 1753295) (lf 125905424130211) (lf 125905424130211)) (lf 105015844126878) (lf 1062977070778040484)) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (lf 1400875) (lf 8560262142083443769540) (lf 13429720636300764741676)) (node (node (lf 7896026205551489900678) (lf 10469507100) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 35737416605713) (lf 14698602707) (lf 138004414546106)) (node (node (lf 4228112407) (lf 109963377180726) (lf 4228112407) (lf 4228112407)) (lf 105015642841255) (lf 14967070875) (lf 3457315))) (node (node (node (lf 110512261243017) (lf 3244383) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 14228111444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1859779) (lf 9076870068535266394278)) (node (node (lf 15944596496389) (lf 12214919222) (lf 15944596496389) (lf 15944596496389)) (lf 1053944579064422562) (lf 1794243) (lf 16040911023)) (node (node (lf 119307817394327) (lf 102265856147496) (lf 119307817394327) (lf 119307817394327)) (lf 3557187603) (lf 12544200349672429617172) (lf 3252619)) (node (node (lf 53328528793625) (lf 116560715481146) (lf 53328528793625) (lf 53328528793625)) (lf 12416622761) (lf 105180088500219139439820828) (lf 3457325)))) (node (node (node (node (lf 1597603) (lf 3522875) (lf 1597603) (lf 1597603)) (node (lf 6644080675) (lf 1695811) (lf 6644080675) (lf 6644080675)) (lf 103916399665325) (lf 12986944728738600452128)) (node (node (lf 1433745) (lf 3539303) (lf 1433745) (lf 1433745)) (lf 127005875364007) (lf 125908377182341) (lf 1908965)) (node (node (lf 117108525703317) (lf 1015815) (lf 117108525703317) (lf 117108525703317)) (lf 130303739076749) (lf 14832738445) (lf 2023635)) (node (node (lf 120409073868947) (lf 11543371820) (lf 120409073868947) (lf 120409073868947)) (lf 169328347742228) (lf 1777753) (lf 3293455))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (node (lf 29140078370853) (lf 13422420040) (lf 29140078370853) (lf 29140078370853)) (lf 69823350956079) (lf 1876069)) (node (node (lf 82209907429036952849055752) (lf 3449251) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 10920940892388331929608) (lf 44535120437257) (lf 13355938164705535475754)) (node (node (lf 10256632915856606773254) (lf 116558433779736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819243183) (lf 14027432137) (lf 16577781975)) (node (node (lf 8117414157133615939732) (lf 13893009460) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 30239992635415) (lf 6376104027) (lf 3522841))) (node (node (node (lf 22541666230281) (lf 3227987) (lf 22541666230281) (lf 22541666230281)) (node (lf 99517413531813) (lf 15302516836) (lf 99517413531813) (lf 99517413531813)) (lf 175926223028272) (lf 1892455)) (node (node (lf 82814444134824463330082835) (lf 3539327) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 58827831877675) (lf 8560262142083443753096) (lf 130307900350637)) (node (node (lf 13745439023113) (lf 10469629980) (lf 13745439023113) (lf 13745439023113)) (lf 97318524526761) (lf 1744981) (lf 208915598770268)) (node (node (lf 10805829783) (lf 14362787894) (lf 10805829783) (lf 10805829783)) (lf 9076653869361651925158) (lf 68725987057755) (lf 3309863))) (node (node (node (lf 7379454317793297612932) (lf 3375457) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 30239321546787) (lf 1753212) (lf 30239321546787) (lf 30239321546787)) (lf 55531042054213) (lf 9076870067985174806694)) (node (node (lf 46730922074117) (lf 1105984) (lf 46730922074117) (lf 46730922074117)) (lf 59926672416811) (lf 1679437) (lf 1958065)) (node (node (lf 7969714099905612644488) (lf 109962437656616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 119311307415701) (lf 3326211)) (node (node (lf 35736342732817) (lf 126456320278586) (lf 35736342732817) (lf 35736342732817)) (lf 1531963) (lf 121510666272924) (lf 3244337))))) (node (node (node (node (node (lf 286725) (lf 3473717) (lf 286725) (lf 286725)) (node (lf 53330676293649) (lf 13422362688) (lf 53330676293649) (lf 53330676293649)) (lf 105016045559979) (lf 12913288357932668928030)) (node (node (lf 42334217805837) (lf 3539297) (lf 42334217805837) (lf 42334217805837)) (node (lf 56628540137507) (lf 1032288) (lf 56628540137507) (lf 56628540137507)) (lf 55531042021381) (lf 57731139051561)) (node (node (lf 83417800140907063963435012) (lf 1695879) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11068532857727317475340) (lf 6241755205) (lf 1712305)) (node (node (lf 32437673631771) (lf 11275075624) (lf 32437673631771) (lf 32437673631771)) (lf 12148170899) (lf 990909030104334484) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3408193) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 1753283) (lf 11476967587) (lf 11476967587)) (lf 103916332548252) (lf 7181475939)) (node (node (lf 1695903) (lf 3309933) (lf 1695903) (lf 1695903)) (lf 26940786663461) (lf 12027628456416746422278) (lf 128108474212521)) (node (node (lf 117108525670533) (lf 92369177608216) (lf 117108525670533) (lf 117108525670533)) (lf 8707709974640019669132) (lf 778319) (lf 1859795)) (node (node (lf 10478164982626875817996) (lf 125355869110316) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 103916265447589) (lf 119311441764553) (lf 3227925))) (node (node (node (lf 73735) (lf 3162443) (lf 73735) (lf 73735)) (node (lf 55528088969221) (lf 125357748158536) (lf 55528088969221) (lf 55528088969221)) (lf 69823216705583) (lf 13134550210374361710628)) (node (node (lf 11879587985) (lf 3416479) (lf 11879587985) (lf 11879587985)) (lf 128104447402121) (lf 99135754527527676485877768) (lf 9224444023324234498218)) (node (node (lf 118209782161559) (lf 10201563160) (lf 118209782161559) (lf 118209782161559)) (lf 16040583343) (lf 6107603027) (lf 1908953)) (node (node (lf 2214846491) (lf 126455917625396) (lf 2214846491) (lf 2214846491)) (lf 11437512784544503578646) (lf 6107586587) (lf 3391773))) (node (node (node (lf 92918464454789) (lf 3473749) (lf 92918464454789) (lf 92918464454789)) (node (lf 125905424130181) (lf 1032271) (lf 125905424130181) (lf 125905424130181)) (lf 565315) (lf 108203214755541699262988326)) (node (node (lf 12013756563) (lf 11274616839) (lf 12013756563) (lf 12013756563)) (lf 129204361732267) (lf 12175328519692063703106) (lf 1067481769849749676)) (node (node (lf 84628054144109948558278664) (lf 125354795368476) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 11879686289) (lf 51133264076821) (lf 1720444884563640382)) (node (node (lf 14966579355) (lf 12214845494) (lf 14966579355) (lf 14966579355)) (lf 101717107974313) (lf 68725987057749) (lf 3457321)))) (node (node (node (node (lf 1204357) (lf 3408183) (lf 1204357) (lf 1204357)) (node (lf 88521290514584) (lf 1753152) (lf 88521290514584) (lf 88521290514584)) (lf 138001260044443) (lf 53332690051161)) (node (node (lf 95118293082253) (lf 3457381) (lf 95118293082253) (lf 95118293082253)) (node (lf 88859811120685952352403462) (lf 15436054630) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 125907840344261) (lf 128108608659657)) (node (node (lf 99516071190675) (lf 1753223) (lf 99516071190675) (lf 99516071190675)) (lf 103915460059301) (lf 100344827939109294114897932) (lf 974899)) (node (node (lf 10404368998033204142098) (lf 11275321384) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824099) (lf 118211661586583) (lf 3178765))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 15302418532) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 35738356244535) (lf 15504023779)) (node (node (lf 1140957193) (lf 3342703) (lf 1140957193) (lf 1140957193)) (lf 57727649128487) (lf 8486430125394151096454) (lf 15638012073)) (node (node (lf 7822122132367603810436) (lf 102264782405656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 4228259887) (lf 1827023) (lf 2023543)) (node (node (lf 121508719730843) (lf 100067638165556) (lf 121508719730843) (lf 121508719730843)) (lf 846777897163571364) (lf 14564384921) (lf 3277079))) (node (node (node (lf 1122439) (lf 3293515) (lf 1122439) (lf 1122439)) (node (lf 88255274378863047984037892) (lf 14227767375) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 96114251522628260181950494) (lf 128108474179749)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (lf 8560118005452542083208) (lf 110514274869385) (lf 68726792429645)) (node (node (lf 118209782210711) (lf 98966515908636) (lf 118209782210711) (lf 118209782210711)) (lf 35737416622121) (lf 14430150867) (lf 135255501242552)) (node (node (lf 2080595991) (lf 12214337590) (lf 2080595991) (lf 2080595991)) (lf 101717107957911) (lf 16846135515) (lf 3178785))) (node (node (node (lf 92919001391241) (lf 3490139) (lf 92919001391241) (lf 92919001391241)) (node (lf 125906229436549) (lf 125358553464916) (lf 125906229436549) (lf 125906229436549)) (lf 1614019) (lf 131407143526599)) (node (node (lf 46730922074131) (lf 12080021511) (lf 46730922074131) (lf 46730922074131)) (lf 129205167022243) (lf 1925325) (lf 69826438291503)) (node (node (lf 10330573015638421438472) (lf 94569274638376) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 3691421747) (lf 12544200349672429731860) (lf 3187075)) (node (node (lf 1318945) (lf 109963645616186) (lf 1318945) (lf 1318945)) (lf 12416639145) (lf 68725718556749) (lf 3260715)))) (node (node (node (node (lf 1335431) (lf 3522871) (lf 1335431) (lf 1335431)) (node (lf 1335331) (lf 1015872) (lf 1335331) (lf 1335331)) (lf 9224227824150619963546) (lf 53332689952801)) (node (node (lf 385055) (lf 3408231) (lf 385055) (lf 385055)) (lf 127005875314855) (lf 125908377247941) (lf 15638257833)) (node (node (lf 117110136283283) (lf 15301927012) (lf 117110136283283) (lf 117110136283283)) (lf 103915728511141) (lf 15906480325) (lf 1666396739890462770)) (node (node (lf 102814874558611) (lf 11543273516) (lf 102814874558611) (lf 102814874558611)) (lf 169328347856916) (lf 9076770979996205891734) (lf 3211535))) (node (node (node (lf 13221568645) (lf 3342661) (lf 13221568645) (lf 13221568645)) (node (lf 55528088969251) (lf 1597564) (lf 55528088969251) (lf 55528088969251)) (lf 35738356211759) (lf 15504007331)) (node (node (lf 3288604689) (lf 3424627) (lf 3288604689) (lf 3288604689)) (lf 10920688686960707141640) (lf 40136939708425) (lf 7315742763)) (node (node (lf 30238247673875) (lf 109961363914776) (lf 30238247673875) (lf 30238247673875)) (lf 7449600047) (lf 53331750395921) (lf 2023655)) (node (node (lf 121508719730837) (lf 13087703092) (lf 121508719730837) (lf 121508719730837)) (lf 846777897163456660) (lf 14564270233) (lf 3424537))) (node (node (node (lf 1122313) (lf 3211601) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 786511) (lf 99517413499043) (lf 99517413499043)) (lf 105015575691422) (lf 1044961022799544484)) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (lf 32438747504683) (lf 8560226109437932765320) (lf 13429788191944845393964)) (node (node (lf 7896026205551422750854) (lf 10469531676) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35737416572945) (lf 14430134419) (lf 208915598770268)) (node (node (lf 6375596055) (lf 12214460470) (lf 6375596055) (lf 6375596055)) (lf 100617327796375) (lf 9224371956933029675162) (lf 3522851))) (node (node (node (lf 6198790635083801870468) (lf 3277151) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526037914533249156) (lf 1753184) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1613893) (lf 8781695141208057757862)) (node (node (lf 29139004497941) (lf 12482723847) (lf 29139004497941) (lf 29139004497941)) (lf 1417261) (lf 1925315) (lf 1076488969238724782)) (node (node (lf 119307280507017) (lf 11274813480) (lf 119307280507017) (lf 119307280507017)) (lf 3959873587) (lf 119311307530437) (lf 3260675)) (node (node (lf 53330676293663) (lf 14362820666) (lf 53330676293663) (lf 53330676293663)) (lf 12416622745) (lf 121510733455517) (lf 3522861)))) (node (node (node (node (lf 873787397950718084) (lf 3244351) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 1695939) (lf 2886000675) (lf 2886000675)) (lf 103916399665309) (lf 12986944728738332016672)) (node (node (lf 1695889) (lf 3211625) (lf 1695889) (lf 1695889)) (lf 6715398561535624495238) (lf 7822338331541218279556) (lf 15638241481)) (node (node (lf 99516071190661) (lf 1106044) (lf 99516071190661) (lf 99516071190661)) (lf 6936768500368374268044) (lf 8707854109071898083468) (lf 2023603)) (node (node (lf 981871590655615122) (lf 13892943916) (lf 981871590655615122) (lf 981871590655615122)) (lf 101716973740197) (lf 53332287332425) (lf 3326223))) (node (node (node (lf 13221666949) (lf 3408201) (lf 13221666949) (lf 13221666949)) (node (lf 24741763391493) (lf 13893173320) (lf 24741763391493) (lf 24741763391493)) (lf 69823350956063) (lf 59930430971941)) (node (node (lf 10805715085) (lf 3187075) (lf 10805715085) (lf 10805715085)) (lf 10920940892388331913224) (lf 57729796874249) (lf 16040960235)) (node (node (lf 100615582834835) (lf 14362542104) (lf 100615582834835) (lf 100615582834835)) (lf 11745452199) (lf 14027432081) (lf 16577781943)) (node (node (lf 8117414157133615939724) (lf 116560312827956) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 34638307581975) (lf 6241869907) (lf 3195163))) (node (node (node (lf 40133852274697) (lf 3277139) (lf 40133852274697) (lf 40133852274697)) (node (lf 95119098552453) (lf 15435874383) (lf 95119098552453) (lf 95119098552453)) (lf 175926223028256) (lf 61029942616103)) (node (node (lf 10134659219) (lf 10200743943) (lf 10134659219) (lf 10134659219)) (lf 10994736874783114616866) (lf 630851) (lf 15906676941)) (node (node (lf 48929945346069) (lf 13892812828) (lf 48929945346069) (lf 48929945346069)) (lf 11879702701) (lf 48933972369429) (lf 208915598770268)) (node (node (lf 12819112095) (lf 12214599734) (lf 12819112095) (lf 12819112095)) (lf 9076653869361651925142) (lf 53332555816989) (lf 3326247))) (node (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 30239724216359) (lf 1753214) (lf 30239724216359) (lf 30239724216359)) (lf 46734143692805) (lf 1908841)) (node (node (lf 46732801155093) (lf 1597447) (lf 46732801155093) (lf 46732801155093)) (lf 26941055082509) (lf 5436448837) (lf 1941737)) (node (node (lf 7969822190145161576596) (lf 11274936360) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 121510330671253) (lf 3350935)) (node (node (lf 53330676293661) (lf 12483264570) (lf 53330676293661) (lf 53330676293661)) (lf 1414164371814629418) (lf 1826911) (lf 3309873))))) (node (node (node (node (node (lf 286739) (lf 3506485) (lf 286739) (lf 286739)) (node (lf 87045020344130017658339344) (lf 647232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 138001528627387) (lf 12913288357382577569822)) (node (node (lf 9887797112474236461060) (lf 3375461) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 56628540203047) (lf 126459138850916) (lf 56628540203047) (lf 56628540203047)) (lf 97926090784102505085681668) (lf 1621353597059760200)) (node (node (lf 83418980732527781374738436) (lf 14227767303) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 11068532859376786243596) (lf 7315497029) (lf 1071986469257216176)) (node (node (lf 32437539397651) (lf 125355600674856) (lf 32437539397651) (lf 32437539397651)) (lf 12550856883) (lf 990910679573102740) (lf 3383707))) (node (node (node (lf 4630618117) (lf 3440961) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 786499) (lf 15235063971) (lf 15235063971)) (lf 103916332482716) (lf 6778806307)) (node (node (lf 1695919) (lf 3211631) (lf 1695919) (lf 1695919)) (lf 22542605918217) (lf 12027736546106338197510) (lf 1908937)) (node (node (lf 117110136348821) (lf 94568200896536) (lf 117110136348821) (lf 117110136348821)) (lf 8707709976289488437388) (lf 909391) (lf 1859763)) (node (node (lf 10478164982626875768844) (lf 126455380754476) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 103916265447573) (lf 14564384981) (lf 3277077))) (node (node (node (lf 188423) (lf 3195211) (lf 188423) (lf 188423)) (node (lf 29140078338053) (lf 126457259802696) (lf 29140078338053) (lf 29140078338053)) (lf 69823216705567) (lf 13134568224772871192612)) (node (node (lf 14027071633) (lf 3441021) (lf 14027071633) (lf 14027071633)) (lf 6789194545579406164104) (lf 99135754527527676485861384) (lf 1941613)) (node (node (lf 100615985488019) (lf 10201579544) (lf 100615985488019) (lf 100615985488019)) (lf 1450033) (lf 5704933395) (lf 1908921)) (node (node (lf 2214846487) (lf 12080611380) (lf 2214846487) (lf 2214846487)) (lf 11437512780695877238806) (lf 12765570287955625000986) (lf 3440925))) (node (node (node (lf 92919001325701) (lf 3490133) (lf 92919001325701) (lf 92919001325701)) (node (lf 99517413499013) (lf 1695870) (lf 99517413499013) (lf 99517413499013)) (lf 581699) (lf 108203214782563847118569510)) (node (node (lf 7748434236364146507923) (lf 11275395112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 102815948431523) (lf 1695949) (lf 1957999)) (node (node (lf 10330573015638421454868) (lf 126454307012636) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 11879653521) (lf 48933972254741) (lf 1720444884563509310)) (node (node (lf 12819095703) (lf 12482773050) (lf 12819095703) (lf 12819095703)) (lf 101717107974297) (lf 53332555767837) (lf 3506473)))) (node (node (node (node (lf 1335429) (lf 3424567) (lf 1335429) (lf 1335429)) (node (lf 88521290514576) (lf 786496) (lf 88521290514576) (lf 88521290514576)) (lf 7010609527555859234970) (lf 53332690051153)) (node (node (lf 95118293049477) (lf 3506533) (lf 95118293049477) (lf 95118293049477)) (node (lf 100616656707747) (lf 15436071014) (lf 100616656707747) (lf 100616656707747)) (lf 125908377215173) (lf 128108608659625)) (node (node (lf 117108257235091) (lf 786439) (lf 117108257235091) (lf 117108257235091)) (lf 95119232770189) (lf 14027432133) (lf 811091)) (node (node (lf 10404369013426501148690) (lf 98967589650476) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 12550824083) (lf 9076798002144061571270) (lf 3195149))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 1351717) (lf 15435874371) (lf 1351717) (lf 1351717)) (lf 35738356244527) (lf 15772459235)) (node (node (lf 3288473613) (lf 3482023) (lf 3288473613) (lf 3288473613)) (lf 26940786647049) (lf 8486466157489704943750) (lf 1925227)) (node (node (lf 7822230218758660702340) (lf 10201071640) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449485359) (lf 1958095) (lf 8523800679)) (node (node (lf 88521223348365) (lf 102266661453876) (lf 88521223348365) (lf 88521223348365)) (lf 846777897163571348) (lf 14564368585) (lf 3326231))) (node (node (node (lf 1237127) (lf 3342667) (lf 1237127) (lf 1237127)) (node (lf 95119098552483) (lf 14228774996) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309487) (lf 130307497435301)) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (lf 8560118009301034123400) (lf 119310502125705) (lf 68726792429613)) (node (node (lf 6715326495144419672198) (lf 100066027552796) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 35737416605737) (lf 14698586323) (lf 16846250171)) (node (node (lf 4228112411) (lf 12214362166) (lf 4228112411) (lf 4228112411)) (lf 105015777091735) (lf 14832853147) (lf 3359011))) (node (node (node (lf 110511187435657) (lf 3277149) (lf 110511187435657) (lf 110511187435657)) (node (lf 6641602578041397330052) (lf 126458065109076) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1630403) (lf 131407143297191)) (node (node (lf 29139004465171) (lf 12080701492) (lf 29139004465171) (lf 29139004465171)) (lf 1053937981860438178) (lf 1794255) (lf 13503516619794991923246)) (node (node (lf 119307280507029) (lf 98967321215016) (lf 119307280507029) (lf 119307280507029)) (lf 3959857203) (lf 12544182333624451366932) (lf 3195139)) (node (node (lf 35736342749213) (lf 12482895930) (lf 35736342749213) (lf 35736342749213)) (lf 12416639129) (lf 68725718556701) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3359035) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 1032256) (lf 2617548835) (lf 2617548835)) (lf 9224218816401005428890) (lf 12986944728738600517712)) (node (node (lf 9961593105864873607174) (lf 3424615) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005338427555) (lf 117111747289221) (lf 15638257865)) (node (node (lf 86321931657349) (lf 15435874311) (lf 86321931657349) (lf 86321931657349)) (lf 97318390243469) (lf 13758931085) (lf 2056439)) (node (node (lf 120407060603027) (lf 13087637548) (lf 120407060603027) (lf 120407060603027)) (lf 1387137825643986964) (lf 9076798002144061472918) (lf 3244303))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 29140078338083) (lf 1032259) (lf 29140078338083) (lf 29140078338083)) (lf 35738356211743) (lf 15772442787)) (node (node (lf 5436088337) (lf 3539315) (lf 5436088337) (lf 5436088337)) (lf 10920940892388331929636) (lf 44535120453641) (lf 7449960547)) (node (node (lf 30238650343447) (lf 10201194520) (lf 30238650343447) (lf 30238650343447)) (lf 11879702699) (lf 53331750363153) (lf 2023639)) (node (node (lf 121508719730829) (lf 109963242962996) (lf 121508719730829) (lf 121508719730829)) (lf 1499191) (lf 977398781112287384) (lf 3473689))) (node (node (node (lf 22541666164741) (lf 3244369) (lf 22541666164741) (lf 22541666164741)) (node (lf 125905692565667) (lf 1695840) (lf 125905692565667) (lf 125905692565667)) (lf 35738356162593) (lf 1062975421309026468)) (node (node (lf 5570224147) (lf 3473791) (lf 5570224147) (lf 5570224147)) (lf 32438613270563) (lf 8560262138234951729288) (lf 15906726117)) (node (node (lf 1253401) (lf 13087506460) (lf 1253401) (lf 1253401)) (lf 11215841098488869093392) (lf 14698569875) (lf 25502392428)) (node (node (lf 6375858207) (lf 13893025846) (lf 6375858207) (lf 6375858207)) (lf 105015642742935) (lf 1810525) (lf 3178789))) (node (node (node (lf 7379382255801213173892) (lf 3318163) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8412526040113757855876) (lf 15302574180) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 46734412161093) (lf 9076843046387410583718)) (node (node (lf 46731190542357) (lf 12483354682) (lf 46731190542357) (lf 46731190542357)) (lf 26941055131685) (lf 1925339) (lf 1958125)) (node (node (lf 119307280490633) (lf 11274838056) (lf 119307280490633) (lf 119307280490633)) (lf 3691405347) (lf 117112149942421) (lf 3285391)) (node (node (lf 35736342732825) (lf 12483035194) (lf 35736342732825) (lf 35736342732825)) (lf 12416524441) (lf 121510330736797) (lf 3178801)))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 6644129827) (lf 14227767363) (lf 6644129827) (lf 6644129827)) (lf 103916399599773) (lf 12986944727638820388896)) (node (node (lf 1302663) (lf 3359083) (lf 1302663) (lf 1302663)) (lf 8486285992611741450374) (lf 8412634141899923931268) (lf 15638241449)) (node (node (lf 117108257235077) (lf 1032199) (lf 117108257235077) (lf 117108257235077)) (lf 8707709976289488486564) (lf 1695823) (lf 2056419)) (node (node (lf 981886983952621714) (lf 116559775957036) (lf 981886983952621714) (lf 981886983952621714)) (lf 101716973740181) (lf 53332287332377) (lf 3457297))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (node (lf 55528357437477) (lf 116561655005256) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 59930162274341)) (node (node (lf 10805715081) (lf 3219847) (lf 10805715081) (lf 10805715081)) (lf 101716168335525) (lf 99135754527527676485877828) (lf 16846282987)) (node (node (lf 118207768879251) (lf 10201333784) (lf 118207768879251) (lf 118207768879251)) (lf 12819226795) (lf 14027399313) (lf 16577650871)) (node (node (lf 8117414155484147122316) (lf 14362771508) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 65425170161687) (lf 6241869851) (lf 3244315))) (node (node (node (lf 40134926016521) (lf 3375445) (lf 40134926016521) (lf 40134926016521)) (node (lf 125905692598437) (lf 15436734566) (lf 125905692598437) (lf 125905692598437)) (lf 1441187619047604256) (lf 61029808136231)) (node (node (lf 10403094675) (lf 10201653272) (lf 10403094675) (lf 10403094675)) (lf 10994736881380318609451) (lf 876621) (lf 15906676909)) (node (node (lf 48930482233367) (lf 116558702215196) (lf 48930482233367) (lf 48930482233367)) (lf 11879702697) (lf 51132995625029) (lf 69826975096895)) (node (node (lf 14966595743) (lf 125356540198966) (lf 14966595743) (lf 14966595743)) (lf 9076626847213796245654) (lf 68725718605909) (lf 3375401))) (node (node (node (lf 24740152582149) (lf 3440993) (lf 24740152582149) (lf 24740152582149)) (node (lf 56628003282983) (lf 15301640288) (lf 56628003282983) (lf 56628003282983)) (lf 55530236715013) (lf 57731273498697)) (node (node (lf 29139004465157) (lf 1597575) (lf 29139004465157) (lf 29139004465157)) (lf 59926672416781) (lf 6241787981) (lf 1941713)) (node (node (lf 7969822186296669536392) (lf 13892911144) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12282405043) (lf 990910679573217476) (lf 3449251)) (node (node (lf 35736342700049) (lf 12483280954) (lf 35736342700049) (lf 35736342700049)) (lf 1414164371814629402) (lf 69825498701915) (lf 3375413))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3522869) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88521357631641) (lf 1695808) (lf 88521357631641) (lf 88521357631641)) (lf 105015911211163) (lf 122610177917086)) (node (node (lf 9887797121270329483268) (lf 3391845) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 88858040197222780681601030) (lf 15301836900) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 97926681079912863791333380) (lf 15638257893)) (node (node (lf 83418980840616371454885892) (lf 14228185172) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 103915728511147) (lf 5167947789) (lf 974947)) (node (node (lf 50029859659795) (lf 126455112319016) (lf 50029859659795) (lf 50029859659795)) (lf 12282388643) (lf 119311441748119) (lf 3178761))) (node (node (node (lf 2483200005) (lf 3473729) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 1597536) (lf 11476983971) (lf 11476983971)) (lf 103915929829532) (lf 7181492323)) (node (node (lf 927837191354318982) (lf 3244399) (lf 927837191354318982) (lf 927837191354318982)) (lf 57727112241189) (lf 127008023060679) (lf 1908905)) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (lf 3288719403) (lf 1712335) (lf 1728691)) (node (node (lf 121506840682651) (lf 11543740460) (lf 121506840682651) (lf 121506840682651)) (lf 101716973625493) (lf 119311441764505) (lf 3211543))) (node (node (node (lf 319495) (lf 3244363) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 13422788680) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672815) (lf 13134568226422339960868)) (node (node (lf 14027202705) (lf 3473789) (lf 14027202705) (lf 14027202705)) (lf 8560118009301034123428) (lf 114912455614661) (lf 68726792478821)) (node (node (lf 118208171532435) (lf 92369446043676) (lf 118208171532435) (lf 118208171532435)) (lf 26941189365801) (lf 6107586579) (lf 1777849)) (node (node (lf 4228128799) (lf 12080627764) (lf 4228128799) (lf 4228128799)) (lf 11437512784544503480342) (lf 14967087323) (lf 3490077))) (node (node (node (lf 110511187370117) (lf 3539285) (lf 110511187370117) (lf 110511187370117)) (node (lf 125906229502117) (lf 14363033684) (lf 125906229502117) (lf 125906229502117)) (lf 680003) (lf 108203214782563297027211302)) (node (node (lf 1220629) (lf 11543085063) (lf 1220629) (lf 1220629)) (lf 129204227498147) (lf 1679555) (lf 69826438324327)) (node (node (lf 10330573011789929414664) (lf 10469998620) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 797232803100295312) (lf 51132995510293) (lf 1720444884026638398)) (node (node (lf 14966579351) (lf 12482797626) (lf 14966579351) (lf 14966579351)) (lf 12416639157) (lf 68725987057741) (lf 3522857)))) (node (node (node (node (lf 1597573) (lf 3473719) (lf 1597573) (lf 1597573)) (node (lf 88521290481808) (lf 15301640256) (lf 88521290481808) (lf 88521290481808)) (lf 9224227824150620029098) (lf 53332690051105)) (node (node (lf 112711552966797) (lf 3539301) (lf 112711552966797) (lf 112711552966797)) (node (lf 127004935774371) (lf 1032316) (lf 127004935774371) (lf 127004935774371)) (lf 117111478853765) (lf 1908967)) (node (node (lf 99516339626131) (lf 1106016) (lf 99516339626131) (lf 99516339626131)) (lf 130303739125925) (lf 14832771277) (lf 811059)) (node (node (lf 87421711769747) (lf 100067101294636) (lf 87421711769747) (lf 87421711769747)) (lf 1482805) (lf 8191327264458147414166) (lf 3244301))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 24741763391523) (lf 15436636262) (lf 24741763391523) (lf 24741763391523)) (lf 35738356244511) (lf 15369789603)) (node (node (lf 3288473609) (lf 3359091) (lf 3288473609) (lf 3288473609)) (lf 57727112224777) (lf 1646665) (lf 7449976939)) (node (node (lf 1237015) (lf 10201096216) (lf 1237015) (lf 1237015)) (lf 7449468971) (lf 1712209) (lf 8523800631)) (node (node (lf 103914654638229) (lf 12080119860) (lf 103914654638229) (lf 103914654638229)) (lf 828761849185206420) (lf 119311307448473) (lf 3375385))) (node (node (node (lf 1368199) (lf 3457357) (lf 1368199) (lf 1368199)) (node (lf 99517145063587) (lf 1753167) (lf 99517145063587) (lf 99517145063587)) (lf 105015911309471) (lf 1062977070778040516)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (lf 8560118009301034107016) (lf 119310502109321) (lf 68726792233005)) (node (node (lf 7895918115861830975622) (lf 102265050841116) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 26941055115281) (lf 14295916691) (lf 16846119099)) (node (node (lf 6375596059) (lf 13087719478) (lf 6375596059) (lf 6375596059)) (lf 101717107859607) (lf 16846151899) (lf 3391779))) (node (node (node (lf 110512261177481) (lf 3211615) (lf 110512261177481) (lf 110512261177481)) (node (lf 8412526040113757855906) (lf 14228095060) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1728707) (lf 9076870068535266394310)) (node (node (lf 46732801122323) (lf 12214255623) (lf 46732801122323) (lf 46732801122323)) (lf 1053944579064430763) (lf 1925327) (lf 16040943847)) (node (node (lf 101715631349911) (lf 100066832859176) (lf 101715631349911) (lf 101715631349911)) (lf 3557187619) (lf 12544200348022960848916) (lf 3227907)) (node (node (lf 35736342749209) (lf 13893058618) (lf 35736342749209) (lf 35736342749209)) (lf 101716973658265) (lf 68725718491165) (lf 3391789)))) (node (node (node (node (lf 1597587) (lf 3391803) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 13422362691) (lf 2885984291) (lf 2885984291)) (lf 9224227823600260169882) (lf 12986944728738600517664)) (node (node (lf 1302673) (lf 3457383) (lf 1302673) (lf 1302673)) (lf 127005875298467) (lf 125907840311429) (lf 15638257833)) (node (node (lf 99516339658901) (lf 15436144742) (lf 99516339658901) (lf 99516339658901)) (lf 103915460010125) (lf 15906611405) (lf 2023651)) (node (node (lf 120409073885339) (lf 109962706092076) (lf 120409073885339) (lf 120409073885339)) (lf 1387137825643986964) (lf 9076798001593970114710) (lf 3260687))) (node (node (node (lf 13221601413) (lf 3342663) (lf 13221601413) (lf 13221601413)) (node (lf 55528894275619) (lf 1597566) (lf 55528894275619) (lf 55528894275619)) (lf 69823350956087) (lf 8634112179769926238370)) (node (node (lf 5436219409) (lf 3252619) (lf 5436219409) (lf 5436219409)) (lf 10920940888539839889416) (lf 57729796874309) (lf 7449960491)) (node (node (lf 10256524826167014998022) (lf 13892780056) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 11879702695) (lf 12396576851988690042896) (lf 2023607)) (node (node (lf 6936696433977169445004) (lf 12080242740) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 34638307680279) (lf 1794139) (lf 3490073))) (node (node (node (lf 40133852209157) (lf 3342673) (lf 40133852209157) (lf 40133852209157)) (node (lf 125906229436579) (lf 15301640271) (lf 125906229436579) (lf 125906229436579)) (lf 1441187619047604256) (lf 1062977070777794724)) (node (node (lf 5570256915) (lf 3506559) (lf 5570256915) (lf 5570256915)) (lf 58826892337187) (lf 8560262142083443769480) (lf 15906726061)) (node (node (lf 18143619768341) (lf 109961632350236) (lf 18143619768341) (lf 18143619768341)) (lf 11215908654132681342992) (lf 8043744303020015894674) (lf 25502392412)) (node (node (lf 10805829787) (lf 116560447045686) (lf 10805829787) (lf 10805829787)) (lf 7010591510958326464662) (lf 53332555817045) (lf 3227943))) (node (node (node (lf 7379454313395251101828) (lf 3342687) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368103) (lf 15436791910) (lf 1368103) (lf 1368103)) (lf 55530505183301) (lf 9076870068535266164902)) (node (node (lf 29138736029701) (lf 524295) (lf 29138736029701) (lf 29138736029701)) (lf 26941055131661) (lf 1053962173398220994) (lf 1958097)) (node (node (lf 6789122479188201341064) (lf 13087604776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405331) (lf 121510599237781) (lf 3293443)) (node (node (lf 53328528777241) (lf 125356808634426) (lf 53328528777241) (lf 53328528777241)) (lf 833265998702641304) (lf 121510666338508) (lf 3211569)))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 87650737709102135901454371) (lf 14228676692) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103915996946589) (lf 1859683)) (node (node (lf 1433735) (lf 3178861) (lf 1433735) (lf 1433735)) (lf 8486322024707295297670) (lf 8412670172895966150788) (lf 15638241481)) (node (node (lf 117110136316053) (lf 1106046) (lf 117110136316053) (lf 117110136316053)) (lf 8707655931444491223180) (lf 663631) (lf 2056403)) (node (node (lf 1286173) (lf 14362705964) (lf 1286173) (lf 1286173)) (lf 103915996995749) (lf 48933972287513) (lf 3490067))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29139809902597) (lf 14362935368) (lf 29139809902597) (lf 29139809902597)) (lf 34638576148511) (lf 13134568226422340206660)) (node (node (lf 11879456905) (lf 3375485) (lf 11879456905) (lf 11879456905)) (lf 92919941079177) (lf 99135164195684672269221896) (lf 15772442795)) (node (node (lf 100615985504407) (lf 125354526933016) (lf 100615985504407) (lf 100615985504407)) (lf 12819226791) (lf 941365585509941392) (lf 2023641)) (node (node (lf 8117414157133615890572) (lf 12080382004) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 11437260579116744491030) (lf 6376087635) (lf 3277083))) (node (node (node (lf 40134926082057) (lf 3391829) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517145063557) (lf 1015887) (lf 99517145063557) (lf 99517145063557)) (lf 1441187619047604256) (lf 108203214782563847118798918)) (node (node (lf 10403111059) (lf 10469212167) (lf 10403111059) (lf 10403111059)) (lf 10994736881380318601250) (lf 745539) (lf 15906480301)) (node (node (lf 48930482233365) (lf 14362574876) (lf 48930482233365) (lf 48930482233365)) (lf 97318390276241) (lf 51132995624981) (lf 69826438225983)) (node (node (lf 10671579287) (lf 126456051843126) (lf 10671579287) (lf 10671579287)) (lf 9076653869361651826838) (lf 68725718605853) (lf 3408169))) (node (node (node (lf 24740957921293) (lf 3490145) (lf 24740957921293) (lf 24740957921293)) (node (lf 56628540153895) (lf 15435874400) (lf 56628540153895) (lf 56628540153895)) (lf 55531042086981) (lf 57731273498665)) (node (node (lf 46732801187861) (lf 13422362631) (lf 46732801187861) (lf 46732801187861)) (lf 11068262641749675245580) (lf 7315529805) (lf 1941681)) (node (node (lf 7969822190145161560200) (lf 116559507521576) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 12550840499) (lf 990910679573217428) (lf 3482023)) (node (node (lf 53328528744465) (lf 548928) (lf 53328528744465) (lf 53328528744465)) (lf 1414162721943142426) (lf 69825498701855) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p1724139 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c3a54c47951a1cc44f14c4587e20eca621c39315c615aa620c5e90ead213642684e28fff0e4c3ff8160987f2aa422d4c3d8b3a03ec6184c3b86fe10641d84c39883a27f261bc6dd0cad2be61f38af8986b05a45e1846098671a943a54c3182d61ffc1c94c2b8a9630aa617c3db05820f82616c53509852cee1ee83db067e2cea615c591099a165a614cc1d171b2e343ab4c278b021c9c1d847b98d8a1b343dc4c25875e1c9c2c04c238e1e30863ac8c1f9116190260ec5e30ad5306e1b58390983304d40998aa4982f09041b58394982b178c5414beb88f22faa609c41f075530461ca8c0f8e2215aa59cc5fb0b2d1f8e59c87e2981b2e342b54c0b851a2c4a5a7c75311172d3c4454bd18b422f423dbcb3f0f6d1ece45c87b28f730c944d447838f061ee23c9c793012930263ff816a980f04941d64c05811e0c8a3bfc77f0fc5300e29b809510a222ec3c84c0185260f62245c48b0d3e193a5ffc7210e3a19443a283aa97fb061415d47e191721f825fdc26707612fe6343865097ef03d45e84bf586e610ac13f8bbb16360ae25f9c2bb08be06160c287e097e305241ee4847908e138a5f7c1f508b52fb63f188ad0f692b96572885e97d7188431f4be98b661d2a5f3c59d040205925f2c5ab0e952f8e07f8be18bca2f725efc6430e1a15b25eec59b08f215c25edc14307b52f6621483d897a307dc5e84bd788e615c25eac3eb13152f4e2cf8bd180be05aa5e7c0fb0ad92f3614683d890db08ec15d484990da1dd6271877510912f2e0478324887b09ec21e83c097931c7c24485a30af92f1e44087b6978b059422bc457178706143d94bc186da2b3a5dfcbab04c60b2c32886530a2600cc24d4bbd82860f72345c62b0e72129c345867484231ccc34a821097771cc413f83c0977310ac5dbc755155e11625dac67f04fe0ad25d9c27f0d020ada5d8c201161a1d5213ac0fb073109be137800d04e9207604a844b0f2e22a440e4baf84c60b2a3d0c0c3014d041600381050ed222ec3d04bad8c56123434586529757098c24c865297531bbc318866e974f07ac22d4ba5886e1162466c8cd119e1ff25d1caa7117d2e861ae80a6973f1b54316864e908704742c0476b8ed6210c2714b9d86da0e425cdc8bd0ed92e661b68397172f2af43aa4b9591722312108c4a716b61c8c33a420b8416025c10845d183c617443034b938e161d925c8c643171f2a8c1c84b8d918a218645c8860971707641064b898e5e11041e147c78f8e029c5c3c191089e10423e3c2e10f8d2e16246864e97071acc3224b8183262c825bfc62f0ca12df642284e28f8f113420747818f021f1a5bdc44114292de6172841486b30d6405342ff8efa1f1216fc2ff060a1acc16f4b7795f622fa5bac291014d2dce571856c96e31cdc3a54b6f85ca0c725b6c36104ba0b3a5b5cb2508c12da6315864e96cf094c1d847c391861f0a5b2c46116c72c941cc4b6184b22d7e1b082ce96bb0a4c1654b5b894e1ce42c94b598d9a1d525abc429082d2d56399873509592d4e38b865096a31c5420847f1860a1fc43aa4b4f915a231a5a6c48d0ca52d2e146838707b92d2600d8b4788d611b426a4b45872a2d0e55186429683222c456886287bf1c6c1ef4b3f9102232259ec3391677076c0534b398efe200a59bc5270a52135a3e4c7830f911fc646388ad0fe1221e4618886966b093c1d54b3387020eaa286c4d709aa143424f4b318bd20692086c7230c5e04342c04b2f8f4e1eee45e87ba8fdf230c3f74b2d82262c82595c38302160eb2594c36113212c9e34f874a964b2a5c41147e9917a1fa250fca1f00352c8e4838a4d014d0436086801a9643153c0724889917222224f4c9e911ea006a3f5c7bf11521faa58fcafb10f12c76392865296372a9c3ee4b198c5e194a404c809119e1eba58bc09509c61e4c45e8844962b13d42fc4b1387b20f740f2814e962311cc2c04b0f8e4615cc3294b0d955e118243fc88110fd192e3a1864b0b012c2e1f98b098b621d2a583c61711832304461887a960b208c2304b038a96164a580c38302260eb2576caed1199225645c889490271e0c4094aff8d42194257ec5e503f6185a57dc8cf11992be61be83da912322443304af78a9e1ca257ac1df01be0532579c62b0ce12bc6469880d91722032577c54d0e512bb6467882095d7152c2d2858c900f1e0c4034ae98a961632573c1670fff1ffc572c8c30f6122be3898757115e233c45f4ae395762012570c10d0a9e15fa56fc5ed0ead2b7611682ce8f0b1e142a08adb915e1c4a56cc09500c21e4445d878695af04941d84ad581160c923cdc8370ef702543bd879a95a7022c0534ad18bd2185a567c23907212b3604580c89597091c1c84ac98d322b12563c6dd04ce1942562c6dd0ca12b0e07383ac958309041c84abf87262af63be88c495771e044324ab986da0e4a55bc20115652ad6557845a9567116c558c757155f208c556c8c3118122164428aab919e2242554c821154f233c4044185917220920c1c1a5034202040c28183154b001c04a876d117a1e4a3b8c0070edf1dc43b74aa390062a86456888a953f0dac1c9482b8f0620aa54ec8c310bd2a6e07383b09533001c271876f116e211a3bec77d10012a5e46187fe880f10742038320952b1a4c14982cc95270fc43a544f389e6006a548c48d0af9) (ReplayFast.packedGroup 6 0x17043b747bd8f7a062a64ec27917ed326e290879b094928ce2ce8a808f2b1e5421589fa8f2b07d407a834d08c220943d9816b00b201540b28823104220545538a3114be27ec51983730f2931e6399873514ed3066344862b16fb194c5aac6510a26126a519c37314662fda3cac279045e0b541e087070f292d4611e82ba95ab09e411782b2959b1cbc1e04a3786e628ce16983fa945f17a40fd81a094571074045831a944f1c7c2bf4a23944a294c4868aa4858309dc1e2812f02f20b040bd4a1f883a2b5250dc2e5159a0062500c38d18f2005a4e7c38d18da17d40c980170e9a10424d9ca97101526563a785d292ef163c2c8873909552556316872892630e341c584f0922f0dbc1b8877091771d3c45d841092170644227840c920f018c06448fd8c462b6a47dc71b16a11e7e2fe884d0eea1e7c3bc862515b523a61c68b20917b17343a788bd11cb0e2c20a48e18e3e160246ec9470482258a467c36b0785230e1b583c0917b1d3c27888bb071a1052339c6730e2e19da45dc19909e122e600b88968fab11ac2c1424b8ed21dc43ea88470d96092a45bc32106361b5c36e8019001e09ca45aca0705d2003c50382e505d2005c45047c7883a1f1a00dc90f003522c648d88b0915b237445648a991e222a2450c8f911412276476889c912f241c50f48819216225a43ac917110121ae470887490d3244c435485b923e21a242cc8e510b5207e474885889ef240c27b40418082207a236c05108d922ce2948b54895b14a425644a98a5212a2255c5290955213e481884e894b148425244a38a42128a252c4650949128e23284a289ef23f427b4019803213da007c00f09ed005e00b84f68037289c00d48b19466006a456c931003522a64e7801a9143280400d489d9366006a44bca2300352206517801a90eb255400d486b9456006a434ca370035216e4bb801a90b3265400d484f9436006a40fc8fb003513c6278801a88db11b400d446f88de006a273c4e7003511ae235801a88e311c400d4779903e1de23edc81f0fb51f0640f87c08f5b207c3d644e390ea138a04ac8750129001e43a80068ee722a43b94549916e15223ebc8b70fad1ea645b87a88f4722dc3d14835916e20d2425c8bd16f91db645e876c905b22f4450478d917a1e323c8c8bb0f21087e416821e8fcf20b43f347f3905a1fca3e8c8b90fa120f645c883c8f9f230c3e7479591861e5240bc8c3102d1f3644087cc81b3220406c450b915a142a3ccc8ad0f3102e645680b8907f22b444b47d3915a20fa35cc8cf0d71171646785c48f3b233c3ce4713916a1c4a3e8c8b30e251f3e45887128d73227435c45c590d217123e6c86b0b89152642c85488f3f216c2a4450b909e142a271c84b09c5087e3e9821e8f3b1f3410f47998fa2087a3cac7cf043d03663cf80d881731e7405c40958f3202523c8c79101291dde3ca8094800f1ddc00347738ee6001a3bcc779000d2dd61f48b7497ef011460c4bbf801e2efa3e3c3850f8d21162928844968f166c5fb410d88e20432286cb470a192b660218ad8842316a41084b8b818a2e2a5c4c37317112db634e8b6c8517011c1454287808e0a1a144c0470511152623385488a6f147c29b448788c6121a376c5250dd9181629186048c03148c300448588c61212030c04300c1129602484a48947012425146038a46180a09cc045027104de02281368de714b43794af98e6e2be25aac46d16a9126e235849a80ef012c03b4073809601ca03ac04b00e914fe293853e829f01340a74153809a054a0a6c04d029905460268150853b013c14e429b809e0a6a14fc04f053d181e29586068aaf11bc2ab449d88d6127231bc4710c6d18262958608895b11b425644a988da12a2255c46d095501e602580788ba314ac2e84af5809a2bd264cc6210cc1325e39c84a70cdd32563d58413882602525cdc00717361e9a2cac5ed0b29324e1b8836f047e1dc2648c4d314751db63b68006858b018c1624b3d85ce0c7240cc82d1031205646788148187030c59e4c8f941e09044b94c8d8e9e104256dc8cf15b50d6e1b1835b014d322e172840e959b1d34207406d80da2b323b7c18b000e1dbc3de484589c61bb442288bd114932262c887230ce1321e4628756990b1cf40a583da9907303c1c94c818a2e14641904c7f957a0e62606cc0d0ead2e565ca80a7070a013402783d6972b27bc5ca4c7d870a107463c4c7b870a31e63a682e9081d31de4918241127d31d623c87cb98d215a2102c095040a1e4445d87ca98b71b7412e86568b2b03fc62d458f8b1e1c642ca47978e72129c2ca441391521e5a206c4130e421032639c241134531c628b85f698df0dac5dd4c6d8b9617342084acd8a7a2b32635c36b18b5127e235849e9123233c44847e3976a1f8c1ca4c698e1a15843214c67827a1642632c52d0a5219da5bac3db07b204fc5ba4c638dca1d8a2e4c5c90b8e1632630c2470472261259fc04f00a219da432c865167e1d6a62fc4f50bed2ebe315866e80d301a45d74c5d8e161c246214c5b90020e4a62cc12f0b212e5647a80a6900320045ca875698af04bc2fd85908de718ac31686f298ab0934172831a98a70b941154c5186da0e5a627c6910ce1313646287528ed322ec3b48006906322dc418485f918611cc42f85688f1322dc3c44c4b8b2616542a886069893)) (q (ReplayFast.packedGroup 6 0x231443085689adb294c6b64d979482129c5394d95869a2ec26c9c965021e21d26c8c62b158d360e6b58d82838b07140e98616838710bc0e1845a9b1f048408788969b1b086415b437b86f615143e741c383860ff26c5c32d10890a2e14582b69b131b9c32f443d86e610f221fc373026a10fa6c3c8470c4a1dc26c2c8df12a62c5a6c1cd81162e07bc21d845a9b030d2c21c84589aff1fa43c94d7d8d2235ee39d8633052e19c26bcc353162d35de3578b169aeb04e40b44d519aa20fea6b9c37317750d5e04a87fb06ad228e36884e3114535c637487629adf247451a8b169adb24345128b169ad70d4c0fe84609093258420f89a08be321242f84d6983960ff26b3c961021e048400d421d95b608742004d658a3e148c30a4d6388ce118c2b44d438c4a350a6b0c99911ce264c58b486d9ac21dc402a886c9ac308bc13c82b49abf0f0464e83c29abb07f43bb4d5b8c5e11c26acc05504860aea6abc08d007d35560f7845a887f10fc1e14d5381d62a626a8c37b0ee1353e5308019001e005c4584d4d8bf61d926a5c20108b522e652688b89a9304bc1ed4d478892111c3c94d45922e211a6a1c2330c8135061b78371047e1dc46764d3f80b207f40b54d3d83f6116a010c2b500420ae269dc10f024222b269cc431195134de68d8373139934d62eb86169a67011402181689a6313f427d85709a5f11bc23887289a5b147c291861a8a0715ac281856c9a57119c231856c9a5307bc217845a9a4f0d2c21684589a4b0d4c0fe845e9a4707bc0e981649a4303ec55c45c58a86175c2fe85c497372e6c09c4d1f8f221e4c417876d0a8a15ac2b68503090d07260e381c90ec9347629285230ec1346e233846915b511162ff84449a3308cc3128c6915b5345e071898899ff25f467f4d158dca19c2689c1211a2309941d94d0f81f633c2686c4310ec933fe0078019002e2162071c0e313c229bc4a189fb19fe27145098b478e6e0f9c6868a470b3e017c1be8a8f150210c4100845b104a1ecc3f08bd3168e05a40738967025e0ebc1d683dd045a107c13b89a7069a0aca686c6a50e9616a453c4cff81f6284c5478cff1501342e1d682210072043c4584d0988522be2680c6951a01341e41184589a0b1a543a54d038d3e34062d4874a99ff08046784cfd8a86175c2b54445888a1d9267dc05302d522e600788b899f310c45f7488d8c86223c446880715760e543888bce99ef0c14180808505b21dac3c54ad5940e2b52678cab9086233c2435c00f10d531ce11c8c7299eb0114021816699e72dac55c4cf1964a116a0a5c14b0b2533be11c8b6499db10e421d877699d7188433f864099cf03d42f28ce7168d33a64318aa10c85339e3d88a9d17b9338e3f3878319c5327e4dc8c9e99cb08f43204ce386fa0aec15c822d04ee0ebc1ee80e7025e059a670c20103ea258266fc9d50032003c00b88a88297052c303858c99bb043c4504cdb8b3a03d42f2856a99b30cfc14e4bf98c562fe266bc3e70e95335633a83cf0b25334e1f3837d075533462398642999f03bc0808a98999b11e43214ccb8ef233262eb85e11099331e29a8cc58a6232ba071c0e31425330e398827f0cfe32ea660c27f197718843314bdf8d0611e45ef4ca5801e3292658c09508261fb43df82db03161002657c5fd0bfe2c5a1a7c05903fe05aa03fc34f00fe0c12650c5450ad5327e00c8017001e227256ac019002e003c4504a3795e21d8a071c0e314de250c4fd80fb08562ae454b882308b608045404a3390462a5c56747eb81f60e4a3cac18b0fd60b6a071ca6f128627ec4e280e3134e28dc4b38a330f2928de4a1842b195220845538a79102a28dc414887f104a1f843d98afb069a297c518891914de067c65085990b52291c540805f040205a40b5813301f2327c56a4ca1833e250c540842b06e632a44108aa717762a2c53c88250f66208c54e8afb102a297c518891914de08042ce8ca1148e32bc5474ca186e62eec5458a7914be28c448c8a6f0d2a328407580f9151e327e64f8091194d038e0718a6e99471a0c26040e388560dcc4a180e312ce07d407a8bef1042208c4128aa7153a1ecc5dd8bd314f22a2c52386950b52328a071c41f1976107c658874701c6043c4588cbf8702094c1d540e383720eb40718381116132c620f82f3128632c4547842b06e62eec5458a7914be28c448c872f17120f0409782770422291c5408caf86e610ac39783c104ee2e240978bbb18f208043478caf08be208457d87630eca1b942fd8c88995f167c02f837308561cbc1e0827b171204d45dd83530556329c64d80f9195d32ce3e987b499632a3c540880d11a61cbc21587650bf61d8c553882110222f1c4058817033e0dcc4a18a5f12320ed4100859d0bfe17f422f8a7906a60d2c39a809508261fb43df8cb108021adc16d8213196622c265ec7230cdd32ee0468121037d32e600d8cb78706043c1d64cb5825e2e22659c10f0aa606e457a85909963062c067813302c932be0b5847b0f6a32b63e984c099571c8c2c64a9b845a2a6a654c34d08b1329e220872f06e62e2464e83c0994b006400b89e890d7006400b886a994728cc650c4a702d60594029812f09aa2d6c23985410ad922e600c88b8993b09ec64e4ad595aa04d45fb87710a6a21c430e861b0bae181264fc3730e5e0fec1fe876505aa) (ReplayFast.packedGroup 6 0x245c07483929ccb03ec3ab88cb118a201c4308c829cc716644fd85710bc627d2730c4791119397e1208dcf0c8d39762468bad0b0a08b407383989caf10e421d8b169ca31aac726c5ad0e95324e1cc8c93072530a62f18c28960f2c1c3ab4ddf900e0e42662c45b178605a2460c8c10ead3296017803905951d0e0fb8ad08cef1a5c33b46658686114225dc1e506c912d672689eb13f627f44f28e51125627d410089f31bbe0ed447989ed194a33143a185a513e2178c6d08757087622fc46588c9155620ac3c1887f08c2187430b8345016e1d743af8ced0f52395c4b88d4100a612d425d8a95059a27e413b86649a8335040b54e5780be2f4c6a0c16901d604e2662cca51c9a27ac4fd89fd13ca394449589f5040227cc6ef873713de23d447989e713da1d2c34786a70d3227e4255897113ee1cb471b805f1a3204bc4f881690a962ba43d787b3029617ec57d882510fa16dc3b087650c3636046b586e7087614c458b4ca59c9a27ac4f28e51125627d410089fb13fa27cc6ef873711e6279c4f683eb07ce1d1c4b889ad00be3294618816b0f621ecc54b88250732352c6b58d40994b27d410089fd1cae27c42a5805f13de23cc4f389ed01ce03cc2bf8581129e175428885f308e61d5c0a58ca51196231446484a10d5a20ac41e887f097e36046b58cc50c2d39364fd89fd13ca394449589f5040227cc6ef873711e6279c4f685a90d4a335c3a589ad07d625c472b89f10a96397407380f70afe16042ea848d0eae27dc46582411056201c72683911a96245c6764e5d8402395c4f8854b11e6279c4f68e590baa179c2ec8a9113ee09041cc877d104a23146c18e5b8d8e1d5272cc7571bd2232272bc5e301f61d5c46288c910c237a42a08c1c9b5336a42624e558b521aac3a54e519ca2394e2d589f29ca30fb439b89ef11ea1d2c4f981430d1e1a942558e369c8717542f4857f0232253a6efc73711ea166472189f51ca21d2c35289eb0956377c4f94e518b32393e39b8c489c8727f44fd89e507da24ac1f389ad07d625c43a288f313ce27b472789f702be1d543ab86c513ea16642ce85a11c8627c45c289ea82bf22fc4658afb1056201c6b58d811ca608fc118815f07261c2c48b877719da072422d415f81d2057c3b88e509ca70e641c880f702be245c728cced08b5393e47989e713da090472788cb1056201c1cc839101ee057c48b845b1ad633b2727c24113f6166447989e713da1d543ab86c70d9617544fa859d0bb227cc4f88d830a9615fc41180e7152e0e62726c3531ad62d9441180e7155a15fc725c5d50ead392647989e713da2364468882b155a35ac3aa87570ef617542ec85091522213436389f69c8f0fcc5f44e458c4230866d5822d1841390e317872311ea17542f485e3129e27c42bf8e17022211c258cc699163139063aa8437156938fe1c3873b052e0f8271ec71d0ca138ee2c9858d03ce036c0a64e3995f6318a712ce251a9538de2c7859318961c9c0f48c84810b1e443c580849c6b162433a4e338a9615f2718c11d0b0200cc0be4ddf8b3216842cd892b1bbe27c2717c48f108538b639a89f29c571c343224ceb848233aa667c5d70bc2333a714c6751c4f08841a04e25964a0e4a711c36b15813886100845e9c3f26cc1e24e1d95762042446c0fb1119386e56d87fc9c331a3c4fc4e17893200e432b4e158ca2195c38b85790e95384e5dd8aa908bd384612a826909e5381621b89fc984b0ebc612838307023812707c62b0ce938360978e0b8bf625da704c05f0d022ff65fe84609c0f20ac6a54e05893211aa701c4351c0307cc22d4dff878a0f043b981d10f5604da549c6ab152530f61008c3c95d71cd45754dfd87e237ca29cc5390a352d0623c868317ba2d043234ba186762e826fdc249072937e66fb88b119170e2c6454df7871a064c2084ba1844e0bb21b2c365174137d61b58437078537ce12c8df186fe10641d54def807204aa5b9c83f104d2236120888d0e1e1c345b983949bdb06840d281cd010e1e343c94bd984ee2f626f5c4a3106a211a446c241111909f6330865f04fa1e6a6f4cbc710fe059462b86168f371e6c2514de7907e203a6f2c03b0939378e4708511144d03c602a80f102d537861be83e507b9377e39e8143160537761c3838908d5376e1ba83770ed9376624686531baf1c8c2c04dd5961a1d6a6e9c37d07ce107c1d68cd304a6363a6e8cdc70d9a373e55088c70ea937361be83e702d205ac09780e707ba36ac13b8dcb845a0aca6e4c59b0ae233f423a8b169a33166c2f18757118a222443088bf08f21a0c5ee8dc31b7215a436586c70e221c242a28c69109a346412187789b8f1b3467243418e6619d43378341053537161338c369b8711e4341863f0e1a15a26e0c62f158d36fe1fe80d31b7b0fec1fe86b303161f044264dbb81ea07d45e94db98a8617746dbcd990ead36d61d683b307060e04133826b103d340e39a8d029b67252465b881e9b2725940908d929b63253409088a899af1cdc66b4daf8292154c5ad4dad883e043c1d84dab87ce0df41d74da98fa6218a66ec41f19b936962f18753118a21844448da49b4f20f44624cdd87ce0df466983ad0072094c66e4da587ce0df466983ad045a039c320870d1839368e2ce8c1c9b43178c55b4d9f961a1d5a6cec3830e51366e55687569b33))) (q (q (ReplayFast.packedGroup 6 0x17f430b4d878c46361a752c1430e7a169c5814ea3983e2d62417c5df0ead1da63b4882f09092d761f48b5c9d4305fc0ec817c968715fc2be80e708e62d0c1cc4e9f8656187430b80b703aa1dda74ec4330eed3a6e19683290cc103b607683929d3308dc3b84d918d0e364274bc6ef0c6219c25e5c36117953a565dd827f0e1e1982607caa7153a303c1e14b7796ee1d8a749c5a50e9539b61a282cc9cc7152c2d2857e9c8710cc21a877b0f221fd43ab85d90bce21341aa8e058d921d5225ac20108c111ee2f1859d1cc9059e0b389e513ea156425a89c91c0a11ea576caad13e3178c3ab416793e227d40b389f30b4a390a0b3c1670b4a27ca0b3c9f30a96059a0e4c76515da352a0b3c1c902ce25c44f283f1096a27244d682011cc6208c702845a9cc712d44e4836b13f6392654b8aad13d9390e39a816712e2372e353874a9a0317642f3884a993b09ec13c8aa493f3079c0a649ed872639b43ab49eb8e6634020b3c9e5096a2724702816693d30e041c189e891eb372c1d84167839227ec4f689fd13e612d44e4872f1c86072447a8c9d1166059c4f585ad094e152c4fc859104fe04bc1e38aa71042352c4fa44c7898e1c12721ce430a9627ca721c5fb193a059c4f58e491c8627e2724c9fd096a272413f8731039232740b389eb0b5a12844fd876511b22354409883f17760f1c38781350cce1bac72489f4993b07240aa84b513e6386464e494f840223ce2ce85e30c2d0aae6ed879282cf27cc25a89c91c0a1cd40b388f3039212d44e482a102aa27ec47a8c9d0b4a152c3a589f507ee168410089fd1c32128415580e7024a253c72cc5e91cb10aae39785a10a96017c25785810afe11cc2ea8b1f0bf625dc09781690f5e1ed455387d3078e0aac2604b1f8eca2c7c30b4e198a96169439a8aeb160638ec0f3857f1a4b171c3034c9d839227ec4f6c9f11b4227d24f3c6c704662a6223dc9fb13e236840e441678392017c25a89c913f6279c4f6816713ea1684100847b13e2178c7498e211042208c4128829154e2a743d9887f02d205ac30e80f9096e14d42b48c9d0e221c241e0447b896a27244f98e0508f5059e25a89c91c0a27cc0e4805f096a27244fd89e713da1cd423d89f10b3e27d410085e31c42208c4128829153a1ecc3f0883d10fe059c0b482b90c3a14d464e447b8392017c25784b5139223d42a585a513fa27d439785a104023884410882515f61ecc3b28e0d02d1059e0e480f908f6059c260856d1cc604bc25085410b2627ca4fbc0eb01f21db2479ce190cf6072425a89c911e6279c4f6873104fe1a9434c89eb13ee017c7498e951056204c3f38d2507820f1c15b82b906ea0ddc09a824306962a9274ac67b0d4a27ac34c89f71d2618840e4805f0cb223d425584b5139209fc39889fb11e6279c4f6888f1132236433089f313fa1d9437586e70bf62bac4f8847917d6190c365824304663a5415c8353195e27d274ac7dd0fc22a9c41283c71a4a2fda749c4b51c0a272272ac4350866204c3f382b70572090c119835317ee1e4c6ed83c49ca7039c0b041c99ca627ac35281c91ca93a467138e2d91961d5a0e4c9fb13ca27f425a89c9039225c472989eb1256279c4f68e8f1c5a26b2747c27f086e1cbc1b588c31c4e202c46588d9152e1d543ab87630eca388c56785090dce16e44514e5593ca12d44e489fd086e27ec39781c912e224ac72989eb13ce27e43998e47135a389c46588d90eaa1d5c3b187650a121abc2dc8e550c5627dc7118e89908a1df44128d809cab12d44e489fd13ca10dc4958e5313d61ccc72389ad146e390e25389f29c4f0dac415880710263a2422c4a378e5e19d433782770dca28dc461468b8d2a129c345862b1c4e2fe20e4c92b1ca627ac35581c91c5b38b47234d778e6a39520e4cd7713f61d5c4958e5313d616cc4fe88cb105607244f24d7793ea394c4f586ab12560fd42d989fb0bc627c472187190e950b061fa873517c907264d683f5096a27244fd88f313ce27b421b845908b61a9c0f580b3068a0dac3978e8f0eae1d542848e910ffa0e441c9822d01ce0b1c160880d11a61d943b181c90b720cb46bb4e918a121cbc5538afb11861d943b181c9066216e46bb4e8f86d622fc4658aa7100e230c1c88277045a0b1a73dc6a10e95394e4958e7b12e20fd472986a71c5a1d2a746c5d90ead3a2e3ab87550a123a0e2ec88469cf724ac25a89c913f639ec1f989e5135a0dac3a087451d0627d44fe872f086e3a1422d882110462a9c54b8e8987820a8c1c84e858e5e0dac74383c105460e443fe877d15f623147424e879016203455688d31d0b1d5c30787649d0712d44e48e831c0a1162741c4b513920dac4fd8823152e2ab4711839113ee08b47428e830e621d544fc86c517f13a1611684b5139209dc13f89f90c562fe437a86709d07208455384b5139238144614e7b925627d44f985ab0e6a12bc25a89c913f623d447989e713da1d2c73d8e8313ee1a3c4fc84ab13fa2794398827f086e34643ab89f1117e2c0c553812f078d3a0e4f98e818b561cd473fc6990e9539f622c84611c0610cc1018b169cf7178c4f8854b1c8539e63998c489cef1ccc344874a9ceb0d4c10184609ce7039c738c22d1b5539be07981f5181330241cc4e6d81ce17542bf4e6b87320e44734c0f7122d399e3c987770eda) (ReplayFast.packedGroup 6 0x3cc66eb864e9e172e1424685af1bad1e7e68d879e8d4711943514b5d8d2e2d7245dc011117501be39d806e9d3f013c02886729b9314a429686728f3f148c3cf4d1f9a56347a437c86f1b91373639b8dcc86bb1a741ae42ab9a5a3a7a021c04305552a662318a98998f148c6634b4f8cfa2d3a64ec04719393a563988e94995f148c65746a38a461a8a6fcc7231e151da623187689b0b10746fc4d6f94c635ba5dfc9591b09052e39e814a94370e2c50d4b3b9dd22cea034c069177d2d761f58b5c92b71a344ad4c0b8026302a5e5c6df179522ee3a788ba858b0d7c1624beb8cfa2faa59fcb3f166d01be1f5806e9d6f0fd475b46778e6619da6d6c3831b59122e36d848a9937012464d4bf18e7a2fc2780c73d1e01363e0928d8e9a77045c69d4eaf8e9a3aba4f4c37f13d122ce02888b2895b014425644ab80a212aa797c41d037e06e4046819310b53c46532800f1e213cb6113829c9e571cd453d4f2984022a0a5f6c16917da0aca155c05900aa0aaa793c8130e252dae5b583908e2f1c5c5be4f258c1a15a278fcf1f1e471434790c11b04be0eba78fc0710d561ccc39b826106b93c762d88f1c996732cc0b44f1d80161cd439b8719023a01941fa8e3102a73a840a94b1181ce2c4278dc2e908293c6638d83f1075d2e2e038817f09ae2e2c0be4c3f987e230a730c42b1cc13c5e129885a9e2b1b143ad4f13957a1d6a788ca650032005c42d4f0f8bc63992764c6210cfa190245dc199071a005400584f511763b2420a4deb85261cec58942c584b60b12351c5fd1bd501a635180689c1f031428d4b138d1a383a254cee9162502fe02884a880eb02fc03a82ca9e1b0e14148844d07b13c2e2be857f0076036c2384da99b5215a2784c7270b193c1e03182ce9bcb13a42e38e631bca15f277bc00d005e329401d82cf0ca60cdc315829e963b1a9c1308ef706ba2c743538075013202fc14f8b558c5e2d5458c4e938e6a3a4a65dc67d1975302e00a8c0a89770a4c25d86729c8b19f47224f0595ee34ba781c1e108a13c062a981490b2d3bfe12f8dab1dfb00bc1674b5d8e6e2d743a545358a6a080c30e4efb883a064c0de4ef99cb63a2a77bc6a70e661d2c1308bf90c561bfc37a86db0ca60b3c33780330952169424d435d859e0b2c1ae86ff16fe0a7a58ec02f00662c741d74a9988ee11f454c4ef587ba07941ec4ed192c604847684b4f8bc62d3c5f54ef38a9e3bc439383ae9de3093c12f846e9ddf17ec575893a91d3064c4744edf9756126476f862d1ddb17d42f9800e9dd716042bf851109393ba6026804f07b93b9e1c1810f075d3b9633e862108f221844448bdd0c86039c11683ae9dc70b1c01882cc98170e1c6054ee186be018c12d82ce979b0e1c5e64edf9756048c39185829dbb036c1ed4edb88e62a745e74ed98d8a193a3ebc29307b9053e06f814e8d730a4c33883d907ba079433242878c421cb45558b170eee1b1c37386b90fae199c10d82869daf1cb421c86eb0ec53b56127825f10b52cd61c08b349d9f04847674ed388360eb2432c0f50bda21942b54ed190d2043c4b14ecf84be311224fc70509a6144c24f4ecd8d8e1b2c4264ecb8afe15f4089846a9d930cf41764d478e5e351c3c98ec78bfe1d92762c753118a22243228561115d3b0e27d86449d83359c6d54ebf883e0eca75ec5e903ee2c1a75dc93b14ce16745394b3f89ca149c2948b3f09a13ade3558071059d21be23384630add0c9e291876d0ee221bc302843107f6117419380ad0eed1156101845507f6085c1938aa49d67104c3df818b07f9077e1008eb0829f077c0a74e6186e62eec5d1cba30ead319608c8e62967f00cc24f466b870e11b2266c59f0d063982070c00b002a09ca05fc2c7017e0b2a037c4cd00de1a5c3a58b3f0526101433a805101c23aca202c2930d2e19ac2028eb2967f0a4c34b86770ce22cfc25487250b662c4a037c29307120f6421483dd027607940978011099a01bc34b874b0b3231941b28a9500a6257c75b893d141a26fc163822d1cdd3ade4de8eb712753ae60fd85e9160d3ade0fb80f302c61ec43d98aad104a07dc22d8eb59882284a266c293099a2fc61c48bf0899b1a5c3a58b5d05261334759c6f905992d7614986970cee19c42c4872507b9256e315826304a211b433a44cd8d2e1d2c14984050b120f7439283870ce211b401884bb8df20b1a202c04b05261a5c63286770cea1c74392863307ba0f6469781e50686018c053406f8d2e1d2c1498c6506fa0f741ec804d03ca01bc20285890cee19d41a1871d0c66029c697836500c62a52202c29306fa0f7402686970e962c4c723817309522d7433a825f049e1c74697406f85260df41ec83dd03ca013434b874b18ca052425d82cd01c219dc332806f1415038626684a880df1a5c149837d07ba0134632813b02920f6406d8dab04b20eb425d82cd04c208b407081e50e961664202844d0e52029c30f806f0b6a3acc53c8a7514e624ec4cf8a3f0d9a08042f48b5918422314464888910fe191425b861c89770df414983d909760f72435c95b10d50f7e39986970e950f5e1ef83d69d671a9c1f587370e9616944af47a183ae1e82758c05f0b4205aa757c74f1a9d3ab619e833f04552cce12b8b329d57263c11c896e967b1b5c59e4ea9883e2b5a753c24106e203a41ca45db8bb6)) (q (ReplayFast.packedGroup 6 0x107400982e506321f8c1a180c3001a09341ac832303223152006c0130fc6107418c82e5078e00341a180c3068a10a44b9896f06b61b7c0c88323036e094c073896d08b223965928a9e86870b941a147e3878e107400982e5063210340c8840986b60d0a006c2e5083a004c204800d11ca1032204c3c7083a0b9418c83438dbe0c82006c3c7083a0b9418c800d0dbe0c8a006c01301860d14214835f083a003449882e5063228ac1168253068610240dd81b70baa039c64089af141e28444e5836b0fc532066cd8d0691cb06441ad43c7883a004c006893105ca0c6400c88e503223e4c009800d12621b5c00c43bf878e1c2c1df42258e660c64172841d064608841124c4f8e66313a50dc8d10ec51c5664085f6844b107417283190642089434786f90ce10d7e18c82e500260034498841d1e760d7c1918321045a08841128253049a0d141ad83430322242c38a8a8f081a27844e28989142610a40618a1b0e5e06dc54580e70d1e305c3388e390ff9315628b81ba943710dc50d4c53954e2bec6fa8bbd98ae1d9258dc73707da2ef2569cd6301de1db250dcbb5163631ba1afc41d0026003449882e5063228ac543431980260034498841d011e0c6450d428f851e314a1acc01318aa0d7c1ac4a2b84aa28ac191434387160b9420e840f082a078418c8013001a24c41ad83428d870e2c75482e500260034498841d0d86286c206808f03220d6c62a8f968d87004c18c86c301862b4c0f0835a95a70b94009800d126210740dd88e50bea0062515c6d915a51b0e18c838b1d520b94009800d126210741a1ca2b1f2d0c661728013001a24c420e838b011e022c00c863511ca1d340f087c708a63ab41a183190d8528ae1728013001a24c420e838b049a3154515808f003218d44728ead03c2029a7cbc3210dbe22da754c2531d512b4e3708018835315f40d485808cab0b94009800d126210741c58f951f2e09543178ead0caa124c00c86d911ca0c8c0f08ad28cab18bc12a857d0caa17d436c80189f2f3e541728013001a24c420e8eeb1f2e15f42fa81a911ca00627cbc2e5083a0e2c009800d093a144c2888515180a0c8411280c3067206ec20481e10e521cdc2294f9585ca004c0068931083a286c20685f5011e06442be85131f270d6c1904f8f9b0239a27c6c4890bea15f27c5c48f02461602326c7470d1218ac1f58cd71f16013c14b8f8f0c9a193c01e8f8c8c9b193436e86fd1f2309b401884d89f1f1d1c7c58297009e1a24315865309223e362358daf14e53e2e34487330c5612bc6cb86749f1303cc0fa8b649f0f16ac2d980be9f0b11645928e22985b01746164f8388822b3262fc4eb18bd3e061bf83ac962b13ac58a4f7f88c2116c1cc839106a633b47bec0fd122d2de6303809703ba01dc0bc4931883a065c3a7893116f13dee2d68a909ef303ec2b54f7781d632827bac0e71cc53dce3b88e8a9ee3091448b42eb85d623927b7c08d06490cce3b283330ec13db60ff805902d13dae02f89d09ed308b436b831c9ecf2a7460848e58e9a23927b2c6d50ca13d8e2fa85f319bd3d7e170831a9eb71d3c6f1c1970821319e2a98c66850f10dc21889c90e9a1d3c66f871d050e122c4ee4287850e3d7a32fc6a509b10a1e2d48437086227244f0874d0e9e337c7b18de3040213e44e988ef139a10ec21c87150e3e1d5c58388bf119623242fd85fd0eba1d7c555882b10fe163430e84a1094e3d6c310865f0cfe0a1c05b84b49ec717542f18bc913ad378e21b8431139227843a6874f19be274c477843b087216642d0859d1ebe27444eb84891792378c2ea85f50a1e039c4a6859904021d5c465882b0f061f240d081a50d4a136402984b502c202b40698f6188261eac09c4f5f94f63d7621b89d89eb72a3421b89de9eb32a2421b89dc9eaf24fc52b8a2912222a1c4c2815f0ead3d561c2873d0a962c0c575814b009a17443a78aef0b8e105c1148df88003000402a80f7027205827a9ca1d149624141208b2314e2208c21c843b1ad61ddc73488cb1ea3201c7354ef58d96179c3ad4e699cb61d543ab86cb0bb22c5a378c225052e38fc33a812f1cd1162634782970e66089433a8387045a29ac50e8a4b120a28245378a690de225fc2c48e3f07b204bc1f683e7127226ec1008b230f62299c734c4a7147a16845f4c05f02d12c8e54b8aad07320e447348ef88b1329a43478d7b14121b9414b8733044a19d41c380150b1224e41f683dd02862fa405f4589885229c41168155040216241f389bb152b116c410882315f62a5c3b1870b0721162639983dd095216243a546f194d21a3c6bd86f914de28243788297070e1ccc1f58bcd152a093477a8429133a2c8c5ac806b1196381c49c4f4f9dea0f64115833d08a13d3669784f309e21d427a5c1171da53d263528e4c9e8f08fc11887709e8b1b6c36a8d4e9e8732dc59a8ecf11612256310872f04fe19fc3318899112a204c4698f4197262eea629c38b0c6609346294eed8afe3bb47754b518d062d4272ac16910120f1a15cc27f0e62017c72a82b89e7f152c5748e3b03ce3bac005814c9beb1cbc6fa42b984fe1cc402f88130fce2eec1e38bb305720dd4121835306962fda54dc867111e15b454d86429e7b09dc68a4f3b8dbe1b5c6a74f39832e06f279bc2e90dae1bbc3614f35832e2652799c7230c9d) (ReplayFast.packedGroup 6 0x13944dc8ac70e46163452844e5861e1a64160897d14c229945038a55175e297450c85290a3a14ac74789d507da24dc23d835c861f1a64160897d14c229945038a55175e297450c85290a3a14ac18789b91d1e275439b874b06ba11ec49b85ab14a10c3e04d802d0a4e14b434c8705014a0b041b3897d140e29545308baf14ba13b405184ef09ca2b1c133871d0e4a0eac20c841f13de1144435830f0bd239844ea42c18a5a149c0168699140e29545308705068a139416089b907e209844818651126e1c9425a83af104638545768a4c85831a645308a550a5214ac160835c94572c9460d42c188f624dc1608a5092070984328865716a61c947238b0b075e046c24d48c786fa0f941d6484f8e7a2f6a3f8c267187519e665586788dc7064c6fb83cd01c9161e1a684b48aaf080c3bd44d384fe0efa18dc25b1edd00d612d803506490a7e1b98f82805b00b436284ed053e296436e8f4513360c6c4ea8a65140e127e1a68b3e86371a645d78a5d1336281c1a68a5514ca0c6c1c2849f07ce13b427784e50eaa2ec4465893710563d2c23081fb10d5127e1a68a19120214744dc82390eaa1fc445f88cb15f620ac4038ed708b211841c883990876080c1b7837100462a9218dca65140e27bc2188bb6861f1cdc5d784ed014a0f9c66b837d15f20f6414e80150c5e08843298729075e15e42c38556853f13bc2728639053e1b8a184c529014a14b4399866f1b9218cc14d429f8c7200b415086c5120614a427680a50136149c2968f3b053e0c6c52e868f0e6619bc6e4861f0e4a18cc14d86ff0612134c1f38cd7109e09941d6868308e20c3c51d8113093d134e1168639054214a429382730eaa00c401e88c509a6222451d86830c81213e392890319a60f9c66b8265075a16642388a5502263694526431b8d8a142c31c82a105de26e418d8a3b0d4a391c18885290136149c2d684d1166e123c039431b8a5214ac18d835d9546293218dcb4f14a90bbe6e78cea853f13b479d86c514ca295450c89010a3a13b427784e50eaa232c4158807140e0a7c4dc8241173a059c20e886b03f63dfa14fc4ed09de139420f8419053d0bb6218845a805b0bb436284ed12fa0d7436e8f3b14b21a9c5328a07005a1d54465882b063626e41778755118a222445f8aa704ee2b344ea829307d629745288e931aee28ac526431b940e299452a84ed09de13946fe841f053f27bc43584311a7900b63538361005a26e412c83f107560b1c38d829e805b0d843538a0714ca14a42958755117e2314553888905de09dc56689d505260fac1468a5d118e0c6c167802d109d231e31085290a4e08b415f86451d9211cc64842ef86c21a9c5328a0714aa0bbc52e88c7146e2752463c5290a560fac5c78ee3049a213e463884e946f1d5445f8afb1dae1cb431088cb100e20ac55388c51432240428e8b3f06d62b347208c1b1c0637d43e882830166092406a8aa494572fac51d4693819a0f121aec35d12f9133e1a88b16853f14a4052852d0e4a0df41c0866f053d0d763498a610d8a281c62a84ef09ca1b8c3538baf1206029451589b904c228dc14f838116320ebc28582611cf60d742bc84cf02ea2c725d7c5290a5a1ccc5d74a378d4e0a3437f8eff1902213a515c4ef09ca1b8c53286a704ee1b143aa86ff117e232c52a8aa710561e0c51582cf146e2b344ea828d109e019401989370ca608046a58725085230be39b80531cf616640b4812f185d2b361b58437159928de53286a70a52029400a8c8113aa0a7c21b87330c5628da640c5290a56231a515c6c50eaa232c40385290a5608b411082631836213c4ea88c79e022942349c6c509de139453086e30d2608b4128826104c6213c4dc87551196201c60d89d507d62fc4528469394c213bc27286e3140e1a7436286ff1901142e39a8a5085e3212c1a483510f250bbe3498dc885db13bc2728a6105de0bc451586e3133613bc05282ed1742088c50382d10d8a2c64239850b1372231c4be834d14aa299464b83e7167e275264bc4ed09de1394599841b10d607ec2f48dd4918f1a641f886ff058d142e34c899b140e1b1437f8a5514ca1d5445f88cb118e2bec40387f3192e25f45c7850b13a9325e1a6823906012e3e1f582c68a173b5c3968a19120210dc59f8c1b1c821d8c3b2835105f61b9c30786130a1632ba59fcba5155e1d52515c2f10df628ac294852b15472bac5284a2b8dba296453086c5149a29545a78a3b062329442d48b3e861f05d4017807285e3298452e82f114b213bc27286e306220c3c17782e50d8a14a4296868f0e66372433782770c3e281c52a8a6506120a4c6fe89d513721cbc21b88c31d0e30fa184c529014a149c4be829b19a626e41208755118a222432086450d0611cc51d84d10b522942178c4ef0dba1a1c5d08dc885df298416880a509de0bc41778223044e0c241888a070dba29644f786c5145629745c789b9154625f43538c81858e31561f583f513aa24dc52a8a6504023902551c24119d62a8c5ce4b8f86b2334c4be89d508560dcc5dd83fb102e202a57fc241171e33aa515c68f1b9124c6317825115fd242e7498e4d017d1f8e22c8aaf16b110263a383ac878f1a5464b435987e22cd2112c00d078e1b7c112434383a2059218cca6b01f624fa006c41d00260b9418c83c7001a242c204400d878e)))) (q (q (q (ReplayFast.packedGroup 6 0x9043418391168619363be85d5190d15d6000870b0aea1df41c88acf045a28644d04575805a18ac18c851f0e56000453985a50a961cbc4ed8a53144a243427e84af104a23143aa87570d8a17542848bf90c9e398c01c84930aea360c35686c91342095400d80110712052400b87290b9e25da2bac02d0a961cac2db882f02962584028811108d60a5c74b80188a3f13f418c80010a3e29a42668a7d0c561a24384870b01f61fac2cf88050efa2aec462856d0eaa11cc76c451f80021cb453f44fd80021cb453f80010e5e13f453989db148229f42d4864d1ced13f618c80010e5e1c2c12083910efa209446287550eae396c3658a73121a289452989db1482365c6c185a90b6e17740a5854b14d10c660008a8082bf039c07d8902800313f42ce815f14de057c27e859d0b421664397872d0632175400088550aea147a42ac4f5126d147e4f08a791516231c523400184021c2c0798e250eba00041c98439047208fc402877d178e1e0443f8825034a18642308d6b0a02147c1568ded008a0582000c70b01e638943ae843b09fa1684100872f072a2754402834d06a62f1c3c0887f034a1864280853710aa214c3d4878d0002021a463c4a702950c6627e85990b42057c1008155118e0c6452348c782be15d62a58a7886331cb42bf80e719e2059c5458a7916b6129c4f58e19079a3d520afc02d09fa16742d0859904021cbc396815502be15d42ea85e70bb217a418c877d104a231417684611ad636046a58167069a10a421d88c71cb63d4c6b08bbf044a266c5108909149e360a4cdce630222048c454846d1ea9231e4ee8a8514ea29ac52184a71ea90c6638583910726090418c457585421c2c3ab8f57119609046ef415f89fa16742d0872d0aea296c516891514ee29b4522815f0a961bc63ab85d51ef515d6016863909fa16742d0859904020a840aa838f0e161cac73b86890c560fdc463839113aa20143be834d178e209446282ed1a961d543ab816708521b142ea85e917f2193c01e86f113362e142ba8997147e255c7ca8f55022211b24cdca67025a36bc51e46f19336398c51e86f11b5e225a27ec2010e5a055438584fd045a09044f78a07146e29545d884610d8a208c54b839301ce0c645fc8a4c94ab1cb454584fd04822a1c11c822d17f2294636e89a6946f281c4f784fd055a28dc073890309fa09044f78a07055a28dc073872d02aa0c644638a4d94ee398c536431981ce0c647318a74918f08e41168bf90d8a1b743aa89991326239c46388ca946f08043858c3094331b745fc4a0789fa08e4120822d04021cb438480fb08f6281c156816b14321ec2503c47b09fa08e4120822d0e5a1c245038a191045281e23d84fd04720904116872d0e12281c43d8a19953a28da503c20108be1d7421d8439140e178423d80fb09fa08e4120822d1a5a186c52688670f062862526c72d0e1228de5e784731516269c543868f186d28661008d3303be0d3c6014a0784021c247bc886710c220ac43e8a0693df13f410087090baa286451b80fb1ef2219c430882b0f0621f40b58617055a27ba50cc4fd04021c2c0798a18946f08042ea8a3714772c1c3ab875d156928de2ea84fd046208fc11c872d147628dc0b34a1998620e4c1568a18947708043858cf108620bb40748821104a20a451888150f6621fc1fe8d330c2e17043b985ff0f7e062a27ec20109fa275251bc9370e9a2a2c4d386311e6d2866402877d10fe2094503c61713df1d7422f49d58e162daa4cdca67147e29d42d6848d0b0913f627e899a93730aa40b444fd84021c2c1c888050efa21fc4128d4b0eba185c27e861a93370d4c1a582010e5e1c2c1c888050efa2f1c43f88251a6634b46a5843b0eba33b43c8861b0f52214429b8eb100be03a46ba497d8f5204e249bca6f12ce17d42f98d4e920729e47318a6e92031c1c38584db09ba1db416e821e918f201c415870b1a960e446b58d81087608fc1188e6690d71e0c41583dd07b204bc214816908be014c736479d870a0f72325c6330e46129c2d18b5b15d2052c02685c71bf114b623c8bce8a571a5c39983f5161114a61f58b708a4f16b46ec451d88522e9a285c215154913be090808d037913b61a2832489cb3df41cc435d822e231a188cf47122e03bc1c9430f823e0fcc2d88b0b184a192c184c25704d60b062a7846e814b18943ce40a3844e0a6a04dc0e91e8d00b6052802d126e0fd41f6830914ba27541f989b912fa281c50c851d14c23a3c532402d814a14a4051852b02aa1d043a3802d12fa0b044dc8a5107ce16342c78553029900b601685270a5a02943a28705068a29945308a07013629641f5836113aa266c21b87e28583281c52a8201005a149c29680a50e8a1c141a28a610136296450c89010a3a09045918b04814b281c04d8a59005a149c29680a50d4e1c141a283611336298452a8a650d9a1f8c59f842908622ec44ea8167126e1cdc1c283db02862942052ca6112fa286428e82c113aa2954532830914ba3a3c4dc850b01490c263478308814b10dc0528a3b0d4a39347238a4d1b4224da052c09b14b2286448085290a3a14ac05242c1861e0b0451d430f8e6e026c3528e4d06210b064be809b14b2286448085290a3a14ac52a80a59a320d7204dc09b005a149c29686990e0a029416083670a5214ac18787410e8e) (ReplayFast.packedGroup 6 0x29662a58f3f0b2529366308c7312d5289e2ea8e6293f327e42c649d5891a3ccc7bd422580022a3c4ea83eb13c629ec3988a8d142a0a843a382251352298c51a891d02aa1c2c541820108f629c470c854b094e29242d08a2707220e4c4f68245046a039c07488cb1192398c3b8882b10fe1754526846093ab000411289a9131608e450a834d1e522752112c001151e1d1c11283eb13c61cc4546869714f628541508a63146a24740aa870b1506080423d8a711c32152c2538a490b421b8c5448a2707260e444f680e701ee03a411b88cb1192398c3b8882b10fe175425a8a4d8556116a513c5a1040220143be8bc7104a231425a845b077a390c02d81688dc709743158ac4844b08943a3874500022a3c50a870b15061b8c4b480f3157e3102371c00108f629c4100898b071e1c2c3718a89048229641c889d502ce1df41a2802d083a1d343a788c51e221d5404785f50caa09cc3dc46e38e3a1c2c36e8651045a0954134839110b61df408888c51c96289a112c001151e1c2c112896901e60e4c3be88c518822a0a112c00102aa0e3c1fb898b149a1b8c20e8167000229ec3a28747151e285448f870b0e562a0c100847b14b229c4544854b14ba08921b3c54b06cd1b8e0008a7b0e8a1d1c5478a15123e1c2c3958a83040211ec538854b14ba1b8c0b38a591512089636e8225149212ac02f85a115d2052c61885c71ee908965c2848d0c5e11c40888dd6805b00b4112400d805a0032582c02d1dd92bde0168f9686bf00b41af46c3805a1b0a3d0c02d0f412b9e0168ede954700b471b4365805a0d92007c02d001d005e0168016939f00b44e74a01805a280245bc02d116d00660168018818700b40614a95805a2dd2548c02d17290d6e016835a94cb00b459d4a61805a312a3e3c02d0f8d029e01680a68dc700b41c282250dc634ba52ec54b051e3e2c2f984ab02951b8e1c281110dc529360008155071e0fdc4c58a4d02ce1d140008a8f142a247c3958a8308f629c452c8a890c561b743278bf90932095442d8ddd15ed2966100800114c628d448e870b04822e7459189d50ffa1df4411834b06a6205446281c31cd1293601687450e8e00040aa838f07ee0ed44c5891f070a1f1c0548a4d1492017c1fc8001151e28545318a35123a1c2c3958a83040211ec2d08c3114e2039c52c8a8904822c8c4ea88230f620d2c22d816903a2207252cc62b0dba3cc479b8aef09263c42526c155071e0fdc00087450e8e2a3c3958a4d1506192c52ac47b14e129360008a7a92e318ac36e8b84892f1b8424b48018ba2164232ac123092a16122c4c269092f125c32b452d805a31b400b800f09ee34ba25dc0fb17cd0a3e2be803b0afd0006397800113c21cbc000828f13b216944eb80fb13b6166425d4001851e1664396800114ee16945368a7f01f62a2c25dc7091851000625d80fb00020a4c34b83eb051e16640aa872b0b1216a44ad8bf102ce19542968a0d14262ae42f188008b1329cc23d8a7889770004149869707d60a3c0aa872b097616942d48b5d17e21be432a8b8f1dc6162444b44bb80020fac14986970e56299c5398a0b1216080425d86750ce608b439286e507b210a454a4001851e166400087091302260c4c485a512fe03ec614452d81f61c243858431157238944028a4114fa2aec296495b85260fac5f88b5d0d2e0e14202851e8cab18ac4ad806900e90a3e397828f0caa275c07d870913b6167461489e08cab1cb432a828f14da29fc23d8a8a8cab000414786548cdb16742cf8a408cab02844bf898308f62622063c0c1018e0b32147c0010e5e1cb40aa870b0cda152c32a89d3139a23bc4ef896f13b638644f084a71396274410085a1147617542f485e70bb2398c2be894d01ce00ec0888cf1186238941c988a902ce016c21c843b0efa0a3c58b88c51c0a263a32ac0010e5a19544c388c78d4e14a232ac02d0e561cb4000872f0cda231c257854b0e1602844bd897511c6260c4c489730402168451d85d50bd2179c2ec8e630afa251c073803b022233c46188e25072621644b8805b087210ec3be8655162e2314702896a918f231c4c38a4507d63942463c8c71d2614a43258978918f1a5c34a89788cdb260453b89d901431a5c29440018142231c000866d0e5e1cb43958a111396282c50785a504821a3c749864b14061a0c39085d5146f1c2c503c801072127be318874d1e6d1c862d2854b0e0e1c2c731857d01ce11cc5a2464b8c96129c481466d8002284a1b3c5a31521028646380010e5e1cb43958a111396282c31586890b4a3a4c48184a700021cb450888c714161a24749854b0c561cbc4e5872b01421ca41c383890792228418ac67109321bd432740a18002280c4638a0b0b4a1cac3968a110e5e272c31586891d26240c50685a11426017c028854b05421c844f789770bf617442e78ebd0c0e2544050809703d207741f08e3f0cda281c27586d50a7e2fe43278705007a0d9c1898315114204440db4a078b4a1d4456a85f5133527be3448e930c561c2c395812f079e19c474b86f517f2193c116849315aa172c731839101ce2b9a481cb03079e19d2463c001141203ec5098a0d0b3a178c62e4575845a2fe228fce3507b913f6069818b165e04e218cc0bd00e50006000872d14fe1a3c28f84fd06320004383870b14e6152c2d2857514fa)) (q (ReplayFast.packedGroup 6 0x1e7466c83da9eaf3d5c7b7c5ab05393d5e2d589810b6616ac2cc8f2d9212293c5108a3f14f229dc2f18757117e232c46288c915f620ac430887f1dae3b7c29a80d10f261ddc118823f1e8e2b4c2a28c1c99072a5c54e8c82853b16c4533420586763cb205ac0b50409089e14e83e1044e103a14ec3e1081e0cec14e4f5584ae09ac4504f4b869a268279fc34d08c13cde20c845908b60d340fd894886bb045c1f2837d07b60d740bb4d7f9afe0b6a77fc0cd02093bb61a98cec83db07b40fc87769dc73d1c2724edf88763802763c0091101139627283909c731ddc676834b08bd333e1998b1688ab2e7455c8459047e11525efc479110e2a7412086430f962f7c3118625199d1f2e23c8887153a1f2c5ee4a1b83e6185a04bc673012e38e21aec1171e960ebc228803100ed025e04b85ab14e616ac53d8f870b6216ac1ae8a670b6616ac4848a4f144226047638a3e86bb1a3c39d8a6107ca0df4774862b0cde1b9437a8bf916d209ac235813b15f210a4533895f14f217946cd8a1a812f16c47c385b30b560f941be873b033e0d7408b841b02e236ac116868f012e3b644c18a4114d2212453e8a810d0611e43668b590c8f222c32340978e7629846d583e506fa3ba4315826b0cde3d3409d8af902ee199403bc09700ed3b664848a4f1442260451f8a671d8f29e468c8a749c7338e4339c3e905261cec7c386970ce538e62d589bd141629ec71c8a729d3b2c945ce4e399d3a26020b8c1711c713a7674e8a789d7b042408a88b09d5b042408a88809d3b16c47c385b30e7616642bac909149e288451f8a670bc634643ab8a75119623243158689105621fc3378d810a6a1bd42ba80d09d0f08e43418e8697030e1409d8b809d0f3744366870f16e933be1a68cee9c7f08e471f4e6d883a059a068c5e30eae232c40388bf15f60e441cc80d106de04043b687710f2633b4763445581de1152724c1eb036d38fe5ce8b251a7138e61048a649b7f094c132885a9ad335a46df4e37875e097c7754e358d1e335a718c2010b3a178c6d0875d160d20061c48553029220040724c818be617d464f4a618c6632020f1ca610b1e078c0ee81b69bbf044c0938d2e9bab00044de4b1b83260392589c72505262c6c5894d07801e00646834dcf8baa185a421c4991085372664d84c2983f307c3aa4daf8a2217da6d2ca8f0e5e27826cbca8f0e5a2a2a6c1c54b023205fc2c080331dd535d609e817c9ac3141c0128dec9aaf04546ab4d07802e22b2666c5d50bd2398c08c8950995712644504b0d83f62c346204c97801e005c00c8868992317cc2494c879e8e3a72036c363041201b2640c2970ce9319604c820c8d17299c2cd8a3e88ab07cc22a426d841205fa000c26d13be1a2c34b80010df231842d583f50e561d2a623c70908f2166c2b4468b8d16277e623872d0e5e277a51bca150e5e272a345c68b13c62a0c4c580010df231843858a8f146e232c4038e2318362b3c544822d143226a251bcc410eae25a42ea85e318ca29c2345c72f13b625bc00086f918c227843458a37045a09047558a1913b91a2e2ea85e30bd2275c632894c878f1a2c31586f5078d318653d872f13b11be64a2872f125109b637c826c96371a3403446f987d600043958b1b0df216ac617c143154614a45f2c6970d5612aa37cc00116360fac395864d0d2e0a4c5ae8bf117ca1be42028c2f0a3d2f9600080a10c992c6e1f5872b12061a5c149893b01423e1c339c6750ce61c941ee813b080929763838683199919ae0a1866b1d250c562498b6884db0004395826d062a193448185ab144f050c5518c3309550c56395826d0d1e0c545f2872b0d1e2c2453c898114e6299c2f18a27146e090453a4a278d1e1cac73b862b0b623e1c3378a670dea178c5fc822d146d0c563478001124624f44a1893b1d260c52335c54b1d4a38c4334866b1635240e53d872d14ed19364a2872d128109b600083ed128a1cb44a0892d127a248c4a1826d062b24e42f18a37045a31dc5138bf884db00041f6894512761cb44a0893d12461d143a3872b0c9624cc136893f0d061932136c74700020fb449d854b14ba208c396894112461d141c7872b0c56240c18a8729144e2fe41168a370baa17a473189210222385c491826d115a0a5c12a8e97124a124c69c874f1255289e000870b0d8a1b743aa89250793289c465426d8c562da432986dd0dea35ec13643158c560f2418a866a98bb2f1c0b24c5583aa207227ec47b1235072e0e584fc989737dc4544c2f8e4a0a4c33a8ee30cd513262bf84c90b052c4e149866b162530a614880a6817706e40de81d90176083a601c54b0b463e32335c3890cd52fae2398b6897b7003c00b801911012efe00b800f0032006a5dbc01904d92ebe29b86148927126424984f7174f005c00c846a972b18bc39446e189261b8432b46558bea19525bacb9707212dc63c1812f02d12dae0918582968b01340288592899b291c54384cd14dd2cee026804f07ad2cde22d8b2310452afe0e88168844b30bc1674001957e00041128a7114ab11ec5414225800229541128b2f8d4e2b1258ec42908b5295652a80011505295655f8001131629540008b1d0cf61a64544864d14f52c760008225158b3a4c53d4abf80022a3a513c807159d1c860738a268c9b1c2c12083910c9a1c8252ec70b1c91) (ReplayFast.packedGroup 6 0x2a9c57d8f40939310dc21889c898533d541d8402188260d4c0104b1b8aa62c6a466ceeb007a1602035cd010f2500c603583ed0e6e3124018410586de0dc4082403180d600c44668a7a97c730cc5244b81892209a46ab4b5f8d4e335a59dc37d07d20b0459d8402858301c4032804b023e0ebc127826105823baa201c11f02fa0ebc790804d049e3bc4235858084570a345e6862f1e9e100c1154b3b821604ec0be4aff8d4e2d7a551c737185d00c603588c7006129963538b0888a3252c75c89c4813f0314532409d809a013c04e809f16761e74228449b84ba1a745b68bcb186e019424d40318e6e0fb40358c490e6e0fb40358c3300612a564b085ed059638b240cc36d1c3500c6018806b0956206453940318e6e0fb4035803106fa335c7748e350d321a9425588191db2047c1d683af152a335c33d8a26952b106413282531dd6153c7a64a2794f2260453b8a75133e09b63108dd080631cdc1f6803104da2c243478f4909563a94505426d806225cc39b83ed00d628241368e77141e289c6828a02944f284c47b89ff140a3462136c03100d6233450540318e6e0fb40358a2716121a3c34c8f490e021bec2558ea5130212ac75289bd09563a94018816706da10c453c8a771212288453a8aff04821b2c5ce80970ffa080c57d8bd90ec900c639b83ed006104fe5438a57122228a41e9896280630e1477484ab1d4a29e45278909144229d451f83d31d0e257c4cf81191702003420e888119b2023409f8321064a0b84018826d014d296e48b8ef8944f01ac1f68e4f00d623344c0806b0e6e0fb43a586a500d623344de868b1e5a299a466c73707da289a40cc73707da1a6e0a18aa28963201c41584b112bd189e129801a87a7310446582cb9056201c1e9400384720d3479f82030f261fa400188cb1c0a2d6416140038006201c3f982cb0731186e11c8b6319510f5e54583d70c3505ce218817288ab29bc22a861b91963102258ca4f121228841e94455900e20ac5258905143a0f4a1ebc807105624545168a5b07a707b4076cee306e203b20f6cd8103da116c776846087a317a46cd43979a72267a1aec6210cfe371a19cc48d0d361342193c73d02860b7e0be817b017a2992165c02305bd0b0e76f8d810eae1d542f385d911462c5c1018f3e857f1a6c785429d816e186a148c9491882269a0f4c1e91a49089e1a9877684130e1411341778bc61d5c465882b04723cfc10180d082e70db441588071032115422d41718c22116a0b6c5fd1a69025e74e82ec80d73df42d58a7306ba025c03587370b560fa453b81710216046c0b68b4b110105c62d585b3147e0a746d5822d04b209840bb899e80d71cdc2d5835d07d2025c035816d1696282c2d58a7701ce16cc2d58599053a24245108a3f1d5a257c53c85e503f63ae43ab8c0d117e2314464870d15562bec430887f1dae15c430e8cc7096e12c46c4406b8b56025c53b806b06ba05cc09f813b009a16cc39b85ab07d20a743538171179a220414883d30596096c10442918e6e0fa454a8ee11f1a08264cf8a3f045a098c0bbca750c4219f423c8643111223145ac8a7882e301341ea8365059901ae2d58a0b0b560d7404b817114ee16ac10489bd07d21cdc1c483db085200444af81fb00d605dc53280c301520ce2035c5ab07d21cdc1c483db08520f741488011001616c42d9805300d60afc16180a7089e07840b380e506da1c8c2a08b7d064d0ce61f482070b6616ac1168599053a24245108a3f12be189c07f85e5067215c42b584750e220e5c4668bd886732174433886115f61f2443e81a50c3a14045ec420987d21cdc1c483db08520f741488011001616c42d985ab041230a40538177089e063c02982bf05860394391854116fa29dc0b385b30b560c9c1b689bc864f166414e8a3f14ea188433e84790f9e2b6c41d88d110ba1314792876482e30d741f48737169616ac04b888100ca29dc0b8835d07d21cdc5a585ab02ee33a463283db0e4a0da444081eb003a0f447c985990b5616c453a862102ce16cc14e89bd1212288451f83d712be17f42ff80ff0bca0ce45f1823710ba219c40a8adb10561f242a2832703493e4e35086510dfe0b3a632c1db18ca1142674c35d07d205dc0b88737169616ac1c28ee907b6030c440820707a308b413183398b6616ac14e89bd147e257c53a867d08f22f8c3108ce8840f1a9c167417186ba1cdc1f48b4b0b5605c4032888082e30d741f48737041205dc0b8820707a21a9c19c4f8d86ca0b3a7abc24f04be006a614c20918513786127825f11413436127825f112d27ce127825f11010f5e68689f307ae21e26a6c0e7075d34365338afd12bd30a610380a68fab11bc3ea420980d608240bb43d795f634321e8cb3b18520f5a19cc38507a2114419c82cc8b2f15046a6859697b31d8c76b86e7195d189e2f281fb163d0d767be8f831efe0d742d5898086bb3d5c04b85ab053a16cc39b85ab07ca0df42cc8a791212293c5108a77147e178c34087571a3222fc4648a7515562bec43f8ed706ba257c0fd8ad10c3a331c31386e70ec62f64330435d8b661cdc2d583e506fa045c0b88dab04d6095c440813b15f2378419f835c9eaf3d5c7c1c5ab14153d5e7ab8f7f8b5629ca70dce1b17393d5e7ab85ab13793d5e04b8f571efb16ac53d4f798dba0d6c1924cd9870a))) (q (q (ReplayFast.packedGroup 6 0x10dc0fd81550bca393c55989c51462246478583f30cb205cc2fd85ff14f21cd46198067148e12ac543859b0b1a11e444285411c3a15a20b9c1fb086e17945598c2f10f22bf453c859b0e6a30cc5234103801a155c01888ef139a274c4eb89d90e6a27841e9817680db07840cd400d8aae05540b9800d11be254c4ae806d12be1cd44b38ce912960fcc3a58c330d32255c08189628a1b046c688406d801a25740b984371d5a259a006c173086e155c006806d0eca1d8c2fd8a670e6a14344dd83f31d3a3124619874b02ce29b4255869906e616345358bbb0a821884793450d8bfa29bc5258a1d086e3a3c71388cb0eaa1d5c35785e70c1e212c61f88a5052b09ec376406d94de292c50e8905086e2364468882b10262ab4654899d1c4e26ec08b83f31d3a107c0b38db51dbe36bc535400d82e610dc2ab850d052a003453c89bd0bc6045c1f98e9d1a6a059c6198e6118f100362ab8295001a3c2c2f185fb0e6a319c291843700621e5403683f3189230cc48a8a2d150a3464522406d886e1cd42fd8c670bc61e540aa88eb136223b44e1861313821a3c081806d1369040e2f184370b36040c405887b0a6a1e5c3a988c510c222246e147978bfe17f429186c70d9632bc426827b0f5a0f041df8377026d1e5634c874b07e623b44e186130dba2fe45c08b688c2726346ab8756801b1cd42ff85fd0a4617ec21b81550c26178c73081671d3a23ac4d88795095e00344e0867f110a202c4078aad107e1d4c66086c70d961a8a006ce6102ce3a7439a8c6702aa2e8c4d888eb0cb210dc5dd84d306ee04bc09b85910f4e1c8c2a88ddb0916007464f889d0d5a0034425898d0d9e127a3cac9b111d619642fd8437136a12ac2cd858f0b1a04bc2a084d3101620444068a9d10fe234c2b4853508ea2f62309c6590e6a05545188919138a019c1f98e9d150e30cc0b38621110a12ac1b9880b0b1a15043e7429599d229e421b836b146633a44d3891b123228c42ff85fd0bf6155c018873518ce1e54545868f1dc62a1c3098a4700db129c03687970b1a050439180a706820a5433a46138bfe148c21b859b08f21a0c5ef8823101620ec43d88d11bea230c13d86129dc718ac52886510c9e2e06134825508d51e562fd873518ce10dc1b58a33134e19646378ee3101a2a1c4698b8102ce1e543b14b81923600b420e88b1011a09a45c08f79095605042c74ce9886e33a2286c173086e155c784850d1e423ab4785ca8b0e663c2a790c43704fe05bc0b38f1b9d3a26f2286c1731e1210dc2ab87350a1a3ab478541038b361a0c0814f0b938a2a2c778c3f31891143621b827f185e22fc0b781671d3a27c44e2416f9de20a7a033c9c507e639fa01fc4a700ce078c286803f02de3122784c4371c4e23643b24ef1901a234c3b24bdf8b362f7a776ceed0b191e5621b836b1466202c5538a97102e208455c8c1b07fa0fec6c080ef04621adc3ca4eed8e460d02771c24106d631bc33f862110162e4e54b8887182e31a43e746139726184a569c6951c8d0cce1c681931e36005a0cbc197001d05ce01889d7129a155c19985fb0062276439a8c670bfe274c4e688ef13c205cc0bbc9ab07e61d2c61989d10d3234644ee417393c2178c4e989cd11de1d5c465882b02e636040b38177131e00b4454801d1cea0c462f18757119620ac6c088070eee0c4406843338aae00c4569859b13b2274439a833313560fcc619433393c2178c4e989cd11de1d5c45f88cb15f620ac0b9833302ce05dc084898f005a22a45c089dd048239d40684ed38d4a391a569c03115a62784756c5e30eca366c4684ea5867a076a569c9c915a626ac74ec11707e60dfc7694ad393c2178c21c843b13a627344778757160e2314101886119da1e4c0688231047e3d1c48b8ad3188715146214c9984fe3262748c27f053d07160e280b48ff702543fd835496df094c5b74e4f81fe2396472845a99b31c6c62c48858c4219fc13f8bbb09a60ddc09781370b1e1e9c2508ddb0cc6221466c450d8a1a00f426a4cd984863362716cafb154e38b262cc3690e4e31641e14e2d894e1e5c70dc12f0cf1372613283b09727183c306845f06a60aa46e446798e720efc1e1827717261d8c2fd86e50cf12e060338b80816302c430e4d018e363c22084c1091a01155e2d885571efd15d61a981f908bd155e7c18575006216ac4af89d9086e299c0fd85e5156629e20f9c1f30aad37460228047077d15d62d885749b5f10f45d283531cd100de01b849c8aeb15d47bf4d89996e0ecc1d683810036099413589a114fa18561a687e28aeb16ac4c085ab0e8e00c45058f870b6616ac2cc8615086e15d408b8d3594ce28fc53c85e31a6a107c3ab899f1aaf232c4158ca89a6b28844848a4f196e0eb41d98381110234641358a748aeb26f45338a791e5a1ccc2ba46158b56276205ac617016a1852682c02d11f234044508269011a0c8c19281bf037a0b843d04d01871a04f458d4ce98bc63a42309c535038a326c26084bd0552117c3098764946728cc65447a5871a2c6a0edc1db08a5040e23c8a9d0f962f742b48233048615143b987a50205074e135801a80432aac553843704fe2eec61784d31d2a0dd41bb81d30dd604dc3d387ab00421db214ec0b3053933662418642807f02340df81b7007e17346d74c65832637dc38f80e4985f) (ReplayFast.packedGroup 6 0x6dc0dc808f061a22f42fb400d954e336400683b10b1e0994129846c801b2bec553812f0b1619e2001c5570062003400189cb12e6284c082873318920fcc4d7836b072e0c3c2bf85d504220a445078241140d0a462c0857f0e66210c344862b091a1b745fc8e2904aa02fc45082910b8e319a082c003001a23e42ab83c5135e282c03bc3f3023e01dc08243c986ae282a1e2c00312e600342ab83c514150e5e5098119072e17a44a843c5861e284c01889cb06d6284466683970b020d5c2398a0f048219fc3108b90872f039c63543578e6a398c2c0848d09562bac2c981e71a490c3e2a58a0a8523152c421848d114204f45bc8c6682f32a9c57d8bbd119d04162a587351cc616046248c330a2212ac08285f8800700c4001896f086e26240bc80b5128d05e6001800d130204644c4803112de155c2a587351cc62d142ea807712da0714084c8bf0ead04162e38aea800700342ab803100060414084843702f229e405a895e82f300c408484370a961cd40bc882103c63c2c05a894b1de225920bcc73502f234f44a5811f07e6398c62482910baa2594730816685233cdc7c041799a7a259a084c9e11356253408f83f303f602d44e4837f075a10644c7834d08c2208c5568b5913ba1a6474989d8820b000c00685570062041421b810902f2208455389bd07e63a740b38373177629dc63c8c4882f3155c0018031001a041421b8109023232a478d816702f226f41f9841f180e36d41d9871b0e4e30cc4664179886e0d5c4c689a507e639e2084c0310aae00340018105086e04642a587351cc62d142fa85f300ee327c4e2810910422a9c57d81e30eca270c2fd8631007e33640b9872906e61d340b341098232398c2f985f5193e1ab44db88eb0baa152c2c08735168a10dc654898d08b2116c6c0834503e622ac0848167086e39843ab86ed16ed0426084841d0d860ba4235808d116d041647889ab13b201de1f981190a961cd47318c33061e23346c181b10765000e0188003020a10dc0188003020a0dac006855902aa01dc4108823154e2a5c5568dd11bea2b34711827918de2b3c1c8813f0522346c116817914320f5a03bcd3d00ee259a082c8ef139a274c4f083d31299000e01880031eba041215fc6c3083a1c9c38f854d0a9e11bc207865505d2003a082c003001a067c2ac803102aa27641b581051042208c5538a971ba237d456682791a3605e61b58391153e08fc77f410594f201de22c8e8508b5000e0068119033e15642ab803102aa152c39a8e63168a16042ea8077085210dc218843b087227244f08f6302121d5c3a688cb1056201c001841d0d860ba4235840f10860da45608f588007274c4e688ef131e3aac5678003020a0e6203bc00d0232398c2f985d50aae152c2c08735168a067c2ac8031072e0f140e287fd104222fc711845b0eae07ac49b8a871e8a1a6415f84990c5a1944708813d18ce05e403b8606878f1b5c19143c5878a071441043c59952116422d8e85134d0e5e2ea88ef13a627847b187570d5a22fc4658afb10561d943b18ca91b02116422d85fb0dca263c0f9834515d61b5c45586ed0cb212ac35284c686af0dcc5dd8aa710420e5a036c40f00da105215ac38108d5078e5538c2f18ae134a0e2c43718a5066e34f8b8482e72a9c57d83c3022b38343b240b583f605ca01fcb5b094e386a006c00d141225cc47b89ff140a155c509803f135e0fcc5058735038900fe0068a0b001a00c44e5836b1412284c2ca8951033611044f289730bc6084420e802d05e6111c224842911ee27fc502855702aa1cd408488a1003a045404683c7141e09040f18a110d1e00fc501859b0d0611e45ef80b50fbe20ec2fd82b506ae128425e8c2d198e327436380ef16810d5e39a8eec856b0ad415b805d06ad00fe04681150e6a00fa05ac59b17be21ec05a41e386d609fc33f83c91016224c1e28cc1025e12840f143c98cfe1884120836b17250f1e084802d1142045439a841d0d321b7413485891a0a194462f871d0e4a14b2108ca13132207861e4875683370034505800d1412284c4b988f713fe28142ab80310e6a066c4d783f3038b30cc3a58a030d323464507419b8e6a284c2f18973139623dc4ff8a0502aa0dac0cd85fb0bfa071434781e1141e09041088a97110e2ab460b875301de04043658d870f9e1504634858d0d06129c50142119016234446788c30ec604bc13b86e5191107863478a1313961cd42f183c71406166c5d1862b119e230c09782770b2219c42a086e50dea1d8c5b4885f11a107165098a11174631ba0cdc36b0b2a178c47b8a050eca236446b881310fe233c63788c3025e284413b827b0422280c2cd81c482071a24579400d8aae00c4006896f12fe10dc08181fb0bca393c4b683f3131226046208735117e23143a58c3318922bec34c8979130e12ac3b289850bf634047724103806200344b7843712fe25d44bd855702aa251c4c485e3020625b41f98e9d02ce0dcc4c087570e6a22fc462874b1866312440a8afb10c21a644bc898707fa1d942228985169e2f742e080cf0d9636f2081c5e312de10dc3ab88bf119623145538afb105621846fa8acd0eca1d8c22d8edf0662080c308810282ef151409b410391c625ec3bb87a9026e019e0778ca0801b155c00681fb020610dc0338a6f02e7116c1e8882280cf)) (q (ReplayFast.packedGroup 6 0x26a4547803113c628541b580b30b622a0c5318a35033e04640a085d50bce1764570857f023620844118aa7102a2a5c60d822d018627f421588cf1ad21d52061c91f0d86107415f8f2f10b6076c061808d1ebd046e08c85b10afe15041b58e0302ee27f421584590eaa046c4c581e11c4e1ac43894177923e1b0c15f851d1e5d05063ab8a8e82373cac07fc3f514c902ce0498f2b150629c405989c707e603fc2cc859b17c503fe0498a83142a00c44f18a8f14e202cc4e389f1119221fc46288cb105622fc40a8aa707e6298c51a891d02822a2407f89a9023627f474e896903f611841a6898b02ee29ea08dc6cd1c06178c215837317720f0c26383fb07fa0d243bb82d505ea034c3b884830b1503fe07f89691a7a10ac4fe837f08322cac1d683ab02363c5a07fc41f01fe2cac6df4141919620ac1f98f2b040626a40a089fd1d3a0dfc4b481fb08c20d141a6898b0d4e098473d8211059d0506465882b117e2a9c215837319520f0422c898b04ee0d1434c81408407099c07f89691a7a10ac6f889fc81ff045c75f40b381262a3c5388a830bc62ac405940ef8d3e195c32884911ab502ce0498a71150602cc2cd8a490b3200c44f18a15151e247c5318a35123a03fc465880718362a7c11680e701de13944c583f51d6e01c4750836481ff27c454140b381262a3c5388a830bc6285401889e301fe2ac41b585e3097a0a045318a35123a380c4f888bf11962324553880710fe306c54f823701661dc4219877704060aac23041e186a60ca207fc0310126278c50a8a8f14e22a0c2f18a63146a247454481e11352366c411880b1c06140424d88cb100e306c54f80b301fe10ac61c89688937024c5418a150062278c5478a71151207844d4836b0bc60a047958a63146a247428088cb100e306c54f80ff12d213944c583f51cf616cc24d44e59c0639d4272450195062a3c4f88a7089cb321c71341e19e5607844c583f51efa39ea178c2f11cf907861b585e303c1135e56586cd1e2502ce01388cf019a02ca194c34b1add089e246822717590b362468c27044f0c242c0411d823a0432059c45908b6230c05983290a1503b6415880708c203b411342c58d9a3902049c093000605dc53942c18e4a0eba09ec3751445042e1c1810b075d024e049813d00060fd4148c403141506c65658abd16b104f60498003059a047c1f7813d0b6214ac256820d0e361c641d6817b036215fa106c6a7161506c603886ab171606c40bf414184c20b1a09ec3ef023e169c2a585810afe04f428884d7036217e42e3829105821c6c1bf83811a021644212846d028238bc10684ab058a19a477044d78a9616041d983ad16022cd412f871b168a11aa166c09300060fd420189bd0126000c29583f5080612b42d884e5086e0dac53c80b5059a0fd420183f50d4e2c2478e895f0e3216c408c8eeb0afe16042ea85f3140e124c11686d516a50b3603886ab09ae1c0c75b82cd045a09dc60d89b315991396049800300620fd44ec84038d4e3a4a160c3ef0582100a148c01105210ad60ee860682f70ebc1308e36827b0fbc08f817f02f6012c03282c1027a0ad207ec61d055602dc27284130f221efc3c5818d0342068c07e850105f6021a1cbc245046a1db2049c093000605dc533409380060fd404986111415024e00183f50c2616cc03886ab0126189c4de8a930e3622cc78f40938c2616cc01881550d161dac4ec839701251dae3098a790d17000c313c3f51aed184e0aa86130c4e1a2c014862714f11b460c586798f823322313c00302ef1cd42d581768c27000c1fa803113b218462d587351b9516562c588c4872f166c21b8003072e163e2f1875702e322fc4658afb105605c43b24397886e163c1fa896714f2291c03886ab1a062a1c1cb8aff04b6093475e8d7511610e5e52f8919146210dc4d38397048e2a9c60d8acd0efa09dc41282cd068a11620bbc3f51b9500a62f18757119221fc2ab88c510c2358c21b88bf15f61d8c1e288cb10562a9c6e88ba5098e0cb40bb87930e22376c60e80290ad1163e0fd8e4e8b1722244308e2b0ad1024e2f1843706d624241408a4f14421d5c45f88cb11922a9c57d882b100e21fc6fa8acd098e380c54f8101012516264de8d77136905de1e0817707850e5e3fe8821153e380c07783968ad70dac3c281c48aaf17fc50d44bd8202120c25e8ae30ae114961168c1a850303bc6214093812604dc1408c94898f080c22f80b70c3912f60808dfa82ef0f14263856b097a05da263c3c5019a04dc25ec7ab08260cc43b140938ee61db43d58137012602446a343c58a4a148c3b343978ffa208454f8c1b08b2040411a835106922a92148c3ef0216154c09e817d00e225da108c175075d000e2ab8003121e084414889bf00ee29ca148c2110ab2000c50689830062276c21b890d144a294c5408e8f1e12389c46588d90eaa1d5c3b186af0a1216e442385f11d1203b2108c003141a260c01889db0aae29a410889bf07e60a4473c8a7e85230fcc540843704fe0a4417983970bda39844fa837f08320eb41d5810b0236189a1cbc9611092045c6c44291950210dc4d08ca91042208c5538aad053e1d5c4fa85ed1d3a2582108ca69150228344c189db086e28945298e271d1e0dac46588d914661d543ab87630d5e14242ee876b113e1b446c58f84820b) (q (ReplayFast.packedGroup 6 0xa8422a8f5304722574535899d0d32107436e8bf90ca21c74059804d041100d649c8a69071e29bc049843713ae10c40b383850e6e10e421d84291496287448280d512fe0fac78683db032e1df441288c5096a31043aa8757068a257436285d50bce17640ed899d034e107401a80db0259076e70284ce834f292c482899d0ff6107405480bb03222a420cbc43713ae10c42148939149628744828e6b19da02a45488c8514cd035621d843714de08045258a1d120a11547a980890ffa20143be8afb178e20944628e750eaa1d5c1618ced0bb21ac435787a90ec2182c0cb8165027203541b88ada832f03dc07489170a922b6a044c2011cd60e643c78ced01ee35ac1a980591042208c4138bb115f62ab43ab8e8b0bce381435780890ec2183405c4093949628744828d4b0392208441185fd15f62a5c55687630eaa1d5c3578509109a211c7358197046a09140498778832f019c42388a3046e092407dc24b0127245c0748e2480cf090411c88a2800b019c07d800514a628944868a81012610a421b8431087610e44ed81670e6e0e140d3822d03b6260c1f583db025e080c4d08247046a091453e8e7b0b3239942f582810f6205940fe81971ccd0a065568e050501080e39b838507d60f6c09780fb15fe014c101896119c217b40b082759b361ec2101c385083a31f45e58f5b177d076e116890f121a28945298241047229f44d086990dba194438e80b31529069e21b89db0862059c1c28737085203ec13a88050efa2f1c412819703fa35ac5b28983015e0fac6a48160832f1df446287570bba1d5428487fd15f610e421d890d14a61dec6b688770d5e18043b04093921e24345128a5301f6034404989830d4e065c69082750fd62a7c0b3822d0e1e276c0ed89a106c2069c53f820308b611640fe81ef0ff63b5c46888d5155a20fc3aa8e9b0d8a18ec0598e3d14f9080e410882315f62ab46cd87630eaa17742f586e71146092414041db81f6065c54f89db07d61cdc3f5836f04ea24345128a53048e076c1228a7d1cf6166473285dd0bd6211c70288bf11962bec41587830eca1d8c22d84591a460cb40fe8e66832f1ff43be8afb104a23143b1845b08b21d543ab832d03fa07bc28486af0bba35b2049c0d1121e24345128a5301f6186c04989a11a4209d454f8167045a09044ed8a7d02ef1a6436e86510e3a02ca068c96119c2030e2f68ab281671f1c1b18a1e81271ff43be8afb104a23143b1845b1b0235ac3aa875703de1e4c28486af0bba212a002c06700ee11ec10084fd1a1e059c0498429086e278439b8385000a262435383eb1e1a2f341ed812f09761ec43d98a97104a29e413a8461190a05241168345014e3c1c4584005887610dc23d8a5f1232167407d800512ce179464188230f6207b406184ba800b11ec07d820119de269c21c843b086e10a4687816714be2464518859d083a05dc1a98ced0ef61ea40688c3d0726015402f82ad05621ff4402877d178e2aec43f88250976001444680b30aba23f466440058b3a00120bbc4290402343c0b3847b086e278463d838502ee08b41208a8714a21a64328871d1b0a104424b819682ef11ec21b89e10402343c0b3859d01f6080c054834f00b21f1c3d887b50e3a3abc54b8a9d02ee1dfc36f808f072a175415d87110cf62f3c239864f0a721332101c47b086e10e421d84290402343c0b38a5f123228c42ce80fb19da1ea40688395164a080a068c919146203ec38880d1122e2a1c528801d00aa1a646c2816b0e3a1ec476d864e84071dec100859d01f60e543fe8805178e2aec43f84bb03be05ac02a80050166332431182030271001668f800502710bd6374884685e301540b542038a8a2b6a068c0fb0e22245c02a848302d62b945e7406780ee24f44a1893b0e6a019c2148437087610e449482030d4e0fac04e80d10862059a068cbcd1276236c4978935070a3c341ed8c850292029c1b288ad0152018c56e80d08407178c3ab88cb1056236c4978935124639d410140678bc61d5c464887f118a2184465882b117e2bec46d892f126a1d943b185ff05e20a840b8845900ce131c19680d10f261e443fa839706a90bc62f18757117e2bec3b285ff119221fc465882b11b624bc49a89231b0205c4263820285032a5c6cd83930bba3512108c83f0f69080e068823f0621076e3f58f7104e903fe355852881871ea42f280fe812708042ce80fb08b638944108823104a1c441b5836f06e22bec54b8a9d0f661d945e782750186024c5f385ff00562e6a0d3c69705262e3a0bfc62d0ca105de54b8f6681ff04e4076c3710501030e2338463143a2f3c49740b38b3a03ec10085571c721ea405988671eee304409c8805178e12ea059c8070f063a9c09c84ba8127011448284bb11b501de049891f016616c401889c700ee29ea018c0310126278c50a8f2b016603fc4c585b11506298c51a891d06d6030c465882b100e389c7018a9f02ee10a4219842b01ce26a44fe817f12d207ec07641779e5605da0bfc5b1123e0afc361841d0b0215fc28885f3139e3c4442d82e9093200cc2068a89034e388c0bf83f51315030e04980b3151e00c44f18a151506076c3ab85e9018625a20edc36b0b623cac5318a35123a38143ab85e70bb2046c4118a9702ef2b2c5678a89131605061fa8e7a8237380c17840c38126) (ReplayFast.packedGroup 6 0x25bc2188167087610e41a28353069a263c18884191eb21a640d641dd8bc61564002849100ee368446d8501126a0fc43ab893b117e232c46288c902e235dc57d882b10c221fc01489330eca1d8c26384591dbe24a42fd86e5065a0df45ae84ab12823c0437382031a9a21ba0d6c2670a650036002849107ce140451889191312278401d800d14f100ee100859d10f2220c5538afb10561e0c71082f108f500363a087450e8e001424883e713c2262452f891914621404100859d00ee05b4159816701620dcc4b3803b0baa178468b807d134e107c0d680a908ae0d4c10780e708be384c0ee81d910422a2c2c88553001906b61cb80b112ce269c20f85e106e6297c48c8a310402167429c82f51c420d141a5837b150e2944133851d035a0c921cbc43f15e211121bdc887102e104c58b87bf0c460dec3e7818b0aba2e0c20042f58b3a208441282f50f660bc203ec373069a32a44108823104a2a9c40a87ef0f662e246b482f100fa33da01dc0b112ce0dcc2ce820102da297c48c8a310c3a0e5c295834d06a60d2c4d3841f0a72137454382671b82371428e8dad007622c226ec887153a205c3c888510b3a3ddc194853709ba13fc27d8cb10c4a191229cc80b0f620bc4653451d97f61c9456342b38b3a08040b687410e8a1d1c002849107ce278452f8919146201dc6a58821104a2a9c57d87b305e211ec29585d50bca17844b382f50836115c15980e70a3911ee1a9834b08f514ce36e8ac70e0a0c7417086f28a3b00b41bf8c3b04ca22c40c980bb16350aee01687f1158e048408784708567297c48c8a31040216744d3834d08be2084411882510562bec44387b30fc20bc417a845700b23db415d82b301ce1a0c28e8a8685e303e417842f595f62a9c6af847b06ee0dd43b1877105e914ae2ce8397040218740b6845f1042208c412882b154e2bec44387b30fc202ac07c815908f6016429a8f6d0a660aca055c8250f66208c54e882115f608042ce8457015514761bf83b104d6095c458819311762c6c2a980bb1e8a17dc0f1851116d22a2a280c005092201dc4a189230bc614042148437086224a40b3873706fa0f9c57c83d90eae24ec46581491056142c49081fb08c20d344928419032e37bc669450b8836065c66982211a7514060028491097b01dc4a185e3016a248428584bd016a24842f1850112521d5c0b880288a17250c20f87571aae2492280c37d0756065c69d825304ae249430a893e897b0f9c03b8929128600a403b858f1285126e45e8714892314042188167086e26ac1c28737087210ec21489c50bc601dc493849107d61a9c1ed8f0d179a2304100859d136e26c447588ed137a32140a48365014e2274054806306220b3c13189c0892310c40b3843713560e1439b8439087610a4100859d136e26c447589c512da12441ed812f0936220c3c18f6d17ce05a407a805f097a26d44e08d031379126e2188167086e26ac1c2873708520f6c097896d087210ec4e285e3040216744db89b111d626f43ab88cb10561e0c73a81690622017c4e08d031369124621b89ab0e6e27142f187470e8a23044b68437135627142f1859d129e17ec4de84e50eae232c462878310c23ddc248882b1ad512462ce82010bc618742978439087610dc4db89b111d623b467683110f261ea44e0813909362f9c0b4853113ee014c4da821309b212445a44501938a01dc27ecda1124d13962a981490b21133e09088b0899b016458b44bd8bc616743c987bb062221e443d8a9d155a3ddc3a981890d961b1c2e28b1686231dec42b85e302da18741888b170a6e1b1c25dc4790b2a1d4a188c6cb0622313224dc439087610dc676877b0f52215c09c8be90a6d125e1ac83f11d9e32e20abc0f901d6055c1e183bf06ea1d8c1988a228163179407a843101610cfe072833f1e050ee62f280f5016308042ce8d3d01620e56414887f040216741ca83b888f70f141828d4688af08041a7835308ad087640a85d70bc2179407380f901d6157c0cb8d371992211c3b887c106f2062c10e40b1904a20a43d9887f016205aa020c121008111561ac83f1188a0eb412f82590706207a1dcc59d0c3a05b44108823104a2bec54e87b301550e5e10083958bfe2c7a159c0eb01f20f1415d82b304fe09e41dc89f70ee2226c42386850c461d8c38986af0ac21912055c59d1a660f140b585711a62118c055415984f60acc0ac83be860b376c6af42c3803e0212055c4b9058501f6182830100fa02ac16c82d51aa605aa194c6830f950c4627d84ff0b150b0e29b885310a2212c6b8879085030d345a8424f81ea1ec43d987c3153a20940d2857108c2116c6c08d6b004a141c1a68dec8407093c12f88ac834f22b439e8800832f0df41f383ac800b01dc002892d141a28242ce8f0f142504b63bd8caf10ae2eba06ac62b16261ae2049c1330ef100d60c586b70cf1001603b8005127229a44828a1d149629bc1008093085210dc218843b0872275c0b38737070a00d411680d512fe0fac786809d07b604bc096899d048e08d41228a6b1cf616640cb8ced1cce1dc440280e918b9065e39b8167070a0f6c054835115222ec464281450d8a03bc2da412d8e6e0e141f583db025e2bfc029812d12ba03cc62087b702c104b61c28c7d083a2f2c7ad88b881ab08b421b89d70e6e10c40b3842914de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x107c1b98b89053e269c1fe8133054e21b43de4225816e07ec0b380b1003a003411683ab07660e0c1c081af899e259a071c59d00c60074006822d00ee15646698dab01ce352c22b83950baa038c0d7820a83f7007403b8942816f018c00e800d045a01dc1bf83ab128601f620d83b912cd018e00e800d00ee018a03dc87f1a59018e21b84310852059c03183e713c1018e1bf822d075e0eac07384190836250c4f089a719c2259c57c85e5025e2f9c3d887b30f8620940d282fb08c1007600e8559000a01dc4938da1003a15640028437135610ec21c8063136e01dc493800d07d601ec4b6406380c601dc2ac8005003a13f2031c559000a007421889ad086e26ac1c284290e6e0f640068077124e018c4b68293138609dc2ce8201045a01f44e086210bc61d5c5838589117e1d7c33e889080fb0e1410086a111da178c3ab89bd119632143c183650449018e21b843b087226dc03d401d801a007403183f107ce368421b84390876274c4b7807b8b3a08042f1875711962314415878310c235ac25a8f77055a06b40b44063803a01dc1f883e7124624a421b84bc8053167422b82ad072a388200ec00d045a00746d0859d0402178c2188437087210ec0b3837f065a0ebc696861d01ce2bb460688230f62151425a8be7016e06b200ec5e3001a08b403b88db125e1d5c49d88bf118a23241bd8afb10c221fc499859b0a6a00a44948dab01ce33f400e816708621d942f18757117e2bec21887630bfa166c464887f0a6a23144308815183a15c4388847507f62f6419786b7108900762f18757119221fc2ab88c510c2232c3e4882b126a236c11683f906fe0ebc1d580e70832106c60e8925124215140fd8a2f031a06943df82fb082610e422e400d8ab200142488063003a0fc41f3800d086e278200ec55900c6297c518807712862464002849100fa262403d836907060dfc1c0837d02ce22c44e489e1016200744b38a791d9e0dec20f8a471a96269c0558821154e20545c483fb02660b6416a8cca80f71564031807d131201dc0028491128616741008a5f146201ec0b380b10862259c1af89a71a9620844128829154e205457d87b310fe29e4222816d06f6291c05585e105660dcc5c483fb07fa04cc16c86d085671d8c37287650b3a080452f8a31123227845ae8a8b0dce2f643ba805b0f563502055c4311a96208457d87630dca08042ce882910fe05b43b28445102a2a9c0588a5f1462246430e85350a620e545ec80eb15162d744f08373053e0cc4759407b8ab2018c03e898900ee001424889430156259c1dc85e500f502ae20d8f4280f7018c2ac807d13120014248807712861674100891b085210dc4f087371e1a0f6c1ec8bcd025e0b0c105896701ea2f9c3d887b30f86209443e8a79034a118430e8c85029201ec1a2852f014e241c458407d80ee1564002849100c6250c05581670162259c18885d70bc201f44d3841f067e0d7a03ec167056616741008a5f14622464654834d00fa20944f087b30fc229e46e6837b00be291a1afc41f07560eb465b803904a622c2188c55900c601dc4a18005092202ac0b380b112ce0acc48d8a790e6a0dec523805f0622269c20f82d7067f32dc1c08d1311610c462ce820114622464654834d104a20a43d987e110fe373429589e085af107c1d583ad196e00e41298f4c81571564002849100c601dc4a182b30b3a080452f8a3112320dfc05585e50bae17844b3841b058632dc1d583ad0072039c458845706be269c1a68e21178a0bd409789e10e6e1e72055c559000a1244031807712860acc0558e07110502ae2ac800509220dfc031807712860acc2ce820102da155c30e8a7906f6291c16b89a707720d344b38e2108362b0c05542d786fe16740ee8419150e0eb419480e70f622f4a159c429086210dc4fd89e106fe1cdc1ec82c312ce179415942c386fe106c68583aa856710c44fd837f085210dc4f0873707b209dc1ed812f0b3a080453c837b148e017c0b48bed0f620d3419489a703ba2a1a13ac2591825081e39a837d1dd20ebc13582571e9a05245f88553067e2be2101c1dd124a0d3422e81fb1242106c1d68b331a75077620c8267075506b60228f6080c7178c2ac8005092201dc0ee8429086210dc0b3837f035a140449483f10e6e3ba41ed83d91e1a2f342858757124224ec46581fb190a052441580a7040622b42308063068a081a0d6c55903ba178c0028491040216740d6832d0c3a09d405b82b284eb253c2ce85e304021874696843b087210dc13a87571196231441587830fe6218425a8d331ac63ddc1a68ced0f261e243d4813917ce05a407a80f913ee01842988cc705861b2416b830284eb10c40b3837f086e10a413a831112d6267c4c78735190a3ba41ed8f0d179a0524548881f04be018c3538f8c86230dfc20c8df307560eb44c0896f0072094c39a83db0292216213ac59d040210c40b3837f086e10a42f18311133e263c39a83db025e0dec4cb805f04ea05a21bdc7350b5230ca188c59d0862059c1bf85e308320eb4073831108ce3032188c43102ce0dfc20c83ad075600e4133825306f6039c100859d1a5a10ec21c831115da1ec467a437b88523d6443487371db90cb62f188c0835b178c46085e3035a0ace3ab8aaf096906b62ce85e304021874297843707ce274c4e688ef07e2) (ReplayFast.packedGroup 6 0x38e05589a11306294c2148431086e10e421d89f513b60dfc20d83e31502258467085ed01ea1d5c465882b0f061f2423081a506a20204539873d07b604bc0b281610b3e2b62055c419012610c44fa403b801a00ec540407d84ee0a7a01dc03b001a00d44c18559000a26fc03b893d092e034201ac00d15021564002800d137e01dc49e803500fa024c4d0834d144a294c06884590fc6067c20d8821104629f40b38aa7102a2ab43aa87570d8a1b3c2ee86990132359c05583a304d6006c06580e313b60dcc21f8dbc81c71b1404c8d67040e29ca055cdab17f2276c7488a7e8127107c0688a8080fb003403e80ab047a29f4117823b0ab200144df822d19a6276c0498a80816f2a9c57d829f1e7a1d8a049c34d006a01dc006893d144a24345298459167e208441186c50d921b3c5538afb155a2fe43b2875714fe16e42698093109902ae0068a81001a26842ac8005137e01f41168cd313b600d403b893d121a243c52980d1033e36b405b8d67003630ec046816701561d5c3aa85d50d8a13bc0df8323064a0cd43d040b780ee003449e803501a2067c4d08559000a26fc03e822d19a6276c512890d14a600b40b38373015602da03ec559000a00344df803500ee24f45128a53150203440cf807d02ce0564654834d1042208c3f18aa7102a2ab453e87570eaa17ac2ee86c50d3202646b3819713b60dcc0714159801a1564540807d02ce01dc49e803501a2067c00289bf144a243452989a102b2359c0cb89db06e602ac3ab87550bd6177409a8a25121a294c6948d811ad62c5c3638a7d0d321472055c8bf01562a9c13c829e82b300344d08559150201f40b38077127a00d4068819f000a26fc512890d14a6084c1298cd313b60dcc05580b78eae1d542f585dd016e04d64108aa7102a038e6b48b88816f1b14512890d14a611646948d811ad60d1458b831d0d8e08a45648a7c81570dcc45f88cb154e205457d882b171210f421f83fb07fa1d943b18d6b01a61adc2e08cb080fb01dc006893d006a156454080d1033e00144df8a2514a60dfc03e834d19521f8c410882314fa2a9c57d8aad0ec61d5c70287550bd6177442586c5114a1a6404c8d67032e0ec44ed826b003602dc2698295077d026612b8b7e80fb1564002800d137e0dfc03b893d006a2a04068819f121e26840168d67032e0ec44ed82650036064c08281eb016e026405e85d500fa02aa05ec19301763bec072808f0e3e15541994099801a01dc49e803501a2156400289bf06fe067c0168d67032e0ec4132801b03260262055c0ab178902de0978b1b14e502ae0b280ab181e1eba03ec559001a243c03b893d006a2a0406889a1000a26fc0cf802d1ace0dfc1d882650036064c08281eb032e01f404ccebb0b3e2c6c0a38a410176083c04c80bd018a114c63680b10a22280203ec077001a24f407c80350ab22a0406889a1005a00144df837f033e359c1d882650036032c3f88a7d032e276c512890d016e01f422f8821104620945538afb155a1f843b287630ea605645da86c70d961bb442288a7114a16fc3b88ddb0c4a1f4203ec9a1005a006c0c980cb13b60fe45408077127a2894486890f14a60d141a5835301c62ab43a986c700fa07042298099067a083c24d81b880fb2434529879300fa1fa416e40e3901602ac18281350f2502de03b800d127a03e401a8559150203440168005137e0dfc0cf8d670762099400d81930fe229f40cb89db144a24344878a5318ca37dc206812f01761d3c18682e10bee06dc288850f03b2054405380a9017a02dc22f8821104620945538afb155a1f8418284d30ec61d4c0ac88a50d8e1bb205bc0ab153a221c0588a410d0631d2058c5a90cbd02ae40587b113720efa03eca25121a294c3c98c9d14460c146ed862500c71e64407403580ee003449e8559000a26fc21889f50076106420d8a8113422584670803480771564002800d137e10c44fa837f086e276c214801c806b0d34015c5ed1b3d00a63638640803b0f9c669873715f2065c1ec803901b6088400d400d8ab20014006801d1389003600e803507e226240fd859d040200d41f38063003a00340148d4b104a20a43d9887f1a660bc40b6807d02ce02c4153402983f61674100803507ce018c00e800d045a24645188a5f13c200ec53c802b02ce0dcc1cb802901ce03ac07c83b10156157c05b8e2110422bec10e8adb0d6a1d8a05bc37306960d4c3c9853913ee08643e740ab8e4a059c1cb83730e6a080430b85fb015620845538afb053e31645dd876304ee1d2468a8a8a8157297c5188919040208b465484c71c72269c3b8823315922a1a014c2010b3a00ec0b684570052178417a8e21055a0a8c0b58809053d00ae00e803503f6018c1f389e1040216745188919007605b452f800d045a0dfc1d880e708ae00a42f082f51a9500a62ce8457040200a41ca816b1c421ebc3d88aa715f62a7423d802b0ae100d6031801d001a08b403b80b702ce038c4a180b11462297c4c481af13c20dcc1cb8a791aee291c6a580ab1042175c553881515f62e241fd83fd0ec604cc01a41af92ce3b9c6d5873701ce06bc6a58b4b104a04bc3d98be681c702dc0b38063003a00340fd82010b3a02c407182251a96209441487b310fe34cc178816d054f352c4108afb088a20943f08815154e28c44b389e108f6)) (q (ReplayFast.packedGroup 6 0x44409188ac806b249c000800d09de24e2010c38f0286008401a44ff8c423c9c5dd402187e624e44a183e707e624a421b83f1124624f427f893f0a3a00846c889251952208c556893b1c96398a010c699128213bc010892504ce2b2439183571275008621b8935125e236c654849f1042209436287e11e6200842468681126514761f383f3125210dc09280b5124113fe49e8929086e1be405a8921024a13fa285c0bd0a0317d42f981b889ff10dc05a89210c2a249449a892f11b60cc43b2893b0bf616942a587351cc616442ea85f50be604bc3ab8d07117e2a9c0f18b89128213ee4f7892a86632364468882b155a39d47018f8e84071b2c2dc8b16806b080c01a83310b6201dc73c89de86630e3c0a18203006a275c3978076840700d41c781431272080c27783310e6a24ea198c6590e963d2434c84ab14b224ea01ac38f028613fc01a84fb0b622cec19844fb92fe13ec536872d00ed13fe01a838f028624e44918b5f09df169449d4035871e050c01a82a1066100d64a182a1071e050c01a833180060cc47b78e34806b00d41c781431272080e4a0868f040513962848dbc806b1cb403b803484db19fc310864311161d5a024c67f04d900d61be838f028624e439b803512420494603841b083e24947a489330d0209b449f8207127500d639b892f11b61cb432c8f49126612ac340893d0bd201240cb82030d3224fc3108c2104da1d5c3658035117e232c2188afb10561d942ba8bd884073a4c49d40498e5a049c08988ad040624fc1368757009222fc2188afb1dde1d92101c69919ae15e412b8b188093249401a825319a5011e02480470cc5050e006872f0e5a1cac0a18927135637544e183ed09dd050e006872f02860fcc1f3892882870034384872b028613fc198868f19ae166410184fb1c8e3e1c2d58981147e29cc5108909149e29e468c85e313e229d4462862b10c219bc2b486f517d5080e1be87091276250c49e84e50bc627c460688cb118a039c41588611b56311c49f8261040e080c49143318e56193448185ab19ae1a94255869a84330dcc553881515f60a7c1fd876306621adc10c86ed0fb622aa0a1c00d086e050c37c89ab07e613fa0a1c43102ce10a41c28143124e37541f6884e82871d74218816708520f9c0a144ff8e561be44ef8c6109df16ac6244143870a13bc395838507b2050c27f884f0a16257a27fc50b1241050e39583db028613fc280884f14e638d42cc8eb88a03139449e859b1d7113be277892689ff19344278902828729e40a1894289fb0f8c39d87d689f719cc05044ef909e3752272c64d127627ac499421986e6086414f4481890215c20edc34903b5124639d8490880b0fac20240d58e760352038c3ef00e105be397816e88031cc420043b987da0ee20eec37f03b903f619580fc825b359409644dd800215aa0bcc00102f1071600081c4899f1fa448042b98d060ae225ec72f1c59126e2d2899a8923168c32544058e76101223dc73d19a9035634680d488eb1c242cb44678002206222fc73d0a3d11760008c3e80e316cc038416f888205ba22bc4691b0d10360168f2e84c7098c77b401d86fa0072200c67f19310ee62d5866a831b0e240c64397870a2e1a1cac41916dd06e620e81b8867f1a1c371433d8d3e275219dc68712e10cd60268df886670004467432d8e7a139218ec73b14c10c462ac8854861b22cc485430587023aa201bc515006d028e19d80a286070dc41c94025804a021a17cc1f908c10b062f586cb0ea501a635083f104c201d40ae82c100d10bd61308cd2857710dc15d8a9e84eb267c13a895e858f2f0c67c42bb82f21ff2159c9d914423a3c53b42a7940e1d5c38788c51112190a152c6cb0d8e362a14ac7791d990a26198884484f319fc310882110462aac4438663054a190a127c95f133e099c15d8dc11b5a3b1a11dc265187508be409812f09a508962cf8224831f07d407a818f15bd08ae0f78d5c844b07d42f6821d849e36ea10dc373154e205457d843d07fa1d8c3b285c1108908661fd821b051107ee7578de31a9d070634084a283730ccc3a68016835f25346d68db11875063e3db8164818707d4061418d828a063c072415d994a01d2038c6ab152601c438d88b31e45034613086a11cf6034477b8f1881a3098435080d082b32d64366823d0c8d055e2f68d9915bd038e2ee875681a31c5c73d40ab8c4219fc67240858e76300201dc5c30a8a063201ac92b08322492006c00d1502003401a808513b500d60068559000a26fc01d8077127a00d407180d1083627d40cf8a2514a60dcc055882110462a9c40a8aad171210fc1fe87570eaa04cc2de85eb1b7902ae0068559000a26fc01d8077127a00d407180d1083627d41b980ab13422434529845908b634a41a483510ef621dc0ac880b11a22e243b2815702ba18042df85dd1819056640b8aad07f60be43aa4085801a00d44c18559000a26fc1f88077127a00ec07180d1033e02ac4d0837d0e6e02144118aad16b229f4130822b1d8102162ac8005001a26fc01d8077127a00d44c180e301a2106c4fa819f015626844868a5308b234a41a2834906a21dec43b86a70a5216640ac822d1eae09840658a7d16b21b3445f88cb15f61fcc3b280851b721802042c90d14a6120c23f8a23010a0b54181415987e236ac163828d1acd) (ReplayFast.packedGroup 6 0x23640f781fd185e3b2472d87571dae080a202c4050466090c0fa872d13b2242421b82b904fe390422d88cb0d961b1c410882f154e211c1e083770ee110160fa805f13b20f2e21b8bb3030a116a023c6590956024c02384a5147d011e04986590956129402342c783ea331461a816906a61ec455683cb0ea9011e0108093008e19fc32c82a1080a19fc010821100be08b432c82a1137a0b1c51340478cb212ac2528047147d12962d2854b15d637940a540478cfe19641508047080b26f4513895f06fa0f9c20f8c06808f293c108804708c628942f4826c84231684539404783ea19fc310872d080a011c1088d32880b10144de8a7308eb04bc68480b488cb09b43ab8473119616043c18e52880b017c33f81f517fa05a466283530f62221c5568ec90797396c41786cb1cad024e04982f980020012145c63d0981001e3418241140e0a9c3ab836f06e211f4465800710561f9c3ec8d81051505b63888b75140e1b1c2dd85f082b31a0c23b86cb1cbd024e0108093137627144da89bf001a167c2f182011475024e049802102aa0fc40ac872b0e5a1cbc17c85b5079629b40b689d687971cbc39683f107962a2c4f0816d8d1e0a4c5ae837d02d90f2e39781570e5a0fc41be835f9c6229fc353829316ba05b622f8bf10809056604983f10042003451e8a6f14d629a42d0820102b2275c21b80b512ba0b144ce8259083e13120acc6a7004200341f88159133a096457f8dd300a60b1c4ae415987e20df439b800d0d9a2d6445f88cb118a2aac415878310d6222422d8277052610a45368af90c4219f465d812f0c7e12cc0b44093804211d43838709012626ec47589b1136e27044e289b512da26fc02f859f08f21a0c2f18201188e36a4433886310c214c43c18aa110fa077c1788a5d0c7e05b407589e681271cbc010809314de29ac4bf8a6913ae131c1e5899c81271cbc38487070e5600840498a87131227845238a8106fa0f9c02f859f08f21a0c6738967168e0d7c0b389a708360d346718a9a81271cbc010809302af38c44ed40938e12024c4c289791306167c23c85e31b6d024e0498e3114f9024e0ac80931c622902049c2f307ce1cb438487070e56017c2cf84790d06055c26e886710c6218467187d3154223141a583530982297431f84650a42129464d822d0d8e20d421d8cd31d16024a26ec7090ada15a407385e31092065a0acc159132e131c520415988f21a0c0ac89a11326239c4cc8d1888eb008400689bb120a292c50e8a3d14de29ac4bf8a6900be1684263899d0796275c23a84dd048608cc14ac437040233140e48e41026617f414a44dd94d2017c5378683143a292c48282a5886e080419881c91c822ff43b185fd054913161d983ab0702363a23ac4370402003451e85a10d06017c50e8a4b120a196415c827f0956210444c88d914ce395420087651dae1cd409781330dce17f423a8cc709fe13141ba8a98898f1b346ca43cb804228f42d0897f14de017c6e9895d016a0b1c214826504a62be476c8149112d0ee63668ea285f30fc46e542c7804207d46698dab0832039c0b382c702d50aee3168f64823b2d3408e8dd883f30d4c17c4143807a11aa02ec683087210ec16585df0bde232c72d8d79105e2c5c02e81f917f900d638f874d0e9e124c2be40218286008401a817105750c761a683531afd0aee03b872d0e5e37544e183b91355050e01a814302e3000401841438042050c4dd412d8b56375403b40358042250c01a812d1246249c000800d127205c449f86a10a5224a449d81c58e6a07120b8c927006a04b4000800d127205c4494831d12821ccc49d81c58a960aec0e285d502110c76493812d006a0004006893902e224a41b586211276152c39a84dd034d0aee000854b1cc6039c15d41a78ffa22fc4f64171918e248a096c943006a0a844938001001a24e429983f7025a05c44998695092224ea0b8c8db125e24d449e83d312421cdc000800d127212bc0b886890c560c742fa85f31a0e1b543778b691af619bc2bd8499034e02fa18ec62b0d121cdc000800d12720c7402880bf0a96398c719828f09de377414b8d7b0e523a5c37a849317f21d3c12a892b1c7e249218ec62b063a19bc27786ef0afe16142a6849282e312bc46d892f126a24f41e98921054200040068939127e31dc3418e87127624940b885d50bea17cc5038d0706da13ea0b8c54b0e6e2d1449f8b431cc638cc147861f09de377424e8729005a13a42758750825b236c4978935127a0f4c49087370002003449c812d02e224cc34f83cb0bea17cc683862d0daa2e121e5c367067a12b437e833882e3000400689390e6e04b425784ab1276152c5748b030296173c1e587290b8e18bc19a412d9282236c4978935127a0f4c49082a1000224fc63b867f0c420124492852b0a3a147c2ea85f50be6281c3ab8d07184622fc46588c902e21ab43658afb105621fc26385571dae04b228fcb430a9624ea28ec429086224ac1c2851d0a3d14ae4a0893f0c4219fc1508c77095e12ac295893a8a67249c01a8935125e14cc4948e8f1cf22502299c927006a0a84000800d12721cdc3a5867b1cf230cc4a084ab0d3224fc63b893b0c4214ae2a58ae90296171c5a1451f870a107463e8f5b1a0d147601684ef083a1b7c2fa808f017a06f40df88ad03221254707820e89df))) (q (q (ReplayFast.packedGroup 6 0x12d407d896b0ff600b429a85d5093503ee5ac835111963d443bb405d81e63962003c021048201740038a39142e23fc2778a40800f017425284ab0cb2008412083df0c2a169439a854b168a0714000805f0d0603ec152890d12c206ec003868f02ce17545ce8e630ffa12cc57d8c631af50a9600082a4837726844b089ef005a12cc582405d848200840008431087610e40b384a5094212ac32c805d1472285c47f8a4116460f4c41180891ad611d202ec00100ba294c2d0807a80bb16942a582410d0603ec02f8439087610a40e281bb1cde1684486805d000d06ee2d2854b04821a0c07d805f1d0e07140dd820108a22ff446283530eae39a42ea88e711be00b424d40fb88c611a415385d51685011e53a840b006e00840238a3f0002084403d8f5d144203ec27d4047881600dc51f8021000208441dc822d048e01ec02380fb846e09241238001144224245398d4b0392208c2fe8aad0eaa3be472d80fa808f00842188167070a011a03dcd1d14a6235c100807a808f10e421d842904221cdc0008981149e2424539899f07d6021410083d907b629dc13b812f0c4219f457f805302d230d43d787b30ff62aac43e804705390ee601083b909fb288452784fb921229cc277cb231046352a1dcc021149e10c40b38a21070a10e421d8429077113b64c18a7f07d602121dcc2110e6e26044848a7307d6080459183db010a208c3d8812f14ee12d40b486210cfa016c1dc87fa89d708dc124824703ea03cc22d8823152e2ab41c987551cb620bc1b8824a8817102c53a44dd8f66245c41281ec881700dc51f82410042000402f8211081629cc1008d4b039233144118523008a288459144b38222048c00d440b896600820ddc3850d063a1c12083b505420e3c4868a25121e26844b0800718fa107401685d51eb62efc04786df016702cc139803d09ba146c38f853b0f8d02ce36f808f083a02cc1928c0508160d140dd81eb17f91376139803d16d512ce02f8241042239bc3418a7304022ff41a9847d887210ec1208001149e2884484808908eb2af473444059f120b2c1a988cb105e395a1efc1f501e62d8c22d4037812600840aa8037138a10142d2820303fa12ac23a898907e20f7a23ac02102aa024c2028037138a080c0fe84a113c210dc2d2854b148e2a1c3418a8104021144412845a88a3168402f87b3107a077c58884c0822b2bec55381151711101601b8a7887970d345fe4037812600dc4e08a75079626141f884028797024c53a854b0b4a290c489802100be080c4ee8f590e5e0a9453e4289851e3b2a13ac02d076a126c63d8c80814715f4147811108d500de049802102aa00dc05182750b4a152c39a81fd168a12ac32c8e7907960fc44d889ab137e10dc39782010392352c72085fb0bfa208436586c712ee2a9c57d812f0ec60a241df43cb8a9625b44c1896f040210dc397845b058a02d40e4882112d6251c2fd8aa7024a107c66c88cd15ad09d60518037012626044de81ef804207bc13a820114e50b1e21b89c9129a0ae61bf828b8836301a13ac9d912be0b14092899f083e115210dc05316c107be4ec8a73020f10dc05a40a3806e024c08380a3147d041e2d281070406270c050896c820f196425584a4814700dc04980bf014629dc4de837d07ce260427e808500de0a4c0f28c070cee106c33240a3814626f433e862107ce0df44c0827512be0ee40928e70814726f4010821103ea19f4310872d0e6e0df41f38a7318823ae44c088bf11961a9c555886b016a09dc023c75f0cc100de0498021008e00dc4da8a170146274421b872f0c2a265c5208201016a352c720895710421b2c3638a3f024a086c2d2854b119a30ec0b340a38126080c51f4037808e0084150809302aa017c08381ef0b4a152c39a81fd168a12ac73c83f70516028c21b872f0c2a00dc152c5a1052b08040e48e0d198900de3478961109226840928b050b02233401b40a38542276c4a6868f098e04944c78b050b02233420f80378dae3a5c01b80a306450a2e34181f5052a10dc3978e41016a116c36586c7121a2894529828a852b017c4e989cd11de276c2d082b91d710a2e4108823104a2bec0b98aad0fc21d8c1ba8377105e362c4268d590ef107be341805f042228840f78243046631844ec8a4f12120a5453941ef98c227645278909054a29ca083c6830042017c0238093076a07bc16383cb1296270c083823d131a12944df84a10b4210146a58823104a2ab441e828b0ea9041e4a589b7136223ac1da86830042017c2ac84a5137e12842d08201098e2ff44c6834b06a610146a58cc51046209455687b3107a39a477c81df098204c43d1847d020d1016214843102ce27bc0168c8109350f2e1018092858f169439b854b168a017c0cf820311d626c44db89bf0b42114415cce0d058d080e2d284a51c6a12aa0f7c09303de26f44af837d07ce301c20d841f02ce267c218861483df28840f78020830b1cdc1be83e715f20f74214827708b6061415b41ef937a2424527805f042229cc23a82c6808f008404981550cb212ac02381fd03de28fa0fec5a50e6a29620f7c02100be19fc32c82a1149e288420289bd144e2764484895f03de0ae4092841f060a08b44658dad18761d5444081670d8a02342768bf483df2884527805f13b2242421b8bb305720f2c3ee888f1196) (ReplayFast.packedGroup 6 0x1d8c3b3895f1a6628fc1f3837d0e1617fc16b805f07f6267c6e682d305b20b5418e418588620a9c53982011a9620943d98a77147e26f40ef868100be039c6628dab025e08b40c240478b4a02fc2cc804718c201ec1c5824f05662602127c5a5017e011c1c5824f13010e2e39986890c5619bc71483410ca2194c587838b0815093e2d2804714e61134630859901a327644de8699147e29dc34089090402352c0e48821104620a45538aab155a21fc74a840701a2093a226c5a51eb9102e35d872903bb1d3c24940478b4a02fc2cc873703ba000403d804713020a9c344862b0cde1b943b188d91056201c6a58d8108b62434512809304550a9e000807b14e6352c53b8a2112120226410882315f62a5c556876301261b9c74540478b321694023804d13021cdc2d280bf0d1218ac33a804f0cde1bbc3728599000201ec205895f087210ec00083b5147e288448482a7011208b411c8177133d102e2cc800100f6243451289610166232c46c87550eae1d8436285d50bf62da42b98f35092501364c08001008e257c03d8a73087210ec21480010e6e0ed451f8a2112120a9c044822d0472267c0bb841d1592013438e8208808f000403d819f1442011c62089810962232a023c90d1482260c02f804683bb16940ee821b05eb0bd44af421b83ea116c4118aad188229ca0eec5a50b3210a420582f50b32252c4a383e703ba2be410d89488817067c4c089bd07ce077457c899f043704bc10d435f88b62084411882510522ab43d987e110fe34cc203835f1305101e4818afb0ec61d942f48a210eb6187453b8a3f0d5e3b5c663435f948226fc02f83e703ba3d2c6e642f5937a0a2e1c283e705150a966708429054a31044c08a3f137a232c02f8b7115f10a964df898307ce2be40ee812f1342086e1a68ce108c230d4411805f155a2904620895683fb0e341c5846c839f0974564412b83ea03cc678410386da10c400088211046205457d8a97155a0ff43b28ab90eaa1d5c0e785c101d2139205bc72f016d034621b834d174a208457d83c5154e374441287e110462ab45dd86e7093e0ddc3ab85090b7228fc51088470d0221b2061c2f9000e00840aa80c30d42040c51e89bb14d201a413083f10402168413b80d102ce10c422d8821104a2a9c3d9829f13ae0bd41468dab1b1e039c212821b02d503460aa83f104c201a40278a3d14d2168410086a106fe0ebc1d5841b12ba17a451d81fd13ae034413184370b6a1cfc60c8b7d02562c7c255872301b62ce20fec3f106fe0eac20d83af01ce055429485b503fa10a4227845b06ca0a5e41282cf0f6633ea0fec3f115f232140a483651dfa04aa081c00d0e5e040c0ab800d0e5a0fac06a8e3114fd040e006872f02ae003439686a102aa0e141f5852906be16d2061c007004207f40b38431018628f44dd8a6912fe080422d8821104a2a9c57d87b303be299c0738735044a275c3978373053e1d8c5dd82770dca040c536422587ce081a061c00d0e5e055c006872d018636844df8a7314fe0df41f386990c5638d4103845f052e359a0fec1fd044a28f44dd8a6912fe017c53385a104020dfc6a58cc5104a04bc3d981df01ce02d44ae841b0f4a0ec412b826b112d0896006872f044a36844ed4225818636840e9c9bf12c20f9c20d8cb719a62ccc0e941fd885210dc0fe8a3d137629a44bf89d700be0f9c57c82010b420774097899d069a30d20fec437001a055c214800d1c6224345298a41137e260c112801d08362582059c82b100e35ac67680939cd63d1c0748c92808f07d40798e6f186205ac11f84dc806f26ec6ea800c800f00840498037000e011c4c48a810402055415289e1086e0dac059896714f216942a5873503fa12ac5f2845d1c4a09dc0738e9716090ee621b8a2b1a950a961f5840314f107ee410845a816707d407988e4808f00dc0038a87148e00841c7809302aa0a84120805f150208042d080971cde059c059804707ee39e425581fd14f1011e4b38a87148e1a0c12082a112360e3c0238429089e11345f980a7068a0d344d3802d083a022c0fd80a30a9e15344588f3b0246101c0de41fb92ce10742ac8311126e0ba457b40a3814615fa023ca87148e1a0c120838f008d02ce2d28a78808f0e144b382a1123615645fe834d134e00b420e8c7d1eb624dc0fd8f3b011e02ca003c0370126011c2d281c5000e2774152898507d6100a152c0370126008402385a5038a001c4ee8a4314ae28a448887350a962d14000805f14fa04fc1e982a5085210c421d843902ce0e14153808918e631f4016841d09363d6c2fa8c96854f1684100805f100a1df45e3882503be05a46b580e90359001e04980470b4a1cd42a58b45006e00840e28155000e07f44e889d3139a23bc25589db0402168402e894d07720a94153845a877316940e289db11de27344e98429087610e44e483b9131e1b3412380fb17610ee64f7802d1ec6126a0ddc43b0872399a003c093008e169439a854b168a00dc01080070376129425580a112f6238c4ba89791306352c15282a79046015c54b8aad14b627b20ddc007004216940e287350a9610a4218843b0872059c1c284a50956196405084ed12f208042d0805d128e06ec5268c7d005a107424d8f5b0bea33fa0ddc5a50a961cd410085a100ba251c4ba88e312f60714591882310f6)) (q (ReplayFast.packedGroup 6 0x29ac534897f13ae131c21b899d016a107c4ae4157801a1cbc0ab4263937626fc4e28e310019093e00385a9045729e410ec02114ce00347188a72842b253420e898e84231d543ab86c50baa0cf20fec6cb0809072e242864304660b6c6a84185928e107c4b54149826a252c20e898c826b106c20c8948825702f43ea40c78b4a0fdc06340fb9376000400289ba81cb09045ce40d581e63022063ce770956386201ac37f0069030e2ec86cf0d92213204ec74d12a901f62ee8543181901ee397843704020dac22d83b91c820724712882104921b2c36380e90f3d01a61b984311c82116c365813480bb2d6412387e311960d2407d882b1aa9013e27583de809b10e421d8b59048e232c07d882b100e1184735822a808f08f41e5403588362b5a00dc4770d9613046d38754800f0084003801b12362a041008035008e059c2188a79009a36944f0800d14de16942a5811503f501361f5840301aa29bc6cb800c808f1a84540820102aa29e439a80471b4a2784006843714de100c70c83f109562714315845d08b609dc4118671152e1bd42928bf8808f1cd4350852912b6011a01ac01b1236001c0108155131200d402681670862013c6d289e1001a29bc2d2854b1c32045425588211cf232a41fb8d91134d013e2188a4700be2a042d082011236116c6628821104a04bc57d87b303be039c11289c5000200143b285a50a96382a026c735131205540268da5001a29bc2d2854b1c3212ac344862b1cf20fdc1bf804e809b1cd45408a47070a011c344862b009a29bc2a5804f8e521d343a78f45062901363158689070a1684100891914be003400089c507ce335c22f82c312ce179410e40479b2e003453785a5043500d653c801b800e00840aa80c3008e006c0b38431006a01342d2854b0e6a100c70c8b4507e212ac03a833f1a96031c0e289d30205013621881550422318403d8a731a9602dc41089bd154e276403e8068806b10c400d86a102aa1cdc1f585290806027406a8c0b0b32240c026807b14e6352c08189bc80371a840aa801b009e16942a58735080638645a283f1095618ac19f8bab00ea080406381c513a2168402e894d006a07f439440358e9a3d8c01a40c7936e0a2c4d588eb136226d44c684370e5e352c14a88211046015c0b98aad06ea0ddc7028f7280eb16944ed81c5137d013e00d86a102aa0844630807b14e6080406389bd00d209841f88075009e30940738e150d8a1bfc167805302d61ec43d98aad104a1d6c6a585e9058d031e7ae80b7840231846a589d914422424410882306d60ee4720845d15f62ab47128027042a1d8c07487710d5e3a2a03ac6a100d209841f8837f009e0ebc2bc82630226194c58c847080371a840aa8737070a0fac201809d1e1a302c1868deb1206006c100807508b6072405a8a21121229dc4af882110462b9c57d8aad11023b5c3b187570a9e04440c980e5028a1b9c2f380a7015232ba03ac15518163c3404e8385085201d438e862d0de604aa03acbab1e0a1d343a784930c9e1b6c5ed404d8d4214a41308dab0af2049c08984710ca5006e0aa86a10a52166439b83eb18163c3404e8385009a26fc05b871d0e4618b4379812b0852113c1b280a70292258457384b30036064c07283d500ea031c3248704829307d407983df08b608b414b412b870a0f6c1ec814f0822105c5d0830704ba1b745b686e10e0a030429f40b79756006c2a787290e9a1d3c2498bbf01371b6c327404d84c236ac09381130035011e061800700420554023804d02ce10c404d812b0a961cd470c8b4509561a243158e7907ee36440a482011a96208441280b70f6625bc4e881df00be039c2bf85d50b4228ec14a41498862276c4c189a1016e208469c412b817e26041278184813710c402683b50e6e026c2a58b4501a212ac3158e3502920a2c000812b0396352c0e485230205072e1b689831c7e072a145c9b50b4226fa0a4c54b08620524000836d00f604ac0818d4b08b2260c1a681ca820704ac1b680011042346c08141cb92c22684564822d04aa281c2ea80a2829310c44b689b5137e017c1008d4b052a3314410870b1476205405a83fd0bb2072a068c7370a962d145818aeb029605242e385cf1c660a3c2358ddd1729026e108809a809b055402680d10a961cd470c84ab0d1218ac73c83f706fe1ca43a6874f092616041d3865281a3013405f80d1049f1ccc344862b0cde38a437a8bf881a308447ae8981054e08447ae898114e63184068404d8e6e0e14026854b04361a243158e350e521d343a7849316d2160432986db0dba00e45db421b8e6e152c5a2838509560d5c5818aeb0296036c2e3874f1c660a3c394862f08d5013605f821b009a260210dc3850e6e1a24315866f0dea1bbc5b4849303a71d3c577404d8422074c02682a683a7074c100821104360d7c17a4211842228fa10dc2f5033e0a920e9ca41137e074c108828b03ea0a941af40478186001c01085990b4a02fc02381670862026c6308981030a1ccc344862b0cde38a43728bf90ec61b144688aad0ea906162188a731a96208455389d91ae629da04dc9810e6e10c405f81850d1218ac33786750dca013c10d824f000201ec3b188d91056201c6a58d8108b62ae45ce890d144a026c115424f8e6e10c453982011a962084412881515f61ecc3f083c5137a) (ReplayFast.packedGroup 6 0x2ab43d984bd0ec629b437586e709a62eec09983750eae010c74585e70c1618340b58771195e008c1a980b880a3078c0fd404b94f200840aa8007009600dc02885ad0d3e12340f684ad061a2eb45b483f70dea1b7437e8d7d1f210146028898080e700b40514051809626f453a8021048213f40108241149e28844848a7307a62c8c0fe847c809700fc003802102aa08ac2d6804700961a5473c805114f201cc4c04051975a07b41d3805080e73184010815513b210dc539820114ea131c0e48d4b149e2884484899f0bfa208c19880b500d22ab43b1895f02ce1d5c3728125060a0dfc01a85d51d3e0994095404b800e08ac2d68047004200fc0aa84ad009629e44c08a7518c2276421b8007095e00845278a21121229cc53b8331040207246a587631c82208437386cb15561a8c661405180a2089a025c69f091a1354268804b01820b340938072808f1a9466b40379baa001401b403f800e008401f86ab008e2a0405982010b5a14a44f084371a9629e4410882310521cd42a58aa7152e21fc54989c51bea04bc54f859102be056c03dc5fb1b9d011e003803f0d5600840aa80470b5a14a403d87350a96386454984a7011212341b383570366316c21340898042001c35585ad0a52055439a8a9300ea080470c84a713be0a8404481c513ba274c0a4816702060bb20a4c9cd11de274c0a4804f00ba08520a4c9cd11de274c100843b087201344c7841d052a2532044c021040226ac4e089b7136210dc16281c9016a17f40a4806902cd01ee003803f0d56011c2d68529004201ec1088a73119608044158f5d08b501ee003803f0d56011c2d685290ab2008404489bd14e629d4484807b13b10226003803f0d56011c2d6852903de29d2023c007004200fc355821d0e6a16a4549804701f500fe003802102aa00fc34f8089016616b42468a791a060d9c2a58581074a06cc4e283f70846109c4b383850dba30dc0cd8e17045a0c2c38e812907be03745ab40b3800e00845378a79001a16a40008d971b4a38d41314089800e00fc34f802102aa02242d6848d0166340c1b3854b0b020e940d983f70846109c1c286dd186e066c70b830b0e3a04a406e832d03d2105a059c089007e001c0108155049e000410888bf11962bec41588071a3a29cc1008d4b05da10a421b81670356260447789cd016506ae1c7848d0b5a1a7c1c281ed095a0cec3158b691cba109c36a86f5036606ac62788e11742105a127c007011216b401f869f004205544de81ed00a20c3425683a5044d07b6246833909aa14f437e80731c2e3cc2044c007007e1a7c010821d0b52011c4bf80fb14d2001c10e85a91a061cd434f802107ce0e8c4eb82bb086e1cbc6a581c9104217ec25e8a6d03c61c8c2a8848b1171011e00681570002335c131403f800e12bc010824f0b5a00fc000808914be28c448c8a81150e262410082410d4a0ee404b89e102ce1cdc7a48a790a96124454586210cfe011c4d3841d12ce0f7c1658f89087610e4447889906a61e4c675864304fa20b428286e70da5011e33f8621000233bc79f81ed008e039c250858108e609e20f6c2411e7e011c4118053110e334426a4089807e0e3c0108007049e05540f6808906f60fdc0c2c69509210226010824f007e07b42ac8185011225ec4718975130a0b0c6a5804f00ba040c4a38e6d12d50b0e4ba88e312f600841008431087610e4026816712d610744a38295988203cc14b88cb049208dc41588070f92399c25a80ad1661022601082010a96000400385ad052a24445148a57027e2a1416180891a950b0e52b8a291222008421880b302ce232c20e8757134617547ba8cee852b00841008001098e090404b8167052e0a5416382c31a9607244118825155a2c8c3d987570c1634ca163c999083a2562161c4390876131c1208297052a0acc20e88e7164602cc41188cb1ad639a2159c24112ca237c310867f01660a9e5a188cb1c950a5e62080f318fd06160108983144a294c53e8a7f030a090431082ef00920f7c36589a112c205b420e846702cd07b64c08a7314ea008410084c70482025c0f68166852b254c20e899283fb208c73a41ed949e2884484899f07a610744af41858482294c512890d004210c402680b302ce2684465841d0eaa396c0fe8960807f0084003824f0b5a1a940c289c51502262466b8da513c210dc6a58821154e2bec53c87350a96078c01f8a8a830b0084003824f02aa06144e0896d137a07b41fb837a83db26fc01089bd0a9626c447589b7000e1a942d687371e9212444e1872d03da352c0e48821104620942fd85ff15f62ab43d985911dae1d5c734812f0c163db20f6c67f0c421cb401084c70402001c2578431087610e40b38149188217a445f88cb118a2324555882b111221fc25a8d6b03da09f43bd88350ebe215c25186190cc614dc15186cb1d85061600386a5049e16b466b818518c20a5a0c2c021000e093c2d681550e6a0dec70c854b074a129c26485d50212080414a898512de10dc16280b503090a5614a8f59150a27746a582a583c6208214ac2950eae272470388ca8213260c4ed8a7f086e078c084429780422604539820114ea0a540b389c9039202d45278a2113b217f4034429588361064145c4c7131e041c4a4424f85f2008413180070d4a093c66b828b14de3694006428b82ae)))) (q (q (q (ReplayFast.packedGroup 6 0x1f841a9805901d604d41bf83f9186a0144225897d103501461dd88f4809f04d422a404d86fe26a45fd8a88808f115c321403f86f20b541fd4037855a05a2011cc630e0900863b88917046a0e42006c3c107860a141418bf6800f001c00680370a9616a40108047091a1604073803f00460714540836b086e3892011c03f000e008c00685a9006e03fc39a8021008e0d9c2ea8a93138a01d421b8ab6807f003401b854b000e16a4023848d0b02039c1b385d500461aac07f87351526008401f89e1135608446cd88cb1046201c1c98ab907320da40b3822d013a2d3432b8f630e3a18bc28b894d0a5a07d458e4047809a003402380070042055401185a9006e07145438a8104020dac21b86ab01fe38642a583b91c4a1174116824701ce09dc4d3858106c2132c164404d808e10dc0038023001a16a401b80ff0042055470c84a713be1cd454989c5136e26c44df89c1016a08044a582c5131a00841008007086e02d400680370b521cd42a58b451a96072441185fd155a01a43ab8167009717540394047800e008c00685a9006e03fc01081551c32129c4ef854b0e6a2a4c15089e11356274c47789cd13ba276c02381c900ba013c6a585fb129a040c2c88c031f16059c57a80b90be62652023c007004600342d4803701fe273447789d30e6a2a4c4d5854b004200fc21489c9050e01344c78c8b008e25347c58c4a808f10e421d8201052900de011800d0e6a001c2d48a9300a10036115800d004200dc53989d9086e29e463089bd016e148c0e44037800e16b4011803f07e22c04549871b13e60eaa006c023007e001c01081550e6e0fac728800d00de0a4c01b873706fa32dc254400d9206003400380230e6e0fac7288a66804b16b434f81ec8047008c003804b008e2714000800d14de0dec010815507ee06145458a810402152c4c4891b0b521cd401f8025033e3e2c0688a870cfe18841208b43012e24dc18881670e9a0e1439483970c6a181c1968470804b008c003804b008e2714000800d14de0dec010815507ee06145458a810402152c4c489191462297c2d48735007e259c0798cef134e0094543869f091a0d9c1ab8c3701be08b41ef402581e633bc33f8621048204241658b431f120f7c402888f0baa0d2c1a9843b0f0233ac3218793034a14143c68024808f00840118989000e012c2d4873502aa011c4f08da5086e0034537854b1c3212842538089151602cc5434023800e012c0108155004601441bd83f7030a00840aa8023000e012c028837b07ee152c2d4803f020e300c7c580d1018225ec4718975130625b44c2800101f6352c02e81c9020625ac2fd8167005a0cb442c40fb92ea238c4bd8021085210c4026816712d60e1463d8f5b19fd03462a585a91f16300c1b380d106ae17cc088846d0c5e006436a819a8183001c60185a90e6a152c5a28559007e008406080fb1a962084411881515f62a5c4438aad078a1d5c2ea8e631c66028c07384730256244451489c1150a024c0008e8b0dce1d8a095c7570bb2179c1e28007095e00842638e5b021223ac4d889c3131a211c271867f0c423b5c01688310fda190c0b3824303950426120839881f7067c2ac8a2514a626fc53f8a7d0002090417780490cfe188436589a1168605b42ea85f308ce22bc1368bbf02ce0da4239874d05d206a420a40c18a96001c2d48f8b18061cd45a2803f004210a42188167070a03ec7ad81090182325c3a68df70e5218d469740c1870a3d6c2a584c7018219fc310812b04822d0c2ea89cf04da11b4239801903520baa095c27513190426214890d144a294c4df8a7d177e013463d89a0820f00840118ce10212041c4bd88e312ea260c4b68985128e013c62085e901e60a5c6cd88cb046e092441188070f9206ec25a80ad034904260108ce102aa008c003804b00a20dec1fb854b0b521cd401f869f06ce0d5c2ea8ab301bf001c0108155085210c40b3838518da17e424586db0e3a385c208820901be04a2083c02119c205540118007009601441bd83f70a9616a40958107129625844a9895911be23741598b36820f01442a580070b521cd401f8021020e02d4214843102ce0e1407d84a1021104ae53e813f138104260838c410bd222fc4658aab105612d408483d713850426396867f0c42198c13b82a305520f840978464820f24345128a53137e29fc16582410cfe188415340fb870a152c575814b0ba23232028c02101f6003400082628047001c02585a90042055402380231c32022402840c1934a00b40dc88748173263c01681b9115102ce44a8cc30bf6226411785908113129c2a5837b0b5212341ab812702260e9c58c846c80a3001c025802102aa16a402380231c32129c2a58735007e0224028898312de041c4a34089800e012c2d48047004205540118e19094e152c39a803f024a300c7c58e630baa17cc08482011566001c0108429086210dc4e4828713d2337c39486bf081d01460108ce1011225344b2843700a102260448a7d1eb22a144ee82a51a7902260108ce10112116c05a882113b6078c53f4089800e008421484371392276c1bf828b050e322c394840f05d218da021c4a716b6163471d8af503ce349405d40238042001c02585a9008e055c4bf8a4b120a287453489d7040210dc397845b039220844118825104e17ec2ff8aa715f6) (ReplayFast.packedGroup 6 0x10ac6b9413f83ae067209ec5ad0b0104d60e38abe82671afc394412b886a3552010c021048a39aa083c43306921162042c3eb0d2e0a4c04287250ce9040e12d808d06362f2c07586d7001d03ee20e838d0a1503ae2f98f3881c71604648857e81bf1b640bf40c18b4a0fc45498e931cf62f9452c40b995ea05340ec81b680c310ac03040b788320dfc61d8729082a08a46ef40b386da116c4108823102a2a5c55683fb07fa2ae45ce87570eaa085c35980cf0b7a03dc12540af8d5209742468c36814b03cc54f409d885602d204dc5e91c89025e249809a812b1d5c55e8ab88107059462b87428043245c010407d848e306a010c39301d2008203aca97155a2a7c390875a80e724c4051406988360dfc1f88cb7098a301c686406188b62aa4199405d84923a6202bc1931bee3a9420a4051800e29ea00ec00715060074547404f90721302026c27f0e621c443868bbb1bce199a023c05b00ae0032022cbbb1bce330a01dccb3098100de55a8754803b36840038a8f000e007452a89c68057071c1a1401d803a059c216842f0856001c4f18a83040216742f18757160e2314464886110fe29ec54185e307ce298c48e837b149214d43bd88770c0a33f46dc80e708f20894544401d800e298c00e40298242372200fc12104d60ec200ec01d000e3ca200ec01f0bda00741fc800700561674576804f031e208c0ea804508c20d44195834d0ef621dc014860509be00da015c01f005600741a68351003e0fe4003891d144a2b7c01bc32b0bda03d445f88cb118a1e0c3e48861034206940e682f705fa0bec04080830ef61e4c3c8881d10661eec6ed8787007621942b7859f090e01840b083bb014a2fda00fc01f08c2208c57680071505007e00f801d06560d441fc8007182a2a0c3ab859d119623243c1887f1a663154479401f803a0d341958351000e10d401b8029119221fc462886111961e0c00f837f1506167469988f30ef621dc3028cfd01ce0eb41f8898a8053038c01486cf0eb5010607c8480806f00741a680070bc6007c4b48497130500a61a88e051add007e20d8968803b00740148823003e0cac230401f87f200742f680f5000e2474014882308c2007c02088cb0f9206840d281cd015a207200fc435000e0fe400e891d0bda03d400f835308261efc56f88cb118a1f2443081a1034a00ec6b0856e803f007400f859f0b3217b407a8429000e00dc20c804111961f240d0818111f6262c5498a4880832b7c00e403792d6265c7958a92803f007c0154029955a2b7a00fc18f008a17b407a8adf119623143c187c910c205ac0d28571015e007c2838dec803b04d42148029065610cc230882315da00744ed4029805210d40ea804f008e001c09a89a9006e094c6b3403799a606bc016894c8053001c014859d150500a60038073131600a409a83f900a2013401b881d11ce237c016810f00810136003891d0052001c039898b00a204d41fc80950ef61fb441b804d00ba22fc46588c5155620ac3c18861111211840b2816b05e22f4c69583bd07760edc1588bf7094626a410980691da201d4386862900fa140c58b40758426198c6c88d9280bb04d4014800700e6262c028804d0ef620dc071809708c22084411882515562a743d98d2b02ca05ac1788bd313520ef41dd83b717ee128c03a82131cb601743148ed10eaa08b415786c517f2198c6c9409781c61dec41b807313160d1404b81650f5e1ec45558a9d1a5626a403a8e5b0eaa1b141ca8ed104ce2fe46c9827f0e62027204bc34501c61dec41b807313160ef41dd83b71352025c3d787b115562a746958075013b396c3aa86c50d621abc1ca8ed104ce2fe46c986670382198204bc0e30ef620dc0b582f117a60ab451a84a317ee017403acb170bd61d5a02ec2131cb618a4768875504ce1b1435786b317f2087c6c988990ccd013602880950fda0fe4003805d117e232c462882b0f062184444816502d60bc469583bb076e2fdc026846100d30ab415880a51a861b1c16e405d81c601740344073826a37f41f883591b663b3c4a440519a7e2f0c6b5402981ce00a421a81d5008e013e2ce85e3160d011e09a819713b500a600380e7009e262c07c80eb026a0fe40288037005216742b1855b0aca1d5c46588c5119222240268a35193a247404a879313ee011c3f6813d00ea08cc267404781ce013c4c580eb026a01341fc84130f2627dc43987bf0c4a180c0c487cd0f2627dc58b82330d8e191201bc81d032e23ba014c051000e039c027898b01f203ac09a83f900e622fc46588c5119220ac3c18861111211846998413012a1e4c3df87ed031200a426d85eb193a376c4fb80750f0634cc1de8037099d00a63c18d330f22214420988730f2621fc3f380f901d6011c6b18c9d1bb627dc014861d11e614dc02f8169077a18142a18db9115e12dc6c640298f0634cc3c989f701f2376c0758c9d012a1fb4209887301ce01d43838709077a0134301816904661f341588029162d01d607383f9009a1894119821f05ba1b1c76240479a6603e407580e70bc617742b3855f009a115c09e8adb077a05a415682b1008d01ce00380e7026a01cc02ec5eb00ba1d6a039c051026a038c073800700d3013472d8d6e80a3039c003804f131635ac4118aad00a2158c3ab405d8d960132028c00701ce013c4c58d6b104a)) (q (ReplayFast.packedGroup 6 0x282c462841b003e218403f80991852228407383a717ae2c6204cc41b06fe043c45d87a5032602ec2fb8c710a22146432781b70e3a015a03fccb716662282039c125024e044c4a888a10bd23c5404c40479322010450a8a1311f226bc17c804713960dac0d88a0f0d32282c2d2854b1d260fdc002895100fe1df446287570eaa1754362807280ff2a7c60d80e7045a0aec0714049957a2b2a023c9af0e6e285417c8041141a24b44c88a13008e16b47a486a501fe25cc11c829712a2282c2488a1101a201245074047808224b401f8a151322284c5058a0305f216940238a0f094a2d6412384ab119623140508807111225cc1c8870f02f9011e2a585a50e6e0e1410d817f0c56045c39440418006062201fc03f076a01044f28991142a284c50688f7140a27fc0238973011201fc4d7800104722f041b68a070ffa20143be85e70bb2205457d8bc7118a11140d28153030a38143d48b1703fe084450185a11d623db40748138811328545098a0d14120be42f1859d00a626bc4a88a0b07ce334c0cb8cb706f608b401c8a03035222845998a0e808f0fac0238a0905f2014c4d7895119a632dc6f0407f99a601fc0cb404787d60a4201fc9e51322285450989cb06e611045058735007e011c4d782f90b4a01de2a58179034d00fe5068a1513ca01dc4968a0b0e6a272c2208a371322284c01f8a090b4a152c04489af02f21ff45e0403f91ee27fc029803e811301dc49689e51416272c2208373146e23e40b185a51c32152c507808901ea280c0b980e7024a1ebc0c1404193ca264450a8a0d142623dc4ff8421084a000c0cf892d029a272c51b8a0b008e00fc504812502c6169407a8a0e807f11041b985e30b3a1d5c45f88c5154e205457d8861087e10f45dd83fd07f600fc3b187651eee170416c876f00822112023ca0d142a000c4968a0b0e6a272c2208373146e284c47b8a0513fe25cc1f880c11aee2824501866d0bc61d5c45f88c5154e205457d8219107a0a7c1fd81a50ec61d94023865b0cba0b6466384c282c7272c220899116b222fc5058aa715f61cd42d2854b0eca17ec65a8590829b1094210899114260f9c39b814d14123d2408c81251406283c6d586cd16b208b446288891d922844347816c829b10841f38003125a10944c88a13141a15642f1859d029a282c462837b10c2280c0b18a0f17ba39cc0d4416387ce1a6410383a9021e04845aa88a0829b284c0a987570232178c504411987ce1a640b641178e9a077207ac1170e8203d450a411791f2309473b825704d622842a783c881eb23e434c80f5022e16046eb83090ca5045e24c84930a9a15fc2e583c90c562bbc1c18381114103d634c874b07e225cc66b8a3713962834001892d11f218b415d86d507460e6c12b819b1e6230a408c8a0308e6153c3a686bd00be16844f283730882282c70c835702e6128474b8839097e0a6c29783370e09000e0018a09023e058a019c033029901de51b80768007000c1f98e811415000e2ac811700e203d45088a150e5a000a08bca03022e058e1f98077141628dc2d5837d064d045e50780e7022e25445068be110c2231475a40f58e662b4a058c6c70ea5014e2f68b8d01ea16742f685711b36336c2398a0b03ee167443d8ad10bf617b430e852f0f6203d40d5812f02c6014c25c80b1140506ae50587350a82167430e85910b52280c25c816a83531b3425d41a1805a059409188a0831f001c538801d128905062d587350281046613588a10a9e3672069c9af01a604a2070c07f135e063c5078001007208b40d0826f04e6038450a80d3000604a2069ca1304260bcc4b980e711ee28144ff819f023200b449689e518a21ff43be881515f6231450687571cb62e64284805980020db40d284450bb21dd4271884d0f7e1fb416d877b07fe01640ff818b01a61ffa0d2c44307f60cbc3b141a180fe26bc0008077141a063c507892d00fe26bc11681a10222254414b8a12834301fc4d7803901ce08b4450824d1322284c3668c7f0ea9063e03f89af0072063c12888a1022225440028a12831f284c03f89af0002039c11683990efa23140c78a0300ee25cc4968a0d01ce01fc4d7822d073220145e38001007223dc50289ff0b423ac45e8834f03e2254408888a104aa264450a877d118a1ff457d87550eae381428485d90c1e333a0c7ca130d321bc424687230a9a3ccc24586d515a9060e5e8895081032f44501407f807208b41d483a10226063c1d388a104ae094c1118991141e044c450821312e604944a8811f125a039c47b8a0513fe28340fb81830102279450985e900fd02064968a0d12e6284c4a881f70bd202043a78415030206843c088c9188102064a885e90d9a07dc47b8a0500da067456a8759142a13e446588c511921e0c3e4888910fe06840d2808114162f2450185a100be05f42ed816301a6115a0c1c9730baa15dc50986cd0eb2231444480ab1cf2284203fc6cd0eb2232c3e487f300fe060c1698347060106763a6806c831f044c6f0418980ee00044d741859c0a3a2a0bfc6990c562da436a86db03a62b520bec6831b8d05b67498a0a82cb044407d4005800228543538a0d188201dc00288cb125a201c0798a9f1396282c2d2852882bf044c61d41578b6239447754153941e284c5ac8990829b054c0be414b941e264411e89728293) (ReplayFast.packedGroup 6 0x1d3c38a80a90bfe17f40dc82d1193a1ddc3c984f9077e1dc46ed845700c500ee17c89af07062fec507855312e6282449688f9085211044f28193017a1e947ad81050bee04bc0f58319056a1444287858d09b21284501805f08f21a0c01d400d9416154c4a885e3171a003201fc44704f610f41df89e5025e1e92006c9ff140a23dc49689cb141616742f18a371b4633f45ee85710e22280c23f8483008628440268bc71bd20d3c0f8803f0dd6111c2008de7001900fe3cd803e809b19fc13f881111921f945dd80b1056e112422384cc8097014c4964029883e011a012ca13141a2854020892d000a282450582f9135e16742f1801b01ce00a40128541181900a639a8a09125a1d1c014804780a62542014c8f9021e22841c0802d05ad009607389ff140a23dc5098a0d142a0104496801f139600145048a0b0e6a0be44d785e300360bcc47c8e3b0942009454984a706f625cc50883a5073a0e9c01484290882112422389e5007e283c36e8bff01de0374208403f8b3a178c661889911261e0c54e8aad069e33f416080b1162d00a62ce85e303c6217445f8da319fa15c43a98711009a14143578045114500962508041125a167450184ab1b2239e450783f117ba11e44b9886300be1a0c6564005808224b400f8a371396006c50a8a0d142623e400289af004a27941b9844114161cd42d28e190a9603042508973005200fc070812502262544450807f141e01146208a11117e129c08a403f8942152c2d280f51dd6283c2538045142100a62a585a5088223e409380f50b02283c239848f140604542d0805f0d06013a012c41906fe009401481271b910096020802506fe106400a82e504a60eac3a08747007e01b40ce871f15aa1b7c19185150a3215f201fc25311f215343a780b70ba22bd42c88a0a80530104012837f083223e445081130a9e2c043a38ecb0b022c542888ad5033222f46368b2105c20794229402586fe1064182802902ca2282002c01f13960dac50a8a13007e16b400289e50882282c39a8076800b00fc2d68a13141a006c00f8025141e272c1b5838f008224b447c800512e60fdc1208f49052e281c38c804b12a100fe5098a0d142a006c00f8025141e272c1b58041125a28dc02389e5000a25cc1208297140e25442ea81a10111001600d82f30082284c5948005007e2542023c9cb06d623e42208a0b0b4a152c0b981a6807f00b420e81650342040c4504025871e0104012803f067e12ac70c8a0a807f01040638a0a804b1a64057802507ee0c3200fc01b008224b45068a13003e254402985e903ee282401f89af000a03cc14b89731b3608b412087b1141e3ac434c8c37091a280a01fc041125a284c506801f12a2014c504873707ce00fa00fca15003633744d782f90132284c50a801b00b2011c66e89af05f2007c4f28041118e0c3c4d7836d12e601cc50385d511f201a407081230146034c03f8a0e80e708b41208a0f0d3230dc03f8caa808f33744d782f9003e279439b88f90a9e0e24088818d06b601a411680470afe17cc0da85f515aa1b5c18f86c10265011e66e8047135d01a61b6809e80b3006c66e89af142a0be400f8041141a284c4968069013233744d789e506da067c17988f7140a27fc03980e701c2044404a83931142179c3fe877d0426205457d88c500fe283c72d8059118e25ca03fc62f159101ce66e89af13ca0db4039808f011601fc450808115aa15342f9857e8103020404fca070baa02267318a0a810318d41168b3d15920d84647407f91f2153c2bf818d0baa17cc1ad80a7140e2b541718f6880e727941b688f900e6153c2bf818d0baa17cc2fa835b140e2b5411686d7064901ce4f2836d114201fc2ea85f30bea281c56a822d05ce0f1a034c01b19ba26bc50a82f9003e27941b680411426002c091808d00d2195403983eb0e8a25cc03f85d50be6281c56a822d0482037c507407f8afe06fc0de854d027d01ce39b8f491cf21d2c25586a70d321bec38084a5064a0c8446682050e4e12a2034c01b19ba26bc50a804781320be200fc73700820e14016841d02ca0684450808d01d6007c24a85f50caa1b7c73181bf037a1d1c28d814f013d007e47c8ad5116a1d3436b832106c61f1a00dc01f0036272a00fc0470e6e0f9c00f803f9e9204641018a0a803f011c020892d007e26445068a1314120224029841b12a1006e0238041125a00fc4c88a15142628341da801f141e1b345ac88c51112006c4a8841b00d22824505807307e20d647678cb7114101ce39a8041125a16742f188891322283c36688f7140a27fc4b9814b015634642c58a11140611cc34784a70b52134402186f7197901a620d8a0f06fe26442ac8125006a301c03487410e8a1d1c4b9830f119a02ac7c5857f142209c42f985f504423a5c56a401b96b2232443f88c51112232c3c188bf15560ed4020892d11ee281402981f71412282c39a8e19018212844b98cc31422129c50185a10d06017c5e8817d0bb603c400d8169019a115a00fc3b5008224b401f804706fe28345098699003e01fc4a88073010203d404cc5a5141502061d2816c80e7026407380e1024e044c03983ab1142232c1f8862f0f0625cc5a680808133102407a407f86fe106c0928c070e8e03d200fc699008224b401f804706fe28345098a090bc61674029875712a2))) (q (q (ReplayFast.packedGroup 6 0x14003813f000200c44a28201123a0e3c531818f076a0fdc150804b104612d46a5812b065610ac3fd8167015a053c4b480f316620bfc54f404b952e2ab402c4037800a001c0068a49000200c4547813f128a0bbc5d88005000e0004018818f0b5a262c07f89e3172e00da01ec02d023a028a01bc005000e28d448e800100622514014803300fa26a409f8005000200c40038945040224740c78a9f01ce03cc4b4803702b629ec03a8e63104621ec2ea82ab1a9500de0028007000200c40c785ad027e25141008061006e059c21480fb005a04747c5885a801b00140038a8f000a001c0008031031e014c4d4816d01220364006803d1511003609f8005000200c400389450402063c006825d02ca262c0268968807b03640b68345000a001c0008031031e25141c78053135212bc03b813f0b420804531867d00361b1405982a100be01340258c0912d2059c07380fb005a1074008808d01d61ee457b803d05d2003c2fa851b0a760532059c001006200140038945003618e409f84af040228d448e8a63031e262c07e8969029e059c059842b13c6129453d40d9812205b40028007000200c40c7894500a626a409f822d001a2a2433e8621048208dc124816f01b2220c43d8807155a1d5c2f3805881b316841008a35123a298c0a9816306aa1fec3fc87f7122e1dc44258029026203a40c3854701b220120b7c32b1d362dcc6a541638b4212bc03b829d0bf62bac53d40fd8b4208042f480f31b362acc3d8887b065600ac29a87fa801b04fc2d08201146a24745318699001a0aec24981630b6e25a42f480f31b362acc3d8887b065600ac0a98535162d02460b68005000e0004018818f128a014c4d4813f0b42080451a891d14c61ab4270816f045a0244544807f001a12640b1885b12d2032c2f480f31d721d5c04a8d9b15660754465887b100e1f2407e409189c216841008e5b04821b1c46588c9006e201c43f832b005200cc3fc887106aa0244302829c82df1ab40028007000200c40c7894500a626a409f829712d205bc544867d0d8e006a0b7c005000e0004018818f02ca058e0068c9102c505960008031000a001c4a2813f0b42298c0c7825d04d209544c5885b00be0594025816682db001400380010062063c4a28053135204fc2d08201096a208c4148a97155a21fc0a980590d5a396c54487570baa17a44b48163045a0974704898a82c72b2403f800d0e3a1c8c39284990926028c42d85a50af206542e98b2103ce182202cc001006200140038945005226a40c78a35123a298c09f8e8b1cd6024c019822d13162a243538c5b0576124c2db80590ea9054e29885e70c39014e4a2813f146a24745318153096a208c54b8aad00a5054e2578077069a262c3538a7b0b4a14a470c414f8d8a1b344d4802d083a05941b0831b0021012e0258b9c829b10740168165081a0044107808d032206f202cc059114502ee093823a802b1cd405780bb002a02120a5c09f015e38ea0a3c37d07c60eba0a1c5b3164d04e61f98b2b023e16c41d683b30e4e0e0409c8580827f2a0c0038a0c80db169c193404f802a0b94016806c8013002402740238012008a09cc0090285028e00480a2826700241444121801205da08ec009057d03be00480ee82330024166411780123bca08ac0091bbd043e0048f4c821b00246974105801211aa081c00908e103e600484f081eb002427940e3801211ba070c0091179037e00484e681ab002408640a78012029a042c9f90b250116042804481a72ea402240d188f60112050c0a1008903362488044818f27bc022406f80de0112062c9eb0089030e74b8044817b19dc02240bb8682011205ccbf9008902de5ad804481630a6402240af894e0112055c633008902a61498044813f1ce402240998d220112047c6590c6d022e3188044811318ac02240818cb212b203bc659095501ce343804480d71a3c022406980222282009c01d00090046003885a8013004c0048011123e001c4504063885e10b4035875680b30174423405786da0ffa029c0210309013e24685af023901362d0805f01a9012e1b68201186203a43fe88050efa20545e3882502d239d46a581c31a4e10ac0d640478ff6024c3bb40459422001c546404387062cb2020c127076500fe34f852680771d5c061875480670174735402981d20c0a005ceeb0b02002c01940258706044c0bd4023891e12245d3401f89ee0064007801708d611bc2be401b96ea1c3c60f400d8d3230da002ca13141a2854020892d0036007c0028a0905f226bc00680230242011a011c265008224b401489cb14161cd42ce85e3146e30ec1d983b113ca1d1c3938441008e002c04680b90b2217ec2e88e49163d00365098a0d008224b400d80051412285417c89af0052007c012804b12a2008c4508cb70e8e0032011c38116cd00360208a0905f226bc4ff8a0511ee24b44e58a0b00962544179802908aa25cc39a859d0bc628dc47c80cb070636b465b855317f608b43a28a0f001a03e401d804313ca064c05e87a5009a04140a3803f00ae083c1ad880d0e9e03144698c710045010e496859d146e272c50289ff008617ec58f816f03e207fc64e404393960dcc496859d0b22163409784a1171201144058a110652010c501404d845a032c0c980bd0f4a0414097814703d6015c1ad820f163e) (ReplayFast.packedGroup 6 0x1cfc03c8005000e02ac54480071492080400380370eae232c464882b0f061f243f3887f0a6a262c02f86831a4e34cc0338169056e016c09782770f1a2c840c0808707ba2532043c08d010e068a03cc003000e2512026c0a90a9e175427a85cb0b9a010c03c8003000e3cac394808f009a3bac2d889448007000c496407982aa082c00281550a9e001c7958729011e013477580790b32169405580071e5600dc100875711962324415878310fe187429780c9040204bc6a58169085202bc0a283d90162029a057cf6b12dd02ae4af809d14f102a606f80f90bf101a65808068814730dc0304099813226ba04fc48f024e1602036c09f00d902861bb869280db152c2d1806c811b07d4078406d815e02dc0368ae8807f1a7c2d6803f02320e8c726404d8b5a0132036c1e70c0d01ae088812301bd01864d480071321002e4c5800b14e201ac0468a89149228d448e8a8f00c204fa035c7371da5002e1f2873706fa023408f806d1b5616c4050813b1e9201ac00589a90e3e0994129810c81430f941be82de811b0f94046409b80a216ac1f48aa300a1026600389c6810b03d407c80df0bf2007a038c54f01c501be1a8834900b101961f9806a808b17d42f98f1080832cac2868cbf10b50096393838301090076547807107c601944a28a15003a29c40208099045a09641308ed5075226a4544854f0d9a3cac7288a49004a169405f806f05721d5446288891d92063402280a90cca02f2037ca1500e20f8c0328945003a29c404c8f2b1ca204fc5248261151209644d486cd00820ea44b4809b00dd02660388a1500ca251400e8a71028e049c0898011051a0f8c7958e510d4e0572038c06500e229c453d8f2b018101065808b351daa010442d407180ca251400e8a1480cb0fbc7958099021601c44d48aff0d4e01943a5885b02ea0e041d7409984b226a4038c0a1013201c41f7806a814302641f7811f022e028412f8f2b02ad028608f83ef075e1c6c1064099828229ea04bce031cea01641a5843308b102461c3838910b5019e2178e0080af027c05785c8804f009c11880670d66015c1fd81cd019e1dba046cf7d1e5639fa025cf2b00d61a64025406b94922a247958a8f0d9a1d544628889011a29c458586a700d60d744c5408d9e5604fc54786cd169e01ac025cf7d0e9500c6018804a807700c401d40478062011a031c03100c5022601887fa80cf00c40334083806207ca040c0311df101f60188e8a80ef00c464e4075806239f2039c0311c8501860188d1880bb00c458b405b80621e4a02cc0310eed014e018881c8017047c2d883f3001623346d5404d98f202643a5401581320052018ca63000e2812015cd2d0556179c741400d800204fc0188005000e063c5318945123a28d41008f2b001a00dc01586ad00d6013407380d301860c3413b874700a6262c05082bd13c60aec1b5845d151210ac0b380c7135201f426b877d0bb2179c412811a80a7063c0038945071e01ac79580d3061a0a841fb800700d63cac069830d01860f3c3a3820114f6152c05785911cc629242fd85d50b422c1a026c02b006e003409f8005000200c40038945040201344f18a9f0efa209425a8d4b0856059c54f877d118a001c51a891d14c6014c0638e4306a226a2026c005000e00040188945001a00dc09f806b005608040c7804d061a2f54029c6ad000e33bc4d480c702ce0db455c8cf3012a1ff43be85d90bce205441281c303c1013679580d2809730c40b58c0906e21ec402e8aad1df100ae0028007027e0004018818f128a003401b802b00b22a241008a35123a298c03580510a961694749804d054202844f18e1906d6012c05780751492208c2d084b51a9601841c98c310efa016c029406181ce03cc5828968809b00040188005031e001c006806b00a23a4c2d2854b027e25141c7802b00b22a24100898b07ee09040668a490b42013402f89691812039c58240599e2201cc0448096805700140038a7b000200c4002818f000e3cac2a6800d00ee022402c85b7027e00dc4a28201146a247453185a500c202041c98f7b100a1df45248bc710fe209446285a102a6077c25a8d4b0056076c4c581cf135101de0008031000a063c2a684e9027e00dc00680071e56251410080510b4a018403b80ab010238cc1478335016e1272040c54d0baa17cc2e48d9b12d202bc3d8887b0102020a03bc94500c216942a68f2b00b20e4c40280770baa17246f480af0103168452440778b4a15342748e631c660a3c24e8099018a02bc068814a80c3039c0798e630be625a2028c051000901661b4836d0e521d3c0b34055805200ca029c8c51c8500de002802f800e2a3a006c005000e3cac0008031031e04fc4a28201071e003452485ad0d4a2a3c01b8a89091a2e7c02986db0dfa3c4426884d90a9a02047bd813d0be6171c017812901b630aa029c48d0b5a0e3c19e819b1e62195c2ea871d0e4a18bc0738e171566004404a8429022203740b38411082e0c2c2134037800a001c0068a49000200c40c78f2b151e3d242ac8a35123a2514531813f0c4200dc36586c70096278c1f5898b048219fc02980290722024c084836f108e03dc3b485d904d9014e1208201100a200c3be8bc71542209446286431cea12d46a58e8b00c60d2c418881d090a074407b805502c1012e36386cb0d9a)) (q (ReplayFast.packedGroup 6 0x23c38e8df70205005e1a8806f00e62af4010400d827e00140038a8f00122514100818f146a24740058a7b0b4a00644c583f107d602644f1800d1046352c230842908560d1400b816706a2023c016803d008a273c05780c70021003654b8029001900660038a8f128a006400d8099098e000a00dca8f146a247401140198542063c0038a7b0b4a152c5478945146a247441187b110f6161c001809907ee0ed46a58d6b085200642d08a4918063e2c048800f02ce03943be8024801f02dc0478f5b001d00662148007123a28d400180990482007c53d85a504020064158801b0d8e00ac735877d118a1d5c03185d5007a059a00cc201000e28d448e803102d2006409a80e912f900964628e5b00c5008e54b8ea70019007e10084b516ca208c074800c802f10d4219836b01120124039400d952e2ab40198080801700140048007031e3cac4a28f491492002c033813f0b42003400b805f151e00660038a35123a0204465882b0f0612d46a58d6b026a0d2c02c4017800e002400b818e801b001c004818f001a005e597898a801b00340038f2b0012063c7a48a49128a04fc2d0800b00ce28d448e805f0d0600bc2c38003013209040498159003620143be84b51a9635ac3638bc7118a0d2c09a8e8d00b900360058067000e3cac004818f1e9229244a28a35123a208c4128a970fc200344c5805f0502000c0498098801b002c03380070012251451a891d003a015404c400b8012001c34c8ac5031d00260058699000a001c79580090e96050c096804b00050026002800700161a64547813f146a24741f683f507e61d1c4f1898b01320dac00b800d18362b3c116806901de00240658a711e8e178c5588096801b28d448e877d104a231400f89f114e212340064017800a001c1f9809907da278c1b58a8f00020fd44c5813f146a24740aa8a4900a2006441280171c0639d404b8a710f52178c2cd80ed18d604dc7a38101183601dc70f4019800a001c00583f301320fb44f1836b00020fd44c58a35123a05543be880d18362b3c042822d00d209fc05c4017801600140038a8f07ea262c1f689e3027e28d448e8825118a007c00a8e4b0115003603480a30c9e3cc401c80d48017002c00680230131003600b800b07ea3cac353838f0031002e005800d000a019c003898b151e1a9400280071e56391c04c8e230efa20944628007146a247409f8e5b1c063bd474681e100e9007e79f8107010600ea006c005000e003404c806500050066096874a8017002c002800713c6026c4c5400b8016005e003800480170a840b8800b0131005602b807e801f006400740138d3a0aea001c02502aa004c00f80028027004c0aa8003000e002e00589e28027004c00b800280270054009815500c100960028015031d008e002801f800e007200bc007002a04fc0c783f3008202ac0468167151e02744b44015800a04fc003801d151e007c055808d02ce25a401a89e30016251400a80a90bd2008a00ac007151e007c0558167011a25a401a89e306fa04fc79580431b56005c00a80250265010e0938113021d00d604e813e804b001c012401f800e007c012c5a514f5007e00380a713c602c409c813f151e3cac012801f006a02fc4b48043013a059a021c74f017a10a405a4035827e001c79581390162029c012801f026617cc2e58729022a375c1d880c1119a123c0214025800e278c00e898b128a0e041c1837f10b6059c093809f010e16045248a7b1a9611cc24c85a100be00944128067094220f4651401f800e029c4f1806d02ce02ec03c8035019a013442d804f0e9a007a03cc0bb014e02c40038139027e3cac03c80a9002204cc08980c90085029e1f38cd3019e2c04053801080db001c058801d131604e44a2813f010e29ec6a58821104a2a9c3d9814900da29240ef80e70762030446640b1800e152c53d4017814e02a4038400f802e003c0084061831e282200fc71f0afa04cc00f87510a26145405580b3016101360268060802b005403040418082018201ec03d00c102ee05d8060809f013c03040cf997e018203fc07f00c103360af80608193140403040c786360182062c1cf00c1030e0908060805b00b403040c197f6018205fc30500c102f66458060816f31f403040b385ca0182058c32300c102be36b80608157106403040a984a60182053c26500c102861348060811f1074030408d883e0182045c5a70a9638cc570828f0209021e2158b7a810b0dac0428231072102161b58391153e08fc0508dfe804f179c013407984ce0182034c6dd00c1019e5448007141d015e12a8060806f000468d8062802b00540028007151e25a401b8167009b106461d80bb02be15dc04282e501c217e428b8519064500de003801d006e2514005809d13c500de2ea8023800e00744c58f2b0eae027446589e30f060f9c6d58f4901ce2f44524401584b209941298267006e0fcc1f383a3074e0e6c3a08747008617cc0388581020a14040b38005000e16047758023128a013410083730856116c4108aa7002a2eec4c540158116005453d40438152153c2c08eeb0a2217e427a85cb0b9a1ca4021808f00ae05440f28c6d02ce0014055804d800e278a01bc26704a6099412c822d05e617540348419083e0c4c18b83a9073e059c054854f009a17e427c85110b0204f42cc85b10b4a) (q (ReplayFast.packedGroup 4 0x2cc4056807280070024150800b00060fdc1da8005000e00044b48945013203cc09f8201123a2a3c1e885e910461ec404a81f917de1184195805303a207340b08a2f055a1f143be839880070014003800112d204fc5478003069a2c32000c13f000a0024003894504023cac0c7800d00ce000400e8003024a262c1a6803f0b0e292441485a100be21fc61a812f14f6152c2d28e6300f61642000c00d00ce00140038009031e002c04c800110462a5c007898b07d6278c60d8a9f045a039c00980451cc629ea007c00110462ab454b8005000e2a3c04c813f0012251451a891d0126003c702807c801f002c09f8005000e247451a819f151e02640008821102a208c54b8aad002e059c00482a107ee0034033818f002a030c007822d01420f341cc801101ce23a200bce8d06da2e7455c8757004e1d52000c005000e2a3c04c8001027e067c0048945040228d448e800b1a961184214832b002e0a842c38d6b07ee003c0b3836d1a52011c02d87fd0efa1eec40a88c51d1a00dc3aa86b30d620ffc56d80d70315003e0068067002a0024002818f000e0e1405b80c3011e3d6c00780450142124c03580710b05005e005813f000a001c0048945151e352c214820108c200340338699146a24740c7898b07d62b9c4f1812b0856059c00b80c5002a) (ReplayFast.packedGroup 1 0x4800b027e0014003891d146a2514100800112d2000c4c583f107d602644f180f3014a20143be8781104a2314547846108b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724139 : (runProg 6 (evenMask 217) (s1724139,get4 s1724139 0) p1724139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  intro h28 h30 h43 h58 h61 h120 h122 h124 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724139 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z777,(R Z4066 u96 96),Z777,Z777⟩,(R Z1473 u61 61),(R Z2404 u43 43)⟩,⟨⟨Z264,Z3763,Z264,Z264⟩,⟨Z928,(R (R Z4151 u112 112) u126 126),Z928,Z928⟩,Z1730,Z2657⟩,⟨⟨Z460,Z3918,Z460,Z460⟩,(R Z1098 u30 30),(R u37 Z1909 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z599,(R Z3991 u43 43),Z599,Z599⟩,(R u121 Z1270 121),(R Z2167 u122 122),Z3337⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z4087 u43 43),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1548 u96 96) u126 126),(R u57 Z2490 57)⟩,⟨⟨(R u71 Z330 71),Z3811,(R u71 Z330 71),(R u71 Z330 71)⟩,Z970,Z1765,(R u124 Z2688 124)⟩,⟨⟨Z483,Z3939,Z483,Z483⟩,Z1126,(R u37 (R u7 Z1971 7) 37),(R u121 Z2941 121)⟩,⟨⟨(R Z675 u30 30),(R Z4010 u112 112),(R Z675 u30 30),(R Z675 u30 30)⟩,Z1322,Z2241,Z3412⟩⟩,⟨⟨⟨Z88,Z3660,Z88,Z88⟩,⟨Z879,(R Z4107 u112 112),Z879,Z879⟩,Z1566,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z367 71),Z3874,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1004,Z1842,(R u101 Z2746 101)⟩,⟨⟨Z526,Z3955,Z526,Z526⟩,(R u71 Z1174 71),Z2064,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z705,Z4028,Z705,Z705⟩,(R Z1363 u28 28),(R u37 Z2291 37),Z3449⟩⟩,⟨⟨⟨Z164,Z3710,Z164,Z164⟩,⟨Z905,(R Z4129 u126 126),Z905,Z905⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2616⟩,⟨⟨(R u65 Z428 65),Z3898,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1051,(R u37 Z1885 37),Z2798⟩,⟨⟨(R Z567 u28 28),(R Z3973 u112 112),(R Z567 u28 28),(R Z567 u28 28)⟩,(R u120 Z1221 120),Z2126,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z745 71),(R Z4048 u126 126),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1393,Z2340,Z3510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3572,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z795,(R Z4070 u96 96),Z795,Z795⟩,Z1489,(R (R Z2433 u112 112) u127 127)⟩,⟨⟨(R Z272 u5 5),Z3778,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨Z940,(R Z4157 u127 127),Z940,Z940⟩,Z1749,(R u124 Z2675 124)⟩,⟨⟨Z467,(R Z3923 u43 43),Z467,Z467⟩,Z1106,(R u37 Z1913 37),(R u57 Z2921 57)⟩,⟨⟨(R Z620 u5 5),(R Z3997 u126 126),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u121 Z1277 121),Z2205,Z3353⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z4091,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1553,(R u57 Z2506 57)⟩,⟨⟨Z334,Z3823,Z334,Z334⟩,Z976,Z1813,(R u120 Z2692 120)⟩,⟨⟨Z487,Z3943,Z487,Z487⟩,(R u7 Z1135 7),(R u101 (R u71 Z1997 71) 101),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z685,(R Z4016 u127 127),Z685,Z685⟩,Z1331,(R u124 Z2257 124),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3666,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,(R Z4113 u127 127),Z884,Z884⟩,Z1572,Z2574⟩,⟨⟨Z386,Z3878,Z386,Z386⟩,Z1019,Z1846,Z2762⟩,⟨⟨Z535,Z3961,Z535,Z535⟩,Z1184,(R Z2086 u43 43),(R u124 Z3098 124)⟩,⟨⟨(R u7 Z714 7),Z4034,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1369,(R u101 Z2307 101),Z3458⟩⟩,⟨⟨⟨Z183,Z3733,Z183,Z183⟩,⟨Z909,(R Z4133 u112 112),Z909,Z909⟩,(R u37 (R u1 Z1678 1) 37),Z2630⟩,⟨⟨Z443,Z3902,Z443,Z443⟩,Z1058,(R u101 Z1891 101),Z2821⟩,⟨⟨(R Z571 u28 28),(R Z3979 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1235,(R Z2138 u58 58),Z3317⟩,⟨⟨(R u71 Z751 71),Z4052,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1428,Z2345,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z810 u96 96) u112 112),(R Z4074 u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,Z1496,Z2442⟩,⟨⟨(R u7 Z304 7),Z3784,(R u7 Z304 7),(R u7 Z304 7)⟩,Z948,Z1754,(R u120 Z2679 120)⟩,⟨⟨Z473,Z3927,Z473,Z473⟩,Z1111,(R u101 Z1936 101),(R u57 Z2928 57)⟩,⟨⟨Z628,(R Z4002 u96 96),Z628,Z628⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2219,Z3382⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z866,(R Z4099 u126 126),Z866,Z866⟩,Z1557,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z341 7),Z3835,(R u7 Z341 7),(R u7 Z341 7)⟩,Z989,Z1819,(R u37 Z2706 37)⟩,⟨⟨Z494,Z3947,Z494,Z494⟩,(R u7 Z1148 7),Z2022,(R u57 Z3014 57)⟩,⟨⟨Z694,Z4020,Z694,Z694⟩,(R Z1339 u122 122),(R u124 Z2265 124),Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3689,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,(R Z4117 u43 43),Z894,Z894⟩,(R (R Z1603 u96 96) u127 127),(R Z2589 u122 122)⟩,⟨⟨(R u1 Z395 1),Z3882,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1023,Z1865,(R Z2776 u56 56)⟩,⟨⟨Z544,(R Z3965 u96 96),Z544,Z544⟩,Z1196,(R u121 Z2102 121),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨(R u7 Z722 7),Z4038,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1378,(R u101 Z2317 101),Z3483⟩⟩,⟨⟨⟨Z187,Z3753,Z187,Z187⟩,⟨Z913,(R Z4139 u127 127),Z913,Z913⟩,(R u101 (R u65 Z1704 65) 101),Z2642⟩,⟨⟨Z451,Z3906,Z451,Z451⟩,(R Z1075 u69 69),(R u101 Z1898 101),(R u120 Z2839 120)⟩,⟨⟨Z579,Z3983,Z579,Z579⟩,(R u57 Z1245 57),(R Z2143 u58 58),Z3322⟩,⟨⟨Z765,Z4056,Z765,Z765⟩,(R u124 Z1435 124),Z2351,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3596,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z821 1),Z4082,(R u1 Z821 1),(R u1 Z821 1)⟩,Z1531,(R Z2459 u64 64)⟩,⟨⟨(R u71 Z321 71),Z3792,(R u71 Z321 71),(R u71 Z321 71)⟩,Z961,Z1758,(R u124 (R u120 Z2684 120) 124)⟩,⟨⟨Z479,(R Z3935 u126 126),Z479,Z479⟩,Z1121,(R u101 Z1940 101),(R u121 Z2937 121)⟩,⟨⟨Z644,Z4006,Z644,Z644⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2223,Z3388⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z875,Z4103,Z875,Z875⟩,Z1562,Z2541⟩,⟨⟨Z360,Z3861,Z360,Z360⟩,(R Z995 u28 28),Z1831,(R Z2722 u61 61)⟩,⟨⟨(R Z519 u43 43),Z3951,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u71 Z1163 71),(R u120 Z2049 120),(R u121 Z3039 121)⟩,⟨⟨Z701,Z4024,Z701,Z701⟩,Z1355,(R u37 Z2278 37),Z3439⟩⟩,⟨⟨⟨Z158,Z3701,Z158,Z158⟩,⟨Z901,Z4121,Z901,Z901⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2594⟩,⟨⟨Z410,Z3886,Z410,Z410⟩,Z1032,Z1870,Z2786⟩,⟨⟨Z548,Z3969,Z548,Z548⟩,Z1209,Z2117,(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨(R u71 Z736 71),(R Z4042 u43 43),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1389,Z2332,Z3505⟩⟩,⟨⟨⟨Z191,Z3758,Z191,Z191⟩,⟨Z919,(R (R Z4145 u43 43) u126 126),Z919,Z919⟩,Z1726,Z2646⟩,⟨⟨Z455,(R Z3910 u96 96),Z455,Z455⟩,Z1080,Z1905,(R u128 (R u120 Z2894 120) 128)⟩,⟨⟨Z594,Z3987,Z594,Z594⟩,(R u57 Z1253 57),Z2158,Z3327⟩,⟨⟨Z772,Z4060,Z772,Z772⟩,Z1447,(R (R Z2379 u112 112) u126 126),Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3568,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z778,(R Z4067 u96 96),Z778,Z778⟩,Z1475,(R Z2407 u43 43)⟩,⟨⟨Z267,Z3764,Z267,Z267⟩,⟨Z932,(R (R Z4152 u112 112) u127 127),Z932,Z932⟩,Z1732,Z2663⟩,⟨⟨Z461,Z3920,Z461,Z461⟩,(R Z1101 u30 30),(R u37 Z1910 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨Z602,(R Z3992 u112 112),Z602,Z602⟩,(R u121 Z1271 121),(R Z2168 u122 122),Z3339⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3615,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R Z4088 u43 43),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1549 u96 96) u126 126),(R u57 Z2493 57)⟩,⟨⟨(R u71 Z331 71),Z3816,(R u71 Z331 71),(R u71 Z331 71)⟩,Z971,(R Z1787 u43 43),Z2689⟩,⟨⟨Z484,Z3940,Z484,Z484⟩,Z1127,(R u37 (R u7 Z1973 7) 37),(R u121 Z2942 121)⟩,⟨⟨(R Z676 u30 30),Z4011,(R Z676 u30 30),(R Z676 u30 30)⟩,Z1325,Z2251,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3661,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z880,Z4108,Z880,Z880⟩,Z1568,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z368 71),Z3875,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1006,Z1843,Z2748⟩,⟨⟨Z529,(R Z3958 u126 126),Z529,Z529⟩,(R u71 Z1175 71),(R u57 Z2070 57),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R u7 Z707 7),Z4029,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1364 u28 28),(R u37 Z2294 37),Z3452⟩⟩,⟨⟨⟨Z179,Z3712,Z179,Z179⟩,⟨Z906,(R Z4130 u127 127),Z906,Z906⟩,(R u37 (R u1 Z1666 1) 37),Z2618⟩,⟨⟨(R u65 Z430 65),Z3899,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1053,(R u37 (R Z1888 u5 5) 37),(R Z2804 u126 126)⟩,⟨⟨Z568,Z3974,Z568,Z568⟩,(R u120 Z1224 120),Z2130,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z746 71),(R Z4049 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1422,Z2341,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3574,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R (R Z4071 u43 43) u96 96),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,Z1493,Z2436⟩,⟨⟨Z287,Z3780,Z287,Z287⟩,⟨Z943,(R Z4160 u126 126),Z943,Z943⟩,Z1750,Z2676⟩,⟨⟨Z469,(R Z3924 u43 43),Z469,Z469⟩,Z1107,Z1931,(R u57 Z2922 57)⟩,⟨⟨(R Z621 u5 5),(R Z3998 u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1279 121),Z2211,Z3372⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,Z4092,Z859,Z859⟩,Z1554,(R u121 Z2516 121)⟩,⟨⟨(R u7 Z335 7),Z3825,(R u7 Z335 7),(R u7 Z335 7)⟩,Z977,Z1814,(R u124 Z2693 124)⟩,⟨⟨Z488,Z3944,Z488,Z488⟩,(R u7 Z1137 7),(R u101 (R u71 Z1999 71) 101),Z2999⟩,⟨⟨Z688,Z4017,Z688,Z688⟩,(R Z1336 u122 122),(R u124 Z2259 124),Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3668,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z887,Z4114,Z887,Z887⟩,Z1579,Z2583⟩,⟨⟨Z387,Z3879,Z387,Z387⟩,Z1020,Z1848,Z2770⟩,⟨⟨Z538,Z3962,Z538,Z538⟩,Z1187,(R u121 Z2093 121),(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u7 Z716 7),(R Z4035 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1370,(R u101 Z2310 101),Z3469⟩⟩,⟨⟨⟨Z184,Z3739,Z184,Z184⟩,⟨Z910,Z4134,Z910,Z910⟩,(R u101 (R u65 Z1692 65) 101),Z2632⟩,⟨⟨Z444,Z3903,Z444,Z444⟩,Z1067,(R u101 Z1892 101),Z2824⟩,⟨⟨(R Z572 u28 28),Z3980,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u57 Z1239 57),(R Z2140 u58 58),Z3318⟩,⟨⟨Z758,Z4053,Z758,Z758⟩,(R u124 Z1429 124),Z2346,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3579,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z811,(R (R Z4077 u96 96) u126 126),Z811,Z811⟩,Z1497,Z2444⟩,⟨⟨(R u7 Z314 7),Z3786,(R u7 Z314 7),(R u7 Z314 7)⟩,Z952,Z1755,(R u120 Z2680 120)⟩,⟨⟨Z476,Z3928,Z476,Z476⟩,Z1113,(R u101 Z1937 101),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z631,Z4003,Z631,Z631⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2220,Z3384⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z868,(R Z4100 u126 126),Z868,Z868⟩,Z1558,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z342 7),Z3837,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z991 u28 28),Z1822,(R u37 Z2710 37)⟩,⟨⟨Z496,Z3948,Z496,Z496⟩,(R u7 Z1149 7),Z2026,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨Z697,Z4021,Z697,Z697⟩,(R Z1340 u122 122),(R u124 Z2269 124),Z3434⟩⟩,⟨⟨⟨Z141,Z3690,Z141,Z141⟩,⟨Z895,(R Z4118 u112 112),Z895,Z895⟩,(R (R Z1604 u96 96) u127 127),(R Z2591 u122 122)⟩,⟨⟨(R u1 Z398 1),Z3883,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1025,Z1867,(R Z2777 u56 56)⟩,⟨⟨Z545,Z3966,Z545,Z545⟩,Z1199,(R u121 Z2106 121),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z723 7),Z4039,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1381,Z2325,Z3486⟩⟩,⟨⟨⟨Z188,Z3754,Z188,Z188⟩,⟨Z914,(R (R Z4140 u43 43) u112 112),Z914,Z914⟩,Z1712,Z2643⟩,⟨⟨Z452,Z3907,Z452,Z452⟩,Z1076,(R u101 Z1899 101),(R Z2858 u127 127)⟩,⟨⟨Z581,(R Z3984 u96 96),Z581,Z581⟩,(R u57 Z1248 57),Z2145,Z3323⟩,⟨⟨Z768,(R Z4057 u43 43),Z768,Z768⟩,(R u124 Z1436 124),Z2362,Z3534⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3609,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z823 1),Z4084,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1532,(R Z2460 u64 64)⟩,⟨⟨(R u71 Z322 71),Z3794,(R u71 Z322 71),(R u71 Z322 71)⟩,Z964,Z1760,(R u120 Z2685 120)⟩,⟨⟨Z480,(R Z3936 u126 126),Z480,Z480⟩,Z1123,Z1957,(R u121 Z2938 121)⟩,⟨⟨(R Z647 u69 69),Z4007,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1316,Z2234,Z3390⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z876,Z4104,Z876,Z876⟩,Z1563,Z2554⟩,⟨⟨(R u71 Z362 71),Z3866,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z996 u28 28),Z1837,(R u101 Z2729 101)⟩,⟨⟨Z522,(R Z3952 u43 43),Z522,Z522⟩,(R u71 Z1167 71),(R u120 Z2053 120),(R u121 Z3040 121)⟩,⟨⟨Z702,Z4025,Z702,Z702⟩,Z1358,(R u37 Z2281 37),Z3443⟩⟩,⟨⟨⟨Z159,Z3703,Z159,Z159⟩,⟨Z902,Z4122,Z902,Z902⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2601⟩,⟨⟨(R u65 Z415 65),Z3895,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1046 u5 5),(R u37 Z1874 37),(R u120 Z2791 120)⟩,⟨⟨Z550,Z3970,Z550,Z550⟩,(R u120 Z1212 120),Z2121,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z739 71),(R Z4043 u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,Z1390,Z2333,Z3506⟩⟩,⟨⟨⟨Z247,Z3759,Z247,Z247⟩,⟨Z922,(R (R Z4146 u43 43) u127 127),Z922,Z922⟩,Z1727,Z2647⟩,⟨⟨Z456,Z3912,Z456,Z456⟩,Z1088,(R u37 Z1906 37),(R u128 (R u120 Z2896 120) 128)⟩,⟨⟨Z595,Z3988,Z595,Z595⟩,(R u57 Z1254 57),Z2161,Z3328⟩,⟨⟨Z774,(R Z4063 u126 126),Z774,Z774⟩,(R (R Z1469 u30 30) u61 61),Z2382,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3569,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z779,(R Z4068 u96 96),Z779,Z779⟩,Z1477,(R Z2408 u43 43)⟩,⟨⟨(R Z269 u5 5),Z3775,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z935,Z4153,Z935,Z935⟩,Z1734,(R (R Z2668 u56 56) u60 60)⟩,⟨⟨Z462,Z3921,Z462,Z462⟩,(R Z1102 u30 30),(R u37 Z1911 37),(R u120 Z2908 120)⟩,⟨⟨Z605,Z3993,Z605,Z605⟩,(R u121 Z1274 121),(R Z2169 u122 122),Z3341⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z4089 u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z1550 u96 96) u126 126),(R u57 Z2497 57)⟩,⟨⟨(R u71 Z332 71),Z3820,(R u71 Z332 71),(R u71 Z332 71)⟩,Z973,(R Z1791 u43 43),(R u124 (R u120 Z2690 120) 124)⟩,⟨⟨Z485,Z3941,Z485,Z485⟩,Z1128,(R u37 (R u7 Z1974 7) 37),(R u121 Z2943 121)⟩,⟨⟨(R Z678 u30 30),Z4012,(R Z678 u30 30),(R Z678 u30 30)⟩,Z1326,(R u124 Z2252 124),Z3417⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3663,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,Z4109,Z881,Z881⟩,Z1569,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z369 71),Z3876,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1017,Z1844,Z2753⟩,⟨⟨Z531,(R Z3959 u127 127),Z531,Z531⟩,Z1182,(R u57 Z2074 57),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R u7 Z710 7),(R Z4032 u126 126),(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1365 u28 28),(R Z2299 u61 61),Z3454⟩⟩,⟨⟨⟨Z181,Z3713,Z181,Z181⟩,⟨Z907,(R Z4131 u127 127),Z907,Z907⟩,(R u37 (R u1 Z1672 1) 37),Z2619⟩,⟨⟨Z436,Z3900,Z436,Z436⟩,Z1054,(R u101 Z1889 101),Z2806⟩,⟨⟨(R Z569 u28 28),Z3975,(R Z569 u28 28),(R Z569 u28 28)⟩,(R u120 Z1227 120),Z2132,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z748 71),(R Z4050 u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1423,Z2342,Z3514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3575,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R (R Z4072 u96 96) u112 112),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,Z1494,Z2437⟩,⟨⟨Z290,Z3782,Z290,Z290⟩,⟨Z945,(R Z4161 u127 127),Z945,Z945⟩,Z1752,Z2677⟩,⟨⟨Z470,(R Z3925 u112 112),Z470,Z470⟩,Z1108,(R u101 Z1932 101),(R u57 Z2926 57)⟩,⟨⟨(R Z625 u5 5),Z3999,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 Z1280 121),Z2217,Z3373⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z864,Z4093,Z864,Z864⟩,Z1555,(R u121 Z2519 121)⟩,⟨⟨(R u7 Z337 7),Z3830,(R u7 Z337 7),(R u7 Z337 7)⟩,Z982,Z1817,Z2700⟩,⟨⟨Z490,(R Z3945 u96 96),Z490,Z490⟩,(R u7 Z1139 7),(R u101 (R u71 Z2000 71) 101),(R u57 Z3010 57)⟩,⟨⟨Z689,Z4018,Z689,Z689⟩,(R Z1337 u122 122),(R u124 Z2263 124),Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z891,Z4115,Z891,Z891⟩,Z1590,Z2586⟩,⟨⟨(R u1 Z389 1),Z3880,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1021,Z1853,Z2771⟩,⟨⟨Z540,Z3963,Z540,Z540⟩,Z1193,(R u121 Z2096 121),(R u121 Z3149 121)⟩,⟨⟨(R u7 Z719 7),Z4036,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1373,(R u101 Z2311 101),Z3477⟩⟩,⟨⟨⟨Z185,Z3746,Z185,Z185⟩,⟨Z911,Z4135,Z911,Z911⟩,(R u101 (R u65 Z1698 65) 101),Z2639⟩,⟨⟨Z446,Z3904,Z446,Z446⟩,(R Z1072 u69 69),(R u101 Z1895 101),(R Z2829 u56 56)⟩,⟨⟨Z576,Z3981,Z576,Z576⟩,(R u57 Z1242 57),(R Z2141 u58 58),Z3319⟩,⟨⟨Z761,Z4054,Z761,Z761⟩,(R u124 Z1430 124),Z2348,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3589,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R Z4078 u96 96) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1498,(R Z2456 u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3787,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z956,Z1756,(R u124 Z2681 124)⟩,⟨⟨Z477,Z3929,Z477,Z477⟩,Z1114,(R u101 Z1938 101),(R u121 Z2935 121)⟩,⟨⟨Z632,Z4004,Z632,Z632⟩,(R (R Z1312 u28 28) u58 58),Z2221,Z3385⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z869,(R Z4101 u127 127),Z869,Z869⟩,Z1559,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z343 7),Z3841,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z992 u28 28),Z1825,(R u37 Z2712 37)⟩,⟨⟨Z499,Z3949,Z499,Z499⟩,(R u71 Z1158 71),Z2029,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨Z698,Z4022,Z698,Z698⟩,Z1341,(R Z2271 u112 112),Z3436⟩⟩,⟨⟨⟨Z155,Z3691,Z155,Z155⟩,⟨Z897,(R Z4119 u112 112),Z897,Z897⟩,Z1614,(R Z2592 u122 122)⟩,⟨⟨(R u1 Z402 1),Z3884,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1028,Z1868,(R u120 Z2780 120)⟩,⟨⟨Z546,Z3967,Z546,Z546⟩,(R Z1205 u56 56),(R u121 Z2109 121),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨(R u7 Z725 7),Z4040,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1384,Z2329,Z3488⟩⟩,⟨⟨⟨Z189,Z3756,Z189,Z189⟩,⟨Z916,(R Z4141 u43 43),Z916,Z916⟩,Z1723,Z2644⟩,⟨⟨Z453,Z3908,Z453,Z453⟩,Z1077,(R u101 Z1901 101),(R u128 (R u120 Z2887 120) 128)⟩,⟨⟨Z587,Z3985,Z587,Z587⟩,(R u57 Z1250 57),Z2152,Z3324⟩,⟨⟨Z770,(R Z4058 u112 112),Z770,Z770⟩,(R u124 Z1440 124),Z2373,Z3545⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨(R u1 Z830 1),Z4085,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1534,(R Z2461 u64 64)⟩,⟨⟨(R u71 Z327 71),Z3801,(R u71 Z327 71),(R u71 Z327 71)⟩,Z966,Z1761,(R u120 Z2686 120)⟩,⟨⟨Z481,(R Z3937 u127 127),Z481,Z481⟩,Z1124,Z1958,(R u121 Z2939 121)⟩,⟨⟨(R Z651 u69 69),Z4008,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1317,Z2236,Z3395⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z877,Z4105,Z877,Z877⟩,Z1564,Z2560⟩,⟨⟨(R u71 Z365 71),Z3868,(R u71 Z365 71),(R u71 Z365 71)⟩,Z998,Z1839,(R u101 Z2740 101)⟩,⟨⟨Z523,(R Z3953 u112 112),Z523,Z523⟩,(R u71 Z1169 71),(R u120 Z2056 120),(R u121 Z3041 121)⟩,⟨⟨Z703,(R Z4026 u43 43),Z703,Z703⟩,Z1360,(R u37 Z2285 37),Z3445⟩⟩,⟨⟨⟨Z160,Z3707,Z160,Z160⟩,⟨Z903,Z4123,Z903,Z903⟩,(R (R Z1630 u30 30) u64 64),Z2613⟩,⟨⟨(R u65 Z418 65),Z3896,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1047 u5 5),(R u37 Z1876 37),(R u120 Z2792 120)⟩,⟨⟨Z553,Z3971,Z553,Z553⟩,(R u120 Z1215 120),Z2122,Z3230⟩,⟨⟨(R u71 Z740 71),Z4044,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1391,Z2335,Z3508⟩⟩,⟨⟨⟨Z259,Z3760,Z259,Z259⟩,⟨Z924,(R Z4147 u112 112),Z924,Z924⟩,Z1728,Z2650⟩,⟨⟨Z457,Z3914,Z457,Z457⟩,Z1092,(R u37 Z1907 37),(R u128 (R u120 Z2899 120) 128)⟩,⟨⟨Z596,Z3989,Z596,Z596⟩,(R u121 Z1265 121),(R Z2164 u122 122),Z3333⟩,⟨⟨Z775,(R Z4064 u127 127),Z775,Z775⟩,(R (R Z1470 u30 30) u61 61),Z2385,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3570,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z785,(R Z4069 u96 96),Z785,Z785⟩,Z1487,(R (R Z2432 u112 112) u127 127)⟩,⟨⟨(R Z270 u5 5),Z3776,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z938,(R Z4156 u126 126),Z938,Z938⟩,Z1735,(R u120 Z2674 120)⟩,⟨⟨Z465,Z3922,Z465,Z465⟩,Z1104,(R u37 Z1912 37),(R u57 Z2920 57)⟩,⟨⟨Z612,Z3994,Z612,Z612⟩,(R u121 Z1276 121),Z2200,Z3351⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),(R Z4090 u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1552 u96 96) u126 126),(R u57 Z2499 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3821,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z974,Z1799,(R u124 (R u120 Z2691 120) 124)⟩,⟨⟨Z486,Z3942,Z486,Z486⟩,(R u7 Z1132 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z2944 121)⟩,⟨⟨Z682,(R Z4015 u126 126),Z682,Z682⟩,Z1328,Z2253,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3665,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R Z4112 u126 126),Z882,Z882⟩,Z1571,(R Z2567 u58 58)⟩,⟨⟨(R u71 Z370 71),Z3877,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1018,Z1845,Z2758⟩,⟨⟨Z532,Z3960,Z532,Z532⟩,Z1183,(R u57 Z2083 57),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R u7 Z713 7),(R Z4033 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1366 u28 28),(R u101 Z2304 101),Z3456⟩⟩,⟨⟨⟨Z182,Z3715,Z182,Z182⟩,⟨Z908,(R Z4132 u43 43),Z908,Z908⟩,(R u37 (R u1 Z1677 1) 37),Z2620⟩,⟨⟨Z440,Z3901,Z440,Z440⟩,Z1056,(R u101 Z1890 101),Z2817⟩,⟨⟨(R Z570 u28 28),(R Z3978 u126 126),(R Z570 u28 28),(R Z570 u28 28)⟩,(R Z1229 u96 96),Z2135,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z749 71),Z4051,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u124 Z1424 124),Z2343,Z3515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3577,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4073 u96 96),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,Z1495,Z2439⟩,⟨⟨Z293,Z3783,Z293,Z293⟩,⟨Z947,(R (R Z4167 u126 126) u127 127),Z947,Z947⟩,Z1753,(R u124 (R u120 Z2678 120) 124)⟩,⟨⟨Z472,(R Z3926 u112 112),Z472,Z472⟩,Z1109,(R u101 Z1933 101),(R u57 Z2927 57)⟩,⟨⟨Z626,Z4000,Z626,Z626⟩,Z1288,Z2218,Z3375⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z865,Z4094,Z865,Z865⟩,Z1556,(R u121 Z2523 121)⟩,⟨⟨(R u7 Z340 7),Z3833,(R u7 Z340 7),(R u7 Z340 7)⟩,Z986,Z1818,(R u37 Z2703 37)⟩,⟨⟨Z493,Z3946,Z493,Z493⟩,(R u7 Z1145 7),Z2011,(R u57 Z3012 57)⟩,⟨⟨Z690,(R Z4019 u96 96),Z690,Z690⟩,(R Z1338 u122 122),Z2264,Z3432⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3675,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,(R Z4116 u43 43),Z892,Z892⟩,Z1591,(R Z2588 u122 122)⟩,⟨⟨(R u1 Z392 1),Z3881,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1022,Z1859,Z2773⟩,⟨⟨Z541,Z3964,Z541,Z541⟩,Z1194,(R u121 Z2100 121),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z720 7),Z4037,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1375,(R u101 Z2316 101),Z3479⟩⟩,⟨⟨⟨Z186,Z3752,Z186,Z186⟩,⟨Z912,(R Z4138 u126 126),Z912,Z912⟩,(R u101 (R u65 Z1703 65) 101),Z2641⟩,⟨⟨Z450,Z3905,Z450,Z450⟩,(R Z1073 u69 69),(R u101 Z1896 101),(R u120 Z2833 120)⟩,⟨⟨Z578,Z3982,Z578,Z578⟩,(R u57 Z1244 57),(R Z2142 u58 58),Z3321⟩,⟨⟨Z764,Z4055,Z764,Z764⟩,Z1434,Z2349,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3591,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),Z4079,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1499,(R Z2458 u64 64)⟩,⟨⟨(R u71 Z320 71),Z3789,(R u71 Z320 71),(R u71 Z320 71)⟩,Z958,Z1757,(R u124 Z2682 124)⟩,⟨⟨Z478,Z3930,Z478,Z478⟩,Z1119,(R u101 Z1939 101),(R u121 Z2936 121)⟩,⟨⟨Z635,Z4005,Z635,Z635⟩,(R (R Z1313 u30 30) u58 58),Z2222,Z3386⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3651,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z873,(R Z4102 u127 127),Z873,Z873⟩,Z1560,Z2537⟩,⟨⟨(R u7 Z344 7),Z3854,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z994 u28 28),Z1830,(R u37 Z2716 37)⟩,⟨⟨(R Z515 u43 43),Z3950,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u71 Z1161 71),(R Z2034 u56 56),(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨Z699,Z4023,Z699,Z699⟩,Z1353,Z2276,Z3437⟩⟩,⟨⟨⟨Z156,Z3696,Z156,Z156⟩,⟨Z899,Z4120,Z899,Z899⟩,(R (R Z1627 u28 28) u30 30),(R Z2593 u122 122)⟩,⟨⟨(R u1 Z405 1),Z3885,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1030,Z1869,(R u120 Z2783 120)⟩,⟨⟨Z547,Z3968,Z547,Z547⟩,(R Z1206 u56 56),Z2112,(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z733 71),Z4041,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1388,Z2330,Z3501⟩⟩,⟨⟨⟨Z190,Z3757,Z190,Z190⟩,⟨Z917,(R Z4142 u43 43),Z917,Z917⟩,Z1724,Z2645⟩,⟨⟨Z454,(R Z3909 u96 96),Z454,Z454⟩,Z1079,(R u101 (R Z1904 u69 69) 101),(R u128 (R u120 Z2893 120) 128)⟩,⟨⟨Z593,Z3986,Z593,Z593⟩,(R u57 Z1251 57),Z2156,Z3325⟩,⟨⟨Z771,Z4059,Z771,Z771⟩,(R Z1441 u96 96),(R (R Z2376 u112 112) u126 126),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z833,Z4086,Z833,Z833⟩,Z1543,Z2488⟩,⟨⟨(R u71 Z328 71),Z3810,(R u71 Z328 71),(R u71 Z328 71)⟩,Z969,Z1763,(R u124 Z2687 124)⟩,⟨⟨Z482,(R Z3938 u127 127),Z482,Z482⟩,Z1125,(R u37 (R u7 Z1962 7) 37),(R u121 Z2940 121)⟩,⟨⟨Z652,(R Z4009 u43 43),Z652,Z652⟩,Z1319,Z2238,Z3408⟩⟩,⟨⟨⟨Z87,Z3656,Z87,Z87⟩,⟨Z878,(R Z4106 u43 43),Z878,Z878⟩,Z1565,(R Z2562 u58 58)⟩,⟨⟨(R u71 Z366 71),Z3873,(R u71 Z366 71),(R u71 Z366 71)⟩,Z999,Z1840,(R u101 Z2745 101)⟩,⟨⟨Z525,Z3954,Z525,Z525⟩,(R u71 Z1172 71),(R Z2059 u112 112),(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z704,(R Z4027 u112 112),Z704,Z704⟩,(R Z1362 u28 28),(R u37 Z2287 37),Z3446⟩⟩,⟨⟨⟨Z161,Z3708,Z161,Z161⟩,⟨Z904,(R Z4128 u126 126),Z904,Z904⟩,(R (R Z1631 u28 28) u64 64),Z2615⟩,⟨⟨(R u65 Z424 65),Z3897,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1049 u5 5),(R u37 Z1882 37),(R u120 Z2795 120)⟩,⟨⟨Z559,(R Z3972 u43 43),Z559,Z559⟩,Z1220,Z2124,Z3231⟩,⟨⟨(R u71 Z742 71),Z4045,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1392,Z2339,Z3509⟩⟩,⟨⟨⟨Z261,Z3762,Z261,Z261⟩,⟨Z926,(R Z4148 u112 112),Z926,Z926⟩,Z1729,Z2651⟩,⟨⟨Z459,Z3915,Z459,Z459⟩,(R Z1097 u30 30),(R u37 Z1908 37),(R u128 (R u120 Z2900 120) 128)⟩,⟨⟨Z598,Z3990,Z598,Z598⟩,(R u121 Z1268 121),(R Z2166 u122 122),Z3335⟩,⟨⟨Z776,(R Z4065 u96 96),Z776,Z776⟩,(R (R Z1472 u30 30) u61 61),Z2392,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724139 ok1724139)
