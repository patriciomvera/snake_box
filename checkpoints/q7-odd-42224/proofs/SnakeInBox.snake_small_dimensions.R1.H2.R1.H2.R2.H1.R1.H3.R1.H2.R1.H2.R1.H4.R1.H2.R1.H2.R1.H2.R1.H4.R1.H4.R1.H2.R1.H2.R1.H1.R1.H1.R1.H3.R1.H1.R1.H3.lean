import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2481360 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 10920940892388331929636) (lf 110514274869385) (lf 15906513073)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (lf 16040583343) (lf 712729) (lf 141304224653533)) (node (lf 120407194820755) (lf 100617327796375) (lf 53332690051105) (lf 3309873)) (node (lf 123708011454609) (lf 34638576148511) (lf 7047028777) (lf 3441023))) (node (node (node (lf 40134926082057) (lf 139650191573046) (lf 40134926082057) (lf 40134926082057)) (lf 8560118005452542083208) (lf 15906480325) (lf 2023603)) (node (lf 99516339658901) (lf 12953460911) (lf 16846151899) (lf 9445881521099734106302)) (node (lf 720662262378037388) (lf 101716973658265) (lf 1153045214564843680) (lf 3277119)) (node (lf 55528894308389) (lf 140200551866551) (lf 16040943787) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 125357211287616) (lf 95118293082253) (lf 95118293082253)) (lf 1053944579064422562) (lf 14698586323) (lf 7986798647)) (node (lf 100615985504407) (lf 1378133375436881971) (lf 139103322218709) (lf 3350935)) (node (lf 12819112095) (lf 1126002723126591642) (lf 125909316706469) (lf 3391845)) (node (lf 125905692565637) (lf 106115691389089) (lf 15906480301) (lf 138548935098396))) (node (node (node (lf 2214731785) (lf 126457259802696) (lf 2214731785) (lf 2214731785)) (lf 3288719399) (lf 1761367) (lf 16980599003)) (node (lf 101715094462601) (lf 1387141674136010772) (lf 1576312652513853470) (lf 3326235)) (node (lf 87046200935750735069642768) (lf 68723839311917) (lf 135805189808295) (lf 3408249)) (node (lf 127005338443943) (lf 125907571875973) (lf 140203773485287) (lf 98967589650476)))) (node (node (node (node (lf 9463472261) (lf 126455917625396) (lf 9463472261) (lf 9463472261)) (lf 97318121824421) (lf 8560226109437932765320) (lf 1153052362330144944)) (node (node (lf 1220629) (lf 139653278580836) (lf 1220629) (lf 1220629)) (lf 35737416622121) (lf 696393) (lf 139105000063196)) (node (lf 981886983952621714) (lf 9076653869361651925142) (lf 123710025212113) (lf 3424565)) (node (lf 11208532131) (lf 96114251522628260181950494) (lf 15638257865) (lf 92369177608216))) (node (node (node (lf 110511187370117) (lf 116560715481146) (lf 110511187370117) (lf 110511187370117)) (lf 96218878664867) (lf 15906480269) (lf 1859795)) (node (lf 117110136316053) (lf 106114751766673) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 990878240020267148) (lf 864792845495894168) (lf 15369789603) (lf 3440961)) (node (lf 125905424130211) (lf 140200551833759) (lf 200119438647340) (lf 94568469331996))) (node (node (node (lf 112711552966797) (lf 1638472) (lf 112711552966797) (lf 112711552966797)) (lf 59927477755949) (lf 14698569875) (lf 16577781975)) (node (lf 118209782210711) (lf 12148170899) (lf 139103322218653) (lf 3514795)) (node (lf 14966579355) (lf 35738222026781) (lf 1044961022799544484) (lf 3359079)) (node (lf 8412490009117514285188) (lf 141300197695649) (lf 139104127393965) (lf 100066832859176))) (node (node (node (lf 9731940489) (lf 123159530176596) (lf 9731940489) (lf 9731940489)) (lf 4228243495) (lf 135804116066455) (lf 17114816699)) (node (lf 720660063086346376) (lf 828761849185206420) (lf 123710025195679) (lf 3293473)) (node (lf 106113677910169) (lf 68723570810909) (lf 9076843046387410583718) (lf 3506553)) (node (lf 127005875298467) (lf 125908377182341) (lf 1144045712696983726) (lf 1409068)))) (node (node (node (node (lf 10000375941) (lf 1490998) (lf 10000375941) (lf 10000375941)) (lf 97318121824393) (lf 1794253) (lf 1153051262549885104)) (node (lf 1243039680132481045) (lf 35737416572945) (lf 794649) (lf 14093884496544902529086)) (node (lf 85837127663781805736280084) (lf 106115288719541) (lf 141302345490593) (lf 3359031)) (node (lf 11476983971) (lf 140200686117051) (lf 15638241449) (lf 102264782405656))) (node (node (node (lf 110512261177481) (lf 126456320278586) (lf 110512261177481) (lf 110512261177481)) (lf 129204227498147) (lf 15101206733) (lf 2023543)) (node (lf 117110136283269) (lf 12953460905) (lf 68725718556701) (lf 17249067233)) (node (lf 2214846487) (lf 105015911276699) (lf 1876069) (lf 3490133)) (node (lf 99517413531813) (lf 9371806279240076607646) (lf 139104127639781) (lf 105563585773596))) (node (node (node (lf 385055) (lf 1867876) (lf 385055) (lf 385055)) (lf 792728653582860428) (lf 121510330785989) (lf 974953)) (node (lf 1253401) (lf 12550824099) (lf 139103053652125) (lf 3162383)) (node (lf 8191210140627843104918) (lf 68723570860085) (lf 61029942616103) (lf 3309935)) (node (lf 1368103) (lf 1153027620231053472) (lf 201218077802542) (lf 109962437656616))) (node (node (node (lf 11879456905) (lf 139652204838996) (lf 11879456905) (lf 11879456905)) (lf 11879702695) (lf 1108003719927611542) (lf 68727732019293)) (node (lf 828750302635262088) (lf 11437260579116744491030) (lf 140202699612375) (lf 3375401)) (node (lf 106113677893785) (lf 35738356244527) (lf 7047274597) (lf 3391869)) (node (lf 1035927981128999074) (lf 1026937276964839556) (lf 16040960177) (lf 123156845821996)))) (node (node (node (node (lf 13221666949) (lf 123157516910646) (lf 13221666949) (lf 13221666949)) (lf 128104447385737) (lf 14027432133) (lf 203417839386674)) (node (lf 99516339626131) (lf 106114751783085) (lf 14832853203) (lf 141304358985951)) (node (lf 121506572230805) (lf 106115288719513) (lf 1153045214564942032) (lf 3522871)) (node (lf 8338730055520019054755) (lf 140200686117039) (lf 15906726115) (lf 116558433779736))) (node (node (node (lf 900812294115631236) (lf 109964048269376) (lf 900812294115631236) (lf 900812294115631236)) (lf 837765199746654370) (lf 14027399313) (lf 974903)) (node (lf 1252047977422454807) (lf 1466419) (lf 139103053766869) (lf 17249050817)) (node (lf 4228112407) (lf 855786745484361882) (lf 1603340847951945764) (lf 3342687)) (node (lf 125906229469349) (lf 1441187619047702560) (lf 15906676941) (lf 117658213859356))) (node (node (node (lf 1433759) (lf 116561655005256) (lf 1433759) (lf 1433759)) (lf 1062944631225090188) (lf 120960574963860) (lf 8389615675)) (node (lf 84122774184073) (lf 1387141674136125476) (lf 9298154428528259072156) (lf 3326223)) (node (lf 35736342732825) (lf 35738221977645) (lf 1612353545167495206) (lf 3391859)) (node (lf 96218610196643) (lf 125907840344261) (lf 16040943791) (lf 125355600674856))) (node (node (node (lf 14027202705) (lf 138552827412566) (lf 14027202705) (lf 14027202705)) (lf 12819226795) (lf 712789) (lf 1711436586065559612)) (node (lf 102815008792731) (lf 11437512784544503480342) (lf 1144037465621479582) (lf 3522857)) (node (lf 123708011454621) (lf 35738356211743) (lf 57731273269289) (lf 3539325)) (node (lf 26940786663461) (lf 15436792007) (lf 17248919785) (lf 100067638165556))))) (node (node (node (node (node (lf 1335429) (lf 116560312827956) (lf 1335429) (lf 1335429)) (lf 10920940888539839889416) (lf 114912455598217) (lf 17248886961)) (node (node (lf 14161191059) (lf 139653010145376) (lf 14161191059) (lf 14161191059)) (lf 8781505959783715651750) (lf 6510256201) (lf 1153060609606910172)) (node (lf 120409073868947) (lf 105015642742935) (lf 6510338081) (lf 3277107)) (node (lf 7084274890716363292816) (lf 69823216705591) (lf 15638257893) (lf 3473791))) (node (node (node (lf 84122371432581) (lf 105565599039546) (lf 84122371432581) (lf 84122371432581)) (lf 8560118009301034123400) (lf 13758931085) (lf 2056419)) (node (lf 117108525703317) (lf 106114751766697) (lf 14967070875) (lf 9445881521099733975230)) (node (lf 8117288054694580748428) (lf 106115288604825) (lf 1153045214430625952) (lf 3350935)) (node (lf 55528894341157) (lf 140200551866543) (lf 9224444023324234498218) (lf 138548666662936))) (node (node (node (lf 112710479126669) (lf 126456722931776) (lf 112710479126669) (lf 112710479126669)) (lf 1417261) (lf 14295916691) (lf 17114783975)) (node (lf 118208171548823) (lf 12282405043) (lf 123709890928797) (lf 3416479)) (node (lf 14966595743) (lf 9224227823600260169882) (lf 130307497435301) (lf 3424613)) (node (lf 125906229436549) (lf 141300197744825) (lf 139104127590605) (lf 139648446742556))) (node (node (node (lf 3288473609) (lf 138551887888456) (lf 3288473609) (lf 3288473609)) (lf 4228259887) (lf 6376054807) (lf 16980598971)) (node (lf 101715631349909) (lf 101716973740197) (lf 1576329145188270110) (lf 3522845)) (node (lf 88521357631641) (lf 68723839311901) (lf 9076870068535266394310) (lf 3424633)) (node (lf 127005875314855) (lf 125908377247941) (lf 131407411994799) (lf 100067101294636)))) (node (node (node (node (lf 10000343173) (lf 138550545711156) (lf 10000343173) (lf 10000343173)) (lf 92919941079177) (lf 1044945627757707400) (lf 1071986469257216176)) (node (node (lf 29139004497941) (lf 138553901154406) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605737) (lf 5704851481) (lf 140754468831452)) (node (lf 1286173) (lf 9076626847213796245654) (lf 141302345490653) (lf 3473717)) (node (lf 11476967587) (lf 106115691405495) (lf 15638257833) (lf 94568200896536))) (node (node (node (lf 110512261111941) (lf 117660227125306) (lf 110512261111941) (lf 110512261111941)) (lf 102816082665643) (lf 8707854109071898083468) (lf 1859763)) (node (lf 99516339626117) (lf 12953460909) (lf 1810525) (lf 17249067261)) (node (lf 990879889489035404) (lf 1531963) (lf 15772475619) (lf 3522881)) (node (lf 99517413499043) (lf 7084410014100092207262) (lf 15906726117) (lf 98966515908636))) (node (node (node (lf 918820095555379332) (lf 1736788) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390292621) (lf 1744981) (lf 16577781943)) (node (lf 819742003801809042) (lf 12550856883) (lf 139103053717709) (lf 3547567)) (node (lf 12819095703) (lf 68723839311931) (lf 1062975421309026468) (lf 3457383)) (node (lf 8412526037914533249156) (lf 869299194036617376) (lf 9298226494919463764140) (lf 102265856147496))) (node (node (node (lf 10805715085) (lf 125358553464916) (lf 10805715085) (lf 10805715085)) (lf 7449468967) (lf 1108007568553951430) (lf 16846250171)) (node (lf 828750302635278484) (lf 99517749035156) (lf 140202833862871) (lf 3227943)) (node (lf 123705863954585) (lf 68723570745373) (lf 9076870068535266164902) (lf 3539321)) (node (lf 127005875364007) (lf 954875284611965060) (lf 16040960233) (lf 109962706092076)))) (node (node (node (node (lf 11074117765) (lf 109963377180726) (lf 11074117765) (lf 11074117765)) (lf 101716168335497) (lf 1925325) (lf 1007735)) (node (lf 86321931657363) (lf 11215841098488869093392) (lf 598041) (lf 14093884496544902398014)) (node (lf 85837127663781805736280076) (lf 101717107974313) (lf 141302345474257) (lf 3408183)) (node (lf 12013854883) (lf 106115691372719) (lf 128108474212521) (lf 105563317338136))) (node (node (node (lf 110512261243017) (lf 138550948364346) (lf 110512261243017) (lf 110512261243017)) (lf 129205167038635) (lf 14027432081) (lf 1040503)) (node (lf 6641530511650192507012) (lf 11879653521) (lf 123709890978005) (lf 17249067201)) (node (lf 4228128799) (lf 105015911211163) (lf 59930430971941) (lf 3227993)) (node (lf 95119098552453) (lf 1581121) (lf 130307900350637) (lf 1277980))) (node (node (node (lf 148437157003280) (lf 1884262) (lf 148437157003280) (lf 148437157003280)) (lf 1062946280693907620) (lf 121510330785941) (lf 25233899624)) (node (lf 1677910025) (lf 12550824083) (lf 9298167940976811344076) (lf 3244303)) (node (lf 1318945) (lf 33539064438813) (lf 1612353545167503463) (lf 3342703)) (node (lf 30239724216359) (lf 9445602264933327044768) (lf 201219084509230) (lf 116559507521576))) (node (node (node (lf 14026940553) (lf 123159664394326) (lf 14026940553) (lf 14026940553)) (lf 12819243183) (lf 1108007568553853078) (lf 68727732019261)) (node (lf 1269787) (lf 11437512784544503578662) (lf 140202699579551) (lf 3408169)) (node (lf 123705863938201) (lf 35738356244511) (lf 57731273498665) (lf 3416479)) (node (lf 1035927981531660455) (lf 127008023060679) (lf 17248936169) (lf 125355869110316)))) (node (node (node (node (lf 13221798021) (lf 125356540198966) (lf 13221798021) (lf 13221798021)) (lf 6789194545579406164104) (lf 14832771277) (lf 2056439)) (node (lf 117108525670547) (lf 11879702701) (lf 16846135515) (lf 140204578693311)) (node (lf 121506572230797) (lf 101717107875993) (lf 1013431976714698912) (lf 3359035)) (node (lf 1351717) (lf 140200686117023) (lf 16846266603) (lf 117657945423896))) (node (node (node (lf 147337511043085) (lf 116561118134336) (lf 147337511043085) (lf 147337511043085)) (lf 1053937981860438178) (lf 15101206673) (lf 8523800679)) (node (lf 87421443301523) (lf 3691421747) (lf 121510733455517) (lf 141304224555201)) (node (lf 6375596055) (lf 1126004372998078634) (lf 195720049893412) (lf 3490145)) (node (lf 125905424130181) (lf 11806208975238779502624) (lf 15906676909) (lf 123155772080156))) (node (node (node (lf 11678236816) (lf 117661166649416) (lf 11678236816) (lf 11678236816)) (lf 1062946280693858444) (lf 117112082825364) (lf 8523833403)) (node (lf 101715094462613) (lf 1387141674136125460) (lf 9298167940976408625308) (lf 3277077)) (node (lf 35736342732817) (lf 35738221977629) (lf 128108608413863) (lf 3539315)) (node (lf 100616656707747) (lf 112713432342661) (lf 17114718439) (lf 126455112319016))) (node (node (node (lf 7674638256168252833928) (lf 139652339056726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452267) (lf 6510272585) (lf 14020088513050138345532)) (node (lf 102814874558611) (lf 105015777091751) (lf 1144036915530088606) (lf 3178801)) (node (lf 106113677861009) (lf 69823350956087) (lf 7047258185) (lf 3359103)) (node (lf 57727112241189) (lf 1646665) (lf 15906709713) (lf 102266661453876))))) (node (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 10920940892388331929608) (lf 1044949476249747652) (lf 15638077617)) (node (node (lf 10403111059) (lf 126459138850916) (lf 10403111059) (lf 10403111059)) (lf 1450033) (lf 794709) (lf 140754468946156)) (node (lf 837756402579759250) (lf 7010591510958326464662) (lf 6510321697) (lf 3375413)) (node (lf 8264866511433774596240) (lf 69823216705583) (lf 128108608659657) (lf 3539327))) (node (node (node (lf 92918464454789) (lf 1523770) (lf 92918464454789) (lf 92918464454789)) (lf 8560118009301034107016) (lf 15906611405) (lf 2056403)) (node (lf 99516071190661) (lf 97318390276241) (lf 14698569883) (lf 9445881521099197104318)) (node (lf 990879889489084564) (lf 864792845495992488) (lf 15504023779) (lf 3375425)) (node (lf 95119098552483) (lf 140200551866527) (lf 1941613) (lf 139648178307096))) (node (node (node (lf 95118293049477) (lf 138551351017536) (lf 95118293049477) (lf 95118293049477)) (lf 59926672416811) (lf 14698602707) (lf 17114783959)) (node (lf 118209782161559) (lf 12550840499) (lf 139103322218701) (lf 3449251)) (node (lf 10671579287) (lf 35738222026805) (lf 1062977070778040516) (lf 3457381)) (node (lf 6641602578041397330052) (lf 141300197744817) (lf 139104127590573) (lf 94569274638376))) (node (node (node (lf 3288604689) (lf 139651399532616) (lf 3288604689) (lf 3288604689)) (lf 7449485359) (lf 135804653068487) (lf 17114816747)) (node (lf 101715094446217) (lf 101167217918116) (lf 123710025195735) (lf 3178785)) (node (lf 106113677910173) (lf 33538661785629) (lf 9076870068535266394278) (lf 3449251)) (node (lf 100617059360931) (lf 117111747289221) (lf 140203773485231) (lf 102266124582956)))) (node (node (node (node (lf 11074084997) (lf 102266795671606) (lf 11074084997) (lf 11074084997)) (lf 128104447402149) (lf 1044949476249747592) (lf 1153052362329948336)) (node (node (lf 46732801155093) (lf 139653412798566) (lf 46732801155093) (lf 46732801155093)) (lf 26941055115281) (lf 696345) (lf 2089087)) (node (lf 18143888236565) (lf 9076653869361651826838) (lf 123710025212065) (lf 3506485)) (node (lf 12013838499) (lf 106115691405487) (lf 128108608430249) (lf 98966247473176))) (node (node (node (lf 92919001391241) (lf 123157785346106) (lf 92919001391241) (lf 92919001391241)) (lf 129204361732267) (lf 123709085556937) (lf 1728691)) (node (lf 117108525670533) (lf 11879686289) (lf 68725987057749) (lf 141304359002337)) (node (lf 1302559) (lf 94905178124558541550665770) (lf 15504007331) (lf 3547567)) (node (lf 125905692565667) (lf 9371810785588751483038) (lf 16980484331) (lf 100066027552796))) (node (node (node (lf 918828891648401540) (lf 1753174) (lf 918828891648401540) (lf 918828891648401540)) (lf 130303739125925) (lf 6241820693) (lf 16577650871)) (node (lf 963857191877664914) (lf 12282388643) (lf 121510330736797) (lf 3383707)) (node (lf 14966579351) (lf 33539064504365) (lf 1062977070777794724) (lf 3309933)) (node (lf 8412526040113556504708) (lf 1153027620231119024) (lf 1957999) (lf 105564391079976))) (node (node (node (lf 11879456909) (lf 126458065109076) (lf 11879456909) (lf 11879456909)) (lf 7449600047) (lf 999917328870719638) (lf 16846119099)) (node (lf 828746454143238280) (lf 101167217803412) (lf 123710025162911) (lf 3309863)) (node (lf 123708011454623) (lf 1564735) (lf 9076870067985174806694) (lf 3187075)) (node (lf 819750800968704162) (lf 1026932878649892996) (lf 17248936173) (lf 116559775957036)))) (node (node (node (node (lf 13221601413) (lf 116560447045686) (lf 13221601413) (lf 13221601413)) (lf 128105521160359) (lf 1925339) (lf 974899)) (node (lf 99516071190675) (lf 11215908654132681342992) (lf 12691792315561036808216) (lf 14093884496544365527102)) (node (lf 88521223397517) (lf 101717107974297) (lf 123709890896033) (lf 3424567)) (node (lf 15235080355) (lf 106115691372703) (lf 15638012073) (lf 1245208))) (node (node (node (lf 756688309946753156) (lf 139650460008506) (lf 756688309946753156) (lf 756688309946753156)) (lf 129205167055019) (lf 15101206729) (lf 974951)) (node (lf 7822230220957683957892) (lf 12953460881) (lf 139103322218715) (lf 141304358772929)) (node (lf 6375612447) (lf 138001528610971) (lf 195720318353509) (lf 3293535)) (node (lf 125905692598437) (lf 11806208975238779502624) (lf 139104127639725) (lf 109961632350236))) (node (node (node (lf 1302673) (lf 2064508) (lf 1302673) (lf 1302673)) (lf 8707655931444491223180) (lf 121510330671253) (lf 2056315)) (node (lf 2214797321) (lf 6863008549520194945170) (lf 9298167940976811344028) (lf 3260687)) (node (lf 35736342749213) (lf 68723570860077) (lf 13208400242012188368934) (lf 3482023)) (node (lf 56628540153895) (lf 1153027619828400288) (lf 16040943847) (lf 117659019165736))) (node (node (node (lf 11879587985) (lf 125358687682646) (lf 11879587985) (lf 11879587985)) (lf 16040468655) (lf 6510272597) (lf 1711436586065690716)) (node (lf 155035032076315) (lf 11437512784544503578646) (lf 1144037465621479638) (lf 3424553)) (node (lf 106113677893777) (lf 69823350956091) (lf 7047274569) (lf 3441021)) (node (lf 1035927981531652258) (lf 14362935495) (lf 16040927441) (lf 126455380754476)))) (node (node (node (node (lf 7231862348606289805445) (lf 126456051843126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8560118009301034123428) (lf 15906513101) (lf 2023651)) (node (lf 117110136283283) (lf 106114751783081) (lf 14832853147) (lf 140203773386943)) (node (lf 121506840682645) (lf 106115288703145) (lf 1153045214564941984) (lf 3391803)) (node (lf 29140078370853) (lf 105015911309487) (lf 15906726059) (lf 123155503644696))) (node (node (node (lf 86321394720901) (lf 117660629778496) (lf 86321394720901) (lf 86321394720901)) (lf 1053944579064430763) (lf 1008921229187940496) (lf 8523800663)) (node (lf 100615582834835) (lf 3959857203) (lf 139103053766813) (lf 17248821441)) (node (lf 10805829787) (lf 1126004372998078618) (lf 195720318328868) (lf 3514795)) (node (lf 99517413499013) (lf 1441187619047604256) (lf 16980484301) (lf 125354795368476))) (node (node (node (lf 1187857) (lf 123158724870216) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 990909030104334484) (lf 17114833147)) (node (lf 88520954929289) (lf 1387137825643986964) (lf 1826911) (lf 3162391)) (node (lf 53330676293661) (lf 68723839311925) (lf 127008828350631) (lf 3252619)) (node (lf 127004935774371) (lf 125908377215173) (lf 16040911023) (lf 138549740404776))) (node (node (node (lf 10134659219) (lf 125359358771296) (lf 10134659219) (lf 10134659219)) (lf 12819226791) (lf 794711) (lf 1711436585126035516)) (node (lf 120409073885339) (lf 101717107859607) (lf 1843297) (lf 3244337)) (node (lf 123705863905425) (lf 69823350956079) (lf 7047258153) (lf 3383707)) (node (lf 57727649128487) (lf 114912455614661) (lf 15906709681) (lf 105565196386356))))) (node (node (node (node (node (lf 10872832132) (lf 125356405981236) (lf 10872832132) (lf 10872832132)) (lf 10920940892388331913224) (lf 936859236700815496) (lf 1153052362330144976)) (node (node (lf 7748434236364146507923) (lf 138553766936676) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 35737416622125) (lf 6510256153) (lf 140754468946140)) (node (lf 981871590655615122) (lf 9076653869361651925158) (lf 12986944728738600452128) (lf 3391797)) (node (lf 8265006124671624773776) (lf 69823216705567) (lf 128108608659625) (lf 85772107743256))) (node (node (node (lf 92919001325701) (lf 109963645616186) (lf 92919001325701) (lf 92919001325701)) (lf 1400875) (lf 14832738445) (lf 2056371)) (node (lf 117108257235077) (lf 11879686313) (lf 16846119067) (lf 9445881518900173848766)) (node (lf 990879889489084556) (lf 833265998702641304) (lf 15772459235) (lf 3408193)) (node (lf 99517145063587) (lf 140200551833775) (lf 68726792429613) (lf 92369446043676))) (node (node (node (lf 112710479093893) (lf 139650862661696) (lf 112710479093893) (lf 112710479093893)) (lf 59926403964965) (lf 14430134419) (lf 17114783927)) (node (lf 118209782145171) (lf 12148170915) (lf 123709890863261) (lf 3482023)) (node (lf 12819095707) (lf 35738222026797) (lf 1062977070778040484) (lf 3539301)) (node (lf 8412526040113757855906) (lf 141300197744801) (lf 130307497500845) (lf 98967321215016))) (node (node (node (lf 5436219409) (lf 117661971955796) (lf 5436219409) (lf 5436219409)) (lf 7449468971) (lf 122609976533143) (lf 17114816731)) (node (lf 6789122479188201341064) (lf 101167217918100) (lf 140202833862875) (lf 3277089)) (node (lf 123705863954589) (lf 68723570810925) (lf 8781695141208057757862) (lf 3473785)) (node (lf 127005338427555) (lf 125907840311429) (lf 140203773452463) (lf 105564659515436)))) (node (node (node (node (lf 13221568645) (lf 105565330604086) (lf 13221568645) (lf 13221568645)) (lf 101716705222823) (lf 1044949476249731208) (lf 1153052362061512880)) (node (node (lf 46732801187861) (lf 139654889193596) (lf 46732801187861) (lf 46732801187861)) (lf 35737416605713) (lf 794697) (lf 14093884496544902529118)) (node (lf 51129505521685) (lf 9076653868811560468630) (lf 123710025113761) (lf 3522869)) (node (lf 15235063971) (lf 106115691405471) (lf 15638241481) (lf 100065759117336))) (node (node (node (lf 110511187435657) (lf 125356808634426) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431523) (lf 14027432137) (lf 1126035161941164210)) (node (lf 117110136348821) (lf 106114751733905) (lf 68725987057693) (lf 141304359002305)) (node (lf 2214846491) (lf 94905178124558541550665754) (lf 15772442787) (lf 3424597)) (node (lf 125906229436579) (lf 9371810785588483047582) (lf 15906726061) (lf 102265050841116))) (node (node (node (lf 918828892453707908) (lf 1835104) (lf 918828892453707908) (lf 918828892453707908)) (lf 130303739076749) (lf 186923151433748) (lf 1144050110474928310)) (node (lf 963870386419851410) (lf 12282388627) (lf 139103053717661) (lf 3260685)) (node (lf 14966841503) (lf 33539064504349) (lf 1892455) (lf 3285391)) (node (lf 8412526040113757855876) (lf 1153027620231119008) (lf 69826438291503) (lf 1376296))) (node (node (node (lf 10805715081) (lf 138552693194836) (lf 10805715081) (lf 10805715081)) (lf 11879702699) (lf 1108007568553951382) (lf 2072701)) (node (lf 828750302635278472) (lf 1499191) (lf 140202833862815) (lf 3326247)) (node (lf 88521223381137) (lf 35738356244535) (lf 1908841) (lf 3375485)) (node (lf 1035923583082487970) (lf 1026937276696404100) (lf 16040960209) (lf 117659287601196)))) (node (node (node (node (lf 11074183301) (lf 117659958689846) (lf 11074183301) (lf 11074183301)) (lf 101716705222821) (lf 15705260236) (lf 1007667)) (node (lf 117108257235091) (lf 97318524526761) (lf 14967087323) (lf 14093884494345342271550)) (node (lf 121506840682651) (lf 106115288719529) (lf 141302345474209) (lf 3473719)) (node (lf 12013887651) (lf 140200686117047) (lf 16040960235) (lf 109961363914776))) (node (node (node (lf 900803498022609028) (lf 1572928) (lf 900803498022609028) (lf 900803498022609028)) (lf 129205167022243) (lf 123709085524113) (lf 974935)) (node (lf 1237015) (lf 7084346957107568115856) (lf 123709890977949) (lf 17249050849)) (node (lf 6375596059) (lf 102816351084699) (lf 1603340847951945764) (lf 3318163)) (node (lf 99517145063557) (lf 1441187619047702576) (lf 16980484325) (lf 116558702215196))) (node (node (node (lf 1433745) (lf 2080894) (lf 1433745) (lf 1433745)) (lf 1062946280693907596) (lf 120960574963908) (lf 8523849851)) (node (lf 88520954929301) (lf 1482805) (lf 9298167940976811278492) (lf 3293455)) (node (lf 53330676293663) (lf 68723570860061) (lf 1612353544764842022) (lf 3359091)) (node (lf 1324114368627277863) (lf 117111747322053) (lf 17114718443) (lf 123156577386536))) (node (node (node (lf 14027071633) (lf 126458199326806) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 5839167561) (lf 1711436586065690684)) (node (lf 87421711769747) (lf 11437512780695877238806) (lf 1008928926708973726) (lf 3457321)) (node (lf 123705863938193) (lf 35738356211759) (lf 7047274537) (lf 3473789)) (node (lf 1384489) (lf 15436677319) (lf 16040730801) (lf 138550008840236)))) (node (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 14832738501) (lf 2023635)) (node (lf 86321931657349) (lf 11879702697) (lf 14967070931) (lf 9445881521099734106334)) (node (lf 121506840682637) (lf 106115288703129) (lf 9445746397716005126304) (lf 3522875)) (node (lf 55528357437477) (lf 105015911309471) (lf 16846282987) (lf 125354526933016))) (node (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (lf 1053944578930204834) (lf 14430150867) (lf 8523800631)) (node (lf 118207768879251) (lf 3959873587) (lf 123709890928845) (lf 1157564759124213952)) (node (lf 10805829783) (lf 1126004372998013082) (lf 1603340847951945764) (lf 3375461)) (node (lf 125906229502117) (lf 1441187618913386528) (lf 16980484269) (lf 126454307012636))) (node (node (node (lf 3288473613) (lf 125357748158536) (lf 3288473613) (lf 3288473613)) (lf 3288719403) (lf 120960574849172) (lf 16980599019)) (node (lf 101715631349911) (lf 11363464594523139899412) (lf 69825498701911) (lf 3227927)) (node (lf 53330676293649) (lf 35738221912093) (lf 131407143297191) (lf 3375481)) (node (lf 100617059377319) (lf 117111478853765) (lf 17114718383) (lf 139649252048936))) (node (node (node (lf 10403094675) (lf 126458870415456) (lf 10403094675) (lf 10403094675)) (lf 16040452263) (lf 712777) (lf 141304224768221)) (node (lf 102815008776339) (lf 105015642841255) (lf 6510338141) (lf 3260721)) (node (lf 123708011454617) (lf 69823350956063) (lf 57731139051561) (lf 3408255)) (node (lf 10920688686960707141640) (lf 128106595147973) (lf 17248919729) (lf 1474612))))))
set_option maxRecDepth 524288 in
private def p2481360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1edc3da843f154703141f9847095430af41a282d8953f1adc35887c10cae1f0a54ec6570ced2a6e3b2877495331a2c34385ad0b7a292a54bc3f3140e18a42b446978292128c27c46958d2e184c34a4a958cb60cb2549c6150c2e1a4a548c617151f14ec546c8d505b12a2e35b88689513177c14f860e950f05c40b9883e950b1b2416f86170e6319e4386c44f0eea1d9439746c98e1a1b24398844e950718fc1c182f495031adc4e24a7f85761f2253ec6170cf129ee276805a94f329a402d8a7781f20e7c19e4a69845629a2530c22b14c129d6158822494e709f41114a7187ba15124bcc6af12f129be07d899c94db14a42a34a6b845e0ce2534c39d0675299e1a3883294cb0e8c1d2805a94c713ac32286a292970b344a54a6181f2016a52fc22f068129760518a5b899e296621f845894af198c334888e871f0e341c74a5589be1a4a529c7e3147e1f9a518ca3101dd28b619e8341028228b2528c6cd0ef61a4a527c62908b1293632f8a4b8cc2105a501c5931405292626481731341291e3b389ea94631f043dd843502d628544fd8a3100b529161ac83450fc9290e1cc839b00b529061118189044928fe1c58308947b076c1854a3b83be016a51cc22f04a528de14f8222946b0d641ae87f694670a9c0da822494630a7c4e74a2f85a60b440034a2d84f2016a515c1a9044128a62758472944718e45114a27916a194a512c5250a89288e32988b513d928860d582ea943f18d431b87db07e61f5250ec1ab05c9286e1df89af05c128662d2860a942f16dc2a34a15854e16fc3084a1383620a9c1124a118c8e0ea41844a0f8842107c3414a0d83c60882505c65d0d0528262ed86a093f7016c14f8223044a09fc4fd47678e8a194c3638766940f0fcc3248470940b195c2d3867694070f744eb81a9000e280604b89ff8886116a472c8e50aad27f639583be93f710d43058543081d27364ad89cc93f3196433c49f78612186c19e49f58eaa1dda4f9c3d502820f324f8c3dd0a9107660ec821e93df076c166830a93db0aec16e49eb8ae214ea4f4c3970c8e1a824f3c2dd11aa14ea4f2c1d900b50e3e1c7805a93c7077c4edc9db07262786310830c93bf09cc4eec14100b5276e1c9830493b30a740ef82228dc71b1c38546cb8d961b8a45cc8b90e81275e1ee89bd0a91275614e805a93a71dcc3a049d18352001a4e7c225044606240e649cd8642224a4e5c1a705c927261b583531065271e16382e4938b16fc34249c3888211624e0c40d081610641f849bf8d0a1a2c32f88cc937b18a4294899f08b526ee2dd82ab086a1af430849078c8a11ba395c72b120e194a4dcc2c9136f025417349b5854e0ac43f349b38b8a1a124d8c1b50b26087a4d7c8b30e4d26b604b80ec9357189c34449a986420c8c3fe49a78ae2194a4d2c4350819268e40081b910bd268621a8522933f025c003499d8886021a4cdc7650e852666420817f10f9265e0bf80ee932b118c34949938fa2164442f49918f9a05fc3eb498f815203b24c6c31f06421f324c5c2b10c1d26262d889428dbb1db436e49878c5615224c2c0a90c420b9a4c1c3830d25260620a84d692ff0c1c185814b019925f62da88cc92f7133c34349798cba1a124bbc8f3077d1cf647083b68e771cf439d4975887e11c24b9c37b077125c6164809d05cd25be04e800692db0b24003494192821dea4a6c72b129a1a4a38cc6cb0e3125ae4aa82e892d31df43bd49678eca1e024b2c7650ec5258e3a4855492c3110c003495f8a4a161c2b2495d87d2256e1648959858e001a4abc46f08da19241fb4955835e070c0034953813a25460588006929f1374347494d8d961e124a5c2cf000d252621f846e928f133c34449458f021c563b287149287170c20b49418efa1c9249fc4c7096e105a49ec48110b524ee365870e927310fc23549378b4a19da49ac77d0edd24ce04b844308b124c623c885a925f116422b8097125b0064003492b8152029404a8929800e14a4492c549124a151a493c4b10cf1249621083ea924705f402d49218aee218248fc677123b1d5c3b7491b856205a41e94919815e0baa48bc04104b51b0602986c10db124560b4817b00b5244e0ce82d89223010403d490f86ce24360d182d8921706440fa47578d9a1d5c30c490982da060402d49078d961daa482c5bb037e151a481c5bb0a8d24060d082d891ff1b143ba48fd857a0b6a47dc25b04ae062c12048f9896623de25f841691eb0ee4479c72711e31dcc3b848ef837a23b60d5800691d723743af48e9863a0f32473c4490c5d239639f88e38efa1d22470c2f311bf1c9446ec77d0e21236e00080050391236616c88d78a6e235638588d38eaa1d12468c2bb05b5233e365872a919b12e42658416919702dc17a48c9896a131420b48c78ec21b0c3a08534918b130434148c3882a1362362c6c50e11230621d82b30c1d22fe33b88bd8ca622ee3b888b98ee61d8245bc4b5082d22d63b088b38ee61c1a37dc05305261b443b686fa916319943338416915f05e41e848ad8ae215f443081e30fa122ae0d388a9836e001a453c58b03c6088a452c18b000d228e04a8006914312f42688416913b227444fc47d091e216a44ec87308fe217244dc47d09221e6a44cc86708fa21a244bc3dd08ad225640b847d1031224e17282e7012a0294448c1a7000d) (ReplayFast.packedGroup 6 0x4aa57ac0dd04352bce05e80069557293432f862515552bc60ed830695df0d1c1db4aed83a2155a575c04904b52ba60a281089193188c29388c90d052b961f08548869b0d345724ae784660962572c2bd1225085e2928587042d2b8e49a81bb0442151c2a48421001e0faa491c16b12452b86062830b15bf03ac077800b12952b76062830a95b7149432483f30b0a15a256cc64103aa0bca56bc64b0c9a21b423c88768e831d0429b4ad58ae62b4e0ea820095a3237c1db4a9995321a1420f8a4c959f13bc5584acd8a222ad645a82d8839f12e455a41c7838e000c0e74acb86ce0b62564c4250b3a105a563c17b055e0c8c1e94721858a0b921c4c05307121b543a78720958b22ec33b4ac383760882560c143157f01d402d4abd83822aee0d6800693cb18944f24ab987c6115a55ac44108b92a9629283dd0b0a15224f2c4570cbe275e33087c387c6105a288caa50ade275c3dd85110f6a16042bd85750f4e1ef43df85250f86122423f84930f6e1ee43c38649126a279400381a903ba151c2f6856493cb10fc04b80bf08b2142c237493583760fa42a447c3954a14443da85750f7e15ec3de85250b021e9c4eb87bb0ade1f0c218843b091211fc24987b70f721e1c21f864913ca15940f0893493cb17542ee841711f2016c272816b0a3926562ed86431162158c34f84eb07e91f0e55285110f6a15d43df857b0f7a16043d389d70f7615bc244847f09261edc3dc8787087e19243e182b3053e24d602d84ed018611ba3e1c60f0c2217542dc88f9082e139428c46cd8bb6190c3078ab1073613bc3534511954a275c040420f8bae16b430340818f7615bc040820f0f720fcc3248435080a10342348511082e19462ea852b0ac514461eb83d90f6e1ef4246857d0f0e00cc3d3446989ca1114235420f88f21edc2408787010219443dd856f086a11a43de857d0f4e00cc20783d707be1444107852b0a5a23e4366420f88f21edc3dd843509021e1c019840f07ae0f7c288840d08d2083c47c8417126a27943e189950f5a192c18d894b0aca088c18585dd05662a7e060805a93cb190c2ed8ab50d62139c34f49958f7612043c3843508f21edc2348033081a103c1ef83d70a22083c47c8ab90f6224d43de8a9f06f627943be899495731af40bf8522953f1eec54f865715321f024f2c70513ca1162542c1530771279604480a90f5627b40cd81a3043e0a9c3d449958e221dec349846305ea0aec22c80a90f5525ce0cd82d8926b0774366c007012e1162107c7bd0baa24d404b89730aca07440f181e10f5a083c30786b10d7a2a7c3e187b106f6265430586b70d9a16942d787c10ede1ea41b08676932b1c443bd899505f1083e159820f00b605ac0784973812e00142ea86430c96158422c87c30f5a12ac26087c10cae25cc2d285af0cea1ea43b886c30e4e279414282b10f620d84518c37b076d2796111821f064207324b9c6070c16145c159829f01d202ec02d49358baa001c0ee85650c361884321864b0f861eb44b986070c16168c35b86bd054e089c11b87c10f621ea43d785a706c20dec15f8a95153a24d438d49738b4a16742d685af03321f043d488ab0f560aec1b3890f11fe2a72288c61f0c52110c2208007082e07742ea856488d314941ee85450b7216ac47c841708cb110422b40818f7615bc3df85710f7a10d404087b907f211e420283dd0f6d02063dd84350ae21ef42bb87a70ca215bc55c87b7091a1e1c019840f07b20f840408629088a111c20b80070b56085e0d48546810315bc3dd84350066103c1f083d9010218742948527000e105c05f84e508dd02062b787bb086a00cc20783e107b210342348973000e02fc4f284ed09ca119420b85ab0a8e144407780e9042e0204305859f0c5d1446288817d0c2227ee14f805a93cb00cc21a856f0a32146c23786b10d6e1af454f815302d605f432687c30f821ec44fd87ad06420dec3d582bb06ba0ee439286cd0e221dec17989cd8aa21a424b9c1a90a8e16ac20b84e50a32146c2ff816b02fa279410f44698f7610d4019840f07c20f642068ab90f6e12ac51885a50b6e16ec2a187c109b21ea424b849b093a2a14003897308d218bc0c9821f044217fc06f852092e710d4019840f07c22ae43db87a9150a11bc32686450f5a1f0c32b86750ee21b0c39389cd0f5602d41b380e902a605fc4b987b0950b02fc23786210c9a021c3d68089012a1eac1b382bb0d920b6a518c4ab0f7610d4019840f07c20f6455c87b70a8e066c0d481b9036a001c3d587a9017e28c43e084d906ce125c24e8a8508de02243108086946300cc3dd84350cde1adc30882b3042e28c255cc43f07ba115c47c8a038b56149c2a249d7954a123c3da8485092211f43db87870f7210fc4eb87bf0aee15c43d387bd14060f7455bc0a708b5275e21f856f07e6192450380bf1566001c296856903ba06243d389d70afa1ef2559c02907be102a555c8cd15652a965558aa50f75282632e8a0895572aac3294ab58c4a22c425f8ab387ae115a558c2b50542016a557c5ad0b7a105a555caa90f8618c431a86370c721efc3dc87ad09d62aac3c380c508de11cc21f83f30f6e2ab624487b49557124c24687b50f6e0fcc49c4aa98c66194a553c07504ea016a552caa509221e1a552c6530c6218d431b8639090a123c3df87b90f5a)) (q (ReplayFast.packedGroup 6 0x25cc112408186ce12ac5d087a50cae19e43bc872d0e1e2f045e28789033a194c1708081011e05e43c34bc5886a1af425586570cf21de4396870f0ede1df43bd85950562183c5d785cd096e1a443c3836d011e0f3418b82db05761e3a5e0cba1090a1e725dbc6cd060d2ece0ef83069743112c3378b9f0ca615bc2428479010221cc564887f90fe15dc5d983230fad020623c856f06ce1af421a8521092e2ebc5d0819d0afa15dc24b84350d7a11e42b78baf1782020420b85d50c0e16ac5db8874810311e4242856f0956131c4ca808107e6023c43d82e11703195c5c04bc190ee2ede2768ab0976713543eb859505622ce25d7c60f0c222eae2128597082d2e8615882a1056a29ec3ea4b9f82e205fc26a4b2d89122122569c36d0b9a1a42567c14b00b52b2632483f3132a134c4ccc499092e11aa446c6331119178e32483f308d226542068b2d082e142421b85e3174211ca36cc0530db21c8c39c84e0932b107c20d8404929f19241f985250ac611cc2e6894e9323027c07847a18c9a031407580ef001600bc4a583090d9b0e541c9805a8d4f1ad432284eb0a42106c21b88b1173d08565c88bab0d6a2b2410a848d132a10d435386cd05761e3c0bf852109d61c1e23c88168d4f10d435a84fd033a29fc3c489910b1e2b3c290860f0c22125c35346cd97222eac246821515922654366843506ce2ebc35a84fd05ae0b6438287070efa1dcc38886f30f42163c5d9879f13321484275847910e91e8635a843515a6183c2ef8bb70f120c9c3c787a1121228a41e94ad3886a0a1456787890f1e2b4c3d04a2986da2b62366c5890d9926561b38baf095628a44ca8a7f1782206c2d38bc3966623625e0c9ed0912217c5d9c5a711ad29fe0d1819d0fb11b362ed86b517661b324cac6b50b0614943668431132928a635a8a2914fd2ef62448bbc977f03e45584bbd8fa2204c5ddc2bb122529fe24483f708f2216c32284eb08d6189434f4a298bae29fc382877d0e222eec244881310c218e415d81d507ee0bdc23c80b710b619145144bbb89121f4253fc3671776023c17082db033a29fa5ddc367177206741a6891313da203415c87ad072219a419e80fd098e105a5dcc93f0f4d2ebe2b78bb9175e176c5db8921924216042ba87da976f175c0bf86b5176d2ee62b786b50f1216042bb87970f4210d43664bb7886a2b3c2908611092e2ed62128416924324843e84baf8d6a2ebc5d9c43b0a12290c3524baf8ade1ad430782b51562290c27786a4959f05fc35a8acf0a412eae5c8848d0f262ebc5d54bad892e105a5d5c6b1091211e441c883d086a191427586a30a421a7c140892295932e44358821517222b245d687cd06ce12ac5d983a1104619645d54bb397222b245d68baf0c8e1a8c2758bb188f220f25d7c2150f9a0d9c25586550cd22eac4114bad8d6a05fc18c8397079d2b263238215172212341b384ab0f261e2435a839715921a8c32a86690f222eae5c0834c93ab0abc4ea4ba9874e0ea402d4ba7886e14825d2c0c501dd2e8e15783d49743030c02d4b9f94861a8a5c9c5e1082d08565c8848d0d622e4c158821502fe2e7619183d4972f00b403d4215972e1ac4564821507322e6a10ac6b1042a06042904ac989d611e43cd46a7884a175c20b421585621ac4353850d092e13bc1e9805b0bbe2a24306821515920a0a353c6b1173a1a96353861b0d492e762ef86b1173724242904b9785621ac421d84350a2a2e5c5ccc4890f2d2e5e1918a4307a52e4e5c8848d0f262e4c21a8b95891220e25c9c6b1091211e441c883d0b2a13ac54489230a41230e20988c2972312144274b8f9482001a3a1c7750eca1d0c29e4b8d80b6177c304860d0b1e106c21e44db8b1e151226ac4db08221352561c02b15852e2e5c082da971302dc2374b878a4a2d9a5c2c5770fa92e0e15883d297031c2454d867896ff02dc26e846e92cf137438489670d1d2df6326862e96f7168411d4b798376151a5bbc1a5045e09425bac22f03312dce07d812496e30acc018822286070c0c1114b6f8cae1a4a5b6c04102de04aa5b5c26105e52da6019822296cf190c2ed856296cb186c2de868293c70c5c4f14b6388e211cc22284f896c3109c0254b5f8cb22d76257867896b70c741764b5991be0ee25abc5970c1d2d5616282ea96a707441874b5184760d0a5a7c2bd068a0b6a5a6c2bb05ed2d2e267845896930c24109830e968f12e425449dd86160c2413e89dc968b111c0434b4386a227e25a0c45b0c5a0baa59fc36d061d2cf61748b3b8c5a116a59cc03302e203c45208b37813e2cd604980069667185c33d8b318e8a14da597c03308152cae00f8b2a965b0fcc23485630a56105a4f6c2bb159523f60d089ec8def0d4447e46e38dc61bda595c1d104092ca60ed897e964f0aa414c805a964b1d1429a49f58b9a18323a2c9f50e892c8e04e8954964302a41734b1f8c4a148c20c8456963b197442b4b1b82920422363c6c70ded1d060f183068d871b0c3a04b19917214da37ac7650de92c5e0dc831d05c92c560df82ea9627108c2a54b118b06151a587c0c706152c361a48b08961718e44104b0982b20ee2583c53f13a61bca582c6250c362c0e062847095d302145744b01818a0c2257fc36d060d223631a888c95fb188c2c9854695f7031418d830895f3161c2a34af78092) (ReplayFast.packedGroup 6 0x112c26a82cb17821364212842704ae08ac48483d10d6a12343d2433f87160e5c337844b1186135425588350eea1d94397848d0f0e023c227403f8cde112c5cf831907960b5c225866f09aa12ac1c586cd007e11cc19f411b8efa1d242a9408d84962f2c04682ab02351dee062846c8237046c35e88ae82370db40bc84ab02360af432c835116861dbc3bc877d0e5a1c6c387832f0dee03cc044812100821b3208dc38b02361dc6246879082370e2c366844b0cde0b5c01f833e811b092c5e5893f108e2a6c41183510cb20af408d84c7010212ac4da82ad05361f345a1805b0ede1dc43bc877d0ee61cb43bd87610e1e1bdc16c808d03421e4c42080c117be18cc329848908f215bc2bb8839107a253c4214847823609cc156824b09562ea402d8847073e195c319882316860af448e4be5806603c25efc8470c8e1ac45f24a9b859629ee33582330675046e5ef8bcb049624fc2d784ab14f6046c411870995361c225f2c8b117c7175c350411b927e16bc53d882306a20af437b82d9011a066c3c9825b04a605cc020811b045a168402d80c102a2142c284860c97bf2f7c5e54be18cae2aa445d867497bf0db449f85af095629ec41182bd0cb20d445a1876f0ef21df4396871b0e1e0cb416c82270336094a5e5c8370556092c41b8a87890a21cc43f8bcb018a2a1c18c83cb01de00bc3664bdd883610943064bdb8b761532125c08104961fa25eac66b0b2e16745ea86a097b306545ebc1930c5d2f56310833a867f1224413424b84960cfc5e7c489091a1e5a125c33f04962c2e244881284972f545e7833f095618e415d84890496209c32c891d1685092e244847910b60aec337844b173e12ac12587b51592195432b8b0b10c9092e5eb82990552092a5ebc93f0b5e29ea125c05b071e092a53dc93f046619ac53d825697ab0cfc5ca4bcf867e2f2a368c6d100a52f2e244848510b91db62bd87d08da31b443b686e4971b16ec0da854c867f020419f883696171ad41c88a6295930da40478b8a94d7030c276846c88e72d0c3b887790ee61cb43b0870f0a22023c37b446d88da187c239483589562d0c5e5883506d2298632b8678932f19241f98472878702dc075403f973e10dc017807b171a010401f84970a420f0c4cb80f100fa02d236ac01f01d1092e07c8339045e092c59b81208d4f1d3c36a45e3890a206219fc6a70bc621fa19cc33f0c4e0ce24ddc633161521fe242848d0f391d8e0cd821e8bc7178c3f4471183421fca2f1c6a70ec600bc0198bd50cde112c5cf80d105560f4453086b30bc621cc5648711090a2064441838310591d8e3f4844b0d4e26ec337844b10e62b24337844b173e0aac26a891117aa298406883d10d66178c43f84ab0ec61d943ba8b43090a20b2530c4d514c2024c08c809f000e28bc5354a6189aa2f3c530842509a52f56068866f08960db4521838f0bc621cc3888ac98b122b22388c4ab089619bc388887f8ca6121443f47118ebe1d8c3be87650e221dd45a1880d0f9620c45e9c2bb15b121ce242847910e52a6e54d8b4294c313545e784d3084e04845308256979f12745e08121178f01145174bc18936127419e4b9b8c6e18e440b4b39905a20d426f882a922310e448849bb8cde1354158859506462ce24b9c05b00820482353c4ab089619bc35e84350d4e1fa415589bb12e603445cf8bc70bc6148401784dd092e2e6a4b9c2ab0d7a12ac16b8327179e25cc0bc8bd3178212343d2878f0cae0aec5c54bd386d20d441e6838f0f5d25ce155897297a317043064bcf83020f525e3c2ab086a1af4255866f01a22e7c2f1852109ba125c5c68b9b975e15bc329875f0ec61df43b2877b0eea2d0c1e8836d16de0e3c41a4b8d80f6109c02084d893771af415584350b2a18442d789bb00662f1c21a86bd0c22169430784ab175e126c24e84970a422424140827b171a19f424687790f1e1cb415d870f05b52e361b48351067e2f2a4ddc6bd086a0aac2ca860f13762e340d98baf043e125c13f8b9a971b10d42ca8611084a112c5c64bc7927e2f06047808d0f0d2e361f8840e8e0f0db41e846a78d7a1c1c5e086a712c711e43f747078d1a10d435e84fd089619bc1558b8d0e0e18e45e4847912c62f1c5e085710a4213ac43b4bcd87220f425e5c93f0f5d2f262c485db0c1d1c1e35e8bc10d4e1c1a5e2c10b09b1258e1558435178a24fc15d8bc10d4e14843dc849706d2023c5d7841705b616542c485c10e0a1f5443b860d0efa07542e68962978f21d45e086a6978b175c2d7860c978314340c089091486177c3524b8d855616ec2c78611137610e426a888314862e340b283d097430fcc23548cb86da232a570c2dd0dc71b8c1004a7b808a046c5178340842b02fc2374081891a0854040883690430314237408186ce12ac04088210cae19e43bc872d0e1e29ec5d08ae0977b003c2a44ba186ce112c337848908f21e5c3e8885b173e0c640ce80c505c202240754ae186ce2ef253dc44b0cde0ac424484850f2e21745cf832312e71af41ea48218102122443247df86120c1c0608a3a810319bc22585e30fbe02022f1c6310c6618dc31c888d0f4a21ec4108589173e2b241f980c50bc60c645708473005e07ac53d47df86ce12ac3b1876b0eca1cb43ba870f14fa19e433e86570b4e1e94444858f12261f7c19180330562))) (q (q (ReplayFast.packedGroup 6 0x32362f286a098330d741b083630ff61f943d78c8d037a06ac60c4cb78b9a154a65accad0b4e1dde46987770ced32ce33b8cb191fe0b62657c2ab07a932b62d38c0a995709fc0f64ca9837e2f6a653c529120930963df80ab184932960638447140d328e04c82ea994316e464fc5ab082d327622482c90c5d326e2e6868e984b30943df43738a4a2412097c373025e0ee264cc65906ae249a097c12f065d325e31c8810992b0aac199428985120df41db4c93800e01140954c918b12323e325852d03d21592646c2e505da0b241638c5e991706fc1724c8986960d443fe46bd8d7a213a643c3830d210a560298701052932162498858990714942c28546990312344254c7f872e298a63ec4450c5d31ee1888c4587aa31141e74c798a52152a63bc049085531d6022800698e72a1c4254c7189ba1a4a637c5b70d0531b62db87f298d718e43fc4b5386da2d4a634c2bd068a0cba633c34918cb05741dc4c6395d6105a630c09918bf02ac0034c5d86ea2bba62dc8370d771aec4274c598eae0afc4084c578b7e1fa262ac6af10ad314e161831105cd314617582ed05860ca21b8c28906e20eda627c5c50d11313609981350d25312e2e287e8989306f41764c3b868a30ea623c1f90a7525064a083b8988b0e545584c438a52001a26dc3d909b531061ec85850a8930fe32f85b10d112c361ba8b0c987b0f541e78395164d30ee5a78375186930e64d783b69497292c3434711833a1c4261bc419082d30d64d783b8985f30bc2384a1b833a286a619c5730a6d30c632d837514a930be06484f908d530b603e8006985709f40f74c298cb62952613c875033e1fba52ac63d14a9309604c8006984719040ea85730aad15fe2bf853a9843197c60fc661128530762e485b5082d306e4a286908e731c9c45989128dc31b8439c4c19800e305e164809905cd30562378445082d2ce659c8a9298270fcc2b18c118c5211aa577c28b15dd303e4b48690981b1a1c345865f0cc2172420b4c0b833e14da604cc090f520d1c3d74c0986920d7c3f24c078c7e0bca602c6430bc2158a088c4af02ba0442601c87d0afa1f5a600c145010a033a5ffc62508b1039610f80e50439084e0e882f7016e03a410980ea97f70e2c18c8bfd07960a6459380c117f52ff6151832307952fee16583050612186c325833b045e07ba5fcc22f108e105a5fbc2d317eb29ec20b4bf385761d2c16d8bf191661c4a5f7c66d09512fb640984930f1d1e963d2849310c924f65f6893d0f2d2fb623f84930f3521765f5879d092621725f5c49117d3123c3cb4b7b8a4e18ba5b8c42508421172573c66d0e6e0cf23b9c0f9073e0ce207fc29905521d7205dc2d3088602ec07f80868ebb0e3c02d80f906711d6e16883408eb3189422d47558c5a11723a7c7a703421ef23a5c2bb05e915ae15d82f28acf159c30e856a8e6f040c00347358b5e105a391c66115cd1bbe39186ee8dc31c8c37040538e6e014a374c7370dd11cce39b87348d9f1d3c367472d8eba1cca375c75d0dd51b7e3ae86de8df31cb437c46d78ee61b5a38ec7730e391c0e3aa874a8c331d6c30c46d78eb21862160c7030581014e36b80528da71b4c029494f8b0a253a3efc31b0fbd29e61658a78963f12fc58f4a978c922a5a4fbc2cb13ed269e31a89a692370c8c48d4b478b2a2dc2573c441168d2a0e2da8ae6841f1aac1074a698ae214da519c2cb14d128861638a20943b0afc54149d98b2228ca485c31713b122b62bd88ac91330b1c50e487384ee242a398c873113111ce13d8b7a866720dc01f83330e6211ca5e6c3970d660f4a387c575104d11ce24484850e1e12c42398827179a20b25f3c02d0d992f7e35a888389d61472387c5110f5e1dac239872d089a1c3c37b4731906e220c398838b07a21af443f4bcb8c920fcc2b14883906e1cc418c838b07951cc619988830cae2f2c3d683690962023c3984b2f87e62cba5e5c65705762b243d946a78d4e014a564c4b11591220e41b803f17961224242886511062f3635e89a097971acc5e6433386662a1e2468794804b009410d4333906e0ccc18c83d50d7a20dc5438333906e0ccc1e88b778d7a2e423bec23104a50cce41b803f06da1df452189bb06660af432c8bcb0cb20af45bb4333866620925e5c351011211340928b4301e61de4197871f8e5a1c7a5bbc6f70eae1c123bec33306da015c02a804116da0ec40938089012603cc08484a3090a1df435a851c8efb206441682bb0cb20d4437b832f0ee31c1438dc77d0e350cce1c7804116da0ccc0448093013e2ddc2428bcb0d7a1dc25e5c19b10321f5c5118abd0afa21f25bbcb77000d277e03a89de94a714a40cc4a51818e0c22458c8b1082e139c35149b589ba294248ec2ad0536016a488c007145e22be117833a908f19ac19d4835805e24422e3c5c70b66105a3b8c43b0a451bfe21a851a8dcf25a43af4333824e0ccc12840818dfe1d3c373403f810200fc3f4424b85961f9c18c82ef0c9a0314529408d88362eba01fc24b011a00fc41b476588f212343cd47498c9a0324184403f855600fa397c6270d45113e24d84970d450cfe212842704ad00fe01f84ab0e5e113c32b803f067e19bc22584ab05962f0426c8425084e096c0cd848d0f0e0da4047867911fe0b82227c03f0956113c397c4730ee1113e01f833f0cde) (ReplayFast.packedGroup 6 0x336a70cc5c10e69385e11985af0baa168a70ac66b0b3a0d0a5f7c0fd17dd384e31485449c2332e42a24e0f94e20f7465c4d6989721a0a551c64d15452f462978bd0985f162c6b44c2d8c5230b2594c00516512fe63268c2e95c70b445fc4ac395862b8a5afc35716bd383631c86529aa316146a8411186c604423bec5b30ef9040e3368102804b0a940124dbd8b2636f26d5c6b31b5535363228d4c960719345814b118a4a2c425e8c2d117a1328e1648ca29883149462044db8b72136a587c64d161d35662c48d589abf16dc6af4c6d8b7e31b2705c6b9181930162958c048177025c05d4d858cd636123bec1ad0ef9382630d861d1c0f09e414085a29c0b04ac092804501f6001a701c19103dd380630e89249bff02946fec1b705d137ee6b580ce9bf301bc01c4df784660d026fac3dd08b537ce2da868496b32d642b547458e8a19ea6f8c5a50cf937be47f867c9bdb03ac22d80ed00de0f7401c4ae7871e0cea11dc14f093e13e2081c10305a60014000841515ce08ec1a04deb8c3a151a677c1e30c9633ba012c1b3004937a63268d9e9587164c5614de78b2615126f2c09b000d33be2c38cee9bc716c434247498d9a1d2402d4de18596077c1ce83069bbf14b40034c2d88ae116400c8c2c9bbb13443454ddb8c5a11aa6ecc003001634b400c82250a9209c429281f49baf14b40ee85649bab03ec09449878016003c4c382e89b4f369c3d14dd38616052c1834dd18f461e341ae87929b9f00f40904dcd888622ac31682e89b8324d41f48dc10a4e372e2668dc98976105a6e3c459095614d43a2867c9b8b116c22c841f07d9370e10e800d04452bc61668af09b8324d4056862908b936fe0f1830a9b3f02146cf45cf8c760df42e786909b7b00ac6ddc1bb044936e64b888aa93970b1c4e54db78cc627826dac361140936ce21083f09b630fcc2054daf92de116211dc279047536b61c583cc9b570e646d4c5df0d41369e4788a049b4b00cc1124da380620892091c09f008e048a6d0c5b715321a14311854a9b3f05140664d9d89ce366e33386a29b3314ac2ea856c9a0b34140034d97859a07a41854d95807203ba6c9c0eb001603ba6c8c00303dd12b625686789b1f003c1f84d8d859a001a0e5c001000a072a6c5c21d00e208826c4c36906b621126c3c65716b92c3e1678b0e93c30b1419e430593c20c126c2c66d082d360e13c827d033131f6333864518f92c4e2148b12938f06bc4e349b785920c7c4db4d81889201fc2544d7f87be2d02186c1d104350abe19182af053a1b3402d80c1061935f605e89ac9af705ec3664b31966228126b8c6431ae135e60d185a71596185c33b4cc58c9633126bbc47d105535d645d8a9c9ae729f416c4d718bce0e643504a0d8636283265dc3f3197535be05380069adb0c6c06080ee9ad703c409f80ec9ad30c6c0f1822301e203b409f89fa9acf1d846b2c9d30a75358e0f1864b06360c1a6b0c30b0c5a241a504c6ab0c86282250ac6b71429357e2c18a2486e7160c1b94d5d89a216f43444d5b84b609442d782409ab317542958bca9aaf0ac418e821c9aab175429585649aa72b6c4154d518a4a2b6c6558bca8e5f0e5c32383cf079a1cbc5534b878b062e1a6a7c3f31981353627586b10d3d352e2ed86430d3e053c3504d498c6a15dc3294d4783aa155a08dc11b0ebd35163b08d4393a632b26a0c2a70c1134d616d8d350cf134fe15585bb0a8a151c30881c108320faa69ec6570ce934ee348894505f107e615d88cf12761c640fc83b6983718fc2b4856303a2173460d856a9a73028c22f4d378c3e116a0fcc2f303f20b620afc29102be0efa69ac089152312ac22c472f827e050c39747778a7e2a443bb4d3381120b82698c45f08b234be1ef89609a5b002c00b82209a57026c05680069a5311bc185827d029e0eb2693c1bd000d3496314861d1605348e54e837b11e934860548b3c8e5f1cbc1844d1f86c20eda68ec2cd0c9607a41874d1b88e211ac0a68d1980fa032a68bc41f07e134560ce82069a2702940034d1188da11c45b1862d029e1d22687c1b105c933f667e85449a1b02a422c4d0b887e115a684c0a105cd341e295862e9a0b029c22d800f01d9340e25c84589a030f7c55b43b586da0ed267fc6110c0e09d42f44c33834230ca67ec01b07d5240615d890099f7198425c8686949730343f249bf937e16b42de88cd149533e632f868499ef068429d4ae1857607545704bf197e20bda67ac5ad082d33ce053899e96530b1c1898b2899e316dc3428a990c4615124aec2e912ba2cf2677c5250ad133b605b84dd12ad33ae316845893af275c22e4ce983722d6a60fc68b187e307c3434a178b22285a673c8e30aad33964068659103d338e1bc8157077133861ae834b0ff530661a58c1899bb09dc66e491199be2442457c2d1115d337e16980fb06792fce31f808f17e533760c8823a93f70acc4fd4bf386b60dec5f94cdb85760dec17a4cd983621c8251fc2cb147d335e0e88afe99ab10d42074a27944e0b6a669c7030e2d334622b8ccf88b2333600c83ec999712cc273851c99931d6420f8bfe998f185c3484cc586321b34183830903d62a7a661c2c3062a0c2a660c64d018a25d25e8c237033110ce156843317a132fe0548b54997b0f7465c8548997713ac49c4cb98c52116a4bbc9770cf9)) (q (ReplayFast.packedGroup 6 0x176c2c48d7099770ad4421c439175d01f603e8843179312343e94a858bb63532421c07d1dc23b6c31b87d509d618c449c8a1f09261f4203ec6370c6a3b8476d8631091a124c03e8843107a20ec65d883880fb124c24686390c6e18d47708edb1dda0d7403e885910b62184409843f09d61ac42ed86a506da2ea4767843b0e4e2a1203ecedb1dc23bb41ae848d0c6a0344309861500fa13ac35884350a32148425581530cf21de43ba88cf127625941df82db050a022c5e48511098621b203ec35d00f93bb6249848d1dda216473188629ddb12347764e638d5a398a03ec6350c6e10d435882d70c2a21dc03e8eeb10ea16940d0857d11b13bb635886370c6a18c4776886f111632ec43c4eed8c6a18c432e8eed09d61a7c7318ec89ddb18dc31a8867173621dc2608a09086a26841d38bc915821462764c5db10d9398e32e84c10d0d2e1e1fa8b8710ed01f643383dd086a163c20784051cc60fe421f84eb1d92116c483800b00fa02ca731caa5179200347314eeb8bb616243034ee9892212344344ee7902a1edc3f688290742134425e8ec09dcb0db45044b678b122d9a771c56f16cd3b86248884e94af0d741a28e591066295c76fc2cb0c5d2e2e22d84ab01122e2a659c6130c2a16142928aa514e2066c2d28cb29dbb0f5c20b4edb8c66215a542ca850a413b6676c88628e5f1cbc4f44ed9891621ba76bc1a1151f18545474ed590d213243db49c590c627143f54ed3831207b2768c5db0ac93b3e3098615116634d64788d348e2329fc38887c49d9b18a4228854a920706d429289029d97184c5ae4ec989863b1e21f88969b6314942dd8a70805700ac1ed8db09cb3396440f4ec58d2e11ba729c43f1ca53b0e51a884506ce1f9a6c4cd890f820d743d84ec19536105a75fc4cf119a08cc3d44ebd88ae006422c4ccd88ae11645078ccc97f30f7c20244a1894218ba1e4c615079211625c0cb8105b1279e295866b1c2d0f2604489e685fb2fe41f982fc878f0f241e3830885fb25d417e85689d7712dc2228bee9d7301bc01a4eb787c2001a75ac589086a1012759c4590032252a758c52b1c2d3abe40f8815099e1eb2756c3dd08bd372e4378dcb0f813aa61ba8ea89d570b2c1854bf98a5a18a41f98a0712722fe424b8c2c9d530d141dc4afb8c9a0b2c57d4ea780360fb2752c36511a13a8e31a88be9d4301140944e9f86da22ba74ec31f164137a61838de906093a6e0508e869d33011404f812a9d2f12ac5304e95814a0bb2749c19103d93a464b48b6e8aff066c2bf4e8f86c232d2746c9650ca53a2e161831505d13a260ce82e09d0f0b0c742c31505cd2c063268b009d0713243454c6586b63192740c1bf16a939fe608856c9c930afc7244e7d815e314a73dc38b079d28c61458361146139e649d8aa09cef0d7454e4e758152257245cc5711171301e15d837b180d38ee71d870a98671a341d74a31946223cc54e4a8d83422a346194ac5958a352239ec1d10e7939ce15d82d89ce3374c6f0805a9cbf0d8468f88f31409297e403857d0f8d03fe07f822f15c60be43ff81ab14bd396e4d788d094bf170412c475b9cb6048239ac27103e50be60018a5f045e2b8c20b875b01f20be448e825685f3000c52f873485e30be430a82f09873231c706451b8a36213a07fc0ff1cc20cd4571822f0006297c72f8e3d0cd60a1448e841701f2170419c825906da277c0cd8121024e022461c8e6f807e20ea61cc35d18720b823b9c22f0ee62474117800314be2b8c71e4e6d8c9607a40028d1d060e037c0664e6b8c9607a468e80db060d03fe1178ae30006297c07f8e3c9cd31f4c01f87c69ccf1f4c2be886a9ccb1e54243884a9cc701c401a4b7f96fe1a4a730c00314be38640018a5f045e2b8c730825904ae06ac0d28e650fba247407c87730672398c4ef8089024139963318e5e9acf359c5544b07960e080228fc51f109d398e4058887103e06842be8a229cb703e448e4e5986ba203a571c00314be012472c8ae29c3f077470f4ab59c1a0aec55a4d759aea2aa219ac22f066a0ce407c891d0006297c19a8ae3009208bc71e43359cb2398c72d83351cbd22e632988b914d1398e0018a5f045e39644ef8e3c9cc306b42e382589cbf0b44117833b0682051c72c800314be397648e8e3c9cb708bc0018a5f024e1d6c26684169cb308bc0018a5f05a201240208417071e2994297875b0cd6051c53c83af1b060a0412785a29caf30743444e5583562462729c4570232116a728cd650de5393e1eb84cd08ad393634284250d0d26ae4d582ea9c97339c3af4e498706301a723c8b311e229f416d4e45858a0b9a4c0c4131301297e07e866d145e297a52ac6e714a9390e3138daa9c830fa43aa4e3f8c1e10743044e3d9c32095a71dc8d314d138e611b875a9c6f03f40934e35835e0baa719c5ad0d151d460298750871b19ac1c6823506752f8e3328be28eb719ac3ad4e318b56151a717c2d3000d38b611582509c5719b407e833c908f16744234e2982ea00f40954acf87aa0f3c1398071159d0856223821496e702540b98b729c4f0dec4084e2591120dec40d4e239ba60c1c0cc8279075935c632185670ac6188c29689e91ae207b2710c31906111b4636881609c3f0b4429681a516e938766e5845885ef068415d864103aa0bdc6b287129c371c643a34cdb8c7e) (q (ReplayFast.packedGroup 6 0x7dc4348c0398063b5c43e486983ee18544348c05159a05742478edb0c2a217c0d08a0905b20db461a4c05821631f2434cedb0cba18541f98cc11a4a3b8c43581a105b21c2c46985370b4a1a143558eda8f7719bc5c88f231db618e41ad8359068a1eec6028c7f10291eee4348a5d0f753016791835b0c723b6c1ac8345180a31f6247885914ba1ed2602c65d07e62a8c66084451dce3b643f68689074217247604b91889e3c8c31b88750e6206842be8637172221e41ae8a8e972306842be8b9b1db618dc547835b06b20d143dc87ef1056028c267888c9287123c41c483f890a20fa0c9c52507e635442c28adb180a064c0c48c7d1286320a227cb91089d32ce5518ca50b0a2b6c22281e91312001c1f08e12922332246c48ec3074224445c3ca7914af027c011869982de03a2241ce4d082d113e7918edb0c7218dc3188483107a203c227883a89073c8c5c3848310d218e440a8edb0d32267e24788588d330fcc551858515b630140f48408890714947918edb0c7218cc3188a570c7218c476d844f10321a6440f84830d37123c40946999db619742ed86ab0b6e3c4a227c43f156e1494062846f129618bc33286990d36113c68e899e94af10fc77e835d06b60d641a28a570c5e31fc52e82cb1e012e1e76d86390c6e18d4319863110ce3b3c5c38eef196621e2767cefd06ba0d6c1ac88790f723b3c3f74f2380561e524edc319122a07ac4ed4d8d8afa3b5a608cc111b193c8641a8a789b1b2c3c6c6830a9e3f0c6c0f18304956f0fa455b4f1d83c60aba03ec66700f9113e22d8459089e1f0a78dc66919bd3c661f481c10a953c5e22d8f15801e371251fc0c5147d35062c58d409e2714942c18d5f1796181c3048a0f1e2301e421e4f0f86da0ee2786c3d90a913c2e0b7805a895b184c2564f0993f6229a783c4cf1a7120d6156816f10693c1603c8608911b19a44464f03813e001a779c1e90ad1370e5d487de9457076c5154b8b80ae061a241c6130c2a10fc44b83dd171511ee5bd87c288eb11ec23a848310b511ee433847b10b1352e01180f0985b00bc6164d2d805e016a616c16f01e13046013831b03c60c14185885d1a5a277c0734ac38b0e2b0a5d3c0271b2603b44ef801704352d4e6d9860a967f17342af8b3f0d2923161db8b5303fd23064788a60911b2db453c407d89e21a8a015c8c10c6a2e9c46086350c722074015888d1b8613ac03e8631087e24e423783f701921ac42ca843513f614642598bae918323044628639091a20524ddc65d0d5a1a7a462c8c11376034401586310c722e6c275893907e62fb2460cedb118201f40f1863100fa231401548f98eca219a460cedb00fa078c01580d1118213ac21f89070bb600ac03e81e30c62162c47c4a898926218a47cc565191e14ac47c8c2c918324f42ed858d0c62159431186b1086a352c4608a8900b5231646284eb182232162468c84982316341f98c110ad1231631b88c499130b5c7798c8906ba208a779cef31089245e48b8f0186b60d143d74eff8d5e19743974ee990de0d44414402b80563ba2152c819107e3bf41ad835d06b20d143dd88810fe220b41d082cb19be387c19e8a9b000e03f453c81b3054a105a77ec2d70c46189432e866914ae211464488229de70d144194ef190760d744374ed990760d14414491790460d3c3d842a5854a172448b4eaf8c6a214a6e1c6350c6e21da4bec3650d0e1a144be87e290bb078c6e1894a805718d4429863910222e8476d807d01a218c442e81e3087e32941f9858d08d615a460284f10a5a001c015841691ab235429e4c7f887e112c40f880d0f5a3abc3f1865d0d1217242da8c7f082d3b2622588cd1b953ace76e84049cc714941ee8a71039e2622727c7c30a9131fe2788bee911f10fc7274883919a1a22245c4470c5d01f63e7807d076618c4770848b1db61ad444186350c7200fc44783971736207440a84eb096623de47b86650bc21a7a447c3b3007e18d435a86311b3a2e842758a630d4a199447b8ec8910701f47708edb0d6a223c1cb839911062e6a447c0d100fa3b8476d888f18e52e9e246886c91072424441488f8d6a18c46ce8ba109d6298c3528665111e105a5d0c6371099223e31284eb0d6a2c7c44785e712112e4e3328ef0918b123443348b18f86115a447c46b0a3210b41fb488983d6016a245cee100fa18c444486b50c6a18dc31c848b103e222c43c839709d6298c6ce86a50c4a19942f3841712122c7c5d08ed8891718e435a865d111e13ac7318a63072e0e6c1cc88150916242402d8ba71025223e32e88c5098a197435a8686911301f477088b10c66223c4448637034215f443d8efd098210fc1e448b19d66123445848c58d6a18dc31a8631173621dc1cb89e91b3a2e4a458c8b10c4a1974332866710de105c3e184bf08ad22c635a86390c6e22c440f8c7f10f122c635a86391162398c5318397102922c635a86370c62219c5cd8ef3118a0e5c2d888b09d6718dc31986311376223443d888f0a4a2c747598efd891a21c2759c4c1087e18bc7598d0a959b1d3c5664efb8ec2274c67b4ef98b0215f442f440987e616142928445088e001c20b83e1188210742a4800d08113bde5cd8ef58d66176c4f44ef38996170c5054ef18bc227a2777c3dd1abd3bb62d28b109d9f133c6274d718a5218ba6a6c6b307e6) (ReplayFast.packedGroup 6 0xd74530800709560f7c69c46998596153c3268b8b0d322bb236ac28b033a349436a820695c70a2c0ce8d25118a1b560a986d494f31dac467847d12e61cc453c889d0f763c1c26780e907be0f5c095802f000e2b8c02649738c9a2e2c34c89729b0b198c0c8c2cb032135863af876b12d2233c34985038a060ee234cc39f073a016c696869894f3054c0b78d251d521fbc415866314f12bb6576830e9abb15dc2ab4d4d9b0a28b2692c359151d2e2e062864d07ee2c0c5b1846d0c5a016402a8163047603a41878d9100710eb60a08b8b0759341e1a483450f55332e402835b0f7132c61dc83b700ca0a1c3684c9793f636f2641c1631e1531fe51d830498fb07446734c2b9856330a4f4ce9b0f6d140628083b88dcf144437389e8986b16ec48e825a980b0b2c7558c2b0611300e13b8e0292e7198c165897297d30edc1dc82910da12f7e0b18120974316dc3444b1f80c21b424b9c973163d06460c88b1e95ff20143dc87ef02ba0d6c54749738cc60cf419d80fd046e357420b46af81f625ca17dc5b70b1e151a0e3c3751049064618781910675010e3318a770c9a0bec1ce805b038e2f4435788a101fa010c09541c78cc6071c0c7818b0c5e111457f812b187e010e021841695ff198c00184d111420fac57f4b9382ba319c1dc8b87922e1fea542ca85170e1f845c8c35f0f552e1e5ae835b0f512d9e25e812496bb0d6414583b6963f0c3c19d827703dd2bfe2d886850a8a17cc2d14adf8c96078c66180bd05860c5445582e89587195c1b18b5c951f0a2c1df4a85876e0ee4145815d0f5129be7438a45812a344a51ec879000e0d840de87ee946b1dac3b088cf11e229843ee883318ba1fda50fc31b03c6192c019858d141a088c0cd828505b20edc15c8afe8da705540ad86d294370d7442a4a0982ba3aa441249e98f7230c43d749db86ea319a40cc41f103126ee41283751d5214045b7497d90f230c441949798fde30c43f249118b7e1a22484c3451049241e00388f78c96365a46cca3510160d843f0488d8f8e0d743ee487d948a1fec1a387e090d3134441fc047025520b66708c89101520666af85b707d6006c58847f180aa0504073800d00711f5e33186848f770b2c05e8a6e8f630a2c50d4759833a1d623cec3e700391d6655089af18b91cbe32581eb073a0c3a357c8a1024918c61ad82e08c2b0ba40db8dc48c270b3c22380c71d8a021a2f3c31303c60b0c29681a71c45120e32f8d06854b14b47794025804a3aba015c9ad01da029c4a58a3d000d009664b80251db618c401581e3174213ac79180c506363582012c639004a2042091c0fb010d009676d86310056078c0128397062e0c1c3138ef4804b3c8c76d863117420314091802b0636078c587830b0c5618b41668aa30906178c309831b0bce078c76d86390c6618c4152800710fa2ea4547802503461fc2309c56f1da1179e242899e8bc7031468244838c56078c561894a805700ac3e741239e462e84062802b1e3e1f5c091824b891e1f42091c0c51e3e00ac50f8cc100fb12143e9402b8906048c1258edb00fa1ad41d98639005618c45cd878f103e13ac0bf8bdf007e205466588f68907092c76d8397005618dc03e86b50c623674241831902fe0f3a241c6b517260e5c3cd841709d6298c35285e712122c7c639412384963b6c03e86b50c7200ac318812317361e3c275817f1376148428e85e1083622da091c24b00fa3b6c32e86b50c6e00ac1cb8a6309061e6a03ecc970bc6092c76d8631072e0c643578edb04960e5c2f1831900fa0ecc31b863110f21cbc31386690cca199c7108cc5060e105c05e8ae902f607a4003812310ce0f940538758824718dc3098615007e2b2409187b88e5f092c77b8eda8d5f031471089db018a2b7a2f1c24b03ee3b6c31b802b0f361e746a68be8832700642a4407d84963b6c31c86150bc61cbc03e86af1032064c40d857d03420b6438588d30a6e16944bc41939db607dc31c81930d351abe76d824b0d5e19743188397018a0c644f48e21060a18b42af8b028e5f178c76d824b0d5e197431c807d09062064397848510291cbe52e897d0f59120e18c8efe80fb178c76d824b0d5e197431c802b0c621e3c1cb8b9300fa120a2f1cedb04961abc32e863700562e6c3cd83190e5d12b62c08848849718e4791824b10223b6c5d084eb018a241c3128a84889f122442d43c983422362125cf231db618e431b86330c62113c256883d101e2104062857d0342092c547882d101d092e22784ad108206842be8a8f089e12b442081a10afa3c8c76d824b107612b441f424b8c6e20f431c880f018a18c421f8a5d08de0f243d8891709e2132c1b283a11d82092a256c44f0c7218543dd85e310d2206c40c8e59103e068465884ac90d3178c3dd8b91089e3c8c0fb8edb0c7218cc31880c510d220b677e89108bc71eec5c8844f1e4618e42f181f7105a21a62428c02905b031476d865d0cde0d641a2888d090a1fc4434882c911b3c041d08a0890d30e847308f1b170e001a3ddcb91089e3c8c76d86390f7621a44468d8d10352236427888d091e3be476b885e911b3b6c1f98d2516cd21a61ae835b1de239646c48c891d86028c1d08a9b1b9622323ddcb91089e3c8c0fb8edb0c7218543dd88691036205440c81a114ba0b6456686c502ba1ca477283b890d3))))) (q (q (q (ReplayFast.packedGroup 6 0x22406d84610c9a03146cb80a3014e025c21f894b000e11bc26e897312fa296c2888b8717261c94393896911661a4c549865b05b61fea52dc76b0f66233c5c9497d86da0dd4735883092e71714296852910121efc442823b0afa1dac32940438f9e25cc02182c3062a26d439882e9129b123c23e865310b615f443a83dd0803070c0d7896108b50bf6247847d0ca6253443b404392e6123c02180db05fa1cc423e865310561004402885b0ade15f43ac88751b621fba4a6c85b0ade15f457142fd92e6123c242804301b611840628401129a20b43298409087e353c4008ef905fa2adc4a544098ade193442c8e67140e0fcc6ac82a508112536062864d091e12144be8a5b087e353c288846f104e05745c384dd0cb60dd44a683b892fb2b0c32949739d0e25ca4bcc1af000d25ce3b588cf008625cc08581c7172525ce3b088f10ed6233c3af896900861ecc4b98a0912f220b44be497980861d7c4b4897314121cc44bc87591aed28263fd8c31100925ce0218973105a1214504884a9523123c4244a09887e2a443b088f114c221524b9ca5d1b2d010e1658e850085184e7608ec50fdd010e06d804312e6184c40484851006123c4008d4f0f6d184e08582cb090a0d6c23e8653080215bc2be8aed10960bf4760889d10ea1de46d888cf15fd0bf6325856f0c2626d4504843f05fa3be42dd8ab715762c42576c57d0ade2d8c32585810ade0b2c4da8ac3087e0bf42e285251df12b0e7338cb310b125ce53b847d12e529de3b088f114ee2b0c4054a778ec223c41ad8aec92e71dac11d8809100a192c0628485100625d41f98773891e200211dc8cf02ba12141ad83b906da214c425884d0c960b2c062830f12ea10fc2ae85c4808711f44b982cb01b610043258043100a26d432984850ade160440182fd1001010e06d897308021444329856f0afa1214021823b0e62227443a8525066a0f7426d85ab1b92117a11dc5810c960b2c062861314ee28243b9823b10b23be4003843f156d08ee1f98b05047528264da80c50b0215bc3258c3b087e0bf443187eb14121de474b84589877031432587ed10de399c42c8a090cae1e144a7404380862d8e398889d15c7398c43a40438596010c4da440190ee1214200886c92e711f44b987b294130d6457147bb889610fc24187bb08b108ee06282cb1546265c34b823b067925ce3ff82cb01b628244b989b510992826426876111e21dac165864d018a184c429872f14ee2b8c504848514c212ac52c87ed0ee62db4003805b008a058c0954a0985961cbc50487f695c71be44678ae294ef0b2c39788d914131dcc003804514ae016c4ddc0f917bd25ce42680438596198c53b866f0c9a0314309897314ba2d8c39783f300b605bc0748023000e3474730804281b7213c06d88368f6319340628d11136a03b46ce83f681b71ec46cb80db1376022405480a3014e2824373815d08fa30164158c3b10092e1e1a48b8694131934062843f129634a418449bb8f62365c22580db0a9e28242008c050ffe26ec5c54a098f62365c22580db0a9e10045048c0585860b9a504ca090f6f11f440247b19b2e3abc05180a901b6153c3d88c050f6e11f43ea8ec111763522602c2cb0c9a031421f8eab0612301423781e51c060e7c34b84f90cda0d023d8ceaf0112365c05480a3014e025c06d819508fa198c3ea88050f72332c003857702ba194c3d8876b0fde233c74f83b8832b0b2c32680c5087e3aac00381950b8932b62b98cac9d9f0f742c784049d5f036c7574ec58ef2233c5474ec190f2361c3dc4eaf859626d45194e8986b23a226e5c47d10cd3676014894a9b2f121442549b58c9a0314037c0ed01d601bc4ee40db81b620da36ac4cf17fe1a2219ac58f1c1d036e2428315066a1b5406d8d9710061fec051865b06ea11f43d588051726193421f8725136a11ba6cbc0891b2e1f2c3e98c3b014605743d34d97811235243b5893b1b232d3c41246d5890a0c542a786d5100611f44028401818a100236ac335090a1b543e789bb9912352442589bb018a36424ddc76111e21dac467875f12d225f64be89bb14c136462a784009b1b068455046d5866a121436a80c514132e2c6a4875f0ed6212c4b488cf141225e43ac88248dab12142a786d50fa610045c5c47d0fa91b5619a84850a9e15dc6a4875f0ed625a446786f90daa212c4bc84011413282437344018c9a25d421f83f708de116422d8497080213e40a180e892f32974267897917fe24425bdc35f0d1216fc3f04335862a0cd43ff488386be2a3a19ac3350f9d1716331862e866b12146a4876111e20cd406d86991716153c6a4876b12761a6446785c514651ede23e8cca8b8b198c04482cb0c9a3634170819d0b8a05741dc836d1b09171633187b70e9e1ea421f85c516f6220a6c6c35906b61ea43db80a7012e10fc003846f045e1a5c1a046998146212a19ac335018a28ca19acd490ec223c419a8699171736243d98aed9b0e215253cc76b119e1d7c4b48b6f077205743e04699866a15dc6a4876b119e1be436a84850d3228ce23e884c8f7723343db46998cc6153c32687e9146636141b6839f16c60fdc02d8d2d01d2054c4ef806b07720d6c3db843f0b7e116475f8256866b15dc6a4876b119e1be436a876111e21d7c471854f14f211f434c8731113a1fbc43c87bb066a) (ReplayFast.packedGroup 6 0x22343ee837b0cae341412587d91bda269c32987db091e15bc32487d107e6281c5598c1b017e377a6f6c65706f63582682c089014623443d386c50eea361a125c45b07ba092a5acc81116b2215266dc57d0ca52d661bd835d1c062d743bc84ff14c11d3e22d83dd0d350b6e6cb843f008629743a787c90f4e0dec15d815d06b60ee424787250e4e1ca43e888dd1166259466d8e7305b6194c05b819b011215bc5038cbd0fb6269c3ec474f808620441bd874f159b05741ad8b5903f20ee43b58727116639cc0fd86528e9f010c6cb8a5d10220aec6f6843f05ae0c943a787bd159a34a4288857d1e021efc3af8a230c92237404487bb19b60b4416980b71a0937b66cb843f156e010c52e881105760dec16b83250e72385c0ae835b07721c9439388dd1166336c16d80b7011237b270bc37b0cde1ea469485110f7e296c29286631c2e3b244884e4b828e041a452c0a5114931260528c489c47030c23649458cb639244a2869291cf0b4c4734e0386f62d743c28b6e9bc30b146844ddb85a603ec6fb84169b9307547244cc784c2099466382f2947306ac51c4d9d86b6023c72d83b89b2318845c44d6f92d223746b74b89857218b45c482f49adf0fcc4cb8d1d816e34726a3c26b05e534a634c8d489a3b192417882f503a2185c549869109ba173473f4d11813e3a8217dc3f30c9216142928b6305f51ec605082c519661ec2661c6211bb532ce0498122992f0a440ad83bc98e30a2c1af83b691eb0d8c47a4c3b811e234247ac8f514c130c61b18854985b010c40849d7974230fc31289d6980b198c48843ed802a0fb25c9c28b1cbd2d761ae81f882470b4c05f81228e730d6439c8b5c971f0a2c68f4b6781fa2d9a5b1c5690ac606246554b4b858a2cfe1758b05833614ea576c5b50fc52aee09586890852013253cc19f0a751a662bb869892fb0dec1ba880c8f63255417546998ebe238c6a34123888e048a280cdc50036116a0cac1a30a75010e021885681070b0c18d8731032a2242021c0830586010c18d8501004e00b439886990c96078c6618e71017a179c00347318066009c05482e9034e06e44b08dc48d3329e4021831b0a0200cc1fb86988a03020c16180430636065444887b106360b0c0ca85010e62224605482e91bfe22423d8ca790f611f7e18d81950816270418d87de8f63010c18d8083032a1cc418d80c512fa1ec253cc64d0e6129de0dc859105d2029449246998d321cc24bec9ef1a25065604a80bd01d9020e4278043032a010c55d8083008629e41fc8a770e6211f444e8ccb10ee3b04019897d0eea21d44b289a694ef29e41fc804306361cc444e80a30066285c6b58a7694f3010c18d864d018a1ec434c89ef07ee00cc5768d968107010c0418195832a29e457f41958086065457fc47d10792bb64d68d6e832b0c6c326869907ee0c6c32680c5006627bc0ca8ae3890a20ea041c08300862aee5198a7983c6192c18d80c5161e3c7c4f78ba7000d29de0198a76810711f40414a778b2a27ec5598b8e8107020c326884c939f00cc4bec3dd0b26102a4b9c9fb04451f7e5158eb6875b028c5a54083810628ca13cc59512e5020e021831b04f2031453b803301de0eb40e8808313de06544be853f8ae2392c32943ad9d560eb41824279808629dc01980830a620c6c50b8a790e62028c2678f0701b630b46b580f108b22ffc52783df07ae016c0a9862d0882001c0ef8de10fbe105c711887d06da277c13c82810336273c2d1856f0b4a14fc3a388cf077128260d189ea8107010c5048a7701060fe442880330636164c515840d08160f84003894b017a03bc03b89dc810700cc18d80c50f6227bc04181950a8312144354195818a10fc4d685e281070c6c01980c501de02d41d689df010636f44d68194816b0c6c01980c501de0c24182862d1296077c2378ac11b79020e2c9831b0066031407782cb0cc62bec4ee89df00ee36f4112840f016a1504041862e94ef010c18d83f70d322272504c043141229dc4284a79863603143d889ef1e0529de18d8033142e164c5158007013e35ac64b4a17817a024c0764a0980860c6c1fb8699141211f443a4a098086282418d83f70d3211d405184cf1b821164527844313a2285a504c5910085276e1dc87250e4e25a44598a9305b125ce21c840c920f196c63846d5965603ba34cc0c51a21184e07f80068087213c02188368a030c54161823b818a184c4da40db814616fc36a40438f9e010c06d823b062a025405280a90a0225f2309c8f71489140639880c5120d10263df89db106108ee021808901b608ec280882d0d321214247847d0ca615bc2be84090146029c288815d180a252c309897310111a6653b84850d321eca280c2cb0a021214247847d0ca615bc2be8409014614443098809100a353c400461382ba028c6c4885312e6184c42d8db110e925ce04b80a70c9a03144ba843f000e11bc26e8c8f1cd62cfc1b6894088131cc443680c508111406165876b0ec229dc46788f11b2e028c05380970f82214c3d5800706ba2984735836d0a0229e211dc0db12e62aec11d8973008602243af876b12d224ec6c88a08847725cc06d823b15771cc455d8ac3891e11f4329885b0afa3bbc43a4abb88fa21da11dc9730086036c3b58abb0f6e028c23e823b0f712aee4b9873092fb121443649738086)) (q (ReplayFast.packedGroup 6 0x1cf21d6c6df0da50bf648788ff1409036e2208d02803b20dc6cb80db00ea007206ece45183101d619080a91b720bb2021c93b1a69007603a8d97008600743db881106f60eb423e889d10f2195c34b8ded0a06037417e8653153a21d4051856f0b4a383a1d6c35d024711f443c401d8ffe365c021807501b6204400e837b10aa195c4a0401d86ba36247618c89014603fc0918007004e06cc022801d07be1d3a06ec6571ac2140c3298a9d14c214cc28284ff13b501d65b08d970152036c1908e4500ea010c48883ad0d360dec06e8033131e03c405b815307721c9446e896905ea287459c40dd96c2365c06d889d00eb0c84054843f14ba116425c86e70e622b0c4488621058e330c237800701ba06dc680807504360fdc2ad822491230c844484731828613e230ac2e903721852373c321015203c407580270e6202fc4ac469b912a0c8421f869b0066263c68080bf12b622421d6c6e701520c8417682e7036218b416283ad18111b9e37387ab170e0d7c33187e116f612e426584170b6a08cc153825704a606940d98007009602ec16d8bf696c324443ff49d7999e342a488ca331b2e297421f8911185a0dec24787b318ca1c94393872911ba25a445989651ce62344706819b011215bc42489d7197a214c4d3885092230b5c6cb80db00860d6c1ac83451222297423e8c0492231ea448b8663122212e42658ebf119a16d4153825304ae06940d98b61000e015c02a83af17ed301666587ef1056133c60249418a0619e427f850512822dba03ac0f11ad601d40c345038ede1de44b488cf0a062dba651c2bb1591184e6598612983b15c42a94c1b85761d5a5efc95b11460b9a5c4c3211a112dfe52282ec96b306e40dd81a90ff632cc003476386f61d7c3b588dd119e24ec60383b71ce607441428762969706d46f54ac38642025422380bf01da00cc4ab4a858642343c0d88e9512b50a5e14b8e2c91270c84162889294b705741af83b88dbf1b7c05c40db81b6213a483c9071a91295628082ec947b23744b48b7f0e95036e06d8836946b33b4349490791d62f4a2e2c8550cae1d5a17cc33b1c960d020c7c52d05a2171206dcd970086036c0c782f9120e2e2a4b6c15d06c60ee2483c8950f6e0dec23e8879120e195c34b82fc920f34a4054887710f2241c43a857d0ca637b41b0834b0fde20ac65f81ab147a110c22c84cd0976253620b866b1bb5241e483882b069637b44a68aa51139241e1628e8112321fbc4a683611bd90be617c87ce85fb144452a87b885f330b41bd818f01b6365c69487ff01520bf43b588cf120e0be4373c3ad099e189437349078152198c4b687b318e2241c37384589303110455749078cc612e4265847d10ee241c3f7496d8cc60eb426786e788821026557868885f31b9c6338d768497133c3d941f98036001a0c7c0db1b2e010c21f81f905f21f243ee87c706f61a5c05487a708b2116c26684bb0956105c12587d9031e1f2c1a58a611bda1dbc24789a711ba25a43e889d70fb5063e21f8cb3058a19ac48c819b0036001c72a818f0f8a18bc2d3864911721f6a17cc1f90d7e365c06d8043087e0be41bd8d290812042c34b880b111602a4324845908b6260420f8417092e11ac1f9874f891e218a34bc15d095e23d2204cd2906f610fc3ff80a908b2116c20f84090f82135c28887bf1bda0d2c24b875f06c21ebc6b787a91d02140465f4409815210fc22c845b083e34a425d84090d2e194c77c857d082e35644424697815210fc22c84ab1a520dec3af876b11ba25a4467896d0e9e296c4eb8dc50d2e120c51a4697815210fc22c84bb037a011448c8d910d2e2f7c27c4a5b911620c41a58dec92db1d84478875f12d2237421f80a908b60dec65982c51232140400d896d13af281c1f98d1c92db221444580071b6a39543fa4409815210fc22c84bb08b6107c2558d29156e1f0c1ee8409091e194c430856f0b5617543038f110c1110261bd876b119e10243d8874f12da0dcc51a496d890606fc58a8ca312b11d3e5c78c5d1065120e3fb834b0fc91026694888b1bda0d2c3d8883085f310fc40f87f90152116422d84ab083e0be43a78a6110361dd42be8e8c85f30d8c1a583610f5a20343f182f919660b14693891883f307e43e742db80ae0eba0fcc0431b2e10fc06d81f906f634a416d84830812194c77c857d14be22140548649140e0fcc22c80c3127212e427c440982ba297421f876b0ec2233c4e98c6718e20ef4142896d0152116422d84b9099610244eb8c1d119a356428083ed04b5275e3f989d70fc9102605488850812275e2be8b4a92db05743b588cf0772202452d8a850cc62dec25c84cb120f3ac420b448383f234a421f8ab7091e241c054845908b612e41ee87c3131221843248b11090606bc4b6490790120bec40047bb89721f0a16dca5d0f5614443df80a90ebe19243dd88dd12d20b145c489070f5d07e652e843f0ff21eb405481f9103615f4329876b0ec2233c4e98b4b12fa319c40641f981521d3a06dc04305b6036c5ac8b8a81b70b6c5c58d9705b630b41bd8d2901b61ecc1ad81f908fa1dac561887681b7365c16d8c2d1a520aec1bd873913ae028c06d82fd0fe61c44566c7610afa35924ebc04310220dec566804310220aec1bd873905ae385c05184cf13ad0b6e02182d71b2e10fc16d8b590f92) (ReplayFast.packedGroup 6 0x1d84478892710a93c760cd89ea91df09e447746ef84d61c9414783b9076e055414386c100a61d4c37686ef0f0a1c6477146ef8ba21a42135c8dd12d23924348826b1dc6174437787529e37209432d8c589e270c4c3a04dbf8626192c6df4f11858a36dc18982e505ce272c00b807f000d3c2e0d88b549e0f0bac0c989249e0734b42034e9f85962c041838e9f0fa9354e418882f1aa6209a6b0c2db0da12e265c480a106420b2468482ec849f13240b9866f0f8e0b14050824f16e604ac17580131ac12aee48b87aa85b704c4626861705e9093e33182c501421a2409582eb024a004c12780f905b62aea542c34906be2e1c3c887cb150a1f92780c8310cb604d43494eff9d3629bc6044efd900a20244008ef7818a265a77acdff0bce228c56f4e8d821630245378b86826b0ee41db80650269377e1068dde8fbf00cc3ef4d7986ce35e24e2c3611389243e31f890e9ce30b2c7384dc38c8e370a597c58d165d322e1628c8a970f0ecc5c34a3f8c9a28fa20ec41b083a1a2a27fc32109fd28f60128a3c9adf18fc6b74ddf83c63a323efc0830fbd1b7e01286de96bb00945ae40b58c9a02d24e2c3631bbd251635b89c487770c541dd490f87062512448c367121d18f631e88908fe3052c3f845e78c96179a2f1c43f0bc537660dd8dd89a0b0c546824e6d8c963c7245cc2cd1cd915e631a88b885ef15e417b4279862a26e2018c03104f12e1e0858b869bff0c846ff4ef38cc60cf2765c3631d9528fe18c8a3e9207160c4814db18b0636c23a5c0250e9515ae012856a818f19340634e9983ee2482416c3b310591cbe165872e854b192c15243ed88460fb2749c2771d25381659b8e0494df0c5444c8a6e9b670c546d98720915f337c4578e989dcf11e43dc4e999d32001a41fc83f082d22961658663062a3a1c19d89b9114a1c82772c15b077d3b8e0eb8e4896ff1fdc0d883211c3e2dfa76dc7951ac6214a08dc11b0ca53b660d887e89bbf0ecc1a5882d09061ebc1908dde99b30c846f08cd90f511ec63d687f90f62205a76bc0331cd53b166d98d049d3f078c43b4c938ebe1dac4b488cf1d3e1a4a56ec0ff192523b63268adc81bb0b0c1b1836101ba3a1c74d89b905ca029447687a89d83171c2a34ebf8b7e1f5a757caed149a26ca4e2c66f138a1fac5768a4c9d433abc3424ce198122bb4526868719c21a12576c4c50b921a2a575c66315d61a1c3428e4d0f5a12d420b835f15d92e465758b911d413ade33186850d0e3abe72685ad116d3946145819f1ca22b52750c7e10656198c3eb8a4b1c9a33862da88b695d7132456143ef87de059c00d891d15d5186615d8b5d0c3111263d38eaf19c2342425b844917dd33863d387c51d5e30146708d0898331ee460c87ee984b2414653862b184a2c5271ec5a5153937560de8b5499c33a846ea804912991d6e1b18ce10f5603fc0b98b371c0a12dc2638ea1082e001c11980450eb638f209ac1350da1317e3e0809918bd3ac63b7877912d2233c74f8b6e9d5f30145aa4e0581fe3812755c0fb1d4204920ffc1d103fd3a8625b84c712993a7e14483b9026a2fa274bc0c508ee21e24c8c02913213a360ef82091d193a5650783f09d1b183c30885ad0bd1368e2ca89fb1b46077c10e4da38b2a27ec6d1805a9d0b00cc6174e7f8066269407680c507f139ae0b980a101e1304e3248c129b6726e46844cff8066165421a89a50d6e33541fc8e63036e36cc1f8841319fd398e2ca80330442089413889fb1246030c0774e61805a03c272fcba71295396e07781df1245395649180ee91931adc2c885b711921512725c92301d603c40608d2c9c6f00cc2c987de9c5b153c43f83f9109200cc4d2428f86be056c1474e178c3a168a1ddc2c30c9a03144da89ef14890a3e14783ba925714c44c9892a9c1f22ac4a04e0390be1ed46da8ddf0fd537be1fc89a58b2a269253bc0070a5229da6f6c8751bd727ac0cd89409bbf06c44a0492786c6249a6edc017000d364601380f09ac31f74003866303160cea69dc7dd15f634d623c88789a5300cc2ca8cd4915322a43d345738ae6302a68ec309018a1f5457880068e83192c3a04d0f8016006466a4d09915623bc3e24d0585860b92681c6570e3a23c454a82450ced29b60d78a6c98bf317c3e04ced802a0faa667ce2b082d21fe1d9868d003a21fa665c37b103d305e17282e7182e005c4764cc385ce271c630426184c2099469d4c6f962a18ac4824c1981fe318474040dd86c61e1c1b08c1901ba2f7c3c54a19838230d247dc5bb0c21031e22380c708dd121e2e68a18884f121c3ca433f867e109c5ee827b11f52ce62688b3898cb0fcc40b4c2d98c21eca602c7a70f8a2f7e07f8c6096f70b0c18982e696c30b1419d4a4b8d0e198c5254b4185860c4c687453d8a7a21422aac2690aa92ce62e186889587198c34348f5896223d240ccc6f1032357a52ec5b50466094a4edc4bd1c6d2736268898f8b921a224a0c0a105d9243e48785a71bdd244600380a503860bb2200c3dd08022a9244ec3dd08022d0200ec01d10ad225605389bc9123195c60d473d8c560ba2398c7050ede2344373c44d14c11b7e1bd88dd12d22734603469b877201941328c4d0da106960d281dd043d14164e58bde875b0edc13083ac803b007442745038592025417444ff836e009c1128221050a))) (q (q (ReplayFast.packedGroup 6 0x1d0c4be8c650fc638dc329876111e2249c56e4e378ade15f43e483211c0b00cc5094c658cae18cc2d388bf0ae215f440e87c9006611e463289a48e870db418a8deb11de38da23bc5a7140a068c3a143ef90a20ecc1f78477105a23646e88dff1c0a362263ac12b1d5631d26ffc8d9048620b440583631c6111de1bd8b7310960fbc6ff83750f2a209442a863306da358c329876111e2274c32b89271c62392c23b88489c970b2c6b18e4b1db633dc3e74e4b93d606843e78afb109938c63f087ab1c0b05cc07f8e049bff0dec1ba836d1c6206542bd88271026358e16589e8832b18cc329876113a623c46da8195101527a62b8857d0af621846b187d087df0dec6ff8e2d06c20d8c1f7878f12c725f456e87e287df38b41b1836107de27a43cc43ef86ea0db41f7831511de07fc76243ef8f221e2c3c380ff12c631840248c770b820fbc0954e2d86f60db43d1886f103e0c5416188ef03fe38b26ffc37b1b4e2dce409848910292b763d6817301422dcc56e4da79b4e1ef43cc8a6f94de1fb23dec4790f7937be4188f130f951ef61b68795062a37ac47787bc9b4f0dec3198dff1c62369c4098def103d369e1b68da71bd638de23c87bc9c5b222c78987dc8f7b0dd41b687bd1c5938c631987a31bde1e5a3dec79b10f221dc18a87bd0c963a7a716c7911bd620aa6ffc63310de21646f7c6570b4e15ec45f4deb85860c545804da78c6615c44778653062a369c3b04c1589ca30520d8c1b1065132f665e87f49bcb1f8c65ec0ff129a001a005c3dd081610140398035001a002c65e4de18c5214b468e49af935e3492598c1a3166136fe2dc85449b4719b43174d8b98322012689cd1308b1352e056812a9a67110c6e24d27800e03fc3fa4a3592d2237432d8a351439347675e8dae9a273af46f2469786f61a5a687c61f19a131de21885c118ed2cc62d38b309a0b165450a4cc38a4e38c244ac3dd0b2627c444a8cbc9953198c3444ca78b2a27ec5204c8b82d635b262fc3e918bd0a461488ee486070c6c1cf839d13f6248c02d802d060603ba62fc0a708bd30c629285831622151415281f8941b00cc4d2831b141a398c1fc4c2f863600cc57d87411bdd305e2c7802907c233525bac5bf1d052bce49d8d3291631894335866d116129de0538d4a92c70b2c54d8cce83e708dc5e885a304fe07ca4a0c34b06c21e44740878a914700cc0138dc48bcf0ecc346809505861f3c6df8c2f004e179c57947f387661a3404a82c30fca1e9c6618d088fcb192c0f18c2f005a39c204ac64b0142025405287a7000e162c0f185e7034e362c73847bf8586144423c8489014205cc07589b5017a03043ea885b1156368a1b8c657058618cc22589270ede1dd423c848915ae25a44b286530ade214c1b889b50faa3a1442d4371858602540528d1d06da1a442e68c8f000d07fe0ff8854847702940e182e883ff1e5431982c310fe13f432b823b1146317c3df89410ed60dc43f9864b06e602843f282e9033607fa4a0c2c30ca614442c08479014205cc73589b501d6216c1748029017a25e23dfc2c3191637843df85110f52192c3b5876103fe23c40cd8eed1539228e31987950476195c43f84fd0f7a228c41783750696324c4a048a38cae0b0c319857d0ca61d844788db50fca305c3f9c65714ee1eba3f2c4831d1e1f921b8c76b119e1d7c4b4883106ea0d2c1b88f008f7b08ec161863310fe13f445187bd110a02840b9864b05da066c6f587f303fe1dac4a0c6530b0211e461841ff8df2233c1b0828b171e2a3c144836d06fe2c7c0ff8306914708ec161863310fe15f4329876111e236d44518941136a18cc2be86530ec223c46da894110fe3b9c0b982ed1bd6258a4a0c2c30142025405287a9000e14b40f481ab16e9228e3fa87bf128203fc05081731a4d08ee32b82c30c6621fc22589270ef21dd423c848915ae233c4b286530ade15f4618823b06e606fc6548ca710c20ba41f088a284770b0c682823b05861fbc42d8c7106da0c2418380bd03d207ac00380a51c95341643b87f516020db46384c318586221443a885f018a26d465288f71a2529de1ba834b192523be3ca88ef14ee1f741dd8d3494ef1e54477854f0586112c6188a770f9d30c6477863310fe3414618854f0f9e0eec1fc87df1a1e37b62ba857110bd343e3e786330ca61d844e988f11c061ecc23b8dec9a131e9c3ec80a102e636d417687c51d563422682c54f0cb6195c72a88328fbf39fc2ca8d0f0fbd30c66188d050fb930c62a782c30c6621fc6188479091238b44da809512aa0b9253bc3bb037237fc1fc82e91c6e025453b4e55858611e42448e2d018a0eec58087d1073a0e7c6968e549c5b1f5442d80331bdd341631983bb091238b2618c633124e1dd423c89650ca615c43ec83bb10e923be4778d490ec2274c6188d0518bf271c06e8c5f1d0d341606e8d049bd703fc693ceab1a4d23be6a488ef1e4637ac32d86570f8237844194deb8c661dac467887f09fa37ac64983751d361eba6f5c2c3191637843d487c1171e0db45808ee691df35243b089d31e4623bc32b8d05910e37ac3e048ef9e4618cc6a4857710fe13f468288ef105e3a3e1ba8c9291df324c1ba88330f5e3a3c3f288ef128134167918d051bc21ef2682cd490ec2274c78e8d049e4718cc6a4875f1e46185c2e24f239a92) (ReplayFast.packedGroup 6 0x15fc0e680950f5622dc3fb40958d1a0ecc18a8e9b0f4e0eec04a83f909121f7c3da40959d361e9c18a809515bd07362bf876b119e1cbc3e3831b0912200421a85950066283450a8c8b19aa329c00d81cc8e5f1adc39783b707720a140a98489106a268421a84b5175e16543e748358fa20eec498472f86be36cc746457f8d6e1d844e9876b119e1d7c4b4857d0e5e15fc3d584c9181a1f840cf85390b4a3a0a2bfc6b71d3615fc3da869b1d6e3bfa397c1f70d6e1dac467875f12d2042c638872f0fc216fc3fb869b170e2bb43458663059621fc1cf84b5123a105c1198a5d03960be23fbc48910011cbe3b588cf18e21adc3af89690e5e1a6c1a48e8d1496198c75047f399ea1a12397c76b119e1d844e98c71128a15fe18a82c30afe0b9234dc4350d6e0edc1dc828502a6268429084b509ba1a542e685e7955e183226cc6530ade15c42be857b08f22b5c26c87db0fa20a943ea44d98d6e15bc18d872f086a00cc5068c8b1bbe25ca1b8c5950c1d06560ca8850854b35645518ca507e6111475a82a5000e0f6c20b419586e21e5431980dd0e8613f41d9819509b232242f3875f0ed61d844b488cf13a60edc3ad87f31066196c34d86908fcb099409a45e78c66194c288856f0ae215f42bd847915ae1f943ee84770bcd1f962b7831b0e5e00cc5068c8b19aa285c65381f88e5f0c6c2bd85710ade22b4430885b018a30422f3c7db0f8a1f443ea8835018a0fcc54b8a6b111113663ff831503fe23bc18a85e710a506561b887950c6603743a184fd09b20b5c397875f0ed61d844b488cf1276274c3ad87f30f821f740b9831b032a236407f8b371d561f9473f800710c6009c74b80e6832b1f741db8285032a15c42bd888b143e218a0cac7dd02e60b5c69d839d073e016c21d8b97008206543fb47f38c66195c1ae84770f7f1a441db83b904ca01946268081852602040b0475b8afa33da397c6530ade15c42be857b08f22b5c397831b0eb51cbe3ed87d10faa0fcc21a872f0ef5136626c87fe8eb70c0c74f44d986e21e543a1831503fe23bc26c877512ca1efa26cc1ff062a13643ad87c1111602843f2475b862a1fca26ccd090fb90dc63ca863301ba1d0c0858371110e195c1b188f5124e054c23c84890ede1de43ba887510be25a446789650c9a031421a86910d260edc32985cd09ba0a142b786ff08de182c222842509b10dc643689970c660dc440587fb0cae1d6c64c43718d1a0ecc161831503fe23bc1b8888b1dea1f72436c86d132f1c3442a486d8c661c444058657124e1d6e23c84890ede1dd44b489650d26194c26e85711df91c46165831503fe23bc1b887dd1116162c1818f1281bb212c1bd80dd10210fbe1f989a481bb0dd4412885105961d0c1b6837501ba1e543ad8b2d10da0fbc6178711116e1e9c2be8d66916f1adc524486d859618cc1b6886d011e0d6c21a8c2f0e220b8445987610ca615bc2b8857d08f21f6c3ea88af8e5e3bda388c6b70e2216fc54d8aed110b22dc345486d85960db41ba875b185e1f1c52f886d10ff1adc43f43ef87de1eaa43fc7e110fe2bb454d88b690ff30343f0486d8c66194c3b089d314f11d6e452882487df1adc7418e2b0b7a105c2648e3281bb0dec1ba836d0e8618cc1d983ef09561e543ad886b1052205443782cb0cae03744018ef10cf21dd44b2865314de27a206ec37b0eb620541ba8829059621bc43587950e860fbc255836d0c660c5443686530ec223c406e8a608eb71e543a183ef09560dec319868d0eb6389440f865710fe1fe41ae870d0cf21eb43ba8479091212dc2638965102e204c20b86531ab215c440e487f92fa12ac1bd836d058a1224409887f06c20d8c5e087e30f5a131c5fa487f8cae18cc33c8c650eea1f8c4b28e370ca51d6e31987950e860fbc255837506da1d6c443882f0cae21fc403835d0cf21dd423c848912ca21d442f865315f6031421a856f0fb23524442872f132d21fe1ba882f05960db418a81ff11de214c78987d88eb70dd43ad88248f7b0dd41b682c3062a07fc4778dee8eb71e543a183ef06da21fc3de88550c660b2c61784ab0eb61dd44b286530ae215f452f84790fb61c343ea8d59177121fe3ca874307de12ac1b686331ac6194c3b088f110fe21543adca6111b20d743ad487f8e8618cc1b687951ac6194c3b088f11c5a369c18a81ff06c623bc3f9c7f310a51d0e319868d0766007443f879887df0fbc428472f818a13b41f9872f1a5a10320ffc31511de07fa1f7c37b06da0ecc3ca874307de20b46ff88d91cb2362454d82cb02e603fc6678b3715ed0fbe3a183ef0f2a22bc4254a6f859630bc73348af86f60db453787f912fa207c63287e30e1a1eb40b980ff115e19ac3368b3494df29bc42a8375104a0db434682cb185e2b743868c770ae215f43ed87c50f4e279c0b98e2b1e421bfc20b862500922a8c09380f909f531de386836d059630bc31986530ec2274c3f48a9b19ee1e9c0b980ff1c562cd620b804918ee04ac1ed8b348e1b195c49384b1011e1c3256ec6570c6638c452f88bd124d29be1ba836d10aa18cc32b85a708ee22fc3fd8a5f12c70b2c61747438f2a38b43a1836106c6258c18a80dc92c70dec4b147439c5a195c1f7879506f60dd41b686330e8620a440a82c510da22fc2d38a6e90db15c47338f1310d91d0e32b837b0c66)) (q (ReplayFast.packedGroup 6 0x8dc37f84e509da06dc20b89fb0f0616ac5e8860b0e0607442e685588607195c31982bb0eae1cc2127c48908f2093a16dc30315f6258c1444293804e252a147c2a7036a16ec2c8843500662bf430589a5136209fc2af892303ea17a41fc8873000a0b4407f841511860d0c37f84ed020d0a2623c844e816b0dec1ba836d0f2a01443a184790912093c4068827016a20aa127c24f10262bec42d424f92c6204211bc2d1096e105c33581d7846e0cea0dbc59109ba1394276868f082e27ec2e685ab0c1504ee1d987a31ba225041b1836106961e1c3c58bdf0f21037632b87790f0a2a742438690817314cc54e40958c661d7c3b58969119e1efa040c3210b2a3812028c0511095014e1908ed680a3214404a80dd0e861a343ca805300a202e4040813b03ae1adc0db824f068a0a242648a4a851302043a1805101721a3404a80dd0f2a014c09d81d70d6e06dc12783450a221ea43d787610b7e0a9c57689d30e5e18c40d983bb07e234a2127c6b70f562dd43f041b79712224c670413b8766090c1ac83470d6e04ec0db8b9110f906de19089b91396383c3d788a90e4104ee3d3824f0f95020605c80510276037404a80530f2a18cc3a184fd036e020432985110af622dc1dd40818c661d7c3b588dd12d2233c1db83b900ca020416d861716d61b420ebc6b70f8a2dd43d341b78172014409d80dd012a014c3ca86330e8613f435b81b70262194c288856f0ae215ec23c8173099222dc430851d0a46216c27284ed087610c4324805b03c2355420b41b78c6613f43d38131116e1db432941318c661d7c3b588dd12d2233c1dc82db196102e602880dd012a014c3ca874301720d6c1af8a850cc604c444987e10912200421a8d0482632a043e240b980a204ec06e809500a61e543198743026206dc329856f0ae215ec23c80b9128a10d40198a15081a1fd41f987ee81731f6c3e880b90fa906de3af876b02c323744b488cf051104c6028813b01ba025402987950e861f3c2448131036e10d42ca8033081a075c0b08727116611e413081a30399098640483f31009058621a86b702c1075e2ca84350066103435b868d064233fc1f981d708f23adc41541b78c66075c0db88010576023c6ce8bf311a2055438286c508f2237439483ad05e506de19081b683af18cc32d86ee836f141441380a51c8904c635b86330ae2194c3b588cf076e0ee41428153109210d42ca813082c30edc1dc828502a604c64d084b5175d02e621a86b70c9235641f98a6b08d2103420b8d2d0b7a177430340518276037404a80530f2a1d0c0db885500a20d841a5835d017215c42bd869b02621f1c3e287db0f961e9c4f38c0502e603fc5dc8c7482630d741b089c502c21eac3f08dff101212dc26389e7082d02e6028835d06960d8431986530ebe25a45b784dd0262122434d80b90ffe0586019859506423b5c50987a8826318cc329876111e2274c3af88e306ba0d2c1b08489017204c42ca80330aae27ac0e8819b0442087c19082a70fc104c640083211c0502e63e384490f95014642a863309fa195c0e986530a2215c42bd817300a21c94393896904d622cc4788b6f1b6a298426e84ab089a1bfc468869a80a318cc0e984790ca615c432b83b70772019414780810f0a1c64098805104c2058405c86dd0dc904c603282930dfa1c0437586e903ae058409882f0810301943488c4d04ca0202147c3b7077201943198a05050e1dbc46e89691ac1074e32b86330ebe1dac4b488cf16de1a443f283b6836f074c2b785710af606dc147834906c60d6c41987dd11162dfc405428f87de13f41db83b902b6055414786330cae06541de876f04ca303a0dbc3ef06be06dc23b828e87df1c9c4788195051f1f74445886308f200cc1f78878836f0d7c27e828f076e0ee4142828702aa0ef43ee888b10c6202c21a803306422694111822519aa157c0db8b52877b18cc0ca84790ede25a436c8b6e85eb0d6c40542898c660edc1dc815b02aa331c37d41d38c66136209dc0951021014e3ca86330e8613f42be86530ebe1dac46e8969119e1be414480530276074c3d987e90d6e2dd20e9c57d0c66067c1458201077a081c0e982db163d04ee319857d0ca61dac46787ad0d6e132460687e3051631741db8aeb1019014e3a18795051219bc319857d0ca61d7c4b4876113a61dac46788e311ba31c464b8811184615fc34886950c2e0bd4179813b03a6014c3a685a90a6915fe2bf86330afa194c3af88dd0ed6233c64b876113a6185c17981d30ba21d4c3608155188e0ef22bfc5cd0c6615f4329875f09121dac4678c7112d21a4c26e86b7128a10d4290851902a612d41de82850bcd0a262bf881110aa18cc2be86530ebe238c4b488dd184613f43b588cf05122e4c5ae8b6f06961374244869b10a635bc3dac47910991a6e3da8801104e1fac4308173014203fc75589e7000e011449f812a851318cc14483b905b62fa22bfc6330afa1366329876111e221540cac657124d02564288795032a18cc06e87430d1a13643af876b0ec225a4467893b13a602543ad857f0c621a6c1ac83bb086a22dc3d38d050f511a6e3ef869b07751f7e1db84fd03460a1c16c8135152518c62bd86b70c622dd43d9472f95da297444246318a76068c3f4457f86b6122434d884887771adc3da8b750fd507360478630812b) (q (ReplayFast.packedGroup 6 0x15663e18dbe8a672d0c47f86f68a2306a410e4505834639ca27fc3b911be1d2a26cc5d70b45120e1b187b2889b128c090444980b629946d443ef91e619f21ddc2bf07750ef615d82bd10190eae0a083aa87772b646698c22875f16e42c78606875b298c427437f941e170c512437d857620420d8c2eb03620b9a1a1ce4d0fe50cae2d0841686071f04263888085eb247430642f385863c4c42942db8cb23162152c66910ad0a3e0e182ea849f0a2c3e741ff8912218a0fec66b1bed074e0948125009201046a641b786c60bd20b0c48306c2299a09ac88d11b216442dd81b5054e096c5ed8131884633b2029c13102c218cc02984ad0ca5014e3a1805100a61adc75781b702c204d43b588cf18e21fa20dbc1c70e86014402986b70b6e1f5a0caccfd0a8d058602980510e861f3c35b85b71532232209ac131155a014c3a186b700a216dc741413180a601443a186b7025b163c678405380a6215205ac91d0fd1014e596865700a618cc0288743086a163c09680b508f204c40ca876f0ef21dd44b488cf12ca2dbc34883b709ba1734142860b0b761f143f78d4918261fd2098c7430c661e5405a8479025a01442c784350cae014c27e813102c206dc0ff82ef03a6194c2888d49026a093c0fe8b6f0d2213742e68c13184a1fd20fec2ef0f0a1dfc467871911e20edc54e81fd0b4a39245368d511061093e4048261051e2b6a09ac7ef026a20120ffc0510b1e1e540ff87e30f5a04d43fc41ff83fe1ffa0dbc0510f2a014c2c7812d026205843a180b508f2305c21a84fd1b16093c17781d3036e2b6c1f9828f9aa229ac20681e71a5905863d387c70f8a04d60508c6e82631d0c3198795016a04b40288c1700a613f409a8303051e04c47588a6082631d0c3ca847900a2163c0b085111a9205cc098882b101a0a94418428f8e861e5405a805300a2305c0968135060611e4426824f8e861e5405a812d00a2305c2c7843500a6058428881b7115e354411bc0ff0fc5058632b86330e8613f464941358c6613f43d387c502e611e43ea86130f960af40988a610ede1de438d8969119e2a545b783b704be04d2098c6330956113437f8b4f09ba3a4438240b5825a01442c780530f2a1d0c1bd8131046e02d40ca84790eea25940b087e30f921fe41b98d49103908de1ba897d0f7a1fea098c70d016b0dec1ba836d025a1e543a1805100a611e405a882506f6305c2c7884d026214440db864907e611a475a82a507b23792098c1310ebd06de2888d491966349a098c8e312d20dec1b68657109a04c43f186130f5904c631982cb018a19344a7830f03a2357442940b58f9202d43e5412d8c66014c3ca8743025a11e40db81310f9d06de32b84fd0c66065447a81550ede1de40ad8969119e2dbc34883b704ca1b62098cb8f0e4a1c9c394896911e225945b78a610a22137425581730dfd04b61ba882506f601442c787430f2a014c23c812d026206543ba896502c21f2440b8d49103a149432483f31ab2136c234841682c31c443e388051a920a94404413186f61e5402887b106da1e543a18051182e163c32b8053059602d40ff87ab100a0a9465980c50c9a2024003830f158a14a40c485a50a8d04b6029812d032a023c3bc893b05c206743e7412d86f6204423c837d06fe0db402880530f2a1d0c27e82cb016a06743da80c50c9a04b445988f10dce0b82096c19d05161c9c3798d25163e231205ac2cb182e163c3d387d5018a1934659830f000e14a40c485470b7216ac60a8416812b2b6c429405390aa2cb402980b50c6601442c887950a621d0c27e83fb086a00cc0db8479012a04b40988161064202040dc8e630fdd05862c887e10ff606d415382bf043e03740e8871905e504c623c865703ee18cc3b187310ca6237436f8c0704d607446a9412d8cae18cc40687e3054e020406e87f9119e1c7c15e83b7077204bc54a8ac900ca097c36840958e861e5402880b508f216440198cd507b2269460b865700a607dc34683b3025a1ed41f98131012a06543b781610ef102560fb87950e8613f466c80950a22184c3f041318cae18cc3b18ca30e62194c28889690dbe2dbc65e84dd1d7504b601989a50b2233541ec81b7182e1f8c40b85bb036a0a9c14783f3043e09f443981f5075e095407f80550095014e42a80b50c6601442c881f70f2a14c409682370912014c409882706060afc40089a309fe0c84495873d1249014e3a184fd016a18cc3ca812d049e0c0c01989a508f20d0c27e86330262144432980530ff6098415f82db0f0a1dfc4678d03076d0b6e32b863316de1a442e7855111c204d2127c811046f1e540288743165a06de18d8591182e00cc6458a2b13f6001c11180bd1cb504b6028859103ee1e54298874305b6122411b87430c6602d427e81b708f20d0c3a184fd0f2a01442c882db049e0c0c19587b5182e1a341d981310a2205cc6598b59000e0b442948d83075e04b42768cb10dfe1c9c25588c0849f1d0c3ca80510b220b6c40841b78e861e54028859105b612240fb8531036e08de40983031002268c19082c512560ba20dbc74309fa02d43ca863300a211e432b8033134a093c3da83f3060606dc11b8343832a23d40aa876f0ef2056c4b488cf16de0edc14386d8846f04c428841b78b2200cc66a83d9182e10d4195817300a632cc5ac8809000e) (ReplayFast.packedGroup 6 0x26f24fbc0b11ba9278e18f8c4885bf2ccc16f48e9922a077c57a89e2914f2a6c453413f854623a209ec13f027a27da5acc64907e6346a5a9c5951b492d1e11985b304b12cd632b86350ae220c2598c2c306260ba2597c58f13e12cae32b88be834f069c0ee858b1aad2c9616381a7063a0ba258fc59315c92c6e15f8750962305ec7304afd84e23b4a57dc17b12892be615c894495ef0d9c2b88b3095e30d9c2d381a30ae21dda3dfc1e3062e0ac45a386cd0f7d273e20f841b081d22561ee8895139e06a40dd83f9000e10fc04b845a95db0d9c2d388fa95d70c8c5b44adf8c86176c35048d78a4a18ba16fc8d705bd2b760fc845a95b71a6c04e840095472a8c56bc16915612b4e18f8c72851f0fcc3de40a5814a0a3a564c5b712a108ee18a82c304750abe2ed869e80e7197c29585d50b4501a619181db15e20abc1c986cd148224540348073172d2b1e296864b059a18ba562c02b07ee330255fc2bd069e0b62556c663128d2a961c7833c95472a5c6bd83cc95372f9c3df4885872e221254bc31918890f1619183c513aa2a4e060830484d30d6446783bf033a09a2183c1e912562b4c1834a818152296253cc3691b0d29be1e78271027e2afa535c2a90f5e05a45934a67936e001a17cc005045e03fc17c4a63887e19243174a5d834615e2430c27103d91eb618f82ec846f203411b87ac90a7177c1cc86a48a9f153c43047f58a9e1fd23f0c7e110a51f6e3ed88528f7f1efc429469b8d36214a3b6c54f0ed91c36386885286ff0dfc4294a519bc2214a328c65110a507ce2a781f2949730c44294a499bae214a3a0c74110a5291e67788528803100442941a5834a214a0c7c18f10a5206640c88529457153c74c4a278a9e36120c8c54f032128965b1885285f70bec4294a1f9a9e214a47bc8f710a5285e736885292bf257c4294a159dde214a507cd4110a5240e4818852941b3c244294a079e3e214a4f4ca2510a5279e775885293a32cbc42947358a9e1cd245cc8b910a527166d888529363279c42949a59c3e214a4d1caa310a526866cc885286e70dcc42949979796214a4c1cd5110a525ce6ac885292c7355442949519622214a4a7cd5f10a52516662885292833294429493f9882214a498cc9110a524ae64788529243153c4904217842e214a491caa510a52476503885283cf079c42941eb83d6214a0f0c1e110a5157e2af88528ab7156c42941dd83ba214a0f4c1e910a50fce1f988528bbb177442945e18bc2214a2eac5d510a514b6296885283c7078c42945618ac2214a321c64310a5192632488528b17162c42945878b0e214a2c6c58d10a5192e32588528b0b161442945898b12214a439c54f10e507be2a781ee83eb153c0fa456d8ada214a2b3c56710a515962b288528ad315a442945638ac6214a2edc5db10a515762ae88528a5714ac42945258a4a214a1fcc54f07f117a62a785e883e3153c0f843f78a9e0fda453c8a710a5160e2c188528c9f153c32748fb857624340d18e3a91eb16ac30348f38562164430848ef87a20f3c1518326822f045c19c48e18d661a8a46fc2bb1193009451348c5863239ea461c5a711ae2ccc48948c1919e09a41df48b786320f2c1428b270182039c5958304915f0e2c165833a9043193441048a980660c8c11242a987aa0f3c154838e86a30af41a882d891270f3c44583d4911b03e4779488b856a0e3a444c3230f5d02e6012875f0172194a442c31705621acc5e68647158e24547218dc29103009c6dd451183b6144243fc089014e0b844de86c50a8a1dd46f848778d56282a39bc737082d1cce32d898289c31ccc270426b8c7219641c188310afa09ac3b78a0490db25441764861858622943318db706763c446018de890bb0f541e7839513a920d64f1891501cd20c62d388be903b2c9450248098b4e14d23fac3150586001405e8c2b06111fce0228d4a8fcf112c029c48d00a5171e2e38c7884d31be446783b70402081c0998269163d1f962be819f11061c9c4e986fc8fc722ec33e47e18b12175430447df899a0f5c69c47db8a4a2be2015c03306361934062802a88d30094222846b08d213c400e47c189462c6a3dfc58b10ba1d023dec447017e11c23d8c3971bd51d163a28cac8f5f0f541e6817b071d1eae6c98d948f5305ec1ea47458b4e1d120e9c0fd02522f1c0e943bd877a0b623d3c66519191e2e44a8593126a27423c3c0250c6e20123c1c8c70ca51db643a87d510ee394440b4763870628d23a9c65b190d1d4632c875685fb0d9c17e474d86da15aa3a5c43f1b8d1d0e21c860e8e7b19ac31747319a5e117a05cc7050ede02e416c46e3858e18ba1c3c19d057607543718aca826f0e1c19781370d251cbe35c8da08e2305741af83be89b315c4523438589b2105a133c385065a099c348470d8c863b42381c4411c26136c64f4701882210542e546ff8b2223ea37ec5a70a6d1bde6fd80ec8ddf21043f3819f0f991bae3d186e9890221e2373c791090220aa372c7890dbf12043ea46dd8f261b66240883c8da315f465a416182c221143f3835510451b0616183131bf91a6e4aa8aa48d2b04fc066463183721644112461382fa245400e45e785860c4418345d394ca1aa22e8c7510ba50a1e1bb82871a3d16fe2dc86108b530b3c52845a18b2a06d41ee8bda8aff0dbc5af88f312d9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105c3e2c4410966225a3dcc3dd1d8e280c20f47a5891a07dc3dc8d490f491ee64388e6715511e96240849101a21d64554857d1df21cbc43a47598f4a21ec397c43f0c920fcc235858918051bd6161864b0c5d19fe2ea88f489bf060415a83d0855f190c15744d18c9210fc5e8442d81522882211c6871be6233220fc4bf068f12cc20b412994b224cc37b40f79aca1c9a03ec4e7082d008620f89e5163a198432f86630c4601f420b80f7004206bc0d481ad025220ec26d8b94825321f4029880310521f4c3ac87ec81ef197c3308b1d00fa105c610841f033627943318623002607041f381c30a8a15bc07b863310fa194c029876b100639e441440f7907612242428839098a10b4215402180fa20dc32f8661163a01f420b8007083e066c4f286630c36188c397812903ee03dc2bb8347037e108c41487ed05163174392872911ba1bd426d8dc9040e216440a80210fea1e52211c63300a6123460487951a923a6c61543478cbe198458e807d082e001c397866313ca107c09480f703ee18cc32a86250c461fec40181c51a920dd4029848d09b61d7c683879507ee23744b484d100922cdc0958dc90d2605cc3fc84df160504a609488030f721f1a094c1b9037e1f2c3e987c5068e014a07bc65f0cc2105c55d858319e219fc20f81bf163a07dc610893f13ca197433086630c3618943118583129e1adc211899f00a61234604879518c23a6c0948a2515d203dc1fa84f912ad2aee610865f0cc2105c49f89e5122f1fdc401472f8e5e00742c18cf08fdf014c425472f963a0b5c319865f0cc2105c610841f0336279433186230e5e1fbc1a28aa100a622cc3e9876115a6194c2ba88588fdf20a43e587b980a606d443e472f85ae07dc0e2801d1096014c48b84d1181901f6330865f082e27946108aa300fa39921e3c8b305bb1d846a4407d963a2aec31d807d0cc60b742bb830b9856194a16ecabb00fa07dc20f861b0c4e0c2c062872f18422a8c58e8abb0c7601f420f819b0cc2198c30d86270aee194c3b5893b08fa20ac15e834d157e0b743f787b901120f1a185c319061638841c98b868e5f1cbc3ff43c789a2377402483c69577198432f8417184224fc55189e51576267a615cf1b0ebd2f3623c8804970f06240f74b0396062012589c4310a4500160008005038901f603e8a4c95a70f646f3407d80fa308455189e50c462b4c2c8854507b2267a569cc2115771214551407d98422a8c4f2807c95471aec5e649ab83021b32397c41f035e070c61089e50cc2197c35c868b000e105c4db8e650989170e4db8c72883f1cbc20f43c7825204ac57483c6883f2794330865f0c46107c20b883b0b86152c1ec8b94883f279420f8b1d0cc2197c33186230b6e151c4258053170e21f46d08abb0c06318a3b1cc850f29107e3b18a4d0c46170c2a5841f13552a5e0298b94951732143cc4763963a279452685c30c46152c2a383d9083e15bc58986330cc6189454b868b15a62a2c329875f08f22a8c411883d18e60c543b1880e95471234029879501423024301825a9517293431185c30a96107c1ec868b13ca21642478a8a952f189c17240b3821602ca4f2c65f119a2792253caa3152d1286274851a893f127c25044a5894a129c3174c25894e042260bc4370302148260ac3f30809304e0dc8502982313b402d8d2d086e1032528ca51181f19241f9897313323b72602c3df0c3e110c22080071dba17545244c03886a13941f989731d652fd60bf80ea97e710d4054831f02fe03ac291814d09662ac45d74be9892e127c22b49d7887e275a5f3c431097e1462521c43b14852f7e2c2852514e12f461f9846a80ef147403b8518979b13143454bcb8982146421a85b70bde333430f869e978f10d43084bc181b6116427c84c08817103461b840a977313ac34f4b9795562e4e260868697231464291814303022e3602d8ab10bba183a5c4c17f0a4528d631f8a34918706744614b7f87663252418c657106111de1b3847684cf196c13341378cb604da2acc4110ab123a619188e8914f0c8c4534aa386322a8a575c59515d504f60a0813c96230c8c58847538c7e1d4a399c63f0e65217618b885c875f10bc1d7450586b21412429c6b310a5184e02b8612909f16445c646bf89823b5200ec6b9003913f627e86be830b13f40c2418789fa061a26bc4fd09ad134e27e84d2887b13f421e44f989fa13e227bc4fd09ed13d627e84f489ab13f426a45218a42213a28ec51d109d146628c884e8a47148c427417d82fa213a0c0c181109d059e0b3884e82d705ac427416d82da213a272c4e5109d12de25b884e896b12d442745178a2e213a259c4b3109d05fe0bf884e8a27144c42745158a2a213a21dc43b109d143e287884e886f10dc4274435886a213a286c50d109d1426284884e89db13b442744ef89de213a274c4e9109d139e273884e89d713ac427450b8a16213a218c431109d12fe25f884e898f131c42744c5898a213a216c42d109d1ac6358884e8987130c427417382e6213a0bbc177109d1326264884e8983130442746b78d6e213a356c6ad109d1ad635a884e82f305e4427401d8d561adc00e4b758b6229c25b5c5c3127d222635c82b111112da632483f30ad12bae1588aea96c7163c54d8a70803b009400e8ee10f292cce248879495eb18d426c4a9b87ba) (ReplayFast.packedGroup 6 0x213432680c50636064c4a588ed03be078c07789dd00b60a740a783f70ef503be016817d01dd064e42681350c9a031418d8d93174e05f417f89dc826b213432680c506362c043168135129611bc6c984ed02fa31fa09ac84d018a281c18d830503a204d431a853e826b2a4442680c5140e2b1418d8b010c56252c58f8540821b35b450640878ed624ec467875f0e363aa4043810d169d03660298866810f196c1ba8c68809f01a418d856f0aea15c441c885f01b2021c4ec87eb009e001c0dd888104420acc4fd880101820d6407680a70326006442c81db0a9a12144328ca10bfe13a45d48d9a809f15d42b8885f063615bc04389d90fd601a441c800118260b3c05e880106b204d442c81db10ca28446e189fb01da024c24286b102fa013a09ac5750ae2217c05e856f010e0c6c4d6408781b201a441c831b004e00b40038c13059e02f44008dc310ca021c0cd81b504161fac182835906da076c04b899d01e6051c02d839d104e0af432d832f0ee22a82043c02d004e036400382cf1b862194609880100d220e40fb808703b604d400e8da0810f02f4167802d0636025c4ce8087169231fc30e81010fe9021e016831b010e051c51d821c83b7014c42c4087817a0b3c013831b13f608446e981470c3e380404b808681b30c6c16681db0352294c288826f13f60a9c0608305073e330c11e4069841a00cc1e280c501b20a4c21b818d03520864034861f0a02217423c84890e91217665a8858886f0a4c10683c5017a0034003420d85260c6c485820d018a1934587843713de376a106c20d090a242c18d88a713aa05fc442885d191a1af427d84970d9a10ec291490b8526077c48581db017a376c588490b83be245418d80ee872f0e5c42b420d863608344858915152632f400380bd01dd32f6106890b0526005c5884a9385260c6c0c48a4113aa229e1ca8a92841b1654149820d1092229c65e8cc5002e10dc0628cb4998b0a4c106831b000e06344768cb4997b0c6c5878cb588fe219a453c8a707ee330450bc84911d311fc426485d82fe323435e8c030d9920d60bf80f0886f0c6c41a43c585260c6c105802d0d9a0c120c9c61d03250a7601980ee85270a4c42e829d11d10a4e149847f078a077c50b8b11017a076c00380a7078a077c5888a1701b2030402d80bd114e0a4c23083f903b611e442c80070032101c23e8436942f0a4c1e281df162224540ed831b01de364c0198cb5000e025c50b4cb588fe0a4e65a83c503be2c4448a81db0526229c18d874901de35b405e80c500b60fe442d8007014e00644338407090a10da3a4c31b006600b43a4885a996b0f140ef891505260c6c65a80ef005a1d244264cb5878a077c58881db017a031400380a719692c4648a831b16222a7c07543c586360f14474821b005a1b341e54cb58912219a50bc47910b10c36016830c8327064c7004301892e13da149c31b0526285c10d88e9060203ba50bc29313aa05a46b648a7942e229a659c9611a2532c60be816b00b51d9e3b38cf698db12342258b1d004201421d6c48d08960144029853106b231b434243ab8c8a0eb434f80770a3a2ea4532828107551abe334809319be29941d183a502de1aba0eec52d03ba2da25dfcbbf024932be21a85228d7f198c35f4ca7898224ca652cb11071d325e21a8606992b0c8c15883ca853b0a7448a4011824a00440934c93931a1e4c18e8788963f06ec58f4c918a4a151a647c7211065323635e817f07a51bb618b82b10dda1af41e646ed8d7a1bb2637c5a718dd013e21d802d00f61844214804e991710c41f54c8989ca105a245c2c90915321e1b48d7298ef24540784c759132001a637c1a30eed2d360128b4c98cb10d40b985228abf157c3054bb38b2627c23a4c64d0d9a2ecc3a4486d92e2272c455886c98c71af46574ba58b2a10d42074613974a031430989dc946f078451b4c618b16078c4b1422183720c840018027110208ec110829f03e9304e1908c1298b31304341417782ee016a4dcc31f1223271c4dc89108833151420c8606827b0c4463d8dad027a2ac2626c4e7055d20c63198830988f05b42768520988b09cc1378e170f4d31062ca82b1175d30de28e841b0a411bb6366818110b9138677184e10dd930c61fa8562985f19241f9899896130d8c5844c238c662dba610c16d0302016a60ccb191c1930560d189ec84d72cd41354c118b4e15e2604cc090e7d303621a840c9813238c6114c03887614825e8c05708792f1e0bc83d096bf22f45af4bad8b2a2f1a5c6c9fb0c1d235646a8e7285530aa41e68181071d2e1e24088668d7f1afc3434b37896a131420b4b038a4a17546618a030b5619ac2d189b1000a062c0fc499f86c20d741b1834b133d2b4e33f852315772eb429049e588da12824cfc805183220aa236c0c5012a0fcc23681eb182123d601786cd16012336054831f01d521f632c874490f702a418f850101e23c5459e44a18b1210d44b9864907e6305404a8983081a0f640f384171a5a26640b584a08947128c27c4871886a16241f987a5182a148c20689951b1d1e9635e818102da2e323acc491091a12043d2875910e232144338aa91a9215bc32483f3086a25cc60a83d9082e1114272846a8eb31e942408493092203446a48759155215bc41dc7ed10911fd66618e4e8fdb14941ee84db1406)) (q (ReplayFast.packedGroup 6 0x2a0c3f449b394421fa22e5ca130fd1010602087e8845b08b43f4422984521fa2156c2ad0fd10a6e14d87e885330a643f4423384661fa2118c2310fd116d62da87e88b6716cc3f445c18486172a126c24d0fd1011602287e8845f08bc3f442a385461fa20e4c2430391071612181c4809b090c02642b784860ada12cc2590fd1095612a87e884af095c3f4404980921fa211fc243047d094e12987e884b7096c3f445af8b5e1fa21bcc5c10fd106ce0d987e8835706ac3f441bd837a1fa20e0c1c10fd10a9e15387e886ef046c56c837706f217424aec64517711f8e3f18652925f28e43f4471d93661fa2115c22b0fd11c5e21f892e84a309443f4471387e619242c681dd051e2acc0034707901e1a6609a87cc8d2702240518d8911bd19ee35e84dd09da1c1c349432d815210fc22d817f063e23344ae80bf035e07e2146c5770c720a3432942bf863e31242168a66851b18e434c4247851a1742122c3550cb20afc0ea8ad90e261c5c38e88f10d8e0cb433d8247048a080220dc41b082d1b5e32c86d698eb05fc631c31f189f318c3f44c1d886a163c3084a9b8c52340454d4b3d8fd2386417a45c78b8e1fa24f1c31f0152255459e49b7863e26dc4f18c7487b70f6c74a40d381a6080a08dc5770c72046a2e4c2c71c690cfe0e885668557172435c82ab067e382a5d4c961059e18ba5b4c6cd07992d76272851c969b10d42c487a484bf097c37d4b4b83723c32504ca09134d10662dc8418886710cc3f44ae58d6213ac35249d78b12265a0dfc1bf0fd1259e0e1858515c9226644c87e8920b313c3f448a980422e822ddc5bb0fd121962608688903310e4017840e8e3318d460e470d886a2d321d5c4eb0755035e4eb8a590862035c28d461b8b222d2a0dac593036a22a20fdc17f087e21ea080c57d020221420d6c4bf082d04060ea8b690ade04040d6884b08fa1fb20d6c47916d104060ea852503a215bc3868ba916d211842c081fb07ea21942b3856908fa17342ee85d50c42187c30d8b5d10721af46108719100220643f482ab0b7634fc3088c9113d23c6421d81ad0f86016c00384b309d2040425448198cae18e44f689670eb11e1615583d08eb30aec1b38b810956147238cc86508fa177429285cd16ba20e461086bd0cae18e448287190d221d4c1b6882707a20cec2f88a6d08e51c66432847d0a4a17345ae88390f0a1e0438c89650eb21e5c23c8819063e212c41380a9143a02dc5fa4b5d8cae18e41bd86910f0a233c5ae8b8f16e12ea60ea8b6908c216042b781d11752218c1fa85670baa11f435b87ba860712dc1814c1f886a1e945c484970a412ea60ea856f16d211f43f6897988f2212a04ac5250c9202544b1886300422b244a7801b0f760074400848b12f11eee4a787bb183d20662ee8915063e2ea42f688928f771eec40c4c698afa21425b4c57d10a21604424856f03aa14940e88b69109930f615a860a971310d45c44c0d8cae169c33d4bdb8d7a1e94308851f09d22ac25d4ca6d136e27a40fc8c90974f258c2ea864907ea159a5cbc1ad0fd11c266fa8ead08822ed21a8c70906a12dc64008b67920a1fa25acc52d000d1d4601287508c83190467349b3804226ca5a8c1b50fd107d652081f48607105c2628302969f10d43588518969b32c42904807900e15ec4004669857e0e0c54a45d38cd2174a5a4cbdb0fd120660108818962330f43f44b0f8cd20e44350498993123162580c2ab0fd109de1d1833a84e709cc350423988e608e413b856494131d844e98a088aab1f543c48cc10fa503be3e7881101de1e52136c26d0aa92a4e3238645102d05de0b38176949b32c4291497b886a322a498c48b12b11f7e782843c81db03ac6fc80ec842314b40f4864b1262084220ec41d1092212c3ef8a93149a25ea56fc76115512a4e35c8836911f189432f86611dba11723cfc4910f3d1f7e425888f0fbe1b743ef888f11362a4a20ec41d10951afe32f8de2885311fc402441d891e20dc08586bb02f2187435f86250cbe198420b84cf0d1610745b884290a3e026c3e0812683af19ac16881d6958b00843424aa1888610fc0674a11887e2d6406d8a1095271aec5cb4a6f863e02a40178c7694770f7c058845a942319243954a0d887e192451e4a0797ce0d1c28c437786ee351a4f7c0a908bd2766054832117c90c161908033060926b62468050847b132411e490b96ce027c51748eb83aa35244758b4c8947052425148ed88ba2dc475382ea910b14a4168862e90a7007460f47eb82f60ad403d470795621c1a3bdc4350a411dc601088d68e7b1af41e7873d07991d2653783cc8e7b05b455847318d7a2eb2395c43f07391a561668d708c3b1aec5c9453f8d66214c610851e819b03346cf805916a114ce1ee843f1d8e116c25580890a65144626087311a3911960f4852d0b122da20eec58d03b910de3588ade873b0fcc48e839d12710f16295873c873b053427c432f89721192182c59304490bfe35e8c2107a50a76316861f088610fc34a8308828b051425442938a56168a0efc59503bd08f6356868684330a9c5a9421187ea15b2106c56f0aee1c32105cca7098207e422f406f862a0b0c03741e38e560ee20efc0331819076e028885683271ef40034135909a0c6c09a88ed03c62b146cb80ee826b04d442680c506360bfc72f40ef826a) (ReplayFast.packedGroup 6 0x5cc3158171022e093c16287ff013e009c0dd8449082e2c7c6418621127e16441fb8dc108d211d2224c0470f390a5e0b98541022e2284454816f02c60a5a127c24f0d5e05bc0b18739052f112414b48d9939a105a224c6270c421aac2244739849e045c3138b39082e12f45d046af82e220da127c171106e058c0a982c50572093c357804514311abe46c87ff0f9e26bc48945f9902a1f4c1bd8738849f0a5c0b1817302de045c6418153058a0b2c31085df0ba61abc08f84970bf2105c266824e8d5f0a5c16582c502e6054c168862d14ba1abc689824e94bb188414b816f1906177c2e9816302e6045c0a9809f058a0b2c20b84f7008e29642fc824f91b2093a2fcc22b04850a5e08b809f0c5a034442b8e1d00a1045e0b78c8302e6058c0b88153013e0b1416586270c4218ac20a823518ca168c14b8a5d136232845718aff04fa09c408b85f9106e236416282cb136210543108b2b09fa174c27b8a59049f2f8c12784851ccd2f8e0128c6a849f093c4fe4b2b882618b431080d117c6183c42b843d1a0201422fcc5a50ade17e45f188570c6620dc46c81e31656332a57fc2c50c4e188431585650ade17f42fc828308920db442b8633106e23640f14ae38c4218ac0f0858b0ac906ce02281b28f4f29943d34a5d990608d4313862b18ca16b42d14541890a107214bcc8302de1884571885714ca1e9c3558c83046a05bc571885714ca045c04f817302c610543108c650ba613dc52c86270c56168c1628540836706cc14b45418b4a10542d78ca10a82221c52e880a8a831ffc578854095c7320c11a86270c5631942d1841502e605c40688aff194201445714aff882a058c0b9868d09f2320c11a86270c5631942d1817102a60b14165862d0c4234041fb89390b5a169420a85af19422bfc46c8d170ff2297440d4d1788fa348c43c4c658bb2320a626c5e50ba502be05787b2923324643d9432d8fa211fc24987d50f120cb40fd4c15817a03b23d8c43f1be9171e1ee87c50b8d0f6e202840d07b6363a309c2c30f6219343094b779562323257bc6b10a4123d662688568e0f132463246998d32215a205c0330b2a25cc32483f308d2102a34cc53108960b7e4d68836821b068c2988857089626b400e810d0f662ddc42286570b4e328c16f880f0afa11e434c410d803a14c442b844b135a23d45bb84fd108a2ff43e6817315ee28143bc893b182a203c383831b08fe20e4019810c91eb0074012857d0ca61dac3b0893b11e235e442a461391ea184a688c1730f65342656780ea9a0f0a8c1ea4d05895612bc22f8d0381461eca659ccb30f6533fe2da841696bb12d45ae4a018346169c46a49d187c227423c5c3dd14021e2a0ecc1a903b1235e32488d699fb130c3d94a9f996203c4075802d153d1c7600e871c99ef07941148a5285bf0da4258808f05bd0dde31c8376954306c419489bc807300e402a8aa099172d34657417982f21eca155cc8b055532fe5828cbe99e320940d08abe99df0ecc191898d0f8d33b61ab89f88cd330843c24227844e19a2673c5950e85224e35e88930e7927fe1638d7093c70f7405489ff13c529be02b8a6e997b110465e4c598d5a3162653c5bb12a1269665389a512a5338621f891c836b0a8c0da48d783ba0a3c0034447888e235a66fc2a71759337635e8b8899b31af421a83d5188e2ac266ac28119612bee51c82cb15f50aae62b8685137e212c636865f0cc220dc155841697a32f4430545c7972e171a667c07b0d992d260588c910c562c52547c2c9013a2c524dec0b1013a2264003495f86c22a3a49fc5dd03c2257a2dfc4310b7d1ee65588bc68b7310d42c783dd1d9e1f143dc8a03082e0fe42dc893e867f173419f4893871e0604449488b8b762d242a28e11002e26f23d7cccf11161eba669c379082d333e1e78ad70f5d30d609a88168d5f03f435780ff186a001a666c7a3091a21ba0fac1f5044508c629782310b45330e2c88cc28033115400c8d16989706fc625854a998f1d5465a845c998b02c40de8d7e997b18944fb82f912c132d64d982eb037a2582210c421084a115a4dbc8db0a051fa64db87e8857f0afc3f442ab85561fa230dc61b0fd106d60da87e88f0b1e143f442439cba1fa211cc2430471033612180cc843308643f4442388461fa2653cf0b0fd10bd617a87e88d5f1abc3f4498f931e1fa2154c2a90fd1324678c87e8885b10b43f44c8b9d7e1fa25a3cb470fd129ae53587e8989331243f449f793ee1fa217cc2f90fd104fe09f87e8800b090c0024a7b94f61fa20d2c1a50fd126964d287e8936326c43f44b7f96fe1fa21b9c3730fd127164e287e8941f283c3f448ef91de1fa23f9c7f30fd122de45b87e88e03090c38048db8486236a0e9c1d30fd131fe72b87e88dff1bfc3f4416184860582377c2430ddd06c60d887e8852f0a5c3f4484f909e1fa22d0c5a10fd107f60fe87e8810302043f44c779d821fa24e6c9cd0fd1286650c87e896832d043f448d98486236261acd110fd1309e61a87e8929b25343f44bfd84863b0a481c9030fd103fe07f87e897f73a043f44b15962a1fa25fbce190fd11df63be87e88207090c0814bb99ab61fa25b6c24319b92af655e87e8964f090c6134ad997ee1fa2541cbfd0fd1299e59387e894732fec3f4433386661fa2239c24308e528865b687e89427))) (q (q (ReplayFast.packedGroup 6 0x25742468795091211e442d87070f660734382870b11ba234c011869f0d4a007c3a68a92804710d435b895d09ce00f40118416807b1adc2de84c50c1a2c4c5b282731581008e21a86b70b5a083c4f3858f13d621d200fc2af0d3e07545494011886a0d64225805310ae1ac43ee828b033a00443d981cd0d8a1ca423c887909d61c3429085df02a60ed45724011886a05cc57b84eb1a69002616982d1000e007c004841d090a007c00484c918b62b0a004c243013e002431682d10d020b14247862d1a0206cc4004009803e002408b809f058a004401e8023046a0c02011c6270c420024011809f022e004401e82c5003e23841804079903e046c3ee4023813e045c0048011007a007c1628301019e008c03c40cf86460b1403cc7ff10ae027c08b8009002200f400f8243057201e4437848502160c0a03cc4ab06ce00fc5c0819d0fa500f63168bef107d008e04f8d908023027c08b82430012007c0118857058a215400885a5007a264448b865705960b1414b8243022e027c1b38a9d0ef224ec1b382b9117e0b642b780f1004e150453f403d8022169404f81170486002400f802310ae2154067807905960b1415c874f06ce0bf454e877912760b640cd86bd064a330c420401190aa033c03c803d013e045c1218009003e008c42b82c50c4e0ae431585a3066e00440908013002a152c07086bd0ff9038617e803f10d5033e03c803d058a027c08b82430012007c0118857082a104c31382b90c56134c09283370b4616ac067880b10de043444340cf890a200c17e886a80f3027c08b801f082a104c41b823507a201e42698bbe80f3045c00f809f106e08d41e880cf0542045c04f823507a200242908079079e0c8c3ee82c510160b2c40f82d110c2104c310862b0eba016c19b859d0c0a1c340a88963032a218c05b82f7110d033e16582c50486002400f809f022e008c42b8837046a0f3c19180cf100620543e9819d0eb1033e04f8117003e20dc11a83d10542045c00f8009058a147401f870d0fed011e55883d0807b027c08b801f106e08d41658117003e20dc2e68811192a175408d87ce80470b44313862108ea1a8c35484730bca20dc20a84130d6a1d742698e28803f002408b809f05a218b4313862101a2007c340802300a2033a011c01f007a12dc263841705960b1412180230ffe18b416886810012045c04f86270c420ae402380cf90ae11d435886a2808f0ecc5fe80530bf206ec661403d8c5a0b4400f86810012045c04f862b01a22fbc09580470026005420b803d0b56152a01ec62d17de04ac0238417007a188402888570bae174a011c62d05a2007c3408117013e189c068890b10d2132411e8417187e076a00fc117013e007c01184cf0eaa00540954023822e007c485809f10d2105c16280d10046215c02886bf003a1ffa011c117003e242c04f8869082e11d4355863e803f365c16282430ffe027c24781b28013090c08b809f05a20b14165862d057218ac00f83b300461ffc0678d010d02038400a80090eaa12ac13a40e18c5a0b4406786811a02027c08b8023058a090c3ff82b9025612ac0708275891e1ce443141b38c5a34043ce886281c318b455b4009813e0022067c2cb058a007c1d9824300461ffc04f8117019e11d45fe86271022038442581b3110e068c55a8571090a10da0d9ca0110a10386165824300460b1400f83b30ffe033c4088bfd022e027c31580090c4e18ac0958121092e0cdc65080e107ce0e12070c62b0a9615140cd856f156900260048013002a03c42a485910649033e01182cb058a007c12187ff022e0b4431682b90c56215c1d98bfd019e027c34084a30242005422d40cf813e034402880530bf206ec2c880270892330c2a48417002a1132011c01f0766045c04f82c50596189c31580d1121621a420b802301e20c942d689470d0a1aac42b80510b222de2011c1171216027c4348417001e008c004812b024226ec26484a30366016a00fc117013e20dc2338235003e049407c86bd0f71007e04f8117106e033c23386af096e142428587a709f6038400f423586620e3a070cab111260f44070838f007a1faa00fc4b7098e105c26484ab05960b1442b82970c5a090c08b809f0c4e188431580e908e2295c00f802907ee0e3c02d8bc7046a09d413882850b4615942d2856f10ae194c3b587610df223c469e880b1a2a1f723d3c09f029a1e9c4dd40cf88ce20dc08b809f05a60b2c310847509d613bc35a80cf178e2c3c13a8a5700b5119e24284668f4f0024074474f858a1ffa233c2c50c5a119c4018d010ee5119e121841d05960b4c04f8117106e1abc16886270c421d3c2338023001204844dd84a31b56016a3a7c62d10de34043a7446790221884315848f01d202dc0a680cf08ce1e743e9885911d616242b48cab13ad1e7631682b91a0233ac55b84ab0e73224442f46af86463642340c4c31a2518fe3138bd50d091506315800d177911d653283318662373a180c7fd1cde211214bc0250c7e1fe2127c1ff10dd06ce2098057066e127431386210c56179462687a70366168c18086811ca6134a121c045013e045c0958121093a0cdc4dd82428367015c626850b0f4d045e641824f03660a5c1278c8302e2045c23a885105960b143ff8bfd0346150440f8571156915061628af10ffd11d62ee8ae2822f) (ReplayFast.packedGroup 6 0x11fc40943458c3e343213bca9b0f1509d609a8a4708c20fd20e9c097182905de0bb87b281ff139c42b401f892212344258275003d032632680c909da11ba00fc851092212d41d9801f10a9037646780dc814721d440d882f087e193476f40518996263a004c35906b61ecc50d800918e6133c4848663155a01444e68cfe80a303fc69581d28013286c1ad87b306b20344004804102de028c07f866313b6131420985b5142625345568abd000e014404f8857068a09da262c35b0f6600240b783590082286c05189db0cc623621a2cd970991028e0b7804100aa034426288a11442049c04980a3184a1f046cb890500a2215c356851c80130d140048824898b197c2da89471b2e01f21aec6ad10ad00260688a1b06b61ecc1ac800906ba29ec2da8a65155a215c38e805086bb0d6c3d98a1b0cc60d641ae80fd11b10d761ad87b30012286c331835901fe03441ae8ef3068228b4532822b10ae1c7402d805101763b24262430986220b0c2f38749061115460d1836713da23fc60645418826156229fc5830a4e17542b24277801209dc510805b14ca2232275c6350aee0a2c4fe44e190e60952134c28b04d109de115827689bf1dac3bc8ecb0ca50a4e119829289b31ac442b42758902090c42687c507ba163c21f8a0304ea105a262c7f3000d12f615e8750896b12442468481096a090a25dc0250cae1d5c05c44b5804a212c426872f086a2bc42b884d90ca606843af87610f9e238c4e982a70b2a154c243c4870a6912b62758856819f0ac435e80ce89472c9400344758d7a137a238c7df0c0d119e3168cb488cb11646758cb488c711042598458889f38ac3d9412b82561eca226c31f0f5d112615083cd088f177413e8566888b1af44384125824a1eca21bc4e50a41107618886bd18f626ac39e44079cfa1eca1f1c5b319210ed624f80c686631af44f485dd0baa30843e184b317b610ec02d84e90a39098657e8bd11da5063e74985a28037006c2b785810aee31a4198883704c20ed4431818f0d72253c2db87bb07c617543ef867e876b0f744a7885484c315bc2bb8c69066209843f684ac84c3098425643ad994e25441b3893685bf02fc076426183ee15bc42b801b0aee31a4198883715b60f74501852509b6271453885a51246066c32b8417088209841b386770ef22bcc6fa42619246149416f82ef08fa0984402864914490b7e248892307ba14944e284db1406105c22083ad0f1a1e3c0d782de875b110449189e3112e34043fc849b038a192c34a433180360cc441b43ab811e12c41cec3691c8d0e1635e8c8a84c311f413043319b2e0cc219bc43918790cc62568c690aee15bc29286bd086a2d3426d8ad2860710d45a686bd07e627942068523006a30bc65d42fb8d7a10d433f852509b6307c20b42f7897a1eca16fc9530dea126c22e42678596368a0c7c581027701f4431401b803631a423e85770b0215bc41d8978820312ac261848314c1006e42b857d0aee16041d9801b04ce04041bd80d90c9204ec0b9885f087e2474268872f073a02dc26e8c2f05e2243c38a882f0f02308c4438a11031e1c5a09dc8570aee149400d826701b219242c0856f03ee04ec42483f3144a248a09dc5770b0207dc425848d0f2a212424284a081b315f42bb85810ade216c43a813b109603644cf8879041f121403e413b8a4a285453889c510f21694518401b8036213204ac4bb0f65014e1ee8702803715dc325857d0b020ecc2b780530cde04ec0108095129e2b240c4801b03f2252c223413b8c96215c0b9885f087e083c48e84d108ca1cac4a080c9178224b4197405390ae15dc2be85810766014c0b9885f087e268c3cf872e80a7215c2bb856f03ee014c21f84ad07e6268c00540538aee14942c0856f1096014c246813b055e218c1ae836116e10abe32583f3051e268c2228ca11495099e42b857d0aee16042b781f71026205c40d864907e614944c182fb144a207c4f8884b00a60d2c1b08363046d003e053831914ee03c44a2800f167504de50e8e49026e099c3a9873308c61544270428986ce2eea13ac4bf157109ce1c18a348487124c424423f99fa2962116c22d0b4508f645c85dd03d608fc141407d841e01f46394235821a1e5203ec6b700fa12d400f820f02fe2e245ae828910b9083e03e86610c3a007a0edc481102d007e35b807d0cc22e4c00f41cd935a212a086c0d1021901f635b8aaf00fa130434541b392ea24f203ec07d003f007c2db86b71589065616f884a803f007c42b81730d32212a0b9c841135a21aa08bc5710aee1f6203ec07d0d6e16b467c40cf82fe2e7203ecaaf1546105a011ccef1919007e00f81170b7a01f40b980cf0d6e14fc521802282e7007c59b4117803e2cdc43b410d950e2e1a067c65d0d6e033c62c810d098a10c45b28b13022e32c463941178bbe09cc306410d803e105c06784b510ed033e2de801f019e01f459b8b4e819f16f400f807d003e197435b8bcb109211fc2448b370756219a011c6a50bde282a00fc5d70b5a197462c884b08f21adc32e895d089e1adc32e895d089610d401185ad041e279c306856f0b1e16541fc8c450faa033c2778ac105ea2ac402d8b27107a01c447c8523080e00643b680f1003e0c5440240cf8d4a00f64ef852080472cdc5a784350cba139c01e8416803f1adc63683ad10ae)) (q (ReplayFast.packedGroup 6 0x12ac03e87b304fe17742ef87b9022e2f8403c47b98f4e08723d9ccb10bde165c2f684251575140e1128b530a06009c73a8928805b0a042f481f5005a1e4a3d7c14f0a411e9e0dc85c11db11e7e0bc83d48f3b02a46e685011a411e4e1cd839900b51e2e0e68b948f03165421a86bd131500660198be500322e923b6c58b0c861a7c3508509029e2e323aecc21189d1d6625b84168eab13643a9c5bd11ea105a23ac4d908e900de3078225087600da33fc2430f29157635e85208a6f1af41cb83d305fe1434296c5df0d49135623c813488eb18a434f443d88fe2122213c6bd094d103e23c882110790f6e2be8536841305fc39e83d50542082455843418c520e5c35142e5886a162420742e382961cf435e884b02f20f5415882a115621d94104c14f0e1a02843f882ec8297109c425405580ae01541d8847482831af4573834100aa10ec0c0849d09f6148208ec47f102d042e307820905ca125c24c810b086a145421d83d1071e09f41d881ed029614b42378c308217042c17284990c1e047421e805703c207b208ec0df09aa183c3048e9302820f44171811d0e0214942e4867f193a001a0a0c27d02820f6a171c37301be135424c83d1079a2e7c08f825105c606f43178eb90aba2702085c2e50932025425981e103da015c02c827d07a20f3418f810a85cb082417281ed00ae09f406f860f0ea60f441e68515063e10f438a889a8ea7134c32fc51507a10b9630780df0a5a0b1c0c4856305ca10d41fa8a6308932cb442542e589ae246426942098bb61aac2248bdd15620824430839b058e1a9427784f305ca0c7c44d4449889216f63328647082d11262ed86ab0c86037c350869f07360e6424b8ab11da607b4202884b178a134c0bc84ad07aa109e18f8764880b0b1c0f083fd88a60baa0a6c3fd065d05160a681448283212c18f842681bf1d3406f83f302810f6e21c860113e6016a06fc0df0c9205063a9875500f9037e20286610ea61ae434382f709320f6c0a081e101be01f435c84a71cc9037e3a686b90ea6162403e81ed10c2015c02c8449088e0f4408580df123a1d520f0c52d17ad05061ed87530e9a07840a0803100b5050615886b900fa16f40a083d5064639922dec6b900fa246c73243db880a1ae433086850ea61d3409685890ace17bc1ed44058d720d0c3a686b90b12197c20b842f0b7a2a6420287530e9a01f41f98755890a372a38acce10e2a13423a9c6b9137d16de35c85370b4a1f5c412437f80fa00843dd85b70b060dfc2ea84708e9f0ac43a747518912212a3a7c32302e20f523a6c849091e01f23a1c5890e851d2600f87fe833308bc0cc82f88e7319142568948824f010409345858b12325a005c793048612342408585109620f41f9800a8e67340c52c40ad815a25820a3c3a3074207b2083c233082a07f419d8147020d026e04d80ad000d1cc604a89c28e570e84350471d9a0633f422f42f9845e0be407e83408e2b053427c470781f607f2014c029013e03c21cfc52b0bc21a7c2b684ad07e901ee020807a8333188c0cc4151873e03e40a841678a3a01dc0b3805a8e07131c20b437193f60dc237fc5af05e91ad62d784168d1b177c3504185886a32bc2ca8519028603fc4fd8b571db9042e0858184830f042c0c344d78216135a0c1c10b0305135608584d48097042c02541078216041a082c10b0209048609087b2824f049c3d9416782ce1eca264c4c90f65131e26387b2896f12dc3d9416382c61eca0b2c1650f65010602087b2823f047c3d94045808a1eca08cc1190f65027e04f87b2815b02b43d940ab81561eca08ec11d0f6505d60ba87b282df05bc3d9417182e21eca049c0930f65026e04d87b2813302643d940a181421eca024c0490f65133626687b281fb03f43d940f981f21eca08ac1150f6503ee07d87b289fb1a3427e43b18d1a0ec2327c68d0c9d13e634684f889eb1a3427a45e98d1a17a227dc68d09f51a7e34f88568d471a8c42b46a18d42215a352c6a510ad13be27788568d671ad442b45e18bc2215a2f2c5e510ad0e8e1d18856874b0e9442b439b8736215a1ccc39910ad0e9e1d3885687530ea442b44f189e2215a279c4f310ad0e461c888568bbf177c42b45d78bae215a2edc5db10ad1a7634e885687430e8442b46ab8d66215a333c6ab10ad190e32188568ccb199c42b46478cca215a322c64510ad18a632388568a5f00241bd8ad1180d0c1e166830684d3007c13443b5859e0ed2135c35504d5099600488d483e714bc0f941d38002074a029c62900a5091e13282468943160c58142af855e1282360c367118518566e68614888b1cbc22246bf8042262235bc31b153d184e18a86128d6315f43e746af972e31da110c591044111b62c2846c8d5b195c34846a986ce31ba34cc58d180913fe00484fe8d2b002455a468b8cda239a149c66b05250ace1598ce68d032e5c67b42f985a20be233fc52512cd013e0278920860b06e4182420d85621cc200dc20d003519762c1867e8c7f162c51b461d8a4e2dd230dc2a70dfd17e60048e728bcf25846d743e38a4e0f8a2e9c2c5197916ce2dd861a8b530c64453455981621b02273c64b18c10a3e324828e80e716b403944cf8c9a16a2104c20915f9131603e88448987164c5a544b597fe33241a344838956130c241867c86b7187c2848cd086b3) (q (ReplayFast.packedGroup 6 0x12b43228938834f165c2cd85a509061dd44b281a7036618d46f68652836713643b686430faa12b434f41a78b2e166c26c863708fe194c3e88ded0ed9051e314872a80e310d416285890c86183c350856504e2051c15b800300e20b941f884510789052e35e850d0a5a30820a0c5ab1769034e35e843500f2034c2c7860f1562277c3d740d380f21e04065841d022e12ac2d280790f0205043e7803506da212c03e80d318ea1d741cc8be1091a1e8a069c8930d7a00d403c87810196109403e8701178a08240a580d282830db403c8781078205041c887cf063e0c4435e8035109610d4065807d034e034c21b8d34834f1af421a8311019610940a585af1575052e2558811048a20920a0c31f062200d403c8781086a032c35e85a5095601f40a581fb086e07c201ac0790f02032c35e84250b4a12ac03e84b319fa16e401a856f0bfa0504188831f0366069c28684ad03f60f441b681f197c2034e2d287a3110e2fdc40f819f0ae6075439f874711ba1be406982f0834f16e43c084350d7a01f42908c210782105c2d286a503f616bc2ce828303e2075c4e481a683f72f843ee41b380f2032c01a8141062217f425987810d7a10940fd850d18420f0435284170b3616642ce828303e206cc163818907f907ee03c80cb006a050418f83110bfa15bc2dc84b30f0210d435e852103f613ec1e8836d07221b9467e84b3084a12ac03e86b5139207fa0fdc6bd029e0f420d3cd7503f500d63c084350d7a183c1508ab11842311c1fc8bf90069050644985b919fa01e43c0843501961af4255807d0ade17f40a08c4f0a420f4c4e487cf06da053c0d385370f2612b453781ff8dd607fc40d8ce50e8907fe12286e6834f12cc0d3843f09f505062dc8cfd096601e43c080cb084a14340bf8c2103021ad42fe856f1126169403e85c11392166c2cc859d03fe1e4c3668d75110e1f74419881f028215ca0ffc8930d7a01f414186a503a21f3c6ba87a3110e20cc2b984810e7e21e446e843f03da392440f41fb910e20cc40f8383077507b61618b7c8367193c37181f0834f00dc51d84b300f21e04065850d19b20fe427d803500b2053c2fe82fe8283386c6e4403781961af42d2807d006e0c7c63a844d019e1f3c1048a2b13920504259884b1aea07fa0a0c037063e1af406782090f9e032c21284ab00fa2f140a08ca110c607ec0a4c47f10f100de06580790b4a12ac03e8bcf109605241ab832d006e37b45f041498366050651585a517c100de35e831d056216440dc8631130e00da065c6bd084a01f400d884b0282032c2fe8149082a2f143cf831f0215052600d884b0282032c2c1807d084a170463a810a8283006c35e8079084a01f421a85890c1e2c040a084450e022f1417141418b1201e400d884b0a4a265c17d87648197032c18f801b0ec5042e6428b9881971af403c80cb0c1e1e9455887af0e79032e35e86010a2a0f5200dc07900360b2404e80cb063a1e0430a40cb8a06006c164809d0b5e16ac46d82ea8037140c2ce85af0b3616ac06586210c3e1924321810b003615bc2c4814102fe21ea0a0c14100fa33f44e485a51aea06ca085c31d034e001c0588dfc8037032c32186490c42084428185990b5e16ac35e807900fa042c2b383f5086a2d34307852115622fcc0a781491c2a006c3ee87c90fb209ac3e5401b80fa33f44e485a50dd6006c6ba41e78b4a35d2085c2110d7a01e42b0810b10c207b430784470cbd042e2b086490a0616ac00181e7184200d430f887b127900d625986bd086a32ec29080350819032e10885030b32166c2d584b30d7a01e421280cb04fa15941cf8435169a1e04290810b1976000c0f0845105ca00d65f98034873f1af41fa843f03c2001c0588f170a02042c18e8a7482172184085427d8196140c2d7859b0b5633f435e85a500fa15bc2c4855b07ea0e7c0fd81b306d635d20d9ca890f45032e10885030b3619444d085fd0b12162c06581ed1da61012065c05904fa09fc06581b284ff0c7c64642118a0616642cd807906220b0c32586f514c6114c228844304220ba4003800d00260b9441a83f512fe19440f585fd0bf6308466782fe80f3165c20f884b04fe01e418f8311076617342f5848d1926046c3c745eb8bde165c2f685eb084a1e9455d435780fa215203cc27f0b2e1734212807d0f720c54190834706ae211420b8079096e176c3acc1cd0fde0d7c2dd43578b2e10943ac87b90bda1e9c13f85ef0b2e10942d2807d178a125c24d849d06ae1f146ba87ef0aee26323d3c5ef0b2e17b421287ba86af17bc2f6835706c6208c4f08cd50a4117c62f785970bda10942d284ab06c619f43bc88cf0eca2aec32281531e1e1a8a13fc27f0f71140e212834684ff165c212827f081f0d1c425427f884a165c2f785ed04fe05fc55d427f884a165c3ac844b084a165c03e827f0b82140c2f785ed178a125c24c85f10f8a112c3ef836b0fce103c40745f18bde165c2f685cd084a01f42f887a70f7717743dd47df908a1f5e1af87ee8f4f0bbc03c811b06d61f9c3e645f1884a17bc2cb85ed0f89140e2f885970bd601f43d3850284ff09fc20e827f05861ee459088370b761ee42f785970bda10940e687c58bbe1eee6588aba8f73165c21287b884ff165c212827f0f73105c3d9c4b318e509fe2dd85f10b2e17ac2e684250b4a) (ReplayFast.packedGroup 6 0x1cda0e3c36d038e229433f40fd8152124c3ca40cd86ea0db40e680af01fa3a1c3ca80cd049b124c41340cd815e0b0c1758e870496198c6db833b195203ec126818b108e23b45b6861f087e033418740fd84960db44be8db7195203f455742e586f62154408837506da0c4c16187410a9e209206cc85501b201f40e6849100ea1e5206cc0d910a90b8e617871481b303643ca849100f9045e394896519b6214206cc11701b20b8c0e680a901b618cc74387c910360a2c2be86530ed6233c3888c5d0496203422f8ca90b5a3b7208bc0d9039a02a406d84c113de0d146758a4f1dba3a1c17581170366206a06cc0d900f9045e2888aab10ca0bac2cb81890ada0ffc2b240d986f60b8c0e680a901b618cc23e80d915021c54125811702ba0d7c0f140d986f6073431987d501b2194c3b58aaf119e31c4577824b195220aa171c1cd0152036c4d98e87198a119428880070996092c16482eb03360b8c3ec8af508fa0a3c3ea42e3882e16d4171837b08fa0b946338349051a1c94039871b044d0b9620b81cd07660b9457a8875105e02fc05d8ad9186613e4704894885cb0a3c4d8882a85c7206c57a828f08fa205a13ec1b318a108fe057823e84e302bc67e8464849f0fb409542459396254a0d9c19b15e903860008d32819707343f780091222202a051c0370a42183424b84fb0d3901c601b86090a26182a01bc07d10aa00ae01e85a50956195c33a877512ca2aa40158037109215ec4284037884a01c464f402b806e33f401e85a50956195c33a877512ca2aa43bc88cf0ede25a403884250b72032c0708571022e105c420859b0b320d8c2e7802b0f2a056458684811a46028a015c3630b720fec22580d103be0fe4230802b092a206c39686d31a4503862dc85a50cae19d43ba896515521cbc07081b3082e210441e85af09ce120440787950aa205043ff41b38e5e16e42d284170b5e139c0a5879502821ffc0b9c47710a1052e1b181590902348c40b414180660c844ec863f196103862dc8c690d621f62065c0370b7210d401e85a50956195c33a877512ca2aa42b7899b00e21af401a8baf1882297c5808a7f0a7900de01e85a50956195c33a877512ca2aa42b78071084a01f45e2814107661af40bc8037086a2ebc64f8c410a422ac4733811709da11e401f80cb100900de212803d00e2169425586570cea1dd44b28aa902820ecc01b84170b5616bc6f6880701c200fc1be84e71ccd0506425848908f2050441c84170b5607320a0cc9f039a05cc20b883d0ae225ca038c03d0b4a12ac03e84b3096e1d6403886bd0bfe212c4228301150e195c33a848908f21dd441c883d12ca30bc55485710aee05cc18287cc80e312cc0388141109501c63d9803d096612dc3ac849700fa21bc422807102fe1dea0a0c7b300e2125c21a852102fe1c3402c84b7096600f42d284ab00fa195c33a84790eea259455480d3107a0c0461780790aee0dc43e640718f6612dc2598499092e00f40388657091211e442d8957018a204c6518801006e20e4069c3630fdd01c6259807d049d00f603e84d9003600f42ef8071092e126c25984b70e1a034c42585f11999034e26c803d003601c424b84b300fa01e421a80d3060101c65d5803d89b2109401e85bd034d00f600d84d9007a125c24d84b3096e23d4352897900e1034e0a5852080e31694255807d10f2219c038883d007e034c402407180fa21e431a83f911f20d8c0ef8b850fc500f600d843509b210942d284ab00fa050401e8879082e21d42d78071107a0d8433e87790eea233c4cd81b306e21f543588573048906ce26c805909de1a94386836d0f3623e41dc815919f901c6212803d082e16bc0a0887500fa21e400d84d909561e043ea857d0d82201406981b30d4a13bc558403d8282006c21a84d9176a09f4307803d056a2ac43c984ef0d4900f62d7859b0c6e01f42d2803d00e20b8c138888685c715dc31b85a509560ade41b828386c21f8a038c01b086a136430782850b3216bc2cd85a5095601f432185650d4207441b680710afa221c420836107de2e3a038c5af0b4a01f40388887033e2c1a038c1f70b3216bc2cd807d0036136421285a509561f8c1b3836102c201c43fe403d8c6e13642d284ab00fa00f43b687dd0fb21f341b086b10fc500f600d843509b2183c1fc803d03be1f3a01ec43509b20a0c1b884ef007a1a92141c4810f1109f600d85890b2a2ed42d781410b4a1f3c4288271833e15e2135c629074e1a820a5cc210732052a0d9c01b09b2034c0a583d08037006c22584890365006e212801b0b56103a00dc01b109106ce21285bd10b2136423c810b10b6069c2cb85ef0f89006e3a8807d09b21094259801b10c6105c2cd85970292069e25686450d3d006e0d38ef919fa06cc1b5801b048a0fdc0f88b27182221d2122c07d084a17042cb859b09b2169425586430d3e1a84256836d164e21d45e186c3100a1c9c0658b8f1079006e03e8425036617042cb859b034e3be426c84ab04d6190c350836d048a1b046a18727171e11fc41c801b100109ae0fd824588fe217a0fdc19f182106ce25984250d69069e2598bf700fa10942e085970b36069c0fd81b307ee07c441e87d5019e24f2108c1a3178507ee0d381fa83ff11fc3e841fb88c211fc49e8839019e1f420d3c07d084a17040d3885483e3))))) (q (q (q (ReplayFast.packedGroup 6 0x38343af876113a632fc16d882488571d2c5cd435b906e050c03d84d910a215f42ae86530ed624ec2cd842b102218a427f81470746176c65883f90a06175c20f835a8b3733c43ff442b86c615f42ae86530ed624ec48087fe82a702a47434143909612343ca84d902860d5a0a2c0ff0a31050e428884b106e01ec1b184b10afa2cb421a80d5028618d46a487e30ebe16942d388e3196e0bd20a1c4350bb616242c2860f0b4a00ac142897702a632ba035ccaf086a050c0c180ff00d6156c2eb84171dba0de42154077895a1ce421f8be7034e105c33284b3028a147403b8182834f191c2eb81a68ab71bfc2ad44c988ea1a943328647075213222b0c5d709de142437f45118c4a069a06ac0590a2101ee3e7807b10a2166c41b80d50f2a007c246884b19fa01f440580af14b21ba2103c35d17250356145857d033e15846a187270de6257c06a82068b3701ec41b8a87109609c40434599803e1e521adc4d91626148c28e843b09de0d6c1d1805a8adb177c59e44c999a60bd203dc07b10aa2c741ae84c90d0d159e3b089d3101101ee42880d1106e01ec35887cf0ac30d840cf828b11821d1c37e407b80f6212c67e8d1109b232bc05b455d8f0e13fc5f1407b9a22136459684350a46148401b84ef016a0bd42ef8d2d00f6016a2adc433082d154642887ff0a9f15f401287668a6f1d844e9875a828f0a940a3452f854a0b42149c2fd025e0a4c09540e98a3a03a42568c0087470a941d1868c8a5b1aac2c487431c7e0dd200cc01919b9146e01585188a2b337c019802b030a2e92289c4350b1216140158b90821f0a2c1b480250ca627f43b58761127623c4744810f190d0a6e14d80b50a2313bc3864503886a18a415283a1028e1a8c2ef85d709de03fc76e8f0289ff031439c4269804a194c134876a880b0ac42c586b3080913b61ea83cf09cf0e6c533408599fa340c38e80b701e203ac0928403010a1f0428d42f9824a04ac07d841c816f33f468180b685a30b4417c44c18cc235a224ccab10f510c1e1838006892b05fc68488348147028c29144938d560c7c0b883cf07aa0e6c55844838d3a147a23dc6ab0d4a13bc5bb44778a3e00ac3064469895a1a92229c3d10a1e1832228c5cd0236176a21bc4cd009204aa20ec045000d103655280f900b510162ed860f1c7e10ec1ba4309872e18a418443ff962205940ba8a6716d10a661e683cf053230821fec18117450fee6588c0300b50fc600087070e62116c76e8dc4874b174c33c8677095616944978d1c85fb0a941d282fc825f0a941d1812e87df199c15542fd81f20cf2149c04100b50196149883700a20194428429385fa210401285d50ca615bc2bd857d10721f344b9883d08fa01f4149884485fb00940e680510012194c32b856f10a2336c2bd83f105fa2e9c42d88ad0c9210fc40982bb06f628f405c42fd8cde17544b987d507de139c27e881105760bf42d78a0e87e300944288cdb00a2194c230847d07de15ec2b781cd0baa104c1fa8ba70ca20744456861f10263344297828500e10fbe2b785d50f9e0a4e21a84770b5e0a9c30540658ec223c473b85a513a61dac2ea8db505261d6c032882487d3095c129801300950f16319836d16de137428e4151818205421e0c17f0ab90eee21c860c87730e5c31486a0873f11441f4894b08f50e0e2938b9719222ea455e43758c861e4c2de820a867713bc711432d81420bb2187c4d9095a1a942e687190bb50c0625686a285e318b4246884b0e920b2416380071476090a172c5d7082d097e2ed86a0849f158c0d383f4844f0ad435583d28417176c35586a083ff009467888b519b5071e022809f025504be115833a81fb274446b405180a22152032c2bd0cb60dd400488cf12761c7c75483b7025e243454a806504bd0146028874c816f093c38e405180a201f2039cd0301b631fa028c05100e6021e3a4879480e70734028807310a21ffc043815d0c6611f4519843f016e03f440840b7801218cc1bd84ff016e078a07ec009026a268c32680c50ae2078c1b68a26816f15c405b8ce0810f198c1258d030e621022039c05110a2073431983b300e6021c32989a719b611f452f87d50e2a0fcc3248468810f18cc0e6807301fa0dd43b58087119e1edc633843f0496340c22c4117934e336c23e8a1f0fa9021e1ba875f0ed6021c4b4893b0496340c6148d8d14b21f5207ec7fb0f9606845668cda80e701cc06cc47d026901ce039847d01b2340c52c884c81b325f40fb80d10c662a140ae83b91e361c92039c97d03ee034431984cb0972092c20b8a8502ba0ee40f187250ae21c6c389847d00e620ac113881680a321540e68051049602bc5ff8689039a092c4c080cd815e1162028c05101b2215406681c7022e3be431981cd04861e5405484650982057424780fd104d045e319811718e1071e0e6807d0486123c3ca80750fa103f61a481e2819b036406681cd01fa02a433f418b94b601f207ec1cd058a0bac070c0e10a0210fc45581ff0fa9033602880d910aa073431980cd18e21ca44b28cdb10be123c23f80fd0982296443a40cd81b20734066842d0cfd03360e689f701b2174c4a98dc480a3036442a81cd0c660ecc1b6837b05ca03340e388130f9225f440d8663058a36dc19d8cdb0ed6233c07e8e4505d60ca40c5820b02ba220c0de80510466) (ReplayFast.packedGroup 6 0xa9403584ef156203fc256885100c61acc22886a10c3e190c57687ff035a090c08684530b3a0a52031c6b30f26018c1cd8ab1095a1e4c0c0839b0d66028a0d8c04700d61acc0d8823d0d4a177c334423d8d6613bc07f8a6707a23084287856c836301ac359839b0f26018c21d80ff0d3a156a051c243086a028a031cc170485011e42a81b1008e01ac359885100c61e3c11e83090f1908f63c483970c52067c2be85a70d660d9c5e184ab04fe05b46108ab10bbe0e8c13586a50f22191c25682bd151a08f213fc5230a3a10d4077c4ad1279018e3e7806b0362011c428806301de0a640c287f9063e09fc5bb847b09de17dc1e0429986d6067c2be817f0b4e1acc0c28bc309561474256829881df018c0d8806b02fe011c35982a901de0c641e742a990a2067c2be85a706ce1dda14cc81719ba0d62077c0ef0ff1018e023806300d507be06085a903de0b3471041b1808e06c43ca425d82f20f42101c5d7083d06c603586b300c60a6418c881080c70e5c408404790aa1f3c428806300d61acc101825d05520c3c3cc84510d4a13bc07f8ab1008e143c30681b1181232b20d8c6430362082c20b86250841011e03586b30d4a13bc023430f88a211a43b242a990a201ac154845108f60c7c3ff42a986d615f42d382bb0791097603586b307361e4c0c08451156210ec3068245806e148a103c39b156201ea101c0630f2a01ac428819f0afa169c35980ef0a721d1c49d82890ffd018e03188548363190c32385e10d41018e035806303621e2435984511602049c61083990d4a114c07f8bf6824f2c0435983d10736049c3c941b18d6605fc18f84ec80c701ac359820700c61e240bf8b0100f6059c0d886a50a3a175c1a341b180d61acc0b380ff082e191c2b085d70d4232bc6874167897e2c4a03dc17f0d660e6c0d8879280c7081c03586b302ce018c533816d09de0dba031c85100f601ac103857d05de1ffc1b489010e161b1c38288e311ba0aec0d086b30766080c0bf8c21064e0974154830f104a24f403181d51699080e0b3824480c715ac10082030702018a1b7c6a50a3a173425f84b30236178420b4295882e3b7425f8456840f01ac1d982070fa61f1c3c4803f091233743e8420780d6081c14a8b0104890a56359817f18421e642ef84790d4a12b43cd42458d660f42103c06b02cf1acc1cd879314ce06040b341b1887605f425680a282cf1144093407b80d601ec35981b102ce0a620d8c6b30736299c3cf8167863e1e52093c43b08661bfc23b80ff082d01ee03582ef00f605e435983b302ce1f4c3e38789007e1e140bc86b307221e4c1cc812682cf05e4359878502f20bbc359839107361e4c1cc8a6707aa0c9c09384b7098e114421d86ff082d049e020812b024e024c3e08166835b0a945b041858d6605fc18c8397079d05de05486470969018e031829481df028418f849481d3176c289407b80d605e413886b300f60c9c47784e707a901ee67e806b02f21acc68180b70e3a148c092840301d101de18c83fe80d7146c0358b1d040d01ae28d883700f603bc00f806b00ee202c122881e80ef05dc07780d10a36214403d883700d606c426c80770e92090c0d68c11033606120d8c0d10e92136403b80d11db206161b7881082ef03bc28d807b0362090c26c80af19fa32bc2ae80cd08be2ffc52781770bae187c0c28e070d4106c641b874901dd01ae42a883701de214428d807b00d6169c12181ad0ae230e20d6c43509b2176c2c28371006e13bc28c406b81a2090c0d882a709b2140c0d6856100d506c617782f1003e03440d887fe848b0c4c1228b7a819b33f4066435b88421702077c7950a3601ec4288505074e1ffc07784d908c2207c1ad813488c313640d186a9182215ec2ac40ef8a0a0e9c42a851b00f607dc26c85150a1a1184077450d887a30d2282c51b00f60c840548dcd11461164078841f1962145c28686470bca261434f43a7906e146c03d88510b5a1ffc28282bb0e0a136446e88e30a7a0c3c43c835b88fe0d6c1d38862861f18e439c88cb061d14f642885050e16234c0d185a70a7916b642a84d90a3601ec28a8a17095a07c40d38be707ee1d4a0c2c02b030906c605781b08a3731cc425835700f6146c256848909b22124281829f0e19166e68880a117c9146e03d84d90a362cb22acc5db10920e9e21a83a68a3710d406a81df06e20fe42ed417d82fa300a281c4350a362eb2264c7b510950bf617e812f00b50cb676c832106590ea62eb8606874f03541b8436f8ab22cc43148b2912dd0b6e15e86d6830702844c682ec828707dc68880a1131a2f9203dc7cf00f60b6c0c1814309b201f43ca80770dd1060e26c807b106e0b6c42881830fca05643ca418390a201ec41b814305b60dbc31483a90c6a176c1d38182875320dc0a182db10a201ec1b1857d06de1e540ac86290ca6078c3af836d11c6060c2e685530bb5060e16d814300f61a8435285bd09de12fc589843303050dbe2be808706de140c0cf85a70fca30640ac878e86df15f403b8b9b0ca61dac4678795161220441b78824835b10d40d68a06874f0e9c1d4805b0876156c07f84c8835b03fc0d6806a8abb118c20b8edd097e117a281c2c5154113fe0a9881e85b70b6c1ab435b89b201f42eb85df08fe32c4431841f195d0b6e0a1885106b6054c408857d0c72)) (q (ReplayFast.packedGroup 6 0x16602380591521017e451850104490166041805f0062011c428812f030e05a431a86ab089a044c0918629072e184c06d81270d421a9402c866509ed048e40f814d1019044e3558451022616942d381230d4a11f443c864509e213cc3508ab10c8e18342178416822707542b881130ae505a618f8c55163a1a1c58e8c550686125c09c83cf079a1a940b48aa6830f017c3e7414d86a612bc43e4139873612643c9412f892600c2041c851010604a60cf8af4824f177c06d412387361e4c55883ba8227190439f40838062017c04186ab094e00c435587c706ca21443e48aed11f61f742d28b1d0d09036e18c83970c52245411381ef00b5036609c8246810700c402f81710d56036431483970632020a06cc85101b2036c3e381fb1015036e2b881a310222bb43ee81d50c821bc4382873f15aa24041248c0a81b300c43558047137e365a041c3d315620a840f7405f90a200c4019832300d20ac4355859515d62d4c0fa81d10336177c30485a50ae218d44728a688077340c5f24031906e011c548804710a20364089805f0076036c0188595150e212c04186430bb629244a98210810708f442a403190a2011c01d805f0226036406d8d9700660c842ca80a913b2020c6b58129139e27ec0c384d70446015c21c80310e0207d42af40db8b2a0d7c0ae8b1d0cce036c543884b024e15c431a812313fa169414284c10d06182426582e4824f199c58e85950c86176c0978a490d3e0acc4a9814f00b6049c1b88447029a13da091c5710245036e3338595064200cc242884b015227646e680db08b235ac4fd8843030d04f653981f481b3017c01d804710a204f406c8086827b021c01d804710a2044c02f87ff01ea068c3338b1d0bf21a5436285710e5204bc1b6818a822704f402f803b008e214441b811310aa021c0d681b118e6084c11ec5710ace269a109c0af0bb60846093889a83631d8c057848f0f2e204c17883130c2906b62d38639090a212c057848f1092226c21f8a5908b612ac60785710505049e21f89d714a2116a091c8c7134d047e3c7801f0ff1044e01d8851008e017c41b80d906420284242884b1b9a044c548804681b31ffc08f80d90ffe047c50481a30d2a15ec431840b0245047e07a85a70346099206cc0d9103d044e680895b1641017e1f7805e81470b4c383405f808e124442a88370076011c4288d9700be1e542bd8571014503d623e81351021028e23e806790921c4c426405f9b2e1e5424781f70146047c02f87ff1db202a40408e8b1025017e1b1815d09be233c1df896d04c61b2c2578e0d0afe338c3b4873b0df6019c02f8507022611f407a86e109c5047e26f893b06c612bc01286530ec223c453e82d903361d7c47182a7109200cc2ca821f08fa074442685570815028e0d682a7065a1ffc01286530ebe028c338823d1092204418d8126814706b42d2832d0ffe0094329876111e21dac49d8009054e2d0c53e82d90336028c08f81db04b60b4c108411f901a209c18d8218814706b42d2832d0ffe0094329876b127600243b088f114fa0b640cd8b430ebe237468182a710922094019859504b6028c10f811f042506b63ca825f035a12bc1b181b10fc5097e0128782847b009460d421180820bf20edc52f083a096a0d8c6350c6e18e409a8c350e26204a0d6c32d0ffd028e6818ceb014505be2668153812a105a093c0330b2a2d4c6be8d0501ef29040fc403b8f9e011c4288837024e067c01d815d0afa03dc441403b807604f658e86670d0e393434282f719e904be321825e824f0fbc01d411181423a1a051c0a3052500ee01d8491008d00ee01d87ce81e70fcc4cb828f15662d6201dc03b10a902461008cd7076d00ee3ca85510076054c035403b8f2a154441b806b0152214402e803b10a2011c054805d0afa119c216809101de12ac079877512ca352424786531c1a2e6c4098a3b051e001a079c9f9104903be0548464812302a4428804700ba119c2be834b101a38343b089d30122256c680848f104d024605488510afa2cfa02ec57d0b4e0d846a187610856194a01dc2c5054a21442be80a905ae112c02385d3025e03bc1f880bb095e05741b184df00b6233c365805d12da0db44f080f30222044c048803b0d9e1b6a077c42d13ee001a051c16f05f901ae6cb804780fa011c42a40638c8a0c02023c0a3008e01ac35982b101de0bfc6468062821b108466840ef80d6011c05186b30646043461080638bbe018c07786a4821b0c8c18e84050d660ecc3ff827f006e00fc10683f7127a090c0f887988147028c035879303021acc60140a380d61e4c359804707fa01ac25687930302011c1cd89d510a21acc0518323063a0e5c34e879303021e3c3c6840515da049a074c665096611042318d81020a12a2031c5df0f01011e42a87cf0362011c068806b0d66018c0d680e90d4a0d0433286470bbe308413f841b0a4103a602380d1036221440358063035a12b409e84ef15621acc2408243021a20ac21a83550cb203a465687450e8e12ac49d827f069a30843ff85df06220ee4306829d0c8e0d6a074c6b301d104f631488510afa169c03586b3027a0e8c3ff8c2106ce0844255827e835b01ac03186b3035a1a942ef8c210ef6090a0d6c85100d612b45cd81ad03b61acc2288481048620ac2898cad16361cfa0d6c4ad03b6) (q (ReplayFast.packedGroup 6 0x172c10d803704aa21cc2c540b7816e004c3198851019a0fd406b858b0ffe20441bd82bb017223744b48c07067e1ab206bc0130c6621442b886530ebe1ffc408863d1099033600980b70cae214406687ff10220dec15d8a0d017102de1b180b6819b004c31988510ae2194c3af876112d223c408080cd09ba389c5b740cd887e035c4ab40b79a2202da043c01f001a0a9c18d80870b2a00cc10c8d7d01ee2e92043c01f087a04d200fc357002600d4319800d054e1e5433f84350b2a007c41b80cd010e2694138897d06c6037458440cd802618cc32b8851001a15c40668aa904e21d840ac836311e20e944be81e2819b004c428857115521d844e9875f12d218cc08f837b090e1ab200fc795001a01d400f8b410ffd01d641b8035819e00d200cc32302fe006201ac6bd001a0a9c00983570cae18cc33f803b041a1e0428185a5006e16bc2e684dd070a17a434782810efe04fc47887ff06d22a72018c27b0bd1003603a8243001a00c403a81130026214431980cd06d628143ba8965025e212c01a8cdb166a111436f40cd801a00c403a8c8100771af40bc8cfd195d00c603a82430226004c03a88510b4e003401d812f109600c439780cd06d628143bc88cf02521ac441841298db22c241b682f3029503360188589001a04bc425803b00ea034467e80af019a34c4231845f0c3e1a6476e896303123142018c113002621442b8812910a215c4006812f109600ec089807501a208fc01886dc825f123403ac795001a01d435e803b02fe0c7c0978b2d109602a44668acf106904be42881130026003401d812f00ea1af418f820906d628143b7896902fe18cc32b843519ba148425584dd0d1e173428987450f9d04be3ca8075001a00ec18e86bd05621e7c4498069002618cc428811306d6281478d876e80eb214408980130f2a01d435880310f9a350c56f412986d620c203ac03b025204bc03a884a825300ec0948013001a05040ef884b039a0fcc5d84129822621442d38571025200c43778578825321442b8803b064204a4097884b0152373452a412f8026112c3c5412980760c8442881130b4e0034009859b06d6207201ac00d0d7a01f401d8013086a1e0410680350e02165c65785191dba05b468584fa80f30c7444982b10d7a10d45a68781041a1efc1e980790bba147c0a783b0824f02a46e688a2822700341ab4031802621441b08830801b00ec0068485006221441b580131b0e1dd44cd85a7109612443ca80750f9e067c1ed405d8afa3832018c4910076121401880f90f2a049c3ca831f136e004c428847d0226017406f857d1c1a21bc43c875f015210fc540845b181e09cc2808c8e824f00ec242812710de207c1618e9c824f1ae44258cfb1d3a189c1a1411380260144428847d0252324c3c489b700bb0c7c3e987d51d3a02a421f82c715ba0bb2018c03b090a004c02881f71096324c436400d892200ec02e848510a2044c2d380130c66049c097800d00621e242be8b1919b504be093831d16b636e40938b5b063a1e64455817108fa219c05f80ea824f0284057879880bb1214089803b10962ccc05788511d0e01d441b805d0f9d00c60cd819f00620bb2089c4910f2a00ec07c88550d721d3c006405f87e6289201dc7ff00be0d5c3ff803b024e21440d1801314f21de449d89ed0eea25943198657091e044c24888110f2a11f424281351096045e08b87d0824f004c028803b10a2068c319883710aa037c2b886530ed61d8449d89d3157e16da08acca5192900ee01d87fe82270d9c368403b8076017e0b98012807700ec07c81130252214201dc35716660d5c08a812702e2037c3ee847d05620c8c2c58879090a21bc681803b087e017a093c01300a21f3423e883d0816250a08aca0910a103e60098051106d03ce142825c81cf0f4419e80f91561038605784cd07ca331a023c6450cca13c43514013808e12440094031863a1f3a009c03100261e5418f808280b3045419c4013808e124400980590062011c42880e701e61ffc2be80250342194c3b58761127623c407084af190d03863558b0101c103ce3ca87ff10a2039c2be803106322f8c329837d0ec2274c29a88510026039c0d0857d0ca61dac49d82d90ebe19cc3ab40e781ce1e54041803081cf1e5401880db86461f3a035c6430a5617842b2401380d6215402c803118aa2c74211400d863e05c405082e71c8a0bb416381c9001a004c073812b02421274574405980b2214406d80f300621aac09383091021049e2be8d451c19016602c80310227037c42a40db8f9e049c06d805901e6011c0898beb0b1a11f42488e650f3613440ee83f3087e13c468e899509ad044e0798031063a020e355808281b700c40798047022600c407983b3008e02840c18485025e123c06d412f81e600c418e80a102e22f92079c7ff10a201640238127025e15f424286a910de176c2478863092211f42c487a301e621e2097c12700b200c40238851027204bc3544139891e176c3ee8863056214b2097c5db0d5615bc2bd812f0c4616f409c8e3f05621f4209cc5db0b1214b44cb82b1171504be2ed864304160e6c558852d1091049e02c80df0061048e3e980691029044e24883b30f12324c2428799015e25c44558b5a81c30f341ea81750f25016602c8b33008d036e0708858810704e41e68ad7079d) (ReplayFast.packedGroup 6 0x4262a6800c820f14a400641018a4e003207ccb67001903de2dd800c81eb164400640ef83720032070c3d9001903761ee800c81b7164c00640d7801a160c1ee8bdf14061c22066c00d0c9614942c18541138a16ec1fa8c911496252c3288097017a26742528416815712ac6768cfc812b11041334087801a02a4200405d801a017431682c9058e2adc0034085801a02a42928587126a0c840dc8c1312b20ba203fc9b9001901d600680a90a4a161c49a8c130945019e00686430a4a160c2dd85db194e1504130856480bb003432185250b06176c2a085bd0ac6298c31783f508861a6a02cc00d0c8614942c185410ca21d5202bc00d015e2c5454785c9000e0f8c72080e102a5014600686bd0b0616ec58083310c11010600685250b06150432185db0d560dd42de85650ac61a7c02b82b50e863b4c1fa84f10fe9006600685251162298a009c531001b010403a800d10a2006441b884b002603743ff80850f2a01a43e781a103fe2bd457d401380ea00644258837002618cc428800d102202143ca82bf0ffe0aec02887cf00ce15c4329875f1e3622242e240518afa3bec02e40198032004c3198851008201440e6849106c61e546c3848f0eea259402c807f026a336c08b407f9022004c02880410d2e0062039c0690632287c06281d311ee178a020c01900262144020883700a201cc03f87ff0012153c25d87cf057603d203fc0750082212c0398d03002620dc0288657001a3a1c196807f0f9d01ce599801880b311f400c404180ea212c00c804100e62cca020c0751096214442a8059080e1ffc02080870f9e068457a408780b200640348b32808301d4425885500b200640208b3280b3004c32b885100fe1f3c033857101ae2144009865700fe1f3c03385710c661694185807f0f9e01d4425800d00b202143ca8d0302290216248801880ff2044009863310a201d4425857d00ba1d7c3b087571e36274c15d853b0ffe066c0578b5480cf006423e80751096124424780670f290126024800680b305940ba8a67071e016c115805904ad01060068171063201a46818afb18a62c041e583930d9a0e54020812b02420254574810911ee072c5dc4073849600340b88d03025601cc1f681cf08ba189463f40739a06092c447807280eb121400c401f82f6277200cc01f1096004c00f81cd003220da024c1bd01560baa00cc357003205e40068b7f001a00640bc804918c61ffa024c01f18e500d602484168033007c4258a87006a00343f4801880cb173417a404b80fa202a00cc0190ffe21442be80130c66194c3b5893b006a05fc006808f03fe23f451c8810803300d4025806502fe00345bf87c70032201a032c04b006a004c319800d01b6194c3b086bd11e229ac64c8824809700d4009801f039a0034428804b00ca15c42bd813b01be00643ee4065801a00d403a8065011e05fc00986330ca6237c511875f069e066c46e88250f9e0c8c1518a8306da0e3c186856a80eb05fc03483190fba1aec588404b82fe1f1c40589a9009501960bf87c9103e0c8c02540358026065400fc01f001a004c42886330afa019467e86530ec2274c01a80ef010900d604385990ffe004c01a801f0c6621442be86530ec2274c0fb8065015e2c146284065802601d400f88510afa00d4032807f106e02c631986531176040203fc01310a215f4319807f0ca61d844e980858eb61ffa03fc00d01dd019600980750c66214401a801f03ee003466d876113a623c43ad87ff010a0b0c03284ab096612fc0808ced082e208c4d8866b03fa09f403f810680cb02c400f807500261e54319885119b61dac467876113a61d6c3ff857d001a01940438363161a05646ba89fd0b4a0a1449788248163007c00987950c66214466d876b119e1d844e9875b0ffe02c40438b0d0499021e01a8836810b007c01a8075002618cc4288cdb0ec223c40428101106d021600f803503ee0ca4009863310a2336c3b089d30eb61ffc00680f70cfd01d607c8035803e21442be8013001a021c01a817f19fa340c03a808515520c6415f8297185502e61c78784810f021c2138034810f004c1ab801f10a215f40068035057e05fc2258aa90ebe1dac3b0881112d224ec478808716021af40b380b9095600dc2078ced0ff608cc4d881b304a502e635e800d006a05fc00983c50f09021e1b4890080ab08dc0034035803e003400988510afa021c05c867f019a3314554876113a600d423389b308c614d422d8edd0b4a001c02a82c913d6066c1754055801a2c0435e87e0806b004c00680dd021a2c0435e8035086a015425984bf006e183419583e8821b02746628b01006a00dc4978006819b021c3ff40b1801a119405885e70356174c11780cc81ef331444c85e6817302e43ff40dd98a60c444de40d7918e2aa2066c00d08ae04341f682588173003413840b780821b32043c851003e004c2be85371551020604b80bd17e901d65ff82d105f1019666285e680971aec683401f803e1f3a01accc500761af45808caf0bce30840c081ab0452094412983790095007e006801310a20a9c01a8633003e01d42ca8033174a0f5c1ef8087034a001c04b808100ca118c20b4081803e01d400680810ffd021e2b88af50ca6066c3af8c7d043d01d6043801f001a0a9c1ab8075016e02a476c83210f3a049c6e6845907da)))) (q (q (ReplayFast.packedGroup 6 0x1401081f90412192421f8a63034224c40028051002d00ae00280dd0b12084c115832f082d0076104858900be07ea00cc00518ae00844328209000a063c62b8261002f1dcc00e831a801f037c002c005001e00ac00c82d70102190c10485db03ba24ac2b1809507ea07ec00b80d68057003c00286430412176c0ee830901ee0ba449585630b7a0a0c1878115000d003e002800f03ba063200cc00503f201743ff4017802e0712007c00f000a010442a806705ae2ff400c80590c8607e410485db03ba0c242b185650b7a0fd421f8a6303c208e416a8097042a116c2788249082e045c2d1401980ce0b5c152864303f208242ed81dd0032021401540198412158c0fc8277029e292400c83f480cf07e43ff808715210106002804080b307e406e826103f634142d2819b0cfa23fc1de4025804a2fc44f6404183f201041918082801f0014033800f00b10216220868b03ce0684003405983ba0162033c00504e2078c0334075897a2092035c0ff0966147200cce2f14c5003e0fc858903f601ac13e81c10882001c04b8272800b0064007800510a900ae10481dd061208f2002c07505ae02140fc80810c9608240ee8301012a0fd42b48563000a07ac2f785ed00562932042c07505ae021444f809583ba082418480810c9607e4062843f08de06844a5849f0492105c0e281e905ed02160ee82090612192c0fc80dd143e07ec6828225082e066c1a880951aed02060fc827704e901d60fc87ff010e0c5405482c3109226d4474400f8032003c0fc864b03ba033407b82e9018a10fc064827d08de02d438b850b0a121842007c00f003213f40fc80cd01ee078c1514073815206fc745400f90aa006403a808506ce195c31981f90632192c039808102fe003c0d385a5153a35d43b7856f12d20c1a0d3c1f905ae01a40d3407386ce07e40398069039a169454e8d75091e11f43bc856f0faa216c49d80dd1226206457c41cd85ae07e4039806904c20fd4002c1cf000a0732042c01903f201cc066407583f201cc3ff884d056610f200cc81110aa18cc32b8019106e0dec03a87cf010a18643ff408590220dec31981f9010e02a4424858115521d7c3b58f1b119e2e3c0c4407590aa195c0fc80850ffe0aec00485c5123e1c142d285f90336082a00cc8550c6620440fc80750f9e0b8c3af8aa90b02212400c82230ffd0b8e40885c505720aec74e87fe80eb215440881f900ea00643ff41f98f2a2ccc1808242834f08240ee82ff03f2073a08ac64b0412098408a81a707e907e608a892b000a07e211ec23d082d0a8e325820903ba0c241748471022a09f42ea81f9034f0ed40ca418f98ae0a0c1518c5700420b4c344800708aa26ca0c6c30100b3082418484d900b21d540d383f480d70a741048bf7022a065432385e1031e01aa09bc6b502190146171818a8033009415d805106ce0c340cd89ed17021c1436288b30956237438d89690eea1d8418f8aa9109211fc0d98933091e16040038137027e06343e580190fa90c361b381dd0cae08240fd8249061a1de449d884911a2123c044846280a3078c5488050863f38f413041e78cda099a0a0c141021a15bc0f342a98552001a006c39f00190c6e1bf800c8627310c00640fd81fa0032187c3830019002e005800c861b0eb400643098a820032182c6bf00190c0e1f1800c860316e4006405380a6003217fc33100190bee181800c85f3390400642f78a7e003213ac27500190bce17d800c85e323cc00642ed99860032174cca700190b962e4800c85b32d2400642d3951e0032166c96b001909de13b800c858f222c00642bf8b7e003215ac7b100190ace4f1800c855f171c00642a993fe0032151cc4b001907660ec800c85431a0400641c18382003214ecb51001906d60da800c85332a6c0064297962a003214acabd001906fe0df800c852716cc006428f983a0032141cc9100190a06261800c84ff1abc006427d972e003213dc709001909ce6fa800c84e3240c006426b90a60032133c88500190996182800c84c71dc4006426197be003212fc53300190086010800c84af1064006422184420032128c46d001909365d9800c84931fd400642478cba003211fcc13001908f6250800c84770abc0064237968e0032115c61d001908a6440800c844f2254006422594060032111cadb00190296052800c843708ec006421996c6003210bcb2f001904b6096800c84272dac006421196460032105c7db00190826292800c83ff085c00641fd86e600320fdc923001907d64c1800c83df3ab400641e3938a00320eec5830019074e529800c839f254400641cd949600320e5c87f0019072630d800c83870ebc00641bd98f200320ddc84f001906e62d0800c8367317c00641b19e0e00320d7ca6d001906b644e800c8357309c00641a992aa00320d2c3350019068e492800c83432adc006419f9d9a00320cac7c30019062e763800c83132fec0064187994200320c1c77d001906064e3800c82f736f400641759bb200320b9c94f001905a6674800c82cb30fc006415989b600320a9cb170019053e49a800c8027004c4c9414d8b5600320a5c5b1001905062a4800c827f06a400641398376003209ac1c3001904be0d7800c8253163c006412787c2003208fc3e70019045e2a1800c822b151400641138a8e0032086c54b0019) (ReplayFast.packedGroup 6 0x311c3b287d2805f001435e863b0a32148c26e816d1562326c307402b803e002c258884a80532ac4147401f801a0c02007c0dd001d0036519800d10a9003e09482c6801b003c0058d97056610fc0d0800d0632020c32680c51296007a006c005056a025c044843f03420a6411380dd095e00340148d490ec20e7404740298c8a10fc3e3800704be1f2c1528266801b001404b8089095e195c0068d490ec223c4530867519e60dac2d2827d037900363e3800706d2003413e8140802f001431482a50321003e44d88550016003c00b8e6501ba10fc0c582b51476027418981ed0936135c4a98425042206f200bce65001e001421f8a3b056a0274189801709221e3c1468788802f03bc126400f9cca003c00582b50112005c3ff800506d212bc24887891c8e0b7200bc2b501ba0c5c00b80b3056205ea00bc4cf018e0e541cb8be909f1003e732800b001e0ad404487ff000a0da4248878f0f1215dc46f400f81b60ad4044818b001606e415887ff001a1914355800f008e13c41cd8d191291003e04684d6801b29e43bc893b1d4a2042005c00b00fe2154006800b0052003c1d98cdd086a1af409484b7007e005c5588c471799003e66e84350d7a04a40078037075202d2007c00f03ee05e418086bd005e200c462809480530014006800b001e15dc0bc83b3005200ac18c884b0ffe0ccc6a4828514ce1dac2d480c10df21b52015c811001a002c0078021851a0012007c3b30602337421a86bd096e3104734400b801a003c005800500560084146878e80430084640402b801600840158078804333f405781ee801f2154006803b00de1ffc54386bd060200840bc802f0252003a010c00506ce0df41e38912802f0a3c15f8016801f003c16580990042026e04d84168077003401d40818252020201dca87015a00ec3e940ad82f2083421a86bd048901be63980dd19fa0abc22f80ad08ad0036037807f0019020e18c87a0801b01bc242800d016e21ba014c17101990036014800c805f035c0024029805e00a40028083016e035e4018829078e0d3205bc12901ad020e18c808302e228fc1c5800f09ea0f2c0a88ab0805f00140148d490ed624ec09488110512035c401402982e202dc177831902460374681845b1a6e00a407580f10c5a2584060802f1a5a07945db40b782e204a405b87d301af037468181a5044a09ea05bc00502520c8c0198c95056204f2006c00502e20ecc0da80cd10061f4c2bb80d71a9228e43b5876110523ba437c88f1057a23240068089025602dc45b40d7800a06d40b880cd0fa60a3440a40cd81ba340c14c8273086e1cc42218295026d012600c862b020e0122061c0f7025206bc02f80068137188c0ac409987160b2c0eb866b071a211c457840d08e60cda037c48500dd00ae06d802a80df01bc4254051853a036c1bc805080df01bc05781ac80df215406e84910ffe226c0378d0b04be1e440b782b5023238e2047c0050ff20a343e3406f9136026c15a40218716039a00ece8b00de02f40d4400b85860c44010400580160074002884b1b2e2cb412887b4810b202c06987fc80f32f243c4405f824e0704084400f85960e2c227400b801e01f4005403d8d760aaa005c00f001600f2010c181185a0b9a00cc2c901320a5a005c8550042003c002807901a60064425800b091211e441c823b1079002e00280d300150066002800f0032008403c81fd06d6212c2588a610eea259455484890ade017c179884880bf003c002810b00be1d9203cc019000a01e40428837010f0d843f7408583fa006203cc00500f204bc09a85c3000d01e60028c7301421eb2010c8550032003c010800501a6212c23c848900f22a1c41e80fd107101e603c8848804300642c5800f005607f4077858b000a0824010808502c20b140d84085952e212a010c0050042212c3f78143150d00f62ed81dd09b2021421a81c3048e1d5200cc7ff007a21544088369003230ec258808f0d91017e2c4808680bb195c6518b0a807b0014007805d109612343ca8d1100be176c26c8caf007a161202fc1dd01090176002805d00be1ffc0618855019320441b38be305761f3c48985c50e09030e00787ff003221540bc8b7e816b12dc381409586ce20543e982bb033a2e042558cdc810f07d400182fa81031af421a8b0101ee184202fc05f0101021604282090bb6136412b85bc810b190c10485db09b2093a040c0050891019e41687ee80bf007407e8005099101763ff883700b300243f7402b863a054c0b4818100550146070810880830604003402b859205d4003402186c220da00ec00518e50066002884a802f053420b400f800a365a006c4ab007e2d0c4144005800a003c01080170c960064006817280330014007801d002f192c01081f9088212e45638263059e0064003400f800a07e410480170c86003c1ae830500d603fc042816b01d23442007c02b001e227a00ec0210811006605382f8801f005c3218005004207e4104843f0342003c24582a8801f07e40028209002e190c020801d087e06840108a63001e006451780510996105c0a585e10b4601640cb8325000e025c16f40598412162c0ff823880a3342c0b28194808310fc25c84f1010a1ccc49980410e4500760fc8277003900e60d984590dee00e40764017800a005c03e404188de030c08240179466)) (q (ReplayFast.packedGroup 6 0x23243b5861712763a8c17085a50336044a009c00d06022122007c00d00fa0034011801319fa06dc42a80050056003467e80370956003c2bb8463004618d432980b100ae1d7c3b5876109b22374467893b11e20a4464380ab14fa19e40cd8655033e0ddc22d81950202175c2b085a3005a08cc406402b800a003425f8cfd0956003c2bb8463004618d402584170ca602c43af876b0ec213642eb88dd119e23c414880ab14fa0ddc3fd81470ff1004e014800d0602003c0fb8463004624cc0d98bff08be33ac5278007032a004c015802f10aa015e002819d0aee043c134402f8052053400682a104fe08c465885f30bea148a015c00b064a00aa009c00d14b20c04017400f801e003403e400f8f9e002c0028029001a0c0423180f50026003c0cd813f02721ffc5fe896108b2116c2558037000e065402b88490aea016c40f86b7053e1764038405b800a18d4329876b0ec224ec4788a7d1595015e07a8023057617e4459876110aa0014014800d060218d45c0865306a213642eb870f0c1202ec4fd4039845e07440e9402b805224cc52c8038802703d4006846305da09240ca8cb8801f00a4163829d05da0652006c005001e004c006805b004605741af84eb0055003e002802b0046003c02b815d06be13aa007c029001e2a42015c02b0f9d016e0148d030026092c0f78a9080af004c125826b0ffd004e42a8029000a18d400980a900b615dc01186530ebe1dac3b088dd119e23c402b84af02ba0d8c5af8a6114fa220c0af807303120ddc4064057800a18d42bb86530ed6233c3af88e305ae19bc02b8361171e257c0af81570aa6155c13681d50ba21a9c62e82c10b89016e014801300a702a43e78005005208fc110832112b20b32009c0050052002c02980a71a0612bc31a80130aee2a4410c800f0b4a0ada009c0050052123c31a8d03095e029c044801306d61ffc72387610ca615bc4248029014e025c18980dd042e066c0e54053952209cc094805280570014014848f044e2122009c0050052003c1fb80f708fa123c009885b0fa200ac1498192807b0344014403b800a19641368388805b175c3238474805307e46394025809203e2011c00b106d006e0f8801a801700ec03f800a803712b4322851d186e26645e2400b805200b401e8185005200f40168023000a1acc00583f70276006c012804300fa207a021c0050236173423f803f095a1914288846a807f01f443c402580fa1f72011c029007a00b4005802310260474002800b07ee07c45b94023800a008c00d803f001624843e7800505760a241c381d502360674382802511ba03645e9403f807e0e6c533807a807f0014005817f0d660fdc01f804710262c04021805b095a047202dc5df00b6205c23c88150406147202dc33b07f5010e07b86a50c1a03fc2778042808f001408d85cd0d4a03fc2778bf705ea010e21d843100b616f420b8101045900fe00d817f0d66002c3e880f709121f4c0358167082e175c323830304621a9400385611265006e0bf86b301ea0c8c00d8b8280471fe400588010d66008c3e3845108fe201425682070d49008e0bf81f701ea0ac400d8022807b00b4014800b000a0fdc49e81f10ec5006e15886b300161e4c21d82f10c1e006c241402d805200b401d803f009600f435e807d0086109c40f4043800a18d42bb86530ed61be449d819d03aa241c5dd820106da0d94079403d807a215201fc03b005a00a40028577007e1ffc0ce8aa90ed624ec56586bd094e0df201fc0050aee00fc3ff836915521d7c4b48d750b4a05fc03a800516021af431a878501720db421d89f50d5900fe00286570aee18d40218aa90ebe23744b480050d7a2c0401f825d06fa28a4408404383ee1af403b808e807f1af4580825d01ee1af41b683950d9a1a4421d8064805b00b4005843c8077002c33f402d8ffe00a4016803b109a001403e800b07ee00fc1b280cf12421f743e8804309121f4a021c657198210fc02187c8807f05fc35e807d00160ecc06787dd00f21f4c01f80c90a460c64062843b0f5500ee426802d0ffe00ec3e780290dda00141b2802900fa002c02388630f46207c2ba808b11bd011e005805d15160d94005843f000a090c3cb85750cae2fb4021caa905761dac0218760807700a43e781790d7a03d4037800b0ec500b600280290d7a1ffc07b8b01010205fc01687d501ea0a7403483230c12011c1e9402d800a05fc0688b010d7a01f431a800b07ee0ecc01689210fba195c199855506162aa405c875f02fa25a433d402d800a2c0407b800b07ee03d4149829d00d20c8c30482290f7a00ec1e9821d005a001c21f859f17b102060028b0100521af400583f7048624f43cb8789091203d4149829d0f320afc49c82ed191101e667e873280df10fc67e8ebd0a3a32cc2728107027e0922023c2ed005900ee002800b064603d4158829d037603dc10e813109c100be21488008057041c13e81128053002c548401f95c20012006cc57031e0b4c16c83128017002c35c812c8017215400f8005001a0c0401483f9001a002c66e8435025226541e08497178900a60068cdd086a1af462380370051007e015801f046a003435984ad182e1e4c02380630c8e026a015c0050056195c00f800d0016020421a86bd02520dac530876f0eea25a44b2802f006e08341478ab11a92) (q (ReplayFast.packedGroup 6 0x8c039801100061f7400984d908a2001400e802a800b136409484350c0e061c01b814480070034011800700160d7c039803100060014023815502b61d7c3b5876111c6233c478802f18e200ec0074007800200a400880070fba008440f40078046002c003805300a20034002802f1021003600887ce800f000403782c500ae0b94006800701f600d4009803f00662d12006c001058a01bc175819b00460044005803106c2003400984d9002a194c3b587cf051600f200ac069000201bc17282c500ae002c2b78043000e10d4657810301f6131c5d7812100da0132008c00100b603bc07a82ed00ba0c4c027811300c60a042ff8013053e27ec20b84e900c9002e022800b01ee00b400c80010022004c02488330692014401c801f0275004601680110016006400081bf00e2005c01a8013003e136401c801d104e216c0c48721004e006a008c0030f9d002e008801300150046000802d01ee012400a80110006006400bc01700620092024c1bf058a06243908061001224bc117804b03a500b6000805b005a22640338006804b22f46764019800206fc037804900320b940c480f701860094086805f000e09640d5825b023e09bc03586030c0a090403a8121055610543e080590a4100a6088802880ef09e4014400d801a021a03ac1c70051002e00584c4807b00f44604073801a1f5a038c00d01a501be0508028800b13ac002406b82c600a2034cd110051019e624802880cb1c34014406384ca00a2030ca450051017e006813080bb00a4110800480b708fc0144059801a134a02bc0a50051015610d802880a7002c0b04051801a1fba007c927001d013e00681a280971cd400240479a920012021c921000900d623c800e806702fc01440318c6a0012016c3210051009e0718028803f1224007401d87ee001200bc4b1001d005600588228023002c3e64009862a00a2001c57700090006007820f001a00a400780231b2e0074008800d003a008c6cb800300121ffc42a8029000a00e4027800109b2005405e86350ca61d7c03a83a1002d0076006800f0052008c6cb801d00861ffa00ec00d0006008c6cb8009000213640198015801a06ec4bd81c88013002c006802900b2019c04280fb0146344404980b50249000e007820f001a00a400780231b2e0054008800d002a008c6cb800301121ffc02c803910aa00340148005009e002402c86350ca61dac49d82e10336007200ac00d000a008c6cb8003011200543ff8027005a207c3ee85770516067400f4015801a00140118d970006011c00a805909b200e41fb89210062207c01587dc8063001400780290012022431a865311be23243b082bd0756027c02a4015801a000c02380f70046365c3fc87c70062005401a8006808f03d4014800501ee0a7415380e510e6094a001c00f041e000a022c20f001d004602280110ffd011600784d50051000e0068029001e000c3ff80231b2e010e0138011805a0044244813a805b015c3e74027801a0164016802909b2035401389fb006e0a3a016cb2d001d009e014800509b210d40ef8519095a0fe2001c00f041e000c07b8013004600b413e80350ffe009c01cc02909b203dc14d828e806b002c006827d00b2019c042822f05a219b4335803504b100b601180030026001c0e0802d002a1ffc013c855003b00a40078005009e18d4329875f0ec20eac03a80f70596076c15682fc802b002c0068029038201640338085004d000e007820f000a003c31a80150026007400180390f9e15dc01887f9103e194c3b083ab05b6015201cc00b00520034002827d0006004c19280f70072032c03380d3145e08bc0cc873504a500e6005800f000a00a419287fd098a1f344078657194623ac68883c2803b00740e08006803b0054009801d00671f3c4088031800a1364023836d120e1ffa016c0f70252017a00ec00b001a00a400a8013003a01640338085000e009e6888045038e08dc05a401d800a002c3e6828d101d005600680f701ea0a7415381bb00260054003897b0392182c26c801d004e01440c18416804f0034002813107d609542098030803b00340028029082210541f585e90066076200ac029000a0a74013801509c2087a009c00d1b2d003e425800d801a01f400280290026003c0068023003a00b401c830109b20fdc09d804309fd00e6002802900260a2c2bb800f015218d432983610ed613ac46786f91a3e00bc01c831505863a2c314819b012100e6014836d001a003c0bb830109b2204c031811c805f001414585770c6a194c3b588cf1a3e04cc37c811b03aa0a1c10280610ba100b6014800f00e6004c0108810803b004c011800d005a0d5c01480051a921dac4678c5d051615dc0fb800d001e02a423180b11a3e0d844f78345126606cc5ff800706f635d40ca801d035220342d281f2805b0014014800f015206240098d490ebe18d40398f1a802700a4029800f805200140098023001a0c0403e83f70ffe00b400780570276207c6608148801f00a40068023001e022468180a7012e004c03e81b70ffe00142bb86351a9223243af876b0572238c49d82e10336215403a85570072001a016c005001600a43ff800d00fa004c2bb8693001d00ae021813a8027003403e87ff0f9e2154014800501ea003c6818023036e025c0538313011218d400985750ca6) (ReplayFast.packedGroup 0 0x1140008003000a207c004805500ee0102002c00b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2481360 : (runProg 6 (evenMask 217) (s2481360,get4 s2481360 0) p2481360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h28 h33 h44 h58 h64 h94 h120 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := posOk (f:=f) (i:=33) ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mpr h33)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u33 (R u1 Z7 1) 33)
  have u9 := (R u33 (R u1 Z16 1) 33)
  have u17 := (R u33 (R u1 Z17 1) 33)
  have u7 := Z300
  have u71 := Z301
  have u97 := (R u33 Z1659 33)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u37 (R u33 Z1874 33) 37)
  have u45 := (R u37 (R u33 Z1882 33) 37)
  have u53 := (R u37 (R u33 Z1883 33) 37)
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u33 Z3911 33)
  have u67 := (R u33 Z3913 33)
  have u39 := (R u33 Z4081 33)
  have u103 := (R u33 Z4082 33)
  have u60 := (R (R u33 Z4097 33) u124 124)
  have u34 := (R u37 (R u33 (R u1 Z1666 1) 33) 37)
  have u35 := (R u37 (R u33 (R u1 Z1672 1) 33) 37)
  have u41 := (R u37 (R u33 (R u1 Z1677 1) 33) 37)
  have u49 := (R u37 (R u33 (R u1 Z1678 1) 33) 37)
  have good : Claims4 f s2481360 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4022,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z992 u28 28),Z1848,(R u120 Z2901 120)⟩,⟨⟨(R u65 Z421 65),Z4151,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u71 Z1175 71),(R u60 (R u44 Z2233 44) 60),Z3198⟩,⟨Z638,Z1381,Z2439,Z3550⟩,⟨Z804,Z1565,(R u60 Z2667 60),Z3883⟩⟩,⟨⟨⟨Z161,Z4049,Z161,Z161⟩,Z1020,(R u101 Z1937 101),(R u121 Z2938 121)⟩,⟨Z478,(R u120 Z1217 120),(R u101 Z2316 101),Z3259⟩,⟨(R Z699 u94 94),Z1434,(R Z2486 u108 108),Z3610⟩,⟨Z879,Z1592,(R u101 Z2742 101),Z3955⟩⟩,⟨⟨⟨Z287,Z4073,Z287,Z287⟩,(R Z1075 u69 69),(R u121 Z2096 121),(R u57 Z3014 57)⟩,⟨Z525,(R (R Z1256 u9 9) u17 17),Z2367,Z3328⟩,⟨(R u71 Z739 71),(R Z1498 u94 94),Z2577,Z3776⟩,⟨Z909,Z1638,(R u120 Z2795 120),Z3978⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4109,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1135 7),Z2170,(R u121 Z3137 121)⟩,⟨Z580,(R (R Z1314 u28 28) u58 58),(R (R Z2404 u39 39) u45 45),Z3449⟩,⟨Z780,Z1515,Z2640,Z3859⟩,⟨Z950,Z1754,Z2843,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4029,(R u65 Z62 65),(R u65 Z62 65)⟩,Z997,Z1867,(R u120 Z2907 120)⟩,⟨⟨Z440,Z4157,Z440,Z440⟩,Z1187,(R u60 (R u44 Z2237 44) 60),(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z651 u69 69),Z1390,Z2463,Z3566⟩,⟨(R u65 Z840 65),Z1579,(R u120 Z2679 120),Z3940⟩⟩,⟨⟨⟨Z182,Z4056,Z182,Z182⟩,Z1050,(R u101 Z1941 101),(R u121 Z2942 121)⟩,⟨Z482,Z1222,Z2325,Z3263⟩,⟨(R Z703 u94 94),(R Z1445 u124 124),(R u121 Z2523 121),Z3616⟩,⟨Z894,Z1598,(R (R (R Z2777 u38 38) u53 53) u56 56),Z3961⟩⟩,⟨⟨⟨Z293,(R u33 Z4079 33),Z293,Z293⟩,Z1091,(R u121 Z2109 121),(R u121 Z3039 121)⟩,⟨Z538,(R u121 Z1271 121),Z2371,Z3337⟩,⟨(R u71 Z746 71),Z1503,(R Z2591 u122 122),Z3784⟩,⟨Z913,Z1651,Z2799,Z3982⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4133,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u7 Z1146 7),Z2216,(R u121 Z3144 121)⟩,⟨(R Z594 u108 108),(R Z1338 u122 122),Z2412,Z3473⟩,⟨Z790,Z1519,Z2644,Z3863⟩,⟨Z958,Z1758,(R Z2858 u103 103),(R u33 Z4003 33)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R u33 Z4036 33),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1002,(R u101 Z1891 101),(R u120 Z2911 120)⟩,⟨(R (R Z464 u2 2) u9 9),Z1199,(R u60 (R u44 Z2242 44) 60),(R Z3233 u64 64)⟩,⟨Z675,Z1421,Z2471,Z3572⟩,⟨(R u65 Z849 65),Z1583,(R u120 Z2686 120),Z3944⟩⟩,⟨⟨⟨Z186,Z4060,Z186,Z186⟩,Z1056,(R u120 Z2051 120),Z2999⟩,⟨Z486,(R u120 Z1226 120),Z2348,(R u120 Z3298 120)⟩,⟨(R u7 Z710 7),Z1485,Z2541,Z3713⟩,⟨Z901,Z1605,Z2784,Z3965⟩⟩,⟨⟨⟨(R u7 Z314 7),(R u33 Z4091 33),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1123 u94 94),Z2148,(R u60 (R u44 Z3060 44) 60)⟩,⟨Z546,(R u121 Z1279 121),Z2375,Z3382⟩,⟨Z754,Z1507,Z2601,Z3824⟩,⟨Z917,(R Z1656 u94 94),(R (R (R Z2829 u39 39) u53 53) u56 56),Z3987⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4139,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1161 71),(R Z2220 u108 108),Z3166⟩,⟨(R Z598 u108 108),(R Z1362 u28 28),Z2420,Z3508⟩,⟨Z796,Z1555,(R u60 Z2649 60),Z3874⟩,⟨(R Z967 u67 67),(R Z1763 u97 97),(R u120 Z2889 120),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4043,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1012,(R u101 Z1932 101),(R (R u57 (R (R Z2929 u41 41) u49 49) 57) u58 58)⟩,⟨Z472,Z1210,(R u101 Z2307 101),Z3240⟩,⟨Z685,Z1426,(R Z2482 u108 108),Z3579⟩,⟨Z859,Z1588,(R u101 Z2732 101),Z3951⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4067,(R Z190 u67 67),(R Z190 u67 67)⟩,(R Z1070 u69 69),(R u120 Z2056 120),(R u60 (R u57 Z3003 57) 60)⟩,⟨(R (R Z515 u3 3) u9 9),Z1235,Z2361,(R u120 Z3305 120)⟩,⟨(R u7 Z722 7),(R Z1494 u94 94),(R (R Z2564 u34 34) u49 49),Z3757⟩,⟨Z905,(R (R Z1629 u28 28) u64 64),(R u120 Z2791 120),Z3972⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4105,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1127 u94 94),(R (R Z2166 u108 108) u122 122),(R u57 Z3112 57)⟩,⟨Z574,(R (R Z1310 u28 28) u58 58),Z2380,Z3390⟩,⟨Z770,Z1511,(R (R Z2620 u35 35) u49 49),Z3835⟩,⟨Z944,Z1750,(R u120 Z2836 120),Z3993⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4145,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1169 71),(R u60 (R u44 Z2226 44) 60),(R (R Z3181 u58 58) u64 64)⟩,⟨Z628,(R Z1366 u28 28),(R Z2432 u103 103),Z3515⟩,⟨Z800,Z1559,Z2657,Z3879⟩,⟨Z971,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u120 Z2896 120),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4025,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z994 u28 28),Z1857,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z422 65),Z4152,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1177,(R u44 Z2234 44),(R Z3205 u122 122)⟩,⟨Z644,Z1384,(R u44 Z2442 44),Z3559⟩,⟨Z805,Z1566,(R u120 Z2674 120),Z3884⟩⟩,⟨⟨⟨Z178,Z4050,Z178,Z178⟩,Z1021,(R u101 Z1938 101),(R u121 Z2939 121)⟩,⟨Z479,Z1219,(R u101 Z2317 101),Z3260⟩,⟨Z700,Z1437,(R Z2487 u108 108),Z3613⟩,⟨Z882,Z1594,Z2748,Z3958⟩⟩,⟨⟨⟨Z288,Z4074,Z288,Z288⟩,Z1076,(R u121 Z2100 121),(R u121 Z3036 121)⟩,⟨Z526,(R u121 Z1265 121),Z2368,Z3331⟩,⟨(R u71 Z740 71),Z1499,Z2586,Z3778⟩,⟨Z910,Z1639,Z2796,Z3979⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4112,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1137 7),(R u44 Z2177 44),(R u121 Z3138 121)⟩,⟨Z584,Z1316,(R (R Z2408 u39 39) u45 45),Z3458⟩,⟨Z785,Z1516,Z2641,Z3860⟩,⟨Z952,Z1755,Z2845,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,Z999,(R Z1868 u108 108),(R u120 Z2908 120)⟩,⟨⟨Z452,Z4160,Z452,Z452⟩,Z1193,(R u44 Z2238 44),(R (R Z3210 u94 94) u122 122)⟩,⟨Z652,Z1391,Z2464,Z3568⟩,⟨(R u65 Z843 65),Z1580,(R u120 Z2680 120),Z3941⟩⟩,⟨⟨⟨Z183,Z4057,Z183,Z183⟩,Z1051,Z1957,(R u121 Z2943 121)⟩,⟨Z483,(R u120 Z1223 120),Z2329,(R u120 Z3292 120)⟩,⟨(R Z704 u94 94),Z1447,(R u121 Z2525 121),Z3619⟩,⟨Z895,Z1600,(R u120 Z2780 120),Z3962⟩⟩,⟨⟨⟨(R Z295 u69 69),(R u33 Z4085 33),(R Z295 u69 69),(R Z295 u69 69)⟩,Z1105,Z2117,(R u121 Z3040 121)⟩,⟨(R Z540 u67 67),(R u121 Z1274 121),Z2372,Z3339⟩,⟨(R u71 Z748 71),Z1504,(R Z2592 u122 122),Z3789⟩,⟨Z914,(R Z1653 u94 94),Z2804,Z3983⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4134,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1148 7),(R Z2217 u108 108),(R u121 Z3149 121)⟩,⟨(R Z595 u108 108),(R (R Z1339 u94 94) u122 122),Z2414,Z3501⟩,⟨Z791,Z1520,Z2645,Z3864⟩,⟨Z961,(R Z1760 u97 97),(R u120 Z2886 120),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1004,(R u101 Z1892 101),(R u57 Z2919 57)⟩,⟨Z467,(R Z1205 u56 56),(R u60 (R u44 Z2243 44) 60),(R Z3234 u64 64)⟩,⟨Z676,Z1422,Z2475,Z3574⟩,⟨(R u65 Z851 65),Z1584,Z2689,Z3945⟩⟩,⟨⟨⟨Z187,Z4063,Z187,Z187⟩,Z1058,(R u120 Z2053 120),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z487,(R u120 Z1227 120),Z2356,(R u120 Z3299 120)⟩,⟨(R u7 Z713 7),Z1487,Z2554,Z3727⟩,⟨Z902,Z1606,Z2786,(R u33 Z3966 33)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u33 Z4093 33),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R Z1124 u94 94),Z2150,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨(R u44 Z555 44),(R u121 Z1280 121),Z2376,Z3385⟩,⟨Z758,Z1508,(R (R Z2615 u35 35) u49 49),Z3825⟩,⟨Z922,Z1657,(R (R (R Z2830 u39 39) u53 53) u56 56),Z3990⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4140,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1163 71),(R Z2221 u108 108),Z3167⟩,⟨Z599,(R Z1363 u28 28),Z2427,Z3509⟩,⟨Z797,Z1556,Z2651,Z3875⟩,⟨(R Z968 u67 67),Z1799,(R u120 Z2890 120),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4044,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1017,(R u101 Z1933 101),(R u121 Z2935 121)⟩,⟨Z473,(R u120 Z1212 120),(R u101 Z2310 101),Z3253⟩,⟨Z687,Z1428,(R Z2483 u108 108),Z3589⟩,⟨Z864,Z1589,(R u101 Z2734 101),Z3952⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u38 38),Z4070,(R (R (R Z270 u2 2) u5 5) u38 38),(R (R (R Z270 u2 2) u5 5) u38 38)⟩,(R Z1072 u69 69),(R u120 Z2057 120),(R u57 Z3010 57)⟩,⟨Z520,(R u57 Z1239 57),Z2362,Z3306⟩,⟨(R u7 Z723 7),(R Z1495 u94 94),(R (R (R Z2565 u34 34) u49 49) u58 58),Z3762⟩,⟨Z906,(R Z1630 u64 64),(R u120 Z2792 120),Z3973⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4106,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R Z1128 u94 94),(R (R Z2167 u108 108) u122 122),(R u57 Z3118 57)⟩,⟨Z575,(R (R Z1311 u28 28) u58 58),Z2381,Z3417⟩,⟨Z772,Z1512,Z2630,Z3841⟩,⟨Z945,Z1751,(R u120 Z2837 120),Z3994⟩⟩,⟨⟨⟨Z386,Z4146,Z386,Z386⟩,(R u71 Z1171 71),(R u44 Z2228 44),(R Z3183 u58 58)⟩,⟨Z631,Z1372,(R Z2434 u103 103),Z3545⟩,⟨Z801,Z1560,(R u60 Z2661 60),Z3880⟩,⟨Z974,Z1818,(R u120 Z2897 120),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z995 u28 28),(R Z1865 u108 108),(R u120 Z2904 120)⟩,⟨⟨(R u65 Z424 65),Z4153,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1182,(R u60 (R u44 Z2235 44) 60),(R (R Z3206 u94 94) u122 122)⟩,⟨(R Z646 u69 69),Z1388,(R u44 Z2448 44),Z3563⟩,⟨Z806,Z1568,Z2676,Z3886⟩⟩,⟨⟨⟨Z179,(R u33 Z4051 33),Z179,Z179⟩,Z1022,(R u101 Z1939 101),(R u121 Z2940 121)⟩,⟨Z480,Z1220,(R u101 Z2320 101),Z3261⟩,⟨(R Z701 u94 94),(R Z1442 u124 124),(R u121 Z2516 121),Z3614⟩,⟨Z891,Z1595,Z2753,Z3959⟩⟩,⟨⟨⟨Z290,Z4077,Z290,Z290⟩,Z1080,(R u121 Z2102 121),(R u121 Z3037 121)⟩,⟨Z529,(R u121 Z1268 121),Z2369,Z3333⟩,⟨(R u71 Z742 71),Z1501,(R Z2588 u122 122),Z3780⟩,⟨Z911,Z1641,Z2797,Z3980⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4113,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1139 7),Z2213,(R u121 Z3142 121)⟩,⟨Z586,(R (R Z1336 u94 94) u122 122),Z2409,Z3469⟩,⟨Z787,Z1517,Z2642,Z3861⟩,⟨Z954,Z1756,Z2847,Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1000,(R Z1869 u108 108),(R u120 Z2909 120)⟩,⟨⟨Z456,Z4161,Z456,Z456⟩,Z1194,(R u60 (R u44 Z2239 44) 60),Z3211⟩,⟨Z653,Z1392,Z2465,Z3569⟩,⟨(R u65 Z845 65),Z1581,Z2683,Z3942⟩⟩,⟨⟨⟨Z184,Z4058,Z184,Z184⟩,Z1053,Z2048,(R u121 Z2944 121)⟩,⟨Z484,(R u120 Z1224 120),Z2341,Z3293⟩,⟨Z705,Z1469,(R u121 Z2529 121),Z3620⟩,⟨Z897,Z1603,(R u120 Z2781 120),Z3963⟩⟩,⟨⟨⟨(R Z296 u69 69),(R u33 Z4087 33),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1109,(R u44 Z2130 44),(R u121 Z3041 121)⟩,⟨(R Z541 u67 67),(R u121 Z1276 121),Z2373,Z3341⟩,⟨(R u71 Z749 71),Z1505,(R Z2593 u122 122),Z3816⟩,⟨Z915,(R Z1654 u94 94),Z2806,Z3984⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4135,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u7 Z1149 7),(R Z2218 u108 108),(R u121 Z3150 121)⟩,⟨(R Z596 u108 108),(R (R Z1340 u94 94) u122 122),Z2415,Z3505⟩,⟨Z794,Z1553,Z2646,Z3866⟩,⟨(R Z964 u67 67),(R Z1761 u97 97),(R u120 Z2887 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4041,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1005,(R u101 Z1901 101),(R u57 Z2922 57)⟩,⟨Z469,(R Z1206 u56 56),(R u44 Z2245 44),(R Z3235 u64 64)⟩,⟨Z680,Z1423,Z2476,Z3575⟩,⟨(R u65 Z853 65),Z1585,(R u120 Z2692 120),(R u33 Z3946 33)⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4064,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1064,(R u120 Z2054 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z491,(R u120 Z1228 120),Z2358,Z3300⟩,⟨(R u7 Z714 7),Z1489,(R (R (R Z2562 u34 34) u49 49) u58 58),Z3755⟩,⟨Z903,(R Z1627 u28 28),Z2788,Z3968⟩⟩,⟨⟨⟨(R u71 Z320 71),(R u33 Z4099 33),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1125,Z2161,Z3105⟩,⟨(R u44 Z564 44),Z1282,Z2378,Z3386⟩,⟨Z761,Z1509,(R Z2616 u49 49),Z3830⟩,⟨Z926,(R Z1658 u94 94),(R u120 Z2833 120),Z3991⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4141,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1165 71),(R u44 Z2224 44),(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R (R Z625 u5 5) u9 9) u45 45),(R Z1364 u28 28),(R Z2429 u103 103),Z3510⟩,⟨Z798,Z1557,(R u60 Z2655 60),Z3876⟩,⟨(R Z969 u67 67),(R (R (R Z1813 u67 67) u97 97) u103 103),(R u120 Z2891 120),Z4012⟩⟩⟩,⟨⟨⟨⟨Z87,Z4045,Z87,Z87⟩,Z1018,(R u101 Z1934 101),(R u121 Z2936 121)⟩,⟨Z476,Z1213,(R u101 Z2311 101),Z3257⟩,⟨Z691,Z1431,(R Z2484 u108 108),Z3591⟩,⟨Z875,Z1590,(R u101 Z2736 101),Z3953⟩⟩,⟨⟨⟨Z284,Z4071,Z284,Z284⟩,(R Z1073 u69 69),(R Z2059 u103 103),(R u57 Z3011 57)⟩,⟨Z522,(R u57 Z1242 57),Z2365,(R u120 Z3310 120)⟩,⟨(R u71 Z733 71),(R Z1496 u94 94),(R (R (R Z2566 u34 34) u49 49) u58 58),Z3763⟩,⟨Z907,(R (R Z1631 u28 28) u64 64),(R u120 Z2793 120),Z3974⟩⟩,⟨⟨⟨Z334,Z4107,Z334,Z334⟩,Z1129,(R Z2168 u122 122),(R u121 Z3132 121)⟩,⟨Z577,(R (R Z1312 u28 28) u58 58),Z2382,Z3422⟩,⟨Z774,Z1513,Z2636,Z3854⟩,⟨Z947,Z1752,(R u120 Z2839 120),Z3997⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4147,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1172 71),(R u60 (R u44 Z2229 44) 60),(R (R Z3184 u58 58) u64 64)⟩,⟨Z635,Z1375,Z2435,Z3547⟩,⟨Z802,Z1562,(R u60 Z2662 60),Z3881⟩,⟨Z977,Z1845,(R u120 Z2898 120),Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4028,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,(R Z996 u28 28),(R Z1866 u108 108),(R u120 Z2906 120)⟩,⟨⟨Z436,Z4156,Z436,Z436⟩,Z1184,(R u44 Z2236 44),(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z647 u69 69),Z1389,(R Z2459 u64 64),Z3564⟩,⟨Z808,Z1569,Z2677,Z3939⟩⟩,⟨⟨⟨Z181,Z4053,Z181,Z181⟩,Z1023,(R u101 Z1940 101),(R u121 Z2941 121)⟩,⟨Z481,(R u120 Z1221 120),(R u101 Z2322 101),Z3262⟩,⟨(R Z702 u94 94),(R Z1444 u124 124),(R u121 Z2519 121),Z3615⟩,⟨Z892,Z1597,Z2771,Z3960⟩⟩,⟨⟨⟨Z291,Z4078,Z291,Z291⟩,Z1083,(R u121 Z2106 121),(R u121 Z3038 121)⟩,⟨Z535,(R u121 Z1270 121),Z2370,Z3335⟩,⟨(R u71 Z745 71),Z1502,(R Z2589 u122 122),Z3783⟩,⟨Z912,Z1642,Z2798,Z3981⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4132,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1145 7),Z2214,(R u121 Z3143 121)⟩,⟨Z593,(R (R Z1337 u94 94) u122 122),Z2411,Z3472⟩,⟨Z788,Z1518,Z2643,Z3862⟩,⟨Z956,Z1757,Z2850,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1001,(R Z1870 u108 108),(R u120 Z2910 120)⟩,⟨⟨Z459,Z4167,Z459,Z459⟩,Z1196,(R u60 (R u44 Z2240 44) 60),(R Z3232 u64 64)⟩,⟨Z665,Z1393,Z2470,Z3570⟩,⟨(R u65 Z847 65),Z1582,(R u120 Z2685 120),Z3943⟩⟩,⟨⟨⟨Z185,Z4059,Z185,Z185⟩,Z1054,(R u120 Z2049 120),(R (R u121 Z2945 121) u122 122)⟩,⟨Z485,Z1225,Z2345,Z3294⟩,⟨(R u7 Z707 7),Z1470,(R u121 Z2532 121),Z3710⟩,⟨Z899,Z1604,(R u120 Z2783 120),Z3964⟩⟩,⟨⟨⟨(R Z298 u69 69),(R u33 Z4089 33),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1121,(R (R (R Z2142 u34 34) u41 41) u58 58),(R Z3050 u124 124)⟩,⟨(R Z545 u67 67),(R u121 Z1277 121),Z2374,Z3376⟩,⟨(R u71 Z751 71),Z1506,Z2594,Z3823⟩,⟨Z916,(R Z1655 u94 94),Z2824,(R u33 Z3985 33)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4138,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1158 71),(R Z2219 u108 108),Z3158⟩,⟨(R Z597 u108 108),Z1341,Z2418,Z3506⟩,⟨Z795,Z1554,Z2647,Z3873⟩,⟨(R Z966 u67 67),(R Z1762 u97 97),(R u120 Z2888 120),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4042,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1007,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u57 Z2925 57)⟩,⟨Z470,Z1209,(R u101 Z2304 101),(R Z3236 u64 64)⟩,⟨Z682,Z1425,Z2477,Z3577⟩,⟨(R u65 Z854 65),Z1586,(R u101 Z2729 101),Z3948⟩⟩,⟨⟨⟨(R Z189 u67 67),(R u33 Z4065 33),(R Z189 u67 67),(R Z189 u67 67)⟩,Z1067,Z2055,(R u60 (R u57 Z3002 57) 60)⟩,⟨Z493,Z1229,Z2359,(R u120 Z3304 120)⟩,⟨(R u7 Z720 7),Z1490,(R (R Z2563 u49 49) u58 58),Z3756⟩,⟨Z904,(R (R Z1628 u28 28) u64 64),(R u120 Z2790 120),Z3971⟩⟩,⟨⟨⟨(R u71 Z321 71),(R u33 Z4101 33),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1126 u94 94),(R (R Z2164 u108 108) u122 122),(R u57 Z3106 57)⟩,⟨Z573,Z1288,Z2379,Z3388⟩,⟨Z768,Z1510,(R (R Z2618 u35 35) u49 49),Z3833⟩,⟨(R (R Z940 u3 3) u17 17),Z1749,(R u120 Z2834 120),Z3992⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4142,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),(R u44 Z2225 44),(R (R Z3180 u58 58) u64 64)⟩,⟨Z626,(R Z1365 u28 28),(R Z2430 u103 103),Z3512⟩,⟨Z799,Z1558,(R u60 Z2656 60),Z3877⟩,⟨Z970,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u120 Z2895 120),Z4015⟩⟩⟩,⟨⟨⟨⟨Z141,Z4048,Z141,Z141⟩,Z1019,(R u101 Z1936 101),(R u121 Z2937 121)⟩,⟨Z477,(R u120 Z1215 120),(R u101 Z2313 101),Z3258⟩,⟨Z693,Z1432,Z2485,Z3596⟩,⟨Z877,Z1591,(R u101 Z2740 101),Z3954⟩⟩,⟨⟨⟨Z285,Z4072,Z285,Z285⟩,(R Z1074 u69 69),(R u121 Z2093 121),(R u57 Z3012 57)⟩,⟨Z523,(R u57 Z1248 57),Z2366,(R Z3313 u124 124)⟩,⟨(R u71 Z736 71),(R Z1497 u94 94),(R (R Z2567 u34 34) u58 58),Z3775⟩,⟨Z908,(R (R Z1632 u28 28) u64 64),(R u120 Z2794 120),Z3975⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4108,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1132 7),(R (R Z2169 u108 108) u122 122),(R u121 Z3136 121)⟩,⟨Z578,(R Z1313 u58 58),Z2388,Z3425⟩,⟨Z778,Z1514,Z2639,Z3858⟩,⟨Z948,Z1753,(R u120 Z2841 120),Z3998⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4148,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u71 Z1174 71),(R u60 (R u44 Z2231 44) 60),Z3187⟩,⟨Z637,Z1378,(R u44 Z2436 44),Z3548⟩,⟨Z803,Z1563,Z2663,Z3882⟩,⟨(R Z991 u28 28),Z1847,(R u120 Z2900 120),(R u33 Z4020 33)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2481360 ok2481360)
