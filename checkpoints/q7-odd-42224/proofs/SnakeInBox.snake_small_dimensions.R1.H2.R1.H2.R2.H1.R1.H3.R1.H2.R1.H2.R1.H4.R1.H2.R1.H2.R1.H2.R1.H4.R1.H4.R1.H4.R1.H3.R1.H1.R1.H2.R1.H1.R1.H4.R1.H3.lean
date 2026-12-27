import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2446896 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 15301640259) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3959857203) (lf 123709622395033) (lf 3318163)) (node (lf 10134659219) (lf 68723570810925) (lf 123709890961617) (lf 3490121)) (node (lf 7896026205551422750854) (lf 7896134315035445444742) (lf 15638257893) (lf 3277185)) (node (lf 10805813401) (lf 14698602707) (lf 1040503) (lf 139648446742556))) (node (node (node (lf 4630814725) (lf 13422690376) (lf 4630814725) (lf 4630814725)) (lf 6863008549520194945170) (lf 1810525) (lf 3293455)) (node (lf 46731190542357) (lf 34638576148511) (lf 15369789603) (lf 3539287)) (node (lf 32437539397651) (lf 7969930299079227113608) (lf 62129722712109) (lf 14228185172)) (node (lf 55528894275619) (lf 121510599237829) (lf 1693418338057388088) (lf 17046683692))) (node (node (node (lf 1237127) (lf 16913129596) (lf 1237127) (lf 1237127)) (lf 34638307581975) (lf 139103322218709) (lf 3162407)) (node (lf 99516339658901) (lf 565315) (lf 1062977070778040484) (lf 3359079)) (node (lf 121508719763613) (lf 14027432133) (lf 69826572574827) (lf 98966247473176)) (node (lf 56628540137507) (lf 8191327264458147414166) (lf 14020088513050138345532) (lf 13087719478))) (node (node (node (lf 13691363460) (lf 125359358771296) (lf 13691363460) (lf 13691363460)) (lf 94905178124558541550665770) (lf 140202833862871) (lf 3359035)) (node (lf 30238650343447) (lf 117111747322053) (lf 8781695141208057757862) (lf 3539315)) (node (lf 12819095707) (lf 1958095) (lf 811091) (lf 10469343260)) (node (lf 1908873) (lf 53332287332377) (lf 1148553160883421374) (lf 116560715481146)))) (node (node (node (node (lf 1597573) (lf 917571) (lf 1597573) (lf 1597573)) (lf 3691405331) (lf 6376104027) (lf 3449251)) (node (lf 10403111059) (lf 12685107381) (lf 1013431976714698912) (lf 3260747)) (node (lf 84628054252200188107210760) (lf 57729259986953) (lf 7181459499) (lf 10469212167)) (node (lf 2617548835) (lf 51132995625029) (lf 8523800679) (lf 548908))) (node (node (node (lf 10000375941) (lf 14228774996) (lf 10000375941) (lf 10000375941)) (lf 11363464596172608782356) (lf 53332555767885) (lf 3522835)) (node (lf 29139004465157) (lf 12819325087) (lf 8634112179769926238370) (lf 3277151)) (node (lf 102814874558611) (lf 647245) (lf 62129722662957) (lf 15301640199)) (node (lf 55528894275589) (lf 990910679573217476) (lf 8255266875) (lf 109963242962996))) (node (node (node (lf 40133852209157) (lf 123159530176596) (lf 40133852209157) (lf 40133852209157)) (lf 105015642742935) (lf 139103322218653) (lf 3457325)) (node (lf 117110136316053) (lf 1614019) (lf 1892455) (lf 3441003)) (node (lf 8117414157133615939732) (lf 15906480325) (lf 131407344877774) (lf 13087473688)) (node (lf 12282290339) (lf 9076798001593970114710) (lf 139105000063196) (lf 116560447045686))) (node (node (node (lf 9961593105864873607174) (lf 139653010145376) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 9224227824150620029098) (lf 140202699612319) (lf 3277119)) (node (lf 87421443301523) (lf 125907571875973) (lf 1908841) (lf 3424633)) (node (lf 14966841503) (lf 62127843385361) (lf 2056439) (lf 10469531676)) (node (lf 32438613270563) (lf 6510288969) (lf 8523751521) (lf 126456320278586)))) (node (node (node (node (lf 1597587) (lf 17046683715) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 16846135515) (lf 3383707)) (node (lf 1220629) (lf 139100906021021) (lf 6913040483) (lf 3424597)) (node (lf 720660063086346376) (lf 99135754527527676485877768) (lf 16846266603) (lf 12080701492)) (node (lf 12013838499) (lf 12544200349672429731860) (lf 7986667575) (lf 1695788))) (node (node (node (lf 13221798021) (lf 15034081376) (lf 13221798021) (lf 13221798021)) (lf 103915996995733) (lf 51132995575837) (lf 3408153)) (node (lf 83418980732527781374738436) (lf 17114325151) (lf 59930162274341) (lf 3514795)) (node (lf 981886983952621714) (lf 1679555) (lf 139104127639781) (lf 917511)) (node (lf 125906229436579) (lf 990910679573102740) (lf 16980599003) (lf 117659824472116))) (node (node (node (lf 10268778629) (lf 138552693194836) (lf 10268778629) (lf 10268778629)) (lf 1107986125593821334) (lf 8265136760400524181660) (lf 3473717)) (node (lf 117110136283269) (lf 1613893) (lf 56631493189671) (lf 3375473)) (node (lf 4228128799) (lf 15906480269) (lf 7584194641) (lf 116558433779736)) (node (lf 1035927981061849222) (lf 5973401685) (lf 139104060407996) (lf 126456051843126))) (node (node (node (lf 1140957193) (lf 139653278580836) (lf 1140957193) (lf 1140957193)) (lf 9224227823600260169882) (lf 9371950412022486253726) (lf 3227973)) (node (lf 118208171548823) (lf 125908377182341) (lf 7584161895) (lf 3539321)) (node (lf 18143888220177) (lf 1728595) (lf 2056419) (lf 13892812828)) (node (lf 15704998059) (lf 119311441764553) (lf 1729451534465237088) (lf 13423370312)))) (node (node (node (node (lf 2483101701) (lf 117661166649416) (lf 2483101701) (lf 2483101701)) (lf 12282388643) (lf 14967070875) (lf 3162383)) (node (lf 29139004465171) (lf 139100905971869) (lf 6913024035) (lf 3359063)) (node (lf 972865490711134344) (lf 119311039013063) (lf 16040943787) (lf 13422878792)) (node (lf 8338730055520019054755) (lf 119311307530389) (lf 16577781975) (lf 15301640236))) (node (node (node (lf 188423) (lf 15436734566) (lf 188423) (lf 188423)) (lf 99517749035156) (lf 123709890977949) (lf 3522845)) (node (lf 99516339626131) (lf 1564861) (lf 13134568226422339960868) (lf 3424613)) (node (lf 103914386186389) (lf 1925339) (lf 138554371817676) (lf 17046683655)) (node (lf 125906229436549) (lf 103367511432038939215151126) (lf 17114816699) (lf 12080513076))) (node (node (node (lf 900803497552822404) (lf 126458199326806) (lf 900803497552822404) (lf 900803497552822404)) (lf 3825655833) (lf 105785658228184424664121374) (lf 3408183)) (node (lf 1237015) (lf 46734412128261) (lf 108203214782563847118569510) (lf 3482023)) (node (lf 10805829783) (lf 909391) (lf 974899) (lf 126454038577176)) (node (lf 1368201) (lf 48934106505241) (lf 1148555360443678942) (lf 13087752250))) (node (node (node (lf 1204243) (lf 16912449648) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 106389051217826615441096736) (lf 3375433)) (node (lf 118209782210711) (lf 56630687899719) (lf 62129454227529) (lf 3416479)) (node (lf 10805829789) (lf 5839151123) (lf 1859763) (lf 125354795368476)) (node (lf 3154468903) (lf 119311441666201) (lf 3227907) (lf 14228676692))))) (node (node (node (node (node (lf 1106053) (lf 15302418532) (lf 1106053) (lf 1106053)) (lf 3557187619) (lf 1008925627905540248) (lf 3326211)) (node (lf 10403094675) (lf 68723570810909) (lf 123709890896033) (lf 3162443)) (node (lf 1253401) (lf 8486430125394151096454) (lf 15638257865) (lf 3342721)) (node (lf 123705863938201) (lf 14430134419) (lf 974951) (lf 12080021548))) (node (node (node (lf 10000343173) (lf 138551887888456) (lf 10000343173) (lf 10000343173)) (lf 1482805) (lf 53332555817045) (lf 3326223)) (node (lf 29138736029701) (lf 69823216705591) (lf 15772475619) (lf 3359067)) (node (lf 50031738724379) (lf 8560262138234951729288) (lf 59930565189677) (lf 14362402902)) (node (lf 29140078338053) (lf 121510599237781) (lf 2056315) (lf 100067638165556))) (node (node (node (lf 1368199) (lf 17046683727) (lf 1368199) (lf 1368199)) (lf 93696104730989123407855654) (lf 123709890928797) (lf 3211559)) (node (lf 117108525703317) (lf 581699) (lf 1044961022799544484) (lf 3408231)) (node (lf 121508719730837) (lf 14832771277) (lf 69826572574823) (lf 100065759117336)) (node (lf 56628540203047) (lf 9076798002144061571222) (lf 139105067180253) (lf 109963377180726))) (node (node (node (lf 647185) (lf 126458870415456) (lf 647185) (lf 647185)) (lf 94905178124558541550665754) (lf 123710025162911) (lf 3391803)) (node (lf 47832447000599) (lf 125907840344261) (lf 9076843046387410583718) (lf 3252619)) (node (lf 14966579355) (lf 1712209) (lf 811059) (lf 98966515908636)) (node (lf 127554490237064) (lf 5973385289) (lf 1040509) (lf 117660227125306)))) (node (node (node (node (lf 1204359) (lf 1597552) (lf 1204359) (lf 1204359)) (lf 3959840803) (lf 6376087579) (lf 3482023)) (node (lf 12013723795) (lf 12685107357) (lf 1013431976446263456) (lf 3342667)) (node (lf 84628054252200188107194376) (lf 57729259970569) (lf 109412288176133265261609002) (lf 10470088732)) (node (lf 2886000675) (lf 46734814781461) (lf 8523800631) (lf 1597484))) (node (node (node (lf 13221601413) (lf 14362001487) (lf 13221601413) (lf 13221601413)) (lf 11363446580124630417428) (lf 68725987057749) (lf 3178773)) (node (lf 46731190509573) (lf 17114325179) (lf 1876069) (lf 3293535)) (node (lf 120409073868947) (lf 745551) (lf 68727060930605) (lf 15301927012)) (node (lf 10773132750418740527108) (lf 990910679573217428) (lf 8255135803) (lf 12080242740))) (node (node (node (lf 40133852274697) (lf 125358553464916) (lf 40133852274697) (lf 40133852274697)) (lf 855784546461073558) (lf 139103053717709) (lf 3375413)) (node (lf 99516339626117) (lf 1630403) (lf 57731273482311) (lf 3457387)) (node (lf 8117414157133615939724) (lf 13758931085) (lf 139654017663182) (lf 109961363914776)) (node (lf 15503515811) (lf 1777753) (lf 139105000063164) (lf 117659958689846))) (node (node (node (lf 1302663) (lf 126459138850916) (lf 1302663) (lf 1302663)) (lf 9224227824150620029082) (lf 140202699579551) (lf 3547567)) (node (lf 100615582834835) (lf 125908377247941) (lf 62129454243941) (lf 3449251)) (node (lf 8191210140627843104918) (lf 123709085556937) (lf 2023651) (lf 13087506460)) (node (lf 58827831877675) (lf 6510288921) (lf 1024113) (lf 12483166266)))) (node (node (node (node (lf 1597603) (lf 17047249022) (lf 1597603) (lf 1597603)) (lf 12148170915) (lf 14832853147) (lf 3178761)) (node (lf 15944596496403) (lf 12685058205) (lf 7181475939) (lf 3473749)) (node (lf 7969714099905612644488) (lf 114912455614661) (lf 15906726059) (lf 12214919222)) (node (lf 15235063971) (lf 12544182333624451366932) (lf 17114783975) (lf 14227767340))) (node (node (node (lf 7231862348606289805445) (lf 15301640271) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 103915996881045) (lf 68725718556701) (lf 3490073)) (node (lf 86321931657363) (lf 140200551866551) (lf 13134568226422340206660) (lf 3228003)) (node (lf 1286173) (lf 1794253) (lf 139104127590605) (lf 1106032)) (node (lf 12148056197) (lf 1761367) (lf 16980598971) (lf 123157382692916))) (node (node (node (lf 110511187370117) (lf 139652204838996) (lf 110511187370117) (lf 110511187370117)) (lf 1107989974220062870) (lf 9298154428528259072156) (lf 3506485)) (node (lf 6641530511650192507012) (lf 55531042054213) (lf 108203214782563847118798918) (lf 3408241)) (node (lf 6375612447) (lf 663631) (lf 13577312605488510992464) (lf 117657945423896)) (node (lf 1368229) (lf 48934106603545) (lf 2089087) (lf 12214730806))) (node (node (node (lf 2214731785) (lf 15435956326) (lf 2214731785) (lf 2214731785)) (lf 1548349) (lf 1843297) (lf 3342661)) (node (lf 118209782161559) (lf 7822338331541218279556) (lf 62129454243913) (lf 3187075)) (node (lf 53328528777241) (lf 5839167571) (lf 2056403) (lf 116558702215196)) (node (lf 59926403964965) (lf 119311441764505) (lf 3162371) (lf 647235)))) (node (node (node (node (lf 4630585349) (lf 123158724870216) (lf 4630585349) (lf 4630585349)) (lf 12282388627) (lf 14698569883) (lf 3211535)) (node (lf 46731190509587) (lf 1135011022429913244) (lf 106993846205060452603936802) (lf 3408215)) (node (lf 972865490711117960) (lf 119310502125705) (lf 9224444023324234498218) (lf 647175)) (node (lf 1351717) (lf 121510330785989) (lf 16577781943) (lf 15435874348))) (node (node (node (lf 319495) (lf 917583) (lf 319495) (lf 319495)) (lf 846776247694688404) (lf 139103053766869) (lf 3178785)) (node (lf 117108525670547) (lf 12819341473) (lf 130307497681093) (lf 3457381)) (node (lf 121506572230805) (lf 1053962173398220994) (lf 138554371768524) (lf 17046757502)) (node (lf 1026919682161262724) (lf 103367511405016791359471638) (lf 16846250171) (lf 138550545711156))) (node (node (node (lf 24740957921293) (lf 14362214486) (lf 24740957921293) (lf 24740957921293)) (lf 3825639449) (lf 105785658223678075989245982) (lf 3473719)) (node (lf 17044108140563) (lf 55531042021381) (lf 131407143526599) (lf 3539313)) (node (lf 12819112095) (lf 1712335) (lf 1007715) (lf 10201464856)) (node (lf 1908903) (lf 5973401625) (lf 1148555360443678910) (lf 109963645616186))) (node (node (node (lf 1543675923) (lf 17046683760) (lf 1543675923) (lf 1543675923)) (lf 33539064438813) (lf 123710025212121) (lf 3408201)) (node (lf 6715326495144419672198) (lf 98530627489893313900199942) (lf 7047258185) (lf 3441021)) (node (lf 10805829785) (lf 14430150867) (lf 1728691) (lf 126454307012636)) (node (lf 4228243495) (lf 123709622493385) (lf 3252619) (lf 14362894422))))) (node (node (node (node (node (lf 1204357) (lf 15435874371) (lf 1204357) (lf 1204357)) (lf 3557187603) (lf 1008925627771322520) (lf 3350935)) (node (lf 12013707411) (lf 68723570745373) (lf 1013431976714764496) (lf 3195211)) (node (lf 84628054252200188107210772) (lf 8486466157489704943750) (lf 15638241481) (lf 10200743943)) (node (lf 15100813469) (lf 14698569875) (lf 974935) (lf 12214255660))) (node (node (node (lf 11074084997) (lf 139651399532616) (lf 11074084997) (lf 11074084997)) (lf 33538661720085) (lf 68725718605909) (lf 3358995)) (node (lf 46730922074117) (lf 11732696719070832476190) (lf 15504007331) (lf 3211615)) (node (lf 102815008792731) (lf 8560262142083443769480) (lf 68726792478765) (lf 15033171975)) (node (lf 55528894341157) (lf 119311307415701) (lf 8389615675) (lf 102266661453876))) (node (node (node (lf 1630343) (lf 17047347326) (lf 1630343) (lf 1630343)) (lf 93696104730989123407855638) (lf 139103322218701) (lf 3309863)) (node (lf 99516071190661) (lf 680003) (lf 1062975421309026468) (lf 3457383)) (node (lf 6936696433977169445004) (lf 15906513101) (lf 110620845065368920025317422) (lf 102264782405656)) (node (lf 10846928735012479320070) (lf 9076770979996205891734) (lf 139105067180221) (lf 12214460470))) (node (node (node (lf 647199) (lf 15033303136) (lf 647199) (lf 647199)) (lf 94905178124558541550600218) (lf 140202833862815) (lf 3522875)) (node (lf 47832447049751) (lf 125908377215173) (lf 9076870068535266164902) (lf 3375481)) (node (lf 12819095703) (lf 62127843418185) (lf 679987) (lf 100066027552796)) (node (lf 1400875) (lf 48933972287513) (lf 1040497) (lf 123157785346106)))) (node (node (node (node (lf 1335431) (lf 16912449603) (lf 1335431) (lf 1335431)) (lf 3959840787) (lf 104576584825608357357961242) (lf 3514795)) (node (lf 12013756563) (lf 16980091067) (lf 1013430876934635680) (lf 3375445)) (node (lf 88520954929301) (lf 99135754527527676485877828) (lf 16040960235) (lf 360455)) (node (lf 11208532131) (lf 51132995510293) (lf 7986798679) (lf 13422362668))) (node (node (node (lf 11074183301) (lf 14362992726) (lf 11074183301) (lf 11074183301)) (lf 11363464594523139899412) (lf 53332555767837) (lf 3293463)) (node (lf 46732801187861) (lf 12819292319) (lf 57731139264581) (lf 3318163)) (node (lf 837756402579759250) (lf 876623) (lf 68726792429613) (lf 15435874311)) (node (lf 12148056227) (lf 972894631594852500) (lf 17114833147) (lf 13893009460))) (node (node (node (lf 9739988966106397196292) (lf 126458065109076) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1107989974220161190) (lf 139103053717661) (lf 3391797)) (node (lf 117108525670533) (lf 1728707) (lf 61029942616103) (lf 3211631)) (node (lf 8117414157133615890572) (lf 15906611405) (lf 7584211025) (lf 10201194520)) (node (lf 15503646887) (lf 53332287348821) (lf 139104999932092) (lf 123157516910646))) (node (node (node (lf 1695903) (lf 15301738596) (lf 1695903) (lf 1695903)) (lf 9224227824150619963546) (lf 8265145767599913156766) (lf 3178821)) (node (lf 118207768879251) (lf 117111747289221) (lf 7047274597) (lf 3473785)) (node (lf 1318945) (lf 114912791199944) (lf 2023635) (lf 109961632350236)) (node (lf 12483649698) (lf 5973286937) (lf 1024097) (lf 138550948364346)))) (node (node (node (node (lf 873787397950718084) (lf 13422420040) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148170899) (lf 14967070931) (lf 3211529)) (node (lf 29138736029715) (lf 16980091061) (lf 6778806307) (lf 3490133)) (node (lf 972865490711134356) (lf 119310502125765) (lf 16040943843) (lf 12483354682)) (node (lf 11476983971) (lf 12544200349672429617172) (lf 17114783959) (lf 14362001452))) (node (node (node (lf 1105927) (lf 15302516836) (lf 1105927) (lf 1105927)) (lf 103366241173668) (lf 123709890978005) (lf 3522841)) (node (lf 99516071190675) (lf 140200551866527) (lf 13134568226422340206628) (lf 3375461)) (node (lf 85837127663781805736280084) (lf 1925325) (lf 138554371817700) (lf 16912449543)) (node (lf 15369412773) (lf 52232641470487) (lf 17114816747) (lf 125356405981236))) (node (node (node (lf 13490004101) (lf 123159664394326) (lf 13490004101) (lf 13490004101)) (lf 31339772813337) (lf 1826911) (lf 3522869)) (node (lf 7822122132367603810436) (lf 46734143692805) (lf 108203214782563847118798886) (lf 3441009)) (node (lf 4228112407) (lf 647239) (lf 974947) (lf 123155503644696)) (node (lf 11208532105) (lf 6510288983) (lf 115457101795695841518534718) (lf 138550679928886))) (node (node (node (lf 5435957257) (lf 138553901154406) (lf 5435957257) (lf 5435957257)) (lf 33539064504365) (lf 53332690051105) (lf 3227975)) (node (lf 100615985488019) (lf 8412634141899923931268) (lf 7047274569) (lf 3219847)) (node (lf 10625756950164884652048) (lf 6107603027) (lf 2056371) (lf 117658213859356)) (node (lf 11068532865973856059428) (lf 123709622509769) (lf 3187075) (lf 1597519)))) (node (node (node (node (lf 2483200005) (lf 125357748158536) (lf 2483200005) (lf 2483200005)) (lf 12550824099) (lf 16846119067) (lf 3244303)) (node (lf 46732801122323) (lf 1564735) (lf 15504023779) (lf 3473751)) (node (lf 1269787) (lf 114912455598217) (lf 1941613) (lf 1105999)) (node (lf 29140078338083) (lf 121510330785941) (lf 16577650871) (lf 917548))) (node (node (node (lf 581639) (lf 1695856) (lf 581639) (lf 581639)) (lf 103366241058964) (lf 139103053766813) (lf 3277089)) (node (lf 117110136283283) (lf 1548449) (lf 130307766132933) (lf 3506533)) (node (lf 121508719730843) (lf 1679437) (lf 1957999) (lf 85772107743256)) (node (lf 1368103) (lf 103367511432038939215052822) (lf 16846119099) (lf 139650057355316))) (node (node (node (lf 24740957888517) (lf 138552827412566) (lf 24740957888517) (lf 24740957888517)) (lf 1531963) (lf 123710025195735) (lf 3506487)) (node (lf 30238247673875) (lf 97926681079912863791333380) (lf 9076870068535266394310) (lf 3359091)) (node (lf 14966595743) (lf 1695943) (lf 1007699) (lf 138548666662936)) (node (lf 1351817) (lf 53332287332425) (lf 1148555360443547838) (lf 12482895930))) (node (node (node (lf 1812111379) (lf 139654889193596) (lf 1812111379) (lf 1812111379)) (lf 68723570860077) (lf 123710025212113) (lf 3424585)) (node (lf 7895918115861830975622) (lf 98531217785703672605851654) (lf 7584161865) (lf 3359103)) (node (lf 123705863954585) (lf 14698586323) (lf 1126035161941164210) (lf 10469900316)) (node (lf 1466419) (lf 123709622493337) (lf 3285391) (lf 15033172035))))) (node (node (node (node (node (lf 1335429) (lf 15436636262) (lf 1335429) (lf 1335429)) (lf 3959873587) (lf 1794139) (lf 3416479)) (node (lf 14161191059) (lf 11658900734477227884572) (lf 1013431976714764448) (lf 3244363)) (node (lf 84628054252196339615170568) (lf 1646665) (lf 1925227) (lf 10201653272)) (node (lf 15100813465) (lf 1744981) (lf 974903) (lf 12482723884))) (node (node (node (lf 13221568645) (lf 14227767375) (lf 13221568645) (lf 13221568645)) (lf 11363464596172608782372) (lf 51133398294557) (lf 3490067)) (node (lf 46732801155093) (lf 12819325111) (lf 15772442787) (lf 3244383)) (node (lf 120407194837147) (lf 8560262142083443753096) (lf 62129722662989) (lf 15033491552)) (node (lf 55528357404677) (lf 121510330671253) (lf 8523833403) (lf 13087703092))) (node (node (node (lf 1122313) (lf 117661971955796) (lf 1122313) (lf 1122313)) (lf 93696104703966975552176150) (lf 123709890863261) (lf 3326247)) (node (lf 117108257235077) (lf 811075) (lf 1062977070777794724) (lf 3539303)) (node (lf 8117288054694580748428) (lf 14832738501) (lf 140203773485287) (lf 10201096216)) (node (lf 10847144907794593103878) (lf 9076798002144061472918) (lf 139104127525053) (lf 13893025846))) (node (node (node (lf 647215) (lf 138553498501216) (lf 647215) (lf 647215)) (lf 7010609527555859234970) (lf 140202699612375) (lf 3244349)) (node (lf 84023517438318590189256710) (lf 117111478853765) (lf 9076870067985174806694) (lf 3408249)) (node (lf 14966579351) (lf 62128917192777) (lf 13651140118577370775602) (lf 102265050841116)) (node (lf 32438747504683) (lf 5973385241) (lf 1040481) (lf 125356808634426)))) (node (node (node (node (lf 1335443) (lf 16913031292) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 14967087323) (lf 3547567)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 1859683) (lf 3391829)) (node (lf 119307280507029) (lf 99135754527523827993837576) (lf 15906726115) (lf 1105964)) (node (lf 11476967587) (lf 12544200349672429731908) (lf 7986798647) (lf 647212))) (node (node (node (lf 13221666949) (lf 15033172047) (lf 13221666949) (lf 13221666949)) (lf 11363464596172608667668) (lf 68725718556749) (lf 3375385)) (node (lf 46732801122309) (lf 17114325175) (lf 59930430971973) (lf 3408225)) (node (lf 981871590655615122) (lf 12175328519692063703106) (lf 68726792233005) (lf 15436144742)) (node (lf 15369281699) (lf 990909030104334484) (lf 16980599019) (lf 116560312827956))) (node (node (node (lf 9740205138888510980100) (lf 14227996756) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1107989974220161174) (lf 139103053652125) (lf 3424565)) (node (lf 117110136348821) (lf 1859779) (lf 57731273252903) (lf 3285391)) (node (lf 1302559) (lf 14832738445) (lf 7584194665) (lf 13892780056)) (node (lf 127005875298467) (lf 48934106603593) (lf 1139548160517701820) (lf 125356540198966))) (node (node (node (lf 13825720454) (lf 138553766936676) (lf 13825720454) (lf 13825720454)) (lf 9224218816401005428890) (lf 9371954918371161129118) (lf 3195205)) (node (lf 100615985504407) (lf 125907840311429) (lf 57731273498697) (lf 3506553)) (node (lf 18144022470681) (lf 123159329751244) (lf 2023603) (lf 10469629980)) (node (lf 15704875170) (lf 123709622509781) (lf 925793) (lf 139650460008506)))) (node (node (node (node (lf 1089541) (lf 116561655005256) (lf 1089541) (lf 1089541)) (lf 12550856883) (lf 16846151899) (lf 3227913)) (node (lf 46730922074131) (lf 16980091037) (lf 7181492323) (lf 3539285)) (node (lf 972861642219094152) (lf 110514274869385) (lf 16846282987) (lf 1597575)) (node (lf 12013854883) (lf 119311307530437) (lf 17114783927) (lf 15033172012))) (node (node (node (lf 73735) (lf 15435874383) (lf 73735) (lf 73735)) (lf 103366241173652) (lf 139103322218715) (lf 3490077)) (node (lf 117108257235091) (lf 140200551833759) (lf 13134550210374361710628) (lf 3391845)) (node (lf 85837127663781805736230924) (lf 1794243) (lf 130307833233612) (lf 16912539772)) (node (lf 15369281669) (lf 103367511432038939215151174) (lf 17114816731) (lf 126455917625396))) (node (node (node (lf 13490135177) (lf 125358687682646) (lf 13490135177) (lf 13490135177)) (lf 3825655861) (lf 105784551419033653416149022) (lf 3359031)) (node (lf 7822230220957683957892) (lf 55531042086981) (lf 108203214755541699262988326) (lf 3457393)) (node (lf 10805829787) (lf 778319) (lf 974931) (lf 125354526933016)) (node (lf 15637733541) (lf 5973401673) (lf 140204310257855) (lf 139650191573046))) (node (node (node (lf 5436088337) (lf 139653412798566) (lf 5436088337) (lf 5436088337)) (lf 33539064504349) (lf 6510338081) (lf 3342663)) (node (lf 118209782145171) (lf 1630279) (lf 7584161893) (lf 3391869)) (node (lf 10625756950164884619280) (lf 5704933395) (lf 1859795) (lf 123155772080156)) (node (lf 11068532865973856010252) (lf 123709622509721) (lf 3195139) (lf 1695939)))) (node (node (node (node (lf 4630683653) (lf 126457259802696) (lf 4630683653) (lf 4630683653)) (lf 12550824083) (lf 9224371956933029675162) (lf 3260687)) (node (lf 29139004497941) (lf 34638576148527) (lf 15772459235) (lf 3490135)) (node (lf 32437673631771) (lf 8560262142083443769540) (lf 62129722712165) (lf 1695879)) (node (lf 55528357404707) (lf 117112149942421) (lf 860249) (lf 16912449580))) (node (node (node (lf 1122439) (lf 16912449615) (lf 1122439) (lf 1122439)) (lf 1499191) (lf 123709890928845) (lf 3309861)) (node (lf 86321931657349) (lf 12752224416) (lf 1062977070778040516) (lf 3539301)) (node (lf 103914654638229) (lf 6241755205) (lf 62129856929895) (lf 10200907800)) (node (lf 30239724199971) (lf 9076798002144061571270) (lf 2072701) (lf 102266795671606))) (node (node (node (lf 42334217805837) (lf 139652339056726) (lf 42334217805837) (lf 42334217805837)) (lf 94902964506261946789871642) (lf 140202833862875) (lf 3522871)) (node (lf 47830433718291) (lf 97926681115943859833552900) (lf 9076870068535266394278) (lf 3391859)) (node (lf 10671579287) (lf 1827023) (lf 1007667) (lf 139648178307096)) (node (lf 1908901) (lf 6510288981) (lf 1148555359906676926) (lf 13893058618))) (node (node (lf 82814444134824463330082835) (lf 33538661785629) (lf 123710025212065) (lf 3457353)) (node (lf 7896026205551489900678) (lf 127008023060679) (lf 128108608659657) (lf 3383707)) (node (lf 15100813471) (lf 14295916691) (lf 2023543) (lf 138548935098396)) (node (lf 3691421747) (lf 119311307448473) (lf 3293443) (lf 15033983072))))))
set_option maxRecDepth 524288 in
private def p2446896 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x944075801493e710044bf49f186e60f442c285a30ae208a4325864d0ca61844303860d0dba1b9c34a85670b4224ac25684e905a212fc43849ef84ea1e824dec5ad102621144be85af0ae626f2344c1c9049917f619785fd0d1118ce358863293db0ba4261455b8b82156c25a49eb933206dc0f184c109860d2401382f282fb05f403749e98b0e095c4f3c3e90b41279644c822693ab10ec4ea49e3814e08ba4f0c6ff0d31277e10b82a704d52776140822693b7020c209812e922f0a2448b46698c3e1b3c33449d9836e078a315c15d00dd02c600080b10be61bcc31549bb8ae626ea4ebc2eb075127561be83ae93a30a5447b49cf893a0b9427f84c293770ea42d785b105d60cea4ccc1b705e2130a18ac999062a1db427e877c91cf16c42e4451b8bc61dfa18ac9c5133226ec3bb851b07ea13a43b8876b0e16239c4e78315060a128c3be84f70ef214c425f48e793761ddc3b8876b114e26fc4cc88e70ef213dc3be48e78b5a26644dd87770ee21dac38588e70efa13c43bd89d1136d146e4cc89bb0eee13a43b8876b0efa13dc27887790ef627442f585e50efe1e042d681ed114e17344738487057617720f6c5ad093a151c29884df0bb6146c0e582ab03d9274e15d85cc93a3164c4e649cf9332273c3bd84f10ef9273e4cc84e90946273c26e8593137d273e2a389be939b17943c049cb87020efa4e4c37d0751271e24f84be9387031c1d649c180a60b9c19149bd915627024dcc2af0bb526664de89b913321df24dcc9b9137f1e042f2877c937316841e589b90eea0f541ed83d10eee1cf43b989bf138611044e2c77f0bd61df24e1c187090d270617083a8937f16844dc877507aa1ddc23287710e1601ba4dcc9b9137b1ddc4ddc5ef0ef926e62ca87710e1611843be85eb0efe16b44dbc89b0bb926662f287810afe16142c387750eca11842f5877f0d070abc4cc45f58bea1a0c19743898ace0e2425949b5892212d24d9c3050a060c024d8c161025926be17f895f0aee138a4d6c373077101d61878075061926ae05383e5045215941c949a98b4e09824d3c8b3044d269637d86918dd61a424d1c58b054609124d0c2e5097d267e17f83c8933b1a1419749838532260a31bc60d0c6d266e2cb824e933316b42ee42b5856a01ba4cbc5e70fdd265623085950bb9264e061844d06f60eaa302c6050d1526460ab893b04d5263e14885cc931b0acc127498b87fe030c08949898b5a17324c3c5770755261605c8236930708dc11a80b9112526062f6877e92ff0dac246497d8b5e16c419d497b8b5a25e62268977852e17324bac89b057d25ce153824e92e3236c1c9496f893a12fa4b6c51d084217224b5c597056e093a4b4c349068e17224b3c1cd03c525962d685c892c7164c2ee49618b7209c24afc2ff0b320f124aec37f0759256e2f2875e92b3093c4abc56904d525562f5875a92a70b94261495183920864128494f91c608aa4a6c1ff04ae08aa4a5c49109da12da4a4c2af0b2e176a4a3c01505920b2c1914945916612da4a1c2a900dd250635d86d90d2524fe2b78252927b072410c824a9277056c03746398c1e18e249cc68f0df21b4a324c6d90c9124de14a887e913b227435b49358df21ada499c1ad046924c610982348c5b0df41d546018c0218b2497c5cb0ba216bc455492d830e044a489c5770942244c1d6492b87a20dcc1c949298b2a0f0a493c5ad1145249621683df0729248e10a80b5046d248630386e70b41247e1ff80b7022d247617184c492370e4c48cc8a90dcd245e10882348ff31fe400a49158e4220a40374913816e005235cc6eb0d7124463ec87150029243e0da823c91df15d4477490d8802061c08c490b830e1232484c2950ba1241e28281b503c524162ca85d891cf16b422f85c90a62239a481c3470ba124060b1812e8caf195c37f862e8c3701a4197861b0dea1a1247fc1670bb923f6126825102ca03f247dc577072e130a47cc44d0b9923de2d685ca91eb11041d548f386f60f12478c215017a08da32fc60f0cbd1bf637f86fc91df08d411b80bd11251ba637586e891db057c04480fa91d70dec1e148e9889a173a473c533067520661ed881891cb08a4471c60f0ca923861bd83be91bf041c46ec64d0df218c246dc8c70ca5236605b837f0755235e36e856691ab01a402786190de6184a311c0690c0a188a469c11d02d523460d28226919f05fc03748cd8caa168430786f091970b441c948c98c121bea463c60d0d29231610082288def1be437b48c3836a08e2460c8bb0dc922fe14a85cc917b1ad4360c6ff0d8122ee37f86568327064c25448b9826e04d402e8121023e22de00080690bee1bd430d48b5800217ec2fc48b38ca222c636c86ba915f0e041e448ad83fe08a2455c43b08960cea454c6f90d1d229e21b844506752296000832f0bf21b8c34348a388821722450c2950b95227e19c84528c131824327460380021814301489d8df21b9a44dc2b100dd226637388978df2193244ac5b50b6e0cea449c1ad03660052448c43d089e0cea447c3b90aca0912446c88d07aa0fa440c488d90aa0f5c40d488b87aa0fac3a94889908e0f5442448878796221c42a884907ae0ea4172881a910f0f2c1ea83e91032211c442c2e50751220e440886b09e221b2440c4f709da21ca43fc235046e02d406281ad0029) (ReplayFast.packedGroup 6 0xc8a477c49709322292462c55d072122de0ff89dc9157038406e88b690ff07fc11546bb84f2231235bc2d3140118d62b283908c1717044d283908c0f038c2c882448aab0be426b45518b5a21142d78813034e214c455897d0b661fbc2b9857110fe1d7c4f888690aa221c429982eb137612fc262892f075e0f2c1f784e9033609cc119885f0f7a096c2c28201130515462d689f110d221fc3af88450b5e204c0d38853115616cc3f785730c6a1ef44f7855107560f2c1fd83ef104a217c12d8a090b0a248449b45518b5a069c4298091142226f442288130ae621fc477892f12fa16bc45589f110d21adc09f863507520bb406980810ad216c41a0848502ba11c41e282f705a220943de85b30fde27bc100875f04b60fb450482290c9a1944303860b0cf61b9c35d830d0b421554259855110f528462d686350f7a16cc3f789ef040227c4434887f0ebe069c42983cb07f60fbc412885f04b628242c2889291df16b42d785b30fde204c422897d0c6a1ef44f7820113e221a443f875f034e214c4558573069221ec3d083a9034a0f2c1f7885f09ee096c2c289828c6b16b440981a710a61cec14a88ee8c1f183c31a49f789ee21ea4f8c5ad13ed21fe2d68813108a25f40d388530b5e22ac4fc818710fd2796459822c930727942d04937840219345084893919a08a235bc5730d6d21fe2b983fd0d6f12341a083a88263058c098460d81e6045a0d3c5ad034e2094306873b102615d414a887f0dba1d7c11a887103361e8444987d707ce09642c3893709d2140c2d0887b0d6e21da49bc5ad0c1a15d414a823511261b7443888130e76066c3d0887f0ebe0f9c3eb82590b0e074c42285af0ae215a443d854b09ee14a426f85a1126e21da449c60d052a15d42d6823710261cec11a8893010215a450b46b78dce14a430386b7136924de44e89b492330d141a185d0912316141b985a112320e4236ec5750c2306d411a45f9869613120d3c60d052a16b4409884512fa069c43885330c1a15c42e88347036a13120d3c4fb034d148e4f886070dce16842aa8557096e25041c9438988420e520d3c3e305a618342d68813108a25f419e873b10221ce442185af126e069c0cd889307121b9c30386b70bf212e43c0851d11220a642e8438987c615d42b485a1140a161c2c288770fae217c0e68a0a834f24dc1f182d30c1a16b4409884512fa0cf439d88110e72210c2d185750ad2260c11c878101221e840d385a1140a161c2c288770fae217c0e6825101f201ba0d3c6e50dce184430386dd0d1e1adc2fc8393072a069c0cf85570ac215941ba83770a460e2249bc5ad0aea204c39d860d0ad20a5449b8237046a1d7c449825901021f5c50bc1d304a117ee2c387d68bf31adc34789f1096e02ac04d856109261254000838f0bf2109c2fd8a138d0e0cba291c523114927c634786b713e1280624884b293fb03cc1e2447588ea041227cc2d309f212e24fdc42d123927c625b8561072524761ee82d30729229e16883948c1b16b43de8813108a25f42d987ef0b5e15c44f8885f13f618344488a01052e229c37386070c9a284c50b819b13fa24744384a17840227bc1134a1583020532509c5b30b5a1fbc1008813108a284c4be48a78b5a204c422887b13e2217c4fd85b30fde08044be85af13de174428e853310e21e8427b81a5044e194430586bb096a15542d085ef07ce21a4453875e941f160c43b4a018b5a20941f18813108a18343de89f110be27ec2d987ef040225f4500887b09fa168437386070c9a283c509c53313de21c4508c8d10f41283e2d6860d102621142d78891052e1742506c5010981282e07b8250940f029c1c94a018b5a155441288130b5e211444889f110be27ec14b887b09fa17442d985ad0fde0804409884512fa147429989ef10e21e8416981a5134e12ca306c5ad0f7a27c442f89fb0b661fbc1008813108a25f42b8878104ee02b4114864d0ca6181c30686e70d2a280443b8a07104a0f8c50485a10aae0e4c16882d310e214cc28084be941316b427e887a940f16b44f8885f0a060bfc2d688450b5e15c42b4854b09b928062d687bd0b661fbc3c08277015a08044f8885f13f608a432686070dce160c500875f07ce1684278887a940316b43de89f110be27ec2d987ef0f0209dc05682010452193430386e7140a2094409884512fa16bc50089f8940b160c1f18a0389ea1682500c813108a229a4ffc0f3049d27ee2d688450e7615d42b4825704b61f5c3af80f3049e27d6156806e93e316b4409884512fa16bc4f88091015a029c3c0875f112227ce14b81810ba20d440a649f18b5a16cc3f78813108a25f44f783d10b0a08044f8851d0b8614cc43d88710f4213dc0d2822d0c9a1944303860b0dce1aec2d084b90bde096c16988690ebe27cc41249f18b5a27c44fd887093e316b42d987ef0402204c422897d13de27c412d875f04ae1f5c1b983d10b0a1cec2b889f505a20b8c1a083470726209434686950c22183434c8653045a066c260850110f621dc2f782f910d20edc0c38455091127ee2d685b30fde08044f7837307a227ec1c986950c1a194c11689fd834a1e824fdc5ad0b661fbc10085af102621144be89ef13e2096c3af82d3104a229c4fcc86913ef17bc43d48a7914e27ce0c389f293eb15d42b88569098a12fc0d781d7036e)) (q (ReplayFast.packedGroup 6 0x114165430586ba0c12180c35d06010c0e1ae830285fb1c7c35842c386aa0b0a17dc35505f50b0e16182fc85f70b0c17d433b8e2e0cea009c01306750026004833a8023004419d40159016005237ac7ff00291bce40780148dd71d2400a46e38f820052370c7a700291b7e3fd80148db3201c00a46d78ed60052365c80300291b2640980148d8b1e2c00a46b38fe20052358c7f700291ab63fa8014866f0cdc00a42cb85960052166c2cd00290cc6198801485930b2400a42cf859e0052034c6ad00d1000635680008d571ab4355449b8dc6126a33ac6e30ce919be37a899c8bef1bd42fb466b8dea19ba320c6f30c8101fe335807e8cfb1bac33e46278df2189a331c6f90cc51876358861c8d3f1ac434f46818d621a02312c6d90c491a8e36c86d68cff1b6436246298db219fa206c6ff0819188637f86208acf1b842b346278dbe159a285c6c90a151896365850a89371acc24d440d8d46103203fc62900fd1886312807e8c3b189c03f40698c4201a22ffc61d00d100062ff8000917309ec45c499186be145a4b5c0410d7522ae2c68a1a807300e44554913801227aa0f6c59303d915161ac854491df0b1c477489187a22242036c06d132123561678912910f28e44434037806e23521dcc3d307710ade15b896a925f0f9c49749af8b3226ba4e0c44f13e5256610b8958937b0df44de49b587fe27024d9c4ed1369268e16589b2920f081c4d141c580ae241a01dc03b0389071e01d81c689370b1c24d42dd85820b7222dc35708b5115e1ab845688b30d5c22c42df85820b7a027c037009d013601b804c85fb00f417e42fb807a0bea073c03901cd09b61ad826c93b70d84037462b86be18aa179c2c905e5016601f805886db0d6c1b640fd808203f2080c041020103ee02080fa81ff010407f454986c215220e8c04303a1222651c888888df0d7c23742f585920bd22a5c3610a95064e167819289530b3c254447186be11c2236c35f08d90c16165830486030b2c180430385960c0a09dc13b13b523b602088ec94b311842434a578b320bfc26e43b986e6038c1dc492185fe24821b7c36f00d129562b584c48bef17dc00046658a7a1352323c6ed116212e2302c66b0cc90cbe19786050c8d198637f866094a707640884a5181ee093a46bc6ff11ad1b3606c81bd048d1a162dd82688a8b0cbc2a286850dea1b32527c051023129361e883e70ea5292e2ce80f9049d25ae2cb846512d629262ba85dc948f0dcc42d468f8caa1682208c411081e177232ac6f10dce19ac37c86550d1e18d631a8228948b15d41264a4380160104001803f01ae0442520c5ed10c928fe2f5879c8fb316ec28685130fb2176a51ec4fb0b411f662b782688c770aac2ef438b87160e3a30cc0690c321bcc31d46cf8a8e176a334c35f06b6122a292c041007e24321e3c7150fb214943f143c1878215b41e3461f8b320bfc1e342a5854a19a4034436f8d9e187a136c34306dd099e136857504cd17ee2c085fa94770f7c1f3875494730f7c1e8885488271044209826a946f16142c387ca946b095c12d8742827b17ac09e879c88a704cc229452587ea14921c5c561071612da519c373072128be04881149457093c077806e827b04f4507c5eb136f178c43d496389e213f440f49558b02283a44ac05702351aee15f816500dd193612b88ac8a4b1654230848b068622544db447b8ae6176209ec64d0a4a16fc111813d0b2e11ec3a487070e9e0abc28b85dd0b722254223829b119e0afa28bc46500dd11ee0c382af090611f423d889e8907165c2ef85dd06c215d428b824d039a1522240c2b700dd10e60798118827b19342928387027a255423e8481090616fc11186bb06860d6c1b6889b00ae0afc21c811a8d3317ac42d44398286258a09ec52512aa19340c38699113e100423d83f713b217841c385bf0446226c03782bf0bbe258c2238439027a28ac2a485170bba15fc51780d902d528be5178257146317ac3e94a2f8bd6208442d887306e60be450283bb145b27843724a2b8bbe151c19d85eb1015258e2ef829b0d2a16e44b1854893b317ac399489f89160d7c232806f0d77010401f81188d330f2c1e8848b06be1184232872300dd17862f5883c8bbf17842b485de8d2b0cd444f4687893e1302338c373077514ae296852b10d9193e02a89d88a4b1494326c5ed0bd62192297c5590aae285a292c25b014e0f9c14084210d32193432786530df21bac35886310dce1bec34a839507220dc42ab855d06e60dd42d085c10bd6178c28e852d0a5e149443d825b014e0f9c16086bb107621b442d832f0b2a1a1c371867114560b74410801b07ea041c06c83c2945713a416884f512de21ca35dc46110b51a66140842104521aec0fe85590abe15940ff860b072214ac34686ff0d32178c3f587d310f60a9c2dc85970bba093c22a846101b226b442d4a298a3207ba513c1b7098128961008279045917ce37985f30001288e37186709443177414e8242943f037408346178dc6185a50ec593094a15f250dc4f305f20c341db89e10cf128661b98a178452236c1c8468b8d160cba508c3e1014e042e08588dd045128260ff8246940315b41d449f1889a0eaa4f7c09f04ee08a24dec43b083d26ee22183fb076126962dd89de92fb08e42bd83ac926f0a4c11e492f84b6029c085492180ae) (q (ReplayFast.packedGroup 6 0x12c429383750725204e2ac8563153e16821e3c3c70fca17bc3f547e389262a9a129c9f500de03bc129471581e616741f988f2878f0f1c12d874504ae1efc3c3871508021f8c27d87da8e2b061c38a47e3834a09fc1e3825b0e8a0fdc20083fd0fc61f6c3f082d3015a2c4434b869311c622c458a822c8e2b1f7c38a89f500de03bc58e893d022a01440ec8911010a092a1e3c7df0e2a204c5858aa115fa16843f588cf00de17943f783c7163e226c2328445086e177c28689bc878f1fbc2a888a30fc20f8c1e883c70fb52c7e38a87df119e0f2c28b481390262c2e58587ec9027204c57ec4f70fd5204e4098afd0e89204e37389350de2238c3c3827f034a089c1178563012202b425a87e10a3a0ff422088130b912bf604f8afd0de2238c58f822e954316142c385810fc61efc3f7855115412c8628e8a9e963f09fc3c34a9f913a12d21e3c7e3078e2a7a58ec0ef02312c6e08d8159022d2c661d583a901220b444a2822e962f07342cd824c962b158c25b4b13834222d2588c0ad069f0b4c4954145829205141a78060961f17942a885cc9493179c2a849b98b2e26e41578597057e29244ed4b0d881e15242ec4b0b8bd61faa093c127083d237e1e980e303fe029c46f8a6088b31a9422c4af588422bd2584c16701f52c1e16883a88cb7163c07183d905f22c1c1dd85650ac2091c32d84d6960f163c350869d0cbe19fc123856309ad2c1623083bf078215cc1c180fb02ca1772581c56507752c062c780e305f219c257fc0c307612bf60d2878695f712cc539ca7306192be6454838e95ef19fc3494a4982b205745244af585a20eba579c023005a078a578c2d109652926524824e95df0f141df816715db020407d4aeb823602040804a7b86e60eda33cc30d09a61b0433c451f8a3e29ea574c37b07512b9e2b084d295cb128c2be4ae388760eaa570c2e713852b7e36084d28ccb19942ed4ab5956a05e60bc806e95bb0a545404657848e195c083469b86e60e441db88a90d352b6e401824695b3231c32e4ad7896625041c74ad5834a08ba569c2950c212b3611c897d042a084c5664ad1893a138a567c3ff07592b3617882c8959709c4134828b025d2b260d4822a92e3006400d8970832b06540f749ab912e22a44d54ac7805a03524b9c21712e525c64b8822a958b056407d465b8cfe196a561c3ab158300bc17a45178a2e121a55fc21904360b2255ec2e509862aee2bb83ac957312cc2b0838e81ef03dc1c1895e956f083c11c4a3387a628ca55ac9f5057d0a86150829f0bfd2ace1c282150af92ac637d869107292abe40d82ff10a902e606580b90dfd2ab610683770c4d2aae24984b29527081c0708a929553158426b4aa79426125445a4a9f88c22a7a0e7c59b094a073c26f4aa587da205a4cdc2af13352a8e3bb80b901961bd2394c83310021ca430d4aa1855e265254fc3f5090d2a761c0857c933f16644cf4a9b8a7e134a54cc4a109892a5e2ae85a90b560cfc3454a9583f6091a549c2a104892a462cb820f055e0932293c5270a3e12c4345860306ee025c1c94a8f9082004c00480110de51c5e414871693d716c42d7874f001227aa546c5af0b622a2e4368a898a662a1e41e80130012004400a49ad8b0a26b2542c20114c12a0e2c387a293d71d3c2d785b113d52a06107823694ff288c16e4a7d859a0b3c2be433f87220cfc1c946198bee190a206c3750246109c204840c858b102422b42c1858a0b041c9440986ea10241c841758c3205d253dc527142529e628f8493096929de17184ff097d29d62d785310b9d1c5e00487168c3b109c1c840db814e08040f481e703d6284c34588b50c460ddc09080db0c39268e00489a294e724d433d4a718a6614c4531c7ad14c529be28685488dc71f1c009800900221b8a317c9e10c5d0f861f080a1085a0e42536c1b913d929ae107823494d3152c26e4a67852e053233ac5ff0cea0b0a23ac0e306e60f84325865313c218cc46383b908ea0e424dec009137918861bb80dd0c41286e0048a1a94cb0ddc1c84a638026004400486e094c3029c1144a5f8a5213e252ec2130de5261610a898494b70f041e1804507020e0c00982cc947307ac4524a1b8022004c36249f3833608d24f5c01300221baa4dec013002224424d1c01300221b5a38bc0130e2d267630383b9053a11542ee469f8cba1a7c1dd49618a1a152a4abc4c309820d24179458b8b16090a445c5930a8e137240cc15f01120402409c5730755203e37583db0dbd202e445885507b61d52403c1ff0e3e08a4401c8970cb11ffe3af83ed10491fee3fd88190e951fee1eb83ed0ea51fe63fc875507da206a3fcc3eb07d21d2a3fbc3c10786166418147f5893e15f23f8c217056625823e0c21f043a0cda101c203040a22d23d3c34d06920eba3c5c21705661dae2dc82688e9315bc4ab4125928601bc09282668e4315ec1d7471f83fe0912272c1ff04851386270856b09c904ae09583368e2f004437f470b85920eba1e3c7df078d07b628081ec80db01ac03643b98b220ee200ac73300291bd639386f48de71cdc37946eb8e0e1baa371c7130dc51b8638886e08dff1c843fc46df8e461b7a36cc72f0db11b5e38586d68d971cac36546c98e761b22362c70f0d891ace38c86b28df316c44de46b186ba268a19dc71f06751ab638e86ac8597) (ReplayFast.packedGroup 6 0x6ac4674839835625d241ac1ab128501be0d5806e906316e410e8a1c85db0bb41d8482d87ca20b453045e18a021782416c8db16d520a61488b8a8fbf0ea401783aa8f8f0ea41d5896915811d3e45884b28bc312744d1891300b10d86005800301a50d7e1f8888486bb236c530435b875600bc55f42fd85ca0ec2124c44d0876112c49f41ab849220f45d4883d035613c427b8839106a0d742c98b92835706ac4148361107a0bf43a783e70b42179412c884517361f1a17ec5e1108220f41ad835f0bca21145cd8b95030e0bf454f41ab90621784420883d06b60d7c22084890bca21142a889d3035519a61078ad28c7724d45984625851a172a2a0c5410c490d865d78ba5108a0abc3e386e511760a742f0884106c20d7c31d87df040e16b45978595105a1eb43a7883d172e20e42788669106320c42f7883c8f5b0964303477184fe22b2334c5e110820d7c1ad8b950ee20bf433488b70f5a0ff4210825717552ebe41e81ab17252eb606c824a975723cc4144ba98bde20c217ec5e110820a54499892305fa2e9e0d98b98974b179441e40a3812a028c301435d86ba0d8424e850109b922de1ad835f030e122231fc257116d06ae1af83610bbd0006000863f03552e8e17c83b697430dfc1664b99818a08f249bc0c1126d27fe2ce89fe958f0a3c11b458b840e162a23dc29514d62b1c540424986ba0d7c1b0857f0b02160c2c38585108a20e43e3882d0bbe2e6423d85710492139a323c3e305a6191c2d04b9f81b20f22582c59516092e6e1af8361173519a60c38668973b23343104b9b855e177a5ccc597165d2dd65ba8650972f164c5974b95830a11242444b938bca21124c7c5b3131d2e460d785368d6f1adc3c649a7966206944d34b8f8516250c5aa415582aa041246ec5e510ed184e46e81048be717cc3094b8d833612d25c5c5b311f12e260ff8606970f172c1a685cc8b170a8c2c54b85902608aa0d0c0a7159206841154a65812e29923b5c2ab0ed52de622481a70b992dd645889b2968b0b4c1f18526929f253c3784b0d836208ea512c5710bb91a46296869091930a0429681a50b4a289446485c08d0b144c34246bb807e1aea580c46107ee121a1e6c42d015a0dcc1e68a16954f16ec289827091eb16dc553462184b61882104c097041114ee1bd88f48a6b14d419a853a95cf13cc5a24aa786722c32447c591111d25c605789708a2f19a428b440d8b56103254dc58d15cd03d600580f49227193c48949a38a02268a544c257154d237e12a88de93df0f3c5804621840227ba104c2090c411ade27786b693fb16744fe4a77893a29da4d6c3d11359282e2ce8a0a8173033c05c4a1b8a622a22445c4a311151e463c88a1a937b1f7c4de431b808a0c6a2dec5bb0b791ac602286b0860b01141824303808a0c0a1bbc84500122de217dc37506ee180c33b868b05f62a6a57bc29316e9159e303865f0acd0e4e248837305f20f3c16984d715ee0e4a5c1c56b12ad2e0606281b304712dfe58d810096fb15bc11c4b7b85ca0eb25bcc845002600443644b778c1e04125bac9851266032c3644b7386820db2565c49109de12d20afc27102be2b2a0c7c26f031e07ba5b8c4f305f22b9e4f086c115ce0eea5b7c56b09812db60e6859b15a12dae05382d307252da6153821704992bc628e8af096c3140c2cd81cd05fe2d84271464f8a0a193a5b3c505097d271e1728505138d2d9606680bb0dc12d8e294878295a3140456848cb8b5e12c629885ca891f123c2b088cb098506860d084b096c315e45af4b5d854e16cc5ae48fd967a23f2180c04506012d7e4fa8a4b00dd016602c81e296bb0a3410b89df134a093a5adc297089e1742598c1a50a522cc25acc29715692d5e12d82590f452d560bc82be96a7143429c4b51800e2bcc01784c3093a07425a7c4a50396137a2aac4ef092215525a6c25102ca09325a5c02f05e51a461698690856716e415985da8a1714fc0f5850a96930dcc21980a10c152cee19a8b3a968f14dc2e449e58a5206944f28b309573086c07e46918b821bec34886b915712d1616984910d6e1ad457d86c10a9a134a5a1c37f168215ec11c4b41835a06cc1664b3f875a0eac1a382f4967b010402182508a2b14542be468984321a22554caa907752cae0e6825084f309e43dd82750f3d09e613c827d0f0526960448b2a824b085c153828b049e09340e4806f024a057c4d281ee967306b40d986c89267084c49940cb81962ce259dc33908a12ce60d9823c966f10842e64b3587560ea405e82c89667144c0f74b31892213ac25a40f5843627d407a806e965f0d841af85d8965b1f4c12a87b889ab124427584d481eb03d41274b2b82be03f247ac3ef11e92ca622f85b70bb92c9e2198a32964b08641654b23815a027c3a84a0b8436282a4d1c49d036e06bc16584e286370c6c180493f8ee2268a125c93f04952c7e2f78b158bca21a2588c15700dd16f62d985bd151d2a762db8595153911ee1ae835f06c2165423d83c88bf30d442fc4931836224c2585c27b04c522be19b86df059601042ca88ae9543004c5504385870a020c20f4afd802200240694aa783fe161c4c14aa18022002419d822114f92a7e2d6836106be0d6c3b8883d0f5a1f1c2ec84890b2616542108441107220b4414825709e223ce05688908a4f0e4c2b084b28963)))) (q (q (ReplayFast.packedGroup 6 0x1bd25ddc49f17752b8e1be8ae297d314042614be783661bca2bfc239036a15fa561cac315d12f961ef84fb071506260c481c6959302bc5644be184d22f841374be3818a00525f0c161025d2f7e07883c0976b10ec5da4bdd815a22b25edcb93075d00ae01582f4958f08445634bd98f320b4c3c64031967e00c41d646298c521bb25ebcb1f10c9268e48f80c70595259e0e6859b0a02268c4b34bd580ae2f4e17285050645289e51382f3097d27c606189f0876f0dc41db4bcf83ca06625e5c28f046927f62bd8b2513f901ee1bc807b077517a62f487b8979317a400a4bbd835a06cc37a403b8bee190c01d4bb1945a0ef2385c2cd0e1518d644b88a90c692e5e21688f2972b00fc0374a37878e1f9a33ac3550ce90e2e169893511520e2c48e49cb89c61384251854a91b7236c117457f847206cc59f430f817a034453e40f7861e2ee42c185870fa203dc3ac80f312aa15fc157824f11f22f22187c58701ee15fc5e58b95061e28dc3a1846107ee272c0c38a5909161ac61a1836c861f15fc5e58b95061e1184358430f9796161407b8753055e2de447c80ef00dd0136187807500992e562c38b95177a1f324e5c3f905fe015c281892111160c941a086e308ce272a5cacbcb01ee2f3c5ca82af172d0d762bc81cd06ba2ec234cc69910b92f4601784c2972b16145ca85ef10a92f3e3aa85ef0eb52efe13985cb0b9a14c43c28bbf04fe1d92552c00900262a9249dc4611582151c49d4bcd8b6a16dc009493b88c224a41e08381008a05f45808445001224ea5e5c58101ee1d7c2fd873b0afe2f122acc1cd0ab22b44592825093870bc44e14bc98aea2f1e5e385dc8d9f16d43674bc788d601ba5e2c1cd04a52e5e0798b79839a092a59ec17b00dd2bfe2db84670bb1264e1f9899295730b8c2614aa580221baa518c11501e201ba4fcc0090022004c36549778b5a11845608437088a151c4ba48b7889a2bfa416c5b71725120659e848110811b6614e853d08aa177a2acc051039a092c57988b702210d76280891281ef096c2bf835d0b06161c07b855917721f4423082af0bba1a242ba86d912d515662c3857f01ee0d7408189f908c21ac42ac8a310fa915662bf81030b020d742c380f713f22a9423086b10a5e1f0c11185570ab216b409f89770f9220b43e74aa588c21ac455287d505021e12552c4610d622a943e482730b5a265415587bf16f209dc3b24aa5844604fc47f87d505061d924fcc57f13f228da07bc58101ee2a7643e85eb10f503de2c08a9d10a617ec4aa855101ed2a762c085fb0afe25540e68b690fde040c2c2885f0e762a7c5528a9d10e220942ab855910592a9639d827304ee250c3c04a9d839a282c54f85e0948b0d1425f49f9839a0abc358824b049a119455c48ff87de06142218a588d6307341578a450bb914be1fa8a9c89cf0f9c552442b89ce1ac426f435b8a8e128c27340f78b02161442f873b06ba15fc22083ef06f60d6c57487df176e129416480f70f8d0d762bf89f911fe160c2c3835d109a1f4443180a707ce0abc34486d9172e14bc215842d10ea1dec14b8bc2972f0abc34486d904e62e5c5e1c5ad13711b6600580030db10d762c3858511fe27e4081857f178a21543e681cd055e092c5058bc300822a7c40d85e106b92f162c38bc517792f065e08850978b15fc0e689f9055e09342ba824b008217740b3806e978709cc0e682af04960934020857513712f062f5884e977f10f422786e291ff27e447f858310c62e5c2c385830fa215fc15783eb177215642d689790bba1dec3cd846b013e05cc13f82290ca618cc08280d90496010c0374125824a010c5b44bbb8a6213125dcc5830b0a216247fc9f911fe161c5dd8bb90f992eee2c38bbb177b17bc3e94bbb93f223fc5dcc1cd055e092c02080f900dd23fe4fc81030afe28dc0e682af049a092c2ba821b11fe03f23fac5b50fe92ede280849d13322ec42be4bb588962e6a5d9cbb310da13ec4104bb389fa13dc40e4bb1839a2c9456849f98b0227e2592c21b16492ebe008801497570f2c50b4b05887e0fec4bf4a9d85fe2c124bbc5870b0615fc4bb8b5f175611844ca85d9055e0ac415587d1093a151c371843707022a7420f808d02592eae2c285830afe28dc42c82af12922ca42a38ba896bf11145af4ba98012004400986de92ef11244bb435b88820dec1f7857d06b62ba25d2c29716f12e6e008800900261bd25cbc8750bda218a5cac58510b52e4e17882eb171f0cec5c5c01100260b225b5c0110026002436c4b6188962d7e299896496b312842be498d842e263209fc5ad08c20dec1f784410a7624a43ef85cd090e020409f80d296ab02040694b2f85ce0ec2588c0130d6523e6020804304950f962a888f886bb155c2ac884906ba21241f2886096132124224877295fb21a42248780958316b42ec43e587ca2daa472c09111c92ad62c6885c95432c241df435f86f60d7a0d5c1ab171d1aee0d586ba953f06ac5b04a5b83562c42129c1ab04a528ae0d58b5493eb06ac5ac49d383562bf24bac1ab154104960d5812481eb06ac07a496b83562d7a4a1c1ab156905e60d58178801306ac00440118356004249dc1ab14b5004e0d58012919f06ac4fa48b7835624ea240c1ab09010ad60d582b4913706ac44d4845835625aa420c1ab145505f60d5817c907b) (q (ReplayFast.packedGroup 6 0x4fc29d8441130e0eac2bd856d07620b942a882e1160621ec173837f0d92144c28687a110e20b442a888bf0b9a1ef41398297051a06943c087ef0402063443b849109d6251404f875f030e123418e811a827f11041fd85510122319c631813f0e7621ec3de88a30b9a057428e8273051a31943f787a10a1e14c4289850d040221c40d2822d0ca2225c45886e7166221dc27b84b905a20f741d48ae90af60dfc3a7825b04ae1d7c0be87d68e9f217c43884f70f7a03dc2d083db0ebe2cbc364818d98960634215415d88820fec4b4897f06d60ea4574815c827f04fc22083fb1146061c5828c650a1a0d861fd818708822964243846511b22524080848d0a4a046444d831d07ba176a09fc4410b9a02441fd897b13a61d3c632813f05760d8428b474f888217341fd82bd12fd04fe22085cd051a25ec09f88a304e6143436789490bb60f74168874f0e7e1d043ad87450eae1d6451a8b31116631623a7cbb90a3a2d5c3a787b70f721ec43da849109d60f6c44e474f9772147461f8b9d11021e743cd822909d612443a78650910330fc5ce81a511a21944458888109712e7642b87790fce0f6c4418b9c98d314346324c3189ee30c244ec5a1113a12ca633c44107f60df444283390666154429b88a298cb0cec009800900220b2416683a898c711042a888be96072b8c1d5856d0c012a6e2b985b10b5e0ebc3d3800905e92a5645d8a9505491b6607189e116062a6c36c83bc928b25141164c61810609aa62fc02716fd31760f8819898b70f2c1d583b106f60dfc173880e974312744e78885133206bc5d0415d890a057420a4bcf840e181432f824304c206f45e74ac18a922b0260ec3cb07c62fa43a8453f8a7e307262cc201034a09d41134ac188be2b02461c20f1185274e172844107f6228c44283b10a6214cc1be89d298af0fac2d04a3d87da28f262ac333067214da516c5b30b9925061f78ae88377001400780e9037602d4088452392820d3a1eec56d08820ea21c5c4fb0417096c1f68982815f0ef451685a0813b03dc16983dd09f6168429186e7013a02bc49a820b07152dfe5bf8116836306e40d8482d875e1fd4416857c836306c41664c5382b203f2572c5b515c931460c681910499135e2c282f909ea135a627c8f117e931360e68b170af2138a589c2e30c01294610d8a50956f119c37c46138c2622b2214c3ef14b1108e1a68538871b2adc45641a983522c4a093c469024d082e2148423071a082a460c5a111821eb2625c1cb033131260e0800087030e0423383c2935703dc1f384fb05a616844d586e692db13ec2d086e7115224d44b64415882a11c2593c0a1164d229e21088a6966f2cdc5194c47899e1682622cb5f0a6225d2621c1a509f1310627485a0987f07fc10087be983f0e042338c1e95cf0be45734c3d868a0db261dca1b10d92c0e2c88b0292db13ec1698b4512da0e5261cc4690bb929fe53f86a6986f080450b4c3589f6168444e8b44986725a4299896e98630694617c81313052f365e685cc8823176c2e68411185b2e1c2e5850d0c01146628c85488c030cec3004c2b86ea0e425e6c9950b2a2e1c20884508c03004430044478efe111c433415586ae12da0a8c15102a92ebe0538c0b07a62ade0718612920316d42db8009179a2eba25bc35514f620aa0d9c1b3156d0b6620c8900814b029416c420b858e12da0f4c20b03d226a2611c5bb1845277605781a3045d080e45a8203033a2772614c76717fe2f2a5f1c92317c608f2613c559044a149a56fcadf0dc900e612182450386070401c4c25813e22b25c7c7df07520b845c74c238a2609ba5f4c5730b5e16c45f44c21843e0b2a60fc3c911da107a60ec49709a52c0e07188bb13c22c0a60dc09f100d2c0e5818606966b1f7c59a4c1981a202f400a40b9847a08d410980b897e30b94282895317e22af2597c0c7165d305e2d785c897d32e4c1d44b95818e0052595c05700a22cfa53ec0d1017a1baa490c59b16551806004801314f9039e322860101cd1f8e10385a7172a162a16cc2d907290a46148876085f70dcc17d438b87ba0e2a323c5990fc5156627d86468a43166c2ac450b8a42142a240c5970901155e281892085f7155c17d45678b22159a4bbc59912ed24ee2ca8bc68fc70fdc49d42c7858e1f8a5dbc59b176d1566280855896e316345b8450b8b52142a5a8c1b716a1201e07b8806930703dc4c14bc58b362f12490c3f912410e4e2c683928ceb12745f4403d807a19d2570c3ff15c115562c6855486bb15bc1ae471f81ee1c7a272c0f709c92ed62208bb495ff165457f498d8b2e2632367c5930d9d0d6e2c9835a982b0a5449946258b661892015c34b0055304e147878298230274102c2050451303e06280b50de5303606c86708953143c2544c0b83fe2982604c5330f21301e00880091621263e224898e972b09840e7c18b038d05f60e685030b3610ac0e782cf15e610040be8115023603bc5ca4c058a3a26ca601c43105ae0e3a600c1b1037200521c9c4ef07252ffe0d986d697fb0dcc1e8839097eb06b40d986c4979708445e5444f889e2fd2317c6710c5e041a5fdc1b3035a00525fcc2150d892fde2e685b30f0d2fd629985ce8cd719ac16e4bf3818a06e411e4b999266248c59c8b990d912fc606388d497df072c1654bed842a02d411c4beb9246) (ReplayFast.packedGroup 6 0x1be409f8a430e0d1f4639985ad0b9a1edc15d870f12ca14741468273055222fc38882570bde1c9c11f833b188a0d14395848d079630c23dbc5ad0e6622fc38885ef0e4e000c005800d0e761b5c01f82a904ae173413988ad0ca222c438789650a3a0a3411f89950f6e164c594833b188a0d143958c310796242c40747b78e66036c2a48b310bbe1cac22f8b5f06751cee006800300161cec3cdc6f50ef717bc399473b8e76112439b473b8e6e1ccc58782970e6f276439b403f812201ac01f8041015a027c48a870707fa24b2397c27717b91cb6391800d0006002c36484610e59148e022804106e20dcc29187228e5b1c8c022800d0006010400586c9034e165445783c90bb215ec6164713834e22fa291c59507910ace39d85e50e650aa639985e5001a000c00586c90e260abc47c40db8f3626ec4d187b705521fa442680ad0ef60244533886301b611244e042a993760acc42c82a90fd221344d187b710d6069453388630e5e21cc44185e510ee148c40f88350842224412b872d0fa120d6533886301b6100443985e510ee1cbc28a47e994ce218c06d818707fa26ec220848d10e6179443b8113187a25923acc3e315110ace06d8a6710c60fdc43985e5056621da154c2a910b21d6442688730bca1fa443a8a6710c61cbc43b81a7100b226c4ca47e994ce218c06d818713461edc2f1813d160221da154c2a9109a1d664dd80db14ce218c1fe818708822fa445184870a6614c44398b6b0bca117c43b42a987660c141c382a9103e299c43180db0802061c4d180570a0a2434191811b010221cc01785eb01ae211414b88748553268c3db82a904ae1f444dd88730eb22372154c9a30f6e20143f4820105520f3c07b8229112e1b9c2d084fd10e5201606d8a6710c6061c397854f13751d6653388630e5e1cb64c886828c93076412542a981b609cc5338863030e268c3db872f057e01bc1548b768a9f0a3441a82be85db16e42ed85dd05da28a41348267043e0b62176c00f043a0b641354209818e0bb20fbc4411459036e4dd80db14ce218c22081f714ce218c397806f057221cc2f2887712ca119453785de83ef17344c3855083eb1eb40718247053e071a06dc84d158a1d641f389a30f6e029c5e38a6710c603dc104819b0f3621cc2f5887517de2e242f285a113c621dc5d281a70a9e258c329865116be1dec463864903ea07dc02d805d00be036c5b5849f0a6217244538b6681b7299c43189a30f6e20dc402872d080e10dc06d8bd484132b143ac83e713461edc5e380f710e617ac43a8bef0b42258c43985eb10ea2b142f281a710ee2e243ac83e713461edc0538bc714ce218c39785051136265442c8373158210841048991142e0a343418c3e9583299c431875910e617945d2877b10ee2d7c4d187b7014e2bd44b287e90a6218845b586531582231c2b5892b05a2130a5f7cb890eb20f9c4d187b7014e2f1c378865511c610845428bd595ea1fa2562c86b0eb20f9c4d187b7014e2f1c07b88731106168437888e30f3614a45624b8994ce218c139820917112f1e3ac89a304b61eda21cc057167a10e2341c5970d052ee61d083a702352e7615587d911ed2e1615587d8958b06945c249c193820a5c56285cc803f0b7c00f802104592e2e1ff8bd488730fe421c4b8993461edc1398a2d16ef1fa413a879a960b0ffc5f84af58b660a342e64ae58b2a226c5e3438b84b613ec409838a911f08040d2838a89630dec1f983aa851f0a3c5164209888a10dc56284b116d5054e090820882a30384378860f0dca278445d810502a2054c4474acb81c205bc0824a5f855616e44ca49a393460a544ddc9bb10e90ace23085950e5e061c580848b113623d41a182b316d528962b58a248a47148c52f4ac58b6216bc5b5413b84222b1c5e582a90276308c0c749a3958a1cbc44d89a2958b1cbc15f806f02fe218c533c5ef10e529662ca85da941b034411e49d3919e0afa4ddc5eb10e5268e46e8872930f1794439497f8186299a01ec455007a0ef236cc2590b0613d417c86d88ab724d437b855a928b2bd425c48bd8b262b92102c2e51375025604a8204913b015c28181e291031274506411780ae0fcc2ce80f30e2a25444d181168a83169c0f5854082631064098406981c6029c0ff80f70d1a1a5c45d89e111c6183c5c482470ce208ac083810502a207ec00c8073006e01a417c864503111d3e07b82010b4e235a2bfc38301da0f122aacb3f075a001462f453b8aaa22f45654517842a02f42bf4515907a145a1eec3dd05061cf418a87750de2038c5bb43dd8bd61a641c6875a86c30f6c2d0431d8b6a14542ed42b38b6a177423e8516821b04340408ac4831b30fc113417d85ce0b845c5415d97e214145ea8999035e0b2a09fcb5701c6306a089c551027e057422088bf07f611044c383ab0ada0dfc1d882e505ce0b842bd8b03114614341ee85db0a26173408982af16ae05f41b0874082fb0d8451a411387f611041d882e504e6147417382d107560dfc2b6857b130e063408987b90f3a05f40d286bf11c6089c62c81ff0fd60acc3e9411387f611041d882e5031a147415d827307f60ec4246831d1136010400687110e1e044c62d8c30831b1cac0c643dd89d2220c4458bef09bd063615d851682fb12e4259819b034a12443628c4b0f3505762a888a307f6))) (q (ReplayFast.packedGroup 6 0x1e5c3f8817b0a9e1f9413a8865109203dc12b8bd70b5a0ac429a88f9052e22243bb8bdd112e1b9c2d084e909e213dc27086cf10c21774234894692d71a0c58f496784fe2b524b1c53112c9257e41e85dc92ab03bc1254195837a07343e6858b09ca1f9414e85b3051a09a40e981950a6220c24a3c7b7173518ee31d86c2928727843608aa892830afc0ac87f09277031448ac923002901be3f5806f122924b61bd84df0af9248610e821f002924561ee887b0bce07de0fb88649223178c43c490d889610ec54343dd941e21e2037c7eb07ba01ba001c00313a5153e001854e8873000c21c490b80062c1247cc00315c9036e00180da8363000c0d8417d800605f228ac0030a290576001815c91eb000c5f848dd80062cd246ac00316851c2e001870a919f000c5e148c580062cf245ec003146122ce00189b8915f000c49d471980061c62290c0030a410c3e001830e8357000c0d5470f80061c3a453c00314b5094e00182529147000c515489f800627d244ec0031681226e001896a911f000c4a14179800605e2445c003157d220e0018acc8257000c09547c180061f02164c00305910b3e00182ce866f000c19b48758006251a166c00305990cc600183308fef000c3fb48418006233a15ac003056920f6001889a9073000c420478b8006276a315c0030c551dae001883c8a6b000c41c441980062352037c413055616e43ec806f0ed6099c2b7857b043a087c2ee801505b2106406687a7150d01be15585b900de177c2ee84c909c101be001806f0a691d262f688788a6b0aac2dc874904d6176c10e8a2888270aac2dc878b0f7208443428535117e0d342098a868a6b084430885348f17213c3c5877d10ea21e409e800310f20aac2f68865030a1f6429c8351068a052c244806f82c601ba43ac2ab0fb228b41a6843d150d1e2e155878b0fa621d413f879c90eb02b4099825703fe2f7432988c710ea21e4441885b17fa108451648838556165417643dd8fd60aac3c587d304e60a24146828b0f7221e43be81ff07ba213c12b8875910221d442d43dd8fd60a3443c83dd10eb297c52043dd8fd60a243dc82ab0f161f4c12b8875051a21e4145877d04e616e42e9883b0e62216c1ee85ed0eb6176c432850d030e0ff42118539068a123243ac7eb051a21e414487b905561e2c3e981ff01ee0a2c3be82730ba620ec398856d09c2165442d825707ba1d6c2f68865030e220442783fd10ea208443b86f111c622b404887a706da227a440c0ad08660f4450c48758e6220ec2e987eb05561e2c3e9827305120a3414587b910f21df42ca885b04ae0f743ad85ed10ca15b42b7853507fa22142118875154d21de1eb8a0290eb1fac155850d0bbe058c3f8c00300dd0f760ff80f70206027c09f80e307b622b41ee864b02e205bc54a478b842e1e2c3f88877154d1fc62cb887710ea1fc243bc28b0b2e16e443b82d90bb921de044898c8f171e2c10b86850b2e21d60ca8b6890e727f40798a4e900b000c402486b81ee161c3dc820f0fa5218e220894090b30f9c2d0484d852e11344bc8a8d0ba120de13a888e85bf21b442782d105be27545dd833d150d20d655083c48a3323142e044c98992146206dcba101b520c644080da903f22f406d480f913a036a3f4c4c914dd1f4662680da8f6f30cc06d479b969e036a254c4c909511dee49080da8e772c5c06d473796da036a33ac67501b51cce4e580da8e5b259c06d435d86ba036a297c52f01b51cae4bb80da8c8f191c06d472789922552391cb7901b51b3e36780da86b70d6c06d471d976e036a2abc55701b51c665e280da8a43148406d442b8856036a30fc61f01b51c4641880da8bc3178406d470f953e036a383c99f01b5175e56880da8b57132447a459b94ae036a2ccca6901b5164e4b780da8a932abc06d454794ee036a292c88b01b5148e50e80da8a07273c06d4501935e036a0f6c1ed01b513fe4af80da8397072c06d42ff85fe036a271c54701b5136e26d80da894b129406d41cd839a036a270c59301b5137e2cc80da89bb140406d44a38a06036a24ec59b01b50f0627f80da867713242a441d189920742182c4e101b50c0e26f80da8567138c06d42a989ba036a0c9c4c9110501ae2648192808b128c06d4043893a036a01fc4c9060900d62648302801b0aac2dc8a588007000c39b400b83fe095c46881a516e9000e001800b001a1cec36b82a9008a010c03585af006a22fc38881ff04ae1ccc2f286c906b6036c01f85310e1e1cac13f89a6808322cc598403f806a305c0354035801a002c001877b0e4e110437f842100d61cec36b82a9008a010c02087330bca1b241ad80db09e200d438881ff04ae00fc479872314be11844888523078209dc5d540358e6601ac0228043001a000c00585e50d920d6c06d84f10ef61c9c22086ff08420aa42c3829513a21cb45ce851d0a620f44488872b092200d412c87070a4a2b9c38c40358552081c1b983d10b0e00d42d085ab11ae1b92035c00d0006002c035879b086e111419d40358006002c006873b0dae0aa42c3871d006a168444886e70122026c05588a9126a0e3c16b823d058e2e32035c2b30b5a1ccc45f85ef0e4e1cec035800b0b9a2594139828d025a1edc14e82bb0fd20cec3e883450bae12223f4c7110006002c006873b0dae0aa411f845f115e) (q (ReplayFast.packedGroup 6 0xac39287fd105e17dc30188a50002190c54b81eb0a82142c13d81f504c221a442a829d179901e629382db05ae1c943fe882f03362ef453c84b500f2158424a861d1149049601587b310ce0a5411b823d042a2ef2087c8f10dea2ef4506407b8eaa168442c83cb0ff2212447886f5177a0344173897c808300ac3d98867052a233c58a402b90ce22240158333067216c421d837d0082095c3e68b4710ca1c742f2886912921fa42e44041887616c42e4843b0b6208244328333067214dc1be843b0b62053408787cd039201ec1e5888713e2236458f8af5008101ee19c879710ca0ccc29b8125025e05340e4881b0876101c07b87250ffa20bc2d089830dca1bc437781a3033a22ec4f086c111c61a04456809113aa12c416884bb097a2154180819505f214fc186807b06ca22920cac5b10672065443484e104db20f461c87f0832b174c2cc856f032a152c18241c98666219419c8537024a04bc07b87550ff2168437888e3115a027c38a410f86660ce429b8125025e0df421d85b101ee043c3fc85a10de2238c114809115c6275420182f109761674445857c821f043c17884bb111615f42cb8b14829b07fc4bb87cc825f0df421d80f70a0a2214172835f07960ffc4ea85a101221bc4471822f115a08a40cd87cd0402254c3f2856b16b904961be85b109d213c427e8043103626644a982e5035e275437a80850afa138458f4117985e12e41e58b068083119c55b859513621772015c7971112219c01580410f9a219458f875504b603dc2d6897b0eee09fc04f88ad0ca2225c45886e7022e168427484f109ee21843db81ed1735045e3aa83cb0ff2202c1f683db06f600cc08b8b31127a09b208bc4a30a921492020c75504b61e5c07b80411016227c3bb8117112e1b9c2d0886509d22c7c27884f70b5a165c1578949039a1f44430873b164a136c48941178eaa027c3cb827f04b625dc11440418eaa096c1bd859d00821bc447181170eee113414b81250fca080413a8c59045221840488a7517b5045e2ce825b026609fc04f862104521f940fe85b3051a0a9c4ef8a4b14a204ba020c8650b3a0ecc3aa825b01ee01042d08b1f09d213c427e82af0a921f42020c37b0eaa096c1e587f900661c3c2d78b1f12ee227c4a488cf0eee1434139809f138e08a4020886080672ed45c7402b90ce22243cb80f700660b440158b9302fa21840d281170f9a05344324117903613ec16887190922252c08b86b50d7a215444686c10d020be4269830d0a9a2192015c0330f2e00ac0e487190f99072643282d1029a21840f68b14829b07fc12b81a509ee14a425c86bf11c623442f2827304fe0f943bb402b80661e5c1d087cd039209cc13f8777089a030c4c98181029a052453a802b1032015c4c543a18aaa16bc2fc839b0742127c4e1888b0afa165c5eb45f987360e841d38b2b118a2ee22aac5af10ca305c2868949162907262d78797127a17243cb893d0c9200cc1cd83a1074e1e5c49e823f0b5e07244328b1f118a22bc5dc855503ba078434341c98572172a019c1c9006509b64e3886083931e5c0e48865107a2c7a0e4cbb5039221943678b1e83932ed4226877704fe17e43e688b704da072412b893d0c9222341bd83ad012202dc06388ad0dea1944458895110c22cc44324951835e2eea49ec51d0a62002c4304649889a1ddc13f8bb5138e2184005852910c909b627486491036015c1368326916f0f2c1ff81c91036192627e88648bf317e41d188c510821fc40778649022117e62fc83ad016e031c37a8841127a20e607787f08bf315ec2b68399908220e2019c797130e00cc5cd88650bf21f34087837f0ada0e641d880c7116d0e661bd837f0ada0e6446288b700a225aa45bc6f510821a22087c3a9075e02dc063810f0dea210449e45f98bf20ea41d783cb07fe030c40d877709fa09fc0e445f98ada0dfc2bb85f909fa13dc40d886102bb0ffc0ae45f986f60dfc2bb85f90796223445b815d165e1ddc43086f504fe14a44a8800b163e138c3cd45f98392082613985cc839303dc12b85a10de2238c0ff8a8911a2066c5dd886080671e5c4c38865132215dc2b6837f06f6268c0e483310412031c02883cb07fe206c27e898d0f9a2a240cd81a5006617e4430498d90ca23144b5c11101de11b44b541c990ca0cd44c6886109ee14a40e489510f9a1a241578b1492a30694544800b094622320e4c8650a5225440e487cd0202002c0b281670f3617742a541c98392094a4a8c951133e1f324d1c27304fe173c3bb8351018628524cfc2570a5230c41e5888d00ae231408c49918f2e0ea41d783cb07fe043c05b80c701860cc43bb827f131a2ecc43081a515121fc43e682ad1279263629981af1531261e2d68bd68e2b1ddc4bd8b1e822f045c01a871492df080413b8226928f03645b840a588620292444c8891092219c432896f0f9a2c7c41e81ff04b60f9c05380f70e4a20bc2d68947115a09cc4c3885500d22cda4c3c5ad115d251e2d68897130e1b9c42a88590b2a13a427884f70bba1b3c4308467128d261e07183e70c96225c45d89e10dce2674123867110b2133c270496f90ce227c43287f1055a2c7c3418167049625bc0e6497784021f94453c5b3051a277c45380029113219c3aa886511121f3444f8719163e25be2d6894906761fa459d89649113) (ReplayFast.packedGroup 6 0x44e079801f0f5610a445f84d30aa103a6079858d065a0cac194806700ca018c20b83cb08020ff440a882701d21ca408984d31085105e079801f0f560a540c382bf0b1a0d5c1aa8417084210a441387f107a20594517869a86a71b9424c430d89221ca4089c5ad01e6007c3d5829513a214c41db40f38226205407987ab052a134c42185ad022620541aa83530b96173428e84210a82209c1f18547106613ec169830d15f619ec2b08af88a8f134c42185ad0b9614c441d85ef076d1506051842888df2b8c1d5846f085114fe25281cb02a9044e08987ab052a028c293882709a60a5442181a7076e20f436743b78b9a2e1c21b83b68a5f11242ec4417852a22fc23f8487082e16bc48c83b68a4f0724292c4290b9914662008515830e11fa01cc58f0071095615187e280d30954034413f844604fa277c3d90db10e3612a838c813b03cc04e44d984aa184a25ec283110112ee2948c3080670fec01944b78b1a2e8a06dc4dd01b512662c68876891b06044bf43a184aa2eba0adc15b074101e61fc80788917095460541c987f60722239c429161111462398450880711cc201446f88e611ba236c47308d900062458000891312240004487890e0002242c485000111fe246800082ff05fc000445d88ba000221bc437000110d621a8000830f061c00043ef87de00021fbc3f700010fd61fa800088031004000447d88fe0002232c47d0001118e231800088c31194000445f88be0002224c461000110fe21f8000888b1114000436b86d60002221c4430001060e0c180008883112400043fd87fa0002214c441000106160c2800087f70fec00042b78a66151a089c01f02261e3c05180010a4e0adc05180011076179442181ed16be145421b83b78026004400486ac856f03cc40a835706aa03dc1e5840107ea0fec3a6882b104e096c0538a7b0d361a8421088e315ea2a143ee41138226028c000411389a6044a0e4c5730b5e16c4019415589be0bfc159411381e6205442181130b5a209c0aa83d1100a20aa0aac83301e6205408988271086007c1ab80f7107613dc0aa874d04b6216437289e1096e1c3c29741558ed6044c41388430b5a0d5c1aa840100ae201428a811b10561084048869a81e7007c1aa8353060e028c000883b09fa072441383e306b220fc3c785e510860edc079883318860b4c53940f3803e028c0008359107e20ec2f288430392209c15b874d0f1e061c2a787dd04ea0f8c18380f704462e943b780ad01e60c040aa87370d421f14471864c81e72c0432380f30e550ede28e8529106613740218b5f144d0d662f5883a856f007c0e4882707c60d4c1aa883b09fa096c07b88590dde1a0418682d310660b4437888e3014e028c00086750f1e066c293822e839320ec27e835906a60adc28e85531076179442180a3000217ac41f84410b5a1dac214882b07ae173414687dd12f61dbc27e835506a603dc36886db0daa2784471867d0c420c343a682d103910ade41d80a30002149449384ba840b18a418641c986ae0d541fe8863088220ac1db83a881d30d641aa8353092213bc1698678803f20ec00f85ef0001028e2f7883a803f007c41d403b87fe072200fc4f10a320adc24c856306b20d5407b80e90e9a12f437286f10d82238c26c801f0f1e1fcc033871b0a4e089c04a81a30075007e278835501d21d3425e86ef0d021bc447184d31086146415b8491106612642b187f306521c6c1a9878f0a4e22b45308091013e028c413876f0ce623fc102801f102a1fec1864527850209d413f883f0fba263c3b745258bd620fa074c18709a6210c2788519056e124441985610ac61fc423282b10bbe0afc19d87e904e616d42ee8995105614940cd81af036e07744c186ad079603a408c452586ae0d4c52a8b6f05a2141440a83d711551466269884304ae1f14157883b090617bc26dc00108ca1fc2269c5e510750ade41d80f709e20c6436086e5097a0adc3a644bd89e203dc12d841918ae21642f585e5102a00044138113107d0ade07b883b09e20c6436086e50d8e238c15b87c504ae07fc2f585ef0bca168441f800110860f2c2d681870f1e153c3ee82750452024408d883d00ae265440a887710550ade3f880ef0bca17bc42182b7000112ee2f2884288330fb4501431986aa0d64269431386320c4c1d644078402260a202c2e507fe1062007c00f000e034a136c5b704d90e860ac815712b10cce24e8b68850b1bdc4548285086614620d6c213035a08e20fac50513d90726172805711ea2e2c0d781b7007e21d41bd80b70759065625082ce80030004432414d85ca2af447d83ae800317ac000412f808615f2092c5df0b6a0cea087c4330d2101ee1d2823880f30bfc2bf404192361682015c3f109fd0006433802b0f660a5460a812500820004432404180561ecc0628bea800301043e6858700561ecc4338295182a043c4248125154604cc3aa825900022184308856f0af6085406a8b5109d21374282807b1036101401a86e5106a27844f78854800300042948796800300ac3d98867052a305402087cd0b0e1d5412c84f700f61b9c49a88a90dca043c4248a3b024a2a8c0488725105e149c16b82db00f22f2c11a87e503fa15d42068153058e12d4000819f0f2d000642487550dca054c37388a90cc222ec37486ed147609642c3813310ce))))) (q (q (q (ReplayFast.packedGroup 6 0x22c460285ca87230a5417dc8410cf90b1e14a82c68227044c4298521058f23c44998b39141a1b220cfc37b10bd044e35e875f07ce044c43d8a9d10e2010414a85cb117e2e1c298864706ed044e54e85610d7a1d7c57b87810142069c45f8421052a172c28e84b905a6209416d82d710221ce4454893514ca30ac1c882c70a8e1b94360811309d2128c25a887b05f6067c3d041138d7a1d7c0d384b905a6209445f842115ee1e0405088a91466217c2a386f10c1e1f5c12c839106e224d414a85cb0a3a2e1c60a82d1070e044c4d9819b047a08d404286c903a30744579411389be0bfc2fd83f5022611941df45fb88a205cc2078b9f020912e625c85618dce151e3eb86bd0ebe09642fd89f70b4112e645486bd0ebe12e457b8780897302841ca842108661c4c43e409b81821a1a00ec3e309f60b4c2598b4509722aac2b08495003a026c1c78603084e10c42a340ab896602ac04d82c680630c1c01885ed07f9148650785208d7b21ec5cc85eb0a430a5443e43998a420e6235ac85f08520dec3e346ad88521722290c21904361b22192c32506820c8a075c52101d61cb2355c1a515111a6e27a849905f22b7a186c33b061a1fc2348c04309ba06d42618027005e2c6c3f8468b9262248c5f986fe8d0f060c08d45bb886e111438b434382fe118c00041ef890e0d0c0004157888a1722036c211057e1fc403681570b76099c49981ee8cf70a24155867c82b70a9c15f815b0fe10cbe11c8091065d18a633d884f052a18a233dc67b0cfa191641e884f081717944294255840e169c12a82630c8a102c35584568cfb188c15f467b8bde213a33cc33908a119be18082a88c9b11241df4649830a112424446478bde10da31fc3f5090918a62f588508c4705fc3f8461d808606d426e81c51226255a30dc1a50c7d184e2ca84490bb918161ed88468bff11cc2e645fd830e21cc42089fe8bf30df421a888488e3059c23845f58b2a1fd22e1cb3317c1163e14a823c88eb16b445f4417896223645bf43a1916a105a0bac0f7040208a432588bb152611d430383a111be0a7c03981748aff0dcc1e7839080d312fc26082d10336236c1ca401f803e01a228fc01f0a3d159600f88a48073007c01c42c7803e0b1a17dc01f05f5068600f81a0854b007c15242a1803e0a820bac01f02e9158e00f861a8aab007c2fa454d803e17f22a4c01f0cdd151e00f868a8a83007c311436f803e0dba20ec01f1425105e00f85fe867b007c4774037803e00da197c01f11710b8e053894f10b109261f185a0808310742a48541082e15c402081d785c62d9a020c55109a20a5c139833d0082066c0eb85510b66168c2a38357003e30fc2a684fd09ea213c3f5879d0fa61cc4404877d07c6095c15180ad04560924325869711761984206858b04c207e40f5832f04a915362f2884f0eb21f4a2a3c041036e06bc1988273033616cc1db88210fd608042a584f50416151c3ad454b8e6e073450583008a9315442d885af0bca2a1a2a0c4171492018a269c5e50f3910760da804086b309644484249803e08044718605045a2c2c13081e90346048c0908a38811f0a5453540418aa209242688571008209cc047853312061312047c5b10b5e16cc4de82750f2101062a885b10b5e15c425580410022004c00482c906b21312020c041011e096c2a8854708d5023e02082570aa217943e940418ae214cc26084e9098a0d1c1a082e305a2075c2a885810b66023c0208229112e179c37385a10796139c23f8187183a1d2a020c56504021f843ed83e30081023e29981d70b66023c1008b5b0839023e2b88533098a0bbc0eb85510b662d6c04885a30ae615d42b8841d0a82151c269808f0dca179418a80ad109d151e2b485750731150659183151132106a269c76503cb02b43e4408f8cc222ec48382a30b1603641318261037a04740f28199011e0cc220ec7e1015a1d9a20dc77314c21cf2124c575052a08d20ebc5af0b622e4c2b9857103ae12fc26189990a66170c5c881b500220ebc20d824884a304cc06941d78b5e16c45c985730ae2075c26285330b8a170c008801300120ebc20d86dd0493034c099824883af13740db81af03ae06d41288103083909462a882510bce10a2128c5ad0e4e16bc2d88b930aa215cc5f483af07960944268c5e50f7109460cd809109d216cc2b4857504921344099825b01a6168404086f104a2238c61f822a89a316bc2d88b930ae2105c26281b7035e10762a8841d083611ae2f2875a883b16bc2f2890c883716bc2d88b930aa215cc5f483af07fa02dc5e444178aa216c42d784ab06b1092612483b78bca1542124c5af0b622e4c2b98249075e15c42558a8b098a00b40d7877d150e02ec19843598bca2a2a1abc5e510410d5620d841d0af90cb64f088bb0b0e0f9c1b980e311ae0eec2688246824b1fc4235812511f10cae14a89d1057e18ac3f485de86530fd402b8187023203c43f84319841e226a186c4610bbd044e17f83f5063d03ce0da8bec81d3061c08a40a386f62b0a00fc01f06b220fa033c1b50a0501961e080431341007e269801e80c711142e8401f814603cc00f87ab052a018c421855113a211241db850d1209018e05180f3105616341ab835501d21d341ed8113104e29ec34e867f107603cc196832b0652019c032806309e2179418c830d1085) (q (ReplayFast.packedGroup 6 0x1e54277873e858f22ec12b81ff01c6181c27783e103f6071a0ddc7f103ba06ea117c83d0cf903f6282805709021b340f1408f80821732012c79d0d861ddc012878d01fa0abc11787830cca000c39f808f119e0afc3ce879f030a13f41638760811f08bc3c180250f1a17f4047819b04e61d643c3840708ef13f43ce422f855e083c4cd874d1281009628f86b7045e00943c1820f1336179c3d04025845e00943ca86b701fa19942f6879f0bce1e84467899b04e60a5c0fe83cd0ec108be08180250f2a1adc2fe808f033603644d2822f0f062fd40408add0c4d08be2fe80fd0cca029c2f6879f08ee08ac117820104e61e1c2d989de88ef192c32989e10c6626b423b8104804b21042fe808f0b3a294462886c5005a0094306873f0ede1c3a306c3f90c191dbe2c188410b3a29442fe808f18a21b140cd80fd17ea06dc3c187990cca13b417181fd03a6093235bc4d30ede088c35b87590f1e0a6c3d084db0d051dbe35b874d0f051ade3ce85eb0bca1e7c46787a0880f17f433284068bfb03f41e583e707be17f2047c84101fa023c3c186b70f1e1d84056876e8f1f0a5c39c476f811e1e0c07b86650d6e09cc3ac8787040208a444b86e70b42194c463864b13c20a6c26987a10aa21dbc3bbc5ef0f391dbe341845509d203f43098795125626b416880d9133615e426187990ed713dc3ce4759851a1ce235bc6b70aea15a43aac941049d1ade459872a811f023c39c40fd81fa1e0c3c986b70e9b0a5439cca3f0f3d1cae26987a081fb1e7436187930f3a03f439585ad0e311cae3ce85eb0f3e1a0c4a485ef0d5a117c2b1850d0a6d1c662f5879e89a30a345c340fd8f261e7415786650bde17ac21f879f0b5a1a0c4b48b610d5a149430984610f320d14139828d09ee1e1c10086cb0af60dfc07e847f030e134207ec3fd01fa266a365c0f7075e0ea404883cb11251b1e1f78ae88d8717943d0453f894614fa360c4a102251ade4998589150117f61e8873f0bfa1e52332c25b0a3d18ee22684430c4f17b43cf458991e20344362443d80820a5c2e585cd087a158e2988c088abf06142218ae901460d0423f45438876272228fc0030e7d03a61fe80e889ab060c1fe8443090d13462bd856d06fe0dec629824e88b31f7c5aa83aa88570f4c2968b48855b266c0b3868281f312740e687f1055a2d34125857902ce03e4215868312c10d561aa841e86b712941ad8c5c887314cc29880108817117c21b848888130bdc6064265867e10242a484588247048c08f856284bf097c2af8264873317bc20040038872074c00143938bca21b2129c20109a1085e0c383fd023503be4628110800703bc00182170bca216a10bc0ef118a20e426a81190bce0fda077c003118a20e426a811904a6217c43d85ef07ed000e462883909aa044408c84390006094c0778719073212041fe82b9012206f412781db042e147c395851f08160e4c2f288248a3f2084427839310d9085e2b5821689ab076421c448180ae100408c4439918a000c3f882b912a90e66394825381de120210bcbd1170503be39c8217041e15d42b781fd0af21c643f8825302f60ab407781bd03b604441cc802f0986160c21c402f805e222a21cc0910fe2135421c87b889ab1fc421c87eb0f3a21b413a81a50922064c116864b0d82199221cc5dd0bde11821ccc7f102f61ce4077811101222c742b7825303b6085c10781fd0af21c641cc80c7017e00bc26184d50b1210e226ac87b0f7a1fbc43887a109a309d44f24439841e13442b78253037a085c0fe871909aa1fac3ce884f0efa21b42d38275034a1244116864b0ca6235c463837310b610e41fb89fb1041135639587190a86085c0fe84d509221b1c36188e3126a2cc438687890f0e1d843c985a704ee2ab4313822d06e60dd40d487950a3e10e435b43998ade094c0ed81bd0432086c10785790e32222c37080150d8a0e6426180f70a861b2c31d84d48e7315bc0ec82528e6f0f74396c5e515391cae2f288708e5317bc393c5e710f51c9612b88068e372dcc1d841f7851a07da38ac0450a1a24b4215471387de0dec2ca864c829b14140a646ff8d9e2aea37ac37f05991b760d781b700291b6e2228437150d1a3e07b806909d21a3a36cc489090e10041b645cf87fa173c1b684848dab117c24346d189d2010450d85470982131c5b784f50af2127c5898820895306f4274853d099a137c254461f82aa187c0de80d907c11406274819317660fd428046cf816e2e5235fc4e90076064a35ec44307fa030c46c8487026205222ffc5b30bfd1a1e14a8923182a1b5c5ff80c50b1d19e620088948a2f061c1fe80c911aa046c0d684b90a2e014436b45fb84220a2430845cf87fe22122e1c0110026170a014c1490052052a2b0c08518c107d60db81f48a8f010c26045218f5e1d043d48b8b0f6912e602b83ff02350a6643c82990f7112d646787810717179c17d4333834a14b41c542a5839a0cca120c24103f6027c45686530c662b2c08384d900e60a92254c04306050f8607b8a08872315ec10a8834858f027c14180f708660f9c32a8858822714144a9406b822601ac149888e80d72a743c08113041e1af43af82c70cd2023c14a8c1510a611ec438819b1502069c04380810ef60e441f0885f0b3a15f4254806b0b9e0cd433c43e1834e0a541b983e10d26) (ReplayFast.packedGroup 6 0x309a170ca3d0dce22a41f680a7186908de1bd8402841300943c2825704b21e0c39f81c30e7100861048a3f0f3e08dc0108782846f08243c98761147e1e7c01382770f0e16cc056877700c61e3451f879f07c600943c28587025625b43cc42098ec208243cf802704e608dc3c182770f0e16cc3bb8524846f009c1398c150b1208da104c02704e60a0c3c189330b12313c11e40638e72134c031412b804e09cc0954063804e09cc3bb80630ed604ac3cc40638eee018c3ca83670f2600943c282e10f06095c1048421088223cc3b0420986ce1e4c0d38209004d0e062ec85db056211b21b3c2e10f06009c13985270bce1e842d688f712f617345c38761087609dc3c88b850f0d0b86013827305c208de2c78237042a2fd2170c02704e630540e18589003a1cfa031c0630e7108ee462854e80c7018c11d80750e5508ee03185e711f21e82031c4d30aa1009e26980250f0a018c3c1825703fe009c3c985870f4208ec3ca83d106e628fc3cf82e10ec202b45ee8a17112e108437385a10ed61e643ce896509e2158c1a0c4e104d90b8651f879f0f420a5c148c1790a6908ee3d080270f2628fc3cf81a70eee01d641e861280c71ce4013802180ea00763bb879307ce00943c28259052a161c3c4870d02561e64031851d00421e342ac8a3d03361b9c4548935186a00740488761047611042ba88be80431e4c14a812b0f32018c28e8021004a1e1433e829d05221dac122c3e704b2161c42c86e5117609140fe89f310250a4608180250f0a0364071879507ea137c17f84ff07220e0c44e8234804300943c282590446161c3c4870d09da124442c86e50dce19f445d8935053a26cc259819b004208d40fe824504860374624406380c617442e584370b5e1e42095c12b0082172a03ac29500ea1cfa10ec401030e046a0e1c29500eb248c5fa8295047a08d40628074809316bc02440278f3a1b0c013878303861c62102c2e701a20eb20e1c2950b5a17bc292402789a61e8401387390f3a17bc1fd84290383188c26d8486804f1ce43c6834109a61e84012878504ae161c4bd876108ee168437888e3115a027c39f80270eee10a20a8c37b07de0eaa0a3c3fb0bf104ae2b18437011d03ee06484b881b70fec06d40a38c76028c06184b08147060406180a3022a009440c863b01860e5c1d881470f1a0b9c170806081470ffc3c6863b072d01260128785072e1cfc12c858700921e6451e86f111c6028c3c380fb17ed028e0128785072e1cfc12c858700921e6451e86f10dca22ec183812b0f0605443ca80250f0a161c28f80a282a300943c2825901c6241c28a40a386f61b1c1f783ab014623743e38349042615c42d185510ba20a8c1398233179d04ae0128785072e1cfc12c85870f3228f437888e30dca22ec18386210ec204ac4bd87a0825700943c2820704b20a8c2f386070f2a049e1f7855e80931cac0248787024e1e0c39c80250f0a0e5c39f82590682161c3ce84fd0b421bc4471862112f61d82093c4750e71012602480250f0a0e5c39f834104ba134c3d08127025615dc1bf837d06f61e443ca80e302a206c426285630e7105463b087a1004a1e1412c85870e1a1e0c0ff809f16c21e7c14188ad100e090456d412b804a1e141cb873f04b20ebc0a8879502561e0c0ff8a3f0f3e1e7451684fd04e61b2a095c0250f0a0e5c39f80bd01a21b14388812b06cd05463bb86c6824f134c3d085b90092049c1bd8595075e033405d86c5094208742be412789a61e8402480250f0a0e5c39f82590b0e1e5409383af019a02ec3628711083204ae27786e4824f04cc3d085b906fa1e4451f879f0522113a024cb9300921caa07dc27304b2304c612829080eb084c5fc404986fa0bc416880250f0a0e5c39f83410b6e04ac04883a5009201d42be80850f821b143c382130f06034c09380fb07021e54071897b0f3e09e426c816d0bda1b5203ac37d004a1e141cb873f04b20d0418385870086128401a86c515de0e143ca845501c60be45d88418809300943c282590b0e1e2438684e10b2a13d43ca80e305f2196c0e081c306ce1b9437886ef02a2278430786810776041c03a837900920e82095c2f1072e1cfc3168205025613841b384070dc90d9e012878504b2161c20c412b804a1e141cb873f0c5a0fbc3ca85b706fa117c20f8307060209642c384170d8a04ac0468787105a081c1b3804311761b9420c4417804a1e141cb873f04b2161c250882d03fa065c1b388bb0dca10642eb4367804a1e143d6829d0bb908162db82d1004a1e141cb873f04b20d0418385870806165460f82f70f3a13f41b3820518ad0e5e3ce80270e310bd638d847e804f009c3cc808f0f3a1b0c1a0879d09fa09cc20b839705e9105e01287850b0e0244064878304ae23344564397804e1e641be856312c90bd63ce85cf0755009e3ce84fd060e0d0401287850b0e12ac26987a10b5a105c139828d08ea25943c1851d04ae168437886e711c624d445680910bfa0b444b484b305ea14dc2488005000e009c1108397103d17f61d885cf8bde0ff220bc4d313121e82013c7c7004a0e7c4b482f5004e105a28fc5e70a2b11d43d04341860e0f2c1eb83ed07d21e5439f851f147e1e7c57485cf01460d0428a45cf95d20dec02082eb0d5a158c22e85ce8a3f0fa42148738880f00943c283ef07fa))) (q (ReplayFast.packedGroup 6 0x255a049c1811089022604981830cf2045404480030fa6211404ec82109562ecc139801d0d560f8c1eb884f024e216a044c0930306046c02881150f720a4c11e814501122fea049c4ab013a213c25287b911aa0eb41d58b2b1772050404980b8894b027442780030fa612ac0c084b9176620844f486f111c60074010861b10f102760c0811b00a2015c410809d091b000c3e9409d8e62123412b809d0937069400e448d8bda1ee414c893312290e265fd823c86f30a5460a892312761232106c38915e9024e4788bfa80ff0834090809306f201fc35083ba892f305414a88f1183212365fd858e88ef0004236c6b1090d032e14989851266032c00a446b82f622f2227c3f306f62ba446c87df059100ee282803a889b137c03c82ff00ae128c29f89b510e90bc63458923126206c417882c8880b21b422683dc87cb0464040811a876f15dc5708404876318a43d741b1819225f40d883ac872f10fc4804341887e2a3a18ec42910b60d7c41042bb84262c320e3c8bf170e114208ec5ad0bba176c19d87e9066a0ce418e85c908a20dec23640f988422242006c00d052a11ac117875e801b1d043ad800d023a28d40e385c901f21d5c2998531154a08b44ad425f90820f92116c45f0d0503e63ad84ab001a071c2e4811d146a03e411685370a1a25244ad422d823a00740d2800d038e172451a889f0e7a25a411640f9823a00743ad800d038e172451a88a70e8a094c07c422d8a3a024459181510f4e0e5c1d887530ada0dfc1fd88fd0e9606f429d81cc838f0edc3ad411d801a1d6c08e83b70b91047600680f70eb61c143a3822d04e60a5c14685c50e7a1d1400e820108d61d7c22787570a6614c415d8aa50dca1bc4377845f068222ec47186810d0625bc11487430336068c0ce8091164602640a8814d13aa1be42fb87530e961fec168811d0c2a190c026825f05f213840e38a20889f007413984bb088f0f2c0e042bb801a08b4235875f0b8a03dc3ad85330a622a9422f83410b420f2c243848505760db43098447149a1d421a0c4f1068108b60068b0f0eb500363ad8421088a1104214844f13d61cf43a88b23003a09fc11685c70a6214343ab8477091a12ec2f28745149a00343af422d88821cf422289eb089e007413f842916461d44210875b0c4a1d14100848d146a125c3a98a4d17fa0dcc346869713c2238c116819b034a1d5c24f8831098214142f2874b0ebe12dc22a8682892f28d43ad895b08921a0a246c2010452194c4638bfd091a1d4a124c4fd0491123603a895a88ef0bec51a4457836a2ae2227c437088a2a921e0c1b9078227b221dc3fb1109097e14f88bb0cc213940fc825e837f0a7c0df84e485db0a3447b85b30556134417687d9145a15bc21d85c286df13bc1a9412f89c216b4097417786de18f40bb444d852a248c4988c0117c5112e1b980e30c0e0f4c34f43b58dfa10742a2854d09361754354874f076a115a223c37d1109004e009800900220b2a21ec5b708be257a20fc0e3014e0f4c317441789c20acc021886c859f129416743cd840209dc1e64411882211142234411951e110449f4407892e142a201c4db0bb90f961ae873a8743081c15189a8856b152c0e685e084e30cd419c88cb12c60a5c2284163856a17742ed8163099209c21cbc44b0e410d2e1a585ef0efa0f344274391872e13841c84397907a0caa1c8c295072216b441e841087230a5429a85ad0ade20f431585dc870b305414a81b515a6243c2bc821516a20d9e16484c286a3231429a434b8bde216a188c93306210c1613989a700390b86294801c841308242f5877e846f096c12b873d00061d92104c77904121d9411283150de2238c1708295046d0b863bc85e50f0216b41708763182a11d44e88b87060a0c464788bff141a1b5a182c5350fe23154228817e85c308243b28225021108de0678762844b096412b873d0d0e1d8a104c2090ec60a5425a420980061cf412d8109862a1bc447180cf98b2007203bc621146d012e37786810de2183c025831100ee0422031c3ef11c1009e1ba8427071d009602085c880430a5c0138025019e25ec41285e7030a149441480630ae616bc2d880cd0176008458841c380061f0a098c1af0d81033e0678026825728d45ab8740819f149c2f383e4814714341824025804a009e14b86451145009600e8027052e009406783070146227c51a40a3852e11344c9848d0302030c00181491032044402880610696028c1d7857311d1033e00e8297004a0c1c0674027852e009a024c4fd0b41009e18380270092033e1f28063019e17a2051c44d06920d443d383b1091a08da031c44d011e174454d89788093009c00e80490bde2132024c97b1052265c27d8c59112e1b9c07b89e6804f0074012c44d02660614292808f0bfe1af42b985af0b6200844de80130022002438580cf13f22a9441b8b64804311342e889190f4e0d4424480bb0262052a00ec02704e6018c3c6820900421ce43bb8441003a1e4c0248524803b1ce410480210eee110401382730ba2147409587990146018c3c680250f0a161c1c382e1003a1e0a0d0c3ed03420b82051c73f00c61ce4104802101461e4c0e187830f1a0f8c0138273004a1e142c3843d0f322f6427d85a10dce22a41b3851d0ba21084220891d044a2f921b3c3e309f6168437389351152) (q (ReplayFast.packedGroup 6 0x198437e88c7003a13941d0840d03d213340f585d5058a1a9c35288b5014a152202fc7eb0196016c43d82a3040e213c014877d030e04943dc8277015a095c392822901b2225c24086e700bd049602d813480bb1fac065805b10f60a8c2d38207109e01743ad81250f7204d61bc83dc824b213c06587eb040e016c43d85a7054601743ad818700521df413b80ad04ae1c9409280d909ea12044104125909e032c3f5820700b621ec2d382a300ba1d6c1b983d10b0e00a43be85a10dca1bc446b88e30922101439787b880bb0dcc1e8858704b2112c19685670dca132c2d0405b80b615bc2ba805d107a100a034c0290efa095c25e816a80bf2814410405d80b615d42b785790196161c42787eb00521df421683df0bda21e402e87b904ee02b412b8655079a168442d84e9032613b4034827118760cec57f405d917e0a542d581c680b7213c014812500b61ee43a485d3034e2b4c14a89d118aa071a02dc84f024a0f7c014877d085a174c3f580cb0b0e08fc404873104ee02b412b8bdd186e0f3432a86350ca617b41b8837510b628142d086af0c6e231c43c8595104213a40c984ed124a069c168857d003a128402d875b00ae0fe4191832706c601740b6811b07ca2d44165405d826e04d423c805f00ba047c53f845a80b702b413b825717ba194c46389250b0e0f7c21686550b4213b431b86350c621964502820702e624bc09b801b00b6017c16e803914460a82092c5d30196213c3f580290efa04940d381450eb60f9c12c814b0f7202e427a814902d701d442d414b852a08ba0a4c3730142081c11f8277071a04fc46f817102de0a7c4b88036828b213c2e98125034e032c2c387eb00521df40c3835101660a543dc825717ba192c44b88bb13c21b9c502882100ea120442d80d907a20dcc1f08c47077504963f580cb040e08fc42780290efa21e42d28125032613d4410814110b605143ad818700ae120420083e5029211840804149830e20f424386950619051612c8b27065a1a320a0c44907ea01d42b8890103ae0dac1a68484824b213c014877d10f210cc065883d024a216c09c875b030e1fc41868461066a1a5436c413981420d62065c14100521df43f5884f0fa6000c3ad80cb027202c405c87b9028a0abc19588790bda02720a2c0290efa1fac001875b01721ee443d83dd052a0e2a0a0c0290efa1fac42787d300061d6c0658139016202e43dc81cd0ef62a441ee847b01022b7205cc0f7017104e643680030eb60f9c3f580290efa15e42b7820f10d61ee412d82770c4226ac05c864b104213a40c989e1039a2104387824b0566102442d40cb909e1f4c001875b0fd600a43be80cb0af2083c10c821b10d60d743dc8015017207d409340cb909e1f4c014877d00061d6c05083e70fd602cc065842d027221e433487b904b608042f38c37069621ec1b8859d055e0ab408e812e82731f4c2f680ca824f13d441040cb908202741ee86690f7221ec39d80030eb600a43be87eb0c42194c463864b13c2160405c84e901420f9c3f88a4b10b60dcc3a784cb091e0eec0e98bac8173096c310889910b102ce014877d04f60072058c19310821cea049c44d10b501f649988f118320e22030c3ef125100a601480cb0f7100a603e875b016221e414b8093030a11040d588a3011e1fac43687f10f3a20dc0b081691042052c014848906d60182049c0930e4d02c6507809380fa1d6c099873102f2024c42783e701621ee407b825b014e06ac3ce85350fd609d414b8a8510f2225c2f6813d0dce02742d087d309d205d442d85950892192424383f510422ecc5028043107a100c4808b73148902c60bc82930a69024e04981ab0fd5024e14882b912f621e43ce8291052601f43ad87b90bda02743e9844302f2022442d83db04fa1fc42308a25090e12241fd836d16e6208418083450666024c262886c813b0abc26d8482813721ec39485a70546241c231826301b2234a044c3ef0892121a03ec07d0bda21e414b808900fb026c451809b00fa03043dc80030fa607fc12b81810186213c05f80b3012209cc14b814302720a2c11488790fd6192c45d809d1042120420080d9120e070443d409d80061f4c0ff82570452225c37380f7002a0c1c1f18a050b420b3c0e58a0f09d2138415987f1060203c4230816a81370ae404d887906a2283a04dc07d01821ee400187d304ae060407b80c3109e110404785d1108a1e74436851d090206942ac882080fb060403e8879052e026c22082bf029205843f8409b80fa21e414b808986a21ca203ec01d0bda02243dc828100061f4c0c0807d07960ff41fb8679109e2084180813d141e0d44049809b013a21b204dc3510cf20ae43f884610912177c1b68b73066a0d1419d84dd098d024e0ff82570336260c2748bb309ea010c27081d3056502260c08293126e243c0dd8bfa80fb0224436807d0f7203cc0da8239047a084c14c80150bda014404d407d811221b40c081150236000c3e981ff04ae0364081813310121cc40498273052e0a2c43c801d0fd6049c32c88970cc61bdc113819b00fa17b405c407d844e06740d182290b4a098413181eb03e601f42e080b104061094217841c8173015c02880030fa60a74151887b0fe2078405c412780ae000c3e9825700a21c7c483829d10f617b43f881e103ba02e623084d5144a) (ReplayFast.packedGroup 6 0x324118875b04b2178c43d806107f60704210843f073a170448086fb0a4601d4374819306c2216a030c7eb006e1ee402e801b092e21e403e801d00be21b401880c90eb609642f1887b046608c460c852b0b4a161c41082bd147a1b9c37b85c10842022442d830106de072c1ad4031806e1ee400d849710f2007402f852b10da01742c388d500c208e40cd809b10422ecc018875b04b228f43738935128a156a04dc01b006e1ee40308239033606b446a849710f2007402f852b10da1fac2d2805d07f623741d68421086a05f42e086fb0d7226cc40f83dc80c300dc3dc801b035a235410a801500c20fec1024061803600dc3dc81ad042a0054028875b04b215d42b7849710f2007402f852b10da1fac2d2805d040e161c41083dd147a1b9437388bb0dee1704210815110b61eb414e840280a3014410b405f806e1ee400d849710f206d403081ad00be08e41fe83fb07de15e410a875b1042216c00a8259133213741b789b680c300dc3dc81b50036125c43c807d18321b0425085e310f60af43f8846100c2121c000843f06d901861d183a5091230f4262405f836a220a01bc01b006e0244014877d013e1d6c0c384b9042e017c074822305361aea02fc18707fa10a417a403784ae1fac014877d04ee081c00d82290c96225c45d86610dce00dc3ad83fd030e017c43d890701b2120408c83dd0852121c23f8b730752280403081690d8e1052030c82104ae1fac43d858b037a00a43be8277040e1fc40f0809b10b60c0424c873280bf088c1a8818707fa1fc414d84610852121a01bc7eb040e095c014877d04ee08a432986330c9622ec111858700361cc4549803710f6017c030885b0f5a038c1c6829d048e041c0b68171014a0a7c2a040a5837a216c44b86e70b4221ec32589e100361fac33b87030be216940528455077a0c2426782c2814b13a42ef80a5090e0fec410830109ea13ec20b40a5912e1b9c30486fb084210d421f85c1150e147427184190326271c410406186f6112403080d90e4a136414e816d0c260e5c044405f8206006c01483cb07b6216c1bd844900ea0184480843f08b100de3f5820704ae00a43be827704521944458864b1176161c11f801b0ba6169c151858b120e04fc06c885b07de0dec01b83ed104213fc02dc82110b60dec1f783dd0b3e0c7421481c910da17241d4849115e100de1bd83ef037a174c11488970dce192c37e85a107ba140421484a906be175422a87f680371fac014877d10121cc442780cb047e161c103805b00be1ee413b80ad04ae08a43258653117619844f086fd118e029405983e701722a4c206801b006e02d42d382a30b16241c09f81bd01b2216c12a85010952175205ac87910f6069c270899d00e323e442d4037840e0a7c12181f9074209842f8855d0b521c0419f854c8037095c10380ad04ee08a432588bb0b0e2a4c0a980b90ca6231c31b842d124a05cc50881370616006c0388037009e06fc2f940b3814a21e402f87b9109e1fac065825700521df43ad80b30bce0f3443d81a710b60d4415c88ae81671d6c052887900be1ee442787eb0196081c12b80290efa02b413b8229112e1b9c32988c70c96016c2c388090166216c1e88373125610342d0833f016a21ec0d384e106a20ae420140b58cc222ec2d382a30b16241c1d0874f03f2062c07284ad0a120ed2059c75b014a21e402f87b9109e1fac065820704ae00a43be80ad04ee08a432586611176016c1d980b310f6169c151858b120e0e8413181f9039e047c09080e6816716b41a882b90c250296065805f0f72095c3f580290efa081c42785bf097a17b409e885b07ba1124052875b030e0fdc24340a580be1ee442787eb0196081c12b80290efa02b413b82290c121bec2d284330b82147432988c700b60f9c05c839509d20b44257859310d9017e02d80cb047e213c3f580290efa0174059875b07ce028402f81b51062137402184c30a3a0e1416888790b4a10cc55885c080bf032c059875b04b200a43be884f01420f9c052805d00b6161c3f5886d016a208402f88790b4a10cc2f1887b09c20074295842b0c16216c1b882ff07ea193202fc05b0946032c059875b04b200a43be884f014202943f582070b0e052c14a805f0546031407088bf0ae215a42d7859905ee0bfc225885a81c3108436d80450a1a166c42d8a3315b21eb2062c5cb0ba216bc36d40b580521df405083e7147a0b4c37388a9186a0e5428e84210866242443c40b3814a017402d884f0fd60de443c85a501c202d40628bfb002a072c30e880f01660072070c37910f2061c4278679003a02cc0da883109ba010c11c8957098615bc34882ef07ee2d4c33740b390420f8c014877d10da2ecc08740a58bce1d2402fc39110f5017605987ea80b7016c43d85e700b621ec0658587109e017c02e80a50eb61ee42ba82590bc621e402085af052a21b40c986db046a124442c85d103362c82052c7eb0196016c43d82a30b4e081c2c3884f00521df4404873100be1d6c1f380a104b2178c43c805d0f7222fc14a8421086e1b6c2e585071196147461d879d03260914248827b10b2037437286e70cc2235c45481e906ea0e5416b82db0ac90176427805b10f61fac014877d0196017c3ad825907ce028402e82a30b4e161c404873104ee1c9405c862101c2037432586531176)))) (q (q (ReplayFast.packedGroup 6 0x7fc00785e310f616e415585ed0c26061c034803f0fe20c344278b8b08c20cd41fe836d0001011e00785e310f600de14485ed045d00c601887b9001e084414486110a560072018c02f0eb600a43be80030fa607fc018819309ea011c410884f097a17b442d8141136d00c6018852d0f3900c600785e310f60aac2dc802f0eb6000c3e981ff00521df4141858310da00c445688970bda1b9c30980690b42216c01f884f07ae2e2c410403190da178c43d802f0eb61474014877d012202b442785ed042e077400785b9005e1d6c028821712421fc40f08b6f02c500be01b87b900521df400a8879005e21b4018809f003a06944b3852b16e900de0078031005e064c00a88790b06245c007828900521df45fd88f1003a213c29583e70142216414286e68063003c12d82590f721f4c144815a805f003c017825b0bf61ee2017c01510f2003c014877d0bda283c2f185b90cf60aac30987b910b60a0c04e802b87b600a43be809f001e097439887d3115a04fc07182410c9622ec1f0401b90f6003c01482ed0035005600785b3051a00543dc8ac704222f2c5fd808304de063c2898624802b005400788a70fa60a34014877d003621ec2f380c5145a147421b8c3b0f3a09fc005401b851a104c47b4015801e0a3412e806f0c49003e014800f002a006c3e985ed0bce21e443d82af0b2e0ab408e873a803700bc3dc825701ee005402e800f00361fac014877d005600c41f581730bda188404f85e7071a21e444b887b10b61b9c2d6837b0b2a315c20c857d0326208424f890d06bd00c600787490056003c394801b0eb6011c0188036808f1afc0934037803a16b400d802f0f72095c07b801500ba003c3f589e90b4220841e583d50076216c436837b0b2a069462c84910afa194458c88b1121a252c25382d10dfd00c63ad801d003600bc3dc8257002a017400783870fd600a43be88090e621bc437788e30d0222b44b78c5901220264054819b033a21b430185f7121619cc30a882105be0fa427a804d05f2216c1bd84b10bea2432015c02f0f72095c02e800f0bda1ca443c802b0eb600dc02386f111c622b40488030808f00bc3dc825701ee003c00d89e90b4220841e583d5012500de2d688c50036138400784e9006e0dec1be838109c6243454385c916c225a41a28bb300ae0ffc1934037803616b400a812f0a462ecc36784b8805700bc3dc825701ee005402e800f00361fac014877d07d605cc310809f112e0e3426c86e710b603642d0837b005604bc5d9403180521df401787b90fd625bc0cd801b002a16b400e8c5910da04bc26e81ed0f6e19d447d839b160500be007802f00350056007801b0bda21e400a84970f710056014877d001e017401b882107d200543e980310eb605cc2ba809f0bce0e34038887a806300c400785750ade1fc40b381650bce177443d403180b6003c0fe80150fa600dc4108031032e064410987b90fd600a43be8277008e0fa42ba856f0af2006c3f8879d03c205ec08a83f306360acc2f384f510f61aac41e85db10da1fa4260405b801e07f400a87d3006e2084018819104261ee43f580290efa09dc43583e904ae17b443c85750ade02442f3822910f6225c41e85dd0dce16843f88bb308d21b42023c25703c61fc4274817b13d2044447286f08063003c00a801b0062006c367800f006e15ec2b780050bda21e4023805b10b6113c1f9846b078a0f0c4868b3f08de00d40f6405b90d6003c10a87b9006e208400a87d304ae17b443c85750ade15e41d985e7060221ec41e85dd0bb614f40f081d900b60acc43684910d35016e2bc87f103ba078423484390981011e00d86cf01dd00de00d8047006e022c02d875b00ae247a02dc0150fa6011c01b82150f72095c3f580290efa09dc045808510d615ec007801b07d605cc310809f071a225c42d86e700560fc42d08b7b0325011e2bc801b0322044c43680150fa6084c3dc82570fd600a43be8277032e21ac0fe800f008e1d6c02b83ff101e1afc00e87f10d5605ec1ea811901e2216a023c27707d605cc310809f0216225c02386e71882078a01bc015001e006c018c221005f125c3a4401590d615e400787eb00521df4001820f0432086c017875b0f72005441083eb02e6096c310809f03ea194c44b87290c661b9c15781050b4203640c98722801f006c01887d3001e00dc2bd8219043600bc00a882105ce0fec1d6403780621f4c04e800f003600dc41083fb00be1ee402d84e901622dec55e837f0db9017e01887d3013a003c56e83dc806f00c43e9809d10f6003c18380370f722b74488400f80621f4c00d800f013a00dc3dc849707b900de43d85810fd62084001875b00521df412d8621112e1b9c51e841910da127415a402f80061d6c00d87eb00521df42ba857b041e21ac3dc825b0c42225c3738a3d08321c74436400f812200c43e9800300361fac01483fb001e15e42bd820f043600bc3dc80d3075207d4210842910da21e4464801c801f00c43e9801b013a21ec01b800f18321ee402d84e9016210ec2bb89990de9016e01887d300061d6c014877d0fd6188444b86e70ca222c412d887b0b020c1c00d85a107b6216c02d870e801f000c014800f182a244201bc0310fa6027400d842907b900c600d87eb0b0e00dc3dc805d092e01f443c85a5003a017c29580311832) (q (ReplayFast.packedGroup 6 0x30c00a4021804201ac3de804d04ae07fc012875f10f613dc07b804909360b8a024c01d10f61cb4012875f10f60084294806b0f7a069442984f700c2013412b81ff085201b425d88d107b6194442f88b106f6045a010c061004a1d7c43d804d00d61ef412b80f710e21cb42a8801d00f2214c03680210d5a00542988533013e0ddc4568147112e20943ff86e7009101e6012875f10f61cb4438806b0f7a1544030804d04ae0f9c03c8af5011e17243f78273052e14c4299848b002a0ddc32580b9117613a427884fd008620940a4885f07ea117430f4079804a1d7c1f3806b0f7a029c43d872d10e20074030804d04ae108421b844515fa0ddc13f8531093e1a3a012c025153901c6174855680df0b940ae80b706fe2b3a012c00f00e2214c012887109ee0184026806b0f7a095c07b806f112e1b9c12485a1104a0f44194885e80e300944388061009a01ac3de825703fe10a41fe855100e2015c29286ad030e0c1462a84870232113423840718aa221c4026806b0f7a095c0ff80710de2238c292801d04e62342038c8250aa221c427b804d00d61ef412b80f70b420f5c35a402580c2013403587bd04ae03dc0078071004a0074298853306ee01e41fe837d028e2b8c4f888250122005427e827f115a225c37381870b42121c1eb845d10bd01e6012853300e2003c030804d00d61ef412b823f01ee214c0478273052e00545ee88970dce092441280570a0a100410e8b5100f101ee13f8bdc80f3015c0358079043a023c14b80d680f3061c23f83e500ae0db2012c071004900de1fc84df006d01c6030804d00d61ef412b842115fa10a421b844510a60ddc0568531093e01c45ee8273119501c642980610ca6225c46386e717fa217c038850503ea13040d786c901da061c240407190a6013403587bd04ae20945138a0509b901be026806b0f7a095c11d80cf0fdd01b613f80210029013602680618bde003a02dc4430029013639b805b0fde1f5c03587bd0aa2227c17d8003002a09cc00e875f001e096c3108651112e22c4373806110a610a4356851d009a21c40d284bb09ee045c1ed819e809b01ac3de825b0fae03dc298853306ee0df40a3804d0e3901863eb80030ebe01ac3de825b001e03dc1f38859097613c412f887080b71f5c453873680a3061400ac77d00a208243b380150ee617942f5878105da1dfa028c9c50efa007400a877300b60c5437888e30dca1da438485e50bde1e04239806116c211d4176896304e624fc3b18767028e08b4100876d0eca063411481a3033a02440288ae30eea0ff439e80950c320b1a034c21316b1017e17283ff019225740d8405b80b600543b982370ec60c4414a898080b708dc3b180150ee6016c3c085170e7a096404e876480b7146c00a8773046e1d8c14a831080a311cc0a840378946015c29f807910e900564e2803700a200541528764802b014411d877d00a2017c3b181ff00b60c5437888e30e7a029c11583e7070e106c2c386e71152183c12e85bf0ed21c240348779034a2b240d082870cce185c0d480dd002a0414039804e80d3066c02d83150dce22a402880370cea0b44106405f851a16cc12e8ac7182a30a42b082ab137d016e02d82250ec9016e453805180be014414a876280a301a43bc80410ece088c01b8237003a016c3b280510f0213840f684dd0f6e09b44ba40698ece08dc084405f80be1df2028c2a3006e1da4384823704ea014437286f111761984471858b074207a44ee8c1103ce18640e7405f80be1d9a030c041011e232c5c38437127d017e4e685ad0b9a1df42df85ef086e1044465820880bb0dac23f4037938a017c3b3805d0ec608dc00e805b006e1d9202dc27504020e1c18a86f111c6000c20d40378efa0e1c02f876700ba1d8c100825700b6007413a80510de2238c20d86e5044e066c37388a9117601042c185e50f0217bc0c3803701fa1db41f18069127e258c5dd842105a20e3c41e837300c101a61b6840a80c3184c3ba405d80b6010414a808f11962e1c02e877c80bf016c146877d00822bd44658b8700bb191c49f405b8efa1de410487670476229c39e876504b20c54373893500b6066c00e8bcb034a1d8a02dc2e11365014612b8314809b1064412404780f6130a01bc533088a2592018c58704b22302017c0c914f900ae2bb808717a20b32014c2a712e60a244a0401b8b2a14ba00ac097143d003e007802b10f216cc1468015051e01b409d85ca802b00ac43c80150bce006a00ac00f0f7200ac43c8031053a1894017875b005621e400781f7109e0f9c00a82a50fa607fc014877d013e09642c385b3006e10dc61d879d12da09fc355882109d2038201bc00f00562bd443c4031805621e400787b9051a16cc2e68031005e1d6c0158879001e07dc42783e7002a0a943e981ff00521df404f82590b0e0a342d984210db610dc289868518761e74133857b043e25b413f88ed05b2208450b8707148d00c601588790c4a003a015c02f0eb6005400780290efa17b450785e30b720aac152867b0c261ee4596885b050600aa017c015001e011c43c8a0f0b720aac2f684e108050056017875b002a00c43dc8257091900c6017875b06f20f74017875b06f221e401b800e802b00c400a8878808f08ec0074031805e1d6c02387b900061f4c01880290efa0a0c00e800b10da) (ReplayFast.packedGroup 6 0x3dc06582290ca6225c46386e717fa215c12483291039032e08387b504ae032a084c445020e1ed407b825717ba225c3738109017216843ab83cb07c6061c02e881c8213041c3da825710da2ecc27e836b0a321d5c0868857019e18fa04bc09713f20e4c2a885c90202111204bc101012d041e075886f02020a54082c67d072605a2080c5ef10d903fe08a813f04d20514264812281db115408d40eb8bd621b206dc125022e036a057c7a30e8204ac07180ae81d3179400740bf87ae0f4429040a982d21fc40f081dd027a04fc3f4833b16de029e08f8144811f061c1d9800300ae100410e8481001e0f9404884f1020205a44228167027e121c000853d09921fa419d842102860d8c19c811f028a15bc0af8159011e1ebc06b8bfd0c9e1a4c3da86a316c6154a051c57914da01ca042c3f7027a2f7a039c21514b901c62f5800e809f04f43f84037819e0512018c435068100ae02181230a8e14e409d811f055200841804007800e074200cc82310de141400c802b00ae03ac0e287bb02ca17bc042402b8086208c282815510ba161400f875d07b600ac428825f0faa096407185a10dca27840bc867080570f6c2c280430a0a01942818131133200740cd81b50dea1bcc3dd825b0b421bc412f817311c61f540188983129a0a74139827f04ea02443f687a7043e04a42de826a803321bc02188230a0a007c0de81cb039a1f5401b885d009e01c43ae80e30056214428182e5133201cc0da81d5064e1bd43dd831301220062038c04f039a1f542c381cb037a141400f806f00ae05d442887bb02ca0f442d086e511760f8406c80850f7621445cb81530231013e1cc81cd0faa06f400f875d01c600ac42885ef07f500ae3ae82590b0e00aa01bc86f003e00dc2f783f4806f07343ea80370eba096402181cb01460bfc2c381bd00e613fc42880d90057216437288bb048e0f8410387bb0bf61fb200fc4e909ee13c427e886f0086208c2f780710eba007c0de81cb039a1f5401587bb009e006442e84df07ea0bfc05183bf0bca033a051c38303ea0b32039c50303aa2f4a00cc2590b0e0f6c00c404f80561eec038875d0bde027c053885100b602a200cc0e307c2197431986591152225c0ff882310de195c43f8105033600640398953009e214430a8373140e0cfc335402b89e201c400f81cb09fa208c27b886f008613a40da80e901da151c3798215047214e40158511020e15f2038c4fd104613dc43784f100e207140e5817480e313f441184f710de13c402b80eb0bde13a43dd8165010900de0388036810b015c07587d5080200740c3821d09020f9404880d9010a06f40e583e10de6196405f88970ee102164078af3035e1bca00fc4f109ee21bc02184e909fa208c0aa885d0bde1cd43ae80a30f76097c0b987d5003e2144032813113320fec05486f30dea2dec2118085020e042200fc25b07b616140218373014e007c19f892b01fe05e617b82b3020f179409140ff814e0dcc07181070ce203fc350897111c6197c16e887f048e19b40fd86410311028e02181b501d2130c2a381e3062e028c29c417581e603b43794173840207fc3f682a50fa905be1d38b4a8043033c08e802080c7033c08e806282db081c01840df8eba21bc41185a101421b9c45480de82d7139c1f1874a82d304d43f841658faa095c3dd4163822e04940a2410f86f60fbc08e80cf021e1fda0aec3fd004a016c1d5411b8a7a04fa029c053017e046a0adc33b004104ce099845082b304cc14d40d58266035206bc13301ad04b6099812c802b110400a40bf817e0052066c0cd0029050e0a1801482a7060400a4151851600520a5c297002905261498014817702ec00a40c181820052094c129002900862ec8020828b177401041418bb6008209fc5df004104f623080208277138c010413788d2008209ac2b1004104be2338020824f0aac0104125855e0082091c4e1004104862db8020823f16d4010411d8b2a008208bc597004104562dc8020821f0fc4475408384f6020a086c3d30291042e16082648213144438a40df87c630d2054c4f1015100c61ed8030809b1634026407f81be01fa083c591089503fe07b841e803f0f4c00f407d808201f2078c583083103be0208bbe81db010c1e040d3886e034a062c4ab0189034606881b280370fb400d40e98a0a115a03cc42900f1039e07b819300ee0f6c12d88cc81cb1ed404f85a111321dc2070c8a10f6101be1db806e81bb117c01040db841e1d52069c5b1117d033e22480208197000c3e740c5987621e2061c0c907fa220a03ec6ad0a6614c403e40b384ae070a00dc01b06ae008203ac43f13ad006e1f683eb079602cc224807509ce1c4c01a801b018610d421f8c068187188c243401b8b6a138c00d407587d602cc224859507ce0f2c03a843d0ae616b42da83bf016a004c21f8bc0816b12141b58c650e2d02ce1ed809b07d602cc214869881670fac22340b18bd61eea054c4f709fa21bc06d8822814b0a2415f409d886a18b204dc3e70c0901b63d787c900da22b204cc0a1013e1eba04bc43711cd024e0ac810d02a203fa047c1c90d59022e0c383f7117902263d188f30f95020e1308b0b03ce048a03ec42907fa319203cc5bf084210dc20885bb00f223cc5314079886e11145d4406b81ee2a0a026c2f9128501260c18014804b))) (q (ReplayFast.packedGroup 6 0x10c0b380f90a1a033429c40a98bc6179443c406980d20b22000c0a9000102fe0ca8000816f02dc05f40a38146000200cc0b70031030e061800080eb01d4000407d80fa0002062c0c5000105f62fd800080df01bc000405f80be0002034c069000105ee21d800082f32dec000417788720002098c131000103f607e800080cb0194000417591960002020c0410001051e0a380008227044c000414d829a0002079c0f3000105ce0fa8000807700ec0004171856e00020b7c4dd0001059e41880008087010c00041638f6e00020aec5d70001056e281800082ab0bf400041538cea00020a8c8c30001050e513800082732f4c000413392ae0002097cb93000103be07780008253271c000411996a20002087c90f000104365698000820f29c4000410594aa0002080c611000103fe4cc800081f714c400040f98986000207bc1af000103860db800081bf14cc00040cd85d60002064c4bf0001031e26080008183131400040bb893e000204ec1b50001025e1728000808f1414000404584be0002017c047005e1eec02c875c805f01140238059005d019e00080c9070e248c17882bb047a0fcc0dc86de80b30004064804309ba26640da80f3035a0d9a017c00100ce000402184dd133206d402c81cb005e1bac10a8238808b011c3a085e30bda00041fe804309ba2664037802b035e025c37a809d042e01d453181d500890096000806f008613744cc815d004a15b437a83010396175a012c3f3004a054c45e404780e21eec081804680e7048406e843506fa0d52015c001008600aa023c001008613744cc81b5098601cc281805905d608e402381cb073e05bc46e402b89860bac01540b78956000205ac0bb019a1bca055c295182a061c4918ba7108a12043594001801e179400040a5823a04840978144812f02dc06386e08127049434440458246011409d8302811f103c0ad408380061f2201cc207054200e2013c5ef0e9100060308000802f054c0a5800b82d20afa000c0010aa2002c35681690fe204f409f81450fd2048a005c0010aa20424005801700f20a540a58099051a041c00e800f0aa205a401b87f1027a04fc0a2812316ae13ac3f482530b92038407c83b0801700042a8800d0006061c00583fd0d5a10a423f8345090e04f406780cb06d9002e000800d000601e414a801700d6009c11d814b020e003c00e852904e6154404180370fe204f409f81450246124401f87e90b92108400583b10f620f441b9809715ae1ea4168840100ae0c8c0ed808e801714a400581e504a5020e00082b900f305a42a882bf020204fc23e85cc80bb1fc409e81448063111403c40278182005a000c03d002e01c43ea858702d2007401880270eba0964000885d023a033c0a28121023e2a3c02e80930c46214400b81ef07ea003c5d9852901bd0006311858704b2038c027813f0a7a0f6c00784f70a52168437286ed0d46154c1b180010912108409c885107f610fc21a8823020a2a3a013c0310faa061c15f87f1001e053c09e80b509ee14a409f885d0a7a02ac05287ed004e03ec200867910a2121c000809108420d8c5fe89390aa5009e103813f0a7a14a427b81030b0e203439a882308ee0f5c1fe885106e6009c16980970da6048c2a9814506c60da41b285750b461224210838f15ae1a3434b86930926125433086391162020c27c829f033605dc19740ab84e61f540b287bb02b207fc4d38115015500c602882bf0fe2052409e816501fe00c41e5807701ee11da018c05101fe0f6c018885d023e00de08e803681ff00743dd87f1001e04f425d80ff04f21fb2083c3c70f4904165b880ea81270fbc21f809282030afc0bf878a81ff04540a881450ade03fa07bc6790802050c24340b5830e0fdc1a1832908d9017654783e700ba10fc428405d879602d400d403187960f9c428805d0062121a02ec0cf01ba21741eb8823151e10fc02e40eb8246047c09d814081cf0fbc049c0cf021e024c24340a5824e0292072c10b077102ae0918144804f0f3c1698373115224d41a78027180602aa065c05708022bac24040c189ee003a04bc3e315cd012602480c10cf101de006875c807b045c09287f1027a051409f8575023e0cec39d403380a2049c0a882be802f005c075886e802f040443685e5012e04142e2828d0296007413980170eae032c425810d0fce315408387b501ca0c1c01e885706f600842868032807b096c07b80770c9622ec54989e1013e08041ed80e701c6181c1c68123053a0a7c0b8803d0289039608387b504b603dc5d9801b01c9032e08280970b8a032c086c7cf0213013c0b140cb820a052c00b8757020e1ed414687e70172064c5d984e901ee01dc44b86e710da096c124864b1176025c62a8273021a042442b89f90a1e04a200bc097020a171c0c3801710960ff40278486802f000c3e781870196041c3da8105051a1f9c100809718aa17140a5827310da03dc4008387015a04245ee811913f2194c44b84270862141c28688c70dce155401082490cda215c40e892b00ae19e420082dd07ca005c06b412987ea033c30f411b82d2051204bc11b012e16bc08086ac8237212c04b85af06720cd408387b50c4a00742e585c90fce09d40a5842102660804056886d02321d5c12d80b907ce064c50b85e506e604ec0108856823321b442581070f6a) (q (ReplayFast.packedGroup 6 0x77c08282f31696001408880d902be30fc00a8165002e02cc12b87cb01062dc4056868d0afd005600584f10b06001c2d086e50de2238c114801d002a02b4005884716e2205a00ec00b10462dc442e400980c203a400d8071001e1eec0b4800b00ba010400387a90002061c0818035006e0db43d887f1016e04f409f814508ee122429e87e90ad60ff421080090f5e077c1b9810505a22d2c1c78111128e1a3200dc0e900c200f4005806100e201dc00380e90026160c095801b001e13c400e8023013e168437888e30c421dc43df87d5024e045457a828d006e05d40184023801e04ac030807100ee03a43dd800b0082001c3d484f10026160c07886e502d2002c3d180370f620be407180af01da2dc200dc00b025601840388077000e03a40098035002a006c3dd8735101a208c3ea87ed09ea03c437286f11176238c011801d04ea016c0c6809510a2068c0ce8063116a217401c82f901c6012a011c06100e2005443c401b80c200ca009c00b006a1fec031801b02d61d42004c143068e0322003c007060e002403080ab0012000c005800900c2061c2008013000e00b400a400d80160ce40474009800e0104030801500ba004c006829501a622840ba817700120354087400d800e0184020800d01d20422006c00b0b06001c030800d002a004c04c801d025603a400784f10046168437286f10dce1ba44f088e30c1e22a40368027004a1e8c07780890452108457a8c3e804b002c00a801d0ee22b2c01287a50f62101c0224027800e010400c40238026001c020809b003305a401b4013800e0174020814707f610a40ad86ac802315bc086400780160044054801300be00ac01f8071005e009c0c384010006011c04e80f300ae19e400380cb017e0c9415c813d018e2d4c09f40138022010c005803b002303a4038875d004e004412c87d5022e024c08480f50ae20162008c00b01d2011c008809d02d201c40be87ed014608e400e800f09e21d74009885107ce00640508583004e168437286e70dd222ec4f088a9080e008c08b8319049e21743f880d906e6053c08589ac8047011c3ae885101421f5408c8a9301aa021c040802310ba01161b980e480470fd4067811d0785004e0228011801601c43ae8583004e00643dd825b015221e4278801110a2216405c86f111c61fb408a87bb003a01ec08487d48023002c0548027002600fc00880228087000c0058027030e100400c802d808e00b2015c027030e100400c80cf023a121c0f7802b08a500b602b8679000e010a011c02707f6051c04b801902f628040aa85770ae60dfc1288023005a0c84060816906d631a40a04011804e10fc1fd8147012e0064023813102720c7c02a846502d21bd409f817904a20044286812880270fec1bd8075028e018c067811d002605a40534045813a04c4022856b0ae215e41878238808b0274089401980c20064024800b0152018400c80710f76160c20080510006011c02b8679006605943ea805307ca02443f68c3f10ea09e407b88ad100603f200cc01900c201c43dd875d003a21e4022885100b61f542f2803c80b7002c12d858309e2216437888e3091609d43f685e50065011602d8045026202d202cc1730de500660a48019013a29aa00cc149008e027400c81010af203e2022c131012e05341d780e10de9002e022800a8057048406e811a8017002c0158061001603a402c405d8082037c0ab4059824601040b7816300b205a40918041028a03ac06e897480b30104093805c80870f9406b4025851a18945168437020d0056020801502961732005c00b01d20092017c9231266303c02c4025804a05bc021809d01f20d24033853880330524017400b80d20194005806b00e221443ea8165015a00743b888970dce003c124801880d301c43dd406782d203aa032c06101d201440918065001601ac019800f00ce00740588c3f0bd621443ea816502fe1fb412482750dca1bc445d88e304520244045830102ba06f412380d914a5019e03080e9001e00cc005806b0256007405885eb10a201dc0bf87ed049209d444c8a8480cb0c1c00785eb003101665f3823c805f04040878933042a0464164402b852a05bc0868c15021e027410a81190592054a012c09d02cd002e032800a803f0104015400b805e009400581230082007c021805900de05bc11d830102c60aa409d81690fe225d409b8144804b00bc00f800b07660094091804102de08ec0b18169014a03ac4ba402f8016007c2f3842907fa05c40c3807d08fe2dcc2a14025852a019a005c0a9004e01a40178223003e061c0128159001501a605481150246010c0b780ff00d2033409d80f70dea15f43e0821f025e0cc429c80c880d3010c154801f00de03fc3cd8301184224b2032c003003d00ae06f80fb0c01007e02280e90246010c00f804100c210a40b885250d5a039c06f80fb060200ac1118af5029625d406e8073028a1be40b0812c805701043568123008605bc07f802b02ba041c0e580dd00e60cdc04686f880570104021816f01fe02740b3815301f604bc1be8ab300d1007e07480710eba1f5401781ff004e0194411801d10f2007c015819b041609d413f80330fd90196038830700ca051c00c80c482ff006443c4171885201940a383fb02e2056e07d8c648057056c0b7802a825b023409640cd82de) (ReplayFast.packedGroup 4 0x14001800b00e201840008005041e01dc0748125022e0024127824d002200a400380d9037a003439a8ab510f221743f684f305f20f64026807f0d1a003c31480a106e619c44958bfd067e1a7416a8427067a19fc26b400f81d2001408b801100e200040078151012602f4379401180c20004002820f00822284069801e801f00140688000801b002c0678037003a04fa004c0050002052406d40078002001c4118041052a22fc0ba8b87001a301a002c001000a03cc0be809d01d2001c030801501860a5403880090ae215d408f8b810de604cc0f881db0331002603080e9000a05a40058001013a030c00387f1027a04fc0a287e906762df4082833516950016074800100e200143ea8041052a22fc0ba8b870dc60044006400581d20184000800501d201c40308009001e01dc00380130002027400b801b0032002c074801d823e0cea00dc00b01d204740678001000e00d4010813f0aea15cc09a823915da0f2200bc00b000205f43f684f104b2001c42e80e302da0a7400b853d003a0d4a00bc04f027d00560b4867c801300040038823000b0a5403c40018036000c03080e9003601c40048169001600040078187000e00d415f87f104e604f4042813f08ee14f4264833b0fd20f2c1fe80bb066a0ce408f836d028a12242b784210286))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446896 : (runProg 6 (evenMask 217) (s2446896,get4 s2446896 0) p2446896).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  intro h58 h60 h64 h84 h88 h92 h96 h122
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u86 := (R u96 (R u88 (R u84 Z1219 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2446896 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4091,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u57 Z1242 57),Z2267,Z3326⟩,⟨(R u65 Z415 65),Z1518,Z2472,Z3658⟩,⟨Z545,Z1813,(R u84 Z2677 84),Z3890⟩,⟨(R u96 Z796 96),(R u121 Z2102 121),(R u60 (R u57 Z3000 57) 60),Z3979⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4110 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1282,Z2329,Z3388⟩,⟨Z453,Z1565,(R u121 Z2523 121),Z3724⟩,⟨Z605,Z1866,Z2757,Z3922⟩,⟨Z873,Z2154,(R u60 (R Z3076 u58 58) 60),(R Z4016 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4129,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1358,Z2367,Z3498⟩,⟨Z478,(R u37 (R u1 Z1666 1) 37),(R Z2589 u122 122),Z3784⟩,⟨Z694,(R u101 Z1932 101),Z2808,Z3942⟩,⟨Z932,Z2218,(R Z3183 u58 58),Z4037⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u86 86),Z4147,(R (R (R Z296 u69 69) u72 72) u86 86),(R (R (R Z296 u69 69) u72 72) u86 86)⟩,Z1469,Z2414,Z3589⟩,⟨Z499,Z1749,Z2643,Z3841⟩,⟨(R u71 Z745 71),(R u101 (R u71 Z2000 71) 101),(R u57 Z2926 57),(R Z3961 u86 86)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z2236,(R Z3262 u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4095 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u57 Z1251 57),(R u37 Z2278 37),Z3333⟩,⟨(R u65 Z424 65),(R u96 Z1527 96),(R Z2485 u128 128),Z3666⟩,⟨Z571,Z1828,(R u37 Z2719 37),Z3897⟩,⟨(R u1 Z814 1),Z2122,(R u57 Z3010 57),(R Z4003 u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4115,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1311 u58 58),Z2340,Z3410⟩,⟨Z457,(R u96 Z1582 96),Z2537,Z3754⟩,⟨Z631,(R u37 Z1873 37),Z2766,Z3927⟩,⟨Z884,(R Z2164 u122 122),(R u57 Z3123 57),Z4022⟩⟩,⟨⟨⟨Z156,Z4133,Z156,Z156⟩,Z1384,Z2371,Z3531⟩,⟨Z482,(R u101 (R u65 Z1692 65) 101),Z2594,Z3805⟩,⟨Z701,(R u101 Z1937 101),(R (R Z2855 u87 87) u120 120),Z3947⟩,⟨(R u84 Z945 84),Z2222,(R (R Z3205 u122 122) u128 128),Z4041⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4152,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1495,Z2424,Z3610⟩,⟨Z520,Z1754,Z2647,Z3860⟩,⟨(R u71 Z751 71),Z2030,(R u121 Z2935 121),Z3966⟩,⟨Z1028,(R u60 Z2240 60),(R u64 Z3272 64),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4101,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3341⟩,⟨Z440,Z1536,(R u57 Z2490 57),Z3710⟩,⟨(R Z593 u92 92),Z1843,(R u101 Z2734 101),Z3904⟩,⟨(R u65 Z845 65),(R Z2140 u58 58),(R u57 Z3015 57),(R Z4007 u86 86)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4119,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1320,Z2347,Z3433⟩,⟨Z462,(R u96 Z1589 96),Z2560,Z3763⟩,⟨(R Z651 u69 69),(R u101 Z1890 101),Z2784,(R Z3931 u120 120)⟩,⟨Z899,(R Z2169 u122 122),(R u121 Z3137 121),Z4026⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4138,(R u84 Z181 84),(R u84 Z181 84)⟩,(R Z1391 u92 92),Z2377,Z3568⟩,⟨Z486,Z1712,Z2610,Z3826⟩,⟨(R u7 Z713 7),(R u101 Z1941 101),(R u64 Z2873 64),Z3951⟩,⟨(R Z969 u87 87),(R u60 Z2226 60),(R (R Z3210 u122 122) u128 128),Z4045⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4157,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1499,Z2434,Z3635⟩,⟨Z526,Z1758,(R u60 Z2652 60),Z3864⟩,⟨Z769,Z2064,(R u121 Z2939 121),Z3970⟩,⟨(R (R (R Z1073 u69 69) u86 86) u87 87),Z2251,(R u64 (R Z3288 u32 32) 64),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4106,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u121 Z1276 121),(R u101 Z2317 101),Z3382⟩,⟨Z446,Z1545,(R u57 Z2503 57),Z3716⟩,⟨(R Z597 u92 92),Z1849,(R u101 Z2742 101),Z3916⟩,⟨Z859,Z2147,(R u121 Z3039 121),(R Z4011 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4123,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1338 u92 92) u122 122),Z2359,Z3458⟩,⟨Z472,(R u96 (R u88 Z1634 88) 96),(R Z2567 u58 58),Z3778⟩,⟨Z684,(R u101 Z1901 101),(R (R Z2803 u86 86) u120 120),Z3937⟩,⟨Z910,Z2193,(R u121 Z3144 121),(R Z4030 u120 120)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z4142,(R Z189 u72 72),(R Z189 u72 72)⟩,(R u60 Z1404 60),Z2406,Z3574⟩,⟨Z493,Z1730,Z2619,Z3830⟩,⟨(R u71 Z736 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z2922 57),Z3955⟩,⟨(R u88 (R u84 Z1002 84) 88),Z2232,(R Z3258 u128 128),Z4052⟩⟩,⟨⟨⟨Z387,(R Z4163 u120 120),Z387,Z387⟩,Z1507,Z2457,Z3652⟩,⟨Z538,Z1773,Z2659,Z3875⟩,⟨(R u96 Z787 96),(R u57 Z2080 57),(R u121 Z2943 121),Z3974⟩,⟨(R u7 Z1141 7),Z2258,Z3321,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4092,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u57 Z1244 57),(R Z2274 u124 124),Z3327⟩,⟨(R u65 Z418 65),Z1519,Z2476,Z3661⟩,⟨Z546,Z1814,(R u84 Z2683 84),Z3892⟩,⟨Z797,(R u121 Z2106 121),(R u60 (R u57 Z3001 57) 60),(R Z3999 u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4112,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1288,Z2330,Z3390⟩,⟨Z454,Z1566,(R u121 Z2525 121),Z3733⟩,⟨Z609,Z1868,Z2760,Z3924⟩,⟨Z881,Z2156,Z3105,Z4017⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4130,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1363,Z2368,Z3500⟩,⟨Z479,(R u37 (R u1 Z1672 1) 37),(R Z2591 u122 122),Z3786⟩,⟨Z697,(R u101 Z1933 101),Z2811,Z3943⟩,⟨Z935,Z2219,Z3192,Z4038⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4148,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1470,Z2415,Z3591⟩,⟨Z503,Z1750,Z2644,Z3854⟩,⟨(R u71 Z746 71),Z2011,(R u57 Z2927 57),Z3962⟩,⟨(R (R u84 Z1020 84) u92 92),(R u60 Z2237 60),(R u64 (R u60 Z3265 60) 64),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4096 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u57 Z1253 57),(R u37 Z2291 37),Z3335⟩,⟨(R u65 Z427 65),(R u96 Z1529 96),(R Z2486 u128 128),Z3670⟩,⟨Z572,Z1834,Z2722,Z3898⟩,⟨(R u1 Z823 1),Z2126,(R u57 Z3012 57),(R Z4004 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4116,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1312 u58 58),Z2341,Z3412⟩,⟨Z458,(R u96 Z1583 96),Z2541,Z3755⟩,⟨Z644,(R u37 Z1879 37),Z2768,Z3928⟩,⟨(R Z885 u20 20),(R Z2166 u122 122),(R u57 Z3124 57),Z4023⟩⟩,⟨⟨⟨Z159,Z4134,Z159,Z159⟩,(R Z1388 u92 92),Z2372,Z3563⟩,⟨Z483,(R u101 (R u65 Z1698 65) 101),Z2597,Z3806⟩,⟨Z702,(R u101 Z1938 101),(R (R Z2856 u87 87) u120 120),Z3948⟩,⟨(R u84 Z947 84),Z2223,(R (R Z3206 u122 122) u128 128),Z4042⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4153,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1496,Z2427,Z3620⟩,⟨Z522,Z1755,Z2648,Z3861⟩,⟨Z754,Z2048,(R u121 Z2936 121),Z3967⟩,⟨Z1032,(R u60 Z2242 60),(R u64 (R u60 Z3275 60) 64),(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4102,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1270 121),(R u101 Z2311 101),Z3351⟩,⟨Z441,(R u96 Z1538 96),(R u57 Z2493 57),Z3712⟩,⟨Z594,Z1845,(R u101 Z2736 101),Z3906⟩,⟨(R u65 Z847 65),(R Z2141 u58 58),(R u121 Z3036 121),(R Z4008 u86 86)⟩⟩,⟨⟨⟨Z87,Z4120,Z87,Z87⟩,Z1331,Z2348,Z3437⟩,⟨Z467,Z1592,(R Z2562 u58 58),Z3769⟩,⟨Z652,(R u101 Z1891 101),Z2796,(R Z3932 u120 120)⟩,⟨(R u84 Z904 84),Z2170,(R u121 Z3138 121),Z4027⟩⟩,⟨⟨⟨Z182,Z4139,Z182,Z182⟩,(R Z1392 u92 92),Z2380,Z3569⟩,⟨Z487,Z1726,Z2615,Z3827⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1962 7) 37),(R Z2882 u24 24),Z3952⟩,⟨(R u88 (R u84 Z997 84) 88),Z2227,Z3211,(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4158 u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1500,Z2435,Z3641⟩,⟨Z529,Z1760,Z2653,Z3866⟩,⟨Z771,(R u57 Z2067 57),(R u121 Z2940 121),Z3971⟩,⟨Z1083,Z2253,Z3317,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4107,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3384⟩,⟨Z447,(R Z1551 u86 86),Z2511,Z3718⟩,⟨(R Z598 u92 92),Z1853,Z2748,Z3917⟩,⟨Z864,Z2148,(R u121 Z3040 121),(R Z4012 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4124 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1339 u122 122),Z2361,Z3469⟩,⟨Z473,(R u96 Z1635 96),Z2573,Z3780⟩,⟨Z685,(R u101 (R Z1904 u69 69) 101),(R (R Z2805 u86 86) u120 120),Z3938⟩,⟨(R Z915 u86 86),Z2194,(R u121 Z3149 121),Z4032⟩⟩,⟨⟨⟨Z261,(R Z4143 u120 120),Z261,Z261⟩,(R u60 Z1410 60),Z2408,Z3577⟩,⟨Z494,Z1732,Z2632,Z3832⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z2923 57),(R Z3956 u120 120)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R u60 Z2233 60),(R Z3259 u128 128),Z4053⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z4164 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1508,Z2462,Z3653⟩,⟨Z540,Z1787,(R u60 Z2661 60),Z3876⟩,⟨(R u96 Z790 96),(R u121 Z2093 121),(R u121 Z2944 121),Z3975⟩,⟨(R u7 Z1146 7),Z2260,Z3322,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4093,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u57 Z1245 57),(R Z2275 u124 124),Z3328⟩,⟨(R u65 Z421 65),Z1520,(R Z2482 u128 128),Z3663⟩,⟨Z569,Z1817,(R u84 Z2689 84),Z3895⟩,⟨(R u96 Z800 96),(R u121 Z2109 121),(R u60 (R u57 Z3002 57) 60),(R Z4000 u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4113,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1305,Z2335,Z3401⟩,⟨Z455,(R Z1577 u32 32),(R u121 Z2529 121),Z3752⟩,⟨Z628,Z1869,Z2762,Z3925⟩,⟨Z882,Z2158,(R u57 Z3112 57),Z4018⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4131,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1364,Z2369,Z3505⟩,⟨Z480,(R u37 (R u1 Z1677 1) 37),(R Z2592 u122 122),Z3789⟩,⟨Z699,(R u101 Z1934 101),Z2829,Z3944⟩,⟨(R Z938 u20 20),Z2220,Z3193,Z4039⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4149 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1471,Z2418,Z3596⟩,⟨Z512,Z1752,Z2645,Z3858⟩,⟨(R u71 Z748 71),Z2023,(R u57 Z2928 57),Z3963⟩,⟨Z1023,Z2238,(R u64 (R u60 Z3269 60) 64),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4099,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u57 Z1254 57),Z2299,Z3337⟩,⟨(R u65 Z430 65),(R u96 Z1530 96),(R Z2487 u128 128),Z3707⟩,⟨Z573,Z1839,(R u101 Z2729 101),(R Z3901 u86 86)⟩,⟨(R u65 Z840 65),Z2135,(R u57 Z3013 57),(R Z4005 u86 86)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4117,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1313 u58 58),Z2342,Z3428⟩,⟨Z459,(R u96 Z1585 96),Z2544,Z3756⟩,⟨(R Z646 u69 69),(R u37 Z1880 37),Z2771,Z3929⟩,⟨(R u84 Z892 84),(R Z2167 u122 122),(R u121 Z3132 121),Z4024⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4135,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1389 u92 92),Z2374,Z3564⟩,⟨Z484,(R u101 (R u65 Z1703 65) 101),Z2601,Z3820⟩,⟨Z704,(R u101 Z1939 101),(R u64 Z2867 64),Z3949⟩,⟨(R u84 Z952 84),Z2224,(R (R Z3207 u122 122) u128 128),Z4043⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z4154 u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1497,Z2430,Z3632⟩,⟨Z523,Z1756,(R u60 Z2649 60),Z3862⟩,⟨Z758,(R (R Z2060 u72 72) u120 120),(R u121 Z2937 121),Z3968⟩,⟨(R (R (R Z1070 u69 69) u86 86) u87 87),(R u60 Z2243 60),(R u64 (R u60 Z3276 60) 64),Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4103,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u121 Z1271 121),(R u101 Z2313 101),Z3352⟩,⟨Z443,(R u96 Z1539 96),(R u57 Z2497 57),Z3713⟩,⟨(R Z595 u92 92),Z1846,(R u101 Z2738 101),Z3908⟩,⟨(R u65 Z849 65),(R Z2143 u58 58),(R u121 Z3037 121),(R Z4009 u86 86)⟩⟩,⟨⟨⟨Z88,Z4121,Z88,Z88⟩,(R (R Z1336 u92 92) u122 122),Z2356,Z3439⟩,⟨Z469,Z1595,(R Z2563 u58 58),Z3775⟩,⟨Z675,(R u101 Z1892 101),(R (R Z2801 u86 86) u120 120),Z3935⟩,⟨(R u84 Z905 84),Z2183,(R u121 Z3142 121),Z4028⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4140,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1397,Z2382,Z3570⟩,⟨Z488,Z1727,Z2616,Z3828⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1971 7) 37),(R u57 Z2920 57),Z3953⟩,⟨(R u84 Z999 84),(R u60 Z2229 60),Z3237,Z4048⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4160,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1505,Z2439,Z3645⟩,⟨Z531,Z1761,(R u60 Z2655 60),Z3868⟩,⟨(R Z782 u32 32),(R u57 Z2070 57),(R u121 Z2941 121),Z3972⟩,⟨(R Z1098 u24 24),Z2254,Z3318,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4108,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u121 Z1279 121),(R u101 Z2322 101),Z3385⟩,⟨Z450,Z1553,(R u121 Z2516 121),Z3721⟩,⟨Z599,Z1857,Z2753,Z3919⟩,⟨Z869,Z2150,(R u121 Z3041 121),(R (R Z4013 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4125 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1340 u92 92) u122 122),Z2365,Z3472⟩,⟨Z476,(R u96 (R u88 Z1646 88) 96),Z2579,Z3782⟩,⟨Z688,Z1905,Z2806,Z3939⟩,⟨Z917,Z2195,(R u121 Z3150 121),Z4033⟩⟩,⟨⟨⟨Z264,Z4145,Z264,Z264⟩,Z1447,Z2409,Z3578⟩,⟨Z496,Z1735,Z2641,Z3833⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z2924 57),Z3958⟩,⟨(R u88 (R u84 Z1008 84) 88),Z2234,(R Z3260 u128 128),Z4054⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4167,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1509,Z2463,Z3654⟩,⟨Z541,Z1788,(R u60 Z2664 60),Z3880⟩,⟨Z791,(R u121 Z2096 121),(R (R u121 Z2945 121) u122 122),(R Z3976 u120 120)⟩,⟨Z1235,Z2262,Z3324,Z4089⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4094,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u57 Z1248 57),Z2276,Z3331⟩,⟨(R u65 Z422 65),(R Z1524 u32 32),(R Z2484 u128 128),Z3665⟩,⟨Z570,Z1818,Z2700,Z3896⟩,⟨(R u96 Z803 96),Z2117,(R u60 (R u57 Z3003 57) 60),(R Z4001 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1310 u58 58),Z2336,Z3408⟩,⟨Z456,(R u96 Z1580 96),(R u121 Z2532 121),Z3753⟩,⟨Z629,Z1870,Z2765,Z3926⟩,⟨Z883,Z2161,(R u57 Z3118 57),Z4021⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,Z1365,Z2370,Z3506⟩,⟨Z481,(R u37 (R u1 Z1678 1) 37),(R Z2593 u122 122),Z3792⟩,⟨Z700,(R u101 Z1936 101),Z2843,Z3946⟩,⟨(R Z940 u20 20),Z2221,Z3204,Z4040⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4151,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1494,Z2420,Z3601⟩,⟨Z515,Z1753,Z2646,Z3859⟩,⟨(R u71 Z749 71),Z2028,(R (R u57 Z2929 57) u58 58),Z3964⟩,⟨Z1025,(R u60 Z2239 60),(R u64 (R u60 Z3270 60) 64),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4100,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1265 121),(R u101 Z2304 101),Z3339⟩,⟨Z436,Z1533,Z2488,Z3708⟩,⟨Z576,Z1842,(R u101 Z2732 101),(R Z3902 u86 86)⟩,⟨(R u65 Z843 65),(R Z2138 u58 58),(R u57 Z3014 57),(R Z4006 u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4118,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1314 u58 58),Z2346,Z3432⟩,⟨Z460,(R u96 Z1586 96),Z2553,Z3759⟩,⟨(R Z647 u69 69),(R u37 (R Z1888 u5 5) 37),Z2773,Z3930⟩,⟨(R u84 Z894 84),(R Z2168 u122 122),(R u121 Z3136 121),Z4025⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4136 u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1390 u92 92),Z2375,Z3566⟩,⟨Z485,(R u101 (R u65 Z1704 65) 101),Z2604,Z3823⟩,⟨Z705,(R u101 Z1940 101),(R u64 Z2870 64),Z3950⟩,⟨Z958,Z2225,(R Z3209 u122 122),Z4044⟩⟩,⟨⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),Z4156,(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u72 72) u87 87)⟩,Z1498,Z2432,Z3633⟩,⟨Z525,Z1757,Z2650,Z3863⟩,⟨Z759,(R (R Z2061 u72 72) u120 120),(R u121 Z2938 121),Z3969⟩,⟨(R (R (R Z1072 u69 69) u86 86) u87 87),Z2250,(R u64 (R u60 Z3281 60) 64),Z4064⟩⟩⟩,⟨⟨⟨⟨Z35,Z4105,Z35,Z35⟩,(R u121 Z1274 121),(R u101 Z2316 101),Z3353⟩,⟨Z444,(R u96 Z1542 96),(R u57 Z2499 57),Z3715⟩,⟨(R Z596 u92 92),Z1848,(R u101 Z2740 101),Z3914⟩,⟨(R u65 Z851 65),Z2145,(R u121 Z3038 121),(R Z4010 u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4122,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1337 u92 92) u122 122),Z2358,Z3456⟩,⟨Z470,Z1598,(R Z2565 u58 58),Z3776⟩,⟨Z678,(R u101 Z1898 101),(R (R Z2802 u86 86) u120 120),Z3936⟩,⟨(R u84 Z906 84),Z2191,(R u121 Z3143 121),Z4029⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4141,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u60 Z1398 60),Z2404,Z3572⟩,⟨Z491,Z1729,Z2618,Z3829⟩,⟨(R u71 Z733 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z2921 57),Z3954⟩,⟨(R u84 Z1000 84),(R u60 Z2231 60),Z3256,Z4049⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4161,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1506,(R u64 Z2445 64),Z3651⟩,⟨Z535,Z1765,(R u60 Z2658 60),Z3874⟩,⟨(R Z783 u32 32),(R u57 Z2074 57),(R u121 Z2942 121),Z3973⟩,⟨(R Z1102 u24 24),Z2256,Z3319,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4109,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u121 Z1280 121),Z2325,Z3386⟩,⟨Z452,Z1564,(R u121 Z2519 121),Z3722⟩,⟨Z602,Z1865,Z2754,Z3920⟩,⟨Z871,Z2152,(R u64 (R u60 Z3069 60) 64),(R Z4015 u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4128,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1341,Z2366,Z3495⟩,⟨Z477,(R (R u96 (R Z1655 u92 92) 96) u128 128),(R Z2588 u122 122),Z3783⟩,⟨Z690,(R u37 Z1910 37),Z2807,(R Z3941 u86 86)⟩,⟨Z928,Z2217,Z3158,Z4034⟩⟩,⟨⟨⟨Z267,Z4146,Z267,Z267⟩,Z1468,Z2411,Z3579⟩,⟨Z497,Z1737,Z2642,Z3835⟩,⟨(R u71 Z742 71),(R u101 (R u71 Z1999 71) 101),(R u57 Z2925 57),Z3959⟩,⟨(R u88 (R u84 Z1009 84) 88),(R u60 Z2235 60),(R Z3261 u128 128),Z4055⟩⟩,⟨⟨Z410,Z1517,Z2465,Z3656⟩,⟨Z544,Z1799,Z2676,Z3881⟩,⟨(R u96 Z794 96),(R u121 Z2100 121),Z2999,Z3978⟩,⟨(R u57 Z1239 57),Z2264,Z3325,Z4090⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446896 ok2446896)
