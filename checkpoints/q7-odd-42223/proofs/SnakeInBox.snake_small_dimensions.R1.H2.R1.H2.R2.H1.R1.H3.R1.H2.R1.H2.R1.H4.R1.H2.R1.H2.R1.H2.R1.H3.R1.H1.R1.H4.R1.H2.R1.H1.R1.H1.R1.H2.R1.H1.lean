import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2478410 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 1835075) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560081976655523119240) (lf 14967005383) (lf 17114816699)) (node (lf 9961593105864873607174) (lf 132503030849709) (lf 140202833862815) (lf 3293455)) (node (lf 10330573015638421454868) (lf 4228341807) (lf 128108608659625) (lf 3457381)) (node (lf 10625473221738958618640) (lf 1794255) (lf 140203773452463) (lf 10201096216))) (node (node (node (lf 10000343173) (lf 15301640271) (lf 10000343173) (lf 10000343173)) (lf 1053944579064430763) (lf 14564368537) (lf 1153060609606910140)) (node (lf 9731940489) (lf 12617973908) (lf 6913040483) (lf 3178785)) (node (lf 87421711769747) (lf 175926021586976) (lf 15906726059) (lf 3424627)) (node (lf 15235113123) (lf 15906480325) (lf 141303419363565) (lf 10469629980))) (node (node (node (lf 1368199) (lf 15302656100) (lf 1368199) (lf 1368199)) (lf 8707709974640019669132) (lf 68725718605853) (lf 1153061709118554334)) (node (lf 46730922074131) (lf 94905178124558541550665770) (lf 1062977070778040516) (lf 3375425)) (node (lf 121506572230797) (lf 13758931077) (lf 132507057873069) (lf 3539327)) (node (lf 15369314469) (lf 16174948557) (lf 974899) (lf 15033761832))) (node (node (lf 24740957888517) (lf 12819226791) (lf 139103322218653) (lf 3285391)) (node (lf 14295474325) (lf 4094009373) (lf 1071984270166769830) (lf 3178833)) (node (lf 10805829783) (lf 14564335815) (lf 8855504637150434525356) (lf 1835015)) (node (lf 15503581351) (lf 1744981) (lf 7919698008) (lf 138550008840236)))) (node (node (node (node (lf 1597573) (lf 15435874371) (lf 1597573) (lf 1597573)) (lf 1400875) (lf 122060287819926) (lf 2072701)) (node (lf 1302663) (lf 132503030833297) (lf 123710025212113) (lf 3277079)) (node (lf 84122774184073) (lf 12819325103) (lf 16175145189) (lf 3424615)) (node (lf 88521223381137) (lf 1925339) (lf 1974385) (lf 116558433779736))) (node (node (node (lf 13221601413) (lf 16107044943) (lf 13221601413) (lf 13221601413)) (lf 90671650296583557193433100) (lf 104576584825608357357961242) (lf 2089087)) (node (lf 11879456905) (lf 12416508055) (lf 15369789603) (lf 3424553)) (node (lf 120409073868947) (lf 680003) (lf 15772442795) (lf 3219847)) (node (lf 55528088969251) (lf 8707854109071898083468) (lf 141303419347153) (lf 125354795368476))) (node (node (node (lf 22541666230281) (lf 17047486590) (lf 22541666230281) (lf 22541666230281)) (lf 4228259887) (lf 12839352759550854397980) (lf 1148555359906676926)) (node (lf 10268876947) (lf 138001528627387) (lf 1062977070777794724) (lf 3522881)) (node (lf 6936696433977169445004) (lf 125908377247941) (lf 139104396091621) (lf 10470088732)) (node (lf 15369281669) (lf 132505178579089) (lf 679987) (lf 138549740404776))) (node (node (lf 95118293082253) (lf 3288719405) (lf 139103053652125) (lf 3514795)) (node (lf 1252017190627065862) (lf 12685107373) (lf 7047274597) (lf 3424597)) (node (lf 12819095707) (lf 1044949476048404616) (lf 1957999) (lf 15435874311)) (node (lf 57727112224777) (lf 12544182333624451366932) (lf 8389615723) (lf 13893058618)))) (node (node (node (node (lf 1597587) (lf 16912449603) (lf 1597587) (lf 1597587)) (lf 102816082665643) (lf 15101272277) (lf 1711436585126035516)) (node (lf 927837191354318982) (lf 3959840803) (lf 141302345441441) (lf 3490073)) (node (lf 7969822186296669536392) (lf 140200551866527) (lf 1080992019110461608) (lf 3285391)) (node (lf 725166411895472272) (lf 6241755205) (lf 62129856913457) (lf 131951596797976))) (node (node (node (lf 7231862348606289805445) (lf 17046683727) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 90673421238059478307602444) (lf 14832853147) (lf 14093884496544365527102)) (node (lf 14027202705) (lf 12752191638) (lf 8634112179769926238370) (lf 3522861)) (node (lf 981886983952621714) (lf 1859779) (lf 68726792478765) (lf 3441021)) (node (lf 95119098552483) (lf 909391) (lf 9445818464107210014896) (lf 139648446742556))) (node (node (node (lf 10268778629) (lf 139653278580836) (lf 10268778629) (lf 10268778629)) (lf 7449468967) (lf 139103053766869) (lf 141304224686305)) (node (lf 14295408787) (lf 1126003273486385306) (lf 108203214755541699262988326) (lf 3342661)) (node (lf 8117414157133615890572) (lf 8412670172895966150788) (lf 139104396091565) (lf 11543830572)) (node (lf 96218610196643) (lf 132506252353681) (lf 1859795) (lf 13087637548))) (node (node (lf 774704907479523460) (lf 62125695672361) (lf 9298154428528259072156) (lf 3178765)) (node (lf 10671562903) (lf 139100906021037) (lf 7047274537) (lf 3490139)) (node (lf 14966841503) (lf 647245) (lf 110621361578709332299202606) (lf 16912449543)) (node (lf 10920940892388331913224) (lf 121510330785989) (lf 8255266875) (lf 126456320278586)))) (node (node (node (node (lf 1409359877) (lf 14227767375) (lf 1409359877) (lf 1409359877)) (lf 102816082649251) (lf 15101272217) (lf 139105067049149)) (node (lf 2214731785) (lf 12416491669) (lf 9445746397716005126304) (lf 3391773)) (node (lf 32437673631771) (lf 1441185969645944864) (lf 109412288176133265261609002) (lf 3441009)) (node (lf 11476967587) (lf 14027432133) (lf 13577312605488510795824) (lf 94568469331996))) (node (node (node (lf 319495) (lf 126458065109076) (lf 319495) (lf 319495)) (lf 130304812916909) (lf 9224371956933029675162) (lf 141304358756543)) (node (lf 10403094675) (lf 1515673) (lf 13134568226422340206628) (lf 3277119)) (node (lf 85837127663781805736280084) (lf 11953868503918561476612) (lf 68726792429613) (lf 3359103)) (node (lf 125905692565667) (lf 1958095) (lf 9445818463007429755056) (lf 13087604776))) (node (node (node (lf 11342585993) (lf 138554572243056) (lf 11342585993) (lf 11342585993)) (lf 16040468655) (lf 139103322218709) (lf 3187075)) (node (lf 117108257235077) (lf 4094124061) (lf 131407143526599) (lf 3244363)) (node (lf 2080595991) (lf 14027382981) (lf 130307497500845) (lf 1105999)) (node (lf 127005338443943) (lf 14698586323) (lf 8523800679) (lf 15033794604))) (node (node (lf 647185) (lf 7583703081) (lf 140202833862875) (lf 3162383)) (node (lf 1302679) (lf 16980091037) (lf 7584161833) (lf 3318163)) (node (lf 2214846489) (lf 1695949) (lf 140203907735783) (lf 85772107743256)) (node (lf 97318121824393) (lf 972894631594852500) (lf 16980599003) (lf 1597519))))) (node (node (node (node (node (lf 1106053) (lf 1835203) (lf 1106053) (lf 1106053)) (lf 8560118005452542083208) (lf 122060287918278) (lf 16846250171)) (node (lf 1187975) (lf 132503030849705) (lf 17114587355) (lf 3162391)) (node (lf 10330573015638421454856) (lf 4228341791) (lf 16175145191) (lf 3539301)) (node (lf 88521357631641) (lf 1925327) (lf 8855513644349823500462) (lf 13087473688))) (node (node (node (lf 11074084997) (lf 15302516836) (lf 11074084997) (lf 11074084997)) (lf 1053944579064422562) (lf 15101272217) (lf 1153060609606779068)) (node (lf 10805715085) (lf 12349374612) (lf 6778806307) (lf 3424547)) (node (lf 102815008792731) (lf 175925887369248) (lf 16040943843) (lf 3252619)) (node (lf 1017906985415508131) (lf 13758931085) (lf 132507192107217) (lf 13892812828))) (node (node (node (lf 1630343) (lf 15436873830) (lf 1630343) (lf 1630343)) (lf 8707709976289488437388) (lf 68725718556749) (lf 1153061709118554302)) (node (lf 46731190542357) (lf 94905178124558541550665754) (lf 1062977070778040484) (lf 3408193)) (node (lf 121508719730843) (lf 15369674949) (lf 139104127639781) (lf 10200743943)) (node (lf 125905424130181) (lf 14027432081) (lf 1007715) (lf 125355600674856))) (node (node (lf 42334217805837) (lf 16040452263) (lf 139103053717709) (lf 3318163)) (node (lf 14295408773) (lf 8389107757) (lf 1071983720075411622) (lf 3244369)) (node (lf 12819112095) (lf 14564335813) (lf 9298240007368015970476) (lf 1835143)) (node (lf 8486285992611741450374) (lf 48933972369477) (lf 852056) (lf 139649520484396)))) (node (node (node (node (lf 1204359) (lf 15436636262) (lf 1204359) (lf 1204359)) (lf 32438613270563) (lf 122059885166742) (lf 1711436586065690716)) (node (lf 1433735) (lf 132503030800529) (lf 141302345490653) (lf 3293463)) (node (lf 6789122479188201341064) (lf 12819325087) (lf 132506789388457) (lf 3309929)) (node (lf 123705863938201) (lf 1053962173398220994) (lf 62129856946281) (lf 15033630744))) (node (node (node (lf 11074183301) (lf 16107823216) (lf 11074183301) (lf 11074183301)) (lf 90673421238059478307651620) (lf 14967087323) (lf 14093884496544902529118)) (node (lf 14026940553) (lf 12819161239) (lf 15772475619) (lf 3522857)) (node (lf 837756402579759250) (lf 1614019) (lf 9224444023324234498218) (lf 3375485)) (node (lf 55528357404707) (lf 663631) (lf 141303419347121) (lf 126454307012636))) (node (node (node (lf 9740061023700435124228) (lf 126459138850916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 7449485359) (lf 123709890978005) (lf 141304359002353)) (node (lf 117108257235091) (lf 855787295844155546) (lf 1892455) (lf 3547567)) (node (lf 8117414157133615939732) (lf 117111747289221) (lf 132507057823949) (lf 11274616839)) (node (lf 8412490009117514285188) (lf 16175079633) (lf 13651140118577370775602) (lf 139649252048936))) (node (node (lf 112710479126669) (lf 3288719401) (lf 9298167940976811344076) (lf 3547567)) (node (lf 10268893331) (lf 12685107357) (lf 57731273498665) (lf 3490133)) (node (lf 14966579355) (lf 1044953874094915720) (lf 69826572574823) (lf 15436144742)) (node (lf 57727649128457) (lf 12544200348022960848916) (lf 8389615707) (lf 116560715481146)))) (node (node (node (node (lf 1597603) (lf 16913031292) (lf 1597603) (lf 1597603)) (lf 102815948431523) (lf 1777877) (lf 141304224768237)) (node (lf 1187857) (lf 3959840787) (lf 9445746397716005191888) (lf 3522841)) (node (lf 7969822190145161576584) (lf 17114325167) (lf 1925227) (lf 3309935)) (node (lf 1335331) (lf 7315497029) (lf 62129722695729) (lf 138548666662936))) (node (node (node (lf 1105927) (lf 17047347326) (lf 1105927) (lf 1105927)) (lf 103915728511147) (lf 14967070931) (lf 14093884494345342271550)) (node (lf 1204243) (lf 12349390998) (lf 1876069) (lf 3178801)) (node (lf 1286173) (lf 1613893) (lf 68727060930661) (lf 3473789)) (node (lf 11342749859) (lf 1712335) (lf 8892402629997261095088) (lf 94569274638376))) (node (node (node (lf 11342520453) (lf 131956831289446) (lf 11342520453) (lf 11342520453)) (lf 7449600047) (lf 121510733455517) (lf 141304291885296)) (node (lf 86321931657349) (lf 1126004372998013082) (lf 108203214782563297027211302) (lf 3227975)) (node (lf 2214846491) (lf 1630279) (lf 132507057627309) (lf 12483354682)) (node (lf 11342766243) (lf 6107603027) (lf 16779067602) (lf 11543371820))) (node (node (lf 918820095555379332) (lf 3288702993) (lf 1826911) (lf 3195149)) (node (lf 1253527) (lf 139100906021021) (lf 7584161893) (lf 3178845)) (node (lf 1318945) (lf 745551) (lf 132507192090855) (lf 16912539772)) (node (lf 97318121824421) (lf 121510330785941) (lf 8255135803) (lf 131953878499386)))) (node (node (node (node (lf 4630585349) (lf 14228774996) (lf 4630585349) (lf 4630585349)) (lf 129205167022243) (lf 1777817) (lf 141304224653501)) (node (lf 3288473609) (lf 12684927125) (lf 9445746397715736690848) (lf 3440925)) (node (lf 32437539397651) (lf 175926021685296) (lf 16040960235) (lf 3457393)) (node (lf 15235063971) (lf 14832771277) (lf 13577312605488242360368) (lf 102265050841116))) (node (node (node (lf 581639) (lf 131955623329876) (lf 581639) (lf 581639)) (lf 130304812884133) (lf 1810525) (lf 140204578824383)) (node (lf 10403111059) (lf 12416524441) (lf 13134550210374361710628) (lf 3309887)) (node (lf 85837127663781805736230924) (lf 11953940561512599404548) (lf 68726792233005) (lf 3383707)) (node (lf 15369281699) (lf 1712209) (lf 1007735) (lf 11274936360))) (node (node (node (lf 11342651529) (lf 139654083887216) (lf 11342651529) (lf 11342651529)) (lf 11745452199) (lf 123709890928797) (lf 3195139)) (node (lf 14295441557) (lf 8389107771) (lf 1071984270166999238) (lf 3260747)) (node (lf 4228112411) (lf 14564253893) (lf 139104127393965) (lf 1695879)) (node (lf 15503532199) (lf 14295916691) (lf 7919698008) (lf 125355869110316))) (node (node (lf 385031) (lf 7583703057) (lf 123710025195679) (lf 3211535)) (node (lf 1253401) (lf 139100905906333) (lf 13282160193960349040680) (lf 3514795)) (node (lf 2214830105) (lf 1679555) (lf 132507192058031) (lf 92369177608216)) (node (lf 101716705222821) (lf 990909030104334484) (lf 16980598971) (lf 1695939))))) (node (node (node (node (node (lf 1204357) (lf 15301640259) (lf 1204357) (lf 1204357)) (lf 8560118009301034123400) (lf 122060287918230) (lf 16846119099)) (node (lf 1302673) (lf 97318390276241) (lf 17114587295) (lf 3211543)) (node (lf 10330573015638421438472) (lf 8523341883) (lf 132506789404841) (lf 3359079)) (node (lf 123705863954589) (lf 1794243) (lf 9372026984762365821102) (lf 10201194520))) (node (node (node (lf 13221568645) (lf 15435874383) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 1794139) (lf 1139548160517701820)) (node (lf 11879456909) (lf 12617810068) (lf 15504023779) (lf 3326247)) (node (lf 102814874558611) (lf 565315) (lf 16846282987) (lf 3449251)) (node (lf 1351717) (lf 15906611405) (lf 132507192107185) (lf 116558702215196))) (node (node (node (lf 1122313) (lf 16107962480) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 68725718556701) (lf 1153061709118423230)) (node (lf 46730922074117) (lf 94905178124558541550600218) (lf 1044961022799544484) (lf 3440961)) (node (lf 121508719763613) (lf 14295801989) (lf 130307900350637) (lf 10201653272)) (node (lf 11611185285) (lf 132506252353741) (lf 1007699) (lf 126455112319016))) (node (node (lf 9887797112474236461060) (lf 16040583343) (lf 121510330736797) (lf 3326211)) (node (lf 7822122132367603810436) (lf 8389107741) (lf 1908841) (lf 3375445)) (node (lf 14966595743) (lf 1044953874766020804) (lf 9298226494919463764140) (lf 15301640199)) (node (lf 1384489) (lf 12544200349672429731908) (lf 2056315) (lf 13087752250)))) (node (node (node (node (lf 1335431) (lf 16107044931) (lf 1335431) (lf 1335431)) (lf 58827831877675) (lf 1777753) (lf 1711436586065690684)) (node (lf 1433759) (lf 797232803100295312) (lf 123710025212065) (lf 3408153)) (node (lf 7969714099905612644488) (lf 17114325179) (lf 15638241449) (lf 3359083)) (node (lf 123705863938193) (lf 1679437) (lf 62129856946257) (lf 125354526933016))) (node (node (node (lf 13221666949) (lf 16912449615) (lf 13221666949) (lf 13221666949)) (lf 90673421238059478307651596) (lf 14832853203) (lf 14093884496544902529086)) (node (lf 11879587985) (lf 104465954029718) (lf 15504007331) (lf 3391789)) (node (lf 981871590655615122) (lf 1630403) (lf 1941613) (lf 3391869)) (node (lf 55528357437477) (lf 647239) (lf 141303419117745) (lf 131951865233436))) (node (node (node (lf 92918464454789) (lf 131956697071716) (lf 92918464454789) (lf 92918464454789)) (lf 4228243499) (lf 139103322218715) (lf 141304359002337)) (node (lf 10537312403) (lf 1126004373065261226) (lf 108203214782563847118798918) (lf 3178821)) (node (lf 8117414157133615939724) (lf 125907840311429) (lf 132507057823917) (lf 11275395112)) (node (lf 1368103) (lf 15101206673) (lf 2056419) (lf 102266124582956))) (node (node (lf 95118293049477) (lf 3288703017) (lf 8265136760400524181660) (lf 3383707)) (node (lf 10268893331) (lf 16980091067) (lf 7584161895) (lf 3539285)) (node (lf 12819095703) (lf 1044953874766020744) (lf 69826572574767) (lf 16107044871)) (node (lf 10920940892388331929636) (lf 12544200349672429617172) (lf 8389615675) (lf 15033909306)))) (node (node (node (node (lf 873787397950718084) (lf 17046683715) (lf 873787397950718084) (lf 873787397950718084)) (lf 129204227498147) (lf 14564368537) (lf 141304224768189)) (node (lf 1140957193) (lf 12685090981) (lf 8302034753247350751392) (lf 3162395)) (node (lf 7969822190145161560200) (lf 17114325151) (lf 7449976939) (lf 3375473)) (node (lf 87650737709102135901454371) (lf 5167947789) (lf 13577312605488510992464) (lf 139648178307096))) (node (node (node (lf 73735) (lf 15034122324) (lf 73735) (lf 73735)) (lf 130304812884139) (lf 16846151899) (lf 141304358985967)) (node (lf 1812127763) (lf 12752044182) (lf 59930430971973) (lf 3359035)) (node (lf 51129237069837) (lf 55531042086981) (lf 62129722662957) (lf 3506557)) (node (lf 125905424130211) (lf 1695943) (lf 9445818464107209818288) (lf 102265856147496))) (node (node (node (lf 92919001391241) (lf 138553901154406) (lf 92919001391241) (lf 92919001391241)) (lf 11879702695) (lf 139103053766813) (lf 141304291885280)) (node (lf 10537345173) (lf 1548349) (lf 131407277777123) (lf 3162443)) (node (lf 4228128799) (lf 1468216364241534982) (lf 139104127590605) (lf 1597447)) (node (lf 127004935774371) (lf 5704933395) (lf 1040503) (lf 13892943916))) (node (node (lf 253969) (lf 7583703085) (lf 1576312102422429726) (lf 3244301)) (node (lf 10671546515) (lf 12684992669) (lf 62129454227497) (lf 3277149)) (node (lf 18144022470681) (lf 876623) (lf 140203907735787) (lf 17046683655)) (node (lf 92919941079177) (lf 990910679573217476) (lf 17114833147) (lf 138550948364346)))) (node (node (node (node (lf 2483134469) (lf 1835087) (lf 2483134469) (lf 2483134469)) (lf 837765199746654370) (lf 15101272277) (lf 139104127525053)) (node (lf 3288604689) (lf 103366442385556) (lf 9445746396616225063072) (lf 3490077)) (node (lf 50031738724379) (lf 175926021685280) (lf 15906726115) (lf 3482023)) (node (lf 11476983971) (lf 15906513101) (lf 13577312604388730732592) (lf 10469531676))) (node (node (node (lf 1122439) (lf 138552693194836) (lf 1122439) (lf 1122439)) (lf 6936768500368374268044) (lf 68725718605909) (lf 140204578693311)) (node (lf 945840594210685075) (lf 12416524441) (lf 13134568226422339960868) (lf 3326271)) (node (lf 88521223397525) (lf 14295867589) (lf 132507057873125) (lf 3408255)) (node (lf 11611218085) (lf 1513254010252525584) (lf 974947) (lf 13892911144))) (node (node (node (lf 6198790635083801870468) (lf 139654889193596) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12819226795) (lf 139103322218701) (lf 3227907)) (node (lf 10537312389) (lf 68723570860077) (lf 1071984270166999206) (lf 3293515)) (node (lf 4228112407) (lf 15637995717) (lf 9298240007368016167116) (lf 14227767303)) (node (lf 11745419427) (lf 1794259) (lf 966760) (lf 126455380754476))) (node (node (lf 647199) (lf 91882494582086001678942224) (lf 17114603743) (lf 3244303)) (node (lf 48930482233353) (lf 1135011022429847708) (lf 132506789404901) (lf 3391845)) (node (lf 2214830097) (lf 1794253) (lf 140203907735727) (lf 94568200896536)) (node (lf 6789194545579406164104) (lf 990910679573102740) (lf 17114816747) (lf 14227767363))))) (node (node (node (node (node (lf 1335429) (lf 15302418532) (lf 1335429) (lf 1335429)) (lf 8560118009301034107016) (lf 118761350283414) (lf 9372081034554964132026)) (node (lf 1433745) (lf 132503030833321) (lf 9371954918371161129118) (lf 3227927)) (node (lf 88520954929301) (lf 11732696719070832476190) (lf 15638257833) (lf 3408231)) (node (lf 123705863954585) (lf 1925315) (lf 9372022478413690945710) (lf 13892780056))) (node (node (node (lf 10000375941) (lf 15436734566) (lf 10000375941) (lf 10000375941)) (lf 59926672416805) (lf 6376104027) (lf 1153060608667254972)) (node (lf 10805715081) (lf 12819308711) (lf 15772459235) (lf 3408169)) (node (lf 120409073885339) (lf 581699) (lf 16040943787) (lf 3187075)) (node (lf 24741763391523) (lf 14832738445) (lf 132507192074417) (lf 15033663516))) (node (node (node (lf 22541666164741) (lf 16913268860) (lf 22541666164741) (lf 22541666164741)) (lf 3288719399) (lf 68725718491165) (lf 1153061708313116862)) (node (lf 86321931657363) (lf 105016045559979) (lf 1062975421309026468) (lf 3473729)) (node (lf 121506572181645) (lf 15369543813) (lf 139104127639725) (lf 10469212167)) (node (lf 15369347237) (lf 123709085556881) (lf 811059) (lf 131952670539816))) (node (node (lf 9887797121270329483268) (lf 1450033) (lf 139103053717661) (lf 3416479)) (node (lf 1237015) (lf 68723570745373) (lf 62129454243941) (lf 3391829)) (node (lf 10671579287) (lf 972891882010476680) (lf 9298240007367613317292) (lf 15301927012)) (node (lf 57727112241161) (lf 12544200349672429731860) (lf 8523849851) (lf 12482895930)))) (node (node (node (node (lf 1335443) (lf 16107724912) (lf 1335443) (lf 1335443)) (lf 58827831894059) (lf 5973385241) (lf 1711436586065559612)) (node (lf 1695919) (lf 1080961229026328720) (lf 141302345490593) (lf 3424537)) (node (lf 7969822190145161576596) (lf 140200551866543) (lf 16175145129) (lf 3211631)) (node (lf 123705863905425) (lf 5436448837) (lf 62129856913489) (lf 126454038577176))) (node (node (node (lf 13221798021) (lf 16913129596) (lf 13221798021) (lf 13221798021)) (lf 90673421238057828838834188) (lf 16846135515) (lf 14093884496544902398014)) (node (lf 14027071633) (lf 12752191654) (lf 15772442787) (lf 3440941)) (node (lf 981886983952629915) (lf 1728707) (lf 68726792478821) (lf 3416479)) (node (lf 55528088969221) (lf 778319) (lf 9445818464107210014928) (lf 138548935098396))) (node (node (node (lf 9731907717) (lf 138553766936676) (lf 9731907717) (lf 9731907717)) (lf 4228243495) (lf 123709890977949) (lf 141304358904033)) (node (lf 117108525670547) (lf 1126004373065261210) (lf 108203214782563847118798886) (lf 3227973)) (node (lf 8117414155484147122316) (lf 125908377182341) (lf 139104396091597) (lf 11543085063)) (node (lf 10847144907794660253702) (lf 16174948497) (lf 2056403) (lf 11543273516))) (node (node (lf 112711552966797) (lf 26941055115281) (lf 9298167940976811278492) (lf 3326217)) (node (lf 10671562903) (lf 103916399599773) (lf 62129454243881) (lf 3359067)) (node (lf 14966579351) (lf 1044953874766004360) (lf 110620845065368920025317422) (lf 16107233392)) (node (lf 10920940888539839889416) (lf 119311307530437) (lf 8523833403) (lf 125356808634426)))) (node (node (node (node (lf 872488965) (lf 17047249022) (lf 872488965) (lf 872488965)) (lf 129205167038635) (lf 1843417) (lf 139105067180221)) (node (lf 3288473613) (lf 12685090965) (lf 9445746397716005191840) (lf 3195163)) (node (lf 1269787) (lf 1144019321196232862) (lf 7315742763) (lf 3408241)) (node (lf 11208532131) (lf 7315628109) (lf 13577312605488510992432) (lf 92369446043676))) (node (node (node (lf 188423) (lf 125358553464916) (lf 188423) (lf 188423)) (lf 103915728511141) (lf 14967070875) (lf 141304358887647)) (node (lf 10134659219) (lf 1515689) (lf 13134568226422340206660) (lf 3522875)) (node (lf 85835946946058649289785356) (lf 55531042021381) (lf 68727060930605) (lf 3539325)) (node (lf 11611185315) (lf 1827023) (lf 9445818464106941382832) (lf 11274838056))) (node (node (node (lf 10268844169) (lf 139653412798566) (lf 10268844169) (lf 10268844169)) (lf 12819243183) (lf 123709890928845) (lf 141304157569248)) (node (lf 10268876933) (lf 4094124077) (lf 131407277777063) (lf 3195211)) (node (lf 6375612447) (lf 1892551) (lf 139104127590573) (lf 1597575)) (node (lf 11745435815) (lf 1745107) (lf 974951) (lf 116559775957036))) (node (node (lf 385041) (lf 3288670225) (lf 15101321435) (lf 3326221)) (node (lf 1237139) (lf 16980091053) (lf 7047258153) (lf 3277151)) (node (lf 2214846493) (lf 12175328519692063703106) (lf 132507192090799) (lf 17046757502)) (node (lf 128104447402149) (lf 990910679573217428) (lf 16980599019) (lf 139650460008506)))) (node (node (node (node (lf 4630814725) (lf 1835215) (lf 4630814725) (lf 4630814725)) (lf 1053937981860438178) (lf 123709622493337) (lf 1153060609606910172)) (node (lf 5436088337) (lf 12617973924) (lf 1859683) (lf 3522845)) (node (lf 10404368998033204142098) (lf 1441185969645944864) (lf 16846266603) (lf 3539313)) (node (lf 15235080355) (lf 14832738501) (lf 132507192107241) (lf 13087506460))) (node (node (node (lf 1237127) (lf 139652204838996) (lf 1237127) (lf 1237127)) (lf 8707709976289488486540) (lf 51133398294557) (lf 140203773386943)) (node (lf 1220629) (lf 1531963) (lf 130307497681093) (lf 3350935)) (node (lf 121506572230805) (lf 15369609413) (lf 139104396091627) (lf 3441023)) (node (lf 11342749829) (lf 15101206733) (lf 974931) (lf 116559507521576))) (node (node (lf 24740957921293) (lf 16040452267) (lf 123709890863261) (lf 3252619)) (node (lf 117108525670533) (lf 68723570860061) (lf 1044962122311188646) (lf 3342667)) (node (lf 6375858207) (lf 13356277897) (lf 9298240007368016167084) (lf 14228185172)) (node (lf 15503515811) (lf 1728659) (lf 966744) (lf 131952938975276))) (node (node (lf 647215) (lf 97318524526761) (lf 15101321375) (lf 3260687)) (node (lf 10330320810210796666888) (lf 1564735) (lf 15638257893) (lf 3424613)) (node (lf 2214797329) (lf 1925325) (lf 140203773485287) (lf 102264782405656)) (node (lf 8560118009301034123428) (lf 14967054487) (lf 17114816731) (lf 14228676692))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x217e27984e910a5 0x217c42584ed1099 0x218e1a183f490c3 0xa840df80c90029) (w 0x52432c2bd053e 0x6fc00a4387870e 0x61404848678366 0x1c9c3594869831a)) (q (w 0xa2c2db46b38cf2 0x17b4306486b87a2 0x21be1c4847090db 0x1b62438c4590c3d) (w 0x41bb865d0e46 0x113422e838a90e7 0x21de39786e690eb 0x21e622884630715))) (q (q (w 0x1c02364c66b0d91 0x197c32e487b8e3a 0x46c33a865d8002 0x19e09d813900ce) (w 0x12c208dc7250d89 0x3c0e5465f8336 0x1cec3824675800a 0x21fe1e8849890fb)) (q (w 0x1b0c396c72f0e59 0xe2a441c31d1103 0x130a442c44b08ae 0x90a443c54d038e) (w 0x384152488980d2 0x22360c780909117 0xfda447c4450c1d 0x1a32448c0cb07b6)))) (q (q (q (w 0xf5c20148938e5e 0x117c227838a912b 0x226639d86c0912f 0x138425582650b09) (w 0x226e0ed82af09be 0x18aa44ec3d70809 0x72400a489f88e6 0x5ec19148a18376)) (q (w 0x129428084dc9147 0x229e39d8738914b 0x1ce2384c7250e11 0x34415048999132) (w 0x22ae45387149153 0x101a456c72d0e2d 0x220419148af87ae 0x22ce22c83f69163))) (q (q (w 0x188a45ac5f50c41 0x116c1fb48b788ce 0x17441f784c49173 0x19ec39486d687df) (w 0x1c5245dc08106ee 0x5ac09647158e76 0x22fe25785d2917b 0xc7a341c7270d05)) (q (w 0x70410148c19132 0x52461c50d057a 0x1bfa3f2c7e50ea6 0xf6c05e46ff8e4a) (w 0x32e0658014918b 0x242463c3cb0939 0xfd2464c75f1036 0x13b42ee48cb8ba2))))) (q (q (q (q (w 0x233e1e5836c919b 0x1f6a3ffc7ff0029 0xcfc26348d1837a 0x23562ab862091a7) (w 0x231246bc0c90541 0x1cbc35648d981a2 0x1a1439486968d5b 0x1a5e27985dc8d0b)) (q (w 0x174425480cb07f1 0x198e331868a8197 0xa7a345c5510c41 0xaf443288db8366) (w 0x1bf639786fc90cb 0x19ac34f48dd8e2e 0x237e0b180908d3f 0x1bec39a48e184ae))) (q (q (w 0x23960e8809091c7 0x54195832d06d5 0x128427484ba91cf 0x23ae0e982b291d3) (w 0x1cca476c3430989 0x17b430748ef8e3a 0x179c29c860c91e3 0x23d61ab840691e7)) (q (w 0x190a47bc60105a5 0x17d430f48f98af2 0x23f617b829e91f7 0x23fe2eb83570f1d) (w 0x24061d0839f0c3d 0x81a481c3150561 0x642482c1bd050e 0x241e249849d02ca)))) (q (q (q (w 0x1a62484c5490985 0x6dc47e46998e5e 0x175c1ab87c48e5f 0x24360db82a49217) (w 0x1294260490f85ee 0x244e0da82029223 0x81248ac25d0121 0x75c04849178506)) (q (w 0x1c1638a87049233 0x127238ac8a70e55 0x62c48dc3cb0846 0x17e41c5491d88c2) (w 0x1272490c5f7123f 0x1ce43174923877e 0xc34158466d8cda 0x249617986228e73))) (q (q (w 0x2452493c27f0121 0x245616782d102c6 0x24a62fd860110b9 0xfda495c18b0219) (w 0x24be233892d87ae 0x1012498c21305a1 0x11f432249338b9e 0x24249bc64d126b)) (q (w 0xfa2188c30f0622 0x1b0c2df86670dce 0xa8a333c3230bbe 0xb8c3ec49398382) (w 0x1fd249ec8471277 0x19a434e493f85ae 0x1a7618482cc8cd3 0xdda4a0c2e9059d)))))) (q (q (q (q (q (w 0x12a426146d78dae 0x25161a184c09287 0xb3a34ec2110d39 0x2444a3c1230616) (w 0x1944345469d8d3a 0x24ae211892a9293 0x1cc4374c7250dd1 0x15f414185b69297)) (q (w 0x20ec3288834929b 0x18cc2dd8630929f 0x5ac21b84868c63 0x14fc2a7891e8c67) (w 0x4aa48fc6270c46 0x179c306495182d2 0x255607988f492a7 0x255e32c86d506ed))) (q (q (w 0xcec36a87270d99 0x25662ea85dc8dab 0x103c3d283571129 0xd5c204495b881a) (w 0x1de44afc0f312bb 0x11f42f1840d12b6 0x25643d885d70f56 0x25861e7809092b7)) (q (w 0x17724b1c33d07e9 0x17d447c495b92b6 0x256e4ad87a691f3 0x1e5a4b2c87912c5) (w 0x12940ed87a909ee 0x15e41ab84db09c2 0x17542eb87b10f56 0xd141b5496789ca)))) (q (q (q (w 0x76c26f496980a2 0x13024b6c35712d7 0x25c629e896f894e 0xf5c1a183f5110a) (w 0x25ce0e084c2910b 0x174a4bac0ed0809 0x25cc2a48471085e 0xcfc3cf87a3110a)) (q (w 0x1e9c1e5805b06de 0x63c472820092e7 0x124c24a85ab030e 0x130c29e838b08ee) (w 0xa0c0484201836a 0x123c0c785b90b57 0x16cc29285d2891f 0x130c247811303f6))) (q (q (w 0x11fc23b838b0a7a 0x80400a80ed080a 0x1e8c3cf874912e6 0x16c1b78347067e) (w 0x7ee27287a70796 0xe2c07684770809 0x7ec25484a7002a 0xcfc3cf87a30e92)) (q (w 0xf2c02d836f068e 0x130a0fdc4e50f4e 0xe2c00a853d036a 0x7ec2e883dd07be) (w 0x16c1b7833f068e 0x22143d2840f0ef2 0x13943d1879f0e92 0x1ea42788797081a))))) (q (q (q (q (w 0x13b43d683cb09d2 0xd920fdc7ab0f4e 0x22541a183f50912 0xf7c201420187ae) (w 0xd1c048801508fe 0x16c1b6836b079a 0x8043d2840f0ef2 0x129426f81d503b2)) (q (w 0x13cc27c87a90f2e 0x13943d1879f0e92 0x100a100c357081a 0x1e5a244c47707ba) (w 0x103c27b877900b6 0xcf419f87a50f52 0x15cc25584da891f 0xdb4244848f0716))) (q (q (w 0x8043d683cb06ca 0x1e7c20681fb06ae 0x7ee3d384e50f46 0x16ba100c5d50bbd) (w 0x175c2ef448f8a7e 0x25aa472c7ab110b 0x13e43d48797094a 0x256c27287ad09e6)) (q (w 0x259e4b385de92d7 0x23944ad81fb12d6 0x259a472c95b03f6 0x1eaa0fdc95b03f6) (w 0x7ec3d684ed06ae 0x124a0fdc95b11ca 0xd241c548e588ee 0x256e1fa85f70bf2)))) (q (q (q (w 0x13124b3c4e511d9 0x25ae252834309fe 0xfd24b9c3d907f5 0x173c4ad49778692) (w 0x594056809092b7 0x19fc38886b892f3 0xef24bdc081060e 0x20433c86590dc2)) (q (w 0x2e4218812c8cb3 0x25ce22889728dc3 0x247c310839f1241 0x12e42e1860c923f) (w 0x18bc38a860e92fb 0x2606440831a92ff 0x137a4c1c50103fd 0x2616252835709fe))) (q (q (w 0x189c31085f710e9 0x262607982b2930f 0x1a3a446c1871119 0xd1c262411b8236) (w 0x129c43a861e9317 0x674111498d8b9a 0x104c1fa498f84b6 0x1b6a4c8c5cf067a)) (q (w 0x1bd4330c3770cc2 0x1bd616b831a8db7 0x215a4c9c1d3055d 0x25924cac5d712aa) (w 0x20cc49085f70b9e 0x248a4b2c5f5102e 0x143c2dc49238846 0x266619f84c0932f))))))) (q (q (q (q (q (q (w 0x103420789950f29 0x266e28084c2932b 0x267607982bb0561 0x17342eb896d10ad) (w 0x267e2eb885692db 0xac24d0c33307d9 0x3cc20349a381e6 0x1b9e44986e6934b)) (q (w 0xdda449c17b0639 0xb6444946d98db2 0x26a607b82b2934f 0xa924d5c4fd0985) (w 0x1c9435449ad838e 0x26be15b829e8d53 0x26ce17b89b1837a 0xaba4c3c651130d))) (q (q (w 0x26de15b89b583b6 0x178c272896d0bbd 0xf042dc496d8bea 0x26ee27485e29373) (w 0x219c14d80ed0179 0x80a433c8650b9e 0x101c0e883a906ba 0x35c083801500e2)) (q (w 0x4bc43382a30192 0x248c0c3888d031e 0xbe430a861705ee 0xefc02d8865057a) (w 0x103c424879510ea 0x17dc2e7896d081a 0x24843bb85fb0bf2 0x41e2fa88171066)))) (q (q (q (w 0x178a097c4e50bc5 0x15544cc41d189ee 0x173427284f710a2 0x1f2c40b88331242) (w 0x2622083c5f5020e 0x185e0e686158572 0x41c2f189950bb9 0x1272083c5f50b9e)) (q (w 0xbfc4d14865882e 0x21d620785e290cf 0x173c24e839907e9 0x25b620e88489247) (w 0xbe44cac0e10541 0x20fc21089649333 0xa824dec5f5020e 0x19ec04049bf81b6))) (q (q (w 0x178c20689648cf7 0x17d4083883f09e6 0x19ae335869292cb 0x17d4083896d107d) (w 0x68c26b85868d27 0x5411085b90b6a 0x34414d8087015a 0xfdc49189070696)) (q (w 0xbe417b869307ea 0x216c2a783c5130e 0x17ec2e785cd12ca 0x20fc43c89210eee) (w 0x20cc2fb8817020e 0xd2e2fa8849137a 0xd2c428841112b5 0x41c41f88791092))))) (q (q (q (q (w 0x17d441985f7102e 0xfec06888a08697 0x173c2e68349098e 0x20fc43c89210eee) (w 0x20cc2fb8817020e 0x184e1a586130bea 0x17dc43c89911241 0x205c083883f1066)) (q (w 0x1c9434746938bea 0x21e6299860c8d1f 0x1c02348c8e30d21 0x1acc040470191de) (w 0x2286456859c8d67 0x252c1f348ef8c1a 0x24862e283e6920f 0xa7a491c05b06d5))) (q (q (w 0xb6c436494b85d6 0x259627985e292b7 0xacc158826111bd 0x25b6228843891bf) (w 0x261e1eb841307ed 0x26f6081811b0645 0xdda4e0c2e90549 0xf7424346df8dbe)) (q (w 0x174a4e1c4070812 0x15e426d49c5895a 0x76c02d8204938f 0x1b3e39186ce9393) (w 0x272e034818902a1 0x8124e6c2ab0409 0x68a4e7c28b00b2 0x84c11e49d18426)))) (q (q (q (w 0x70c26149d38362 0x275e293821e93ab 0x271a3a9c7530121 0x76c4c249d9894a) (w 0x277628484c093b7 0x13724efc4f90bb9 0x21324f0c1d90b02 0xf924f1c5390a6e)) (q (w 0x18424f2c60f0b8a 0x16da375c6eb11c6 0x21ba471c3b90766 0x3cc089486f86fe) (w 0x27a61e6849a93cf 0x27ae18983150121 0x149415781db0b05 0x27b632386450772))) (q (q (w 0x27be195832d06c9 0x225e3dc88970f2d 0xd924f8c5cf0c81 0x15a444f49f38666) (w 0x129426d8409113f 0xe6c1b249f586ae 0x17544cf49f7873e 0x76c4c2878c933f)) (q (w 0xe9428d838a93f3 0x27ca4fdc5b70b72 0x3bc48c49f386a6 0x138248cc2b1055e) (w 0x19124fec3b9076a 0x24ce23e84171266 0x27fe2ba85410b69 0x16da500c13308e1)))))) (q (q (q (q (q (w 0x1d12501c5030af2 0xfc01e87491256 0xd4619583509257 0x18ba4f7c9ef13f5) (w 0x154c2da49fb8bce 0x281e1d2846a940b 0x242504c40f0f15 0x19fa505c6490b02)) (q (w 0x1b541bb467f8e22 0x1c462f3860e8dab 0x2836078847f0811 0x1a82507c57f0c85) (w 0x19e604086790e4e 0x176a350c54d0991 0xb32508c5d709da 0xbbc509c603042e))) (q (q (w 0x285e02d8114942b 0x1d4a50cc4f912b1 0x10415647538fd2 0x3cc20442ad807e) (w 0x2876483860e9437 0xaba50fc47d0c91 0xad2510c9ed03ae 0x1912511c03f0082)) (q (w 0xac2512c42f0856 0xf2c24a4a2781f2 0x180c1664a298846 0x28b610982cc9457) (w 0xa0614482810121 0xf2c517c4170925 0x11cc3364a3188fa 0x28ce07b82b08cdb)))) (q (q (q (w 0x238251ac4a90345 0x1cec35a40ad815a 0x1ade36586b68d6b 0x238627b84f91099) (w 0x192232dc65b0001 0x19fc0404a378c02 0x248e1ab89228cff 0x125a51cc35709b5)) (q (w 0xedc3194a3b88fa 0x1b8609f86e08c67 0x161a4ebc25f13ad 0xcc425845878772) (w 0x197e198865e8963 0x121a2c2c3b90b09 0xee42c14487876e 0x78e02081e28b07))) (q (q (w 0x25e202ec03d00b9 0xc3451b4979876e 0x3a601b80e8946f 0xd521dec3ab0779) (w 0xd4025403b8076 0xce619283388097 0x15ba1aac3af08e9 0xc9419d44758762)) (q (w 0x73e01c81ce8677 0x230a2b7c3b10ae1 0x10844b4457180b6 0x25a61ec896c9187) (w 0x273a44bc7bd112d 0xcc44c6496d8a1e 0x32e19880ca931b 0x27ba48fc32b123d))))) (q (q (q (q (w 0xaec48c48e391c6 0x226e15b889a9233 0x24e7c4ff13e9 0x19f404040018cca) (w 0x20634080808ccb 0xdda0cac6a30329 0x1bc421443778dba 0x10a637784288cfb)) (q (w 0x172a28cc70d0a31 0x1cec21445cb8e42 0x146639d85188853 0x19f2340c71d0e35) (w 0x1c940ca467d8df6 0x172e39285ca832b 0x1aaa351c6cb0d61 0x1c9c34a46ab8d96))) (q (q (w 0x19ce39486728d2b 0x1b5a32dc7290cb5 0x1c8c36946b18e52 0x1a1e39186868d97) (w 0xdda040c6f90101 0x1afc33743778df2 0x19de35f86768cdf 0x1af2352c6bf0d49)) (q (w 0x1afc00046bd8d7e 0xcc619880148003 0x52195c32b0029 0xcbc00a437b86f6) (w 0xcb61968014865f 0x521c2c3850029 0x1fe400a46bf8eaa 0x1b5e3fd80148da7)))) (q (q (q (w 0x5236ec7d10029 0x205c00a46ef8f72 0x1be640380148de3 0x5237dc79f0029) (w 0x1e0c00a470d9016 0x1c7640980148e37 0x52390c8030029 0x441c54015901e)) (q (w 0x26004838a8023 0xe2a009c0130715 0xc9c01d438b8eae 0x1d6c36b403b875a) (w 0xcb6021832c864f 0x1b4a35fc0330d7d 0x1d6c1c546d38eb2 0x1b5e2fc89688717))) (q (q (w 0x1bba36ec7510db9 0x1ddc37846ef8e9a 0x1be63b386f88de3 0x1c3237dc7490df5) (w 0x1d7c3ff470d8ed6 0x1c6e3a2871a8e47 0x1c8238ec7730e39 0x1dbc00a47218ec6)) (q (w 0x1a76177869c802b 0x1c8a014c02900e5 0x85c00480738022 0xe12392c81b0426) (w 0x14cc3e347278252 0x180416647298f86 0xc2c165473b861a 0x1c9c16747498246)))))))) (q (q (q (q (q (q (q (w 0x77c37847278c0a 0x194a3a8c5d5133e 0x1d5624b84950796 0x174a3abc30d11ed) (w 0x181421c475b894e 0x84c51580128ebf 0x15fc255852a8f07 0x1e7e17788888a57)) (q (w 0x1ee61e8864f0b71 0x1f4642084f70f81 0x1f323fcc57f09b5 0x1e6a3fdc2d905c2) (w 0x1fee3fd879905ae 0x1bea039c01300e5 0x1f923ffc0130022 0x156c401c0130022))) (q (q (w 0x188c31385f70bf2 0x4c008871a900f 0x1bd613686f49017 0xd5c26d85d10805) (w 0x4400986dc901f 0x53406681309027 0x156c004481782a2 0x188c31385f70bf2)) (q (w 0xf7c009832e9113 0x1024202804307ba 0x25a606682a091ef 0x136a4f7c0dd02a1) (w 0x222440349f58ba2 0x22260db829e900f 0x206040871308e9 0x1024203863713e9)))) (q (q (q (w 0x18de3f4880688eb 0x1be21eac3d507cd 0x2440947138022 0x9bc02f8230900f) (w 0x9be2728a3880bf 0x200a409c5510c4d 0x66c2e948038012 0x17642b5862c93eb)) (q (w 0x226618d88991457 0x28aa51ec5ef060a 0x9840f14a2b8bde 0x237646e8596947f) (w 0x160a520c17b0f4d 0x6b425c4a438a36 0x13041cc8806948b 0x187c2e685f70bf2))) (q (q (w 0x1f7c3ea85490b72 0x1ffe00487fe948f 0x190a524c2f90c45 0xc144d34a4b8ad2) (w 0x1ce0048072949b 0x293e2fb85430c49 0x7b424f81cd09b9 0x105c2014a518972)) (q (w 0xcfc27f84c094a7 0x295e1ee85d294ab 0x277252cc4830c81 0xc1451549dd867e) (w 0x4c00886ee94b7 0xc143174a5d8012 0x29860e2829c94bf 0x18aa52ec7bd14b9))))) (q (q (q (q (w 0x18ba531c3b1075e 0xf9a532c15502ae 0x1892213c3d3084e 0xc0418d4a678aae) (w 0x1944414426b84d6 0xc0c18e4a69903a 0x109c2144a6b82f2 0x4761e9811d087e)) (q (w 0xe461f3839107d1 0x174a213c40f0401 0x178a214c32f0662 0x1b3c19d443f89f2) (w 0xeac1d8859a94db 0x1934325884494df 0x216c328884894e3 0x29d621f8a7394e2))) (q (q (w 0x40a53bc427081e 0x1bd253cc037006a 0x71c4204a7b860a 0x37438d4a7d8fb2) (w 0x19343c54a7f819a 0x1e2a540ca190f2a 0x2a0654087910ca2 0x1e1c2fb85f91015)) (q (w 0x29de53b8a809017 0x2a06024817f0209 0x2a0e06680dd0fc9 0x10fa0d4c1a90971) (w 0x15243d44a85881e 0x291c3ed4a878f5a 0x1f6a523c26704da 0x20c2544c7df0a92)))) (q (q (q (w 0x255c17f881d126a 0x8ac09a820d0586 0x7a419d86cd0462 0xe441f38105008e) (w 0x1ab443b868f023a 0x16ec2df83250d6a 0x1b0436186c50b82 0x291c19185df0cce)) (q (w 0x188c16a840f02f6 0x13dc54484e50a5a 0x13dc54381070c3e 0x187c17b82f910ea) (w 0x126208ec1070c46 0x2a1408e41358796 0x187c17c8a86823b 0x30c43a84f70c46))) (q (q (w 0x4765428107023a 0x153c00980090e25 0x52389c84d1046 0x20ac00980090022) (w 0x2a1e2a48555148f 0x1c4a544c3c50931 0x80408e4713950e 0x152430f411d881e)) (q (w 0x2a2c0e887ee9517 0x2a162078a850fe6 0x47454282010695 0x188a08eca77081e) (w 0x28ec5044a85820e 0x2a2c3c84a8d881a 0x2a3e27b84f90f1a 0x1e540838a8d0bc6)))))) (q (q (q (q (q (w 0x1e1c004880a951b 0x2a32405c5f90bee 0x153c52a4a8d92b2 0x1e3c3c885cd1016) (w 0x13c427c8a8f0f1a 0x29dc08e8a8d09ee 0x202e3268834823b 0x20fa039c81b00e5)) (q (w 0x202e4058a7792b2 0x202e40584f9129d 0x2a364ac834b0c45 0x20d42f1840d1475) (w 0x11cc3174a8f907e 0x103445384970c5f 0x29ec21f86c1106a 0x175417b87d7060a))) (q (q (w 0x20d2547ca8f0bde 0x20ec2f1840d118e 0x2a365468a8f1523 0x17dc2fc8a5500e5) (w 0x20ec5458549094a 0x13c427c88371072 0x1fac4058a8d09ee 0x4438e411d823a)) (q (w 0x202e41780130012 0x165c2ce82510cb1 0x1966149865c84a3 0x4743c988751079) (w 0x2a3e20b8496951b 0x27ac3234a9388fa 0x126254ac47d10fe 0x131a54bc3cb08fa)))) (q (q (q (w 0xd5c4e34a998952 0x80442c885d1537 0x213c42a84a5081e 0x139427b84f109f2) (w 0x47441e8793151a 0x1f2c32687c0823b 0x1efc43a877a951b 0x103c1008a8c953b)) (q (w 0x11e45474a8d8f92 0x150c2aa8a5d0f82 0x8043e581070c3e 0x2a3e27987c3081e) (w 0x29743e2857914b1 0x1f0c2a7853f09d2 0x1f2c0838a8b0c3e 0x103c54787c70402))) (q (q (w 0x1efc3bd87c9151a 0x22ea546c11d153a 0x201641088050eca 0x1f4c3a787cf1175) (w 0x129427f84c28f9f 0x20e42eb89de951f 0x1f5c41b81c7151e 0x23bc29685370a66)) (q (w 0x103423e84950776 0x195c32988750bc6 0x17b4304827905b6 0x128c0d44a9d8b12) (w 0xca419283e48353 0x33406e8720864b 0x1b6c22443298f4e 0x1b6e54e8a8c8947))))) (q (q (q (q (w 0x2134420864f10a1 0x2a7e28484c2953b 0x2a863d382f50fb1 0x2a8e3d682f50fbd) (w 0x2a9613b817f0645 0x175441a864f107d 0x1b6c43a883b0bba 0x2a9e07c80908db7)) (q (w 0xf3407c89eb1415 0x100c24a84090b9e 0x1e543c788ff08fa 0x103450485d50bae) (w 0x1e1c3a285e30bba 0x1b6e36d88ff8f12 0x282e25681df09b9 0x21d43f54aa98a06))) (q (q (w 0x1b6e36d8aab8efe 0xa9254ac5791529 0x1e7445d4aad834a 0x374369479d8e8e) (w 0x17f43204aaf819a 0x26144294ab18aea 0x17b416f888e9567 0x20d41dd849c956b)) (q (w 0x14cc4b288ef081a 0x2ae620685e2956f 0x23bc41a83bb093a 0x20e451e883e9577) (w 0x20d4547849708fa 0x1f5c0e385e3081a 0x20dc55d852d0a6e 0xb6c2f68279156e)))) (q (q (q (w 0x3740668722956f 0x2a3455b8a909577 0x2aac47f88750db6 0x23fe4c287ee8db7) (w 0x1c32548c4a5110d 0x2a9a555c7ab019a 0xd5c24a8409079a 0x2acc0f0847d082e)) (q (w 0x195c329884d10a6 0x2a9e304876f1056 0x210c55bc35713b1 0x18a454e864f157b) (w 0x80454e4abf954e 0x2a544284ac1881e 0x208c3b3884b0fa2 0x2a5c4214a958baa))) (q (q (w 0x219254bc4e5156e 0xa32432c8490796 0x16bc2d883d104aa 0x2b0e252857909ba) (w 0x1252562c64f0f15 0xf2c360840d0cda 0x175453d8201060a 0x182456287950caa)) (q (w 0xbfc323466d8bda 0x10344638a08958b 0x19b454d87950402 0x1e4425288870efa) (w 0x2192336c78d0f1e 0x11e403948658baa 0x2b0c09a854b0a7a 0x18bc3aa41358c9e))))))) (q (q (q (q (q (q (w 0xc14360840d114e 0x20fc2ea8a7b0402 0x221c41a87d7026a 0x20dc41c883b094a) (w 0x804549885a826b 0x1d562078aa7108a 0x103c5608a950bbd 0x13dc27884f90eaa)) (q (w 0x139455f8a96918f 0x2a5627c84f109ee 0x4254bc20110ad 0x15cc012832b067e) (w 0x136c1b6848906ca 0x105c4c2835703be 0x1ddc41984a50796 0x177c54dc5d5133e))) (q (q (w 0x103c3aa86090caa 0x2a9c43285de954f 0x103c3aa88c7152a 0x139427b84f109f2) (w 0x2a343368a8d0db6 0x13e427884f709ca 0x139430481350db6 0x1b6c27c84f109ee)) (q (w 0x1fda09aca8d0bda 0x1fcc2078ab70402 0x1fac3bf87ef0fe2 0x13dc27884f9026a) (w 0x4e209ac6db09ca 0x228a08cc11902ea 0xf7c47a417584f2 0x374555466d81ee)))) (q (q (q (w 0x72436e46db8f56 0x219625488868eab 0x2912350c1c70d41 0x22b42ca48a38a72) (w 0x1ccc30648c78c1a 0x228c29c887b90f6 0xa840db8a82951b 0xb943e6879b053e)) (q (w 0x165a541c2d505c6 0x2a9e4a98a95915a 0x2aae31588ab0b29 0xfe255bc8b10c21) (w 0x11f444a4abf8ba2 0xd0c55f84c49583 0xa241e48a04957f 0x281610d81a28793))) (q (q (w 0xdba561c2b90565 0xba414f4ac78796 0x237425b4ac9837a 0x16ae14585aa91bb) (w 0xb3a565c19d043d 0x96c5654acd824a 0xea61e083a884b7 0x30c22289071569)) (q (w 0x2a0e16d8a82920f 0x2a2a565c50b1211 0x129426f4acf8696 0x247c2e684c095a3) (w 0x218a48fc5490c42 0x1b9c0804ad38826 0x1332373c17b07ce 0x18dc3e647058e0a))))) (q (q (q (q (w 0x17e422886228c6f 0x2b5e29a859695ab 0x161a56cc7050b35 0x2b6e2dc85af04b2) (w 0xfd256ec4ab0ba5 0x5c45134adf87ae 0xd424e1c4091386 0x77c15a4ae1873e)) (q (w 0x2b96171831a95c7 0x2b9e1b38333096d 0x1f92574c5d11349 0x18e415847e5838a) (w 0x40a31cc0f30812 0x1842575c31d0236 0x17ac30748a19142 0x304062865a95db))) (q (q (w 0x237629988dc8cb7 0x238a577c0e11171 0xd5c23a4af18856 0x2bce16a829e88eb) (w 0x2bd62f485310c19 0x175c57bc4f10bb9 0x19040b8864295f3 0x193c3204afb8af2)) (q (w 0x13f44ec4afd88fa 0x280c57d896093b3 0x2bfe209889492c3 0xda247fc4f311fd) (w 0x76c3da41f583ea 0x138247fc4f911fe 0x13dc3da835703b6 0x15e413784a50fde)))) (q (q (q (w 0x1fc43fb88ff0fe6 0x13942ef85d70baa 0x15cc25584dc9603 0x15cc2558a389607) (w 0x2c1e2bc8afc960b 0x2442548c4fd1521 0x192c47c4b0989fa 0x92c12384ce91f3)) (q (w 0x2c2e23e8402899f 0xaec586c0ef0225 0x11062208aec961f 0xa7a576c2f51115) (w 0x27c42054b118376 0x27c61da83b70772 0x138252bc5ff14ad 0x1ffa589c50706ae))) (q (q (w 0x76c4d447a38f46 0x6d419684de8fff 0x80a0e1c4a50386 0xd4258ac1ff0152) (w 0x11cc4bf4b17804a 0x43c010811292ff 0x2c6e0ef82b29633 0x2c7623c85ff0c89)) (q (w 0x1992459c4111165 0x81a107c6d9041e 0x16c103466580b2 0x2c8628d8586963f) (w 0x2c8e1dc83b70c81 0x12e2592c2f50539 0x2c9e29984a109ce 0x87a594c3cf0b71)))))) (q (q (q (q (q (w 0x344195421f84ba 0x1f5a595c3f707ea 0xe841a84b2d84ea 0x23ce17188f286a3) (w 0xb3a484c1c11211 0x1ea2597c5fb05da 0xf9a598c6f9019a 0x1bae06184450dd6)) (q (w 0x2a9a599c2eb0541 0x6fc3784b358a66 0x2ce64548b378366 0x100a59dc1c111d9) (w 0x227e1ab8a39113e 0xaca59ec53712a5 0xd1c1b44b3f83b6 0x148c2e94b4180a6))) (q (q (w 0x14cc43d8b269687 0x75c18982ae90f7 0x7fc58a828e964f 0x2d1606682a2851f) (w 0x2d1e01f80410565 0x10ec25b87010c21 0x2d261fc83f70666 0x279643b872d13c9)) (q (w 0x2d2e0d981bf065d 0x16525a6c3db0546 0xc3432145958e0a 0x37459847058c02) (w 0x5b41574b4f8f52 0x4940a74b518566 0x3dc2054b5385de 0x14dc427440b87be)))) (q (q (q (w 0x2b462808ad096ab 0x2b424b7c50d12dd 0x87c1684ad183b6 0x3c00283890e4e) (w 0x63443741298252 0x160c1e6849b0926 0x4c00886f0843f 0x115c00947279066)) (q (w 0x46c080486f8896 0x2d661a183f896af 0xb425adc0ab00b9 0x6fc1514b5d842e) (w 0x1b9a5b0c0d716bf 0x108c56346e7888a 0x20cc004872696c7 0x1b409286f08e4f))) (q (q (w 0x2d9617781510296 0x200a014c3a30051 0x1f5440343a38fd2 0x1fa625587f88fab) (w 0x2a1a295c5fd0a55 0x35453f47f98a86 0x201e0708aba9007 0x2c1253fc5491611)) (q (w 0x152c4ee4a878a06 0x29562528a5493bb 0x2d024d5c4a51355 0x18140944abb8a1a) (w 0x2c162868b3a8253 0x25520e1c5010385 0x2d1c46f49558836 0x1e763d0879c91bf))))) (q (q (q (q (w 0x159a128ca6f04a1 0xe8a2afc55f06fe 0x159e30085fd0bfe 0x22ca502c4af1409) (w 0x2c09448b387ae 0x1b9e06186e68253 0x94210fc087043d 0x174426040398072)) (q (w 0x1d7e093875e84a3 0x274625681b113a1 0x2cca0c0c6790301 0xe14303467981aa) (w 0xc5a303c429070e 0x2d4415781a304ba 0x19fc34480e89613 0x25d61ef89748d13))) (q (q (w 0x2cce3028127059d 0xb4259dc53d0985 0x2bb25a0c21b0c06 0x14241284aed838e) (w 0xe742d8425187f6 0x11845424b678b6e 0xf5606083d4950b 0xbbc09386051261)) (q (w 0x2da62dd860c9263 0x2dae31083a50c45 0x37e1a280df07f1 0x1f1225ec5330979) (w 0x2db63e187c709ce 0x2dbe27584f510a5 0x2dbc42584ef1099 0x156400944ef96da)))) (q (q (q (w 0x156c2a3801296db 0x4c301869c96df 0x34498806f00d2 0x2db62a28b6c96e3) (w 0x2dce3e082791089 0x2dd60dc8b6d0481 0x344e98285124d 0x27460ea89d0924f)) (q (w 0x16124e9c5d50d2d 0x13dc41b458584b2 0x6dc0d14b778f7e 0x2de610984ad03be) (w 0x13d40d783370979 0x68c153829e835f 0x84c17784af036e 0x24c400982ef0f06))) (q (q (w 0x1e0e2ec85dc897b 0x2dee1408553047d 0x2df657c895910ad 0x214a5bfc9590f95) (w 0x2df45bf4b8195f2 0x1d244938b7b09de 0x2dc45ba84bd0e76 0xbbc00689310426)) (q (w 0x1d2647087c6897b 0x4a25ecb790979 0x1772493c46908aa 0x2dc627489318bae) (w 0x27f25bac4f70bb9 0x13942ee4b7983b6 0x2df651b883296f7 0x17725bfc2ed135d))))))))) (q (q (q (q (q (q (q (q (w 0x10342ef4b8389d2 0x2e1e13988ba970b 0x206a5c4c2b71591 0x22045724b8b912a) (w 0x2e3e27b8958971b 0xedc22c841d0925 0xaac2714b918766 0x191c59189f10b9a)) (q (w 0x17542eb8833104e 0x27c61da83b70772 0xedc206840f1715 0x193c4194b23876a) (w 0x27025c5c5d513e2 0xbb41504b93838e 0x2e5e1768620972b 0xa8a5ccc2b90541))) (q (q (w 0xedc50d4b9b8572 0x207c5cec419076a 0x2e2c59185de973f 0x207c5cf87871056) (w 0x2a361718a8c9057 0xcba5c5c0d70539 0x2e860dd81c907b6 0x2e62460c8c11455)) (q (w 0x105c24a4a2b81aa 0x1e1c591843e9747 0x2e62591c82b173e 0xb940ba4b9f81b6) (w 0x2e9e29b860c974b 0x2df25d4c2790635 0xee61db83b90baa 0xede1da83b70815)))) (q (q (q (w 0x27f25bec2f51455 0x2c8c3de81db0a0e 0x209c27389309757 0x7f25d5c82b1756) (w 0x68c15982330212 0xbf419381d30952 0xa7c06b80d50192 0x1ef415b81c10546)) (q (w 0x12a458241099646 0xa8c19380e5160b 0x2c8c3de82b70382 0x1ef41da83b31576) (w 0x28d41934bad9646 0x2eb417a80dd0442 0x23c1c182b3016e 0xadc0e082a3053e))) (q (q (w 0x23e0848b230f7a 0x74c1db8abb064d 0x1ef41da83b3011e 0xafc5d588231646) (w 0x14dc553408f8c12 0xee42ee40b784ea 0xe041bc808f0746 0x2de43de408f8706)) (q (w 0x13b441341099646 0x23c084c4e50212 0x2c8c3de408f9056 0xc9e2c9831a8443) (w 0x25aa1bcc2b70539 0xed41d9834303ea 0x7d6110850113fa 0x208a110c1bf1715))))) (q (q (q (q (w 0x13b4279882703ea 0xbe451541f59056 0xe0e326881e8703 0xece0478b91105d) (w 0x193441981f512b1 0x23c417881f0766 0x1e1c20785da83eb 0x4240fa881b173a)) (q (w 0x20ca084c81f1056 0x20bc4f885d50706 0x3a2047c109011e 0xaa44ae41098d0e) (w 0xf2c1b241f5930a 0x1a1407443838a06 0x29121d9c0b5023e 0x12e21dac53509ea))) (q (q (w 0x16f41da43b789ea 0x113c1ee875e876b 0x2ac05882048773 0x1a1e29988c68d0b) (w 0x1d7e1fa802d07ed 0xdba3c3c1c31305 0x1ef602783410786 0x90a319c6330809)) (q (w 0x151c393481b8ab2 0x23c434481f88aa 0x24604780909047 0x1a72413c08f1135) (w 0x23c48a469d811e 0x20be047888c9057 0x237a419c08f1319 0x23c1404869811e)))) (q (q (q (w 0x223604789188503 0x27aa188c08f0621 0x23c056489b811e 0x4e0478012815b) (w 0x42463c08f11ed 0x23c0044011811e 0x16ae04785aa8013 0x270a46fc08f123d)) (q (w 0x23c4b048f7811e 0x21be047886e922b 0x2dba48cc08f16d9 0x23c25e491f811e) (w 0x23e0478926897b 0x2da2493c3d715a5 0x17f440549618e5a 0x190410f889a9307))) (q (q (w 0x87e021847d126a 0x19124c6c57909b9 0x11843d249c385fe 0x16ec43c49eb906a) (w 0x27f62be809093e3 0x226c3228643090a 0x214454d885a946b 0x2a9e3258a8a948b)) (q (w 0x174a533c2fb14cd 0xd141fe4abb8c02 0x2db628189c69647 0x20ec5b7c35713b1) (w 0x13e455e884496f3 0x15e428185ae9723 0x19343278858973b 0x2de65bc88389757)))))) (q (q (q (q (q (w 0x294a5d6c3cb1739 0x12a42e94a539216 0xf5c2288ad2975f 0x129427f89450ff2) (w 0x4c004870c95a7 0x4c1954bb18022 0x2ed61c58bb38022 0x11ba1a7c34f0692)) (q (w 0x4c390446f93ee 0x174a5dbc0110012 0x135c15a4bb987ae 0xe64048891101f2) (w 0x521ccc3c7073a 0xcb444a4bbb8022 0x104443780090022 0x11443934bbd88ae))) (q (q (w 0xbcc1674bbf88c6 0x17fc1a784c49783 0x2f1618682b49787 0x174a5e3c463176d) (w 0x17f43ad4bc9894a 0x2f362a184c69797 0x24d21d9c1590765 0x12ac2714bcf861a)) (q (w 0x15e42704bd18afe 0x112c5de4bd38a0a 0x17d43268640977b 0x272e4e5869c97ab) (w 0x18843d8881f0fc5 0x183240fc62316d6 0x15c0484a95952a 0x784077809097af)))) (q (q (q (w 0x2d1c44d82af0562 0x244e0e9891297b3 0x22365a3889b1119 0x2f6e048889b144d) (w 0x272a5eec1df09bd 0x16c24e5c60105de 0x27a2058c5af0162 0x63c24d4bdf905e)) (q (w 0x173c10f8a350796 0x11f4204840507ae 0x101210fc0f30832 0x18f62e782b10c7a) (w 0xd3a178c2f10c41 0x4c37c4be188a6 0x2425f1c0090022 0x4438d4be58312))) (q (q (w 0x2fa617f831c97cf 0x45252cc5ff14b1 0xe7c2354beb80ae 0x283e2fe8a0e88d7) (w 0x13fc1ab833f06d5 0x240e077890297db 0xcbc04887bd0011 0x1040f081df090a)) (q (w 0x26144ae87e907ba 0xd5c4aa866d09fe 0x13e40f6448581e6 0x1604189864897df) (w 0x17f42ff801297e3 0x94e129897a97e7 0x2f9e004801317cd 0x12125fac06b02a1))))) (q (q (q (q (w 0x49405e44858836 0x9945ef889a97ef 0x10c3268bd5126a 0x106420285cf0812) (w 0x10a25eac47d01e6 0x24ba5efc0d101c6 0xbc1b4492f81c2 0x12b45ee43698046)) (q (w 0x2fe62fb8adc97bb 0x76c25681b31611 0x18cc05e4bfb856e 0xad2319c3df01ee) (w 0xc6a5fec1e10612 0x12ac2c24bff8d92 0x18522c2c4df09c2 0x1b4391461583b6))) (q (q (w 0x300e13683229803 0x2a7a602c1c50e41 0xf45eb4a9f8a92 0x26604c8180807b) (w 0xac2178c5fb05e1 0x2eda51fc2b3147e 0x2dac422853f08aa 0x7240dd872097af)) (q (w 0x28fe0758a3e980f 0x42a0c1c18317c9 0xa8a5f2c0550312 0x6fc3914c0981ae) (w 0x31c3904c0b8366 0x6fc3904c0d81a6 0xa140484c0f8366 0x6c60d881fd04fe)))) (q (q (q (w 0x21a2608c2e11805 0x29e088810f014e 0xbb414f4c1381e6 0xd0c2848364982b) (w 0x128427588a2982f 0x23a647487c29147 0x1f0260cc2b91825 0x35c1964c1b95f2)) (q (w 0x2c6c60fc0c9183b 0xae40798c1311ee 0x308620d8c1b1086 0x28f247bc0f311ed) (w 0xf3c1b64c2384f2 0x16ac1024c258a1e 0x3240758110984f 0x2c2416381a29853))) (q (q (w 0x30ae0e989930952 0x304c47b88eb1839 0xaec61482bb01e6 0xfe247bc41b1842) (w 0xfc0d98b4b0656 0x36c08882a316c2 0x308402d88f68223 0x16c614811091ef)) (q (w 0x34c08641118576 0x2fde1ef8bf6821b 0x30760e481bb0ddd 0x524018843108d5) (w 0xbc2218c06d02a2 0x9b457242f18aae 0x155e0768bf688d7 0x308617288830e21))))))) (q (q (q (q (q (q (w 0x30b613682e10635 0x155a228c451178d 0x72438640c7818e 0x71415245578376) (w 0x32406b86ee978f 0x30c606a8b92985f 0x30ce0928b5d0021 0x298261ac53f00e5)) (q (w 0x5a40964a6181ae 0xc6028803082d3 0x30de3f082db0f99 0x5a6166816905a1) (w 0x18c2602cc050549 0xa7a318c3b1075e 0x2e2a61cc2bd0382 0x236c46b87231816))) (q (q (w 0x12944844b8b857a 0x30ee2528a389213 0xa82484c5051211 0x150c4ea4c3d85aa) (w 0x129c5e649d5894e 0x30fe06482a2979b 0x10341fb4c418e42 0x1cb438882010876)) (q (w 0x3640654c438e7a 0x25ac5d083f88197 0x72414e4ba18686 0x3545924c4581ae) (w 0x311e2ad8624964b 0xa3a624c4a70985 0x1acc13e4c4b83b6 0x11e023810484fb)))) (q (q (q (w 0x2e1a359c4451841 0x17ec4924b8795ea 0x30862aa8624924b 0x31360d981bf0e35) (w 0x18de31185fb0c6d 0x1bba627c2b70541 0x1ecc25e80cd01ba 0x37400a4c518f2e)) (q (w 0xe941214c53819a 0x6fc0d9801498ab 0x236c19482a098af 0x2d5c1904c59856e) (w 0x11a62348c208643 0x1c725abc4bd1005 0x3dc2024c2181ba 0x2d5c3be4c5b87be))) (q (q (w 0x1de41718a83187a 0x3140234a8385ca 0x3740668330808f 0x221e25e8b93110e) (w 0x1ea43ed84bd1661 0xde01b86889663 0xba4344c1c7053d 0x317e15b87c898bb)) (q (w 0x1eba630c12714b9 0x2d1414e88db1842 0x8541204b458f5e 0x51c22a808f123e) (w 0x23dc50485de811f 0x6ec4a141478c52 0x90609f8b40842b 0xac24a1c17f0cf5))))) (q (q (q (q (w 0x6dc3774a0981d6 0x1b72610c7b3038a 0x30840de81b3037e 0x318e1e680909843) (w 0xb6010802d158d 0x1bea60ec1c11839 0x1c6a632c797037e 0xac16680b90332)) (q (w 0x2e5417685fb165e 0x225a5cac77f0f26 0x139c59a4a139426 0x10f4307456b8ad6) (w 0x13444f984b6966b 0x1cac398887d0dfe 0x316a4f9c4a112a6 0x164303809108fe))) (q (q (w 0x1df44828ac900a6 0x74c0eb89f30a72 0x105c3048629039a 0x7fa4f9c3cb0a1e) (w 0x2d444d485ab189a 0x319c27489f298cf 0x25fc62d49f38a1e 0xb43bc80e5088a)) (q (w 0x1e340e082a31006 0x143c63381d313e6 0xf845418b47082e 0x209a016c5e7028e) (w 0x1414633482786ae 0x15244198aca92ff 0x76c5a3897e93e7 0x223e172888e92ff)))) (q (q (q (w 0x2c92541c2e31679 0x1ea43ed8acb837a 0x43c0758c208f53 0x233e28788ce964b) (w 0xc7a59ec0d7065d 0x3241974c6984e6 0x26945a388eb01ae 0x269620c80f31826)) (q (w 0x31a6170817d18d1 0x304c4d288eb183d 0x1c7260fc41901e6 0x235c60e4c6b8366) (w 0x30ba636c2ed182a 0x10640798c131636 0x31be60f8146985f 0x44a4f4c42313d1))) (q (q (w 0x75c4174c71905e 0x9d456b4c738226 0x16ac4178b0c95af 0x108c101820704aa) (w 0x27ca12ac50f00b6 0x235c61049f38ca2 0x62c06a8114961b 0x31de22e861e98eb)) (q (w 0x223a4f9c1c113e5 0x105c62d4c798e5a 0x16ac332809098f7 0x48405e46658a1e) (w 0x75c0ff40bd81ea 0x3d628785ab0cca 0x48618282d91181 0x16dc2dc853f0b0d)))))) (q (q (q (q (q (w 0x22620f9c1d703e6 0x117c0a8458784f2 0x220444748998012 0x2de17180b69103) (w 0x1b6a348c6910201 0x71c17a829d1622 0x308414f48c18f56 0x180c0084c7d92d2)) (q (w 0x113c22f8c339866 0x20ac3028c3298ff 0x52c640c06f00d2 0x320e0928c7f16a6) (w 0x22ae53188ab14dd 0x71400a800b1905 0x52a4e0cc531382 0x602537c12518fe))) (q (q (w 0xc742b6815704f6 0x1b2431689fb0636 0x179c3958737114e 0xbac25e89c082af) (w 0x30c348888e84f7 0x1184492456d82f6 0x1e8c17087d48d23 0x188c5b58543089a)) (q (w 0x11343d149258c42 0x156c31349c18a8e 0x17e43d14c8388ba 0x27043104c858bee) (w 0x1fec6418c850c46 0x1a4449249c185aa 0x250a348c2d50bf6 0x1474258492582f2)))) (q (q (q (w 0xd5621283549287 0x1f1a642c2b910cd 0x9ec3f94c8795f2 0x321e4668c869913) (w 0xb8c16d8c890fbd 0xd601a80989913 0x1dec3e282b9185d 0x266643814713be)) (q (w 0x177a137c56904dd 0x26604c8c2f881e 0x268a645c8e10bb9 0x9bc2ee4c8d8572) (w 0x179c39588a70c5a 0x724336832a84df 0x130c10a89111256 0x17742ef84e5081a))) (q (q (w 0x254c3d6852d01aa 0x179c0a3826f111e 0x1f1c6458c85094a 0x32243d6426f8f22) (w 0x9be0a3826f05ca 0x9ba13dc27b0fbd 0x321c04c8853185e 0x9be15c8c5c8133)) (q (w 0x2643e489df10b1 0x24ae07989ce8133 0x229c316858b0bb9 0x164c2ee458b8d82) (w 0x1e3a4e7c58b0636 0x31764ce89f993f2 0x317247fc8ff0fe1 0xbfc2ee84ed09e6))))) (q (q (q (q (w 0xadc5654c878132 0x31d2565c79b186e 0xaf46374c7580b6 0xc6c2c885dc9913) (w 0x1cdc45386c90c5a 0x179c172888f0e56 0x27445028562991f 0x1314401833f03aa)) (q (w 0x12940e08a8f054a 0x13b4279878f0f1a 0x1de417585dd09ca 0x200e04c8c87191e) (w 0xb6c0ab89cf0c19 0x1d0c3c288030efe 0x55e6438c8f0bce 0x200e13a89811505))) (q (q (w 0xaf433c8ac90f31 0x200e17188029303 0x26064018c8f1301 0xc6a4e7c2db1595) (w 0x229c364862d0b22 0xc9a4e8c72b0e6e 0x17744e8860d0b16 0x55c4018981139e)) (q (w 0x179c04c8c87191e 0x2e244da87dc82af 0xbd44d74327856e 0x30bc0ab458b837a) (w 0xde60de837882af 0x262401c27f0121 0x30bc3c849819912 0x307a0abc1571302)))) (q (q (q (w 0x32243c94981857a 0x31d204cc09902ae 0x276c42741578846 0x5ec0618100935f) (w 0x2b2e617809893b7 0x2e563048b951829 0x24260fc9df0ef5 0xac263ac03f01f2)) (q (w 0x6641c2812d01de 0x28241568c1501ae 0x2cbc15c8b99059a 0x2b2c60f85fb05da) (w 0x1dfa597c13305fe 0x307e18282ff191a 0x1cbc47e88d70fc9 0x1f965978c1e8e5f))) (q (q (w 0xbfc4ce82b71729 0x26043bf499d860a 0x2b2c0a387e5133a 0x13b447f47e5860a) (w 0x293c63048ff8bba 0x11845e082f308d2 0x13e427987970f86 0x2b2c0a385dd0bf6)) (q (w 0x1e6a179c7e505fe 0xbcc234c77f0702 0xbce3f283051596 0xbce179899d1595) (w 0x2b2c179830508d1 0x13e43bd42f38fca 0x1f0c15c8c6c88d3 0x1f9623484f909e6)))))))) (q (q (q (q (q (q (q (w 0x267627684f313f1 0x244417805513cd 0x31741858309168e 0xaec0a385df081a) (w 0x13944e48860949f 0x13cc52749c98576 0x2b2c3f2899d09da 0x116422847e58bba)) (q (w 0x283620c8a0c88a3 0x2d82527c64f1759 0xbbc6194b2f857a 0x2e5615c8c2896c3) (w 0x28225d6c0591849 0x63c4f44a098572 0x2f061778c7e93d3 0x2232491c41b1245))) (q (q (w 0x340d8488d8576 0x1ea615e87a88363 0x29ba047c2fb011d 0x79409a42fb85de) (w 0x29be25e8b64826b 0x273a178c2f10d21 0x13ac2f0469185ca 0x7ce0ed81f289d7)) (q (w 0x248a4e7c2e3170d 0xb8c34849238a0e 0x13ae2eb84ea8d23 0x7ca5b2c1b51855) (w 0x9a44e741f383ee 0x2e1e13c8bfe939f 0x11a24cec99d08d1 0x177260fc4f313f2)))) (q (q (q (w 0x2c3447e499d933a 0x9d43d982b905ee 0xae43974b0d84f2 0x4cc16a82d90ff6) (w 0x16245868aca8e5f 0x1f1449587c2961b 0x13e427684f30bde 0x177c2ee88ff081a)) (q (w 0x2c3418d86c1114e 0x26743f2872f05e6 0x267464485891596 0x2b2c1c081fa85e7) (w 0xbce179899d0b12 0xbca33ec3d30cf9 0x3dc5fb42f38baa 0x1f962ea8aca8e5f))) (q (q (w 0x23fe00480130851 0xfb61f683950275 0x12c24cec2b70561 0x10a20d0c5290342) (w 0x236c15680f70056 0xadc4ce829f0542 0x12c620b895c8057 0xbca565c2b7167d)) (q (w 0x2d401b42f3884e 0x3cc3c9403782b2 0x2c362ea8b8282b3 0xbfc1568a2701e9) (w 0x1dec2ea81c1005a 0x2c343c6402d95f2 0x175404c8793005a 0xab64338c2c805b))))) (q (q (q (q (w 0x13a4433c9810f85 0x2cfe2ea81470bba 0x31c25fbc1bf18d5 0x2d1c184830b007a) (w 0x80420680f31346 0xbf2612c5d5028e 0x181c14f8c2990ca 0x2d1c06480d7183a)) (q (w 0x10342ee8c1309ca 0x17543148201167e 0x175404c8c250266 0x2cfe57c8b3e984b) (w 0x3ac615c40d021d 0x62c1518c1d0bbe 0x17540a3879701aa 0x51c6128b3f1302))) (q (q (w 0x2cfe0168af90baa 0x12245f3834d0f19 0x13dc5ee83650e36 0xf2c3368357150e) (w 0x80420685dd0a06 0x319a1a6c5d5028e 0xd343bd850503b6 0x175404c878f168e)) (q (w 0x19b458d8b3c8913 0x3cc59ecc1312aa 0xab43ee4c259096 0x32438642ad9256) (w 0x1a8443282a3068e 0x30941568a91038e 0x2d1c2ee84e509ee 0x1cdc20688a70d92)))) (q (q (q (w 0x175444782010e56 0x35460942ad8bce 0x21962ef81fb081a 0x12242ea8099055a) (w 0x10340ac8b3c855b 0x72415141598ee6 0x5642ef492b81ae 0x12242ea82ad10aa)) (q (w 0x175463787c482b3 0xcb44d286ee855b 0xbfc31685691416 0x304c06480d71346) (w 0x229c2ee84e5055a 0x223c100872b081a 0x26962f385d5028e 0x2cf607180d10e35))) (q (q (w 0x1df2612c4150221 0xb6c171877f1726 0x317648f86249867 0x1424028834716c5) (w 0x95615d825496c7 0x2f74630c02f0655 0x129427e89ab0982 0x1544e681129357)) (q (w 0xc242d5882f0122 0x2a2a184c2bb0616 0x36459149cd8ca2 0x2c3e0c38b0e81b3) (w 0x143447680cb157d 0x129c59d40cb8686 0x38c06880149647 0x1c5638a88f29677)))))) (q (q (q (q (q (w 0xcaa4cac2eb1329 0x33e1fa875f019e 0x2972633c75f1655 0x33c1fb4c6b88ca) (w 0x12f44038b92819f 0x38c068872098db 0x13062a584c098df 0x2652638c2eb1115)) (q (w 0xf4c50e4995856e 0x14c436f4a1d887a 0x30400046df8a76 0x70415b894a8003) (w 0x31fe2a584c89297 0x482409c2f71025 0xba43cc412184ea 0xbd43d9479985d6))) (q (q (w 0xbcc41a4c878f2e 0x17442568c669913 0x8c0108abe991f 0xdac1b280ab00ba) (w 0xcf45da40218686 0x2f7a011c75f07ea 0x131455f85cd0952 0x2ae1a1850d0382)) (q (w 0x1dea3afc477118d 0x175404c878f069a 0x231e4db87b4869b 0xadc3bd4abf8fe2) (w 0x2c342ee848909ee 0x16c48244898baa 0xae459f8158920b 0x2ff401e836c82b3)))) (q (q (q (w 0x108c079847f06ae 0x23dc0a38788976b 0x1e325fec5d50c52 0x231c15644898912) (w 0xbfc15c8159167e 0x2ed44af42ad860a 0x2476328891c918f 0x257e00580030e35)) (q (w 0x14142118309136d 0x26943b987c910aa 0x26415c8159167e 0x2cbc38e43098baa) (w 0x1f245658bfb01d6 0x56459f89a510aa 0x2ff418486290572 0xae443249a58912))) (q (q (w 0x269424488658baa 0x10a41a080088913 0x173c1ee838317ba 0x2a1c4aa866d06ae) (w 0x25fe15b897e934b 0x13a427b878f0ef6 0xbcc3c885d50bba 0xd5c2c24b3f8f1a)) (q (w 0x1d2443089c903b6 0x7cc613458589ca 0xf2c02d8255161e 0x194427282bb168e) (w 0x1d344d287c483e7 0x13dc206858503e6 0x17742ef84e509d2 0x9564c087c683e7))))) (q (q (q (q (w 0xbcc5fe862903e5 0x7ce59f84890baa 0x139420689a51095 0x1d9c2ee85df15f2) (w 0x219c179884d0baa 0x7ce5fe8b3f03e6 0x55a244c5e7111d 0x2e3c41b4157857a)) (q (w 0x26043df458583e6 0xaf428789048ecf 0x2ff42c2876690cf 0xd322c2c1f30f12) (w 0xb21a6c1e515f2 0xd343bd89f9056e 0x2f9a016c5850966 0x1e3c2528a8713ba))) (q (q (w 0xcfc63f434d95f2 0x1e444f98bfc8ecf 0x2416016858505e6 0xd342fc844d1399) (w 0x2ff401689050ef6 0xb617987910b0a 0x1de43be8b570efd 0x30cc17282e305b6)) (q (w 0x3ac639434d8f26 0x10c2d588e7040a 0x16c4678b0f1226 0xaec285842316c6) (w 0x816016858517fa 0xd5623886f706a9 0x8162ea82050131 0x152c29e875f14b9)))) (q (q (q (w 0x1bbc25481970986 0x1e5c07980c7056a 0x5645b185090846 0x16142ea8099040a) (w 0xc2417f802d17fa 0xb41568bfd005a 0x19fc1d28354818f 0x99c3a58a290b66)) (q (w 0x11ac23985690496 0x18c44fd862d0636 0x5cc0be88a70d92 0x1acc0bb872b0e6e) (w 0x179c2ea81330912 0x2ff406388650796 0x16142848205005a 0x231a0bec5d50132))) (q (q (w 0x3544d642ad8846 0xc263cb87b3190e 0x81418481590059 0xc26016817d0b0a) (w 0x1ecc57c880f0fb9 0x15a413385b30a9a 0x27ec316831b08e6 0x1cac39b88a70d92)) (q (w 0x5f406383090912 0x2ff421183cb0a12 0x175404c802d0b0a 0x1f2204cc5e7040a) (w 0xb4102809902b2 0x24740ab87c68133 0xbcc016809903f6 0x24740fd40c797fa))))))) (q (q (q (q (q (q (w 0x55e04c802d17fa 0x283400a803d0219 0x19b40ef81e101e6 0x2be44298ab306ae) (w 0x55c3d6818b0846 0x161401682f317fa 0x20bc5f540c7818e 0xa5414d874d051a)) (q (w 0x130c12c823713e6 0x20cc2d785b911be 0x152432883cb0a12 0x16145fe82550846) (w 0x43604c802d05e6 0xdb430c84010ba5 0x63c02b89e91236 0x2a7c11b8259051a))) (q (q (w 0x20cc46f85b90b5e 0x152432883cb0a12 0x318c15641578846 0xd5c02081e1141a) (w 0x2be427288531566 0x7940ab85d50bba 0x16140168099021a 0x23f20acc2f317fa)) (q (w 0x5f63ef81c70572 0x2be42b48c3b10a5 0x30b436088a70c5a 0x2dec2ea82f302fa) (w 0x5643f983050bde 0xbcc2c28bfd02ae 0x31c04c802d0baa 0x1eca04cc10d03ca)))) (q (q (q (w 0x1e5c17180d51726 0x31e16a8c390f92 0x70415e86911689 0xb6c3da410d85aa) (w 0x31e063810d0f92 0x43661b82e3127d 0x55e5a9806f16c1 0x3345a98c8105f5)) (q (w 0x180c5ae41598016 0x81615b80f482fb 0x28540a8806f14b9 0x8de3cb87b31666) (w 0x95653185e71059 0x2cd2146c2eb189d 0x26dc3ee42958bd6 0x175c17dc379055b))) (q (q (w 0x2fc3cc82ff185e 0x1d34300869c8613 0xd563cb87cb0f66 0x11c607486630d75) (w 0x12413b89bd060e 0x109c049830906aa 0x9de20780c1057e 0x26dc3b281d10e95)) (q (w 0x25ec3a78769135a 0x109c13b8c2f0bae 0x2fc3cc82bf05fe 0x193c49a4277881e) (w 0x1f643ef86010613 0x63411b44898fc6 0x1e643cb83550f82 0x210430089348c63))))) (q (q (q (q (w 0x12244d68851153a 0x175c3cc82fa8cc7 0x10fc0e8866285f7 0x1e64213843b0c62) (w 0x18c2348c40f017e 0x7ac3d987c11426 0x1cdc33581030bc6 0x1e6421386910c1e)) (q (w 0x103c61782fb0b76 0x13dc33141eb817e 0x10ec318c631087e 0x178c361872d0c1e) (w 0x16ec17d81eb0646 0x103c13b815d185e 0x2fc3cc82ff084e 0x17a41c9866083d7))) (q (q (w 0x183c30889e5064a 0x9de396829510ee 0x24c1aa82fb0bbd 0x1d3c5c4874a864b) (w 0xc9a192c3250cfe 0x314420785df0bae 0x109c18386b9064a 0xc9620782bf05fe)) (q (w 0xc9e540811b1549 0x139427b88870ec9 0x1d3c3a3876d0bc6 0x10fc193897b0066) (w 0x7ac15f8427064a 0x1a845a74325881e 0x122433184bd18a6 0xfa42c98333096a)))) (q (q (q (w 0x177c0fd85bf16d2 0x21dc39686c50646 0x178c346868f09ca 0x103c192815d0202) (w 0x7ac3cc82ff084e 0x28741c888ba83d7 0x17ac21e867c864b 0x1e6417d863086ab)) (q (w 0x244410a86da85f7 0x199c19984b51662 0x10ec17d80bf01ba 0x2da4272860f0a5a) (w 0x178c0fd85bb0bae 0x1cb4213840f0bbe 0x7ac12483230d86 0x26c33f41eb85fe))) (q (q (w 0x9dc3468a79020a 0x111406183070d72 0x15b42e286e68137 0xc8c13b86c285f7) (w 0x109c183809b0d72 0x103c17d815d088a 0x1b0c2dd8c7884ef 0x9dc12483230bbe)) (q (w 0x24844474277881e 0xafc13b81ea8727 0x824556822e83d7 0xc243d3422f859a) (w 0x9de17587b10f5a 0x19c421ec065045d 0xc24406448992ae 0x177a25ac801102a)))))) (q (q (q (q (q (w 0x252c3d6456d8b76 0x252c420459393c6 0x14e42c98afd0f4e 0x1f0457e87c68b27) (w 0x252c42845938b26 0x164c3e587b10c63 0x275c2b6860d0a72 0x12d436c865d0326)) (q (w 0x2bd41128277059a 0x1f2c14687b08327 0x3140c942778c02 0x110c14a840f0182) (w 0x2da429c84fa818b 0x1c2c2f185df0bae 0xa5420784b506ee 0x18c20c9c44315ea))) (q (q (w 0x18343e587b10a72 0x64a146c5e50c02 0x183a0c9c28d05fe 0x64e20781930ada) (w 0x15bc38786730879 0xb3410484890a32 0x1a940e7437784ee 0x89c36f8873032a)) (q (w 0xb3410483770a62 0xe5411741cf84ee 0x73c221853b07ca 0x2fc0608277096a) (w 0xd5408181010032 0x175c0ad815d02be 0x17042dd85bd0b7e 0x7ec2ef897b05d6)))) (q (q (q (w 0x19ac35186e914f2 0x1cac39b87310e6a 0x9d4139826d0326 0x7ac15f82ff084e) (w 0x3140804019881e 0x1b7c35e830702ba 0xafc17f828d096a 0x14dc2078a79052a)) (q (w 0x30423889bc8207 0x1d41938049060e 0x6544394049884e 0x56e16684b50412) (w 0x56c3008a451091 0x4040f481e70182 0x1244bd815d137a 0x14e41758103008e))) (q (q (w 0x29e40fd85370a76 0x1834307829515ea 0x16f4272872d0d1e 0x1b0c36285c10b76) (w 0x6419185df0bc6 0x7ac15f82ff084e 0x6c5364019881e 0x12d408283e90db2)) (q (w 0xa54207828d018a 0x69c000404995ea 0x19419d82290cce 0x1b7c36c86770d9e) (w 0x14ec57a82950d5a 0x177c2dd860d0a72 0x103c02386c30e5a 0x619186c50d1e))))) (q (q (q (q (w 0x440a86010969 0x14dc29d85390092 0x1cb4347860d0c1e 0x1b142dd85bf10ee) (w 0x93419185df0d86 0x6403d80770492 0x7ac17f8427081e 0x6629d86108003)) (q (w 0x126221853b156d 0x103c17d815d0135 0x415f84270492 0x12d436a83ea80ef) (w 0x223c03085e50b8a 0x21dc396813b052a 0x14dc29c85310d32 0xc8c0248ab70d86))) (q (q (w 0x7ac17f842700ee 0x600084450186 0x192024c52704b5 0x76116822b003a) (w 0x186221839507c9 0x19622f806f13dd 0x2ccc56687270de2 0x1f8c3d88a2d042e)) (q (w 0x37437840779092 0x1bc537814d0172 0x1ec439384bd08be 0x180c30288490fc6) (w 0x62037c7990c02 0xf1c5d140198886 0x24404dc45f00f7 0x149c4eb800d0026)))) (q (q (q (w 0x89423e864904be 0xb3c0918b33059a 0x1f045c887d0818b 0x175c2728843136e) (w 0x314080c5df0bc6 0x5cc0fd82ff081e 0x2912081c00102f6 0x26dc3e584f909ee)) (q (w 0x177c2f1899f09ca 0x3740e482a482b7 0x57e0ad884882bb 0x103c17f84270206) (w 0x64e17581fa8207 0x40e000817b0206 0x109c081860102bd 0x2262081c40f05fe))) (q (q (w 0x2b3435f806901ba 0x28b410b869d1666 0xcc3a787470ec2 0x1f52019c799059a) (w 0x192404885270136 0x48c3ec847d1446 0x314c25986628137 0x314411b41958e92)) (q (w 0x26dc0ca84f9112e 0x24d451b864f0b06 0x656037879908fa 0x178a0d3c0dd0851) (w 0x28b41668217032a 0x1e7a0cac06f0f32 0x71450384310152 0x654194872102a2)))))))))) (q (q (q (q (q (w 0x28b4511869d00d2 0x18245998acd0136 0x1bc3cc82cd059e 0x103c1f081fb032b) (w 0x9140b9817b084e 0x5e415f803312f6 0x5ec081806f02fe 0xbfc213800102e6)) (q (w 0x1e6403782cd00ee 0x40b9817b0206 0x208a000c2ff084e 0x192412f89d7001a) (w 0x28da019c93d08fa 0xcc04d847d04be 0xb5459982cd059e 0x288c41181948067))) (q (q (w 0xf840198211081e 0xb8c1728609084e 0x178a019c2d5059a 0x71414e82b70fa2) (w 0x103c1948721135a 0x2b3401987d9145a 0x7ec16a82e305ca 0xce17f800105ca)) (q (w 0x1bc4393882300c9 0x85c1088b33159a 0x21243f187b1145a 0x109c16680330eee) (w 0xb8c17282d505fe 0x7141bd40338002 0xb2c09e8125054a 0x1c9c41184bd0422)))) (q (q (q (w 0x1ddc42487e30f62 0x1804301860500de 0xb5417f84270066 0x600082e305ca) (w 0x2fd2019c0dd178d 0x4c411809108be 0x22f2032c2190436 0x2da42ef406f886e)) (q (w 0x166438b80778e5a 0x26e17182750a6e 0x1a455788990da5 0x149c0488823145a) (w 0xb3c166812304be 0x1d641758b33159a 0x1ba439a83928207 0x111409c869b0cd2))) (q (q (w 0x45c0bd82e50186 0x1f3c08189410f42 0x192432788290136 0xec41d5847d126a) (w 0xdc403f807d00f2 0x103c300837506e6 0xbfc40e84271062 0x196c19240018002)) (q (w 0x26e2f6820d0416 0x26c11680610039 0x1a8c0bf89250ce6 0x183439886e90e6e) (w 0x5ec2df85ed05b6 0x1cdc36483230bbe 0x103c13a85370c1a 0x27f200ec5ed05b6))))) (q (q (w 0x193c32286430902 0x10fc5088abe80c3 0x45e58085e28207 0x24d432781030fe5) (w 0x1fb4207800105fe 0x7d4344413d8002 0x1f7c5518179882e 0x26dc3a487c704da)) (w 0x2304430417f90a6 0x6564db82b7055a 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,842241855499788313),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(12,14020088492707092594733),(14,170159960530107648574365521981414182166534),(16,70126147119328881896915096),(17,8634067138275356352722),(20,108312365498509),(21,137451705696425),(22,954846692409778200),(24,7231862351355605778565),(25,103365704130693),(26,23575750731575332442406921),(27,351306061514465296),(28,7464206541237527606616997555847184),(29,2670663),(30,95668116070537),(35,84628054382809525573066757),(36,131403183644839),(37,1188972292932182020),(46,756688309946753156),(47,742796666782169733297973993489),(48,77078245457960682669604998),(50,37388959412266333352462608167037206662),(51,212522434562944746281378621978594027842483066687766532),(55,122606016749714),(57,1053962173800874068),(59,1878069771338711100),(61,8302034753246612160657),(64,2271904730338006148787891343589382),(71,76472712330718781350584469),(72,95668115996806),(76,954832945695653912),(77,161687897239842373029261250927174246660754896684403909660086763526),(83,972878684850667668),(85,1031443076219216006),(86,105015240040582),(88,9445818464107210014865),(91,4686036006805437218861),(94,945843343459516563),(98,5172633486959906611094444368437293),(99,9298190421581015351324),(101,69218973125737003147796614),(103,66498890031626627358892166),(108,990910679572750469),(111,972894631594532997),(116,152834129715218),(122,8892159398779179745414),(128,140202766483544),(129,855786191365799994),(131,139105066270805),(132,218255071567890),(134,138550948757565),(136,118761551372441),(139,12482969658),(140,703177749821822150881258446868),(141,2629913),(142,66498742336049359281422377),(144,38387564200828334887927837),(148,986391685037916307),(151,1908824),(154,8117522257818525302825),(158,77078244935466151557152793),(163,123153826103381),(171,66498963701488990584733843),(172,557139515535317968272617586835),(173,1144038013161947224),(174,125906699133061),(175,139650728443992),(180,75565907353110006476275858),(186,11806425146920106434585),(188,8523427210078438523053),(190,1058449279075852442),(191,4868335444996472578691863211810844),(192,193132549993065123368197554182),(193,783714856385847430),(201,12685107228),(202,72542559700791828343521308),(208,126459139874987),(211,9224101706316073025670),(212,13134568226422339739683),(215,107599010140682712871411717),(216,55616971036922052972101768),(225,8523427179288354660498),(232,6778716201),(241,1035923583082487970),(249,1026937271796539416),(250,1040457422903902393),(253,1277980),(256,1040472),(258,1085460429935984774),(263,65798611401359282513404559324264660998),(266,129757943210147),(271,77380661429847424087826566),(272,846777896358060165),(288,71032546210019588858683541),(296,72846488526429473927102612),(297,311994440469385969397242396678),(298,1720513604644421711),(309,1441184870067200041),(311,125906632155289),(317,8855450568111617343532),(318,2271823009066154195719340926566406),(320,1085464828586475654),(327,594281343343705720473332793508),(330,1711436583985127484),(376,9445872502354197569597),(377,8523751509),(381,4612082381925787050006),(388,1148555360108028094),(392,1148522920890466438),(400,26598655643977357805666324),(404,123156175167516),(405,887298196832829572),(406,109412279795844),(407,950348591616016516),(408,1022406185653944452),(412,1459212463857246212),(413,1459221259950268420),(421,140754468954238),(422,1135033010379792408),(423,1053968221517553861),(424,1067478470241067140),(436,1044949476048150661),(444,103365704229012),(445,923326993851793540),(448,16979828889),(449,8892371098751481725124),(450,986377388634980484),(451,1058434982672908420),(453,128657491853447),(456,12544182333624451440660),(460,4848067892790204226146120817295494),(465,1053962173263855674),(468,8892393614000101294220),(473,49479902519319),(474,13134617770966043172905),(475,107598567396306946577735716),(476,1013431976647418013),(478,184723389906960),(484,9445818464105129156753),(490,12544200349672429264915),(502,56497950252993928405646996193990123540),(503,8560320693827207323812),(517,14899789971),(531,8523522073),(532,1125988977083465860),(543,7584022569),(544,1711436583984922653),(552,139103926198485),(564,756688307866116120),(565,1441220604396412969),(567,623991905762506067442084135068),(570,9482774999350541746326),(578,140203236565145),(579,1144037465621479582),(583,77380587593335932066791632),(593,262471399174598936929398964252),(600,127008694321302),(606,102815948365981),(608,8892375604550803497156),(615,108203214755541699262816303),(629,56631627546665),(631,1080990369708310633),(661,1148547663124029610),(683,1035953819450753126),(687,1135039063399366828),(691,140204578537530),(693,38388006967746293205008432),(696,125905424138393),(705,1080995317913796782),(706,125358553686040),(707,38387896287281848330453033),(709,11611218077),(714,2393604140929220610521119094079558),(725,1085464828318040198),(741,15532708014095745040434),(771,76776087542300703139610756),(777,139105067114622),(778,15503532185),(779,1253415),(791,14094316844858177667134),(793,1144037465151144083),(795,9445872497403911159852),(796,9482774990552233869465),(798,1148555908185784470),(812,119988322832710093093519364),(814,14647012050793696116740),(815,1053968771944571045),(818,72844569817319787793203334),(821,3547417),(822,15503917203),(823,3350793),(826,1026915284316102803),(828,102816686514329),(829,14462598659850004201478),(832,3481969),(833,3186967),(834,8560230603689764896913),(835,309521886228302928713362309180),(837,9445872513900143411373),(839,3449113),(841,16980598910),(842,3186971),(843,7919771749),(844,3416349),(847,3547421),(848,1085495068914647213),(849,3547437),(852,3449129),(853,3547433),(856,14499618272979467206722),(858,3383611),(859,3547451),(868,3547457),(869,3252551),(871,3252549),(873,89070240825423),(875,1139532766214004890),(876,14610298737421724516418),(878,774708206148550700),(880,121506639339669),(884,3449173),(885,309517654065484471737709207577),(888,1144003375592931454),(890,1441185969578811433),(892,1026909785281298532),(893,729668911339962396),(894,3416421),(895,3449189),(896,3121509),(898,140754603065531),(900,3449191),(902,1035916984536039526),(904,1711437685778513980),(905,9335119983066211024996),(906,1724948484660699181),(909,729666712316706840),(910,1134996176338190460),(912,123156175143044),(913,954852191243370580),(914,65894279507321682803384404),(915,1144042962843959422),(916,8855464068462991482920),(918,3416445),(919,102814874501267),(924,140200283406486),(925,140200350539946),(932,1080989266169692265),(936,1144006124372000887),(937,837765198806908986),(938,8449383495615464489004),(939,140200283291802),(941,137454725931218),(947,1085495068914720932),(961,8523677799),(963,69823915520289693616095378),(972,103916398542876),(974,386269332112014665571836854288),(977,1053962173263609884),(980,8412476490067931922460),(988,77077913394053208400593041),(990,1044953874564259973),(1000,125359359328361),(1002,1053962173263740972),(1010,138554572267605),(1012,1148547113166889158),(1020,1139541013222342768),(1021,102266125385789),(1023,127005942423699),(1025,6530926617748053295238),(1026,564532698138107373520033136656),(1027,89070979162196),(1029,1135035763589218428),(1031,1071984270166966488),(1033,1153060609002799277),(1035,544759510679549847462653173900),(1037,69218567184781239748165772),(1039,633902076238838734267370274844),(1041,1013405584475791494),(1043,1144046262318588073),(1045,75564800543947689550807174),(1071,131956831232101),(1072,131956832239721),(1073,1031445275444158674),(1075,132502762365081),(1076,101165875511440),(1077,77380144857964064948953233),(1078,1711436585125773371),(1079,1053966022695624867),(1080,9445872513899808170197),(1081,2150158270771006118228631549427716),(1082,6980018201),(1083,3416405),(1084,14020088513050473963580),(1085,37783433377474536360345636),(1086,3383655),(1087,77380144799411771899379857),(1088,1445724208050642973),(1089,209461126332448),(1090,843864),(1091,72846340952458739624157318),(1092,103366442459299),(1093,117110606168221),(1094,140199075192976),(1095,1711436586065502237),(1096,990910679572750483),(1097,1441185969645789209),(1098,122060287942854),(1099,8634089657919538003996),(1101,140200551514246),(1102,122060287942806),(1103,7748454942596971502354531498279030),(1104,309519165960714326864380264496),(1105,13134644787066249257001),(1106,1071983720276500646),(1107,3383679),(1108,117110606332051),(1109,38387896309805346844172336),(1110,3121521),(1111,118761551610006),(1112,209460992016416),(1113,139103322153108),(1114,1153061709319864508),(1115,9445872513898264363165),(1116,8302007727800892760212),(1117,2150158270771006118235229424582662),(1119,137454725775523),(1121,1044952224827121797),(1122,959351393092796563),(1124,954858789118541908),(1125,1022438076189417668),(1126,7919771751),(1128,1026913634846801964),(1129,1062975421309100196),(1130,9445872513899338105005),(1131,103366442295443),(1132,117108324352147),(1133,103366442426531),(1134,309519166034501308108228821040),(1136,131956697014313),(1137,633898146455031147736273125552),(1138,9445746396616426455248),(1139,70125667260751747770007684),(1140,107602810417660974915190820),(1141,101166412488854),(1142,1044961022799683748),(1143,309521886228293921512698118192),(1144,1711436584052031547),(1145,1711437685778587693),(1146,127008090243222),(1147,17047486617),(1148,1148557009375518910),(1149,1153061709319864540),(1151,9224425999028039336070),(1152,1153060609606656197),(1153,140200081875097),(1155,37782178872765186853543961),(1156,1139543212379906217),(1157,109412682227752),(1158,103365704179860),(1159,139099832082580),(1160,1062977070912282820),(1162,633902378359572664728616812678),(1163,72846340749790159054356616),(1164,1067479020399337635),(1167,1139541012483776675),(1168,12544339963460102823956),(1169,127006747730073),(1170,14462598659850205601798),(1171,15369732309),(1172,138001259675772),(1173,125906430664837),(1174,120960776315028),(1175,139102718173341),(1176,852071),(1177,1153061707440439446),(1178,1153061709118447806),(1179,1148557009979449534),(1180,125906430795924),(1181,123156846059581),(1182,138553498894397),(1185,1067479570826682530),(1186,1062977070778040533),(1187,1126003273486295197),(1188,9335178533710127923373),(1190,77380661380308926557708457),(1191,1157564206683127892),(1192,860289793879400594),(1193,1711437685778645052),(1194,15503868057),(1196,1040488),(1197,208915598770235),(1198,127008492945558),(1199,89070643503128),(1200,1878069772077072444),(1201,990910679573217485),(1202,7584129112),(1203,1031448573777313897),(1204,103366442328211),(1205,127008962683044),(1206,1085468676608802961),(1207,1062978720045236393),(1208,1085496718383685828),(1209,1139531116543770772),(1210,122060287451283),(1211,8449599696438547857613),(1212,1004400035360940166),(1214,940942028867007175288410308644),(1215,1085494515131940888),(1217,9408974522701309378684),(1218,15504023718),(1219,14765695124),(1220,12349391001),(1221,1044961022799282309),(1222,9408924972660920434854),(1223,128655344099495),(1224,138003474981069),(1225,104465954054307),(1226,117110539100317),(1227,9445818463005818880169),(1228,139102516609181),(1229,8707903660214080315556),(1230,12752068758),(1231,17047535735),(1232,12544673229832528240660),(1233,12752191641),(1235,1441185969578680345),(1236,12349390995),(1237,72846488535441619977126022),(1238,125906699264148),(1239,1135034111032787044),(1240,12617883817),(1241,16979959977),(1242,127006345199785),(1243,15503704233),(1244,9445818463007429730480),(1245,6913040472),(1247,117110606332057),(1248,77380587521249745423540252),(1249,1153061709118423103),(1250,137454457340067),(1251,9408924972660920434886),(1253,631415917855484237428001243270),(1255,63140865323836744350787127240789573638),(1256,943348697831769574820043800636),(1257,8523751525),(1258,9335110974768183320709),(1259,131403183644834),(1260,1148550411634647238),(1261,10330573044775748050966),(1262,132506520928461),(1263,7919771689),(1264,9408884439714182324393),(1265,1080989263283986477),(1267,972878685320454280),(1269,1139532215987372060),(1270,633902377990552192322054242473),(1272,14020088511401206521916),(1274,137453047685283),(1275,1044956624082018502),(1277,14093884498194169839678),(1279,77380661380310575825158317),(1280,9298154428528259072029),(1281,9445881516150924902576),(1282,1058448727910678691),(1284,12751937683),(1285,130857454854307),(1287,1153061708111863998),(1288,7584145496),(1291,7969822195093433688212),(1292,8523751465),(1293,122060287819929),(1295,1148555359906701502),(1296,77380661375799828164313257),(1297,1556615),(1298,1153061707172241598),(1299,12752191647),(1301,12617752729),(1302,9224227824150619988131),(1303,1153045214564942032),(1304,1153061708514468060),(1305,12752191635),(1306,9445881521099397791878),(1307,140203706269883),(1308,130857454854370),(1309,9445881507354093748384),(1310,4685981958108994822192),(1311,8486331028607679537299),(1312,123155771564057),(1313,1080995318115123374),(1315,1080992568060772464),(1316,1153060609606779037),(1317,1153061709118161007),(1318,1441221703706583065),(1319,1148550411970207969),(1320,484611276759048373525919907085713213300772),(1321,8302034747746570657832),(1322,129757876101325),(1323,17114611931),(1324,140754603065563),(1325,1720444884228038715),(1326,1053962173263708200),(1327,14093884496544902398011),(1328,846777896626495621),(1330,14093884496544901898271),(1331,9335178527112722489501),(1332,141304223629391),(1333,1441184870067068953),(1336,141304359002224),(1337,141304223744112),(1338,1157564200911568937),(1339,139652204658772),(1340,1261056276323049479),(1341,1441221703706714153),(1342,123156376092716),(1343,1139543212379906244),(1345,1711437685778685997),(1346,77380587521250845002809429),(1347,16175161575),(1348,77380144799411771899748512),(1349,9445872513900143747292),(1350,37783433336941040000933929),(1351,129757876101284),(1352,132506655170733),(1353,1153061707440685216),(1354,309521886228302930912586727472),(1355,139653412601944),(1356,1062975419295498403),(1357,9372031484513367105655),(1358,1157550457016418404),(1359,1139543212245663908),(1360,123157986246684),(1361,1080967821934297116),(1363,9408979025752724644060),(1364,132507124949155),(1365,2576168112700828914875934930878544),(1368,1153061708514549982),(1370,1711436583582261277),(1371,4612172457768705720352),(1372,1777768),(1373,140202900865211),(1374,9408924972660786200678),(1376,1148541614534860998),(1377,11141324950),(1378,1153061708313116735),(1379,8892375602351109079176),(1380,102816686645417),(1381,15503532182),(1382,9224227824150619857043),(1383,9445872508951536042110),(1384,127008962560169),(1385,1139537714687418480),(1386,1153060607526346940),(1387,13577312605488242532397),(1388,2393604140929073032062179803185200),(1389,633902075796053851399440351440),(1390,137454725947602),(1391,120960776315076),(1392,1026942225304035460),(1393,127006345027734),(1394,1441220604396437549),(1395,7221072671868414098366813877084258),(1396,124809066889369),(1397,26598655698020553334112264),(1398,125908376985757),(1399,1013428677710069917),(1400,633898146455040156584795308208),(1401,12349374525),(1402,1711436585058664493),(1403,7919689769),(1404,843817),(1405,9445881521099398504607),(1406,1148555360108134625),(1407,14899912902),(1409,1085496718383702182),(1410,125908376952995),(1411,1148555360108077281),(1412,76775128311620966213255331),(1413,1148541614534836422),(1414,8523669605),(1416,125906699354275),(1417,130857387237542),(1418,8560118005452542083217),(1419,1026937276964839561),(1420,7969822190145161576581),(1421,127005942374550),(1422,1153061707440677054),(1423,8560118009301034107033),(1424,1144045712898310318),(1425,1085496718383685796),(1426,534845713647132756085561458728),(1427,140200082006185),(1428,9445818463007429492881),(1429,66498890031626627358703748),(1430,954857686586523697),(1431,11342651525),(1433,986392784616775837),(1435,1144007225158811774),(1436,76774648705282249220989054),(1437,1080981019430133872),(1438,959355791273533464),(1440,1058449279075770522),(1441,137454994415826),(1443,1507463),(1444,35893476559417857741561012497716887612),(1445,950352441181880454),(1446,7859263336088056529030),(1448,12349391007),(1450,9298185895994377142317),(1452,1031443076219551892),(1453,941344691298836612),(1455,101166412365957),(1458,9371977417675318304931),(1459,9445818464106941358256),(1460,1711436585864364092),(1461,1153060609606656188),(1462,1148550411634622662),(1463,140203907670245),(1464,843877),(1465,131956429094961),(1466,7919673385),(1467,1026937274548166740),(1468,9408870918462288740436),(1469,1908854),(1470,11611119769),(1471,139100771655844),(1472,131956831289385),(1473,7919689829),(1474,1777782),(1475,1950120765219635241),(1477,954866486438207572),(1478,1715940181666037805),(1479,8523653161),(1481,125906632155284),(1482,118757524660360),(1483,1153060609606910139),(1484,12617719956),(1485,11007107220),(1486,9445881516151260635344),(1487,14295728281),(1488,8523427205130031890566),(1490,11806479219252693016601),(1491,14020088513050473627693),(1492,1441214007326769193),(1493,1157565307067269232),(1494,1085486270741029009),(1495,137454323122339),(1496,1053968771273293926),(1497,8634058123378244501636),(1499,128657894621388),(1500,16779067605),(1501,72544183235001126378045552),(1502,1053966022762799317),(1503,9372085528807870210174),(1504,8302030231502895423635),(1505,631425288764845945698136006820),(1506,140200283259030),(1508,137454457495762),(1509,140203505000658),(1510,1139539913710534820),(1511,1153061709118447803),(1512,1148547113099509926),(1513,9408924972108949561510),(1514,140204712927385),(1515,5192923331761314522482682216292464),(1516,1148544910921769104),(1517,1148519071727353990),(1518,127558852591779),(1519,1126017015703838854),(1520,8634107672321068671133),(1521,1053967671761666148),(1522,55616823408919120069165201),(1523,1053962173263577112),(1524,175934678728736),(1526,1040457422501159048),(1527,10920981424784978264100),(1528,1148555359436914863),(1529,140204578537635),(1531,1135000025904070780),(1532,139103993389266),(1533,1144041311428747427),(1534,123159530430488),(1535,238048428654640),(1536,64079451742694310860136532),(1537,1441184869127626784),(1538,8264988116870453428370),(1539,125909115117714),(1540,101166076862597),(1541,954856040809250900),(1542,1008895387510186133),(1543,123156645060754),(1544,1441176622521909277),(1545,118759605084308),(1546,139100771778724),(1547,8892362086604223414470),(1548,14496768148),(1549,15033761895),(1550,125905155538984),(1551,684609272814551064),(1552,90719507546152),(1553,4685981958108994822185),(1554,14295572633),(1556,623994626140784118389166858396),(1557,6789122479188201341017),(1558,1441185968639254557),(1559,7919542297),(1560,1031427130616160409),(1562,76473450488741795987030100),(1566,12349243453),(1567,101166076862611),(1568,8264970097524141662340),(1569,115762506486913437879214140),(1570,1031427681110139013),(1571,9335178522163913654445),(1572,1062978720246833316),(1573,594281345077744700498017329316),(1574,761199056936648728),(1575,12617851028),(1577,1080952981548081264),(1578,66800715545551981398753420),(1579,1080956830375624816),(1580,123157920161820),(1581,14899937427),(1582,76473782453573927482794147),(1583,138550881255464),(1584,887299847174111366),(1586,6088155213235491242012),(1587,8117540287063797284998),(1588,1441185968639156241),(1589,70730314890238214372827176),(1590,1031427130616160340),(1591,123159597826197),(1592,117110539059357),(1594,11678179472),(1595,9445872513899808170189),(1597,15101313171),(1598,846777895551860776),(1601,9445872500153832145069),(1602,1253439),(1603,851272691502874652),(1604,123159530430577),(1605,131956697120809),(1606,1556633),(1607,8523418200130002264198)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478410,get4 s2478410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0c3d98c8702f1 0x13cc13a81950f8a 0x175c483817f087e 0x103c2ef85e30b7e) (w 0x4d20bfc30908fa 0x26dc5f887c71046 0x3340d341cf90a6 0x321c39489ad042a)) (q (w 0x10fc29b81950f66 0x7ec21d852d039e 0x241c23e860f0c1a 0x13942df85d70e5a) (w 0xc8c2f185df0d86 0x103c1f080fb02fe 0xc242f682db1446 0x113c22f8a4682ff))) (q (q (w 0x192442981cf0afe 0xf843d68885039f 0x20943b4801c83cf 0x178c4db81951012) (w 0xcba0cac40f1422 0x321c019896917ba 0xd5c52981f50f66 0x1f143e1801d082e)) (q (w 0x6543dd87b70e96 0x7ec50884e509f2 0x259451185df0bc6 0x3ec23e81e7081e) (w 0x5ec1848a23081e 0x103c080417f82fe 0xc0c0bf810083cf 0x417f813d0602)))) (q (q (q (w 0x109c207815f081e 0x117c43f413d85fe 0x15f4411417f9046 0xf1422f86470932) (w 0x7a401f893283d3 0x24ca0f5c64f08fa 0x7ac3cd82fb01ce 0x81a0fac5670c9e)) (q (w 0xdec632804d025e 0x1c32026c1e503d6 0x16ac0268009110a 0x17f42ff82b71326) (w 0x24cc63a80f701f2 0x11f4323857d0af2 0x7ac0fd404d8c9e 0x193c49980e705f6))) (q (q (w 0x2be43864217881e 0x85c0048a5d17e6 0x39c07b82fb009a 0x11f432385791266) (w 0x288c20785fd0bfe 0x16fc48342178c9e 0x86620785df03f6 0x89e09e82ff042d)) (q (w 0x315c3d680dd0545 0x39c07b82fb06f6 0x103c15b8993133a 0x16045c042299446) (w 0x13c451c8852845b 0x208c11685e309ca 0xf8407d845f026a 0x8a43e38a23081e))))) (q (q (q (q (w 0x2eea10cc7f30432 0x17f42ff800917e6 0xbfc11382190453 0x86609e85cd0002) (w 0x79e10c82ff03cd 0x79c20780010205 0xbec0ca400185fe 0x162415b82b101ce)) (q (w 0x15643d94103881e 0x29743e1801d14aa 0x1f143dd87b70e96 0x40c2f18a1109f2) (w 0x4180830312ca 0x17fc2fe840f03ce 0x57a000c13d05fe 0xbfc2138001081e))) (q (q (w 0x7601d84d28003 0xee2fa86010fe9 0x2dac2418575176d 0x213a081c6450c86) (w 0x13c427b885516de 0x26dc42a413d8bc6 0x10fc2ef87c90bae 0x65621f87c082bf)) (q (w 0x3e407b8bf70409 0x79e42c8773133a 0x43e4813d10b1 0x1ebc22f8846827b) (w 0xbfc0f3813c8433 0x2774427413d8002 0xbfc0af813c83cf 0x24dc08040018002)))) (q (q (q (w 0x2112080c427020e 0x40e49b8a710206 0x28e209ec01111fd 0x1d2442984a70afe) (w 0x57e3e384e509e2 0x40e21381070205 0x600082ff0201 0x2080c64d1509)) (q (w 0xbe45424001881e 0x4f61c5813c844f 0x8b6293825f0b05 0x2dac310851b0279) (w 0x8be3218623144a 0x12c211bc4f10bc5 0x79c42c424581ce 0x79e2f184f909ee))) (q (q (w 0x40a126c71915ad 0xb643d3410385aa 0x24042aa891084b7 0x4ec04a803684e7) (w 0x19ac34f89db0272 0x56a13bc0c302f6 0x103c000842705fe 0x19ac13b810482b7)) (q (w 0xb6440f42778186 0x2122146c2d505ae 0x56e000842702b6 0xadc0668b37053d) (w 0x39c4ed42ad989e 0xc1e17c82ac85f7 0xc96073868f13b5 0x4f4193c45f1511)))))) (q (q (q (q (q (w 0x126a1aac6410aea 0x1dc3614377882e 0x1de13a85370636 0x260a1c9c3a50931) (w 0x7ae49a8b1d03d6 0x205a1cac5fd06a9 0x2972035c45f00d6 0x44026870d15f2)) (q (w 0x15e42ba800917e6 0x11f432381e90c8a 0xf962078a23163a 0x18ec44b812f10d5) (w 0x21fc22783550bfa 0x4be189889b1046 0xfae5a382b70e99 0xf441bb412f825e))) (q (q (w 0xdde189889b1046 0xfc02184170811 0xf9423e837786ee 0x1f1c50887c487cb) (w 0x160413182af056e 0xe643e14431881e 0x225c3e3849912ca 0x160c41189b714ba)) (q (w 0x2c74511840f0862 0x24d42fe847d0c8e 0x8a45c387368733 0x179421d845f0c1e) (w 0x208c2c088528863 0x10c409a843f15f2 0x24d432386010732 0x56c1f080fb1446)))) (q (q (q (w 0x314a1ccc47d081e 0x1f1c15b8c4f11b6 0x1ae1be806a887b 0xa9415381a3034d) (w 0x174c1ef8c21053e 0x2a4a0d3c5270a46 0x1ac0d3813d089e 0xc4c18a889b1046)) (q (w 0x69e23e8641061a 0x17f43ea89b114b9 0x208c0d3806b0bfe 0x10f403b83eb1136) (w 0x69e1868313062a 0x113c09e815f0bc5 0x226c411813500d6 0x7941868313062a))) (q (q (w 0xa9c2188134854f 0x69c21f876f1046 0xf941cc8313061a 0x103c0ad83e101f6) (w 0x1f0c0bc87c4834f 0x1dc3d989651422 0x31f20bcc15b081e 0x10f403b8179056e)) (q (w 0x3120bcc40f02b6 0x1cec13d825f1046 0x288c2078179087e 0x73a062c47d0c92) (w 0xf8407d80c515f2 0x103c23e8179087e 0x2fb442940c59446 0x178c57c804511c2))))) (q (q (q (q (w 0x124420280e715d6 0x10c4114813502e6 0xf8407d85cf0c02 0x103c21f847d0c9e) (w 0xa9c06241cf82b6 0x5e421f81cf0ede 0x3ec0d3864f08fa 0x3160fd840f07c2)) (q (w 0x1f420bccc590f81 0x178c57c84e5157a 0x5e421f8845034f 0x31620780c518b2) (w 0xa7a0e7cacd0851 0x317c3e4896917ee 0x113c1ca880a84f7 0x226c411813502fe))) (q (q (w 0x2eac0f58313061a 0x11f43b9843f10b2 0x103c1f080fb108e 0x113c4ff880a83d7) (w 0xd54227887e854f 0x1ebc0f5827a86ab 0x220c30640c5818a 0x1f3403b87f2872b)) (q (w 0x47e149811e8733 0x11f409781f50c89 0xbac20787ed0c9e 0x17f40268a5c83eb) (w 0xfac23e893503d2 0x136207864f163a 0x193c026847d025d 0x26c160404d881e)))) (q (q (q (w 0x9a42e085bf124a 0xc7418d8a6b0bbe 0x1cc435a86c90dd2 0x103c0ad872b0e6e) (w 0x854194409b8bda 0x21040e0850b0546 0x26c306852d0a72 0x1d8440e88010bda)) (q (w 0x2c9c5ed80931542 0x7d402687c1056e 0x143410a404d87d6 0x7041518c53025f) (w 0x26c306852d13c6 0xadc5938bdb0126 0x1db43e38829101a 0xe642f683eb00ee))) (q (q (w 0x312a03bc15b081e 0x2c9c3ee84e50382 0xadc50885e30fb6 0x103c5518c8712ca) (w 0xbd4175804d00ee 0xe6452787f0809b 0x193c51840778fda 0x10ec0f281a70137)) (q (w 0x1cb42ef85bb0c1e 0x203443941a78d86 0xc8406081a71052 0xb04161820b0766) (w 0x5cc53c804700ee 0x183c296843b026a 0x2be42e085bb16d2 0xa5457a80190bbe))))))) (q (q (q (q (q (q (w 0x1b1435a872d0d1e 0x9b423586c10d86 0x103c21f83e101f6 0x85c322401982b6) (w 0x2a8c327847d06ee 0xbd417580191542 0x7ec026840f087e 0xd5422789828033)) (q (w 0x11f4327887f064e 0x2f6c42387731046 0x26ba023c773164e 0x28442f1885509e6) (w 0x317c3e4804710b2 0x31400c87af081e 0x31400c87af03d6 0x11e18682ae8033))) (q (q (w 0x1360928bc102b1 0x64326822703f5 0x14fc4264077884e 0x2112060c7f90e26) (w 0x18845b58bb70a7e 0x316524845505f2 0x1f0415b8b4b053d 0xf7c062843f07d6)) (q (w 0x115409e851d0ba6 0x41c524862116d6 0x103c00c82f9084e 0x4d621f8178818b) (w 0xbe420780c514e2 0x1dc3d380770032 0x1de440831c8033 0x12fc1a880071285)))) (q (q (q (w 0x16bc0568392818b 0x15e42828b670c8e 0x153c63b4159878a 0xf4c084820e82f3) (w 0x276c43b83e707aa 0x1a6434782c10232 0x1b0436186c50d6a 0x9a400b80668213)) (q (w 0x9dc18c81050276 0x1bb4364866b0d3e 0x5e2e4829107ce 0x1da033c44d0135) (w 0x5ec0ad8c2f0b76 0x46627285e080ef 0x69e20782670f72 0x56c0d381090631))) (q (q (w 0x24c20780c302f6 0x5ec0ad80168213 0x20b43b8840f0186 0x7200bc0771022) (w 0x1b2413b8319048e 0x1b9437686cb10fa 0x17c42f989210db2 0x10ec00b81090b86)) (q (w 0x30c0bd815b0136 0x20444168771081e 0x1dc42a85d70126 0xe9404d4017871a) (w 0xfb200bc017003b 0xc64361869910ee 0x5ec0ad8109034e 0x1ee2084c40f0186))))) (q (q (q (q (w 0xc64267826709ca 0x1bb443e86c904ee 0x17241f381a78dca 0x30c0bd815b0b8e) (w 0x24820f4c5d7081e 0x7a408485c3034e 0x103c061817b02b6 0x16456341098bae)) (q (w 0x178427887c9082e 0x31452b41a78bae 0x167c42a83e1034e 0x202c04d843b0212) (w 0x15a442a87f5002e 0x2c1c51a8ab1061a 0x103c23e893515fa 0x204441687730ee2))) (q (q (w 0x18200bc01900ee 0x5c42c40619136 0x31d200bc01900ee 0x226c49986470afa) (w 0x10ec04d40c588fa 0x204441687710212 0x31400e807710aa 0x17f4405803b0ee6)) (q (w 0x276a00ec0770bfe 0xc64362868f048a 0x226c1e487e104da 0x15e40ac86470f92) (w 0x5ec0ad847d003a 0x17f44058773081e 0x216400b80770bfe 0x4f200bc01900ee)))) (q (q (q (w 0x5e423e8ab100ce 0x762138017020e 0x275462d81b50655 0x57c20b84c312de) (w 0x148c2f084e510c2 0x214c2c185d70a36 0x11f4320876f081e 0x109c08389370626)) (q (w 0x11741e38a2e8077 0x24dc3b7889b08fa 0x295a033c427020e 0x10e4095840b09b2) (w 0x19c523844d07ba 0xc54186803b0afe 0x4cc23e89370c82 0x7421381070032))) (q (q (w 0xbec5654017802e 0x3a405a8136803b 0x19bc0258075012a 0xcec36686d10d06) (w 0x4142f1801b09e6 0x1a3c1f4839113b6 0x1b142df869910ee 0x10fc18e8c2f0d86)) (q (w 0x5ec0ad8017081e 0x211a00bc0190186 0x4642dc401b80ee 0xee512846d0736) (w 0x1524264843b1341 0xf8401d404b959e 0x17842728b288077 0x187c01d889b0bae)))))) (q (q (q (q (q (w 0x6400d81070266 0x175c3b18267084e 0x19e27485e08077 0x175c01d85491082) (w 0x5ec0ad83191086 0x12a01dc0190036 0x13a43e088410382 0x175c2f084e509e2)) (q (w 0xec36188771086 0x6400d80c3084e 0x23e418989148077 0xc6413387630076) (w 0x6c083817b02b6 0x5c2078845084e 0x6b4528404b8032 0x14b42a488410fa2))) (q (q (w 0x99c14085af0fb2 0x1f0448a8503079e 0x2bec189889b1596 0x39c01d88f90af2) (w 0x1a3c354876313b6 0x12c36186c50dfa 0x6c083840f108a 0xee2138019002e)) (q (w 0x1a3c0ca801d1085 0xc7461786c50bae 0x56c00b840f0076 0x265a00bc01902f6) (w 0x105c23a401d879e 0x65201dc64d10aa 0x6c4218a711596 0x178c07384e50076)))) (q (q (q (w 0x175c362868f13b6 0x103c03b8c2f063a 0x640bd815b002e 0xb34175812c802f) (w 0x14c0fe40198eae 0xc5c59b860704ae 0x26dc0ed80f901ee 0x30bc4cf8bfb1596)) (q (w 0x1ddc15b82ad05d6 0x109c03b87b10c12 0x2a6c617401b802e 0x10fc42d88490a12) (w 0x109c207801b0f96 0x94195403b802e 0x19b41c1836d17ba 0x140c1e5841706ae))) (q (q (w 0x14e20781d08097 0x1f2c029803b10a1 0x6e21380170036 0x267c36283251595) (w 0x1ec40bd8c2f063a 0x2174207815b060e 0x6e21380170036 0x267c42d87770095)) (q (w 0x6c3e5843f185e 0x212400b8427081e 0x1a2a00bc427002e 0xb8c36e401b8c96) (w 0x2c001800d0ee6 0xb3412f86488077 0x2d04214404b861e 0x14e06e80cd027e))))) (q (q (q (q (w 0x48c09e807b0121 0xee416682cf0436 0xc3423e804b1046 0x374066842905aa) (w 0x287a025c0170076 0x251c599806513ae 0xec16a830d0e76 0x113c029813c80cb)) (q (w 0xb54032804b08be 0x2f1201dc0170076 0x134214803f0082 0xb5401d84bd0066) (w 0x28c0a5403b802e 0x24f400b404b829e 0xc3451181ce80a7 0xb540298033097a))) (q (q (w 0x246201dc03b002e 0x45a029c4a914ae 0xb6c01d8065881e 0xb544d84075802e) (w 0x1de00b803b021a 0xf4408e806b054d 0x184042818d0512 0x10fc3b988591756)) (q (w 0xf8407d80770f92 0x5c086840f05aa 0x1d4423803b00ea 0x18618683088077) (w 0x1ae00b82e503f5 0x10fc42c8061108d 0xb843f089b10f92 0x103c16a806b0f5e)))) (q (q (q (w 0x1e6a030c0170076 0x1eba035c2e505b6 0x18403587f505b2 0x19201dc0170076) (w 0x5c16d803b0c02 0x202c2e681e680c3 0x1ebc13d85ff0bfa 0x180403087f505b2)) (q (w 0x103c00b82d50076 0x29245eb86208077 0xc34081406194e2 0x103c0ca80170076) (w 0xc34015822f0c9a 0xb5401d8427020e 0x41c030402b802e 0xec00b82d50202))) (q (q (w 0x4cc2078135084e 0xec00b82d50202 0x151c1d14061884e 0x188c31082d9089a) (w 0xb543268c831382 0x96c3f640658ff6 0xec0838065002e 0x5c0158061084e)) (q (w 0x13401986f08057 0xb8c3f18849097a 0x109c015801705aa 0x103c53a82268077) (w 0xec42e83070f96 0xac42484270056 0x26cc3e5403b884e 0x252442d840f087e)))))))) (q (q (q (q (q (q (q (w 0xb843f1892905aa 0xec3d882e510ba 0x2124213802b002e 0x1f2a01dc02b084e) (w 0x1ec45398307087e 0x2174083828d05b2 0x5c01d87f705b6 0x5e20784270056)) (q (w 0x9d456b8b550b2d 0xee2088ac08057 0x2eda026c5f5154d 0x2b62030c46508a6) (w 0x17345e140658b86 0x1d620e80aa80d7 0x64203bc1b503fd 0x26a203dc0f9015e))) (q (q (w 0x76c5e9409583ee 0x2d61a784c08137 0x30e58a880303fd 0x20da062c4111475) (w 0x113c03940e98a66 0x40e2a28c488203 0x4161fc8be107ed 0x21fa084c601179d)) (q (w 0x4060c6817f0202 0xbf463d8c0b053d 0x2f6c55881090202 0x5c15b8b2708fa) (w 0x120c02480188203 0x19143218a33055e 0x1832084c601061a 0x2cb429b82ff171a)))) (q (q (q (w 0x11f4080883b13da 0x1fac2f687d705c6 0x2c9c5ed80850212 0x20d400b883d056e) (w 0x2332080c01707d6 0x26dc41c81098bae 0x1cdc3648ae505fe 0x275c1c48018821b)) (q (w 0x28dc4db89930b06 0x17942f687eb061a 0x2f6c042810d0c1a 0xadc1f58c7b164e) (w 0x20ec29b8b2d05c6 0x193c00b847d0fae 0x5c41e8101106a 0x31403d84928033))) (q (q (w 0x104423e83d7080a 0xf5c2088aee80f7 0x4060c788f6818b 0x2b72086c0f71189) (w 0x114c63541178bfa 0x47647487c48233 0xcb2091c41307f1 0x4ae4b581bb0392)) (q (w 0x4d607083db0245 0x48a09bcbf313e9 0x222c01780e107ae 0xf5c09b845b0e42) (w 0x212a017c4651116 0x1bf425d811d15f2 0x211c16d831b0d86 0xbfc09a83330fda))))) (q (q (q (q (w 0xa0432b84ef0c86 0x148c294823f04ce 0x72c0a0849f0a3a 0x45c3ad88c50ba6) (w 0x2f400880f70bfa 0xbc002800b0e5e 0x313c0d283d7026e 0x116c23380e11116)) (q (w 0x432002c46508a6 0x16002814301c2 0x116c2ee85d71085 0xbc08b8bb6805f) (w 0xbe22d845308ca 0xcb427989c70451 0x240098be30b9a 0x139408b8011027a))) (q (q (w 0x2f8c274870c817b 0x4362fe8bf30012 0x47638684e90df1 0x37a091c2b716bd) (w 0x22fc09e40df8826 0x1405e810d023a 0x114c232802f01be 0x1ac2788c1c800b)) (q (w 0xbe3868ab909ca 0x276408c843f0029 0xcb4206802f15a2 0x4f40048013020a) (w 0x3840028bcb0022 0x161eb846508a6 0x14017c0e1130d 0x7240dd832e800b)))) (q (q (q (w 0x2f629c897c80d7 0x18ca06fc41f15dd 0x74c0d84105881a 0x46622c83f4821b) (w 0x4761be83890ac9 0x177209acb690bb9 0x4de27a86ff076a 0x263209fc5fb0c45)) (q (w 0x97410e41418a0a 0x283c0cc8143858e 0x1abc115414f8a56 0x90a0acc535026e) (w 0x56e17b81b7123e 0x57e157896d1135 0x1034082845918cd 0xadc49c410587b6))) (q (q (w 0xb6016878882ff 0x152c43183d917cd 0x12944a2841d0a7a 0x13dc234878d0f22) (w 0x174a0cac77b09ca 0x10d42158199991e 0x23d444a816f090e 0x69e20683d706ae)) (q (w 0x2d320dac40d1259 0x1d141fb8195056e 0x2740bb8080839f 0x1b2418d831d0496) (w 0x2f9c39b89d10a26 0x10ec22584570c1e 0x15a45058b3d039e 0x179c20687850e86)))))) (q (q (q (q (q (w 0x132c17285dd09ca 0x206016878b0baa 0x76c0ff80d11841 0x73c4e781e5056e) (w 0x5dc21d8447032a 0xc74220871104ce 0x1cf4364872d0636 0x1394040862d0e82)) (q (w 0x1e143c087430bba 0xb43c5840d0baa 0x1772040c2e50bce 0xa64502886f032a) (w 0x26dc59e81df055e 0xbfc182877f036a 0xb42ea878b0102 0x1e4429e8910839f))) (q (q (w 0x28643c683f109ca 0x180c5c785d30bba 0x112c22b8be70956 0x26dc3bf877b039e) (w 0x175404082ff060a 0x1de2040c02d0f16 0xb43c58081018a 0x25fc41340818f26)) (q (w 0x18a422c819509ca 0x1774016878b0102 0x180c2e940818baa 0xb341168642832b) (w 0x1b3c37141cf8c02 0x17a4297860a83cf 0x14dc173861083d3 0x11f43278ab083d7)))) (q (q (q (w 0x7de2bc870483eb 0x194422c83cb11c9 0xcbc1fa420b883a 0x4c00480110656) (w 0x14fc105820f8716 0x1a4c328887102f2 0x15820bcc459083a 0x1a4c438862305ee)) (q (w 0x218c1c4837d02f2 0x5e622c841d07b2 0x13cc2ee8199133d 0x29cc326877710a2) (w 0x1a4c1ec886302f2 0x83a0bcc459083a 0x1a4c1fa833d117e 0x38c378817907ae))) (q (q (w 0x5e620e845901a2 0x6662e884af0045 0x3840bc864d00f5 0x5e6459845901b6) (w 0x82e1a2833d1765 0x101a040c0810f1d 0x266a076c3df01da 0x141c1014217894a)) (q (w 0x384627421b80b6 0x267c327821e843b 0x3143d542278ed6 0x8be5ba884a8453) (w 0x267c113864f00f5 0x214c1148133045e 0x1cb405e407b8c12 0x6b460886c30dfa))))) (q (q (q (q (w 0x2ef2114c2e509ee 0x17744cf847d03ea 0x214c42584f700f6 0x13dc4f885dc80f7) (w 0x7d403d884283eb 0x17720fac84b05ca 0x7d441c888f0b76 0x1e3a0fac84b09ee)) (q (w 0xc6c0bd82ff191a 0x89c42142458646 0x20e2113c17b0f1e 0x1e3c421800100f6) (w 0x89c18e82ff191a 0x267c122827910a6 0x182439b86c90bba 0x7d4172884b09ee))) (q (q (w 0x1bf40d680bc8003 0x93c01a407b8e5a 0xc6c0f681f102aa 0x2a6201ac6ab0d92) (w 0x152c00441559232 0x180c5d841f58a7a 0x17f45d842278c0a 0x217c4ac42458bfe)) (q (w 0x3fc04b8036848f 0x2fc124813b0272 0x5ec1fc8323063a 0x11402d878f07ae) (w 0xcaa127c825158e 0x122c62d85d3095e 0x1fc41a288e3044e 0xc8c526824f04ce)))) (q (q (q (w 0x5ec364866b0d3e 0x183c5d887ab0e6e 0x10ec22b844b08b6 0x5c41c83d70ed6) (w 0x89e28783cb0bce 0xaec0758be51119 0x2cbc0d9870c849f 0x96e000885484af)) (q (w 0x93c0d981bf0e19 0x3c51f425d81aa 0x155c425425f8572 0x6843ab426983a2) (w 0xbf439c8abb0176 0x6fc38688a907b6 0x140e081bd0366 0x89c3e241bf856e))) (q (q (w 0xb944258001048e 0xfdc1fc87ab0686 0x2a5c20683d7018a 0x2152062c8571086) (w 0x31642180c51166 0x4442ab822f0f89 0x1e3c15c841f0546 0x3164cf8843018a)) (q (w 0x9de4cf8557045d 0x1772117c99f045d 0x9dc11784a912ce 0x38c386899f0f8a) (w 0x2d4407a422f818a 0x1d442585dd10be 0x8bc15b81b303a6 0x1dac06280e30e1a))))))) (q (q (q (q (q (q (w 0x2bca03ac99f1086 0x7cc04c82b90aae 0x1d441c80170f1e 0x5fc12f407590ae) (w 0x31603a878f0192 0x1eac3e2845904b5 0x107c06f81111122 0x1e3c062858507b6)) (q (w 0x31603a88571086 0x22e422c825b0f55 0x5c41c841d07ee 0x446206820081bf) (w 0x80420682270369 0x5c41c8855048e 0x8020f9c2d51096 0x1f1462781f3020a))) (q (q (w 0x215c421876b01be 0x20e41ed80d1001e 0x37e03a80c5002e 0x37c100840d16b1) (w 0x5c41c80d107b6 0x1d642b8075018a 0xfdc1fc844b069d 0xd2412240c59796)) (q (w 0x12a443785d307ea 0x31407180d10e1a 0x210c20e83d71796 0x5e442140c580ea) (w 0xbf206fc0750c52 0x11c5a88059021a 0x34438681d317b6 0x6fc14f82a301c6)))) (q (q (q (w 0x43e282b7164e 0x1eac06280df10aa 0x31603a876b000a 0x15461f810d0e19) (w 0x223459781bd010a 0x5c3c782b900ea 0x85206fc0c51072 0x18e40aa891906ba)) (q (w 0x12a452b821f0832 0x42ab8c090e1a 0x1dac06f87c504be 0x1e3c15c80751086) (w 0x31441c8855002e 0x155c00087c481bf 0xae446b829f04ae 0x31441c80170f1e))) (q (q (w 0x406f82fc8003 0x3232000c8550f56 0x1d400080df861a 0x31441c80170f1e) (w 0x9a42068c128003 0xa8c12e87c504be 0xae403a800101aa 0x31441c80170f1e)) (q (w 0x1e3c03a884317aa 0x60628839002e 0x2e9a03ac0e30539 0x14244a240c585ba) (w 0x6fe32588fa82f3 0x7ce1eb841507ed 0x7203bc1d300ed 0x21c28785b71642))))) (q (q (q (q (w 0x1084065401d879e 0x32e20d89e6810f 0x1b620eec1dd055d 0x17b4062421f8bd6) (w 0x89e3808878818b 0x22ba04cc0170131 0x257c00b88c90222 0x1d4c5e287771586)) (q (w 0x10c020800d007e 0x8be04580890106 0x5c464803b0e41 0x2b0c15a895f062e) (w 0x34001803f0016 0x22404180430082 0xe11782bf0116 0x2005c6b50581))) (q (q (w 0x132c288400d89fa 0xfe25280008077 0x197a020c4ab0001 0x135400040438996) (w 0x2262bc80008107 0x2045c4cb10c1 0x137c000422f89b6 0x91e26e8000848b)) (q (w 0x212bc4e10001 0x132c2c1425b89c6 0x78e26581e284bb 0x2134c5030001) (w 0x141c000427789fe 0xa36280800084f7 0x2148c5050001 0x12b400041db83b6)))) (q (q (q (w 0xa5626c80008527 0x214cc5730001 0x160400042a78afe 0xb0e26b8000855b) (w 0x2163c57b0001 0x77c00042fb86ae 0x7560ea800083bf 0x20ecc1d90001)) (q (w 0x261400041e183c2 0xc264b58000860f 0x2187c9c50001 0x278400043179406) (w 0xc963f480008643 0x2193c52b0001 0x2aa400043299416 0xd2654780008677))) (q (q (w 0x21a8ca550001 0x276400043558cda 0xdde57d800086af 0x21c1ca7f0001) (w 0x2c0c000438b91f2 0xe465438000871b 0x21c9cae30001 0x132c56d43999472)) (q (w 0xe8e54880008737 0x20e1c1c30001 0x255400043b39626 0xee644f8000876b) (w 0x21e3c7870001 0x248c00043d392ba 0xf965ee800087ab 0x21f3cb6d0001)))))) (q (q (q (q (q (w 0x2f4400043e99792 0xfb65ce800087d7 0x21f8ca0f0001 0x132c4cf440797e2) (w 0x109e56980008833 0x2218c8a50001 0x2f64000443d890a 0x110e5fd80008883)) (q (w 0x2223cbf90001 0x242400044539636 0x11a65d0800088ab 0x2236c9b50001) (w 0x2b2c0004471936e 0x1216265894288eb 0x2243c6150001 0x203c00044899356))) (q (q (w 0x124664780008917 0x2139c2730001 0x132c521409b8136 0x12964c680008933) (w 0x208bc1170001 0x53c00041418282 0x12ae3ff8000829f 0x2095c12b0001)) (q (w 0x132c0e7421b8436 0x69e0d38000839f 0x210bc2170001 0x132c116400183ee) (w 0x68626581a083ef 0x72116c4cb04bd 0x464391401d8996 0xcbc206840f0e42)))) (q (q (q (w 0x466001871b0656 0x104458582010de1 0x97e001832d065e 0x104620f8451041d) (w 0x5c391825f0e41 0x1034585872084bf 0x12b6001832f065a 0xdc473804501fd)) (q (w 0x1774124809709ca 0xc8c18e81390276 0x1cdc364866b0d3e 0x179c0bd82e50c1e) (w 0x10ec05f86fb0baa 0x2cac1fc8aef0de2 0xcac2068721095a 0x5c391832f0da6))) (q (q (w 0x104c01040378006 0xde01b825e8043 0xdc38e811904bd 0x11843fd403781f6) (w 0x131c31382f1038e 0x5406082d50ca2 0x161417980990966 0xe141c384110e46)) (q (w 0x23dc198837b0656 0xc01b871b0c52 0x3060018428812f 0x104c20141198bea) (w 0x3a6074883a8273 0x20aa048c0030121 0xc4bc413b8006 0x97e00182808493))))) (q (q (q (q (w 0x226a140c0030621 0xc05642f18006 0xc46001832e815b 0xe12197c00311cd) (w 0xc198437b8006 0xcae001832a8663 0x2f7a1c2c0030b55 0xc5ed43878006)) (q (w 0x10a600189ca8823 0x11a2258c0031699 0xc44344698006 0x3d600180f4896b) (w 0x122225dc00318cd 0xc33244898006 0x12460018490897f 0x33a102c0030409))) (q (q (w 0xc05540cf8006 0x30e00180c28157 0x412260c00318c1 0xc0af41058006) (w 0x60e001818282bf 0x69a105c0030415 0xc03541a78006 0xe001808680d7)) (q (w 0x5a2043c2250abd 0x5a60078213097a 0x1c82264c0db03e5 0xc1c076834703aa) (w 0xf5620682fb07aa 0x2c632180b105e1 0x2112265c9df1089 0xf5442044cf8d2e)))) (q (q (q (w 0x211426788cd0bbe 0xf5641a80170f16 0x76c1f483db078d 0x1f441a18382878f) (w 0xaba269c7c109e2 0x1144011419f833e 0x1c8460780748047 0x41410044d59152)) (q (w 0x5c41a88471092 0x25405841058f16 0x174c02184850aea 0x12c40828a710bea) (w 0x211414d81c1181e 0x1e2c00b883509aa 0xa8c39084ab108e 0x5c41a8c6f0246))) (q (q (w 0x2d4407a40438f16 0x10c0d9809583a6 0x2f32021c2b7108a 0x20d40e088470686) (w 0x249a082c78b002e 0x211c082848588a2 0x4163c58017106a 0x20d442382f90439)) (q (w 0xeca10ec78b002e 0x2b5c2eb856903b6 0xc8c3638681099e 0x8743d38a4105c2) (w 0x13cc2c4878b04ea 0x10e02181051082 0x211c02189b30fb1 0x1c8407988ea8087))))))))) (q (q (q (q (q (q (q (q (w 0x10c15e8c3f165e 0x2e5420685da820b 0x13a447b888d00aa 0x303c07584750bae) (w 0x4140e088410086 0x41604486408087 0x8763d38a411821 0x13dc1d9c9591091)) (q (w 0x20d223ac0430f82 0x143c584d7802e 0x124226cc8470702 0x2be408b85d308a2) (w 0x136e2f1840d07ae 0x17d402187c109ee 0x5c41a8475108e 0x36c20a8c1289bb))) (q (q (w 0x106c60944158572 0x1e2a270c2b909bf 0x5cc06544e38c2e 0xc4c18a8319007a) (w 0x1aa436289a305fe 0x13dc13684e303da 0x1e2c15c82e1035a 0x11d426c87a709ba)) (q (w 0x46223ac0430f82 0xf7c229806b1812 0x175c01f85d301e6 0x136615c88470bea) (w 0xf7c0358c090e41 0xae401f84530ba6 0x2a7c26544dd81e6 0x13740f181bb0952)))) (q (q (q (w 0x268c07983130566 0x211c2fa80430f82 0x5c3c584d90572 0x24aa0f1c4751082) (w 0x78c41a44d98572 0xf5c3ad845083c7 0x17d423a8841124e 0x132a0f1c1e3108e)) (q (w 0x20d42a184a702f2 0x2112228c5d5028e 0x114424244cb89a6 0x21242ea8147106a) (w 0x211c23a884103c6 0x132a0a3c0430f82 0x25640f1c7c109f2 0x136a228c8470086))) (q (q (w 0x78c22888490bea 0x1f043c58017106a 0x2e7a0f1c8470086 0x211c0a387d905ee) (w 0x35c08c445183c6 0x3b415c8b9908a6 0x2be420682fb01e6 0x6c42284f90bc6)) (q (w 0x20d45fe8849020e 0x1f040f180fb08a2 0x51c3ec82f70086 0xbec076401b908e) (w 0x23e04780e48087 0x39609580d108d1 0x3b61ed806b07dd 0xd3c2a5846504a1))))) (q (q (q (q (w 0x12a41984119976e 0x51e52b834e8257 0x17b447b80df0fd9 0x321423541e38036) (w 0xb8c30687370d92 0x9460f1801b0fb2 0x1aa417f86c508d5 0x69407581ed0562)) (q (w 0xfc00684c30e42 0x14e4422884109b2 0x6c128852d0a6e 0x9463ec826d0572) (w 0x32417e81830215 0x15c39088d701d6 0x77c12887d109b2 0x6c304844103c2))) (q (q (w 0x1f0406f81cd0572 0x310206fc7c115f2 0x42e15c84d90382 0x10341b380af0195) (w 0x12dc2ed83530666 0x175c02a82b909a2 0x21f437f84e90942 0x14e4306872b0e62)) (q (w 0x22340e9810b1082 0xb8c0e680df03b6 0x26240f1801b0fb2 0x177206fc8f70572) (w 0x9ec1dc410b8fa2 0x78e25883f68307 0x135a128c50d1315 0x37c3c583b991da)))) (q (q (q (w 0x306c13b43ef8952 0x9ea228c3ef0a1a 0x68a232c4f31262 0xa4c104846b83be) (w 0xec0d6827102b2 0xb9c42284650f82 0x114442087d90036 0x4dc39881348077)) (q (w 0x9120acc4f30a6e 0xa4c0ea846585f6 0x1a5c242c5d708eb 0x210401d81590f82) (w 0x1f6442282e708a2 0x24ec00d403b8036 0x210425483b888a3 0x211406f878b0d2e))) (q (q (w 0x175c13d84848773 0x133c2868840890b 0x135a1dcc4850772 0x277c2ea8849000a) (w 0xec3d383b90f82 0xee42280df0f16 0x21043e0893d02b1 0x182401d8c07181e)) (q (w 0x3c00d88450fb2 0xb5443687ec801f 0xee00d888b18e2 0xee606f80170f15) (w 0xc14265c0051091 0x1cdc36482750636 0x31c401d82d50fda 0x14dc1dc88351116)))))) (q (q (q (q (q (w 0x21143d3801b0fb2 0x2adc21d81b48077 0x134e13a817b0bc6 0x14dc06f878b18de) (w 0x6c01d82e7001e 0x20d201dc8450fb2 0x37c3c5803b10ea 0x21040ed83068077)) (q (w 0x13e427684f30f82 0xa8a01dc8450076 0x79c1de44d798de 0xfe20f3c38f0672) (w 0x301c1a183db1572 0x20d463781591082 0x1f6427c800f0772 0x24f4422801b0076))) (q (q (w 0xce600d86090f82 0xee441a80050765 0xce40e0884109e6 0x1e2a1c7c8450076) (w 0x1f6429b80df09a6 0xee441a8c6f0036 0x70442084f3001e 0x1144422803b0672)) (q (w 0x502007c38f0f4e 0x80201dc29303aa 0x20d43148141834e 0x69e06f878b002e) (w 0x3b45db85ff0ba5 0xd0c4ee80e512e2 0x37c3c58017106a 0x3c1ab800d007e)))) (q (q (q (w 0x1f02076c1a71092 0x27dc5db433983b6 0xbec1c884830922 0x20d4206848b0732) (w 0x22406f878b002e 0xce40e8800f04d2 0x3b442081a71092 0xfba19ccb7101db)) (q (w 0x14241fc8c6f0376 0xf5c19c88410686 0x5c41a800f081a 0x175c2ef80df0f16) (w 0x2dc442040ed81da 0xe3e15b82a28673 0x20d4100840d0155 0xece06f878b002e))) (q (q (w 0x3c07682b702bd 0x57c1d9884882bf 0xece15b804682bf 0x57e60d815f0671) (w 0x301c1c681290231 0x21242ea810b001a 0x57c076800f000a 0x5c41a8c7101c2)) (q (w 0x265417580df0f16 0x37c3c58017106a 0x4660af81a68217 0x3b408c83b31091) (w 0x8a418388408233 0x1e9c52081190f82 0x37c3c587d90216 0x3b60af80ed0036))))) (q (q (q (q (w 0x14e4420803f02f1 0x1b0c396860d0a5a 0x20d43ec82e3001e 0x57c06f878b002e) (w 0x6c07687ed0bda 0x87453d84ca8217 0x5c41a87d90216 0x3b43f680df0f16)) (q (w 0x20d40a088488217 0x57c06f878b002e 0xadc17e84d48233 0x1f0408c803b000a) (w 0x20d40af80ed0216 0x37c3c5800f002e 0x432007c01b0c12 0x264c5a882f100b2))) (q (q (w 0x20d415b84d703a6 0x37e00781bd002e 0x229c52d80951089 0x2b243f68a4d0d82) (w 0x6f43d382b709ae 0x212400b8835001e 0xa4c584409581be 0xadc0ed84d71592)) (q (w 0x3c0de80df012a 0x3a04ac017106a 0x3a04ac0950b16 0x143c58f40df837a) (w 0x162400183d481db 0x3b2001c0950f16 0xc422810b850e 0xe04a878b001e)))) (q (q (q (w 0xc420810b099d 0xe04a878b001e 0xa085c5d7090d 0x1e2c08580df057a) (w 0x1544464003812a 0x37e0758738812b 0x52a085c30d039d 0x242025c04b0276)) (q (w 0x1f4208cc28504fe 0x178c57c81298746 0x4ee00187c1001e 0x22417d8ae90731) (w 0xc3e08af904d2 0x5c3c5813b081a 0x4a44ac413b906a 0x3c09d884915f2))) (q (q (w 0x306a094c0030f82 0x35426f413b8006 0x5c3c581418572 0x1b246428ba882bf) (w 0x1e9c55a81798e6e 0x5c16d878b02be 0x4a4422801b106a 0x21120afc0030f82)) (q (w 0x87a0d3c1291912 0x6bc0f4860b0cba 0x14cc37e872d0352 0xc6c12985968353) (w 0x1cdc39986c90d02 0x2adc308809f02ee 0x3a04fc2e51142 0x1e2c0af87ed04de))))))) (q (q (q (q (q (q (w 0x21040d7c835002e 0x20743b0809f0a66 0x2dcc00d81a702be 0x1f04094884509f2) (w 0x1b4018409f8006 0xcd40d480b30e42 0xedc25b81a50666 0x1bf4396860b0b86)) (q (w 0x1f0440e88010ec2 0x1fb425e8c0d0006 0x5c3c5800f02be 0x4a44228533106a) (w 0x15a438240318036 0x14cc01887170b2e 0x27c3d381af1082 0x69c424815f0fda))) (q (q (w 0x1f0442284f916e6 0x182409486570006 0x303421440318036 0x10ec22287a7097a) (w 0x69c424800f0062 0x1e2c00d815f0fda 0x1ba018c835002e 0xc3432282cf06aa)) (q (w 0x103400282e90c02 0x286457c85e31092 0x6c304865709f2 0xc400187c1001e) (w 0x1054018406d8b12 0x210453e8308813f 0x1b0c396887915f2 0x1e9c04f878b174a)))) (q (q (q (w 0xc3e0800f044a 0x1fb416d85ed0062 0x2102036c01b00da 0x14576884913a6) (w 0x1b60368031001e 0xc428483430d41 0x27e007806d108a 0x2562059c3c107d9)) (q (w 0x4a6001809f0fa2 0x4a442480890675 0x1b4422803118de 0xd641fc41298276) (w 0xe4452c820a82bf 0xf5c2f1840d07f2 0xc44ac88490112 0x4a409d806d108a))) (q (q (w 0x69e001809f0fa2 0x88a0afc36102bd 0x192411f828104c2 0xfe4030842b0052) (w 0x4a4018800f07ee 0x4ec03688450112 0x10ac17886488053 0x2edc014836307f6)) (q (w 0xf9c19282570b9a 0x16a41e783c102be 0x4ec13480890062 0x1b442281a7121a) (w 0xdb2014c00f0252 0x7bc2f18045081a 0x69425c87030d56 0x95c24f81cd054a))))) (q (q (q (q (w 0xbec134808907ce 0x1f0401485b30a5a 0x27c3e881291082 0x4ec13480890006) (w 0xbea014c06d108a 0x5ac46c40618276 0xaa41b486490e42 0x95c2e682a505e2)) (q (w 0x97c2d6806107ce 0x22401880290512 0x2434150813b04d2 0x4a40368845034e) (w 0xf6c6024029801e 0xc4007890d0052 0x120c23740298252 0xbec1eb8139036a))) (q (q (w 0xa417a85e3081a 0xc4007860904d2 0x27c3e881290036 0x1b4422813b0006) (w 0x6c30481a70caa 0x3e596883a8007 0x6e1d683b10999 0x1652014c0171031)) (q (w 0x179c55540318942 0x1861d783b10756 0x8a014c0290f09 0x1b62e785f70bf2) (w 0x4c00880090da5 0x4a604c8818813f 0x251209dc55506a1 0xa64247415f8a86)))) (q (q (q (w 0x6a620e8002834f 0xa0d7c64d0005 0x116400141cf8ca2 0x7be20f800283d3) (w 0xa10ec4610005 0x62c001418d831a 0x87e22d80028317 0xa111c64f0005)) (q (w 0x1174001423f877e 0x9be22f800284a7 0xa13fc4570005 0x11f40014281878a) (w 0xa2623c8002850b 0xa150c47b0005 0x11fc00142a98902 0xd8624680028673))) (q (q (w 0xa1b1c3cb0005 0xf44001438d879a 0xece2118002875f 0xa1dbc4170005) (w 0x113400143b98896 0xf162278002877f 0xa1e5c4770005 0x6140014187830e)) (q (w 0x63e0c78002830b 0xa1e6c49d0005 0x125c00143cf8926 0xf5624a800287a3) (w 0x27aa001c49b0005 0x108406c43e783d2 0x1b60d4806c81b3 0x8a021c41b0085)))))) (q (q (q (q (q (w 0xdf405a40238352 0xfbe0f48622816b 0x27a20bc2850c81 0x12445dc441d877e) (w 0x20c42fa81e9083f 0x30643c244238826 0x10a62118819002e 0x35c36982fb07c9)) (q (w 0x206400b87850192 0xecc214444b8846 0x206400b87850896 0x10c26044238846) (w 0xfc54f83830376 0x5c2c288290f0a 0x7ca1c1c3e105e6 0xfda0f9c0db03d2))) (q (q (w 0xf9401b442983d2 0x1e1421480e301a2 0x104c17d83d703e6 0x7ce21183831032) (w 0xbec1c1c2851129 0x1e141428a1a8847 0xbec2118819002e 0x178c4ac840d1062)) (q (w 0x7ce0f984e50847 0x16e2214c0170f09 0xd8c1e7444b86c6 0x1f4c09087e6889b) (w 0x1e140bd82f705da 0x7a41eb83f701b6 0x20640d4892f0f3a 0xdc41b981f305e6)))) (q (q (q (w 0xdd403c807f00fa 0xeac03288aa8243 0x236a032c3b1075a 0x9e43dd844f856e) (w 0x6a425d812100ca 0xbcc40c83d703d2 0x1960f984ed0bae 0x9d42cd8bff0e3d)) (q (w 0x188416a82f70fa6 0x190417f82650932 0x17d40d782850c8a 0x162427680651062) (w 0x1960f983b10756 0xa2090c2530839 0x20a422683b30352 0x187a014c06514d2))) (q (q (w 0x8e011806d0a7e 0x194534882907ae 0x1f9a0f9c0290796 0x4a416a82d7027e) (w 0xa4142883103e6 0x29a441488130fa6 0xa14558402980ca 0xb540948831027f)) (q (w 0x4842fb853f0c42 0x20a4534802903d2 0x9fc4c8402980ca 0x1962fe85ff013e) (w 0x2be1e880af079d 0xee404f8109054d 0x99404880af04fe 0x194322864102da))))) (q (q (q (q (w 0x1960d483d7080a 0x4e2090c4ed05f5 0x48409c416d85f6 0xf5c032883112b2) (w 0xee408b809e80cb 0xc2090c3f504fe 0xec41d683ab0a66 0x20a2018c029105a)) (q (w 0x36c5ad406580ca 0xdac1b281c10392 0x3941a1830908d2 0x13b427280e58352) (w 0x7cc279882083e7 0x39613b80e483e7 0x996140827f079d 0xf3c1dc8391013d))) (q (q (w 0x1940d4826506c6 0x143c45187ba8613 0x2b44ff85b70fa6 0xee404f85750c8e) (w 0x20b41b183cf0006 0x1bf403281a904ca 0x1cfc12a88310e0e 0x13a4250801b0e12)) (q (w 0xa418485d71042 0xc2627880e48037 0xf3c4b883b9013d 0x9941b183430a12) (w 0x6e00d80650352 0x20c2032c1bb0da5 0xfd21b5c5d5050a 0x27721d6c42b0866)))) (q (q (q (w 0xeb404f827f1196 0x6a41a1850912e2 0x6ec263441d8036 0x18436984a70a5a) (w 0x20c407180d1013e 0x249c14283f904fe 0xeb4014882d07ae 0x7cc1b581a90686)) (q (w 0x18600d841d1052 0x6c14289591061 0xe441058364883b 0xd8c0d483cb05f6) (w 0x16dc0fc8256889b 0x244150809e83f3 0xcf40fc82c70532 0x6c5d6836506da))) (q (q (w 0xf32228c3630352 0xeb40b2809f04fe 0x6c02c835f0122 0x10cc2e9409f8352) (w 0xdbc10583ad886a 0x6c1638295013e 0xa5622883630352 0xa8404f820b06dd)) (q (w 0xa542db83850506 0x11441b181a90036 0x20c438a8254813f 0xe1414382a90fa6) (w 0xd8c04f82990b6e 0x13dc27488290f76 0x20b420e84e503e6 0xdac03088210052)))))))) (q (q (q (q (q (q (w 0x12c4621401b8036 0x18606d82bd187a 0x11b204fcc3d1885 0xc7441082ff09d2) (w 0x1e740bd82e50156 0x1d04364809f01c2 0x1843c283d712b2 0xa42ea8255105a)) (q (w 0x1fc03e837106e6 0x18615b837500f2 0x1eec27b83091009 0x1fc03e807900c2) (w 0x25641ba837306e2 0x1772030c5d5170a 0x20c4111882903e6 0x51a04fc01b00c2))) (q (q (w 0x45e1eb8117007e 0x45c17286871041 0xf5c00281210f3a 0x7cc04f85bb0bae) (w 0x20c411188290352 0x1e41d883ab00c2 0xdcc1b8807f00fa 0xa4416801b06ea)) (q (w 0x18627985da8037 0x27e11182011061 0x10a208bc0d70da5 0x20641db836b1436) (w 0x4862eb82fb0036 0x1844028a110879 0x1fc1b8837300fa 0x5c3c2837500f2)))) (q (q (q (w 0xa4329801b1032 0x27e090809f1052 0x1f4c3f384b50f41 0xb8c16d82e50a12) (w 0x20c432981290b0a 0x27c2078029105a 0x1e820a3c01b1032 0xb943e987e71862)) (q (w 0xa441682e305b6 0x206404f840f0f0a 0x14c10a41f38036 0x1e1414289750da6) (w 0x27c0a3840d081e 0x1e1426c801b1032 0x6c40c809f081e 0x57403282a480a7))) (q (q (w 0x1f9c3d082eb01aa 0x1cb430880c5088a 0x14dc13a85990e2e 0xa441683b10756) (w 0xa144ba82231052 0x51c206840f0f0a 0x7cc00d8819013e 0x9dc57c87ba80cb)) (q (w 0x1943e980530a1a 0xc417d8a1a80a7 0x103c3c2840d09e6 0x88c41482850242) (w 0x6c40c809f028e 0xc402988048063 0xdc403f807d00f2 0xdb2018c37506e6))))) (q (q (q (q (w 0x14e048803d071a 0x106c17d83d301e2 0x106c19c805280cb 0xfc1cc826300ca) (w 0x9dc029c2fb060e 0x1e60e08c3e80cb 0x6c40c80650851 0xedc1b1836480fb)) (q (w 0xd9203fc26905f6 0xf3a04fc2fb076e 0xb1c1db83cd0492 0xe7c1d085af0b72) (w 0xedc20140318062 0xbec1b640f185f6 0x6c0188b17076e 0xa141e7403180fa))) (q (q (w 0x1fc13480308243 0x13cc211403186c6 0x1f441080311052 0x23ac08b403195f2) (w 0x10a415b80f31826 0x206462d80310f76 0x31a03ec3b70036 0x20b4094858505ca)) (q (w 0x206400b87850052 0xa1441880310036 0x704468401b80fa 0xc600b877c8053) (w 0x25a03ec38d06cd 0x1fe00880130012 0x31e30985f90bee 0x1734063855511a5)))) (q (q (q (w 0x45e0b983cc818f 0x155438982f300e5 0x184c2fc85f70966 0x76c218412980da) (w 0x7ce00d867a828f 0x128a10ac01b0d61 0x6c45d42558036 0x60600d818084c7)) (q (w 0xd213ec01b04f9 0xd4403f401b8036 0x4a42fb85f90c26 0x1ecc16b8098806b) (w 0x7040e387b50f7e 0x1fec515802c8253 0xa0e04c801705aa 0xb5c51e89dd1075))) (q (q (w 0xa0c3f587d704da 0x17340948035038e 0x1fc063806d0bf6 0xd62fb85f90c26) (w 0x1102063cb7d0f11 0xc0c41f81810126 0x300c1358a7b15f2 0x183c39b86c915ca)) (q (w 0x17b4171826d0eba 0x4a641e87890572 0xae410f86790f11 0x1f5a0c0c21f0f12) (w 0x10ec0998129018e 0x1faa063c21f043a 0x31e10f80c70302 0x4a61758241100d)))))) (q (q (q (q (q (w 0x6ec39180730e5e 0xbac0ae8129054a 0x286441f412980e6 0xbec1c883251076) (w 0xf14137807304ee 0xc6c1548ac482bb 0x606111826704be 0x17820b6c3d702d9)) (q (w 0x1132120c4f10832 0x1b245d2425f84d2 0x87c30587b10e6e 0x96a135c5330876) (w 0x2b7c0ef820b0a4a 0x9ac25d841f0922 0x4e41e5825f10b6 0x20fc42883d705f6))) (q (q (w 0x103c20685bb0baa 0xbec12f813884d7 0x97e42d813987ae 0x97c4ac813911c1) (w 0x256212fc26b13be 0xa0e41f826b96ee 0x97c27884190bb9 0x97e20781e50506)) (q (w 0xa561ec83b910c5 0xb1e12f8af901c9 0x1cc1ee83cb0805 0xd8c1c8809f067e) (w 0x2be441d84e505f6 0xb1c41f8a1912b2 0x97e206840f04be 0x27c1aa83470ea1)))) (q (q (q (w 0xb1e13b83b7060e 0x97c100843f10b5 0xc2600b883e85e7 0x13dc4288363058d) (w 0x80412085e30bbe 0x1d42120c2f304be 0x3cc6098b190192 0x21a212fc2b91312)) (q (w 0x177412f82b9031e 0x9043ca840d01e6 0x97a163c85109ee 0xb1c2f1425f8766) (w 0x21a2163c85109ee 0x97c0c782b901e6 0x9043ca85dd04bf 0x1394278805285e7))) (q (q (w 0x9043ca82c705e6 0x13c40298b76858f 0x1ca179c1e509ca 0x1f5a1a3c6030c0a) (w 0xe621b5c2e30746 0xefc039436f8ad2 0xd40e78a8b034e 0xbcc120802c86e3)) (q (w 0x27741b18371107a 0x13e45bb883b007e 0x18a40f284e509e2 0xefc129807e85e7) (w 0x1814093804a86e3 0xdce17989588097 0x1e921bac3e70c45 0xc1c41b439185f2))))) (q (w 0x177446684f303b6 0xe7e50c87bf0baa 0x20ea1d5c9d3106d 0x49460043b1873e) (w 0x49625e814b02a2 0x12c0ab80330e45 0xce25e82ef100e 0x12e29e854b00e5))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1153061708514156646),(1,1153043564894748832),(2,17114505373),(4,128657491853445),(5,124826092160020613624643626),(6,132506789388390),(7,1080980470344876081),(8,128657491853459),(9,128657491853475),(10,1080952980809744496),(11,696345),(12,77078319114303449845792793),(13,8782540868045003018984230708543512),(14,77380624486789990195535975),(16,8560320691627177083032),(17,77380587593326035321135314),(20,92919806328876),(21,111230473590441878517252141),(22,116558434131992),(23,14765695133),(24,94568201232428),(25,8117522258369153572948),(26,16980599013),(27,89070240825369),(28,7464206541237527606616997555847184),(29,1148550407473356902),(30,95668116070537),(31,15369789542),(32,15772442726),(33,10268860518),(35,140200283406502),(36,131403183644839),(37,8892398122548403535956),(38,1148557009375502556),(41,127558718005350),(46,756688309946753156),(47,742796666782169733297973993489),(48,64878770167896),(50,15369183334),(51,64878099079256),(53,125908242702482),(54,16980598997),(55,122606016749714),(57,1053962173800874068),(58,959370087072301189),(59,8560320675682782093475),(60,1031425481080250515),(61,126035128849273409461657641),(62,972886384317702280),(63,1139539363216588927),(64,684616969194512408),(65,131407277744230),(67,1135039063399366701),(68,140203907735654),(69,131956697014375),(71,42041318304159240249712386381813268612),(72,11678236816),(74,140199075192969),(75,1139499775965560959),(76,116556756066364),(77,1148550409419563110),(79,127557309071462),(83,972878684850667668),(85,125908578640041),(86,12819243169),(87,1153043565163249809),(88,77380661420846273020133608),(89,9445881516151260422246),(90,72846414752968926645887181),(91,4686036006805437218861),(94,940942028866989159237881798692),(96,137449826304132),(97,70124486718683272657010846),(98,1711436585461309485),(99,995381834949140504),(101,101165808427144),(103,8117540287063797285021),(108,120960574496901),(111,1148520721665958035),(114,15369674854),(116,8855464092652247294036),(118,8892159402627806036121),(120,14899888230),(122,1085468676608786590),(128,139648782508177),(129,1058473471150235812),(130,9445881521099398430822),(131,139105066270805),(132,925799),(133,9445881515598283235431),(134,6789181034780322676872),(136,1777791),(139,1153042465383120929),(140,97318390276254),(141,2629913),(142,1135037413527871660),(143,85232590962505042110939163),(144,1153061707105108176),(145,11342610565),(146,4462655056206437877886798097711188),(148,567043339187973165586805137492),(149,125909316288644),(151,129757741392035),(154,1711436585126133820),(155,1896077572308312105),(156,16174981222),(157,139103590522982),(158,137454658732236),(159,140754603090155),(160,1286297),(161,860291444220715170),(163,130857253019750),(167,633902377843036785976972451942),(170,8449590678241492107427),(172,4612194980714644873257),(173,9335034382784434299020),(174,69219157588667539384860713),(175,9335110974768183787733),(180,9224353924940186362019),(182,14899912806),(186,11806425146920106434585),(188,1715955578251477033),(190,1058449279075852442),(191,15369314452),(192,96723474494146289807499324),(193,7748440082782437746711202043445350),(194,10805829789),(195,10805829785),(197,10805813401),(198,10805813393),(199,10805780625),(201,12685107228),(202,129207784587451),(204,8375812721243422630051),(207,124807321944227),(208,125359560679527),(211,77380587593334282597826662),(212,1777877),(215,17249067261),(216,55616971036922052972101768),(218,120960574455897),(223,1148557009375559900),(225,8449369985366539518054),(231,17249050865),(232,6778716201),(234,92919941062758),(236,96218610196582),(237,11342766182),(238,104465954103459),(239,11208515686),(240,11745419366),(241,8117540287062052511892),(243,378346903550689284),(244,16980353237),(245,14020088508101261893661),(247,14564368537),(249,1765436344710070278),(250,1085497817693896837),(251,131957435752551),(252,5192893617573409675001220320796774),(253,1277980),(256,1040472),(258,132502493888670),(261,128657491927237),(263,8634067138275356352716),(266,1769972933713297474),(267,1062975417483559014),(268,1135028615890567196),(269,6789163018732612821094),(270,16980353181),(271,14832803997),(272,846777896358060165),(273,17249067249),(275,13171538285659834589244),(276,4612140906731515674653),(278,92369245593703),(279,1071984269831225446),(283,6912933929),(287,1712333),(288,139646365671449),(290,1044959371652808806),(291,1071984269830963302),(292,122607426191521),(294,15495773989154035900461),(295,9408600672250828587155),(296,1031448570824523909),(297,16980353229),(298,32039965719555534158839836),(299,1071984267951915110),(301,1071980969417031782),(302,1080995317913337959),(303,17046904951),(305,262470491963644309505084358662),(306,9445818455309774659789),(308,16175145062),(309,1026937274548346964),(311,14832738461),(313,77380587633865029775368294),(315,15638241382),(317,15637749862),(318,277313379838514095941922979846),(319,14832804045),(320,16174948557),(321,1144039663906127956),(322,2089183),(324,17114587355),(326,128108473950310),(327,594281343343705720473332793508),(328,132506788896870),(329,15235047526),(330,125908779991253),(332,132507192090726),(336,14967070879),(339,140203773485158),(340,17114587295),(342,140203772993638),(353,131407277252710),(355,139646433468457),(376,17114325136),(377,954832947038027817),(381,1630310),(387,15369289830),(388,139652204838937),(391,137453047668838),(392,116009349562500),(395,9445881516149381136486),(400,9408884436961980653670),(402,1148547113166618726),(403,1148547663123529830),(404,130857454297190),(405,108312768168068),(406,109412279795844),(407,8560262116790984835204),(408,124805442584708),(412,1826975),(413,132507124392038),(419,1130520068394278996),(420,129757741351014),(421,140754468954238),(422,1135033010379792408),(423,1053968221517553861),(424,129757741686886),(426,14496718950),(427,1148550411500175462),(432,14967087265),(433,1974481),(436,1044949476048150661),(437,72846230195399014075760701),(439,127558516334694),(440,139103926198399),(441,116556756058153),(442,9445872513896585789468),(443,9445881521099397914726),(444,103365704229012),(445,120407396073604),(448,16979828889),(449,140202229801158),(450,132503030800542),(451,137453248987285),(453,1148557009375182950),(454,1712273),(455,11342741652),(456,1139527266641543196),(457,104464544612454),(458,4612235516959716245536),(460,130857454813286),(461,633902075796053851399440171111),(463,116556756295764),(465,132506520494182),(468,8892393614000101294220),(469,1026937271796768852),(470,15168430299),(471,16174948497),(472,131955623452756),(473,1777817),(474,14094114918),(475,217),(476,14832853205),(478,184723389906960),(479,16980353243),(482,14832853149),(483,75566313294067969905991782),(484,9445818464105129156753),(485,1827035),(486,1153042465383121056),(487,1153043565163249872),(488,1153043565163249824),(489,122060287426662),(490,999920078052524192),(498,127556637712486),(499,139103052660764),(500,137454323122278),(501,1148547110884655206),(502,9445881516151260446822),(503,1153060609606721724),(504,1153061708111528038),(515,1148555358832549990),(517,14899789971),(520,140200081997968),(522,1745049),(523,140754603163886),(524,17046626407),(527,1126020867618938982),(531,1139536614101221478),(543,7584022569),(545,1144016571276222566),(547,139103993217126),(549,1153054011597586608),(551,12617851043),(553,101166009729126),(554,1139543212245196902),(562,127558516785254),(565,1017906985281282150),(566,104465954054246),(568,12752068710),(570,127554691555430),(578,11342733431),(579,11342651494),(580,8892393618947433447526),(584,1022438076189417574),(594,9408924972660584398950),(597,101166412357734),(598,1148506975220301913),(600,959382731456061588),(605,990910679573217442),(607,8892159401528294408350),(612,14765695129),(620,15369183365),(624,1253524),(629,56631627546665),(693,38388006967746293205008432),(696,125905424138393),(706,125358553686040),(707,38387896287281848330453033),(741,15532708014095745040434),(791,14094316844858177667134),(795,9445872497403911159852),(798,1148555908185784470),(812,119988322832710093093519364),(826,1026915284316102803),(832,3481969),(834,8560230603689764896913),(841,16980598910),(842,3186971),(843,7919771749),(848,1085495068914647213),(849,3547437),(852,3449129),(853,3547433),(858,3383611),(859,3547451),(868,3547457),(875,1139532766214004890),(878,774708206148550700),(880,121506639339669),(885,309517654065484471737709207577),(888,1144003375592931454),(890,1441185969578811433),(892,1026909785281298532),(894,3416421),(895,3449189),(898,140754603065531),(904,1711437685778513980),(909,729666712316706840),(910,1134996176338190460),(913,954852191243370580),(914,65894279507321682803384404),(915,1144042962843959422),(918,3416445),(924,140200283406486),(932,1080989266169692265),(938,8449383495615464489004),(939,140200283291802),(941,137454725931218),(947,1085495068914720932),(961,8523677799),(972,103916398542876),(977,1053962173263609884),(980,8412476490067931922460),(990,1044953874564259973),(1002,1053962173263740972),(1010,138554572267605),(1027,89070979162196),(1029,1135035763589218428),(1033,1153060609002799277),(1037,69218567184781239748165772),(1073,1031445275444158674),(1075,132502762365081),(1076,101165875511440),(1078,1711436585125773371),(1085,37783433377474536360345636),(1086,3383655),(1090,843864),(1092,103366442459299),(1097,1441185969645789209),(1098,122060287942854),(1102,122060287942806),(1104,309519165960714326864380264496),(1107,3383679),(1108,117110606332051),(1110,3121521),(1112,209460992016416),(1114,1153061709319864508),(1115,9445872513898264363165),(1121,1044952224827121797),(1130,9445872513899338105005),(1131,103366442295443),(1133,103366442426531),(1134,309519166034501308108228821040),(1136,131956697014313),(1141,101166412488854),(1142,1044961022799683748),(1143,309521886228293921512698118192),(1144,1711436584052031547),(1145,1711437685778587693),(1149,1153061709319864540),(1153,140200081875097),(1157,109412682227752),(1158,103365704179860),(1159,139099832082580),(1163,72846340749790159054356616),(1171,15369732309),(1176,852071),(1190,77380661380308926557708457),(1191,1157564206683127892),(1192,860289793879400594),(1193,1711437685778645052),(1196,1040488),(1197,208915598770235),(1200,1878069772077072444),(1201,990910679573217485),(1202,7584129112),(1208,1085496718383685828),(1209,1139531116543770772),(1210,122060287451283),(1211,8449599696438547857613),(1219,14765695124),(1220,12349391001),(1221,1044961022799282309),(1223,128655344099495),(1225,104465954054307),(1227,9445818463005818880169),(1228,139102516609181),(1230,12752068758),(1233,12752191641),(1235,1441185969578680345),(1236,12349390995),(1240,12617883817),(1241,16979959977),(1244,9445818463007429730480),(1245,6913040472),(1247,117110606332057),(1249,1153061709118423103),(1257,8523751525),(1262,132506520928461),(1263,7919771689),(1265,1080989263283986477),(1267,972878685320454280),(1272,14020088511401206521916),(1274,137453047685283),(1275,1044956624082018502),(1277,14093884498194169839678),(1280,9298154428528259072029),(1284,12751937683),(1288,7584145496),(1291,7969822195093433688212),(1292,8523751465),(1296,77380661375799828164313257),(1299,12752191647),(1302,9224227824150619988131),(1307,140203706269883),(1310,4685981958108994822192),(1316,1153060609606779037),(1317,1153061709118161007),(1318,1441221703706583065),(1323,17114611931),(1324,140754603065563),(1325,1720444884228038715),(1326,1053962173263708200),(1327,14093884496544902398011),(1328,846777896626495621),(1330,14093884496544901898271),(1331,9335178527112722489501),(1337,141304223744112),(1339,139652204658772),(1341,1441221703706714153),(1345,1711437685778685997),(1349,9445872513900143747292),(1350,37783433336941040000933929),(1354,309521886228302930912586727472),(1358,1157550457016418404),(1368,1153061708514549982),(1371,4612172457768705720352),(1380,102816686645417),(1383,9445872508951536042110),(1386,1153060607526346940),(1387,13577312605488242532397),(1391,120960776315076),(1392,1026942225304035460),(1394,1441220604396437549),(1395,7221072671868414098366813877084258),(1400,633898146455040156584795308208),(1403,7919689769),(1404,843817),(1407,14899912902),(1410,125908376952995),(1414,8523669605),(1416,125906699354275),(1418,8560118005452542083217),(1419,1026937276964839561),(1420,7969822190145161576581),(1425,1085496718383685796),(1426,534845713647132756085561458728),(1427,140200082006185),(1431,11342651525),(1433,986392784616775837),(1435,1144007225158811774),(1436,76774648705282249220989054),(1437,1080981019430133872),(1438,959355791273533464),(1441,137454994415826),(1444,35893476559417857741561012497716887612),(1448,12349391007),(1452,1031443076219551892),(1458,9371977417675318304931),(1460,1711436585864364092),(1461,1153060609606656188),(1464,843877),(1466,7919673385),(1467,1026937274548166740),(1468,9408870918462288740436),(1469,1908854),(1471,139100771655844),(1473,7919689829),(1474,1777782),(1477,954866486438207572),(1481,125906632155284),(1483,1153060609606910139),(1484,12617719956),(1485,11007107220),(1487,14295728281),(1492,1441214007326769193),(1495,137454323122339),(1500,16779067605),(1503,9372085528807870210174),(1521,1053967671761666148),(1523,1053962173263577112),(1524,175934678728736),(1527,10920981424784978264100),(1537,1441184869127626784),(1541,954856040809250900),(1545,118759605084308),(1546,139100771778724),(1547,8892362086604223414470),(1550,125905155538984),(1551,684609272814551064),(1552,90719507546152),(1553,4685981958108994822185),(1554,14295572633),(1556,623994626140784118389166858396),(1557,6789122479188201341017),(1558,1441185968639254557),(1562,76473450488741795987030100),(1567,101166076862611),(1570,1031427681110139013),(1571,9335178522163913654445),(1574,761199056936648728),(1575,12617851028),(1578,66800715545551981398753420),(1579,1080956830375624816),(1581,14899937427),(1582,76473782453573927482794147),(1583,138550881255464),(1588,1441185968639156241),(1590,1031427130616160340),(1594,11678179472),(1602,1253439),(1605,131956697120809),(1606,1556633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478410 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaa431f83850b6d 0xaec04a82068297 0x5461428644812b 0x1ca0abc50f0895) (w 0x190455883c90bfe 0x1ca103c64705e2 0x1ca1e4c5530a82 0x14fc2d8441d9562)) (q (w 0xebc04880730aee 0xd8c1b644238502 0xbcc2c8827c8853 0x1774532809d0496) (w 0x1b24316831d0636 0x1d743958737114e 0x47a13ec5e70baa 0x1a5416282c102a6))) (q (q (w 0x112412a86f30a2e 0x47e1cb87410d6e 0x299428a824b04c5 0xc6c04e811f0c5a) (w 0x17543ae87fd063a 0x95204ec3970bce 0x1b04453862d0a2a 0x254c3078397013a)) (q (w 0x179c2ea87fd04fa 0x47e2a78c34813b 0xa04453862f079d 0x29342ef86c1081a) (w 0xd42fb858500e6 0xbb43f5861f060a 0x175441e811f0c4e 0x92e01a8a8a82a7)))) (q (q (q (w 0x20f42fc85e502a5 0x17e408f86270722 0x187c41e4153907a 0xf2c1e7415382a6) (w 0x98e206836304ab 0x20f40a9811f0402 0x2e4c05c806e82a7 0x151c039428198da)) (q (w 0xb1641e862116d6 0x1b8405c80330259 0x20f42fd82c4825b 0xde413542c585d2) (w 0x4b4140883f05d2 0x4b6142816b086e 0x20f4162842b0c6d 0x5ae17482bf044a))) (q (q (w 0x206a140c5d513f5 0x1b2418e42c5838e 0xa1441f82810e82 0x1e94172817308e6) (w 0x5ae0b583610066 0x28c4d882c504d5 0x84441f80910492 0xb3c1658601068e)) (q (w 0xba40b2816b05fe 0xdcc3df40a3825a 0xe9c62a41659362 0x1cc08c823f079a) (w 0x177c20683cb0672 0x175405182e902fa 0x4b41b987bf037a 0x1912051c285107e))))) (q (q (q (q (w 0x28e30080a3061a 0x28c41f82e902c9 0x4b617288928147 0x188a0b2c4ed12b1) (w 0xf3a0b5c5f9077e 0xc1404e417d876e 0x28c3f5822505b6 0x1614182812c813b)) (q (w 0xb7c4a987370d92 0x27605187eb013a 0x17fc09682891385 0x139449882908423) (w 0xa1c1088789012a 0x2962108c3c9037a 0x1efc11fcaf90112 0x183439b86c90422))) (q (q (w 0x109404e883f0bda 0x28c3f582df0792 0x201c5b8803a8423 0xbd411f87bf06f2) (w 0x27441f82110f4a 0xee1e48425106e 0x2761be83890ab9 0x1cc28d85fd082d)) (q (w 0x84601d8609013a 0xa140ef825d0c81 0x32406b863d0e46 0x304c0798c8d04c2) (w 0x8fe20682b91312 0x20ec4b2840d0241 0x20dc10883a5073a 0x274c41f42118076)))) (q (q (q (w 0x20ec41b82110493 0x17fc525403b8076 0x2ea441f8a9505fe 0x1cdc3648a1904f2) (w 0x8462f682db0c1a 0x1394108850d0f7d 0x7fc08481da84bb 0x20ec15b89b10472)) (q (w 0x84211cc1c70a9a 0x97411c87bf09f2 0x15642a2883b00e6 0x28c3f5803b0a9a) (w 0x12e424f85d28077 0x151c0b580728473 0xec41e82f70ab6 0x5ae12980728077))) (q (q (w 0x188431385f70bf2 0x9ae17b803b04bb 0x12cc5bb82871371 0x20dc19f86a08503) (w 0x2240c042818502 0x1cdc2ea86c9107e 0xb6c57c860d0bba 0x20ec2f682870f7e)) (q (w 0xa4404482828303 0x16d427289310746 0x20ec01d81810b72 0x28c3f5826b107a) (w 0x60427282808303 0x60601d883b0782 0x1efc41b81bd042d 0xa0627c84f309da)))))) (q (q (q (q (q (w 0x76c5a8827b0185 0x1e22162c1bd056e 0xdcc0ba883f047e 0xb1211fc5890bc6) (w 0xdfc11f87bf0212 0x1cdc364803b0502 0x17b40c082df0c1a 0x28c3f5826b107a)) (q (w 0x10341378120847f 0xa044ac883f0bc6 0x8fc3d2803b0302 0x9e416287be8243) (w 0x17b416d810911de 0x9ac41e80a30fd6 0xeec01d81810502 0xa1410341218242))) (q (q (w 0x2be41b9883f0112 0x55e14381568303 0x81e16d830504f9 0x6043df803b02ad) (w 0xbfc1f8807282af 0x20fc3df8ba90422 0xa040848207058a 0x1cdc36481571076)) (q (w 0x17b409082db0c1a 0x1fac112826b107a 0x22d201dc03b0146 0xa1c4cb40a385ee) (w 0x48457b87be8243 0x20ec2eb803b0a5a 0x42441d83630212 0xa4414381fe8243)))) (q (q (q (w 0x55e0de82b703b6 0xfb20c0c1c70691 0x81e0f2828306c6 0x3a410381570f7d) (w 0x48401d852d0302 0x17fc2fe80728243 0x22413480b30162 0x20f417b825c8167)) (q (w 0xee01d852d0242 0xaf414e824f1815 0xbfc37a412181aa 0x1efc09b86c5191a) (w 0x105a090c7a50242 0x20f441f86930ad2 0x1a04062895915ae 0xc8c36186c70e5a))) (q (q (w 0x55e16b84f302f6 0x4dc3628c851859 0x55c3c48b8b0f7e 0x81e41b803b0fae) (w 0x3ec0908585107d 0xd2c1ba4121906e 0x4dc3df80190423 0x1f5c4e9883f0d8a)) (q (w 0x175c238423f8076 0x13cc09b85dd0f7e 0x314108883c849f 0xc6c17f824f0e62) (w 0x4843c489d3047e 0x1f5c00782d7040e 0x48641b883b0076 0x1f5c0ab83910031))))) (q (q (q (q (w 0x279a0abc7bf0076 0x1542438a11081a 0x1e2415e82f1031e 0x3c4e9883f02ae) (w 0x48441d88370076 0x42423841218f7e 0x48609087bf1076 0x20f42b4834b0c85)) (q (w 0x1bd4062859705fe 0x20fc36287310e32 0x48413889d3026e 0x13cc01d87d70a6a) (w 0x1ba062c83b106e 0x28840fb87570176 0x15ac41f87050e72 0x48615b883b08e2))) (q (q (w 0x48418683b1107d 0x20f400781590f7e 0x1f5c16a82ed05d6 0x1fac41d88370076) (w 0x42c2384121818a 0x20dc2798a77061a 0x20ec09080c50fd6 0x15a438282488217)) (q (w 0x1efc09b87190b2e 0x1f5c29a800f0216 0x20ec41b84f30076 0x21b2062c0c50fd6) (w 0xa14001410b85ba 0x20fc06283630766 0x2532090c0fb0b0a 0xbc432141578a1e)))) (q (q (q (w 0x1efc114883d0696 0x2443d2857d02ae 0x5cc0c3818f0316 0xd8c2c2883f0242) (w 0x31441b803b0fae 0x2dc441b412181f6 0x76145801c82af 0x56629c82e3156d)) (q (w 0x56441e83bf02d5 0xf3c55881730876 0xd8c1db82850006 0x5ae129841c82b3) (w 0x414144811f0165 0x3141b9883f0696 0x108a059c83d02ae 0xddc144814b070a))) (q (q (w 0xa442fa838b020a 0xa640ed8246823f 0xa440a983710082 0x20f43df811f107e) (w 0x2ce05980c502ae 0xf3a08fc2850209 0x15a44fb862b08e6 0x27c1b681f9162e)) (q (w 0x8041b1840d05f6 0x1cac2728b77114e 0x175447985e70bba 0x79400c414b906e) (w 0x1efc13681588033 0x20fc09087890032 0x55c05986090296 0xec3eb8837018a))))))) (q (q (q (q (q (q (w 0x2cc2c48b788167 0x3141b9883e818b 0x10b40c140c58f7e 0x229c100840d04c6) (w 0xfc1b589530e56 0x12c29685e70baa 0x115441e81c1042e 0x20fa090c0b3018a)) (q (w 0x115401d81210032 0x412062c0b3018a 0x75439141218512 0xaf4128821b187e) (w 0x20fa0a5c03f0382 0x1efc2c4837316f2 0x2cc06287890296 0x30fc0e98722818b))) (q (q (w 0x70415e8571165e 0x5840b1899c82a7 0xf1421580030322 0x10340a9826306c6) (w 0x18a400e804b0402 0x2cc0628af90f7e 0x12e01a8b96803b 0x70459183630735)) (q (w 0x1e0c06241538f7e 0x55c278815282af 0x2cc2848629018a 0xa140b5401d803a) (w 0x2dea026c04d077e 0x1e220a9c0c50bae 0x104414580950032 0x1efc0e082b7164e)))) (q (q (q (w 0x314059803b15f2 0x1340a9801d107e 0x76059801d107e 0x13601f82770731) (w 0x13e413885970ad2 0x1c5c3968134812b 0xec3eb82e7012a 0x7441d84f90166)) (q (w 0x295c1928072812b 0x256441f80c585f6 0x53c1a4413589f2 0x53e01a85430c42) (w 0x20ec13b803f0269 0x25441e813b003a 0x1faa04ac0b30f4a 0xec3eb804b14f6))) (q (q (w 0x734183404b8166 0x12c36286a903da 0xefc039814f107e 0x20f40d280350c3e) (w 0x14b429b83510692 0x1f5c13880b3012a 0x7441d84f90076 0x13141d080c48097)) (q (w 0x70410b803f04ee 0x256059804b0f7e 0x3162b1851b028d 0x18b409ac569028d) (w 0x1fac45385ef060a 0x188c19182ed0d82 0x3c1b882e102f6 0x175406280350a86))))) (q (q (q (q (w 0x1e241d08095107e 0x7040a58217098a 0x1f5c13b804b0f7e 0x2cc01f801d0076) (w 0xf9c524404b8f4a 0x1aa04ac133006a 0xae42e982a307be 0x2a52035c0d5007e)) (q (w 0x1efc4ef85bb06de 0x1e24007801905c6 0x1f5c29b803f00d6 0x20f400e883b0076) (w 0x2cc13b804b012a 0x4ee0c6809080d7 0xd6c1ac82a9079a 0x158c28d83250c82))) (q (q (w 0xc8410b84c50742 0x1ac27c87bf0382 0x7441d803b04ee 0x2cc0258095007e) (w 0x13141d080c480d7 0x13e43df81c1042e 0x31641d803f09ca 0x2da026c04d0165)) (q (w 0x20ec3eb804d0ad2 0x12c04a883d018a 0x20fc01d80b3003a 0x4d43df404d80d6) (w 0x314007815d152a 0x4a43f585ed05ba 0x1f5c29b826f078a 0x45a035c83d1076)))) (q (q (q (w 0x1efc2f18c03081a 0xeec39b86c9028e 0x2a54477860d0ad2 0x1f5c29b800f05c6) (w 0x1794062883d1076 0x12c04a806b009a 0x42401d80b3003a 0x69a01dc01d1076)) (q (w 0x9cc1df872706c6 0x361a58acf001a 0x2142025c1e90c3d 0x3627884f7001a) (w 0x245a026c2bd00f1 0x404434406b83b2 0xaf403cc0cb01e6 0x1634573409580b6))) (q (q (w 0x2ce460a40b78776 0x87c3d840c585da 0x2cdc03a86f08197 0x2c8a03ac8a911b6) (w 0x258434b41018382 0xc7442d86c30a66 0x264c5a882ff01ea 0x5ec15b807505aa)) (q (w 0xdc0e980e10f62 0x20fc1c780e301a2 0x3d604a8795002e 0xdc07a8b6510a1) (w 0x1d41c780e301a2 0x2543ca8017107e 0x2dc425540f5856e 0x7044288b37056e)))))) (q (q (q (q (q (w 0x26a401b40f581ea 0x2543ca82b70246 0x45c3498386822f 0x2174062844303b6) (w 0x5c41f82b701ea 0x2e0a062c0950f2a 0xda062c0c50832 0x5fc07180d116ca)) (q (w 0x20fc03a80c510a2 0x2543ca82b7002e 0x4640e1828e80eb 0x2d441ed8259070a) (w 0xfa40a3828d078e 0x1434476409583b6 0x16c2108114818b 0x45e1d98a1681eb))) (q (q (w 0x4a61ed83450621 0x52e0a880af05e1 0xf8408380350b09 0xf6c1884107802e) (w 0x63c0c38090829f 0x54e0d4838282a3 0x55e02d83b30225 0x74c03b8b510709)) (q (w 0x6cc10140778576 0x17f44c7415983a6 0x5760fb8649146e 0x14cc2f68227096d) (w 0x5720b0c4e70942 0xc3416682cf00de 0x63c089406f8c02 0x55a02ac0550227)))) (q (q (q (w 0xaec1d9805510d2 0xecc214405581e6 0x214434415780b6 0x57420d810e82bb) (w 0x57615c80ef0192 0x20ec4a785091851 0xec3df85ef0b0e 0xa7c16a80990fd6)) (q (w 0x36c0ef81970b0a 0x2c64087831101aa 0x2d440ae80fb0766 0xc2c17f808510d2) (w 0x43e07782b90562 0x2c641888af903bd 0x21a408787cb0836 0x240c077808516a2))) (q (q (w 0x1012087c15d0572 0x43c0b880ef0766 0xae405340ef991a 0x1e4130803c814f) (w 0x1e615c8c8d1312 0x984048803d0225 0x3bc03c403d8556 0x13c425288e080f3)) (q (w 0x143c0ab410f89ca 0x55e0d4841e8227 0x21720aec1670871 0x5ae50c8167858e) (w 0xc3c0ce840107d5 0xa9c19386410286 0x50e30e85f707e2 0x5c645480e30db9))))) (q (q (q (q (w 0x6520c1cb710fb5 0xc3c25d40418082 0x3bc01e418783d2 0xae402a89a31312) (w 0xc6018818d8766 0x1f8201ec3b30079 0x2be417d41958482 0x6a41eb82850806)) (q (w 0x10543be87b3032a 0x313a0cac0310fae 0x5c615b88db02e2 0x6cc10f81a9019d) (w 0xbf4070838f0962 0x1f5c0ca8171056e 0x60c02040cf8062 0xfdc1fc83b90416))) (q (q (w 0x6a405582b70962 0x2d4410287de8083 0x11c3f185d50d2e 0x34414d803703a6) (w 0x2ac3ed804101c6 0xadc0b880cf0352 0x1f5c20a877d032a 0x2e0c20f40418062)) (q (w 0x1b40d480ab0fb6 0xbfc4c940ab83d2 0x31625480c4819f 0x2aa0b8c27b08e9) (w 0x38c0688037090a 0x175c25540ab8efa 0x19c0f481b48307 0xa461081830956)))) (q (q (q (w 0x79415b80ab071e 0x129c284815e8053 0x118c21f87d50fbe 0x25cc1fc83fb081a) (w 0x34415186750686 0x1d52033c7b307b6 0x9a423240ab8376 0x1f6c27b85e082bf)) (q (w 0xa43d980670156 0x27d425d40ab8fae 0x10340f4806d07ae 0x1b5a055c7d70156) (w 0x67c0cc89510796 0x7a403683d70ba6 0x13c42f04183881a 0x82c56f41958526))) (q (q (w 0x174c2fb85f90c32 0x60c1eb8413032a 0xa8c60a80e3006e 0x266403380ab053e) (w 0x1f5c01487b30efa 0x77c149815e80cf 0x10fc3ef82370157 0x105402080290f66)) (q (w 0x1582014c0310fae 0x12bc3118625039e 0xcf41fb85d3052e 0x1b44938adf07ae) (w 0x19c014840d03d2 0xc43eb84150082 0x7a41eb84ba8053 0x1f5c02080290352)))))))) (q (q (q (q (q (q (q (w 0x4a41fe40298062 0x19e0f481a90976 0x17d41eb8413030d 0xa42ea85d70fc6) (w 0xa601887d70082 0x2b7a018c223062d 0x5c2c240418352 0x36c15e80f48253)) (q (w 0x57e0d4829481eb 0xfea09fc223027d 0x173c2fb85f90416 0x4ee0c2813a8307) (w 0x61601a821d14cd 0x42a058c0890161 0xbb41f7410b8a72 0x65617882ae830f))) (q (q (w 0x6bc44a8359079d 0x6660f48adf050a 0x8e1b182550045 0x6761b18223079d) (w 0x1e8a0cfc5370b2d 0x8620dac80b043a 0x1baa0dac1b504a6 0x22b40cf41bb85ce)) (q (w 0x23520cfc4f903d6 0xa4c19841c3806a 0x76600b878c83ab 0x4c00480110659) (w 0x6e60dc802883db 0x2dda0c0c1810051 0x153401441f78252 0x80e17b802883f3)))) (q (q (q (w 0x236a103cb0d0101 0xfe459e82b716ca 0x81c3c6834307ae 0xb6206802d0c52) (w 0xb43bd84f112b1 0x204c014402d8102 0xb601682008103 0x26c3c684f70ef5)) (q (w 0x17543ca85d706ae 0x1e4204dc5d705f6 0x26e2eb809b183e 0x26a458a83690e35) (w 0x5c413d81950d0a 0x65617d82b703b6 0x3dc205863f0569 0x100c206843e81ef))) (q (q (w 0x84617d863f040f 0x2f9a078c5d701e1 0x3c424183ff0f7a 0x1c6c10882b518ea) (w 0x95c2e882ad01ee 0x1dec17d83eb048a 0x175c2ea8795032a 0xd041db836681ef)) (q (w 0x295c5f382118786 0x85e15a8c75009e 0x13c2eb82fb0421 0x84452b8be68423) (w 0x20c156821705e2 0x17543ca82fb07d6 0x81a041c0f70bae 0xbc41088be70906))))) (q (q (q (q (w 0x1e541f581950ef6 0x20c12d85d10baa 0x192207bc5d705f6 0x96c2e680f7050a) (w 0x1e542eb82fb0106 0xedc1aa40838baa 0x20c38d40f78bae 0x4dc126408381ee)) (q (w 0xbec03e82f081ef 0xe4c03e8c74826f 0x77c12d82ad026e 0x17543ca85d705f6) (w 0x18945dc8ae0826f 0x1e4c29685f505ee 0x1e3419988dd096e 0x84616d89f0840f))) (q (q (w 0x8443c98a5702b5 0x4dc02e80a10152 0x16f437e872d040e 0x68c109877f04f2) (w 0x1e3407b8029036e 0x96c2b483e504ee 0x1c6c17d81df03aa 0x1e540ca877b06aa)) (q (w 0x17604d85d70baa 0xbdc3128bb9011d 0x14cc3c985f5121e 0x1c6c0db81d50a5a) (w 0x165c02e8716811f 0x1e3407b8029011e 0x96c13b856904f2 0x1c6c0ea83e503be)))) (q (q (q (w 0x1dec17d809b06aa 0x175c2ea8795032a 0xa14078405d876e 0x23e2ea87950b9e) (w 0x26e0e482771315 0x2862ea82850f29 0x13c1c682c306d9 0xf4c1558c750c92)) (q (w 0x2840f082fb076e 0x20c2ea8795011e 0x1e2eb805d000e 0xe62027c1c70051) (w 0x1e4402ec08904d2 0x175c2ea8795000e 0x23e111811e8107 0x1e542eb80830b9a))) (q (q (w 0x20e00387910baa 0x28611182850c8d 0x2a61df825317cd 0x3c60ed827b1629) (w 0x190207bc13f0151 0xa242fa81cf0b46 0x47e2a7853f17ce 0xa2408f81cf02f9)) (q (w 0x6fc2a7853f17ce 0xb43ca40f781ee 0x1e5207bc0f7023f 0x47a09bc02d0296) (w 0x2a4311411f835e 0x1e5405182f70a8e 0x28e08f802d0696 0x188c054851b082d)))))) (q (q (q (q (q (w 0xb41a587950c42 0xedc09b414b823e 0x47c0a5834b0c3a 0x4de0168795050a) (w 0x187c05481090285 0xb41a58795026e 0x1e44051811f0296 0xf5c01140a381ee)) (q (w 0x311438e402383d2 0x3de0aa80288153 0x4de1df82890339 0x16e20a1c5490095) (w 0xcba0a5c3630a12 0x16c13d81711186 0xa20aac04305f6 0x70c014415b847a))) (q (q (w 0x6564548c5682fb 0x5646d88d70029 0x78a0cac195053d 0x62c08b41c3843e) (w 0x20ea08bc2bd01aa 0x45c3c88017000a 0xadc0ca883a838f 0x78600b883a8393)) (q (w 0x20ec0708b850385 0x71c42d85d5002e 0x45e08b8791056e 0x446258811107ed) (w 0x314045c08b0bb9 0x44459d829b0886 0x2ebc59d40c58c52 0x102088c3d702fe)))) (q (q (q (w 0x147408885610742 0x17d447d83d70ba6 0x4460f4885b14e6 0x7a408885d50189) (w 0x22a062c11705fa 0x12a40ea808b8bae 0x1b042e0800a8223 0x33c16c89a70bba)) (q (w 0x82411981ff09ca 0x2cec0e981110346 0x17b41c780e301a2 0x31417b81bd10b2) (w 0x1eb43f98c250f22 0x1543c8400b822e 0x2c41d8017018b 0x88400a400b856e))) (q (q (w 0x5c0e44015857a 0x2e00580150f22 0x5c41d82ed0329 0x20ea067c2b70016) (w 0x5fa088c017160a 0x5c41d81111676 0xbb400a408b8116 0x22c06240158016)) (q (w 0x22c21081548117 0x446186846c818b 0x31441d809910b6 0x22c08b87ad05ca) (w 0x5442c800b057a 0x540678790802b 0x179c4f18394818b 0xb2442d8029012a))))) (q (q (q (q (w 0x444564819505fe 0xb9441d82b708da 0x45c3d6801702f6 0x543c8808b0016) (w 0xf2005c0c510b2 0xae4646898901de 0x560f087910016 0xa201ec2f50051)) (q (w 0x6f4014408b85de 0x3160e28028812b 0xa2067c1b70051 0x8ec014411185d2) (w 0x5562a88028822f 0xa20bfc22505f9 0x156401441958486 0x1c611280708347))) (q (q (w 0xa20dbc2250395 0x8942b241bd8426 0x71611a80288387 0xa2034c0690051) (w 0x1c9401441c7921e 0x72e51680288393 0xa20d8c1b10051 0x219c01441d59366)) (q (w 0x126112804883c3 0xa2081c1030051 0x26c401440c38186 0x7fe1bc802883c7) (w 0xa2103c90d0051 0x434014421198ba 0x84e1128674821b 0xa208ec2250239)))) (q (q (q (w 0x46401442179112 0x3e112800e8233 0xa20b4c1690051 0x89400c421994c2) (w 0x49609280288033 0xa210dcc470051 0x61401440338066 0x6161098c3e8053)) (q (w 0x1c6a062c0c5029d 0x53e0088009006e 0x31610380c50549 0x81e1ec83f30421) (w 0x53a0ecc1d9106d 0x2c3e3414f8026 0x1e4c00b883c8423 0x8761718c028427))) (q (q (w 0x886184821f005d 0x89603a82410f95 0x73c1a5820307dd 0x896184822510ba) (w 0x7cc031820d0429 0x8c411583030602 0x1b24351831900be 0x1c0c11c405f84da)) (q (w 0x1c9c21283d900be 0x153c29f82d5035a 0xfbc3fb88510a5a 0x61c00681430096) (w 0x20543ba81cf0696 0x1ec418480750f96 0x2172006c2250442 0x1d43e5800d0482))))))) (q (q (q (q (q (q (w 0x5ec065883e801b 0x6e407b405f802e 0x20fc01787b080c7 0x3400b817b00be) (w 0x204231807e801b 0x18842fb85f90696 0x2ca017c1550406 0x18840be802f020e)) (q (w 0x1ea017c1550406 0xdc59e405f85c6 0xde06d80d101c6 0x66203dc5cf040d) (w 0x6a462d407f8352 0x2ce16f88f08103 0x13a427980890421 0x103c12f80068197))) (q (q (w 0x1e27b85e30bba 0x107c1eb8447177d 0x178c0b5840d0d26 0x13dc0038b71107e) (w 0x1e603a8078800f 0x1e54006800710b5 0x214403a87cb00f2 0x20fc0f48926800f)) (q (w 0x1e43ca8007002e 0x1e03a87cb02ce 0x7ea006c21f03f5 0xa2409e40758316) (w 0x2c408281a70a9e 0xf84094800706c6 0x153c1d6820e80f3 0x12c24883cf034e)))) (q (q (q (w 0x740f483630352 0x294038404b80f2 0xea41fd85b9004e 0x82c2a784630782) (w 0x41c2fc801d14ba 0xbc02585cf0bee 0x119c0c188b6804f 0x28c00b801d01c2)) (q (w 0x7601382f90702 0xc2013c121000d 0x73c00e402f86c6 0x84427484e50966) (w 0x4e40fb401d89e6 0x13a427982110966 0x2b9417f80a08063 0x42c39b86c90f92))) (q (q (w 0x32c01787b504ce 0xc400382230002 0x13a4108801d0f92 0x6343bd400189e6) (w 0x5040fd401d802e 0x1efc00281fa805f 0x87c1fb4005803a 0x140038201081a)) (q (w 0x743df80e107ae 0x4e4108400583f6 0x2d643e1869709d2 0x743df85dd07ae) (w 0xd0c0af80628063 0x8445c181388097 0xdc02587c30d2e 0x103400e87bf0062))))) (q (q (q (q (w 0x14099860902fe 0x242c0a94031857e 0xc42ea804b800e 0x107a018c01d0f7e) (w 0x18e2ea85d70d26 0x218c3e180010bb9 0x7a4031820307ae 0x103401887c900c7)) (q (w 0x177a018c01d0f7e 0x743df81531216 0x1c618280070062 0x12ec2488c2108d5) (w 0xf5c0d482850102 0x175c00382c10412 0x177c100843b0b82 0x1b0c35a872d0166))) (q (q (w 0x743df82d50d82 0x14099817f0062 0x1c43e485ed057e 0xae45928b9a8063) (w 0x1dec0b980db03de 0x1c4018812d063a 0x1efc16a87c902fe 0xafc0028133003a)) (q (w 0x740d487be800b 0x743df800500c6 0x25c413f8a5c800b 0x57c0848211124e) (w 0x43e180e50686 0x1772018c7bf09ca 0x1efc01889590096 0x143da8111003a)))) (q (q (q (w 0x7607081fa800b 0xc60e7807f0075 0xc400b83b30145 0x18e2fa808e8063) (w 0xc409f813717c5 0x12b2038c54f0a92 0xefc00980090022 0xc409f8285033a)) (q (w 0xcb408940798a9e 0x24008814f14ba 0x13ac09f81370026 0x1e4038854f0062) (w 0xc409b406380c6 0xc44018840280e3 0x240098011065a 0xc6142813f00e2))) (q (q (w 0x6fa038c0170f7d 0xc6031803104a6 0xea031c129106d 0x73c01880070252) (w 0x1e40d4802280f3 0x26401d4023839e 0xc4003824b03d2 0x73c01a862105aa)) (q (w 0x25da011c0230a92 0x7d4244403184fe 0x10c1da831107ba 0x1f941a682fb0156) (w 0x13c41798099002e 0xbec1da80208087 0x13940f2804307ae 0x2132010c00709e2)))))) (q (q (q (q (q (w 0x8403180438272 0x1c27884f909ee 0x1e6011884c8043 0xbcc00b80530145) (w 0x13c427c84e5084e 0x13e427b802100f2 0x3ac37c4021800e 0x15c0c7811480a7)) (q (w 0x3141fb40578766 0x1fe142800680f3 0x2063f5808b0249 0xc2045c13900e1) (w 0x25c40f680b50ba2 0xd0c1b18509182e 0x1a018c15f0352 0x842ee408f8446))) (q (q (w 0x4d2050c5d50c52 0x17bc2ea862d14b6 0x29601d894f060a 0xc6c0fd82750051) (w 0x2943a086c9149a 0xeac01d894f060a 0xec4a780a10f7e 0x186c0974029907a)) (q (w 0x13426c8b8b012e 0x161401d811f0f7e 0x25d42298096814b 0x103415c84d901e6) (w 0x11cc2c2803b023e 0xc6c36088a714be 0x29421f82791846 0x20f42ea894f0052)))) (q (q (q (w 0xa601d83050bde 0x20f405081d50f7d 0x2dfa014c02905ae 0x5204bc8370382) (w 0x274c00a40a58046 0x1fac04b883d0046 0x20f405087bf0052 0x13403b87228053)) (q (w 0x139401087bf09b2 0xe7c00a862912b2 0x31d4202404d805a 0x1cc15083b707ba) (w 0x8143b3808d010a 0x194c28581010382 0xa430486290076 0x1dc12087be80ef))) (q (q (w 0x136014804d0c52 0xdb401283550e45 0x103404f82fb02e2 0x13945bb85df06c6) (w 0x194c2ea85dd16e2 0x18a402688370076 0x23c012c0290c12 0xc3400340298076)) (q (w 0xca03bc025009b 0x1bc023403384de 0x7fc15b84710172 0x11e0888601059e) (w 0x1774361872d13e1 0xb9402387bf02ea 0x13cc012800703f6 0xcc0e44047802a))))) (q (q (q (q (w 0x1dc16680471666 0x9400386010222 0x167413c87be8067 0x24c03e81e700b2) (w 0x100c2e7840718ea 0xa141e9801f0666 0x1a0425c84b705f6 0x1ccc2de840d0dfe)) (q (w 0x1a5c08489650e62 0x13cc01987eb12b6 0x1c014801501d2 0xea00fc837004a) (w 0x940038033835e 0x7e00f883d008f 0x7c037c0550f11 0x2165a8811880ef))) (q (q (w 0x1c8a046c17912b5 0xc3406f81cb0432 0x2343f586010222 0x20f407482e50572) (w 0x7c3c48025000e 0xa400a80770f7e 0xce01280070066 0x31c04082db0119)) (q (w 0x20f407480d50316 0x5401981fb008e 0x1e2403b87bf0052 0x6bc41e401f803e) (w 0x16ec2de8a8d0076 0x13cc012800713be 0x1ba019c01f106e 0x11c01280070032)))) (q (q (q (w 0x6600f80330f7e 0x6600c80290029 0x1aac0a38bef0f7d 0x256c00781a50e6e) (w 0x14b40d184c5039a 0x9dc1a8833f048e 0x1fac01f8223002a 0x20f42fe85ff00e6)) (q (w 0xec31a8019006a 0x3e01280070c02 0x1c8a00fc05d000d 0x174c1ef830703be) (w 0x6401f809b001e 0x3c0848014801f 0x94003803b0446 0x660d78006801f))) (q (q (w 0x22c2012c4630435 0x1012014ca8304ea 0x7ea019c0f90672 0x26400740478276) (w 0x1be094800e80bb 0x48a039c00b0e91 0xa44035407781c6 0x86087802080d7)) (q (w 0x582040c2b702b1 0x13dc000408d85b6 0x25e138819e8003 0x227204cc58f016d) (w 0x1804003409b8826 0x2862fe8006813f 0x1a055c5ff000d 0x15d400340898112))))))))) (q (q (q (q (q (q (q (w 0x2d62be80068163 0x1a05bc315000d 0x191c00340b98626 0x31e3228006818b) (w 0x1a065c641000d 0x49c0fd40078c92 0x35606a81fa81a3 0x7ea066c0cd03f5)) (q (w 0x6240fd40df85f2 0x37606e81fa81c3 0x7ea069c0d303f5 0x1a40fd40e3828a) (w 0x3a61e281fa80d3 0x7ea079c26f03f5 0x5340fd403d807a 0x3e60a481fa81ef))) (q (q (w 0x5fa080c1330321 0x34c08a41058266 0x2e40ee405180a2 0x27c026800681a7) (w 0x5a406882d0820f 0x3da068c799037a 0x1fc04d40f780d2 0x43e0b7815c8137)) (q (w 0x2ac05081ed045d 0x8b41bd41138b9a 0x47401384d9175e 0x9e011842f085a) (w 0x45605580a117c5 0x252065c07f0195 0x22208ec1c10386 0x5c03780831706)))) (q (q (q (w 0x53c1dc803b03b2 0x47e28d85a1074a 0x4862068af10005 0x2d40448151110a) (w 0x16942d0859f00de 0x48e0fc811f0b46 0x36c4df81171735 0x45e0fc811f0246)) (q (w 0x146c011811d01d9 0xb8402e40ed8b4a 0x1684500802707c2 0xe94011811701da) (w 0x13c400d402787c2 0x2adc04481a50e6e 0x9b410084c50c22 0x484095832b05c6))) (q (q (w 0x24009801114ba 0x9c0748075036a 0x16842cf852d0876 0x3b407d85a30b4a) (w 0x146c01181170386 0xc441fc4027874a 0xd3c00480130022 0xec1dc81ef01b6)) (q (w 0x45c0e185a1004e 0x2628d8023074a 0xe9408b80310385 0xb2013c51b0046) (w 0x41414f40ed802e 0x3b44428088822f 0x1dec08e84be823f 0x4840638af902c6))))) (q (q (q (q (w 0x168c2cf811f081e 0x16940a7842f0856 0x22405a83a50a36 0x1684013803b01da) (w 0x31a004c0230012 0x177c090817317d2 0xb9430887370d92 0x16842cf852d0876)) (q (w 0x2242eb85a30b4a 0x3a401d80ed0426 0x53c215842f0772 0x146c2d083a50046) (w 0x17417081f8804f 0xae4013403b80de 0x1fc57f40098012 0x100c1d9814e804f))) (q (q (w 0x2ac05081ed00fe 0x23c1d280cb0b9e 0x5c00740098012 0x172076c02d016b) (w 0xec074411d85ca 0xd9201dc0090772 0x7b400980110656 0xd8c037853d03ea)) (q (w 0xec1d2840d09ca 0x4600489590402 0xaf407a806b02a1 0x14745dc401380b6) (w 0x4e42748be30a3e 0x256401d83a50062 0xa004c0110012 0x2c44054401180fe)))) (q (q (q (w 0x1bc02e82d511ae 0x13a409c80728077 0x16e427806f09e6 0x74035c00d130d) (w 0x3a646d80368153 0x258a02dc05b12b1 0x3403c40f584fe 0x2e6203cc01d007a)) (q (w 0x8c645411f8406 0x842090c7c30baa 0x8c5ba85dd09e6 0x48602d85d50242) (w 0x8c091c6970015 0x6cc15241258baa 0x113c01b412780ce 0x107a093c06f024e))) (q (q (w 0x80c3f78275147a 0x6a409382d505da 0x8c005806d03d2 0x16c090806f024a) (w 0x1b603f80c680b7 0x762043c009010d 0x213a063c0d5003a 0x19c0ec411f823e)) (q (w 0x19e42781c7023e 0x12bc5f1801915a9 0x1ec34980250ba6 0x213c02d8203006e) (w 0xae410b402580ce 0x76406b80c90df2 0x213c1018067004a 0x72c50486f8804b)))))) (q (q (q (q (q (w 0x44415c804d0432 0x19e03181d9013e 0x1f0a03dcc8d03b1 0x1cdc36480551752) (w 0x76400784450166 0x30aa059c2ff05b6 0x3e437c843f0176 0x1a407082190f86)) (q (w 0x2cc01e80c70f52 0x1ec05b80b90122 0x9403387ef00c6 0xa7203dc1d90572) (w 0x3232064c03d018e 0x1ec06780c90166 0x1fbc0ec80250572 0xecc008402580ce))) (q (q (w 0x2440478151075e 0x7840778c8d0172 0x7640318025109a 0x277c57c80428023) (w 0x10e00880258f86 0x18e2eb82fb004d 0x10e00880430baa 0x19e021811103c5)) (q (w 0xdc0e98b510185 0x1ee04a82b7071e 0xbfc07f811b134d 0x114159899301ce) (w 0x74c0bd808503fa 0x2fc06d80370f1a 0x19c3f782b7071e 0x4602180950022)))) (q (q (q (w 0x4401e80c70549 0x14a008c043012a 0xecc15c80a700a2 0xb3402482ae8087) (w 0x64c04f804d020e 0x213c06f8b98808b 0x10e03a80428093 0x108406c80e300a1)) (q (w 0x2e41574051937e 0x10c069809080a7 0x31c07782b900ae 0x66c01089588087) (w 0x1445cd81b7032e 0x12417182b900ba 0x10c00880c70f86 0x1ac0ec402180aa))) (q (q (w 0xac2010c021018e 0x2d0c2d94043809a 0x1fbc13384e50c06 0xf5c52683230bba) (w 0x1cdc42683630d92 0xb842ea87110052 0x213c00880870876 0xee413f8be303d2)) (q (w 0x126010878d02f6 0x4242918a9d0195 0xf5c03f816d0ba6 0x9fc5f18049022a) (w 0x92024c4150772 0xcc10240258baa 0x5ec014884d00a3 0x4402d802105c2))))) (q (q (q (q (w 0xf5c0d484bb0366 0x1e32010c0250092 0x8602480210992 0xcf408a8af9083d) (w 0x1f0c1eb841307ea 0x202012c0210092 0x10401b835d06be 0x840248987004e)) (q (w 0x35c2704021804a 0x2be40ef86f9004b 0x1544c487c3030a 0x840ec82b90022) (w 0x860d480788023 0xc8a014c04d055d 0x34200dc6c90036 0x1cdc05e4041813e))) (q (q (w 0x6b4136801b0e06 0x84007401b85c6 0x12604185dc8043 0x16e00b805789ee) (w 0x19e05080b10195 0x440c6805b0041 0x16e05187928043 0x7c2035c0a9001d)) (q (w 0x1b0c353821d01fa 0x6b40e8801b00be 0x1aa00dc26d09ee 0x8400d805b002e) (w 0x1c200dc18d0022 0x63400d877b0152 0xf4405781008037 0x53c05583b9021e)))) (q (q (q (w 0xf5c0d4826500ce 0x42010c07f0136 0x3c00b818d00ae 0x2ac050814e80af) (w 0x15c03185dc80bf 0x1a5a02bc01109ee 0x84108404b8096 0x1dec03880110096)) (q (w 0x6e02b801b031a 0x6c047804b0421 0x6343bd80710022 0x145cf401b80ae) (w 0x14e0eb80528097 0x176a02bc0b7144d 0x18e20781bb0b7e 0x1f2033c0550035))) (q (q (w 0x73419984d106a6 0x1bfc0fe84a1096e 0x1cc402c80f110fa 0x184308840d0e56) (w 0x14cc27982e5088a 0x5c02d8083056e 0x3cc09880f680c3 0x148438d8be70082)) (q (w 0x56c06e80cd013a 0x11c03481ff032a 0x4640488061007a 0x25415b805700a6) (w 0x5c008801b0b12 0x12fa01ec067001e 0x25415b805700a6 0xf600d803d0016))))))) (q (q (q (q (q (q (w 0xc7c63481770071 0x1c1a982ff09a2 0xac19a85690132 0x1b2437f8681096e) (w 0x1cdc398873310fa 0x139c0f588a10e56 0x1284171853904ea 0x45a003c4450022)) (q (w 0x1964371402b813e 0xf8c1de81ab0b96 0x1cc443d8335066e 0x17b44dd808d1142) (w 0xf543bf843b0216 0x1d0c3c08047008a 0x20c02d82e30a72 0x9d425084e9002e))) (q (q (w 0xe401580068073 0xe3407880590016 0x313404882050126 0xadc62d805300ae) (w 0x16c03f83b70106 0x6c008803d00ce 0x28a003c00f002e 0x1c007801700aa)) (q (w 0x1640d840078036 0x74c4758b5118ea 0xadc1c78053006e 0x741fb402b812a) (w 0x3a4627400d801a 0x13a45a4401d856e 0x11c44c9849f006e 0x41404f804d0ba6)))) (q (q (q (w 0xf5c0d4800d003a 0xac29c82e3056e 0x6c00880670f26 0x2a4003400d800e) (w 0x175c13d807a8057 0x23c01040398d2e 0x3ec01c800b0043 0x9d44588b688073)) (q (w 0x8429c800b0246 0xac172817b0072 0x3ec00880070036 0x164086400d801a) (w 0x6a40198c75006e 0xf5c04a838f0136 0x2ec169402180a6 0x11c44c981a10662))) (q (q (w 0x27c02680430ba6 0x740548021020a 0x3462f807707ae 0x36003801b03ca) (w 0x2c34b85d702ad 0x34349802303d2 0x1e008801b000e 0x2e00884f300e5)) (q (w 0x363df804b0ef5 0x13a400dc959000d 0x4c037401d8022 0x6a009c01d000e) (w 0x1c01680130002 0x4e2000c0170022 0x6000800f003a 0x6000800b0035))))) (q (q (q (q (w 0x41eb809500a1 0x22a000c2110352 0x8443bd801b09d2 0x32005c0010022) (w 0xf84000800b01f6 0x44e980108003 0x17540088b75000e 0x6003806f000e)) (q (w 0x704000400781ca 0x3626180008017 0x2008c1a30001 0x1d6c0004013898a) (w 0x764ee80008037 0x2010cb110001 0x40c0004023983a 0xb618380008057))) (q (q (w 0x2019c2770001 0x6040004037807e 0xf603280008073 0x201fc15f0001) (w 0x52c0004035806a 0x11602780008083 0x2018c0310001 0xdc00f400187d2)) (q (w 0x14b429b8038803f 0x12e038877a808f 0x3b2026c1db0059 0xb5402e404f800e) (w 0x1c02780d51732 0x5c04189de80a3 0x12c00f8015001e 0xbc003804d00a2)))) (q (q (q (w 0x2ac1ee8000802f 0xac01c8011029e 0x122000c033008a 0x3c023800100c6) (w 0x1c026804b09f2 0x13c003801f002a 0x60038213002e 0x1c01d80070239)) (q (w 0x11ac19540118572 0x30fc14f8013038a 0xae401b80450072 0xa7a009c033004a) (w 0x1600288d70046 0x3ac46b80430209 0x44c060401f8572 0xdc044801d0676))) (q (q (w 0xcb4117401d8066 0x5404b85690652 0xcc009801f003a 0x140088025006e) (w 0x3c22284870572 0xa40824005800e 0x7c38e81df0042 0x1400980250572)) (q (w 0x600b80010022 0x1fc1db82ab0811 0x6401682fb00da 0x103c27c85e10baa) (w 0x3c01a80a30096 0x1c052803d000e 0x32000c04d0002 0x3142e685a70b4a)))))) (q (q (w 0x3b2002c07f00da 0x2bdc10840078062 0x1c0b280010bb2 0x221400040078002) (w 0x7b402f801a801b 0x1c1eb802701ea 0x3e006840d007e 0x12008c1090001)) (q (w 0x10402580ad0016 0xc1e7800915f2 0x443c8808f06c6 0x2d4006840d00fe) (w 0x6340008007001e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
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
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h32 h48 h58 h60 h64 h90 h91 h100 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2478410 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4089 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1019,(R u107 Z2207 107),(R u121 Z3144 121)⟩,⟨(R u7 (R Z317 u5 5) 7),Z1212,Z2418,Z3388⟩,⟨(R Z569 u28 28),(R u32 Z1555 32),Z2677,Z3780⟩,⟨(R Z780 u48 48),(R u101 Z1895 101),Z2850,Z3946⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4120,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1073 u69 69),(R u100 Z2264 100),(R Z3206 u122 122)⟩,⟨(R u71 Z361 71),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R u57 Z2490 57),Z3469⟩,⟨Z626,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R u101 Z2736 101),Z3837⟩,⟨(R u65 Z856 65),(R u101 Z1937 101),Z2887,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4147 u48 48),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1127,Z2339,(R Z3258 u123 123)⟩,⟨Z444,Z1469,(R Z2588 u122 122),Z3614⟩,⟨Z687,(R u100 Z1751 100),Z2783,Z3886⟩,⟨(R u90 Z905 90),(R u100 Z2049 100),(R u57 Z2922 57),(R Z3992 u48 48)⟩⟩,⟨⟨Z264,(R u71 Z1172 71),Z2371,Z3324⟩,⟨(R u90 Z485 90),(R u32 Z1514 32),(R Z2645 u123 123),Z3689⟩,⟨(R u71 Z736 71),(R u100 Z1849 100),Z2802,(R Z3925 u48 48)⟩,⟨(R u91 Z961 91),Z2117,(R (R u60 (R (R Z3076 u28 28) u58 58) 60) u188 188),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4093,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1023,(R (R u107 Z2221 107) u123 123),Z3158⟩,⟨(R u71 Z327 71),Z1224,Z2463,Z3427⟩,⟨Z574,(R u91 Z1590 91),(R u100 Z2685 100),Z3787⟩,⟨Z795,(R u101 Z1901 101),Z2859,Z3951⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4124,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1097,Z2299,Z3211⟩,⟨(R u71 Z366 71),(R u91 Z1375 91),(R u121 Z2523 121),Z3510⟩,⟨Z644,(R u37 (R u1 Z1677 1) 37),(R u101 Z2745 101),Z3868⟩,⟨Z868,Z1957,Z2899,Z3974⟩⟩,⟨⟨⟨Z158,(R Z4152 u48 48),Z158,Z158⟩,(R u7 Z1137 7),(R Z2351 u48 48),(R Z3263 u123 123)⟩,⟨(R u90 Z469 90),Z1477,(R Z2593 u122 122),Z3619⟩,⟨Z699,Z1755,Z2790,Z3898⟩,⟨(R u90 Z910 90),Z2053,(R u57 Z2928 57),Z3997⟩⟩,⟨⟨Z287,(R u32 Z1184 32),Z2375,Z3337⟩,⟨(R (R Z519 u27 27) u43 43),(R u90 Z1531 90),(R u60 Z2649 60),Z3710⟩,⟨(R u71 Z745 71),(R u100 Z1867 100),Z2806,Z3929⟩,⟨Z986,(R Z2141 u58 58),(R u57 Z3110 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1051,(R u107 Z2250 107),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1253 57),Z2480,Z3437⟩,⟨Z596,Z1595,(R Z2695 u124 124),Z3823⟩,⟨(R Z805 u96 96),(R u37 Z1910 37),Z2866,Z3956⟩⟩,⟨⟨⟨Z87,Z4130,Z87,Z87⟩,Z1102,(R u101 Z2311 101),(R Z3235 u64 64)⟩,⟨(R u71 Z370 71),(R (R u91 (R Z1390 u89 89) 91) u123 123),Z2537,Z3534⟩,⟨(R Z651 u69 69),(R u101 (R u65 Z1704 65) 101),Z2762,Z3876⟩,⟨Z891,(R u37 (R u7 Z1974 7) 37),Z2907,Z3979⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4157,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u7 Z1148 7),Z2361,Z3304⟩,⟨(R u90 Z476 90),(R Z1498 u89 89),Z2618,Z3641⟩,⟨Z704,Z1763,Z2794,Z3902⟩,⟨Z944,Z2057,(R u121 Z2942 121),Z4004⟩⟩,⟨⟨(R Z294 u69 69),Z1195,Z2380,Z3372⟩,⟨(R u107 Z526 107),Z1535,(R u60 Z2656 60),Z3739⟩,⟨(R u71 Z751 71),(R u37 Z1873 37),Z2831,Z3935⟩,⟨(R Z996 u28 28),Z2148,(R u57 Z3123 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4114,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1060,(R u107 Z2256 107),Z3194⟩,⟨(R u7 Z339 7),(R u90 Z1328 90),Z2485,Z3452⟩,⟨Z602,(R u32 (R Z1627 u28 28) 32),Z2722,Z3828⟩,⟨(R u65 Z843 65),(R u101 Z1932 101),(R Z2883 u64 64),Z3961⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4135,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1117,Z2325,Z3247⟩,⟨(R u65 Z418 65),(R u91 (R u90 Z1423 90) 91),(R Z2563 u58 58),Z3610⟩,⟨Z675,(R Z1734 u36 36),Z2771,Z3880⟩,⟨Z897,(R u101 (R u71 Z2000 71) 101),Z2911,Z3986⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4163,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u71 Z1165 71),Z2367,Z3318⟩,⟨Z481,(R u32 Z1503 32),Z2632,Z3665⟩,⟨(R u7 Z716 7),(R u100 Z1845 100),Z2798,Z3919⟩,⟨Z950,(R u121 Z2096 121),(R u57 Z3010 57),(R Z4010 u48 48)⟩⟩,⟨⟨(R u7 Z306 7),(R u32 Z1200 32),Z2411,Z3382⟩,⟨(R u107 (R u91 Z538 91) 107),(R u90 Z1545 90),(R u60 Z2665 60),Z3756⟩,⟨(R u32 Z764 32),(R u101 Z1889 101),Z2837,Z3939⟩,⟨Z1002,(R Z2167 u122 122),(R u121 Z3137 121),Z4083⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4090 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1020,(R (R u107 Z2217 107) u123 123),(R u121 Z3149 121)⟩,⟨(R u71 Z319 71),Z1215,(R u107 Z2420 107),Z3422⟩,⟨(R Z571 u28 28),(R u32 Z1556 32),(R u100 Z2679 100),Z3783⟩,⟨Z785,(R u101 Z1896 101),Z2855,Z3947⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4121,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1075 u69 69),(R u100 Z2267 100),(R Z3207 u122 122)⟩,⟨(R u71 Z362 71),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R u57 Z2497 57),Z3481⟩,⟨Z628,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u101 Z2738 101),Z3854⟩,⟨(R Z859 u89 89),(R u101 Z1938 101),Z2888,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4148 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1128,Z2346,(R Z3259 u123 123)⟩,⟨Z453,Z1470,(R Z2589 u122 122),Z3615⟩,⟨Z688,(R u100 Z1752 100),Z2784,Z3895⟩,⟨Z906,(R u100 Z2050 100),(R u57 Z2923 57),Z3993⟩⟩,⟨⟨Z267,(R u71 Z1174 71),Z2372,Z3326⟩,⟨(R u90 Z486 90),(R u32 Z1515 32),(R Z2646 u123 123),Z3691⟩,⟨(R u71 Z739 71),(R u100 Z1855 100),Z2803,(R Z3926 u48 48)⟩,⟨Z966,Z2119,(R (R (R u60 (R (R Z3078 u28 28) u58 58) 60) u64 64) u188 188),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1028,(R (R u107 Z2222 107) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨(R u71 Z328 71),Z1227,Z2464,Z3428⟩,⟨Z593,(R u91 Z1591 91),Z2686,Z3799⟩,⟨Z797,(R u101 (R Z1904 u69 69) 101),Z2860,(R Z3953 u48 48)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4125,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1098,(R u101 Z2304 101),(R Z3232 u64 64)⟩,⟨(R u71 Z367 71),(R u91 Z1384 91),(R u121 Z2525 121),Z3515⟩,⟨(R Z646 u69 69),(R u101 (R u65 Z1692 65) 101),Z2748,Z3873⟩,⟨Z871,(R u37 (R u7 Z1962 7) 37),Z2900,Z3975⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4153,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u7 Z1139 7),Z2356,Z3292⟩,⟨Z470,(R Z1494 u89 89),Z2594,Z3620⟩,⟨Z701,Z1756,Z2791,Z3899⟩,⟨Z913,(R u100 Z2054 100),(R (R u57 Z2929 57) u58 58),Z3998⟩⟩,⟨⟨Z288,(R u32 Z1187 32),Z2376,Z3339⟩,⟨(R u91 Z522 91),(R u90 Z1532 90),Z2651,Z3713⟩,⟨(R u71 Z746 71),(R u100 Z1868 100),Z2811,Z3930⟩,⟨Z989,(R Z2142 u58 58),(R u57 Z3111 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4100,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1054,(R u107 (R u100 Z2251 100) 107),Z3186⟩,⟨Z334,(R u57 Z1254 57),Z2482,Z3439⟩,⟨Z597,(R u91 Z1597 91),Z2700,Z3824⟩,⟨Z811,(R u37 Z1911 37),Z2872,Z3958⟩⟩,⟨⟨⟨Z88,Z4131,Z88,Z88⟩,Z1104,(R u101 Z2313 101),(R Z3236 u64 64)⟩,⟨Z387,(R (R u91 (R Z1391 u89 89) 91) u123 123),Z2541,Z3545⟩,⟨Z652,Z1712,Z2764,Z3877⟩,⟨(R u90 Z892 90),(R u101 (R u71 Z1988 71) 101),Z2908,Z3980⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4158,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u7 Z1149 7),Z2362,(R (R Z3312 u96 96) u124 124)⟩,⟨Z477,(R Z1499 u89 89),Z2620,Z3645⟩,⟨(R u7 Z707 7),Z1765,Z2795,Z3908⟩,⟨(R u91 Z945 91),(R u57 Z2070 57),(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z4006⟩⟩,⟨⟨(R Z295 u69 69),(R u32 Z1196 32),Z2382,Z3373⟩,⟨(R u107 (R u91 Z529 91) 107),Z1536,(R u60 Z2658 60),Z3742⟩,⟨Z758,(R u37 Z1879 37),Z2833,Z3936⟩,⟨Z997,Z2150,(R u57 Z3124 57),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1067,(R u107 (R u100 Z2258 100) 107),Z3199⟩,⟨(R u7 Z340 7),(R u90 Z1331 90),Z2486,Z3454⟩,⟨Z605,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 Z2729 101),Z3829⟩,⟨(R u65 Z847 65),(R u101 Z1933 101),(R Z2884 u64 64),Z3964⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4136,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1120,Z2329,Z3252⟩,⟨(R u65 Z424 65),(R u91 Z1428 91),(R Z2565 u58 58),Z3611⟩,⟨Z678,(R Z1735 u36 36),Z2773,Z3881⟩,⟨(R u90 Z899 90),Z2011,(R u57 Z2919 57),Z3988⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4164,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u71 Z1167 71),Z2368,Z3319⟩,⟨(R u90 Z482 90),(R u32 Z1504 32),(R Z2641 u123 123),Z3666⟩,⟨(R u7 Z719 7),(R u100 Z1846 100),Z2799,Z3920⟩,⟨(R u91 Z952 91),(R u121 Z2100 121),(R (R (R u60 (R Z3073 u58 58) 60) u64 64) u188 188),Z4011⟩⟩,⟨⟨(R u7 Z312 7),(R u32 Z1202 32),Z2412,Z3384⟩,⟨Z546,Z1546,(R Z2670 u36 36),Z3763⟩,⟨(R u32 Z770 32),(R u101 Z1890 101),Z2839,Z3940⟩,⟨Z1007,(R Z2168 u122 122),(R u121 Z3138 121),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,(R (R u107 Z2219 107) u123 123),(R u121 Z3150 121)⟩,⟨(R u71 Z320 71),Z1220,(R u107 Z2427 107),Z3424⟩,⟨(R Z572 u28 28),(R u32 Z1557 32),Z2680,Z3784⟩,⟨Z788,(R u101 Z1898 101),Z2856,Z3949⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4122,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,Z2276,(R Z3209 u122 122)⟩,⟨(R u71 Z363 71),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R u121 Z2516 121),Z3506⟩,⟨Z631,(R u37 (R u1 Z1666 1) 37),(R u101 Z2740 101),Z3861⟩,⟨Z864,(R u101 Z1939 101),Z2889,Z3971⟩⟩,⟨⟨⟨Z141,(R Z4149 u48 48),Z141,Z141⟩,Z1129,Z2348,(R Z3260 u123 123)⟩,⟨Z455,Z1471,(R Z2591 u122 122),Z3616⟩,⟨Z694,(R u100 Z1753 100),Z2786,Z3896⟩,⟨(R u90 Z907 90),Z2051,(R u57 Z2924 57),Z3994⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1175 71),Z2373,Z3327⟩,⟨Z488,(R u32 Z1516 32),Z2647,Z3707⟩,⟨(R u71 Z740 71),(R u100 Z1865 100),Z2804,Z3927⟩,⟨Z970,(R Z2138 u58 58),Z3105,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4095,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1032,Z2223,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u71 Z330 71),(R Z1229 u96 96),Z2465,Z3433⟩,⟨Z594,(R u91 Z1592 91),(R u100 Z2689 100),Z3801⟩,⟨Z799,Z1905,Z2862,Z3954⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4128,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1100,(R u101 Z2307 101),(R Z3233 u64 64)⟩,⟨(R u71 Z368 71),(R u91 (R Z1388 u89 89) 91),(R u121 Z2529 121),Z3528⟩,⟨(R Z647 u69 69),(R u101 (R u65 Z1698 65) 101),Z2753,Z3874⟩,⟨Z877,(R u37 (R u7 Z1971 7) 37),Z2905,Z3976⟩⟩,⟨⟨⟨Z179,Z4154,Z179,Z179⟩,(R u7 Z1143 7),Z2358,Z3293⟩,⟨(R u90 Z472 90),(R Z1495 u89 89),Z2615,Z3632⟩,⟨Z702,Z1757,Z2792,Z3900⟩,⟨Z917,(R u100 Z2055 100),(R u121 Z2939 121),Z4001⟩⟩,⟨⟨Z290,(R u32 Z1193 32),Z2377,Z3341⟩,⟨(R u107 Z523 107),(R u90 Z1533 90),(R u60 Z2652 60),Z3715⟩,⟨(R u71 Z748 71),(R u100 Z1869 100),Z2815,Z3931⟩,⟨(R Z992 u28 28),(R Z2143 u58 58),(R u57 Z3112 57),(R Z4058 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4101,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1056,(R u107 Z2253 107),Z3188⟩,⟨(R u7 Z335 7),(R u90 Z1325 90),Z2483,Z3441⟩,⟨Z598,(R u91 Z1598 91),(R u37 Z2703 37),Z3826⟩,⟨Z833,(R u37 Z1912 37),(R Z2880 u64 64),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4133 u48 48),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1111,(R u101 Z2316 101),Z3239⟩,⟨(R u1 Z398 1),(R (R u91 (R Z1393 u89 89) 91) u123 123),Z2553,Z3589⟩,⟨Z661,Z1729,Z2766,Z3878⟩,⟨Z894,(R u101 (R u71 Z1997 71) 101),Z2909,Z3983⟩⟩,⟨⟨⟨Z184,Z4160,Z184,Z184⟩,(R u71 Z1161 71),Z2365,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u90 Z478 90),Z1500,Z2621,Z3661⟩,⟨(R u7 Z713 7),(R (R Z1787 u36 36) u43 43),Z2796,Z3912⟩,⟨Z947,(R u57 Z2074 57),(R u60 (R u57 Z3000 57) 60),Z4007⟩⟩,⟨⟨(R u7 Z304 7),(R u32 Z1197 32),(R (R Z2404 u43 43) u48 48),Z3375⟩,⟨(R u91 Z531 91),(R u90 Z1543 90),Z2660,Z3746⟩,⟨Z759,(R u37 Z1880 37),Z2834,Z3937⟩,⟨Z999,(R Z2164 u122 122),(R u121 Z3132 121),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4118 u48 48),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1070 u69 69),(R u100 Z2260 100),Z3204⟩,⟨(R u7 Z342 7),(R u90 (R Z1335 u89 89) 90),Z2487,Z3456⟩,⟨Z609,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u101 Z2732 101),Z3830⟩,⟨(R u65 Z849 65),(R u101 Z1934 101),(R Z2885 u64 64),Z3966⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4138,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1123,Z2335,Z3253⟩,⟨(R Z436 u89 89),(R u90 Z1434 90),(R Z2567 u58 58),Z3612⟩,⟨Z679,(R u100 Z1749 100),Z2780,Z3882⟩,⟨(R u90 Z901 90),(R (R Z2033 u36 36) u48 48),(R u57 Z2920 57),Z3989⟩⟩,⟨⟨⟨Z188,Z4167,Z188,Z188⟩,(R u71 Z1169 71),Z2369,Z3321⟩,⟨(R u90 Z483 90),Z1509,(R Z2642 u123 123),Z3668⟩,⟨(R u7 Z722 7),(R u100 Z1847 100),Z2800,Z3921⟩,⟨(R u91 Z954 91),(R u121 (R u107 Z2102 107) 121),(R (R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64) u188 188),Z4012⟩⟩,⟨⟨(R u7 Z315 7),Z1205,(R u107 Z2414 107),Z3385⟩,⟨Z564,(R Z1550 u96 96),Z2674,Z3776⟩,⟨(R u32 Z772 32),(R u101 Z1891 101),Z2841,Z3941⟩,⟨Z1017,(R Z2169 u122 122),(R u121 Z3142 121),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1022,(R (R u107 Z2220 107) u123 123),Z3155⟩,⟨(R u71 Z321 71),Z1221,Z2432,Z3425⟩,⟨Z573,(R Z1579 u27 27),(R u100 Z2683 100),Z3786⟩,⟨Z791,(R u101 Z1899 101),Z2858,Z3950⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4123,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1089,(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨(R u71 Z365 71),(R u91 Z1372 91),(R u121 Z2519 121),Z3509⟩,⟨Z635,(R u37 (R u1 Z1672 1) 37),(R u101 Z2742 101),Z3866⟩,⟨Z865,(R u101 Z1940 101),Z2892,(R Z3973 u48 48)⟩⟩,⟨⟨⟨Z155,(R Z4151 u48 48),Z155,Z155⟩,(R u7 Z1135 7),Z2349,(R Z3262 u123 123)⟩,⟨Z467,Z1475,(R Z2592 u122 122),Z3617⟩,⟨Z696,(R u100 Z1754 100),Z2788,Z3897⟩,⟨(R u90 Z908 90),Z2052,(R u57 Z2927 57),Z3995⟩⟩,⟨⟨(R Z270 u5 5),Z1182,Z2374,Z3331⟩,⟨Z493,Z1520,Z2648,Z3708⟩,⟨(R u71 Z742 71),(R u100 Z1866 100),Z2805,Z3928⟩,⟨Z980,(R Z2140 u58 58),(R u57 Z3106 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4096,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1038,(R u60 Z2239 60),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u71 Z332 71),(R Z1232 u96 96),Z2471,Z3434⟩,⟨Z595,Z1594,(R u100 Z2692 100),Z3820⟩,⟨Z802,(R u37 Z1906 37),Z2865,Z3955⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4129,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1101,(R u101 Z2310 101),(R Z3234 u64 64)⟩,⟨(R u71 Z369 71),(R (R u91 (R Z1389 u89 89) 91) u123 123),(R u121 Z2532 121),Z3530⟩,⟨(R Z649 u69 69),(R u101 (R u65 Z1703 65) 101),Z2758,Z3875⟩,⟨Z880,(R u37 (R u7 Z1973 7) 37),Z2906,Z3978⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4156,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u7 Z1146 7),Z2359,Z3298⟩,⟨Z473,(R Z1496 u89 89),Z2616,Z3635⟩,⟨Z703,Z1758,Z2793,Z3901⟩,⟨(R Z942 u27 27),(R u100 Z2056 100),(R u121 Z2940 121),Z4003⟩⟩,⟨⟨Z293,Z1194,Z2379,Z3359⟩,⟨(R u91 Z525 91),Z1534,Z2654,Z3733⟩,⟨(R u71 Z749 71),(R u100 Z1870 100),Z2829,Z3932⟩,⟨(R Z994 u28 28),Z2145,(R u57 Z3118 57),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4102,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1058,(R u107 (R u100 Z2254 100) 107),Z3193⟩,⟨(R u7 Z337 7),(R u90 Z1326 90),Z2484,Z3443⟩,⟨Z599,(R Z1603 u96 96),(R u37 Z2710 37),Z3827⟩,⟨(R u65 Z840 65),(R u37 Z1913 37),(R Z2881 u64 64),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4134,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1113,(R u101 Z2317 101),Z3245⟩,⟨(R u65 Z415 65),(R u91 (R u90 Z1422 90) 91),(R Z2562 u58 58),Z3596⟩,⟨Z673,Z1732,Z2768,Z3879⟩,⟨(R u90 Z895 90),(R u101 (R u71 Z1999 71) 101),Z2910,Z3985⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4161,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u71 Z1163 71),Z2366,(R (R Z3316 u96 96) u124 124)⟩,⟨(R u90 Z480 90),(R u32 Z1502 32),Z2627,Z3663⟩,⟨(R u7 Z714 7),(R u107 (R u100 Z1799 100) 107),Z2797,Z3914⟩,⟨(R u91 Z948 91),(R u121 (R u107 Z2093 107) 121),(R u60 (R u57 Z3001 57) 60),Z4008⟩⟩,⟨⟨(R u7 Z305 7),(R u32 Z1199 32),(R u107 Z2409 107),Z3380⟩,⟨(R u107 (R u91 Z535 91) 107),(R u90 Z1544 90),(R u60 Z2662 60),Z3754⟩,⟨(R u32 Z761 32),(R u37 (R Z1888 u5 5) 37),Z2836,Z3938⟩,⟨Z1000,(R Z2166 u122 122),(R u121 Z3136 121),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4119 u48 48),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1072 u69 69),Z2262,(R Z3205 u122 122)⟩,⟨(R u7 Z343 7),(R (R u90 (R Z1336 u89 89) 90) u122 122),Z2488,Z3458⟩,⟨(R Z621 u5 5),(R (R u32 Z1630 32) u64 64),(R u101 Z2734 101),Z3832⟩,⟨(R u65 Z853 65),(R u101 Z1936 101),Z2886,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4139,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1126,Z2336,Z3257⟩,⟨Z440,Z1447,Z2573,Z3613⟩,⟨Z685,(R u100 Z1750 100),Z2781,Z3883⟩,⟨(R u90 Z904 90),(R u100 Z2048 100),(R u57 Z2921 57),Z3990⟩⟩,⟨⟨Z261,(R u71 Z1171 71),Z2370,Z3322⟩,⟨Z484,Z1510,(R Z2644 u123 123),Z3670⟩,⟨(R u7 Z725 7),(R u100 Z1848 100),Z2801,Z3922⟩,⟨(R u91 Z958 91),(R u121 (R u107 Z2106 107) 121),(R (R (R u60 (R (R Z3075 u28 28) u58 58) 60) u64 64) u188 188),Z4013⟩⟩,⟨⟨(R u7 Z316 7),Z1209,(R u107 Z2415 107),Z3386⟩,⟨(R Z567 u28 28),Z1553,(R u100 Z2676 100),Z3778⟩,⟨(R u32 Z775 32),(R u101 Z1892 101),Z2843,Z3944⟩,⟨Z1018,(R u107 Z2203 107),(R u121 Z3143 121),Z4086⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
