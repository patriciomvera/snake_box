import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2472822 : Store4 := (node (node (node (node (node (node (lf 141841429446662) (lf 100067101294636) (lf 141841429446662) (lf 141841429446662)) (lf 16040583343) (lf 14295916691) (lf 16980549861)) (node (node (lf 10805715081) (lf 14362001475) (lf 10805715081) (lf 10805715081)) (lf 3825655849) (lf 140202833862871) (lf 3260675)) (node (lf 1335331) (lf 140200551866543) (lf 1908841) (lf 3457353)) (node (lf 97318121824393) (lf 1044949476249747652) (lf 139104127590605) (lf 11543085063))) (node (node (node (lf 13221798021) (lf 102266795671606) (lf 13221798021) (lf 13221798021)) (lf 106114751766697) (lf 52232775721031) (lf 8523833403)) (node (node (lf 87421443301523) (lf 117661166649416) (lf 87421443301523) (lf 87421443301523)) (lf 105016045559979) (lf 123709958095056) (lf 3326223)) (node (lf 6778298403) (lf 869299194305118368) (lf 132506789404901) (lf 3244383)) (node (lf 32438747504683) (lf 1925339) (lf 140203907735787) (lf 1736839))) (node (node (node (lf 92919001325701) (lf 12482797626) (lf 92919001325701) (lf 92919001325701)) (lf 3959873587) (lf 5973401673) (lf 1139544861982818492)) (node (node (lf 101165808427144) (lf 16912449615) (lf 101165808427144) (lf 101165808427144)) (lf 532541) (lf 15772442787) (lf 3522861)) (node (lf 1026915284114751620) (lf 1459221259950268482) (lf 7449976939) (lf 3244399)) (node (lf 1417261) (lf 8707854109071898083468) (lf 132507192107217) (lf 12215058486))) (node (node (node (lf 112161729912964) (lf 12885549120) (lf 112161729912964) (lf 112161729912964)) (lf 93696104730989123407757334) (lf 139103053766869) (lf 1040449)) (node (node (lf 14966595743) (lf 139652339056726) (lf 14966595743) (lf 14966595743)) (lf 69823216705591) (lf 8707908163813707907236) (lf 3391803)) (node (lf 100617059360931) (lf 7896134315035445444742) (lf 62129722466349) (lf 3473785)) (node (lf 3288719399) (lf 132506252353741) (lf 974947) (lf 94569274638376)))) (node (node (node (node (lf 1597573) (lf 13087637548) (lf 1597573) (lf 1597573)) (lf 35737416605737) (lf 8043744303020015894674) (lf 974951)) (node (node (lf 14027071633) (lf 15301640259) (lf 14027071633) (lf 14027071633)) (lf 4362543145) (lf 140202699612319) (lf 3449251)) (node (lf 11208532131) (lf 7084410014100092207262) (lf 57731273498665) (lf 3293515)) (node (lf 97318121808009) (lf 1044949476249747592) (lf 9298240007368016167084) (lf 12482723847))) (node (node (node (lf 319495) (lf 109963377180726) (lf 319495) (lf 319495)) (lf 132504104607917) (lf 103367511405016791359471638) (lf 8389615725)) (node (node (lf 118208171548823) (lf 131954818023496) (lf 118208171548823) (lf 118208171548823)) (lf 855787295844155546) (lf 123709823778976) (lf 3490077)) (node (lf 6778363941) (lf 1597507) (lf 132506789404841) (lf 3375461)) (node (lf 10994736881380318601250) (lf 7315529805) (lf 140203907735727) (lf 15033491552))) (node (node (node (lf 110512261177481) (lf 13893058618) (lf 110512261177481) (lf 110512261177481)) (lf 12282388627) (lf 6241869851) (lf 8523735103)) (node (node (lf 102815008776339) (lf 14363033686) (lf 102815008776339) (lf 102815008776339)) (lf 1024061) (lf 13134568226422340206660) (lf 3391797)) (node (lf 56627600613411) (lf 117111478853765) (lf 7449960491) (lf 3375473)) (node (lf 103915728511147) (lf 909391) (lf 132507191877809) (lf 1597592))) (node (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 105015642742935) (lf 139103053717709) (lf 8389533761)) (node (node (lf 12819095703) (lf 138553498501216) (lf 12819095703) (lf 12819095703)) (lf 96114251527134608588390430) (lf 1892455) (lf 3277119)) (node (lf 6715398561535624495238) (lf 40136939708425) (lf 132507057873125) (lf 3219847)) (node (lf 7449468971) (lf 123709085524113) (lf 1007667) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 14228488236) (lf 1597587) (lf 1597587)) (lf 62126769446953) (lf 120960574963908) (lf 7986798679)) (node (node (lf 12013723795) (lf 16107724912) (lf 12013723795) (lf 12013723795)) (lf 106115288604825) (lf 9371950412022486253726) (lf 3178761)) (node (lf 12013854883) (lf 106115691421873) (lf 57731273269289) (lf 3195219)) (node (lf 128105521160329) (lf 876621) (lf 9298240007367613317292) (lf 1105987))) (node (node (node (lf 1368199) (lf 117659958689846) (lf 1368199) (lf 1368199)) (lf 132503030800529) (lf 118211661586583) (lf 139104664527069)) (node (node (lf 7895918115861830975622) (lf 1736911) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 4362575931) (lf 6778806307) (lf 3375401)) (node (lf 125905692565667) (lf 811075) (lf 128108474212521) (lf 3506533)) (node (lf 129204227498147) (lf 14832771277) (lf 8855513644349823500462) (lf 16107044871))) (node (node (node (lf 7379454313395251101828) (lf 125356808634426) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 499749) (lf 14967070931) (lf 17114710206)) (node (node (lf 10478164998020239933452) (lf 16107864176) (lf 10478164998020239933452) (lf 10478164998020239933452)) (lf 139100906021037) (lf 13134568226422339960868) (lf 3522869)) (node (lf 56628540203047) (lf 125908377182341) (lf 16040943843) (lf 3359091)) (node (lf 130304812884133) (lf 1958095) (lf 132506789224625) (lf 1736856))) (node (node (node (lf 1695903) (lf 138551351017536) (lf 1695903) (lf 1695903)) (lf 828762948696850582) (lf 1826911) (lf 794689)) (node (node (lf 106113677910169) (lf 138553766936676) (lf 106113677910169) (lf 106113677910169)) (lf 140200686117051) (lf 108203214782563847118569510) (lf 3195205)) (node (lf 1384489) (lf 99135754491495030974873608) (lf 130307900350637) (lf 3473789)) (node (lf 11879702695) (lf 8265082710607389065360) (lf 13651140118577370775602) (lf 14228455464)))) (node (node (node (node (lf 11074084997) (lf 126455380754476) (lf 11074084997) (lf 11074084997)) (lf 132503030849709) (lf 134155184283844) (lf 1693418338057388088)) (node (node (lf 1237015) (lf 17047249022) (lf 1237015) (lf 1237015)) (lf 1531963) (lf 123710025212113) (lf 3211535)) (node (lf 1351717) (lf 106115557171377) (lf 7047258153) (lf 3178841)) (node (lf 8560118005452542083208) (lf 1794253) (lf 69826438324327) (lf 647175))) (node (node (node (lf 1188972292932182022) (lf 131953610063926) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 1466419) (lf 118211594469526) (lf 139104597410012)) (node (node (lf 87971199107208) (lf 15301640271) (lf 87971199107208) (lf 87971199107208)) (lf 4094124077) (lf 15772459235) (lf 3244331)) (node (lf 125905692565637) (lf 1859779) (lf 1049465172316979368) (lf 3424615)) (node (lf 129205167022243) (lf 15906480325) (lf 7584211025) (lf 17046683655))) (node (node (node (lf 95117487743109) (lf 139650460008506) (lf 95117487743109) (lf 95117487743109)) (lf 34638307581975) (lf 1810525) (lf 1040509)) (node (node (lf 6375596055) (lf 125358687682646) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 128108474179749) (lf 3473719)) (node (lf 127004935774371) (lf 1630279) (lf 1941613) (lf 3252619)) (node (lf 8707709976289488486540) (lf 101553310987325458780586000) (lf 1085498367919390896) (lf 15436284006))) (node (node (node (lf 5435957257) (lf 647235) (lf 5435957257) (lf 5435957257)) (lf 4362543159) (lf 105785658228184424664121374) (lf 3195139)) (node (node (lf 123705863905425) (lf 139653412798566) (lf 123705863905425) (lf 123705863905425)) (lf 140200686117039) (lf 1071984270166999206) (lf 3342663)) (node (lf 89464347826477860678582280) (lf 128106595147973) (lf 132507057823917) (lf 3342721)) (node (lf 12819226795) (lf 6107619411) (lf 1859795) (lf 126455112319016))))) (node (node (node (node (node (lf 1106053) (lf 102266124582956) (lf 1106053) (lf 1106053)) (lf 8781505959783715651750) (lf 14698602707) (lf 16980549845)) (node (node (lf 11879456905) (lf 14362894422) (lf 11879456905) (lf 11879456905)) (lf 4362543145) (lf 123710025162911) (lf 3293443)) (node (lf 2617548835) (lf 140200551866527) (lf 62129454243941) (lf 3490121)) (node (lf 128104984289447) (lf 936859236700815496) (lf 139104127590573) (lf 11543830572))) (node (node (node (lf 882795696314450053) (lf 105565330604086) (lf 882795696314450053) (lf 882795696314450053)) (lf 97318390276241) (lf 48934106488855) (lf 8255266875)) (node (node (lf 100615582834835) (lf 123158724870216) (lf 100615582834835) (lf 100615582834835)) (lf 105016045559963) (lf 123709958095008) (lf 3211543)) (node (lf 3020234789) (lf 869299194305052832) (lf 128108608659657) (lf 3318163)) (node (lf 32438613270563) (lf 1053962173398220994) (lf 132507192090799) (lf 14362001415))) (node (node (node (lf 110511187370117) (lf 13087752250) (lf 110511187370117) (lf 110511187370117)) (lf 3959840803) (lf 6510288969) (lf 2089087)) (node (node (lf 1269787) (lf 16913129596) (lf 1269787) (lf 1269787)) (lf 8389140541) (lf 8634112179769926238370) (lf 3244337)) (node (lf 1026915284316102788) (lf 117111747322053) (lf 7315742763) (lf 3285391)) (node (lf 59926403964965) (lf 663631) (lf 132507192107185) (lf 12483493946))) (node (node (node (lf 9961593105864873607174) (lf 13893107776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 105015777091763) (lf 123709890928845) (lf 1024113)) (node (node (lf 10671579287) (lf 125359358771296) (lf 10671579287) (lf 10671579287)) (lf 69823216672815) (lf 9003056068993060733092) (lf 3440955)) (node (lf 127005338427555) (lf 8486430125394151096454) (lf 68726792429645) (lf 3506553)) (node (lf 4228259887) (lf 123709085556881) (lf 974899) (lf 100066832859176)))) (node (node (node (node (lf 1204359) (lf 109962706092076) (lf 1204359) (lf 1204359)) (lf 26941055115281) (lf 121510330785989) (lf 974935)) (node (node (lf 14027202705) (lf 15302418532) (lf 14027202705) (lf 14027202705)) (lf 106115288719529) (lf 140202699579551) (lf 3482023)) (node (lf 11476967587) (lf 9371806279240076607646) (lf 7584161895) (lf 3342667)) (node (lf 128104984289445) (lf 1044949476249731208) (lf 8855504637150434525356) (lf 12483354682))) (node (node (node (lf 581639) (lf 12214460470) (lf 581639) (lf 581639)) (lf 132503030833297) (lf 103367511432038939215052822) (lf 8389615709)) (node (node (lf 118209782161559) (lf 138551887888456) (lf 118209782161559) (lf 118209782161559)) (lf 846779546229620890) (lf 1859683) (lf 3178789)) (node (lf 10773348923201055662114) (lf 565315) (lf 128108608430249) (lf 3391845)) (node (lf 102816082665643) (lf 6241755205) (lf 140203773485287) (lf 15301640199))) (node (node (node (lf 110512261243017) (lf 14228602938) (lf 110512261243017) (lf 110512261243017)) (lf 12550824099) (lf 104576584825608357357961242) (lf 115457101795695841518534718)) (node (node (lf 102265185853586) (lf 15034122336) (lf 102265185853586) (lf 102265185853586)) (lf 8389107757) (lf 13134568226422340206628) (lf 3424565)) (node (lf 30239724216359) (lf 125907571875973) (lf 16040960235) (lf 3441009)) (node (lf 130304007577771) (lf 1712335) (lf 132507057856721) (lf 13423018056))) (node (node (node (lf 1302663) (lf 125357211287616) (lf 1302663) (lf 1302663)) (lf 7010591510958326464662) (lf 1008927827197329612) (lf 8389402689)) (node (node (lf 14966579351) (lf 139653010145376) (lf 14966579351) (lf 14966579351)) (lf 106115691405495) (lf 108203214782563847118798918) (lf 3350935)) (node (lf 8486285992611741450374) (lf 48933166964745) (lf 139104396091627) (lf 3391869)) (node (lf 7449468967) (lf 132505178546321) (lf 811091) (lf 109962437656616)))) (node (node (node (node (lf 1597603) (lf 117659287601196) (lf 1597603) (lf 1597603)) (lf 91882494649641645491191824) (lf 134155184283858) (lf 7986798647)) (node (node (lf 12013756563) (lf 16912449603) (lf 12013756563) (lf 12013756563)) (lf 105565532897448) (lf 1843297) (lf 3211529)) (node (lf 12013887651) (lf 106115691421857) (lf 7584161893) (lf 3342675)) (node (lf 6789194545579406164104) (lf 876635) (lf 1957999) (lf 1597575))) (node (node (node (lf 1630343) (lf 123157516910646) (lf 1630343) (lf 1630343)) (lf 132504104607889) (lf 122609976533143) (lf 139104664527037)) (node (node (lf 7896026205551422750854) (lf 14362001487) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 4094124077) (lf 7181492323) (lf 3408169)) (node (lf 95119098552453) (lf 1614019) (lf 132506789159081) (lf 3539301)) (node (lf 129205167038635) (lf 15906513101) (lf 9372022478413690945710) (lf 16107233392))) (node (node (node (lf 1155085) (lf 126456320278586) (lf 1155085) (lf 1155085)) (lf 1387141674337452068) (lf 14967070875) (lf 17114579134)) (node (node (lf 2080595991) (lf 16913170556) (lf 2080595991) (lf 2080595991)) (lf 139101174472877) (lf 130307497681093) (lf 3359031)) (node (lf 88858040197222780681601030) (lf 7822338331541218279556) (lf 16040943787) (lf 3391859)) (node (lf 130304812884109) (lf 1712209) (lf 1085498367919587536) (lf 14362542166))) (node (node (node (lf 927837191354318982) (lf 139650862661696) (lf 927837191354318982) (lf 927837191354318982)) (lf 855785096552431766) (lf 53332690034775) (lf 7584096321)) (node (node (lf 123705863954585) (lf 139653278580836) (lf 123705863954585) (lf 123705863954585)) (lf 106115691372719) (lf 128108608413863) (lf 3342661)) (node (lf 22542605918217) (lf 99135754527523827993837576) (lf 139104127639725) (lf 3359103)) (node (lf 12819243183) (lf 8855378520966094717072) (lf 2007267) (lf 117659019165736)))) (node (node (node (node (lf 13221568645) (lf 131952938975276) (lf 13221568645) (lf 13221568645)) (lf 106114751783081) (lf 1761367) (lf 8389615723)) (node (node (lf 47832447049751) (lf 13422420040) (lf 47832447049751) (lf 47832447049751)) (lf 94905178124558541550665770) (lf 123710025212065) (lf 3244303)) (node (lf 2751766563) (lf 106115557171361) (lf 7584161865) (lf 3277145)) (node (lf 8560118009301034123400) (lf 1925325) (lf 69826438291503) (lf 1105999))) (node (node (node (lf 1188989885118226438) (lf 138550679928886) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 450611) (lf 122060220711062) (lf 139104597409980)) (node (node (lf 101165808427158) (lf 15302516836) (lf 101165808427158) (lf 101165808427158)) (lf 68723570860077) (lf 15369789603) (lf 3309867)) (node (lf 774711505958748292) (lf 1613893) (lf 1080992019110232232) (lf 3457383)) (node (lf 837765199746654370) (lf 13758931085) (lf 7584194609) (lf 17046757502))) (node (node (node (lf 112711552868493) (lf 12885450816) (lf 112711552868493) (lf 112711552868493)) (lf 93696104730989123407855654) (lf 8389369933) (lf 8523849825)) (node (node (lf 10805829787) (lf 126458199326806) (lf 10805829787) (lf 10805829787)) (lf 35738356244535) (lf 130307497435301) (lf 3506487)) (node (lf 100617059377319) (lf 56630687899719) (lf 68726792478821) (lf 3375481)) (node (lf 8707709976289488437388) (lf 101553901350691461298487312) (lf 1085498367650955440) (lf 16107372656))) (node (node (node (lf 9731940489) (lf 1597519) (lf 9731940489) (lf 9731940489)) (lf 3825655849) (lf 123710025195735) (lf 3219847)) (node (node (lf 123708011454617) (lf 138554572243056) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117023) (lf 1044962122311188646) (lf 3375433)) (node (lf 89464347826477860678565896) (lf 128107132035271) (lf 139104396091597) (lf 1245191)) (node (lf 16040452267) (lf 1522266157846519874) (lf 1859763) (lf 131952670539816))))) (node (node (node (node (node (lf 1204357) (lf 105564659515436) (lf 1204357) (lf 1204357)) (lf 1450033) (lf 14430134419) (lf 16443547861)) (node (node (lf 14026940553) (lf 15033172035) (lf 14026940553) (lf 14026940553)) (lf 532537) (lf 140202833862815) (lf 3326211)) (node (lf 6644080675) (lf 140200551833775) (lf 7047274597) (lf 3195211)) (node (lf 101716168335497) (lf 8560226109437932765320) (lf 130307497500845) (lf 12214255623))) (node (node (node (lf 73735) (lf 12214362166) (lf 73735) (lf 73735)) (lf 132503030833321) (lf 103367511432038939215151174) (lf 8255135803)) (node (node (lf 118207768879251) (lf 125357748158536) (lf 118207768879251) (lf 118207768879251)) (lf 855787295844221098) (lf 1013431976714698912) (lf 3277079)) (node (lf 55528357437477) (lf 869299194036617376) (lf 128108608659625) (lf 3342687)) (node (lf 58827831877675) (lf 1679437) (lf 140203907735783) (lf 14362402902))) (node (node (node (lf 92919001391241) (lf 109963645616186) (lf 92919001391241) (lf 92919001391241)) (lf 12550856883) (lf 1549291054346977352) (lf 8523833407)) (node (node (lf 3959676955) (lf 17046683727) (lf 3959676955) (lf 3959676955)) (lf 499757) (lf 1876069) (lf 3309873)) (node (lf 1368103) (lf 125907840344261) (lf 7449960547) (lf 3309935)) (node (lf 90673421238059478307651620) (lf 647239) (lf 132507192074449) (lf 12886147136))) (node (node (node (lf 1187975) (lf 14228652096) (lf 1187975) (lf 1187975)) (lf 105015642841239) (lf 139103322218709) (lf 1024097)) (node (node (lf 12819095707) (lf 126458870415456) (lf 12819095707) (lf 12819095707)) (lf 69823216672799) (lf 9003074083391570215076) (lf 3473723)) (node (lf 127005875298467) (lf 8486466157489704943750) (lf 68726792429613) (lf 3539321)) (node (lf 7449485359) (lf 132505178579089) (lf 1007715) (lf 102265856147496)))) (node (node (node (node (lf 1335431) (lf 11543371820) (lf 1335431) (lf 1335431)) (lf 62125695672361) (lf 134705007206597) (lf 974903)) (node (node (lf 7674638256168252833928) (lf 15436636262) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106115288719513) (lf 8265145767599913156766) (lf 3514795)) (node (lf 12013838499) (lf 1581121) (lf 7047274569) (lf 3178833)) (node (lf 128104447385737) (lf 647245) (lf 9298240007368015970476) (lf 12885426183))) (node (node (node (lf 1122439) (lf 13893025846) (lf 1122439) (lf 1122439)) (lf 106114751733905) (lf 103367511432038389123694614) (lf 8389500989)) (node (node (lf 118209782145171) (lf 139651399532616) (lf 118209782145171) (lf 118209782145171)) (lf 855786745484361882) (lf 6913040483) (lf 3211559)) (node (lf 95119098552483) (lf 581699) (lf 132506789388489) (lf 3424613)) (node (lf 129204361732267) (lf 7315497029) (lf 140203773485231) (lf 15301927012))) (node (node (node (lf 6198790635083801870468) (lf 117660227125306) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12550824083) (lf 14967087323) (lf 140203773386943)) (node (node (lf 119857371898002) (lf 15302557796) (lf 119857371898002) (lf 119857371898002)) (lf 106115557187757) (lf 13134550210374361710628) (lf 3473717)) (node (lf 56628003282983) (lf 125908377247941) (lf 15906726115) (lf 3457393)) (node (lf 103915460059277) (lf 1695943) (lf 132507057856689) (lf 1245263))) (node (node (node (lf 1433735) (lf 126456722931776) (lf 1433735) (lf 1433735)) (lf 855785096552530086) (lf 1135030266232520908) (lf 925793)) (node (node (lf 14966841503) (lf 126459138850916) (lf 14966841503) (lf 14966841503)) (lf 106115691405487) (lf 108203214782563847118798886) (lf 3547567)) (node (lf 8486322024707362447494) (lf 48933166948361) (lf 132507057873069) (lf 3416479)) (node (lf 7449600047) (lf 132506252353681) (lf 811059) (lf 11274936360)))) (node (node (node (node (lf 873787397950718084) (lf 123156845821996) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318524526761) (lf 134154714497220) (lf 7986667575)) (node (node (lf 14161240211) (lf 16913031292) (lf 14161240211) (lf 14161240211)) (lf 105565532897432) (lf 6510321753) (lf 3227913)) (node (lf 15235113123) (lf 106115691389105) (lf 62129454227497) (lf 3359063)) (node (lf 8560118009301034123428) (lf 12175328519692063703106) (lf 69826572574823) (lf 13422362631))) (node (node (node (lf 1122313) (lf 125356540198966) (lf 1122313) (lf 1122313)) (lf 7084346957107568115856) (lf 122060220809414) (lf 139104664395965)) (node (node (lf 88520954929289) (lf 15033172047) (lf 88520954929289) (lf 88520954929289)) (lf 499771) (lf 6913024035) (lf 3457321)) (node (lf 125905692598437) (lf 1630403) (lf 1080992019110461640) (lf 3359079)) (node (lf 129204361715875) (lf 14027432077) (lf 1974385) (lf 16912449543))) (node (node (node (lf 3020038157) (lf 131953878499386) (lf 3020038157) (lf 3020038157)) (lf 1499191) (lf 14698569883) (lf 140203706269886)) (node (node (lf 4228112411) (lf 17047388286) (lf 4228112411) (lf 4228112411)) (lf 105565801365676) (lf 130307766132933) (lf 3408183)) (node (lf 96218610196643) (lf 8412634141899923931268) (lf 15772442795) (lf 3473779)) (node (lf 8707709976289488486564) (lf 53331750395977) (lf 1085498367919587504) (lf 15033630816))) (node (node (node (lf 1187857) (lf 13422362691) (lf 1187857) (lf 1187857)) (lf 855784546461073558) (lf 53332690001951) (lf 14167666970339222224960)) (node (node (lf 123708011454623) (lf 131956831289446) (lf 123708011454623) (lf 123708011454623)) (lf 106115691372703) (lf 131407143297191) (lf 3227975)) (node (lf 89464347826477860678582308) (lf 99135754527527676485877768) (lf 139104396091621) (lf 3383707)) (node (lf 16040468655) (lf 8855446076609906966672) (lf 2007251) (lf 123156577386536)))) (node (node (node (node (lf 11074117765) (lf 138550008840236) (lf 11074117765) (lf 11074117765)) (lf 132503030849705) (lf 48934106587207) (lf 8389615707)) (node (node (lf 1252030385236402182) (lf 13893173320) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 94905178124558541550665754) (lf 123710025113761) (lf 3260687)) (node (lf 55528088969251) (lf 106115557105825) (lf 7584161833) (lf 3539291)) (node (lf 8560118009301034107016) (lf 1794243) (lf 110621361578709332567638062) (lf 1695879))) (node (node (node (lf 84122371432581) (lf 139650191573046) (lf 84122371432581) (lf 84122371432581)) (lf 483379) (lf 53332287348809) (lf 139104597278908)) (node (node (lf 101165338640520) (lf 16107044943) (lf 101165338640520) (lf 101165338640520)) (lf 8389107771) (lf 15772475619) (lf 3440941)) (node (lf 1026915284316102818) (lf 55530505183301) (lf 1080992018976014504) (lf 3539303)) (node (lf 1053937981860438178) (lf 15906611405) (lf 111225344864161882050265136) (lf 11275534376))) (node (node (node (lf 112159850864772) (lf 13087801408) (lf 112159850864772) (lf 112159850864772)) (lf 93696104730989123407855638) (lf 123709890978005) (lf 1040497)) (node (node (lf 10805829783) (lf 131955757547606) (lf 10805829783) (lf 10805829783)) (lf 34638576148527) (lf 9003074085041039229124) (lf 3522871)) (node (lf 127005338443943) (lf 98530627489893313900199942) (lf 59930565189677) (lf 3408249)) (node (lf 1433647) (lf 123709085556937) (lf 1085497268139327664) (lf 16912679036))) (node (node (node (lf 10805715085) (lf 1736771) (lf 10805715085) (lf 10805715085)) (lf 466999) (lf 140202833862875) (lf 3227907)) (node (node (lf 123708011454609) (lf 139654083887216) (lf 123708011454609) (lf 123708011454609)) (lf 105015911309487) (lf 1071984270166769830) (lf 3408201)) (node (lf 92919941079177) (lf 114912455598217) (lf 139104396091565) (lf 1245319)) (node (lf 12819226791) (lf 14430150867) (lf 1728691) (lf 138549740404776))))) (node (node (node (node (node (lf 1335429) (lf 11543273516) (lf 1335429) (lf 1335429)) (lf 26941189365801) (lf 14698569875) (lf 1040503)) (node (node (lf 11879587985) (lf 15033983072) (lf 11879587985) (lf 11879587985)) (lf 466985) (lf 140202699612375) (lf 3350935)) (node (lf 2886000675) (lf 140200551833759) (lf 57731273498697) (lf 3244363)) (node (lf 128105521160359) (lf 1044945627757707400) (lf 139104127393965) (lf 12214919222))) (node (node (node (lf 188423) (lf 13087719478) (lf 188423) (lf 188423)) (lf 106114751766673) (lf 103367511432038939215151126) (lf 2072701)) (node (node (lf 100615985504407) (lf 126457259802696) (lf 100615985504407) (lf 100615985504407)) (lf 855787295844221082) (lf 123709957996704) (lf 3326231)) (node (lf 6778331173) (lf 869298094524989600) (lf 132506789404873) (lf 3514795)) (node (lf 10994736874783114616866) (lf 5436448837) (lf 132507192058031) (lf 15033171975))) (node (node (node (lf 110511187435657) (lf 12482895930) (lf 110511187435657) (lf 110511187435657)) (lf 12282388643) (lf 1794139) (lf 8523735135)) (node (node (lf 6107389979) (lf 17047347326) (lf 6107389979) (lf 6107389979)) (lf 8389107757) (lf 59930162520101) (lf 3375413)) (node (lf 30239321546787) (lf 125908377215173) (lf 8255299691) (lf 3342703)) (node (lf 90673421238059478307602444) (lf 778319) (lf 132507192074417) (lf 1245251))) (node (node (node (lf 1302673) (lf 117660629778496) (lf 1302673) (lf 1302673)) (lf 100617327796375) (lf 139103322218701) (lf 1024065)) (node (node (lf 14966579355) (lf 131956428636256) (lf 14966579355) (lf 14966579355)) (lf 96114251527134608856825886) (lf 9003074085041038983332) (lf 3244351)) (node (lf 127005875364007) (lf 1646665) (lf 59930162339885) (lf 3187075)) (node (lf 3154468903) (lf 132506252353737) (lf 1007699) (lf 105564391079976)))) (node (node (node (node (lf 1335443) (lf 13892943916) (lf 1335443) (lf 1335443)) (lf 62126769446957) (lf 1098999269653364932) (lf 8523800631)) (node (node (lf 10403111059) (lf 16107044931) (lf 10403111059) (lf 10403111059)) (lf 101717107875993) (lf 9371954918371161129118) (lf 3547567)) (node (lf 11476983971) (lf 106115691421881) (lf 7047274537) (lf 3244369)) (node (lf 128104984289417) (lf 745549) (lf 9298226494919463764140) (lf 12886007872))) (node (node (node (lf 1237127) (lf 14228570166) (lf 1237127) (lf 1237127)) (lf 132504104607913) (lf 122609976631495) (lf 14020088513050138345532)) (node (node (lf 118209782210711) (lf 1736783) (lf 118209782210711) (lf 118209782210711)) (lf 1548349) (lf 7181475939) (lf 3227943)) (node (lf 125905424130211) (lf 680003) (lf 132506789388457) (lf 3457381)) (node (lf 102815948431523) (lf 14027432133) (lf 140203773452463) (lf 15436144742))) (node (node (node (lf 7379382255801213173892) (lf 123157785346106) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 837769598262853778) (lf 14832853203) (lf 17114710238)) (node (node (lf 761883) (lf 15436775526) (lf 761883) (lf 761883)) (lf 139101174472891) (lf 13134568224772871192612) (lf 3506485)) (node (lf 56628540153895) (lf 117111747289221) (lf 15906726059) (lf 3482023)) (node (lf 130304812884139) (lf 1827023) (lf 132507057660081) (lf 1695896))) (node (node (node (lf 1433759) (lf 131954281152576) (lf 1433759) (lf 1433759)) (lf 855785096552530070) (lf 1135028616763703500) (lf 925761)) (node (node (lf 8191210140627843104918) (lf 131956697071716) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405471) (lf 108203214755541699262988326) (lf 3178821)) (node (lf 8486322024707295297670) (lf 99135754527527676485877828) (lf 139104127639781) (lf 3441021)) (node (lf 11879702699) (lf 8855446076609906966728) (lf 679987) (lf 13892911144)))) (node (node (node (node (lf 9463472261) (lf 125355869110316) (lf 9463472261) (lf 9463472261)) (lf 106114751783085) (lf 1098999269653364932) (lf 729145)) (node (node (lf 945853788618670227) (lf 17046683715) (lf 945853788618670227) (lf 945853788618670227)) (lf 101717040758936) (lf 6510288929) (lf 3162383)) (node (lf 8338730055520019054755) (lf 106115691389089) (lf 7047258185) (lf 3490135)) (node (lf 8560081976655523119240) (lf 1679555) (lf 62129856897071) (lf 13422878792))) (node (node (node (lf 40134926016521) (lf 126456051843126) (lf 40134926016521) (lf 40134926016521)) (lf 8855234388183685070992) (lf 122060220809366) (lf 139104127525053)) (node (node (lf 828750302635278472) (lf 15034081376) (lf 828750302635278472) (lf 828750302635278472)) (lf 8389107771) (lf 15504023779) (lf 3522857)) (node (lf 125905424130181) (lf 1728707) (lf 1080992019110461608) (lf 3408231)) (node (lf 129205167055019) (lf 14832738501) (lf 62129856946225) (lf 16912539772))) (node (node (node (lf 5167751181) (lf 138550948364346) (lf 5167751181) (lf 5167751181)) (lf 30239992635415) (lf 999920078253867162) (lf 140203706269886)) (node (node (lf 4228112407) (lf 123159664394326) (lf 4228112407) (lf 4228112407)) (lf 138551150198956) (lf 130307766132901) (lf 3424567)) (node (lf 100616656707747) (lf 8412670172895966150788) (lf 1071986469458690218) (lf 3506547)) (node (lf 8707655931444491223180) (lf 53331750363153) (lf 8892402629997261095088) (lf 15302066276))) (node (node (node (lf 3288473609) (lf 13423370312) (lf 3288473609) (lf 3288473609)) (lf 1515577) (lf 105784551419033653416149022) (lf 3162371)) (node (node (lf 106113677861009) (lf 138553901154406) (lf 106113677861009) (lf 106113677861009)) (lf 140200686117047) (lf 1071984270166999238) (lf 3260743)) (node (lf 89464347826474012186542088) (lf 114912455614661) (lf 132507057823949) (lf 3441023)) (node (lf 11745452199) (lf 1728595) (lf 2007219) (lf 125355600674856)))) (node (node (node (node (lf 13221601413) (lf 139649520484396) (lf 13221601413) (lf 13221601413)) (lf 132504104607919) (lf 48934106587159) (lf 8389615675)) (node (node (lf 1252047977422446598) (lf 14228717640) (lf 1252047977422446598) (lf 1252047977422446598)) (lf 94905178115550791936065562) (lf 123709890896033) (lf 3293455)) (node (lf 3020202019) (lf 869299194305118384) (lf 7047028777) (lf 3211615)) (node (lf 1400875) (lf 1925315) (lf 132507192090855) (lf 1736711))) (node (node (node (lf 92918464454789) (lf 105565599039546) (lf 92918464454789) (lf 92918464454789)) (lf 417827) (lf 6510288983) (lf 139104060407996)) (node (node (lf 828750302635278472) (lf 16107823216) (lf 828750302635278472) (lf 828750302635278472)) (lf 4362575917) (lf 15504007331) (lf 3457325)) (node (lf 1026913085091496068) (lf 1459208065542299714) (lf 1925227) (lf 3211631)) (node (lf 1053944579064422562) (lf 14832738445) (lf 132507192107241) (lf 11543969836))) (node (node (node (lf 112161729937549) (lf 109964048269376) (lf 112161729937549) (lf 112161729937549)) (lf 93696104703966975552176150) (lf 139103322218715) (lf 1040481)) (node (node (lf 12819112095) (lf 138552827412566) (lf 12819112095) (lf 12819112095)) (lf 34638576148511) (lf 9003074085041039229092) (lf 3359035)) (node (lf 127005875314855) (lf 127008023060679) (lf 62129722662957) (lf 3449251)) (node (lf 3288719403) (lf 132505178579145) (lf 1007735) (lf 17046896766))) (node (node (node (lf 14026940557) (lf 1736899) (lf 14026940557) (lf 14026940557)) (lf 4362543159) (lf 123710025195679) (lf 3252619)) (node (node (lf 1008894837821472912) (lf 139654889193596) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 140200551866551) (lf 1071983720075411622) (lf 3424585)) (node (lf 128104447402149) (lf 128106595131529) (lf 132507057627309) (lf 11275395112)) (node (lf 16040452263) (lf 14698586323) (lf 134155586912434) (lf 139649252048936))))))
set_option maxRecDepth 524288 in
private def p2472822 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29de0258386922f08ec51646b5922e1ad253ac35b09dd29ce113821700e51dc62c985d88e5f1dc439746998d32018a538c4ad09d529be19d840e94db0a1c30c4a6b85b20c9248ac9150c3129a6439867111d526ce4d986b48d171a2c35a4a67814a025a49bc9370c3129960af826c94c7148426f4a61815a09c252fc60d10791c1e383839494bb19bc47e4a5b833e0a6a52cc9970d65295e055843894ab00d40bd4a53815609ba528c60911f1293e29284de949b269c4f94a4b8a1a1862524c0b50325291e0ab826c948b0d342724a43828a13ba494c14b05ba096a0dfc1f7021e06fa365c601097224a431c434b8696138a344c6cb0d9a1a24345876f0e5e290631785e5099528fe159823d1299281e25b8525140d255e0798956947b02ac1384a3b896e0d7c29184fa9473184c0a7825a946f183413e84430c3128d629281949467009c014825e946314240a78174945f053c2888176922b2454129471588c228220a1c7750e2904f609e8007028528b616382528dd303dc116829106491a7634e87430dd128ae070808700e528a61a6840e944f12dc1a3852309c52896302813706a2138a511c0a9086d28862d285db13f60bec50fc4850ca9287630084b70b5615bc27c86510aae137c0ac815d05e204d40dd4a1b8b42285250cc56b0b3e174a50bc0f501fa26e250ac56b0ba5284e2cf84bd09ed284623d8a0f880610d2506c0a700e5282e23e864e94130ffc2074a07825e137a502c21d00e5280e2b48a01897213724ffc04306920e1a4fec01f017210cc1c149fb8466087c03949f987d601ca4fbc3ed094d27d604381f500e527ce11e82b104a527c625684ca8cf31da433c49ef86ca14ac1b045418a821514264407986e601e41b749ed8c420a6a4f5c5e50bd227a626689e79276094a4edc22113b5279630782e104b9278e07d83268e0b0d1c26e46a98e0a0e52346c68d0d512786180830300e5277e435857510dd2776240865293b704b40c949a585da26924e1c8011396201206dc0db054e0aac06f89c293b30bfc137426b82b60bf413549d78bf2104a4eac3dd0951274e338866f11cd274619089cf85f20bec03949cd833604240ce49cb85d609ba4e4c15b00e5271e15f82c31039271611281350339270e0fc8072938312dc26e49bf8aea137a4dec3b9076e18e24ddc15f033126e62d48072936b23ec2c189b4936f169432849b58c0218e237bc7430ded26ce345876093630d7c21c47718e9e1dc24d7c605068e138a4d6c4ad0a0a13324d5c2f70ca126a600a8333066a0e1a4d3c93b0999269617780729347056c4d0c2f304e5267e0f9899d81be01ca4cdc21b02b6066a48bc68b0d991afe3a786be8e57245c3954999843601ca4cbc76d0e5526560ce819b021205024c9c2cb0572215a4c8c57d0c75263e1ff8412931b03ec05c498b8bf210524c4c3e70bb9248e3018922930f261c110822510dd261e402822f103526163ae8618930718042c1863a90ff21fc00a498187ce0e224bfc7a1116201ca4bec3e7095125ee20080968e5b1d7c396484390861e2c00a497990d603ec471497781f602fa4bac22f0ba925ce3f588a50a5e22a24b8c22f0bb525be36986b092db039c066496b80c60e5434c87690e0925a619d841492cf1194209473987fa10e236ec75f0e711a3e34786dc8ee71dd43b94965896e149427c49638e6a1d6a4b0c3fd086d257e3bb86d78ebe1b5a4aec14f09d91b4634786d092b70ff421a49598802104a4abc0f900e5255628788a6923f0bdc48f47518ea217c24a9c2050b8e170c0ba811909bd254611780f106491a8630984ed0bda097a343c0630d0e1a824a6c12304a52506163892d8252094a48cc10f02dd227649688ab0c9e16842d489190f2e22744a68941129f03d407e8072929b19944514941913e227443b89410945247e14882fb045e01cc022891e929715e426f4949846201140cd49478476096a4a2c12704a5250e0ed81d9021606fa4a0c45d08c60e8a3b5c76d0ed524fe1f684a4925b24b4301889e926f1b4c3ad4935880e17fa499c613095a04940a784cb09da24c639487358eea1cd2369c7750da524b649686528cff08f411d884505fe20a233ec0010cfe19f2496c92d0c9e169445385a1126624d4414823b126218e431e85590aea24dc15788a504a612b449ec4cb12771b3449cc74f0e5d24c644e8877126124d632785a10b521e5c44e82f7060e217c49a8072926f15f42ba880b0252229249ac89d10ee19c4451892907da1282499c28504fa217c17b88289263227c2308469074524be04c825c925b140432785a5114e16a43cb889d0a0a143c45287eb0aea18ec31c892d076e0ec427385dd026a08c4117865300e60c0c16a492d90ee227432785a10aea18e41d18461113d24ae17b82ff05a924a622f84670745249e03380690611249609484ca9247119431c4921852203dc02280b6923f066c0ce810902dd247634486ca92370fb411885da8e170e54385868580021a1c34249198cce217a48bc76d0eb924563ae86c98eda1b22489c0630d3219ee33d867900012446294815f03350e7e1cf8014921f109c2f7825c921b243421f84431141243646b84411145242e21f87d29213232421f88ca920f10fc22188a1119224161a3840e9207240c476850b11dd240e289850511e924063c3827f0f1d) (ReplayFast.packedGroup 6 0x275e1f685dc830b051412f80990172061405d491f8b5612f42ab49198be6275a135c0a3014202dc135804500e524161268b0d0021226648587d4912b1b2436a48918f9611043e9488d8faa222e22187ca910f1814441c4b90bfd21fe12282ff055921ee126824b073921de02383eb011921763028904904f0d0c1ee84630781202611f867c8fd300fc04640c98c0a1392050c24d0802028406480968f9317dc2fe84168f4308ec12e479d80221d9a3cdc333082d1e4e54e867d0d561c1c2b1812a8f230be448f476d850a29323b4c525143901c60358070802b1ecc00a47598f521d623abc7b70ead1d563be87548ea71e1c3a9474f8f1e1d3a3b3c7a110fd1d363d2874c8e871ebc3a1473b8f5a1cea393c7bb0e4d1c8e3bf87228e3b1e0c38e46f58f2e1bd21e6c3cd13dd0e8e3ce83a28dd71e6c375433580660cd2194c79106511d7e018891886cb0f341b24361879a0d821b1c3cd06c50d761e2832d06b90e8e3c983a28027004c1d1400980120e8a008c0110745005644880148eb3221c00a4757912a00523aac7c900291d4e41380148e9f217400a474d910600523a1c88d00291cee44580148e4f226400a47238fd2005238ec80900291bd643b80148dd721ec00a439d873a005219ac33500290ca61948014866f0cdc00a4397872e0052199c33300290ce619c80148d4f1bac35343958e460e52031c72300c5000639180008d031d0c34046af8eb21aba378c7590de91a6e3b4869a8d531da435446ed8ed21bc234bc7670d2d1ade37686b68d831bb436046ff8ebe1bfa34fc76d0d3d1b863b686e08e2f1c9c38b47038e4e1c0a389c74f0e991c463a7873a8e031d3c38045f18eaa17c2384c7570be11a7e3a985f088971c7422543fb8e260fea34dc71107f50e56384839480c71a7c03146978d2e018a341c69b00c5000634180008d031a0400049c9879e2afa273c28f1391036e2738aba802f005c4fe407180e2036a499c50912652d261838b1e8d970ce4365495185222542551c53315452d1e07d897c94f30ffc53c4b458a0a27c24f7c33513dd2d0e14289f284d7091413549e5848227924e2c52f1389266e145899a82a700a40a9409d804e02721fdc32f07f516761e4859c88ef0f1c23b4479878e11e21a0c32b06810cfe195833e8077009401d4039804a00e21aec02b06b90f661e183d887b70f0c1ed409f804e027a5a0c60312cd2a962948aa495e30f2c57849f587a227d2513c605144d28ae1e78a2a8e2b180c38a435386660d4a028c02d00a10136016804c809f00b402743f387960fca1f8c3cb07e10fd61e583f487df0f2c1f740b1805e02c2059c02f016524660fb891882db00c40b6416b806205aa2d8c3d10b6105a6018816882df00c40b7448f879e123a204c33708110d56199835489870ce42614491879e1242246c3cf09190d9619a836486c30cd41b045b387a216ca1b1c33506c52a9e0fd8aa6967f0fa40394b3d895a13b259dc8530a1a211259cc2f706492cde24084a2966b0d7c27b4a7786be29da33cc0010cf21a8a599c03f03252cc628c851d11dd2cbe2c984ec933f0a743bac6c70dbf1dd436f4087810e267a596c5ed099519de000812b0cee1d9c3554b2b8a3e1862594c48107ce12823a8c7750ea12c9e115821900e506be0d782a4964b06c408b49c3848a201414682550156270a591c04501812c86057826e963f12143294b1d889a194a58dc6630cb223f258cc5a90bb12c5e14387bc962b02ac21d4aa990922aa2589c04b01812c462fc8556961f0914586c1b305492c2e2d0865096130ec41de85d8960f15e42704b058a961942581c23307da1762580c1110bfd2bfe0a2819a95fb16942ea4afb8b26175257cc06900ce0c2a57bc5ab0ca12bd61e783cb094d2bce017802d12ed1a76173869d00c52bc61d883f494bf181c52f4aef824e205a576c23b14712bae305860d10612b362bf85d895772aec5664ae984fa1f021abc33306ad2b9e16c832295cb0b34178832295c7149c570c5a50bb52b7e2d0856d0bb12b7624d80fd129e273c2d4865495b70a441934ad9847609f43068519024e2452497c2d9125d2b5e0d8855695ab1ad40ba4ad3814a10da4e4c26f04da029c4e44ad1850e2532567c15b04d92b362ed85dd077a152c1d14acb81d201ca227c44f089a10d2528c60714a12b261db83b107012b1e17a82f300e52b1613e82870fc52b0e397868904a52b0609481230fed2afe24c848513f6176255ec23b129925564aa851f0a1a1fe255dc333066a0e024aac9550fd5287e4e78a1e933308b44cc4ab9860a0c1c0394ab787d2129a55ac0ab017d2ace0a1875a9563011404644e787a20f2c2ed44e189ce17cc2704aaf8a5a1372556c4b715252aae117832495531e2c0394aa78aa606f2552c5f302ba169c27c4aa3846201240cd447387f211cc2124aa1867e2a7e3778a9d8ece19dc0004a9b8bd6109254cc27d10452a5e025819a8d2b1d6434a4a9580960e2a549c5a509ed2a4625f85fe951f15ec31c49a38516268a546c221063d2a2e39a86b095130b044394a8787fa1052542c54b0bb52a0e093851502f52a062568509146229642654a7f8476097a53ec26f030a09d253dc67110e529e6230845687af0f5c1ba499d84e209bc0fe899c883317f420a4411882217d420c472f8bd217b4317872f0995)) (q (ReplayFast.packedGroup 6 0x172442985a5136e0b6417b82fb139e2b7441089fb00ea0fb45108c27143e176457185010a52214460f88450fca200c092864f0c1a1e24420884708e2120442684410c321d6c3ae86d30286265c48784cb013617b4612825a8b93196442c8667107e198c42a8665109e21243c589f704ee2b7459d85a9129e0c944fd85c9090a129a59dcadd0caa2b7413b88490f1612144fd832501f61f0a56ec2f704fa20824fbc78b10921994427866310aa199c41f865910b2212c2748c31109a2b7442284411676182430c8c37180e27dc23e8c390f1621242748c31109a110430486190fca08bc3ae8997143e17644288c1f183a2d124fbc65910b2199c41f866310aa199442788490f16195417c89cf129e27da603c84b15ba30dc3f287630e061d6c39a81430f162124332884f0cc62154333883f0cb221642748c31109a21141ad8441167618242c985a909d630bc4a784ab0bd612b422c842510a211c4302852f094a0f4c2e08c0706dd30de3ad873502861e2c4248665109e198c42a8667107e196442c84e918622134422835b08822cec3048c370b2613ac27885eb029e1094410847118770bdc3294c378f162124332884f0cc62154333883f0cb221642748c31109a21141ad8441186e214450f8c3987da2ea64e78650943f21243c58c271752174c50f85d8975321245d44c2788fa117432a8c27094930de0b887630e061d744cb875b0e6a13a459d88450c12199c41f866310aa13142568b450a722ec4277817310060dd411483d30bb52b76332884f0cc62154333883f15ba30d65a387c298672d14615c72b0c312b7633188550cca213c1f3884b0f162124333883f0cb2216422c846308ba2b7442184a70b4212144e489fb0ad2307c06d88511006140429984ad0fca04945d8872f0e521b4c32889ab05b230ac4104c318902256c1b183e7094e2b742504c2f8eb61d7439a876b09d617943174c2d92c613c260fc84915be307a50fc23313f6171c50f4c2b850228e250bc325142e1952614c2250ba91c7e38f8478984f0be44a74c258296051c4894c238da61cd412f84ef013230861ac843892df0cec4c5426182f225bc1304c1f8afe210a60ec12910051bf626486fd06dd306e309814f145e0da42774ba197421672596cb2d04a530660708652982f02241c14b7d85ee26ac136859316f9305628a812702e9304e1a384109823049c2684c0f8976138c26f858106a530361fe8b4086af0edc1ab4c0b824605ea5f6cbed09b930261fe8412980f0cec26e4c0587fa103a601c03506e930061fe884a97ff026421d4bfd884a2fee2f584ea97f312f42ff4bf7882a006c05e4bf5869210525f9c5a117a618e25f8c73509d52fbe5c1863910a215645b2c12716c92fb6010835297d70d6c2754945847625125f4c4610c792f9e31d856b17a618f25f2c2f90b612f8e116832697c3225412f4bdf8ad6210a5eec63b0c7a15cc5e9c84908c22f4a5edc5750c752f661ff846108252f5e0988139073d2f5625b84fa97a711a442149bf8a5e26fa352c0cd05591a0612f825b0d02035c352809e97a30af441f4bcf83ee2f3a0d7c24b035d2f3e08781bc940b08c450249cb848a272a5e6c14f147213c438886d8979717f42fb84129793118c1f084a8978f05dc35886b30da61b2412d825305b22f161578322967f128c2548485167d275623189d49787117423e84a2941b0a34563826d04de059c5064ba58aba2e925e0c3f90e152efe0558738977b06e408b4bbb848e092419946ed824a08342af8a80867f0db401d833f0dda1a4a566c22b07ca2b325dcc605068e262c2714bb78902256a4c5c5f313152ed62d686509767253409186cd0d1628ba5d8c56516c52ebe27d84f7175b07fc0b44bab8a8a1d4216ec2df05ba1a0a5d4c5770ad2210a5d3c5f509b92e4645a8b90974b12bc5b14ba38b4617625d0c1eb03ca05d2494c24112512e7e2f584ee973b16843274b9b8a4e2e6625f816509f12e5e08d867a972b090451c4b938d8a084a5c8c7a7110a25aa5c7c2f704dd12c65198784823b12c408e4b8d896e148c26f4b8b85ee27725c4c4030bfd2e1e25d84e4970b230c009800900221d5a3cec8b10f392e0e30085750c7122ee5a888ba97032d3c2bd886e96ff15f42c388be96a315d42c088bf917e004c0048011002922ee47788bb0af6004c0048b5096ef15f45bb4b7d828a13b25bdc81b0aea205a5bcc2d90ca1084610682111009047608e84ca96ef160c4774b75866e0ce42ff4b73865e0cc43a847ef8fde002400980110e452dae1698b6a955f0d145574b71868a148c26e4b6f899605d4255814509f12db62b786408f3b00243ce4b6b864e0c8417a8a72969f218c5a74aef82462bba5b4c3e10bb92d9e38886cc96cb12b428484ca8dfb265c37e4b63824a132a5b0c54b0b6120b64168013001200443a94b5f91b204944094b5d83ea16c25adc07f03ad2d66309814f0a1212b427748438012210a5abc2d30c792d56169857d0c7d01561058055038d2d4e407881b0af62afe0048abe96a3004439d4b4f80260044004874e969b188c14d4b4b887610dc0198403080a004c19b4b0d8a92000435d81a6957f0044009871c9087004c00888428f3b004c3ce4abb8342244a4f8c12513e1293603382368c1f183c12d4a1d8b5613da4fec8e30a321fd24f7c3ed0951) (ReplayFast.packedGroup 6 0x13cc1b14c35848e0cd209fc005001e04fa618c19501060662047c3a10aa60aac04780cc984f0b24160887094c309245304c01896e04dc097833509f52fce364876b04a617a43174be78cda2d0632e88ea955b08f430f899f14592aa615e885894330f3c1e8864e93c70ae414e49b9874600440098337066a30f43a6478b80261e2a424c1230fc5210e11d860d12291e2e00880090746093c5ba472b8bc617b43958618867f21243c58c31107e0cfc421884f0cda197c42a8859045e26e422188450f8614cc4f187910dd2254432885a9155126e6618883f067e210c427865f0cda215442c89b91802214c30485050c321d7450c884a937308bc424878b04ee09f441087c305ee2ce44d580f7137128665a08857186220fc421884f0cda21543018be705a6200c0948a190cbe21643648997155a2d14410855917e626aa556c23b04fa2d0442b8c31107e094c094880310960b4c5564c01986220fc19f8843109e19b442a822f0cbe21645a0885710921e2c29489e30b4a2bf442289ab0afa145c410880317df183413e823b058a309a5efc60308252f4e148822d04362b1c0398ba9814e09ca5c5c0a301792df604c80b69683210c332884e937325444dc49e395c616941f58ba8908730c441f88430f8609f44108277067e03ec424878b13c60c945918ac693c721243c5822d043601cc4b3c0a70175210e19f8c31107e21243c589e316fa259c5c58619168208bc116821b10aa01cc32e885918962f4c4e7848508ce117c32a854b10852d06618883f16fa259c4f18b8b0c320cfc3e1829101f60c9442584651682128c1fe83ff01da124417c8bd38f1621244a78b3f166e2114220884c971730c441f833f16fa212428085170a26211442a822f131215ec2b5884308be30d24f1c9e316fb2f4c42b49e3867e30c441f88490f16278c28085170a0a144c422885310aa0f9c1178bdb1312167c2d3857b1086253c22f84a893c71f0c618883f0eba265c3b286d1067e275440182c50252094c2f684cb1096156449149d585220b4c11089e2867f0cfc3e149678c161834303884d10422e2c42c433f8fca0cfc422884b024e0a1c28c8c31107e27544298b7d10b2259c4108bd310ae286456c844108862134606884e97a70b242e4496785ee2f4c2fb85fd1356169442a866d0cc6213c4b3885697a70a34424878b141a09b413780f7028a02ac192884d040a182c2208bc782ea26ce4d9861896fb0cfc422884b186220fc424878b0cbe196432e884f10ae215407d8465143212a46068bcb07da21342208ad9141a20824eac7e5109630c441f884913aa216432f86590cba213c42b885501f6248c5a08bc907fe2f7a4eac33f0f1613a41b184ad0c12211409382870a3230c441f89d5109e30e43ad87650eba1cd435b8997180226b44268c1b06b620842758593135527562568609067e211409382870a3230c441f84430cca186442b875b0eca1d7439a86b7132e26b460d884b104228641468b7d0472245219fc2870a3230c441f88490f162754427866d0cbe199442a885910ae313c4298609067e2f1c30c875d132e212c3018a1917de2b645e9882118a316844d54bc7887e212c426860307fa104c32885a117a50cfe2568609024e0a1c28c88490f160b644e782f700ea08cc07b88210476053c51c8bc70daa1b4c4cb875b099626b430c83ad067d313e3c489b713f60be44fc4add8676104250cc2af058a2ab4401472b8e56132a4eac9d5055e0b141648add10052756618883f1092172442b89d510a6313c42a852707ce2d1c233845f1431313e4ea88530b92215c618883f01f621243c5865d10b2212c2328b3f189b16bc17c86509897248c4254b57810603024eac5c910ae30c441f80fb050e212442589d50c0611945a08b5712fa0ffc40188551246210c376865d0a9620844d58858986330c442549bb851e26ea624c04b051e02ac05e4c47851e029c05f4c45851e244261fc0c101ba02f2618cc31061a199c61f885705aa180c621c4650c7931062e48856987f199c337885710aa15f44914c01980230f624084349873182430c844110962edc4264c3784e217f421b4c318ce2213a50cca19108530be12985ed0999309e0948914983f148460ec4b7180f180426e4bfd8b3e12f459a4be58b3e12f427c4bdd9096180c5f34bdb87ce176a51dc4b714762eb459a4b3b8c022f6a4fccae30f1227e258fc6010c792b7642b884b155b180c5ee4a2185ee0c8418f8c1913e9285e2268b1d17ca193a4ebc521155924fe1af8bbe904f120432747058c0a1c123c4c5a50c9e03b432845c990921e2c33286630cce19644278855107e21642e485590f12209c13b893f045e0a1c3f248278cce1994427866310aa196442c85c90f1220fc424878b104e2c7c4fd48278f121564424878b0ca611c4242847d0902213441389d713721752413c78b109215642808a17108a0f9c29685d910a216842d48565108601cc401805b104e212a50bc60b088218643ad81430e6a285c3284a1f973e109250bc4410c16164c2d2885306b62ff24fbc94f0b52176424e8654927f0c9450b894f093a2c623c4c559107e21243c582fb05f2273c4fd894f07da17642d0864d127e1e2442548419472053c2f684ec8f132124231845d1085172632c88590cce20fc33188550cca213c424878b1096))) (q (q (ReplayFast.packedGroup 6 0x32a629c60b0c122bac46d82f71356314c2d58d449a6318042338d309a8b002400880130e99350e008800900261d626a0c51f0a32229269fc009027534f63058aeb1a6e237269dc351069a0e8c69cc01100260cca69bc5a5135534d6008801300121d0a699c60508d234c62c086389a5f08cc1f580da9a5b169441349d9848a2762695c5a50a4e174a694c5271525349e1a484109a4b004c37a4d23848a17fa67cc6d119f12e06437856b1701348628f851d1151347e01780330871347655c86530ca2122c68dc5a900e5288651089aa9a3300bc01882729a2f22ac4c1880a9a2b024c22b4d13821205a2688c5a509f1343e2348b4e9a1b11642084d0b81321ce2684cac115de1f82683c5f908161392682c24d0eb1252e09a84b71295320e1fe885c87970f2c6414acb87962b2a4ccc3cb133133461e58cd099770f2c65d4c95879632525e9c3cb17a526e61e589b88f170f2c3c54b2187962c824fbc3cb13ed27e61e589f8989f0f2c6274a0d87962832502c3cb14092dae1e58b6a80130f2c004401187960042135c3cb04d529ce1e58a7296970f2c5a540138796004a563c3cb158d021e1e5808695730f2c55c49e1879627824e7c3cb139d139e1e584e6964f0f2c593499d879626724fdc3cb13f51b2e1e586ca92af0f2c4ab494f8796253a4e8c3cb13a126961e589a48f230f2c3c84073879601ca681c4b70af21c1249ec93d04a5340640f82c711fd33fe4e38871058e2012587c34f082124161e58b0f120a00245ba44cf95ba133a67ecc01146933ee042808b033533e6157825299ef17842af851516c533d655f881d0af223ea679c8f7103a23ec0d9c4bd036533c646c8583102533be16886408de31bc41ae4ced85520a9412680cc99d709f448b4ce986b61092673ccb11012094a57ac2c512992866120825a918f043c0b448c3819e18ba45bc12702f522c605182708f9f00ec34a86828c1f08bc2ec43d18482183a1e7c12302e907860f0817687970f441e78a1907950f3e46186650f9e22da1e5c8c70cbe22dc1e583cf1162119425047cf8f9e03ec57a4ce599aa1cda671c6b71987049c13d817695db09ec576486399861b321e8c8630cc20f42670c2c7157b09ec55e49f3824e2d9449d89f299bf049c4f38b6499bb051464643d187a20f3c32788c684f308ec13c8252990731ec641807299b72cc43fd4cd9824e23b266bc7f10a32233266ac99716c91a462f685e104b519e654e8690813b19e404e4cd386f613e41b24a45826216145224cd18ae216140094ccf8c760ef431e43d7806e0f5a307c2e10c1d333623084691059332e02880b899930bc41524cc7875e10423e4c3510f9133162ed83b30ba9330e49c8b4495c314845704cc18ad618fa65fc5a10ca932f6031874499770c9c1908233139d32e62b484de996f153c1524cb58ad620b2659c56b0c752b2e0168327064207cc0418aca95a710145694cb1823619f2657c5770ad22e12656c4ad18562d8a655c28d04dd306e13d8127095a08ec309814f04be1b5436c89970d161c4460d84cc94ab142425681270d1624e45b284cd0ab20cec2ee838b040a2952654c5a90ba9321e2bf856d170906ce0d9856d0b3e155a5d3c5f9174d31f6302898b09b930963828c1f868e262a5e0c60308c218e25d9c27b176509ae005826a977b18045e0494584f625122c8c4c1177916262c4839b0b21306650c8c189837144460d4bb384762eca50bc32b18f9243e1d08a168c2b18544874c0f80523092420c61310812f363098bcc967f2bd459f426b851e09aa5fdc61117f52a861958aa09783001c607432f865e2f024cecc6d133930062928c0097fb0a2c643484384fa210a51dc52314752cce1118b32940318145004a63896e298a5e8c2c317a126fe30089be977b092c5de4b71896e2dc2557c577155d299e2028a6696a72ddc5a9407180ce01c25bfc52717f92dee2ba8c1e96db18045b64b778ae62dfa5a8c56f16a12afe5bb8b7a943b12f450e480f901e2afa61cc03118710f3601983cc86cb00cc1b2436380660d8a649c8c70012324a653c10f02d532962268490951303ec5444ca3987e02ca650c3510829327e0408050993b15cc31d4b97972e094a64dc347082932660338045192f02cc05f4c9588ba118c0094c93918e004c008872699230ebc1f946a5895a141c26540e3855a038c3524bfb82861cd45fd8428991f057c5ea4c8d85d6322e122826c966704cc5994a01868e14c45004bd58a4a2f52644c56f0c75321e4cd815b0436321c00c819486c300cc1b04c8780d2013c4cd4b21958e2c840394c859862013c0cc4c83848a056c17e826c990317f421a4c5b8252157c62d4a8d85a62a3201fc22d007e067263fc4bf02b213e253ac507095a29d263ec33d0e1531ee13880e904d931e62ea85db076602241f84931926213aa63bc2ff0ca11c2621487170e11318e1cd8c6298eb006c0c94c7386b61f4a638c6510c9e03b42464c6f882a104c1db835498db00bc018827098d7065400c819a8aa315442ff4c6982660672523c247148d2e7e5cf842898cf04dc0ce4c6587721772631c3a108d5318612382490e9d317e17c8c5d8b52194262dc4ad0a06132a60cc073139e30641924c59895a140c2764c578096067262ac0490339314e23e8652989712f42cf84fe987b091c0b282709873) (ReplayFast.packedGroup 6 0x1fe42f088ed19b221b4507866b11ed283e0d78d5707fa14641428603058236aa2f0c1af0c12233c304860d035e20dc3ec8d771aad06be3068a89035e17845308aeb0f821f8c3c38481141e34b441c8c37052203ec59b84a707620fcc0348d84986f2984306866f104529862f08a8914c2057c6b584811b0202ac1478c369b032a242f08d6b090230ec69687db0cde1f126b5ca610bc22a2430587d3051e36a446e8d6b05ee366c3748d19014e36026d4c28f02be169429483cd123617ec6bc4d6b8c1634f6337886694c317840d78a890c161ef43f980ab090210dc1fe87f08bc318342f08a611b6933de1b98079007129860d78a890c1a178457587e3106629845c4c66d107129de37481c7838e194a530c7870b4a14a43c48a05198a363465a85d4941f0d7c025852b14ee28741c483af105a121c50745e1951206bc3068b890bc234f417b8d370156366c3fd866d0fe917860d7860b0bc202ac67b828f02be09c453085f70bfa091c2ef88cb0ce219b43a7886f000614a46b54cf78fce19c43fa4b898faa36a433887c48bbf02ac5df8bf7066915862348b4a835f2a2430581af0ac2177c5c482f71a6e2774663c8df0cc623725c4c1af151215843068aeb0f82120407d8b37105e2f0c66345df835e2a242b0860d0bbe2bac3e0848101f6193c25384a30b560ec422f882c8bbf06bc2b08a8917120a1c30585e305ee34dc4ee88dd0fa6236414680fb1442049c68c8b6b055e094c67b88128ac318342ef85611b6b20cc6d9c6651075158630585df1b6615846d84db391ae199446f4db18faa36be33287dc8bbf06bc1438a890c1a177c2f18da91b5e34f42b088330cda20e42d289b705b20bc44108d8b106a049c129882f0d8e0ff430184130dbe333414d856b033e247a6c5c6011b1534f63058d3d0cda235a6d7c2af144220cc3368839136e0bc415a88209b531f043ea8d371b4319b43ed4d8785a6260a2b0ca89035e313417b80ab051a34646c88561016d288617b828d1a3228826b6c6030fa12d2e00480131b0d17866d08866835f2a24306860b1ada06bc2f0886710461204055843707fa21922f0c1af1ada18342f08b4b0cce20ea68fc3e109412d2e5448b4b090202ac21b83fd1a3d369e3338d5b8cde23ea68fc66711a52d2e305866711bd17860d78d6d151218342f084810c9e16ac2d78b4b005e02ac4ab8b3708be119c4164b4b890210dc21d84030066255c59b846700122d2a2f0c60b119206bc16082870c1617842f189230ab2347c46c8519024e24f268fca890c160ddc4f4c66f11b906be6d38869035e270e3328870835f36a46d3886b024e14643058867050e06bc4f4833b10ca24161fe8d64835f369c6b68a8910ca0abc30588670c1a208c05583fd0c06347c21b84131ab6121c23482c505fe09144e181af1209369e6d38dad8ce2199c4744da79b4e36a4160828702e219c44fe88e31196049c1fe86031b5725a44f44da99ada18343058dab10ce208c6d488649b57369c6d58671119536ae6b6860d1b5219c44194d8b8aea362a6d4c3fd1942181425b8bbf186a17fa650c6051941369e3058da18ce2235a6b6c7c50fa2182c3e98d6d181a367e33387dc9adb19c43ea4a898c16181c52f87df0f7623840558d6d134221cc54487ff1b3e2972544c60714be1f7c3dd860b11c202ac6b68a8913430a346c8816713412a261438d6d0c0e1f7c6d08a891b4e23cc28c812713d20cec46a86070c16238452f80ab07fa10dc24d84109b4f181c3ef8d6d1b422354303860b11c2297c05583fd0c0a10dc24d84129adb181c3ef8a5f1ada0a3430588e11b4b02ac05d4d9f81561eec147815f0a5235ac6cf4d6d8c0e21cc6b68da38cce23fa6b6c6071b42182c6b688e09b43181c6d088ea9b3b0a3c0af8d6b1b3936863038a7a9b3f298413882470e4d36765ea8c3504e1366e147815f04e536661f58ae29b2f057c5e94cf7927633da2b0c3250ca6020c0e3c48b00e5015e2b08057038d365611985dc9b270d4409c80c89b2303dc07880729b1f02ac4e54c298a5230a26c6c4870c9d362e25b852116f62cd42e985d5137a362604583f09b0f00443aa4d8581760304054804500e51cee004801100261cea6c1c2d10c7526e600489b88e8b00043a24911940a24426c0c15f051e35e403985fb1aff16bc1e64d778c0a2efc6bb8362956f255c55b4d7d8ba634ae04585d486ef275c2ba8b7b06c20ddc6954d7b82ca13ea6bccc6d1572139a6bbc3fd193535d64438d3a953f2a7c1a049e98bc2178c4f446738ce61f6a6b9c8c9087a227a6b8c03d018135be02380729adb303446a4d6b80820a3c0af827304e2355404380b69ad3010405e4d67955e00226b2c6030829358e4e78654879b13fc1e684f8992b117464a4d618a52169427e4bd18b5612f427f42b197a20ac44384d5b8582356a6afc8df056e21326aec8d3056e212a158c2b110ad356e15a883e9ab315bc2724d578c12182c46d4d558bf6057c27d8c6b1869354e2c98c769aa311a46a14d4d9a9a23bc28b88a89a9f0bfc12282749a9b146c28988a49a97056c0394d499a76138a6a3c4691a6311846494c35849230d2663cc950b56193a64ac463192a0024008833512b5314e66384a89713183430486011a62314c24089dd0c9e0bdc17d82f1106e12dc2d5882d08be100c5c484570126)) (q (ReplayFast.packedGroup 6 0x180c4918de90ad62f643cdc3a300260024008879a9cf3180c5ec8e049cef16142b88b4e9ceb1944739c1f90aad39c630f87509bb315cc6ec4e6f823204a44c3819c9cdb12045ce4e6b8a321862504c33b1411388e4f08e230ca6039c1534931835e12b4284893116c939a600d8ca29ccf0fac2ed44cf84a617b42674e658826104420083490ea9398e091823b04f6053c56a8a2c997f019c2428cbf046d3986167863a8ac311842b04e5f82461ef272ec23d02520acc1294e5b84da2a8c55c4e59854207e40dd4e5788ca2e0a72ac42304bd394e2948d109ca316142b880108b6f16dc5184e4f87320e842c54e4d87320e842c74e4b88821862701c20d1c0535be0ab8d6e9bc314bc6f04e498a522a4a651cca3017936de0178db69c8f21ac40281250fcd35fe0ae8d7e972b0b6c5ca4a5994b21342722c0dd0161373e6e7886a9c8708bc59c80fd1a353906084810d04d938fe07c8d9114d132f6305835b0a1a13ba5e7c4410c12258c53a470f879232f42ce4115801e04544b682ac87b31c3c1ec4b2989022edc5ce8c95165234b41b1487f979e21fa71ec5770bb938ee1688d830c7a11845bb4e398ae2375a1a2c3451c0938de2438a789bdf30c46f781949bfb34ec6fe4d6182be358271ac5fb09723812719c12f032938c61de858c9c5f121c69d4e2d87fa2f7a715c12904f138a6086824e8d4b04a43524e2782b2045a5a9cb7716a615ac40d4e258806121c21b4e2380e6278462e496392c61862040c0870102066a68dcab91a3538862b5891e9bd315ec6f44e1f847608f44104e1d9a8615ac4734e1b96a222ec2b588ee9c33037c1844e178a5a286a70ac4890ca5384e1f38481094d384617f826c9c1f119c2c386389c1b26f42c08c1c9c1704a4395c72b1229382642782db1065381e16d883a8b63154c0fd85b09c0b0e8c0088b749c07145409281749c0321fc07384530919346e3298651090a346a4b6c45312d92f3e55386508487154c5e741a38486068c4f64b6996d22fb65f684de9013117c5c1467d8cfa202408f8a2c99e733cc5c24dff8a66176a5f8c00b00061d52026cbf10eb500661a3838707020214026801917711c3612683348d731ae40d343db8d2e1c341ed4dfd8aee137265cc4b9197137ee36989469bf314c45dc4df786a210422f0c4b70a42298c26e85e11beb00841994cb58af632d26eec945112a2bb20dcc041018105b60dc85910aae07fc0b64dbf809636fa6cec50d0a0a22926b5c04b1301158e2b184c88987155408a84c2812b02546b54b758012004c5ba4cad986e0e0a5ffc61317fd2ab63048aac879709141e54b3d8c262cf255bc131156d29163028a4497ff0a045ff4c6d98da377221ec61108792ab62848cac8bbf0ff42ef49f38a4a36721e5cc6d07950a0e14189f285770aec5564915835e245250fc283143d2cf62848b3c9adf00346b743538c020d4a6bcc28f1af1314e2318c529837144460d4cd399a60d8249ec04912792bae3008aea94eb184453a4d8f851a363a683c5f51a0d252e290894a9a0714846814a45897629123d0c1af0f41251e0d789469b8b18046e24df382e225526a8c4651aa135663008d5899eb131467a4c878afa321a657c575195d231e0fb88c69be301140c94def842a01ca6f6c57d1b0534962c0880e951700440048d248e43119c2c3863e86570cac19884c888ef1c8423b4025805600940148a8b02f137ae2998a0518aa056c0ca4c558a66281462a80729bd3119c31c4de78c0214bc2ba86cb09b92606299898094870d645214de5865a0cc42754de3895a14245b14de18af217726efc405015a10da4a1c1fb1285377663d8a050325376e2ba852f0bad37662c38b4e94c32e0c5308b7a9baf12e426f4dd58ad62d2a4d3c9a704f100de01b8c0e9ab312e46ac4bd98c062f62538c50514e1374e6bd88a2943f0afc4a6443d887a14441ad8a1e9b9f26b443642ab854a373c1554d77849635da6c4cd890ba937462308d3a9b9f03940664935849a24d26e6c56b0f392ffe0a7850f09e21a841ac8bfe967b053c59e4dcb829e0f426e4c021070d371e351809e9aa311846a84bad89f613dc0848bac9b8b160c6c14dc398de008420a4a69972229a255bc601156d1c0638087609b8336ac43549bb82be149460089ba9b7f01046374dbd80960d1c29883869b6f00b405e40cf819e0a7249ec5331b6d17a62f485e512792a2e54584f09b7712e42ab4db987ee10926dbc3eb0711343e2308d0e9ad711542044b918cbe35aa22dc45b172136d64ef8d7a9b570d1c29683809b530d1c2ba852d18f9360605580bd017602044ce4d7b8a5a30921d6c23f075a2a826bbc6030bfd326e3028c9a94af17f461a8a569adf04b40c98215044601ca6b5c66110d11ab633d86ad02a51e6e19b879a9a9734646a5827299b30914152826d194f07dc6534c37805a35ba575c5750a5a137a55bc583170d2a2619f885094c30edc1a9cb7b0aea0d4c0108a628bc312fc6bd4385803200841c241af835e18242f088e514a21f646ab860d106e02ac240843707fa233a507c481015610ec019864f13ba080455b8ab88bc306bc6ab86090c1a20dc3ec80ab14a2178417b828d195617dc2fe8249048e177c46745e1835e355c304860d106e1f642f088cf051e02ac5df83630cd7012c05e45e18c1206bc46781af0c12) (q (ReplayFast.packedGroup 6 0x23d432c88f900a623943ec885310da03ec3d78e1313de317c03940d1919e014c47284d711ee1fe460680d111b5135e02988e50fb2214c43680fb18a6070432c866311f223d45e18d350b42209c1b288db01a21d0c7348cbf09ad0346476812900a623943ec885310da03ec5a3860308ca12a40688b6911ea240c2af865d11f2000431c88a7076611041f9872b1086022c13b8b39106d2d1e3ec805311ca04a4429886d01f623dc66885650cb2198c47c88f519522f0c5e48d350b4226ac41b8ceb10861a242208459168e229a65fc441114d1fe63ec805311ca214c43680fb08ca248c2518b830b0215bc47a8d350cba11f447c47438fb2014c472885310da03ec3d786590cc623e447a8bc3179234d42b485a1160617544e7822f13f6087c65f44d78fb2014c472885310da03ec28084d711ee334432c866311f223d45e18bc90a5e34d43fc85a1024626ac421883689af014c472846512461d0c26a84d718b1384e24284a29c1f03a405d4d6b8c06233a69cc291059e27ac190822d1349214e429866711ed32a63ec805311ca145c6b588a71c260d9264ec5650d121cbc4a64c5d8ca2194c62e8aa7054a0aa4126896c98bb003c125896d054d1d0e3028df712b21d0a429c8cf10a62da602988e5124611943018de90ad634d44c4c3ff17bd214e33788f48433086465446cb8c0215d4365898916d11c8602988e505a6125c3908e270c791a3602580ab156a268c6c8449785a63272029c0530cda23d224ac04b05220672236c2cf163d06f61938321044e2692068c2af0c7901c611e82b704a5014e2368c5d0ff2049c338886d0f5e01c4429823d056a199447b81bd04a61b3c3468519122a10fc2218497092a1f6432f88db114e233c47c83fd0c06317c0e38bf51b2208cc1f5887700a603440618e3708261054234820f15be01820decc5d050e1fe2038c67110da01c41678e8480e319c443687af00e208cc32f88f91c46383a038ce8718ba11b4262867110da124c70782f106461ebc2fb8e2319920a9c0388c5f0ca2194c03e855308a625b4246800f027e06f469c81da9c1f233c33288f70c7a333c707863a9c4717dc7114e8b852227aa744c46116a5317662e87d8838f273c0e34c5d8cbe23e4338886d045e1ebc1488c5d063e0c9c07b89ce98bb199447b8e89106e09f4236867110da0b3c169885310323974364875d18ba14042998a37114d3176338886d045e0a4432f88f90f5e1e441928c5d1b213a263ec867110da1ebc6f98e878cbe23e26f9c28b045e2ce462f8d9088db19c443688ed1be611b413b87af04fa0a1c41b87f90fb208bc2978e811c661d0c633c04118cd38ce0ab8e329d0308bc05189a31b220c944908ac69be719c443682c911ee15d43008e61056a214a612c23d053d11b647688cf1be6229c296846d0aea3092236cdf3114e0d1c30284931af61054208857707fe11b26f9c65f1be61fe4297866511ee15d4338886d045e17542ee88f9170616841d88d351782233a6f9c8cf06ce19c443681af0c0a37cc22186190eca1b44740894d10323a0c742c66511ed3a0e1698b3a9d0319c4436823d0cca214c47b85751cc139fe16c825c9cfb14b43824d6b8a32145c3fc8d6b114d39a61f38daa9ccb11342374e2788be34d2707c4610ad634d2701c32706420bd44cc4a0f8156120421d8a0f06c537c6147824702ae37c46bc4d398ada15fc69a84870ca5334616488f698b318142078b871ab20ffc73e4a418ad215dc004491399a22e1a348c9970ed6290223ac5270b3e175221ec51f0c16053c1ad843d197a13c423a84b50d2207b44894b3f85b21e82579c04b0a560662527c4b7149d284620184351422121c5344abb835e08f43108750807f04dc01f4a1d8a5235545324405880a029421c491387ae244a4f5c327063e03dc4d249578c420a744f680c515751b0607b83268b2f0ec41f8456398de10540028e688aa30144060432f87f20cbc50b85628a070b4c31d409f84be096c06b809e86fb154432843439c3e094a107c349068634e20d4cdf90a6236f4512812f0669000673d800108ca24643018413080210441a38349068617f473c89230a96140c328854f17b2383c31e81a912560a1413b827d10462bcc57441a988ca10441a382af17b2383c2ac83490676180c20984010bfa2464107837d16a606a409487330da2094c72e823b10aa31dc41c437d88ca2f6470786030cde0df4189878f0f8a255c18082d486fb104425483e906fa165c4f089cf05a9165e017800d01723992107c7ad1c3619bc10745038a022cc44818a1d09f20cd40ac87f70a26336a107c86b05f20c4c59f41a989a2132408c81291a1212b438e8e2710310006491846508220d24301841308021c9c73d88fd068617f473c853f068e0cec1fb8919181a15642b9854f0a96140c439881f020223cc44b87b9035e0a140008e0311f1000609482bf041e316c39487330e6a1b4436081c51cba000435d81a90b2e079c62c4503903e23cc19d863d035e0abc167812910b208f470188f9095a316c28187290ea21f7c4f580fb04ee12a41be80c09c07207c47981291cfe045c289814502b2059426887ff158a1ccc35b8e029cff04f408483cc9cfb16043cd4af381f6119425483e915e6273c3284e0f88ca180c70785730f3537666ec88049c17144c7054e7b88ca) (ReplayFast.packedGroup 6 0xc68d4b7580062dd25ebc00318a9178600185e097ab000c6f54a638006298a5e9c0031b212f460018d849223000c48849a18006268253bc00314ed2f260018d1c936f000c4db4999800626625ddc00319752dae0018bd29643000c5904b27800630624fbc00313ed23de00188f68f77000c3dd4b0580062eea563c00317ad1ebe00187ae940b000c5024ab980062daa43dc00310f529ce0018a728667000c199433980060ce21cec003073926a600189a8873f000c1cf433780060cda1cbc003072d28ae0018ac6810f000c04349fb80062ae24f0c00313c1273e00189ce89cf000c27349f580062c9a4e8c00313e9269600189fa92db000c515494f8006253a29ac00313a10aa600189a48397000c29a4073800601ca016c86f05e200b466482a9049a25b2016c86f05e2194c43782f111a2072c5828453005a22fa0fdc3b90821072e00182f1054e194412581fb154e072c1918d910fb52f0e437885505e20b3c47d82cd0cca1f6c32888e70a9603ec718858d076612a2525c441149525b64b6865292af0ae44ab4baf81562eb614680ba9737180c2328c04973323bc468833b06821c546ac83a5117d2e36001830d072e0e741cf864314d21d9c30184931aa21e6a5aec52902be13da40cc5a905f21952029c81900a513a62748b5c941f13a450744c389d2130a2d8c4e90b6111d623a805296ff39240294b7b9afe014a527ca4f00a52bce5798052943b28740294b719ca6014a5b7c4e91b9d2da6688805296c313a45b04b479c42014a59acd6100a52c0e706805295fb31140294a139426014a0b6c4e902d917862f0805295ef31fc0294a6594ca014a571cc8f00a52986530805295c313a466c49bb9376014a552cbad00a50d4e1a98052927f24fc0294a93987a014a548cbf900a5298e6cb805294a313a46ab496592ca014a51dcd8b00a528d66aa8052944f36640294a0d9852014a4a5c94b00a524464888052941713a45284a079b36014a4d0c9a100a527e657b80529383270402949f397a2014a4f7cd2900a50dde1bb805293af34b402949c99a6e014a4dbc9f300a50f361e68052936313a4653498199fa014a4bfcd0300a506ce0d9805292ab2b84029491f97aa014a487cc4b00a5240e60080529203313402948f989d2243a47bc9f900a523d659a805291db307402948e59476014a46dcb7f00a5233e5f28052914f298c0294863936e014a41bcb7b00a51e263c480528f77313c02947b793ae014a3d9cbaf00a51ebe50680528f5b2dc402947a9971a014a3d2cafd00a51e5e5cd80528f232e64029478f96de014a3c1c91f00a51dfe55280528efb13a44aa476995c6014a3afca9100a51c8654980528b67281c02945af944e014a2d5ca3500a5169e3b480528b4b26c4029416382c6014a0b3c16700a505760ae805289eb13d402944f389e6014a0acc15900a505960b2805286bf0d7c029459f8b4e014a29dc5af00a514e62d580528a6f167c02944bf897e014a0afc15f00a514d627487908a5314a402945258a4a014a295c52b00a5149e27485388a47148c02945218a4e014a27fc4e90ebd05ae274816a82df13a40b744fd89fe014a27dc4fd00a513e627c805289ef13ec02944d789ee014a25ec4e9120512de2d28052874712f40294365896e014a1b1c4e906c9034627485b280db13a429b406b89d214d2019c4e906c500c62908052805f13a429d402d87720ef4208400d85e21942001c0030f6e19943d486670efa1e3a005c23b04fa24b409488628007000c005800d09ae00cc018802d047609f403587b30cba1c9c5e88053005e15cc2b787830f5a0b14032c92d1276316a017c02f00c901ae017802d0ad601960358638805f000c005800d005e1ea42328766805f00b41d08033001a000c017800b092619b432f8c630f661c9c2d0873918e100b6006800b000600b43b38461074500b601687bb0cc2197c032878e80d7000c005800d0f5d00b601687b30cde1e3c33680658efa1ea2016c72109ae0954016829301a100b6001800b001a1c843a786710f52135c12a890117061eb4016871d0afa248c3b3402d858219c43d484d70c1a01b40358065006600bc71586c90eba00b43cb85170c3211043d2873912fd00b6019802d13011c865c18003001a2d540a087210efe20dc5f8472189ae09f411d8b830f5a2d543c1800300160034162892d0d9a24e409485190e42156431c87af8c061d9a390c4d7047600cc0188cdf09961ebc255872090db15a42e948538246245241bc031005a08bc413c291032520662d28a0a8ff308bc29785dc8fb3048c28788428f0f0c8c1908221052d1df6016802f131a1df23a1cbc700ee05da390c5a509fd196e21f8914874711a41d144d7801a000c00587670f0e0034001800b09ae1d64338865f0f1e1c9c17b87431a31135e26b8603001a000c00584650cb61d3c330866f00021ecc31c8b831bd215ac1aa87150745196e26b84650f0e00c401787d904e217f45ef44d78f6e1c843c78787006200bc3ec827305ee1eec016802f09ae02dc0068003001603ec32d87588fb31e1c0068743851a2fc2390c6670f6d135e0068bf081a300346db8bf080a7214c43680d11032014c47b8d6b0e41014e068881910a621b402988e50f5e196433188f911ea135c467845d08c634d42d0856d13922c0c6b144d78cc6))))) (q (q (q (ReplayFast.packedGroup 6 0x180c2da851d041a0f3c32e817b028a23ac01a890117a6071431d86391aa234e429c89f3061e31c43278433017d071640a86030ab207140cf860f1aa2350c4ac83b9161e34cc3ac840f027a12fc2fe81168c1f0e8c2b7854b13e631c432784f908660ff42d2853c8b73180c1678e610c7a333c6a88e1d0cba23ac1788d388ac708ec132881502460a1c131886911d2232c30181af0f4e22d4287814f0ac60f3c0ba820b040e2bd436386d30e6a28e412f80d70d0e1de433a83d10c92213c59e8e1b1cc1158e14386b30d922bd21ddc81510d2180c0d78af10676158c6a18d3b041e0ee41a783bb075e238c09485b9106609f450088e7045e17747308529109e26b449d89688b73228c28b833b160a28ec25689ad13a61ca439888d7121a1cd4381835b09d60dbc2c985b90c1e239a51dca630f5e03dc558456395e221a414888150c06158c1d18b411066298c0af8bc914762a441248b05180231d25e4c2910bfa32cc59187ae968321a469488e70676280447185a716812bfe1628252940308ec13e81290a26157c26887330da231fa2b1caf1102a280441982c50ac528064348a0108162bfc14886030c7633bc6df8bc9018202f45e9831d0146056c0da8c01032533be20584b9191f328458285fe9793102c1488dbf01822f4c189831d02b62ed410188eb0b4619744734aff8522180c2b7854b0a9e18dc6df8003187e2f4c4cc82f302b6080a500c39b10d2180c6478a010a9626ac5a04a018c0618e22b1c8150c0634d431c88151a6a21a42b18d2d05b228022b1caf10816205469a825510d20a443018aff0dd2165c5e488e717ce2ed45e98a7701820c942b18189031e375a5e4c6e9045e254468e85d895ff095420582910c06398431d83110626030405d80451b7e03a42cb89cf06162f9c1008ddb11cd2bc640a88690c0610446a882c519de20cc57882d91aae34d46b08bc91a6e280611d827d0522012c50088e3125a002c363855f0da6239c4a3822f0a662bfa6b0c50d0a0a228c50088e29aaf20545788d511a52239c1488be7139e355607b8b2295e335445788d2911ce34e64fc8be69a5314a46944af19aa20b14677883315e22f243018d351a5a34de543890c9a6b15642b7800b11c534b61628d511402238c005855f11ce08bc29985d51a5e254468ec5a300e52bc66a88af10a1a141428588a311c6386c5004af18a023474451804b071634a43748af09a5308bc2b585370ba9347628d851711ce20dc4714d1b8346255a677cd65052217f465980c1008a28ac2734cb38bfa2f4c07b82f309cd323e70e8638979306bc13e86190eca1b4411d8843125a04646ac88e2968f2f4c05f426584c621a4474826511952b5625f8a3b848e17fa4e9cc4900662efa4d3c2d30c062642132c2d30c06099431d4969847a0ad412942658c0615cc6a8863c84c7232c474896913a6180c2da82630ad615ec70e8d51131d098e3fa830d0c062b5413189a711d6218c31c863b1aa20b541508b4684c71fd456a8285061a180c1608bc9109e08f44d388eb096e218c3c486391a362f046388d1d147627d46a8846907fa148447185d91522049c1f88085122a249c044888d04c6099405f4bc98c0633bc0d98d5095ab198456a860311d618e45e08d510b42323c6388bc9045617641f58033177e1f52647c8eb0c0618e46a885a115aa360c42782c10a1e0a140d78833191e382436a86d31bba1b243ad88e31686186425c81190faa155c5758d07194206c4019890d080a1d6256ac50f050a0c343018815057e082409189a711d618e431d8d5105aa168463b8833157a053c56a49a7861a2e424b4c8cb11d2274c6948d2d061a180c4b482d50c7a32cc6a849698b6a180c4b48d510c7215ec4c78e1c92d30c3453486431a6a238c2828d2d102a04a425682bf0c0615ac2d0863b0ca224ac1508833162225a44d34d3591d615d42978b831a66354450d85a114023622696c5b50c0638ec112857d061a180c6968639178235442348adf0b421754299803307e231c43ea8651177e249a694c8e9061a274c4658d350afa34a269acd35061a34a66948d2c9a6b16d430185590aea15ac2bd8e1d11c63544696881502520afc142830d096e218c3c4863d1b1a281416a89e1144e228c48685170e55133e3688997099d34b61868a689a5312dc2948d1d8ca2193c2ea8d7d01da27840f989fb0611346e0b8850f13fa346625b8a3b06ed344628085050f4934161178a2b008a0a440cd82691241340e65f831f05e62f4a67ec2cf18893366515832499a30a3459c4cc98ab2398265fc28d06420c9c1198a2a997718042b786389913180464443cf841a0f3a654c24b1a0929961478a64994f029c0394c8f906638245764c5380661ce25cfc1430e6a2e7a3e7c14f04f608ec0d7825f15da035c5188cc303c601dc3e749eb837a27ac0788a72845b08b4558458983821622016c02d18a531fe162892c98c70ff42ff4c558496093400a4c53978623f432f8c438c06310c47344198bee1062627c6030c7931362348461117d2f0e58d88fa805b21545e1802c8007000c7014c4b800634e2346c0030d1906f600181bc988b000c74541c78006071a61ec0031be530a60018e80983b000c71f420f8006083a60cc0031cb530060018df493d7000c4f54bf98006390a040c00301012fc60018dee97cb) (ReplayFast.packedGroup 6 0xf7e1478b351222012c1b040cf87be033c419805f0cc6239c33389c910d10f7e3ea80cf1066017c40a83df0d1202ac2cb88e30aca04a428284ad0996136c39989d90da2213c72e86630cfa239a2cbc0ab1c4a017c331866711ce21a417b8cab0b2e17ec2fb8d6714ad1a2602f862714760d8c1ef80cf10661f5402f8815058e0a3417b866311ce19f461e87f50246143c344884f047a2454484869719be238c2968bb91c8227fc09d469780be15642b28d7b11c51a261228e110ca626c470043df8faa033c41983df09b7017c313828d14750f7e06788330faa20541ef803309b62efc46544db8cfa228c286805f058e189c46b890d06b6136c09187f5187a28ea26dc1af00be18643b286d10eb61cd448a8071047217b442784db09dd19f614382850fea30f443444db828a38421c8c15f051608bc5518a2b1439033e40a80cf07be1a2434b871909b61f543fa88cb0c0a14bc262827d0b6a017c16381af110a1e9c44688d706c636f44518a4b0a1a0d6c3ad87650ec6210c39a86d10e06046408f867d0cf62a743a086930dde33dc19d834109c60e44255865909d62bc60f6859c911b181429783fd1562228c019850d10862bd408c8cb9082a113c69d44db89b6232a2cbc05f0cb22c2c47544db87be1a243fa8697019e1814578888d121a0ff46508af5082a0ff416c825509b621a45348e09163a32a46ba44db8a5e08bc14889510dd20c942cb807318f217740ff84db03292bd63028c0895e31a5c38c86890fea1f54558c3470c0a36f454bca8706c51c6606782d90e320f7a500c65900bd1c6638c805e8d2f1a243fa8815019e0f7c16c805f0c4e238c44c85290cce196443488eb045e12dc4fc8a008d13205406783df05b21a5c34488e28d2f205406782d907be2a5c02f86970e33196443188ea8d2f017c1638abd0d9a1a2c36386d3024609f411d81af116a1e9c287814f0fb2398c0bb825f0416081c01a809901ae1a5c38c88cb15620d9c1a38445070e106c1b14ab198a6243254bc05f058e2af4364875d0d8e1b4c13e823b035e140430c868911c600c4296814f006624344658a6f9a16097a344c05f0cb223ac44c886287bf017c0e1c66311cd033e13e805f102a189c0e180cf07be046433188e70d1228ee6d688688d13017c4a386891132238c0a2822f0a5e0654516c2910fa90f7e02f8815035e08ec0e1825d128e033c344889911c6051467586c90eba199c434866311ce08bc29783df0c32143445189410fa9267e62f807291330b1c2b2800a87bf017c33188e70a5e017c33188e70132196447583df121a00cc39c88ca87bf08bc4a088991c4a232c64183fd01b634bc21b83df139e122c6a18bb500e525061488a968d13017c331814500be239c34488278cb223aa344c23b00be116c5b888e30956159409489410d9a24e426586670a2e21a4451822f18be23da067c1c3128e051411d805f102a0b1c3fa8123157a28e433188e70cb223ac25b845b11c627f42b28689019e194222dc03106ca2da20e1c05f038621a43138dac8387070c427823b00be205416386d50d9225343fa8a2d023224b447182bb11ce14bc3ea822f052212540ca819d008a0aa41928c7903fe2f4a15dc66300bd070e02f8815058e08ec36a86c9145a1dac370861f05360a740e188c2819f017c3138dad10d2196447582f1109e187c33188e705f626944e7823b102a0b1c16c82bb0daa1b8406742bb80ea213c02f866311ce196447586271b5a21a413e823b035e205412e8947028a28ec22d80d31b620aec08c81230fea0114413445b80be213c30f82c7116a22143d3868308b619f4224899e9477051402f8627029605443fa8b710a5212dc4b283a314031e94662858e88b7017c427861f058e22d444287a70d0619f436386df0536069422d493b86ca17fa474cd030f2f03c44d2477986be1012398c575114d183e25b864e8b7314a427d405f91d2232c5ec805e877708bc1d2c5291a0a2872132c9cf1c2a01ca131ca6f09a1017e02f87d4838b17641bd85d482c3180c6a8841280bf099440a826310d223a44658603035e1e9c44288b507761fd41438123074a0a340e288e70b721b1c36686c90dbe1a2c49c875d0c1e1de402f82d905ee0bac51588eb109e01d411e82b31a35017e473828d0fea294c48687311276238c09e805f014609ba02fc05f0676083c1a489ad0a6e1e5c3ac405f851a28040a2816102ea05dc3ac8205006a349c192802308d203dc02f4a01851a09b20b0c28d028a05840ba8bd3040a0c9249dcb511af51cc63fa850f0e6227f23bcc7f50c322cac28789fd11461cc61a388368c1f17f412382490eb2177c5fa88a3121a2caa0e2c869051a0eec3fa8287102a14742dc86cd038a1a2c49c8c5b079e238c0a28be705ee09b42fe8247049232843ac45b98c0628fc57a884f04720b3c1758e610c7a32dc6a84563814603321d2c265102a23a4465826307761fd4143883304762bd447488cb04c609941dd87f50ac621a40e288e7074a15ec70e43a591ce0a1c36386d311d2232c13188690ac616e44278265102a0acc36f823b0f4e221445a860f07a20b84310814713da0a740cf81a50cea350c1d280c70e1519d61d185370aad183e30188eb0c72240425b8d5118e20e8c3c18c63022606ea0e2c8150fea0a1c2dc884f05661b3435f868b0246)) (q (ReplayFast.packedGroup 6 0x119459b438f835e086445e850b019e1cd43ad8291071e20ac13e866d0cba003446280fb1aaa03044e7804b13ba226c1d3ca4b11650e3e1c789990cba19b44628b4900190e3e1488e3318ce1bac0518249171e09c632e88c4843308643f6852f04e209dc13e82850f9a20ac430822f1c66319c61486ea84e308643f681af05761d6c39a80cf0a1a09c444d43738cb22302138c2710f990d061178940857714bc3e682bb001a19c4332865f10c22304462822f0522072c2ba83250baa16a45e942bb8f9a06bc138889b149622bc4598b29118a196472b88c084e32ac4457422b85162fe2111c605068e2a5c7344219835e143c067873d0e6a1b44347875b0f9a053443081970aea15e4460880d0cca19640918ceb001a231441580fb19a208cc5f241978a1e06bc1438619115e065c45984411af6226a0cbc287035e35ec0198bbf105608ec0a78a6e829b19bc45e86670ce223040068575124622ba0a4c44119d1033e1e283c909d501e6667863d0ae634c202fc2850f89003600681970fea0524471812713fa01e415d88e70432033c02f86590cce23ac4348863045224044e482f111ee213c70f890d056e2452006c1970fea0524471812700be01e415d88e70432033c32c866711d621a425b800d10c627246c6884f1c3e0b644e7814d0c3e0adc0388acd0d8e350c36f8a5b0f05076e11e891482e70b344f5414d8576239c067856d0afe350a0a4c149019e232c30282bb11ce01e42bc88a7026200c44e08c01032e0924500845b11d5052646580cf0c0a0aec47380790af2229c098803113823004200893a80f30ed406782bb11ce15e44658dd306ce1f5401988cb00f2235c1fe83b50576239c0678ca1080a1d645b884bb026215e43028b870292256c2d08e2e829304c43028b871b1a2b5c69d4079876a08640cb87f5019e017c20d86110a1e289c451890d14961d6c3b287350da21f5403c8119027204c43ac8071109e052465e85ed059224520a4c1970fea017c0a2814f1066028c6a7882680f3184410c83b50836065c3fa850f144e228c52587630e060d6c486822b02920cec1b78079029905260a481970fea08ac0a788330c2208641da841b0a1e289c4518a4b0eb61cd41ad890d1196033c15d88e70af22c1c0648173095617ec27585930bb2088c0ed82af04e217bc48a4271832e1fd40a78833028a184410c83b50836289c4518a4b0eb6050c1ad890d19d210a423880990c9e09d413888eb061e2e420a6c1970fea053c419814d076a106c2878a271146243406782bb11ce15e410c805f116a1e9c1e983410b26174c0b985d886831844525875b0e6a050c1ad84eb17f617ac67480d907b61a1c1c787250cb211e20b9c2bb11ce033c11489f50b8e29a41838650829308ac0cb87f502e60522115c61104320ed420d81970fea143c51388a314961d8c381875b0e6a050c369835b121a033c15d88e70af2232c65e84f1095617ac2c980c919d20cec238836f07a61764114822b13ea21a45348655060627ec50c41498c2208641da841b032e1fd42878a271146292c3b187030eb61cd41ad890d019e0aec4738579098a232c44287a706ea0dcc1d3833b01920d0425586ef197a052454e4a279196033c15d88e70af235ea446ca2f06d22d6233ec09918350ed633e87d50576239c067805f0c4e2dc451d83b5102b317c5e9467d91c620cc3ea860900be289c434865911d6033c15d88e70452065c3fa812700be086462f8bd315ca213c03888950576239c62f8bd30476065c3fa814f0a12086433e825f013219442c980b9167a00d4671873c876b08a4668422380fe0ed210cc197050e1fd20e1c223042a01ca0dfc04519b1065e02f88270faa06fc0cb805f187a070a0e8cbd302b629244d14197832e0a1443441bf832e09f4419419780be070c02f8b711682213c0678a2710d208840df88e3032e046409681330eb206bc03886c90eba1f541488689111a074430c8219121a10140198814843330f4110853312821e9410c816e832f289c4348a2d161e065c5b88a2710d2033c3ea8b2f84421a2407b804503a606742e5808c961f2dc406781970ada15fc6a181bf11c6289c4348221139e218c28287d505221a245518951039e228c03988190b52121c587820284cb317c0e3419784ca065c0df88e30a5212b43048a2710d2033c1108b711a221f541488c3d0dd2011441982d90326051427f894703ae1b6403f8711165e17621dac3b507e109965b88a2710d2273c3ea8951133d065e5b88a2710d22d040678221043217542ee85a1032e273c03989510fa906fe5b88a2710d22d040678221026a15e42978b071bc208642ea83af0b42350c132819780fe02140eb81bf032d2dc650088ea9683289c43480cf059a088462287d4966b1b7c369824104b60a6c0a2819f04051d163a2859c961f05145e788d693b3028c4ec4a19909e20cc7048a1895eb07fc0b74aa38a66315a513c66700bd22c612488b093630d9473e49118a5a26ba1a5c531069524261208e70911b140428285170a26228c473804b045e066c513815d139e2544039481580be198c473822f0d1214a425b88630bb6273c1898719810a030234bc4c9095612b45bf468997760c7c07b89ce8cfb0b641788a390482213a22dc45b06ca1e9426f859783e2344a26dc0450339033e02f80cf104d) (ReplayFast.packedGroup 6 0xf7623f800c87b711f400643c9890200321e3c3e100190f16231800c8787119c00643bb87ba00321dac46500190dbe29b8a148003014c44d80cf115e180c1b7800d08ca000432e8661117a218431e852112fa253c18e859f17b50e9e2b78704871b18042c087ac86ef004c00880090dd50dbe33888610cbe19b446287bb11790b0e167822f1889065e1178322829b0d7c27b4053915e0b0c43081970a36053400680530fda033c1e483c306ee156432e8663118a2304301846512020dbc2de82050f9a253c59b829112b22c9c59c8c9886df065c32e88c5029a003433188c108ca0b0c43080cf1202253c59b88b30882146c1e283c3035e1d243a581430dfe0dbc19d842c86ef065c0a6800d12460e3a161c66f032f053400680530fda0d9c06788bd0a52065c46284b71236275c1b084fb02ba1e240394197829a00340cb8441116610144574197917a065c3308860832f06bc06780530fda0534006819705861d6c1b987630e06050c29483c5078634a41bb88b90a2e0dbc19d845b115d0dde11786cb1bce202469d42c38a52186433086590a2e218446088b9045e379c4048d291a761b2a0cbc0cf04ee09f414287cd10560eec430414d8cbe0e9c4628493019e053428b819711710536161833b118a110c1e283c3029a1c041b741979a32065a161c8c500a61fb41b380cf115e0b0c45c852506ca181451284e3138204bc375866d117a1edc25b8a030aee0d846c6801085870e9c28b88c500a61fb40a687650da2033c25b85290cca19c4460886110c608bc4d582f10f4a20ac423857d04fa3974406414d80a61fb451b86711056218461e87cc80a70f141e1851f0f9a0f6c029837506de00d445781af050e18643ad8143067621e41c68799078e0f140a6800d076a10b4212842b118217bc04c82c3024e046c54f42c3922a0b0c4c68860829b0a1c0d786190eb6050c3b286d108b6231406784790cca23043368671117a21841bb886311720bc4093814c88f324140cb445b835e0dcc216865f001910b630183c7078a2e6c23288b31b72103a029c7cd019e110c220800d00a622ba1dac0cf00a722cc20288c5116612041da88bd00a639b44dc8c951a3d0ed6337866310c2230407d83b487b706bc14387cd0df61c0c36987631656110c220800d116622bc1fe83db105610b44628481086e02643d082d913b910b60068405981a0dca1edc3fd015610dc24088c50cc2218407d8bac84471b3438985bc830725145b38b3c829b25a442340cf90f20e343cc83c5078606bc06784ad096a060c0a6800d0446226c28684430c321d8c3818a9f06dd088e457814d001a033c25688b90956088c1d3c66d1179088e73e8575032f1994460414d819e12b445c8197117a053411188ae829b033c0a688c5030617ac1e381af0066226c0e388b3176e22ba138c6930071071e0a48ab31495065e13887cd0a16060c06784ad11720f241e281af032e20ac0e382910fda053c278873d0d6e0f3c331880d1b0e23020e3c197105603ec0a688c5038e121417d8652871f198c46041c78a16060c06785ed038e0c94190899914e60abc3f6880d0577053c115cad104331ad41e741c7817602640c1814d118a033c2f585ed078e0f241e281af05b20be45e687a10fda1b6c38b842d17a222ca0cbc0fb029a23142858183019e17ac2f683c7078a06bc17b828d16720c8410282af032e1fb45a48a73101a2b4409186c70d9a283c0a1868b116610b40bd8099006a25da0cbc2f70ca612144cc4183829a231413b828704fa0a143f687cd1056218461e82f7117a194c336800d01f612144cc8b38829b071c06784ad1172060c1b986010bda15d410c87ed029a2184730884704562cec15782d3101a2b4436386d3032e1f32115c7650da228fc741880c8433033c25688b90bda12ac15d89bf0eca046467c8b3a83070dcc142886104fa20ac3e682870fda09dc06784ad117212ac0c181c78cba22f20c1c9bf0a5e30a42ba812f1802301a067c1af030622e428280cf0e6a1d6c0e38861050a199c3388661118200344578001113630341d341c7843222f40d781831172141406786dd0eee0f1c1e481c704ee0a1c13e87ed0f9a20ac1178c3d118a0dcc32f8cfd001a211c07d8621064a0b6432541c7843222f40e38373045620344d388ae8457060c45c8505035e033c39b89970e7a1b440948e5d168a211c2ac8e610c0622ba0e3c183117214140d780cf043222f439b89970e7a1b4446281c711821994006822b101a1594492422b87920f14114838f10560bdc11587ed024e24c40388559108e27dc572438f859225143f687cd052203ec6aa89cf0649071e0d781831172141406787350eb6086445e8619118a22bc39e86d10c0639ec006843f0f9a22cc62f8bd3038e08cc668882b047631fc40682d3132108660d78183117214140678737132e1cf435b83c9078a316c40687cd0cc61974337866d11822314430800d05a6275451087ed158a20ac09389310b7628c20c1c219117a060c138c66f10c1060e0d78219117a142c06787350e921cf436883c90786060c3f682870cc623043008d87101a083451f85bd1992211a0c1c219117a06bc28580cf0e6a1d6c3e6838f0a62226c336800d04e21f340d780fb030620ac13e866307b623020c1c0fb05222ce40c18b6a87b7292c45788b3076b))) (q (q (ReplayFast.packedGroup 6 0xdc28f86c5042605ea436c86504521a2418989cf05b205cc1578255008a2714466886d06861b1c3698b7d0f4121b64e78045045216d408c8e6f10da064c29485d909fe2d6a45ac44106b6126c24c8763028a1c0c601819290db273c1488b2e8dff14cc37f471b8792194a382ca050bb506f616681bd063e03f415446f78c022982361c45f0f3906ce1b285371972280c2b485570366213c0858c00888b06bc536410981f62eba03dc665107a297c1408109118201ec4798445115a00cc24d88d511c2342c60d444585021114283c4ad029e08ec09382c919be094c31486c70da61d4420f825e888b0d9c14084450e361bdc11d812705920d741298b6716b101ee33287df0212199c43980fb0cc623f403d83e70a5a119c006844d01b6269420283631b56235203dc6650fbe20f41408a5f0212143c33388731182198c47e88ad0066126c46a88e10c0a141c03d8c0904c310944ad41df80e606d42ab416d8c0a105203dc3fd0c0a105443980fb001a101423383c508ba324c47e89a50ad217642d180730aa620f426c816d017200d403d81d7103e0b245d9416d90e603ec006840508ce0f1422e8c9311fa26942b485d90b4601cc03a859309720ff4650883d029e225c3dc862702e202640528727110e05b411c885906162aa412f861f116a1b5436c82d70d921b8438881c119ce13c436182dd06d6098414d81df0425141e07d850708ce00341e2845d080a324c4d285690bb9141e30280fb07da1c1423d8c0508ca101469d89a500e615a4283470587da0f1c1fe845d084a324c21b85690152269403985078b461752084ca5f107a0a0433188fd0cca1f7c0b88705115a2cac333844110e6238446a80fb0a0e21b4084886d07da0ff46508605006211ec4ac8c0508ca10143938d3b00e6058c4674109878e0ff4650803106ca11742128c9311ce2b4c4678ac7021204ea436c03108ce21b446b4507915a110447088d501f6147c41e828111e623ac4868467001a11641e2845d080a324c4d282c90a6e1764283856d103d243607d88f3107a189c2e583c70b8a0fb42e8891b08f61014486807292370ff422c845d084a324c21b895b013202a427980730476049c16482530a0e1b1c40f86d3035a1e8416c8202921b0f1c07d846519260e8c2ab81f9036e06b4482c2d7064523ae47988ad0882238407d88d50a3e0a04313817111d6119c23d83c708ca101464989a50a6e233c2ea81450ab215b411d8d011a12207c56886cd0d1624e40bb836d182123ae1fe80fb08b20f1422e8c930a6e233c47583ed084a10dc0548073134a07f42ea83230ada0abc283881e91d700342ed840513491c1641e82810cc623f433287df0c4e0f9c290866710e603ec233800d08b2113406d8229103e1c1447985191a02141a382c3e708ce14841b2870511a923a61f386ad81fa03d435648e78c0a32e46a448e387fe117442e48d7878a117464948cb8596141a462c65911a923062878a0b0c3122f62b58d46917303ac248486d8a6e21b2382c3c50e0a11742b48c92916b03f4119832291670d1c1d38715002122be301863d092e3332451c3c508ba20b244dcc0912b2328a3e7c66110c9000600087ce887b000421e432f80020cba442c00112ad1c2e000870a806f000401b487f8002285a43cc001181d1a76000869c85bb000416e4869800225aa1cac00107291aa600086a88d0f0004343469980021a62031c00100c51c1e00087068d070004341479380021e4a430c3c708cd20264048252909f0014007813a908f146c3f548338c0e0a0449b882b8502372a413c2b51095203613e882e901308f442547f58cbe03ea3f6c1ff0bb1027601380d301391f560378a4c8f9b2d3c008801300122e323d6c65d11a11e2632f83b48ed32b1448a44a1802634fa22ac4a1197d095e2f6825709dd0e3e22885fe86ef11542ff4001800222ba1b9c0f500e5033e1f480fd0019014e1f3838080030004460866506ee0e3c45e805311360f9c067800111820dcc46283e10ed2269433388608ddf03ec05d440f889a1144207437380020dca1bbc0cf000223043c487a70dde14841f38479001a11741bb80db0a6e021c32a865911891e9e1e383c508f11e661f689ce8f1322f41c7c001071d1d6629183650e09022623d808908f11d261e48b9c8e4b0f0c31f4717876a11e4380c5c10c9d1bfe1f385dc8ddf014c44d46eb87922c5236ecbd9082612041da46db87120e1c1d780088d970ed431e46b588f2119c07080fd0d5b01cc4d2859f0bb51a3607d84668a0f048c64e41c78c22071a254c0290d59129e2af8e0a894b0e646fe41d1852207421d2c2910749128e1788c5c89430a34474449f851a340a24ec61119d1126e3088a4a8933141c5e7449385fe21fa1a0c5330681123e1488d54845b03dc116448d851a1a32001c28b0005121615f8e2a890701a460e40ff892603fa235c49308d50fc624983f087eb124c1fa43ef89260fba240c493091d11fe249848c801b129c006447d894a003223dc4a3001911e6250800c88cf12a400640f981f2003207ec0fd001903ce079800c81eb03d4006446588f6003222fc45f0019117622e800c81f703ec0064463893e00321f1c3e300190fb61f6800c88b7127400643e987d200321f3c3e7001910b624d800c884b12640064405890600321f0c4850019) (ReplayFast.packedGroup 6 0x2bfe0518ae695eb000c0bf828f11622bd437a8a47091e28aa57ac00302fe0a3c1d2806b187a22b432c88ab0c06115457a826d14560c4c6b84af5800617f46e14ae7851e268c5a34a63851e2e2a516c9a317a60a3c05b81d180060a3c0be8045145609ca001c28f03a2298c00180b6877f01841df8a2c910b068c442400380060744147804503023362567c04b017d298e001815b14c5000e0e88003051e2b3c4cc83111751298e05382690dd201ca0e8ca1703a128d61478325188e26622d5c44d08fd0e96147815f14c60e940c985ab008201143d785f70bfa09241238dbf0ecd0e96531828f074a01140c68a350f5d0e9614783a501ee0302503c65d163623fa1d2c7af145617ec50380a7015601cc5bd8a63074a0a3c19280fb15af19b432f88fc959f0a3c0c981d1037d2ad620883af19220d5403380850c0a030405c895918120a340594ab3859e310a1e6c3a30a96318c1e644cf8eca133c3ae48d787fa235a554c0f901e601ca54fc04b189236f41b18976952f100419b4a5f8e36193c0448a5f08f529fe0e082d4854719c46d382a311a229be30186ca94db03e403949b587d201ca151c2af054623bc33088fd1b4e19c4142830d11a21f6c30183b517b23024251841111ba2d4c5bb89bd02520b5445f854b18ee194441c89e1047603e44da891508ce0fa46a64a698c9e194c52fc9fb13c2080470c4a5d8786117c45f4a4b81f20fa400649b588821f6c46888a901f20ed41f484668547369c338860105462d4452586388547369c30086670ce20c3422f89b50c7a0a8c16a44e18246147c48a42a39b4e1804330867108be18f447e83db11a229e4151866111fa19c41ed8a5c868b14043008b511402137c270850d0bf612e41a288a894bb198452dc65311f9293625f81590299292e1da88d081bf037c0394a4988f603cc0654a3b808602e225ecab1097928be1f38466945b0e641e3847d01da1242513c3b512b128861f385d29433087c148852902ba065250bc21b17a5285608c8842941f21bc43589df0c02229a505c60311990d2e09b834a94030d9426f49fd8a4a00c43fd49f78baa012c4f5c9cd15e9277607d832491ef0a2c00188f701ea266418f49d78516057c64649d58af228324e4c23d15a127165e980c080f301e431d49af835e29fa413c82714b912a60f584a88a6314c44d749bb94562b3c590499d8a660f9c1c54483956a02ac241899c937304a415f8c2e936f03ac05c49a7888223544c8c8e1131f0ed471648278cce23fc338882711a926361da88d4904f180c1da86390af615ac4c78c928d8b2354251c603076a18e209fc55911a2235426286c511a626344178827055e0b0443284a305e208a409f86508d8b189c362898d905e23540c18ddd12fb164c5bc4977936e028c4dd496b8252210a026c50d09360d6c026495787ce0e0a4a7c3db0c1d136e26d80728f4b1e9425b8cc50bb6163c1f689cf13f1250e22f83c30f3924de07a8405001924c61f383c9019e20641b9800c924b07cc5da492388f60ec4006491b878618e2486c281029e126247bca2b01fa000a475c0c70e150ede1db846e91af0f2421a48c592860762461c35f089d1c964fa85d88d8703d407e80728d0f15ec6e6467d91a218ec31e8ccf0ad61b0a2a1c12919d50aae2358cc0827f23341408593167a1cf4347817105a62d542a1845f0e4a1e742d08553092e23540ea85f71b9604fc155884a8a871f4432f88d50b522f4c5738aec82f70f9c1c441078502053c28781710c12227c0198107119a149c0bd854316561d6c3b2875d0e6a1adc4cb8b3d0b2619f42ea8205045205d409288108cfb15642be8de31021150e44f84430fa203ec33e840508ca26942a184670bba0f0c6e64543878e0fb42a1467d81f610ec006847b01520f1c1f6845f134a150e039879d0b4615ac2ea417b820e2334019889f11a6231433283c90cfa10ea083c1070eb61b1c019889f0502143c51b87d101f605ec40885790d0e150c46a86590a06234a2a1c3c90426150a343c5f50c0210d446983c91189041e3698281029e182453f889f0e6a1b4c140814f0a1e18242da879f15da035c0838811024605ec36686c90d161d740ba8a2f0c32078c105836b0d0e13bc2788747096619242ce417b824608ec57f41078502143c46188d51b0e234c3e8830d11ae212c3328543020e05ea46bc229102a2b92461c2811b96212c6e288c18cb2234a436c06907e11b1616488d28a87273c2a180730d130f843294543845216a440c83db03ce17641e38bb50f39079e2bf856d0f39041e15e866710ca08a4313860d01fa150c30c8765020e1b440f3454387da003423383c907b62324237844100b61f4443b889e83cf01d43cf887d05ba1a2467387f0820f1d743b5875b0dbe1b4c0e082bd0c3e0904306879f04ba096c14e829b01a6067c0f381070d8a01d403186bb034e150c46146c5828a08a44e786890fe2053c25b865504060f84039468985221f420bdc7d110ca08a407d8325139e0fb40bd864d0019084e1f6800c82f72194114868905a6234c0bd83250cca03ea0bdc86502e6212c114868905a6234c30f82af03820b644e782f900ea21b43f8817b024e23342bc85d90cca0fb20bdc84b0482183412a85b50f3e21f41a186c70d9a1b4c36f868b15da1e844a38929053a23dc069889f00c6)) (q (ReplayFast.packedGroup 6 0x176c1c08e4d0a96083a174c4c10bfd0afe0108c7484d314cc5028bd700e609a44ca40818a660202134c3eb0709099e1a48c171ae107461128aa2837f16042b780108333117c23e418d96d212dc290836109f9062e26289ad00da0cec4ab417f8cde0a8a0bec0f9164505ee2fe84e682671aa438f4081809605ea02cc0c7018a21a2011c023051e360401180ab051e35a452b4039808a03e405f40238006219c16080390006219c147813311b2020419d8023001e091c0ab80591c2221340c584ad0a0a05f463681190ed905f609988d903160a3c00188670072008c0ab82471c2221340be881302fe23720c5c023048e055c01c828f18f6000c43383df13d1008e04080390006219c14780231162016460089e90332064c11885c713f61942011c15f004602040c58333069223220c5c039051e09246bc804517150206040818b11ba14a429980228317000c69e417f850a08f4032417d80720a3c45880591af231ec5998d6f0e9902060be817f004600e46bc8045051e057c5328081018105fe2fe85f7082a23220bec03902fe05f46bc417f80960a3c0bf815f19f60e2a0bfc04b06c60e1a0bec5f70bfa0924123874d17ea2322099c133153e2322099c36115c6008e01c80030046219a01cc00310ce198447040238066008c33886ea8047007401c817f0c8604cc1608285003a00e430488c902fa1d943688253023201641478c3f004505fe304828f047217b411e884d1c2205146a984ed0e6a1d6c0be88c880b3010402280590e99008e00186710cce19bc46f82a317b229bc2518023019a2ddc24982d482fb0a14333861911be110c337860309460ed45ec82a30af615ac3cd4133849204cc6bc882682a732f453a84b50ced04ce051828f008a054a00ec00310be00741248133008a05fa099ca63003901661238d78803b000c42f801d0cde22a200ec00310be04cc00e86f502fa008e1238df1046235e200ec1330006217c2da8171003a25cc297817d0006217c160800310be0a1414780410316202c112819302b6182401c818d0c321d9436881bf028a12b43ad873509da1d744cb814302e2227c05e88a10b26202c25688750f2a0264053826704d201cc02c8023067630bc2648541024215640eb84c30cae11c421381d107f21e4c23f84a31155074643a8795088e0e3c301879311550636020828f031a22840dfc9d3113d063621f8c3f14da03020c5c00310be1e5401c8609051e062c11c823f0cfe35e452988a1031a10fc07c8d70831b04a415f82850e5618642b387650eba2a8436889971371062e09482bf050a24b43668939168a199c33885591156128c44f4133803a14bc0c6818b115a04cc2fb85fd1b86227a0c5c0030cc2217a099c28f0006217c6bc867101e703e4060401d8006217c14780f3008a08c40ce89cd0dea19c411880f907da0072079c00310be0a3c09981bf014e03cc05b8041031506fe001885f051e2814039815b18d6062e37a824702ff35e40bec661115904ce001867110bd03960208c688073000c14785010a16143428288a910be229401c80e502661bd46338a05014e02dc33880f282a702dc33880f88267143428288a50146140428588a901ca0a3c05e40e58072000c42f828f0082011437a8249014635e44568133023204d40be880b04e60afc16c889f12f6030c072807305fa211411e8621053a1dd45a14133808200e437a889f014609244bd8a7d008a0a3c09980e5032a056c039413384920a3c502818118f500e6147824702ae38cc63d8a0480070a3c01c81d10006062405a81be825b12442268101945601ae1f68466803b00743f440398072266c1478ae7014e01aa06ac2f5175101ae4cc8073033609a43744039874a000c1478039091a14cc1b1806b171603541c18101091e28ac1fa8a47072d04061d2848d06c60e0c07d83e9145628d206ac28f171614cc0018c0101aa2b5c17b8a4681ab0a3c583406b86c6008403588d10cda03ec589406b9a4e2c1c247838307620fd201cc003074a0a3c01c80d5020204dc0358c3d11aa197c5834101800605fc0c583a5051e1d9c086812d025e28f40358c3d11aa197c07d89dd14560fb41df822c81ab028c516403995ea0e94019800302fe062c1478bbf15fe00e409980d5073a1c9c17b8273014e0bdc1478653064a11fc07d40d5874a00cc5df8aff0d4a14040018101025a04bc03585b5187a1ee444b881f11e61154157815301aa21620a9c00302fe0a3c64640d5874a12b4220835b0c12000c08c830d04aa05c411e80d50e5226b45a2833d0aba2b9c38580990c49035611e84ad06b61b7c39a8a7509d607ac0a986af0dce1d042ce8623034a0a6c61280d505d11a9600183a50e9a23840978c3d00d504ce32f81328d2b03ec4ee8213145504ce07d800303160a3c4ee8b23145500e657a828f15ce2c1c1d2803308860264001813700d630f45df817f051e197c4708455007232cc1898dc30bee09b201cc3a5187a000c09b88f3095a0d6c099881f112e16d400e818b0a021824147817108aa0c9415782d914560bac03a87e910b20f4c11e86250dfa00e431181a50aba0a6c35289390dc900e61ad87070d521a5439f803906ea1bec5cf8bfb03d6167237ec33d0ace1bf2312c62507f21c22583c0fb01812bd6001889f15fe2c1c37a813715e92c1e001812f15e9) (q (ReplayFast.packedGroup 6 0x454400827d047618340bf8619122a1d6c3b186d302861cd438187bf030e11841da8469101e14fc1b980330cda206c2d083d510261ce4497865087ab04642a08805022a200430688070f0210f40a9835b0fc2040c2398987052219dc38583d511690dce2308469101e0ed430183730cda12320bfc81f0a82201428b851f0a36143440b87e11036169c0bf46a5876a23a451746978a16141440d83f9102d19fe32c881d0f1219fc2a088050cba197c40d8a2f01f61efa33fc80b04ce19643c4881c89d70f9c1e487490f4e13ac23c45478a8e2eaa2e3c5a10aae0a8432845418a8219c42e3866f103619fc5a983db0e2e204233fc4a3102119e62828c2b135912ee25d824b0bfd124e1b284e309ca00c42c642678f7e099c40d818704d50f2e55a8466830f2f7c0c388170c060ffc1df8638830f180c133881b0a360d9c249836109a60454400860d098a18e42ac827d0c321d744cb8411067613242568bdf0bf22f643018115137a203c1aa854b003613f426b889b030e14f2133c5b50796099c157865797b22d4c31f4267879616d41b3849306c2134c08a88010c1a09f45c188170a2e2b6430c87e10eba265c32b881f0cbe2f6413346578c0616d431c855916a61c5419d869687971e0408a88010c1a124c409881d0796205c11d84d30a2e09f430c86250eca1b441298659103e048456c87e10ec61c0c1b38361100e2464208833b16fe0d6c33c8cf68c4b0b2440e462388e2071a1e5c81d09260d9c1b086230f6e0f2a311c115100209f430284931026126c3ad81430926204c26986670cca201407d841308f60fdc238849c892738b440e84930cc6206a249ce2d09262072276c0f704660232249c6670cca19642498805103e0fb44e7871a8927199432c849308f1134e22088130c46134c276462388860ed440e84d389a60f2a276ce2d1039134e408844110261efc22183670792256c01983c909a614ec29c8aa908f60f14275c45d101d134e1e4864e820b0454400827d0c1a040c082894712fa13b2249c3c9103d0e16306850f12c6055e306850f12b9050607d810906420c9c17b82f51456022c5258ca508cd045640881150282207c0ab8a2b05e60e1432e881b0cbe0ed4361806a870b196440e4141870a04540a0881e87f3180c5c1852d068e11a42308a03101d05060ab81411036055c1fc89a50f7e055c078896687f3055c19287f50f7d0f7e1fe83de8797196440f4385822a188a0a0c28d0f7d04560a081151022206c1c2826b1036055c4d5854b0cda128a1c2c81b101e0ffc135860308c22f042c5841709a6323a135c6631039050608a88111036055c17b866d0cc60f1440e8603137a128c53783b3082e119c18d80fb028104560ab82f7102209ac40e83cb092631444078665070a205c08a83f889872064361847c885f26942ec438582ae0bdc1c281af10c6317c4d584ad0b2610ba1fcc65318be0f8436189a5120904560ab82f70ca611c44318577070a045473e8d2310160fdc1fe81c7102504560ab824518be0bdc4318653022a0fe43df449384d620740ab82f7070a06bc302886318be26ac40b85930b4212b44078665085f218c38d86c3078a28bc409804d10150f2e408826b103a055c17b86530cca0f6a135c1570b6a0bdc1c281af0c0630ec431848d13560abc16785930b42200c0bf823d102e1414256826b05aa2f0424384890ab2204c66f843f009a1f84395880b051613aa16ac60316a6203c141c4690c7109ae24984a282af20140ab86670cc219c4413866f103a206c408826b0946200c2ac8abf16a60a0c4a7415782ae1efa135c6610ce2209c33784a305fe130a133cb53094505fe2ba8d331782203a0abc2d5048a1f841478267102e10bc0ab817f0c4a09ac40f89d91af21c741188c6684d7099c40b87e104d6202c54f881084d720140bf87e1085e056c0ab814505aa099c40b83cb00460a1424d865f0eb62aa439a8cbd095620441358a250e391896402866f103505fe3f08267102e2014297817e8c47197440f442f8fc20b5414782450c4620121e5c28f0a4a057c45883cb120630c2133c7e1051e0b5412288050c4a202c133815f085d099e40282670b8d0eb61298c2f075a2cb2133c7e10046106c1b186251016012c14782d5048a276417f8d79148e1c7413388108c4b201416081af0fc2008c402828504aa201c33f85ed047e195c312467f835e1f840118441100a0a1428b86190eca1b4412a880704a6048431284ad0caf1264254804c8c4b1f8414782d5048a20140af86239c22171e330881e85ab204440282d50a83199c40e44eb82322f5216ac8050ce20b5453744c38ca6124e1ed8b52891b18f4744863a89070f9c23c44818a562932217c6610cde207c60c881a884f12ec2984385850e0e143f043f9851a000c5e9816b19a203544d243f58c0224ea1efc35f0b4a256c0758480877f15bc69243a581da16aa1c3c4c51a1200021c2c0030f7d0dce31b83a113f214e43c1864f01da3964089800f0ebe043c4f9842f0b560ed4204427381562efc1fe803317ee10dc61a8a53147a120c0fe80ed186d09be1208884828317f420083fd1c8a09ba07fc14106e60c9206ec32501ba391407f80cb08ca115a0a0c0fd0649013e1458273064a391407e80dd000a003c0a0819317aa013a1a4c2d7063d0bf629983e70dfe) (ReplayFast.packedGroup 6 0x377c22b847b01ea032a356c04f0fb6131441b8639063a129c44282d315d21ab42c5854b13561dce32e87de8d5b20dc4de84110fa10f8e1f18466894f20dc31c8837063a013c3ed86ad059e1f0c11e87730fbe129c3dd87d6894f0b4c08282af0d52129c48086c3025611ec1e488908f7720dc3b987df009e16042b78b4b07b611e404483f30f761f423b9c04f0cba1f6a356c8370c790c763e2804f0cde1f6a06ec2b300c9013e38087df0cc21f1441b8833059e1f0c5aa810517061f5c094804f0f7a2c5c51f86c70d9a24e406e83e708ce1b0c18e8391095a2d1455d855907ee17643e885a302c10e461f385210d59037638087df0cc21f1441b804f162e20cc16787c316aa04143de8b830fae04a411e82af0a320e42027c7010fbe19843e2883716aa04145c187d7025220cc16787c3047a0abc0d7804f1cba1b1c3668773127203743e58517072324544488e2d0fa1037633087c5045e18841f385330dfe176c2ac8593168a1ab41c8847d0fd21f02027c837170609dc57488b10e021f7c33087c5045e20cc167883716aa03d407e8313009e352c2fb85fd049218e454780dd1ba922c638087df0cc21f1441b8b55170609dc57488b108cd013e11780fd06261b0c4dd815b009d22c611783ed07ce28ac19280ff143a116c0ad8033009e32044dd488595d223dc58b48638a5e2fb2380c8370e0120ce53787d08e0320cc2bd856b16960f6c23c857b0ad62d2c1ed870090bb15843e84837876a1f42419c4a30fa1207e46b87d0903b0bdc61d8c51103a2d2c2288b1d17be1f4240ec57b10061f4240dc6670f8920665668104902f0f243074813963e32242b043d786b60f5a408c5dd101f15e4082480b91b220c456c87f2900f1824538475f87ce1d7a402c3c914bd200e30182828aa7152c2a9863b0bee0a92400c65911e10b3611482cd06451fd641b86011706374453047e988e20b8432547e187ce1a323dfc6ad0bba11f41ee89a48f770ffc42e47b7826204123d2cc9b182617f420083ff077a2dd23c9c227011a0c6c462478981a621e23c1c0130012004419a4781897e0ce2309c613184504d609a81048eeb176c662876d87e233ec034808502df27340b7476787fe39dc68346eb81fe1bac329475f9552003239fc24105c227b238fc2cf14dd1c7655c81048e13257c325446b87360e842358cba8e0f08a408246fd88d22a3a37dc2cd02091bd622c84668dd70f844cc46e581e203ac05d46af93c2194c32880e70b620ab20f9c1f30ca11a0e37886828cef24cc082421b852219dc5e982f904360c7a355c321064e2be407481f300e507de55381bb03ee13e2354c2af05a60194082469785a6041233bc321064e0bec4cc462580061f7a2a0c2cd05a6215a283c50f1065068e15c862113c6068c4754495855e141c2a0885f0c4a0ed4221849505a219dc08c81351086147c3f3467784fa20fc11e8d0f0972217c1da84430c1a181426f85010c321d6c3b287630da6050c39a86d10e0619dc20d866d10b61e34262886f141e14bc3f3814f0cff2e5c351809e8cef217c221885b0f1a1314433866d10de283c297843d0fcd189628386050c71150628382af068e326c2fc83fd174e032443385010232210c21f83b51825141e31b856f0b0226245a7449590be0abc30184a30c72110c68784b9092a139460381190a02210a24ac6030c72343c234885f0946110c1578495023213642a0850710de146c42145418232217c157850d1085141e1b7853709d734ac1f844d38176327c05e44958c0618e468784b910be128c1578105088609f411d84e10fce26fc336886e88e720a400187ea884f083c20b43f9825e109a1efc65f0fbd0f5613e882f08aa1f4217ec23d09c10b5609484d0820b204416a881d05fa04141578a6f0cda0414157848c877f193c32882fb08fd0dce50b8c4a85fb0414301862485ab0b24082c105102109ae20083fd0165061e46183de82ff114c073847e822b0d1c29189c0820b1504402867f103e04140bf8187022a206c33683b50946393c09582f9176a083c208412b8d8611ec23383e11369045633f881f030e04140bf88170a82201408a88010b6a1eec0958bc105aa168413387e116f23772133c5b5130e14cc2ea412b8cfe207c082817f102e061c2a088050f7612b434b85b50c06123408a880104fa08ec2ac8b530c6e337c1ff87e1082e0cec26487330da2094c08c812a830f19fc40f810502fe1504402881d0cca198c40d81870a421e9443182fb1349061e2a08105103a1994331881b0cfe207c275881302fe205c08a880106c6061c3f0898705f9061e13e860d0a0e2b620bfc605068e05fc40e86650cc6238c40d852d140613ac1f3880f1b5615dc1b189b082ff0fe440d866d0946238c1df412b8a82201440d89870a6612543df41059016099c33f881f02fe2074082812b103612dc2a088051016134c08a88010476199443183c508ba0bec4e7880f134a0fb43a483a312aa176c1b08b7f0a0234243b4412b82fe09aa082c17f103a198c40582670cfe207c40d8115100208ec13e880b09a6143448a817f103a061c1e2845d101e14fc3a485a110260454400860d09a609f428686190eba265c3ad87350da6201c3c081050c9e194454e847105b21aac0e38aed02560cbe2f5832e830f05fc332881c82ff202c269867f103e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23cc41588508c5b078c00c82550e521d6c333865900f619f40c1862d16c919f61f3886b0fc208a422e83c515be1cea283c46b0c1a0a04287814f091a19f43cf80010a0e108c358467d88d61dcc1c284ad0a0d11ae46882810a1e18340a7848d0f62000447781e3115208ec1a388e3059211ac60f8131020a19de4a686c708471b4c39a89af084613c2098c5f10c0a03246c981310c8b2a5c20a446b8a1e0e1423588430956041408c80c90be315c42c288be8a0f233430682810a1e053c24681e3113e0f9c2968389006a05dc0bc8123040a2042235c2c70fb109461b181e3029e143c140860d04a21ed446f88fb091a22ac1f3800111e236ac4694001967a049c39e868f0d6e0002210caa910c1094612888dd03c6006411d82a310de03ec2078855084223f446883b50c061b2c251847b055e0f6c0c18e1a881f2acc468435d99122972128c1e3029e0a0430682510cc2103c23583d10a0e0d74433884d1cc2180c46445078a1e123442f8845059e29bc44f446b8476078c0a7850f0502183436a86d90d921c4459e846b091a229442f88b1113d11ae43388d9103a1804458867c881f078c00c840f10ce1f841da88c8881f078c1f3823b06c6053c28782810c1a103c23586d90ec226bc5768619083e19142f88865095a3702235c14f0d161c443dd8b3d10d5108628782810c1a141c41582e10c421b5c5e687770842192a207c1e307ce0064321860d01f61f8400683b508be11c424880ed01ce1a1c207884b10560b843108708881f0b3c15385f71cc1094612881e30d8a15642ba857d0cee23ca128c251081e15f408285750ab2078c0a7850f050218342468933114a386c22f83db0905103e0f1814f0a1e0a0430684a3081e11ac5c18943091a227c1f38e16891b0d6c616849a88d7078c25188cc881f0954401425183c60944464435d8ab215d42be867711b1094625187170ad615ec1ed8d4483c7078c221843f0cca19b412888c91142237c46e835d055e060c6d488d886bb180c46e863b167612342ac893311b10946350866d03c61994338843f0886053c287828102e21834207873d02ae13c4255835906ba1be4353825110ca227c46988d115d6361c5c1860108d62abc22784a084a3221445a88ab04a223ec73e844f195d22d611d814f0502183445886c70da6027a442c4c510be21c443789df1cf9103e11d84c50da21a3c12f8099110a103c458885f1b6a21ba207c3fd0c0a22ac47d8347183e10dc2078e7c9163181440e863b191218f42ba8c4c910b219446988d1103a2cea350c65f0cda095435088cd10072cf409f8ce48d43197c33686650ce2143c140860d0d420264401835910661b5436c86c90e22055c59e85ed10d623cc478860312b6121c70d8837903a18ea419c14f050226ba401c14f09e21cf434789ae8d430ff432f866d03c6199433884430032053c287860d0d4213c439e868f0d6e20cc21b848b090e10e4019883710d623c44778e1b0c0609944d288030c762fd407b887705a6018241bc50f0502183412a823b09621fa2419c8f30f721fa609380008d430ff4610443d92260412128c8df1156320c46941e38ce2197c3f4875b0da60a0428787351082053c3b9843d02ea078c306874304a21a8406b80270eca1b4451f869c887b048c128c43d0fd21d6c39a86d30502143c420814f0d42035c01387730cda053c28782810c1a0944409c1750e86078c031443d90261fa43ad873502ae12d42f684ab029e0a0428786d30d42009c3068de50ec61c0c3b286d1028625341298105023219ec351809f087a19943368cf5106623ec6c3886e906720cc4558e7d11a520ce7418aeb10bd204e3f4875b0e6a2cf4409881f8cca23c2409c7e90eb61cd459e88130ce221aa409c8130fd21d6c39a8b3d0da60a04287884105b2055c2f687650da21dcc00c881d0cda053c287828111de2054191820504522bbc0ba481d855e0b4c4a6810490271fa43ad8735167a197c47947e98a1e0a043068618881f103c657406380c62e4a3ddc6010aea2e0c29683e70ba60f0c22f85dd1c6a254a3b9c50f050218344d94673878a2e122b0c86710de217c1e487490906109e3d381e188ba2d3a00cc019084e1f5c0f08182884f00643ee86630fb6109c00c81e10fba08ec28782810c1a196433387df0f8a1584363875b15a218643e881050ee615e46bd88908ac300643ee86670f8a19643ef842703c208ec0a7850f050205c430682550da61cd412f815709e2026425583590ac21da408c87d112221ce463987ca8ac31dcc21187d2884f00646d741e185921f7200cc14f0a1e05c4306804f03c21b6436987110eb62cf42788a370cda1f5c1ac87d10f961f6c296801883c3013c11d8281084e1d6c3b287350da22cf43eb86010ac21f0c0f08a1f020a37b433941e18502109c3b286d10eb61cd459e87d70ac21f0c3e282cf03c1158651f8b95020a361c3e244278c1a053c140823b04be026451c82d9009e143c30c8a370cda197c48587d10f961f6c3ef83fd1c4a180c32885a10ac2109a3b9c9310066207a1c2c2810709078640987d080771a4c01d869903c22a0a356ca97049217fa1efc04f07be129c3e2804f103a3682253c671009f35b4027431d88ca11ea027c04f0fb60c7441b84a715d218e435687d70b0215bc5a5877307b630ea22bc4650806) (ReplayFast.packedGroup 6 0x13c41ac86d50d92196400c81e301f6022c01282070446003421d83ed015201cc4d2825106460bb45ee885684a30abc2a08abd0209088e0f1808b0cb2081c306850f029e08a436c871109e200ac0ab85e50dae1ddc00c80fb004a11c4202864b134a0b6417182e504460c8a114c6590032078c07d808b047600940a782810c1a0954258825f147220ac04c80d705b20b8c10382230646269410f84050ebe00cc21d4223804a106c0a7850f050218341578541020a048c55e87d90d8e1b3439a868b09e205d40bb807706d61a0a103c8fb081e21520ecc01903c603ec045823b004a053c140860d079211ec00683b103b228e416c865283b30f2428786d90e2213c41ac88d7190210d422785f51c0a1d2446841838032078c07d808b047600940a782810c1a095447988fd030600341f380330876026412f86d50da61b243ad807b11fe22c446a4183811623f411d802503c60a0412a840508ca26940c186d50da61b243ad807b11fe32bc30088368307022c47e88970f7200640f180fb0476009420d814f0a1e0a04306825514720b6419182af02561b1c36686c90e6a1a2c3ae84f10c3201ec47f82d30f760414456836b176504ae11d867e811719bc095814f0502022c59e8c150e6e16ec66a408b8cc619740a782810a1e04ac1e78105047600940f18019011621c4435842310c9022e2da80fb030623fc47883c915a611ec00688f907622e142b88ac70e36193c4e785b101162d6a0c1c5b50432260c479871b0af20f244e782f9062a193c006807f0b622d840ec412b8b6a08ec0f18025029e143c14086b10da61cd432e8bff167a0f242328a0710e623cc10c86011912333c649402583c6053c28782810306081c33783b702560094433823b0432088c3588735167a23643008b1f1912333c22f8d4484470f3c60a822884330b4c40e8219020905e607d83b5094629bc2338559103a0f4c1114025830604ac0f18179004a29bc169867c804b143c140860d076e00940a7848d056e060c0958251130619f2128c60d0502143c0a78179091a060c316825082f305e40b882550525108e24a8a6e82f3060c1db866f03c600640a7850f05020954283850301f6219c2118179006a328a281c5070306197409583b70cde16d40f18019029e143c14082550a6a108c0bc80350cee21cc05f80b300de03a41f0865516c2140a33bc3b70a1e053c1408535084605e401a85070256060c2da801902e2095405f80b301d20c9419082d30fa914d6283812b076e060c32e866f0b6a078c00c814f0a1e0a040b8825510ce23843408179006a325c033867705a614d2283c50f05020edc0c1866f03c600640a7850710ce03ec3408179006a0302340c01903c6060c337886701f604ac28782810d621acc36987350d92055c42085ed05b220741904507830604ac28782810c1a0edc012866f03c600640a7842302f200d406080fb079e141c000886b0c02289c4324423829e143c140860d084504ae0c1820711be04ac33ec62d020919de03782fb0faa03fa316c14f0a1e0a0430683cf08471ac42118772825700640f181830cde081c43880fb0cba23fc46f850f050218341b1814f03821234128862d02560c8a316c0fb0af229cc18a86888af30c9c1908227139d0ede0c1866f040e078c0a7850f0502183410683b70a0e123446f4507820a143c246886705a629bc46443b783060834082866f040e078c28783b70f1a21c4000886b0b06140e2518864876f060c1068105040a1974103836303c6006428780fb04a20c8c16c812b130629bc287828104762f3401582b780022332095c7b5115623fc4e782f900020fa40678047025623c41ed8383068e0eda128c105040e143c14082af05a615043da88df1156090400088f1056e234c60f8250856f053c28782810c1a1b1c3648423130909461a3860504a6046406485710f4908a608288df11b2219c67886010a05081e331818384a2189c1b181e30032053c14081710c1a095415b88810f46237410381050c5a1b1c3ad86670cb201ec43380fb04522b946af83430306046408d88d90a0e15e436c846b0e22055c25588c90c0a364c06484df0d4e0fb42e289cf00a2195436280b88c5b09441b182b70f4622040a782810c1a1b4c39a8157096a141e11d868088d70f9c29685dc840f08ec0a7850f050218341638e6302461f644a682070412082c36386cd0da61cd434589af15da13c40bb865901ae1a7416e836b0de10ade11d814f0a1e0a0430682b7020a0b1c33b87d8856f00640f1850708d61834140850f029e123411d82550c5a1e5400088a50af21814333885f01f608a433e86c70eb6186432c807b15ca211430f8071056e04643508aed179a1b5420e86e10d3e0a6c255819f1b2613940eb834d0d4e0fb402e46a1845200640f180fb15ca2114140850f0f2a000445286050af221d40a7817104aa0b6467382dd00ea1a8405c8099135e1b6438881570956139426f86a70b8a1954362c42507c209ac20946a7801a119c56f844d1a751a86028801b1316364a33ec01903c61834140850f029e1234333885f01f611ac3ca8001114a15e443a81c102e21b4c39a8423135e2bb40ab87730132035c16c84ab102632c41668d93108a0b7403a8cca8c5b078c1f38dab0c5a1b4c39a8aed167a0b6433381e3003221ac4bc867d059a)) (q (ReplayFast.packedGroup 6 0x2de3ed80f1016e0a8c4378291021a23ec58d82f10cca240437540f181e223ec3ed810d854621bc0e580b681e30a8c437865911fa199405b82f10fb60a441328b0713ba315402286af133102de0f681df03da0b9412f80b7017b199447d40b7817a097c56b88d10fb6043407880b6821b12f412840b783da086c169810511a2180c13e81af016e097c42a8a370c3222a421f8ab111ba23bc1fe81291cba17fc366893912de26b2078c1ed0fb6086c169810511a2180c13e80b704be21540b8888f0f621d943b186d10e0625a472e8119023e23bc342867b1bf21bcc34988a91732110c2868cf706b623741fe8c091106313205ec27d04be199456b88fb0fb603c408687650da202f2086c27d035e097c4688a370c3222a421f822881e307b44808bd311a2180c12f850101e20ff41ff83bf0a72313445f86391a6626f41d98a951a9903c605b83f51626353205ec85511a2180c05b81ed02e2086c16981051cba23bc4fe85a7160639e205bc7db016e024407881ed04be02f44cc80eb01d2197c52d40f1836a38a205ec0bd016e02440f68291036a064c088824e817b02dc048809903da0a4412f82b7115206d441c85fd0bee17ec46880b500820054637810d04fa199447d8bd9068a2d4451b84df0eb6063c3698b3f064902de0f6829104be0adc2fe85f711a202f400780070222043405b804501e2060421c8c6f006626020c0c65f037e23f2078c1ed0522266407880ba816f0a440c9899901e202da05ec1b5049e07b4468892104be0adc2fe85f7000a199447d80bd0302237460481d9087210dc6268c6f0dba00cc2d34181835e097c15b88a9036a20e413e866511f607b414885fb11a2106c32f836111fa273c32986510b2606fc0c78181031213dc47784ad009906fe4e786530bfa17dc593806f0b56104a0c4c5f70bf626640c4818f091206fc26f40bd83da0a4405e42b783da0b8c15b80910fb60a4433542e383da0b8c172c2910fb50b8e2fd88d1021a14c447781b51072215415a811104be07b43ed804b15e6276c0c984bd020a26644b580f1087e02fc05488dc856f093c0dac1b503d909960208b0684bf07b446887db01f60a445898b070082097c377848f15960b5c1108325139e2f0a12fc0fb076a0f2a128c50d115108a60f188dc84471024174420789822c920f6c2a310dd077e41c81b580061f6a0aac00d08f60ec41f94117898205540da811683b30a4403780f117a106ae0d5810483970dcc67e418783d607b44a34163847606bc3ad86d314661d9435b87e8829b10fc2218831105e20a41fe814d02c62fd20a6c1870fc6053421f8831088620a43e0866d0cbe19c441c883d104614cc0e58c5f14ed061e417843f10620ff4332883b0c06104c21f8831105e110c41481870cca20ec230866d0cbe19c441c883d104634bc132418782e20534417843f10620ff422188290f82061c0ec8753014a02e405e8c9b052601b418d8db30c062f6465a863a83b320bc21f883107fa110c4148c9b088620a40c381df06f60de40b8814d00da20bc21f88310f82081c1cd86710cca197c411883b107a0764132806109d9081e4178207199a36ca0efc14d0a1e110c414882f087e20c430b895b03be0cec1a38835095a049c26687330cca197c368883b107a088c24384c1041d077e21f88310f8220bc39c80a902e205341fe844310520e0c64d898b082201b422783b107d617142e581df0025081e417843f1062058c6024187888620a41bf882f087e20c41fe841502c7180c6d9414d905e10fc41883fd088620a43e0835f0b4a1de405482290ea61e041038c3702c6053427e837f0a76061c208422997ea27fc30185211076198c41c42078f8210fc418844310521de43c082070a422e22111c3fd1aee25a441042078f8210fc418882f088620a41fe85a501520d7c1c484d709ee07fc03983eb1711078e3bc835f009614ac24089ff1351076616988ae82e705cc08241d59046008c3f34183865a0cc42774157809e1f72045c8ff11aa20743018078804b0834105870e8033078c012814f0a1e0a04306823b0116060c00c815705461984333882707921d240ea86d90e2213c41ac88d7086a284464085f51c0a20141e188d283ab28e416c871a830708ec0a7850f0502183412a84ad167a049c1c2873d0e6e1a3c35b89970962330c4d6836d0001055e04581e3004a0064437886b02ae21c432c887310ca0f2420d895b0ac20d9c019415797060ed44324019847600640f180250836053c28782810c1a03ec0ec818304521b5436c86d70d921b8438887771bca055c27885e500560d6410382e1147e192c0828471087602a453981d506460abc14e8ce7018e031423b41d5804a0064306850f029e07640c182290db21c4427883590dae1ddc0ab85e5040e0b843258471087602a436a86c9050228fc14c802b096612d46f286e10476095418581dd03f2075415789ed19ce1ae20eac1d9030608a436a86c90502081c51f81050cb2022c0ea88ef130623ea0eac1d9030608a436a86c90502081c51f8105004a00640f1860d0a1e053c36c871109e20d6436b877702ae1794170864b08e210ec0548a7301f6003423d86d30eb61a2c32c83e703aa345c45241d58c1a143c1408619004a078c0a7836b020e05dc22e8119190e0752103c60d0a1e053c11486d90e22) (ReplayFast.packedGroup 6 0x3a43ff806d01162af4366868b00f623fc3018347183e1c5408a856f0b02324a08ac06d04fa045473e814f0a1e0f3c47e408b80f623fc3018189011622b41a38c1f070a12c4322408b80f623fc0c480e90ffe01b428f808b09461b243ae8a36811701ec07487ff104e21cc036827d0476022a03dc0e90ffe01b413e823b04aa225c3dc807b05921d6c3b286d30e6a1b444a28abd04a623cc08c8b1b0cc6209c332880f10e61c1c23588ad11aa18142a2852a81d3078c47f80e9163506a630283470352100420a40e988ae03a407d827281d3115c074804b0a660f9c0068467089a036c4db8a0487f7145c4b540e981d221cc0f18da281d301b413e8291045e0c9416c83fb11e614bc27f829103c623fc164806d04fa08ec12a82530232065405d848f03fa03a4154830a87f70a44117832505b222b40f188ff059201b413e823b04aa06bc44b87b90a2a150c12981730232048442c80bb0c3e026407486850f420c2c36a86d314321b843ad84ad09360a7434f80c707f5145616c829100da09f427fc6c70da61e8404c80ba83c7115c0b8806d04fa08ec27f88f303c61304413887301f60a441178327064a0abc34b82d9125a1b1c36987a101322b3c4568517134e2fba0f1c8d50b6a13fc479845700da09f411d83b50a2a012c413887314de128c07d82910d2e1aa4278847b017e078c45c451591e601b413e823b0a2a1d94368827314de1a5c157892c8a2b22b4479851300da09f40d786190882264227fc4ff0ade16046498bd911a913fe3008639131a115e0b8806d04fa199447f845711e619b42608b8309fe1b2436a8a7b0a5e15d4148822f0ff217541d88515045e0a444a4894107e114560a281ff128e2f4c53544ff96760abc5c1860100da09f411d825311aa04642a08d4688af235433288ff15ae209c43984570d2e2b5c4138873045e0a44262866511fe13fc28085050a2e34a44568d470096349c16844ff80da08ec33288ff104e21cc0e58859056a09f449686c90eba2b5c11782910c0613145f78a37087e22b4470804b0a660ff45fa82d088af180c31d88bd0c790dee27f853084e7209c43941799552030405d8045194d01b603687ff107a209c312887280db20f4413887304e601b40bc88ff16361f7c14680fb017602ac096427380da209c332887311fe05e62c187de80db209c43987df00da23f40bc88d508aa0a3413981df1b1e04b2139c28d076a180c604812c82f301b447e82870fbe209c4398455051a0b14091866511fe169c1678859047a245421f844311aa2384456860304e624fa036c82710e61f7c2da85b715ae0b1403688d50c020a1c1da84a3144e37dc23685810ade1c9c42c801313920ffc47184570d922b5445688e102831d7424d406d850e03ec10685b5058a048c47985150abe23541da8a6f0946119c16784f1076621642d28c93047a1b342a580650d1624e43c788f30a2a0a3414380fb0b6a05c4036853d02820b3c42c823d11aa08640bc83b50c06289c0a2859308ce349c3c0837b09f916de2da8a06807719ec01d45b18c7a32246a345a78a1e146428f88f3115a15d44d888d480af0834091805684d70144033826a8b4b0cfc09389688b1f1b0c166458d8a66399a214c1130871036606c84288a57203c45344818a56012c24087791351162e08686fe847f046c11f891482670eec23340d981b204ca2c3c937134915163048cb10032053c576874102562bc42a28cbc8b0b006414085b71689160e14686970e3a2f4c1798217063d15fe1008aa88afb17dc153402b80562d643d5457990da175a21ec7b7087915ce1e38e3c8ae308bc297828b17fa03fa2b6c80f18f9154600285508a1303ec4d285d10dca0032096c0fb12ce26944ee812d0d2904fe417823b027e337a000c509000114462888bea8ac3119c04385d882df05bc0cd44c1816e1fea0d8c4c10362155a2a0c52f197114d61518d0e8a6301740eb41059b0e0412045c08b020904c609881048a0f17c408242cd859a0412281c793020907de3b3810481cb039408241c1838207da278c1c11c9d09a60e08268869307041a4438783820e1a276c5410209124e0e0849283a3074408244df93aa041225ec7250209079e0f38104837b06f408244b5918a0412258cd93020901e603c8104894307043ea41c38386041224bc1c1094112360e0884e88ef125c082446592fe0412227ca0d020910ee3c381048873070472c44239ca20412103c2070209103e6f081048813070472343f39c7604121e5cbf102090efe71c81048487070412143b78382271a1c2cab702090dfe0e08cfe86f3252c0824373990e04121b5ca4502090d16546810486632b1c082432d83822d7a108c1c104210ba60e08aee85cb29cc08242e396aa041216bc1c1154d0b4e4fa810485a307044ca41cd839a04120d6c1ad020907260e48104842f085c0824215842a0412030c1c100c106c60d88104856f07042c641d383a604120e7c1cf02090a8e2b9810484cb15c4082425f8382163a128c1c10b15088611081048277070409d4235838208d211bc1c1046d06ee0e081ba83af075c082405b80b60412114c5850209089e2c38104827b070409e4225838224aa0efc1c105ad06fe2b68104836b15fc082418f8afa04120c4c583020906061688104827304e4082410d844a0412078c2270209))) (q (q (ReplayFast.packedGroup 6 0x1e003845f002e1f8407d816105c62e0c0f9806d00f2119c23d81af06c20fb41ee89a500e6067c31f863d0906127c19183270b9617cc15481fd04ee13dc16282ef05d21fda0cfc00708be2e0c00b82e302c203ec3f08079035e0abc167819f119a0bbe09488090d921d7444f824f9192089628b8e4a833f001c22f801702c203ec23d83dd134a119c1f6807304ee2774179880c82c32f64003412d87ce176a083c52907ce020402585db09ea066a00bc00717b207cc3e7806c800f07cc0368007020e1f342bd8016820f07cc036856b002f128c3e74007800e005c083812d0a1e1fc2096c007002e041c280812d0c02041458186f70e620e8424b412d802e001c66b81078a020ed45c1808f0d4a35043f585170fed023e282850f0fed005e00385b5002e0ed45c1808f0a1a141470d837d1149023e00b83b50c0608bc00385011a521a9404785dd078e1e6a047c5b50af6023c45d40178d0e005c694822f000e14041be85dd0dee0f1c39d808f8a2e2a2a00bc22f000e14042da850d0a0a386c1be85dd114a0f1c1e18a8a800f013c0b0808f0d2e0b3c15781f300da15ac251839b01f6005c33a8d29033e0e841a98107000e2ebc28f812d049e11ec2198224849f03ec5d78697059e0abc0368635152210c4112c6ef04ee0bbc417412d82260894127842515a5001e0f9812d020e0fb41d08361073615ac25183530cea067c29b8d2901f6023c34b82cf055e07cc03688c7105e13ec2e880070872277413b82ef9582202436386df0e7e2a22003c00700a202e4060809904ee2b0440486c70da627945444107811e15ac29b836f0bb20c64284401781f605840478697059e0abc2b584a3073607cc03682ef020e0f9c49b800d134a17642d1807310ee005c0304107975e041a0d1c28709c1041e29f879f10fa212c11e882f020e09f417087f1078623340058e5d0ace1b1c36f81a285df05840f982ef025b0a3409642fd850e0bf2177c56b094620bc0f9806d0ad6128c04782af059e1a5c174856b09461fc4464837d0786227c466844107f50ba6417884b157a2254415408f8ad6128c0f98c890c7e18ec2f985f709860bbc1748463064612ac1ea804f08aa023c18580ed0ebe0d8428f84ff105d147e2b58675118e243a27fc0190a4e2bea1eac2e90986013c2b5863b0be618fc2318323095617dc64481f308aa023c18585f5080a288a174c56b09463224177804f08aa1c1c4d2820507aa2334162882f05d22514366868b02ea28c40a2890f119e14842e8893706c10bbe261856b09461fc2047c46306460aa417783ed0bb2177429b808f0a4e011c05c44c3845e120c02744ab8b4639ca231c6c308c62e8a241c0fb15b50f0e2b5839b0972180443143a187ce14841b7437d845e1bfa0d0c86108ce0f9c54540598536278c0d0805886af05c41748e1f0ed108962fb863882c305841e1886101f6013a111c3b50c061e6a0f9c5b5044607cc112857b031e0d5c1be83c907c20f6c6a289a51176013c07d87e119a22a2c65a8441058a0fea1bec35703e6130c3cc865286af088c144c3b51285089614484a30446250c0f982250e022e0c26187e107c2269403985d90bba12dc32686e90a4d0a260f983ed139e194c1f0899e844b087c58c41f385120d5c1e183c710c207cc112435786ae0a2425182230f3907ce2d481f30bb10d5e1ed845f08f602245344289844615ec1448b4f07b61c5c4324289850a0df41ab818f02520a221bec57b04460df41d087171286120a1d0c3db02c3004c0048011066e05843ce437d8af6088c1be83c907b635142208a8a86fb088c38b889d0882250c40288c885130a242ac83570613141418443578af615d4111873b07b61c5c46643098c1230ca144c18f0af6088c2da860f102e0f6c5c088bb002600240088d450c160ce419a8721031a27bc5bf8501028a2a2c3f7844104120a240928bc6844b2aa438042238b42193c2b585a107c212ac25e82230aae2c442f985fb06fa18ec11283e10b4215ac25585d9134a2814492807301060a4c4b6851e844715541f085a10ad612ac2ec8a05134a249425e84a30e920e8432884ff06ae18ec2e384390612003c123822289ff0634463816518ee06ea1abc60109fe16842b584ab0bb20f844928073010625b450289a5143612f4251874906c6149c1c18357000e06ec63b82930a3f03043804515827e1fc227fc5a10ad612ac2ec83e1134a12f466086390be6171c53f44ab87c215ac21283ed0c7201cc2f98e748903302c3fe421184120844437446b8146134a22bc3fd193510f61a388e308790e564d289dc870f11743f743858cce1ff2139c94f00d9098e0d782871cd50456025853311b60d7c2408a110db503a625584ad16b9022e1ca86ba80f7088434b832680db1f7c03688d480f3117c18e406d80f623fc07487ff00da1ee404588f3024e146403c82c515b2251436386cd0d921b4c34589390eba045451b8ad7087e22b447083fd03c6351c1c388da83c7180c31c855904c5045603680e90ffe022c479851900f623fc03c82c5128a1b3449c83b50946156456e82d480f301ec47f8603104e01e434b8872811701ec47f860301160abc2d8408b80f623fc30180e90ffe01b413e823b01162af4364875d022a22b428f84e1146e110441383b511c2128c4398c050ade03ec18e8d3a822b) (ReplayFast.packedGroup 6 0x21ac150c519119508d629881c9138507be2ac8531039221c443781ef10d615dc2b48b4f0cca21bc0e488710cb209ca0f7c1c910e221bc1438519024e1cac32c8665096e01b42db83c910ce110442f8521145e0f9c04385da839321bc1438007093e180c0e48b8310d6146409386390cbe15645c084b700da1cac243843f10cd072624f860310de001c143817108d211846878b810aaa14dc1d1863b0a6a21ac28c81270392148442f8443122a08f441f82a10cbe16da0e4cd7d0baa07240f782348a6b00c473e84308a63127c33685310cc621c2298c51d050e2f6430183b508220cec298886b0a6a157c32e84eb047a08ec25189bd107e208c5a782b90a9616da29ac3b50c06376431c453197b20ba2275c12713ce304226dc5930b2a100615c85b683ef100419881f682ff05fc2dd44cf857216c2210c6c70b490a9e31e85350c7502562ff8095054d0f2e1d1853900da13f41e483608387046409483cb0386057426d440d87d202321a7c5f709ce0c14039407180e2127a06fca051bfd01f60df84bc80e3198c43786650cb21814435807100fa10341f0834f140a0f142128b4f0b4216dc2ec85db037e14a444c80df104605e43e2440d80fa01b42d485a1169e0f14210407d88ba0f6c04440718cc621bc33286590fce133c1ed807d00e206d40df8b4e80e31f9c302886b050e14640388d0d119506862d485b680fb199432c866310de1f9c26783c910ce0f841ed860510d6049c143851900e21034163856511961cac22c844100fa15840d089d1010e16da267c06d0b76164c2d485a1096e0064411830700e60fb43d381e108f110361ed83e105a601f41e28425169e16842ec43c18b2612dc256804c869f01c420840df8c0a21ac331886f0cb21dfc1828899104501f61f083db0ac22d3c1e388610782176403e85a900e501c6302866310de199432c840d00e202241ed83e1099e15845a7834f0a61022603680890b7611ec2d480de899f181443587e7024e0a1c038840d0cc621bc332865907b60f841e488670ac2083c5a7885f069e11042758263058e159426745618be616842ab85b703f201cc1f6856080e3103419d860510d6198c43786650cb215641dc85d707b60f245a7854b037e16dc16381290b8e1f9c28c828718221ccc368816100e2208c15c883e8b8f1964332866310de10342eb83b90c0a21ac2e2885f0b8e0d522ebc06d0b8211e22e3c66310de199432c83db07920024433854b037e11042db82c707f61f14411830502f117161f38a2f0a6611e407083db140a2a1410744eb86aa0f1c3d383e105a612f42758527096d108621087c48a6314c442f83e70dfe28bc23c821d12d914c61b383550f8a0f1c3d3842107c21dfc2d485308617190c18540d18c860342248c643092101b6327806c8b77194c03645b78ca201b22d8c65500d90f861f0806c8a7314e40364489891201b22d6c5ad00d90c06180806c86070c0c03642fb85f601b217cc2f900d90c16182806c860f0c1c0364487890e01b2245c48b00d914ee29d806c85e30bc403642f785ee01b22d4c5a900d916862d0806c896f12dc03642ff8c9a01b215cc2ff00d9016615c8058825709ec095426f857209ba056c2490159058e13d81628b4f18143d2446b800a11aa0cfc287033d15c60018570804b0794012459f8c222e7a026c611009906ce01881b281bb08f406e42db84820b6a288c6110a2105e6147817880af0b1402b423f850e08fa12bc5e304ad052630581488b2f180458143f38c060fca29ec2850a790bce00382f28b1b0a1c51f443d8c0a10f22bcc6030df908c6118858c874f12e41d3440f821a103a13cc2c104f10e8625c83a086a713141a94507901e141a06ac28d01a9159e3018a268aab15ac33a4545816e336a24fc49f10c9150e19d899d10dd14f6143827d03a914c62ec85d3140a149a284c56f1b7506a660f81a889ff008c571841b06c104ae0d786d10d1e04aa0f4c1e916190f6e1ed806c815f02bc202843689d70f1c63244e194b205d2252c60507361292261c031097214dc27c4029804e00a44d7878485b70b6c12d449f861a11cc33886670907001c46944738cde07b2236c60511c60d1c1f3852d1b56280c3c184a50bf206b2231c1af0c3e08f45b943c9879201b210dc30d12f2000c148821b08c6190c4788c4b0d561bba231c65904350bf611784828437086c03640518886068a020c8a508860104028804505f90146028822f08c5010602082fd85fa1fda231c65f00da273c40a832485cf0b9c34e86e719621d0a21cc4390ce2001c33788ee8873199c478443189d6174a20cc3ff08ba104a079c04701e50f76515831107da17721eac3eb1b290f4613d8945112a0f421d0c265096102b605683fd07410f0e30289c10b3e14dc3618d3b08ba1efc1f6807307ba11ea1d0c377012d0dbe2cb85791a250d76463855686a7386c65788fa8633029426942f3859e0d7423642ef800e22aa174c4a30b0215bc11142e38006006c5e980f702ce1ebc2fd85fd09fa13dc650859f0a79006e1468d7101821ebc00d841883e709f41438472835b18141e28a288357059c27c41a783561b0c21d419f8a3a214a045c29b053a069c063808a831b06b42ab416180da251436386d316160b644a38ddd028a0e8c0c64007800e013a03cc59f0ba9005e3f88003105d)) (q (ReplayFast.packedGroup 6 0xef42ac8459058e0ca4520879d0026004419c88e70c2204646a28bf302810ca6226845d093e0e6441780190fe21f4414885f113b9040e19b835281b3036446681031b3a145c6a084b70af61faa081c0d90206227a0f3c0fb03cd040e00380d911a6040c22087d11192127c07d83c903cf00342e083ed0c1e16c2081c0390ab211640d786190eba265c3b5832b06520cf43cf8103099604a409081e7088e0b24317861b0e15040e2ac845902050ca63b589970ab2116426481038bca0b2431740d9800e00e41de855908ba03646a0810311562e141b988f10a9604942b088df0c161104556861907961d6c3b2875d00da05140a186b7132e11c40bb8b6309a20da454d410381b2350408182cb0652001c1de825f0a9600e42ac845900da0f241968ac311b10ca608180d91a8200e422c88cb000e0ef4081825f0a96036416585b71a822294220866710d60bdc1788356820703646a0845d077a06fc39d8a8b059200e41de845d0012004c3c1861100221d3430584410c321d742ac8459024e1a4206cc45d00720ef42ac8459020606fc1b9873b0f060024009801115161fbc30883290e9a145c30584410c321d6c3ae8143132e1dac164862f0bca179c30d861d0992036425b857a83d7182c28b84410c321d6c0a185e70c36187406c4103800e00e41de855908b2097c2a5810311e21fdc45282cb0af600cc30888d909361d74333876b10d618bc2f3861f038e310423882f10b61040e00383bd04be152c29f80390ab2116408182cb03d615dc6ce8129158507ae00383bd04be14fc2a58103059607ac24c857b0fd61f9c2db844105ee0fec3f144998c16106c165803908b2367424c849b08a6217c3f580fb052208bc2f88324893315643ae81290d210366305844106b60cf406c81c6820700e42ac80070b6a040a0f5c007077a097c2a5853f007215642da866702071ed444988ab0ffa15ec01984ad0c22237c2208499009a0c2408181eb0e8918461e4895a8aef15ec3f98561879201b228fc42d0ac21b0a19bc45d11a505b62b483bd0012004c0088337066605b43ce44539122186205ac7fd003220ea01cc51f0b82170c2a585bf0072114c13b83bd000e2ba405a82fd13ba15dc116804503a6067412f813700c115de10080fb0b8201cc076800c81a30804068816f008a183a28fc0390a3e15dc40645f185fa001c178860f03be0fb40e9822c8a3f00e4574851f0b9a172c01c845304ee001c2f185f113b9183e17d82f900e517c607d8277001a05f4076807305f219640f0451f88a606fc13b80070be208bc17e851f13b917c601c85e3850a2a622e7c53307ce25c22bdc52900da16dc21280ed0e0915de13e88a283c309f441d40b5816a0a140f0451f8bb60fb415481de855709cc15540398072147c02f456b8a52057c0ca451f88a609dc117851f05ee0c9407f842d0ac316a42d8451f8072001c0cdc6590fb900e601c84530006001c142887102f2196418240b5850a219201cc45302f2114c001803908ba127a01cc45302b6158428f8a05077a00e4003800d0b8216c4101854f0cb22e1201cc45302b609dc28f8039140a000c1de80b5033616fc14282030a9e2d3a2b0c27708a6147c011841b089a12440be8555834201ca01cc0391a95147e229806f02f1114e13b83bd000e2c5c28f80fb050e2b1422a87f108ba1fbc17a81bf0a9e27741ca81df0b9e091415680e700190bd607d82f714560bd41f684530019147e14282870fcd114e2268baf09210f964b3839487330bdc2dd438b87ce14841c542ab8f06135a04bc6b302e900160028577096e16dc17d89a505f201cc04b853505ee0bc416c806d000e0084155844d090e18f41b08d730be6135c27e85010a5205140d78ac5105e18646fd875a855715dc25b85b705f6269417c8073012e0bdc15580090f060044009878109ae13f429481688557001c2bb84b70b6e0bec17882f7134a0be40398097000a0aac010c6030b8e18ec2b5878a800b15dc25b85b705f6269417c8073012e0bdc178806d000e1a5c1878313004214a4002847f0732180c1fe878b0aaa15845484399812e1e742b5851f0bb210cc04280bf0fa1025e2bd83e50bb1001601085290a0215dc25b85b706260c3c34b82af05f6269417c80730a6a16e4036847105ee0bc416c8007073211342298451090e0d842f18005001e0d540b484fd0bf61c546b9880b035e2b1441786190eb61b4c0a186150132025a2f1c501000e02cc5ef8d73035e2b1430c87650da202ec27dc7bd0b1a1f0a010c577096e16dc189830f0d2e0bec4d282f900e614d42dc82f705e201b42ea8cc50bb615ac31980850f161144243836109f612fc0b482d1033a008406087150fa101e610f80788baf10fc46444bf897e2c022e3c60317d116e600387f50aea00c42cb85370861165600188348aef197c0034561822606ea29ac5211ccd14c6437800710e10eb625b85b8846b0f244b041fd8a4228820f7c7650eba1b444cb83ac839314c40e4887110de07bc11a886b006214d432c84b700da16dc13983e1079207f42e9453586ca21bc018849f094a14d432c84b6846b199432c84b700da16dc0768519050e09cc1e481fd0bb212f404386f5119507f61f383ed078e0d840398b4f03fa243a0f7c1ef0a620724438886f050e116443283bd046a11745a781bf0ad2) (q (ReplayFast.packedGroup 6 0xe4117800305220c9408e87f90a5e0fb44ba860f05520804707830a823b04f400380fb052208bc19282d9000620ec36a814111a60ff40f087a1013210dc21284050239050600388f10eba00e41be88ab0a2e000c41d860d11be11040f08618827b03ec148822f064a00e41be813d1c1e017209ec1d9000e23c4001883b0c1a03ec148822f064a00e41be811d084a0fb4039860f0552080442b85d50482188429484ad00661a7c1fb84348177269401c8395021e04741f680730402175400382a910ae183c21280fb064e0abc41d87fd01760a0404c89e50daa1b2409e88f1006200cc4ad88d2827b001c4a287fc823b0e544d280fb000e00e400685dd0bb20f242c9820100e60c2c0de817d016a039c01888f0821f03ec6d2405d81f6269419280070212017417a883a821300e400685d9089a124417f405d84aa03ec1f6805d01761544059405d934a00e407d832507da01cc10085d50a02001c0fc83c71156237c2208327055e14bc0dc810900ba28540eb410991e222ac22082af07f5039e00387fd050e03ac07d8007098a00e404080e70a4e234c0818455051a0f741f24103898a149c00388ab0ffa00e441d80b5121a164c46f85d30baa0ff42128a231349039e04080eb000e00e41b383e701ce24dc08489a50ee202d2075c0070fb9039e00388ab11a60f1422e8b8507ce020401c87dd01f6003416280a1092203ac06d828d0ddd036e3fe883b016a19246ee40a18b420f842174081800e234c01c8007078a11745c28537074602042bd81fd0b6e0f2c2ab84ab118e043c20081ba8103001c1e2845d170a14dc01c866110e2036c0038039078a11745c2853703fa22ac28b866110e2181c09282c50fba02043b286190882237c1fe81030d8e1b34369868b0142039c2c385d881cf233c07d8537000e174421283ed086e2ebc04c80a910762794039885705da06dc10140a1807205140ba82050baa176427982608103001c29b81fd058a1b4435b8081040a17641f680a081b71ff4294897481432af441d828d14562772040c125000e14640ba81450fba243c0818360807b175401cc087000e007c05c8087000e1f740438007077a02045c2854b007a173c3fe855906e60b142da835311e2049401c8519012e1af402a801f0f6a1b8c44980a11882077c22a883b01870b8413740a1807a001c04083bd08de0f9c07d800d010e0dcc1628b850a9e16d41a988f10ab2030c06d89a5014203ac0738a3b055a092c3ab40db8102021c1b98007007a0b141f385b506a623c42ac80db13ba1484146800b1075030e17582a9107634bc0058520807b001c040808706e6007c01e80c3045e1f7414882fd13ba077c0be82a88187001c05cc66110e100f600384590ab200e404085b5010e0d4c47888ab0a2e0dcc1de8b85003e1ff401e87650eba1b444cb8b630bda31fa01ec373000e16d41a988f10ffa049445585170ab2234c2a7853f11261ed430386190cc211043ee887111be03ec09e82c50bd2025c37186bd00aa040c36686d10d1624e46f182d5023a2d8c1b6833d0bda17ac0bb8145121e233c2e5800d126e11c42198baf107600f462082e100b100f619d83fd0a7e1ed42c8803d049a299c43f80c3089500f61cf80cd082a02e42fb803d05520ab2081c9450b4a363c41d4097923a1cb459640878cb2007a041c1c90fcd020600f865908ba120a029c1df00c20aa41f6822c803f007c2d480d900a611343af845d0fa1014e00f85c30b7e03641f380da803f158400f845d093e036400f844d07ce05b4006401f800e007c46f80530cce219a029c3bd003e35140df810311b2001c46f80d9007211642e782a10fe5007e08180d907ce014c00f85db010208cc4d2860f07c216c2040c0d907ce06fc00380390ab202040418363010e23c43ee887106d201b40f3838907c230da043c50f0072116433388cb10d5020e06c83e70bb608142a6800709f201b40a281f107c201cc041838b0676021c28c832c810f06fc01c8559000e021c478812509c1021e0df80390ab2116416381710cce21ac2048691012d020600380810af6111a040c0d907ce176c0038363010e0204223408787ce1ef406f83e10b62021c006401f800e050400f8d9f0f89007e0a080d90a420d8c29985cd0a02014c0df860b000e040c1f38039077a156422c8329066e111c1c0806d03ce10b41f0801e888f1ff41c1c6670fcd0e063058339024a2d8c39486d30e6a0da443888230596053c5ac872f1ca90da6092866704122a0441d4339887221aa19bc4ad065b23c4333886a865318643ae89970ed60ca447889f10ff90ca6165862f0cce17944358bb10fcd079e18285b68283036429083630a66173402981bf000e0ef40b6814103ce0f8419485b686571454466401f803e01ca194c16d07ce183c17c801f90ee32b400f806082db1b0c17c851e828316dc17b82f1052e077c1934053800e040c06c8039077a156422c873b0012004c00880530a02173429987ef02821d54009801100120ccc3c18007170a0f9c07d8383008e049c3078bc5158505061de8b850cce2d3a029c01300220024199878300a5040e06c83e7077a15a42968a410f06004c008833307010366081816d01b1040e081844d00d9040e06c8569077a001c2da85930b7e170c25b80330206050444f845d151505062b4880f0072) (ReplayFast.packedGroup 6 0x219c1b083c10102208c0f38178810306bc22086190eba1dac4cb82c90476210c09080810ab618a4263832f0d3d02061e080810822246419d84c9095a14a426b408188b200e431780810bca07ac264420987920e6c2138c08825b14042828517096e04b442f41fd82b60f720b0c60b0c1a07520afc15f0759020625b844e806b00d43f380810ffa001c33784c081030e0c01ac161006a02020c5c5490b3902063338156806b010428c8161050a0e2c24f866f03da001c1608127010220ec1c488df03b6100404485a5067e0824366823d0d1624e448a88b702ea110401a814511560f9c0fe8a5506c6062a0edc0070b4216a41e08aa911560cb4517408988020ef40ed833e8103010400381270a320a14217894510861b3434583bd041212045188175006a02040a281fd1156110446f83c901110ef6003856111be110445583e7041e0dca1dcc18114dd0e2e333816086e712f412fc01f06e60f6c23c41fd896e14841c588cf03fa0ee412f416182c20102156c40105720ef4156439b8b421582108c5a107c2109403e420f80de0e6a0b0c16110e2001c4378127050e146442d878d041e127c30184a314de1564157809701061cac3a586bd19be2d94209823d04761ccc1fe83ff067e208c36888671bb2136c67384410422015c02a83d90b790f4e1e4856108f615fc2dd420f876a127a0b0c2c901061f1424f82c9050e198c4378161095a049c28c8411067613340388733132e3024368875d10ce0d8c2d289450936208c107885e82c30a1c28c845910ca11741e288cb169e16842b0816110460ecc03685b715520f8421282d302110ece2d681e686ab0e8c29c8556843739fc2db420184020c0c03941a186020682020c21b008106e629a836c811f06e41aa84108083023c020880081630bdc145800301ea1b0c0ad89a304da09241cc83c901610ce615c8c8a811f10e4435808f076608bc19c43b380820fac478433990d6023c3eb829112f20c9415fc48f0c1d021e2c5804b010e17144ce408f808223c419c808f05ee198c47782bf0fae0e561468455072a077c05389ca857f0104478866311de0ce404782f70e0e1f5c050c28d13b9023e19c87f7008223c441a88cd057e198c477842f07ce023c05087d6867b0f9c29081fd010e1ad2050c3e700821f841cf845d067a0f14050873a811f010447887070bb2021c0df81b5011e11e215fc8350fee0104478823b059222943eb82bf0cc6068c4778441085e102a15fc8350fee01044788339061a25e433188ef085e1c1c1d9846707da0afa1d9c0390bb21094036439b87c21d7a107c3e7057210042dd85a90b420f841ed820f19590e26055823486eb08bc2948408857f183c2db4271857e105210dc041103d08662dd832307c20b92020c0410671023e1ed873a8083023c02088cd043216d45ec8e1a843319b4477408f800e132c3eb8041043218dc0478003052203ec466856708f60f241f08c991332183c1924219811e086c3eb420d85e216da047c7d704e22b041ba87f700820a1c0478389059e214411e8915043220d4106866d0cbe10fc70d8399090e2362106c219106a09c43fb8389059e21442c686cd0e26023c02086370ab2001c07d846711de0f4c106865d0b7a164c0be42198fee023c143827107120b3c4288ac106ea08f448a8041043219b432f843f11de386c21788d9090e01b210cc2710fee0e2416788510b1a1b343898287011e08f402086370ab2001c07d846708f623bc27883d30766083410c865d0b7a1cec0a2814f0792164c2a68cd309f90e2602083890cda23342e38e1a871329bc466427180821a5c1384375858a0abc0208271854609c2141c45f01f60c72138c22709321cea020c283119a180c2518e6108ee18ec42882c5047a01043fb8051114a19b432f88ef03b316841c485b6811f2cc4047800480831f5c46686031cc2214411e828308ee0b14251839b098a0a4433688ef000a08bc270827111b20ff41ba88a50886245408c81d90082123c0c9807307e21fb21bac53317ea012c168427182e20e6c0d788890f5610fc32f8619122a16843b18119023e17643818aa307a622941f8835b00ea19ec138837489c314040478d9d045e000c14889f7068113464f585d4890716842ea4283919a180c24182830e75132e32e88ee898b0a1c13e85950fed12662e388cc8907282c31c8461119911be1ed8398889b269436041098212119a225c2ff08f9111e23e80870bb110ce191845b0bb110be2c98019096d102e2b088d8881312dc2ed83ed06d90fae33188ee87cb03f45f143dd860a09b21dec24304d9017e29e805e873f03ec00643898c1e0c441f585d886a3102c1a88b051ae90e0625c87b709621ab4198436d8c1e07e21b4c3c90c2216c41ac8593100e12da19ec0390b110cde1e485ba865b117433943299c0e215a185c53906ba13f2176c36514020adc29c82e389ae15841b042a1851a006c07b80f102d909be00d80f7051a2d5c0b641f184660c9200dc7af048e09243ab81f10036234a130c66d11f508160fc85b7064a14ec11b41f9896e16da0f8c7af048e09243ab85fd0bee268405588d317ea0d8417141d78cbe12dc0bec2f70b6d05b617b83248283146c455851d0ffa144c47887dd0352234a09ec23d0476215c4eb883a8177000c3ee405d823a02ec02e411d81f6))))) (q (q (q (ReplayFast.packedGroup 6 0x2b0c395845908f60f2441c88310fc211044144047807600d402b804702ae20ec07d82f7051a0c9407882e5042e006c06ac0a701aa05ac1238caa80af1f8c3de828d01f601da023c03b006a011c3e08b170cc61f6c02b80d38d8601662d4817c80af010401a82f70cc61f6c0d78519059a1694364875d07320f241ed845307ce1f44233813f04222d2a023c0350082011c33180fb0a32049c164805700b216c423d8399012f20e42d088a280b303ec1f083c907b60b9419183250df60a3470f88390ed220c409f8441105a20a41088a2e80af20bc46887070141011e17b866300c620e201dc035008200ec02387fd02ae146402b805911f6039c21787e10b6222ac1e481e711bd016602b803b008e055c01a80fb00821ff428c82810dda043402c813317dd016602388d280af011c0ab803500ae018c47d4057808e00d417888570482183c03a803b13260b6402087fd0a320a0444987b50abe049404b85e90dc61af414d8057034a0162023c03b006a010402387bd0c1a095456288990252245c33186c909821d7425b8063067a16c43f583c9044a1fca023c041007600d428c804701a6198c3ed842f0b620f841e489a511322fbc0dc889081a7010401a82810cc603ec28c889911962fbc086845908ce11ec1e483db03f2331c45f8441077622a2023c03b00821834140851905b200d4178860f00ea011a031c2fb134a03e2023c1250aca095411d891711960b1c36386cd0c56172427586d30dbe24e45b9829d075600a449487a1174a034c2248868807700d402080470ffa055c07d803b11a6018c19182e507c216c423d8593078a117400c810d1709018e09385190502183418682af09da2b644a286c70d9a1b4c3458939125204cc086814f0b0a018a099c133065a11ea099c3c907b6237c22088ab170a0f14099410d8a7216da01dc157024e146414088930f6a0b6417882fb0c1e215c2d282e500ea0ad436386cd15b21b4c34589470f4203e40a3809911f6234c11a88df0882026c01d40e98e0e0c8c17d810d0c1d011e01a80e9008e1ef433180fb09821c1c07c8175827e05d42d8847b0b420e1a0bac13f07b61fbc2d085b6827f0f1443040f981f60bec07c860e808f03a412a8ac5006a0104331813f008e0b9438380f507c20232023c041006a03a428c866304aa2b1416489450d921d74366868b0d8e1cd4369823b024e1834186804701f61b0c14b87db03ba06f40c5833f08a6018c0a78390808f198c12a8ac5027e0c9414b83230df6169419f86c7008e056e21785b680c70954014894702ea05dc16f8062808f02341f08046811b16c423d8593078a117400c8539117d011e39a8323055e2b6430683c907b6331c22088a9008e12b45ac841d1211011e191807107d2011c346808d078a07340e98355117d04fe16c82f10c1e01d4164823b0b4a0cfc363861f08c61b4c36f829d128e1e243d040e98fe200d4020815b0cc604fc074870711a104fe07d87d081d3198c12a8ac50c1a0c8c15786fb01d2234409f86c9085e06e43ae85b1113e0f24127415b806a0bec30782e501fa198c3e888d101f30fb407c83c9021105461f4868c821b0fb440c807d088e0f6c5a540e99aba251206fc0fb051a0bdc1928321072a077c250824513960ab423785628113183c102407782da0b941f0839880c701dc031407180e6019629d85b6806b00d40328071000e19bc05b40878946089c15183b9010d01c60328d9f093e019401a8041050a06bc0a880710cde02dc333883b0046076c200833f1cba1b243ae822501bd01c6032803502a20b0424f81af050a01040b8817b112620ec1478023071219bc05b810d00e2076c4558361077a145c074861901121d6c08c81210e6a15ac65e84a900990546032827f04aa127c01a804102a219bc242823b016e1b1c36987350cce056c0c588df0882076c06fc0df1155062e3068235125e0da20a8c49f00ca00d4020817b0cde02dc03881510c22158401984b682a322ac28b87b5112619bc05b823b058209fc306825511be0d8422083c10c32210c3ad81210da61b7c342874703c6215c19482db028a0eb42568151009a16740c58b4c83c716dc180830300e60fb41b9417b8cce0192043c22307b6021c53c415f87b611f20adc83b076e19bc1fd896b016e22ac28281e2803b0d8400e815e81bf0f9c06f4107896e14a42ed40f981f2084a038c10d07ce097c37f40658f8a00d424f8065051e05e4034806f060a0d3c273817b1b7e2f2c060842d0b75019624f803500e201040ad8065104607ac4388663113221bc1078a05020d07ae02583b50c06226a032c15b006a010403285130a0a15140f1c3e7096e037e10780de80cb010413b803500e2127c0ad8823047631fc3668939058a04a402581eb10e2001c1da86030946159c0f180b71a4e07ec128874f0bfa01940ac83cc83d71594331854305a9056e41180710082217c28b815b03cf11045f7415b8082208c24f807110ce08d404c83c900be08ec63f86c70da61e8416c85ba825b0f242b082010b7501c60388871093e128c1dc8dd907b629e43e28087876a159c524408187b616ea038c7c5093e00d403882770bc605e4034806f042a056c182834f04da05ec1388c6080e3127c01a866310de01c4043885e80e301043c6885b0cc621bc01a8987025a01c424f83670412) (ReplayFast.packedGroup 6 0x46ee86c70d9a337c369868b0aba20cc51880d70049008e0068171004600ee33684c080470104007804b0522000c256822f0a660d04551816f028a04642d485d50ab214143048b450e521cd4277835900963724168401f8342077a007c00d0cda007c3e2803b016e003400f802310be110c0208517001e1994438805703f214a425b806d01da28140838cc507e2011457e8bef1045015e01d800d003e008c42f84430082145c007849f01620abc53f81291086208c14789d3048a0ae40bf82ac80470034336801f0f8a007c00689c3007602dc007800d004612dc08a81f9046201b402b80ed00e60c043bf805f94fe18f2011c03b016e007c025800f00de09dc02f85e308360d8c01185bb0b6e16a42d0826900ce12242738b4f0bee091453f8cce80df007c0208505001e0b14094803b02e205841b3878d001a01bc0ea843f017f07bc30c406f80820034007801f0a0a04a411d8bef18fe1b3424f89390c0601ba03fc48b0b75008e007803b060e0c14134401d9052007420d8022801f0034338800f0076003405987c5016e063c0b880bf1046075420d849f0c0601fa05fc0b7031e261c12a849f0c060fcc31c84691a1e168413385d907e2249c2db40b38cda003201dc03b003e1f9a058c6030c76171c5c04057896e07e41d2806c8077007c007800d00821f1402b803a80ff18e468785a10b6e01b418385aa80af0a1c16281c9093e180c02b882300fe15642af886f0c7618e453f8d0f0b42100203fc1c9095a06bc28c8b63155a337c394843f047208f439a8867107e02ac5df82b9148609d202bc2c500ad00ee00780410a3200341438127093e180c01d82af0302072441f85a5047a1b3448a893900df10fc5b7886706762a1a02bcddd00320b642c985b68077180c153403586be23d43bc89ff0f01003e007801f8ce20032007c9c3001b00d4006801f009e003c07d80b1003e00d4006860f01a6013a006c035003e003401d8697001e001c02780fb064a12845ab807303ea16da006c041003e00d401d800f05b20bdc17d860f0626013c02b83c90e32003202bc04f00ae0ed42b384670166021405f4057859e20bc56280568077003c01a803b02f616da01dc0350c1e03f40078327003e013c01a80fd16ae003e00f8035001e0a44027400f803e00d4007828d009d003e00f803b066e013c01d85bb006a00ec00f80fb00de16dc03f800f105d01fe00384a3076a07ec2a58250801f010400f8035007616dc00782cf067e09041f0800700ea03ec037807f021a14ec14480cd00e5003e1ed83e1006a00ec00f800700ea03ec037804114de0c8c0fa8237001e0cfc03f8241021a0a24066c15101d1003e2a980dd0bee15f415280cd001e0b5a06ece61199e0942037c01f006a1a5c10c403b803e013c00f8035061e29bc18b82f1008201bc01d80dd05061584491882f00fe14e43ce40dd806a007c1878a6f105e00d4307803b1496007c0038075061e29bc178804101e20cfa01dc035035e007c1878a6f0c1e0bc416c827700820f2419f803b105d01fe13b800700fe234413b80dc80ff215437687e480df00d400f800700ea0c3c5378315062e183c178827700820cfc0378a4b105e03fc141856107a6248c006807f02d617d43188435096a00cc27a83ca82d711dc3c540ff94de03c612080e98fe2232444f8127056a11043b4406f94de0b641e4806f105d01d602085130a8901be5378057835e0cfc01dc24100ea1fc4464887d0b4a1b1c369825d04b6026c43c401f806a00ec00f805700de1f7407d80b1864a02064cc807d87c216ea037c0350076007c307805b891e055a02bc01f006a00ec14887dc803f00ec01a801f051602c40b6822f0315007e074803b006a010433180b7045e020400f80ff13ba0c9403785a90b62116c1a4822f0bb216c41ed807d00ad007e02080350076198c05b837501d209dc148801f00b61b0c2d481770b620f240b5405b8102077c0cb401f806a0a44117801f0d860c6c2d485b108660f6c0df8057836a2d2a00fc0350082020419f82bd0c3e03c419b8035045e09dc14880570b62064437f83e7003e11f202bc03506ea1824020822f00ae09dc30c875b05220cfc238805b0b5205dc39a81430fa61f043e58b3506b629d412c842a80b70f8401a804100b601ca0c8c0410fa60f043e5405b87da0f6c1f0837506c609dc1178467127a00e410884bd0bba0644281805b1a8a0f0454540f185220dd4078803906fa04b6019889101eb18443e84081845e0dd404080f501fe2774034817715d204b40b5c89102d502061ba8291010222643e0416b8aca04a418440f5844206f2040c6fb087603d4040816a81d303a401a860f01fa084c0c5803a81d300d4307803b05e203a41f281df00760bfc1ed803503160bec4cc860f07da176440c807d0be22d2a0c5c663016d03a601a803b00820c3c14882f705fe183c07e87c10cc602dc1ba889901d105ee190831f01ea27420bbc5a90b9d05ae37d81a719d9034e07e82911645015e28085050811011e1f683db05fe206403e882c807700d401d804700ae055c06f883a80af011c01d80350082015c3e087bd0cc61f6c09285190aca2c5c1638ac30e56116406980f188ce11ec1f383c91121015e023803b006a015c06f87e280af00d4023803b0082198c16581250a3203ec2b2828701be)) (q (ReplayFast.packedGroup 6 0x24fc055846b1526177a000c001006e1964469805b800e1eb201bc09f006e0004330805b0a610106146806a80770aa416640378002196402d80d301f6023c0b8803b01aa001c383813f006e1f841f3845d00722e142ec84750b2602d414680ba806f00ec02d80d50e0e034c07d8037051a259c050805d020100de02d80c10076035400388930f6a023c1438041024e14640008607107608ec06d833f0b4a188415a82e10d8e1b3c366884307a21b4c36f8703127211040a3814b0f420a7446f80b30132031c06284af0e7221fc01b808b06b230441d4837081b700ec06a80d301f604fc003808f02e2010416682a907da119c22e810319e5035647d8697076a195a069c001018719640ab40c185de22a205fc0a30ddd023e02d808e81770bd44ee406b93ba28ac17a806a8167090436986df0ea21e8414e80c7018a1a6c6e3409f8cb20002047c0010cb2130400380010cc214c43fe80eb01f60a4408e813f0fc2023a03dc0fb05222c4a037c2cf189d016e32e80008077000432e803a80ab0d7c552403b8002196401d803502ad00ee0008659006a0004330853100760a1c26080070ffa000c0f0403b806a0004330853101f600ec02d88fb00aa0a344688603076a2f644b3847b1812124202ac4c100820b1441c8abd0d9a1afc36386df006a223c3d8812900022344251871f0ab20cfc02a80c280b703ec020800701ce119c1f6805b14560e5202dc04101ce03ec00387fd058a1f8445588d308ce0fb423d813f0a32000441d823b15b2110446f831d181210145c285f3134a01cc06d853715ba13ac2ac8557095606dc0ef8432807702dc17e822f0522001c0ef89dd00b60aa201ac65f0001003624385ba80030004332800c80570bc40ad40238b521752007c60f06410006000800f001a010401a806f00761f7409382870a3205c4011883b051a05cc42b85a5047a0ad433686cd122a23ec49c843f08861c1c0eb8b6511be22ac05f8559038a2efa011c1270a3205c412a823b004600ac2218769056a0cfc33682f103f223ea015c8ab00560982011c23b050e1464256814f00f6243451b802311bd01ee12a8171016a164c0a784ad04760a1c28c816304c610fc46f83fd041a184c210403b806a01bc00787fd007602ec0f0403b801e000401a806f008200343ee803b0ffa1f7403d8261052214a40e1806706d901ee3fe87dd0522048408c8003107608ec0d788930f6a141403d866d1156130451b875b0da61cd433d86a3016605140a9809e81670a44010822103260114307832517a616a410181cf0bb20fc41d78b09082101ee0e88260807700d4037800f0082000400687fd000620ec1488221061a05cc42b82b512d21b3436489390eba19b4260803b0a0a2d1451b85591156012c1a082670a6627aa03ac3a30a7213e2037c6030002003c34b85c70c7602cc5a9403591a61f4403a800f000200d40378583001a01ec00280858cda234203dc00d105e00642c9866d001e010419582b5041a0cfa03ac00f00021fc401ac291006901be2c18277158a00d603d834501ee183a015c4b70e0e06e200ec0210c1e0c4c18880c1010a1762000c0410002003c0068129003a0b140158519050e199433688d311f612dc106833f047a014448a88ab087e14843ee803511bd00ae00e8001001e0034020806f0cca00ac3ee406f858a04a433684c10cca00ee3fe803b027a145c2218914807712dc3fe88ab045e06e2015c26f03c10076000800f001a00146d082c50002003c0028075008204a4006801d02e219b446886030056156431c8e61189a0cfc1d1810d0a7208f417b82fb00da014418585ab06be22a2015c603050e1cac21f844311ba22a449f83fd0ef20d7c41c8bf5047600543c084eb097e0cec27e8c050a72313200ec03b0019002e23f8243099d000600e800d1b5e002c00e800d0cda0f7c000400b801e010400e800d0cda130416285050f7a0f7c11787c117de002c22187d10ab21f2c2bc8bc10a66120c5a5402380de1d6a010c02b063e1e5c190401d8046003c0068041004219b400e812502e2182414386651156110c13186790eb61d9439a86b7111a20ec00f88fa803b130400e86650ff900760018505003a110c5f78db2803b22ac44c801c804300343368021008205c40078023006612b4143800102fa01642c988a911a201345df88dc8003003402082870a0a0b140b8800f00020cac2218603155a33241ab4021801a0104007802309821414069844317de008402c87e28043003c00184c100820034011850501a6110c5f7882f001e15e416182910006008406a860f06262c8a06ac9510dd21552069c6090a0a00cc3f5801d00060b0c09481f3058a2fbc11d8343001610fc3638559113e22843698bc10af21ce454580990b42086a066c21f064901be1fe861280570bec226860e804700343368041001a003c011806f0056049416280cd017a007e02b801f08a90336143828d05ee14141b3817d017e1ec446881ef0c06098c21f88dd14a602ac1fe8bf714ad02fe2d4805680570d9c5628001808204943048505001a0b14000814d0f0a02fa000c041128a00043638735005501be00780230982016400784c1058a010456287e31132002c3fe85590656180c5e085790c7607643f7405980b2015e14682f717a607c406a8072800304a411d894504f6) (ReplayFast.packedGroup 6 0x1994010826080bb06bc13e8be119d5008601a805d05220082022c839157a130200dc011006a02ec0e4801b011e0a74022806b11f619bc43880fb01de029410f808b0272085c0788644821319bc43840a5820604a45c2408f8036004404782608037004400d8665184e0a74152409381760ffc49a820f02d60e72035c03100d5023e05d82130326023a00dc03503de006c33280fb012603bc331821b014903be1ed845d08f5029642a8045115200d41458ac5035e02ec07786c90eba18642208cc707fa08d40d680a5083222fc111808a81df02ec20c89690232022a049c2f10df60862048c70d18c501e60e487b2808b069c0d2813907fe085200dc0350176072414881d1025e04d4110817b033a06541ff804502ba05642ff860f00e62f4c1ce809301221224077401180f2006c008837f0172198404140f781760724018827b030102ae01881c904f602e401a80bb177e02ac1fe843702d6295c1c781e70f0604ec0b2825e817300d40d4825c8023006c03c80b9002202ba05cc01b00f202e4057c65d03d9004601a80bb0062004406d80ab07fa02bc21b82d3181210942ee40bf952e085205cc0350022036c0c980b8803702ec01a8079006e0a3432c801b00ce03dc32f80bf1ae21d5c123816504da197447d83ed0466042201ac03507be066a0d9c101024e38120cdc19b006a1f740d9881a83c709bc03541b385ee198c0fc87da82a7125c104401387fe2a5c0a98165042e081c009419b806a0f7c0cd40ad817607240fd80ed015a0d820c0c1b3092e079a05cc0bb039200c413d824f086203b410b8537180202b60568162806b094c027803501721f040d78ae90476078c3de820305020a2c30c87650da2060408284a70f89080e0fd826703120b140cf41e383c60a046d041e38392074409781d30406078c3aa4267818a07ec38a826684a700d43ee41ef896e07bc02e41f1876a02ec0fd81eb03a6062e093879a830b1304162823b10a506061628ad080d307c441140358c4e01e401a866500d1035606a80b680d30b1c03482a5024b0744092818b00d7072413d84b700d60aac1cd8360824b09bc0c5406984a605c41ba8663098100d601a866500f204940348184824b00c4139813880d301a40ad40358cca01e40c082c7006a0a5409282a58cce020a092c1a5039202ec0e8812f190a04940ac8a9706660a941b08235012217fa152c1d1039201ac07f84d6806b06043328079006a094e02e815a806b06940e883750069061633181ec830302ec127815b8cc61f6a09cc139042e04d40e480bb154a0cd40c080ed02c614e41ae80748173242c118888a80f301e432c80b880f3066c32c865f054a0a9c08c883b047607840d782c504a61b1c369865d11f600c405d841901f620ec0e4827b02b62e1403c88cf030a344a153c2a705450aa61628abc854f072405d80310832079a152c65f00d20a8e32e88fa81ff07440e480bb039a04942a580ff056d0a7609a829c8517348414584c0853b072405d81d1083205ee05d812502f6058a145cd21108d00061a8800083ef07dc00042818b72000213fc381000109ee2528000835b06b4000427585d20002138c3a1000109be236800084d30bcc000426786a60002132c5090001098e3e4800084bf130c000425d89fe000212cc7f9000109462a08000849f14ac00041a983520002121c56d000109062b980008463115c0004229887a0002113c571000104e609c8000826b04d40004225983e0002111c331000106260c48000820b0414000421f8962000210dc507000104c60988000842f1edc000421599360002109c3790001083e25d80008413124c000420387f20002100c3f5000107ee3ac800083e7322400041f1892a00020f7c4df000107ae471800083cf239c00041e3916600020d9c1b3000107764bb800083b70e9c00041d9869600020ebcc6700010756558800083a70e3400041d18a4a00020e7c96500010736527800083930d9400041c591da00020e1c5b3000106fe2cb8000836f1ea400041b5923e00020d3c523000106962d78000832f2394000419388ca0002018c031000106466038000831f31640004181884600020bfc40f000100fe01f800082f70efc000417797da00020b9cdf7000105be6ac800082d7328400041639a7600020b0ccf50001056e657800082a70dac000414d977a00020a5cb6d0001051e5c18000827b2d440004137910e0002064c0c9000104be51280008253099400041278ade0002092c4e30001048626a8000823b04bc0004115826e0002083c52d0001040e11480008203160400040ff869a0002078c4d9000103b626e800081d3139400040e78972000206ec9070001036e407800081ab14bc00040d38aea0002063c601000103161a380008177181400040b3800200c430283470eb2280c2d340a192ce0b92008c00106ca181401884a508ca203c26e8361096217845828a13014625ec1bb8010813f000430283ff1a45023e00083650c0a00c440784b70a5612941b784f8804312dc010820d03bd022e00083650c0a13945008d3b061630e41e5403580020d94302803480d700041b28031094a12dc50982aa80d30004018880f0e0e0f0c2ea405d80020d9401884b706da13e426b806d00d208cc29a8d1306c2121c473403589c60d341764001806a000201bc003051a))) (q (q (ReplayFast.packedGroup 6 0x15a009cac503522032006c9a5004601ca005c5fb01ce3812004c54b02ed0016004849f001a004c004800b000a00d40108105002e00dc3d6817d0a7211bc3ce401784aa0b1400b889f109608f40284021800a0a3401881a7020a008407d80f3039228ac192823702ce07d427c4021806204140d38005051a031c12a800903920b1401f82f700420e645e98da5040a019c23f85ab071e114406e8239002e067c468403f800a00243d64035818e00240e482451b1e0bac16780948063097402581dc8043072429d81aa801f17dc124822301d10036004849f001a002c0108035006204141628e1f001e00dc00380c70c4e00243f888d1113e067c220815711920a0c2b085390f1500de0638101123500d6006800b0042003c06381a703a600c401b860f05f203f41f4803502d2344c08881b70366117c0af4035806e031c0e4807509f21e2c17f81988063031c167863d03e60a22007c105018e00240e481d1001e06fc3618035006e0bec3078999009200c40bb81270f16117c1ed863d061e00fc1ce84071a2a0802024c1d900c201242064037818e16ec08683db0f1500d616782f101020c8a018c11d02990086006800b0012016a009c00d009e002e00680090016234c004849f0026004200dc291045e090417e89dd03ae014a009c0310026072425b82e2801b002424f800d000a00240424013896e06e4119836c8023198c468400f8a76006a006c0090cca234a005c8c10013002c004800d04ea0024007865f0042004c005800d0172003c01a80bb051a00dc1cc847f01c2019c044400d81760ffc2308ad504020924131839c8013002c05d801100aa0194006800b017601ac1b0805f00f201bc23480870f1600240388e04810f0724093830a80df01e4005800d017601bc2fe80870ce201a2043c64102960404702406f80f201ac032805f00aa0d8405d806f082e07240b18121061501e6035800b00be003402a8361001e02ec1ff84610402098c038806f14fe1904090871480df072403c405f801a0194005806b00aa0d8405d81c903a204bc0da84d702b214e454b820100be058c0e2810100e21e2a02fc00b03920744097805500d60d840da8159152e0804006800f0176118443d805e80d700d40d4806e80ab00d400581c900ca01ac02a83fd02d602ec631800d001e01c453f808708d21e2c09385390aae022c185811305260c6419a408b839207440e181c0810f02ec602814b02c501c6125824d0ce21d3a035c3fd01761184243809312b201ac53c4055806a06a402a40658016197c0f8800d00e2019401a8567076a0a4c041c1730176104c651826b09a501962b380bb039207440418065039a070c6008190810702ec20c4071931e002a035c4370152032a032c101024e1f32006c00b006a019400680fb005b03bc13a400d8016003c0028065001a01ac01680bb039201bc1b080710202049c3c583ff08c2105c090807989ee12fc03c4071801602ec0e48639178201c418584691c0901be007800b018a069c0d281d303b61c5424b402d861a02ec14c82cf05e23984106806f0aa600b42e38ccf199a35143f7823b058a10fc0cf406b801600140078035017607240d481d1025e072c1b081bf09ee018426b83ef03fe08b429c860f00e61e2c24485ba801b002c03280bb0392318c03580710202049c3c58461090e00344ac8a7905f6032a038c00f001602ec0e48639178218ec234878b0a720434214855680ab07240d38055034901ae032806b001e002c16281c90176318c11c83fd059e0bc40498d77041a154c66781970fde0144545406b806a0ff40b5800b000a003c05d81a903a2072c0df83ef00c208b4307800d021a1e2a032c00b0176197c008c41904e9003e005818903f600d400780110502021c009c66d03d90046007800b031207ec14080ae801f0414005c011001e002c00980b906fe020c6d38021839212dc01884d7015602cc1b040138016003c05c8011002600841588070804302ec0e484b70062036c127879109ae087c13f80ad0669004e05d81c9048a027c2ff801304e2087c08180088017003c05c8011006a0a3417b800b01f60c9406f8035051a0282005c011001e0bdc0fc80bb006a00dc05c80210016199447d87fd0282215c46f8287024608f4159865a80170bdc05d8035006e0a340e48245013e0ce44e580a3014e002c0714021801e004401a86650541003e008802100d6003c613806500e3020c6ad80830cd207b2032c00f0022008403580b7021200440108124803705740e7400f80220084032801b001e00d407d806b158a01c441d88fb0ffa050442b8123056628fc42186cd02661a2c1e7814500eb0f2c0d3807480e32b1401a80fb00d6387c16380710cc620e40d784c1115201140d186c708821b4c46e82350792026473f808c80e307ec0d2855902320d0c48e876f00e21164317861f0b9101c601a80fb02a211ec30783e100e1003e01a80fb0522077c1f2800e80d700c40f140658042006c008808b00d60194613847301050196045806b039200d404980bb01f60bc408685bb00ca058c1f0815300e60f141f1402180421994338887080d702ec0e481d1025e01ac07f8539023a2a5c2ff887b049a058c1cb82b701d9022e0e484b7006201ac04980f680d7072426b8035017606a40978af701220d82010c01b0022) (ReplayFast.packedGroup 6 0xa4018882910721c1c0158593006a11c41e488310936110400f875a806b20bc04b847a8057036c2d885d907b60f841f683c7105a00ac0394031800a053c00c85930b620f6c1e483e1043600c4454801511b900c625e83ed078e01cc018801500563512018ca8b0057039c0c64029803a03ec26080db0fe202ec077813f0fde168413881b10b621c8c1088958803b03ec06a8291016e00ac5554015800a1434304849b06b611043ad859f0da61cd412b825b197a0b642f586230b61003600981570cc60044009801b001a05c458b8015059200a400e87da8053001401886090a1e18643b286d102e200cc56887cb09f61f442f684010c22164c02687d2803b0014287801100620b2411f86090c3209543ad81430dbe1f1c019801d0f961dec3e887c30c2208f430f87d306b60e64238801f085607a404e829e803b0bdc00e4015800a0044009801b006218240068171162e143c30c87650da20a5c00a8ce10f81005600280110062182428786190eb61b4c01487650da21cd43e3803305921f6c38381bd06861f443e587c1007e18440a784b3197a1f4a006c7bd0982006c009801515d2003200ac01105ee089a006c005098208bc009801b01aa09040068011006200cc00a80f5000a182428686190eb61b4c01487c1000a182428686190ec61c0c16388430232047c3e387d10fa602ec1ad867b04a21a4c5a58cf708ba2822018c12d000900ae11780110c1e0fb412c85db01b2112a006c4c10026006c00687bc803b06842c7400d81b603540bf83ed0c1e01f4006401b8026006c01a86590cba0044060801d005623ec13482c510aa08f40d1844111ba00c4468402b800a0a1c003802b051a043c22a88df055e126c220875b0346050c39a85ed0bde14443238148805700140b880b51076192457686d50d920aa200ec0fb020a058447d870700820014383810511261ed41438171016a20ec2c9859b0b3219242ec8aed07da1b5401d86c90dc2215c4b482b50236339c35c873e8037004c00e865d0036197408284c10056001438380db01aa05fc0018291026a039412083ed06f6065201ac0130185007632e801c80630a0c13a401b8982001c015800701aa006a015c6590ff90076009865901d61302009c66d000a00ac32f8105002200d40098003051a0bdc02c817d098222a42c982c5050e014411c85ed14a6013446e4013800a00ac0828011002613044548839058a110c3ec4013805600d401880130cbe0414063801101a6398431d82af1c3e007441480510fc5007606380d31cc2387c31d82af0022041402180510fe22f042bc87ef0b4216dc187801c8087001401987eb0fb2253421f86c7113e22843698d0b106500d601583df000a00ac32f80c7020a1f6c069863b055e3984008888b1c3e00d43be8e5f0ed100d6069814701aa08bc2ea85a110b900ae32f8daf005602f4002800300b100ae05e80050cbe36bc00880350efa2b1433287b5112622ac41d87fd088628dc11d814f00561d6c3b2876310ae1b4c3688703056a28e4673812b07ae0b7201fc005196200643a081870b3900d600280110522035411780350eea16a45e94035800a004414880d5045e0c943ba85a101a1004e13b8013158900c61488012803f00140a18735093a17ac288401580221f2a009c005002202dc06a80d3028e08bc2ee83b10ed9004600980350022001c00a87ad0062004c146800301f60044082800702fa05b40fa80f3046d00560098035006203ec008810500920054162801f00430014285882f04760aec3f8401f8062004c03d4015800e2342009c66d000a00c40098003002a197c02c88d0802b0a340018011018e0314112801f0e2a04c409e80e9091a197c17b86391c82313400a83b300862712009c031002619b432f803f000a004408282c511a220bc3f880210bae1f6201fc0b7000a041c00880d30522012c11784d10681004e0188011003e04143368005002620e4260850f030a10fc11888dc80630044018804e806b004401b80c703d60ed40c584a2806300c43e840218022034c08380208063368400fc0c50022041c06380d30af206445e0800a802300d40188011003e008c0f0883b11a6001411d81d504de1ff447d850f029e00fc162822a807f08940f58229014a087c05f40358022234c008801f04de0a8a018c0110fb9008e07d8003051a037c03b40118062196401180350b6a004201ac005006a00fa011c005003e03140ea81eb04de08940118663000a182426087b102622374164850f01be048c41c8045003208ec73187d9029e1b1c02e820b03ca026c20f85470e1d012613b8b13158900fe1b188d1003e1f841f38107159239941cf4035803e008a018c7d1003e09bc0ad40238792033c30785ba803f199446980050cca00c446f843f14a236bc18681d50ffa143c14384450eca1b4435b865f007e0a3400f88fb004628fc1e78cdd10ad008e002828d03aa1ff428784450eca1b441438225018a02ec01a885712d2046420a80c907fe029200fc00503aa007c011403f800a10fc0ea87fd0a1e11143b286b70eb61b4c14388930f6a20ec05a814f10662bb40c380d7007e0ad4173403f800a07543fe883b0fb2008c1304035800a0bdc37d8ae08047031401140318cca08c44694023820e090a010c3d50c1e01fc0064017800a0bdc1468003019a)) (q (ReplayFast.packedGroup 5 0x5e410e85a3007900460018005000e07b4137803300020a1413c86c90eba0024060849b0cc2184401440098cce000600380bb083200041da8bcb0366128a000c00310e2198c002800f0006001c05d88710832004414381ed04de00cc42f801310462efc433801500720f1432c8b4f0b4200340738401076600042ab82110012032200ac005000e02ec20c84110826058c1fb81c708e219640064013800a000c003826f10be02ec438841900220a1c0b882550032053c149859300260f145a78659073600544334013801e02ec4ac8c090105004600187e70022003c0018007076a159c0b9874f023a063c05d84191796058c08b814b02f201a2008c00310e21f9c00886630017000c0f680d500150046001800f000e21c43f381150022208c6308179051e19640fe4011800a003c00180070fce0464613887103aa00cc008850d10861964220861110cd002e00380bb0832094401281e6800f19b4338800303da1994438865f0016001a008c003001e00143f381d510bd003e007866702ae19c4007c0030f8900362d0806c8017000c43780d30162051c5e080691a1e00042d083b302de10041328009821606ea003c00301b6001c0a38bc11a1e000407381f7001e04da003c0030b6a01a40584003800a004c008801b001a03ec0038003002e00bc011800501f60a340b6801708de00440638037005a05f4005800909d1001e0028013001a03ec00d80110066007c00385b5003a2b140178027004218441e484351902248c2fc85f5080638140bb854b0ac1009e009801b001a03ec00f883b005a20ba010c0fb0022009c08282c5005a0082013c005115602d43fe88df0b26053c00a401d8026006c006801f057e0a4400385b501f60044374832513320f840aa40078022030400e8ac5004e00ac41d8007107100ae002814f0032164c00a85610053237c00388dc804f130400387fc803f004c006801b0cc6007a012c1631315007e00280fb002200743be8ac5003e009441487e3109200a401388308053001400880330c2220ba013c005107220943c282c7093611043b2882f03461b4435b813f01de17b4673882d009a1d0429f8ba0804b001400e8ac5003e00443be80250982018c00280110efa009407d81750fe10096002823b058e18246708e63029e006409187d90d8e0794105805d0da6009c57680d7004a1a641c98547083e1a6a00fc0fb003e0bec30782e5005220e402383ed006a111a014c005003e0bec17282f11c3e0b641648011003a1df431386090052053c00c8aed18821b5436c861f0d921b8438883430536060c08d81e900c61ec2014c0f90981007e002801101f6) (q (ReplayFast.packedGroup 2 0x2e1430885a10056237c41d849b001a10043b2821110ae1b442c6400f8006001400381ed04de02ec20c8001050a3024208841302c60fdc33380c111be071c23886610019002e00380bb083209d4000866f00020e14001800f000e07b405d8419000203540058119023a045454b8413082a058c00886671076) (ReplayFast.packedGroup 1 0x10006127a000c0070176106413a80010cde000c002800b000e02ec20c8001050a07b41378033001e0f1400480c10cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2472822 : (runProg 6 (evenMask 217) (s2472822,get4 s2472822 0) p2472822).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  intro h10 h14 h26 h60 h64 h108 h123 h125
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u9 := (R u26 (R u14 (R u10 Z446 10) 14) 26)
  have u12 := (R u26 (R u14 (R u10 Z452 10) 14) 26)
  have u2 := (R u26 (R u14 (R u10 Z457 10) 14) 26)
  have u42 := (R u26 (R u14 (R u10 Z459 10) 14) 26)
  have u78 := (R u14 Z652 14)
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u60 (R u57 (R u26 Z2950 26) 57) 60)
  have u124 := (R u60 Z3052 60)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472822 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),Z4000,(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9),(R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9)⟩,(R u71 Z1175 71),(R u121 Z2100 121),(R u121 Z2977 121)⟩,⟨⟨(R u71 Z365 71),Z4087,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u60 Z1403 60),Z2414,Z3323⟩,⟨Z811,Z1594,Z2647,Z3656⟩,⟨Z1002,(R Z1865 u108 108),Z2796,Z3901⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4034,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1219,Z2175,(R u57 Z3118 57)⟩,⟨⟨Z520,Z4106,Z520,Z520⟩,Z1475,(R (R Z2482 u108 108) u128 128),Z3390⟩,⟨(R u26 Z873 26),(R Z1655 u128 128),Z2674,Z3753⟩,⟨Z1025,(R u101 Z1901 101),Z2834,(R Z3922 u42 42)⟩⟩,⟨⟨⟨Z181,Z4051,Z181,Z181⟩,(R u57 Z1248 57),(R u60 Z2231 60),(R Z3209 u125 125)⟩,⟨⟨(R (R Z598 u74 74) u108 108),Z4128,(R (R Z598 u74 74) u108 108),(R (R Z598 u74 74) u108 108)⟩,(R u26 (R u14 Z1512 14) 26),(R u121 Z2532 121),Z3534⟩,⟨(R Z915 u90 90),(R (R Z1737 u2 2) u42 42),(R u37 Z2703 37),Z3821⟩,⟨Z1076,Z1957,Z2888,(R Z3943 u12 12)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4068,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1366,Z2361,(R u64 (R u60 Z3271 60) 64)⟩,⟨⟨(R u71 Z740 71),Z4146,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1566,Z2590,Z3591⟩,⟨Z954,Z1813,Z2769,Z3862⟩,⟨(R u7 Z1135 7),Z2051,(R u57 Z2920 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4004,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1193,Z2112,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u71 Z369 71),Z4091,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u60 Z1412 60),Z2424,Z3333⟩,⟨(R u65 Z840 65),Z1600,Z2651,Z3668⟩,⟨Z1008,(R Z1869 u108 108),Z2801,Z3907⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4038,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1223,Z2194,(R u64 Z3160 64)⟩,⟨⟨Z526,Z4110,Z526,Z526⟩,(R Z1497 u125 125),(R (R Z2487 u108 108) u128 128),Z3456⟩,⟨(R u26 Z882 26),Z1659,Z2680,Z3775⟩,⟨(R Z1049 u5 5),(R u37 Z1908 37),Z2841,Z3926⟩⟩,⟨⟨⟨Z186,Z4055,Z186,Z186⟩,(R u121 Z1277 121),(R u37 Z2285 37),(R u64 Z3220 64)⟩,⟨⟨Z637,(R Z4132 u42 42),Z637,Z637⟩,(R u26 (R u14 Z1519 14) 26),(R Z2562 u58 58),Z3564⟩,⟨Z921,Z1753,(R u37 Z2716 37),Z3826⟩,⟨Z1104,(R u37 (R u7 Z1974 7) 37),Z2895,(R Z3947 u12 12)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4072,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1384,Z2372,(R u64 Z3279 64)⟩,⟨⟨(R u71 Z748 71),Z4151,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1578,Z2594,Z3610⟩,⟨Z964,Z1822,Z2780,Z3868⟩,⟨(R u7 Z1145 7),Z2055,(R u57 Z2925 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4008 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1200,(R (R Z2165 u74 74) u108 108),(R u57 Z3013 57)⟩,⟨⟨(R u65 Z427 65),Z4096,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1437,Z2434,Z3351⟩,⟨(R u65 Z851 65),Z1634,Z2657,Z3699⟩,⟨Z1016,(R u37 Z1876 37),Z2805,Z3913⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4042,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1227,Z2211,Z3201⟩,⟨⟨Z541,(R Z4115 u42 42),Z541,Z541⟩,(R u26 Z1501 26),(R u57 Z2497 57),Z3508⟩,⟨Z897,(R u37 (R u1 Z1678 1) 37),Z2689,Z3782⟩,⟨Z1056,(R u101 Z1933 101),Z2855,Z3931⟩⟩,⟨⟨⟨Z190,Z4059,Z190,Z190⟩,(R u26 (R u10 Z1305 10) 26),(R u101 Z2313 101),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u14 Z676 14),(R Z4136 u42 42),(R u14 Z676 14),(R u14 Z676 14)⟩,Z1535,(R Z2567 u58 58),Z3570⟩,⟨Z935,Z1758,(R u101 Z2738 101),Z3833⟩,⟨Z1120,(R u101 (R u71 Z2000 71) 101),Z2904,(R (R Z3951 u12 12) u42 42)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4077,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1391 u123 123),Z2382,(R u64 (R u60 Z3283 60) 64)⟩,⟨⟨Z790,Z4156,Z790,Z790⟩,Z1583,Z2619,Z3633⟩,⟨Z970,Z1841,Z2786,Z3877⟩,⟨(R u71 Z1161 71),Z2059,(R (R u57 Z2929 57) u58 58),(R Z3990 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4012,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1212,(R (R Z2169 u74 74) u108 108),(R u60 (R Z3076 u58 58) 60)⟩,⟨⟨Z493,Z4102,Z493,Z493⟩,Z1447,Z2463,Z3384⟩,⟨Z864,Z1643,(R u60 Z2662 60),Z3725⟩,⟨Z1020,(R u101 Z1891 101),Z2817,Z3917⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u12 12),Z4046,(R (R Z162 u2 2) u12 12),(R (R Z162 u2 2) u12 12)⟩,Z1235,(R (R Z2220 u108 108) u123 123),(R (R Z3205 u125 125) u128 128)⟩,⟨⟨(R (R Z594 u74 74) u108 108),Z4120,(R (R Z594 u74 74) u108 108),(R (R Z594 u74 74) u108 108)⟩,(R u14 Z1508 14),(R u121 Z2519 121),Z3521⟩,⟨Z909,(R u101 (R u65 Z1704 65) 101),(R Z2697 u124 124),Z3787⟩,⟨Z1067,(R u101 Z1937 101),(R u64 Z2867 64),Z3937⟩⟩,⟨⟨⟨Z285,Z4064,Z285,Z285⟩,Z1358,Z2329,(R u64 (R u60 Z3265 60) 64)⟩,⟨⟨(R u7 Z723 7),Z4141,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1553,Z2583,Z3577⟩,⟨Z947,Z1765,Z2753,Z3854⟩,⟨Z1126,Z2033,(R Z2909 u128 128),(R Z3955 u12 12)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4081,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u26 Z1395 26),Z2406,Z3319⟩,⟨⟨Z802,Z4161,Z802,Z802⟩,Z1588,(R Z2642 u123 123),Z3651⟩,⟨Z995,Z1847,Z2792,Z3892⟩,⟨(R u71 Z1169 71),(R u57 Z2076 57),(R u121 Z2942 121),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4001,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1177,(R u121 Z2102 121),(R u121 Z2978 121)⟩,⟨⟨(R u71 Z366 71),Z4088,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u26 Z1405 26),Z2415,Z3325⟩,⟨(R u1 Z814 1),Z1595,Z2648,Z3658⟩,⟨Z1003,(R Z1866 u108 108),Z2797,Z3902⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4035,(R Z87 u74 74),(R Z87 u74 74)⟩,Z1220,Z2179,(R u57 Z3123 57)⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,Z1476,(R (R Z2484 u108 108) u128 128),Z3424⟩,⟨(R u26 Z875 26),(R Z1656 u128 128),Z2676,Z3756⟩,⟨Z1028,(R u101 (R Z1904 u69 69) 101),Z2836,Z3923⟩⟩,⟨⟨⟨Z182,Z4052,Z182,Z182⟩,(R u57 Z1253 57),(R u60 Z2240 60),Z3211⟩,⟨⟨Z599,Z4129,Z599,Z599⟩,(R u26 Z1513 26),Z2537,Z3547⟩,⟨(R Z916 u90 90),Z1749,(R u37 Z2710 37),Z3823⟩,⟨Z1083,(R u37 (R u7 Z1962 7) 37),Z2889,(R Z3944 u12 12)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4069,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1368,Z2366,(R u64 (R u60 Z3275 60) 64)⟩,⟨⟨(R u71 Z742 71),Z4147,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1571,Z2591,Z3593⟩,⟨Z956,Z1814,Z2770,Z3863⟩,⟨(R u7 Z1137 7),Z2052,(R u57 Z2922 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4005,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1194,Z2148,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u71 Z370 71),Z4092,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1425,Z2427,Z3335⟩,⟨(R u65 Z843 65),Z1605,(R u60 Z2652 60),Z3670⟩,⟨Z1009,(R Z1870 u108 108),Z2802,Z3908⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4039,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1224,Z2195,(R u64 Z3161 64)⟩,⟨⟨Z529,Z4112,Z529,Z529⟩,(R Z1498 u125 125),Z2488,Z3488⟩,⟨(R Z887 u2 2),(R u37 (R u1 Z1666 1) 37),Z2683,Z3776⟩,⟨Z1051,(R u37 Z1910 37),Z2843,Z3927⟩⟩,⟨⟨⟨Z187,(R Z4056 u42 42),Z187,Z187⟩,(R u121 Z1279 121),Z2299,Z3237⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R Z4133 u42 42),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,(R u14 Z1520 14),(R Z2563 u58 58),Z3566⟩,⟨Z922,Z1754,(R u101 Z2729 101),Z3828⟩,⟨Z1106,(R u101 (R u71 Z1988 71) 101),Z2897,(R Z3948 u12 12)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4073,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1388,(R Z2377 u78 78),(R u64 Z3280 64)⟩,⟨⟨(R u71 Z749 71),Z4152,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1580,Z2615,Z3613⟩,⟨Z966,Z1827,Z2781,Z3874⟩,⟨(R u7 Z1148 7),Z2056,(R u57 Z2926 57),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4009,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1206,(R (R Z2166 u74 74) u108 108),(R u57 Z3014 57)⟩,⟨⟨(R u65 Z430 65),Z4099,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R Z1442 u90 90) u124 124),Z2435,Z3352⟩,⟨(R u65 Z854 65),Z1635,(R u60 Z2658 60),Z3706⟩,⟨Z1017,(R u37 Z1885 37),Z2806,Z3914⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4043,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1228,Z2214,Z3202⟩,⟨⟨Z545,Z4116,Z545,Z545⟩,(R u26 Z1505 26),(R u57 Z2499 57),Z3509⟩,⟨Z902,(R u101 (R u65 Z1692 65) 101),Z2692,Z3783⟩,⟨Z1058,(R u101 Z1934 101),Z2858,Z3932⟩⟩,⟨⟨⟨Z247,Z4060,Z247,Z247⟩,(R (R u26 Z1310 26) u58 58),(R u101 Z2317 101),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z716 7),(R Z4138 u42 42),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1541,Z2573,Z3572⟩,⟨Z938,Z1760,(R u101 Z2742 101),Z3835⟩,⟨Z1122,Z2011,(R Z2906 u128 128),(R Z3952 u12 12)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4078,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z1392 u123 123),Z2383,(R u64 Z3284 64)⟩,⟨⟨Z791,Z4157,Z791,Z791⟩,Z1584,Z2630,Z3641⟩,⟨Z973,Z1842,Z2788,Z3880⟩,⟨(R u71 Z1163 71),Z2060,(R u121 Z2932 121),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4013,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1213,Z2170,(R u57 Z3110 57)⟩,⟨⟨Z512,Z4103,Z512,Z512⟩,Z1469,Z2465,Z3385⟩,⟨(R u26 Z866 26),Z1644,(R u60 Z2664 60),Z3729⟩,⟨Z1021,(R u101 Z1892 101),Z2824,Z3919⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u12 12),Z4048,(R (R Z163 u2 2) u12 12),(R (R Z163 u2 2) u12 12)⟩,(R u57 (R u26 Z1239 26) 57),(R (R Z2221 u108 108) u123 123),(R (R Z3206 u125 125) u128 128)⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z4121,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,Z1509,(R u121 Z2523 121),Z3524⟩,⟨(R Z911 u90 90),Z1712,(R Z2698 u124 124),Z3789⟩,⟨(R Z1070 u69 69),(R u101 Z1938 101),(R u64 Z2874 64),Z3938⟩⟩,⟨⟨⟨Z289,Z4065,Z289,Z289⟩,Z1363,(R u14 Z2349 14),(R u64 Z3267 64)⟩,⟨⟨(R u71 Z733 71),Z4142,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1554,Z2586,Z3578⟩,⟨Z948,Z1773,Z2758,Z3858⟩,⟨Z1128,Z2035,(R Z2910 u128 128),(R Z3956 u12 12)⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4083,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u26 Z1396 26),Z2409,Z3320⟩,⟨⟨Z803,Z4163,Z803,Z803⟩,Z1589,(R Z2644 u123 123),Z3652⟩,⟨Z996,Z1850,Z2793,(R Z3895 u12 12)⟩,⟨(R u71 Z1171 71),(R (R Z2086 u9 9) u42 42),(R u121 Z2943 121),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4002,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1182,(R u121 Z2106 121),(R u121 Z2980 121)⟩,⟨⟨(R u71 Z367 71),Z4089,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u60 (R u26 Z1407 26) 60),Z2418,Z3327⟩,⟨(R u1 Z821 1),Z1597,(R u60 Z2649 60),Z3663⟩,⟨Z1004,Z1867,Z2798,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4036,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1221,Z2191,(R u57 Z3124 57)⟩,⟨⟨Z523,Z4108,Z523,Z523⟩,(R Z1495 u125 125),(R Z2485 u128 128),Z3427⟩,⟨Z877,(R Z1657 u128 128),Z2677,Z3757⟩,⟨Z1032,Z1905,Z2837,Z3924⟩⟩,⟨⟨⟨Z184,Z4053,Z184,Z184⟩,(R u121 Z1274 121),(R (R Z2245 u12 12) u42 42),(R u64 Z3215 64)⟩,⟨⟨(R u14 Z602 14),Z4130,(R u14 Z602 14),(R u14 Z602 14)⟩,(R u26 (R u14 Z1517 14) 26),Z2541,Z3550⟩,⟨Z917,Z1750,(R u37 Z2712 37),Z3824⟩,⟨Z1098,(R u37 (R u7 Z1971 7) 37),Z2891,(R Z3945 u12 12)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4070 u42 42),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1379,Z2367,(R u64 (R u60 Z3276 60) 64)⟩,⟨⟨(R u71 Z745 71),Z4148,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1572,Z2592,Z3594⟩,⟨Z958,Z1817,Z2771,Z3864⟩,⟨(R u7 Z1139 7),Z2053,(R u57 Z2923 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4006,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1195,Z2160,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z386,Z4094,Z386,Z386⟩,Z1426,Z2430,Z3337⟩,⟨(R u65 Z845 65),Z1606,(R u60 Z2655 60),Z3689⟩,⟨Z1012,(R u37 Z1873 37),Z2803,Z3909⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4040,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1225,Z2196,(R u64 Z3173 64)⟩,⟨⟨Z535,Z4113,Z535,Z535⟩,(R Z1499 u125 125),(R u57 Z2490 57),Z3500⟩,⟨Z891,(R u37 (R u1 Z1672 1) 37),Z2685,Z3778⟩,⟨Z1053,(R u37 Z1911 37),Z2847,Z3928⟩⟩,⟨⟨⟨Z188,Z4057,Z188,Z188⟩,(R u121 Z1280 121),(R u101 Z2304 101),Z3257⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z4134 u42 42),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,Z1528,(R Z2565 u58 58),Z3568⟩,⟨Z924,Z1755,(R u101 Z2732 101),Z3829⟩,⟨Z1110,(R u101 (R u71 Z1997 71) 101),Z2898,(R Z3949 u12 12)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4074,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1389 u123 123),(R Z2379 u78 78),(R u64 (R u60 Z3281 60) 64)⟩,⟨⟨(R u71 Z751 71),Z4153,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1581,Z2616,Z3620⟩,⟨Z968,Z1833,Z2783,Z3875⟩,⟨(R u7 Z1149 7),Z2057,(R u57 Z2927 57),Z3988⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4010,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1209,(R (R Z2167 u74 74) u108 108),(R u57 Z3015 57)⟩,⟨⟨(R u65 Z431 65),Z4100,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1443 u90 90) u124 124),(R u64 Z2447 64),Z3353⟩,⟨(R u65 Z856 65),Z1637,Z2660,Z3716⟩,⟨Z1018,(R u37 (R Z1888 u5 5) 37),Z2811,Z3915⟩⟩,⟨⟨⟨Z141,Z4044,Z141,Z141⟩,Z1229,(R (R Z2217 u108 108) u123 123),Z3203⟩,⟨⟨Z577,Z4118,Z577,Z577⟩,(R u26 (R u14 Z1506 14) 26),(R u57 Z2503 57),Z3512⟩,⟨Z903,(R u101 (R u65 Z1698 65) 101),(R Z2694 u124 124),Z3784⟩,⟨Z1062,(R u101 Z1935 101),Z2859,Z3935⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4061,(R u14 Z261 14),(R u14 Z261 14)⟩,Z1341,(R u101 Z2320 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u7 Z719 7),(R Z4139 u42 42),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1547 u78 78) u90 90),Z2579,Z3574⟩,⟨Z944,Z1761,(R u101 Z2745 101),Z3839⟩,⟨Z1124,Z2022,(R Z2907 u128 128),(R Z3953 u12 12)⟩⟩,⟨⟨⟨Z334,Z4079,Z334,Z334⟩,(R Z1393 u123 123),Z2389,(R u64 Z3288 64)⟩,⟨⟨Z794,Z4158,Z794,Z794⟩,Z1585,Z2639,Z3645⟩,⟨Z992,Z1843,Z2790,Z3881⟩,⟨(R u71 Z1165 71),Z2061,(R u121 Z2933 121),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4015,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1215,Z2172,(R u57 Z3111 57)⟩,⟨⟨(R (R Z514 u9 9) u12 12),Z4104,(R (R Z514 u9 9) u12 12),(R (R Z514 u9 9) u12 12)⟩,Z1470,Z2470,Z3386⟩,⟨Z868,Z1646,(R u60 Z2665 60),Z3741⟩,⟨Z1022,(R u101 Z1898 101),Z2830,Z3920⟩⟩,⟨⟨⟨Z178,Z4049,Z178,Z178⟩,(R u57 (R u26 Z1242 26) 57),Z2228,(R (R Z3207 u125 125) u128 128)⟩,⟨⟨(R (R Z596 u74 74) u108 108),Z4124,(R (R Z596 u74 74) u108 108),(R (R Z596 u74 74) u108 108)⟩,(R u14 Z1510 14),(R u121 Z2525 121),Z3530⟩,⟨(R Z912 u90 90),Z1724,(R Z2699 u124 124),Z3792⟩,⟨(R Z1072 u69 69),(R u101 Z1939 101),Z2882,(R Z3940 u12 12)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4066,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1364,Z2356,(R u64 (R u60 Z3269 60) 64)⟩,⟨⟨(R u71 Z736 71),Z4143,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1564,Z2588,Z3579⟩,⟨Z950,Z1787,Z2760,Z3859⟩,⟨Z1129,Z2048,(R Z2911 u128 128),(R Z3958 u12 12)⟩⟩,⟨⟨⟨(R u71 Z362 71),(R Z4085 u42 42),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u60 (R u26 Z1398 26) 60),Z2411,Z3321⟩,⟨⟨Z804,Z4164,Z804,Z804⟩,Z1590,(R Z2645 u123 123),Z3653⟩,⟨Z999,Z1857,Z2794,(R Z3896 u12 12)⟩,⟨(R u71 Z1172 71),(R u121 Z2093 121),(R u121 Z2944 121),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4003,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1183,(R u121 Z2109 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u71 Z368 71),Z4090,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u60 (R u26 Z1409 26) 60),Z2420,Z3328⟩,⟨(R u1 Z823 1),Z1598,Z2650,Z3665⟩,⟨Z1005,(R Z1868 u108 108),Z2799,Z3906⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4037,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1222,Z2193,Z3158⟩,⟨⟨Z525,Z4109,Z525,Z525⟩,(R Z1496 u125 125),(R (R Z2486 u108 108) u128 128),Z3430⟩,⟨(R u26 Z879 26),(R Z1658 u128 128),Z2679,Z3763⟩,⟨(R Z1046 u5 5),(R u37 Z1906 37),Z2839,Z3925⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,(R u121 Z1276 121),Z2276,(R u64 Z3219 64)⟩,⟨⟨(R u14 Z609 14),Z4131,(R u14 Z609 14),(R u14 Z609 14)⟩,(R u26 Z1518 26),Z2548,Z3563⟩,⟨Z919,Z1752,(R u37 Z2714 37),Z3825⟩,⟨Z1102,(R u37 (R u7 Z1973 7) 37),Z2892,(R Z3946 u12 12)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4071,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1381,Z2369,(R u64 (R u60 Z3277 60) 64)⟩,⟨⟨(R u71 Z746 71),Z4149,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1577,Z2593,Z3609⟩,⟨Z961,Z1818,Z2772,Z3866⟩,⟨(R u7 Z1141 7),Z2054,(R u57 Z2924 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4007,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1197,(R Z2164 u108 108),(R u57 Z3012 57)⟩,⟨⟨(R u65 Z424 65),Z4095,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1428,Z2432,Z3339⟩,⟨(R u65 Z849 65),Z1633,(R u60 Z2656 60),Z3691⟩,⟨Z1015,(R u37 Z1875 37),Z2804,Z3910⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4041 u42 42),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1226,Z2207,(R Z3183 u58 58)⟩,⟨⟨Z538,(R Z4114 u42 42),Z538,Z538⟩,Z1500,(R u57 Z2493 57),Z3501⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),Z2686,Z3780⟩,⟨Z1054,(R u101 Z1932 101),Z2850,Z3930⟩⟩,⟨⟨⟨Z189,Z4058,Z189,Z189⟩,(R Z1282 u90 90),(R u101 Z2307 101),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u14 (R u10 Z659 10) 14),(R Z4135 u42 42),(R u14 (R u10 Z659 10) 14),(R u14 (R u10 Z659 10) 14)⟩,Z1530,(R Z2566 u58 58),Z3569⟩,⟨Z926,Z1756,(R u101 Z2736 101),Z3830⟩,⟨Z1111,(R u101 (R u71 Z1999 71) 101),Z2901,(R Z3950 u12 12)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4075,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1390 u123 123),(R Z2380 u78 78),(R u64 (R u60 Z3282 60) 64)⟩,⟨⟨Z754,Z4154,Z754,Z754⟩,Z1582,Z2618,Z3632⟩,⟨Z969,Z1839,Z2784,Z3876⟩,⟨(R u71 Z1158 71),Z2058,(R u57 Z2928 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4011,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1210,(R Z2168 u74 74),(R u64 (R u60 Z3071 60) 64)⟩,⟨⟨(R Z436 u74 74),Z4101,(R Z436 u74 74),(R Z436 u74 74)⟩,(R (R Z1444 u90 90) u124 124),(R u64 Z2454 64),Z3382⟩,⟨Z859,Z1638,(R u60 Z2661 60),Z3722⟩,⟨Z1019,(R u101 Z1890 101),Z2813,Z3916⟩⟩,⟨⟨⟨Z160,Z4045,Z160,Z160⟩,Z1231,(R (R Z2219 u108 108) u123 123),Z3204⟩,⟨⟨(R Z593 u74 74),Z4119,(R Z593 u74 74),(R Z593 u74 74)⟩,(R u26 Z1507 26),(R u121 Z2516 121),Z3515⟩,⟨Z906,(R u101 (R u65 Z1703 65) 101),(R Z2695 u124 124),Z3786⟩,⟨Z1064,(R u101 Z1936 101),Z2863,Z3936⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4063,(R u14 Z267 14),(R u14 Z267 14)⟩,Z1355,(R Z2325 u125 125),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z722 7),Z4140,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1551 u78 78) u90 90),Z2580,Z3575⟩,⟨Z945,Z1763,(R Z2748 u125 125),Z3840⟩,⟨Z1125,Z2029,Z2908,(R Z3954 u12 12)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4080,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1394,Z2404,Z3317⟩,⟨⟨Z801,Z4160,Z801,Z801⟩,Z1586,(R Z2641 u123 123),Z3647⟩,⟨Z994,Z1845,Z2791,Z3883⟩,⟨(R u71 Z1167 71),Z2064,(R u121 Z2934 121),Z3993⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4016,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1217,Z2174,(R u57 Z3112 57)⟩,⟨⟨(R (R Z515 u9 9) u12 12),(R Z4105 u42 42),(R (R Z515 u9 9) u12 12),(R (R Z515 u9 9) u12 12)⟩,Z1472,Z2476,Z3388⟩,⟨(R u26 Z869 26),(R Z1654 u128 128),(R u60 Z2667 60),Z3752⟩,⟨Z1023,(R u101 Z1899 101),Z2833,(R Z3921 u42 42)⟩⟩,⟨⟨⟨Z179,Z4050,Z179,Z179⟩,(R u57 (R u26 Z1244 26) 57),(R u60 Z2229 60),(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R Z597 u108 108),Z4125,(R Z597 u108 108),(R Z597 u108 108)⟩,(R u26 Z1511 26),(R u121 Z2529 121),Z3531⟩,⟨(R Z914 u90 90),(R (R Z1734 u2 2) u42 42),Z2700,Z3820⟩,⟨(R Z1075 u69 69),(R u101 Z1940 101),Z2886,(R Z3941 u12 12)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u78 78),Z4067,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,Z1365,Z2358,(R u64 (R u60 Z3270 60) 64)⟩,⟨⟨(R u71 Z739 71),Z4145,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1565,Z2589,Z3589⟩,⟨Z952,Z1799,Z2766,Z3861⟩,⟨(R u7 Z1132 7),Z2049,(R u57 Z2919 57),(R Z3959 u12 12)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z4086 u42 42),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u60 Z1401 60),Z2412,Z3322⟩,⟨⟨(R Z806 u78 78),Z4167,(R Z806 u78 78),(R Z806 u78 78)⟩,Z1592,(R Z2646 u123 123),Z3654⟩,⟨Z1000,Z1860,Z2795,Z3900⟩,⟨(R u71 Z1174 71),(R u121 Z2096 121),(R (R (R u121 Z2945 121) u123 123) u125 125),Z3998⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472822 ok2472822)
