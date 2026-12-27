import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2371750 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12885590080) (lf 155653) (lf 155653)) (lf 106113677861009) (lf 745549) (lf 3219847)) (node (node (lf 1302673) (lf 17046683760) (lf 1302673) (lf 1302673)) (lf 11812577450) (lf 1761367) (lf 3260743)) (node (lf 47830433718291) (lf 279253416822489110) (lf 105785658223678075989245982) (lf 14362402902)) (node (lf 88521223397517) (lf 96111964126363120197550110) (lf 140203773485231) (lf 17046683688))) (node (node (node (lf 2483101701) (lf 15033983072) (lf 2483101701) (lf 2483101701)) (lf 29140078370853) (lf 5436448837) (lf 3260687)) (node (lf 3288604689) (lf 11879702695) (lf 15034163352) (lf 3162463)) (node (lf 118209782145171) (lf 34638710399019) (lf 53332622934096) (lf 102264782405656)) (node (lf 6375612447) (lf 140200551866527) (lf 1007699) (lf 139649520484396))) (node (node (node (lf 1630343) (lf 17046683720) (lf 1630343) (lf 1630343)) (lf 26940786663461) (lf 1695943) (lf 3211553)) (node (lf 5570207763) (lf 62126769446957) (lf 51133398294557) (lf 3244399)) (node (lf 119309428007063) (lf 68723570860085) (lf 1958055) (lf 10469408796)) (node (lf 1318945) (lf 141300197744817) (lf 8523833451) (lf 102266795671606))) (node (node (node (lf 86321394720901) (lf 15033172052) (lf 86321394720901) (lf 86321394720901)) (lf 129204361732267) (lf 114912791199888) (lf 3178813)) (node (lf 29138736029701) (lf 3959873587) (lf 123160135155916) (lf 1105972)) (node (lf 120407194837147) (lf 35738356244535) (lf 62129722712109) (lf 11543085096)) (node (lf 53330676293649) (lf 46734412161093) (lf 572024230804963390) (lf 13087752250)))) (node (node (node (node (lf 1106053) (lf 12885884992) (lf 1106053) (lf 1106053)) (lf 2617548835) (lf 12175328519692063703106) (lf 3285391)) (node (lf 1433735) (lf 11812577420) (lf 531472590289027094) (lf 3195211)) (node (lf 47832446984211) (lf 531458844581478422) (lf 123710025162911) (lf 1106032)) (node (lf 121506840682637) (lf 106115691405487) (lf 62129856946225) (lf 105564659515436))) (node (node (node (lf 4630814725) (lf 1597560) (lf 4630814725) (lf 4630814725)) (lf 10773096719422698307588) (lf 7315497029) (lf 3195157)) (node (lf 9731940489) (lf 12819226795) (lf 6376087635) (lf 3318163)) (node (lf 7896026205551422750854) (lf 4501275802401721630746) (lf 141302345490653) (lf 10201137176)) (node (lf 4228112407) (lf 9371810785588483047582) (lf 679987) (lf 548916))) (node (node (node (lf 40134925950981) (lf 14362992726) (lf 40134925950981) (lf 40134925950981)) (lf 216195324652584968) (lf 53331750395977) (lf 3178789)) (node (lf 10134659219) (lf 62125695639569) (lf 53332555767837) (lf 3252619)) (node (lf 6789122479188201341064) (lf 35738221977629) (lf 7449976939) (lf 10469531676)) (node (lf 35736342749209) (lf 141300197630113) (lf 68727732019261) (lf 12214403126))) (node (node (node (lf 112710479093893) (lf 17046683732) (lf 112710479093893) (lf 112710479093893)) (lf 129205167055019) (lf 6107619411) (lf 3309885)) (node (lf 46731190509573) (lf 3959840787) (lf 1826911) (lf 12483354682)) (node (lf 102815008776339) (lf 35738356211759) (lf 68726792233005) (lf 12885426216)) (node (lf 87046201075363972919820304) (lf 1630279) (lf 140754603065534) (lf 12482936890)))) (node (node (node (node (lf 1204359) (lf 1597512) (lf 1204359) (lf 1204359)) (lf 2886000675) (lf 1925325) (lf 3178761)) (node (lf 927837191354318982) (lf 7449485359) (lf 122060287959238) (lf 3342667)) (node (lf 84023517546408279781031942) (lf 104465954168982) (lf 8265145767599913156766) (lf 1106044)) (node (lf 990879889489084564) (lf 106115691372703) (lf 62129789829168) (lf 11543371820))) (node (node (node (lf 1105927) (lf 17047249022) (lf 1105927) (lf 1105927)) (lf 30239321546787) (lf 14832738445) (lf 3227927)) (node (lf 11879456905) (lf 8781505959783715651750) (lf 14967087323) (lf 3260771)) (node (lf 18143619751945) (lf 12752216234) (lf 9445746397716005191888) (lf 117657945423896)) (node (lf 10805829787) (lf 35738356260897) (lf 8121147447) (lf 1695796))) (node (node (node (lf 40134926082057) (lf 1695856) (lf 40134926082057) (lf 40134926082057)) (lf 26391030824968) (lf 62128917192777) (lf 3162407)) (node (lf 1220629) (lf 106114751783085) (lf 51132995575837) (lf 10201653272)) (node (lf 7969822190145161576584) (lf 33538661785629) (lf 7449960547) (lf 13892812828)) (node (lf 35736342732825) (lf 1153027620231053472) (lf 68727664902204) (lf 117659958689846))) (node (node (node (lf 253969) (lf 14362312790) (lf 253969) (lf 253969)) (lf 1417261) (lf 51132995624981) (lf 3277119)) (node (lf 83418980732527781374738436) (lf 32988906012708) (lf 69825498701911) (lf 1597575)) (node (lf 1286173) (lf 69823350956063) (lf 69826572574827) (lf 647208)) (node (lf 106113677910169) (lf 44535120453701) (lf 141304358772929) (lf 12483231802)))) (node (node (node (node (lf 1597603) (lf 1597524) (lf 1597603) (lf 1597603)) (lf 11409866915) (lf 1925315) (lf 3244301)) (node (lf 5435957261) (lf 4228243495) (lf 122060220711062) (lf 3178845)) (node (lf 100615985504407) (lf 12886417590) (lf 1843297) (lf 10200875032)) (node (lf 1302559) (lf 105015911309487) (lf 1007735) (lf 123156845821996))) (node (node (node (lf 581639) (lf 14362001480) (lf 581639) (lf 581639)) (lf 11745419427) (lf 647239) (lf 3244315)) (node (lf 7674638256168252833928) (lf 62125695688745) (lf 1810525) (lf 3195245)) (node (lf 17593863929864) (lf 35738222026805) (lf 9445746397715736690848) (lf 10201563160)) (node (lf 12819095707) (lf 35738289045536) (lf 8523849851) (lf 917556))) (node (node (node (lf 84122371432581) (lf 1695868) (lf 84122371432581) (lf 84122371432581)) (lf 10994736874783114616866) (lf 101553310987325458780586000) (lf 3326247)) (node (lf 46731190509587) (lf 3691421747) (lf 105181121531399715726917660) (lf 1105960)) (node (lf 10404369013426501156891) (lf 95507501207548606221221916) (lf 4501501009324950700074) (lf 10469900316)) (node (lf 53330676293661) (lf 581699) (lf 69827243663423) (lf 12214829110))) (node (node (node (lf 385055) (lf 15033401440) (lf 385055) (lf 385055)) (lf 59927477755949) (lf 50583239802900) (lf 3227973)) (node (lf 85771907383428) (lf 32988905898004) (lf 69825364451359) (lf 1695879)) (node (lf 33537319477269) (lf 69823216705583) (lf 13503521126143666798638) (lf 15033172008)) (node (lf 123705863938201) (lf 360328107062231048) (lf 17248813248) (lf 13087801408))))) (node (node (node (node (node (lf 286725) (lf 117660629778496) (lf 286725) (lf 286725)) (lf 123708011454617) (lf 876621) (lf 3227907)) (node (node (lf 1433745) (lf 1015928) (lf 1433745) (lf 1433745)) (lf 96768634470540) (lf 52232641372183) (lf 3293511)) (node (lf 30238650343447) (lf 531458844581576742) (lf 140202833862875) (lf 15033171975)) (node (lf 121506840682651) (lf 96114251527134608856825886) (lf 17114718383) (lf 11543150636))) (node (node (node (lf 4630585349) (lf 917571) (lf 4630585349) (lf 4630585349)) (lf 24741763391493) (lf 6241787981) (lf 3293455)) (node (lf 5436088337) (lf 12819243183) (lf 1794139) (lf 3211615)) (node (lf 118209782210711) (lf 4501284810151336230954) (lf 53332622934048) (lf 105563317338136)) (node (lf 2080595991) (lf 140200551833775) (lf 1007667) (lf 12214255668))) (node (node (node (lf 1122313) (lf 688207) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 1827023) (lf 3244321)) (node (lf 1812127763) (lf 62125695672337) (lf 68725718605853) (lf 3285391)) (node (lf 119309428007061) (lf 68723570860077) (lf 1630375) (lf 100066027552796)) (node (lf 18144022470681) (lf 106115288670369) (lf 8523833435) (lf 105565330604086))) (node (node (node (lf 95117487743109) (lf 917588) (lf 95117487743109) (lf 95117487743109)) (lf 102815948431523) (lf 5839167571) (lf 3195197)) (node (lf 46730922074117) (lf 3691405347) (lf 123160135155868) (lf 12214255623)) (node (lf 102814874558611) (lf 35738356244527) (lf 68726792478765) (lf 426024)) (node (lf 87045020344130017658339344) (lf 46734143692805) (lf 572024230268092478) (lf 12482838586)))) (node (node (node (node (lf 1204357) (lf 12885917760) (lf 1204357) (lf 1204357)) (lf 2885984291) (lf 1695949) (lf 3293443)) (node (lf 1433759) (lf 3288719403) (lf 531476438915268630) (lf 3244363)) (node (lf 47832447049751) (lf 105015642742935) (lf 140202833862815) (lf 983047)) (node (lf 121506572181645) (lf 106115691405471) (lf 62129856716849) (lf 11543273516))) (node (node (node (lf 9463472261) (lf 1015875) (lf 9463472261) (lf 9463472261)) (lf 10773132750418740527108) (lf 7315628109) (lf 3227925)) (node (lf 10805715085) (lf 16040452267) (lf 6376087579) (lf 3342687)) (node (lf 1253401) (lf 4501284809600976371738) (lf 141302345474265) (lf 10201194520)) (node (lf 6375596055) (lf 9371806279240076607646) (lf 549504032302579762) (lf 1597492))) (node (node (node (lf 22541666230281) (lf 15033172047) (lf 22541666230281) (lf 22541666230281)) (lf 26391030841380) (lf 62127843418185) (lf 3227941)) (node (lf 10403094675) (lf 62126769446929) (lf 68725987057741) (lf 3187075)) (node (lf 7969714099905612644488) (lf 68723839311925) (lf 7315742819) (lf 13087506460)) (node (lf 53328528793625) (lf 869299194036617376) (lf 68727731888189) (lf 12214460470))) (node (node (node (lf 112711552835717) (lf 123159664394326) (lf 112711552835717) (lf 112711552835717)) (lf 129205167022243) (lf 5839151123) (lf 3326269)) (node (lf 46732801187861) (lf 33538661834789) (lf 53332690034775) (lf 12885426183)) (node (lf 120409073868947) (lf 35738356211743) (lf 13429734148749316948012) (lf 548904)) (node (lf 88521357631641) (lf 12027628456416746422278) (lf 140754602934462) (lf 117660227125306)))) (node (node (node (node (lf 1335431) (lf 1695811) (lf 1335431) (lf 1335431)) (lf 6644097059) (lf 1794255) (lf 3211529)) (node (lf 1187857) (lf 3154468903) (lf 999917878962077846) (lf 3178833)) (node (lf 87421443301523) (lf 101167352037526) (lf 9371954918371161129118) (lf 17046683655)) (node (lf 990879889489084556) (lf 140200686117047) (lf 508967238280806448) (lf 13892943916))) (node (node (node (lf 73735) (lf 647240) (lf 73735) (lf 73735)) (lf 30239724216359) (lf 120960239378572) (lf 3277079)) (node (lf 11879587985) (lf 1450033) (lf 14832853147) (lf 3309923)) (node (lf 17593863946260) (lf 12752216218) (lf 8302034753247350751392) (lf 123155503644696)) (node (lf 12819112095) (lf 35738356162593) (lf 8523800663) (lf 688180))) (node (node (node (lf 79790579942186610048679940) (lf 983119) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1400875) (lf 53331750363153) (lf 3211559)) (node (lf 29138736029715) (lf 106114751766673) (lf 68725718556701) (lf 10469212167)) (node (lf 7969822190145161560200) (lf 68723570810925) (lf 8255299691) (lf 10469670940)) (node (lf 53328528777241) (lf 9445602264933327044768) (lf 68727664771132) (lf 123157516910646))) (node (node (node (lf 385041) (lf 139652339056726) (lf 385041) (lf 385041)) (lf 59926403964965) (lf 46734814781461) (lf 3350935)) (node (lf 86321931657363) (lf 32988906012692) (lf 53332690001951) (lf 1105992)) (node (lf 51129505521691) (lf 34638576148527) (lf 62129856929839) (lf 1695784)) (node (lf 123708011454623) (lf 40136939708425) (lf 17249059040) (lf 12483264570)))) (node (node (node (node (lf 873787397950718084) (lf 14362001475) (lf 873787397950718084) (lf 873787397950718084)) (lf 24741763391523) (lf 1925339) (lf 3162383)) (node (lf 2214731785) (lf 7449468967) (lf 123709622509721) (lf 3195229)) (node (lf 118208171548823) (lf 12416630936) (lf 53332690051105) (lf 94568200896536)) (node (lf 2214846491) (lf 105015911309471) (lf 974947) (lf 11543642156))) (node (node (node (lf 1122439) (lf 15033172040) (lf 1122439) (lf 1122439)) (lf 12282290339) (lf 778319) (lf 3277083)) (node (lf 1204243) (lf 62126769446959) (lf 53332555817045) (lf 3244397)) (node (lf 101715094462613) (lf 68723839311931) (lf 9445746396616225063072) (lf 139648178307096)) (node (lf 14966579355) (lf 35738154827808) (lf 8389615723) (lf 983092))) (node (node (node (lf 79174032212100) (lf 17046683727) (lf 79174032212100) (lf 79174032212100)) (lf 10994736881380318609451) (lf 101553901283135817486237712) (lf 3309867)) (node (lf 46732801122323) (lf 3959857203) (lf 105181121517887267174711324) (lf 11543085063)) (node (lf 10404369013426501148690) (lf 95509714830349899919687708) (lf 16040943787) (lf 10469965852)) (node (lf 35736342700049) (lf 680003) (lf 69826438225983) (lf 139650191573046))) (node (node (node (lf 647215) (lf 139653010145376) (lf 647215) (lf 647215)) (lf 2213825486369090469900) (lf 46734747664404) (lf 3342661)) (node (lf 1237015) (lf 1499191) (lf 69825364418591) (lf 688135)) (node (lf 51131384602653) (lf 69823216705567) (lf 13503584176538449985582) (lf 917544)) (node (lf 106113677893777) (lf 40136872591368) (lf 3162371) (lf 12885491776))))) (node (node (node (node (node (lf 286739) (lf 123158187999296) (lf 286739) (lf 286739)) (lf 123708011454609) (lf 745539) (lf 3252619)) (node (node (lf 1695889) (lf 17046683768) (lf 1695889) (lf 1695889)) (lf 96768634470540) (lf 531476438915366982) (lf 3342663)) (node (lf 47832447000599) (lf 531458844581576726) (lf 123710025195679) (lf 15033491552)) (node (lf 121506572230805) (lf 96114251522628260181950494) (lf 1144045712696787118) (lf 100067101294636))) (node (node (node (lf 2483200005) (lf 1597552) (lf 2483200005) (lf 2483200005)) (lf 29139809902597) (lf 7315529805) (lf 3326223)) (node (lf 5436219409) (lf 16040468655) (lf 6376104027) (lf 3244383)) (node (lf 6715326495144419672198) (lf 4501284810151336230938) (lf 53332622835744) (lf 10201096216)) (node (lf 4228112411) (lf 140200551833759) (lf 811091) (lf 12482723892))) (node (node (node (lf 22541129293829) (lf 1695828) (lf 22541129293829) (lf 22541129293829)) (lf 26940786663433) (lf 1958095) (lf 3277089)) (node (lf 3422740499) (lf 35737416572945) (lf 53332555767885) (lf 3309935)) (node (lf 119309428072601) (lf 68723570860061) (lf 15973531814) (lf 102265050841116)) (node (lf 35736342749213) (lf 141300197695665) (lf 8523833403) (lf 12214362166))) (node (node (node (lf 95118293082253) (lf 983124) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498147) (lf 6107603027) (lf 3244349)) (node (lf 46732801155093) (lf 3691405331) (lf 121510666272924) (lf 12214919222)) (node (lf 120407060603027) (lf 35738356244511) (lf 68727060930637) (lf 12214255656)) (node (lf 87046200935750735069642768) (lf 11953832472922519257092) (lf 572022031244836926) (lf 12482895930)))) (node (node (node (node (lf 1335429) (lf 139650862661696) (lf 1335429) (lf 1335429)) (lf 3422855203) (lf 1679555) (lf 3326211)) (node (lf 1695903) (lf 3288719399) (lf 122610110881943) (lf 3260747)) (node (lf 84022336846697872777953286) (lf 855785096552431766) (lf 122610245099679) (lf 1106040)) (node (lf 720662262378037388) (lf 140200686117051) (lf 62129722499121) (lf 13087637548))) (node (node (node (lf 10000343173) (lf 1597564) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 14832771277) (lf 3277077)) (node (lf 11879456909) (lf 12819226791) (lf 6107586587) (lf 3195235)) (node (lf 18143619768341) (lf 105015911211163) (lf 141302345474257) (lf 13892780056)) (node (lf 6375858207) (lf 1581121) (lf 8523817079) (lf 589876))) (node (node (node (lf 40133852274697) (lf 15034081376) (lf 40133852274697) (lf 40133852274697)) (lf 22542538801160) (lf 62128917192781) (lf 3309861)) (node (lf 10403111059) (lf 91882494582086001678942224) (lf 68725987057693) (lf 3219847)) (node (lf 7969822190145161576596) (lf 68723839311917) (lf 8255283307) (lf 10469572636)) (node (lf 53330676293663) (lf 1153027620231119024) (lf 68726792364093) (lf 13893025846))) (node (node (node (lf 112711552966797) (lf 14362214486) (lf 112711552966797) (lf 112711552966797)) (lf 1053937981860438178) (lf 6107586579) (lf 3211583)) (node (lf 46732801122309) (lf 33538661834773) (lf 69825498701915) (lf 12886007872)) (node (lf 981871590655615122) (lf 69823350956087) (lf 13429788191944845393964) (lf 1597480)) (node (lf 106113677910173) (lf 12027664488512300269574) (lf 1153061708313116862) (lf 123157785346106)))) (node (node (node (node (lf 1335443) (lf 1695939) (lf 1335443) (lf 1335443)) (lf 3615787041520735256611) (lf 1925327) (lf 3227913)) (node (lf 1140957193) (lf 4228243499) (lf 122060287959190) (lf 3211601)) (node (lf 100615582834835) (lf 104465886920854) (lf 9371954918370892693662) (lf 17046757502)) (node (lf 990878240020267148) (lf 140200686117039) (lf 62129789599792) (lf 11543412780))) (node (node (node (lf 188423) (lf 1695816) (lf 188423) (lf 188423)) (lf 10846892702916925472774) (lf 1695823) (lf 3326231)) (node (lf 14027071633) (lf 35737416622125) (lf 14967070875) (lf 3342691)) (node (lf 13745371906056) (lf 104466155389082) (lf 9445746397716005191840) (lf 10201464856)) (node (lf 14966595743) (lf 35738289143856) (lf 8523800631) (lf 14362001460))) (node (node (node (lf 79791760533807327459983364) (lf 1695864) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 32438613270563) (lf 62127843385361) (lf 3227943)) (node (lf 46730922074131) (lf 97318457409680) (lf 68725718491165) (lf 10470088732)) (node (lf 1269787) (lf 68723570810909) (lf 7449960491) (lf 117658213859356)) (node (lf 35736342732817) (lf 1153027619828400288) (lf 68726725247036) (lf 12214730806))) (node (node (node (lf 253959) (lf 15033303136) (lf 253959) (lf 253959)) (lf 33538393350181) (lf 51132995510293) (lf 3178821)) (node (lf 86321931657349) (lf 29140413874196) (lf 69825498701855) (lf 1695751)) (node (lf 33537051025429) (lf 34638576148511) (lf 69826572574767) (lf 688168)) (node (lf 88521223381137) (lf 44535120437257) (lf 17249059008) (lf 139650460008506)))) (node (node (node (node (lf 1089541) (lf 14362894422) (lf 1089541) (lf 1089541)) (lf 29139809902627) (lf 1053962173398220994) (lf 3211535)) (node (lf 3288473609) (lf 7449600047) (lf 15034163414) (lf 3244381)) (node (lf 118209782161559) (lf 12886417560) (lf 53332689952801) (lf 10200973336)) (node (lf 2214846487) (lf 140200551866551) (lf 974931) (lf 11543707692))) (node (node (node (lf 1237127) (lf 983112) (lf 1237127) (lf 1237127)) (lf 12282355879) (lf 909391) (lf 3326235)) (node (lf 1543675923) (lf 35737416605737) (lf 68725987057755) (lf 3309933)) (node (lf 119307817394327) (lf 33539064504365) (lf 7181459491) (lf 10469310492)) (node (lf 14966579351) (lf 106115691389089) (lf 8389615707) (lf 1015860))) (node (node (node (lf 1155085) (lf 17047347326) (lf 1155085) (lf 1155085)) (lf 96218878664867) (lf 101553901350691461298487312) (lf 3326251)) (node (lf 29139004497941) (lf 3557187619) (lf 123709890977949) (lf 11543830572)) (node (lf 87421711769747) (lf 95509714830349899919622172) (lf 15973834922) (lf 10469998620)) (node (lf 53328528744465) (lf 811075) (lf 572024230805094494) (lf 105565599039546))) (node (node (node (lf 9961593105864873607174) (lf 983152) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390292621) (lf 414377900465750036) (lf 3211591)) (node (lf 17044108140563) (lf 34638307680279) (lf 105784551419033653416149022) (lf 1106004)) (node (lf 33537050976269) (lf 69823216672815) (lf 17114718443) (lf 983080)) (node (lf 123705863938193) (lf 43985364631560) (lf 3187075) (lf 12885549120))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12885819456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 876635) (lf 3260675)) (node (node (lf 1302663) (lf 17046683772) (lf 1302663) (lf 1302663)) (lf 11611226252) (lf 531476438915366934) (lf 3162443)) (node (lf 30238650327059) (lf 531454995955236886) (lf 140202833862871) (lf 917511)) (node (lf 121506572230797) (lf 106115691405495) (lf 62129856946257) (lf 102266124582956))) (node (node (node (lf 4630683653) (lf 983107) (lf 4630683653) (lf 4630683653)) (lf 29140078338053) (lf 6241755205) (lf 3178773)) (node (lf 2951695242168969035784) (lf 11745452199) (lf 6241869851) (lf 3277151)) (node (lf 7895918115861830975622) (lf 4501284810151336165402) (lf 53332488618016) (lf 13087473688)) (node (lf 6375596059) (lf 9371810785588751483038) (lf 811059) (lf 12885426228))) (node (node (node (lf 22541666164741) (lf 14362001487) (lf 22541666164741) (lf 22541666164741)) (lf 26940786647049) (lf 1712209) (lf 3326241)) (node (lf 3025491222364862709779) (lf 62126769446953) (lf 68725987057749) (lf 3342703)) (node (lf 119309428007049) (lf 35738221977645) (lf 1925227) (lf 105563585773596)) (node (lf 53328528793629) (lf 141300197695649) (lf 8255266875) (lf 13087719478))) (node (node (node (lf 95118293049477) (lf 1015892) (lf 95118293049477) (lf 95118293049477)) (lf 129205167038635) (lf 5704933395) (lf 3277117)) (node (lf 29139004465157) (lf 3959840803) (lf 123160135041180) (lf 12482723847)) (node (lf 120409073885339) (lf 69823350956091) (lf 68727060930605) (lf 12482723880)) (node (lf 87046201075363972919820312) (lf 11953868503918561476612) (lf 140754603065566) (lf 13893058618)))) (node (node (node (node (lf 1597573) (lf 589891) (lf 1597573) (lf 1597573)) (lf 6644080675) (lf 1794253) (lf 3350935)) (node (lf 1695919) (lf 4228259887) (lf 119311441649815) (lf 3293515)) (node (lf 84023517438318590189256710) (lf 104465954168998) (lf 140202699579551) (lf 1015815)) (node (lf 8117288054694580748428) (lf 106115691372719) (lf 62129789829200) (lf 11543314476))) (node (node (node (lf 81373256810629) (lf 17046683715) (lf 81373256810629) (lf 81373256810629)) (lf 25841275035683) (lf 14027432077) (lf 3211543)) (node (lf 14026940557) (lf 16040452263) (lf 4501428942933745877018) (lf 3228003)) (node (lf 13745439023113) (lf 104466155389082) (lf 141302345441441) (lf 10201235480)) (node (lf 3468267126628559306774) (lf 35738356260913) (lf 8121147479) (lf 647220))) (node (node (node (lf 40134926016521) (lf 917583) (lf 40134926016521) (lf 40134926016521)) (lf 26391030841352) (lf 53331750395921) (lf 3326245)) (node (lf 84672462880915) (lf 91882494649641645491191824) (lf 68725718556749) (lf 10200743943)) (node (lf 7969822186296669536392) (lf 68723839311901) (lf 7315742763) (lf 10469629980)) (node (lf 18143888220177) (lf 1153027620231119008) (lf 68727664902236) (lf 12214501430))) (node (node (node (lf 139271) (lf 14362280022) (lf 139271) (lf 139271)) (lf 1053944579064422562) (lf 51132995625029) (lf 3244351)) (node (lf 83417800140907063963435012) (lf 33538661720085) (lf 53332690034719) (lf 1105987)) (node (lf 981886983952621714) (lf 69823350956079) (lf 1957999) (lf 589864)) (node (lf 123705863954589) (lf 963883583311200390) (lf 140203706269886) (lf 12483166266)))) (node (node (node (node (lf 1597587) (lf 688195) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 1794243) (lf 3326217)) (node (lf 2214731789) (lf 7449468971) (lf 118761685827734) (lf 3244369)) (node (lf 118207768879251) (lf 106115288719513) (lf 9371950412022486253726) (lf 85772107743256)) (node (lf 990879889489035404) (lf 140200686117023) (lf 62129655382064) (lf 117659287601196))) (node (node (node (lf 319495) (lf 688200) (lf 319495) (lf 319495)) (lf 10846928735012479320070) (lf 663631) (lf 3195163)) (node (lf 14027202705) (lf 35737416622121) (lf 122060556427418) (lf 3178861)) (node (lf 17593863946248) (lf 12550750362) (lf 9445746397716005126304) (lf 10201530392)) (node (lf 10671579287) (lf 35738289143840) (lf 7986667575) (lf 15033172020))) (node (node (node (lf 79791760605864921497911300) (lf 1015887) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 58827831861283) (lf 62128917192721) (lf 3309863)) (node (lf 29139004465171) (lf 105564995960976) (lf 105180088500219139439820828) (lf 327687)) (node (lf 10404368998033204142098) (lf 68723570745373) (lf 7181459499) (lf 123155772080156)) (node (lf 53328528777233) (lf 565315) (lf 2089087) (lf 12214796342))) (node (node (node (lf 385031) (lf 15033368672) (lf 385031) (lf 385031)) (lf 59926672416805) (lf 50583239802948) (lf 3195205)) (node (lf 83572884127876) (lf 270245118056103956) (lf 69825364451415) (lf 1105999)) (node (lf 51131384569883) (lf 69823216705591) (lf 69826438324271) (lf 14362001448)) (node (lf 106113677893785) (lf 43985364631620) (lf 141304291655872) (lf 12885450816)))) (node (node (node (node (lf 1409359877) (lf 15033172035) (lf 1409359877) (lf 1409359877)) (lf 29140078338083) (lf 1679437) (lf 3244303)) (node (lf 5435957257) (lf 11879702699) (lf 14564376728) (lf 3277149)) (node (lf 118208171532435) (lf 1531963) (lf 53332555735073) (lf 100065759117336)) (node (lf 4228128799) (lf 140200551866543) (lf 974899) (lf 11543740460))) (node (node (node (lf 1368199) (lf 1015880) (lf 1368199) (lf 1368199)) (lf 819750800901554310) (lf 1712335) (lf 3178785)) (node (lf 1812111379) (lf 62125695672361) (lf 68725718605909) (lf 3211631)) (node (lf 101715094462601) (lf 33539064504349) (lf 1594332548849745954) (lf 94568469331996)) (node (lf 8191210140627843104918) (lf 141300197744825) (lf 8389615675) (lf 17046683700))) (node (node (node (lf 9887797121271134789636) (lf 14362001492) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 102816082665643) (lf 123709085556881) (lf 3309873)) (node (lf 46731190542357) (lf 3557187603) (lf 123709890863261) (lf 425991)) (node (lf 102815008792731) (lf 1564735) (lf 68727060930667) (lf 139648446742556)) (node (lf 53330676293657) (lf 1630403) (lf 572024230805094462) (lf 12482797626))) (node (node (node (lf 1187975) (lf 1015920) (lf 1187975) (lf 1187975)) (lf 96768634470540) (lf 50583239688212) (lf 3227975)) (node (lf 30238247673875) (lf 34638307581975) (lf 105785658228184424664121374) (lf 14362001415)) (node (lf 3394345040695296950284) (lf 69823216672799) (lf 16040943791) (lf 1015848)) (node (lf 123708011454621) (lf 43985364615176) (lf 3195139) (lf 13893107776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc12444c2c10769 0x432445c4870b52 0x17fc31880070462 0x187430f86010c0a) (w 0x223e20c801a911b 0x242448c1ff07a1 0xa120fec1fd03de 0x16fc2e84893865a)) (q (w 0x225e20d84e4912b 0x180c44cc6c90d15 0x227600384091137 0xbc244fc2d905e5) (w 0x181430148a185b6 0x1872451c0070c0b 0x1c03e85ff0d9a 0x229e0ef83b6914b))) (q (q (w 0x242454c2db05e5 0x33a455c1f3040a 0x88417841138226 0x22be2668522915b) (w 0x22c603e860f0c49 0x19414448b38d0a 0x22de0af8332916b 0x15c30d86cb0c21)) (q (w 0x134c2e9405780fa 0x137c26e841c9173 0x22f60e883ba9177 0x4960db80cd0249) (w 0x1a2245fc1550649 0x1f4204861d0d9a 0x230e1bb85e09183 0x23163f086e90035)))) (q (q (q (w 0x231e37e88450121 0x18da40cc8190035 0x132423f46378d9a 0x232e231847a9193) (w 0x242466c2030295 0xe2c04848cf8366 0x234616c82f48717 0x174a469c5a10ba5)) (q (w 0x1b0c34048d58b7e 0x107246bc6330d03 0xaa404848d9896e 0xd1c1a5879e91b7) (w 0x237e1a5873891bb 0x149a470c3870621 0xe5c04848e3898e 0xe7418848e5872a))) (q (q (w 0xcdc0d988da91cf 0x13c42f048db8666 0xe2e1c4838a91d3 0x1024307c60f0d21) (w 0x23b60fc814a91d7 0x242477c35f0665 0x141c2f548f182be 0xe7c1d0809091e7)) (q (w 0x23de0af81be91eb 0xcc247cc50b0bd5 0xd8419248fb8732 0x1a2420448fd85c2) (w 0xcbe131832e91ff 0x23ea478c25f11e1 0xe6c19948fb84be 0x23ec048890182be))))) (q (q (q (q (w 0x241628780909207 0xc12483c5a30ba5 0x2012484c5b506ee 0x240a485c1f703f2) (w 0x168c2f0490d80ca 0x1714191490f8b3e 0x17942cc85e29223 0xbcc2d4847a8bc7)) (q (w 0xfda489c0e50bcb 0x121a48ac3fb013e 0x12d4289491788c6 0x26c1dc49198376) (w 0xd0417b491b813a 0x16e42e842f785b6 0x247e36685fe923b 0x248616d833905e1))) (q (q (w 0x17f62fe86870811 0xf9434386cb0ce9 0x11dc20480ed1247 0x16842de85bb08f2) (w 0xa9404849258b9e 0xdb41da42a58166 0x24a608c8090924f 0x189a495c50707dd)) (q (w 0x1c07885fb0d96 0x24b605980908c4f 0x24be31086c30ce1 0x8aa498c07d070a) (w 0x5b2499c2d9041a 0xbc249ac0cb0966 0xe1c199493786a6 0x24ee07282f89273)))) (q (q (q (w 0x24f601a8037060d 0xc4a44ac5671129 0x11441fe493f823a 0xcf416d88ac9283) (w 0x25161f485449287 0x251e2ca83f70ade 0x5ba4a4c0510269 0xdcc181494b836e)) (q (w 0x1b4144494d8466 0x1024304868c929f 0x942346c69f0c13 0xacc1e549518446) (w 0x255607282f492a7 0x22a24abc0eb05e5 0x39423d4959867e 0x2576036819692b7))) (q (q (w 0x74c4afc0510271 0x252e066894a92c3 0x9424b1c1df0265 0x146c09949658086) (w 0x25a608e849692cf 0x25ae0408083074d 0x1f6a4b6c68b0811 0x1144293496f8b62)) (q (w 0x258606f896092e3 0x9424b9c2bd0775 0x118c23c4975857a 0x25e60ec83ba92ef) (w 0x1f434986cb0c35 0x25f6036828692f7 0x1f24bfc1bb02dd 0x180630089818c3a)))))) (q (q (q (q (q (w 0x1d7c4c1c33f05e5 0x261e0e98526930b 0x2424c4c48307f9 0xc124c5c2d305a2) (w 0x93a4c6c1050b6e 0x16a423c498f845a 0xffa4c9c2f51323 0x265e028899588a2)) (q (w 0x2292454c3411151 0x24da4ccc10301fe 0x168423c499b85b2 0x267e021898e933b) (w 0x6a4d0c4c708f1 0x4e24d1c0f501e6 0xd0446a49a581ca 0xc4415688ce91ab))) (q (q (w 0x114c1fe48cf8626 0x26a616c8306934f 0x26ae16d833905e5 0x10224d6c22d0629) (w 0xd2c40649af8d22 0x26ce26685d29363 0x264417949b58b7e 0x18524dcc0eb136f)) (q (w 0x3fc09a46158d92 0x114421089249377 0x4d2492c4c70b2e 0x3ac0f149bd820a) (w 0x1b2433c49bf81ca 0x1b2c2fd80069383 0x16f42dd84089387 0x271e0fa8196938b)))) (q (q (q (w 0x271a4e4c903121a 0x16e42f049c780ca 0x11a427584849397 0x273e131827e939b) (w 0x12522adc55b04d9 0xbca4e8c0fb09d2 0x1ba404849d3920e 0x275e2dc85d293ab)) (q (w 0x138a4ecc59f05e5 0x174a207c4e7081e 0x241c45644e38b32 0x11442cb44e786a6) (w 0x103420b84e093b7 0x277e231848893bb 0x27862e985a108ed 0x278e2ea85670ef5))) (q (q (w 0x279625c84e706a6 0x175244bc411112d 0xe9404849e78ace 0x110c2f643a38746) (w 0x22ec39e43a5888a 0xe3c04849e98eda 0x12c424849eb8722 0x7dc101840e93db)) (q (w 0x27c607d891693df 0xcda4f9c1170929 0x19cc33d49f5830e 0x1c214860d07ca) (w 0x3b4177821d13c2 0xb2402a49f781b6 0x15ac118824b049a 0x184c2fd86bb000e))))) (q (q (q (q (w 0x19e436686cb0d92 0xf942a586770cea 0x184e23984290b56 0xf4233cc46308ed) (w 0x27e6472809105a2 0x27ee3f088bb0e89 0x26e24fec38d07a1 0xd7c1e849ff86aa)) (q (w 0x10c403284e49403 0xe2c3fa40b98172 0x280e1af89cb0e2a 0x1f42502c0650319) (w 0x13823e8c5af0b62 0xcca503c40b0826 0x23c41424a098966 0x28242708431031a))) (q (q (w 0x6a478ca07081e 0x3cc0c280f5065e 0xcbe4ee840f11e2 0xa224b7c5ad12dd) (w 0x97c19a418b8316 0x23c40c181ed0122 0x2662478c40f140e 0x1652505c2090052)) (q (w 0x1f02506c4570592 0x27dc2ea4a0f91aa 0x1b0c31049f785de 0x24be497807c8c43) (w 0x284615c82c90706 0x98c13e89a30319 0x2444d1c15f066a 0x28560c283329427)))) (q (q (q (w 0x22d250bc0430295 0x286e2078a1985a6 0x15d447181dd1331 0xa410485cf0b0e) (w 0x264c23f85b90bbe 0xc0c18287f5143b 0x1f9447280e505b2 0x1f043f687df0dce)) (q (w 0x235437487210fde 0x39450e4a1f86be 0x1c5416c8303060a 0x1c1438486e50da2) (w 0xe3401886f70dde 0xd7c50d8a1f0716 0x19d250eca070972 0x22dc0484a218bfa))) (q (q (w 0x248e49184089447 0xefc512c0fb0299 0x1f3429c82d9060a 0x289e1af8443087e) (w 0x28a6205841309c9 0x28ae4ff88d50e89 0x1652516c5f111f1 0x255a517c4470ade)) (q (w 0x17c44fe495786aa 0x5c00780f69463 0x99c13e88bb031a 0x2441c5815f066a) (w 0x28ce16982d103fe 0x28d603288930319 0x98c00d81130121 0x1940c3806704be))))))) (q (q (q (q (q (q (w 0x281c4ee82890502 0x1bb40c58a37881e 0x103c25c88d50fba 0x28ee365863e9473) (w 0x1f40f18a3d8c36 0xb5c1198093147f 0x1bac1af82a30606 0x16aa520c7690ffa)) (q (w 0x1c29f84670b72 0x251c30186af07c6 0x1a2c11682310d92 0x13b42ed84090606) (w 0x1da452085ed101a 0x16542af85650ade 0x13a451c82b30b2e 0x11444b885210342))) (q (q (w 0x5c409588070bf2 0x1ff43fb86eb081e 0x201425c85b105b2 0x24408f80ce9473) (w 0x19c12f82630036 0xa241408065030e 0x103c50389dd0316 0x29061198998823f)) (q (w 0x8744d2824f03ba 0xacc3b480511292 0x118c1f18803023e 0x39446889a108fe) (w 0x23543ee8a390e46 0x1bb43e187fb100a 0x12e437587f70ffa 0x281c50d838a823f)))) (q (q (q (w 0x1644e7801a9473 0x63421681630172 0xcbc504806509c2 0x62c4f789dd1472) (w 0x15bc2a2432f881e 0x1c54521c5df139f 0x10401f835f071a 0x291e4a784e0948b)) (q (w 0x103c5228a499412 0xe345244a45865e 0xcbc52285b90e2a 0xf2a197c11f081e) (w 0x23c40fd8a458636 0x23c6207818b1472 0x268423184970e01 0x10438286d101ca))) (q (q (w 0xcbc25088f1007a 0x28e4509432f823e 0xb442078a0713ba 0x52a478c9ef05a6) (w 0x273c2ca4a3981a2 0x1c14379870908a2 0xacc478803f0082 0xb4c1688a2291e3)) (q (w 0x1c0427484929497 0x11444bb8521149b 0x1bcc368870901ca 0x292c01e80410e0a) (w 0xcbc47884a1143a 0x47c503840f0972 0x1a1c51d81e2865f 0x15944a08409009e))))) (q (q (q (q (w 0x15141f487ef12e2 0x177c2e7856f0a92 0x6ac11685b909da 0xc1418187f51406) (w 0x281c1af8a1b11ca 0x1ba408f840f02e2 0x1f0416c87e50fbe 0xcbc3f187670fda)) (q (w 0x1212343c4b911aa 0x932478c52107e2 0x26fc51dc231009e 0x1b343018641000e) (w 0x102434586890d92 0x173c2e9855f05de 0x87451d4a4b81b6 0x180c3208007137e))) (q (q (w 0x1a2c34486c90d9a 0x1fbc4b88a4b138a 0x36c47884eb09e6 0x19e44bb83e107c6) (w 0x1f7c3f687eb08c6 0x26fe46a87e50dce 0x140430686730d55 0x8742338465000e)) (q (w 0x28ee4c98479044a 0x16f42dd83e111d5 0x1c2e989e10c1a 0x36c076821d05de) (w 0x28f651e807c91d7 0x159452584a3148d 0x1b9c3ef840f0b9e 0x3b425c88d50fca)))) (q (q (q (w 0x17bc2b7858e948f 0x23ac1788a470b92 0x14840d084e91476 0x17cc22889710bae) (w 0xf444df84810fde 0x4ac4f787670d0e 0xb643f286e70fbe 0x23543f187ed0f82)) (q (w 0x291e08f832f0972 0x62418d8a1d0795 0x103c08f8a470512 0xc0c12189928313) (w 0x16e427685db1496 0xf8c2f789410fea 0x85c2a2894707d2 0x1384208897d04de))) (q (q (w 0x26fc08d81bf0966 0x1b9c3ef812b0d0e 0x1d9c3e082d90fca 0x2440f6819912e2) (w 0x281c37482d305a2 0x159429084e9081e 0x11442ca856f0b2e 0x1f8c08f87ef0fda)) (q (w 0xacc25c88d5065e 0x175c2f946878312 0x3941e789771476 0x1a1c3908a1f0636) (w 0x11440cc81ed0a42 0xb4c3f787670122 0x1b9c3f2818905a2 0x1f8c3f686e90fbe)))))) (q (q (q (q (q (w 0x281c25c88d5065e 0x28da0c4c40f023e 0x10c40c6815f1316 0x27bc50a8a0909c2) (w 0xe34372840f140e 0x2684072871f141e 0x25bc2ce811f0972 0x47e0c485b10fa6)) (q (w 0x78c204860f0c8d 0x14840d0809309da 0x25c42b2855f0716 0x17cc3cd83d108a2) (w 0x1e443c58171140e 0x23543c3878f0dba 0x1e244f7812b081e 0x12e43d085b90b9e))) (q (q (w 0x1d820c4c9e50f32 0xfa403e83fd009e 0x8b436685450c3a 0x15d420483030d12) (w 0x684276856f0bb6 0x15942af85210b2a 0xacc3cd845112e2 0x1e842dc85cf0312)) (q (w 0x16c43c8878b0db6 0x1e6425c878f05b2 0xb2451f418993ca 0x17bc2b785950572) (w 0x25c429081a109d2 0x1b6c3cd876108a2 0x1e241c6812b0f22 0x279425c88d50f0e)))) (q (q (q (w 0x1e643c781710312 0x125a0c4c40f13ca 0x3ec3cd894107d2 0x12843b080511292) (w 0x1e3c4d084630f2e 0x6243cc871b01ca 0x47e4f2811f0f0a 0x1f7413389f5050d)) (q (w 0x27fc3a388bb11aa 0x47c25c87f90ffe 0xcbe51a838a8313 0x22ec13389f50509) (w 0x161411f85448d0f 0x61c19a825f128f 0x106400c83df0512 0x62c4f7832f0d0e))) (q (q (w 0x2234027807c92fb 0x42424183e307fa 0x161c0d588490cf2 0x177c4e5849b0466) (w 0xd7c51383050606 0x10d416c893d0256 0x16c42dc85cf1026 0x27d60c38332937f)) (q (w 0x21743b989bf0512 0x27bc25c897d10a2 0x25f64f78a310316 0x106400c83df128d) (w 0x27bc048838b1346 0x1f220cc2d305a2 0x8cc244810b111a 0x944125804f07e6))))) (q (q (q (q (w 0x25dc1f180db05de 0xb6449e84630cf2 0x8b42a2488d8b62 0x124c07d8307128f) (w 0x275c44688490936 0x1104409885d0ee6 0x10642228443086a 0x16c416c812b0972)) (q (w 0x27e220cc97d0566 0x268e1c685f1145a 0x10642f8838d074a 0xe964f7897d05a6) (w 0x13dc23c80db021d 0x1a44318840908ca 0x189430f86730d92 0x24c2ba81ab00fa))) (q (q (w 0xe2c18285df1396 0x16e416c893d06be 0x13ec27b88c08833 0xb242c485dd12fb) (w 0xb6449e888d0572 0x119444e49bf8b62 0x11e4112821d08ce 0x28242724a159326)) (q (w 0x106450ec2890862 0x16e42e7855f0aca 0x28a44ff87490e9e 0x287e25c812b0b62) (w 0x46c513ca1704a1 0x1d5406882ef0936 0x1cf404889bf142a 0x287c15982d105a6)))) (q (q (q (w 0x275c2e7855f0aca 0x24f44f7812b0b72 0x1d3c3a48a2905b2 0x287e25c85b113fe) (w 0xe341e882d31345 0x1d6450f875f0be2 0x27fc4f783a51452 0x26fc2e743a58972)) (q (w 0x1c541f085b913ae 0x2244380838d0cf2 0x52c295849b0db2 0xf44f7812b0316) (w 0x151c01d86ef0dee 0x27fc36a86f11176 0x28e250fc6f90972 0x15943808a150936))) (q (q (w 0x16e44eb85cf111a 0x16c416c893d0256 0xec37786f7007a 0x1c541c68330945b) (w 0x287c15986d9145a 0x1c2445d854704ce 0xe9437886f90daa 0xe9625c89ff13de)) (q (w 0xd7c2958a250609 0x289a50fc3cb07aa 0xc142ef80fb0b12 0x9442c683fc944b) (w 0x52c249804307d2 0xa041308090944f 0x46c09f80b9145b 0x22442968529144e)))))))) (q (q (q (q (q (q (q (w 0x23ac24d8a2506be 0x15944df8a150fd6 0x16e44eb85cf0fde 0x1ba449e812b0fea) (w 0x151c26e87e50fbe 0x1d9c4ff87e713f6 0xb64515818b143e 0x16c446a83a513de)) (q (w 0x24ac2a240b98972 0xc0c116857d0bce 0x2e42f8889106be 0x1f9c4fd86e905b2) (w 0x28ac46a87e113fe 0x2e625c85b1074a 0x46c06888eb144d 0x1fac50a849b0a12))) (q (q (w 0x275c2e7888d0aca 0xb6449e812b0b72 0x16c446a87e50fbe 0x17c447288f88a5b) (w 0x1d9c048852d0fea 0xacc16882d30fde 0x1ba44fd85470172 0x27bc08f83a50fce)) (q (w 0x12e446a89ff0312 0x20d440886868173 0xb4c1c58a22874b 0x1f8c3a683a505a2) (w 0x235405c88350de6 0x62408f84b913fe 0xb4c1c58a128173 0x1f1c34343a585a2)))) (q (q (q (w 0x1f1c1d2852d8f9a 0x274a1d2c7cd0dca 0x27fc3a1492b81d6 0x283c4f784b9074a) (w 0x47c25c81890172 0xa2419789f48173 0x1a1a0c5c18b03fe 0x28520c5c18b0de2)) (q (w 0x3942a3847f07c2 0x1bdc37786d11176 0x62c51986d90de2 0x16c416c893d0972) (w 0xcbe4a487728317 0x212419780fb0931 0x1cb4072847908c6 0x12e40c584430882))) (q (q (w 0x204451986868317 0x62e0c588350de6 0x11fc1f08a150ecd 0x1c844fd80e50a8e) (w 0x23543f387df0fca 0xb642d884b9127a 0xd044e9432f82e2 0x1ca43f183a581ca)) (q (w 0x62e25c818b065e 0x225c2af8a1513d1 0x1d3c3a486d31452 0x12e4072847f07c2) (w 0x11e42d085cf0eb2 0x27fc38b874d01ca 0x2e408f81890316 0x28cc296418b8972))))) (q (q (q (q (w 0xd541a087430f82 0x1f3438f80e513a6 0x2e40c4818b0dca 0x1d1205cc11f0972) (w 0x1e6a0c4c3550682 0xbc20c5c9e50172 0x3943b088eb111a 0xacc479879712ee)) (q (w 0x1e2c36d838d07a2 0x23543c382d90f22 0x264c505847e865f 0x177c04980e50536) (w 0xe2c20c83050606 0x10662dc82d906be 0x1e2c36d8a150ec1 0xdfc300452d8f22))) (q (q (w 0x126c0038a250bfe 0x1e5c1188233009e 0x1d84446824b04a2 0x36c07282ef0e36) (w 0xacc29680d101da 0x173c2b2841907a2 0xcbc3d085b913ae 0x1b743c8878b0db6)) (q (w 0x1e1c2a382d90f26 0x16aa197c5b111aa 0x1ad4204853f08ca 0x1c30686730d22) (w 0x3ec18384198462 0x1d844df8797144e 0x36c07282ef0e36 0x1b6c29680d101da)))) (q (q (q (w 0x16c416c87910f16 0x16e44eb85cf0aca 0x17c429585290f42 0x22ec2a3818b065e) (w 0x1e2408f84b903fe 0x1e3c3c287930f1a 0x227a08fc9e50172 0xcbe1aa818b81d6)) (q (w 0x2e43c2811f0e7e 0x2c401740b993ca 0x58c00d8289023f 0x240c1318185030e) (w 0x27741ce83310666 0x22d4048452d940e 0x281c52483990736 0x2302300c0b90dda))) (q (q (w 0x13d427685750126 0xe6c4e585df0122 0x20462dc835f0732 0xb5c30e809300f9) (w 0x97c20486890d9a 0xa1c27a84ed0aea 0x1bac22885210b2a 0x1fec15987fd0fee)) (q (w 0x16e42e7855f0aca 0x204450484e10862 0x173c2b2855f0c02 0x1fdc3758a070972) (w 0x16e440388050ffa 0x1bb4296880d0b5a 0x12e446a452d8172 0x14b629687dd0c03)))))) (q (q (q (q (q (w 0x240a408c3871491 0x2776503881105a6 0x27724fac0e51325 0x286c4f549dd8e12) (w 0xe9439a4a0b940e 0xe961e583170fde 0x12e44ee88d50fdd 0x1c824eec52d0172)) (q (w 0x157c50a4a0f91aa 0x173c50dc5651427 0x1d9c50fc9a10b42 0xd043ef86e70fca) (w 0x283e50780e513a6 0xd04512c0e505e5 0x1ccc518c2db144f 0xc5c51aca0f0fda))) (q (q (w 0xf2c4f78a34946f 0x12e44088a0b146e 0x20464ee852d0172 0xfc01e83870629) (w 0x282c46a86e89417 0x2e425c88111417 0x281c48148118a5a 0x4641884a3985a6)) (q (w 0x28e451b8a351477 0x281c25c809113d6 0x25da503c2d305a2 0x282c5034a3581ca) (w 0x14b44ee88110972 0x23543ee452d8172 0x1fe425c86871023 0x16e42e746878ffe)))) (q (q (q (w 0x1a1e343852c93bb 0x17ba503c2670661 0x281c3ee4a0b8afa 0xe6c4084a378c02) (w 0x1ffc05c84b90122 0x99c1434a398dda 0x292608e814a948f 0x28e40328a471021)) (q (w 0xa8c3fc88bb0972 0x28dc3ff852d0d0e 0x14b43ff87f91176 0x252e4a5814c8d0f) (w 0x1ba451bc8b513d5 0x12e446a83870fce 0x293e50388ba9473 0x293a528c8250fde))) (q (q (w 0x2852529c7210e4e 0x295e4ee8a558aca 0x1fd43b389fb0a8e 0x12e43ef86e70fca) (w 0x243437888ba93f7 0x39414489fb140e 0x29660b88a5114a6 0x39450dca1b13b9)) (q (w 0x214442e872d0ee6 0x296e21a86f51026 0xc5c52d88d514b1 0x28e444883cb0be2) (w 0x275251cc1ff0972 0xe4446a89d58fce 0x6140a64a59870e 0xc3252ec119037e))))) (q (q (q (q (w 0x24452fc03d007e 0x1c8407289fa94c3 0x29840438a5d1466 0xf3c2f8852b0a52) (w 0xb4c52c8a5102e2 0x12e40ff8a3905a2 0x28cc47c89fa94bb 0xf1452881710122)) (q (w 0x297418b8a5301ca 0x28e416882d314b2 0x293c37448f98972 0xb4c52c88f90de2) (w 0x23e625c8a3905a2 0x344177896502a5 0x157c4b2c5d3142a 0x21742dc89dd0aca))) (q (q (w 0xc5c1e785f10a56 0x204c37a84350972 0x296c2f885e893f7 0x1114428877313f6) (w 0xb4c52c82b311f2 0x12e40ff8a3905a2 0x2e429686870c02 0x14b44ff87468a5b)) (q (w 0x275c3fa46018972 0x522343c18911aa 0xf4004803b01f2 0xe1c34348f98022) (w 0xc52343c4b90726 0x274a4fdc03d007e 0x1cec3af80e506aa 0x28e61aa85d29467)))) (q (q (q (w 0x12e451586871439 0x10c621882848d0f 0x46450ec3170621 0x28a418b88f90122) (w 0x27bc25c82d314b2 0x277247cc68705a2 0x27a438b80e51426 0x1b4c3a4874f0eb2)) (q (w 0x28a444b840f0972 0x28ca44bc4b913fe 0x107c44b89fb1346 0x12e452c8a0909ca) (w 0x1a1c16882d311f2 0xc42272c40f1452 0xf0c53041238246 0x296451484e503e6))) (q (q (w 0x12e420782d105a6 0x14b43008a2b0d0e 0x1e1a1e1c0b90972 0xf3a272c38711aa) (w 0x12e427289ef062e 0xd0449c87868a5b 0x3941e8818313a6 0x12e4272852d0e36)) (q (w 0x18062af879a8307 0x107c50a85bb0b9e 0x1e443c586db09c2 0x1a1e25c871b01ca) (w 0x9ac048811f0035 0x57c0b18331053e 0x22ec49c8185030e 0x1e1c5048687023f))))))) (q (q (q (q (q (q (w 0x1b743c689d30682 0x14b438d80e50f26 0x1d840c184b909ca 0x27bc18b83ca8307) (w 0x1e6a0c3c4b909ca 0x17c42a387a114ae 0x28243b086871176 0x3944e983410f0e)) (q (w 0x1e2c36d81870e36 0x13943c9878d0f22 0x9b20c3c1830972 0x138415082170822) (w 0x1e1c504830f0662 0x61c0c183c511aa 0x2592135c4b909ca 0x1e6c2dc89dd0aca))) (q (q (w 0x17c429585470f42 0x1b6c3b0826b1176 0x1e4c3c687910f16 0xf141e482b30972) (w 0x9aa0c1c183030e 0x274c1a08787023e 0x61c0c1871b01ca 0x1b743c684b909ca)) (q (w 0x12e44e9411f8f26 0x47c39f80eb06aa 0x279405c83c30f12 0x111c4c488028173) (w 0x13a429a85370936 0x1024307865c823f 0x82c149854f04b2 0xd0419182f10ba2)))) (q (q (q (w 0x224c0c941838b7e 0x2342135c065030f 0x47c1fb824308ea 0x111c3fd88030906) (w 0x13a429a85370936 0x9ac47a880d1396 0x1ffc05c8303060a 0xd7c16c85b10dda)) (q (w 0x131c48588050ed2 0x60e0c183028527 0x12fc26782930fba 0x16c43fe87f704e2) (w 0x1fea149c35f05b2 0x285429380ed1496 0x152440385650b0e 0x177c27684f50b9e))) (q (q (w 0x23d440685b91396 0x1bac05c880504d6 0x1bb43ff87fd0fee 0xa4c3b4835f0b62) (w 0x47c122888c8543 0x14d424d87fb1006 0x20344eb89cb09d2 0xc0c182826b11ea)) (q (w 0x1ff43fb80b90542 0xb642d886ed0ffe 0xa4c3b4835f0256 0x149c2c38806823f) (w 0x20342dc85cf0bbe 0x70448581f511ea 0x16c437687ff023e 0xa4c408829306be))))) (q (q (q (q (w 0x1a2436686be823f 0x17d2149c4090af2 0x1ffc05c826b11ea 0x242c150c11f0dda) (w 0x60a1e1c7c3098e 0x133c1e187dd05b2 0x1ff43fb8271097e 0x60e3e1835f0b62)) (q (w 0x25dc08480ed000d 0xa8615087c28787 0x7e40fa88f50bed 0x47c37687ff0542) (w 0x47e0c188110f86 0x55c00386050c71 0x30c0d180ed0307 0xc9445482f10416))) (q (q (w 0x16fc16c83050646 0x9f419b42a18682 0xf260d981b90326 0x2cc0c9832d050d) (w 0xf261e4809100ca 0x120e15186ed0ffe 0xa82272c4c711a9 0x14b62d888d5097e)) (q (w 0x1f722fbc2650431 0x1bac05c84830a5a 0xd7c0b887c30fee 0x3cc089411f823e) (w 0x98c048801b02be 0xa24140806704be 0x1ffc3fc828900ca 0x98c19841138dda)))) (q (q (q (w 0x3cc07a801b0907 0x183e0c0827e8c0b 0xa0a343c0db1149 0x1ad2129c32904a6) (w 0x1c29f860d0ce6 0xbc4107855f0507 0x36c23885ab0ba2 0x16c446a82f301da)) (q (w 0x1a261a085bf05b2 0x1bac08987dd100e 0x55c19448118fee 0x10241ba8557111b) (w 0x16fc25f84cf0542 0x18e430686730d22 0x83c00386030d92 0x3b416c834105e2))) (q (q (w 0x65a150c8a901b6 0x1bb43fc80b90c0a 0x181613e83308aaf 0x7ac048829f050d) (w 0x204430285570166 0x16aa2abc7ff0dda 0xbcc46a84710542 0xd042df82d90b62)) (q (w 0x1ff43fb86eb0543 0x1f0c08f85570fba 0x89411a411f82e2 0x1b243018655000e) (w 0x82425f84fd0d4a 0x99c46c45578536 0x272c2748281065a 0x1b403288f5101a)))))) (q (q (q (q (q (w 0x1ffc3fc80b9030e 0x61e1af85b10dda 0x269446882430ed1 0x39416c85b10606) (w 0xd7c39181870382 0x61c15183c8830f 0x61e37687ff0172 0x6c1e4c1630665)) (q (w 0xa04144826300ce 0x224e37687f91023 0x157c2b28a150ed1 0x131c4d085a10b9e) (w 0x201c3fe87f70dd6 0x22ee05b8432912f 0x97c1338091083a 0x64c0af8167050e))) (q (q (w 0x236637687ff0ff2 0x1814143825f05ad 0x224c30288d90166 0x1f720c3c0b9030e) (w 0x5c408f81870542 0x1f0c3fe87f70dd6 0x61e1aa82f2823f 0x1f0c08f832f0e8d)) (q (w 0xe6c1358090823f 0x134c4ff48d98732 0x44c4b2c74711f3 0x2626269892a8227) (w 0xbcc06888bf031d 0xd7c3ee806505b6 0x16fc16d8252831f 0x152c44e42538682)))) (q (q (q (w 0x16ac2e882f1041e 0x268e1a085bf05b6 0x47424d85070929 0x16bc406880313cb) (w 0x11c44d149e98b5a 0xb6c17980ed01b6 0x268e26784bf0682 0x23543fe87f70dd6)) (q (w 0x201408f89e993d2 0x44e08987dd09ca 0x27fe3a384d311a9 0x8a42fd86cb0c91) (w 0x242c4ff45fb800e 0x22a43ee49ff89ca 0x1ffc05c88d91413 0x1c8c072811f0dda))) (q (q (w 0x134c4e948d98226 0x28a60728a1386aa 0x1d1c46c88111411 0x39437687f91452) (w 0xa2246cc1130e46 0x1ffc1cc80910156 0x23640d9811f0dda 0x44c39180e51412)) (q (w 0x1c8c51487471126 0x1c8c0728a090226 0x225c40241138226 0x3444e584e90a6e) (w 0x17d405680b7032e 0xe6c40680910b5a 0x1bb43ff80b9073a 0x44c151835f023e))))) (q (q (q (q (w 0x16b44d189d69127 0x63c1d148978682 0x20320c7c6ed0ffe 0x1ff43fb86eb112e) (w 0x289439148d98fba 0x2e40c788d89347 0x1f741a085bf023e 0x240a0c7c9651126)) (q (w 0x281c0b3841d1176 0x44c3028193023e 0x1fe43ff86ed031e 0x27a44d1418f8172) (w 0xb6c08f84e5100a 0x25940c787dd0682 0x27fc48187dc831f 0x2cc08f86ed0ffe))) (q (q (w 0x240a302c113031e 0x1c8c0728a090166 0x47c37687ff0c0a 0x2ce4b2818f0226) (w 0xe2a089c4c71325 0x50c29a411f84d6 0x6e415483aa831f 0xc0a135c193050a)) (q (w 0x3b452543ab85b2 0x1f8c2b28971142a 0x13b427a85490fde 0x16e44ee8a030bbe) (w 0x1f7c37387e50ece 0x131c46a87c10fea 0x18164b7835f0166 0x1f4c449c2a10fd9)))) (q (q (q (w 0x22ee381881f1096 0x239408f81710c0a 0x236605c80b3116a 0x25962df83410ba1) (w 0x34445fc8bf0321 0x126c1f785449347 0x15bc3f084610a66 0x280c2ef822d09d2)) (q (w 0x1fd416c85b90606 0x1b44b7835f0f82 0x47c45a88e504d6 0xd044d188a893d3) (w 0x23644f482db0b7e 0x236605980b906be 0x268e140825f1445 0x2cc46c85f307a1))) (q (q (w 0x27fe26385ce93d3 0xcc2504c4e90bdd 0x22d44d14a2384be 0x25da515c8d91347) (w 0x1fb43f58a33898e 0x5bc25a849504a6 0x3cc0a1813b02aa 0x1944e3819301a2)) (q (w 0x59400d42538102 0x292e130825d083a 0x6c527c2650501 0x29460b0815d083a) (w 0x29440488a4b0501 0x65c0c8806d00ce 0x125412e890494a7 0x25dc00d87eb0502))))))))) (q (q (q (q (q (q (q (q (w 0x3cc07a81430276 0x13943f08a5301a2 0x27a445d8253098e 0xf2c0b880b91456) (w 0x1aba129c0b311b2 0x102429f868b0d92 0x15c416488c09177 0x1a482c58f0b2e)) (q (w 0x1a4430184090a7a 0x189430f86730d92 0xb2404f82508c4b 0x24142d5862500fa) (w 0x12fc26785cd08e2 0x6ac4e546258b72 0x6fa4f4c37f060a 0xa843f74a2b8a0a))) (q (q (w 0x1a22529c84f1046 0x1fd2344c7670ed6 0x296642d882f0542 0x292e5288a4b0121) (w 0x9940488a2b0839 0x3cc09d801b04ba 0xa040338a4b0322 0x22d43f08289129e)) (q (w 0x28ae1ee85aa8fc3 0x2354454852d08e2 0x29642dc87e106ee 0x25bc16c8171127a) (w 0x1f6c44b87c08fc3 0x1f8437187cb0f8a 0xf2c12985f11346 0x2cc05c88d907a2)))) (q (q (q (w 0xc5c51b83ca84a7 0xc0a129c0b304a6 0x23661af87e1928e 0x17ca4d1c441088a) (w 0x11144d183d10bde 0x268e16c85b10886 0xf0c528c4cf0811 0x19cc364860d0d16)) (q (w 0x15c429f86b50d5e 0x272c2ef823109ee 0x1bd421a8303060a 0x16e42d588511026) (w 0x1dcc23182d90b62 0x6c13182808787 0x65c0c8806702c6 0xf0c1af83cb0286))) (q (q (w 0x17c424d885d1092 0x110c4d185370a66 0x1f9a1e1c815087e 0x10d40b883c30542) (w 0x1f9a1e1c8130dea 0xe4c1c3885d112e 0xf0c3e683170796 0x94c21a86f51026)) (q (w 0x2912129c0b30172 0x9bc13f411f823e 0x5bc07b841b001a 0x1940c981970196) (w 0x23941cb839504df 0x181440f88928787 0x177c21e826b00ca 0x24f41e18a590b72))))) (q (q (q (q (w 0x47c0b885b105b2 0xd7c05c80b304a6 0x1c7c51887c084d7 0xf0c1358a448787) (w 0x94c05980b9023e 0x2cc05c811e84d7 0x394392411f84a6 0x1a296c8a90a5a)) (q (w 0x155c52b46058bfe 0x3944c680ff11a2 0xc0c49e87df0e42 0x10ec16c89e9060a) (w 0x16e42ef85711396 0x294c344852d0b62 0xb642d8893d14b2 0xf541e585f106be))) (q (q (w 0x94c05981710636 0xf0c08f826b0a32 0x126208fc253023e 0x6c0b181910192) (w 0xa04144826300ce 0x110c4d084631092 0x155a064c441102a 0xc144e585df01fe)) (q (w 0xf2c1af898d0606 0x16e44f4831b14b6 0x213429b85f110ba 0xa843f388d10192) (w 0x1cb42d882d901ca 0x10d437a88130f9a 0x2e408f8443087e 0x32612980b302e2)))) (q (q (q (w 0x65a08fc23d0561 0x5c00780f7121a 0x2cc05c83871022 0x1cca135c0c904a6) (w 0x235445484c701ca 0x131c50783a48787 0x2cc51b83c30fda 0xe9613580c904a6)) (q (w 0xe3c1c8826f13d5 0x1fd4518873a84df 0xb2449783808787 0xe062ee8591035a) (w 0x14fc296c4670b55 0xbd4112821d000e 0x9322abc6af0c06 0x1c11b80470052))) (q (q (w 0x16a416f82dd12b6 0x39430186550aae 0x204625f8a508d13 0x11fc2e784291429) (w 0x1a24364868b1022 0x3942dc85710aea 0x164415c83808d13 0x89445143818bbe)) (q (w 0x1a2c424c2df05ba 0x173440882f305f2 0xe042af8a551127 0x1d9c072892f8d12) (w 0x1b9c3f287210fde 0x292a4d1c5b90fbe 0x253c140806500ce 0x3940cb81910e4e)))))) (q (q (q (q (q (w 0xf0c4d188a901a2 0xe941e885f105f6 0x2e4129826b04de 0x1cea1e1c0c90166) (w 0x167c2d687f5144e 0xe941e885f10786 0x2e4129826b04de 0x224a135c0c90166)) (q (w 0x296c34483810abe 0x21742dc85ad10a2 0xc7c1c387730bde 0x111406482fb0166) (w 0x204c37a84350886 0x94c135872d01ca 0x32445487e68193 0x94c135872d01ca))) (q (q (w 0x94e2638a1e8193 0x96a135c4190605 0x1c1188215052a 0x1b2433986030cba) (w 0x1194204868b0d22 0x15bc2f7425b8b4a 0x13a4508859504df 0x11444b88521033e)) (q (w 0x9ac12d84770c26 0x173c17785650abe 0x131c16c875f0ba6 0x1d3c12980db01da) (w 0xe9647c86d30e92 0x27142bd844d0b1d 0x183433986910d8e 0x16ec1818231000e)))) (q (q (q (w 0x6b40cf85228787 0x249415c83c31422 0x131c2d0847705b2 0xbc447589f68787) (w 0x36c1d283c30b92 0x131c39e825301da 0x27f41c685f10eae 0x1d3c3ac875f05b2)) (q (w 0x23e43a186d30e92 0x2cc095831f04e2 0x255c3a143a58192 0x18ba1e1c59f0b62) (w 0x1f220cc007123e 0x27431985a58c42 0xc1c125824d021e 0x155c44c88108c07))) (q (q (w 0x16e42ef85578ae2 0xb242c8462185b2 0x1874408807d0ae2 0x17fc33986cd0d22) (w 0x4243aa45ff8c1a 0x90429983070936 0x155c2ee859109d2 0x241422385ff000e)) (q (w 0x133c2e6862106fa 0x1d2436985b9097e 0x87411282d90e9e 0xbcc46887571436) (w 0x1d3c3a486d304a6 0x17fe16c89e911f2 0x189415c82330495 0x36c07682d905de))))) (q (q (q (q (w 0x1c44d88108c3b 0xbc448e821d0abe 0x1d3c3a486d30c3a 0x187606d80ed05b2) (w 0x26fc30182310505 0xdf42d584770c26 0x15942af826b04b6 0x18744eb89dd05de)) (q (w 0x1cf42ff80ed01b6 0x1d3c16c89e90eb2 0x23e43a186d30e92 0xf0c095831f04e2) (w 0x2e41e183a50b72 0xe1c1e5425b8192 0x96e059825b062e 0x9ae2318105090d))) (q (q (w 0xc0c18280931481 0x89410e835f0716 0x234418d873d0796 0x1d3c38b82d901ca) (w 0x23e43a186d30e92 0x3241e1825b0166 0x1d5c1298758874b 0x1d3c3a486d30be2)) (q (w 0xbec49787588787 0x3943a787490da6 0x1d7c2d685b90e2e 0x1c5c39e80e50786) (w 0xf4412d831f0192 0x23e41d280b3070e 0x96c47c875084b7 0xc5c38b425b8192)))) (q (q (q (w 0x22a42f883d301ca 0x1d0c3af87570726 0x23541508897098e 0x1b4c3a4874f0e8a) (w 0x14d2150c1891312 0x174a1d2c5f10a0e 0x96c15043c3933a 0x14da059c0b30192)) (q (w 0x142c064c5ed145e 0x155c2c8425b8be2 0x286c17985b90b9a 0xa8645487df0fca) (w 0x96a2abc4c7141d 0xf4092425b91ca 0x17fe2218918824b 0x156a0c2c1851269))) (q (q (w 0xf7c1f742ab8556 0xfbe221851487bf 0x145a288c4430a21 0x11142c245158886) (w 0x144e22185128a2f 0x4a211fc03f047d 0xf40934129807a 0x118621f8460824f)) (q (w 0xa9202dc03b00b5 0xe742f742a5888a 0x43e01a810e8ab7 0x1172088c0350221) (w 0x10dc22c445d886e 0xfae01c83ea88b3 0x14a1f6c03907d9 0xcc02a40538066))))))) (q (q (q (q (q (q (w 0xf9e1eb83e680ab 0x13f227fc43b09fd 0x10ec28044fd8876 0x15ee21e857a8a03) (w 0xf922bcc43d0af1 0x10dc22d43e587ae 0xf761ee853e88b7 0x43211ac0370469)) (q (w 0xdc11b410d806a 0x14fe1708908846f 0x225202bc03300ad 0x10f41494585869a) (w 0x180e01a89988527 0x1a309c2c71421 0x181c003460d8c1a 0x1e30580068c0f))) (q (q (w 0x1f2305c61f00f9 0x188c03e461b8c36 0x1026347840880fb 0xf7230ec6ad07b9) (w 0x1ad41ee461f8d62 0x188e35783dc8c43 0x1a821eec6b307b9 0x1b2c32846258d96)) (q (w 0x186e365861a8ca3 0x198a314c6cd0c51 0x1b3433b465d8d9a 0x19de366869a8cc7) (w 0x1812344c6cd0d71 0x1b3447f46058d9a 0x1876366861c8d17 0x18aa33fc6c90cfd)))) (q (q (q (w 0x1b24318462b8d92 0x192e364864a8c63 0x188a32ac6c90ca9 0x1b0c30346238d92) (w 0x187e361861e8c0f 0x1a341c6a90d05 0x1aa403e40078d52 0x1026354840880fb)) (q (w 0x18d230bc6730c2d 0x19cc31e46358ce6 0x191e33986468c7b 0x1962327c6730c9d) (w 0x19cc33546598ce6 0x1836339860c8cd7 0x6a206c40d0035 0x205400d4417882e))) (q (q (w 0x1a3e3c6801a8ce7 0x6a348c76d0035 0x1d2c00d469b9062 0x1aa640e801a8d43) (w 0x6a356c7ab0035 0x1f1c00d46af8ff2 0x1ace414801a8d63 0x6a35ac7270035)) (q (w 0x208400d46b9905a 0x6e412801a8d87 0x107200bc0170839 0x6420e400f801e) (w 0x1076378841c8033 0xfb21f5c3d907d5 0x10e41f543ed87b2 0xfb621c83ec87d7))))) (q (q (q (q (w 0xf7a339c6f90ce5 0x1be420e43df8882 0x1a3e36e868e883b 0x1a6a348c6d90d21) (w 0x1b54350469b8e2a 0x1aa638086a88d43 0x1ab2364c6fd1031 0x1bb435746ad8dc2)) (q (w 0x1ac637286b08d5f 0x1ad2359c70d0d65 0x1c4435c46b58da2 0x1b0e38286c28d73) (w 0x9aa00dc7090035 0x5c357426b8b6e 0x3c3ff826304ce 0x242365c7ff04ce))) (q (q (w 0x1b3612f82630ce6 0x3c36ac0170d91 0x1bc6422826304ce 0xc1237ec16b082d) (w 0x16ec4b6472785b2 0x17542e884c309aa 0x2440af83348e97 0x1db616882d30716)) (q (w 0x1a6a37ec6fd0665 0x228a3c6c5ad0476 0x24e23d5c2dd05be 0xf0414247c782ce) (w 0x28ec4c54285865a 0xcb61c383170796 0xf0615d855f1181 0x4a60db80cd0251)))) (q (q (q (w 0xb523fcc5b50605 0x22cc1f648118102 0x86c12648158872 0xafc2cb48198462) (w 0x20861f1847e903b 0x1aca412c2310c05 0x60a414c019002e 0x1a9c27e482d8956)) (q (w 0x225627485229063 0x1b52412c2331049 0x1444a046d58032 0x6400b86a09133) (w 0x6400b88c49137 0x14fc41283029167 0x23ae1bb85b505c2 0x257c1ff84750a4d))) (q (q (w 0x1a3a47fc05108a2 0x962484c0170032 0x155448cc0070cb6 0x249622688c0923f) (w 0x15e2092c1250929 0xa5c2aa807d0d8a 0x24be2e285df0656 0x24d61da82c710f9)) (q (w 0x1ab24c4c0e51355 0x266600c8017001e 0x24224d1c46708f1 0x3fc0634909801e) (w 0x14412849bf88ce 0x12c0ee8138938b 0x27de22b80a693d3 0x27f627684f51181)))))) (q (q (q (q (q (w 0x165a414c00f1051 0x3c4594a0f888e 0x182c33f83ea9167 0x23a62d988e89423) (w 0x27f250ac5710d15 0x14da50dc4530892 0x8943434a1f888e 0x2272343c1e1043a)) (q (w 0x17144744a2781da 0x37c2648478945f 0x29060ef83b89477 0x182a4ccc7b11331) (w 0x442522c36f06e2 0xcc09a4a4b89ea 0x3c44d4a51806a 0xf3c1c8898a9137))) (q (q (w 0x88449d439187aa 0x1b5600786d494a7 0x178252ac2c70775 0x12ec23c4a5786f6) (w 0x3407b4a5988ca 0xb1c0ef83ba801b 0x6400b869094b7 0x128252ec773001e)) (q (w 0x15d42ef4a618a32 0x29962e2837914c7 0x165c2c8844d1429 0x171427a8a56942b) (w 0x12c16489f694cf 0x28ae1ed8a2a93ef 0x29a621e843b0bb9 0x60a535c237049d)))) (q (q (q (w 0x28f40f44a6d8186 0x67c0d085e094df 0x15dc30f85aa94e3 0xde445185df08ce) (w 0x7a453786430c8a 0x17145158a6914e2 0x11ec21383e48c3f 0x19d4302846708f2)) (q (w 0x295a539c61b1302 0x29b252bc5c50356 0x17844978a6d8956 0x295c539837914ca) (w 0x29a430f895f0266 0x187e52885c51456 0x119c20cc4190221 0x13b4257492f88c6))) (q (q (w 0x27da53ac4650976 0x13c408849f783ba 0x1194252847894ef 0xb140ed83b894f3) (w 0xee416387b894f7 0x29c452b813294fb 0x4041f64a7f8b8a 0x1444a4845107fa)) (q (w 0x182c53986050cfe 0x2a065158a511302 0x2a0e15b83630769 0x402381110269) (w 0x169433a863307ca 0xeda000ca510c36 0x11ea542c1c906ca 0x932543c3db07ae))))) (q (q (q (q (w 0x13f2544c047046e 0x2a362f08a8b94f2 0x2a3e2e28377131a 0x194a0bdc17b08f1) (w 0x3fc2d582370c3a 0x8da548c20908ce 0x2a3e32986a3151e 0x88c23f842b0ad9)) (q (w 0x2a3c34486050052 0x82454385c51522 0xa430286528447 0xb84174847b046e) (w 0x152410482230b52 0x165c127859504a2 0x1cc5438a7f14a2 0x28c050813513d2))) (q (q (w 0x88e2d6804b0272 0x232c23c842709b1 0x1a6435384fd08c6 0x1a2653c861b0b4a) (w 0x1a66304869f09b1 0x2a4623c842708f5 0x2a4e2ca845107c9 0x2a56023802904a1)) (q (w 0x1144127829b0b29 0x2a6615c8051152f 0x165c54dc42908fd 0x19a254ec44d098a) (w 0x2a641f24669800e 0xee254fc9810cea 0x27041f24aa1858e 0x2a9602381389547)))) (q (q (q (w 0x2a9e211842108fd 0x2aa61b281c91541 0x2aae21b843d0b29 0x4da556c1db0271) (w 0x148a557c0350066 0xb843e24ab18976 0x1441264ab39456 0x2ade2aa832a956b)) (q (w 0x228c4c0857312d9 0x841274ab98c0a 0x2a4434c4abb8496 0x2af653c84790d33) (w 0x165c50a84571301 0x2afe0eb8526942b 0x2912556c04b1559 0xd7c4d64ac19146))) (q (q (w 0xb7c1128ac0935b 0x6a40994ac185ba 0x25b2562c1cb1587 0x4bc1274ac78f56) (w 0x2b2611882e3060e 0x2b2e1bf837d1301 0x2b3615f82c70f11 0xc6a567c5b10f45)) (q (w 0x2b461ea83d10726 0xf42569c2db1449 0x12c1284ad58566 0x2b662d7891695af) (w 0x4e256dcad30f71 0x1b5256ec04b039e 0xce41da46d5908a 0x1ae256fc367058e)))))))) (q (q (q (q (q (q (w 0x216400c800f002e 0x25ee4bd84588033 0x2b862c885970536 0x2b8e06a80fd0265) (w 0x2262572c3750609 0x2a6441f4ae7902a 0x2bae2b9859095d3 0x16bc5748ae714e5)) (q (w 0x89442b882b0e1e 0x27a416d82f5043a 0x171c4d74ae781ca 0x2ba657488b11502) (w 0x29644f48a9d15ce 0x89442b882b0e1e 0x39416d82f5043a 0x16b4111861e95db))) (q (q (w 0x202c43c85f1110e 0x228c080881495df 0x29cc30581351282 0x1c3c57682b9048e) (w 0x2bbc4f488571056 0xcfc17a8225043a 0x39416d898915a6 0x15542a785908203)) (q (w 0x2a744b685c70656 0x4cc12388a30346 0x72c56289a515c6 0x8745778a590202) (w 0x262417a833f044a 0x1ef407282db15a6 0x1fcc42b882b0e1e 0x406441873910ce)))) (q (q (q (w 0x29fa2e3c2bd0f3d 0x40443f4a7f8b5a 0x944104824e8203 0x2bb6033802e958b) (w 0x1ce43f989890f79 0x2bbe0ed860a9313 0x1ef24c4c98910cd 0x141c0644ae795ce)) (q (w 0x16bc4388ae710f2 0x3262d887d90726 0x262c3cf89430f79 0xf4415980c90332) (w 0x21642d887d90726 0x87457440c98e22 0x1ef416d82f5044a 0x1c3c54e8a5913d2))) (q (q (w 0x27e254ec8571056 0xfec41f425b84b6 0x209440a8047152a 0x263418283030466) (w 0xd7c1c987d905c2 0x96c04982d307a2 0x216442b882b0e1e 0x1ef44a1879f0e22)) (q (w 0x221c0648a9d10f2 0x219c39c880b10fe 0x3241598ad08193 0x2b42064c8871016) (w 0x1ef44a1879f1316 0x1c4442c80c90332 0x1ef2064c80b110e 0x1ce443380c901ca))))) (q (q (q (q (w 0x27e6324822a8193 0x89410e8a810c3d 0x2b4c17a8223067e 0x215c3de80e505b6) (w 0x88e2d68a650b8a 0x29c409b8051107d 0x16b42e2822314ae 0x1ce4433887f0192)) (q (w 0xc0c41283048193 0x187e118824a8447 0x11c4a8421b8436 0x2546548889c904b) (w 0x220c3f989890191 0x232c08840c98202 0x26261c988f28203 0x2302540c0c90efd))) (q (q (w 0x2a763c886db0f16 0x2b465288a871181 0x824305864b0455 0x4c41278251006e) (w 0x12fc5558ad101c6 0x174c2b385650abe 0xeec0ed8a830ba2 0xcec16385bf1552)) (q (w 0x3f42b9861a9553 0x1a5434988a30d16 0x165c2c884590d2e 0x2b9e23380c681fb) (w 0x163a158c25d0561 0x2412574c437087a 0x4e453f804b12f6 0x16b45328aaf12be)))) (q (q (q (w 0x11fc02383e4920b 0x1b8a578c95f0272 0x2a541f24af3927a 0x163c2d48ab695eb) (w 0x1a4c1f2845908f6 0x6a40d189c30cea 0x3f415c8a7315c6 0x11c099895f155e)) (q (w 0xcaa07ec1390096 0x85255bc1a90346 0x11642cb8247048a 0x15cc55b861b0d26) (w 0xb9c29e82570ab2 0x4cc4af8aaf01fa 0x15ea07ec1390096 0x11642c785970572))) (q (q (w 0x102434586c50d2a 0x12c4af890501fa 0x288457840fd8272 0x11da10aca8714b2) (w 0x216a122c3db07ae 0x17f44258a690be2 0x2bc42ce84650cea 0x230212bc24508f2)) (q (w 0xc1c15c82c90352 0x15ce1188ac90606 0x2bd2482c12f0499 0x17f415c8a990cea) (w 0x10ec2904a219182 0x29645104ab7886e 0x2adc1228a5108fe 0x2bde051859695c7)))))) (q (q (q (q (q (w 0x15942e74af98592 0x2b8a57ec4cf15f7 0x2adc4f482150396 0x2a1c57e80fc842b) (w 0x16fc2e784bf15d2 0x11ec2d48a8e81fb 0x944127822b152a 0x2b8e02582c9158a)) (q (w 0x88c1ba83731181 0xc921b9c04b008e 0x1a3426b4aff8346 0x2c062b885de8d1b) (w 0x93a581c20f0b55 0x2304582c2b90466 0xfea1b9c2e106e6 0x40c09b4b0780a2))) (q (q (w 0x11741fe4b098396 0x440a869300a2 0xc8c23d83650c36 0x167c2ce85af0b62) (w 0xeea000caad14a2 0x2c361628b0b83b6 0x2c3e38388231181 0x29cc1f280050201)) (q (w 0x4e43318631008e 0x2604305895f0266 0x15dc2ef410194de 0x13f449188ca9623) (w 0x257c09c85e1008e 0x16b456881e906f2 0x1a8c4d7864714fe 0x119423b49238d16)))) (q (q (q (w 0x102435e856a9627 0xb3e32f82ce8ad7 0x1e9a35ec3770bbd 0x1e9a58ac33b0682) (w 0x2aa658a8ad31552 0x354071853d1145 0xc8430581010ab2 0x177c16481ad06ee)) (q (w 0x29942b885910bba 0x1edc2f887bf0b5a 0x2bf42af85cf098e 0xd1455483ad0b7e) (w 0xd043d787a90dbe 0x248c57c80fc8203 0x173c25f84c715fa 0x15fc08f43218b7e))) (q (q (w 0x5c4c5809104c2 0x1e8c0b2815d13d6 0x81c17385730d5a 0x228c032806700da) (w 0x35407181970322 0x1efc2d6832101a2 0x12fc3db896d0be2 0x16fc57e85cf098e)) (q (w 0xd0c3c18aa9075a 0x1b843d787a90dbe 0xd041a287410f62 0x23fc1f2411f8202) (w 0x17f451086750396 0x26642748a0a8a7b 0x11dc29e84a3095e 0x1ebc3d486df0b3a))))) (q (q (q (q (w 0x157229ec21501c6 0xc5404882af04c2 0x5940ae80cd002e 0xb9c2b986ad0f46) (w 0x1b7c4d7860d040e 0x1ec437087af0f52 0x33610a80e301aa 0x81c30289c3153d)) (q (w 0x1604048815d0d5a 0x11dc27484ef0bde 0x128c23284af1332 0x27dc472853d019a) (w 0x194033806d02aa 0x38c0cb819100ba 0x8542f980d101aa 0x1ebc3d486df0a32))) (q (q (w 0x183202ec7b10dc2 0x26bc0258a95158a 0x11942338ad10142 0x11e423f8a7f04ae) (w 0x5c4c58a2c819b 0x81c356816502ba 0x1b843d486df0c1a 0x44409b41658f62)) (q (w 0x23ac2d28a6f0c66 0x11541f683fc84af 0x13dc1f2805104ae 0x1194257847709f2) (w 0x594342867b135e 0x194033806d02aa 0x35407181970322 0x16b453280cd01a2)))) (q (q (q (w 0x1743db85f10f7e 0x1d04080811f0b9a 0x1e0c36f87a90f5e 0x2bf41a18341068a) (w 0x17655483ad0b7e 0x1a2c53f8ae31245 0x16b453289af0c9e 0x19c0368164819b)) (q (w 0x38c0cb819100ca 0x40606680d101aa 0x1edc4d785f10f7e 0x131c25f87830e82) (w 0x1ebc2b3855f09a6 0x2b4c2e885d30f52 0x2bf455483ad00ba 0xd043dc405d8b7e))) (q (q (w 0x17602e8adb00ba 0x260408fc21d0c09 0x16fc2af85d082cb 0x47a12bc8630682) (w 0xbc44c080d301c2 0x2a0c5428b0d1152 0x986400834105b6 0xca4192829504b1)) (q (w 0x228c32d896d094e 0x38410e842b000e 0xbc446a85d101a6 0xb6c2df89431152) (w 0x210c3d982570682 0x17412bc6fb102e 0x5d9502 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6127193110635782857021223733490971307767959720897813953060884),(3,14942159955973048942596),(6,89620399431826),(7,1053962173398220933),(11,1053962173398220947),(12,128657491853436),(13,89070240825456),(41,9740061028098951421956),(42,9740205143287027277828),(43,193140408490553001469529890820),(45,9664798852),(46,5213124017976719121072910649073689),(62,14942214005766452543494),(89,3570132465858263811203232050970677),(92,8154023897059201384501),(100,8117405149934025408553),(102,3506498333138468460058950262124693627380006328619434210236764481676058644),(126,170161290326085187862745256821639419731988),(128,416601212867905930658694306684492360816464493829977826354683127863587768865078251306919100441),(134,10256632915856673923090),(135,10256777031044749778962),(136,10256777044239291965458),(137,4612122914324044087316),(143,973040820109872077192202076164),(145,968378385838825631),(146,8191327264456268013720),(147,963857191877664914),(148,117659959255191),(178,106179065685379638026531966610743079518212),(189,3136315821237387632660),(193,1825580282690812405835944039596036),(194,121506639339669),(195,562979093835128852),(196,837755300986986549),(197,382838957366747165),(199,633893310382813286000055492757),(254,8301962670360853979270),(266,2292174757820812967936390573793300),(269,247724370804678691),(273,19607695129203419520865495694713159684),(282,1324083581899038754),(283,1324087980348203042),(287,100067236438178),(290,6174711875),(297,20771479586610583325899817770574577670),(299,562996136869437465),(301,2854842510815179141002500113578596375842398256),(304,31904007408035940497156693552584138758),(309,423386199433338905),(311,140202632265839),(321,32040186972370535933067268),(322,77680605213742721137860748),(329,33854018603825024037568558),(336,2074142187677324827174943112631715233616003078),(338,1076457628526428294),(341,131403183644834),(344,71938096822548198820462755),(359,122105640140007374858846224),(379,562982392571396116),(400,778601281918526989271072129732035480542656252534390464532),(406,510089633756279616533794332806),(407,562996686356914205),(441,88308405958359490343782786184484055573760819880656902),(448,1416263397510157109949862519104251066874929158),(453,7600927858112328761478),(456,633887566915096829551097151622),(465,9408767324130752200838),(466,77077323026176458893041824),(469,531458844581601318),(480,1393950400650569263106893410370587686361759750),(481,563000536660934676),(484,104466155282579),(494,222108463161378),(495,14362927238),(498,1459208065542299652),(499,1459212463857246212),(501,21878079559),(502,21878194247),(503,1144037465621446814),(516,14942340130748496445506),(518,923326993851793540),(519,15034196124),(523,986377388634980484),(524,1744450650320982405170890815881220),(526,128657491853447),(536,995408229403304106),(556,12396644407632368042000),(557,12396716465226405969936),(558,12396716473473078755344),(560,14027423888),(577,104466155413667),(625,68727463444540),(626,563003285439995957),(627,563000534513328169),(638,12913153249393756520478),(639,12913288357932669026334),(640,12913288357382577635358),(648,1008928926708973726),(649,1144037465621479582),(650,1144036915530088606),(651,139654017663150),(662,4501537032622934736915),(671,69822948237334),(683,56220658985290746666065973),(685,1148548761762881719),(693,277331515939624790701357154348),(700,1648379043718709294),(701,1648386740300103726),(706,563012080190840877),(722,14794640053176776130566),(739,774687309991125033),(753,69826371108926),(754,382843355748802580),(763,129204227457187),(765,163421384845592134983488684036),(766,14352044320389790793794),(767,139653010940059),(768,774687862700204076),(769,1582191373794443236556237485244420),(770,14499438098204019703812),(771,14794586003383372529668),(772,14794766178158820032578),(773,14610172612439680614406),(774,15089733908562725355524),(775,6494033130150591439003),(777,2555863408085367002833756348465158),(778,3252489),(779,3350793),(781,14351918195407746891782),(782,216061149208610),(783,247724370536202275),(784,224307486416930),(785,218260172464162),(786,3187039),(787,1703885825068828578298268649308164),(788,3219733),(789,3252501),(792,3252503),(794,3350807),(795,3219739),(798,3350811),(803,3350817),(805,3252517),(808,3186983),(810,3252519),(812,3350823),(814,3219773),(817,3219781),(820,11695532999000167858180),(821,3350845),(825,113810326306948),(827,3219805),(828,50583374045252),(831,3252551),(832,3285319),(833,3318087),(835,8861301564168602421879240508575940388307591143430),(836,168796006655774282597646573956035632037894),(837,14499618272979467206722),(838,2150173130585465956269840052797468),(839,774708206148550700),(840,89070240825384),(844,168797668211071234014984479319514989953044),(845,1144003375592931454),(848,729668911339962396),(852,963859390498111574),(854,89070240825396),(855,864780198695960640),(856,819744202422255670),(857,89070240825464),(858,729666712316706840),(860,89070240825468),(862,4686022498755333808183),(865,1008895386771816544),(868,89070240825428),(869,65893984305373307922112576),(870,463041867043928677747883294852),(874,128657491853396),(888,8043699253277296517204),(894,8080529691029193932932),(915,531458844581601302),(933,119688268314298360822988829),(950,510089633756252594936701231238),(966,76773541806041341268795511),(981,14647012061241271173124),(995,986394433817075869),(1000,117659958976631),(1008,8781541956687313166386),(1020,571991241227911206),(1032,97318457409695),(1034,3173159761542367019014),(1036,247722721268752392),(1038,508966136889843753),(1040,414377899861377029),(1042,216197523877076997),(1044,1053962173398220920),(1046,1926992330709070757955680296026116),(1048,14757827656764711682078),(1060,119988322805688495799312390),(1092,508942496182009901),(1093,4353854987593344016406),(1094,46857761528237273159254593129855287314),(1095,1058434982672908420),(1096,9445746381771072995485),(1097,170159296342077501737391419909704167620614),(1098,122602056810528),(1099,2576175541246725830062147631489030),(1100,4169401049959085973529),(1101,8634058124478226071580),(1102,2150158270771006118228631549427716),(1103,32989040254996),(1104,32989308690468),(1105,14647012050793696116740),(1106,1582191371073917402547305542893572),(1107,436884902144081945),(1108,68723436593172),(1109,8301962680807086891142),(1110,270245118056177705),(1111,563003286043754525),(1112,15089787958356128956422),(1113,8634058124478226317370),(1114,96768634364049),(1115,104466155298973),(1116,563017029335351325),(1117,32040187080481120138575906),(1118,292766964349378585),(1119,4462526301071738020549619563847730),(1120,2150158270771006118235229424582662),(1121,4686022498754260066359),(1122,837758600931737658),(1123,95668115996756),(1124,436895897662758932),(1125,47834460618772),(1126,68010047216041584393093256),(1127,62266468936219780174708870),(1128,30240126828564),(1129,68725651431484),(1130,68725651234869),(1131,2679063),(1132,8781541996823245676594),(1133,7600900820019675529350),(1134,94562362564661),(1135,684582881582293016),(1136,869297544769233046),(1137,563003285440167968),(1138,9408767325230800699526),(1139,1148520721666203798),(1140,572024229395619902),(1141,2576059158259343650326785458044932),(1142,68010047053911997807755400),(1143,12550619199),(1144,292183169190877664491053064261),(1145,1153061707440644286),(1146,9408767324131020636294),(1147,67102393593621030745907350),(1148,68725181423645),(1149,102816619552941),(1150,4501298320950218383386),(1152,102816619421853),(1153,62266579616690819971547270),(1154,1512804170622910521365),(1155,68725651243059),(1156,8634058124478226202668),(1157,725165861937872960),(1158,62266579616690819971522694),(1159,69825297104947),(1160,4685752250888431747114),(1161,382843355748802585),(1162,40136872591377),(1163,531476438915391510),(1164,2150098839976533167854894152990724),(1165,35738288791561),(1166,69827377856572),(1167,2251510887994791519974630409420804),(1168,35738087759908),(1170,153825244086824920865670534109678828388358),(1171,571992890830938160),(1172,62266432002194838129868934),(1173,4612100396326377136157),(1174,7600855791170697281670),(1175,1724210334306181784301373176725508),(1176,2555776747748960717202868393869318),(1177,10773146265066383122436),(1178,540467693573603369),(1179,562979093835259940),(1180,106115422937242),(1181,382838957232390169),(1182,64874877435911),(1183,968375087236694169),(1184,508960089106333704),(1185,32439150157865),(1186,15973269575),(1187,15973531687),(1188,328785314464317460),(1189,539807145985702535554175017108),(1190,4353697344013394632745),(1191,112711754424477),(1192,144294679113638350865364395617479913684996),(1193,869299194036486193),(1194,382835108740366361),(1195,562996686222671901),(1196,32439150026772),(1197,382851052867067929),(1198,8117490725474308169876),(1199,328785314934104084),(1200,3579051196402905620505),(1201,436884899660742676),(1202,68726724976693),(1203,3579096243393221804052),(1204,972895730301067417),(1205,1144019871287689361),(1206,14610298737421724516418),(1207,139650191532151),(1208,508960090381426720),(1209,292766964148150304),(1210,292758717542465544),(1211,50583374045204),(1212,436884902009765917),(1213,1947311891813782304172406491709446),(1214,21103644603738431038246131263311314950),(1215,1004422576154566802),(1216,14462598659850004201478),(1217,265741518428676116),(1218,76772545497165942172827668),(1219,436899746758762521),(1220,9445881507353758015671),(1221,7600927850414807957638),(1222,391847256133091353),(1223,91812442480648),(1224,50583239548948),(1225,414377898519330836),(1226,508960089106317320),(1227,4169401049958951755801),(1228,128657491853364),(1229,562980193548214308),(1230,67626139820052),(1231,91818415226921),(1232,563003285440184340),(1233,50583239294995),(1234,382835107532316680),(1235,436889300727111688),(1236,531454996156563478),(1237,35738087759892),(1238,100615380787239),(1239,15053020595190753755202),(1240,9371810749850529013813),(1241,563017030140657693),(1242,563003283762274333),(1243,414377898989232148),(1244,414377898989232157),(1245,247711724743057416),(1246,391843405828882440),(1247,25691703033853254710755347),(1248,3252549),(1249,14351864145614343290884),(1250,328789163828871193),(1251,8117346601489669456017),(1252,4462640200623587424465602802253958),(1253,572025880072405054),(1254,531478088451285062),(1255,13288915055),(1256,118761684983831),(1257,563000534983155732),(1258,837765198806908986),(1259,69827377725500),(1260,65424968818708),(1261,508966138030923824),(1262,69827377856604),(1263,531472590490353686),(1264,563000536661000252),(1265,563000534983090216),(1266,1148541614467506329),(1267,563012082002788397),(1268,436871705521192977),(1269,7600927858112060326022),(1270,995415928669397190),(1271,121508988199065),(1272,680108421227929685),(1273,999917878961709203),(1274,414377898519330841),(1276,14314907612570974437380),(1277,12752183431),(1278,21103644608692609047026881621257224198),(1279,563017030879158357),(1280,1153027619291398207),(1281,5152242128961427965584948731822138),(1282,6383294111765882896529),(1283,129205368479917),(1284,140203706007647),(1286,508967237542289425),(1287,114906549289008),(1288,23576710133412747406344198),(1289,562996686222499860),(1290,172882219932017626141809767078320173989894),(1291,7969714099905612644361),(1292,106114483200145),(1293,21103644608692609157716357112402395142),(1294,869299193969320086),(1295,9445746397716004733009),(1297,104466155430061),(1298,382838957232504857),(1299,144294679113628446740587288344055836196870),(1300,562996686222499865),(1301,67078128689202),(1303,572010484828979259),(1304,562996686625349657),(1305,563003285574426644),(1306,414379000178581529),(1307,510089633903853570773610635398),(1308,563017029805056029),(1309,436895898602283033),(1310,10662569380665836568582),(1311,1582186419313723367543556622385158),(1312,436884902143983641),(1313,7305658320554302554174),(1314,119688341966159519812812806),(1315,129205167038604),(1316,65289927183388373549219976),(1317,688333048816540436867087261714),(1318,7969885235041178214486),(1319,129204428841123),(1320,1677885447),(1321,3136216737648344375321),(1322,508942496047636512),(1323,572022027821768727),(1324,53332421550100),(1325,4169401045560368373785),(1326,128657491853352),(1327,104465954168967),(1328,14563868769),(1329,4686022498755535159343),(1330,572022031445876783),(1331,572022030372134943),(1332,69827176611919),(1333,88858040206233278605443080),(1334,1926992330709070757955680631570436),(1335,1947304459941199242945950717706246),(1336,572024230804463647),(1337,115708966186574893959315558650360472059908),(1338,4686022487209186861082),(1339,688333048816540419273290604562),(1340,52232909922324),(1341,292768063391211537),(1342,292768064129540128),(1344,990894183341555836),(1345,292766965087723561),(1346,292766965087592473),(1347,5704802324),(1348,727925065295653521294035722245),(1349,105784551419031454325391380),(1350,58156300983702769641159037277811490836),(1351,35808206372556457837343048013144589749723534139412),(1352,46734747738132),(1353,802219301670051118574847000580),(1354,310774765319299077),(1355,34155733401252738070028296),(1356,4169401049957542469657),(1357,490942942623146004),(1358,425883413369146834369548369936),(1360,508942496181854240),(1361,1787970838340345860),(1362,184665178586120197),(1363,46734680629268),(1364,58033051536474118870605849),(1365,7583948848),(1366,292756517445337105),(1367,2147688455),(1368,436900847009046560),(1369,819722210310119483),(1370,328785315336847385),(1371,6510313551),(1372,1260143204043290272890768723106387507726565380),(1373,26391030841349),(1374,20605184107797385774398638651963834388),(1375,436899746758762513),(1376,172876403707595627457809703618777637322758),(1377,283744370790965268),(1378,26391030816776),(1379,2150158270771006118239079124484100),(1380,35665341036674993155678229),(1381,118479416146543790589607942),(1382,864785694038827049),(1383,100063679275060),(1384,17614096571487847502423012084151386128),(1385,382838957635182617),(1386,1153027620230922289),(1387,216195324518277137),(1388,544987237797502998),(1390,184663529318678545),(1391,4685981937218206736425),(1392,153825576373511745418665523995086501838854),(1394,4353697344013394501654),(1395,3136171686807120019475),(1396,7584186447),(1397,508966138701807663),(1398,779209057131102341),(1399,980472087565787576298069237766),(1400,802212953887066343250090729492),(1401,100063477383175),(1402,97925795618181276546441241),(1403,508966134742261777),(1404,508966134272499729),(1405,563017031214661709),(1406,563017031214604365),(1407,36874525164759746403885079),(1408,4686022498755535527998),(1409,4501537023824492797987),(1410,508936997617082376),(1411,328801260268757017),(1412,436879402505281544),(1413,292766964349345809),(1414,292766963879583761),(1415,277330608654910225073716838416),(1416,4686022498755132506159),(1417,50583642480708),(1418,105561505374267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2371750,get4 s2371750 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2371750 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18344d7855f0e69 0x3b410e842b097e 0x96646a85d101b6 0xcec38e88a91242) (w 0x1b3c39285bf0e46 0x8ec18742af8e56 0x225c2f8873a89df 0x1c7446a84c70e66)) (q (w 0x1c94367872b055e 0x176540805d0e5e 0x65a157c29d1181 0xdbc1da453d80ce) (w 0xb942d54559856e 0x131c4ee457388ce 0x131c2f887ec8aff 0x160648e85d50fea))) (q (q (w 0x1a2c5658a631181 0x196e26389d68c9f 0x17444b6855f0fdd 0x168c3d584bf099e) (w 0xbe451289d3044a 0x1f7c373834b112f 0x2b5a47fc0e50fca 0xa8425f88c105d6)) (q (w 0x277455385710aea 0x165c2c881990b5a 0x17c4159898b0fea 0x155c3c387ed0166) (w 0x1ba42c087ef06a6 0x1f943ef86e70fce 0x1c8447f87dd01ca 0xa8444989908b03)))) (q (q (q (w 0x17c415987f50b5a 0x155c3c387ed0166 0x1b9c374855f0ace 0x1c8407287e50fbe) (w 0x23fc2c087ef0fba 0x1743f487210f4a 0x119c446405d9502 0xecc09c45818b52)) (q (w 0x55c0238a95064e 0x16ac17382e91146 0x169431d858108f6 0x652880010c16) (w 0x2302023c2e70651 0x8da174c6d30e92 0x2baa193c07d0cae 0x270c4fc45818572))) (q (q (w 0x2b14449c251111b 0x264602582c91247 0x252422c857b0b1d 0x1afc0f48079033a) (w 0x1a2c57c86410d2a 0xd1454380fd0642 0x133c25f84c70ba2 0x1e657485bf0b9e)) (q (w 0x3f64a4819d12bd 0x7a6170810315c9 0x8da190c2e11299 0x194611586490ca2) (w 0xa4a4a6c2b31401 0x66c19249f78522 0x1be03789908337 0x26462df83451171))))) (q (q (q (q (w 0x27e614d82910495 0x66e1b2819b076d 0x280615982d304b5 0x282e0ce81ab0a45) (w 0x38c0ab80470c09 0x152c2a7800101aa 0x2a144c088c10c6e 0x12fc2678b0d1506)) (q (w 0x1ea43d787a7098e 0x26442e985d10dbe 0x2c542df8aa915a6 0x210c13087b28003) (w 0x600086fb102e 0x1924116822b0495 0x1ab410389c30432 0xacc4c5827d02ba))) (q (q (w 0x19c03289eb07a2 0x35407181970322 0x173c2af821501a2 0x1ea436f8783098e) (w 0x11e57e87b10dc2 0x224429b82b3141d 0x1efc3da83930a0e 0x224210ac5ad0b5e)) (q (w 0x177a115c3931402 0x2242130c591129a 0x1ab44f5815d1316 0x644103806700ca) (w 0x354071860d032e 0x15c403c89af01a2 0x173c25f821504c2 0x1ebc3d486df075a)))) (q (q (q (w 0x1edc11587bf15fa 0x26443a085bf008e 0xd0c3c186e10f62 0x38c03740798682) (w 0x299406688c101aa 0x198c57a40cd8b5a 0x248c03780511302 0x11dc23c802701aa)) (q (w 0x262c0cc80cd08ca 0x16b453283ad0566 0x1bc51b83d080df 0x1efc03c85cd0abe) (w 0x1e0c02387b70456 0x1ebc3d486df0686 0xd043a087b10dc2 0x11e2df8afd1322))) (q (q (w 0xdcc34589e9151d 0x177c068857114f2 0x8c43df81910bc2 0x262c18188e50372) (w 0xc840f4835f05a6 0xf3c1ea85b105c2 0x2bf4023831b0f46 0x1b7c1a187830b7e)) (q (w 0x1ec437087af0f52 0x1ee44c883410e82 0x2a0402e80010682 0x26bc1d68100808f) (w 0x1d043c187af0f52 0xf5416988e480df 0x1efc115831b079e 0x157c2b3878300de)))))) (q (q (q (q (q (w 0x1d043d886e10ba2 0x1edc26784bf1322 0x2b4c2df85d3098e 0x40238ad30f72) (w 0x2a0412b8a8100ba 0x22a412c82f08003 0x1cac38e82db0682 0x439787250d9e)) (q (w 0x2b82000ca810b7e 0x94412585cd0096 0x16a41758479138a 0x16e42d68afd0542) (w 0x155c3f6825b0fea 0xb4c4c587ef0332 0xd4c3c380b30566 0x1f9437387e70dd2))) (q (q (w 0x1c8447f87dd01ca 0x1f7c3738896808f 0x1e9402380e50fca 0x17400087e90e42) (w 0x131c2e940019502 0x1761a189d6808f 0x28ba037c4d313ad 0x4b4291407986ee)) (q (w 0x16cc27889a1090e 0x16aa066c4c708c6 0x77447141018aa2 0xb1c45e412d88ae) (w 0x85606889a082bb 0x174a115c5670ba1 0x18f44d74257897e 0xc8c192854f02ae)))) (q (q (q (w 0x96e19280c304b3 0x11fc52c83e11181 0x16cc27885dc84c3 0xb8c17286048543) (w 0xc4411e892886e7 0x155e18b89eb061e 0x260a31bc5a30bbd 0x8940b246e981ba)) (q (w 0xb641b6830482cb 0x225e10b826c9123 0x23fe1e484830d71 0x225a491c02912b5) (w 0xcec3d24897854e 0x7341db49298696 0x4ca4c1c36b129b 0xafc4e24a0183a6))) (q (q (w 0xd76334835c941f 0x88a334c4510b29 0x121a510c5a90b3a 0x4144c68a2d8b52) (w 0x249622b8924945f 0x121251bc5c31181 0x170451b4a6388c6 0x29fe1108250946f)) (q (w 0x162c49285c10bbd 0x2a3e2288524950b 0xed254fc23b0629 0x2f40864aa7869a) (w 0x276607289d89553 0x2b4e17c884905e5 0x2b5e2ba85711181 0x230456dc5bb0ba1))))) (q (q (q (q (w 0x2b6a570c2bb0782 0x7244984adb8abe 0x2c341dd83b50532 0x241c5124ae3849e) (w 0x1eac06982f295d7 0x2be64c0860b0c0a 0xbe417880e10f55 0x13cc27588c0962f)) (q (w 0xb140f083ba9633 0x2c760f088c09637 0xed41dd898306d2 0xc0c12082f0963f) (w 0x10ac25e896c9643 0x174a591c5d30ba2 0x2c9e25e8b258b7a 0x2c8616c8b210769))) (q (q (w 0x1812594c373060d 0x4d4595c0d501c6 0x2cbe2638522965b 0x90c09a4b3183be) (w 0x8cc11888a49667 0x4dc0cf898c966b 0x15941e04b37820a 0xb644c643c18596)) (q (w 0x131c46989a09673 0x16ec2b185d091a7 0x27c04d85249677 0x2cfe01183e6967b) (w 0x2d0604e809f0b2d 0x2d0e0fd81ed0121 0x228a5a2c0d705e5 0x2744984b4781ae)))) (q (q (q (w 0x2d2e26489b89693 0xe542f44b4d8692 0x13ac4784b4f8b06 0x2d4e2d185d096a3) (w 0x274a261c4c31649 0x2c96266835501ba 0x173a5aac4510a41 0x2ccc1834b57933a)) (q (w 0x2d6607589769667 0x12da5adc2d905e1 0xab410c4b5d8196 0x6c449642ad8552) (w 0x16b41b685e08363 0x2d7e16383b4925b 0x1d4444d4b618696 0x226e2dc89b28ea3))) (q (q (w 0x2d8e1aa83491015 0x2d9607580dd0e5d 0x25da5b3c339076d 0xb40a84b6989a6) (w 0x16c0a8402d829a 0x2db611d831296d7 0x22925b7c5030bd5 0xecc191820b0516)) (q (w 0xf5c23e428b83c2 0x110c2f3447d87b6 0x13d42f04b71888a 0x2dce2da8acb1302) (w 0xa825bac2a904d9 0x16e42e785210b0e 0x24725bbc4c709e2 0xd0c3c14b798ace))))))) (q (q (q (q (q (q (w 0xcf43cf4b7b8682 0xc4a5becb7b0f7a 0x17a25bfc03d007e 0x16e42ee4b81873a) (w 0x114c0f085269707 0xf7e02083de88a7 0xcda5c2c387061d 0x2c20d86fd16ea)) (q (w 0x2baa005c16b002a 0xcda0b5c4c70696 0x215441446fd84ce 0x22ce3f388b29053) (w 0x25ba484c7931211 0xe440a478d8f1a 0x29d62e18a74902b 0x1ba24dfc2e5137d))) (q (q (w 0x16f412b46e985b6 0x26d61a289b484af 0xba2467cb7f119d 0x213c58742e98e9e) (w 0x24be01a892e961f 0x25f24fec43b13f9 0x16dc517497d8876 0x28861ed8a20945f)) (q (w 0x222a59ac0371669 0x10ec58c488b8b6e 0x249621b89249633 0x286a56bc43d15ad) (w 0xd244bc4a1b8876 0x2d462348b5096eb 0x2af255cc43d1571 0x10ec3444abd8876)))) (q (q (q (w 0x98623e82608d13 0x29ca23eca690c9d 0xb2c570464f950e 0xe06534838094e7) (w 0x26fa005c0110015 0xf6c49749bf81aa 0x13602689a6925f 0x11f255eca871579)) (q (w 0x10dc542447d8b6a 0x2b860b384b6950b 0x792448c5b51121 0x6741198a3d947a) (w 0x89410e88a2970f 0x2e2e25e88c09713 0x2c5a5c6c4cb0ba9 0x1840cb4b8f8696))) (q (q (w 0x59c1994b9183f6 0x77402581369727 0x178414e85dc972b 0xbc413985d0972f) (w 0x9ce16d83530652 0xcd25ccc8a31645 0x194c11b4b9b8712 0x14825cfc605173b)) (q (w 0x170c27685dd0b0e 0x14840ee89fc9743 0x2e8e2c385750a4e 0x11e25d2c0d51345) (w 0x39c3d54ba781ca 0x1fe61bb87f881cf 0xea24d3c04f134d 0xcdc0dc8903055a))))) (q (q (q (q (w 0x4c032838b11ea 0x237c38e4ba984c6 0x2eae1dc81df076a 0x21d25d6c5b911d1) (w 0x1d8a5d7c779058e 0x21fa5d8c7b9058e 0xd2c48e4bb3858e 0x2ea65d48482976b)) (q (w 0xa1a5dbc34b0f85 0x1cda5d4c2631752 0x36c3024bb981ca 0x27442f04bbb848a) (w 0x169c2cd830293a3 0x1edc05988768b4f 0x2efe05c8800977b 0xc0255cc4bf1571))) (q (q (w 0xee2180c3090b3e 0x5ac43a43098382 0x2f0643187b90e6a 0x1d423fcc2e10ff1) (w 0x80c0fb884d099a 0x2f0e20984150816 0x17ba5e2c55b0f99 0x156c42e4bc786be)) (q (w 0x11142df85b91166 0x104c20a84430816 0x2d1e5a3896c9793 0x1f8622084450fc1) (w 0x22c25e5c3551135 0x251c1804bcd83c2 0x111424d849301f6 0x1b325e7c4410886)))) (q (q (q (w 0x1b36140828900ce 0xbe25e8c0e512c5 0x11145e34bd38442 0x212449d4bd58886) (w 0x13341ab89d69093 0x85e10b823e97af 0xbca5eccb8912d9 0x5e40bd4bdb81b6)) (q (w 0x2f76595868882f7 0x16a073c0e705f1 0x22b2015c18d0056 0x184402a4bdf86a2) (w 0x9444e1845108ae 0x15125f0c21b0b2e 0x5725f1c441088a 0xd4c1154be5869e))) (q (q (w 0x156c4cd87cc97cf 0x8841a9891d10ba 0x2fa642c8443088a 0x16c416c8bc70fc1) (w 0x110c222855b0f9a 0x8fc5f14bc790aa 0xb643f0835f0906 0x1e4c2d6808f0f9a)) (q (w 0x21545e3885d17d2 0xacc144423f8f62 0x8b441a8051049e 0x19c22084450a8a) (w 0x8fc1c384830ce6 0x1ffc1aa875102c6 0x2fa43c98bb5123a 0x217420984150816)))))) (q (q (q (q (q (w 0x216439687b1178e 0x6b44be8814847f 0x16342ef85dd07fa 0x93c16482b90b12) (w 0x1514116883500a2 0x204c37a8441088a 0x215442e85b90b5a 0x2164428855f0aca)) (q (w 0x21723f0c5d70e5a 0x8fc3d887e1178e 0x3841058918847f 0x22a419482f115b6) (w 0x1bd416d834104e6 0x21642df88511026 0x20d61a087b08fc3 0x1f8419482950649))) (q (q (w 0x16fc41a87b105b6 0x1f9c0b780bb10b2 0x554209808d047e 0xa5448c423f8e5a) (w 0x2b6c17880250416 0x9cc4548329064a 0x204c37a82db0682 0x1ec442c85bf10a2)) (q (w 0x23418f816f0176 0x2172139c1550826 0x11142d685b1178a 0x2f3c2fc42958886) (w 0x2dc42f7835f071a 0x11142ad87cd0252 0x9cc459823f0886 0x1f8620a84130816)))) (q (q (q (w 0x3d40a9852b032d 0x93c339804300ce 0xb54187822d0476 0xf3c1e585f30566) (w 0x23c04281f7062e 0x110c2ad8163047e 0x102c13988b3088a 0x1e4a41ac4150826)) (q (w 0xb5c5da85670d9a 0x23c04680850ffe 0x21642c88510df2 0x217404283871069) (w 0x58c22184450ab6 0x104c20582731166 0x2112047c7b1082a 0x19c07a81970172))) (q (q (w 0x7dc1d6885910aa 0x1b3424186728d9b 0x9cc4598163047e 0x1ec420a84130816) (w 0x21442b38be88d9b 0x1b343c946f990b2 0x9cc45987b10df2 0x1b3620a84130816)) (q (w 0x17e4339852b0a79 0x17b40688483029a 0x217444f81c10fc2 0xc64163834b0776) (w 0x111436687ff010a 0x21440b1823f0886 0x1e4c04787cd10b2 0x9cc45987b10df2))))) (q (q (q (q (w 0x21620a84130816 0x2141af89470755 0x11143d8808f0f9a 0x9cc45982950882) (w 0x215420a84130816 0x275c2698844810b 0x15944b6408f90b2 0xb641788b890e96)) (q (w 0x23c42e855b0f9a 0x11141aa8adb0986 0x204c37a84350886 0x9cc459885110b2) (w 0x2ec20584150ea2 0x1ec4046841302da 0x13542ea4085810a 0x214199408d8aca))) (q (q (w 0x17bc2fa8536811f 0x174c1af81c10972 0x11c42683b50776 0x1ffc163834b108a) (w 0x2f2421f8443088a 0x8fe42c88510f62 0x6443f380d11151 0x21343a881ff1272)) (q (w 0x12e4422804709a6 0x104c20a840b0ba6 0x21643d88bc9010a 0x24e44594273847e) (w 0x1ec411f82730682 0x216420984150816 0x87444e423f810a 0x10d42618b4684e7)))) (q (q (q (w 0xa5642c88130dea 0x1cb442680d31731 0x1d440c88bc303fe 0x87411284b9052a) (w 0x22a417888d501a2 0x102c2e885650abe 0x1bd421a8413082a 0x21442888591026)) (q (w 0x23a042c34105b6 0x16c4220844511b2 0x8fc3e682d910aa 0x1f9c2df8084811f) (w 0x16aa042c859011e 0x2143d8408f87ba 0x249c5ea885c810b 0xb1c3d8834b16c2))) (q (q (w 0x8fc3e680850ffe 0x1752042c85110b2 0x15945c6423f8aca 0x102e10488a4852b) (w 0x1dca209c09b07fd 0x131c5754085810a 0x10d622b8abe882b 0x78421fc2cb0775)) (q (w 0x110e04f85948883 0xed2222c3471111 0xd9c5b344d586c2 0x148c21185248bdb) (w 0x5761a4815c8ce7 0x2762366c5ad1105 0x219436686f58696 0x253c41446cd8b5a)))))))) (q (q (q (q (q (q (q (w 0xe1c50387c70df3 0x1cb62d685b50fae 0x3943a5c59d1341 0x1acc004898a8ea3) (w 0x64c065815f0ee7 0x2ea40ff84df032e 0x21da3c9c08500da 0x20a439687930ea2)) (q (w 0x1e741c387c7140e 0xd541a987f10eb6 0x1b3440489d90682 0x1b362da85ad0fae) (w 0x1cb60428ba90ee5 0x220a3b9c22105e9 0x1b362d688650d9a 0x221a3c9c221126d))) (q (q (w 0xd2c3a347b19362 0x1e223e3cb630eba 0x1f3646e880b06a6 0x5ba2ffc5ff0929) (w 0x5be0c681970966 0x1f863d08353110d 0x1f621d4c25f0751 0x2140fe47e7976e)) (q (w 0x246042809083fb 0x240a1c5c0850715 0x21446d47ff810a 0x20d604288aa9027) (w 0x2722422c0851219 0x214467484d810a 0x21560428a0290a3 0x23d242cc08511c9)))) (q (q (q (w 0x2141d1485d810a 0x222604289ea8747 0x1db2196c0850659 0x2144c5476d810a) (w 0x5e0428016914b 0xe42007c085001d 0x2142ab4391810a 0x22ae0428b428aaf)) (q (w 0x2ea20d8c0850361 0x16644d94085810a 0x233e51288669167 0x167c4678a5b1781) (w 0x5ac3ba48cf8256 0x233e46788d98efe 0x236e29384a50a01 0xbca472c22112e9))) (q (q (w 0x167c43480e50f62 0x3ec09b48f58d9a 0x1fcc028839d0622 0xd2c19c87e7107e) (w 0x5ac44149038b62 0x2436404887710ca 0x23d4095831d1205 0x23640ef88cf121a)) (q (w 0x3944d0880a919f 0x233e2ce88cf1002 0x21e446cc34b05e5 0x233c430880501ca) (w 0x1bd443248cf8b3e 0xc9a37ac8091106 0xc9e12780370532 0xbc40cf8131043a))))) (q (q (q (q (w 0x2d841dd82f3161a 0xb1c55588670696 0x218c37a85b10b3e 0x165c203856c9207) (w 0x1a7435d845909b2 0x2bd433189c10d2a 0x8b418987e68d77 0x1444a4824f01f6)) (q (w 0x2e9c4ad8a910d76 0xbcc1a58347155a 0x16742cf82c702ba 0x240c43f80e50b62) (w 0xc7446785190dea 0x240c07288d90256 0x239c3ee415d8b3e 0x252417980fb0682))) (q (q (w 0x1fec2d887c30b3e 0x57440080e51016 0x1bd447a812b063a 0x39446c877f02bb) (w 0x167c0ae87690eea 0x3944d0888282bb 0x1aee2ce887710ca 0x27a44af81cb1029)) (q (w 0x173a37aca991132 0x198c1f384290996 0xffc07083ed0cfa 0x14422886f51132) (w 0x16bc2cc8867106e 0x233e35d886110c6 0x283a47ac6cd110d 0x1bd443f49038442)))) (q (q (q (w 0x233c07285af107e 0x21ea37ac8790d76 0x394366859d1342 0x57c4528bbc921b) (w 0x257c49c81c113f6 0xd041a987ed0f32 0x1f4c41d839305e6 0x16c41d6859f0e96)) (q (w 0x233c37a890d01ca 0x2e9a35dc15d0d76 0x3944d0474b8972 0x24340c38756921b) (w 0x233c07286bb0dea 0x21c235dc59d0b3e 0x16c42d787d91312 0x57444188f50be2))) (q (q (w 0xb4c3ff46f58d76 0x1f840ff87f50166 0x255c179875f0682 0xeb42cf886901ca) (w 0x1b34442896f0e2a 0x233e35d86f502ba 0x14ea0c3c59f030d 0x20a426f845f093e)) (q (w 0x15f43ad88350122 0x17a42858187169e 0x4ac4798b6f0bd6 0x1c3443280e50be2) (w 0xe3445487f0893f 0x233c43280e5093e 0x127e37a815d0d76 0x16bc2f888f310bd)))))) (q (q (q (q (q (w 0x24361c987ce91eb 0x1e5a47ac5b111ea 0xd4c1e889fb114a 0x1d5428581ff05e6) (w 0x167c47985eb0fa2 0x3940c385af0be2 0x1aec467849f11ea 0x20c3c6f502ba)) (q (w 0xe341ca86e5106a 0x233c09581870726 0x127c2d8815d0d76 0x20d62d7885e830f) (w 0x2e441a890d11e5 0x17c437a83ad030e 0x16c40ae86bb119e 0x1d443bf8187893e))) (q (q (w 0x61c3ba81870ef2 0x1aee2f888f2893f 0x1ddc3b28393093e 0x1df43c085af0b62) (w 0x576366815d030e 0x1fa20c3c39d0629 0x219a24fc8010672 0x1fca366c8010696)) (q (w 0xd043f446f58672 0xd043f5475190ce 0x1bd440548cf90e2 0x2c541a587dc8deb) (w 0x15f42a246f58dea 0x237e46f872291eb 0xbc2486c0f30d5d 0x27da493c34b0b3e)))) (q (q (q (w 0x26b412449478a92 0xb1c3344249876a 0xa2e0e6828a92eb 0xc4411e81190121) (w 0xe8e5bf83a3061e 0x47a4c4c29d1715 0xbcc178802501b6 0x9bc2c9411f8b3e)) (q (w 0x2b6c57e896c8b27 0x2e2412b898b8b32 0x17e24d6c2f301b6 0x26b449349b18a32) (w 0x21f4441834b10ca 0x1c2c41388530b3e 0x11a429c8090efa 0x1c36249ad8b32))) (q (q (w 0x7d404846c58af6 0xda415d83b49367 0x174c25f898a9393 0x27ae07a8aec93b3) (w 0x23824fbc5490af5 0x7c40484a03823a 0x26443ad41f18402 0x8ec35980f310ca)) (q (w 0x53401688830626 0x1fc42f9849b0406 0x21bc18b811d1406 0x22142da85b30fae) (w 0x283e0ae873710a6 0x14f254cc59917cd 0x2a4144453d8972 0x1fc255fc14b00b6))))) (q (q (q (q (w 0x174c3598341010a 0x1cdc2cc8abf01e6 0x21dc44184c702ba 0x2c560338288957f) (w 0x17c454c879d157e 0x1d6c1e383c510fa 0x283c441886512ae 0xac255fc59f10a6)) (q (w 0x19404885830472 0x1aca11cc08502de 0x2a643ce823915da 0x46c08b813b027e) (w 0xf1443e870d157e 0x16dc43783c7077e 0x57439b83170fae 0x220c43289570eb6))) (q (q (w 0x4fe2cf8853141e 0xf24158c8d50fe1 0x167c4ab875b098e 0x6fc0b086f8957f) (w 0x1c3452782390a1e 0x58458a86b282c3 0x50c54c879d157e 0x17c443b813f0282)) (q (w 0xf1c1df83c510fa 0xc5c3eb85b710de 0x255c3ad815d0e6e 0x214c507888310ca) (w 0x13bc359413f8b3e 0x7dc51c875a8283 0x6fe02c83a282c3 0x6fc0a980d11465)))) (q (q (q (w 0x1cdc50e81150282 0x16dc3eb839302ba 0x1d6a0dfc85310de 0xf2c3f8879d0e5a) (w 0x8e61a0835306aa 0x6fe43b849d037d 0xd0411c838d0fe1 0x8e428788f68747)) (q (w 0x1fc43ad838d0792 0x16642e9834106aa 0x174a11cc4c710a6 0x8e408d81170746) (w 0x57439b8599037e 0x220c43284c7027e 0x214c50785f110ee 0x57439b859902c2))) (q (q (w 0x21dc4418865098e 0x4fe4298a0f0be2 0x58610088891439 0x474189854312d1) (w 0x1f5c18b85b310de 0x214c0ae87370b6a 0x21942728876837f 0x280c3f881bf0936)) (q (w 0x16cc3eb886f062e 0x57439b88530b6a 0xd4c4f341bf9106 0x1c34452879d10fa) (w 0x141c4d688768747 0x229428785ea877f 0xf1e38683530f3a 0x143c43b84c70745))))))) (q (q (q (q (q (q (w 0x220c09f85eb11e6 0x16dc43781bf110a 0x57439b83170fae 0x219442983d110a6) (w 0xf1c1e844ef827e 0x16dc24a886e878f 0x1cdc42983170fae 0xd0443283bf02ba)) (q (w 0x13bc441838d0fe2 0xc5c3eb85b710de 0x1cdc0df888510a6 0x1940b743bf82ba) (w 0x255c54c875b0f3a 0xefc08b813b0b3e 0x16dc437888310fa 0x57439b83170fae))) (q (q (w 0x21641c6839710ca 0x214c0df888509de 0xd04271416f8e1a 0x2214277838d0fe2) (w 0x126c43b84c7037e 0x21bc0b788651106 0x214c18b87d70b6e 0xf3a0b7c15d0e6e)) (q (w 0x16dc3eb813f0726 0x6fc442816f10de 0x2c402d43bf90a6 0x138e1e98151005a) (w 0x22943ce88ad0ef9 0x1c342cf84e30236 0x5bc1e9815d0e6e 0xefc4298883078e)))) (q (q (q (w 0xf1e09f81bf110a 0x131c11c811b0745 0xf1c24d886510ee 0x2214441815d0e6e) (w 0x4fc1e983bf037e 0x26b211cc16f10a6 0x4fc1ea43a38682 0xbda1e3c85302de)) (q (w 0x1df40a9822101a2 0xf1c45280b10f3a 0xe5c0b7815d0e6e 0xe343f8870d10b2) (w 0x214c0df88850472 0x11c43b416f9106 0xd040b7849b10ca 0x166411c838d0fe2))) (q (q (w 0x220c0ae873710a6 0x5be1df81bf110a 0x22140b78b4f03e1 0x1cdc3868853037e) (w 0x276209fc13f02ba 0x21a417980db1712 0x167c3d88887124e 0x216c41787130b32)) (q (w 0x1e0409f85ad101a 0x16b4440813f0b5a 0x3cc4c2416f827e 0x1fd42cf83130f1a) (w 0x25bc08e831711c2 0x57439d85af10e6 0x534068813f0b5a 0x5bc08e8317005a))))) (q (q (q (q (w 0x57439d85af10e6 0x6fe09f896f0b5a 0x16b443d84e5110d 0x6fc434849b027e) (w 0x5bc18b88e10fea 0x16bc439896f023a 0x4fc2d6815d0e76 0x20343d88a5482df)) (q (w 0x704440813f0b5a 0x58409f85ad02de 0x16bc439811d02de 0x16b40ae873b0e2a) (w 0x16b43c0813f12de 0x47c4c0416f827e 0xce40cd8a830882 0x10ca0dfc5990b3e))) (q (q (w 0x253c01780b7030a 0x281c1998167001e 0x88402180610e36 0x92c12780910d6a) (w 0x484116823d0476 0x239c4fd830f0246 0x1c5c0df8721073a 0x1cac0b782c716ea)) (q (w 0x16bc39886cf0e4a 0x4fc0ae85b10e3e 0x574399872f0e6a 0x48e0ae872e801f) (w 0x794051804f07f9 0x67c33e864107da 0x2d7c08f8b65030b 0x167c39482f314aa)))) (q (q (q (w 0x4fc2d786cf0e4a 0x1cd4007851902ba 0xc74391812311be 0x20d409f400f82ba) (w 0x10c40a89408247 0x2d7c334814b053a 0x3440e081cd03c2 0x218c16382f30776)) (q (w 0x4742d7859f106e 0x1b3409f85b10f9e 0x2004007812310c2 0x8e61a588708247) (w 0x25d441c42f79006 0x2d7c0df8931053a 0x16b452a81cd03c2 0x206c42386ff0b62))) (q (q (w 0x16bc436813f0b5e 0x200c43582f7027e 0x52a17bc13f0b5e 0xefe07a805903ea) (w 0x1c441ce88ff0ffe 0xd2c37a87c70f9a 0xbdc08e816f078f 0xc9a271c00f0246)) (q (w 0x10c5af8aab158a 0x7340f080d10296 0xb1c52a82f30382 0x93c14c8b9c864f) (w 0x10c5af811f158a 0xbcc0e080d10296 0x16c42cf82c714aa 0x207c3818875027e)))))) (q (q (q (q (q (w 0x13be4d6887e89cb 0x4fc2d8859f064e 0x47427184e5023a 0xbde09182f7001e) (w 0x1f4c3f389ad0fb1 0x48c09f85b105ee 0x27ec10a884c85ef 0x1f1c3e680b9073a)) (q (w 0x1f0c2ce880b0dea 0x4fc0b7800f0b62 0x854023880a842b 0x166409182f7100a) (w 0x36c45189d88247 0x89410e886d05e6 0x206c42386ff124e 0x16642cf885f0696))) (q (q (w 0x16bc438813f0b5e 0x4741e34215827e 0x47424a42f78fce 0x8541e3c507064f) (w 0xfb41fd44e382de 0x174c021868508ea 0x34406d81530c1a 0x255c3a182f303f2)) (q (w 0x89410e87c90f9e 0x1f1418c87d9124e 0x16642cf84e30dc6 0x48c10a82f70b5e) (w 0x4fc2d8816f001e 0x200c1e387c2842b 0x16bc0078123042a 0x3e09f816f0b62)))) (q (q (q (w 0x2d7c2e9898912e9 0x7340f0855f0aca 0x20e44368a550ba2 0x206c42386ff0b32) (w 0x200c438834b10d6 0x8e2091c13f0b5e 0x61210ac13f0b5e 0xbcc0758b5f023e)) (q (w 0x20e410a886d14aa 0x206c091851910be 0x5742cf88030dfe 0x156a091c13f0b5e) (w 0xe74246830f0a82 0xc7438f872111ce 0x5bc091800f02ba 0x61619c813f0b62))) (q (q (w 0x8564fd81431099 0x23fc3ff805913d5 0x1f1c3f38711073a 0xd2c0c286f50f9a) (w 0x6160b7813f0b62 0xaba11cc4411181 0x11044ba8adb039a 0x218c157ca5516be)) (q (w 0x20dc2e984bd0996 0x219c42188170df6 0x24c217bc59910c2 0x20fc0df8975053a) (w 0x26b4555882b0e1e 0x29540e681e116be 0x4fc2d885ad058e 0x6fe0c282f709de))))) (q (q (q (q (w 0xfb41fb891508b9 0x10ac25f84751316 0x174c5c4867d0d2a 0x36c178811f0ba2) (w 0x21e441d811f85e6 0x6fc425881f0e06 0x16bc2cc859f05ee 0x1f3a0c2c185027e)) (q (w 0x85447341bf935a 0x1f743c48215873a 0x255c1d184e70e8e 0x200440580b9098e) (w 0x1c8c3e18805023a 0x16c40ae859f030a 0x48c007813f02de 0x237c08f8738830b))) (q (q (w 0x1c94367872f0e52 0x61428c849b0e56 0x16642cf800f0246 0x3e09f85af02ba) (w 0x22ac45280b30e5d 0x24e447d89fb02be 0xd4c39087170e36 0xe4c1d6834106aa)) (q (w 0x1664023872e823f 0x1c7c39c811f0e66 0x4fc0b7800f0b62 0x7dc196411f82ba) (w 0xd541a987550f2e 0x2872091c871119e 0x4fc2d78123023a 0xe4c08f831714be)))) (q (q (q (w 0x217a091c16f001e 0x21ac0918599008e 0x61609f85af10e2 0x5240218953049d) (w 0x8b42cf82f301a2 0x61408e830d02c2 0xe4c18b8a5f0246 0x48e08f800f02de)) (q (w 0x65c0c2c0b90f9d 0xf2435880f500ce 0x1e141c6808503ee 0xd541a987c10e86) (w 0xeb40b785b10682 0x1f640df813f001e 0x16c408f81230fa6 0x23cc398411f827e))) (q (q (w 0xf3a091c5f10726 0x17c409183170406 0x57409f85af023e 0x48e007816f0726) (w 0x126c10181850749 0x5743e8871f0fb2 0x47c1d6813f0b62 0x3e091800f02de)) (q (w 0x1dda08fc0bf0515 0x48e007813f0b5e 0x3c1a589ad0ee9 0x1da41c98a1c830b) (w 0x1dfc3bc811d030a 0x3c0b7815d0e32 0x58c06741238246 0xff40218148830b))))))))) (q (q (q (q (q (q (q (q (w 0x1d920dfc3e9091e 0x3c09f85b10246 0x1c644f287768247 0x5bc09f85af02ba) (w 0x3c3b28123001e 0x33a007c13f0b62 0x96a067c1210bfe 0xaf41da412395fe)) (q (w 0x7d4428413f868e 0xc520b7c14502bb 0x24212dc23d0732 0xa2a17bc25b1202) (w 0xd2c4eb428b81b6 0xe9644183a3898e 0x1b221e3c1150309 0x1ae2220c0f301ea))) (q (q (w 0x57222ec0f301ea 0xa4c2ee413d827a 0x6e4015415d972e 0x196c35c402b8102) (w 0xe6c1e3809100b2 0x1ab41a586b8891b 0x2441e3848d00b2 0x8f411d802b074e)) (q (w 0x4f418983110292 0xae24e811d16fe 0x4f649486f50f79 0x1ae211ec1cd0a45) (w 0x12363e6834b15da 0x18617b8061005d 0xbde24686ad0012 0x12363b1834b0efd)))) (q (q (q (w 0xf1c24e811d05ed 0x1c4403086b885ef 0x127408e82f70cb6 0xd343c14061878e) (w 0x1dfa17bc8dd0f7a 0xbdc32d83b50b8e 0x1840428a9f06be 0x26aa030c49d023a)) (q (w 0x299c2f689210d0e 0x1c3c42b87f30ab2 0x196c3de877f1056 0xe8c22e448f827a) (w 0xac0a3806089c7 0x2db427186ac8057 0x1860a180f301ea 0x474030802b091d))) (q (q (w 0xabc2b5402b893a 0x16ec2de84e707c2 0x11c26389e10baa 0x1e0442087b1110e) (w 0x1efc389882f10b6 0x894145402b8056 0x18649089ab076a 0xc941da8225023d)) (q (w 0xd9c2f689211356 0x1bec3f482db0b8a 0x1b220a3c843102e 0xf1c0cb828b80ce) (w 0x572247c0850882 0x1e5459d89730a36 0x12f426582af091e 0x16e44eb816f0972))))) (q (q (q (q (w 0x1bec41b8867023a 0x123e24e8843102e 0x132c2a482af02b9 0x1b3424744e3897a) (w 0x78414c8930891f 0x25cc1da824b039a 0x123c43444e58442 0xac3d9802b0eea)) (q (w 0x51e0a38774891f 0x12f426582af1101 0x210444387f511aa 0x1c4c417885b0f02) (w 0x123c09e87b3028e 0xadc1dc402b8056 0xbc2157c60b148a 0x196c3ae40e781ce))) (q (q (w 0x21fa277cb4d091f 0x143e5e581d914aa 0x226c39e45418ea6 0x13be27785410efe) (w 0x114c15b89b51261 0x13344bc83b7035a 0x1d7c44381d9115e 0x1c4c42d87811082)) (q (w 0x275a277c7c709de 0x1d042a0c4cd069e 0xac27787bf0f7a 0x277c37f402b85f6) (w 0x2842277c0350072 0x13c453145438872 0x43406282f28ab7 0xdc44a640c59552)))) (q (q (q (w 0xfac46b80c4821b 0x21c4278855b15b2 0x8e414945998cb6 0x2e0c25e84cb0a92) (w 0x13c42ac89d7176a 0x205c37d877510ce 0x4342cc885f1086 0x1edc1a588788473)) (q (w 0x36c5c486c08b33 0x170417982f10af2 0x29c45af85e3121e 0x167e2ac83710342) (w 0x8dc1f686830cad 0x2b1412783fd046f 0x28f4162804f0146 0x1b0a2cfc5590b3e))) (q (q (w 0x2ecc1e389d70a7a 0x2140b783110286 0x17b43cc835f0fda 0x167c1dd8973076e) (w 0x4ac240811d1076 0x1c0c40f884b05f6 0x5be0b887b70ef2 0xbe416e82df144d)) (q (w 0xf1e11088ad1676 0x21e20b7c16f0939 0x5bc3ab89b909a6 0x5be43d87b70b32) (w 0x39a29ec2df1689 0x75430540e79712 0xb145224599838a 0x16662cc83bb076e)))))) (q (q (q (q (q (w 0xae015816f10c1 0xa642338b890495 0x152c2ef85ab051e 0xf843d589af0aee) (w 0x14741fe83f70092 0x16e44ff8b9709da 0x19fc2d283ed1016 0x78c32186450c8e)) (q (w 0x1fdc37587fd0902 0x14764e5880a82df 0x12740b784f5033e 0x5be40287fb101a) (w 0x269c5628237049d 0x5bc03980a1009e 0xbec24e87fb0902 0x201a0b7c12b100a))) (q (q (w 0x5bc40584c712e2 0x1e9c40287fb02e2 0x202a0b7c02b0ed2 0x5bc4004237898e) (w 0xac3d387c70056 0x203432d880a82df 0x5be015880502de 0xbc4112821d0c4d)) (q (w 0x167e2d4846b05e6 0xae015816f1001 0x2d620b7c0f50d59 0x16fc02345c78992) (w 0x1d4a341c33b0bff 0x123e1db81d9091e 0x2b62343c34f00dd 0x281404846b189e2)))) (q (q (q (w 0x122a37cc01102c6 0xed2396c0350072 0x66c51e83670142 0xb6c19c85ed1506) (w 0x26c51e473b8b8a 0x15641b882510f1b 0xaf409f822112e6 0x7ac0c6413f868e)) (q (w 0x2cec58e89728f93 0x206c2788484906b 0x31241cc3d907b6 0x148a062cb230c62) (w 0x21464e5883b8762 0x214e3a98bcb10cd 0xed41db82c51479 0x21660518a3e858b))) (q (q (w 0x2e5c291852114e2 0x226e133855c90d7 0x214632d84c710a1 0x1ab228dc51b076d) (w 0x22be22e80f50746 0x1d7246bc1eb1365 0x21c247bc7410746 0xed2493c7b50746)) (q (w 0x171419285ed023e 0x9419c82db06ce 0x3d407986c2823f 0x214627888508bdb) (w 0x2ac24a9c34712e5 0x1841db496989da 0x196a030c33905b6 0x2f4a4b7c80b0dea))))) (q (q (q (q (w 0x196a4b9c79f05ee 0x285a4bcc7bd05ee 0x254c12489858382 0x942124c2bd0442) (w 0xaf41108953130a 0x2616052852492a7 0x16620a3c49f028d 0x14f4073449f8ab2)) (q (w 0x127e1a4849f01cf 0xd2c4eb84b91099 0x57c3e4453d8e0a 0x19c1df80910b33) (w 0x1c443e4c6b90e0b 0x96c17b834b010a 0x1e7c04287c8909b 0x65a3e4c25b0e22))) (q (q (w 0x1b24463806703d6 0x12e43ca8085138e 0x9243e483a313ae 0x474067825b109a) (w 0x249c42f49898056 0x2438249279312 0x96c17b80850d5a 0x96c02387b284b7)) (q (w 0x47406787bd0b72 0x96e01589270f6a 0x1d4a124c3470491 0x96e12d870591ee) (w 0x167c2a480c5090d 0x2ed45c1810d018b 0x3145c149278b72 0x1e442dc83a3176a)))) (q (q (q (w 0x20e4278872d0f3e 0x3ec51640c58902 0x4340628249115a 0x13c417d812b05ee) (w 0x9260c2884c818b 0x9c41d181850f91 0x2e0c27189d68f23 0x210c43385b9176a)) (q (w 0x4ac12482390f22 0x20e4278872d05f6 0x1b342cf42398902 0x8e407d8ad9090e) (w 0x20e4278872d018a 0x1eca062c12b0902 0xac06287bd10a2 0x249c3ae40c584b6))) (q (q (w 0x1d043a788f70f8e 0x13c43968839018a 0xbec095825b0902 0x8e61a4850e818b) (w 0x8e611c85410f79 0x20d43ca40c5818a 0x17141b380608493 0x51e0a387b280c3)) (q (w 0x47e4d5811f1241 0x20ac38780610f79 0x51c32d87f310ae 0x3160628061827a) (w 0x1d8c3bf83a30ee9 0x19e2062c0c5028f 0x25ca12dc46311e2 0x3441d188af010a))))))) (q (q (q (q (q (q (w 0x12f412444e381e6 0x2142ac810d0856 0x1104366891d13ae 0x1bec40b884310ce) (w 0x2144bc424989c6 0x3cc12487b30d5a 0x8e611c870501ea 0x1860a380c500c2)) (q (w 0x1843dd83a510c9 0x13c4193880280c3 0x2f2c263886b09d2 0xac095880b0b72) (w 0x1843d386eb0ffa 0x121a030c0611002 0x17b429e40c58352 0x1cec3cc87ed010a))) (q (q (w 0x12fc2678757078e 0x212c09589d700de 0x9261a58703103e 0x2182193c0d105f1) (w 0x1de43db88790492 0x53a030c061100a 0x3d4357414f8076 0x20fc1d188368493)) (q (w 0x33e07980ce874b 0x52a1e3c4c7110d 0x26ac1d380d103d6 0x21454f87f5055a) (w 0x20343d089eb0d36 0xc9c4a941eb823a 0x1fd2156c3470442 0x16444388d50ffe)))) (q (q (q (w 0x25ac54f43278e2a 0xc9c34d805b010a 0xab43d083c703d6 0x33c08e880d0f02) (w 0x99428b40cf90f6 0x8ec10c854504ba 0x7044b8888083d7 0x7ac34d81150296)) (q (w 0xf1c4bb80d113d6 0x250c27242198f42 0xf7c10c82bd068e 0x216c38982fb1082) (w 0x8664398b4d0ebe 0x59212ec7150ffd 0xce449081659506 0x16437c869a84cb))) (q (q (w 0x974041808103ea 0x34406d82650fea 0x114c12d847909e6 0x1d7c3d083c703d6) (w 0x1c4c4068463169a 0xf7c472882f10b6 0x10c439880d1082 0x2d343af80cf0432)) (q (w 0x203443d87810056 0x21a403087bf00c2 0x196c3ec402b80c2 0x42459a40618f9e) (w 0x1272041c303060a 0x2844c240cf8902 0x866015831883d7 0x2a9a12dc0a31479))))) (q (q (q (q (w 0x108423b425d857a 0xab61d187d884cb 0x18b407743278f46 0x6fc4e743a78c0e) (w 0x2a8422889750382 0x1bd4116823910fe 0xe8c1d28b210756 0x16e457e8ad6837f)) (q (w 0x13b427a87b9074b 0x131c4e585df08a6 0x1ea43d687bd0b72 0x8640df83c78dbe) (w 0x6fe0158327093a 0x2c8210cc34b1641 0x6fc3e787b30d9a 0x269c51f41bf8056))) (q (q (w 0x286c2a2852707d2 0x177c50585490ade 0x16e426389ff1396 0x1ff40b887fb1016) (w 0x1c9c40086eb0fee 0x1e9c1d58233045a 0xac09581bf0f86 0x45e08b8184837f)) (q (w 0xac1b682ad0f9d 0xac0df836d0f46 0x65412f81b0855b 0x19c1438289032e) (w 0x21437681170d5e 0x138e07a890c8363 0x196c3e680850362 0x200424e880b0172)))) (q (q (q (w 0x216429044e59012 0x13943ee450f8a46 0x1e9c01587c306ee 0x1a420dfc2ad037e) (w 0x1da2156c0f501e6 0x1eda0dfc1bf028e 0x1de41b688790432 0x1396402802b0fa6)) (q (w 0xdc18041bf837e 0xe943ac453d806a 0x13b427a874d08a6 0x16e426389cb0bbe) (w 0x1d243a9875d06da 0x21fa229c7430da6 0x7642478aa1069e 0x1f641a7806083b3))) (q (q (w 0xac22981d906da 0x7345e641d9837e 0x1dd45a6876288a7 0x7660df81d90e7a) (w 0x264c23c84671711 0x2f2c3d3448f81d6 0x7643a385419016 0x1a1c43c41d9837e)) (q (w 0x20140df875710c2 0x3cc08b41bf83b2 0xac19387ce822f 0xc9e550887e83b3) (w 0x3ec11c814d0382 0xe8c59088910dea 0x8e61b683c706da 0x8e43d9821910cd)))))) (q (q (q (q (q (w 0xac0df831906da 0xb320a3c14703b2 0x29403e8a850cbe 0x86631b830283b3) (w 0x92211cc28d0522 0x2e43e681b1010a 0x1e9c405865b12de 0x13a4278880313e6)) (q (w 0x2024400851d0363 0x6c428742498e8e 0x1bac3fe812b046e 0xdfc3a388091002) (w 0x1f0c0df824906fa 0x5fa0d8c1470056 0x75c0ad85270132 0x11e431c860b08ce))) (q (q (w 0x26626480eb091e 0x51e0a385410361 0x5e0b186fd002d 0x268a0b6c1b902d9) (w 0x119c08741b181b6 0x28dc2ef41b988c6 0x146c49641bf95ae 0x8de2dc836d13ae)) (q (w 0xa4c363844f1161 0xcda124c9250af2 0x28aa0b6c33102da 0x1c9a166c82b0b72) (w 0x13c45aa43c793a2 0x51e0a384e4889f 0x178a272c3471159 0x149a287c43d0876)))) (q (q (q (w 0x7841dc851b814a 0x149c14881d88a3b 0x13d411e41d98772 0x15062d083c6847b) (w 0xeac050828d0815 0x2cd2205c3b5076e 0x146c4c0459f809e 0x1a2c58f83690766)) (q (w 0x16ec2de84290816 0x27844c185d501da 0x2f6c4db8b5b008e 0x20bc38987b105b2) (w 0x203444384c710b6 0x1f6c43d88690f7e 0x102a015c1470056 0x51e0128727017a))) (q (q (w 0x1782205c21d125d 0x18b62e184ed1076 0xf5c40b895b0e49 0x2e244fa463787b6) (w 0x156c5254639974a 0xf941fa83f30a4a 0x18144e1862f0cea 0xb7416f895b0046)) (q (w 0x1eac178455b8b52 0x2f441b6855a8cbf 0x77c4d288a7144a 0x18bc53b81368d0f) (w 0x2914302809d03d6 0x2c5c16e82df01c2 0xdb40ef82f105f2 0x7660ec85de813b))))) (q (q (q (q (w 0x156a348c2df17b5 0x23444fa82f5098a 0x3940ef813912c6 0x2eac123848c8ab7) (w 0x91e07281df0272 0x12c028821d0c9d 0x1234010c02101ca 0x156c123837106de)) (q (w 0xd2c415870f10ae 0x21e40ef80e50272 0x91e01588df0696 0x26da1d1c3a30e71) (w 0x20ac3878687098a 0xe8e1d1816b01ca 0x8a42ef8b0d1489 0x25b43248b3b0a92))) (q (q (w 0x2ed401487ab1386 0x12fc26782f912b6 0x2bac2d482dd05be 0x21e407282f30b72) (w 0x1ccc425881f0e06 0x91e01582470746 0x22d412f8901118d 0x27413b87950502)) (q (w 0x1fa408688a7176a 0x214c08f80610566 0x219c0ef82370776 0x205c42186cd10ca) (w 0x91c39788610df6 0x113429340618056 0x12fc563409d898a 0x2cec086c9d305e6)))) (q (q (q (w 0x8de110856a823f 0x1fea123cb3d026d 0x92429381dd04c2 0x177c27a85750ae2) (w 0x1ff423c85a10bc2 0x39452c86eb0fee 0x13d40cf8b2e8747 0x202c07281128ab7)) (q (w 0x193e01588050e46 0x202c40384c70745 0x27041478a928747 0x156c4b680291182) (w 0x2e8c5d0847f025a 0x1ff44ff855f0aca 0x131c2dc86eb0fee 0x193c1d1880b01ca))) (q (q (w 0xac39188051002 0x186030880700c2 0x2672096c3730445 0x8f40ec43a38d32) (w 0x156e2af892483b3 0x13b421d824503b1 0x38c55241d98bc2 0xadc21289fc8c9f)) (q (w 0x147412285270a92 0x17844ee85df1482 0x147626385b903be 0x1b7c1b7855b1781) (w 0x14740ec455b8f52 0x8f431685270ab6 0x16e44eb89dd069a 0x1c740ef86df098e)))))))) (q (q (q (q (q (q (w 0xeb42eb802b00c2 0x766014847e8057 0xeb4030802b0f79 0x1843db402b8bae) (w 0xae01585d7075a 0x56a030c1db1301 0x22e20adc4ad08ce 0xd345bc423d869e)) (q (w 0x5be079816e895b 0xb12086cadb0219 0xb162ac83b70342 0x5a28ec19d028d) (w 0x25ea2adc4dd09be 0x24ea316c04b00a2 0x1a1e5868a251582 0x289234cc0290f55))) (q (q (w 0x2e4c00c46cd9092 0x1cee028824e8e0b 0x1d3e0198037049d 0x64403381630d59) (w 0x64a3c8c085032e 0x19c00d47c983fa 0x1f4e0c8819702c6 0x1f6e1d58b870e4d)) (q (w 0x2bba401cac514d5 0x156436688358392 0x20d421f46cd876e 0x289241dc7ab15f2) (w 0x724030484185b2 0x212626e8ae080c3 0x287a426c4df1331 0x21464ee85970972)))) (q (q (q (w 0x1e423c6c0330f19 0x5bc5c9884d909a 0x1d040428a0703f2 0xd9c38e87a50f06) (w 0x12b42dc823d06be 0x137c44d899890a7 0x2140b7879109ba 0x1c743d287830e82)) (q (w 0xee42b7833b0382 0x12b442985df076a 0x16e401582c7047a 0x3443c848538ec6) (w 0x2b4400082e9153a 0x2c340e084b9097e 0x4ac52a89d715b6 0x16e457e84ad17ca))) (q (q (w 0xe92174c37106de 0x2bd4122847708ca 0x165c2ca89c10b9a 0x12c028862d055e) (w 0xabe2dc8afd058e 0x93c1288ac50ca1 0xec4557864f055e 0xdb41b7837105d2)) (q (w 0x2caa157c4ad058e 0xe9453c8131158a 0x76c0e482c700c2 0x1734122874f0aea) (w 0xed40e084e910a2 0xabc55085df0bc2 0x146416387bb14d2 0x175c1d685f50056))))) (q (q (q (q (w 0xabe3b188530b72 0x1f4a162c2c50bc1 0xabc3dc42e9810a 0x137c4ae42af8f7a) (w 0xffc40743a58e0a 0x200c329868b07ae 0x12fc127803704b6 0xeec11e89d70f1a)) (q (w 0x2474534855f0aca 0xd2c2dc802b0a32 0xb1c1b8836f06da 0x2c3425f8ad0895b) (w 0x29a42af856515d6 0x16e425680e5123a 0x12b61b8836f0696 0x297403682ad032d))) (q (q (w 0x12e40428a071726 0x8f44eb81c10e7a 0x17442b387610776 0x1d9c1af834b0b72) (w 0x8f6256871906ce 0x17441e084bf13ad 0xdc41a5823d0b72 0x12b43b8876b0dae)) (q (w 0x434491893a847b 0xbcc57585a9099e 0x1dac3b8823d01ca 0x8f61a584ad0dae) (w 0xed41db8a7114e5 0x16e44eb8afd097e 0x1b5c3b587710696 0x6a11ec23d16c2)))) (q (q (q (w 0x21417480f501e6 0x4fc4eb879b0972 0x1d6442787070696 0x146439a81f90e6a) (w 0x1c1c24f87590056 0x8f442788230ef6 0xd9c3f78687055e 0x213c383877b0696)) (q (w 0xab6157823d1046 0x16e401585190589 0x1dec383849f0696 0xabc11e8823109e) (w 0x208c15686cd055a 0x8f43bd8707109e 0xe9211ec2af0696 0x1e7c0428a0708ba))) (q (q (w 0x146439c813f03f2 0xd7c3ae88570e1e 0x1eac01082f4827f 0xec4522864f134a) (w 0x4fc0728687155a 0x20ac24f836f06e2 0x150209fc70f10ae 0x1ffc43887d90936)) (q (w 0x24c1778abd08c6 0x15d43c68a3d04a2 0x177c2f08a710ae2 0x127c3ae87110a32) (w 0xee438788571056 0x4fc5af88dd058e 0x1ce40158adf0fe6 0xb162d083a2855b)))))) (q (q (q (q (q (w 0x79411788a30c85 0x126c524422f8f1a 0x6840ce891710e2 0x246c3ed87d9045e) (w 0xbbc12582510086 0x170c16280ed01b6 0x70428c82ad0b82 0x1ce422e82c70772)) (q (w 0x4fc5af88dd010a 0x1d7456f87f30056 0x1c3c42b882b093e 0x15d4344422f8efe) (w 0xb12156c5df0bc2 0xab4162c5c10b86 0x8bc07281c903b6 0x2b7c3f9813f0772))) (q (q (w 0x215c43f82c7093e 0x8f43bf870f1056 0xae0158519055e 0xa2209fc2dd1075) (w 0x277c27e422f908a 0x227c28e8b5a847b 0x11ea156c891076e 0x24ec2d4813f0052)) (q (w 0xeea09fc0e505e6 0xb2e16582af83aa 0x16442ca842508b1 0x1b5c163824e86cf) (w 0xbca1d1c033006e 0xa9c10b43a585be 0x4f61d6813c842f 0x1c9a1d5c00f0755)))) (q (q (q (w 0xc5c50143b9801e 0x12b61a788b288b3 0x1ba28ec0390a85 0x10dc12d406f86aa) (w 0x92621e824884b7 0x20a162c5b90589 0x91424740838b6e 0xf1e00783c6887b)) (q (w 0x6fa010c0330041 0x3b45dd40338a1e 0x47e1a9811e837f 0x12ba0a3c2ef028d) (w 0x243c182448f88ca 0x8620d1c1a70346 0x227a0d3c5750466 0xc1210cc0eb0692))) (q (q (w 0x143e0ce8a710b46 0x1eea2a0c25b0b2d 0xae015800f0b5a 0x1512090c1210309) (w 0x1714559418587be 0x47439c45438fbe 0x10ac12c45f590e2 0x167e024859e84b3)) (q (w 0x1df2316c02b10c9 0x11a4243464f926a 0x17144e8853e88d3 0x2e240698ad28ca3) (w 0x1f22343c34b171e 0xf8c08f468980da 0x1eea08fc0e51226 0x12944a346cd8696))))) (q (q (q (q (w 0x1c9e48e89d70856 0x18123a7c2e11319 0x13c4517479185ba 0xba407a801a8f93) (w 0x231c22089c68fa7 0x1f6e48088fb0906 0x1ad600880090d69 0x1ef241dc4bf1625)) (q (w 0x2143e948458692 0x1eac10f89368fa7 0x89c17c48519146 0x214442cc0ed10a7) (w 0x21161a7884490d7 0x2442439c067050d 0x215a12ac2e704aa 0x24ea173ca690b72))) (q (q (w 0x43b346998d32 0x8fe267823e9123 0x123e2de84bf091d 0x166e2cd8213060d) (w 0x1a2a44dc5690ba9 0x13fc4ef86a307b2 0xac1b5826b020a 0x226e267889a914f)) (q (w 0x22be571805106cd 0x13fc2cd85bd0b55 0x260435388a306e6 0x124a2cdc5a50c16) (w 0x1aa428388f30a5e 0x124e0fe80090082 0x14be27485f90bd5 0x23022fcc5af14c5)))) (q (q (w 0x95c56d8a731616 0x14bc59846a9847e 0x10e453188469167 0x1f5c42087ba916b) (w 0x1aa43dc48dd8d9a 0x21043d786df0f52 0x1f52472c36906d6 0x24ec2f28029021a)) (w 0x1b8c07289d3099e 0x23943d187cb0f8a 0x97c16b828891cb 0x479c067050e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8117405149934025383977),(3,14942159955973048942596),(5,120409074008211),(6,89620399431826),(7,974901),(11,8043699253277296402579),(12,128657491853436),(13,89070240825456),(16,1724197950976484900374946167070729),(21,8523522113),(22,7969822190145161576581),(25,172883050800909704340255580229150282219526),(35,563017030140862524),(38,436889300727177233),(41,9740061028098951421956),(42,9740205143287027277828),(43,193140408490553001469529890820),(45,9664798852),(46,572025878327287853),(48,118477608307068424572575750),(55,572025877857476637),(60,572010484828954679),(62,14942214005766452543494),(65,14456936645536870513363243336462368772),(66,102815948365981),(70,563012080996155421),(71,122106009318114567425245218),(72,95668115996806),(76,1081708657905456406800761696594807218466168838),(78,508960089911697440),(89,3570132465858263811203232050970677),(92,8154023897059201384501),(98,4353854987594686259231),(100,8117405149934025408553),(102,4686035998007800537113),(103,15034163287),(115,119988322837214792702468102),(126,328785314866995220),(128,4501537039771236974642),(134,170159960530107651596938388489811211108356),(135,10256777031044749778962),(136,10256777044239291965458),(137,4612122914324044087316),(139,968376734759198867),(143,170155308090140584498970025965399671250950),(144,7932942225441276723347),(145,1360493835177742709519972781489244339184042007),(146,8191327264456268013720),(147,963857191877664914),(148,117659959255191),(150,534943488494844467983945707837240998150148),(158,12482781245),(159,153821754477910777033869305515987261661190),(160,7010591510956178702456),(163,160626238498441842470970558828871288004614),(167,7969822186296669536391),(173,10404346509174138716187),(174,2576168112700792003365691481227330),(176,7121267459704650645638),(178,869818908088755986695852326682947284335984646),(181,4612122914324849532953),(182,981887534513750162),(183,729669461565677620),(189,382851052397142045),(193,1825580282690812405835944039596036),(194,15973662886),(195,1148520721598955670),(196,837755300986986549),(197,382838957366747165),(199,633893310382813286000055492757),(205,4501298320950218342431),(209,4686004453566807531547),(211,38387748713306718195802153),(216,50583239565331),(220,10256772556582583205911),(223,118780356360881986638880774),(236,414377897445457925),(244,531457195313979417),(245,53332622581777),(248,869290396399902854),(254,1013405584475791494),(266,5172559208139587146058554894655638),(267,12215214247),(268,382841706145816605),(269,247724370804678691),(273,19607695129203419520865495694713159684),(277,563017031214399533),(279,6899906539067815469190),(282,1324083581899038754),(283,18611402986106112290205841887171256357),(284,4686004453566807679023),(286,7099135544145080955622219556569110),(287,563012081533165628),(290,6174711875),(291,3579091706258489786385),(292,2251609938613435822092305500979206),(297,20771479586610583325899817770574577670),(298,4685752250888431706147),(299,68725584339004),(300,11145165501861450561997375168633081474261948006418),(301,237708969987889299084955287558),(302,562985691710332969),(304,144295842330118957532808900163662967341062),(306,414377900465856589),(309,423386199433338905),(311,140202632265839),(313,144294678971646624732074235431289633161220),(321,32040186972370535933067268),(322,77680605213742721137860748),(325,6383303118964600709204),(329,33854018603825024037568558),(330,563012082338471996),(336,572024230268117079),(338,1076457628526428294),(341,131403183644834),(342,21103887950557366182356912871427186694),(343,292766964349378577),(344,837738258221465653),(354,314473947989597450677443067924),(357,508942496047538193),(358,69826907758642),(359,122105640140007374858846224),(371,8523792463),(372,66497819940298878983766128),(379,11543257149),(384,34088551759894),(388,88515048620080),(400,531457195314110505),(403,558482092082929696),(406,58337570702943275355152518),(407,562996686356914205),(430,168791021421975964283332836248957296361476),(435,101553938307238249435103248),(441,14499438109751106387972),(448,172883715516376600335676513985399561199622),(453,869299743993495686),(456,77378373727311667429376134),(465,7583834119),(466,32988905766931),(467,1338767789881998520019520950681604),(468,628931575443813191203677364382),(469,34088551882790),(476,34088551882774),(479,7969700589106730508421),(480,20771479616322655426023469252228661254),(481,563000536660934676),(483,65289926931165897587875893),(484,104466155282579),(494,222108463161378),(495,1753287),(498,1459208065542299652),(499,1459212463857246212),(501,21878079559),(502,21878194247),(503,1144037465621446814),(516,14942340130748496445506),(517,1724210330679367463498384385695748),(518,923326993851793540),(519,15034196124),(521,360328106927726609),(522,4612122914324513988633),(523,986377388634980484),(524,1744450650320982405170890815881220),(526,128657491853447),(536,995408229403304106),(538,508960090381066257),(542,119989282180496616283414534),(543,508942496047562769),(544,729669461565677652),(545,508967234253758473),(546,508942496181952557),(551,4685981954812607651913),(553,123616244075262640916799494),(556,968380035307593881),(557,12396716465226405969936),(558,729669461565677692),(560,14027423888),(564,531476439183843350),(574,172883715414947215111058485853499808677894),(577,104466155413667),(582,4362575912),(583,563001636575420442),(585,42373706378274824253722224752373940310),(591,314460346467232055938534055942),(598,563015380873256989),(609,68725584134173),(618,292766965087789104),(625,7084279393766033498176),(626,292763116193030185),(627,563000534513328169),(631,117655663714311),(638,12913153249393756520478),(639,12913288357932669026334),(640,12913288357382577635358),(647,4686004453566807547935),(648,1008928926708973726),(649,1144037465621479582),(650,1144036915530088606),(651,139654017663150),(653,436899744678412305),(654,324298208920715280),(662,4501537032622934736915),(663,1148541063168245855),(670,4161200135),(671,69822948237334),(672,18777536178398127435049539423862718470),(673,837769594772832323),(683,869295343665283206),(684,571992890830872617),(685,8302030231502895423635),(693,277331515939624790701357154348),(697,4501537032622934777875),(700,1648379043718709294),(701,1648386740300103726),(703,572025879401341013),(704,508966138701799465),(706,563012080190840877),(713,77077212210547395784212528),(716,6899798442230055862412),(717,6328084885347060144580493543676349027447687374497727993921540),(719,1582208708279871308746537518120969),(722,14794640053176776130566),(723,54429986775078),(739,436896998315434013),(753,69826371108926),(754,382843355748802580),(758,8264871014483444801632),(762,824241753258901528),(763,129204227457187),(764,544987237797503046),(765,163421384845592134983488684036),(766,14352044320389790793794),(767,563003285440004155),(768,774687862700204076),(769,1582191373794443236556237485244420),(770,14499438098204019703812),(771,14794586003383372529668),(772,14794766178158820032578),(773,14610172612439680614406),(774,15089733908562725355524),(775,6494033130150591439003),(777,2555863408085367002833756348465158),(778,3252489),(779,3350793),(781,14351918195407746891782),(782,216061149208610),(783,247724370536202275),(784,224307486416930),(785,218260172464162),(786,3187039),(787,1703885825068828578298268649308164),(788,3219733),(789,3252501),(790,8523808833),(792,3252503),(794,3350807),(795,10201096245),(796,982952199622686833986762907654),(798,3350811),(803,3350817),(805,3252517),(807,65975060250684),(808,65289926931163698564653111),(810,3252519),(812,3350823),(813,572025878663045180),(814,3219773),(815,119988322837214792366735364),(817,3219781),(820,508967237542551600),(821,3350845),(825,53332622811168),(827,3219805),(828,50583374045252),(831,3252551),(832,3285319),(833,563003285440045115),(835,982962172559717876276863901702),(836,557139516162448719983586525318),(837,14499618272979467206722),(838,2150173130585465956269840052797468),(839,774708206148550700),(840,46733271146515),(844,8052327083312797301768992659283974),(845,1144003375592931454),(848,729668911339962396),(852,170159960530107648574586945961243235786758),(854,89070240825396),(855,864780198695960640),(856,4686017983609291055126),(857,89070240825464),(858,89070643503128),(860,89070240825468),(861,1148541614467588286),(862,4686022498755333808183),(865,1008895386771816544),(866,2555858464787801225028059822866436),(868,89070240825428),(869,65893984305373307922112576),(870,68727530332221),(874,128657491853396),(884,32439150026777),(888,8043699253277296517204),(890,105565599014965),(892,463042169349179571497212215443),(894,129205167038618),(898,8633995065286209020028),(915,314474553042920171286896803889),(918,64877494984711),(925,328789163828887577),(933,995342252396421145),(935,391847256401567769),(936,102260219027509),(950,58337570675921678262050950),(953,238718271061565460),(966,237708063293524588113074257929),(968,118779396986073865080848388),(969,562979093835259945),(981,14647012061241271173124),(984,1144019866924589109),(995,105563585749045),(996,4685909891718998056985),(998,105564659490869),(1000,117659958976631),(1001,544750140950928416635347943536),(1005,544751048161905553258887454804),(1008,1144008871808311349),(1011,864791188107345973),(1020,69822948237350),(1023,6899906537417474179206),(1025,10846928736112460767240),(1032,97318457409695),(1033,842261651340263558),(1034,387348603703902224),(1036,247722721268752392),(1038,508966136889843753),(1040,414377899861377029),(1042,216197523877076997),(1044,128657491853432),(1046,1926992330709070757955680296026116),(1048,14757827656764711682078),(1050,119686534126683053747281926),(1052,963840147165290563),(1053,68725584339012),(1056,382838957366747161),(1058,4362575901),(1060,1013431976647418013),(1062,4746640986165526330818925803241524),(1064,982962172559663828681745285124),(1065,270245117720428549),(1066,628931877675074408737221099578),(1068,382838957232463877),(1070,1148522920890466438),(1077,8052426123351643410649500885336070),(1081,95119165595781),(1092,869299743725060230),(1093,423386197889835030),(1094,163423802844805316831514509316),(1095,1058434982672908420),(1096,8117405149934025383994),(1097,10967185769380489306516867143272808452),(1098,122602056810528),(1099,128654404575399),(1100,4169401049959085973529),(1101,562996687833366573),(1102,2150158270771006118228631549427716),(1103,32989040254996),(1104,32989308690468),(1105,14647012050793696116740),(1106,869292046472691846),(1107,1315888262389442824969694361461007885690920985),(1108,68723436593172),(1109,869290396399935622),(1110,270245118056177705),(1111,2059768301640464102159488793796719804383827439541226176518),(1112,15089787958356128956422),(1113,5172569104104225475723199341142041),(1114,963835197752254543),(1115,104466155298973),(1116,563017029335351325),(1117,32040187080481120138575906),(1118,292766964349378585),(1119,4462526301071738020549619563847730),(1120,2150158270771006118235229424582662),(1121,4686022498754260066359),(1122,837758600931737658),(1123,95668115996756),(1124,436895897662758932),(1125,47834460618772),(1126,68010047216041584393093256),(1127,963872580610531381),(1128,30240126828564),(1129,563003285440004116),(1130,68725651234869),(1131,783714856385847430),(1132,562985691106394132),(1133,866596112242180292797012377630),(1134,6715177858760100552729),(1135,864774695432921112),(1136,869297544769233046),(1137,563003285440167968),(1138,55010736861325761519779865),(1139,1148520721666203798),(1140,572024229395619902),(1141,2576059158259343650326785458044932),(1142,68010047053911997807755400),(1143,12550619199),(1144,292183169190877664491053064261),(1145,7084391992553079177349),(1146,140203504746662),(1148,68725181423645),(1149,102816619552941),(1150,4501298320950218383386),(1151,7010605016258240872572),(1152,102816619421853),(1153,4169292952571235082265),(1154,1512804170622910521365),(1155,68725651243059),(1156,1053962173263740972),(1157,725165861937872960),(1159,69825297104947),(1160,4685752250888431747114),(1162,40136872591377),(1163,531476438915391510),(1164,2150098839976533167854894152990724),(1166,69827377856572),(1167,2251510887994791519974630409420804),(1168,35738087759908),(1172,102262970523709),(1173,4612100396326377136157),(1175,25692736069540179337207812),(1176,2555776747748960717202868393869318),(1177,10773146265066383122436),(1179,562979093835259940),(1180,106115422937242),(1181,382838957232390169),(1182,64874877435911),(1183,968375087236694169),(1184,508960089106333704),(1185,32439150157865),(1186,15973269575),(1188,328785314464317460),(1189,539807145985702535554175017108),(1190,436884902144081951),(1191,112711754424477),(1192,144294679113638350865364395617479913684996),(1194,382835108740366361),(1195,562996686222671901),(1196,32439150026772),(1197,382851052867067929),(1199,328785314934104084),(1200,3579051196402905620505),(1202,68726724976693),(1203,3579096243393221804052),(1204,572010485097603104),(1206,14610298737421724516418),(1208,508960090381426720),(1210,4169459609948582846505),(1211,50583374045204),(1214,2576128491667288936085706539925510),(1215,1004422576154566802),(1216,14462598659850004201478),(1217,436884902009823263),(1219,436899746758762521),(1222,391847256133091353),(1223,91812442480648),(1224,68725181472797),(1225,414377898519330836),(1226,508960089106317320),(1227,4169401049958951755801),(1228,128657491853364),(1229,562980193548214308),(1230,67626139820052),(1231,91818415226921),(1232,563003285440184340),(1234,382835107532316680),(1235,436889300727308305),(1236,531454996156563478),(1237,35738087759892),(1238,563015380873420860),(1239,15053020595190753755202),(1240,17248551009),(1242,68725986779165),(1243,414377898989232148),(1245,247711724743057416),(1246,391843405828882440),(1247,382836206641291283),(1248,3252549),(1249,14351864145614343290884),(1250,328789163828871193),(1251,8117346601489669456017),(1252,508942496047751215),(1253,572025880072405054),(1254,531478088451285062),(1257,563000534983155732),(1258,837765198806908986),(1259,69827377725500),(1261,508966138030923824),(1262,69827377856604),(1263,531472590490353686),(1264,563000536661000252),(1265,563000534983090216),(1267,563012082002788397),(1268,436871705521192977),(1269,779209057466646661),(1270,995415928669397190),(1271,121508988199065),(1272,680108421227929685),(1274,414377898519330841),(1275,1648386740300128302),(1276,61026049794084),(1279,563017030879158357),(1280,436865108451442708),(1283,129205368479917),(1284,140203706007647),(1285,53332488216599),(1286,508967237542289425),(1289,562996686222499860),(1290,172882219932017626141809767078320173989894),(1292,106114483200145),(1293,2576128492272047016320048250077190),(1294,869299193969320086),(1296,205521622862499596563317391364),(1297,104466155430061),(1298,382838957232504857),(1300,562996686222499865),(1301,67078128689202),(1304,562996686625349657),(1306,414379000178581529),(1307,2576170576490284032236265043787782),(1309,436895898602283033),(1310,1947304454500553425822304321011718),(1311,1582186419313723367543556622385158),(1313,7305658320554302554174),(1314,119688341966159519812812806),(1315,129205167038604),(1318,7969885235041178214486),(1320,1677885447),(1321,3136216737648344375321),(1322,508942496047636512),(1323,572022027821768727),(1324,53332421550100),(1325,4169401045560368373785),(1326,128657491853352),(1328,14563868769),(1330,572022031445876783),(1331,572022030372134943),(1334,1926992330709070757955680631570436),(1335,1947304459941199242945950717706246),(1336,572024230804463647),(1337,170159960631519699615196763131395841441798),(1338,572010485097603098),(1340,52232909922324),(1341,292768063391211537),(1342,292768064129540128),(1343,238717171549937672),(1344,990894183341555836),(1345,292766965087723561),(1347,5704802324),(1348,727925065295653521294035722245),(1349,105784551419031454325391380),(1350,58156300983702769641159037277811490836),(1351,508960090515644448),(1352,46734747738132),(1354,310774765319299077),(1355,34155733401252738070028296),(1357,490942942623146004),(1359,104465886896278),(1360,508942496181854240),(1361,1787970838340345860),(1363,562985691710357549),(1365,7583948848),(1366,292756517445337105),(1370,328785315336847385),(1371,6510313551),(1372,11419241684852220941214465093333099373848063688708),(1373,26391030841349),(1374,307041169819196846699693965332),(1377,283744370790965268),(1378,26391030816776),(1380,35665341036674993155678229),(1381,118479416146543790589607942),(1382,864785694038827049),(1383,100063679275060),(1384,17614096571487847502423012084151386128),(1385,119988322837214792702394374),(1386,1153027620230922289),(1387,2576145827663652890332513010057222),(1388,544987237797502998),(1389,68727060914236),(1390,184663529318678545),(1394,4353697344013394501654),(1395,3136171686807120019475),(1396,7584186447),(1397,4612100396326377136153),(1400,802212953887066343250090729492),(1401,100063477383175),(1403,508966134742261777),(1404,106179065827373837923690248959914928029700),(1405,563017031214661709),(1406,563017031214604365),(1408,4686022498755535527998),(1409,4501537023824492797987),(1410,508936997617082376),(1411,328801260268757017),(1412,436879402505281544),(1414,292766963879583761),(1415,33853834064318994309169168),(1416,4686022498755132506159),(1420,2150175607069896720337866078683142),(1421,436884902009708561),(1423,144295842289536806560234485352461299482630),(1425,980486294547367123758996799548),(1426,563003283292266521),(1427,68725987041340),(1428,973056536625205464232729034756),(1430,973046562987099060803037364230),(1431,563003286044188704),(1433,292170473846228521325665894420),(1434,1582191373794258791636246970105860),(1435,3209981194294838632456),(1436,391847256133115929),(1437,68726657876013),(1438,53332622319625),(1439,1459212463857246217),(1440,62129654865929),(1444,20936923117559486195339417478492135430),(1445,436895897126084637),(1446,436895897461628957),(1447,140754602696879),(1448,35666890761363059643064389),(1449,68726724984883),(1450,508960090515800137),(1451,563009333223923732),(1453,32989040255012),(1454,999920078253367443),(1455,508942496182009897),(1456,4612194960923569856553),(1457,105557210341405),(1458,83566440718357),(1460,562997787881611284),(1461,65288783381669163635441796),(1462,101167352012950),(1465,7951019038277249810684646955024390),(1467,4686036006804564664405),(1468,572025879736582189),(1469,94566389096507),(1470,11543224379),(1471,12349530247),(1472,1153061708312830135),(1473,572025880072536158),(1474,869297544769233062),(1476,119988322805682997972582406),(1480,8117436673481881297029),(1481,120409275457693),(1482,436871705521209361),(1483,572024230804963375),(1485,869297544165146778),(1487,163424407381511107640194809860),(1488,38387748713332559537995867),(1490,50583239335955),(1491,414377900465627161),(1494,572025878663061566),(1495,123151745294385),(1496,4362502193),(1500,684613119762669589),(1503,8154325640435674382389),(1504,1008889887804227649),(1509,572025878662783005),(1513,270245117720600596),(1515,572025878662717469),(1516,17614096554156082120614530692296097798),(1518,35899516743826827031271338063532283351786500259846),(1519,238718271061565469),(1520,10323059685930748125403900486127811574508193628164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2371750 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ec3028ac915e1 0x24c4588981091a 0x16442e68ba511e6 0xeb428385ef0ade) (w 0x743d486df0f5e 0xf2435687b90b62 0xd3c3a082f7010a 0x110a479c34b1252)) (q (w 0x3542f7859b0ade 0x2b64099813709d2 0x23cc3da8463020a 0x1b7c3d7802b15fa) (w 0x14642d8801d0f52 0x2141e486ad0f72 0x24a41a7874105ee 0x9bc2c844438696))) (q (q (w 0x10842c9426f8a0e 0x41456c88a709d2 0x172c23b826f0f6a 0x16842dd85bd0b92) (w 0x1ebc1d883af0886 0x14642d8836b06d2 0xd7c46e87a30f72 0x2cba137c8e50696)) (q (w 0xd2c13787b70a5e 0xd7c1d688e50762 0xebe12b889c84df 0x1cc1b188af0ec5) (w 0x1a5436f82fb0056 0x1ea411f8adb0d16 0x1a2c03082570f5e 0xeec12b8adb047e)))) (q (q (q (w 0x141c2f7856f1762 0x1464137835f0f6a 0x1ee43d486df0f5e 0x6a40d68ad88887) (w 0x3ec18e88e68a5f 0xd8c56c87a50b27 0x1a8c29786a909fe 0x95c56d823f0d16)) (q (w 0xeb409587b90886 0x1ebc28c826f0056 0xd8e3dd87a90dbe 0x266426f845f0865) (w 0x1ffc50380651726 0xd3c49482f70e82 0xd7c1b184438dc2 0x67c561436384de))) (q (q (w 0x3160d680c489ff 0x22d2277c48109dd 0x1cec114443b8876 0x1ec14c828f023e) (w 0x193433a838507ca 0x181400389c30cda 0x294431b85e50052 0xb7c267893b09fe)) (q (w 0xbcc4e982db05ba 0x9bc17d802b0256 0x1ee1b1834b01ca 0x1edc1af83ad1165) (w 0x4345e0411f80f6 0x133c49d85e50052 0xd2c072812b13a6 0x5ac381881f1096))))) (q (q (q (q (w 0x220203dc07b023e 0x24ec2f28029021a 0x216c38989d3099e 0x3941d687b1105e) (w 0xac03d87bf0056 0x21e2086c7bd00f7 0x11e208fc75d09be 0x76c21f416b88ca)) (q (w 0xd8e25c80c884df 0x282221fc10515b1 0x843bf459b8ade 0xbcc1d888d1134a) (w 0xdac1b4885701ca 0x1ec3ec810d05b2 0x4d41fa85948b93 0x18bc33a811107ca))) (q (q (w 0x4fc30289c3051e 0x2a4449d84ff0052 0x16a416e82df12b6 0x21fc2f782f30ade) (w 0x434072835f0a0e 0xbec41588570e1e 0x2692354c07b10e2 0xa3c27f88a79692)) (q (w 0x77c17983bb05b6 0x39401586a910f2 0x1ec42b870f021a 0x164c09946a985f6) (w 0xeb409583b10dea 0x12942c98ad8915f 0xa3c1dd81df09b2 0x1a64337869d070a)))) (q (q (q (w 0xb6c3f985e51522 0xeb409582f3136e 0xbec415870f0056 0x220c0078463018a) (w 0x1aa408680e500f6 0x4340728171115e 0xa3c45344a58b92 0xac17988bd05b6)) (q (w 0x74403d88570e1e 0x3940078463018a 0x12943e3875d0d52 0x4341d685c905f6) (w 0xac03d888700f6 0x8fc12b8a7280f7 0x2cec15a8b0e818b 0x43612b82c11136))) (q (q (w 0x193a252c07b076d 0x72406244d980f6 0x1822c9c3b7076a 0x7240ed81df17ba) (w 0xedc1da82e3051a 0x1ec56c898d0602 0x3143dc45c9820a 0x14f442087af0f52)) (q (w 0xaec09f464f80f6 0x1f1437187cb0faa 0x1ec1da864f0f46 0x193e03d83b70392) (w 0x1a6608889490451 0x1ea43dc807b0b25 0x4fa2c9c7af0dbe 0xed415d83b70392)))))) (q (q (q (q (q (w 0x1c3c03d887f027f 0x1f0215dc82b10ae 0x21b234ec2d905b6 0x1292354c7d51672) (w 0x37c5b4484183a2 0x193434c83e4914f 0x181c003867b0c66 0x179431b80290c1a)) (q (w 0x76c086893b14a2 0xb7416f84cf0392 0x28941da8aeb094a 0x193c17d859301ca) (w 0x1936240807b0256 0x193632682bb0f79 0x20ac3ec88410b91 0x193c3da870f10ae))) (q (q (w 0x21c22e4c4d90c9a 0x1aa2327c64d0c9e 0x13bc3e287cb027e 0x1f442e4864f1672) (w 0x136626c864d00f6 0x21b22c9c5930f79 0x1bfc423881b027e 0x4fe2c9864d00f6)) (q (w 0x1c243ac822f0fdd 0x10ec31b80c50f36 0xacc0e481db021a 0x21041da84a505b6) (w 0x1ec09582bb144a 0x3c09f84ef001e 0x3162c9864d09b2 0xf2400b839f0d11)))) (q (q (q (w 0x312086c1630ab6 0x24209fc8830d9a 0x2ac0c841c9916e 0x1604030422f832a) (w 0x17344d787b91542 0x11e4548860d097e 0x288409682e505c6 0x1e8c2d88aad0446)) (q (w 0x1ebc36f80c500f6 0xe7422140618f52 0x740688060825b 0x99c0fe884c803b) (w 0x1232030c6e104be 0x77e3db81df14fa 0x7f626f84dd0839 0xa1a15dc5031091))) (q (q (w 0x1234033801d00c2 0x4b415d810d0d5a 0x31417b80850dc2 0x1ec0ef813f0f7a) (w 0x29ec111401d818a 0x894468406180f6 0x3940078061021b 0x215c1d687e705b2)) (q (w 0x314246834b1056 0x252441f4061803a 0x39403088e701f6 0xc74062848d0696) (w 0x4f400e83ad0256 0xc9c3bf401d818a 0x3141a7874080c3 0x1d740e88060825b))))) (q (q (q (q (w 0x743e3807b025a 0x1efa00ec0c5075a 0x7406283ad0f62 0x8242fd401d8056) (w 0x1ee211868c80c3 0x3164b685bd1645 0x2a9a096c10510e1 0x204a09ec369056a)) (q (w 0x3042d5413f845e 0x77e0d583b883a3 0x28da0a7c03d029d 0xad62ee85e3051e) (w 0x121c242810b0a39 0xc8c14b85de864f 0x97c5cd437986f2 0x71453944239156))) (q (q (w 0x110e26183b5076e 0x2cec2ea84cb12d9 0x13661c48a22894b 0x1cba277c19f0f19) (w 0x13c4245455b8056 0x24742c487268b27 0x16b44e585df076a 0x17522e4c5b90c5a)) (q (w 0x23022fdc56706ae 0xc1a326c2c90572 0x19741ac464f8482 0x1a3607188208d13) (w 0xfac0258b2d0cf9 0x8c411981ad0a3a 0x12241358307131a 0x2282244c10508c6)))) (q (q (q (w 0x92a34cc7dd0dea 0x171435e46a98442 0x1bfe164824e8d7b 0x16bc3da4727809e) (w 0xd2c38845af801e 0x206e37687d18dc2 0x2344608a73055d 0x110a157cadb0986)) (q (w 0x272404682af06d6 0x2f4104891e8887 0x14fc3fc89110bbe 0x20861bc802506ee) (w 0x155410580bf1231 0x9448883250bbe 0x6a4087437986f2 0x2daa2aac3070606))) (q (q (w 0xb242d24841805a 0x12d44bf48478572 0x50c09d84969093 0x213602889a48277) (w 0x2cec44d825712d9 0x1b2c43986ae90db 0x17fa365c085002e 0x21ce3ee880b0dea)) (q (w 0x64403381630d5d 0x138c450c085032e 0x22be3e684e3810a 0x22ce2b38b53126d) (w 0x1a6427187890f9a 0x242c4058bbf100e 0x22bc37a46998a32 0xebe34883ae915f))))))) (q (q (q (q (q (q (w 0x17442b2855f1002 0x138c3ee85bf100e 0x884112821d0f12 0x1c8c48588af0d32) (w 0x146437587fd0fee 0xe92271c80b177e 0x88445943a581a6 0x14141d4469986a6)) (q (w 0x2d745c983370ffe 0x1b403280170576 0xb5a15dc1630326 0xa24219825f08be) (w 0x64c0b386cb050e 0x228415d86af00ce 0x294a15dc6ed010a 0x70415d87890f9a))) (q (q (w 0x22a43ee87fb12be 0x2efc271880101ca 0x1a6440342bb9016 0x16aa16bc80b0f12) (w 0x58c09f43a98a96 0x59c21986ca827f 0x4fc3578067032a 0x22840e08527088e)) (q (w 0x201a09fc0850dda 0x2e24214896d0abe 0x44c52c8b5708fe 0x131c0d8813f01a2) (w 0x1fdc40088730172 0xaec40286eb0ffa 0xf92089c2d71016 0x44c3d3413f804e)))) (q (q (q (w 0x6561b682ac8227 0x9440cf82990f19 0x1ea156c3b50496 0x17542cb85bd0a3e) (w 0x1ee2b38adb0ba2 0x3c1d784710751 0x22a416d85d30856 0xb5e21181928577)) (q (w 0x30c253817304b1 0x66c1db85d10ba6 0xb842d88305064a 0x5ce2df833b06c2) (w 0x261a12cc983028d 0x71c29144338992 0x14041be8b1088bf 0x19d4312861b0bfa))) (q (q (w 0x40c011842107ca 0x148c21983f5013e 0x4cc4648a59133a 0x13242d880df0272) (w 0x134c1a289d6813f 0x10ce1c686ba8843 0x70e08181c30265 0x148c29284bd0491)) (q (w 0x8aa253c5db0ae2 0x1714461422b8686 0x69e1be81a689c7 0x2072282c2bf1049) (w 0x12f42e745db8ace 0xd3c22146bb8b7a 0x59658d81648887 0xca2365c0e110a5))))) (q (q (q (q (w 0x97c307432985b6 0x722211c8ab0846 0xbc20e4c38b09b2 0xe2a307c2db0682) (w 0x1e361ea83cf05a6 0x16423eec29d0b29 0x117a15acad7056a 0x2144436445f8992)) (q (w 0x179401482f8903b 0x83c1ee482581da 0x12f456d85ab0812 0xd042df860f0996) (w 0x214e00782db11aa 0x1a44178836502c9 0x21ce19c82db16be 0x115e22b82c90b2d))) (q (q (w 0xc6c450c3870661 0x17141bc48b3863a 0x5244cf830c86f3 0xf2c15988a50232) (w 0x1714410430d862e 0x8ae2df822a9043 0x207245ac2ad0775 0x207617980ed01b6)) (q (w 0x183c2e8821d0575 0x32c42448b78b7e 0x4401586c88197 0xe1c35780130012) (w 0x4c0088009062a 0xf401f81870e2a 0x224043807f13aa 0x22dc36c41878dca)))) (q (q (q (w 0x1bdc01882f301da 0x231c0c382db0dde 0x1c440c3833b0dc2 0xcee03f8089010e) (w 0x37425c88bf0d41 0x1ad417989d701a2 0xef41c983170e2a 0x4418a8b7f06be)) (q (w 0xfc0098009007a 0xd0416d85bf0dca 0x1c4419d86ed0dc2 0x23d420e4187830e) (w 0xef60fb83188677 0xf44bb8a4d0a45 0x7dc40d46e58082 0x1b8406880f9113e))) (q (q (w 0x3e60c380110012 0x13241dec3bd0d41 0x2436486c305f6 0x53c0c380130022) (w 0x3ac1de48bd81f2 0x3e40a788bd0dca 0x1b8436182fb0382 0x4c00880090d92)) (q (w 0x4ec38040f9830e 0x4c364804112ee 0x3e40a580d102a2 0x24008803b007a) (w 0x3e4263871081f3 0x2400886c30d92 0x4144b340f98026 0x21c03f88c704d6)))))) (q (q (q (q (q (w 0x125a09dc1870112 0x1b820a7c041007a 0x1fc463815181ca 0x1c0409d8089010e) (w 0x2400886c3029e 0x4ee00980f90d6a 0x1ad409d815112ed 0x1c2207cc01301f2)) (q (w 0x3e4463413b8ae2 0x3e6044808700fe 0x3e607c814f0e01 0x3e20a7c1dd048d) (w 0x59c20e41518942 0x91e0cb819100da 0xd2c179825905e1 0x1bbc37b803105b2))) (q (q (w 0x4c00880090d5e 0x1c4437081870b62 0x4c00480110d86 0xec444a849884b3) (w 0xf433c89e10e02 0x1b0c36484c70082 0xec600980090022 0x2c7c46083b30a35)) (q (w 0x95c2ea85bb0852 0xdac1d8881b008e 0xc4357825906d2 0x131c0c386ef0dee) (w 0x4436186c90e22 0x1b6212cc0130012 0x16ec214896d1712 0x278412b85d505e2)))) (q (q (q (w 0x1bbc37b8031008e 0x131c0c381b105b2 0x1b2437086c30e22 0xec600980110012) (w 0x227411880cf0aa9 0x18cc5c488d101da 0x1bdc018860912da 0xb6409580f90dde)) (q (w 0x131c0c385b10362 0x54437086c30e22 0x4c00880090d92 0x173c2af8708819f) (w 0x1b0c36484c70b76 0x4400980090e22 0x6440b3833a81f3 0x2d5c4ee80d10d36))) (q (q (w 0x10401f841f0852 0x27541d680b903ee 0x1b2438884c711aa 0x1fc04486e10d86) (w 0x4400986a1010e 0xcee12c81510012 0x29d420e88f50d35 0x6440cb815500da)) (q (w 0x33c2518a5901a2 0x10401f80f90676 0x1b641d680b903ee 0x1c441d883530d1e) (w 0x1a8437086c30d92 0x54400480110026 0x281c20e40cf84b2 0x6440cb816700da))))) (q (q (q (q (w 0x7dc067847f01a2 0x23544ea83ad0172 0x22436186c9098e 0xd4c347808700fe) (w 0x96437087110762 0x4c00481510d42 0x104c29340cf8022 0x1a2c2d28a1b07c2)) (q (w 0x18cc14d85490de6 0x13b408785df0c5e 0x282c5d685b913ba 0xee41d5871510aa) (w 0x2754067835f071a 0x96437081b111aa 0x1bdc0188711098e 0x224043807f0dde))) (q (q (w 0x4ac36181870b62 0x4400486c902a2 0xcbc37040cf8026 0x2436480cf030e) (w 0x33e38880130022 0x233207cc42f08c1 0x43e01d803d0936 0x23b20a8c4550b1d)) (q (w 0x1c4201dc03b007a 0x2400888c50682 0x22dc38842598026 0x1bdc01888250db2) (w 0x1b2446286e10dde 0x96400980110012 0x6741db42598dc2 0x2b6c11f896c8677)))) (q (q (q (w 0x1bdc384871104ae 0x4400486c90dde 0x1a4436c8b890026 0x2400882f10d92) (w 0xb6437780310026 0x14521d8c1870dc2 0x3e420e853711ea 0x6440cb816700da)) (q (w 0x10401f87110172 0x964370808700fe 0x1bb4368810f03fe 0x11542ca43bd819e) (w 0x13dc4be864d0827 0x15bc2ef85dd0a5e 0x10742a382670aba 0x16e40b3806d15fa))) (q (q (w 0x1c540c88197034e 0xef42f8852b0e22 0x1bbc37b80310e12 0xec12c81870b62) (w 0x1b6408787010de6 0x33c37681ff0da2 0x1b741a987108077 0xee1d886e10076)) (q (w 0x1a941c68a8b10a9 0x2e241e781050206 0x26fc36c831b1666 0x1c4405c819102aa) (w 0xbec03f86ef0062 0x96418f82d90a32 0x4ac06786ed03fe 0x1b8401d80e511a2)))))))) (q (q (q (q (q (q (q (w 0x5aa087c1870b62 0x2e244b683bd897e 0x26fc20e85470db2 0x2bf40aa816700da) (w 0x16e40c881970d1e 0x1c5438480b906a6 0x234408785f10e22 0x24008803b01ca)) (q (w 0x1bbc37b80310026 0xec412c81870dc2 0xee06786ed03fe 0x163c2c880a51595) (w 0x25b42b8855f0bbe 0x1bdc0188b890c0a 0x8742dc81870dde 0x145c2a240a5844a))) (q (q (w 0x224020803f0a8e 0x1bbc37b88ba821f 0x29423385ab021e 0x2bf436c821d077a) (w 0x1c4438a87090b72 0x1bb416c80cf0be2 0x1b8401d80d111a2 0xf3a052c1870b62)) (q (w 0x17741af84e9031e 0x1bdc162813b0bbe 0x61c2d885190dde 0x34437681ff02e2) (w 0x44004803b01ee 0x33c2a381fd014a 0x1c242af8596821f 0x50c29d84470e22)))) (q (q (q (w 0xe341e883cf0566 0x151c0fe810f0d36 0x1bb40ff82590026 0x4400480f7019e) (w 0x2272087c0a50076 0x2b640848711077a 0x14d436c84e9043a 0x50c54884b90052)) (q (w 0xf3c23189771196 0xc4219838d0e02 0x7fc12c86ef0dee 0x2407b80cf0dda) (w 0xec06888d10022 0x43c05281870dc2 0x165c2e681b08277 0x1c241de8afd113a))) (q (q (w 0x111c10e82250e22 0xacc0a1853b0db2 0xec401883d1079e 0x2407b86ed03fe) (w 0x43c05288d10022 0x1bbc09d8715058a 0x146401d80d10dee 0x5c40c386e1019e)) (q (w 0x4241f18950831f 0x1c0437984631196 0x13a453c85350936 0xee41d585e10412) (w 0x7fc018818f06be 0x4400480f70dda 0xb1408780a511a2 0x1bdc377813b0e2a))))) (q (q (q (q (w 0x33c28c803b01a2 0x5c40c385b10dc2 0xec05c87108077 0x21c03f88c70dc2) (w 0xd54388403b8112 0x441d8803b0d42 0xee37080130012 0x224043818b118d)) (q (w 0x4c350834900fe 0x1b8401d80090022 0xfc47a407f830e 0x206c0ca403f8082) (w 0x1bdc018803f0e2a 0x61c2d886e10dde 0x1b6201fc03b075a 0xd7c24981050c9e))) (q (q (w 0x7e41db83bb0d6a 0xbc4044803d0382 0x1f440ca869b05b2 0x1bbc01d80cf00fe) (w 0x1b842d886f70062 0x4c0048011030e 0x1b7427286d88013 0x24123818705b2)) (q (w 0x7f43e882f301a2 0x96401d807f007e 0x61c06786e105b2 0xafc2c840098e1a) (w 0x4e06e8a008023 0xc627a8a710a45 0xa2201dc0350831 0x24033815f114a)))) (q (q (q (w 0xfe1a88bd2807b 0x242020c4c70ba9 0x241c5407f8012 0x22600487fe810f) (w 0xa92048c0091025 0x2442e40a58012 0x43e0048888819f 0xcb2059c0090165)) (q (w 0x24206413b8012 0x63e004876c830f 0x105a0cac009111d 0x2445241fd8012) (w 0x9660048390848f 0x22aa152c0090aad 0x240b042c58012 0x7c600481f082c3))) (q (q (w 0xb5a196c00911ad 0x2421142d78012 0x72600481c88717 0xc321c8c0090f19) (w 0xd4c48e40098012 0x98c042816c861b 0x9d4127416d802a 0xcec0a3424d849a)) (q (w 0xeec11082ac828f 0xafc3544275868e 0xcee34a8366855b 0x36c48c882d0655) (w 0xec616d80ed01d6 0x180a206c0870665 0x105e09c8135039e 0xb5a08cc1191081)))))) (q (q (q (q (q (w 0x63c123827d02be 0x1de434c8874831f 0x207220cc8790f32 0x804152441d86a6) (w 0x95c44d81228847 0xddc210853f123a 0x48e2dc82e10686 0x174220cc4190f6d)) (q (w 0xc12210c5bf0686 0x3c5ad82f3028e 0x2440c8414785b2 0x23e443c4091845e) (w 0x22dc07682f2845f 0x124e16d834b085f 0x10be1a082db085d 0x1de4425881f0e06))) (q (q (w 0x12863db887910c2 0xb1412383890799 0x1eda28ac39103da 0x201428a875711f2) (w 0x12843f684190056 0x21e443085d70be6 0x275c1aa87b68a2b 0x146e43c886109a6)) (q (w 0xc6c1c3838b07a1 0x149e25087ed0832 0x63c29381f70165 0x146c3ab87b70172) (w 0x1fb420c85f30a2a 0x201443c85d70942 0x145643b88610056 0x1fb420c8a190391)))) (q (q (q (w 0x23e43ab41c98942 0x1edc43c88610392 0x218411787b68393 0x22d40768272845f) (w 0x1a4411f8adb04ae 0x1c0c3db834b13a6 0x2ebc43c884b103e 0x74117877910ea)) (q (w 0x8be43081c9100a 0x19c2cc8a2300fd 0x271c06783c90d86 0x134c3ab80850bda) (w 0x21ec20c822f0972 0x21e425087ed0a2a 0x724402801d0e66 0x3b432f41c990c2))) (q (q (w 0x2f62117cad31712 0x2d6c12b823f15b6 0x25f2139c34b0d22 0x10662ef85dd06fa) (w 0x1f2a250c05107f9 0x125407d811d1352 0x141c24d800f0486 0x213c1638aaa8a2b)) (q (w 0x183c3f284330ffa 0x215c173885b0a2a 0x131c55b42e7801e 0x10ec17381c910ae) (w 0x128439583fd1086 0x1dc421c8437001e 0x7fe0ff81c885cf 0x722219c5f10391))))) (q (q (q (q (w 0x7e40e444378a56 0x10e626f81c883f3 0x72221dc5290391 0x140c0e444df8a0e) (w 0x141e28581c88a07 0x722284c5090391 0x80c0e4449b8936 0x137626e81c88407)) (q (w 0x7220f9c1f30391 0x8140e441ef83de 0x142e29881c8840b 0x72228ac5350391) (w 0x14cc0e4451b8a6e 0x72629c81c88a4f 0xfba207c519081d 0x146428843ef8a32))) (q (q (w 0x144e28c85128a23 0x1272270c51909c1 0x14642f9449d8a32 0x138e2da84e28a33) (w 0x164a294c5b50d79 0x16d40d1452b8b66 0x69e2da81a68347 0xc9a287c19f0a1d)) (q (w 0x16d432843278b6e 0x27e0e9809e8a5f 0xaea0e9c5b50831 0x2ba415a42bb8682) (w 0x10662da8820856b 0x2d628a80b50a15 0xb9e41982e70f5d 0x2042189c98f0625)))) (q (q (q (w 0x13c40a408b8116 0x142e22883f707fe 0x502298c62d1011 0x21920a0ca1d022a) (w 0xb9c02b45339772 0x14d6173893080af 0x184a29bc2e70c05 0xb9c1e0453985ce)) (q (w 0x14ee17388ea8783 0x25b22abc2e70c15 0xb9c30d459385ce 0x1f6173807c8b4b) (w 0x22c22d9c2e71301 0xb9c4d745ed85ce 0x17ce173868a8be3 0x17f2301c2e70c11))) (q (q (w 0xb9c20445fd85ce 0x18261738ad08813 0x23022b5c2e70ad5 0xb9c565460b85ce) (w 0x186e1738a448c27 0x29ba111c2e70445 0xb9c50a462d85ce 0x98617382608c9f)) (q (w 0x2882328c2e715f1 0xb9c59a465f85ce 0x1a561738b228d17 0x2dca350c2e714e5) (w 0xb9c51e46a985ce 0x26617380988d5f 0x114a35ac2e7147d 0xb9c041445385ce))))))) (q (q (q (q (q (q (w 0x127e173849e8107 0x8235ec2e7146d 0xb9c11b402185ce 0x1b0e1738834846f) (w 0x22722cfc2e70b3d 0xb9c15746d185ce 0x13be17384ee855f 0x21b2326c2e70c99)) (q (w 0xb9c42346d985ce 0x129617384a48dbb 0x5921d7c2e7075d 0xb9c45a416585ce) (w 0x1ee173807a8dc3 0x5ca15dc2e70575 0xb9c429417385ce 0x27e173809e8dcb))) (q (q (w 0x21ca129c2e704a5 0xb9c22146ed85ce 0x9d617382748887 0x107220bc2e7082d) (w 0xb9c091441d85ce 0x51e17381468247 0x10ba249c2e70925 0xb9c139442f85ce)) (q (w 0x31617380c484e7 0x2772173c09b0c59 0x26ac3d946ef8ace 0x1ec14e82ae8de7) (w 0xeec0cf85670b22 0x27042c9407b869a 0x1a0634086a68def 0x462380c0dd007d)))) (q (q (q (w 0x59c04841198102 0x65c0b1828a8123 0x742145c0850322 0x74620486d107ba) (w 0x3c2c98ad30f56 0xa2e220828a8e07 0xc8c0d280bf0305 0x87411b854f0652)) (q (w 0x137c2f540bf804a 0xc8e154807e834b 0x1fa220c1ff07a1 0xc8a0f9c1f3040a) (w 0x43ba41b38366 0xc8e1638774840b 0xa2414080ab0365 0x6ce1b2894c8157))) (q (q (w 0x276a2a7c22d1289 0x1642384c567057e 0xd840a3470d8ace 0x219c37286ae8e23) (w 0x155c5c480e70182 0x1abe3d986fb102e 0x30432c86210b55 0x189c40185bf15b6)) (q (w 0x1abc165809b10ce 0x1bcc1dd86fb102e 0xd9416d84d51506 0x8941638339076a) (w 0x3c4318921043a 0x1942165c7b30eea 0x89410e82cb03b6 0x2a0c1da892106ca))))) (q (q (q (q (w 0x218c3ba82c70776 0x1ecc37d88170672 0x11412841db8fd2 0x10742b540458592) (w 0x175448385bb0852 0xb2e12b85d313c2 0xbe21b2c69110d5 0x163a26ac029004e)) (q (w 0x21a213cc59504f2 0xb5c3df88870172 0x12c37f42d7901a 0x188600789a88097) (w 0x1a6a313c3530829 0x21414480670792 0xb5e16b88848cb3 0x2140b1803d0d35))) (q (q (w 0xcd413e82d6807b 0xeb450c80870cb2 0x18c144403d807a 0x5a403f42d785a6) (w 0x3844684169881a 0xf43af40e1844a 0xd041aa87e10fea 0x196630186a6807b)) (q (w 0x15c40d586031061 0x16e44e585df060a 0x4cc17381348d37 0x7ae27881ea85cf) (w 0x1b0421585970af1 0x148433e867f0be6 0x1704242824907d6 0x178c0f585a10b86)))) (q (q (q (w 0x13c4240883911d2 0x28c290407180e2 0x23441ad827a8147 0x15b445182090422) (w 0x1adc26d847507c6 0x164c33585970d3e 0x17c414986030bfa 0x78404b83ff084e)) (q (w 0x1c40f58b3d03ae 0x14940848bad00f2 0xc0c14d82490a42 0x1704445810b121e) (w 0x14f424088390bc6 0x13c42d888e90b86 0x14c001823480e3 0x195c21383ff0b3e))) (q (q (w 0x1f419386bd0c22 0x92429080710b4a 0x170c2e083030536 0x243c08581090b42) (w 0x20e444588e90bc6 0x13c424085b10a7a 0xbf424340538f92 0x28c29140718b52)) (q (w 0x11dc478832680f3 0x147204bc07908c6 0x13c426385f900f2 0x28e029837d06fe) (w 0x149429581050d69 0x1a4c342845b07d6 0x13c42d285ed15ae 0x414234860a83af)))))) (q (q (q (q (q (w 0x14842a486b50892 0x16c44ee852300f2 0xdf41bf836d09e2 0x159c3c1420980a6) (w 0x7ac1e8864f031e 0xa842538ad70382 0x133425e84cb0e82 0x14643dc844f0972)) (q (w 0x1e943d385b90f5a 0x175c3d486df0f7a 0xdfc1bb836d06be 0x1a2a0f5c05306fa) (w 0x147c23583ff004e 0x4dc0a78487060e 0x8240288105026a 0xdfc43387750e5e))) (q (q (w 0x1c439684811072 0x1c62d884f100a6 0x84613584c70e71 0x17e433c83f10a41) (w 0xdf41bf851c846b 0x4140a7848b0493 0x19fc2c9414f89e2 0x16ac2a883eb04f7)) (q (w 0x44e08987468527 0x13c439c826b10cd 0x273433981d684d7 0xdb427882490d6a) (w 0x28a0ebc37d06fe 0x9ac2788211046a 0x1cbc038814e8423 0x9ac5c18bcb0422)))) (q (q (q (w 0x7ac2d8805309e2 0x53e042828a80e3 0x87c1798b3b03a1 0x1e544cd8353044e) (w 0x1d4c3f481f7029e 0x132c25e84c71002 0xddc1b682090972 0xb6457982cd00a6)) (q (w 0x2e0c2dc807105f6 0x7ac5e585b109e2 0x266c11087748413 0x12e40a787950423) (w 0x1d4c3f4807903ee 0x82405181d71002 0xdb42788b831796 0x2bcc166805306ee))) (q (q (w 0x7ac17d82d90b62 0xa4a051c0710256 0x17042f941d78bb2 0x75c1f582a10cfa) (w 0x170408082a083af 0x21fc393877e8413 0x131425d81d70c16 0x82427885f9059a)) (q (w 0x2b6417f809708c6 0xdfc27880a310ce 0x16c4579805306fa 0x14e0f582fb05b2) (w 0x1fba04bc2210efd 0x28e3ac879b031e 0x92c0848b890aad 0x151411686210e4e))))) (q (q (q (q (w 0x1d2424083df0e9a 0x91c0cc81a70da6 0x1d1c10180b30566 0x107439f87590056) (w 0x1d4c369874905b2 0x75e2b780530eba 0x152c0e984550e99 0xacc57e85950b22)) (q (w 0x1d1c10180b30eb2 0x10742d5836d0e7e 0x14c2d885b90bbe 0x75c16c86d30e92) (w 0x1cf43ae875308c6 0x26c02b41d38e82 0x4cc0148b3307e6 0x3944ef88d1026a))) (q (q (w 0x4142d8846312b6 0xdfc1be875305b2 0x74c38b81050772 0x7d437c40298e82) (w 0xf24067839f0742 0xce4388405781e6 0xba20e9c7ef0267 0xb2c25c84c703f2)) (q (w 0x21fc1a5889f01a2 0x1cd43cd88230e0e 0x218c10c8759003a 0x74e411870703a6) (w 0x208c38384930ef5 0xefc00d41d790fe 0x6e02b80850112 0x7439a88f90eb2)))) (q (q (q (w 0x1e6c015888110fe 0x75c3f781d30faa 0x12e40fc87d28413 0x45447c82cb0eb2) (w 0x7439a88230e0e 0x1f543cd887f0696 0x4560eb87ef03a6 0xb2c17484d30eb1)) (q (w 0x8240a18145086e 0x17ac4d8811511ce 0x1cd41d688230e0e 0x1e6c43f834b003a) (w 0x1fbc0e987d5073a 0x516015888103ae 0x131c3ac81150429 0x1c1c16584b909a6))) (q (q (w 0xd2c00e87351046 0x1e6c015888110fe 0x75c3f781d30faa 0x85647c887e8413) (w 0x20408e85110229 0x1d640448b930036 0xe740a28209042a 0x74c3ea81d70fde)) (q (w 0x220400e87350f36 0x131c165401b8056 0x4561b286d88103 0x1c1c43f834b0036) (w 0x10941fb401b9046 0x6c43141458852 0x74e25885108037 0x14820dbc1b7096d))))))))) (q (q (q (q (q (q (q (q (w 0x75e22886690b36 0x1e7a104c0d30d15 0x8561d6879d0172 0x2e5c03c80310d69) (w 0x87e27685c312d2 0x8563ca82150f05 0x8d614e82910769 0x270c30b83a500a9)) (q (w 0xfd41f286750cf6 0x16442ca821d0852 0x135414c829d0496 0x276c0a28b3e8493) (w 0x79402a86ed07e6 0x39c569863f0262 0x169429a89c10c2a 0x67c26a82490aae))) (q (q (w 0x92652a809b16be 0x13bc4ba89f713b5 0x35c30a86c700aa 0x17b41128b890262) (w 0x2a0c49089ab0aae 0x295404d8b5f033e 0x1e243c18761159a 0x1e5206bc6db0f16)) (q (w 0x1b6c5c4826b8d22 0x3ac2f2428b8f16 0xa2c32181e50f2a 0xa743c5824912ea) (w 0x35c29a82990496 0x26c0cf82fb0db6 0x1e245668b5f14aa 0x9263c787830ec2)))) (q (q (q (w 0x296c02886050675 0x2aec10e8249074a 0x14d414c829d0496 0xbec3c586db01ae) (w 0x26c5af819f159a 0x1d843c1878914aa 0x15242ec808e81af 0x14060897513b6)) (q (w 0x7943d580f100aa 0x2b4c31f801f0262 0x169403e86150c56 0x127c01585590c36) (w 0x1e2c36d809b01ae 0x2d7c52a819f159a 0x1e243c1800f0ec2 0x2e7c135878280ab))) (q (q (w 0x2b1417d878b0db6 0x8945af824f0532 0x1e24566805504a2 0x1e0c3e687830ec2) (w 0x2b6c2c940558f36 0x2341aa84c301ce 0x10cc0d2408d86aa 0x3c4b283808183)) (q (w 0x10941ff40d78b72 0xde445441318852 0x1e7c5be81a58c1e 0xb6c007878b0db6) (w 0x1d8410e82ba8493 0xbcc076860f12ca 0x1e2c36d8b7b0b7e 0x9ae3c182db0f2a))))) (q (q (q (q (w 0x1e7a145c1c11349 0xa7c162426b84d6 0x2e12148c3cd079e 0xa4e45082c5054e) (w 0x1b443d580fb15cd 0x151c10e85930622 0x8b444b824b1576 0x1e842dc8afd061e)) (q (w 0x3441de82530866 0x8543cd80ad032e 0xa7c3b082d50f3e 0xa4414983cb0566) (w 0x1e1c49c88a102aa 0x1e543c586db04d6 0x1e7a135c0550f06 0x1e5439f80eb1426))) (q (q (w 0x1e0a135c78304d6 0xe1c3c3835f0492 0x15413583930f42 0x272c27f82b48493) (w 0x146c5c084e90f42 0x164404980b70ade 0xacc14f879b00fe 0x131c26781ff0882)) (q (w 0x8543c586db16ae 0x24044598387077a 0x284c39f88a90f0e 0x3c18b871b01ca) (w 0x1e5412480550f06 0xb7430086d0816f 0x17341798691104a 0xef43c586db099e)))) (q (q (q (w 0x1e0c18b871b01ca 0x2dc3ca824900aa 0x9ae3008592842b 0x2e9423f8b890852) (w 0x1b6c05b821513ea 0x1e7c1de87610f16 0x1e0c18b871b01ca 0x2de02a82490f2a)) (q (w 0x8745c486230a59 0x1eaa10ac00f05ea 0xa4616e82eb1512 0x15d42c98655042a) (w 0x35c48e85b90ae2 0x131c219879b0f42 0x1e2c36d8b57099e 0x1d8405b83ad05f6))) (q (q (w 0x1c6c072879f077a 0x1541248783062e 0x173431c40b78f2a 0x2a6a149c0e515a6) (w 0x2dc149826b099e 0x1c6c072879f077a 0x92418b87610f06 0x1e2c36d80550f2a)) (q (w 0x177c1bf84fc80ab 0x184c11140b78bba 0x2e22124c2e30447 0x227c46885cd0362) (w 0x1d841de85930f06 0x1b6c3cd855f0aca 0x9ae02a87850f16 0xe0a10ac2150b25)))))) (q (q (q (q (q (w 0x169c3538671016e 0x41c2c882410dba 0x15cc06385510212 0x5545c4858108ce) (w 0xd7c0d483330aae 0xb241208303060e 0x17a2120c58105b2 0x15c43d0838d0866)) (q (w 0x1b6c12085910ade 0x1e1446885b10f16 0x9063c3879d00aa 0xb643c586db0429) (w 0x1f3412080550f0a 0x10bc44f82730b96 0xef43c586db0f06 0x1d845ab84c7099e))) (q (q (w 0x90613580550f0a 0x1e6a050c0a115ed 0x2ce434d42418482 0x164a135c2d90b62) (w 0xf9214fc5bb0b7a 0x6a429c42a18dee 0x6a61d586210496 0x9441ee854b1681)) (q (w 0x155c0dc82c90b56 0x157c4ff80c0854f 0x30624787970da2 0x16c415381ab0216) (w 0x1c3ce80550f0a 0x228c14f86050c5e 0x302153c78b0db6 0xee41c181ad15b2)))) (q (q (q (w 0x175c16c829f054e 0x1e141398789071a 0x1e74217878700aa 0x1e2c36d88a30cde) (w 0x1684132858e8183 0x133c57e85650af6 0x6440aa80c10806 0x9cc3c481f70172)) (q (w 0x39438d80eb0e7e 0x228c360823301a2 0x175c21781a90462 0x1543c287610f3a) (w 0x36c3c580ed0db6 0xeba060c2410f06 0xbbc10e823f15b6 0x1e2c36d87610182))) (q (q (w 0x3063c1824101da 0x275c36884711605 0x3b4177825715b6 0x5562dc8afd01b6) (w 0x1fc48482690661 0x1a3c5c88069010e 0x58c0b38197040e 0x554307878702be)) (q (w 0x16c436d878b05b2 0x2e40c880550f0a 0xac3c481f70f3a 0x39438d80c10f42) (w 0x1e0c075873f01a2 0x119404741a98482 0xb642e7855f0da2 0x1e142d885b915fa))))) (q (q (q (q (w 0x3043d0879d00aa 0x3b43c581a9000e 0x9043c180db0db6 0x184c0a8878e800f) (w 0x16ac2c985510bbe 0x1c23884bf0b9a 0xbc40d488a30c0a 0x1e842dc8afd02aa)) (q (w 0xb643c586db0182 0x16c412080db01da 0x1e7402a87850f06 0x15620c860e800f) (w 0xee2003c0070f35 0x1e52047c14901f6 0x13d40d74007800e 0x2342060c1030346))) (q (q (w 0x6c430281bf03b2 0x4062a981008207 0x88a003c0070f3d 0x6ec28841518c0a) (w 0xdfc0604155896a 0xe2419940c18396 0x6ee22a85968353 0x6fe3d181eb0f69)) (q (w 0x30c25582270305 0x9542f08a6705e2 0xb64007853f064a 0x1f3a0c1c5c5067a) (w 0x1cc20ecc85f00a6 0x89c178407180e2 0x12942e888510b46 0x119c23286d083d7)))) (q (q (q (w 0x12ec23b420788ee 0x7340f085b28447 0x228c085855683c3 0xf5c37b83e6844f) (w 0x9561cf83308483 0x1c72132c1c111c5 0x15943054269803a 0x184c3458b28854f)) (q (w 0x1a15dc5b506fe 0x1e42d9425984b2 0x196454542c5972e 0x238c12042cb877a) (w 0x24541fe80230136 0x17cc305867d07da 0x132c57d402388a2 0x12f45d086ba85d3))) (q (q (w 0x19e401380ee85d7 0x9743b140ef92ee 0xeec4ed854085fb 0xd342b382c10886) (w 0xbf41b587b9027a 0x1ea43d386df0f5a 0x1ec3dc413d8256 0x743b1825d057a)) (q (w 0x1ea436f813d0e3a 0x674445407b8f4e 0x47c00c413d8342 0x61c0fe84e0823f) (w 0x47e26e811e830f 0x282c0d1850f035d 0x2ca12ec4f506fe 0x63e05c818f0716))))))) (q (q (q (q (q (q (w 0x16ec21480270541 0x174c2ea89e10786 0xdbc2e442a184ae 0xbf6007871c8583) (w 0x6ea05fc4cb017d 0xb842d542c38586 0xc4608783cc861f 0x1c8a192c2c90d69)) (q (w 0x1f416743278ab6 0xb3e46d852480fb 0x11940dc86350be1 0xf601e87b08373) (w 0x15b219dc5c11601 0x4fa19ec5fd0d6e 0x29641118b550cc6 0x10042d68031058a))) (q (q (w 0x4fe23284ed0b86 0x77a111c27f000d 0xa741d541ad835a 0x97c00341df8536) (w 0x1454216846084bf 0xddc0c141c98392 0x1ee400d88068307 0x4561a9811484ff)) (q (w 0xa7a04fc053013d 0x26ea14fc56910a2 0xaec180435b81aa 0x93413b85d086cb) (w 0x9360288ab5049e 0x1a13bc2d3000d 0xa0400342898512 0x1ae03580068503)))) (q (q (q (w 0x1a036c06d000d 0x9c41364287850e 0xb4e13882d484db 0x1a131c263000d) (w 0x99c003406780ce 0xb46168800684cf 0x1a13ec27d000d 0x194003406380c6)) (q (w 0xb5647d800680cb 0x1a1b7c94f000d 0x9c41554379940e 0x2ce05980068557) (w 0x1a09dc13b000d 0xa1400343838862 0x91e1238006850b 0x1a1c4c6f1000d))) (q (q (w 0x9c4005438b91fe 0xebe24180068017 0x1f32042c085000d 0x27ac00343bf84e2) (w 0x5e00b800687cb 0xbda1f3c6f9000d 0x1f6c00342f784e2 0xfc637e800687d7)) (q (w 0x1a1fbc5f7000d 0x24003440189b2 0xe461c880068013 0x1a0b6c16d000d) (w 0x9c40454419948e 0x2ae05580068117 0x1a044c089000d 0x15c00342d785ae))))) (q (q (q (q (w 0x9c61388b7c80af 0x1a0a7c14f000d 0xa8c1114007831e 0x36423c418f8552) (w 0x282c57240d988ce 0x7441b42a385c2 0x7443342a98e52 0x2ac1e644258e72)) (q (w 0xb643ea40ab87aa 0x235405f860e884f 0x2fe16d89650b7e 0x2cec428829f0d29) (w 0x1a2430941eb83d6 0x108e211813a853f 0x10b62af85650da1 0x1b82218c0e513d1))) (q (q (w 0xbc2220c2c71712 0x1ad2224c21d05ba 0x1a2a227c8151132 0x80c09d445b9416) (w 0x92c14c845288c3 0xb1c52a8b890882 0x164c2f8873d16c2 0x1a4412b823f15b6)) (q (w 0x1d643a486d30696 0x164a220c12b0eba 0x95c11f8adb045e 0x94c230422f8d22) (w 0x1a6416c82ed0e86 0x1d64117842f0e8a 0x114e36987490eba 0x2cc2f58507048d)))) (q (q (q (w 0x91a234c2030866 0x7040f180b30332 0x11ae263852300f2 0x2cc3a182b30c3d) (w 0x17bc2c181f10276 0x1914306846b09d2 0x11a409586030be2 0x1b4c2178745071a)) (q (w 0x1d743ac86990e92 0x1d1c22982f501da 0x27fa09dc75b0882 0x4ea0f8c5bb0abe) (w 0x7c422982f501b6 0x10bc3a2838d08d2 0x1d1c34c87490da6 0x1d6c3ae87590882))) (q (q (w 0x6c40f885931712 0x1d141c68469098e 0x1a643a486d3085e 0x11043a3875d0eb2) (w 0xacc059413b8eb6 0x27422681c10b2e 0x994059409d8aca 0x84c12582b30b1a)) (q (w 0x16f435d85ab0506 0x3b404e813b08ca 0x7c412981b105de 0x8bc2298469098e) (w 0x1a642178745071a 0x1d743ac87490da6 0x1d6c2208747001e 0x91c059409d8e7a)))))) (q (q (q (q (q (w 0x141c0f9873d0d32 0x1d6421985eb169e 0x1d1400e8747071a 0x1c5c3ae80e51152) (w 0x1cf209dc75b013a 0x1c5c072813b04a6 0x1d643a486d3013a 0x8c43a1409d8eba)) (q (w 0x74438b824b08b2 0xa4c5c480ed05da 0x164c39e82530c9a 0xc40c4855f0eaa) (w 0x11c4ff8b770362 0x1d2436984c705d6 0xac3a38afd001e 0x1d6404e875f0b72))) (q (q (w 0xf14420413b8eba 0x46c24d85150313 0x91c13b87550a12 0x80c3a180b30052) (w 0xac05c874708c2 0x1a6409d809d0ebe 0x1b4c39e842f0e8a 0x1d243ae875b0eb2)) (q (w 0x14dc17f804a8053 0x384468821d1666 0x3c16c81a704d6 0x157c2b880d683a3) (w 0x8542ba82908427 0x164c32a829301ae 0x3941de81d10426 0x1cf411780290e2e)))) (q (q (q (w 0xac57e87490da6 0x1d6404e875f0b72 0x1d0409d875d0eb6 0x27622a83fe8053) (w 0x200a06bc5ad14c9 0x1aaa09dc073009e 0x1b2c0f541d18bda 0xa43a941eb874a)) (q (w 0xa3414783aa8053 0xa2109c1df0b22 0x3ac52c41ff83fe 0x1c4c1178880842b) (w 0x21a43df803d105e 0x1e440f0403d910e 0x1a4442c824b0532 0x8845af83bb09ca))) (q (q (w 0x1e02132c2bd068e 0x15ec506403d807a 0x1882135c6c10aae 0x87411888d1120a) (w 0x6760ce83b88507 0x2a3a0fcc1f90051 0xa3600781ad0a1e 0xf2147c0530eed)) (q (w 0xd0c2ff429191ce 0x44e08987688527 0x2022176c00f159d 0x1ec3de41138226) (w 0x1a4017407b8f46 0xbbe110899a80d3 0x1dfa1a1c451107d 0x218a1d2c7bd14fe))))) (q (q (q (q (w 0x11063dc887f0172 0x114e3b586d70839 0x11863ba869910c5 0x202a08fc171023d) (w 0xd0a234c7a7177e 0x1102235c5950e1a 0x200200dc7b90036 0xaa43fd444183b6)) (q (w 0x11c600e87748553 0x13dc25744758ed2 0x12161bb874e8907 0x121e06f80dd0f65) (w 0x122e42f81050f9d 0x5600a8127153d 0x14ba093c4251015 0x154454448f86ee))) (q (q (w 0xa202ac2d90682 0x14c3ec4493823e 0x85c2ae449f90e2 0x12960cb8028842f) (w 0x24c4e5833b12f9 0x12ae45c8864894f 0xa2258c02f0d65 0x1c01444b59726)) (q (w 0x130e2b8870c800f 0x133626785690b9d 0x1a09fc4bb027d 0x2a8a003c3ad1796) (w 0xa5406284cf804e 0x31626389e115b6 0xd9a14ac4df0079 0x1b0c11a82990e76)))) (q (q (q (w 0x29541d186870d2e 0xd2c13782c716be 0x10141a58b2708e2 0x16fc16d8a2a846b) (w 0xeb413f426f801e 0x11c6133855c880b 0x704157814f0051 0xc8c1da83bb06e2)) (q (w 0xb042b385d30972 0x1ecc0ed834b0ba2 0x219c2dc88170df6 0x53e1d6855b04fe) (w 0xeda0edc34b0f65 0x2c3434386c30c36 0x53c3d987750582 0x1bec40b886703b6))) (q (q (w 0xabe1ce8378829f 0x9fa12ac25f04a9 0x1ecc43383ad0d32 0x2c414442c18eea) (w 0x1b24035807f00d2 0x9541e486d502be 0x2145c9833306f2 0x1fa41af80d10052)) (q (w 0x4cc0a3889f0886 0x53c01e88170df6 0x219c3d982c103b6 0x1a4058836e80d7) (w 0x2241e486d50d92 0xe740428b9306f2 0xa4046877480d3 0x1bec034c0d100d2)))))))) (q (q (q (q (q (q (w 0xfac3974133902e 0x8943818029046a 0x17442b28775011a 0x274c2d182dd0972) (w 0x205c37d813305e6 0x76c3d98adb0582 0x1ac3e7839d10ce 0xbe2099c14f007a)) (q (w 0x205c37d813300d2 0xb040ed814f007a 0x1ac3e788670f66 0xeb413f83ad0882) (w 0x1ae15e827480d3 0x4ce3978b250f65 0x1d8a0a7c2b30511 0x7841e082b70102))) (q (q (w 0xe8c11b41cd839a 0x73436f82f10dae 0x10a41db83b50be6 0x27842d185bb07ae) (w 0x131c2e98b270082 0xb1c15e856a839b 0x131c4f08429048a 0x10140eb80c483b7)) (q (w 0x2c9c122876303b6 0x174c2dd83c30082 0xf40e6835f098e 0x782062c0690056) (w 0x25c422883b30fba 0x20626382450102 0x1d403b893d0709 0x19b406282a10102)))) (q (q (q (w 0x16ec21481cd0be6 0x2c9c02089e1120e 0x914341802b0ba6 0xba020c069098e) (w 0x1de03f802f80b2 0x2ec08b80ef0f69 0xb12040c71d0052 0x18a42dc803109e2)) (q (w 0x15c04087b5007a 0x1b7c01484c7022e 0x16403f40818e3a 0xac01e83e504aa) (w 0x20435680670b32 0xa438e808502de 0x24a41a7834d0696 0x106034801d0082))) (q (q (w 0x2143568065005d 0xd3401481210112 0x26b425680d11252 0xbb42d782fd1342) (w 0x74020859d001e 0x2063de804180d2 0x1dfa062c3610605 0x2484387882b02ca)) (q (w 0x1a419c86910366 0x23e18c808e81df 0xe7419680590fb2 0x117435c835f019e) (w 0x21402b85eb04aa 0x11141af85ea819f 0xac4d8803d019e 0x3bc39c87f304fe))))) (q (q (q (q (w 0x10400e83ad09d2 0x1a40408b4d0052 0x1c3c132877e819f 0xd0c29040ef9056) (w 0xcb403381970972 0x15c12a845d0d72 0x1dfc37687f3010a 0x9fc015803d01de)) (q (w 0x2045a68029075a 0x1a400e8739019e 0x15e020882b0e1e 0xe641cd832d07cd) (w 0x40430540818792 0xdc31086e2819f 0x3c0d24037806a 0x1092077c2db0682))) (q (q (w 0x63c03f41018696 0xfc40af806706f2 0x104420d80170d72 0xeb437a80850696) (w 0x45e1a48029068e 0xbec3ec83ad011d 0x117402c837906be 0x1ae4080811703ea)) (q (w 0xd2c208841b002e 0xd2401486f5010a 0x219a00bc3ad068e 0x1f64157803d0056) (w 0x1bd41a58347002e 0xbc0444017875a 0x117404086b900ce 0x220a017c029010a)))) (q (q (q (w 0x5c014811f00ae 0x65a02cc34b0692 0x24400c806d0612 0xd1c042845d00b2) (w 0x1bd41a480290202 0x21fc1638017075a 0xe2a02cc48d0696 0x57c036825500ee)) (q (w 0xdb44778705007a 0x164042845d06be 0x40400b802f0fb2 0xd2c1a383ad0dea) (w 0xf200bc3490052 0x74034402f8a06 0x1de14b891e80b3 0x186062858500c1))) (q (q (w 0x23f2040c01716b5 0x3c03083050186 0x16fc1b082d9002e 0x216034880080c3) (w 0x3e2034c02b00d1 0x5c5af4089815e 0x2461bf81a2811f 0x6e2057c5b90bbd)) (q (w 0x16d428740c387b6 0x3e645787c6818b 0x8e2080c19f0279 0x164035411786fa) (w 0x2de2da80b680d7 0xb9a08fc5b70911 0x914103412194a2 0x5962da825c827b)))))) (q (q (q (q (q (w 0x18b20b7ca870595 0xe7401e418f889e 0x68e1c9803c832f 0xf20d2c38d0079) (w 0xe5401e41b38b06 0x7361cb803c8373 0xf20ebc3a10079 0x15f401e41db873e)) (q (w 0x81e219803c83c3 0xf211ac5070079 0x17ac01e42378bd2 0x9562f3803c8473) (w 0x145a01ec5ef0079 0x175c1f7425d8bae 0x9d62eb851284cb 0xa214bc5d70a31))) (q (q (w 0x604014416382c6 0x57e0af80288303 0xa20b3c1670051 0x3cc014406d80da) (w 0x7de0fb802881e7 0xa20fac1f50051 0x3d401441fb83f6 0x19e033802881eb)) (q (w 0xa2032c0650051 0x137401441ed83da 0xabe21c80288543 0xa20f7c1ef0051) (w 0x64c01441918322 0xa60c680288327 0x12920b8c171081d 0x7bc03f418d8112)))) (q (q (q (w 0x48205ac515016a 0x48629b83b909fe 0x9542a2829507bd 0xb7436841ef83c2) (w 0xade17c82f101da 0x9d624b81bd04e9 0x98c0b68167066d 0xb060cb8236857b)) (q (w 0x1fdc375822f0109 0x7c4ca42c59016 0x9f419a401f804e 0xb1440342cb8326) (w 0xb760328192858b 0x17141958a6d0bc1 0x9b4006819085cf 0x2c206833703f6))) (q (q (w 0x6da005c41b02ce 0x68c11c400d837a 0x7340dc807e836f 0x6f602c855a8373) (w 0x1faa0e6c2c50ed1 0x1032029c7c100a6 0x21c1d786b902c6 0x1ae2136c06500ce)) (q (w 0x97c19842c581e6 0x250c5c287f285f3 0x1ef4110824b045a 0xbf63bf8317057e) (w 0xb160a6802d0589 0x52425280a90549 0x5260b0831701e6 0xc2603380f50949))))) (q (q (q (q (w 0xb1421b81490d72 0x58418b8b6d04b2 0x68c10383d28293 0x80413b83ca82c3) (w 0x8060d18317054a 0x24e40b182d70d71 0x18c14442c5857a 0xa5614a823880c7)) (q (w 0x9ea18cc49b10e1 0x128429083ed09da 0xc8e032807e84f7 0x1292195c15f0665) (w 0x76c17c432d8972 0x75e0eb832a83b7 0xc4217cc1fb00fd 0x9640f681fb048e))) (q (q (w 0x16c4082830684b3 0x56c04a817e860f 0x17c40e7863d0272 0x70c1de847908fa) (w 0x37c4ee855f0aca 0x1fa04ac5b909a6 0x25206fc40d02be 0x1dc17340959322)) (q (w 0x3fc19d816f01c6 0x14a40f484e30462 0x1fe4242853f06ee 0x16e457e82e10246) (w 0x224a03bc5b1012a 0x12e02582c90462 0xcec27c82310da1 0x29c404881af0602)))) (q (q (w 0x1b425240ff86fe 0x1f608b807c82b7 0x268429d829f0cbd 0x1f4127411793d2) (w 0x4bc1b2407d8d16 0x1f608b807d0d16 0x129415084371295 0x43c1c380a90052)) (w 0x2c640c740a98406 0x25c41f0852103ba 0x8bc99708a2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8117405149934025383977),(3,3914968081467472127816422385950764),(4,477902285892817472037507661865),(5,544759813095476703152847560732),(6,120960977199255),(7,974901),(8,508967238280519721),(9,436878302859436054),(10,7896062248093142466712),(11,4362575925),(12,128657491853436),(13,14832050288),(14,5704785945),(15,508960089105932293),(16,210465826642909663278395498505),(17,1393950400152250771268359146093710458164068358),(20,720660612707876892),(21,8523522113),(22,7969822190145161576581),(23,122610244370528),(24,4686022498754461663263),(25,172883050800909704340255580229150282219526),(27,12214247431),(29,212945636025510547506212257796),(30,130856783429758),(31,238715522013962260),(32,68727597703233),(34,508929300297293829),(35,563017030140862524),(37,1260081947401344600522924795559505173709635588),(38,436889300727177233),(41,64684394357903040090742842),(42,314474551345585507333889687558),(43,8120967233),(44,532505),(45,9664798852),(46,572025878327287853),(48,170159960144709677548194637283527380484100),(49,96766755119148),(50,79724055724060),(51,77524495597596),(52,1040449),(53,3542067625268091363356),(54,112709404557340),(55,572025877857476637),(56,64683139731604748190015512),(59,1416267481397020624961494665740658663462477830),(60,53332622934033),(61,105565330505773),(62,28725317155916103283228776827395524007877732823608817776968005870167621943300),(63,11678236816),(64,35737819324452),(65,1764733062343260568157081175195652),(66,1572948),(67,106115691405456),(68,1712269),(69,11879571501),(70,37783101124384535284523014),(71,508942496181952553),(72,69822679605275),(74,2576175538828874136783644426182662),(75,68173278060581),(76,132044513904444946054317118216818370256902),(78,508946894630821896),(79,2576165630472856575282928534364166),(80,62129654997009),(81,66498041319215767084171292),(82,131403519107230),(84,42705364342592639536341624678244941852),(85,1153027619828400172),(87,572025880072536126),(89,435803255473469442647319289900),(90,77379443800615671177150492),(91,866596415396039959632423862327),(92,8154023897059201384501),(95,1393949037527259555960268843080397628947734534),(96,572010482681241625),(97,32039670540120756280557591),(98,69822679621663),(100,8117405149934025408553),(101,122608030015637),(102,4686035998007800537113),(103,160631722050744379929568263652048187293702),(107,572023680713318447),(108,50583239368723),(111,869297544097824796),(112,247727119315181573),(115,119988322837214792702468102),(119,314474551345599020331795054598),(121,84122639949852),(122,84122639835164),(124,66498004349188966390931509),(126,328785314866995220),(127,11602029752403206355003353316873123756249287016452),(128,47832447066143),(129,973048679308403792887886921734),(134,247727119315140613),(135,106115691372688),(136,10256777044239291965458),(137,12885426204),(138,4612068860683155251206),(139,84566322259475416631715851355914291452246656358227974),(140,7969822202790015131801),(143,1764780107087473812536668566265862),(144,1070525614709276668591144698767845842028199940),(145,38388006841625159854907437),(146,8191327264456268013720),(147,12886147196),(148,117659959255191),(150,963838493669400599),(152,59928551694344),(153,684615869347299357),(157,10847014307804049907729),(158,262471096758640558237613604868),(159,38387859393790404322828294),(160,58337681387916814328037496),(162,59928551694406),(163,19949674379627129561587718),(164,477900169165783450071196860444),(167,9395642412),(168,1416257944351127874002426289137878434924511236),(170,122609909063777),(173,8117490718326676357148),(174,2576168112700792003365691481227330),(175,102815008776220),(176,58337460022480482365063264),(177,102814740275228),(178,572010485164466207),(179,120409073868828),(180,869297544097849488),(181,50583642480660),(182,119859318120492),(184,14831853597),(185,4612230990270546010167),(189,382851052397142045),(192,88521089064988),(193,2576106199980836494783830036807686),(194,15973662886),(195,995384587889705057),(196,636366469308185088830714593424),(197,382838957366747165),(198,990906827725242396),(199,153821920529993244626839215325955626237958),(200,990879889287708700),(201,990879889287643164),(202,129203489095812),(203,105015911309438),(205,4501298320950218342431),(206,279253417023774751),(209,106115691372670),(210,106115691405438),(211,572019278774394921),(212,106115422871706),(214,52230493741087),(216,50583239565331),(217,16040452222),(219,1153043563351040126),(220,106115691053182),(221,508966136420106257),(222,10201587777),(223,7896026188506978852916),(228,9445732883614561075296),(230,105557411725365),(232,1580788759987879942),(233,1004424227301081185),(235,102815008538652),(236,7896026188506978852948),(237,102816082280492),(239,61026586763311),(240,16040943742),(245,2535541388027346348558740653023238),(246,106113677910044),(247,1153050708364214368),(248,563012083009724501),(249,106114550341728),(250,88520954880028),(251,106113677860892),(252,88520954478620),(253,106113677795356),(254,120407396073604),(255,106113677393948),(256,869295343665135660),(257,106113677860960),(258,8117405149934025384020),(259,141300197212256),(260,10967246628987793886212243917952385028),(264,562996136601100333),(265,508966135212187695),(266,436899197338689565),(267,130857655779495),(268,382841706145816605),(269,247724370804678691),(271,21103887997606946652363135228766781446),(273,96768432898092),(275,14456693229382109350876470473903882244),(277,68727060521005),(279,309519165111992945093902671878),(282,122606217838688),(283,140753461821566),(284,140752388079742),(286,7099135544145080955622219556569110),(287,563012081533165628),(288,3911115113777477492740),(290,6174711875),(291,106114751643692),(292,533583855219952354190379322967084104728580),(294,37783433197298661401608217),(297,2535581004224924668349536939442182),(298,140753462083710),(299,68725584339004),(300,9445602261634723971100),(301,237708969987889299084955287558),(302,131407344418943),(303,102816082649132),(304,17614238565688349123615164721960976390),(305,102815814148140),(306,1004420375252033633),(307,129205167022124),(308,83568588496948),(309,8032146198092026954443742073044998),(310,7121285463106096824348),(311,68723973513269),(312,4094124077),(313,2535581000597446228728349142097926),(314,67405658196827444154982497),(315,106114751537196),(316,508967236401602605),(317,172881056634402428091007760192380848119833),(318,97318255829036),(319,1572976),(320,11812552748),(321,247727119315263513),(322,77680605213742719929778220),(323,11409653804),(324,11812306988),(325,725126272807804936),(326,38387564173814434376359967),(327,7895778487227327635496),(328,842274297670189182),(329,563003285439995949),(330,1153039714858549344),(331,17248018529),(336,121510732496924),(337,4353868501140803870751),(338,106115154256016),(339,20771479616327491572023775091321077766),(340,12886147144),(341,131403116462125),(342,508935897971236902),(343,121509792972828),(344,837738258221465653),(346,172883050800954275622721548961805894811654),(347,17614096571487242670641386335278088198),(349,21102833228116449685305636521641033732),(350,102815276302364),(352,1153052359041409150),(353,508966136420081681),(354,58337570702927879775551516),(357,544751048161878524514095431708),(358,69826907758642),(359,105785658232683075817701406),(360,106114751782956),(361,97318457180205),(362,102816619552812),(363,106112603955244),(366,8117288053044708474908),(371,11601985080125602800888159733762196302931647578116),(372,563017031214702669),(373,4686036009554417557595),(374,12214804599),(375,562980193548214313),(379,4362575917),(380,869290396399943708),(382,7121267455304657674285),(387,4464503909245218242585),(388,8117288052494147354652),(390,572025879400980525),(391,4501537032622733484087),(393,6789226060323517440008),(396,977365240101208150),(400,531457195314110505),(401,783713206043770908),(402,18776643636008598421347891852605587462),(403,105563317854232),(404,4501275802401922957338),(405,104466155298844),(406,720657313635737628),(407,562996686356914205),(413,572022031446270014),(414,37480722275692616723480620),(429,382836206574133256),(430,168791021421975964283332836248957296361476),(433,6862909454931538452521),(435,101553938307238249435103248),(441,14499438109751106387972),(444,129205368479788),(448,172883715516376600335676513985399561199622),(449,995408229403279404),(452,8043699253277161586732),(456,9445602263284059471916),(465,7583834119),(466,68172942516232),(467,1338767789881998520019520950681604),(468,4501537038671725346866),(469,34088551882790),(472,91300921781985941016854407817257768338208473791766534),(476,34088551882774),(478,68725584338964),(479,105557210341421),(483,65289926931165897587875893),(494,222108463161378),(495,1753287),(502,21878194247),(507,129203757670444),(512,106115422871596),(516,1824016129241743426),(517,1724210330679367463498384385695748),(518,106115422699664),(521,508967235931734033),(522,4612122914324513988633),(523,1338775221149233074594139678507012),(524,129205166768172),(526,37782068106716408153743366),(528,68726724976685),(529,869297544701878316),(531,100063074754611),(534,2535581007851886594623714654994436),(535,37782068106719706889920518),(536,3579051185407789309969),(538,508960090381066257),(539,141302077005920),(541,141302211256416),(542,119989282180496616283414534),(543,4464535452037144829977),(545,37783101124391133293813766),(548,32988905938979),(553,4612068853536128344104),(555,508966138030661649),(556,968380035307593881),(557,16118755594000350341136228266096590852),(559,436900846605951005),(560,68725114314797),(564,121508920762432),(565,508967237542346797),(568,130857655820332),(570,12885229593),(574,172883715414947215111058485853499808677894),(577,38387896192699660763807770),(579,1946361877),(581,963870381452763159),(582,4362575912),(583,972895725535322167),(585,1053963817161850908),(589,119311441272928),(590,14564376673),(591,7896026188507180376161),(592,360328107062009881),(594,990879888884989980),(595,197384876844170782809334252877749489614854),(597,563017031684161565),(600,5977411692900490739832),(602,120409275457564),(609,4686036006805235433517),(614,563017029335490605),(615,1787970838340345877),(624,121510666272865),(625,69825297080375),(627,563000534513328169),(631,29016544167688114276597769),(638,12913153249393756520478),(640,12913288357382577635358),(642,508931499656159237),(644,122609976205408),(645,279803768502790377722012311582),(650,9445732885817342558304),(653,9445732885816805687392),(659,8191345279406278180960),(660,69826370822199),(664,12885942392),(665,83570937208853),(666,311979932621640291905047756806),(667,163424709612943488351884935172),(669,314456719431473752424658894852),(671,69822948237334),(672,18777536178398127435049539423862718470),(673,837769594772832323),(679,15972491303),(682,688330328327437770552456183826),(683,1783450743219552262),(697,4501537032622934777875),(701,1648386740300103726),(703,572025879401341013),(713,1783483732595408962),(719,180759195041015678651917811721),(739,436896998315434013),(749,563012081197359145),(758,1841997538375368710),(760,1837526928123854914),(761,1769972933713297474),(762,824241753258901528),(765,563012082002665501),(766,1751958535203815490),(767,563003285440004155),(769,1806001730732261442),(770,14499438098204019703812),(771,14794586003383372529668),(772,2150158272886626212480041504374800),(773,262470491963644309505084358662),(774,15089733908562725355524),(777,14462819345579271913478),(782,216061149208610),(785,218260172464162),(786,3187039),(787,4612122914324044161049),(789,3252501),(790,237703832053155936910962720774),(792,3252503),(795,10201096245),(803,3350817),(805,3252517),(806,2292174755704602402217194485432326),(807,21103786612795120378584834491535310854),(808,10967348041037323117371441203246055428),(813,572025878663045180),(814,3219773),(820,508967237542551600),(821,3350845),(827,3219805),(828,50583374045252),(831,3252551),(832,2875719),(838,414377899861417989),(840,46733271146515),(842,119688268377364150849388604),(844,563012079385419817),(846,102266795630643),(848,20771479569276702250084003486514790406),(852,970583378695953333385852747782),(854,89070240825396),(856,4686017983609291055126),(857,89070240825464),(858,158470228893074475671022075910),(860,89070240825468),(861,68726725288027),(866,2555858464787801225028059822866436),(868,89070240825428),(870,68727530332221),(872,262470491963644302907209203716),(874,128657491853396),(878,14794797680813739851782),(880,237704134801187234674385322008),(884,32439150026777),(887,572025879736844333),(896,238715522013962265),(897,166075409153967171469554371470837933981700),(900,4612194978516494032937),(902,563012083210649645),(915,508946892819054609),(933,995342252396421145),(936,102260219027509),(953,238718271061565460),(969,562979093835259945),(981,14647012061241271173124),(1011,864791188107345973),(1020,69822948237350),(1025,10846928736112460767240),(1034,387348603703902224),(1036,247722721268752392),(1042,46733271146501),(1044,128657491853432),(1053,68725584339012),(1058,4362575901),(1060,122608030015634),(1062,3136275284443231682585),(1094,163423802844805316831514509316),(1096,8117405149934025383994),(1100,4169401049959085973529),(1103,32989040254996),(1104,106115422937258),(1105,14647012050793696116740),(1107,562997787881611289),(1110,270245118056177705),(1116,563017029335351325),(1125,47834460618772),(1127,963872580610531381),(1128,30240126828564),(1129,563003285440004116),(1130,68725651234869),(1132,562985691106394132),(1135,864774695432921112),(1136,869297544769233046),(1148,68725181423645),(1153,4169292952571235082265),(1163,531476438915391510),(1164,2150098839976533167854894152990724),(1166,69827377856572),(1172,102262970523709),(1173,4612100396326377136157),(1175,25692736069540179337207812),(1177,10773146265066383122436),(1180,106115422937242),(1183,968375087236694169),(1184,508960089106333704),(1185,32439150157865),(1188,328785314464317460),(1194,382835108740366361),(1195,562996686222671901),(1196,32439150026772),(1199,328785314934104084),(1200,3579051196402905620505),(1208,508960090381426720),(1211,50583374045204),(1214,2576128491667288936085706539925510),(1224,68725181472797),(1225,414377898519330836),(1227,4169401049958951755801),(1228,128657491853364),(1230,67626139820052),(1234,382835107532316680),(1235,436889300727308305),(1237,35738087759892),(1242,68725986779165),(1246,391843405828882440),(1247,382836206641291283),(1249,14351864145614343290884),(1250,328789163828871193),(1252,508942496047751215),(1253,572025880072405054),(1259,69827377725500),(1261,508966138030923824),(1262,69827377856604),(1264,563000536661000252),(1265,563000534983090216),(1267,563012082002788397),(1268,436871705521192977),(1270,995415928669397190),(1271,121508988199065),(1272,680108421227929685),(1274,414377898519330841),(1276,61026049794084),(1279,563017030879158357),(1285,53332488216599),(1298,382838957232504857),(1300,562996686222499865),(1304,562996686625349657),(1306,414379000178581529),(1309,436895898602283033),(1313,7305658320554302554174),(1322,508942496047636512),(1323,572022027821768727),(1326,128657491853352),(1328,14563868769),(1331,572022030372134943),(1336,572024230804463647),(1344,990894183341555836),(1347,5704802324),(1350,58156300983702769641159037277811490836),(1351,508960090515644448),(1352,46734747738132),(1354,310774765319299077),(1355,34155733401252738070028296),(1370,328785315336847385),(1372,11419241684852220941214465093333099373848063688708),(1374,307041169819196846699693965332),(1378,26391030816776),(1385,119988322837214792702394374),(1386,1153027620230922289),(1389,68727060914236),(1390,184663529318678545),(1401,100063477383175),(1406,563017031214604365),(1410,508936997617082376),(1411,328801260268757017),(1412,436879402505281544),(1427,68725987041340),(1435,3209981194294838632456),(1440,62129654865929),(1445,436895897126084637),(1448,35666890761363059643064389),(1451,563009333223923732),(1455,508942496182009897),(1456,4612194960923569856553),(1457,105557210341405),(1458,83566440718357),(1462,101167352012950),(1468,572025879736582189),(1476,119988322805682997972582406),(1482,436871705521209361),(1490,50583239335955),(1491,414377900465627161),(1496,4362502193),(1509,572025878662783005),(1515,572025878662717469),(1519,238718271061565469),(1520,10323059685930748125403900486127811574508193628164)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2371750 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37a097c02f036d 0x5be200816705ba 0xb6408f80511379 0x6b422f411f81ca) (w 0xafc5f040998132 0x70e0d2823682ff 0x59c0b781fb0819 0x7041b181b0839f)) (q (w 0x842ab89a51146 0x4ac4f48225043a 0xc4205402181ca 0x132451d8993133a) (w 0x4c06e800f013e 0xda41b58540801f 0x5c02c81470776 0xf4411a8246813f))) (q (q (w 0x3b44d540dd8472 0xd84047808100c2 0x7a60af82ca80c3 0x61a14fc0d10321) (w 0x3cc0c342cb84c6 0x9f4014819301ea 0x91c0af833504c6 0xb2a0c3c1f70796)) (q (w 0x58c270838300c6 0x194252802902ce 0x2fc56d86d080c7 0x1fc12f8382817f) (w 0x9f60b3815f09c2 0x1402165c19706f1 0x71e29086a5038e 0x75c0ed83230949)))) (q (q (q (w 0xaf40b186ac85c3 0xc4616386e08603 0x75e0eb81db00fd 0x9620a3c017028d) (w 0x34419641db862e 0xc5c0d183ce84b3 0x2d2191c2070406 0xb7407981431092)) (q (w 0x8da05ac065094a 0x7fc1e8432d83c2 0xb7406584a48663 0x28d443240cb80ca) (w 0x8da19cc86f0f76 0xd545a542378366 0xd0e3d381131016 0xb840fac1f503ad))) (q (q (w 0x3ac264899285c3 0xd260f08470868f 0x1aca1a5c1970969 0x18c0eb434d80ce) (w 0xaf435c80f303ea 0x282c2798916869f 0x3d407986b286c3 0xd9615e82e106c7)) (q (w 0xf3c1e681b50149 0x2960d281c30472 0xf341ea81fb0371 0x6e40f683ce836b) (w 0xf440f682f886db 0x8dc2b7870d0566 0x64217cc1a50386 0xf4045815503a6))))) (q (q (q (q (w 0x24c22d408b8796 0xd7c0dc83ab0772 0x1fcc16281d682ab 0x7ec0eb41d385b6) (w 0x5a41a68028858b 0x9dc12382d102be 0x9dc1b6824682d3 0x60419a41b5836a)) (q (w 0x644033830085a3 0x3840a8434d894a 0x5462d682d90506 0xdb607d86b10be9) (w 0x1b4431d8159137d 0x171418741598c06 0x16d430989ca861f 0x27b413a849086df))) (q (q (w 0xdc60fc80f884eb 0x1f6402881a7082d 0x89a1bec82b107e 0xb240dd42278212) (w 0xddc52b82e68377 0x28409c42e78a7e 0x28610981211682 0x64403381630d91)) (q (w 0x5b43594121894a 0x644033816302ce 0x2444df4213894a 0x91a0acc6d102b2) (w 0x8cc1d541e983d2 0xd8c10943838c26 0x24c0194385857a 0xb7c06d82f48067)))) (q (q (q (w 0x8c4171855485bf 0x21a1c5c6311146 0xb44111438d80ca 0x91c043807f04be) (w 0x2ba03fc1ed03f6 0x1241fd42238aee 0x77435282ce84bf 0x7761f688150cfe)) (q (w 0x22642b7854f049d 0xafc41f846b00a2 0x157c01142cf90fe 0x157c2c742d1834e) (w 0x81c09743938ae2 0x61612e8184825f 0x1fba12ec07f0721 0xe5601b87d500aa))) (q (q (w 0x22b212ec29704b9 0x7c5694397884e 0x2b6c22486950e06 0x159c186401f85d2) (w 0x1cdc02c88088733 0xd4c59381ea8737 0xe76110808083d7 0x1c743d689970f71)) (q (w 0x1c438f439f8ec6 0xe865b181cc80e3 0x27742b2855f04f5 0x69406e427b88a2) (w 0xebe10180dd840e 0xece3ec839d0efd 0x5021cec39d0ef9 0xa3c3b24141862e)))))) (q (q (q (q (q (w 0x1e8c24787a4851f 0xe561ca887e876f 0x1c743d689610ec5 0x3424a43c18f66) (w 0x91c055400d8a1a 0xc6c5308297001a 0x4c09687d8801b 0x60414440139796)) (q (w 0x7b41238265096e 0xa3c00981cf0002 0x360068071037e 0x1eb43b188990f71) (w 0x48c3d240138e3a 0x2ae3d987bd0f46 0x2f5c00581670351 0x7ac397400b8f7a))) (q (q (w 0xb643b9412d822a 0x1ce43ec877f01ca 0xdc31b812d10ce 0x1ea400580aa8303) (w 0x1d42005c00d0302 0x362dc891d13fe 0x2ae3d9857f0f79 0x1fc18d82970721)) (q (w 0x1fa20d4c00b02e2 0x7ae25c80b911aa 0x20fc346804d0a75 0x1ce43ec87f30efe) (w 0x9d41f481eb10ce 0x12e41d68a61076e 0x16b40d485430016 0x219c51a8870809b)))) (q (q (q (w 0x13403881bf03d6 0x2c25c83ad0352 0x2ac2b387b88017 0x604038c7bd009b) (w 0xba4168400b8016 0x277401887b90303 0x1d8c3d684c70b72 0x1ef43d187a90dbe)) (q (w 0x120425185ad0f66 0x21fc0d380988353 0x219c41587d90efe 0x6a401b81cf1796) (w 0x8a0d4c4a3063e 0xa6c2a487b905d2 0x2ac15185290f5a 0x1e8c24085ad0ff2))) (q (q (w 0x1ecc26386df0f52 0x73e3d287bd0b72 0x1f8c14681a70045 0x7ae01b87c10ece) (w 0xd0402a865b0f9d 0xba4006855f03d6 0x16b401b85430b72 0xfa41218940801b)) (q (w 0x13a41d8849905ea 0x171411880fb0676 0xa341bb84e30642 0x20fc3f987f90a7e) (w 0x3443387d90efe 0x1a742a18037072a 0x7ae24085ad039e 0x184c35482230be1))))) (q (q (q (q (w 0x19fc1f689a7028a 0xd64332865d0cd6 0x1d8c32d85b90156 0x1e8c3d486df0f5a) (w 0x2ae2d687b30f7a 0x27740b281810035 0x1bec3e78775106e 0x12e405c85b9102e)) (q (w 0x128c18f81710156 0x3d40fe4145875a 0x514136802901e6 0x27bc0b884b3057a) (w 0x128c24081eb0352 0x1c02940f58016 0x76424f865b0682 0x3d607a8053837e))) (q (q (w 0x174c17984b9053d 0x7dc0b387cf05b2 0x16e41a98bcb0cb6 0x5c61a88b4a828b) (w 0x644068809705e9 0x167c1d2409782ce 0x6c15f82ad0303 0x12e40d881650efe)) (q (w 0xb640b881f7012e 0x219c41587d9107e 0x1fa200dc071028a 0x205c37d87cf0306) (w 0x1c61a98bcb0cb6 0x1f643f981710305 0x1c4433870f1056 0x6e251801b039e)))) (q (q (q (w 0x76424f83530cb5 0x2c07a801b037e 0x1f427680788017 0x1a34060827b0156) (w 0xf04263865b174a 0x1ea436f87ad0ec6 0x16b43d9871d0f46 0x6c5e5825c8037)) (q (w 0x6e18d831f075a 0x1444f4835b02a1 0x1ef441f877f01ca 0x1c3c39c882b0fb2) (w 0x6e240801b10ce 0x1e940e784ed09c5 0x1543f440718f46 0x54203cc0370f9e))) (q (q (w 0x1c843e087670862 0x1e426388d50362 0x1f62d680370a86 0x38407289e90a75) (w 0x1ce43ec87f30efe 0x150c038807d10ce 0x2aa00dc5ad0036 0x1ecc36f85ad043e)) (q (w 0x69c21a82a680fb 0x1f43dc813f0abe 0x1d8c26389ff0062 0x1ecc3d187a90dbe) (w 0xc62dc83ad0b5a 0x11440d383930045 0x218c17582e9051a 0x1bec3e788370eea))))))) (q (q (q (q (q (q (w 0x16e40188007102e 0xc618f812b0b5a 0x64c0b681630329 0x6627080190612) (w 0xce1af8033010d 0x19a432785490679 0x6420f803315aa 0x21fc09f828d034e)) (q (w 0x16b40fb826d052e 0x1dfc433882b0e1e 0x1cc1c14019907e 0x85410e80990206) (w 0x1dfc00c83470992 0x1c3c41587d90f7a 0x2c18f803110ce 0x32005c01b0902))) (q (q (w 0xdc2a18079027e 0x4fc0f5400d8b5a 0xdc1ca800d10ce 0x12042d680710a86) (w 0x1eca005c0530016 0x3640b86fb025a 0x1341a9865b08c1 0xab414681808033)) (q (w 0x1dfc3de882b057e 0x88416f883f10fe 0x219c3ec87bd0efe 0xd0a005c00b0032) (w 0x2c00cc08500ae 0xfcc58281168017 0xe7c1e080130e3a 0x1d8c36f87a90f66)))) (q (q (q (w 0xc0a009c7ad0f72 0x19043348373053a 0x63c0f182330572 0x6e4a089a70092) (w 0x191c135807303c5 0x6c1f686850cfe 0x9840bc8b268063 0x163c15c85650046)) (q (w 0x69401e856f0cd2 0xc44da84350f4a 0x13a40d080130256 0x25c422881f10a42) (w 0xbb41d684810f5a 0x1d8c26386df0f52 0x20a009c7b90f66 0x1cc4fc829d1266))) (q (q (w 0x1afc32586690af6 0xf842f985930c9a 0xd8401387ad16a2 0x7c43da89770cf2) (w 0x1ea417687b90026 0x1ecc3b184c70dbe 0x133c23b40138f7a 0x1aec22685a10b26)) (q (w 0x7c42ed89ff16ae 0x4c3dc85670e12 0x1ef43d48763098e 0x2c140ee40138f66) (w 0x114402888991612 0xce15e81208047 0x1fa43a885bf003d 0x1b2200fc6fb102e))))) (q (q (q (q (w 0x7c15e803301e6 0x1a6425c84bd0612 0xce37d8817011a 0xc42dd855f0b9d) (w 0xcc4b885210342 0xeb4011872f03ee 0x114437d8817011a 0x2e54104404d90c6)) (q (w 0x122c1838b37137a 0x205c16c80e100a2 0xae419240538902 0x69401e856f0cd2) (w 0x14843f4810109d2 0x7dc01988d512e2 0x114402680530e5e 0x1dd4431808d106e))) (q (q (w 0xbb41d688170df6 0x2ca019c00b0026 0x2e43f780a300fe 0x7a4059403d875a) (w 0x132029c1f7009b 0x1dbc0d289710382 0xeb405c84c70ece 0x14840d08030809b)) (q (w 0x1f8a038c45112e2 0xeb405c872900a6 0x16c0a5872080fb 0x2b40f4812900ce) (w 0x2cc0c884a5093a 0x25c403881c10902 0x3b4072815500fa 0x7c4026825301a2)))) (q (q (q (w 0x91446a841d007a 0x2e447c80370362 0xbb41d68033098e 0xce005801305b2) (w 0x7dc0d281e9069d 0xdd40ce8a8e809b 0x33c2c7405b835a 0x15342d5406788ae)) (q (w 0x1c6033833d0a96 0xc8402d850b08de 0x7dc184804d0fe6 0x1c3c16c80230e72) (w 0x12e443f84511056 0x1f643384c50976 0x1fcc190805b00e1 0x1ce40fb8309009a))) (q (q (w 0x131403e8463023e 0x1c3c16c84b90976 0x21fc22888671056 0xfb43408500809b) (w 0x8c018801b080e 0x8e031827c8037 0x8e401484a5078a 0x19a2018c26d030e)) (q (w 0x19c164833d0a92 0xc43f983210d6a 0x34407683e102aa 0x25dc33c84eb0e72) (w 0x6b400d8463023e 0x25c429081c109d2 0xb641d6804d0362 0x1144433882b0e1e)))))) (q (q (q (q (q (w 0x71c4b8401b90fe 0x171c264843d042a 0x1c3c43f84510036 0x1584362401b90ce) (w 0x5fc13c821b0466 0x21fc22882bf055a 0xb7c468895501da 0x20fc00d8221115a)) (q (w 0x219c387882b0efe 0x2c00982d90066 0x14c38f401385da 0x94c3e080e5034a) (w 0x139c47c87d511aa 0x1e8c3b284c70172 0x1f3c37187c50fb2 0x2e1d6800b0026))) (q (q (w 0x62009c221068d 0x184c19d400b8016 0x25c40e083908037 0x1fc441e887d052e) (w 0x1cdc18d8a310c4e 0x1eec4418865098e 0xe3401440318016 0x5a2014c1670666)) (q (w 0x1b4143828904c6 0xa6109802909c2 0x7dc01482bd06c5 0xcbc26388d50fe2) (w 0x2c3eb888310ca 0xb6444180310f26 0x2c3be87d70f76 0xf2c13b81d68053)))) (q (q (q (w 0x69441e89710382 0x105451883550fe2 0x219439b84c710fa 0x1eec18d82ef0016) (w 0xc6005877d0fae 0x5a410980230665 0x7dc0d282bd06c6 0x1fc41a0822e8047)) (q (w 0x2194413870b0046 0x2194197888310fa 0xc43be87d70f76 0xbbc00588830052) (w 0x1df444187d70f76 0x9cc43e40238016 0x1f5c413870b0efa 0x1eec44180231012))) (q (q (w 0x1072005c00b10ca 0x8e51287250d9e 0x14da014c571016d 0xee42ef809303be) (w 0x1e9a018c35f010e 0x15ec209403384d2 0xdac35f86a10c16 0x13656d81470be6)) (q (w 0xa8415783890669 0xf2c12381e902be 0x157c2b8859080a7 0x9dc04381e880b7) (w 0x1c605c80b300cf 0x3cc35c8263050d 0x1f61368309094a 0x20e15082af1331))))) (q (q (q (q (w 0xfb405b85870941 0x164c301867f0d4e 0x2bf42e88adb04ae 0x92445140938b72) (w 0x2c1c25083e308aa 0x199432e867f07da 0x1441ad809306b2 0x12c316407780ee)) (q (w 0x26f409b84fb01c6 0x69c03b8105087e 0x1ea41d682ed0f72 0x1ecc028835b0dbe) (w 0x12e3d187630e3a 0x141426184bf02b1 0x20643dc82bf0dde 0x1440258123099a))) (q (q (w 0x1ea43d1800b0e3a 0x1eb43d985b90dbe 0x97a025c7bd0ec6 0xb94303407787c6) (w 0xb9407f409385c6 0xdbc2f681ab060a 0x161c1fe804f0c26 0x1a8c1f680b700ee)) (q (w 0x164c2f985f10cfe 0x69c2e88adb04ae 0xa204bc5b915fa 0x142b98623080e) (w 0x18941f680770716 0xd6433286610cfe 0x94204bc5b9012e 0x232c1ff80250b1a)))) (q (q (q (w 0xc0a04cc3e30092 0xb8c11887270c26 0x18341ee85728147 0x10242f880990146) (w 0x174456d82570be6 0x180a055c5b915fa 0x26441d81bb0036 0x6e2dc8afd07c6)) (q (w 0xc142af81bb0c25 0x181c2d581090c46 0x1974051801b0126 0x2ac1ac86650cce) (w 0x6e2dc809708c6 0xef41f180bd074d 0xc3c1ee84091076 0xcec52b80c30462))) (q (q (w 0x6c1bb853f0ff2 0x1ea41d687b915fa 0x6e3d985b90dbe 0x13ec1c583ed00ed) (w 0xf7433f836f0ae6 0x11f420485930be6 0x6ec261821b097e 0x1ee42b382bf0dde)) (q (w 0x12c095801b099a 0x1ef43d687630b72 0x1ecc3d187a90dbe 0x14a00dc2ed0016) (w 0x1cbc07082830062 0x205c0ff82ed0636 0x1b22018c7750f9e 0x277415e84b90612)))))))) (q (q (q (q (q (q (q (w 0xdfc0e8404b8aca 0x15c419d81bb016e 0x14e2dc84070abe 0x162c2ee84a909f9) (w 0x18741fc86ab0b56 0xdfc30988150bda 0x23440228027078e 0xc024822504a2)) (q (w 0x17a001c1a705b2 0xb240dd80a70aca 0x155c0f3804f08aa 0x27202fc6190c86) (w 0x12c120860b009e 0x228c2d580bb08da 0x16e437d88170c46 0x12c002838a8097))) (q (q (w 0xc1e3837f00be 0x205c42f849b00a6 0x69c2dc82d90df6 0x19dc26b40038256) (w 0x17744ee861309ee 0x112c2c5858d015e 0x2344022802707fe 0x16e4024822504a2)) (q (w 0x42c025805e804f 0xb641d583b90462 0x1bec013812b034e 0x87407888d0808b) (w 0x17c315804b000a 0x69c16c804506fe 0x1637d80270256 0x6ec26b86770c25)))) (q (q (q (w 0x100c2af833b13ba 0xc40018005080e 0x20dc2dc807910c6 0x1bec3e788670eea) (w 0x7fc1d682ed102e 0x722001c01b0016 0x126c284811b0312 0xf8c07688ca800b)) (q (w 0x8c410e824a804f 0xc402d86228063 0x118c2d5802700be 0x69c0958005119e) (w 0x1f8c3b38001045e 0x2bcc02a803d00ce 0x9dc1238199059a 0x16e405c80b30566))) (q (q (w 0x1616c81ff075a 0x384141835b06b9 0x9e16c8051144a 0x1ce403e84190925) (w 0xeb418f826d004e 0x9e415870f03fe 0x894233891905cd 0x8c41d888d1157a)) (q (w 0x1fe4271833b14ae 0x1fcc1bb85c50a7e 0xb6443f81a7004e 0x1dfc41f882b0e1e) (w 0xbb400d8003000a 0x19c3e040058016 0x1d9405c842f0166 0x1437187c50fb2))))) (q (q (q (q (w 0x2c0ff83ad0006 0x84443340038036 0x22b422940058f9e 0x452013c35305b2) (w 0x9e01386e30f8a 0x3ec08583190295 0xdfc0628091035e 0xe942cf8043035a)) (q (w 0x7fc43f82bf055a 0xb7c39c883f1056 0x2344068877f0442 0x1dfc16c822112aa) (w 0xc00280270fb2 0x1e9a001c00b0036 0x432002c0850056 0x2134193401b81da))) (q (q (w 0x2a32013c1c103f2 0xd6c5c482ff0d4a 0x2554127894901fa 0xacc0728051023e) (w 0x9c07c80b3064e 0x1da416c85b906a6 0x202c0e684690ff6 0x1a43e187f70dd6)) (q (w 0x2c0018085000a 0x85c0f7400385da 0xabc4cc802b83c2 0x6e419840318542) (w 0x81c11a80cb048e 0x50c0c6404383fe 0x11602185150a36 0x3740da831b0062)))) (q (q (q (w 0xc600581ff040e 0x159c21082f90f49 0x2c10380310f72 0x12607986ac8063) (w 0x12e15e834d0612 0xa8415783491331 0x7e40b987a50096 0xc43d3807b0066)) (q (w 0x1ecc3d187a90f7a 0x1452018c0030016 0x14e0ff82070086 0xabc24980b90da9) (w 0xac02280558542 0xeb406e81b50636 0x11600581ff040e 0x16e3b282d908a5))) (q (q (w 0x118402d8699072d 0x2b4169405b86a6 0x124c0688237094a 0x7bc46881a50662) (w 0x92c138822d0fe6 0xb6411082bf115a 0x16c3ec877f10fe 0x2c10381ff008a)) (q (w 0x3e2022c0310006 0x8ba02dc1cd08d2 0x13202fc7c50fce 0x12344e4823f04ae) (w 0x1da43b587650ede 0xd6c216404d810a 0x14414180a1077a 0x1c8a03bc01b01ca)))))) (q (q (q (q (q (w 0x11a43fd807706e2 0x1de04287f7039a 0x203c277825b07f1 0x27241b583d907ae) (w 0x5c5b0827314aa 0x17c0428077003a 0x9fc0428037009a 0x1adc2a4856c806f)) (q (w 0x96c4e185950262 0xda41b580db09de 0x6c1dd809f043a 0xb1c040814705e6) (w 0x1dfc16c801d002e 0x20ac3ec880b107e 0x21413f80370e1e 0x73401b83b28037))) (q (q (w 0xc4022801b077e 0xe2a001c00b0006 0xef423f859307c6 0xb2422a80a68037) (w 0x12bc27c8557009e 0x5d41c5859308ca 0x6c074817902fa 0x1b4200dc5b909a6)) (q (w 0x120c018c5f30146 0x19e44bb83e302ea 0x159404a801b08c6 0x3643dc81a70abe) (w 0x1d8c3d689d713ba 0x1ea43d182ed0b72 0x1ecc3de84d30dbe 0x7cc06e401b8006)))) (q (q (q (w 0x6942fd8237006f 0x1ecc26989910f4a 0x9fa022c7b9040e 0x6c02287a70886) (w 0x1e8c3d486df0f7a 0x218a00dc0030016 0x205c37d8775011a 0x31a026c8f9008b)) (q (w 0xaec081846702ee 0xb6407583b90c26 0x15cc5c486a4809f 0x17042a4854b016e) (w 0x53c2cb405f867a 0xc203bc4470112 0xad41bf81070676 0x13c03b852709d2))) (q (q (w 0x1304268805f0376 0x89444f803f0972 0xb6407582f5043a 0xf84014803080bf) (w 0x10f423f80d90d4a 0x126c02f816b133a 0x3ac17a82250902 0x17041d4402985b2)) (q (w 0x89c0274031867a 0x2a4426080310376 0xa4438846312ee 0x69c1be87390406) (w 0xbd4112821d10fe 0xb6441f803f113e 0x1f64405877f01d6 0x134433870f1056))))) (q (q (q (q (w 0xc176800b00d2 0x62c02240298036 0x8bc3ea403186aa 0xc437187c50eca) (w 0x70a018c355008a 0x81c3f980370366 0x219c0c58b63067e 0xb645ef80310fb2)) (q (w 0xa401887d90efe 0xe00580030036 0xa2200dc2af14b9 0x324136802980ce) (w 0x7fc150816e8063 0x2194005879312ae 0x1f5c3be82d90a62 0x3ba027c0030f76))) (q (q (w 0x17e3f883770f26 0xb64413870b009e 0xc3dd87d70efa 0x19414282dc809f) (w 0xe4403383cb010e 0x99c092833680ef 0x10dc21d83391052 0xe4403b84b9055e)) (q (w 0x13c3c987370636 0x219416c895703fe 0x14c43dd87d70efa 0xa0203bc00b0006) (w 0x84c033836304c6 0xd8c0b4828080cf 0xabc414826702da 0x255c0ff807700ce)))) (q (q (q (w 0x14c4432800b0f26 0x1eec3eb877d05b2 0x1df402f804f0006 0x209c38587bb05b2) (w 0x13e00188830fae 0x17e103831b0149 0x17c033ca310fe1 0x1cdc027800b10ca)) (q (w 0x6d202fc0030f76 0xbbc1018207016a 0x6cc0d281b90efa 0xbc15082550472) (w 0x1eec02782070fae 0xbe001800b00be 0x14c0a1815b1051 0xc1d781b50056))) (q (q (w 0x2c101804f040e 0x1f5c3dd877d05de 0x14e017800300be 0x14c157802b1051) (w 0x2c1038003005e 0x1f5c3dd832f009e 0xae00188651106 0x1843f8811506c9)) (q (w 0x1f5c413870b0f76 0x7439b888310fa 0x13c432802b1012 0xbe00582a10006) (w 0xbc029c2190f75 0xac40488650fae 0x13c1a4402f8006 0x1eec03087f1073a))))))) (q (q (q (q (q (q (w 0x21f4432870b104e 0xac40488830fae 0xe741c2404f8006 0x1fc40278829055e) (w 0x209c38587bb00c2 0xbc441887d0fae 0x202400e873703f2 0x2c00188650056)) (q (w 0x2c02987d68017 0xc015880910ca 0x2e1c384b48007 0x87406984cb017d) (w 0xbc417989d7004a 0x1fa4397875105b6 0x1bec43387b30eea 0x4cc433401d902e))) (q (q (w 0x27d4112800e804b 0x1c3c3de87390efe 0xd4c003400f8992 0x1d44593801c800f) (w 0x72015c8670f66 0xc00c800b0946 0x33413d87b8803b 0x91438e87630f5a)) (q (w 0xa2c000402f898e 0x1f8c3b3872100a2 0x11c01780b90682 0x1dfa027c5b9037a) (w 0xbd443f80d70042 0x1fcc07282db14ce 0x1c3c41587bd0e72 0x2c00e8021809e)))) (q (q (q (w 0x762d680190006 0x276c54a855f0481 0x218c56a82eb132e 0x1b5420f807f052e) (w 0x1cbc3ba812d06f2 0x1bec43387b3106e 0xe1c00e85ad102e 0xba00ec0190006)) (q (w 0x1e2dc8047000e 0x884159826d0511 0xc541168ab5049e 0x394028894901f6) (w 0xbe39c883f0efe 0xe1c00e80070f7a 0xac003c0190006 0x1e2d680070042))) (q (q (w 0x9141e08bcb001d 0x1e00380250992 0xe403a86a30479 0x4542f9815d006a) (w 0x10ac2b184bf0c6e 0x16e42d6830d13ae 0x28c43b3400f86a6 0x6f405c80010e32)) (q (w 0x7603680288033 0x7fc1bc86d500aa 0x11843d9800b070e 0x860de88670f66) (w 0xde44cc82af0039 0x76005838703fe 0xe041618ac51571 0x1ee42b382bf0dde))))) (q (q (q (q (w 0x4dc06a80e314e2 0x8b418a80fb1292 0x14400e824d099a 0x1c743b187ad0b72) (w 0xbec3d486df0f7a 0xe1c18f81bd0b5a 0xe64007401d8042 0xbc0ff81bd00e2)) (q (w 0x3e1c38021003a 0xffc09e858d1589 0x3f4304401d8262 0x16ac164846508e6) (w 0x2234106820f158a 0xdec40a402180a2 0x12842ee85df12fa 0x27142c685890592))) (q (q (w 0x1ee406b801d0042 0x1a344cc81310a8e 0xabc4ee805d174a 0x14400084b90542) (w 0x1e943d685b90ec6 0x1ea436f87bd0e3a 0x3c0ff85ad0f66 0x275c25c8204803b)) (q (w 0x2a0200cc0190ea2 0x4d44978ba70972 0x2554112821d01fa 0x39416d877f00a2) (w 0x219c39c87f3107e 0x7fc007801d0032 0x3e003800305f6 0x2cc07d82b30625)))) (q (q (q (w 0xc7402880271292 0x39408a87fb0ed2 0x1e9c19387f70dd6 0xc00780851016) (w 0x1eca003c007037a 0x1b743dc400f808a 0xec0888ac50c66 0x252407e88a701b2)) (q (w 0x1d8c243868d00a2 0x1ea436f871d0f5a 0xbec00784d300de 0x24bc0bd8650801f) (w 0x93c112821d0572 0xc54116887f156a 0x257c07e813501f6 0x1ba43f9838715ba))) (q (q (w 0x20fc3bf8b6500a2 0x1c3c41587bd0e72 0xc17d800f10ce 0x1bc3d3400f800e) (w 0x1c00780851016 0xb140384007837a 0x394129400f875a 0x3c39087670dce)) (q (w 0xbe406e400f807a 0x1ee44cc82af0002 0x660ff82070ec6 0xa5411a80150555) (w 0x68c16082391142 0x8c16d8891040e 0xd4c1d680b903fe 0x24e416b8300802b)))))) (q (q (q (q (q (w 0xae454b401d83ae 0x16fc4ff855f022e 0x25c40e5801d0f4a 0x1b7c3d483ad0f72) (w 0x763d984c700a2 0x7600e87090f71 0x4bc103832d0031 0x1c743d68763003a)) (q (w 0x3dc03140198346 0x7ec13b82d702c6 0x7a00ec1d71272 0x218c00e8751164e) (w 0x7600c88370eea 0x7426388d5001d 0x1b3a007c0190c6e 0x3c096800d0c4e))) (q (q (w 0x6da006c0190c6e 0x81c00180dd0086 0x54230400f83fe 0x81c1968055001e) (w 0x68c1d68019001a 0x1e92006c003000e 0xa543da40159322 0x121c1e0820712ee)) (q (w 0x68c3d9871d09a6 0x1c006804d0006 0xc4497874a801b 0x74c17a8225043a) (w 0x219c39c80e505f6 0x14409a80fd059e 0x39441f895f0382 0x1ce43de877f10ce)))) (q (q (q (w 0x20fc481800e8033 0x21fc196877f0926 0x1c0d18019040e 0x3439c87bd0006) (w 0x1c040d980368033 0x1ba410387f30582 0x6441f877f12c2 0x3443387bd0e72)) (q (w 0x1c62006c0070006 0x15c089401988ea 0x407d8290803b 0x257c23489490382) (w 0x214019805901ca 0x237c367822e8003 0x18dc18e80190002 0x1c00182a904fe))) (q (q (w 0x340428033024e 0xd7c06880088003 0xa92003c0ef05e6 0xeb4059800984ee) (w 0x15bc22c808a801b 0xa4c06880110f4a 0x68c0fb831716ae 0x131c3dc85670ec6)) (q (w 0x360fb800c8023 0x1ee414b870903b5 0x1ef400080030ec6 0x1240a640198f5a) (w 0x47424d8b6d005a 0xd7c253810e803f 0x1e9406b80090796 0x2bf436f87a90846))))) (q (q (q (q (w 0x1ed42dc87b30b5a 0x8618b81f7003e 0x1e944be89f111c1 0x159c16184c30aea) (w 0x8415f870d0456 0x1ee457e801f0f6a 0x1d8c3d685b90032 0x1ecc3d486df0f7a)) (q (w 0x40fb8003062e 0xa5c0ed40198b5a 0x1182010c003003f 0x16e40108353008e) (w 0x7a010c0190002 0xdb447087f31286 0x4ac01088670efe 0x640008003062e))) (q (q (w 0x1fa416d8006803f 0x205c37d87750ea2 0x1e0fb8423001a 0x452006cb790ef5) (w 0x3434c87071046 0x1e003835308c2 0xf7c1af830b1485 0x1fcc08e83cb0b8a)) (q (w 0xbf4211814904ee 0x7c00382a510fe 0xc18b85ad0032 0xf2a003c00103ee) (w 0x68c0fb83170012 0x1ef4008800d8006 0xc00080070f66 0x131c27389e28023)))) (q (q (q (w 0x21fa00cc35308c2 0x44006801905fa 0x360008003000e 0x68c0068207079d) (w 0x418b81f7000e 0x108c3d240078006 0x134c4eb8357068a 0x112006c7b30f7a)) (q (w 0x342dc83551172 0x108c4ac87f28023 0x219c3bf80eb007e 0x4001800d0022) (w 0x108c00a400d800e 0x279c3dc40118f66 0x1ef4269801106ae 0x240b040118f66))) (q (q (w 0x11407588d30406 0xc8a004c355062e 0x2600880090032 0x1dfc10080130645) (w 0x34008800910ce 0x1e0008003000e 0x2600380690225 0x2400280690741)) (q (w 0x4ec0f24005800e 0x17f4204863f0cae 0x2b6c12b823f033e 0x12a004c3b514aa) (w 0x2449482cb0106 0x1ea409582fb0f5a 0x1045d881f90ec6 0xbdc00487ac801b))))))))) (q (q (q (q (q (w 0x10413f8bb1001a 0x1ea43de87a70ec6 0x26042812b05f6 0xb2c1a5801b05c1) (w 0x66c0ab8328801b 0x34400687670b7e 0x8a43d5820b11b2 0xadc324863b104a)) (q (w 0x1dac2fe86030b26 0x962006c0170d22 0x75c1228a8700ca 0x34117826f0fbe) (w 0x452006c01703f2 0x8fc006806b0ed6 0x5c1d18adb04ae 0x1cc04d8802801b))) (q (q (w 0x1814321865303ca 0x23c348819f1712 0xc441dd8225043a 0x1c3c415877f058e) (w 0x9fc02d8017001a 0xbec004801d03f2 0x400380850256 0x93a000c0050006)) (q (w 0xa7414c859507ea 0x7540e285bf0a6a 0xeec5af89e10ba6 0x211413f8bb10f5a) (w 0x1ef43d3876309a6 0x2604282fb0dbe 0xd9c12783f508f5 0x1a5c14e82990b2a)))) (q (q (q (w 0x71404780e70a6a 0xbcc1dd85a903aa 0x20ac3bf82c71356 0x15c13f88f90e1e) (w 0x240758b63039a 0x1c04280050002 0x2192000c00305f6 0x1600087371462)) (q (w 0x91c03182d701ed 0x24e419580df02c6 0x28a40e0838705aa 0x1402887f10272) (w 0x1df439b839b0a66 0x219441e87bb0006 0xac2002c0011106 0x131c3dd80030846))) (q (q (w 0x1400088651106 0x58c05884b0800f 0x1941b1833300c6 0x260eb82bd03ea) (w 0x22006c4c71255 0x17fc3f8800d032e 0x1c29888090d9a 0x1eec0018865000a)) (q (w 0xa22002c0011106 0x20a4157806d03d2 0x19c0ff800b06f2 0x1cdc3dd8003000a) (w 0x1bc000888310ca 0x443287bb1106 0x1c1c38066800f 0x1cdc43287bb1106))))) (q (q (q (w 0x3a003c0030002 0x81c1968829055e 0x4001812f0346 0x1eec432800711f2) (w 0x1e00280011106 0xc2412384370231 0xc5c00081410796 0x2600181db0406)) (q (w 0x2a4252843702a5 0x612005c203062e 0xd8c11d83f7127e 0x43c1c780650016) (w 0x40ed82070012 0x12aa004c003062e 0xc21187f10b7e 0x1fc41a080090002))) (q (w 0x1eec00180070846 0xe00280011106 0x2024366822f10f9 0x2194413870b0006) (w 0x444187bb0efa 0x209c3858883022a 0x87bb10ca 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h64 h84 h94 h100 h116 h120 h122 h124 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u115 := (R (R (R u116 (R (R Z2698 u84 84) u100 100) 116) u120 120) u124 124)
  have u114 := (R (R (R u116 (R (R Z2699 u84 84) u100 100) 116) u120 120) u124 124)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u122 (R u121 (R u114 Z2977 114) 121) 122)
  have u106 := (R u122 (R u121 (R u114 Z2980 114) 121) 122)
  have u90 := (R u122 (R u121 (R u114 Z2981 114) 121) 122)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u50 := (R u114 Z2541 114)
  have u118 := (R u122 (R u116 (R u114 Z2578 114) 116) 122)
  have u98 := (R u122 (R u116 (R u114 Z2581 114) 116) 122)
  have u82 := (R u122 (R u116 (R u114 Z2582 114) 116) 122)
  have u51 := (R u115 Z2594 115)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2371750 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4070 u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,Z801,(R u37 Z1875 37),Z3320⟩,⟨⟨(R u71 Z320 71),(R Z4164 u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1124 u82 82) u94 94) u118 118),Z2170,Z3647⟩,⟨Z497,(R (R Z1362 u28 28) u155 155),Z2408,Z3924⟩,⟨Z680,Z1574,Z2847,(R Z3998 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4090,(R u1 Z38 1),(R u1 Z38 1)⟩,Z875,(R u37 Z1906 37),Z3386⟩,⟨(R u7 Z342 7),(R u71 Z1161 71),(R (R (R Z2275 u100 100) u106 106) u124 124),Z3750⟩,⟨Z535,Z1449,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3944⟩,⟨(R u7 Z714 7),Z1595,(R u57 Z2924 57),Z4016⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4113 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z971,(R u101 (R u71 Z1997 71) 101),Z3470⟩,⟨(R u1 Z396 1),Z1197,Z2336,Z3821⟩,⟨Z582,Z1507,(R u116 (R u115 Z2627 115) 116),(R Z3962 u90 90)⟩,⟨Z758,Z1641,(R u57 Z3116 57),Z4034⟩⟩,⟨⟨⟨Z284,(R Z4133 u106 106),Z284,Z284⟩,Z1053,(R (R Z2060 u100 100) u120 120),Z3598⟩,⟨Z454,(R u57 Z1248 57),(R (R Z2376 u106 106) u126 126),(R Z3904 u90 90)⟩,⟨Z629,Z1554,Z2757,(R Z3980 u84 84)⟩,⟨Z778,Z1723,(R (R Z3234 u64 64) u191 191),Z4052⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4076 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),Z3324⟩,⟨(R u71 Z328 71),(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R Z2194 u44 44) u171 171),Z3663⟩,⟨Z509,(R (R Z1366 u28 28) u155 155),Z2415,(R Z3932 u120 120)⟩,⟨Z693,Z1581,Z2863,Z4002⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4098 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z887 u50 50),(R u37 Z1911 37),Z3413⟩,⟨(R u71 Z361 71),(R u71 Z1169 71),(R u37 Z2287 37),Z3756⟩,⟨Z545,(R Z1472 u157 157),Z2464,(R Z3948 u100 100)⟩,⟨(R u7 Z722 7),Z1604,(R u57 Z2928 57),(R Z4020 u90 90)⟩⟩,⟨⟨⟨Z157,Z4117,Z157,Z157⟩,(R (R Z991 u28 28) u148 148),Z2022,Z3488⟩,⟨(R u65 Z415 65),Z1201,Z2342,Z3854⟩,⟨Z593,Z1512,(R u37 Z2703 37),Z3966⟩,⟨Z764,Z1652,Z3167,(R Z4038 u100 100)⟩⟩,⟨⟨⟨Z291,(R Z4139 u106 106),Z291,Z291⟩,Z1064,(R u57 Z2076 57),Z3603⟩,⟨Z458,(R u57 Z1254 57),Z2382,Z3908⟩,⟨Z637,Z1558,Z2773,(R Z3984 u84 84)⟩,⟨Z782,Z1765,(R (R Z3259 u123 123) u125 125),(R Z4056 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4080 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u1 Z823 1),(R u101 Z1892 101),Z3351⟩,⟨(R u71 (R Z333 u69 69) 71),(R u7 Z1139 7),(R (R Z2217 u105 105) u123 123),Z3670⟩,⟨Z519,(R (R Z1390 u89 89) u123 123),Z2430,(R Z3936 u126 126)⟩,⟨(R Z701 u94 94),Z1585,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4006⟩⟩,⟨⟨⟨Z88,Z4102,Z88,Z88⟩,Z919,(R u101 Z1940 101),Z3425⟩,⟨(R u71 Z366 71),Z1177,(R u101 Z2304 101),Z3771⟩,⟨Z557,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2482,Z3952⟩,⟨(R u71 Z733 71),Z1609,(R u57 Z3003 57),(R Z4024 u90 90)⟩⟩,⟨⟨⟨Z161,(R Z4125 u120 120),Z161,Z161⟩,(R (R (R Z996 u28 28) u52 52) u148 148),Z2028,Z3498⟩,⟨Z440,Z1210,Z2347,Z3896⟩,⟨Z597,Z1517,(R u37 Z2712 37),Z3970⟩,⟨Z770,(R Z1656 u94 94),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4042⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4145 u126 126),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1076,Z2124,Z3610⟩,⟨Z462,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2388,Z3914⟩,⟨Z652,Z1563,Z2808,(R Z3988 u84 84)⟩,⟨Z790,Z1819,Z3300,(R Z4062 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4086 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z859 u82 82) u89 89) u113 113),(R u101 Z1899 101),Z3375⟩,⟨(R u7 Z338 7),(R u7 Z1146 7),(R (R Z2222 u105 105) u123 123),Z3742⟩,⟨Z525,(R (R (R Z1442 u84 84) u90 90) u124 124),Z2435,(R Z3940 u84 84)⟩,⟨Z705,Z1590,(R u57 Z2919 57),Z4010⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4106 u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u115 Z956 115),(R u37 (R u7 Z1971 7) 37),Z3445⟩,⟨Z386,Z1189,Z2329,Z3811⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1501,Z2486,(R Z3958 u126 126)⟩,⟨(R u71 Z745 71),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z3106 57),(R (R Z4030 u90 90) u120 120)⟩⟩,⟨⟨⟨Z178,(R Z4129 u126 126),Z178,Z178⟩,(R Z1046 u5 5),Z2033,Z3506⟩,⟨Z447,(R u57 Z1239 57),Z2353,(R Z3900 u84 84)⟩,⟨(R Z623 u5 5),Z1521,(R Z2722 u181 181),(R Z3976 u120 120)⟩,⟨Z774,(R u37 (R u1 Z1672 1) 37),Z3226,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4151 u126 126),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1091,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3635⟩,⟨(R (R Z491 u90 90) u106 106),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2398,Z3920⟩,⟨Z664,Z1568,(R Z2829 u51 51),(R Z3992 u84 84)⟩,⟨Z797,(R (R Z1841 u52 52) u164 164),(R (R (R Z3316 u120 120) u124 124) u126 126),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4071,(R u1 Z6 1),(R u1 Z6 1)⟩,Z803,(R u37 Z1876 37),Z3321⟩,⟨⟨(R u71 Z321 71),(R (R Z4165 u124 124) u126 126),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1125 u82 82) u118 118),Z2188,Z3649⟩,⟨Z499,(R (R Z1363 u28 28) u155 155),Z2411,Z3925⟩,⟨Z682,Z1577,(R u115 Z2850 115),(R Z3999 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4095 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,Z876,(R u37 Z1907 37),Z3388⟩,⟨(R u7 Z343 7),(R u71 Z1163 71),Z2276,Z3752⟩,⟨Z538,(R Z1469 u157 157),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3945⟩,⟨(R u7 Z716 7),Z1597,(R u57 Z2925 57),(R Z4017 u90 90)⟩⟩,⟨⟨⟨Z141,(R Z4114 u106 106),Z141,Z141⟩,Z973,(R u101 (R u71 Z1999 71) 101),Z3471⟩,⟨(R u1 Z398 1),Z1198,Z2339,Z3823⟩,⟨Z588,Z1509,(R u116 (R u115 Z2630 115) 116),Z3963⟩,⟨Z759,Z1649,(R u57 Z3117 57),Z4035⟩⟩,⟨⟨⟨Z285,(R (R Z4136 u106 106) u120 120),Z285,Z285⟩,Z1054,(R u57 Z2067 57),Z3599⟩,⟨Z455,(R u57 Z1250 57),(R (R Z2378 u106 106) u126 126),Z3905⟩,⟨Z631,Z1555,Z2762,(R (R Z3981 u84 84) u90 90)⟩,⟨Z779,Z1727,(R (R Z3235 u64 64) u191 191),(R Z4053 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4077 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z817 1),(R u101 Z1889 101),Z3325⟩,⟨(R u71 Z330 71),(R u7 Z1132 7),(R (R Z2195 u44 44) u171 171),Z3665⟩,⟨Z512,Z1384,Z2418,(R Z3933 u124 124)⟩,⟨Z696,Z1582,Z2869,Z4003⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4099 u126 126),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z889 u50 50),(R u37 Z1913 37),Z3415⟩,⟨(R u71 Z362 71),(R u71 Z1171 71),(R u37 Z2291 37),Z3757⟩,⟨Z546,(R Z1473 u157 157),Z2473,Z3949⟩,⟨(R u7 Z723 7),Z1605,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4021 u90 90)⟩⟩,⟨⟨⟨Z158,Z4118,Z158,Z158⟩,(R (R (R Z992 u28 28) u52 52) u148 148),Z2023,Z3491⟩,⟨(R u65 Z418 65),Z1202,Z2343,Z3866⟩,⟨Z594,Z1513,(R u37 Z2706 37),Z3967⟩,⟨Z765,(R Z1653 u94 94),Z3168,Z4039⟩⟩,⟨⟨⟨Z292,Z4140,Z292,Z292⟩,Z1067,(R u57 Z2080 57),Z3604⟩,⟨Z459,Z1293,Z2383,Z3909⟩,⟨Z644,Z1559,(R Z2776 u50 50),(R Z3985 u84 84)⟩,⟨Z785,(R Z1788 u51 51),(R (R Z3260 u123 123) u125 125),Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4082,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u1 Z827 1),(R u101 Z1895 101),Z3352⟩,⟨Z334,(R u7 Z1141 7),(R Z2218 u105 105),Z3689⟩,⟨Z520,(R (R Z1391 u89 89) u123 123),Z2432,Z3937⟩,⟨(R Z702 u94 94),Z1586,(R (R Z2883 u64 64) u184 184),Z4007⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4103 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z922,(R (R Z1957 u98 98) u118 118),Z3427⟩,⟨(R u71 Z368 71),Z1182,(R u101 Z2311 101),Z3773⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2483,Z3953⟩,⟨(R u71 Z739 71),Z1614,(R u57 Z3011 57),(R (R Z4025 u90 90) u106 106)⟩⟩,⟨⟨⟨Z162,(R Z4126 u124 124),Z162,Z162⟩,Z1023,Z2029,Z3500⟩,⟨Z443,Z1222,Z2348,Z3897⟩,⟨Z598,Z1518,(R u37 Z2714 37),(R Z3971 u106 106)⟩,⟨Z771,Z1657,(R (R (R Z3181 u58 58) u64 64) u190 190),Z4043⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4146,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1083,Z2126,Z3613⟩,⟨Z467,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2389,(R Z3916 u100 100)⟩,⟨Z656,Z1564,Z2810,(R Z3989 u84 84)⟩,⟨Z794,Z1822,(R (R (R Z3311 u120 120) u124 124) u126 126),(R Z4063 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4087,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z865,(R u101 Z1901 101),Z3382⟩,⟨(R u7 Z339 7),(R u7 Z1148 7),Z2256,Z3743⟩,⟨Z526,(R (R (R Z1444 u84 84) u90 90) u124 124),Z2439,Z3941⟩,⟨(R u7 Z707 7),Z1591,(R u57 Z2920 57),(R Z4013 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4107 u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u115 Z958 115),(R u37 (R u7 Z1973 7) 37),Z3446⟩,⟨Z387,Z1191,Z2330,Z3813⟩,⟨Z575,Z1504,Z2487,Z3959⟩,⟨(R u71 Z746 71),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u57 Z3110 57),(R (R Z4031 u90 90) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4130,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R Z1047 u5 5),Z2034,Z3524⟩,⟨Z450,(R u57 Z1242 57),Z2354,Z3901⟩,⟨(R Z625 u5 5),Z1523,(R u101 Z2742 101),(R Z3977 u124 124)⟩,⟨Z775,(R u37 (R u1 Z1677 1) 37),Z3231,Z4049⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4152,(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1097 u150 150),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3641⟩,⟨Z493,Z1341,Z2401,(R Z3921 u106 106)⟩,⟨Z668,Z1569,(R Z2832 u51 51),(R (R Z3995 u84 84) u120 120)⟩,⟨Z798,(R (R (R Z1842 u44 44) u52 52) u164 164),Z3317,(R Z4067 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4072,(R u1 Z15 1),(R u1 Z15 1)⟩,Z804,(R u37 Z1882 37),Z3322⟩,⟨⟨(R u71 Z322 71),(R Z4166 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1126 u94 94) u118 118),(R (R Z2191 u44 44) u171 171),Z3651⟩,⟨Z503,(R (R Z1364 u28 28) u155 155),Z2412,Z3926⟩,⟨Z685,Z1579,(R Z2856 u120 120),Z4000⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4096 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z878,(R u37 Z1908 37),Z3390⟩,⟨(R u7 Z344 7),(R u71 Z1165 71),(R u37 Z2278 37),Z3753⟩,⟨Z540,(R Z1470 u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3946⟩,⟨(R u7 Z719 7),Z1598,(R u57 Z2926 57),(R Z4018 u90 90)⟩⟩,⟨⟨⟨Z153,(R Z4115 u106 106),Z153,Z153⟩,Z976,(R u101 (R u71 Z2000 71) 101),Z3472⟩,⟨(R u1 Z401 1),Z1199,Z2340,Z3824⟩,⟨Z591,Z1510,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3964⟩,⟨Z761,Z1650,(R u57 Z3118 57),Z4036⟩⟩,⟨⟨⟨Z287,(R (R Z4137 u106 106) u124 124),Z287,Z287⟩,Z1056,(R u57 Z2070 57),Z3601⟩,⟨Z456,(R u57 Z1251 57),(R (R Z2380 u106 106) u126 126),Z3906⟩,⟨Z632,Z1556,Z2767,(R Z3982 u84 84)⟩,⟨Z780,(R Z1735 u50 50),(R (R Z3236 u64 64) u191 191),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4078,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z819 1),(R u101 Z1890 101),Z3327⟩,⟨(R u71 Z331 71),(R u7 Z1135 7),Z2203,Z3666⟩,⟨Z514,(R Z1388 u89 89),Z2421,(R Z3934 u124 124)⟩,⟨(R Z699 u94 94),Z1583,Z2875,Z4004⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4100 u126 126),(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,(R u101 Z1933 101),Z3417⟩,⟨(R u71 Z363 71),(R u71 Z1172 71),(R u37 Z2294 37),Z3767⟩,⟨Z547,Z1487,Z2475,Z3950⟩,⟨(R u7 Z725 7),Z1606,(R u57 Z3000 57),(R (R Z4022 u90 90) u100 100)⟩⟩,⟨⟨⟨Z159,Z4119,Z159,Z159⟩,(R (R (R Z994 u28 28) u52 52) u148 148),Z2025,Z3495⟩,⟨(R u65 Z424 65),Z1205,Z2345,Z3868⟩,⟨Z595,Z1515,(R u37 Z2708 37),(R Z3968 u100 100)⟩,⟨Z768,(R Z1654 u94 94),Z3178,Z4040⟩⟩,⟨⟨⟨Z293,(R Z4143 u120 120),Z293,Z293⟩,(R Z1072 u69 69),(R u57 Z2083 57),Z3608⟩,⟨Z460,Z1294,Z2385,Z3910⟩,⟨(R Z647 u69 69),Z1560,(R Z2778 u50 50),(R Z3986 u84 84)⟩,⟨Z787,(R Z1791 u51 51),(R Z3262 u123 123),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4084,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z833 u145 145),(R u101 Z1896 101),Z3353⟩,⟨(R u7 Z335 7),(R u7 Z1143 7),(R (R Z2219 u105 105) u123 123),Z3690⟩,⟨Z522,(R (R Z1393 u89 89) u123 123),Z2433,Z3938⟩,⟨(R Z703 u94 94),Z1588,(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4008 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4104 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z940 u51 51),Z1958,Z3430⟩,⟨(R u71 Z369 71),Z1184,(R u101 Z2317 101),Z3774⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R (R Z1497 u94 94) u125 125),Z2484,(R Z3956 u120 120)⟩,⟨(R u71 Z740 71),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u57 Z3012 57),(R Z4026 u90 90)⟩⟩,⟨⟨⟨Z163,(R Z4127 u124 124),Z163,Z163⟩,Z1028,Z2030,Z3501⟩,⟨Z444,(R (R Z1231 u84 84) u120 120),Z2349,Z3898⟩,⟨Z599,Z1519,(R u37 Z2716 37),Z3972⟩,⟨Z772,(R Z1658 u94 94),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4046 u120 120)⟩⟩,⟨⟨⟨(R u7 Z311 7),(R Z4149 u120 120),(R u7 Z311 7),(R u7 Z311 7)⟩,Z1087,Z2135,Z3632⟩,⟨Z477,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2392,Z3918⟩,⟨Z658,Z1565,Z2815,(R (R Z3990 u84 84) u106 106)⟩,⟨Z795,Z1831,(R (R (R Z3312 u120 120) u124 124) u126 126),Z4064⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,Z35,Z35⟩,Z866,(R u101 (R Z1904 u69 69) 101),Z3384⟩,⟨(R u7 Z340 7),(R u7 Z1149 7),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3745⟩,⟨Z529,(R (R (R Z1446 u84 84) u90 90) u124 124),Z2444,(R Z3942 u90 90)⟩,⟨(R u7 Z710 7),Z1592,(R u57 Z2921 57),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4111 u100 100) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u115 Z961 115),(R u37 (R u7 Z1974 7) 37),Z3449⟩,⟨(R u1 Z389 1),Z1193,Z2332,Z3816⟩,⟨Z579,Z1505,(R u57 Z2506 57),(R Z3960 u84 84)⟩,⟨(R u71 Z749 71),Z1638,(R u57 Z3111 57),(R (R Z4032 u90 90) u126 126)⟩⟩,⟨⟨⟨Z247,Z4131,Z247,Z247⟩,Z1050,Z2035,Z3525⟩,⟨Z452,(R u57 Z1244 57),Z2359,Z3902⟩,⟨Z626,Z1524,(R (R (R Z2748 u113 113) u118 118) u125 125),(R Z3978 u126 126)⟩,⟨Z776,(R u37 (R u1 Z1678 1) 37),(R (R Z3232 u64 64) u191 191),Z4050⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z4162 u120 120) u124 124),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1105,(R (R Z2142 u58 58) u170 170),Z3644⟩,⟨Z494,Z1353,Z2404,(R Z3922 u106 106)⟩,⟨Z669,Z1571,(R u115 Z2843 115),(R (R Z3996 u84 84) u124 124)⟩,⟨Z799,(R (R (R Z1843 u44 44) u52 52) u164 164),Z3318,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4075 u120 120),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z811,(R u37 Z1885 37),Z3323⟩,⟨⟨(R u71 Z327 71),(R Z4167 u126 126),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R Z2193 u44 44) u171 171),Z3661⟩,⟨Z505,(R (R Z1365 u28 28) u155 155),Z2414,(R Z3931 u120 120)⟩,⟨Z687,Z1580,Z2862,Z4001⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4097 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,Z881,(R u37 Z1910 37),Z3412⟩,⟨(R Z360 u136 136),(R u71 Z1167 71),(R u37 Z2285 37),Z3754⟩,⟨Z541,(R Z1471 u157 157),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3947⟩,⟨(R u7 Z720 7),Z1603,(R u57 Z2927 57),(R Z4019 u90 90)⟩⟩,⟨⟨⟨Z155,Z4116,Z155,Z155⟩,Z982,Z2011,Z3475⟩,⟨(R Z410 u137 137),Z1200,Z2341,Z3825⟩,⟨Z592,Z1511,Z2700,Z3965⟩,⟨Z762,Z1651,(R u57 Z3123 57),Z4037⟩⟩,⟨⟨⟨Z290,(R (R Z4138 u106 106) u126 126),Z290,Z290⟩,Z1058,(R u57 Z2074 57),Z3602⟩,⟨Z457,(R u57 Z1253 57),(R (R Z2381 u106 106) u126 126),Z3907⟩,⟨Z635,Z1557,Z2768,(R Z3983 u84 84)⟩,⟨Z781,(R Z1737 u50 50),(R (R Z3258 u123 123) u125 125),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4079 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u1 Z821 1),(R u101 Z1891 101),Z3328⟩,⟨(R u71 Z332 71),(R u7 Z1137 7),Z2205,Z3668⟩,⟨Z515,(R (R Z1389 u89 89) u123 123),Z2427,(R Z3935 u126 126)⟩,⟨Z700,Z1584,(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4005 u100 100)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z4101,(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,Z918,(R u101 Z1935 101),Z3424⟩,⟨(R u71 Z364 71),(R u71 Z1174 71),(R Z2299 u173 173),Z3769⟩,⟨Z548,(R (R Z1494 u89 89) u94 94),Z2480,(R Z3951 u106 106)⟩,⟨(R Z728 u143 143),Z1608,(R u57 Z3002 57),(R Z4023 u90 90)⟩⟩,⟨⟨⟨Z160,(R Z4124 u120 120),Z160,Z160⟩,(R (R (R Z995 u28 28) u52 52) u148 148),Z2026,Z3496⟩,⟨(R (R Z436 u89 89) u105 105),Z1206,Z2346,Z3895⟩,⟨Z596,Z1516,(R u37 Z2710 37),Z3969⟩,⟨Z769,(R Z1655 u94 94),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z4041 u106 106)⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4144 u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,(R Z1075 u69 69),Z2122,Z3609⟩,⟨Z461,Z1305,Z2386,Z3913⟩,⟨(R Z651 u69 69),Z1562,Z2806,(R (R Z3987 u84 84) u100 100)⟩,⟨Z788,(R Z1813 u100 100),(R (R Z3263 u123 123) u125 125),(R Z4061 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4085 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),(R u101 Z1898 101),Z3359⟩,⟨(R u7 Z336 7),(R u7 Z1145 7),(R (R Z2220 u105 105) u123 123),Z3691⟩,⟨Z523,Z1426,Z2434,Z3939⟩,⟨(R Z704 u94 94),Z1589,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4009⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4105 u100 100) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z943 u51 51),(R u37 (R u7 Z1962 7) 37),Z3443⟩,⟨(R u71 Z370 71),Z1187,(R (R Z2325 u105 105) u125 125),Z3810⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2485,(R Z3957 u124 124)⟩,⟨(R u71 Z742 71),(R (R (R Z1629 u28 28) u64 64) u160 160),(R u57 Z3015 57),(R Z4027 u90 90)⟩⟩,⟨⟨⟨Z164,(R Z4128 u126 126),Z164,Z164⟩,Z1041,Z2031,Z3505⟩,⟨Z446,(R (R Z1233 u84 84) u120 120),Z2351,(R Z3899 u84 84)⟩,⟨(R Z621 u5 5),Z1520,(R u37 Z2719 37),Z3973⟩,⟨Z773,(R u37 (R u1 Z1666 1) 37),Z3211,(R Z4047 u124 124)⟩⟩,⟨⟨⟨(R u7 Z312 7),(R Z4150 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1089,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3633⟩,⟨(R (R Z490 u90 90) u106 106),(R (R Z1313 u58 58) u154 154),Z2394,Z3919⟩,⟨Z662,Z1566,Z2821,(R Z3991 u84 84)⟩,⟨Z796,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z3313 u124 124) u126 126),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4089,(R u1 Z37 1),(R u1 Z37 1)⟩,Z869,Z1905,Z3385⟩,⟨(R u7 Z341 7),(R u71 Z1158 71),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3746⟩,⟨Z532,Z1447,Z2450,Z3943⟩,⟨(R u7 Z713 7),Z1594,(R u57 Z2922 57),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4112 u100 100) u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z964 u84 84),(R u101 (R u71 Z1988 71) 101),Z3469⟩,⟨(R u1 Z392 1),Z1195,Z2335,Z3820⟩,⟨Z580,Z1506,(R (R Z2511 u50 50) u51 51),Z3961⟩,⟨Z754,Z1639,(R u57 Z3112 57),(R Z4033 u90 90)⟩⟩,⟨⟨⟨(R Z272 u5 5),(R Z4132 u106 106),(R Z272 u5 5),(R Z272 u5 5)⟩,Z1051,Z2052,Z3550⟩,⟨Z453,(R u57 Z1245 57),Z2370,(R Z3903 u90 90)⟩,⟨Z628,Z1553,Z2755,Z3979⟩,⟨Z777,(R u101 (R u65 Z1698 65) 101),(R (R Z3233 u64 64) u191 191),Z4051⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z4163 u120 120) u126 126),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1123 u82 82) u94 94),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3645⟩,⟨Z496,Z1358,Z2406,Z3923⟩,⟨(R Z674 u142 142),Z1572,(R u115 Z2845 115),(R (R Z3997 u84 84) u126 126)⟩,⟨Z800,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3319,Z4069⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
