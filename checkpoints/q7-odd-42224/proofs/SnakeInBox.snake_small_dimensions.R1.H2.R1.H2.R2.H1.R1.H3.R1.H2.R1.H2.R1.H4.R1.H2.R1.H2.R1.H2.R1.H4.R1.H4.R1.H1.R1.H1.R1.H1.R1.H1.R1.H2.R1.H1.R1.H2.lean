import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2305139 : Store4 := (node (node (node (node (node (lf 155653) (lf 8707655931444491223180) (lf 1008927826794610844) (lf 3539327)) (node (lf 1433735) (lf 1499317) (lf 13429734148749316948012) (lf 13892812828)) (node (lf 1677910025) (lf 581699) (lf 3178765) (lf 123157516910646)) (node (lf 7084274890716363292816) (lf 647239) (lf 3522881) (lf 15435874383))) (node (node (lf 78582687194285503361908741) (lf 16040452267) (lf 123709958095056) (lf 1105987)) (node (lf 10134659219) (lf 11584834534455803985946) (lf 110620845065368920025317422) (lf 11274936360)) (node (lf 18143888236557) (lf 117111478853765) (lf 3195163) (lf 16107044922)) (node (lf 29140078370853) (lf 123709085556937) (lf 3211601) (lf 14362329174))) (node (node (lf 1122313) (lf 62126769446929) (lf 1603340847750348836) (lf 16107044871)) (node (lf 46732801122309) (lf 12953559197) (lf 8523800663) (lf 13892943916)) (node (lf 4228112407) (lf 1646665) (lf 3522857) (lf 1695811)) (node (lf 8412526040113757855876) (lf 47834326425623) (lf 3539301) (lf 8412526040113757855876))) (node (node (lf 24740957921293) (lf 1387141674136125476) (lf 1974501) (lf 116558433779736)) (node (lf 1237015) (lf 69823216705567) (lf 3187075) (lf 116560312827956)) (node (lf 35736342732825) (lf 7315497029) (lf 3522869) (lf 13893173320)) (node (lf 1333088032240467976) (lf 6376087635) (lf 3482023) (lf 1333088032240467976)))) (node (node (node (lf 1335429) (lf 3288719403) (lf 69825498701855) (lf 11274616839)) (node (lf 1187857) (lf 1499305) (lf 15906676941) (lf 125354795368476)) (node (lf 10805780629) (lf 1630403) (lf 3244303) (lf 12214845494)) (node (lf 1335331) (lf 1695943) (lf 3227975) (lf 1032271))) (node (node (lf 13221601413) (lf 35737416622121) (lf 123709957996704) (lf 1695751)) (node (lf 1220629) (lf 35738222026797) (lf 1657386792662171728) (lf 123156577386536)) (node (lf 103914654638229) (lf 125908377182341) (lf 3440927) (lf 109964048269376)) (node (lf 55528088969221) (lf 5839167571) (lf 3211615) (lf 15033417824))) (node (node (lf 22541666164741) (lf 8855301943827497287824) (lf 1892455) (lf 85772107743256)) (node (lf 99516339658901) (lf 864795044384964764) (lf 1941725) (lf 125355869110316)) (node (lf 10805829787) (lf 13490512069) (lf 3309867) (lf 14362894422)) (node (lf 30239724216359) (lf 14430027926) (lf 3457383) (lf 30239724216359))) (node (node (lf 9887797112474236461060) (lf 1387141674136010772) (lf 1974441) (lf 126454038577176)) (node (lf 30238650327059) (lf 1581121) (lf 3293443) (lf 126455917625396)) (node (lf 53330676293661) (lf 100344827939109294114897932) (lf 3473719) (lf 125357748158536)) (node (lf 1400875) (lf 1810525) (lf 3391859) (lf 1400875)))) (node (node (node (lf 1335443) (lf 3154468903) (lf 123710025162911) (lf 12080021511)) (node (lf 3288604689) (lf 1482921) (lf 1957999) (lf 94569274638376)) (node (lf 32437539397651) (lf 46734143692805) (lf 3440913) (lf 13422362682)) (node (lf 11476967587) (lf 62127843418185) (lf 3162443) (lf 125358553464916))) (node (node (lf 73735) (lf 26941055115281) (lf 6778806307) (lf 14362001415)) (node (lf 46732801122323) (lf 33539064438813) (lf 1085498367919390896) (lf 11275321384)) (node (lf 8117414157133615890572) (lf 8412670170696942895236) (lf 3211559) (lf 117660629778496)) (node (lf 55528894275589) (lf 46734814781461) (lf 3342687) (lf 131956831289446))) (node (node (lf 40133852274697) (lf 3557187603) (lf 13208400242012120989734) (lf 100065759117336)) (node (lf 99516339626117) (lf 35738356211743) (lf 69826975227967) (lf 100067638165556)) (node (lf 14966579351) (lf 1695949) (lf 3457325) (lf 15302418532)) (node (lf 56628540203047) (lf 5839167513) (lf 3244399) (lf 56628540203047))) (node (node (lf 112711552966797) (lf 103366241058964) (lf 7449960491) (lf 94568469331996)) (node (lf 84023517546408279781031942) (lf 1441187619047702560) (lf 3449251) (lf 105565330604086)) (node (lf 53330676293649) (lf 14832738501) (lf 3440955) (lf 14227767375)) (node (lf 10994736874783114616866) (lf 123709890928845) (lf 3187075) (lf 10994736874783114616866)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 6510338081) (lf 475143)) (node (lf 11879587985) (lf 1384601) (lf 69826572574823) (lf 105564391079976)) (node (lf 10404368998033204142098) (lf 55531042021381) (lf 3211543) (lf 14362001466)) (node (lf 29139809902627) (lf 62127843385361) (lf 3342667) (lf 123159664394326))) (node (node (lf 1122439) (lf 62125695672337) (lf 1603340847750594628) (lf 15301640199)) (node (lf 46732801155093) (lf 33538661785629) (lf 811091) (lf 105564659515436)) (node (lf 6375612447) (lf 127008023060679) (lf 3375401) (lf 131954281152576)) (node (lf 125905692565637) (lf 14765695124) (lf 3375461) (lf 125905692565637))) (node (node (lf 6198790635083801870468) (lf 3959840803) (lf 15504023753) (lf 13087473688)) (node (lf 6641530511650192507012) (lf 34638576148527) (lf 1720444884563509310) (lf 13087703092)) (node (lf 53328528793629) (lf 5436448837) (lf 3391797) (lf 16107724912)) (node (lf 26940786663461) (lf 6510256201) (lf 3375473) (lf 26940786663461))) (node (node (lf 1302673) (lf 11437512784544503578646) (lf 62129722662989) (lf 105563585773596)) (node (lf 6715326495144419672198) (lf 12953559201) (lf 3522821) (lf 12214460470)) (node (lf 123708011454621) (lf 14832738445) (lf 3408193) (lf 15033172047)) (node (lf 59926672416811) (lf 15101304989) (lf 3383707) (lf 59926672416811))))) (node (node (node (node (lf 9518817198302440767492) (lf 8707709976289488486540) (lf 1826911) (lf 10200743943)) (node (lf 1433759) (lf 12953510041) (lf 16175177957) (lf 116558702215196)) (node (lf 2214797321) (lf 680003) (lf 3195149) (lf 125356540198966)) (node (lf 8264866511433774596240) (lf 778319) (lf 3547567) (lf 15436734566))) (node (node (lf 13221568645) (lf 1450033) (lf 1013431976714698912) (lf 1597575)) (node (lf 10403094675) (lf 11584825526706189451290) (lf 1974385) (lf 13892911144)) (node (lf 51129505521691) (lf 125908377247941) (lf 3277083) (lf 1032250)) (node (lf 55528357437477) (lf 132506252353741) (lf 3244369) (lf 125359358771296))) (node (node (lf 13745036271621) (lf 91880723694654925561987088) (lf 15906676901) (lf 16107233392)) (node (lf 117108257235091) (lf 12685058221) (lf 8523800631) (lf 116559775957036)) (node (lf 6375596055) (lf 40136939708425) (lf 3195179) (lf 14227767363)) (node (lf 1368103) (lf 122609976533143) (lf 3359079) (lf 1368103))) (node (node (lf 24740957888517) (lf 1387141674136125460) (lf 1876169) (lf 117657945423896)) (node (lf 30238247673875) (lf 69823216672815) (lf 3195139) (lf 117659824472116)) (node (lf 53328528777241) (lf 5167947789) (lf 3359031) (lf 116561655005256)) (node (lf 1333091880732508168) (lf 6376087579) (lf 3506545) (lf 1333091880732508168)))) (node (node (node (lf 1597573) (lf 3288719399) (lf 69825364451415) (lf 11275395112)) (node (lf 1140957193) (lf 1499289) (lf 15906676909) (lf 126454307012636)) (node (lf 720660063086346376) (lf 1613893) (lf 3260687) (lf 12885426234)) (node (lf 2617548835) (lf 1827023) (lf 3260743) (lf 1695870))) (node (node (lf 11074183301) (lf 62125695688745) (lf 123709823778976) (lf 1695879)) (node (lf 29138736029715) (lf 35738222026781) (lf 1657386792662171696) (lf 125355600674856)) (node (lf 8117414157133615939732) (lf 8412670172896167502018) (lf 3178785) (lf 12885549120)) (node (lf 29140078338053) (lf 6107603027) (lf 3277151) (lf 126459138850916))) (node (node (lf 40133852209157) (lf 3691421747) (lf 13208400242012121219142) (lf 92369177608216)) (node (lf 117108525703317) (lf 35738356244535) (lf 1941693) (lf 126455380754476)) (node (lf 14966595743) (lf 110514274869385) (lf 3326251) (lf 15033172035)) (node (lf 56628003282983) (lf 122060220711062) (lf 3539303) (lf 56628003282983))) (node (node (lf 9887797121270329483268) (lf 12685058213) (lf 1646761) (lf 131951596797976)) (node (lf 47832446984211) (lf 35738356162593) (lf 3326211) (lf 131953475846196)) (node (lf 35736342700049) (lf 14027432133) (lf 3522871) (lf 126457259802696)) (node (lf 32438747504683) (lf 53332555817045) (lf 3539315) (lf 32438747504683)))) (node (node (node (lf 1597587) (lf 7449468971) (lf 123160269275294) (lf 12080701492)) (node (lf 5436088337) (lf 1482905) (lf 62129856929895) (lf 98967321215016)) (node (lf 50031738724379) (lf 55530236715013) (lf 3457297) (lf 647226)) (node (lf 93469629776035) (lf 62128917192781) (lf 3195211) (lf 126458065109076))) (node (node (lf 188423) (lf 62125695672361) (lf 6913024035) (lf 14362402902)) (node (lf 29139004497941) (lf 35738221977645) (lf 974947) (lf 98967589650476)) (node (lf 2214846491) (lf 1630279) (lf 3227943) (lf 123158187999296)) (node (lf 88255274378863047984037892) (lf 6241820741) (lf 3490145) (lf 15436071014))) (node (node (lf 40134926016521) (lf 3959873587) (lf 15503777959) (lf 10201022488)) (node (lf 117108525670533) (lf 69823350956087) (lf 69826975096895) (lf 12080070708)) (node (lf 1318945) (lf 1679555) (lf 3522861) (lf 15435874371)) (node (lf 88859811084653856798556166) (lf 6510272585) (lf 3260783) (lf 88859811084653856798556166))) (node (node (lf 774704907479523460) (lf 1499191) (lf 1941613) (lf 98966515908636)) (node (lf 118207768879251) (lf 11806208975238779502624) (lf 3482023) (lf 12214362166)) (node (lf 87046200935750735069642768) (lf 15906480325) (lf 3522875) (lf 14228774996)) (node (lf 10994736881380318601250) (lf 15101305045) (lf 3219847) (lf 10994736881380318601250)))) (node (node (node (lf 1409359877) (lf 11879702699) (lf 53332689952801) (lf 1105978)) (node (lf 1812127763) (lf 864791196094234776) (lf 62129856897071) (lf 11274838056)) (node (lf 10604470418) (lf 97926090784102505085681668) (lf 3227927) (lf 15033172026)) (node (lf 55528088969251) (lf 62128917192721) (lf 3457357) (lf 125358687682646))) (node (node (lf 1237127) (lf 35737416572945) (lf 1603340847750594596) (lf 15301927012)) (node (lf 29139004465157) (lf 12953559221) (lf 811059) (lf 13087637548)) (node (lf 2080595991) (lf 7896134315035445444742) (lf 3408169) (lf 12885934144)) (node (lf 6641602578041397330052) (lf 14295793812) (lf 3391845) (lf 6641602578041397330052))) (node (node (lf 7379454313395251101828) (lf 3959840787) (lf 1974503) (lf 109961363914776)) (node (lf 7822230220957885309074) (lf 34638576148511) (lf 1720444884026638398) (lf 109963242962996)) (node (lf 35736342749209) (lf 7315529805) (lf 3424565) (lf 1032259)) (node (lf 26940786647049) (lf 6510256153) (lf 3408241) (lf 26940786647049))) (node (node (lf 1433745) (lf 11437512780695877238806) (lf 62129722662957) (lf 13087506460)) (node (lf 1253401) (lf 869299194305052832) (lf 3547567) (lf 13893025846)) (node (lf 123705863905425) (lf 15906480269) (lf 3440961) (lf 15034081376)) (node (lf 59926403964965) (lf 14832804045) (lf 3408255) (lf 59926403964965))))) (node (node (node (node (lf 1106053) (lf 8707709974640019669132) (lf 69825498701915) (lf 10201653272)) (node (lf 1695903) (lf 1581239) (lf 16175177933) (lf 117658213859356)) (node (lf 10330320810210796666888) (lf 811075) (lf 3162383) (lf 126456051843126)) (node (lf 8265006124671624773784) (lf 909391) (lf 3178821) (lf 16107044943))) (node (node (lf 10000375941) (lf 35737416622125) (lf 123709958095008) (lf 13422362631)) (node (lf 10403111059) (lf 1548349) (lf 62129856946225) (lf 116559507521576)) (node (lf 85837127663781805736280084) (lf 117111747289221) (lf 3391773) (lf 12885450816)) (node (lf 29139809902597) (lf 132506252353737) (lf 3490133) (lf 126458870415456))) (node (node (lf 22541129293829) (lf 106114751766697) (lf 15369543845) (lf 1032199)) (node (lf 99516339626131) (lf 12685058205) (lf 7986798647) (lf 117659287601196)) (node (lf 6375858207) (lf 44535120437257) (lf 3244331) (lf 14228676692)) (node (lf 30239321546787) (lf 14899929286) (lf 3408231) (lf 30239321546787))) (node (node (lf 42333143932933) (lf 1387137825643986964) (lf 1876137) (lf 123155503644696)) (node (lf 30238650343447) (lf 69823216672799) (lf 3227907) (lf 123157382692916)) (node (lf 35736342732817) (lf 7315628109) (lf 3408183) (lf 117661166649416)) (node (lf 1333091880732491784) (lf 6107586587) (lf 3539313) (lf 1333091880732491784)))) (node (node (node (lf 1204359) (lf 4228259887) (lf 69825364418591) (lf 11543085063)) (node (lf 2214731785) (lf 12953493673) (lf 15906480301) (lf 131951865233436)) (node (lf 1269787) (lf 55530505183301) (lf 3293455) (lf 548922)) (node (lf 2885984291) (lf 1958095) (lf 3342663) (lf 117661971955796))) (node (node (lf 13221666949) (lf 62126769446959) (lf 6913040483) (lf 14227767303)) (node (lf 46730922074131) (lf 33539064504365) (lf 1657386792661942320) (lf 126455112319016)) (node (lf 8117414157133615939724) (lf 7822338331541218279556) (lf 3227941) (lf 13893107776)) (node (lf 55528894341157) (lf 5704933395) (lf 3293535) (lf 131956697071716))) (node (node (lf 40134925950981) (lf 3959857203) (lf 13208400242012121219110) (lf 94568200896536)) (node (lf 117108257235077) (lf 35738356244511) (lf 1810621) (lf 131952938975276)) (node (lf 10671579287) (lf 936859236700815496) (lf 3391789) (lf 15033983072)) (node (lf 56628540153895) (lf 6510272597) (lf 3309933) (lf 56628540153895))) (node (node (lf 95118293082253) (lf 12685058197) (lf 7315742763) (lf 10201579544)) (node (lf 47832447049751) (lf 11806208975238779502624) (lf 3350935) (lf 12080627764)) (node (lf 53328528744465) (lf 14832771277) (lf 3359035) (lf 131954818023496)) (node (lf 32438613270563) (lf 51133398294557) (lf 3252619) (lf 32438613270563)))) (node (node (node (lf 1597603) (lf 4228243495) (lf 122609909481630) (lf 12214255623)) (node (lf 5436219409) (lf 1581225) (lf 69826572574827) (lf 100066832859176)) (node (lf 50029859659795) (lf 55531042086981) (lf 3490065) (lf 1695802)) (node (lf 1351717) (lf 62127843418129) (lf 3244363) (lf 131955623329876))) (node (node (lf 319495) (lf 35737416605713) (lf 106993846205060452603936802) (lf 15033171975)) (node (lf 46731190542357) (lf 35738221977629) (lf 974931) (lf 100067101294636)) (node (lf 2214846487) (lf 56630687899719) (lf 3260711) (lf 125357211287616)) (node (lf 125905692565667) (lf 12544200348022960848916) (lf 3514795) (lf 16107159664))) (node (node (lf 40134926082057) (lf 3691405347) (lf 130857387475110) (lf 105563317338136)) (node (lf 117110136348821) (lf 69823350956079) (lf 1720444884563640414) (lf 105565196386356)) (node (lf 18144022470681) (lf 13826097346) (lf 3178801) (lf 15436636262)) (node (lf 88859811120685952352403462) (lf 6510272537) (lf 3285391) (lf 88859811120685952352403462))) (node (node (lf 9961593105864873607174) (lf 11437260579116744491030) (lf 62129722712165) (lf 100066027552796)) (node (lf 118209782145171) (lf 1441187619047604256) (lf 3490053) (lf 13087719478)) (node (lf 88521223381137) (lf 13758931085) (lf 3350935) (lf 14362001487)) (node (lf 11678343330) (lf 123709890928797) (lf 3416479) (lf 11678343330)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 12986944728738600452128) (lf 12885426183)) (node (lf 5570256915) (lf 11584834534455804051498) (lf 69826572574767) (lf 13087604776)) (node (lf 1286173) (lf 117111747322053) (lf 3277079) (lf 15301640250)) (node (lf 29140078338083) (lf 101553310987325458780586000) (lf 3539277) (lf 126458199326806))) (node (node (lf 1368199) (lf 62126769446953) (lf 1603336999258325028) (lf 15435874311)) (node (lf 46731190509573) (lf 106115557073053) (lf 1666396739890462770) (lf 109962706092076)) (node (lf 4228112411) (lf 8486430125394151096454) (lf 3424553) (lf 13422362691)) (node (lf 8412526040113757855906) (lf 120960574849172) (lf 3424613) (lf 8412526040113757855906))) (node (node (lf 7379454317793767399558) (lf 1482805) (lf 1892553) (lf 10201194520)) (node (lf 7822230218758660702340) (lf 69823216705591) (lf 14093884494345342271550) (lf 12080242740)) (node (lf 53330676293663) (lf 5436448781) (lf 3473717) (lf 1597566)) (node (lf 10920688686960707141640) (lf 5704851481) (lf 3441009) (lf 10920688686960707141640))) (node (node (lf 1695889) (lf 11437512784544503480342) (lf 62129722466349) (lf 109961632350236)) (node (lf 13745439023113) (lf 1597507) (lf 3383707) (lf 116560447045686)) (node (lf 123708011454617) (lf 8707854109071898083468) (lf 3473729) (lf 15301640271)) (node (lf 90673421238059478307651620) (lf 14832803997) (lf 3441023) (lf 90673421238059478307651620))))) (node (node (node (node (lf 1204357) (lf 8707709976289488437388) (lf 69825498701911) (lf 10470088732)) (node (lf 927837191354318982) (lf 12282306713) (lf 16175177901) (lf 123155772080156)) (node (lf 10268893333) (lf 1614019) (lf 3211535) (lf 131953610063926)) (node (lf 8265006124671490523280) (lf 1712335) (lf 3211591) (lf 16107823216))) (node (node (lf 11074117765) (lf 62125695688749) (lf 1013431976714698912) (lf 13422878792)) (node (lf 84672462880915) (lf 35738222026805) (lf 62129856716849) (lf 117659019165736)) (node (lf 85837127663781805736230924) (lf 125907840311429) (lf 3490077) (lf 13087801408)) (node (lf 55528894308389) (lf 8855378520966094717072) (lf 3359067) (lf 131956428636256))) (node (node (lf 40133315338245) (lf 132504104607917) (lf 129757741613220) (lf 1106046)) (node (lf 117108525670547) (lf 12684992669) (lf 7986667575) (lf 123156845821996)) (node (lf 86441664369572614550798358) (lf 12101424440460528091144) (lf 3260715) (lf 14362001475)) (node (lf 56627600613411) (lf 14899929238) (lf 3424615) (lf 56627600613411))) (node (node (lf 42334217805837) (lf 11363464594523139899412) (lf 1974473) (lf 125354526933016)) (node (lf 47832447000599) (lf 105565935485086) (lf 3252619) (lf 125356405981236)) (node (lf 53328528777233) (lf 7315496973) (lf 3424567) (lf 123158724870216)) (node (lf 1384613) (lf 12765570287955625000986) (lf 3359091) (lf 1384613)))) (node (node (node (lf 1335431) (lf 7449485359) (lf 105784551419033653416149022) (lf 11543830572)) (node (lf 3288473609) (lf 1581237) (lf 1080994217999302828) (lf 10470015004)) (node (lf 32437673631771) (lf 55531042054213) (lf 3326223) (lf 1597498)) (node (lf 2886000675) (lf 1712209) (lf 3539273) (lf 123159530176596))) (node (node (lf 7231862348606289805445) (lf 35737416605737) (lf 7181475939) (lf 14228185172)) (node (lf 29139004465171) (lf 33539064504349) (lf 1657386792527724592) (lf 131952670539816)) (node (lf 8117414155484147122316) (lf 8412634141899923931268) (lf 3162407) (lf 116561118134336)) (node (lf 55528357404677) (lf 1744981) (lf 3318163) (lf 15301853284))) (node (node (lf 22541666230281) (lf 3557187619) (lf 13208400238163494748198) (lf 98966247473176)) (node (lf 117110136316053) (lf 69823350956091) (lf 15839494332) (lf 11543756844)) (node (lf 14966579355) (lf 12175328519692063703106) (lf 3440941) (lf 15301640259)) (node (lf 56628540137507) (lf 5839167561) (lf 3342701) (lf 56628540137507))) (node (node (lf 112711552868493) (lf 12148056213) (lf 7449960547) (lf 92369446043676)) (node (lf 84023517438318590189256710) (lf 1441187619047702576) (lf 3416479) (lf 12214288438)) (node (lf 53330676293657) (lf 15906513101) (lf 3391803) (lf 13422805064)) (node (lf 58827831877675) (lf 53332555767837) (lf 3449251) (lf 58827831877675)))) (node (node (node (lf 873787397950718084) (lf 7449468967) (lf 1843297) (lf 12214919222)) (node (lf 82209907429036952849055752) (lf 1581209) (lf 62129856929839) (lf 11274764328)) (node (lf 50031738707987) (lf 55530505150469) (lf 3358995) (lf 14227767354)) (node (lf 24741763391523) (lf 62128917192777) (lf 3293515) (lf 14228111444))) (node (node (lf 581639) (lf 62126769446957) (lf 1876069) (lf 15033491552)) (node (lf 29138736029701) (lf 35738221912093) (lf 974899) (lf 11543199788)) (node (lf 4228128799) (lf 98530627489893313900199942) (lf 3309863) (lf 126456722931776)) (node (lf 125906229502117) (lf 14765695172) (lf 3228003) (lf 125906229502117))) (node (node (lf 79791760533807327459983364) (lf 3691405331) (lf 1892581) (lf 10201096216)) (node (lf 117110136283269) (lf 69823350956063) (lf 1720444884563640382) (lf 12080144436)) (node (lf 35736342749213) (lf 1679437) (lf 3375413) (lf 16107044931)) (node (lf 1384489) (lf 5839069209) (lf 3342703) (lf 1384489))) (node (node (lf 1187975) (lf 11437512784544503578662) (lf 59930565189677) (lf 10469457948)) (node (lf 118209782210711) (lf 1441187618913386528) (lf 3514795) (lf 109963377180726)) (node (lf 123705863938201) (lf 15906611405) (lf 3375425) (lf 14362992726)) (node (lf 1417261) (lf 15101305037) (lf 3359103) (lf 1417261)))) (node (node (node (lf 4630618117) (lf 12819226795) (lf 123710025212113) (lf 12886007872)) (node (lf 82814444134824463330082835) (lf 11584834534455804051482) (lf 69826438291503) (lf 109962437656616)) (node (lf 18143888236565) (lf 125907840344261) (lf 3490073) (lf 15435874362)) (node (lf 55528894275619) (lf 101553901283135817486237712) (lf 3178833) (lf 131955757547606))) (node (node (lf 1630343) (lf 62125695639569) (lf 13134568224772871192612) (lf 15436144742)) (node (lf 46732801187861) (lf 12953559213) (lf 8523800679) (lf 11543371820)) (node (lf 6375596059) (lf 8486466157489704943750) (lf 3457321) (lf 13423370312)) (node (lf 8412526037914533249156) (lf 1761367) (lf 3457381) (lf 8412526037914533249156))) (node (node (lf 1155085) (lf 11363464594523139899412) (lf 1892521) (lf 13892780056)) (node (lf 7822230220957885309060) (lf 69823216705583) (lf 3162371) (lf 13893009460)) (node (lf 18143888220177) (lf 6241755205) (lf 3506485) (lf 13422420040)) (node (lf 1333091880732508196) (lf 6510157849) (lf 3457393) (lf 1333091880732508196))) (node (node (lf 1302663) (lf 104465886920854) (lf 59930162339885) (lf 10469629980)) (node (lf 2214797335) (lf 565315) (lf 3227913) (lf 117659958689846)) (node (lf 123708011454609) (lf 663631) (lf 3506497) (lf 15302516836)) (node (lf 90673421238059478307602444) (lf 14832738461) (lf 3473791) (lf 90673421238059478307602444))))))
set_option maxRecDepth 524288 in
private def p2305139 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5361ed866c814b02940a64205885a1eca037c89f0e761c8c3ae878b06aa1bb444c82050f5e093403780bf01721a3c33687b9099e0b1c36781ad04c215642ae84ef09e614ec2df821b0ede0c3c36781ad110e10f423d842d0b4b1ed422d87b284370a64358828b08ba08bc38488830f6501be44f873b0e461d743c583550dda226410287af049a098c2ae84f30b7e01bc34787b9099e0b1c36781ad04361dbc22e84670f661ed427bc42d08f610ea10dc24d04c6157427985bf0436054c1ec889d0f5101be391875d0f160d543768899049a098c2ac84ef0af2227c39d82050f5e047445087a90f82222c164873b049a098c2ac84ef0af2157c27b85a511421ea42ae84f30b7e155c27e856d00de1dbc187821b02c219b414c828b0d621c240d382cb087a0a7c25c81230769086e12682630aba13cc2df855909de15e445186b10512086a451c30f034e10f421687b307ba116c33687b5051608f4425870880df04742ae84f30b7e156427785790e760e8422e846708d6081c3d987b50d6210b411e81a7087a212c185870906fa0a2c0378850914305a41ec876f08ce11ac3da86b1047a0bda44fc75d0f160d5414b866d113e0fdc448489f8e461d743c583550dda226410287af04921a3c05f824d04c60a5c336855d09e616fc41684cf05f2224444ec6cf0856218c1d1876f0f6a0c3c151c47b110d09263dc82c1099d086e38482cb05e108163768723049a0814130855909de14ec3c5875d04921cec15187a90f82118c416876f0d9e118422b84650f6a1ecc358823304350a8e23183d90edd09263768723049a0814130855909de14ec231876f08c2115c23287b50f661ac411e821b83ca077c02a81cd0cda0a2c38442058dda1c8c126875d0f160d540ca844708c211941ba836b06e21ed435881a10d9e20b439d82a7047a081413185570ab213f4277856d0af20a8c34782f7040f054c0b4842b0f51081605480bf01721a3c33682c7040a081c098821b02ea092244dc723049a1d743c5889b06a90a8e1638071040a081c0f4822305460bdc08681530259226e244848d11321ebc3f186ce91331e2c3ae82a5055e0ab434786cf0f72225e24684ce90ff1d743c5887f06a92256191844691270aa4177489187b61ea2447c0e110910b660e482d904ed05360a6811a8a3f16d428f488d855a09343f2488b8f82133a444c4c5039a09da443c439088210b40d681a70d96117c3484885806600d413d4883839a077a40cc4b71031070624c84570d1506f60e681e0837302e41344009837a00240e040938126077c0f2821500ea1414270852b0b3e05cc02a839c836b06e40da80168fdb1fb41db488185a60bba2fbc5f70bf2155a340c6810cf60d52066c0cd077521fe3e1831d076d21f624c840709b521ee12682a704c121e6216843a90ef133c2428354830f130c16984990f7506160c28079030d21d60a7841290e712dc26c48718f960982437c4c305ba09e2436c499095121ae19c83ca8b27164c1a7486981aa216a293c4f70a4d212e153884a90cf1bbc15686b489db1584133408d8aee13f42b6829e808f0b4c391404589da1662021c40709b1007602280470086192c4108047008a010c32582970d32023c046801d00362134432c2a70d2d218e1d0842a90c30a9c329485f85660a9c35b480f854e19da2e1c80f0b852176065885b87fa0ee242cc43d0b7e13cc2ae82688a4b17d42924857905609a242ac2c310a7121c2674851884210ac0a58180909f0ad4426c269108f211c2ac458b8baa162a425c2cb05d9212619c83c8908f13bc2bc82f6906b1f6c2204047808e010c14c8834908b092c1324843849609da420c4f30ab915462f08550907f176c41ec5f50b7520ee22085bb09de176c25748398f86133a28cc5190a4317cc29048378bea153241ac46b0cb51f6e3ed85ba90670994418c55d105f13cc2df843c905b0afc2674829856a20a412f882b8f7a15e2414c2b505d9150e2f98542904f1f6c29248258522193a3a2c745002d208e14986da90430a4c349481f8c5e1dcc043481d874a10aa2dec5ef0b791c3e387861b002d151e29185d50a8d206e23186e68a6b175429a48198fe20bba40bc2cb0fa92056244844706e2133a409c7d10a71204611786bc901f17e42ec480d80ea0d3c28385f30b25202e18583ba90130fd41dc480786e6133a2d9c5b50b65201625584d510071fec2ec47f189ae1fa63f485f68b0316043f884d88b8f17bc2e3456b87e60ee227dc4fb0ad5200615a87ff82d20bc23fec10d053d1fee2fc85f68ff3171c2f785fc8fef053405280f88feb126425547f382c20bda3f8c4fb0c011fbe2fe85678bde159a3f6c32306a91fae0b782f48fd317e42bb456189f615822f3c5e709791f9e2c6850f80ea13b428747e5834209823f1c1ad04c11f860d382608fbf05bc17847dd89ee16920c8c207040606440fa47db8bea15e23ecc5b90faf17e42e147d5898a08bc0e682ed04ee1f4e2bb87d18bf2158a3e7c5ef0af51f36093812500c6044408784e7800601d427185f30a0d139600184e709c91f2e2ae87c98bc216fa3e3c24b04c51f1627d85808f870fec1aa47c187ee0d523dfc003069e13942f685948ab713c42ad47bd8bea15622aac5050be215523ddc1cd089a12ec13b47b987fe0d5224dc1d1093611323dbc23705dd) (ReplayFast.packedGroup 6 0x144228bc5f50add13e62da84f889d316d4274450d8bc21432284c5e10a1114562f085de8a2717842e443e78bf20f9a04fc5f9013d12f62f584bc8a2317a425e440f8b6e103a1f3c5a707cd0da62ce83688a1b166c1b4434f8b2e0d3a0a3c529028d027e28b809e812f144404b45098a26025a27cc515012d01d6286807489eb142403a402189f20082274c4f50041000e274800289d713ac001409386fe024a3e6c2b10f9909be019826e89430aa440b414987e2052224dc4c5093510d6129886e83ab00d40ea41d3806a074a207c30508690e7e1bf839e873b0e14250431b8706103a02bc2ff063500c60188056866f00dc19b432d86fe0e72078c03301e103be01980ee80b70c1c19640398072016a02cc03900b1017601c805c874f0e1c1d340f9807603e2209c38b08250cae183832a865f0c1c1974331860e0cc220ac38b08290cfe184833e86770c2419d433d86120cf241cc38b10e91fde01d87f688470e2c1c384228ffb12643f6c42d08990f2e1e587768f871474285c50b00e91c66073871889c7138c00147c18ade17d42fd442388461dea3dcc0e1079115ce2c185728eb7155c2b6c5f90ad9179e25d843a8a9717e42f3404583e20d3c022854a84070ddc1bc8202810f1c5404346458c96069c333436d86da0ddc25845f1834e1eb2282c50500e914ae24884548a0b14142f8852a8b7f0e2c1c384288a17175428545bb834e1b222d2c24b1111166619c83c48b23099410e81de876312e41d8843c81e703cc1e34563835a0684355455984961f92043c61b010d1556070817588060f1a036c06d02ea04c226fc5f109be000a27fc5ed09fd15363d984c50e1114fe3d084c70e1114f63eb85388a5f07d410045078b320d3a280c1a703c913f62168883113210ea278c24d054e098a277c01f0f2d1386125827a899b0b2c12982ed05431f4c103426f81ca038c273426b834e2112124c30f0b7d090e20183ca843b210429f420781ce131c13c4205866a113a0a6c2430aaa01d2038c78b0eba007c3cb87c30fd901be3c5875d003e1e5c3e183b90eba1e2c00f8797040a20e4037814d0f5201c43e183550c8e21fc1db8149064a0dac09480d9084202840a5841507920cf417c845f08a6214414d889d04fd08163ae878b06aa007c3cb87c300d101be3c5875d003e1e5c3e1835500de05343d4801f0f2e09b42b541b58a0e01d20a6c0710cda007c3cb875d0f160d540a6831d07be1dba0a7c56309fa15dc178407180e2053a08bc335018710b422540718e46045c376824d00e20ba414c86b101861ebc0d3887b0aae156414584fd09de1c242b185790596212c444823d0b49030e08b878b0eba007c3cb87c306aa191c244832310720ef422380cb018606d416441178f161d7400f87970f86033c1dc407182a61e2c3ae801f0f2e1f0c1aa80710d620a6414a8116829b1e2c3ae801f0f2e1f0c1db407180e21c24142875d0f160d5400f87970f86054c03887090516045e336873b02de0532038c1d702a61e2c3ae801f0f2e1f0c1aa827300e219b40a487a9022e1a3c0b4814f852e1cea08bc75d0f16007c3cb87c301960ee2038c1530f161d7400f87970f860d5407d80710996045c3478163029b1ea40a4c42b06d60eda08bc2c504920a6a038c78b0eba007c3cb87c306aa01be41c806986e60eda00fc75d0f160d541ab87230c8e1d6c322878900de081439d88a90d6201a4038827105020a4c05487090cda0b2c08b868f0f72031406880170312133c43b8489091a1ed43d786cf047a0aa40d1801f05dd04be0a7811a822f01bc03882930cda081c448408b8af6159c444407191521ac4102873b11361dbc037875d0f160d5439182a5058a1334161868f0d9e022c3d4816900e1022e453807185021174456870880d322a435882050e7601bc3ae878b029a1ee41628069047a21dc3da406980de0534162875d0f161ee4102873b06aa1c8c03482a9112e1b3a034c06900de081439d872300e20bba034c06f040a1cec391806900e30b2c140870880d315ec278853d032a22a435880690386077a034c7c10cda15dc27e856d00de09bc0a682c50eba1e2c3dc820506aa1c8c03486cf091a01c40978131021a0524052829f0542094c0f487090406087413f40698af213bc2dd854d0aee13f42b6806f04de0534162875d0f161ee40ca83550e460f6c3d488ab0f6a01a43d7847b03fe10ec02f84bb0ffa04ba034c06f029a0b143ae878b06aa1224445401f88f615dc2bc857b09fa13bc27885170a9a16ec29e81fd03fe10ec22081e503be07ac0f7808b003e12e425d842d00d2140427084df0a5e164400181d5069e038c08b809e829b01bc135868f040e1ea43e0814c89e713cc29f47c1852601ba103c2050e761c8c15588a90d62226c3b7806f0eba1e2c1aa87c10742081c2678281091a117438486cf115b1ecc129881691571214445459f80ea167c2f8850491530a44037421d843a0b9a453c15310c522961b7836d099d1f3e3e781e48bdf17bc29e48a384a60b2c0e688891026078a450c1e505ea1f3e3e7853c913f0aac44f45958b2a0d3a44fc16105e1227603d82e6913701bc14983dd0cd9226641e853a8b7f10b421c4205851e01be376875d0f160d5403784730912123444d87af0d9e15740d684f30b7e086c3b7845d040a10ea10dc30f0881)) (q (ReplayFast.packedGroup 6 0x164a013c61f004d189e3de8579008e0bba310c5790f7a1f9230fc27305d2097414d461b8172098a2a3c1190a8e07c208dc47b043501662018424804f009c02c82c70236183e38a808d0ea9046e08d82c70b4f197c2c9c08d0eb9046e163811a88470f4418d43cb87ba1d9a150c3931019046e267806f08e6123424382a1011a046a150c2cb04a60e2c1c383890f0e109c11e877b02de0bd42bb87d1086a081c07083ca82370b2c12982e904e60a6c08d838b0712108c3c383c502de08f43bb82a105e9046e26182cb0026005400b823d023615a43e885670a2a15dc2fe84af05ea13641c7816f0806109c2ea411b84a6081c3a84059804e09cc02c864f0cbe0b0c04685a68007000c2a481f080b3009c174827300b2169c04682c305350236267848d001501663b985bf07b61dea013c0590b26023401386d2811b023408d86b3004f0b140688131004e09c208dc2e904e6046c162829a82370b2c43785770ff615b43e8857d023601ba2c9c63b0b2619dc31087168b2718ec2c986610c4219222c9c63b0b2619c431086c28b2701bc165886f0aee1fec26184d9080610942c983db0c3e1a0a2c9c63b0f1e18ac343405980b2189a08dc2cb0552181c1298889040e130c21a888509ae136407180e50235148600980150b25146600980150611142622d86cc80b3023402c803b007e183c30d822f0552094c16582ef0aee1f4410383c90c65023608e864d0ca608bc154825305960bbc2bb857d0fa21fec28a88890cd218bc332866d098610d426c808d0286101c202809b067f046428c80ee86770f6c372411b870a047411782a9011a0a7408683e303de04b408c805f0a4614842c1850b0b520e74027816b0a120e6c18d408d845e0aa404682ee80b30ba4139884105360b14267806f00b20cec052c3dd0e210166231846708ba123c1b9836f10c60dec098812d018a029408d8839078e01e419f805906990cee16984c304e60cec3e885670aee17f426c8403084a1fc43fb84070d8e21be11788928fef1b143cc822f0fd51fc626783c7078a1fdc19e812d08b6115c1bd848e8677094c16984c3040e222421a827701c2070c43786c506761e7411782a908aa0bbc24887f090df133c1e483c7067a116c22b848f06de0dec21588390259210638b86c304a60aa4165822f05de01bc2bb84c30fa21fec40bc207086a13642aa878c8c4f09cc31347d585ba130c12984350dea09da2d3c5a70c9e0b0c3aec4cf091a1d6600a80130ba5169e2d386d305861d56267848d0e1f0054009870e8b4f1d5433982c3099e123400a80130b4d1d561658253113e15dc3e8820705d20a6c3a8c2c3099e01bc2468435002a004c07085af06120f223a6c4cf091a177e00a85de8deb072437a474985ba130c15882530ada1fec303829f09b2142c08985ab06351d16385873f851e1b4a393c1eb09cd1bd60e2826e8db3068c43c46bb834613f234ec47308f6133c39a82bb0dcd18fe11984ae8c4f189c31d863f0d6a1a54328867b8cea08bc32cc16105ee15e441e83dd0dee118c22e84670e061c1438381a309ed18fe31d863f0ce219dc324866f045e094c16583dd05de19f42bb87d11112191e22e868a8c7f188434886970c960b2c44f83dd07b615f434f86a90a2a118c21584670d560e3c357847b046e12ba310c6210d6e193412982cb113e0f742bb86bd0fa2222422e86ca8c4308bc31f865304a60b2c17785770afa1f4428a88890cd218bc33283d9079a196c33186210cd918fe117816107ba0bdc2bd85ef0c561c44231845d0e3a1c7c0d188828c5708bc0b082f70afa14542bd85ef0aee1f441ed83dd094218ac31f8435003d18fe080863e8c8721243d2463f88ba118c0f281a30f5518ae3b3876b0856116c22b838f0eda18ac3b4463b8c7619c415486768c770aac15b86b68c6f07b414e462f8856115c1c7845b0cce19ac315c47b095d189e38b86e10dfa1b0c34186a50cc2187c311c28f0e5d187e15882530596227c0b0822f0aee15ec3ea84cd0fa217bc3c9878d0c3e1d8c3cb8621911e10d230fc05508ae1e44309c1a303c9182e26182768c0f094c0f5829c8c0b1a8434d84e68bf31d2c3bc863509cd17d612585e104c617ce3de85648bdb093c12884e48bd70ddc1b983bc8bd319bc0d386888bc3092c13c45df8026177a09bc0130b6d024e09b80928943094c25040178c86005a2eac6370ba9174e30285d28b93185c2e445b78c3e16da2dac6130b69177e31787448b5f18cc2d745ad8c7e16b22d3c6070b4d167631d859c8b37191c2cd45978c16165a2c9c60f0b2515d6313857486ab18ac1aa4309807e0c2217ec62105f90cfe1c4833e86770e2419d433d87120cf219bc38106020cda1aac62306a9005600a83548017002c1aa401380260d5200bc759002d17563a680168ba7196400b45c98dea005a2dbc727002d16d636c80168b5f1d2400b45ad8eaa005a2d3c67b002d16763a880168b371d7400b45978d3a005a2c9c6bb002d15d639f801686130c2400b42fd85fa005a1a9c353002d0c1e183801689d715d4275434f8b5e0d3a03ac5af00e9000e2d780028b1316bc2d645838baa174a207c5ed081d14ce2f685328a5b17b4296451b8bda146a2b7c5ed0b11154e2f9859289c717cc27145038be6140a010c583004115062c185408a53160c2a945118bea) (ReplayFast.packedGroup 6 0xa1437b47f5899e11cc3fa806e8c0f1cb430345f991b60afc39683db0e660f7439488630c0d05663fd81a7049a1cac392861d01721644280804900aa013c394845d0e6e10b40e581c7087611e423a806f093212fc3e684ad09aa152c170838f080605641d684270bf1236e2678137091a234614288a891270f7439446198c32224c468822f0d9a119c46cc3dd0d79234642f80b911a216ec0dc87bd0af2157427981e505de015400f82cf0e42235e233871091a3118423187210d9a1db4278822f0342230e02a88d2912702e4468889311860ad403788cb11ab1c8423380a4919713c416788ca9127058444984cf058e1a3423383dd0cf92346230846307ba1db2461c893099e0a94163806f0bd219dc16788cb0371224e4498487091a1e1c0468013002a005a2ddc1a10b75224e16384870d19186605c823d11aa230c0b781611126186438e8677034e234442f86b7037211ec2ae87bd09e615443e485150af207fc44384af05de0d8c04948d588c6224c05248c3919a230c38e860f034e0a9442648d3843a0792468c2c70c1d224e11e80b909e20a9c3de85791125233e0d080dc919b13c41538846919720ac17840f781ee0f22464c5770ff6136a463c7fb0f992316289855c9187217c35b88c18342213245dc2d505ae13d233dc3df0e21196601386590cf61bac23386db07b216d43f886e48cf722ec42082810cf522f62e0843c91731214387467b8e0e22e415282c3058a19ec35a48b9899e12144544659804e196445c88bd117f0a1436a48bd8cb222ee14088b98da20a3c37846598cb222de37788ab85021b4a32cc8411156196245ac4890b6922ce16780428b6b1b7c2da48b1834610ea449c89305dd22ae45582a505021bb411e88770c571ba422e862a915f05bc0b08686915708f4267847300de0b3c14081670d6621bc2be851507b612bc372838f0855059e36f8167099d1966368823d11560a9416182c50d6a196433a48ad87ba1bda455c23d099e11cc03782cf1152123424486b50e060aa443781a310ee15e4382883d08ba086c37b48a98df6005400580130b91229e41f84aa81ef03dc20983c491371e6c0d186c491270b3c00f487f80861bfa420c6530ca2210443f8891850a195241dc23308f60e5c41d487f90fe19ac23086670c8a21ec2ae87c908b619a4233842d0cb6222e187843c90ff0a9c11e887f0c8a21ec3de857905de0b3c336487f847a0a9c22b86690cda21de16782ef10eb1fa43e648418ca220e6140864e902f12542a940438982010a3fbc3d90cb51f3625f849909ad1d16262805f839a10b42274027804e017c38587170ca61d243a286b7049602e40d082650aba14543a486b70e2a0f6c38d87cd0e421c3c3f8c3a308551c3e005870e8f9b1f3423d871d0fab118c05247cd846610ac1c784ae8ebb1c7c3a6c3dd08ba1c423a4c2bf0c1d187e15f8852874b17cc1324159880a102440640dd80aa079202fc02701ba05641d2805e8b0701240f0409f875a038c04f405f8c3e017c0374231846201840ff425f8f4e116c3d2405f84a6130c02f85190d86068412f85650bf6205a12fc5190d860ab43b9825d0f7a145c12f802501661a0a28cc773057e1426046874c80bf130c12985190eaa155c3e8856d0ff6222426c84d700be160c28486ca8b07130c42181c9086a03941298889040e0ab414e829f03de0e742c183e30b560f6c18d41c18d821b34242852080bf130c12985190eaa155c3fd84d907061f4442181c5086a039426b8885040e1574279856d0256125402f82a5053a0a7c1f183db063616a42d585430a1607c4118804f0342079202fc4c304a61d542ab87fb09b20e0c20187d1086a0394070820709ae22142ae87c90aa213cc2b684cf08e61f3415681a104660a7c3ae81ff021a017c09681c100c20f6c3a441c183821a223e6c3c70d891d5605c861b111a099415286c1034e133c36484890a43002c29045198172130c12982bf105a11cc246848709161d540d382650aae15743e887fb09e61f24444884309b2135c0e1838309221d743d8878708aa023428c475d88820bfc18c87d5009e08fc0f247558efe023400a862f8026167230fc25d04e60a6a0acc159074b0b74037415982b218bc14786ed051e1b8412987550dca187c375842b074a18ae1ee86da8c3f130c14786b30466187c444862b0dd11d5614783db0dc11d4636f84cf090a16d600a8013001616d2317c1590e76164c39982530c5e1ce430f88890d3b116c39b462f89861ae4119861f11121cdc315c4570856109434e838f080612bc40184d88c3f130c2b385fd00b3016426c4607802a004c00585b68b270f6c397415982b21b5428ec6df057e20b40b3c08d091a005400985b482b30b0c1478137899e1234396808d002a04da095c4c30392127413b87ef09ad037632a828f01ba0b7433640dd8c9e164c32682ad04a619843f2855d0a2a155c2b687d10cbe197430186571112181c33480250c9202fc06e815907de04aa0acc55f0a4e155c2b6812700c218dc3e640dd8b26193415682530fca155c3e8855d111219a428a80dd02571994095845b0cd504ae119862e81bb155c3e8856d0b26193430387fb0cba180c0b381590a1614743368253098610d426c829f080e044407740258582133c14f810d025604b4012837b002603722c9c65f057e))) (q (q (ReplayFast.packedGroup 6 0x214406c82c900f6026400881f50402079c0df474d912a111438e870b12de1b4c14882c305260a0434b86b70ca61bbc3a6871f127a23524b7c895054a029438f845f08b61a5c39081a7047a1d34329828b0dde092c3138260814b25bc34b829908d60294329496f885a0a940d3896f0e42119c388830f087a17042b083dd04c225c6329824b05161bba4b7c42d047a25c4329828b12de1bbc33b893d058e1ada4b8c1a7054a02e4134855d0ab61f242bd843b08f61adc16387f30ced25be149828b0da61bbc05f81cd12811056210814b082925b614c82930d2e1b4c0d381cd049609dc2f9826092bb152c2ab48958e2a25723eac3f70e1d111622287170faa119434b444587e6225422283b68fab1f5423087208fab1c2c3ea865312da0a4c369496d88ae1c7c4af82a505161bbc1258723011708f4169808b110125ae4a8871c92d3254c307496792a6133a44ac71512a2225438749538e2a254a4b2c8890fa60bd24b1c4990e452586231871105260f74329495f8e2a25444aec70f07ee133a4adc093126d256611e80dc92af0f141e481510825255638a870e92a31c544a847cf8f9e0bda4a9c3fb0e1d2546244870e85a30b440ae82f0929f0bc44158908929b12d41d483ad089e138c2c38336929706c41324947898602fc4a3494988b6119c19e4947856a0b4c2fa494584960b4c13c49438806054c2124941834e092c2c8493f824a049c09e806b0a0606d23f3c3370ade16520e5c44d0896072c3f383368fe30edc1dc802d065d0fc61f887f0859b11dc166493d834608cc23d84fc92771c4449cc45d0e3d24de260840709a924d607a88488fe708f43f94933821e05540924931867203da3f7c2dd04a6010c3f78206925f1b6c496c45d0dd124ae12982dd111224a63f787cc87d7044c1f549278ece0ce43cc42cd885e22c2099c2cd02660bc212dc25b075a1442099c133053d0b6612982d885b7094c07282da924b08a416a82ee9247150c0da492184a6222248fc2dd09ad247632087571019034611d816b05ed031634380c501a2175248dc8850c2924062188900923308dc3484917858a133c24288ea8927124c2254197832e07140ef46f584ee1bd413c4915809206a40f2418b83ca062c0f1459f88e207c22a9c31509010b6e16d8278804f224c01384790aa5085e25584af042e0cb62cf832c80b31fec02c490f859e08f415382ee8aa31dcc2a847598cbe002c3ac44838906243a489c607090a1ce2488c487091a23f2241c483091223f63c38015001623f2487c7ad0efe121400a800b0c5d23d624388f4921b1b3424186c8921722a424686b4826f04dc35c4909849a186a483c233047a1ae2482c2e505c606d2481c2a5057e06e40d086b69203066c21d47598cbe1d6216fc4af05be0e6c0da47ff85561ffa47fc0c501a2174a24bc4e309ca06d424b859491fb004c00b48fb859e21ba47cc8e704a61bca47bc37f070a12b247ac48b0f5923ce27185308b53138c2d4831a902f02e4278416d82da205a1f5c3ab07d610141f3461982861862476c38507061352473c303060a152a40bc04f047e0e6c27c475b881218621c9c3b10a950b7e25784ab0726205a165c2df02eb127426b40279126110418a8552804b009c34b88e7004a1ac434a82cb04a6192c261875b11da23cc44f85770fa21fec21a820709b203840ba86a691e719bc16284cf11d6121424686af0d220aa429a48ed82de0584354866f058a23ac452842a91d71a8c476475b85d20a6a012c69711ce1a5434c828f0d620b7426186a504a6192c34980b9004a19bc15782630bea155c07080e70ff61a9c0ba84d8804b192c352869301721a8c16084cf004a0ab4348808d091a23aa012c2630eb60092478c3db0c9514ae26b81c30a5514d626182cb04a60bc42bb87d10ada1fec21a8277053a0a7c47084d909ae038c0728217031e0f8c08c81d30a6a148a477c0b911970a9c46548e78d2e239c140869291cf1a9432588e70d5e119c47448ed801623ae00a80130b2d239e47388e987ba1a7a473c0b9050a1a6427885570ff6117435686b111c30b3c3e648cd893212fc26a489388ea10bc21d441b895a106c26d4805892a11d4255461985c21362284c4991009056624c87cd0127200c2554027804e056437e828101260a1439740938e2e1b841268661054e024c3ca84610f2214240d385df90560982284c5090d86186443745518016177a284c7730a120b1c341806f06c70b3c44f40938dc20a9c126862d047a233436181a111261e4423d87e50aba1ef427985510f9214542bc81ff088212bc17b82ef06c605bc0b08092912708f41538457112523363b98509058e1a0c05981611199224e037884190ee1e4a32cc4570f211866167806e82b3009c42086590c320564470889291cb0a1437748e191be119c2fc48df87ba236a449c7390eab119c44945f9850a1c1a0acc8410c3217e446f8841017218642fc87550b7623842ae85150f9213cc2ab80dd02b21c7435b871108f610ec471c45d085a1c7a0acc5bb01ba056446d845d050a1ad438184f70e0905660ac873491c309a41328867049a0a1438547558bf21d5446fc2330d72236614286b48eab118c3aa81a111b11d5622b846301721d54388871f01ba14ec2f787bd0bba09a415287f48eab09343aa855d09e6037446ec72911b7) (ReplayFast.packedGroup 6 0x1eee26287ba8a1312fc28447e787061f9a02bc2ff00ad24763c2891c921b075c01246058c12181247fc03f1291027e12b809e838324440e040c9819223fa47ac8f5121914863608520867b00fc19e497b82e213d2249c3ab075a13ac2c68507066e124a4bcc23d03bd0e9612580b9074a09ea4bbc20712eb13ec25e4973843a09820a7c14f108525c6029804d09cd25be153804687870f0c1a647e7880e10143f3496d87fe23aa4b5c3fb11d525a601d803f0791259e3fd84d68a331464361483f88f60c4c41f886c92c70b0427bc3ff099d0c4e0d684f6840b10b4102430d861a0c4c3df47d98fb2112a4adc49912b5127e25f82d5093e135a4b0c24d008d0bce43a82f292bf0b3c02349538e5e08dc36142eb897e1ff2104c20905d61e3c1ea878c85d70f6c1e887988413198433283cd0cc506360b882eb053a063410484e692a31a9435483cd0d4d253e493866507ba1e3a4a0c2a7129d06fe0038011037d24ee05f80b30cc124e611e82ee92070fcc3f8480b85620a7a388c0a90e21161624c844c89bf202c21e405789be161402b485987e6083e1dc83b701520c2c42c420b841e082c22648e5833e06c42f684e311c702bc13148d7834e110246ac24b04c11fd62b087f491731fa43ef48b78392071427348ab82a203e244ac30b076d221e3e887d704f6113c07083330791218e07083c68127024c26b480981aa20220ecc24b0f8a158427d82ef04ee07641304847898a07340de8343089d022e169808b093208f440c47f5836a13d427185ed0156098a3aec5e704c11d260d381de8e430944271471186160ef235bc49d092a203233dc39710d9030e25f84990185045e2608499022d189e05483b881430f241e28151014203e22fac74d0fbd0dbe2b385fd00850c8646385d885430eec1dc83fb065d033619080cc81bf0e6c15040a5897210fa023c0a50e36011c32980df06de1c82192c1a710f1061e3f487ea808f037c39088d701be1c84023845b0e3d011e06f87210fea1c5c2fa82a5064a1c2c14586ef098a118438e804712d9037e06f8697030e0a643294187814a1c6c0c3867a8b87170c256418781be11ac34b40df814a1c6c192870b047a1d2437780df054a061c38b87110da6092c3ae8677058e1adc31387e48fc30e5c256475d82d202fc17b874d9056098a388c7110e3a061c4b087168e23061c38b80df0e921bbc052871b0e221b4c16186b7127a1d72388c0df054a0c9438587490dde08f4313860e89fb11ec255418781be0a94192870b0e921bbc11e80a50e36061c38e84fd05860b1c36986770c1e05a442344fd8d6e11ec27e460f84961f820c3c0df054a0c9438587490dde08f4052871b0c1e0b1c33b816905ee15dc3e887d708ae1c7c0c387228c1f254c06f8325014a1c6c30788630ca5183e1dc80cb019e0b2206fc7490dde0c9438580a50e36037c38b896912ce11cc4b584fd8d6e08f40d1893d0e3e11743888397095e17942ed85610a8220f44ac88b10ca612ec14986d310be1f9206fc0df09fa1324307470f87b6194a27ec7f50e2213f4231871c89fb0c94385823d014a1c6c27e867702d218ec17b8579107a1adc06f847303461d3227ec7f50e22037c3a486ef09fa1c7438786b7127a24e2387c715091a1c3a3fac0a507b21c6a3eac60f0d6d037e192870b0e921bbc11e80a50e36037c00f867705a605a417a85770fa21f5c0c3875d8e3e11741ec87108e931d24192870b014a1c6c0b7875d047a1f5415282f70af21ef43fa871d10c7118c33d47f5854a11ec35b82c3058e1b4c33b81a7016609a23eac0a50e361d74239896707b61c5a3aec749064a1c2c11e80a50e360f7c388846308ba1c7438f842d0eba176c41e843b034e22aa3aec96309551d2614586528e7f0e5c0fac4af03ea17922e1c5c3089517d638a88b912cd0dbe233867a864b0c9414b8652864b029438d83250d2e11ac33d40df8e2a0dbc26740db81b6001c06f4325864a239227ec4fd12a2133a192c3250e7d13f638a836f87fe1c3a192c325015202cc05c867710b61c5a192c0a50e360dbc38f84c5039a0c94388846308ce1c74390842d04d6069c4a085570aba1f5c3e4844d088b129421d436f88ba19ea192c0a507be1c6a052c3250e2e029438a870f07ee1d2435b836f099e257c242871d0e420a5c14a82850ca61a5c377893d0eb90dbe38a870f064a1c5c05282bb0da60fdc3a486b7052e0a5417c86530d2e240c0d0855d09e610ac43183a30e221c8411980dc864b029438a83f3064a1c3c44a82f90291079e05c85f4814b079c4a881e708e61c2c38e84450e2e0dbc15284fd05860b1c3698677017e029434b81a704d21f2c3a640a588be029438f474d843610ec471871089fb0dbc15284450e2e1c740f384730e161adc3a685c10ac21f54369829105260a0434b86530dde068c11784fd0eb91f560d68261037225c23a6c6b70e9a0c3c388846b08ba1a5c36c871e86df1f5422287170e3a079c239870b0e2a183c35b801f0e1e12141b78721085608dc0a988870af215f441e85150e9a1fd4187893a910f0bdc17a82b305a622da3a6c74d0d6d1f5638a87d48e9b110444381a30da60a4434b444583ce0fcc192c715076e0dcc38742018b8207d62a080dc83cf1c5422288950e9a1c5c1f983b9076e1c3c136832506ea0dac0a481090252)) (q (ReplayFast.packedGroup 6 0x130c25f82850657115c38241db898612fc0ed832b050a1c12195c1db09860cac14286fc865711740ed84c311bd076e02484bf0e6e1cbc1ee845d0e51041622d873881a31d941ee878c810b0e7c3b64049820a12fc024808506561eac23184610ed61ec40ed80d103421a2c36582c70916133a195c4bf0092021425984b7034e09942ae855b0f9215ec21e830b076e1e4c1ee8047121e0b5a042c0a90172197a024c01b00920edc22d80fb08ba115c04286290ed21eb4068868903b616ec163808d099e2634246862e83b712dc132821d12b1021625f84b7034e021416b8763017209942ad857b05a902160d3805507ba1e5411e896f03b5012618584c10966116c024879f08ae1e6c22e81a7087a1d9444c895880930ba40eb80fb04ba0a6c1858049096612dc19880b9010a0f2c22c87a3034e20ca042c3af08ba115c195836b0856054c042433188b60c2c02480fb04ba12cc198841108ba115c22987950ec61e4411e8055034e1404269c8990879114e2b58903005a0dcc0a480d90252133a208c4bf04be1e3c1dc80a90e3613c4415890e8663012417484bf01f6001c12f878f077203440638686800f03d41e48935078e001c208845708a60cc4197827f0ad60dac063889d10a10b564878046820b04141fb83f307f212fc16a82d701a21076323867c85af0b5c3b584670f610b5e22d845d0ed90b5602a82d708b60b5411e839f87ba1e5216ac45b08ae0b540ed82b50d010b5e1ee879285ab075c12e85e901a217c20edc4b712e60792082c0490982130c25f80fb0f4a1c0412f80d10d0e0ff43cc894f01ed034625b80b3056a1d343f94049897e0f7c1ed804900d71e4c22e876280930f6c1ef84170982130c25f86c107d201241fe86de809305bc25b80b3056a17d4269804904c60b540d081a50abe156c28f85270b6615ec093841d05ee03441ae837f03b624fc0198104809312dc05982b50bea134c16b83df02de130426182650b7e157c117823d0476147c29385b3024e10741ae839f0b46168428d8503009201aa36fc5df0d161a14498867c8d8305bc1dc80a90bd91a8e24585208cbf0ee43c9462981520ee44cf45ed9196011a2efc6fd07fa19d22dfc4b70bbe0bda1c5c3fd07f61a021c3c2cf054e0bc200dc5bf0bda1dec1c3838b003610843b083f3079e1dca2f6c5bf07a61d8400dc46b003516fe4de877689c70acc3db418d82ba0632258c0e703cd006e00d86a2872b0e54257441b839a1ff21c4c5ed04d106060a9890c82fb05bc042c8ef008d01f62fe841a8037006c36f807d0ef626f4258877680fb05f41c4801b0dbe021403e8293030216fa1c4c3890ef626f43bb801b0dbe12c61ea82930cbd0e261c4838b1356006c36f82930cbe0e1c1c5842107ea12c2214c7ef008d05f600d828f0dbd006e00d872d050a1e2c0be86fb06a30b74023417d87120e2c1e2817d0cbe006c14b872c82fb05f43bd83d50eed05f63bb801b0e5a0e1c1c5835102fa197c4b084e30df6081c2b287bd0c521d8421481790d0202cc13584630efd18a600d872d02fa0f5c32f44e380360a1439644b187a21dca1c6c1530049006e3c5801b12de0e34127c23d03ab21dc023401b92be1e0c22b877f096225bc0d3838d047a1d0431482ef0af215ec3de85ef04c209a42808749049e094440c801b09c612740ea44b1871a08f43c582d309621e0c22b877f12de2612258c38d1256011a1c6c387071a1e1c36089b50efe26ec39689b90cbe0a64149828b0d461b7c37d89b7034e1e0c258822310261e2a4dcc78708ce1d844dc89bd87120e2c1e249bb8f0e0e241c582970cbe119c3b083d7135526e61eb8776936f116c3c349b588c21e1a4d8c1a104d126a601884ff09e9260e0b8850e9223073413a471584a6260a0bec17d0b7d1b0624189a908e61e1c48886c108b61c5414089b0936720f412449b18f061b7c19285c10ac226be44680468e2b116c3c186c10df61c5412989af0dbe0ab44d249af8d8226bc117828f0e5926be37d86bb0d8126b60d381e093570f143bb49a993521a8a305c24b05a6182a4d4c4690f0d13360b084cc934f069c19287cb10f526960d388710649268e1ff8014934308dc453c47b114e0c4a4bfc97f10f1267e3c880b90ccd267641587c6933707342c8427d8f56069c374427584fa12dc13a499989821b8a409c2d31025265e3e887fb128a26562aa84d8883715ec2ee841b05e9204e44188130b4917c635785f10dd5264e375823d0d252646354823d0f4d263e1258206931b123400a498b8d521a7c1e986a693131bac3e686e890ff21fc380498781660584426498585de20ac307498385ba182a2f6c0bb0bd9260601c810a83ab14c40ea497f8932229a180c30f060125f626c821909a922a61ff88a8929b0b4c16786ee8b8f1ebc169870281e3119c3ca40498002012405b80f1020914160d2819909c905ce28281728543068c309847b1132086a0a8c42d0986073422785cb0b8e13ec2fe8873111103e61e280a102a20a8400380f89293069c216824b098a073413d85650ad220f42798513108f211c21e49458986251241dc42d098a073413588c5089d085e01a82168fcf0c0c4a44301834620ea056c3010fcd027e056809e842f23dc10b49498972253224bc385092d0c3617f830c8d6f0e1435b40df86fe037a45bc035116d) (q (ReplayFast.packedGroup 6 0x11c207825305a612f43e8857711f60a4c2e8c9610dd6151e4dd8750897b22244ed440f880e103c237c2930dc5103e11e840305a6103c3e8857708320bd2207c9d1008d0e7614986e8833322a42038409080a0e0c19582d301f6092c02389bf0c02135c0d28199138210d438a82d9111207141ce84bd06060eb419f8722873b11bc1ce85d10bae103c4c181a7127d066615382d3049618842b287d10f7a145c2bb84f111aa0a7c14e8925016206642388546834b0a9c169824b0c42243c3fe812b092a15dc0cc81a50fa215b447389c1086a0a7c14e89df8136000a4eec1a70496169421685650f7a20f413583b10a2116ee20184490b7501f611e82d30b4a12642b3807c91530cac169804704a6136430084fb111222a44df89db85262766374845b0dd5258616282c70d6522a616984d90c0213ec21a80e104a622243e2890f05262584374884913551e0e2d284990ace17f426d432b85161bf433a828b05261b4437c86f30c2a011c3bf87830d6a1804163832b0e06069c3fe8707090e22a4267432b88c21c1c470832a8fdb07343f649d7839a1c524eac2b5017e26764ce82f0936b06a44da49d38aee1f444e8c8630869273e2b385fd09b127360e68715008d272e4ca843490d71fec3e8833910d6038413a45558aaa10d2295c339111e09d62958274840b073410247d38fa61c524e4c4610f4d271e11782b705dd271605f87c693871ffc023498382ba260a4e0c033006a09d2014c029065d26fe15381d8937b010c39846218566188445549bb87fe16d21b2c365088126e6009800b0ae926de16e870a936b0c6421e49ab87b21b6a4d0c4991341268e223805b8016016a498c24d126126663d181a7131b1ff438d497d891a181a4bdc3d90e5125ce3cf81a70ff925ae17885770af21fec3de887304c125861e686e292bb08f443b49598f8a158442f48e38566068442b88aa8f070b3c3c1485f856a219c128c85f04a2238a433c92510ca0bc443382f6929f0e2c3414783854e09343e285610ae61e0c178493f8fe60e1a49ac2ab054e19ca498c95d10f5248e3d3899110ed23a61638487099e0ffc19448c18fd20e1a121c24309b122ee0b487ff05e21cb436948ab856608bc177489d924607c244cc7fb12f9219e11d88ba90cb055c0b284f490bf14141c44833859e1c6a1c4c38904c120be34288b30ced1e0e43d84f105de06943c1482b90be1b4c15486b2831b0634177481990ca1a4a409c1a7101f011c3fec90f0fe720ac43d47b7859e1e2e3ff87e911651e1e11788c08eff06843bf4783816206323bfc87b105623ea391c24d054e0b3c14f85710ada145c2ad85770bf6098449282f10eb614144bd44c18f2e13043c646c18ede13043b245bf800e2664376447d87f61d620edc47d00ce07fa003c1db000e16fa2efc7a909821e622dfc297050a1dda25bc00b002600542ce44b3847a1f820edc4b70a9a117c037854d0966076c26186950986115c22d845d0e061c1c37b81a70d82177c37e454d8a9a12fc261870489671cec26186f083b7001c3bb81db0d621ea422b845b08ba1ebc3da876f034e08f42df868f10ba1e5c25985c10ac221ec39141db89861a54261870108ae116c22e87030e0e1bdc0d3823d0b7e076c2efc4b30b821f1416a41db8dfa177c0ed45bf856a05a42df477b90f6011a29fc53f0986130437f47778cda130c32844b7851212da3b9c45f08d60cf2259c4b311151d861f9874d86460eda268c169119512de2688007096612dc14586550e9a218422e865b08ae199c32286c104c219842ae830f105d1346003828b0caa1d34430845b000e1d34336845d0cb61954332864b096e19ac11e87610c8a09842ae855b0a2a15ec2684761800e115c3a644d18fc2134449c474d8cda12fc334472d8e5a0ad440747498e760a9c39147418e5e0a9c38b472d8e160abc33c46fb81420eea36fc3fb06511b061f981da8c8f002c00980150b5d0ca6009800b002a17520ddc00b03750c8e19483230c5f0d540098015060d18a60098015001616b22fac0150ae916ee19e83c48b671e3c1fc86828b470fec30345a1829223aa28fc733050a1c02229c76b07ae1e7207cc0f9079110462b185bb0d210f2e45583c4800f001c037401b8036268a1cfc01b1319002e00d800a8027006c009408d8036023200ac01b002901261db802d0771001e02484c3097e0e7c02484bf000e1042198c3db0795001e024845d000e0a2447486a4800f001c1f984530986012425f84c106621c1438089570672140e1ef86f688a70a24003804912d5001e25f84c30092001c1cfc70508be1a52003c4bf0092104428180fb097e130c02484c106620ee41cf834104ba114c21b8285000d114e02484528a0712fc0248411097e130c260804906620ee407d839f08be11661ef86a888a7117c22b86aa873f0e7c38286f7067202821cfc39f08230a24356439f88be117434f43318d4e0a2437f41db896612dc1dc83b701520c2c4194049897e130c260804903b6104419880fb04ba0e7c1a0845908a6140c14283f30e01140e12e84c3098212fc208839f0682114c25983b9076e00b41978373050a1c0c38081a7105a219c42c44538de21cc439983f3000f0edc003845288b3130c02484bf08220f7c1cf44118e0a0a1439b439f88ba2372198c331009212fc22b87368663) (ReplayFast.packedGroup 6 0x4330816f008e0e1c2bb87fb11c21e4c0c6845f0d4906363c7816f070e15dc3fd88e10f261ff40d3865882fb08bc0d0885705d904661d583ad0231042e000810b02fa1e9c33283dd08ce1d9a0bec95f0002042c33286350ef225bc38d8817128209342ab816b02b615b43fd829f059613641f1850f0b62108a085c17d12be042c000818d058e19241348652831b042c4b780010ca609a4324818d0cd6121c1b284ce84d324ec268418d8712104c0c684f104d2155a0c6c6030cae197406080b1031a18041c1418d849a0632209c64b0c8a2574207c4570cd10e2643d87fd0aae192c134c7fb0705042e4b780010c9a09a4329877f0c96180c32b865d0512042c32843838f9a0d7a1b2c3ff0eb10d7e22f866884d324ec13488e30ca20a2432542df86be0d92000c00105be0a4c37642df851600043d482df05321d2438486b107061ed422d846708c21ecc19e876f0f5e252430780e10aae0f243eb82050f410e0e35887490e121cec125823d10ba1a3c0b482f70af21ef430787af0706118c3b74383847a05a417b85770fa20d0422b87b3067a07341e9827b0f721e821b3c83111a90d2e0e68978867f014c45b42df800213ba0dac15703690b4615388e110ee1804120822d0f8a15842b982f104c604cc05f8172836b06d427a88e5071109a60b489d484a30a9439782c7008e254c43b418d8f8a15842b9818c8217042c3fd8043054e092c16987d10ada1fec4a2829f0eb6136404d83e3067d042e2ab85770f8e0b44058810a831b0a9c1c3818d10f506761ff8606829f21ec2fb88b2823f0e141c184da82170acc2ab85770f8e235417780c1033a08d411284e6819f126445340018532042c000811f0dca033c36f83b8823f000439986a905161c0408f87a50d521ccc22d87a708ae266208fc24b05a618d43a58779039a175c2d287a70aca1f443de85170aee22ac36388e90d0e0ad438d814f10ce0a7c088811f0a0a09a20c4c2b30fc9052e16985d6821700043c787330516042c3d1814b0d521c0416981a713ba1e9422d8171931a1e9a085c0010516042c4e4414b85261b92085c7330d521c04066c2d30bae115c3d24023867a255a000c02308320334011828b0de200044db885d0e621a64378810b0e5a010c30085610c1e115c39a410b8e621cdc207873907a603ce2338728819b008c14586f1136e008c34c828b00020a4c36a885d0de21cb403c85570c1e1cd422b873708c2175c39c40798fa21fec4ca85e080470a2c011869505a6000403c86a7008e1e2c42e866e80f30b4c42e82930cde05c43494023804600041458079008e253442e846f0f161c8a03cc023000201e442e8047054e0b4c0ec8601116620bc26b8169034a053c3cf81cd08b61e7203cc02300020a2c4a6807880fb0dcc247407980fa01e4400407d90ba19d203cc5770ff621fa011c2930002217414580230da20b4c03c85770fa21fec4e5804680f322ec339403985a6265a011c28b00020334169885d00fa008c345845b008e1cb434681d9034a180426b402385a605a415a82f10aee15e43e887bd128a1f1c07080a907920f1c1dd841300f2052c0858023069600e203ec2d300fa16942b287d10f7a15dc0798461008e22ec2f4887a81e71a3432087570f0a217a066c94d0c2a1be442e86750de625642f282b502d20bc42bc857f0f7a0944066870508b61c1c11e80f30806101420483c506721bdc3f08397092a127416f859509ea0d9c02984f881e725ac0d384570e050336379885d0cea0ad430a82f10af21ef412885450aee15b437c89590c02112426c8403078a03cc19e80cd0b920624023824d0efe0a7426b849f0b3d05c64b7816905e2265c2bb40018516000437889b7000205c420cc2930da9103e24c887d0c0217fc27d85130f7505c6000828b02e21cbc34c86f10806101c39884190bae103c39b85990e51106639c845b0e6e11844ee8734881f0f64397417180021cbc1ec872902e20666233873882e3000414586f10d321cbc1ec87290f06117439b415d90ea1ffa000c1990516000441084190d2a100c203825d05a605c40ae86a683671adc26b415d90c62512000c19910420664145869505a61a9400086ad12a20f6434f89cf02b905c63e885770b010576447894480030664352828b0d2a0b4c30486a101f6103c357849909b618042ff87c50ac213ec28984e3128a182c07081d1039e16ec0ae8171130613d42c6851b0a5a0f343e980ef066e000405880c3036621123e9c44906820cf41e4898a8b7709742c0c81905e1103e352846707b21a7a195c2c710a506660cc832b0b02103c16989c30af21ef42bb87d1056a169430786590f2516062c0840708060b4c0b489d50b761f4c14982d30dd21b8c4c982f50aee21ac4d547d385a6073402387d30ffd16ee0b482d313aa160422d82930dd2101c37184670b751606169858113850cae0cc828b0dfa0cac454c2930da11d461ec86f68bdb08f424c88c905e90cae0b480bf0bd9066619581990d061c8c3a8868b07b2117433e475185a601f44ee868d08c21a22391c2930ce5175e24c87cd12521fe43dd44bd88ae0e720ccc32b05a6066402384bd0c02136445984030f1a0a4c37085d70f2a03c422d85bb0f25175e4e9890e897b094c16987c509f622243c9845b0f2a243c207c2930dc1066619588a90332))))) (q (q (q (ReplayFast.packedGroup 6 0xb6c38a843509b2081c14f81c501c60f8c2d44135854a18ec34080c587ee225a036c3dd008b006c02284a300da25bc23080c50516116c09a86f70ed21dac16981778b4a17cc307413592de097420b81890c7a1e043a987ab04fa1c14187860f05a6092c1b385570abe15742ad84b9086210bc3e8856d0fba13cc3e4857b128a182c46b81c906760c3c117861308fe0bb4029813502e6203405f8176831325bc0d282d3049616942b287bd0c1e23543e38189082202fc47a83910d11069638181a7061e10b421e85c10ac21dea062c04500da118432d86670c8a0c3c3bd855d0f9210f421681a480db0114062846108b60e7411188230036096c187821300da0a941b68487099e0fdc14985b484b70a4c3734213839a0b4c187842d00da011c12987150aca15a428b883d0a22096c289829d049210f44da830300be1fb4109846d033600dc001436d85261aca111c28b1151031602284610036011432780c50c9a196c333830f0446194403681a588b619a2062c2c3090e0314267406d885a08bc0d184d31105011600d804512de01b421b845706da0a2c0d287070f620b4c12585a50aca1ef43e38189017e23d4366868d07230fe40ecc2c7099d06964b7839105a607643008047034a135a1c8c01b082e1be430a83050e090db600d84570cd619a432e8603065b105c182c04b008d01b64b78305051601b43b686f70ed208f4169898480db0c14145825d082e01b438387ad0be20b4c125830f0c1e0d9c2ab855d097210c421787d10ada1f244a2860b11ae0724196833b808e0a7414f81f10276026c2a2851b079e03ba196c1c90c1e156c2bd855d09e6157c3ee830f0eae1e14320822f08fe184c176804d00a604d445b8173123a02c40bbc3ed076901b6145823d065a0b4c1258881130a18842bb85790d921f443de894511aa1f1c07080a9017e17a41fc82c702ee01b40468980865b204c38143058cd6191440740458446011422b82d105e722a417982930dd50bce0a584bc85a319ac20c8650808b088c16882930dd61b4437386db003601140b3c2a505e61acc369893507f2059a179c1f71055011616986dd0c221b5c022804685a3006c33586030cae197432d86510cce104c3298045054a0aac15486490c9a0fe42d342b780f2155a13ac3d70dc509c627d80e1122104e609c817284470a04145864e808b094c11e82ef0aee15e42be87d10ada1fec41e8515100a1c5416c8435053a0a7c26b84d9038a18641f1809b044611e423d80448447086c25781a907320e4424b4221853a08260c781d283f70bfc182843883bb01540f141af809e0154196418591da200c47b404b849a0b3c168402180c606bc0258021117903fe16782ab05e50336187842d0a2e20f414e824903f610f2064c0c908f626cc2ed40c9846e13f2062c3f70eb1019e0d1847b12fd006e064801b0d520ba41d780ab05221b9200dc0c905d2000433283af01561b94104801b05861b1c0eb82c50d0e061405a80668037032407f801b03461e8c17483af01561b941408701019a272200dc0c905d20ebc05586e501fe065413880c90d8e0ba41d780ab0dca0a043808209000219940eb804704a6077408e88e9018a1e9c4c8814b0f4a006c486815305ea15dc3e88435040e0f7407082210f31077612981d7075e1a1c45781dd0556227c26689650aee1e643d287d1086a0f74070822190921d9a104c83301930ba400083af01560324080c3db0c9d03261ed82810522040407f82e90002192c32880c9089a0b0c02385770c9a094c3e881a31112103c33340c985d2000414086510522192c08080ff032a08843248271008e11bc335823d075e032410482f502a6006c4864209829619a42bb87d10ff610d445980e10412198a110c2e900020a0432882910c96040402382530ffe1e2c2bb86630fa210d444480e10cd2082642487f682030ba400082cf0e1d03fe17483af0002108c19d849f01fe257c14881008207044c0e9831b0b1214da080c6a902c20a0438081030d8e0adc117810105d9040e3548161023a0b0c08181dd8446264424384cf08020496101837906da08840c8410385ea04061ee820907a20402033c3dd0ece1c6c0b086a9045e0adc17685790a4a15dc3fd86350e96009426b83e9024a24cc093811300c2019c23386b70f4d03fe19d895f0522127c19d8423000203fc14087010d5208bc10483dd07a20404437804682031d9c2bb857b0bde040c070810103ba073432141038ff61f4448887a5124e09d207fc6a90d0e1b1c47487a713220a04380814b0f4a0f741e8892709a20bd407f810303ca14e43e887fb04e913462bb857b0fa21fec2f782750202079217bc66f0d221abc243896d099d049615b82f7104e049224fc3db08450cee21180ab0675108e00084230cd61994238c3d908ce196a237c75907fe121426740f781ee198a226c2a505860bbc117864c884702ac00086650c9e0f6432d82910c960a04328814b08ba19a220cc14b0cd1104e1678652842b0854226418d8ac20632055c00101561ccc2c9865487131ce40d3838388c21cd2134c2a50e5a244c27b8606831b0994085c24d0e1502ae000810b0cc21e3c0b7818d0f2a011c3a082cf049a0e1c2bb85790ada1fec3de829d09ae084c23884610e8618b43c884f110f6067c0d880ab035a000a0c6c10b0f1e) (ReplayFast.packedGroup 6 0x6c2618651000e20e208fc7d10ada1fec4e0811f10ca14cc470813984a6088438a41338ff605d2048c2ef05e224e4120822d0d42182434b81730122093426c87c10265024617882ef012204e20b5c3a902d5009615a802480cf08cc0334185898a1fb20b5c4b5092501e600380788073001c01c416592be1ea20abc007126104ae171812a826b0ad44c34123898e0812090c4c70961046e15584cc822f12fc20d4103800e0e92066c00703cd032600385e08117001c421404587e61b7a014c3750051008625c83b4803700842328021008a022c3d5801b08d21eb2045c45f0041006e022808b0dce0334381824b0b8e25bc00d84b10c360adc3cd401b808a006c04586e70efa18e4196408b85220082022c02108d20084022808b08d6117c3b5408b87ba008422f82990cd1011600d804512de008406480cd011602e4235876d0dee0b4c3e388c70aad032602283dd00360084045c299082e19ac301865d06090116045802105220112045c08b004211a400d8021020611ac3b9829105121bac36886db093203243598047022e19cc4b0825a820700840668103075210b414886d105a625dc129804682070a4437140cd85120082045c02105322092036c8230cb5012e16982b70f8d011622f86e8804b1f142b082ef05e2090411681b4804300842308021008a006c1d7804b0d2601b407d804711de054c0b0802480db0ebc02586930d5e1a84304841708ae0c14356404b88c6011c357833b08ae1ab443b82370d220b0c0db4021808a006c02580210d2601b42ad857b01f60ebc02388ef06c6054c012c0250cdd01b640b80468043012c02286ab003601b4233869f008e040c337828108b61a54356808b05560084348408b8586022a010c42d04a602d40b082cf061e008406685790aca0bb416d8715086a08d411281cf01c6181208bc2cf113e15dc3e887fb086a0384121410387f2245a036c0450036011c03682a50552022c348406d8036011402382cf0d5e012c20b83af05021a54129806d113e15dc3e8856d0ff60b6c38a8207053a0a7c47082cb09b2063c081406d81f619bc29a83f90719017e3e687f9022d012e022864b009625bc410404b808a192c14586950d56012c251845b11fe1ab4233842d0d3e0c3c149869306ce158c208804700be19bc16382f680bf011414586950496251c05f80e109e2155c2a583a907921a9a025c0450036192c145869505a61aac350869b0c12105c357804705261a4c02586ad08ba1a7c187805f0d2201b433782c701170314475406d84a60b4c4ea80bf02ca055c27885570aba156c2b687fb0af60a7c26b88810226048409181b3094a129c286405f8ac6046c3ed84e2808b0114231804500da119c22e805f12de011c167824d1212059c2ab855d034e15b447387c90ffa0a7432087850f622694216846d126226d421e83ab075a0c54283834f09d617340f6848080bf006c022845d00da119c02382cf00be0a9415582a9026a0fe42678473038208f40ac86cb018a02341cf80130b59017e167801b08ba0d0408c8167011605ac1618281030a19043d88707085a094c0e688890aca15a441e851109e6144c4da83a90fce017c3cf819b12020ccc1e4843d03c211cc1e2830b0082133c20f83c2830b0b3c11e895d05de18f43a987050aee15ec2be82530fa215b42f7851502560a7414f8715086a2454402818f13bd059e3d5895d0f59022e117801b082e022c3d8816704260fe416284cf08e61aec049416782c21284049c2810e0d022e0d1822f059e257423d886f030a18f404985770af215ec2be849d0ada1fec41b883d0bde145426c81ff11620794257835d097606bc09f829e80db0114231804508ce006c022845d008e0b3c036896f049a022c0d387fd10f619ac3d8855705161f44444870680db011c03682a5055604d41fc816702fb133c2da848d105501b6023845d068201b408c408b8cce1eb43d5828b01161c0a036c17d12ba01b20bec2930cd105ae366895d0d95059e149845d05020b4208cc6eb12ba24ba036c2930cd501160b3896f00da0114230845706d90116036801b02ce011402381890cfa046435e82c7073104664b78769034e06e42ab856d059e093414e829f0ab615ec16a876d0c4a1d7c05c817d03d6056c0b5850b0a460464498842d060506260b3896f008a01b43b481a70372155c2b68047059e093414e829f0ab615ec16a876d0aba1f24312875f017205840878189105208a411d850f0b9e116c0d3876b085a269c21e846d0aa50626022816712de02e43c3402587f200920b3c045003606241e7846108ae1bac4c986e902ce07521e7c3af0676118422b83dd06db1dac127876c86770a940db80470c760aa41fc84cf091214820dbc48b036e03144d142138d1a25743454189808a006c0c483dd0db6011c167833b054a084a19dc04706760db433e83f9099e12141c8436d8732011c1b6839d85021bda1ccc6bd018a0e46009800b0be90db60b084a106050cee16282c30cfa1af40b0822f05da15dc3e882810dee094c444830388b61daa12dc0c50b69088e0e084ce8313006c03686db03120a94023821385560aa433e86bd07f2031404684cf073e004c2ba41a58d7a0e7c4dc41898eda08f43b486250e7a011400d841705021bdc16988810aee15ec3e8856d0ff617bc48a804704a6)) (q (ReplayFast.packedGroup 6 0x1d842df801b05d21b840268457023f1d0408f40ff81fe026a049c79f0f4e1fbc04940ff88c20f3c0a782811012115c07f86f70ed6052c3b640ff856a0adc11e816101fe114a0a7c04d08ae0cec08fc95d0f25046e4af8025008e046c2df801b023e1a7c36d87690eca1d8c15381a7029e1ff43b3876d07e6116c11a876a823f046c2df801b02a6047c35386a510320b5435482db917222ca16ac3f305de23aa08fc15302360b54251811f02de22bc37288e90efe1b1a08fc11f070e15dc2bc87fb0f7a0bb43cd88b30f45047e37186e50f6e0b6c154811e85e702ac37042f1834e234c17642ef874610540a442d5882e054c08d85bf003606041f9845b07ae0b52176c1a710f50b6e2e8867285ab1e6c371879d034e0a9c11a418181f61b843c88189034e16cc0c0893e82a7054c04d424f8dd61e9c2f881ed82de24fa0a9c11b0b7e006c0f686930d4a0fcc1688153084a100c26c86010ac2093c27842d19196093e054856a83db046c1eb81878f3625cc371411b83da093c34f8765030e1db408d87670fde0e7208dc3f3023621544084187847a046c3b381871165046e14088090dee046c33e424f849e026a15ac3d70f3d093e0f6880905020ad4127845b056e0d8c2bb83d708a61f4449086fe856f0f5c34242b58d4e19bc34a836301ce15dc3e88434849f01541eb86850f3e058411e88a111360b0c062864683db07b4127425b8bbe006c3c7424f8d82006c3b1423b858608860628550809b013400d879483db013400d83d70f1907560ea800700360a2437e41d585121b4208fc6930dce01540d1811e836f1b6c1ef86e48137026c3b3809b07aa1d920c4c1610166232a0bec6e10b7e006a0bdc16101660ad44ce40f781ee0ee209dc7fb0fa2272a08fc22f0f9d03de1db8049018e0c1a076c1610cdd026e1ef83d70f3101b6140845b0a9901360b984c0804b00942328025036e088407b809b0516013422b86ac809b1184174806d000e00044b7846308ae1e043a987050f620cf43b582d3047a22040ea85770af61e743e885ef0116032407580ed009a07940ca81a10d96122c19184468137088407b81b7004a01b400382e9000225bc145846101361a5435782d3118e15dc17881530b41026e127870705a616942b287bd013501b6349828b08c20bca012c025044203dc0db806d000e0ba400083f3077212dc084814881370fcc31387c6804b03dc14c822101ee06dc036800705d20004012828b01361a54356896f07e60b4c22d86af008e15ac05480cb02121f1c465866f084a155c08f840311310166169800711aa24fc2ab815300b1026e409896f034e001c1748001008e2534126887b0aae1f442b6891b053e0a740be845b0e0a0fcc04580c9013604ec0e281a710f6155c3e8800705b2116c3c0855b0af61574279824d11ce083c217817b109607940a9804d103a1daa0bec24d034e21ec2ab856d053a0a7c00387d11236157427988e70f0a1c1c3d883f30116032416c845d038a026c09d876d041e10bc02681e502f708bc11d889c809b013419f4025844203dc0db806d000e0ba4000802502f61abc1f983b911d604241f8417b85d2001c000896f034e02462168858804b088417480f7036e01b414580070002105c40986a10c121a6c34a896f05a6011c47086010f8a0094048406d8dce0a64174818900020fcc0be828b0da21a4c0f686e913b2116c22e817b00d905f6152817c82f708f416982e900021b7436b88810aee15f40f387d10ada1fec0998515100a1b4c1298715053e0a7426c81c508060f8c0f88425084215240bd834f06ae0e9a0f6c2e90312000414586930da207340a586eb11fe075437186d30e2a15a4289812308ce1b6a0eac56b020f041c1e44189898606220dbc0f7036e001c00d828b0dfa075422b879308ca1a94230814b0f290756003801b05161bf43c8896f03aa0a6435241d585a6001c00d860f0aae156c3e8857b0b4a1e4c22d89390f2906de11081b70dc103de11080f70c96119411080f70c96193c333835f0512194412d8665056e198c168866b03da0752168c42d04960b4c003887d0c0217ec2ff84fb0a26032406183c10a210ade3b9895684b7001c00d86610512194416982430cc611ac234865b00be19aa121c56b0ee60282025c0a9009507b62378653058e053c0d6864c81ef193c17481d7053603dc43082d081ef075c322825b0cce075c32282b70cca001c00d86610cba195c3018669085a07b41fe864912b217042e585e5064a10f41b082430cd6119c32d833d07a603da121c2b502d208f424c82eb109a12cc0e380af0176015a0f6c0070036198412182a503d90ade4b782b705a3118422b866b0cd2257432942b7800e006c33083f312de075c32282430cd2096e22d866b0ffa194a121c66703ae191411ac42d041d08a606380d30ba5088612e81b7044108960d1847b106a271a110c2930cc20a4c110847d07710886149826d08fa07b2102c4850eb107b626780690eb1079e23d81a30af215ec2be883d0bde145422081e5068a12ba0eac6490f6e194a0dcc037006a113a0dbc01b098606dc0c4864e836f0a4c140865082e705cc0bac007003505ce0ba801b097e18ac0b941b591f21c320d7c4c312cd05d614081730036130c2a6845d115905ce00d8007098605cc0ba818985161b420bac29302e7) (q (ReplayFast.packedGroup 6 0x7e008801e8087068c0ef4029814a0ed2012c3f90655008e10284ce803709dc13c81d1039e09ba008c01108d6004401280fb05d2012c00d802908ce010c4ab833900461aa434a86ad0d5e0b4c14d88690cde057402340238022118c012804b002200a4233804312ae0ce4011854d06662534026823d0fd6011c2bb87d10ff6231c26c85550e0901363d6870701221ec2011c0230f4d010e00884670096009422e80430d521ab4357816f05021a4c4af804711821f32021c01108c60094025801108ce257c140804d008e093c11e87eb0aee15e43fd87bd11c2262417687aa8053004422e804b0022119c012802908c6257c02186a90d4e1ab4357887d0c021f1440c87de808700940268043049e011a021c025047a1fac2bb87fb00861f343ce404d8f4e26643724029804a0044025804d08ba00a2026c6a907aa1a9a014c01108ce006c43480250022118c140853f009622bc014894d00b201343cf87b101ce0dbc488404d847a052c3f587810f3a1d4c31e804d0f55016637f87070e0a101c2f640298a7e1e6431a874b0ef205943d389910f461c0402682f480471e940a587008037012c174801b050205cc014401b8096004400d8467004a01640b980230f1e1bf407882d3098608f43f585770fa21fec295401b804a012c12d806d050214fc00d878d08521bf2025c04b0022009420b846708ba024c02c846300460a040b9811b0f2a1e4c3c8896f034e08f44d0895d026a16cc3ea409387e6012602483b7063a18ba048c1510e8a100c2e58271078d01362bb857b0afa1f443fd81af026617bc28a8207092a245412a887304ae1394205840d09ea165423c839480970044235801108c6004402680930096119c0488025054a011c167824f0fbe15dc2bc87fb0f7a2384496800709b2100c1e283390f560bb435640938022013402582a5004a011c167809105021f7c2bb87d10ff6255c19c854d09b2135c20183c701c210d4382849908ce1c1a011c17300450246025804700220a94233845d12461e92026c01108d6004423180110122024c152802508ce013404c86a6809b00941528047009a061a04cc04d008d024e02587a30dca012c35481a70022119c0b840918022012c15280250586257c023846708ba024c0948099009a1e92036c2e90b7e02ac0be405982e61a92025c01108c60044235804b0022117402c80070036097415284670be21e543d680910f61012e0088463002211ac036801108ba009402c82a5008e012c163809d01da0b4204ec4a3047a059c0d381350425012e09487ab00961b2a036c01108ba0164003801b004a0ba43c982510d0606240234059802204ac036811f00221174095846307e6009407d84a30232075c04e82890da20b4c02c80468233128c152801106821a4c08c80468257047c008845d07e6118c152802505220a0440482c308ce011c4a6812b0f621abc383868d0d9a0584250412b82521b2c3d586ad0d162254112412992ba246443b411f80220a94023811b08ce0b0c0b986c308ba1e5411b8840823705cc370406d88ce1baa02fc2590c6d013616782da80970b3c0d687f309c500e606a83b88023009407d801100da017c04e8289009a257c02381b7054e012c3ef85770072140a025c0070e02046c025885a82371c040bd8686813b0a2412140998f321e743ef87e911c1017e0088465004a026c026806d0022075c4af80250512117c023846907e6016402f86f680b316fc04c8253040e01643cf40998fa2159c2bb85fd131213644a1838680b31dd43a386310f361b8c3ce896f0312238443b80590a6a1804120822d0362067c0ad87f480bf1c1c37f870300be1c12036c01112be0094174804d03aa130c00d82f30dc21194234845f0f221e543c989a102f61b0c34182c7044101361488011804a0044026869f02e61a943b08458809b0134008806d0ec2255c22b833c80db0044036804708c20ba422b81730dc2047c3ca406d804a004404c846108ae0f3c14080238f261e540a586fc8023008c012801108b21a7a008c0fb05d201b4349800700360044352406d82a60a0435286950986006a014c6e1000e0bca011c06d0052013422d802280db00a4251802501f60ba422d806d0252006c008802512be0ba408d8055008e1e44370862d0ee21e4c0d382ed0e82093421689a702ae155c2ae856d09e61f2414e829f03c210f4236809d07ca063c1864129800e12fc4ec411b8db605d43b1406d8052116c012806d02a60a0400d823b0ec61e4c37e86c300aa011c11788a280530094026895f0052011c08d824f02521b6c3b48767034e07b2094c23d00aa0f7c37282f10f45046e04c886902361d9c33e87ff0aee0a0437b84c30275046e08d83df0f4d046e43483df047a015445782f50af617bc0f180350f461d2c34382ab02560a043804099823605cc1ef878e8053257c01280fb05d2011c0a78181002315ac48183f300920edc0a4837300520dac267812901b221441648011037e01ec04c852e8303105c0c083dd0235053e140814f02a715ac48183f3076e09b4403414f82e6046c37e87910f2a18b43a1812b054a0aa411086c28257094c095823d00aa22042bb857b0afa079c3e8856d0bde145421a829d053e24540c5880513bd046e0b98762809b009408d8047009a1a9c07fc3d70d3d013604d80ff08c2) (ReplayFast.packedGroup 6 0x21e3c784630e660cc414b866481031ea40088733008a023c3638087052e19942318767065212244b1868701020002043c7a3010e1aa400882950e65021e0088733008a011c04786c7055a093404389a508e611ec26787a70582119c34382970ece0204332408780221ccc022808f0d8e011c0ba82970ece021c332408f857e047c046882d0baa1234009408780aa04ec2ae84f30c2608cc12f4081802202cc39982950d52068400780550aba13cc0de851e80ff0a5403bc73900221ed2029c25d086e17c435787850c82014c1ee806c80a71abc216825d086e17c43c2864100a6211406b85570aba1f4427987c9136a01da029c6af04ba10dc2f887850c8202c403f81cd085a092c0038949061e03d421e80530b7217043e887d70a8216940918883028208343e180ee80ff0304357842d0496097421b85f1000e1e14320807f09e61f2403b83b112e901fe06086af085a092c12e84370be2001c3c286410ad201dc29c853b107a0e4a03bc1cd0496001c13d85a50282220c4d6820d011e26a2036c1cd085a092c00380b90206211441d859101ce03942ab855d066e1f5c279858d041626b4027850e800b001407b403f800a0c1a01dc00506a5005e1588160801f0ae44d8400d87960f22002c00f000a00340368295007609cc040807f00ee00fc0078005001a04f414b85d3010e005c233857508c2028c2d780f907ba207a051c00f000a003409e8087002e119c2ba829707ae174a043c00f001a001409e82970ba6021c0518574810f0014007800d0b2e166c231859d010e05d2000c457000105ee22f800082eb1174000417388aa00020b8c449067905be22d800082d30dcc1bb83b6827b003c006800500db01b42db40a387ae028a043c03b039a0bac2e584fb010201fc03b8715010d041e3f187cb0625031615789c4816f01540de40a392d218ca01ec0b7129500ee01d82850c2d00ee30b808100fe00f401d82e704fd01b6008859a8087028c097400182de1cdc14b817100021e9402187930cd201b414283f3018a0efc229406d808600043d28793050a0fcc06283bf052a1ab438f81690e0a19a40ba86e900de118c16e806d0f5503163c9879d0cbe06041db404380021e940ba8173068211ac14286ad08ce1c143d884630f5609f43148043057e0312021c1750dd219a405c826b0aba1f24449851509e6155c3e8824b0002001c3c087530c7a1b2c083847b008608cc18a8319116224040f284b9009e1bd409e821682e719a41ee876a820f05d437482a30d950006000810707b605cc3c94107820e00060008668820f041c1ed865e820f041c3c9800107b619a20b4c1750dd20a9426786290e3e123415686ca8003105c0ba86e9000e0a5c00041078152061c065868b020e1e741e9876b05321ab40bd87b102ea1ba414b84630e6e09f40b4823d109d041e1db817d020d061e33483d507be1e743b583b7069202841428170830302840bec349067905ee0bd84670ed505ee0b7873707be0a5c3344177890a258a0bac28f02e105ce1fd8628813f044404f41718e6e05be00887b2827b04f40a2809f07660f9c3df4167800e09342a54161853e0a7408781110e4d057607083c90f1903be13d8277028203ba0a9c04b04c101b60bb860f0f3a01b42ab415192fa1ae20a5c355002a002c0098307076d052626783bd0bd6002c19740f3854a03ca095c23f03c500b63b0802c820b06840ef402d8e66115c231833d0e520f4c0a540258e72009436a8293050219540cc8729005a0414397809102170f5c3984105804a057436a40f5885a0c3c26981bc804b1ce41c1873901ea0a2c32a80250eaa1cba012c73902561a641c4870b049a09a4130855d0f92009422d8737085a137a07ac26902561a6439c86f108c2116c23387350e6e1ca40d3860f085a155c2ae87d709e61f2442340f382160982075c335039a092c00382610aae15743e887d709e6222413d844f037a0b9417180eb086625c204ec007085a1f6419240258e720094079409b87be1952012c341020a0cf40128341013a255c04d8654804b02a439c802d0e6a009414982990daa1a6414586f10d3a035e135855d0f9213cc0d3842d107606f41a1843c804b00940ab872e804b19540168735004a1ce422d88ff0e6e10b406b828105121b5434c81a704d20f5c39883c9041e03d41fa80d881af00b439c88ff068203e40a48730805b118439c402582a21ccc01680a90e72054c06b86d504d20584378824b014a1cbc22d8737085a00942338729061e0592012c6d5035a069c35c8699004a0a6406d41659062099a0b0c7390516119c32a872907ba029439740d781ae1cbc0aec73908ce056e394829302af0f7432a415182a2035c397873908ce25ea0a8c4170daa001c00081510ca9054e1c1873882a31ce4233814f87be1ca204ec2930139052e4ab87308293195423383d70e51050e11f822b101904fe170829f027e136209dc24d035a0ab413040ab800e02ac037413587fa0762099c6b9120e233a00fc011003e1e5a095c4690e7104a60c284a51105047e1cf84ce82370fec3a6411984ce16f42f340ed912a1102064c30b0149010e1198042814b0fcc1db409d8002001c36a40998e6a1ae40d186988127050c064409188b60cf407c406d8fa2263a02cc6bd091a0692026c1ad0435012e125824d0ddd)))) (q (q (ReplayFast.packedGroup 6 0x129436641d983be07640ba86bd03ae0f74361804500d2052a0efc1d503b205d435e81d70a4204140be83dd0d860edc1b581ae83b3075414286b503b200ac36441d983ae10dc0ef86bd02e20f5c0ec41df83aa0a54348828f0d66069c0eb860d068201b405586c283bb0edc3f8836b0279076636281d50682075c07d828501f20f7436141d78c9a0a5c0eac6cf00221ae20e8c06300c2005e1298016837b004437641a98226043c0e8419d80221a3a0ccc02b0e69023e126808e832b10b4445401780be005a05ec79f0f420bac3cd4021817a0c6401089b4832706a42c1412b800e1382027c04f025505760ae862283130c8443641118222044c0ea41878e5e0576008879682af04142a840f182de055c14286fd052a1a9414b866108c21e44078876302e20f5c0ae894881e3128c0784157851e1b820a9c10503150406059818880e3162c2d5405b80221a62015c465005500fe1478698805700fc2318071002200ac02d815a8147055c394405b851e00fa015c03f00e200440158622807f01c4008802b007e061c370403f80e20044051803f0d321b54038801108c61ca4023805b0002054c26782a5058e04020a9c011008e067439681018cf20f7405f81990ca900fe23181530202028c02d882d007e06540388001032606dc1ec8105037906de14b865a8327011c12680b904ca155c3e889d711bd0406051805b105a16d408282970201028e03884630146004436a86db07ba060614b864e81d7196c30186570c92194433182af01d5028e038801108c6028c34c8153836e1a7a051c07108c6028c35e80110d720a5c1ee864c814700fc0388047049a0604231805b032a0ab4051896302a619f405f82670aae1f4414286f713ae00020a9c071007e011c0ca8001111a157427985570fa211844eb81530bf208cc06e82850ca1054e0088182814701c40088047049a00fc0ca8025120e1ca40d2865500020a2c0c1819302a5027604e80a280db027403640eb813a03aa0a1c09d0285005e04e801683ab02743df401b813a006a0b5c09d02d5053604e814c839702740e541d3813a24120e8c09d1019009e04e8026839f02741a741bf813a143a03ac09d00e906ee04e84f4814f0274137405b888600fe03884370022011c053824d08ca06ec02d84890906122c00980150016181c01f88eb0a42068411984630aea06940dec2970eb1069605c88c304cd016e01581a5088e133c231837100b506ee0d2802b102a15420d2c465014e01c4008802b034a061e0c3872e834b118c230800108ca011c053824d00e200440d287290d3e1db416082bf0cfa1af405f81a1046616440e688da834b11940388011034a1a640dbc29707ba192a0d7c2f90279069605384cb08c2111c00082a5008e09340388011034a06bc14b86070cf206641938183058e02a435c803b0aae15620d7c15705820f7432441a5834a02fc152824d04c6155c3e889d702ae0afc14286b50e0e062432841a5817e0a940ccc1830f8e064e2f989d683070a2c14b86f0814f1194053410d852a1b52053c04700e2004401580a7021a22d42da86d50d26258c2238001063e0dc419384610db620b426786eb0d660a9411982970da21a4c0e682530c9e036c0ee803b0a710436147804700e2004434c86f1004a24ac00040a7850201c400888be807f004c00a800b12aa00fc15686a3088d00ee2b687d1086a0b7438a80e1053e0a740e1810d03d2064c053803a82371c5413d87190ca5036615284ce80570c8c0c1811b064600ac0388013002a00442db80d9051e16d2015c02b00160fec1de418b8022181a0c1c199088d036619183bb01b2046c00940d9864609740c5811d0332111c01580d901f6060a0ccc4c90e99062e1c5874c830f061c07d85510d4a122423084630f2a258c3b1868312760624361882d07be04120c4c2330342230c007418783060a5c3304183852e11f43a64181802a06ea0bfc4cf023e1d3403e417d820a133a04ec789013a1b74008828f0e55006e262801a82730b7409c404d88f601320bcc4c3123d058620b81828103109c04041418842020209ec42b010104d60bf808082470e8c040410587ee0202081c3a1010103de1fa808081eb0fe404040a582f2020204ec0a5020603d432e875f013a0f743b8409d850a03d432e80f70d42040c3af805507020dfc04e83df068e03260648080813b03dc350809d00021df437c80f50cba163c2b0826b015202cc42d867e820702740ba40f7813a05ea050c60f118a061204ec09d02e21d7c07a865d07be0f741eb80810ee21dd42b5878901420044142872a81eb0a5c052c72b00221e2204ec09d05321a841c28381000e0a2c37c81cd08ce118c22887850efa172c0d3854106960a5c395409d8cba0274003846b08c61a843be842d034e03d42e585c50ac220f421e871306160934052826501721dc204ec3850702001c04083db0ee211ac23184670d421df43c2842d013a069c07a847308f6172c35f8561026a19fc058871281eb0e041c2844a81df0044037408181021ccc00887a88103020414786e481cb080410d40d78e2a10d40e980e311e50306022861e81630934157826081570114024408784660412040c081010e0ba4055408781021e3c0438733052e19941ee87670f4618d43bc846b0d52069c28f80a380da05d2047c2af04cd) (ReplayFast.packedGroup 6 0x1bdc3b2803701f203c205bc093050a00ac0c88161094602dc37f809107ba075a05bc0ff012605bc234802b051e02742b180070322058412581cd016e14e429d87d10f7a041c08d87a0820f0a3c04e824b02e20a140c8816101f203c405c826481ff024c0b7846900560a3c04e8563050a06440b084a30d561a5434f86a70122075c05c8152812711a40c880ff02c20a140b783bf00560a3c04e82e90322064c04987690dee0ae401b8039020d064e1eb819182c200220bbc01f0139058614b81098946039e077802481271bdc3b4876501ce0734049860e80db042409e4037817220ec01b81a700d9054e0ca87cb1089053e1ed8666818301fc357401f851e03040a7801e8183053c0608593038d053e06080ef051e071c0a98049029d054e14780ef0b45041e33e82b70c910306077828f0e76041c0a9813680fb07dc03e403983ee00e2002c0c1000904ce0fb8132823f047c002409983ee026209fc1f7120d023604680048277187c0024135905a0012092c1f7091d048e163800480e707dc03940ed891a0012075c2bd0009024e2ab87d1025501de14b873880d301dc239809300d21a32049c96311f901a603b8047049a0ab423f84770eae190403f86af052e0a1409d866b0e0e155c2ae82dd0ada13cc0c0806903f22452041c145012501ee37882870d31012e242817c805f03ac33580830cc211f4015866700f6001423d866d0246192401786510ca60b743ac83570eee180c32b82950c96068c02580ec81d701ec0028653024600bc336802b0cce0494330847d03c2193c0d6829508ce192c04880eb02dd04962388008824701ec3ac82e90072020c0bb866a810700ac333807b000a002414a864b0602048c32d407b8eb21234092866b026a192c122882d0eb2123415f800906ca0de4101819100f6020c10f816105f5049624682bf048e049430f41358eb2123400481230cb60f64330847d1059048e3368653005e19444958174805f00bc44841078586001206dc23309f9017623d863e80970ac412985b90b8215b43fd8529101604fc0e88113036608e40ff403b84a6152a004c0090caa00be008866c804701343e5813a8013066c1428651004605d4025802b02f60a3c327824b0cce133c329866d0eb222941bd8373091a04f41db80050012029409a82ad0276036c02e8557005e00ea011c04b0056199c1428651004619ac0cd84cf0ca61d64129848d051e001432780c9855a041a025c2bf000a0aec32782850096194c15280230cd6048c0ba80010cb6199c23d813b0aba1f24026814b01921982091c1070325008e33680110caa066c01182f9027a048c3ac40238336008a0f0c2bb0045066e0828758832700ac33340bd8f5e004439a40a7802a002c0098308809f039c3a381cd017a14e42ab804f0326078c053819b0696078439880fd04d60a3c37141e3885a131424d85cb09f60b6402340bd839a10dc07384a30fae02f20efc4c5110d05260d18233072e05220e3c2930ca906f608280f50d01060612982dd0539043621981c70b090276015809d0dd6077c1a086ed00221b540f1864f037a1b84142809104e9027604e800103be0604086409d8302077c04e810d821a1b9a04ec1e30c9e077c1a081710dda004436a81bd0dc20f5c3718323013906f60f181e50c9d060637680110daa06f40c041e587ba077a0dec3df03bd04360de81e30c9e07940f481e70d26043437641e9808a14720f3c055008a001423d82330346184c29d883d01d907960f1864f0dc207940f484cf0dda16d4086848d0d26079c00241e98dc2078c32782bf000a0a5434981e780aa08cc15041e5820a16d2086c0110219078e3768011052e1b520efc1df037b06f436a41df8db6119c36d81df103506ee2b781ba83bf0a5434986eb125e0a1436886ed022e172c27d89cc83b30a9415f81070009062e15f800482bb10b4187831502d504be0c5806e81a7101426a40cb84320852034c2b11016017c0884039807205740658068818f17042b0813b0e1501a61fe800503b20b0414a82850056133c023804b08e60ab403480490d3e26943b44069858205d409780d3018e01a42ba41d980561cd40d6872907fa05d4385842d055a083a01cc15d07fa00e41fe82c1051e151c015807c82bb1cbc0ae81d781e21e520aec0cb000a01ac015879102ba1b8418985c10ac204ec38b40cb819600140eb86a50e5e03c4147829700561e543708661082208cc06e853b0f7a26ba0ebc2950e5d032e00280cb05820b1438583fd0daa066401281ad08f604ec2ae87c901d9052623d81f481970ff406583b8825f0ff40158148819704bc065806987fa133c03480148197032c1ef8228829706b4220412f825e0ff4303802b029500e601c86d48297133c242807c825f0ff4052814b07fa133c45285eb06f60204063812f02590756135871111ad053629981ba80fb133c03e83b6812b12ac254820d012a05320bfc1cd0255027614286fa800b0754002828f0d65001646c829503be19c416081d70056076400286c507b61b0c1fe806f0fde1f52002c4110d2209cc36481d701f6027435e83dd0d8602441fe800502fe0eda04ec1d70c1a0d040ba8467013a1b3436183fd00de24ac3ea41df83ae00ac36481d901660a54348841104d6155c2ae87d709e61f241ef86bd02ea119c0c28883064a)) (q (ReplayFast.packedGroup 6 0x1c7415782dd003205f406386e7079a27143cd80790aad00660c5871d05ba031c3738099055e093405f83570e9e18e401a8105138a155c2af856d053a202c08d805f03de044406f80190356022400e807309d20c2c188837d02061da201ac0c70dce0abc06386e705ba1d3c31c89c50aae157c14b856d0a4e199c08d803481ab1cfc3b440c781de0a3c39a407d800a011403e40a9871602a41dc401785ba005c18b80de8173156c2de875c8147029c0b9409b808e0ab404e4099826204ac267407f8262133a020c1a710e2235a016c07f030e026436a809b005a1cd40208699012a195423582890ee61ca407c810a814305a43f8409b81321b5403f8187004a05ec0ba86990e52025432a809b000a0404051838b00f9026e03f8187012a195404c86d500561cd40bd8699034e05d4394800700de009404d8045025e028407983b70aae1574185836b0ff613cc3e4814101ba235c20184a509a9026e0ba8729012a026a04cc02b0e6a007c0378025000a02e4394817505021bc423581090132035408b853d110502e639a81c7003e01fc0c38025000a0a4434c8149008a039c03e4041817201043de8054817301fc0c3838b0172054421680d9018e0c9205cc1a7085a01fc05c818681b301fc0c3838b034e11cc05cc0d9041d010601281330bb614ec2e281a7000e10b4012807f030e112c19980950caa0394256850101ba0e3c020872901720d32072c02501ca11e423a85fb00de001c21687250c3a1c2c02a824d0f9a155c2a588cd05c20f840a140e5864a17042b0805481730c7430340a38342043410e80f280ff066403f80950ca901fe051869901ca1b540d380250e4a187405c83dd0e5204b423c811d0e160934132855702ea10b44da806f0fae059c03f812682671264037412d81ca1b54051869907ba1ca40d3811d064a05d208ec0b9031a1702051c09508d6028a072c02b038e007c01280050e6a11ec148869901320354072817502b6007c012829108c60a0434c8735127a1bc2072c0e50e5101ce08e8072800304b4000413185820002095c3ff0001037e15880de824f12e40b540178562005a091c1b90395046e15881d080fb00ac03e40f381de03ca086c0ef026500d61f7803481270ae4049403787ba00da034c47b00d101fe25f810c80a701fc02941138a32061a084c291007d041e108820881ff075c0c340fb800a1db207bc0050cd500d605a8163024d00ce01980350256185207ac35906b61102078c2ad0e39003e059800e81d704c400040c58e2a17cc06240ad853a0a7c0f881130159039e13683b881c301140ab40df853a202c0f581a8814b0a9416080a50f8d0356117813f0e71034e0ef85388197001406040a981aa000202dc05b00dd00fe0378011007d025603780110047001403b8297004501b607688ea804702540ba806f00da02a4011801112f5008e00881750526060c0bd809d052e130c12586990e4a1ca40d3830f0046011c16e80a1054a048c13080010aae157405f87d10ada1f240b282d903020a7c10d8893086207c40898479015b073c2a440a1826e041430340238046011a04ac095008e02b4054806f019603d400082af052e126400880a0819701bc0548047019212640088297026e0a94050c28b05321bc405086988193093406440ad80de02a4036807b80f60256149809c80f71264008807b0bfe144c14b81830532061434c407b802201ec14b861c80f7126425f84d709aa10240698011012a11d423c8047049a0b74165807b034e032c2dc85bd0fae239c2ee80c302861f8405640cb8812126421684bf087a065417f80ad0286037c2e1407b852e01ea04ac499097e135420484d7126e032c1928094819710b425f85b90b7a1f5c2ee80c3019619ec4368337073606ea04ac499085a0924189887903f610e40d8819f01c2176404a40e1885a12fc3eb80c302ba0cdc2a587210b0d03362368002816f03b425b40a9852e00ac05e406d80de004407d80b701a20a5c0548045025e0ee41db836b00d902a6037801105160a5c37880cd01a2039c070860f04d602a442d872c81c3004414b828b0de2155c070870a81cf034414b806f002200b405e40e185ba1fec03c89bc81a301bc00882970e5d03360378011052e0a6434c40b7813a0a5c0e340b181d6000201cc2b3057200e4000408181ee0002021c043010102960598000812708cc0d081da812302940004055808e069c058404b850600ba000c001052e012a026c7c90099000634780110cf20a1433a8001000a1a34048866f125619da000c64900021a0c1ee841c80031a3c0088679051e027432480910cde001434683af02ea19f402a80010d1202dc0a4894f012502de34480910cde00143468045008e024c119888d043a184a049c13501da1a02048c2950097067433c40058946039c0158467009605841428091000a058401783d507be1d92048c4670121012e0b0802f0946075c1ed800588ce00ac049801f013a11a4084828501a21a5435880b7094600140eb819102de05c41e480e100960a941a880cc8097012c47540d18322128c084800503ae03441ee876881a30644049801f013a128c084800503ae0a141ee86f7006e05ba05bc1910212128c00281d707a20342002c109000a024e25180e708ce05bc147809d050a00ac0c8816102e2024c07f80b70ed2) (q (ReplayFast.packedGroup 6 0x5d41ec839100b20262001c0010006002407081128013025400080ef005a003c0048285121600d2004c009000203bc0168177001e006414a801d07ba00dc01a817500b1003e023800f003200040048177000e069c02a82af049a155c2af855d0ada239c3ee87c900420c94020843b062a10bc01980ef005a05d446f4021800203bc0168177003211cc0c584cf02fa0fa401088d1000e093403788e70ada1f441578001018a221404f82d903020714066400f80de0064077802d001202d40078007055e093448485570abe15743e8856d11ce1f743e48005018200e41f483d100be03140c088850422063c01d802501ae06c418c80288077006423c847500670934157806f00020b740628181042200ca01cc0050182000403780ef005a062c15789090aba1f24003824d0032155c473856d0fa2133c02f847305ba03140c08121110a0094108818f0272035c29881b10632150c21f842f03e1009603782dd00320924012400380de004404a80028067063c0564003800205dc0008033050a011400480390032000c02781748007000401982850006020404881dc8067062c01d4003801202cc01c8019000e0004022826b0496155c2ae85610fa215b43e48033008e06d40014045808a010a001c019034e224c157806f000e000416e84350e2a060416c80e3038a000c0568479062e0b7c07a806506d1010e48581348077011411140398086016c02180010316011403684ce802300440164031812a010c47886a4803b01b404c88ea802f04ac2a8400f80f20272000c06f002200b402b8001001e00ec037400f80de0044016828f013a00040188017000300e4024800f0002040403140178072012400e86250e7a1d8c00080bf002d00e601c806f00220a3c0164039801e012400c809d034611ec028806f007200ee00e801111b900e60378011005a015c00780190092068c23d804d075e00e41cb803a80730134018c3af0496012400c800f003a11ec312873d006200e41c5889500810136024800f0032068c23d804d00a30e5c180803b80ba00ec2ee404d80de0074008802d0ec60f6c0db404980de0044016828f013a01bc008802d009a02540308009050a0a5434a824b00de004401683af003206b4003801d001e11ec03e8045000200e40ec80a50172011c14a85570ae2239c16e81af0d3e1824024811b071e057c11c8051012d0136026806f0022017c016404d813a018400c800f00de0044016801d035a00fc12580010572098414a855d009a1a92031c095001100060378011005a003c2518091026200d4000812480c301841ef806f002201fc0164061803a01bc008802d007f0a5434f403b807202e2000c8a50001007601d8095003a0d0401f8175015601bc0078019046611ec24c842d097e036c2ec85e312b614240ac87d7080605140618123066601841e2816d0cc500fe007801902ea11ac01f809d0192011a02bc28f013900ee037800f007600640338174807700740378011005a003c00c846b007e1a940ba809d050a06b415c8313017e1a542e0824b09d900c615c8019001e08cc0d1847b0ab2092c00b80b90082157405d80af0a9e13cc049819700ad005e00c800f08f6068c15c82330076153c0ff806303fa08c4049857100de156412585910082155c2ae81c9038a1f4427987c90a020b3400b81f30a8a15242a184ff09ca01d40e781d3006203a408a81550106051a01dc55b0231009600c842d00de126412984c30ada1f5c3fd803b053e030c26e83ab021e0cdc038831a803b01bc008802d004a024400784a3037a00d400e813c80030dec000402580de0044016828f0049017e1428086804b0d040128174808701bc00882950059009600c809d035a001c037800f08f620fc24c842d10f2033c1cd85b9044e1f5c3fd80c30372009449b8336804b16340df84091199003e0378011004a0a3c007401780de005c00c401d82060492007c01d003202740378043000a032c07f8069012a03dc007855d0f921b640398045112a052a021c01d003202740378011075e0014065805f00d203dc00780850aba1f2436c8174803b0074021806f00220a14012401d8196006404e806f04e6092c044800500a601a43ca81750136007407d4089849601bc0088025026200641d78005071600e403489a5099e05d40504087852a1a5203fc297052a192a03cc28d007d013e12581a7085a073403b807902fe03f402780d3135901e621685650ad220f42798513025210ea03bc1cd085a092c0d3826b0b22155c2ae87d70f9211140c240538f2a014c375407381ee0f7c16b405f800a01da024c24d057206b413080b90aae15c43e880490115014e0298706808700143834001837a03ac021800080930a7414f81eb020e043c0a6401d861e010200cc0bd052a007403c805f0032025423986ab000a1eb411980c70dce199c2b1814f0f2201cc1c5804901a901ce00287ad018e1b9c00783df0aba1da4279807302e901e600e86ab00be00143d68233012a031c373856300f2006403f84cb00f901fe06386e704961aac3338791133e06943b4899b02e901e606386e701e2017a039c1cd010d017e05b8018806b06f403f4019818e1b9c25b809900321e441fd84cf0316001404a80490f5a199c3b48101052a1aaa00cc019003b0a143814019896e01bc06386e70132) (ReplayFast.packedGroup 4 0x2b000201bc14280108003001c00280030002006400480ff00621bf400f809d001a198449d80770015003600280d080170014004800307be01aa004c095001e00543ac800b014e004c004800d0b5d003e0378011000203b41fd813480130f54001400780de00440028001000e1d0c058838b026a047c04680ed00260bf2003c2850002001c1c5804300de00240078001000e011c1c580191256005c04e801b08e603b401085570b72075200dc0010269005e054800680130004003838b02760022007c001003a242c0078001008e005c00e8473003e0274011806f05ba093400180190f9a0624300839b0ac213ec01e801a8047003c0ba803f07be000a010c7d10ff61c540bc81c30922028a00ec001000e0e2c09a40178006000401880c1071604ea007c095005d001e0028001002e044a002c3af01de000400c802d000a007c003809501ee02140ba828500a500260e0809911f9001e00183db01de00b40258001003e027400480bf00060ebc0188019034e001c03780ef008e023c1e685570aba1f5c1f587c911f20f640138587066e030c0ba80230cb50026077802d050a000c1ed800900de000c00c865100f605d43a84009800201bc1d780ef005a011c00180311256))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305139 : (runProg 6 (evenMask 217) (s2305139,get4 s2305139 0) p2305139).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h124 h125 h126 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u116 := (R (R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124) u128 128)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have u52 := (R u116 Z2647 116)
  have good : Claims4 f s2305139 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1125,(R Z2377 u109 109),Z3886⟩,⟨(R u71 Z328 71),(R u124 (R u92 Z1424 92) 124),(R Z2777 u62 62),Z3970⟩,⟨(R u44 Z555 44),(R u37 (R u1 Z1672 1) 37),Z3372,Z4043⟩,⟨Z805,(R u37 (R u7 Z1971 7) 37),Z3619,Z4122⟩⟩,⟨⟨Z61,(R u71 Z1171 71),(R (R Z2482 u108 108) u128 128),Z3913⟩,⟨(R u65 Z415 65),(R Z1471 u61 61),Z2829,Z3988⟩,⟨Z654,Z1753,Z3443,(R Z4061 u93 93)⟩,⟨Z875,Z2048,Z3690,(R Z4146 u127 127)⟩⟩,⟨⟨Z141,Z1202,(R (R Z2567 u52 52) u58 58),Z3931⟩,⟨Z460,(R u126 Z1542 126),(R u57 Z3011 57),Z4007⟩,⟨(R u7 Z722 7),Z1818,Z3515,Z4082⟩,⟨Z916,Z2185,Z3783,Z916⟩⟩,⟨⟨Z261,(R (R Z1310 u28 28) u58 58),(R u124 (R u116 Z2684 116) 124),Z3951⟩,⟨Z493,Z1569,Z3318,Z4025⟩,⟨Z770,(R u37 Z1911 37),Z3570,Z4104⟩,⟨(R (R Z994 u28 28) u52 52),(R u37 Z2287 37),Z3830,(R (R Z994 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u7 Z1132 7),Z2392,Z3899⟩,⟨Z334,(R u124 (R u92 Z1429 92) 124),(R u126 Z2796 126),Z3974⟩,⟨(R u92 Z584 92),(R u101 (R u65 Z1698 65) 101),Z3385,(R Z4049 u127 127)⟩,⟨Z811,(R u101 (R u71 Z1997 71) 101),Z3645,(R Z4130 u127 127)⟩⟩,⟨⟨(R u65 Z68 65),Z1187,(R (R Z2486 u108 108) u128 128),Z3918⟩,⟨Z440,Z1502,(R (R Z2880 u52 52) u64 64),Z3992⟩,⟨Z690,Z1758,Z3463,Z4067⟩,⟨Z880,(R u57 Z2067 57),Z3752,(R Z4152 u127 127)⟩⟩,⟨⟨Z155,Z1233,Z2594,Z3939⟩,⟨Z478,(R Z1547 u93 93),(R u126 (R u125 Z3192 125) 126),Z4011⟩,⟨(R u71 Z733 71),(R u116 Z1847 116),Z3524,Z4088⟩,⟨Z922,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3789,Z922⟩⟩,⟨⟨(R Z269 u5 5),(R (R Z1314 u28 28) u58 58),(R u124 (R u116 Z2691 116) 124),Z3955⟩,⟨Z505,Z1606,Z3325,Z4029⟩,⟨Z774,Z1931,Z3577,Z4108⟩,⟨Z1023,Z2329,Z3835,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1141 7),Z2415,Z3903⟩,⟨(R u7 Z342 7),(R u124 (R u92 Z1435 92) 124),Z2806,Z3980⟩,⟨Z605,Z1727,Z3394,(R Z4053 u93 93)⟩,⟨(R u65 Z843 65),Z2023,Z3661,Z4134⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1194,(R u57 Z2497 57),Z3923⟩,⟨Z450,Z1508,(R Z2909 u128 128),(R Z3998 u127 127)⟩,⟨Z704,Z1762,Z3500,Z4071⟩,⟨Z884,Z2126,Z3757,Z4158⟩⟩,⟨⟨Z159,(R u57 Z1245 57),(R Z2619 u52 52),Z3943⟩,⟨Z483,Z1559,Z3229,Z4017⟩,⟨(R u71 Z749 71),(R u101 Z1889 101),Z3531,Z4092⟩,⟨Z935,(R u44 Z2227 44),Z3821,Z935⟩⟩,⟨⟨Z293,(R (R Z1339 u89 89) u122 122),(R u37 Z2716 37),Z3961⟩,⟨Z519,(R (R Z1629 u28 28) u64 64),Z3333,Z4035⟩,⟨Z778,(R u101 Z1936 101),Z3593,Z4114⟩,⟨(R Z1046 u5 5),Z2366,Z3866,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1149 7),(R u44 Z2442 44),(R Z3907 u93 93)⟩,⟨(R u71 Z368 71),(R u124 (R u92 Z1440 92) 124),Z2811,Z3984⟩,⟨(R Z621 u5 5),Z1732,Z3424,(R Z4057 u93 93)⟩,⟨Z866,Z2030,Z3670,Z4140⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1198,(R (R Z2562 u52 52) u58 58),Z3927⟩,⟨Z456,Z1517,(R u57 Z2926 57),Z4002⟩,⟨(R u7 Z714 7),Z1799,Z3508,Z4075⟩,⟨Z909,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3775,Z909⟩⟩,⟨⟨Z188,(R u57 Z1253 57),(R u116 Z2676 116),Z3947⟩,⟨Z487,Z1564,(R (R Z3234 u61 61) u64 64),Z4021⟩,⟨Z762,(R u37 Z1906 37),Z3564,Z4096⟩,⟨Z971,(R u44 Z2234 44),Z3826,Z971⟩⟩,⟨⟨(R u71 Z320 71),(R Z1364 u28 28),Z2765,Z3965⟩,⟨Z540,(R u92 Z1644 92),Z3338,Z4039⟩,⟨Z800,(R u101 Z1940 101),Z3615,Z4118⟩,⟨Z1080,(R u126 Z2371 126),Z3881,Z1080⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1126,Z2382,Z3895⟩,⟨(R u71 Z330 71),(R u92 Z1426 92),(R u126 Z2790 126),Z3971⟩,⟨(R u44 Z564 44),(R u37 (R u1 Z1677 1) 37),Z3373,Z4044⟩,⟨Z806,(R u37 (R u7 Z1973 7) 37),Z3620,Z4123⟩⟩,⟨⟨(R u65 Z65 65),Z1182,(R Z2483 u108 108),Z3914⟩,⟨(R u65 Z418 65),(R Z1472 u61 61),Z2859,Z3989⟩,⟨Z656,Z1755,Z3446,(R (R Z4064 u93 93) u127 127)⟩,⟨Z877,Z2051,Z3691,Z4147⟩⟩,⟨⟨Z152,Z1203,(R u116 Z2580 116),Z3932⟩,⟨Z470,(R u126 Z1544 126),(R u57 Z3012 57),Z4008⟩,⟨(R u7 Z723 7),Z1822,Z3519,Z4085⟩,⟨Z917,Z2214,Z3784,Z917⟩⟩,⟨⟨Z264,(R (R Z1311 u28 28) u58 58),(R u124 (R u116 Z2687 116) 124),Z3952⟩,⟨Z496,Z1571,Z3319,Z4026⟩,⟨Z771,(R u37 Z1912 37),Z3572,Z4105⟩,⟨(R (R Z995 u28 28) u52 52),(R u37 Z2291 37),Z3831,(R (R Z995 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u7 Z1135 7),Z2394,Z3900⟩,⟨(R u7 Z335 7),(R u124 (R u92 Z1430 92) 124),(R u126 Z2797 126),Z3975⟩,⟨(R Z594 u108 108),Z1712,Z3386,(R Z4050 u93 93)⟩,⟨(R u1 Z814 1),(R u101 (R u71 Z1999 71) 101),Z3647,(R Z4131 u127 127)⟩⟩,⟨⟨(R u65 Z69 65),Z1189,(R (R Z2487 u108 108) u128 128),Z3920⟩,⟨Z443,Z1503,(R (R Z2881 u52 52) u64 64),Z3993⟩,⟨Z701,Z1759,Z3469,Z4068⟩,⟨Z881,(R u57 Z2070 57),Z3754,Z4153⟩⟩,⟨⟨Z156,(R u57 Z1239 57),(R Z2615 u52 52),Z3940⟩,⟨Z479,Z1554,(R u126 (R u125 Z3193 125) 126),Z4012⟩,⟨(R u71 Z740 71),Z1848,Z3525,Z4089⟩,⟨Z924,(R (R Z2222 u105 105) u123 123),Z3792,Z924⟩⟩,⟨⟨(R Z270 u5 5),(R u92 Z1325 92),(R u124 (R u116 Z2693 116) 124),Z3956⟩,⟨Z509,Z1614,Z3327,Z4030⟩,⟨Z775,(R u101 Z1932 101),Z3579,Z4109⟩,⟨Z1025,Z2330,Z3841,Z1025⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1145 7),(R (R Z2432 u109 109) u127 127),Z3904⟩,⟨(R u7 Z343 7),(R u124 (R u92 Z1436 92) 124),Z2807,Z3981⟩,⟨Z609,Z1728,Z3395,(R Z4054 u93 93)⟩,⟨(R (R Z859 u89 89) u113 113),Z2025,Z3663,Z4135⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1195,(R u57 Z2503 57),Z3924⟩,⟨Z452,Z1511,(R u57 Z2920 57),Z3999⟩,⟨(R u7 Z707 7),Z1765,Z3501,Z4072⟩,⟨Z887,(R u44 Z2128 44),Z3762,(R Z4161 u127 127)⟩⟩,⟨⟨Z160,(R u57 Z1248 57),(R u116 Z2630 116),(R Z3944 u93 93)⟩,⟨Z484,Z1560,Z3230,(R Z4018 u93 93)⟩,⟨Z758,(R u101 Z1890 101),Z3534,Z4093⟩,⟨Z940,(R u44 Z2228 44),Z3822,Z940⟩⟩,⟨⟨(R Z294 u69 69),Z1341,Z2753,Z3962⟩,⟨Z523,(R Z1630 u64 64),Z3335,Z4036⟩,⟨Z780,(R u101 Z1937 101),Z3596,Z4115⟩,⟨(R Z1049 u5 5),(R u126 Z2367 126),Z3868,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1158 71),Z2444,(R Z3908 u93 93)⟩,⟨(R u1 Z398 1),(R u92 Z1441 92),Z2813,Z3985⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z1734,Z3425,(R Z4058 u93 93)⟩,⟨Z868,Z2031,Z3675,Z4141⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1199,(R (R Z2563 u52 52) u58 58),Z3928⟩,⟨Z457,(R u126 Z1539 126),(R u57 Z2927 57),Z4004⟩,⟨(R u7 Z716 7),Z1813,Z3509,(R Z4078 u127 127)⟩,⟨Z911,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3776,Z911⟩⟩,⟨⟨Z190,(R u57 Z1254 57),(R u124 (R u116 Z2678 116) 124),Z3948⟩,⟨Z489,Z1565,(R (R Z3235 u61 61) u64 64),Z4022⟩,⟨Z764,(R u37 Z1908 37),Z3566,(R Z4101 u127 127)⟩,⟨Z982,(R u44 Z2236 44),Z3827,Z982⟩⟩,⟨⟨(R u71 Z321 71),(R Z1365 u28 28),Z2766,Z3967⟩,⟨Z546,(R Z1656 u128 128),Z3339,Z4040⟩,⟨Z802,(R u101 Z1941 101),Z3616,Z4119⟩,⟨Z1083,(R u126 Z2372 126),Z3882,Z1083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1127,Z2385,Z3896⟩,⟨(R u71 Z331 71),(R u124 (R u92 Z1427 92) 124),(R u126 Z2793 126),Z3972⟩,⟨(R Z567 u28 28),(R u37 (R u1 Z1678 1) 37),Z3382,Z4045⟩,⟨Z807,(R u37 (R u7 Z1974 7) 37),Z3632,Z4124⟩⟩,⟨⟨(R u65 Z66 65),Z1184,(R (R Z2484 u108 108) u128 128),Z3915⟩,⟨(R u65 Z424 65),Z1500,Z2863,Z3990⟩,⟨Z675,Z1756,Z3452,Z4065⟩,⟨Z878,Z2054,Z3713,Z4148⟩⟩,⟨⟨Z153,Z1219,(R u116 Z2583 116),(R Z3937 u127 127)⟩,⟨Z472,(R u126 Z1545 126),(R u57 Z3014 57),Z4009⟩,⟨(R u7 Z725 7),Z1831,Z3521,Z4086⟩,⟨Z919,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3786,Z919⟩⟩,⟨⟨Z265,(R (R Z1312 u28 28) u58 58),(R u124 (R u116 Z2688 116) 124),Z3953⟩,⟨Z499,Z1572,Z3321,Z4027⟩,⟨Z772,(R u37 Z1913 37),Z3574,Z4106⟩,⟨(R (R Z996 u28 28) u52 52),(R u37 Z2294 37),Z3832,(R (R Z996 u28 28) u52 52)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1137 7),Z2401,Z3901⟩,⟨(R u7 Z339 7),(R u92 Z1431 92),(R u126 Z2799 126),Z3976⟩,⟨Z599,Z1724,Z3388,(R Z4051 u93 93)⟩,⟨(R u1 Z817 1),(R u101 (R u71 Z2000 71) 101),Z3651,Z4132⟩⟩,⟨⟨(R u65 Z70 65),Z1191,(R u57 Z2490 57),Z3921⟩,⟨Z444,Z1505,(R (R Z2884 u52 52) u64 64),Z3994⟩,⟨Z702,Z1760,Z3491,Z4069⟩,⟨Z882,(R u57 Z2074 57),Z3755,Z4154⟩⟩,⟨⟨Z157,(R u57 Z1242 57),(R Z2616 u52 52),Z3941⟩,⟨Z481,Z1556,(R u126 (R u125 Z3194 125) 126),Z4013⟩,⟨(R u71 Z742 71),(R Z1866 u108 108),Z3528,Z4090⟩,⟨Z926,(R u44 Z2224 44),Z3816,Z926⟩⟩,⟨⟨Z287,(R u92 Z1326 92),(R u37 Z2710 37),(R Z3959 u127 127)⟩,⟨Z512,(R Z1627 u28 28),Z3328,(R Z4033 u127 127)⟩,⟨Z776,(R u101 Z1933 101),Z3589,Z4110⟩,⟨Z1028,Z2336,Z3854,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1146 7),(R (R Z2434 u109 109) u127 127),Z3905⟩,⟨(R u7 Z344 7),(R u124 (R u92 Z1438 92) 124),Z2808,Z3982⟩,⟨Z612,Z1729,Z3397,(R Z4055 u93 93)⟩,⟨Z864,Z2027,Z3665,Z4136⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1196,Z2511,Z3925⟩,⟨Z453,Z1512,(R u57 Z2921 57),Z4000⟩,⟨(R u7 Z710 7),Z1773,Z3503,Z4073⟩,⟨Z897,(R Z2142 u58 58),Z3763,(R Z4164 u127 127)⟩⟩,⟨⟨Z161,(R u57 Z1250 57),(R (R Z2646 u113 113) u123 123),Z3945⟩,⟨Z485,Z1562,(R (R Z3232 u61 61) u64 64),Z4019⟩,⟨Z759,(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3545,Z4094⟩,⟨Z943,(R u44 Z2230 44),Z3823,Z943⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R Z1362 u28 28),Z2754,Z3963⟩,⟨Z535,(R (R Z1631 u28 28) u64 64),Z3336,Z4037⟩,⟨Z795,(R u101 Z1938 101),Z3613,Z4116⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z2368,Z3875,(R (R (R Z1075 u69 69) u93 93) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1163 71),(R Z2459 u64 64),Z3909⟩,⟨(R u1 Z405 1),(R Z1469 u61 61),Z2815,Z3986⟩,⟨Z652,Z1749,Z3427,(R Z4059 u93 93)⟩,⟨Z869,Z2033,Z3679,Z4142⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1200,(R (R Z2565 u52 52) u58 58),Z3929⟩,⟨Z458,Z1540,(R (R (R u57 Z2929 57) u58 58) u61 61),Z4005⟩,⟨(R u7 Z719 7),Z1814,Z3510,Z4079⟩,⟨Z912,(R (R Z2168 u105 105) u122 122),Z3778,Z912⟩⟩,⟨⟨Z192,Z1288,(R u124 (R u116 Z2681 116) 124),Z3949⟩,⟨Z490,Z1566,(R Z3237 u61 61),Z4023⟩,⟨Z768,(R u37 Z1909 37),Z3568,(R Z4102 u127 127)⟩,⟨(R Z991 u28 28),(R u44 Z2238 44),Z3828,(R Z991 u28 28)⟩⟩,⟨⟨(R u71 Z322 71),(R Z1366 u28 28),Z2769,Z3968⟩,⟨Z548,Z1659,Z3341,Z4041⟩,⟨Z803,Z1957,Z3617,Z4120⟩,⟨Z1098,(R u126 Z2374 126),Z3883,Z1098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1128,Z2388,Z3898⟩,⟨(R u71 (R Z333 u69 69) 71),(R u92 Z1428 92),(R u126 Z2794 126),Z3973⟩,⟨(R u92 Z575 92),(R u101 (R u65 Z1692 65) 101),Z3384,Z4046⟩,⟨Z810,(R u101 (R u71 Z1988 71) 101),Z3644,Z4125⟩⟩,⟨⟨(R u65 Z67 65),Z1186,(R Z2485 u128 128),Z3916⟩,⟨(R (R Z436 u89 89) u105 105),Z1501,Z2869,Z3991⟩,⟨Z678,Z1757,Z3456,Z4066⟩,⟨Z879,Z2060,Z3733,Z4149⟩⟩,⟨⟨Z154,Z1223,(R (R Z2592 u113 113) u122 122),(R Z3938 u127 127)⟩,⟨Z473,(R u126 Z1546 126),(R u57 Z3015 57),Z4010⟩,⟨Z728,(R Z1841 u52 52),Z3522,Z4087⟩,⟨Z921,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3787,Z921⟩⟩,⟨⟨Z267,(R Z1313 u58 58),(R u124 (R u116 Z2690 116) 124),Z3954⟩,⟨Z503,(R (R Z1603 u93 93) u127 127),Z3322,Z4028⟩,⟨Z773,(R u37 Z1915 37),Z3575,Z4107⟩,⟨(R u116 (R u92 Z1011 92) 116),(R Z2299 u61 61),Z3833,(R u116 (R u92 Z1011 92) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1139 7),Z2404,Z3902⟩,⟨(R u7 Z340 7),(R u124 (R u92 Z1433 92) 124),(R Z2802 u117 117),(R Z3979 u127 127)⟩,⟨Z602,Z1726,Z3390,(R Z4052 u93 93)⟩,⟨(R u1 Z823 1),Z2011,Z3660,Z4133⟩⟩,⟨⟨Z87,Z1193,(R u57 Z2493 57),Z3922⟩,⟨Z446,Z1506,(R (R Z2885 u52 52) u64 64),Z3995⟩,⟨Z703,Z1761,Z3498,Z4070⟩,⟨Z883,Z2117,Z3756,(R Z4157 u127 127)⟩⟩,⟨⟨Z158,(R u57 Z1244 57),(R Z2618 u52 52),Z3942⟩,⟨Z482,Z1557,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R Z4016 u127 127)⟩,⟨(R u71 Z746 71),(R u37 (R Z1888 u5 5) 37),Z3530,Z4091⟩,⟨Z932,(R u44 Z2225 44),Z3817,Z932⟩⟩,⟨⟨Z289,(R u92 Z1328 92),(R u37 Z2712 37),Z3960⟩,⟨Z515,(R (R Z1628 u28 28) u64 64),Z3331,(R Z4034 u93 93)⟩,⟨Z777,(R u101 Z1934 101),Z3591,(R Z4113 u127 127)⟩,⟨Z1032,Z2342,Z3861,Z1032⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1148 7),Z2435,Z3906⟩,⟨Z360,(R u124 (R u92 Z1439 92) 124),Z2810,(R Z3983 u93 93)⟩,⟨Z618,Z1731,Z3401,(R Z4056 u93 93)⟩,⟨Z865,Z2028,Z3668,(R Z4139 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1197,Z2541,Z3926⟩,⟨Z454,Z1514,(R u57 Z2922 57),(R Z4001 u93 93)⟩,⟨(R u7 Z713 7),Z1787,Z3505,Z4074⟩,⟨Z908,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3769,Z908⟩⟩,⟨⟨Z163,(R u57 Z1251 57),(R u124 (R u116 Z2675 116) 124),Z3946⟩,⟨Z486,Z1563,(R (R Z3233 u61 61) u64 64),Z4020⟩,⟨Z761,Z1905,Z3563,Z4095⟩,⟨Z970,(R u44 Z2232 44),Z3825,Z970⟩⟩,⟨⟨(R u71 Z319 71),(R Z1363 u28 28),Z2760,(R Z3964 u93 93)⟩,⟨Z538,(R (R Z1632 u28 28) u64 64),Z3337,Z4038⟩,⟨Z797,(R u101 Z1939 101),Z3614,Z4117⟩,⟨Z1076,(R u126 Z2369 126),Z3880,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1169 71),Z2463,Z3910⟩,⟨Z410,(R Z1470 u61 61),Z2824,Z3987⟩,⟨Z653,Z1750,Z3437,(R Z4060 u93 93)⟩,⟨Z873,Z2034,Z3689,Z4143⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1201,(R Z2566 u58 58),Z3930⟩,⟨Z459,(R u126 Z1541 126),(R u57 Z3010 57),Z4006⟩,⟨(R u7 Z720 7),Z1817,Z3512,Z4080⟩,⟨Z914,Z2170,Z3780,Z914⟩⟩,⟨⟨Z247,(R Z1309 u28 28),(R u124 (R u116 Z2682 116) 124),Z3950⟩,⟨Z492,Z1568,Z3317,Z4024⟩,⟨Z769,(R u37 Z1910 37),Z3569,Z4103⟩,⟨(R (R Z992 u28 28) u52 52),(R u44 Z2241 44),Z3829,(R (R Z992 u28 28) u52 52)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z1393 u89 89) u123 123),Z2772,Z3969⟩,⟨(R u44 Z553 44),(R u37 (R u1 Z1666 1) 37),Z3353,Z4042⟩,⟨Z804,(R u37 (R u7 Z1962 7) 37),Z3618,Z4121⟩,⟨Z1102,(R u126 Z2375 126),Z3884,Z1102⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305139 ok2305139)
