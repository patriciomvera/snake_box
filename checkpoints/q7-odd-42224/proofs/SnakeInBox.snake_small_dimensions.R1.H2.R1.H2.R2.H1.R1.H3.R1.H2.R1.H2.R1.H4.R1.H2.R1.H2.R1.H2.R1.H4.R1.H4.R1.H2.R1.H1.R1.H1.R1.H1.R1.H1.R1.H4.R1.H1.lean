import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s1570056 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 130304812884133) (lf 122610110881943) (lf 16980599003)) (node (lf 14161207443) (lf 855784546461073558) (lf 9298167940976811344076) (lf 3309873)) (node (lf 120409073868947) (lf 140200551833775) (lf 1044962122311188646) (lf 3408241)) (node (lf 55528357437477) (lf 8560262142083443769480) (lf 69826572574823) (lf 138550008840236))) (node (node (lf 13221798021) (lf 11745452199) (lf 53332287234073) (lf 2089087)) (node (lf 954846693886673028) (lf 9224227824150620029098) (lf 12986944728738600517712) (lf 3547567)) (node (lf 8117414157133615890572) (lf 869299194305052832) (lf 16175145191) (lf 3441021)) (node (lf 96218610196643) (lf 8707854109071898083468) (lf 62129722499121) (lf 123157516910646))) (node (node (lf 756688309946753156) (lf 91882494582086001678942224) (lf 8265118743802991411352) (lf 2072817)) (node (lf 963857191877664914) (lf 11658630518499585654812) (lf 15772475619) (lf 3375445)) (node (lf 53328528793625) (lf 125908377182341) (lf 109412288176133265261609002) (lf 105563317338136)) (node (lf 2751782949) (lf 6107603027) (lf 974899) (lf 117661166649416))) (node (node (lf 5435957257) (lf 1466419) (lf 53332555767885) (lf 3547567)) (node (lf 88520954912905) (lf 69823216705591) (lf 1044961022799544484) (lf 3490145)) (node (lf 106113677861009) (lf 44535120453701) (lf 132507057873125) (lf 138548935098396)) (node (lf 1044928033423917192) (lf 12544200349672429617172) (lf 8523800663) (lf 139652339056726)))) (node (node (node (lf 10872832132) (lf 8707655931444491223180) (lf 972895731106496662) (lf 16846250171)) (node (lf 46731190509587) (lf 104465886920854) (lf 69825498701911) (lf 3211577)) (node (lf 51131384569877) (lf 1581121) (lf 62129454243941) (lf 3506545)) (node (lf 125905424130211) (lf 1925325) (lf 69826438291503) (lf 1638472))) (node (node (lf 40133852274697) (lf 16040452263) (lf 123709622509721) (lf 14093884496544902398014)) (node (lf 47832446984211) (lf 9224227823600260169882) (lf 12986944727638820388896) (lf 3227975)) (node (lf 4228112407) (lf 55531042054213) (lf 16175145189) (lf 3359103)) (node (lf 127005338443943) (lf 62128917192781) (lf 13577312605488510795824) (lf 138550679928886))) (node (node (lf 24740957888517) (lf 106114751783081) (lf 6107586587) (lf 1974465)) (node (lf 1677910037) (lf 139100906021037) (lf 1876069) (lf 3490133)) (node (lf 53328528744465) (lf 1026937276696404100) (lf 16040943787) (lf 125354526933016)) (node (lf 26940786647049) (lf 14430150867) (lf 811091) (lf 138551887888456))) (node (node (lf 10805715085) (lf 3959840803) (lf 68725987057693) (lf 3244303)) (node (lf 972861642219094152) (lf 69823216672799) (lf 61029808365639) (lf 3391845)) (node (lf 1335331) (lf 99135164195684672269221896) (lf 139104127639725) (lf 109962437656616)) (node (lf 58826892337187) (lf 119311307415701) (lf 1908953) (lf 126459138850916)))) (node (node (node (lf 9463472261) (lf 3288719403) (lf 53332287348821) (lf 1711436586065690716)) (node (lf 10182728842672787832836) (lf 4362412057) (lf 69825364418591) (lf 3506491)) (node (lf 103914386186389) (lf 4362592305) (lf 62129454243881) (lf 3424627)) (node (lf 125905424130181) (lf 5436448837) (lf 1080995317913796782) (lf 1867876))) (node (node (lf 92918464454789) (lf 35737416622125) (lf 15101272277) (lf 17114816703)) (node (lf 100615985504407) (lf 68723839311931) (lf 6913040483) (lf 3424585)) (node (lf 10671579287) (lf 11953940561512800755716) (lf 16175145161) (lf 3473791)) (node (lf 127005875298467) (lf 62128917192721) (lf 16175194289) (lf 116561118134336))) (node (node (lf 95118293049477) (lf 132503030833321) (lf 14967070875) (lf 3195139)) (node (lf 1677893641) (lf 1135012671898615964) (lf 13134568224772871192612) (lf 3424599)) (node (lf 106113677910173) (lf 179226167279687) (lf 68727060930667) (lf 139648178307096)) (node (lf 97318121824393) (lf 14430134419) (lf 2056419) (lf 126458065109076))) (node (node (lf 14026940553) (lf 12282388627) (lf 121510733455517) (lf 3277079)) (node (lf 32437539397651) (lf 140200686117051) (lf 108203214755541699262988326) (lf 3359079)) (node (lf 11208532131) (lf 99135754527527676485861384) (lf 139104127590605) (lf 125355600674856)) (node (lf 102816082665643) (lf 990909030104334484) (lf 8389615723) (lf 131956831289446)))) (node (node (node (lf 10000375941) (lf 7449600047) (lf 53332287348761) (lf 1711436585126035516)) (node (lf 86321931657349) (lf 94905178124558541550665754) (lf 1144037465621446814) (lf 3408193)) (node (lf 8117288054694580748428) (lf 4362477601) (lf 57731139051561) (lf 3219847)) (node (lf 56628003282983) (lf 15906480325) (lf 1974385) (lf 2080894))) (node (node (lf 92919001391241) (lf 62126769446957) (lf 15101272265) (lf 2089213)) (node (lf 118208171532435) (lf 35738221912093) (lf 6913024035) (lf 3195211)) (node (lf 14966579351) (lf 117111478853765) (lf 1925227) (lf 92369177608216)) (node (lf 1035927981531660455) (lf 1080987069898653896) (lf 8892402629997261095088) (lf 126456722931776))) (node (node (lf 1433745) (lf 132504104607913) (lf 53332555817045) (lf 3326211)) (node (lf 119307280507029) (lf 69823350956091) (lf 130307766132901) (lf 3375457)) (node (lf 106113677893785) (lf 14362935495) (lf 62129722662957) (lf 117658213859356)) (node (lf 128104447385737) (lf 12544200349672429731908) (lf 1859763) (lf 125358687682646))) (node (node (lf 1812111379) (lf 93696104730988573316399126) (lf 139103053717709) (lf 3326245)) (node (lf 102814874558611) (lf 105015911309471) (lf 131407143526599) (lf 3506535)) (node (lf 8338730055520019054755) (lf 119310502109321) (lf 9298240007368016167116) (lf 1409068)) (node (lf 1417261) (lf 103367511432038939215151126) (lf 8523833435) (lf 139654083887216))))) (node (node (node (node (lf 1204357) (lf 130303739076749) (lf 119311441649815) (lf 16980598971)) (node (lf 7748434236364146507923) (lf 104465887019174) (lf 1826911) (lf 3359031)) (node (lf 981871590655615122) (lf 140200551833759) (lf 1071984270166769830) (lf 3441009)) (node (lf 55528088969221) (lf 8560262142083443753096) (lf 62129856897071) (lf 1490998))) (node (node (lf 7231862348606289805445) (lf 12819226795) (lf 14564384981) (lf 69826438225983)) (node (lf 954848892909928580) (lf 9224227824150620029082) (lf 12986944728738600517664) (lf 3178821)) (node (lf 1302559) (lf 1613893) (lf 132506789404841) (lf 3473789)) (node (lf 100616656707747) (lf 1712209) (lf 62129454063665) (lf 125356540198966))) (node (node (lf 900803498022609028) (lf 97318524526761) (lf 1794139) (lf 2072801)) (node (lf 963870386419851410) (lf 106115557187757) (lf 15504007331) (lf 3391829)) (node (lf 53330676293663) (lf 1026937276964864197) (lf 16040960235) (lf 116558433779736)) (node (lf 22542605918217) (lf 5704933395) (lf 1007715) (lf 125357748158536))) (node (node (lf 5436088337) (lf 3959873587) (lf 68725987057749) (lf 3195149)) (node (lf 720660063086346376) (lf 69823216705583) (lf 1062975421309026468) (lf 3514795)) (node (lf 123705863905425) (lf 48933703852103) (lf 132507057873069) (lf 139648446742556)) (node (lf 1044931881915957384) (lf 121510330785989) (lf 8523800631) (lf 125359358771296)))) (node (node (node (lf 2483101701) (lf 8707709976289488486540) (lf 999917878962077846) (lf 16846119099)) (node (lf 46731190542357) (lf 4362526761) (lf 53332690001951) (lf 3227961)) (node (lf 85837127663781805736280084) (lf 4362592317) (lf 57731273498697) (lf 3539313)) (node (lf 125905692565667) (lf 1925339) (lf 132507192058031) (lf 1736788))) (node (node (lf 40134926016521) (lf 16040583343) (lf 14564384969) (lf 14093884496544365527102)) (node (lf 10256632915856673923090) (lf 1548349) (lf 15101321377) (lf 3342663)) (node (lf 10805829783) (lf 46734143692805) (lf 132506789388457) (lf 3383707)) (node (lf 127005875314855) (lf 62128917192777) (lf 13577312605488242360368) (lf 139650191573046))) (node (node (lf 9887797121270329483268) (lf 132503030849705) (lf 14967087323) (lf 1843393)) (node (lf 2214797335) (lf 139100906021021) (lf 13134568226422340206660) (lf 3539285)) (node (lf 53330676293657) (lf 1026937276964839556) (lf 9224444023324234498218) (lf 126454038577176)) (node (lf 97318121824421) (lf 14698586323) (lf 811059) (lf 139651399532616))) (node (node (lf 11879456909) (lf 3959840787) (lf 68725718556701) (lf 3293455)) (node (lf 972865490711134344) (lf 106115691405495) (lf 65428391780423) (lf 3424613)) (node (lf 2617548835) (lf 99135754491495030974873608) (lf 132507057823949) (lf 116559507521576)) (node (lf 58827831877675) (lf 990910679573217476) (lf 1900760) (lf 131956697071716)))) (node (node (node (lf 10000343173) (lf 4228259887) (lf 48934106603593) (lf 1711436586065690684)) (node (lf 86321931657363) (lf 171528109342760) (lf 123710025162911) (lf 3326269)) (node (lf 121506572230805) (lf 4362592289) (lf 57731273269289) (lf 3252619)) (node (lf 125905692565637) (lf 14027432133) (lf 1144046262788374702) (lf 1884262))) (node (node (lf 92919001325701) (lf 62125695688745) (lf 14564368585) (lf 17114718399)) (node (lf 118208171548823) (lf 33539064438813) (lf 7181475939) (lf 3457353)) (node (lf 12819095707) (lf 11953940565911115702276) (lf 16175145129) (lf 3506559)) (node (lf 127005875364007) (lf 12396716465226405969936) (lf 16175177905) (lf 117660629778496))) (node (node (lf 112711552966797) (lf 106114751766673) (lf 16846119067) (lf 3227907)) (node (lf 2214797321) (lf 1564735) (lf 13134568226422339960868) (lf 3473751)) (node (lf 106113677910169) (lf 179227241021511) (lf 62129722712109) (lf 1277980)) (node (lf 128104984289447) (lf 14698569875) (lf 2056403) (lf 131955623329876))) (node (node (lf 11879587985) (lf 12550824099) (lf 139103053766813) (lf 3195163)) (node (lf 50031738724379) (lf 106115691372719) (lf 108203214782563847118569510) (lf 3408231)) (node (lf 15235063971) (lf 110514274869385) (lf 139104127590573) (lf 126455112319016)) (node (lf 102815948431523) (lf 990910679573102740) (lf 8389615707) (lf 138553901154406)))) (node (node (node (lf 13221601413) (lf 11879702695) (lf 53332287332425) (lf 16980599021)) (node (lf 117108525703317) (lf 105015911211163) (lf 1144036915530088606) (lf 3473729)) (node (lf 8117414157133615939732) (lf 11806208975238779502624) (lf 62129453998121) (lf 3375485)) (node (lf 56628540153895) (lf 13758931085) (lf 62129856946257) (lf 109963377180726))) (node (node (lf 110511187435657) (lf 62126769446953) (lf 123709622395033) (lf 2089201)) (node (lf 118209782145171) (lf 68723839311917) (lf 15504023779) (lf 3244363)) (node (lf 14966841503) (lf 125907571875973) (lf 7449976939) (lf 94568200896536)) (node (lf 1035927981531652258) (lf 1080987069898653840) (lf 1007735) (lf 131954281152576))) (node (node (lf 11678236816) (lf 132503030800529) (lf 68725987057755) (lf 3350935)) (node (lf 88520954929289) (lf 69823350956087) (lf 130307497435301) (lf 3408225)) (node (lf 123705863938201) (lf 15436677319) (lf 68727060930637) (lf 125354795368476)) (node (lf 792726454291169416) (lf 12544200349672429731860) (lf 1728691) (lf 126458199326806))) (node (node (lf 10134659219) (lf 105015642841255) (lf 121510330736797) (lf 3227943)) (node (lf 120409073885339) (lf 140200551866551) (lf 131407143297191) (lf 3359083)) (node (lf 1351717) (lf 7969930299079227113608) (lf 1957999) (lf 105564659515436)) (node (lf 130303739125925) (lf 103367511405016791359471638) (lf 8523833403) (lf 139654889193596))))) (node (node (node (node (lf 1335429) (lf 6936768500368374268044) (lf 999917878962176198) (lf 17114816747)) (node (lf 1220629) (lf 104465887019158) (lf 53332690034775) (lf 3424567)) (node (lf 1286173) (lf 9371810785588751483038) (lf 1071983720075411622) (lf 3457393)) (node (lf 10773096719422698307588) (lf 181426532859980) (lf 69826572574767) (lf 1523770))) (node (node (lf 1122313) (lf 16040452267) (lf 119311441764505) (lf 14093884496544902529118)) (node (lf 1237015) (lf 9224227824150619963546) (lf 12986944728738600452128) (lf 3227973)) (node (lf 2214846491) (lf 46734412161093) (lf 15638257865) (lf 3506557)) (node (lf 127004935774371) (lf 53331750395977) (lf 13577312605488510992464) (lf 126456051843126))) (node (node (lf 900812294115631236) (lf 106114751783085) (lf 6241869907) (lf 2072769)) (node (lf 1253401) (lf 106115557187741) (lf 15772442787) (lf 3424597)) (node (lf 53328528777241) (lf 954875284611965060) (lf 15906726059) (lf 117657945423896)) (node (lf 3288670247) (lf 6107619411) (lf 1007699) (lf 126457259802696))) (node (node (lf 5436219409) (lf 3691405347) (lf 53332555767837) (lf 3162383)) (node (lf 7969714099905612644488) (lf 69823216705567) (lf 1062977070777794724) (lf 3539297)) (node (lf 123708011454617) (lf 48933703852101) (lf 139104127639781) (lf 1376296)) (node (lf 1044931881915941000) (lf 117112149942421) (lf 7986798679) (lf 131956428636256)))) (node (node (node (lf 2483200005) (lf 8707709974640019669132) (lf 999917328870719638) (lf 9372081034554964132026)) (node (lf 46730922074117) (lf 4362526745) (lf 69825498701855) (lf 3359035)) (node (lf 85837127663781805736230924) (lf 35738356260913) (lf 57731273498665) (lf 3359091)) (node (lf 95119098552453) (lf 15705260236) (lf 140203773485287) (lf 1753174))) (node (node (lf 40134926082057) (lf 8781505959783715651750) (lf 119311441666201) (lf 14093884494345342271550)) (node (lf 100615582834835) (lf 35738222026797) (lf 8302034753247350751392) (lf 3375433)) (node (lf 12819112095) (lf 55530236715013) (lf 15638241481) (lf 3408255)) (node (lf 100617059360931) (lf 53331750363153) (lf 13577312604388730732592) (lf 105565599039546))) (node (node (lf 86321394720901) (lf 106114751766697) (lf 14832853147) (lf 1144052859925168320)) (node (lf 1677910025) (lf 106115557073053) (lf 13134568226422340206628) (lf 3359063)) (node (lf 53330676293649) (lf 1630279) (lf 1941613) (lf 131951596797976)) (node (lf 92919941079177) (lf 14295916691) (lf 679987) (lf 117661971955796))) (node (node (lf 10805715081) (lf 12550856883) (lf 123709890977949) (lf 3326223)) (node (lf 972865490711117960) (lf 106115691405487) (lf 108203214782563847118798918) (lf 3457381)) (node (lf 2885984291) (lf 99135754527523827993837576) (lf 132507057823917) (lf 117659019165736)) (node (lf 58827831861283) (lf 990910679573217428) (lf 2056315) (lf 138553766936676)))) (node (node (node (lf 11074084997) (lf 7449485359) (lf 48934106603545) (lf 1711436586065559612)) (node (lf 117108257235091) (lf 34638576115755) (lf 1008928926708973726) (lf 3350935)) (node (lf 121508719730837) (lf 4362575921) (lf 62129454227529) (lf 3449251)) (node (lf 1026915284114751620) (lf 15906513101) (lf 1144046262788341934) (lf 1966192))) (node (node (lf 110511187370117) (lf 62126769446959) (lf 119311307448473) (lf 17114587327)) (node (lf 118209782161559) (lf 68723570860077) (lf 6778806307) (lf 3490121)) (node (lf 14966579355) (lf 117111747322053) (lf 15638012073) (lf 3539327)) (node (lf 819750800968704162) (lf 123709085556881) (lf 16175145169) (lf 123158187999296))) (node (node (lf 148437157003280) (lf 132503030833297) (lf 9224371956933029675162) (lf 3252619)) (node (lf 88520954929301) (lf 35738356244535) (lf 128108474425541) (lf 3490135)) (node (lf 123705863954585) (lf 179227241136199) (lf 68727060930661) (lf 109961632350236)) (node (lf 128104447402121) (lf 981902380739747986) (lf 2056371) (lf 138552693194836))) (node (node (lf 14027202705) (lf 12550824083) (lf 123709890928797) (lf 3522845)) (node (lf 10404368998033204142098) (lf 106115691372703) (lf 128108608643239) (lf 3424615)) (node (lf 11476983971) (lf 128107132035271) (lf 130307497500845) (lf 131952670539816)) (node (lf 129205167038635) (lf 1761367) (lf 8389615675) (lf 139653412798566)))) (node (node (node (lf 11074183301) (lf 12819243183) (lf 53332287332377) (lf 16980484317)) (node (lf 117108257235077) (lf 138001528610971) (lf 1843297) (lf 3506497)) (node (lf 8117414157133615939724) (lf 12953575601) (lf 15638257893) (lf 3391869)) (node (lf 56628003266595) (lf 15906611405) (lf 62129856946225) (lf 116560447045686))) (node (node (lf 110512261177481) (lf 62125695639569) (lf 15101272217) (lf 2089185)) (node (lf 118209782210711) (lf 68723839311901) (lf 15772459235) (lf 3342667)) (node (lf 1318945) (lf 125908377247941) (lf 7449960547) (lf 1245208)) (node (lf 1384489) (lf 1728595) (lf 974947) (lf 138551351017536))) (node (node (lf 1187857) (lf 8855301943827497320592) (lf 53332555816989) (lf 3449251)) (node (lf 119307817394327) (lf 69823350956079) (lf 1062977070778040516) (lf 3440993)) (node (lf 106113677893777) (lf 15436792007) (lf 68727060930605) (lf 126454307012636)) (node (lf 1044931881915957412) (lf 12544182333624451366932) (lf 137454121795762) (lf 131955757547606))) (node (node (lf 10403094675) (lf 100617327796375) (lf 139103053717661) (lf 3195179)) (node (lf 102815008776339) (lf 140200551866543) (lf 1071984270166999238) (lf 3285391)) (node (lf 55528088969251) (lf 8560226109437932765320) (lf 62129856929895) (lf 116559775957036)) (node (lf 103915728511141) (lf 103367511432038939215052822) (lf 17114833147) (lf 103915728511141))))) (node (node (node (node (lf 1335443) (lf 8707709976289488486564) (lf 999917878962176150) (lf 17114816699)) (node (lf 46730922074131) (lf 100617260679318) (lf 69825498701915) (lf 3522871)) (node (lf 33537319477269) (lf 9371810785588483047582) (lf 1908841) (lf 3482023)) (node (lf 95119098552483) (lf 1794253) (lf 69826438324327) (lf 1572928))) (node (node (lf 40134925950981) (lf 12819226791) (lf 15101272279) (lf 14093884496544902529086)) (node (lf 47832447000599) (lf 9224218816401005428890) (lf 12986944728738332016672) (lf 3211591)) (node (lf 4228112411) (lf 55530505183301) (lf 15638257833) (lf 3539325)) (node (lf 100617059377319) (lf 62127843418185) (lf 13577312605488510992432) (lf 131953610063926))) (node (node (lf 900812294652502148) (lf 132503030849709) (lf 6241869851) (lf 1974497)) (node (lf 18143619768341) (lf 103916399599773) (lf 1053968771944571042) (lf 3473749)) (node (lf 53330676293661) (lf 1026932878649892996) (lf 16846282987) (lf 123155503644696)) (node (lf 3288670245) (lf 5839151123) (lf 1007667) (lf 131954818023496))) (node (node (lf 9731940489) (lf 3691405331) (lf 68725987057741) (lf 3211535)) (node (lf 972865490711134356) (lf 69823216672815) (lf 1892455) (lf 3375461)) (node (lf 8265006124671624741008) (lf 99135754527527676485877828) (lf 130307900350637) (lf 105564391079976)) (node (lf 32438613270563) (lf 121510599237829) (lf 7986798647) (lf 138553498501216)))) (node (node (node (lf 4630683653) (lf 8707709976289488437388) (lf 1777753) (lf 2072701)) (node (lf 46731190509573) (lf 3691323417) (lf 69825364451415) (lf 3440955)) (node (lf 88521223397525) (lf 35738356260897) (lf 62129454243913) (lf 3391859)) (node (lf 125905692598437) (lf 1679437) (lf 1144046262788374758) (lf 1835104))) (node (node (lf 84122371432581) (lf 1450033) (lf 14564384921) (lf 17114816735)) (node (lf 118207768879251) (lf 35738222026781) (lf 1859683) (lf 3408201)) (node (lf 14966595743) (lf 55531042021381) (lf 15638241449) (lf 3441023)) (node (lf 127005338427555) (lf 62127843385361) (lf 16175194349) (lf 109964048269376))) (node (node (lf 95118293082253) (lf 97318390276241) (lf 16846151899) (lf 3187075)) (node (lf 2214797333) (lf 139100905906333) (lf 13134550210374361710628) (lf 3408215)) (node (lf 88521357631641) (lf 56630687899719) (lf 62129722712165) (lf 138548666662936)) (node (lf 128104447402149) (lf 14698602707) (lf 13651140118577370775602) (lf 125358553464916))) (node (node (lf 11879456905) (lf 12282388643) (lf 139103053766869) (lf 3277077)) (node (lf 32437673631771) (lf 106115691405471) (lf 108203214782563847118798886) (lf 3506533)) (node (lf 87650737709102135901454371) (lf 99135754527527676485877768) (lf 132507057627309) (lf 123156577386536)) (node (lf 10994736874783114616866) (lf 972894631594852500) (lf 8523849851) (lf 139653278580836)))) (node (node (node (lf 13221568645) (lf 7449468971) (lf 53332287348809) (lf 14020088513050138345532)) (node (lf 117108525670547) (lf 94905178124558541550665770) (lf 1144037465621479582) (lf 3375425)) (node (lf 6936696433977169445004) (lf 4362575905) (lf 62129454227497) (lf 3187075)) (node (lf 1368103) (lf 14832738501) (lf 1144045712696983726) (lf 2064508))) (node (node (lf 110512261111941) (lf 62125695672361) (lf 14564368537) (lf 1148555359906676926)) (node (lf 100615985488019) (lf 68723570860061) (lf 7181492323) (lf 3162443)) (node (lf 12819095703) (lf 125907840344261) (lf 8855486620552901755048) (lf 85772107743256)) (node (lf 1035923583082487970) (lf 123709085524113) (lf 16175145137) (lf 125357211287616))) (node (node (lf 1302673) (lf 106114751733905) (lf 1810525) (lf 3260675)) (node (lf 84122774184073) (lf 35738356244527) (lf 130307497681093) (lf 3318163)) (node (lf 88521223381137) (lf 127008023060679) (lf 62129722662989) (lf 116558702215196)) (node (lf 97318121808009) (lf 1744981) (lf 1859795) (lf 139652204838996))) (node (node (lf 7674638256168252833928) (lf 1499191) (lf 123709890863261) (lf 3522851)) (node (lf 102815008792731) (lf 105015911309487) (lf 128108608413863) (lf 3457383)) (node (lf 15235080355) (lf 119310502125705) (lf 139104127393965) (lf 139649252048936)) (node (lf 1053937981860438178) (lf 103367511432038939215151174) (lf 8523833451) (lf 138554572243056)))) (node (node (node (lf 13221666949) (lf 16040468655) (lf 48933972287513) (lf 1139548160517701820)) (node (lf 117108525670533) (lf 7010609527555859234970) (lf 53332690051161) (lf 3522881)) (node (lf 8117414155484147122316) (lf 12953575585) (lf 128108608659625) (lf 3416479)) (node (lf 10846928735012546469922) (lf 14832738445) (lf 62129856716849) (lf 117659958689846))) (node (node (lf 110512261243017) (lf 62126769446929) (lf 14564270233) (lf 2089153)) (node (lf 819742003801809042) (lf 68723570745373) (lf 15369789603) (lf 3178833)) (node (lf 35736342749213) (lf 117111747289221) (lf 7449960491) (lf 100065759117336)) (node (lf 26940786663461) (lf 5839167571) (lf 974931) (lf 116561655005256))) (node (node (lf 2214731785) (lf 8855301943827497287824) (lf 68725718605909) (lf 3514795)) (node (lf 119307280507017) (lf 69823350956063) (lf 1062977070778040484) (lf 3473761)) (node (lf 123708011454621) (lf 1646665) (lf 68726792429613) (lf 131951865233436)) (node (lf 8560081976655523119240) (lf 12544200348022960848916) (lf 8523800679) (lf 138552827412566))) (node (node (lf 10403111059) (lf 105015642742935) (lf 139103053652125) (lf 3178801)) (node (lf 120407194820755) (lf 140200551866527) (lf 1071984270166999206) (lf 3375473)) (node (lf 55528357404707) (lf 8560262138234951729288) (lf 69826572574827) (lf 117659287601196)) (node (lf 130304007577765) (lf 103367511432038389123694614) (lf 16980599019) (lf 130304007577765))))))
set_option maxRecDepth 524288 in
private def p1570056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a2a33dc7130cf51aa638986a88d431c6435c46518e321942331c7190cc5196638b865882df1a840b745cf8e2a173a358c7150d61199638f86648d6b1b8c36a46b38dc61ad233bc7070e0919ae38386f68cd31c1c35945418e5615022e7c7110b9d199638785ce8a831bec2a0416f8cee05ba02ac66b00a9196633280548caf19a402a40018cae00022d7c65900010ace31985430b5e164a024c2b300910d8620b8360923b179448e489b84da226a49ac26d0509221617589348a5714ac442495f85f6257a4b0c581096213ba4afc6070c6d1946328800092bb00c40ed495b8b4a16b42bf823d107d25662bd84ee8d1b1cac346486380e6218a407c24f00b50956395880e848f0954123805a92af07cc15049558c120a8214dc29b0409254e241840492a302f4142439f873a0e7c1054903920618524a7c0b508151246136860903ea0a82081c1030545123e248848f107d0d86250836107ed25360c784e4929717bc30a42a58c9e1a8a14fc2a50baa0a7a4a4c54d0c21251e2bd8502928b013c08b4943877e0f6a4a0c285050602c4443493f834e0a0a49ec01d01450bbe16282ee85eb0bd4179805a90c3095c430493b86020c0c02d4939816a03aa49bc03900ed24d613682c5054524ce30a89318b8a0f62497c3bf07f524b61d585ac925712ec27e4929830e07cc102492783e605e2492c3c5090a0fda491c5ef0c512486027815702411a9638986a4923f06ac27f863305052476287834f06ce0fdc36686ac8da3128c32ec65d0da1246e204840b079e125a40fc40f0836105c3eb881f0fc124662138406922f201438d49158a6617aa35ec4690c290e1635e8384922714c4326456d8ada1392488c3ad06dd19d61438285044e19d2487c909114a185245fc609117d243621f8535007e0dfa485c4b709721ffa484c46307b5241e2e283da91bb0ca446e49058c2e240e45283da9203184c47fc82f0b5923f60d1883c85df0bbc07b829e91f714bc27048f9869e13c247bc253048a016a33fc67f00a923d60ef84ca8ddb18440efc1df0dd923ce2aa86128ccf199c02a48f1869e23be25884ec91db0fc4191836c91d7014c10648e9816a03a2473c1ab0505239605282d30509238e1d584a891c30d3428048df81760a1a35dc6bb0709237625884ca91b717a42fec5ff0bfa174427e85010c82232a46cc0b50811235e194851509a5235621785ea91a71194468c41b11a1215e194885691a30ca41f048cf816a0a12466c2d30505232e114859281b7036c0ed48c983460a0a45ac4bb0a3e22d2408c8b90322078426f84e10732005c1a2415582aa2042463c51b07560dba462c0b5050d222e2f085ef0912118c314888b0c29230e26685c30c252306150829f0c1604c408146cd8e561b3245fc26d05d60a8a45ec44d020522ee297819103c122e60c8834109c122de058805a916b062426f48b38a8e1772458c24b00b522be0d585008d6f02741f7464f8c9e1adc1c248ad8b02122431548ab847e0ec42d6453d8bde184a112c5430b2608ac11282a08a7714ec29e84ca826b04d422884968c5b0efc1fc462b8c5a16ec31548a98bf60a5a453c229043e078a404c61510120c6a452c7210d8b1c54362489b9136016c451c0f705f20a8a44dc1f1113522861e0845f07bd227e2c085a4913b03e442646b98d720e1244dc2f70541226617e82ff00b5225e0f982a690d30bb44344895891218a2449c24300b5224617d8284911f10d404d80e4911b175c1f6488b8e521c6a444c1e302e20792420c46309511bc642086f0910f069c02d488584a2063c0f2488383120782440c4bb09b921fe12881e490fb0c0c142487b8356078243cc607055121de1ab840890eb17bc2af861290e717d430a4871886617aa0efc7070e4506860c382430342077a437c1a304de0a1a436c43f10d714d42f54851886e2142434c2ef00b5219e37687070d8d21960d382f305110a060d1826f0501218e10e8675825a016a330c6610ce92186124805a90bf16b4269885d8e021ba638f86e890b707940f18171032921661c0837f07260d2a32ec65d0db9215e1df83dc90ab10fc42946738e3219ca419c40f0bd51b0e41986c290a714b42f54851812a03a233ec7190cf9213e0c78778909b0f3404146eb8e2a1baa425c787109319143cb48478c4a211639486d89087176427048418e561bfa41fc055070a199c38c86b8907b0a0c1438137018120ee23a83ec90731a74370c6e30dc120de21b85ea906b128c38ec71d10671c7c36d483187921022417c8070e0120b62d3862510571ca437f46f58e2a1bd2343c6610d0d20a629784de904f11940a384a2904b051c18d47298e561ca2411c6f50e2a1cba410c6030bb9207e1e484068d0b1cbc38a8684903b0fe440dc72f10331c54368481787921012386c5cf0c2a1c34395871a902b02541e683ec902711ac30a481182c6016a407c70d0b9d203622b86108d57013c107466d8d56196e02a865b0cd9202e027805a8d9311a4251465f8cbe1b22404c699100f1c7c38e43d387a61772402c72b0de11a0e395868280930434085804901e203bc32ac00100aa194438c86668ca7000432a865290071c1c376469f8cc21a7a400c71f0d851ffe00083850ca61c4c35d47fd81f60a9a33fc6650e2e19fa291c5230356078a22ec45d090a128a146c28d0e79) (ReplayFast.packedGroup 6 0x184439087230e4a1b1433b86e10b4a278c25485850afe033c0a089a093a71554194851513a603444ef4a618aaa14544804a5f885621aa38ec71d0c3129762aa83ab11ba210437086ee94b700ac1d7836f12fa16aa52cc58105ba066452bc97f104613ca50ec50f069e160c50e436f8a1e0d3c1b74a558dc20d841ec4a53816a236420585db0c6a0a12528c6110e3a128232ec65d07ed293e2038287044e04ec1824a4d8a4217aa477c5090bbe160447749618a122582525c287044e0c12478c5e10b0223c2524c26f0011165e2c089f2840f094452385b9040e069c0d585490b2d291e12881dc948b28441fe4571857612c41144345868a15c41cb8a438c3e174426f4a418756129a05fc409080a04e403d80be905718ac4158a1a947f25fc2e184ec947b167c4b985f70c4d28ee36688190db21cbc4d94a398906129a48dc40b0812246c2ed813b12a12076141828705a6029440e862a946f0d74215835a9443264c51084dc946b0c8c26e49e785ba161411a89e70c55271e2308325138e1b0e36183d88bf317dc2fc4a33877e0fda518c36709da201435649bb8d52153c4dd4a2f814a03aa516c3c907d528ae1d584b10aae0c9c44f885d099517e62fc883e94531cb439987310dd21acc33b84cf06e216ac0bd8025045e076a513c4c10bb9289604e83ef002e03a2511c3390d6d25ce1d8897289a317242684a2180420d120e1c50b0962070a50fc1470949287637885aa94370eac28d85aa8de31bc427641c38d9e1b4c37486690cd6133c1b681c309e1286627686f90dea1ad439783f7142f17144f64a15877e0f6c1fb8a1390021b3a4ccc4650756106c0a38998930b26143984a118d6a1be2507c9ab13d9266625489990b59283633486de9417062c0c98008941320142784a078bb60fb2502c5cf0e41255e1588784916303ac074815701451a6e11c855d063616b433b869a8f5b19cc3d648178846205a1a8c5bf077e0f0c27886510d4e0d42093c221024d198e139895684b709d407c82a2824f05d40fb410d84b622c2085c99b0995012e085810d024e012c3318666919b065c4664a03825602fa500c01f068d27fe36b8397113527f617a8283050a06cc45b49fb84de099e138800884cb0994133865093f317bc23183ab0cda122442349e18756107c016855513c20ca42e184cb134e0dc24fbc62513eb20ac2d249f38a7a27c641785a6845308a42af89ef90061c8c30949ed8bc2122431249eb8c2620bc2d249a188360f844d88325107d08a62af89a0836b140427e8229036927a626585c907b1117e1e0845f13a218524f3c82b0b55211e42384a0882b105423186110e361c8439286cd0d8a1b840638798859b1d4c166877893a7107423189d30c21279633486c6928710544a149e3883a0ec40a4884093c310742aa8517005a0ca44ef40c788c60efc2f0848912120fe406384a28cdb0eac28d86110e421c8c39286b10cee1b8446385ad0b4a1284119823d0b0219b24efc463075618441b886b10e4127763c489db8a4a1e4a4ecc41d1211275e403861493ab06c400449d38e421b141f049d18e421b141ec49cf84d60f0c33249cd8b9213c24e0c6a105ce270441f467d8cfa199a4e5c4c3036213fa339c2b10f0d03d633980f482fb12d40be49c98b4e15ec2a546018bfe18041c642e785d20b9c333417d82fa133237dc3850c9e16bc35182690df60cc24e3c3a908c212824e2c391095126be2fd848d135d270e2fd82e31383161431349bf8af613fa4dec5cf0e5d19b6246866c9377155c35d49b985b218a24c8c2d91321261e0a284650756261a4c0c439130126de296842b0bd526d62c085df0c4926ce253859f0c5512ce2a784b3099926c61e0845907b526be1728628905b14442c0882c935b12bc26649ab9056169a2b2c5ff0aca187a05ec0bd081126a616e82df0cad269e37486ae934b15c42b2838c934717ec16c889493430604266499f8a8616424cec07b0181266e42e85a6817b02f424b8404930f261c2d549998dc21c22045c41d011611941ed4997844e06da4cac5fb1129264e25d851d09bd26462fd897e919713f44658500931f189440d83f690bf08dc2ac83ab10bd263619484ce93171164230838493130eb41d28974930f1c2437084a8930b12ec33486770b5a16ac2a6857b09ba13f4191834d06cd22562f08894930710ac4c0c5250bd525fe2ef85810c4d25f6358870292f712c427849798d621cba4bbc52509fd25d6243848d107d25ce1d4883e92e31ca4313496f86ae0dea4b6c2370b5919b6336835492d708e42d649698a3a259e25d84e109be0e641a24965826201fc0614963858e013c102489b8ba60fb2355c2c70d55224e2c684c10a9521e612788928e5709b40c381a3050e0a0c05882f700b600e412781da8e3f0bac161832111ee02c449a4719868200842bc820e8e2f07cc4aa838c8e2b0edc03b47138c161152388c26d05f621e2387c27504e600220eac1d505051c1e383839f04160e6c1f84707873a0e641f8470581ee0be414f46fd84da0bec129c60705410916161824504a61bda37dc4b504a91bde434805b01ee0a7a371c273054d1b5e2e983ee8dab176c1f841018202002235cc20b0ac60e3234ac2c711350ace11582b28b5f1a542d746938d2a1a4a33cc6950cf1015636b805480031bf4000468b8e26)) (q (ReplayFast.packedGroup 6 0x1282569c0b910d610e43a384330e8614d411781e506f2297c3a287f9158207740cb874106220c5418c8ad30e9606ac146873e95a71d343a082390e76179456986390e9e118c56a87490aaa186438d8725100a1b84563859f10812b5623184e109ca12bc2a686190e361c9440286e11082168c2cf84ee95a717943a689170ea2160445687310cd62b1c3a48ad18ae613924c5c46310ef15542f7887690fb177c4b047f98172191c3a3863b0c9219043a887410e9e0c4418a87f914be1d123fcc88b024729cc3a140b9817214d411781e5006e0774098812313161fe431d87988ff321f43fc498b8c7e19243fc41238a6a17ac21c8a5f017229cc091898b0f0e1f9632487948f6b1ed432487e4959717842f7848908c6225454b872d019e20044a147b18f6219243e9498b86220c543c687970f16222c3c741238c821e5205cc535017208bc09881dd03ca2b442f5843914e62b0401b8197159e068c0d381ab00b6002409180b704e20a1416982f914be1e143c685fb0bc21e2c3c787870f26122444a8319047e08d42c087330e622a5c32d86e10cd6262c25384b70b4613ba48bcad30bd51a1621c85ea81732b4456080b9109106a62f080a705c209e434288948173192c3108a730a6a08bc0f281dd026217bc0d480b90bb217ac52f837909c21e863c5878f0f1a1e442aa8414835317bc3108a73032e068c0d287a10f1a17843c5878f0f26118c20a84890b0206a23d0c5ef14e626dc3d085e30f161e3c3c9879108c6245a3d0c5ef0f3a1e843d287a308c6177c48bc5810aaa2b1c48b8610817300dc00485ef0c9618845398ac50f161e3c3c184630bc602e43c68489082a16740d4c5a1108d02e63c185e30bde065c21589b701721e440d485550f262b2c30848778c22177c56540b987a206ec02d80b910ed2b160d382f515892b46568879895a710e43264ad18a6a08bc0f2803703ba04c431f887d959e069c43e805a959f2b0c3c3487d8346099c0d1887d016e0022562cac500b52b36234814510692b2e2c0871b100a2b1a50bc4890b022b1c37c86f50d6a1cbc50b83f884f3098c17082789593208c563c4b10a1213ba562c0b705092b0e14687829583103c4354abf94be1e3255ec535007e0792098c535007a0792060c13101812aee04d843507e52ae613781b1050d2ade02280ea956b039c00980ea955f13dc1ad49878bde177c2c0853d13e61c6c1888970914f015c02c85010a06261c3248a64901f140428185b1130d00460d585270bd6004440788df15660a0c14485d904de09b428080090f0a0d64557843f14e626040f081e3114e03040c685b100ae0974184863f11761e3c3cc87790f221e2c425873d0f2a1e342fd855908292ace29385eb11be06ac11584f90a020d64557843f03c2078c41e85b1156513e60d5852709f2261c55885b103c5237e0d5852714ce13fc1ac85d9087e20f2407c0110a4e17ac0d58003000e09c41438283026e237c53384ff155e12ec0f081e3032a087440748df835609c414180110a4e17ac20786330102191c32486410ea61e3c3cc87870f1a1e5c0a38489057a17bc459c46910691af62f786bc810309c4141822b0c660a1c04089871166164a008c1ab0022100e13888de8023149c2f587af035600440f081e3114e16c40d589870a02100c1438289156709bc136831d001229940c6805704b9261e2ec84c1050618cc2c947af8356149c53384ff0806176414346998322062400440119306149c2f58427085e108c20781ab1562100c14382890bb209bc13682d309fe00243c2857b056618cc1158811002a00c400881dd05ea08bc2d8859304ba152410682ab0f1e1d4c3cc85fb0f5e051c18d86970d321ca440086270b7e1cf4045878a8f5f1eec3db87410f5e1ec428a8986956306ac2938a670a02176426182870506002409b822b0062016a557c37706b1236e46d861e8d871b0c2504aad8bde17842aa8515135615fc2c2861314c21c6c1d383af0e52123c3144a19869e178420b84891432170c2e4898e8447088c113817895570f742e484ca9553095c12482f500b602c41444109816a10944184107820e04242544aa7816203aa0a8c0ed025603a2030c15d02a2016a02fc06100be129a552c4b1069e2a32551c57f0b512a8621185ea953f0f2421183ec953b142454a4a9b83be14f205fc42314e617ac31f852706b602fa4a3c35f0756146c1ac894713ed269e1918371134e134a54cc14b083a118c2514a978c52211425140bf8792108c40b8831017e04e41f6844b092d26ae4d5862682171554085497d8b5a25f41b84a9592fe16044d54a9381360fca548c72912fd235629388d4951f10dc5454a8d8996269c1b349258be6249453e8614951714bc2f54a898a4e17aa543c1590136039a542c80107b107261b581c909a52a0e09e8320950317bc308882f113d29fe28e85ea94af160452b4a7d900e1b3a32ec65d094129ee2458485107d29e633586c691ff23fc30c4a77810a03b2457c4bb115d0b7e16e82df107d29d628885830b5529ce29a887094e316142bf883e921f0efc231890e906b20d430a46d5800629b453786d5107929be009801d03c129b600b802103c129ae297818f03b929a61d5850f113d1b260a286c894cf149c2814a658c6608ac1824a6393f60a1a4f2c9e506e1277e1d584630bde) (ReplayFast.packedGroup 6 0x178424483bf14761e5c2f586410f2a07f43c8868b0f260d742c089ed0e6a1ccc34f86b50dc218b425184a7014a115c1d1803703a2075c1bc8843103900de01b878706fa27ec19b8287050a18040d381a303960b4c004831b05561594521838d15aa0f4a01bc03706760df20fec73d0d0a29cc098878b083a28ec3cb86410f2a14d42f583bf091217843c3814b0172095c26485a108ae11943a981fd0f26160409184b115b227b20fec3f50a6a06ac470857b11be272c281800304e20ddc141828703c2218c03f807b032a07f408d468b835612ec4df88e084af1074345878504ae297c3c683bf09121784136841d0a6a1e1c3cb814b0c82180c3c087950f26160409189ed103a1e4439981a703462b2c37080090946115c2328ad30ea51a2e20e85350d16297c2f5878d0bc21e1c3cb89a30c821cd4398869f0f021e5433582490f260ab42c087790f7a063c0c681870f22002413881228f7b07740f2819706f22b1c56887908d17107412bca3b157d092616c814b063504c6342873d0c8a192412b876104921a2c42487bd0262063c3248a7314be2b82098c9fb0a6a077409881a3158a00223dec8490c8a1924345841d147627ec29a878d15be26dc0d18195001204c4562468b8a6a00dc56581e503c605ec0c681ab0f2e118c3de86150e421bac3ca87930e8e1e42124c6490c8a0c2412682490d16203e3cb87bd856a1de2345c7970a6a1e5420e84630c2a1c94370871b0e5228ec13b81bd13c61ef42ef89af13860a4c34586568f7b1e4c3c681ab06ae203a3b0ca730f15095e29a88330f0a09b417582830c9219141848a730d0a1cf405c87bd136e254412b87610faa22143d88add0f9d095e0d3825700b51d863b0826d0f222b3456e8794959b09b41758283117f06ac3c9476184da0bac14181a7035619143fb87f300b61d8412b81308f7b191453986850e7a1ef415582c5117e212451d878c917f1f543e6875709122b323dec26d05d60a1403f82830346069c0d581970c920c24539873d01720a7c45f81f7049a0c84095884915ca1ef4571805a95cb28ec3a087db15ba016c3ec8ae3831e04c203fc07f01812b8624e86210f431e843ca47bd8f9a1f4c3e787bd0fa12b7e14181e3007a0bd2532c283050e04dc53246858f1e14d43424add8bbe16042aa8509153a169c16986ff0506201456dc197158d23862f0881d131e17644704ad98e5a0984332482f8aaa118c2d3882f0c21283e2848581141d2b5e02e814d06360b4c1418951110d0b762ef82dd0b12189a56ac57309ae097403a837c95a70b2c07c861f0aca0a9c2b981f6959700dc564c19103c92b061ca83ba953b17bc2aa8a9c8b37104423184890bde1c8436e872f0c2212842cd89ec9477178451d4a9b8a12285a51dc4890b45285e2aa89f28e8b0d741be45a3877e168c06780cb0e8a2422189c3131069250e15d88748b47106423185a189461b6436d86cd100218b4064894286970e641a54123877e179424487bd0b02065c40e40b98b42048c2d180b8935b155454d8746910b29cc3c087d08f7b16042f08ac7142e1bd4052872f050a0b4c45647818a6a17ac0d581e306ee140c0408ab08ec316042ef817b05060a140cb81710ec200240c8818d0fda1e0456385590de61ba44454761814a107405d807f0fbe12241df862d0d9e2064400872f011627b43b085ed0bf622143c247b38f66192432287f68f671eec32087bc8e9b191c32587ba8e8b284c31647418f6619243ee45a394e61e2c2d187950c8e190431d86490f1e1e5c3cc8787083a0c445658abe8b4729cc3c585350b461e5c42586390c860c4418c82390bd6297c3cc878f0ef2103c3c6818f031a061c24485e1077e1e440048a3b07f209c40528287032e06ac56487928b4729cc3c5817b0a6a1d043cc863d0c7e1e3c3c3841d08c60c5418c82390ef2063c0c681870f2200242aa82710c321c8439286eb0dc21d1c42087930b4626b448f47418c1e166429a86210e820c2448b474194e61e2c3c3864b0f1e1074231859d157d1686567863f0f3219243ca864b0f1e2b0c425886b081e10cc215878b0b421e3239dc321045a018239bc5ef112a1cb44038610851b1b64366862c8247048c3a8828d0c721d3a146c1230ea20a3431d874c851b048c3a880b9045e14d439b874b0c7e1d0414682390e7e1cec0d5818d030e078c004803d04e224ec14147378172048c3a88a730e861cdc31f87408e6f05ec18a828d04721cfc39d818f031a061c3a480090aaa1d1c37587210c2618642f685f508d61e1439b82fb058e096a091c74502451d1e2aa888a8e8b1d1439f874715a61d3a173c5e305ce199c2468628911712c428484cc8e8f191456047458e8e1d143a44747817229cc3a185350bd6063c445873b0e9e1914320874104721d323a2ca730e8602e429a8ad50e9e191432086430bd6297c3a0874d0e8e103c3a28311063208e42f083bf091228ec39d83f9031a061c052800904e20a1c0cb81ab0e962b262c08ac911592b56539874315a714d42f5888b881e10e421587470e8a118c2ce874d0c921d04188831511152b0614687408ff322240dd459d8bde12242ce40b981721fe43a68ac114be1d14435843308721d0c3a38ad30c7e19143a8874f0b4317bc24484630b3b16844f6859f0b3a29422d0c72d0e66201c37086110b42))) (q (q (ReplayFast.packedGroup 6 0x94410385b9031a061c00483d10176100c143840709f628da0c4c4630bde14cc01b84010af60de40c483d101760d6c20684830c52177c3c941898a66118c200857b06f21cf42f78aa10c9200dc3c985df0b12161c31482a304de068c09b841f021a07740c481870f221de4194850b0abe1e1c15d81fc8547118c20f85ef0c8e190429980090f0e052c4c482a30952064436d88070c2a184415d854d0ef2139400b852a88031cf42f786490a66189c2ef840106f21e4a201c3d101761032200c5df0b621e4c2df85330356148c0ee80150f0e100c20f80090d32061c3c8877906520aec4e8887487a7142c258898c86fb09b447343798f5e17aa1bbc3ad029a12a219dc50b096223e219bc327065a1ffa09bc287026e0a0a151c7970f121e443c787930f160ca4231850b054612a436d86dd10021ac446880d106e10a8e19480d3019e0a8a198c7990f2e1e243c8878f0f261e2c2f7832908c6142c0fe42d786520eac151c9e511a10a5635a86ee83fb185c39086c50dd627a20f6c6f10b49075e234814703d900f601e873c83ab20044038932819322e41a080c9097a030623d8471071900f631f863d0f1e00dc3c4803d0a5e18e43cb87910a4e1e4c31d879503ae1e2c0fe8421075615540a2809f00062b3c2f485070f0e030415589570576181c17d826d05461de424881d501f61a540c6804f071a0cfc01140c18aaa12c414a85db07921e3441e85e5069e065c27880c10df20334359836e852b0fbc1f6832308ae132c12bc1df0c3105163c38753057a05120fec63f0c7a1e3c01b8789007a14bc31c87970f22149c3c9863b0f2a075c3c5835b159e17a4283825704e20f3412e807b012e0a1417d87850f0e19cc2fa814b03f909761f783ed072e0d1a12bc6390c7e1e5c01e8527006e0d6c3c4863d0f1e1e4c2978791159e18ec004826f034604c441e8635102e1e2c0eb879483fb155430987210dd612c4265832711ba1c8c33b87250dc20eac21088ab13d60514520857d0b061d5c2418a7b102e1d620fbc841019e0f820a2c14508d207b638e84a883af10742848a5d02961e1a0e8c5dd079a00220cec5e50b8617142788a1107f503062f28555096213c437986f9100e1ad430985c507f500f631f803d0f0d02362aa89ef0e8d01ae0ee801503c500f62f5840f0c7e18f43c78acf0c7618e401b814b0f121e5c3ca83ab007a108c3c5846310821b6436d8805100e02342dd85c30bea1e1417d826d05060a140cb81ab08021e4c4af850f12b100f631f863d0f1e00dc3c4863b0f2a0eac31c8797029617ac2078acf06b21e34220806b05f618c449d895700ba00f422b846908ce1d4c0608271079a025c1f885dd064612bc0ce87930356229a0cec3ab0bca143c1a78a3106ce15f42c186b114f61b7452040c185a62acc3c9850f0d361de403e8009010f09bc47e407d849e00c40c681e480d718e43cb863f159e01ac1558957057a181c13682a30ea60a1407c80c080d718fc5678131006e1e2431c87970c761e5431e878f07561e3403e85eb0882052c207803d08ae11a43a980870f2214540ce80090daa065c0d587930bca12c41a784f10de61be440386e10c2601ac520419d84e20f3404b828307e206ac1918aa50f25021e0ce834113f60a0c0d587930a1e021a0cec1310192002413880b9050904c613788c8819322e404f85d707e102e61e6807b07e1021e1a785e506460d041b389fb0d5a0a0c14286cd100a065c05289cd07f501f62f5840f0a9a15742aa87790f22063c4c984df09ca1e4c25785d906461794287834f05060d9c0cb8a090d5900f61d584a90db61b7440386b10c3215342ae85550ef21e440c7899309ca1e4c191850f069e0d9a01bc037007a18e43cc406b8906021a01ec0370f2e1e6431e878f0c762afc3ca873d007a29cc3c5841d08c600dc3cc80b907ea18fc3c3814b00d601f404685bb010e120c2d1408d8c2218542a6855d0aaa255c15e87790f22181c3a98695031e093c35540878bda17d431b81d10f0901f605c803d08c61cf40a5806b077e10741af871b0e4e1c8439286cd100a1a7c36286e113b20f6454c89e310820324043808d0906122c24283a900fa16ec2f685f1125e18dc350864f0d7625cc2bd86a70d46194c1a98331033a2b1a03ec535007a120c242873d02960fd405c835f00fa18dc2bd813103a309b414182850356069c03f85910a920aa2098c48b0f0a255c18d82d714f6195c2a886a50ca60cc425a81ed0a8101f62e885d50c0e247c3c289570f260c6c2f2890b0df6173c2a8857d052a1502035c2d305f61e144ab85f5101100f601b8acf0c7e1e6201bc0370bde1e5c01e8645159d00f639e8535006e17bc3cb86430f1e297c3c68419091217ec3c285c50bda16ec310826d14e619142f5878b0f0e19040a585a108ae11943a982cb0c3e08940988059007a074403a807300d6048408e807d0142237c00f874483a30b2c30f85350c821e54539878b04da190c3c78a5f0f1a10643c088890f26048c3c885730aca26940fb87fc82630b2c320879514e61e2c322826d0c861e3c52f878d0832122434a81310f021e4c09185810f2220742b281a7034607dc382805a8263097410e893e806f1cf401b8acf0d0a297c3c687611092106451d4037957e1cf434281310f0e052c05c8a730f16095c20e853507ea) (ReplayFast.packedGroup 6 0xeac4be85ad06521bfc3c58729084622543c640d181a21e243b282910202103c219842b0f161e3451d884a820303443c48765052204043c588710a0e14b44ee884b0f22177c2c08555028a2b1c37988050dd21bfc3a381c70b4d05162aa81c50382169c42e8746820303443c48765052217ac283852d13ba1e442c0884b0bde118c43b81c5105d03f614185db0809034606280370f11033e55083c9084614bc293835b102e02f41c3844b017f2a7c50083ea814f031406580370f120d7c06580c5159e12742cc80d10c8a1e5c2f7878301fa033c3c580bf0f1a0d6408087910aaa16642f781010f22145424485e3075610844fb857b0afe161427e8a67095e175c0bb80a709960c8c528845708d205141f887530293027c004414588ae11a41f880970ea5029e05384890bc617bc37386ef0d9a1ca437083f9112a1284253844505d2119c0a4883e8203188425d88b90a02232c27e8197034a00242a381a9079a177413a8784819f178c2f783ab084202dc2318791097603fc308871b0e421c8c39287290d8a19dc37084a10952278c243848d019e0f841ed832306560c942e483c309c22704538818f154615043138779042607a432a40ff8a9a1574427899281fb031456780d10c8a1e5c210835f01961e4c28780870f1a2a843c580b713be1e442a6855d0ef209340c78a6b09be13940f28177002e010c02c81ba81a3032c2938793010e1e3429780c515862b3c24e8791017e1e2c05b884a819b12c43988a290cd62b6a065c783051e1d9205bc4210bde274a043c50f0b022862033c3290756145435886c50dd60dc41b380d106aa2aac4d889ba802b160424188468027130c0d284fe80071924567873d0c8e19043248533007a00dc0c4878f0f1a1e643cb878906b210842f08a3b09121e2c2f5808700060fa400a8009003a027c00981e50b6613943c8875308d2032c0f082a30f25005651d878b0bde1224138809700f60a1416988950e661b8436487528007062432480870e7a00f43cc86410f2e00dc3c486470f1e10843c68a3b0f1612242f083590a66000c00a8793069e019c0cb81a7039602dc0048271079a03341fe80a501962134142846902660c1407c8752819b0d3c2108a3b0f1617bc24485e10d9e1b4c3668819100e19a433586d90e5e27b42bd80c90f2203341f8845709420e8c4a485b8819b108419184db0b720e8c25380d306d10326285897a816f019c0cb80370c921cf43c481890f1a0d6401e87990c821e5c323878f084228ec3c58087000600543c9834f0912178429981910f22033428584b108ae13c40658a4480cf00dc324873d0f1206243c68359007a1e6432087970c8e1e3c2108a3b0f16021c00180150f260d3c2f784890bc214cc033827104da00243c286d50ce6115c065861514fa0ff2033c4890bc20a1c14180a505a60ff440d8894802b14cc00881ab0a0614042d8858b0bb212ec29184f9040e0054021806700da03e40ca82c7022d000e0c48087006e0d6429980b700061e4a043c007010d02de0d585030b620772001c73d0c92000c004803d0f3219043cb80370f12191c3c7842103121e3451d878b0912178429984e7069e03243c8850b143215ec19883cd04e20fc41a3839907260e1c2dc81d1021a02dc07e884c81931cf4324803d0f3219043cb80370f12191c3c7842103121e3451d878b000600241e682710a6605141f8833d01fe177426f85b30ac203240f2838d08d2010c033806d08a604643a940ff879a09c42e884bd071a07ac426828501fe040452541eb80fe02dc24c8454819328ec3c5833d079a09c424485e10a9a158426b8737071a1774169860b01920a120a2c2710a6619043cb86470f1e28ec3c585eb0912178422b83e709c213942b685d1097a15342d9856b0e6e07741c682d3024e113414282a9019302943c283fd0ce61b3c403861880071cf4324803d0f3219043cb80370f12191c3c7842103121e3451d878b0bde0d64299800303c21e4c200840d01920d0445c84e50ada0b4425785d10bae176425e854d0ad60fc41c68127028a115c221844d054e0e941d687370f0a0b8c17282d90ce61dec30c883f0e36161c0f58540881b192439e8533031200dc1ac803d0f3219043cb87890c8e1e3c210878d14761e2c00181e10f2612242f08791019a0cc622b83308803192439e8533031200dc1ac803d0f3219043cb87890c8e1e3c210878d14761e2c00181e10f2612242f086d514da077422b85b309ca1e44198c0cb054507860d58ab103c10a8e2f784890bc20d3c28584b107fa1b3c3698819100e19ac39786150c2213c444a830b0abe065c523877a819717bc05280cb152e20d4169830b050a09b43d640cd8f1a1b540cb81ab0f260d3c28584b109e21be435986b507ee0ff41de80cd11d9074615183310c1a0742198c38900120d1c1e683f08547175c26383f107120d1a103c1ab14ca140a0c4c53315421e2c3208797007a1e642998aa10e7a191c3208649007a00dc0c482d302620a8c142820701760022151c26d0f0a0b643c342078f1e1e2421082d3050625440d581a7021a016c018807d03ca06443c887870ef2157c1858330831300dc3c486470f1e1cf420f85ef0c9200f423181890e5a1ccc40386e10c2a18442a687870ce61e1413682ab08c614cc0a58a99057612a424187790746)) (q (ReplayFast.packedGroup 6 0xab62e483508547143c52e42938bbe2962147c51b14b5031e20880c684f3146c42f424980361c6207fc5e501fd08de28a82d68427179450e42078836271a0fbc5df105907ae2f0898e83af0af40eb41e98822243a0f0c2c50ded07461398716838f08cc53a41bb8a1223c20dbc5f308bd00b6127802c8353142c46e41958bc609e20c9c0c5159d06264ab87ac82971d343da41498c0a224a0a0c04f0e2904de0ba81b6820312c41df834f08260ca42788a7907b903fe209834f077e12c42858329099e1b9c37786cd0d66197c1fd836d07ba0294012808501d103260cb80c881a700cc45d81e5043606ea068ca850d5d01160368044819f07d415340cd851e1dda05ec3ab0a1e0d9a05dc02512f902de3c480870f19029e3e180870fb1022e175826d0505019e4fa862a805b06344ae4029897613f446583890a86288200bc2f512a2016a00ac01501a20d7c0538599018a1d9401680170a0e143c28a8aa10f261e440d584bb06f22044040869912cd005e00b879100ce12c42ef8581005213bc0cb80c5014e034400a8765005a0eac210835f093a1884067878b016e0ca45158797019a19143c3814b13221e14136860301720a0c09b82d300b625fc315805d0b8a17dc4ba82350b561c0404586e90a9a2372014c0670b02005c3c880c5014e034400a8765005a0eac210835f093a188437c88050d661b8437f889f0b5615542a785570f2e033c3c5832906e200a4069864514821e1c11a8974817309b40d382f70505019e00b8791018a029c06880150eca00b41fa83ab08421e4c2938379154215ec3c580b700ce1b74381872f0b5616944258235062208fc18c854f0aae25d44d9402d86be16643c68359010e1e4c29381ab0a06140404085d91079005e00a876501a20d7c053852f002e1e341ac8087115e1e4a00bc0a7002a1d9429780d1075610841af859915421e2c01685ed0b8a17bc2fd884b0f2e1e140a580b9017a1e4c2c0808b0b5608bc11c8779031e0b242728345002e0792045c7010e122004370808b09521d4c22b80fe8173052c1d584210a9a18744d28573079e1de411c89990b5a1d4c38480fb0dc228e422a402d802a1d942978aa10f1603441d58421005a212c3cb814b017602e430e861b134a15cc1e78779047226642d687530e161c2434f86e1094e120c22a80fb0f0a0ab412440b9829603441d5842106be029c2cc80bd0f26227c05c86ff09521ca422b846513221d4c3c2860301ff0b2c30f40bd951614bc05e40bb814e00543b2852f151603441af85990a9a02ec3c980bd83561ebc25d88b51022020400440bb8a9a029c00a87650a5e2a843c5802d1096052c3cb80d1075610842c080b9094e12a422b846508c21d4c05d87790472154c2d586ff0e161ca434f897f13220b74185878512ea09b456b40bb831e0b3c52140b98b021b6436f87290cee25fc18885aa805b029c00a876501a20eac2108277093a1664310860f08c619344ef83090aa2156c07f82930f261a242ef85810d42121c423401581a2108401682910a361e1c05d86450f2e17bc05c8141046e1de405e878d1542005408040bd87560d7c2cc862107ea021c1ac8793017a12ec39988cb0d66159c51a8370828302e41488787017619143cb85ef01a2146c1d5842106be050400a878d06b2021c05e89850f25005605382910f0e02ec32287970aba1de42a680b90bd617bc068851b005a0eac2108aa10f16118c0a4832309ba005425d8a368293118c1d5842106e21abc35888010dba07da00ac4e509ba05cc0c984bb00121e4c20185df0029050605c82910f0e02ec32287970bde034428d802d075610842d686ff0e061ca435888c7069a02f43c68aa10203277c3c540bd810e27b43c9857b125502e605380bb0bd60a443c386450f2e17bc068851b005a0eac210835f0f2202dc2aa878b017a2a8422b846908ce116c3c683590ea6178404384890f2627dc4a3857b036213f425785d70bb20504080897d05a60c8c14280b902920fc20a0c51b084208f40e38a71099a05040a2c6ef0dc2290205dc195028a03440168421014e17a405d8a7f0f2202dc2aa878b017a115c234875303521e341e48a9f0312027c04b84c3001106a60a280d1084200b42f480a7032a02ec53f87910aaa02f4234875308ae02dc3c585ef05221e1c28d83ab06be0fd42f0848906b227dc2bd81a90bae0f3428281b303620184004809f07e60c8c00d897d024208dc16641a9828a0344210802d0bd2029c0ca80bb14fe1e442aa80bd08d21d4c22b80b70f1603140c483ed0bb213d404b883c817b17bc1d5866d0912294205dc5ef037a0eac1af849d0b32188429b879306b6177c2c080870f1a246c05d81a90bae135420280bd0906112c42383eb0397118c3c541a98a360eac0d483bd07921e2c23189f90a9a15743bc81c10646071650584e2838327941ec41a98bde127431085dd080a02f413784830896002442384630f160d041f54195828a03441af80a7093a18842e885d30bd206243c9835b010e1e34202844f017906262f780d10a3600b41d58421014e29fc3c880b70aaa1e2c0c4897d0b5a0c8c38083eb100e20320c4c5550bde146c1d5835f038e06241fa866d08ae269c1f541898bde1e341ac85e1091216744fb845708d215ec1f583ed0ea6141400f809713a90516148884a8203) (ReplayFast.packedGroup 6 0x5ec099820b045e091410f83070dfa1e542aa85170f3217bc18f82d3043a097c03a82f10a4a13fc280857b06ae26ac19ec5e10f190bc63c58555000a1e2417888d7071a1bac304870313910c7e1398282829307cc02982c70416001407d838d03a205241b0430783e6014c163820b048a0b5a178c78b0aaa0d243c483a111ae115c37642d78f0e0a9e1458782843f05cc29085b109fd04ce00280fb02660f843cb4203873a0472099c1330f2d0786402872911de26d41a68952834b087c2c9413383e6014c163820b048a1e1c16386030c3e0b1c0f9805304160914301820d030e09cc150821d054e04cc0b98171008e001407d800708fe0e342a58633060e17741ea88c506a90506215896e80a7001407d82c700a6080c0e8410f834a0b5a066c8791251032e10582050a9a05ec266407f8f3217bc4bf8a950e5a08ec37487470f6d011e163827303e6010c21981e10ba60a8403f831f008e226417d8157159d011e021827307ce07cc163843303c2174c150804704060e441538133021e01fc18f864d02b60f74567407f819a07cc13982c7008610cc0f085d3054201fc44c82f105f600ec567407f808610cc00280fb04e60f9c1c881e10ba607cc16382a1008e0a9c099820314e6043c105807f019a050424d833d0c9a0bac43480cb00761cf219ec4750959050603883e4819b0b1c021843303c209cc0f985d30542080c03f8391054e04cc087820b0a9a0cf40b885d714e6001407d804707ce0f8c1d18395071a150c1ba837f0a0a141c1f2814107d20b4c4b2888f019a0bc456740cd819a0fc43f387f70fbe1fcc244858100cd03363d580cd0ea10fc63c6878f0bde225439886770f26227c3ca43e590d22b0434a847515762b3a1bac37509fe0d72087c43310c6087408743e387060dec292835c867b0b1c021843303c2175c13981f30ba60a8410182a702660e44102822310c6043e02d806f00ea21c4292835d06f601fe1f283e30241010e0f982c704e6010c218833d0bae174c15082a7040604cc03f81871252093c111805a80ff0b1c00280fb03e609cc0218431067a174c15082030316011c2eb8475072218f4087807e8317062c0b3820c821f09cc0f982a1054e04cc24d810f10c60874256807500b5043e0f98273041608140b8822480ff10c41f8404387220f9c13981f3000a03ec1638043013610dc19e85d70ba60a8415382030266011c03f810f041608140b3817107d22594201889902ae039a206c79504761d92201c437044a0fc629b85ea87d31bf4175864c821f04cc431821d00b601bc076407f840607cc16389290e56093c44c8360808f09cc0f982c705420a9c0998203000a03ec12383ac80870b1c00280fb008607443318273072207cc14f807f0ba603dc023810e83430eac3e5410f850a2b3a023c8f70e0e043c19040438086080c43181a10266091c0f9824507ce0b1c02386fd0c990ece2f7889487230f2421181e0834307cc00280fb058e0474174847b0719059e2b38390808f07cc0218245159d010e101827303e6001407d82c700860684023820b040a0eb426c817102e614dc1f4838d08f60e640b3839500b2015c03b80610766089417d8ace876709cc2e9860703c20fc41838423133a0a1a0b3c8691132089414e811d025a059a112c5dd044a0eca200c3590a090fa630485430bba0ece28283c906b1080e0f9800501f60b1c1398053009e0e344348899098a0ba430481330d2a0c1c111822b0406152a0d0c1f3000a03ec1638273030e24a44b18053071a1314174822307d1010e0f9800501f60b1c1d981871252258c0298043071a068417483e98266016a1d9c3e703e6001407d82c707661bf438282eb05ee016c02783ad0c990f9e00280fb058e180c23e861f07c315dc2b4838c87bb07cc1638273000e1c1441e82f702e2258c02d43b3800a011c0f983b3159e0b1c18f8869009e01dc105839507710ece0f9800501f60b1c324863b075a014c1c684c505d218242b181330a9608ac18343ad841615bc35c43918aea0e321bcc7dd0aaa1f620f0c00501f609cc19e81e1071a131430485dc86db1e544bf879286c308741b0436986d20db43f485110fd50db628685170fe10da63b887750a121dca1b0c245060d0cf60f9800501f60b1c139836106d2062c25f822306da0cf41c6856705d20834099880a86db12fc0c583eb09c611ec2b3838c86d30d840f9800501f60b1c12e836907d611ec08982e907190da60f982c704e600141a38399072e0e6c475820b02e6218c08e829d0bb90d860f9800501f60b1c33181d1053e27fc23d805301ee026c1f5839911d6082c0c388f70f0e0d561a8876486a70d4c28b851b0f850d4e3f585190f8d0d46148873c83c30cd423d83ea835f05c40ba81af12c607821a2c42f087e0d62015c02b122103ee16380fb0c161c3c44b423d847a08cc4ba425385e2094a198c58113350cae19482788633157c19481fc85d3182437142e58a8a2552171c46b077e104c48142dd8a6221c216bc2730986061c49342cd81820fb2162c0fb0e25048e2088122851f08f41474279830209e2124c33f049108de20d8236843314544f0412988c617bc30a871b0e5227b420886cd077e178424483f70e421b141ec87250dc20d8444a82190c5a04a425184a100c6195c35483530722196435f85810765)))) (q (q (q (ReplayFast.packedGroup 6 0xcf43cc408381f2020a1cec0b5084a289400443978aee083a122c1ab048a298a1cac1ab05110e461a086b6871306ac554437583562aa40f1436b872e12021b0c025010a038a1aac16102a6016a1a5c55513dd0d2605780e8867f055c02d43318b7e16f4265886707bd0c7e23e8a92860f15cc27142f181320022177c93b12810bb60d18882809b0644026802285d710bc52942e985d2104420d87c085d31f3420b87be84bf00bc076403b8076097a159c03b00b5097e0ab80ec84a727c430942478476286a122c03303560a24143806b14de218c071423780662ad40748863003a076a119c0b5123608b62f5822b8a4e14d41ad42298a02140c2ec8287050602b411584f8844702d455083c90212289427b89fb1189083610685df0bc21f6a10fc7510bbe1d2a035c1ab00d627ea105c47b041508761368890841b08343fa42198976063c270420d8bca1f82105c09f067e0fca101c3eb003e0fb20ffc803099501c6038807503c507ce3b98a8b0fd10746301861e839709b414341c38a661fc20dcc527106d06be0d4885d0b49068633d89a883170d3c05e41738756143c2318a8082bf10bc545415d847215744f94149869e0fda0a0c5990c9904760cd8960821f0ca42aa83d9114a184207dc329077e12241a781c307ed033615d8228814f02b414340a1829a196a03fc4630dda06a2039c7e9014e1f8a037c439084e0d62020c053021e1d940298041023a1e1a029c133058e07cc0ae86fd00a6052438281730342001407d818b019a06bc0f982c7000a03ec029818b02ba1bf438280cd029205cc0d080470712163c0af807f05a6198c2e88273000e05ec106814106960e741ca806f00e604840508935016a03642f583e30a6d06be11783690f2a1e443c987990aaa0cc444541a1858e07cc029814902ba1c140b9807f05a609cc1028171050505ce123856f041501fe163805303e6057438280cd0dfa05241c48133000a03ec0c5858f02be05cc03f87950aaa1e420b9c2c702f61e54102822f034101fe1b4876500fe05cc3ca415f85d6057a03fc7b900fe1eea0aec149071204cc163800501f607cc029818b04e605741228253041608142a6856f02f6163c0af82d3035e1e9c0dc87a2835f1e443ca87930f32160444585e70bde25c4373415f83e60b1c0298245040a05c439d415d82920b1c0f9805305ae05740af886302f2061c066820d01ee080a0bcc2d70ec9057e494876482bb0b5c16381f300a60a7c07b817882930b1c00280fb03e6014c1c681d1098a0ba430480f702be082c2a58245048e08740d7814902ba16520a4c15f03e60b1c00280fb071a0ba407b80cb029106be0f982c7000a03ec1c682e901ee014c0bcc0cd0ec9057e163805303e6001407d838d05d203dc06681d105a604cc0c5827302be05e40e587710ece09141298041040a1ddc3b9817b035d072e02981f302be072c163817b040a09143c341cb82be1e1c0bc800501f60b1c02981f303a20b4c0998047031609cc129804105d61e440dc878b0f261e64325819b13161e3a0dcc7a50f5606be3a385ef15221b9a0bcc00501f60e342b1879482bf001407d838d0ac61e5400280fb071a0b1c02981f305d203dc06687650266001407d838d058e014c0f982e901ee03340e882d3098a062c139823b023a057c0bc822303721bf40d0c7930f222a743cc4173861201fc3c9415f858e014c0f9800501f60e3417480f7019a062c2b1811d06d204cc184854d03a20b4c0bd879300fe057637e82d6828308140bc821b04bd047615380cb858e07cc38280cb048e09cc26181b102f20104087800501f6014c0c587910f2a05cc3b240cb83e60b1c0998047000a03ec029818b075a07cc163820b04e6130c0d8817902f6043c3c8879505e21d92030c1b10505010632582c703e609cc1298133008217bc3cc4041800a07cc1638053048a03ec1d687950082011c002800703e60b1c0298245040a03ec099860f00c20484050871f010a04741398253021e0bbc24b818b02f6082c2a681af098605041ca832105a621a415984ff053a01dc4bb8507019617741de878b0f1e118c30887210d8a1bac48484b308361f0a0a0c041008e001400381f3058e014c12280fb0266183c030812101421c7c1398253021e0eb41778497041615340d784c303160e340e885390a860b4c43480cb00ee25dc1dc40cb80ba0214012803b01ae13fc2828507069a032c0a087710ed61dbc3b48463046d05063c781410e5a1abc0ae859f0f12231c1b5841b103e1f3c3ce83270bc608f4314415d8e0216b41d5878881971e3c0a087010b4e16941d483ab019608cc3b44141900e072c30840cb8e021cb42d281a112ea18aa030c39f09010106163800501f607cc122810f00a60eb40c5804704160d2c0d7827304a604cc0af815900c20574560804105da08b433181d10af617b41c7879503fe1e3c0658777002a1ce2065c20502f6082c2a681410e921d443a1851708c620bc308871b0e421ca437584b3019608f42de862482831e443c5821902821e220ffc7a10e7905ce0298047026605ec0b98187058e001407d81f3043e07fc1d682d705e3153430781f3058e09cc37e808b05e2145c3c3878b081a1e2446b86eb0e060a442d3873d0af6231420042f18116149448b421f808e0b1c00280fb03e6014c0c5818702e6) (ReplayFast.packedGroup 6 0xeca08bc6c70b8607fa086c4bb036a1404002817112d102e60288121022e008c226836a81070f44041407f84ba00841f7404f81fe1fba003c7990f0e0a340038a89009e1e3a03bc53310fd013e003828d0f2601fc3c58077004a00cc01c803f06b61e2423f841b009e0c3a03fc83714e60434299804280ef001c146823310d61e2c3c6841115161e443c9878900860c3c07f853302ee05ec058844080e7007c42c404f851a001c0278a8b0396029405680b100b602e43c282d900fe17ac039850700ee1f6c3e687c10fba0ca41d5899112f20dc203fc0b90f0a17ec0d38a8b0c8214cc12581dd00fe0f740c3800880ff1f6c3ec87cd0f8200243ef818700fe157c3bf41cb90de0ee407382670ce901de24489a307be1ccc3e886b500ed039629980e480ef18b403b417781d221bc1dc410d816a11841e4886f012a0e7207dc51f0d3221ea027c4610126013a072c10d03c501de1fe834f0f7d013e05a846110de0bc2021c0b70f25001e003878e8077104441340078f0e0a34003883700761934290852905ba16dc2da876506b6042441b85070f261e5c3c687910f1212c42f78489082e28641a780cd0b0e16243bc83e90ea6026c02183e108e60e9439984570d6a0fb41de83f68087026c1d6804301ca002434a807700a2013a072c5d30c120b3203bc695005e0022027c15700ed00ee3b2828d000e013c32088370a0e00ec2738a7f0f1a277420687950f22122420b83ab01f611cc39987310dc219dc52085ad028e15342ac875301ca1de207dc6410f2a139c41b89dd0756013c3c6841714fe1e44283860301f61d4c0a38a410dbe19dc12385ad0af615342ac8779059207442378479071a130420040fb859609b430188370a4a190404d847d063e228c1f6888d03a20fc41e58399044a09fc172838c8077190441b87930f1a10343ca80b7091214b43c8803b0f0a11cc2fd82d90e6a07dc34f854d0ab21de4072875308a6209201dc8370c821e4c05b852d0f221e542c0840d0f1a141c136860300761d4c0a380fb02ee1a5c37f831b0b4e0b4c2ac840305921de20bbc581100a1ca456388cd115903ee3208793016e00ec3a9860304da20dc29687910f2a1604206878d0a0e0aac15c84030ef20b4c17b82f9115a0acc398866b0cee2b1c2d385ab032e15341d182870c3e0f8c05688bd0672225c004403b84da180c04d82cb114600ec20182f700b5039604d837280bf1d743af80870ea9013e05a83c904460394512809502ee072a003c28d009e001c526864c809f1d9414685eb000e244c1468007009e193417485290f261e2c3c8878901f61e32027c5eb08fe244c1ad40078eca0a342f585070c82001c2738a7f0a4a1e2c4ee840d0f2a1e44194841b06560eac3bc82610f1a12241df82070d86279c23284590ea60b3c027878508e60b64396873310561ba435986e10a760dc402f84a684c3141c05a847f069a2abc1b382870d5a1ca420e405f80be0e82003c6410bd61e4c3c58795000e1e3405b83bf0a5a1e44258812304c209b43c284730bf626f2003c6410f2a1e4c2f5800708fe1e141a6835b132214b439887910cd623ba23fc0b5123511ce3c289a30f19118605a891b08be03a4230835a88330abc3c241cb816a0f244fd8a4f050905de13680b50792072c00481771041001e13680b5123610640e5828506b6001c00281ad05f2016c15988b088c300d44fd43f184da03a407383f100da016a22fc0b501d2039c036867486e711f4167889b0c3d039605a883107920d6c20383ed07de112c1b98497025e039220ec5db04da101c3c2848308390c3e3c687890f161d4c244830e88ab021c3e940b7816e1e52229c2af0ea5110e019800880e701cc3f54441821a079219fc03902ae038a0a7c14f067d10864438288883b17ec4dc430f869e051c23286d107cd0a363c3878f051a103c3cc8793085e10fc21b878d0f1202dc3c58489077e0d3c3ca83f70d9a206436c872f0c821e5c0948463061d106613681cb132e0a121d2c5ef0912252c41a89250e4a050c0a686e1107e0e94250440384da0a841418137844204da200c1f50a950c3e491830f094502ae33880aa87e30bdc144822105410fae07c894500b50fa60a382bd11650f9e2448a3287cb1e5c15d877887c3255c3cb43df8912265440d862c83bf077c26943dd8912268c3968733100e1ad431687d50efa250c3e7428d84520a320d2c5010a0613040d2422983560d142938228851b103c217843f068a10dc146878f0f0e1e643c6878b0ea612241df814708ca128c36c86e50d9a1ca434f862d134602943c2826d050a0b4c1d9879707ba1904155840d06350a3621b8345087e0a34155878f0f321d943c687890f1604a43cb82cf0c821de43ca802906561e42146c7990f1e10dc1a2843f081e1e1c3c687890f1612241df83dd0252118c4ab829d04da0ecc169830f050a128c052828c87bb1e2c3c48765081e1e5c320840d0f2a00a41d5851b0f220ca419586c30ef2115c46d854d0ad216b438086e90bd2132c25788ca87ab0ca4542429d877e1cb439988010d6a2952014c51d005103de07b826d0d2a016c14e81b305050e860a1883e809f180c13680410d2a0ee402781571242045c239847f01f20f541d0838c8773024c17842c587960b121d6c26d015a22721d0c5ff144d0e7e1488764867b)) (q (ReplayFast.packedGroup 6 0x884460401985b21e1413682d3050a02c40568283087a0c2c188862107ae020c00c80a3017209b414280d5016202b405a828300c2002200cc0d5087a183c04c80191182088402d87650c8e2a2c0488127049e083c49b83b50af1020e136828501aa02c405680b5050610f431083d7037a035c00480a300c301840ba81ad08060a7c02d86090c16044c04140d784da0a1406b8085016202b405a8283087a026400c801f118203d4093809187161824081407585b21e1413682d3050a02c405680b5014a0a0c033843d062201d403ec0770eca065c1368067087a034c3c680ed02aa06cc3c9807d0f22191c2f587950a0e14b403cc58100f21e2203ecadd018501d616982d90f0a09b41418197050a02c405680b500ce10f42f7860f06160c441eb8309010a035406b809105a2028c00c801f01ea1d943238941151606ac43c807d157a24dc28383a300ea04440f981c314c21f12088c5ef02221f0c56e87c682230b8c080875a80eb0de403a40f58bde1e343a982e30f12191c1f18795076e016c10d81f1036608243c9854d0a22165a069c19700ce1e3407a8009036206b43c982b301a61e2207ac197006a00bc3c4805b03661e4c069c51300f21604061c6470f2902460ad82d90f0a09b41698285016202b405a8283087a188404c8111022a024205cc13100110246136800902ea06b4154805b0c12182c041c38d09360ed4256407988260d3c4978a1109e501de4a0803902c603b203ac7dd130e1f6a038c55d130d019e3c783090c42001c032c73d002a0a4402fc79500061d92021c67f048100ee29381ab03b9001e00387988017001400540218b0220143948a3e800f001c3c7400b8a5e034a003c00b0396001c3268533106d00360108aa0800f002c0e58007086e06e4320822d001a00ec021405580be1d6201dc437007e14d44868381066a00ea006c22d0792297c40b8831151604e424b838708de02fa005c78b0f0e072c00682ab001601543cb8129157d015600682ab0016015416d80650f2e04a43c64065839610bc3cb85ef08c6252c38d87290bd6149c299836c80ab001c3d4879b0252106c3cf842f00e90086299864c801b1e1c0068411083602840e5400d8016001c0e5806704860b6c0de87970bde118c0068147057a0fa435e8487091a1c6c39387210e4a1ca434f86e11516189c18d84a9045e019410a83a30b3e1e54299802103f20152010c071007e2af41c1802110b501c623186c50bde1de43c4879105ce234c194855f0112023c038817f0ca100360e5800b0f2e118c2f7800700ce090c16d800d0f1a12241df817707662a5c396813d10021e24484803f14ed00360e58753000e002c033800d00f200fc29a864d04a201dc444818d0186002203cc0070396002c0338a8b0ea600343c8879708c617bc12182db01061e243c289570652098c4a581d5036e1c6c39081f70db61cb434686c5091a189c4548299042e14fc3c4837713420b9c03c80f481072a2c3cb808300821e243c88009006602640c680b900ee04f4544879505461e4a006c1cb14be1de4545879708c603141f2894b0e42118c36287890f220ca4468855f07b201c41e1800d02fe0242061c093069101d600381cb08c6252c39086c515161e8c3cd832907b20ef403a848303ed01d6116840480e31bac36284d107b1019e21f842f081e1e0c16d87970f1a05dc3c4400b8f16002c3c3403b8776016403a87f900e1002e0e580c304860b6c0e5803b00ce090c16d81cb02d22a24005835d0ea6190416581450f1a1e1401f8535121a0f7c1c080a507260eec0ab80ea8017072c121806702d22a24003875300161e4a0b4c42f087e0d140a2c7530f1a1e240ff82cb08e61ccc39886b50cee0f9c1a78793036a19043c88795026714542ac83ab12d5019e0e580670187104420d80a18f1a297c3c4406784860b6c0e580670077051c23280a10c822a243ca879301861e3445688450075030e3ca8a5f15161e243c888e306521b6436d8729100224c41b640a188ca0414217843f068a0c3c3c687890f260efc01d81b50db60f543c8406784860b6c0e5800700ce190454487930ea61e54005835d0f1a010c24488ad007e14d4486873307021ad41c983bb0c5a055c517400b8c821e542c08a5f041617ac54587890a0e1e441d581af065212c42ac854f0aae1de406180a10f0a00242fd8263132205a439687330dd2273c33286b3099e0f041b88385001616ba061c20b0c1e04cc00480a1831a030a033c2db085e10fc1a2878d0f12019c2f688950e661ad41f3834f0f26149c2fe40678f1a0efc24487890c821e5402183ab0a4e06d43c882070652145436189e708ae116430f854d00ce15ec2bf84fd070a12bc05081450995090e003878284170f4405785eb04561022061c2cf151600cc04c805102a203b4074802302ae030c02d8a5f04860e5c1a14047808e0b1c2ed85d307960f3400482a1041607d41c640d18a2a0ca40688366846729c42fc8626844b106c47141ff859e1de2086c3590219033e13a80f9019e0e320fbc5ef03ee0c2c18941f78bde248c54b872d062e275a02ac06500aa28f434082408077122401d41d190b200841bf40838126020a050c1430141006e00d83468397001c0bc410d8a3a04320dac6410051020e13a80af01050246000866f012105de2448463053a) (ReplayFast.packedGroup 6 0x30c066406385220062030c019018a01340664053873e0062026c6470f16018c3ca4021868202741f94001800202aa00cc62106121cf40b5805315161cf400c8053061218840308007004204043c940218c420c24030800700ee18841848061000e1d9406185ef09ce18841848061000e05ac2cc858104760a2c288878300e20d6c3c481090f1a0d3c02680d309e613b40cb85c9096e019c3bc80f513e6156c08c836d00421ccc34b86ff0e361ad418d85ab129604f41d78457091e20541ff80a5050e2ad4524411985a60b64141826d0f09034e2c085ef100a1bd437f872f0b4e16ac4da85510ab60ebc24740538e7a014c00c401b8036046203ac09d0011014e3c8862106120184003805300ed018631085df0bc60cf43c981290f05014e3078075037a191c06987950bbe0184029895680eb0c2403a817881eb255c15e875302b6026c23a80ce80eb183c31083090c8e20dc20687950a0e01d43c989dd02520cf43c6817103120f9415e875302b6026c23a80f482e315542f78a170c262404556857f0c461c6c1d383af05a60b6436682df0f0a0f141368285014a0ffc1b183f880eb2b7403a826d0311006600c878a82d710bc21e833d000d000e31083090006193203cc47b08e201e20b4c03f006609720aec5df00c105562868570803300642ef80630c421cf43ca833d0f2610bc52641358fbe02d43a740cd80ca1e3a031c0cd00c60054092c6430f1d033603180c50b32188418480190bbe178c3c18793019a1d94037864c819b0a44031c0190bc6177c31080630e7a033432185bf0f061e4c19e878f130602d42178789123617ac53f841b07560d3427b879101a22314195845708ca176c4fd87790ea6101c04c8051059e04d408f4113855e11940a3831b10720892031c0190bbe188439e80630199040e1148a88819b1d943c988d50679018e39e81130032178c2ef85bd0b7617042cc8621061208ec0aa87850f2e1e4c1f0815d0f22155428b8103019a285c480871b0e4e1c842bf85850d1a1a7c375829911520c6c0be812503de018c33e415d820219320aac23b0b7e16ec3cb87830f260cf413688cf016a10bc17c82f7157229fc22f8791010a0ee42aa85170ea60af4235890312020cc41d1832306ca1e241ab82b306f5044e00c82d90f0a0b4c2f185e10bbe18840aa815d0f0609b4467828302261db20aec73f043e0df439c415580320b643c282d306121cf416b85e104da233c3c6400b8322002a0a4c45b124901be323806e819f0b1c06740218bbe00820a2c2c707d504fe28f8244809b1444149403180620132094c42f044504762ef811c80fb179403e40818bca0202093c435144504862f2833a80f30b1c03c41158a3e086200dc39b0035044e0d587da81a71cf4069879282230b6c186878304da2b72041c41310ad014e0de84e700c20aac15e83e50e7a1d4c21e805302b60ee407680cf0066020c00440618b0215542f7853d135a01d438d823f046a201439489610c4e05ac16d8060820715544ab861281ef25fc41181ba81eb0b1c07b40cf8082048408d805101f20022041c46d08ee01e60678609071901c621c885280cf0aec0ae40618342067a00cc06700ee0c2400c80c505221d94001819300ce18840378019018a0a443b280370f120c24001879503261e4c28780610bb209bc136827112ae00244c380710a9a15540c688290f21018618480190f2617bc06282910eca00dc3c4841f00061e540c9806700f21e4454584270f1a0d3c030819705060a1c16980a506da206c49740618f120d3c287806111ca295a03cc50900f10066033808300322b0c21e8a8901e902e60ca87848033019c32387950f26006407a810300ce10f454580670f2202e403b410381062b0a07ac08301af0c240bc40cb807203b2041c0830e7a019c06580d3887a2a22065c0670c861e5c3c980670e7a020c07a864700321e4405c879481071cf400c80830196019c4c0878881971d941af8067087a191c08086430f2e17bc1a987910f2a1034194855501ae26ac3bc858501961e3405a8ab901a6117c07385db09562462069c3290bde02141dc875301220af438d87270e422984394869f0d8a0e9c1d7831b114204fc11940cb865217bc1df84130196034c0ad87528197104c19485ef077e034c3a98795081a043c55684570556255c06583b901ef248407b811a81071e4c033873d087a190c3cb80190106040c2f5852d0f11040e3c880b90185020e033873d087a17ac283864706be0d6c31083090c860f5c04180b5129e236425584930bb60f440738ab5118a0a1400480a3044e0c1402083e500e1020e00c87650bde1e343ca83bf08260d3c2c08083051e0a4c0f5855b0aa2123a080c43d14fd03d621e8a8a81af250c2af818103bd034e23589d1012102e628485550105024615e8812810717bc4c38315152902061df8413029101e656e8555062a261a037c1ab0a4e2a24213806f14ce0694040806b1079006600c807880fb142c080407980ce01de321879680330b6c00c878280eb160454d401980321cf2038c7930ef201c43ca40618f2601e43ca401985b21e1413682d30622019c21e8019050a0a0c05280b5015a02c40b88009003a01f200cc2d305b2019c3c2843d04da0a1414180a5016a02b40588075003201dc03080ed01a61d92030c15502b6))) (q (q (ReplayFast.packedGroup 6 0x9ec33a404f8f1a10bc52f80b5119e06e42ed811711b100ee3a983b9067d00de28484b10aaa17d41a584ca802f00dc3c48017007600fc0a0853514e6215421f815b03a100de01b80b510ca032c1aa8074806f015405680170d32015401b8649007618fc0dd817f086e103c052801702f61e340368095069e24bc14a83d2806f0154058835f002e05ec01d804f006e05940f5835501aa069c54580e500fe18fc32280870f9a1f743ec809f0fbd021e03680ff012901b63f780870fd5013e00b81d90bd500de0958649002e03b400e808500aa02c443080ad02f600ec0628a8b0c7e028c0e7808b0f0a01b404d86450772061c40780370fc2013c3eb40378f22036c01b84890fb901b631f87851516005c0bd803b0c8a033c3c887e501b601b43fd40db810e26b43ef40a3911220dc1dc80a2806f1e4406d89ad0fba00dc3e940db826a00dc3ea405590ca0d5406580eb081e032c21b805502fd032e00b81cd00720bd4144405590ca0d5407186490c7e00ec02a87cd012b11543eb405590de1e6401d835f0772015423281bb010a1e341a784891429015602a876280eb10bc075406b807e077407540178c7e1e64095864501b6037c0cb81a3034e032c0358355002e043c01d830900ea1ecc54580870fda1f240918a730fa901d601d80db01be065c0d181a7019601ac1aa8017021e17942f78095010a0c2403a87b108220efc0a581250d81025606d80df032e068c0d380cb00d60d5400b810f091200ec2cc8087136a1cc4545866b012a00fc55e8aa710c1043e01d8309077218fc322874102562a2c3ac87e10fbe1f642348876802f02d40f7801681970d5406588b701cd037e55481db00720bd4035894081b7036c17a831d0072043a06dc0db0162037c430810f8bd2079206dc06b050902563e387c310fa1f2a035c06b012a076c0f280db04fa17a4075401f803e27ea04ac86102a601ac05880e3010a2a9c55481d30bb227ec04e8099003e13842078aa9032e093412c826d00761e543c287910ef21e2c3a98509021e2122035c27104de110a01dc1c30076070c04a803903b201ac0d0409582ee06da049c607058e024c12d889905fa0bfc0ab814480eb025403a40a9878e02a41fc41f9846a084a068c3bf069e034200bc2f5127e005a0d4c09f0aaa05fc0d4413f869e1c6c39086cd0d621b14497836f03f202941b040fb827e02b407d41fd8c0e1a520fcc3bf08260f6a05fc3c9017d033628880cc81f304b407c405988e20b12003c059000d07de24e864c83eb127424b41f3893a12620b1c1630f1d05960b2878e83cf10a43c741dd88761e3a0bfc43d0f1d05be31e878e82c310e43c7412b8c961e3a014c029068a069206dc355034e036c43240f9825624d203cc0f900f1029e13880a6821f12c42af82b50bea11ac0b081fd0632241430b810f0de60cbc39382ad03ce05fc0b74161900e200415f846b03b9032e0b080ca801b10bc00682ea833b143c1a7819c80a709b402941f193b617aa0d4c1b304ae06a20f7c03901d507ae2ed835502c20bcc4a041e3869e179449782950351052e3d989090295077e0ae818109c107764838616821f171c2e68904813f118c28a83290aaa043c2e285c9013d0756273899e8027004c3c9410382061e4a01dc03b0f25015627380548017139c00541cb89ce100a07dc0fb0f2504360868792805300a43c941c387121e4a035c06b0f2506ee273820c83730e543c94115822a1e4a0dbc3750f2504fe09f8792825304a43c941b583721e4a09bc4e7026d06ce54487928363139c1b441af92d21e4a008c0110f2506ae4408792834b29fc3c941a193fa1e4a0cfc9930f2506660d88792832716343c9418d89ce14da0c0c51d0f2505de293879282eb14143c9417189fa1e4a0aec4bb0f25056e273835c822f139c1ad410f8652106c231810f022e0f620a8c2c30641050601f80b5023221941aa412589121b3439483f911ca0eca08fc46310e501960a380648237063c1834119885a24e203cc079023504460198ac882030f2421283ec81fb15744b640f7887e00fc0a8406f900e1ba40c0806e81eb155428a84ca815f0f44057840881a72ad455b407b81aa01ec50140cf8f2e0adc3a940678af6257c2288066819b160c0cc84f2818702d410e40ab940a185a04fc8f50c2101362be804c812f14bc4a6408380061e62040c423145901de402872910fa23bc4bf89b5032e0d34169848301f901c621b8a7304b901be2af88c280db17d4046400782c60d5400340678c6e18f424a4051858e0144011824903ea0812032c46911c5018e431806d03c5014e17d8282807b0ec42544019818a006201bc0831426020200cc03d073d000e0018019018a00dc02940618ea60b1c3bc400d94fe0d6a001c003003203140328124800700640068002809b12dc276400d809a10c40068a8b00a5017e40b878c809b013400c800380a60314001400d8f2e1e4403080190c420c2402f82ab05620af43c2806300de1d941f2875300ce0032037c0c500de2b0a033c041086211d403383cd008e002404f818d00a2033c08f8863053501be06280cd0eca1e343c485ef0c42030c0378793022203da033c4751076080c04b800880bf017c00c83090325017e0318019018a019c038805f0c420c240a04071818a18843c9806f0ec9019e00c80c502ba) (ReplayFast.packedGroup 6 0x1e24435876506a200b43c380030f3200e400882fb0c0e09b425886390f2e05bc3c4886b0eca18ec3ca8511081a030c029821d039604dc058871100620e8c019832300ce042a018c2ab0aaa16b447f870108d201bc0304011805a1e1c00187990c721e5c3c4863b0f2a15540b7803910d61d94288840d0f0a06242fa8291006e094c479808d1202055439e83230b061c9c0c183a307520ec434f8661002200cc169830106060c6c159813d02320f8a008c039005a1e1c00187990c721e5c0b7878910d618ec20685db04e209bc0048035024e00c41f1878b0636004423180850132012c3a940338f12233c141828507c602b40588035006500e63c4802d10d605e2019c009035a0aca018c13d028e03b41dc8752805b19243c481f10f2a18fc3cc85810612212c2f7812b005a1e0c3c480310f2a1e243c680a1136e1d940d88791033612c42aa811d10ee1bcc22b84630dd21e2c2658323010100c64f687310cd617ac29a852d0eca04743c8402d8f2a1e242f589dd0a6a14b43b287910c8a1e5c2aa85070c7e04ac3cc85ef0b0200b43c68a0f13da1cb439886e90cd61d1c0df887c805b17bc258855500ee1b9c38d84cb0c220c8c22b8463145a1e2a011c2a50665007e073804501d100760a6803c802f064c31b4013897e09cc2ee4011885a23a2007c6831002201c37081951212185408382c0800f186447f871b047e201411a804d107d00160028299088e112405540058d1e1a342e7871b088a185a000c0030f3205bc000801d036a10dc547883714e6000c2f289150f22141c3c487990f2a12c420b834f075618e40fc87970aaa2a340eb81ed06460c9c3a9857d01360fcc1f784570bb60ef432e82ef00ba29ea000c001016202943c580030f32004c01980170f22001413f893b01ca01743ca800f0f1210fc29a8a6f00c603b2002c017002600cc0018799000202c40528007117e00440bb8a6f0009001e3c8801d0f1610442f2886d0f120d3c49780070da61e5433580c901c9005e00980330f16000c3cc801d0822000405288bb1516215407d819704fe18e431d80dd01b21e242f287970f2a00141d58463033a1d4c09f80908027000c3cc8001015a002413782ef0072004c29782ec802700040568009034602c43c580030f3209bc177803901ca1e5402e801d014a04c41fa8791001e1e2421f853510b218cc0ad8012801f0eac00e8411077e0ca408181e3096224742a7855703f229ea002c0010f1602c40568131001200cc00280dd029e069c00188bb01ca21ac0078798800b1e2c00080b1006603b40028033002e22ec072843f02d6003e3c887950f12001e04f8072800b00cc076878b000202c40528197034e22fc02d801d0bca104400b843f02d61e241a7892f0da619a433581210f2200c431d8323017a1e52000c00105020a240d380050ea6053c1dc802c800b007400081b90bca0fd40ad8281001e1e2c1df841108ca00ec01c801f005a001c0028069043a0a143c28271001201ac31d80750f121e5401183ab0322021a01dc03b003f02140078105003a00040dc83f502b60a240cb8281050a1764138801f001224f4019806b0f161e2447d807d0f2100ee0008421001e1e2c232801d08220efc0dc8289034e0a040168005025e020c10e82ef0f0a17642ea82710c6e002401980e901ee020c3c587890c7217a431d80750f2e1e540ea81a909ba1e42016c28101c600cc016400f80020a04007802d801209c414240078072001c071400f806600fa002c01d0372179420c821d01f2001c2104001800200140d181a7002e003c3a9803b029e0ee449d816b01cd003e082802c8003001445f81a305a600740de8083043a24ec3c2805d0076051c027878b077e104423280010b96170c25c84b7001e0f6436086cb0d8a1a3434f86610dba015414b831b08ba12a407780f10422195c4b980430ca6023c024400f8b8612e425b800f0f2e12c43c884af0646046c3bc83f502b601b4192890d0f1101b625b814700da1a74348831b00aa08c407980ef107d01b62328411077e197c37083db08ba023c044890a801f119420883bf028e047c03681e907d21c940078089090a1b844e287fe800300140d18083127600ec027878b08ca007420883bf007208743c288bf0bca0fd40ad80c504ee01ac3c4834f0c721e5c2fa811f00da1c340f483e90e36003c13486cd125e09ac2458000810f03443c840758f160c8c03680738c721e5a036c9d1023d01ae21f890d10aa14d403980e8809f00140d18083127600e40278009007f027401f40558b96170c14c404f810624ec01c8850807f10dc0744005800a21bc0538008805b114c3c2821d0105001611b8033000a0b4c01f821d12760c0c3c2802d00761de40728437087e1e543c587890472044a01fc237002e05aa00ec78d085e1e3405a886f003a00fc0578008807f1e3403588c5117e21ac08b401d8f1a01ac01f845f01c2013c431801d03ca0154115894e80ab013c01f878d025a015403688d9079e0bac0fa406d809e00fc431878d00d6117c070801d04560792035c04f0f1a02d413d823713f500fe027878d016a03ac55a803f007227ec46281a7117e01d402d4055809e1e3405a81e700aa27ec46281a7117e01b433a805b00d601d609d8117129d01b601c816301d501563c681e7009e02d455a823702c6)) (q (ReplayFast.packedGroup 6 0x1f92000c16f00321cf4016835f0c7e00042078417000a1e34545800d02f1000631f878700321cf431d80010f1610dc0028007151600743c6801b081a002a00dc007003a1e342f280190e7a00b41a780010f1610dc0028a8b0c761e54287816f075618e43cb835f08ae11a4010875301360fcc1f68323077a0d9c35686cd07f6029400f400b8bca006439e802d069e1e2c21b800515161d9431d87950a1e13240b783ab0c721e5c00586690cd619dc0c5836f009a24b4013855b0036008c1e2865c803b006439e80010f1610dc0028a8b0eca00b41af8007022e18fc3c38109054d006e00c873d086e00145458765005a0d7c08b816f0c7e1e1c31d87950906009402f400b80321cf421b800515161d94016835f022e18ec3ca850f02de0eac31c87970c7e1e1c39186df00ca12844718753090604f440b878d069e009400c873d013610dc002863b0f2a00b40b783ab0c721e5c31f8787071e156c49686190e060aac1f283e10d6201e402c8367071a059c19184bd0389001e00c873d00021e2c21b81a50009000631d879500321cf4016816f075618e43cb835f0c7e1e1c04f84630f22001c000877907ca08e42ae88ff0c32146c28787230eca19dc0af85a906b215ec00d40078c721e5c31d879502de006439e802d013e1e441af863f077e001a000c6390f2e18ec3ca816f00321cf4016809f0f220d7c31f8001000f1e34006815f02f1000600c873d005a007419283230c721e5c31d879502de027c3c88463075618fc3c383f5005e143c1a785e50cba122c24280250eca0004297818f012e002c270854d097e075c00380090ea6024c4ab4025890a122c2f2834f0a1e0eac0128247038e15f453d8377141a00aa012c50f0dfe1c0c40286b1009a0092017c6390f2e18ec3ca816f00321cf4016809f0f22118c1eb83ab06be18fc3c38181022a04340ef81ab0eca10340fd854d0402146c47f86fd07c1007631c87970c761e540b780190e7a00b404f879108c60f5c1d5835f07b21b1c3348677003a1d940af852f031e1e341ac818b0036067c0d7857b0a9a044411785a8803b05bc31f87870c761e5400c873d005a18e43cb846307b21b1436e88e30286007436386770cd21b0404f8791075608ec28d8247125a07041b3857b0aa2156c013834d0036071c27484eb069e20fc333878d0be60bac12a82650f0500b63c4843f0021009635080cd0056199a00cc63f0031006e0ae818102e1006600c8786802f005c00d4015802a1e6200bc0050e7a005c3c3863f0f3200f400a8794802f00e401e860f061200640fb40058f2200441af80050bd600e401e85070f2a155400d809f07561e2c016863f0f0e00043b2818d081a04a4496878d0e021c2420b86e90dc2075c3a9809b005e120c00b832304f225f407a8779004a170c0768a6102ae07f44ab40178dae0fcc22b80c111fe005c17d8956805f0eac25084a708ae04f41f980ed064602ea016c011007200f43ca801b013e1e2c1d585550c1e17ac283835f0f3207dc2f7803102521e341ac833d082e122452889f708ae11a42bd88150ea6056404d888d140e03b40ba81a1005e06640044005800a006e095816f007500163c88011007200f43ca85550a2a183c01687830756006c31f87870066120c3178179037a06cc25885e7006a1e141f085f5006e098c16a89eb14c2184c046832d064e00142be82390e360e143468679052e05b40c240358f2206cc25880110f2a027c3c583ab0aaa1454307835f006a1b6c380892d026608bc3bc80410ea6026c023807102d201fc028404188d2287a01ac09f0f161554374880701ea0c8c020861908ae11a401a83f28083183c15582bd07ca198c3a9804707720fba019c01b0c7e1e1c0088791007200f43ca809f0f160eac2aa8515005a1e0c2f58179036608ac25885e7102e1e341a7841703da075c546857b0ea60c8c31b809b0dad006e0088791007200f43ca809f0f160eac2aa860f005a0d7c3cc81f70bde00c40d98765008200cc3c684170912294422b84690ea60564543809b12ca006c1f940338bde1e0c2f18011013e1e2c1d585550a2a00cc1e4840705c202cc3c2804308ae184439187250cee1b842d2892d01fa188c1178779094a0b0c541404387920fb4516807b064609e43bc88f702a1010601f81f303ea0e1c22580be807f015c0a9813901a500f6324863b0077020c3c3402d805a00e63cb86390106212a016c2d30f061e44008802d0f0e18fc09586490f321e542f185ef0a2a155404f83ab0f1600c40d9876500661e3444a841709121cb43998a5113ee1ba435a846708b615fc0be80a9066e1ffc0c184d28067027c3c585550bde00cc39688070c22115c2348101006b026c3a940338756155428a85ef0c4e248c2c28483090e123440b834d006616b44ad832708ce184439086b10dd60722019c923091a121c2f786270b0a1c0438188070d621844233849f005608ca018c79500220d7c53480b70dfe0f240f0402d8f22000c3cc802d006218ec3ca403180061e643c180110a2a15542f5816f0c6a027c1d5878b01ae06cc11584b10bce205c3c68417069e075c0a48a8d0ea60c8c193809b07de0fcc1de84570cba122c003402d80061e643078957057a0f9417e88990ea60104049814f0772097c00440118f1207c43c4801110a61e42008c02d0f0e) (q (ReplayFast.packedGroup 3 0x7d4004819b0e6a113c34380130171003e006873d00021e64003835f0b32002c05b842f0b02177c08b80390bde0eac001841b08c6211c2418487129e102c2028783014a0ef40cd81730aba156c2a8823d070a286c34986ff0e02003c384400b80720004006873d0b32001c1af800b086e1e2c014809f0f21003600080148017069400b40078f12001c3c8852d002210cc3c5842b0f1a0efc0b080010f321224016873d081e000c3c386490f2a212c2cd85ef08c61b1440c841507b2031c2a683230db206ac39489b4800f00043cc8003109600443c4842b0f1a10cc3c5802d0e7a0584000879900061e1c2f784150aaa) (ReplayFast.packedGroup 2 0x803d0f290006000879900061e1c0958599000e0d7c0008799001a1cf400580b7085e0014545800d0e7a00043cc800706be166400580b7085e001408b80af007217bc00187870eca003c3c58817079204244188483007e0e443c180a5136a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570056 : (runProg 6 (evenMask 217) (s1570056,get4 s1570056 0) p1570056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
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
  intro h26 h28 h58 h64 h90 h122 h123 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s1570056 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1120,Z2203,(R u121 Z3137 121)⟩,⟨(R u65 Z428 65),(R Z1388 u92 92),Z2376,Z3550⟩,⟨Z644,Z1597,(R Z2644 u123 123),Z3827⟩,⟨Z877,Z1869,Z2811,Z4015⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1167 71),Z2241,Z3211⟩,⟨(R Z490 u90 90),Z1495,(R Z2456 u64 64),Z3620⟩,⟨Z704,(R Z1653 u92 92),(R u124 Z2678 124),Z3876⟩,⟨Z944,Z1957,Z2875,Z4043⟩⟩,⟨⟨(R Z188 u67 67),Z1205,Z2271,(R u128 (R u124 Z3301 124) 128)⟩,⟨(R Z541 u67 67),(R Z1521 u26 26),(R u121 Z2525 121),Z3707⟩,⟨Z765,Z1758,Z2722,Z3945⟩,⟨(R u28 Z972 28),(R u57 Z2070 57),(R u57 Z2922 57),Z4106⟩⟩,⟨⟨(R u7 Z341 7),Z1235,Z2340,Z3339⟩,⟨Z583,Z1566,(R Z2591 u122 122),Z3762⟩,⟨Z801,Z1819,Z2780,Z3978⟩,⟨(R Z1020 u92 92),(R Z2143 u58 58),(R u57 Z3011 57),Z4146⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1125,(R Z2220 u123 123),(R u121 Z3149 121)⟩,⟨Z447,(R (R Z1392 u92 92) u123 123),Z2388,Z3582⟩,⟨Z671,Z1606,Z2648,Z3831⟩,⟨Z894,(R u101 Z1892 101),Z2824,(R (R Z4022 u26 26) u90 90)⟩⟩,⟨⟨Z159,(R u71 Z1174 71),Z2256,(R Z3234 u64 64)⟩,⟨Z509,Z1499,(R Z2461 u64 64),Z3645⟩,⟨(R u7 Z722 7),Z1726,(R u124 Z2684 124),Z3880⟩,⟨Z950,Z2025,(R Z2883 u64 64),Z4048⟩⟩,⟨⟨Z264,Z1213,(R u37 Z2294 37),(R u128 (R u124 Z3308 124) 128)⟩,⟨(R u28 Z549 28),Z1535,Z2541,Z3713⟩,⟨Z776,(R Z1762 u97 97),(R u101 Z2742 101),Z3954⟩,⟨Z982,(R u121 Z2093 121),(R u57 Z2926 57),Z4112⟩⟩,⟨⟨(R u71 Z362 71),(R u57 Z1253 57),Z2345,Z3385⟩,⟨(R Z596 u92 92),Z1572,Z2606,Z3776⟩,⟨Z811,Z1840,Z2788,Z3987⟩,⟨Z1030,Z2158,(R u128 (R u124 Z3095 124) 128),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1132 7),Z2224,(R (R Z3179 u58 58) u64 64)⟩,⟨(R Z461 u26 26),(R u28 Z1411 28),Z2401,Z3595⟩,⟨Z684,(R u28 Z1611 28),Z2654,Z3837⟩,⟨Z906,(R u37 Z1906 37),(R Z2855 u103 103),(R (R Z4028 u26 26) u90 90)⟩⟩,⟨⟨Z179,Z1184,(R u124 Z2261 124),(R u128 Z3241 128)⟩,⟨Z525,Z1504,(R u57 Z2490 57),Z3654⟩,⟨(R u71 Z742 71),(R Z1735 u33 33),(R u124 Z2690 124),Z3884⟩,⟨Z958,Z2031,(R u128 Z2894 128),Z4070⟩⟩,⟨⟨Z290,Z1221,(R u101 Z2317 101),Z3319⟩,⟨(R u28 Z560 28),(R Z1552 u90 90),(R Z2566 u58 58),Z3719⟩,⟨Z787,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2755,Z3959⟩,⟨Z1002,(R u121 Z2106 121),(R u121 Z2939 121),Z4135⟩⟩,⟨⟨(R u71 Z367 71),(R u121 Z1277 121),Z2362,Z3427⟩,⟨Z605,Z1583,Z2618,Z3784⟩,⟨(R u65 Z840 65),Z1844,Z2796,Z3993⟩,⟨Z1051,(R Z2168 u122 122),(R u57 Z3110 57),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u7 Z1149 7),Z2230,(R (R Z3184 u58 58) u64 64)⟩,⟨Z477,Z1470,(R Z2433 u103 103),Z3615⟩,⟨Z700,(R u28 Z1623 28),Z2663,Z3868⟩,⟨Z924,(R u101 Z1937 101),Z2859,(R (R Z4033 u26 26) u90 90)⟩⟩,⟨⟨Z184,Z1197,(R u124 Z2266 124),(R u128 (R u124 Z3291 124) 128)⟩,⟨Z532,Z1514,(R u57 Z2503 57),Z3663⟩,⟨(R u71 Z749 71),Z1753,Z2700,Z3940⟩,⟨(R Z968 u67 67),(R Z2058 u103 103),Z2908,Z4074⟩⟩,⟨⟨(R u71 Z321 71),Z1226,Z2330,Z3327⟩,⟨Z576,Z1557,Z2580,Z3758⟩,⟨Z796,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2766,Z3972⟩,⟨Z1012,(R Z2138 u58 58),(R u121 Z2943 121),Z4141⟩⟩,⟨⟨(R u1 Z392 1),Z1367,Z2372,Z3496⟩,⟨Z631,Z1591,Z2632,Z3791⟩,⟨Z859,Z1859,Z2800,(R (R Z3999 u26 26) u90 90)⟩,⟨Z1076,Z2193,(R u57 Z3117 57),Z4164⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1121,Z2205,(R u121 Z3138 121)⟩,⟨Z436,(R (R Z1389 u92 92) u123 123),Z2382,Z3572⟩,⟨(R Z647 u69 69),Z1598,(R Z2645 u123 123),Z3828⟩,⟨Z880,Z1870,Z2813,(R (R Z4017 u26 26) u90 90)⟩⟩,⟨⟨Z87,(R u71 Z1169 71),(R u124 Z2252 124),Z3231⟩,⟨(R Z491 u90 90),Z1496,(R Z2458 u64 64),Z3632⟩,⟨Z705,Z1712,Z2680,Z3877⟩,⟨Z945,Z2011,Z2878,Z4044⟩⟩,⟨⟨(R Z189 u67 67),Z1209,Z2276,(R u128 (R u124 Z3302 124) 128)⟩,⟨(R Z545 u67 67),Z1528,(R u121 Z2529 121),Z3708⟩,⟨Z768,(R Z1759 u97 97),(R u101 Z2729 101),Z3951⟩,⟨Z973,(R u57 Z2074 57),(R u57 Z2923 57),Z4108⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1248 57),Z2341,Z3373⟩,⟨(R Z593 u92 92),Z1568,(R Z2592 u122 122),Z3763⟩,⟨Z802,Z1823,Z2783,Z3979⟩,⟨(R Z1021 u92 92),Z2148,(R u57 Z3012 57),Z4147⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1126,(R Z2221 u123 123),(R u121 Z3150 121)⟩,⟨Z453,(R u28 Z1399 28),Z2389,Z3583⟩,⟨Z675,(R u28 Z1607 28),Z2650,Z3832⟩,⟨Z897,(R u101 Z1901 101),Z2839,(R (R Z4025 u26 26) u90 90)⟩⟩,⟨⟨Z160,(R u71 Z1175 71),(R u124 Z2257 124),(R Z3235 u64 64)⟩,⟨(R Z514 u3 3),Z1500,(R u128 Z2471 128),Z3651⟩,⟨(R u71 Z736 71),Z1727,Z2686,Z3881⟩,⟨Z952,Z2028,(R Z2884 u64 64),Z4049⟩⟩,⟨⟨(R Z270 u5 5),Z1215,(R u101 Z2304 101),(R u128 (R u124 Z3309 124) 128)⟩,⟨(R u28 Z552 28),Z1536,(R Z2562 u58 58),Z3715⟩,⟨Z777,(R Z1763 u97 97),Z2748,Z3955⟩,⟨Z997,(R u121 Z2096 121),(R u57 Z2927 57),Z4113⟩⟩,⟨⟨(R u71 Z363 71),(R u57 Z1254 57),Z2348,Z3388⟩,⟨(R Z597 u92 92),Z1580,Z2611,Z3778⟩,⟨(R u1 Z814 1),Z1841,Z2791,Z3990⟩,⟨Z1032,(R Z2164 u122 122),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1137 7),Z2225,(R (R Z3180 u58 58) u64 64)⟩,⟨Z467,(R (R u28 (R Z1416 u26 26) 28) u60 60),Z2415,Z3604⟩,⟨Z685,(R u28 Z1612 28),Z2657,Z3854⟩,⟨Z909,(R u101 Z1932 101),(R Z2856 u103 103),(R (R Z4029 u26 26) u90 90)⟩⟩,⟨⟨Z181,Z1189,(R u124 Z2263 124),(R u128 Z3246 128)⟩,⟨Z526,Z1508,(R u57 Z2493 57),Z3656⟩,⟨(R u71 Z745 71),(R Z1737 u33 33),(R u124 Z2691 124),Z3885⟩,⟨Z961,(R Z2034 u39 39),(R u128 Z2900 128),Z4071⟩⟩,⟨⟨Z293,Z1222,(R u101 Z2322 101),Z3321⟩,⟨(R u28 Z563 28),Z1553,(R Z2567 u58 58),Z3721⟩,⟨Z790,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2757,(R (R Z3962 u26 26) u90 90)⟩,⟨Z1003,(R u121 Z2109 121),(R u121 Z2940 121),Z4136⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1279 121),Z2365,Z3443⟩,⟨Z609,Z1584,Z2619,Z3786⟩,⟨(R u65 Z847 65),Z1848,Z2797,Z3994⟩,⟨Z1054,(R Z2169 u122 122),(R u57 Z3111 57),Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1161 71),Z2234,(R u128 Z3186 128)⟩,⟨Z479,Z1487,(R Z2434 u103 103),Z3617⟩,⟨Z701,(R Z1630 u64 64),Z2666,Z3873⟩,⟨Z926,(R u101 Z1938 101),Z2862,Z4038⟩⟩,⟨⟨Z185,Z1200,Z2267,(R u128 (R u124 Z3295 124) 128)⟩,⟨Z535,Z1515,(R u121 Z2516 121),Z3665⟩,⟨(R u71 Z751 71),Z1754,(R u37 Z2703 37),Z3941⟩,⟨(R Z969 u67 67),(R Z2061 u103 103),(R u57 Z2919 57),Z4075⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1227,Z2332,Z3328⟩,⟨Z577,Z1560,Z2586,Z3759⟩,⟨Z797,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2767,Z3974⟩,⟨(R Z1017 u92 92),(R Z2140 u58 58),(R u121 Z2944 121),Z4142⟩⟩,⟨⟨(R u65 Z415 65),Z1378,Z2373,Z3501⟩,⟨Z635,Z1592,Z2639,Z3801⟩,⟨Z864,Z1866,Z2806,Z4002⟩,⟨Z1109,Z2194,(R u57 Z3118 57),Z4167⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1123,(R Z2217 u123 123),(R u121 Z3142 121)⟩,⟨Z440,(R (R Z1390 u92 92) u123 123),Z2383,Z3575⟩,⟨Z652,Z1603,(R Z2646 u123 123),Z3829⟩,⟨(R Z885 u26 26),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2815,(R (R Z4018 u26 26) u90 90)⟩⟩,⟨⟨Z141,(R u71 Z1171 71),Z2253,(R Z3232 u64 64)⟩,⟨Z493,Z1497,(R Z2459 u64 64),Z3635⟩,⟨(R u7 Z707 7),Z1723,(R u124 Z2681 124),Z3878⟩,⟨Z947,Z2022,(R Z2880 u64 64),Z4045⟩⟩,⟨⟨(R Z190 u67 67),Z1210,(R u37 Z2281 37),(R u128 (R u124 Z3303 124) 128)⟩,⟨Z546,Z1529,(R u121 Z2532 121),Z3710⟩,⟨Z771,(R Z1760 u97 97),(R u101 Z2736 101),Z3952⟩,⟨(R u28 Z975 28),(R u57 Z2076 57),(R u57 Z2924 57),Z4109⟩⟩,⟨⟨(R u7 Z344 7),(R u57 Z1250 57),Z2342,Z3382⟩,⟨Z594,Z1569,(R Z2593 u122 122),Z3764⟩,⟨Z803,Z1829,Z2784,(R (R Z3981 u26 26) u90 90)⟩,⟨(R Z1022 u92 92),Z2152,(R u57 Z3013 57),Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1127,(R Z2222 u123 123),Z3155⟩,⟨Z455,(R u28 Z1400 28),Z2392,Z3589⟩,⟨Z678,Z1608,Z2651,Z3833⟩,⟨Z902,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2843,(R (R Z4026 u26 26) u90 90)⟩⟩,⟨⟨Z161,Z1177,Z2258,(R Z3236 u64 64)⟩,⟨Z522,Z1502,Z2483,Z3652⟩,⟨(R u71 Z739 71),Z1728,(R u124 Z2687 124),Z3882⟩,⟨Z954,Z2029,(R Z2885 u64 64),Z4050⟩⟩,⟨⟨Z284,Z1219,(R u101 Z2311 101),(R u128 Z3314 128)⟩,⟨(R u28 Z554 28),Z1540,(R Z2563 u58 58),Z3716⟩,⟨Z778,Z1765,Z2753,Z3956⟩,⟨Z999,(R u121 Z2100 121),(R u57 Z2928 57),Z4132⟩⟩,⟨⟨(R u71 Z365 71),(R u121 Z1274 121),Z2359,Z3390⟩,⟨(R Z598 u92 92),Z1581,Z2615,Z3780⟩,⟨(R u1 Z817 1),Z1842,Z2792,Z3991⟩,⟨Z1041,(R Z2166 u122 122),Z3105,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1139 7),Z2227,(R (R Z3181 u58 58) u64 64)⟩,⟨Z470,Z1458,(R Z2430 u103 103),Z3613⟩,⟨Z697,(R u28 Z1617 28),Z2659,Z3861⟩,⟨(R Z915 u90 90),(R u101 Z1934 101),(R Z2857 u103 103),(R (R Z4030 u26 26) u90 90)⟩⟩,⟨⟨Z182,Z1191,Z2264,(R u128 Z3247 128)⟩,⟨Z529,Z1509,(R u57 Z2497 57),Z3658⟩,⟨(R u71 Z746 71),Z1749,(R u124 Z2693 124),Z3886⟩,⟨(R Z964 u67 67),Z2052,(R u128 Z2902 128),Z4072⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1224,Z2325,Z3322⟩,⟨Z573,Z1554,Z2570,Z3722⟩,⟨Z791,(R (R (R Z1791 u3 3) u33 33) u39 39),Z2764,Z3968⟩,⟨Z1006,(R Z2112 u97 97),(R u121 Z2941 121),Z4138⟩⟩,⟨⟨(R u71 Z370 71),(R u121 Z1280 121),Z2368,Z3458⟩,⟨(R Z621 u5 5),Z1585,Z2624,Z3787⟩,⟨(R u65 Z849 65),Z1850,Z2798,Z3995⟩,⟨Z1058,Z2170,(R u57 Z3112 57),Z4161⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1163 71),Z2236,(R u128 Z3198 128)⟩,⟨Z481,Z1489,Z2435,Z3618⟩,⟨Z702,(R u128 Z1641 128),(R u124 Z2675 124),Z3874⟩,⟨Z930,(R u101 Z1939 101),Z2863,Z4041⟩⟩,⟨⟨Z186,Z1201,(R u124 Z2268 124),(R u128 (R u124 Z3296 124) 128)⟩,⟨Z538,Z1516,(R u121 Z2519 121),Z3670⟩,⟨Z758,Z1755,(R u37 Z2712 37),(R (R Z3942 u26 26) u90 90)⟩,⟨Z970,Z2064,(R u57 Z2920 57),Z4077⟩⟩,⟨⟨Z334,Z1232,Z2333,Z3333⟩,⟨Z579,Z1562,(R Z2588 u122 122),Z3760⟩,⟨Z798,(R (R (R Z1817 u67 67) u97 97) u103 103),Z2768,Z3975⟩,⟨(R Z1018 u92 92),(R Z2141 u58 58),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4143⟩⟩,⟨⟨(R u65 Z418 65),Z1381,Z2374,Z3519⟩,⟨Z637,Z1594,(R Z2641 u123 123),Z3823⟩,⟨Z868,Z1867,Z2807,Z4008⟩,⟨Z1113,Z2195,(R u121 Z3132 121),Z1113⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1124,(R Z2219 u123 123),(R u121 Z3144 121)⟩,⟨Z444,(R (R Z1391 u92 92) u123 123),Z2385,Z3579⟩,⟨Z664,Z1604,Z2647,Z3830⟩,⟨Z891,(R u101 Z1891 101),Z2817,(R (R Z4019 u26 26) u90 90)⟩⟩,⟨⟨Z157,(R u71 Z1172 71),(R u124 Z2255 124),(R Z3233 u64 64)⟩,⟨Z503,Z1498,(R Z2460 u64 64),Z3644⟩,⟨(R u7 Z719 7),Z1724,(R u124 Z2682 124),Z3879⟩,⟨Z948,Z2023,(R Z2881 u64 64),Z4046⟩⟩,⟨⟨(R Z191 u67 67),Z1212,(R u37 Z2285 37),(R u128 (R u124 Z3307 124) 128)⟩,⟨Z547,Z1534,(R Z2537 u97 97),Z3712⟩,⟨Z774,(R Z1761 u97 97),(R u101 Z2740 101),Z3953⟩,⟨(R u28 Z981 28),(R u57 Z2080 57),(R u57 Z2925 57),Z4110⟩⟩,⟨⟨(R u71 Z361 71),(R u57 Z1251 57),Z2343,Z3384⟩,⟨(R Z595 u92 92),Z1571,Z2594,Z3775⟩,⟨Z809,Z1839,Z2786,Z3984⟩,⟨Z1028,Z2154,(R u57 Z3014 57),Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1128,Z2223,Z3158⟩,⟨Z458,(R u28 Z1402 28),Z2394,Z3593⟩,⟨Z679,Z1609,Z2653,Z3835⟩,⟨Z903,Z1905,(R Z2853 u103 103),(R (R Z4027 u26 26) u90 90)⟩⟩,⟨⟨Z178,Z1182,(R u124 Z2259 124),(R u128 Z3240 128)⟩,⟨Z523,Z1503,Z2488,Z3653⟩,⟨(R u71 Z740 71),Z1732,(R u124 Z2688 124),Z3883⟩,⟨Z956,Z2030,(R u128 Z2887 128),Z4067⟩⟩,⟨⟨Z287,Z1220,(R u101 Z2316 101),Z3318⟩,⟨(R u28 Z558 28),Z1546,(R Z2565 u58 58),Z3718⟩,⟨Z785,Z1773,Z2754,Z3958⟩,⟨Z1000,(R u121 Z2102 121),(R (R u57 Z2929 57) u58 58),Z4134⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1276 121),Z2361,Z3417⟩,⟨Z602,Z1582,Z2616,Z3782⟩,⟨Z833,Z1843,Z2795,Z3992⟩,⟨(R Z1046 u5 5),(R Z2167 u122 122),(R u57 Z3106 57),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1145 7),Z2228,(R Z3183 u58 58)⟩,⟨Z473,Z1469,(R Z2432 u103 103),Z3614⟩,⟨Z699,(R u28 Z1618 28),Z2660,Z3866⟩,⟨Z917,(R u101 Z1936 101),(R Z2858 u103 103),(R (R Z4032 u26 26) u90 90)⟩⟩,⟨⟨Z183,Z1195,(R u124 Z2265 124),(R Z3263 u123 123)⟩,⟨Z531,Z1510,(R u57 Z2499 57),Z3661⟩,⟨(R u71 Z748 71),Z1750,Z2696,Z3939⟩,⟨(R Z966 u67 67),Z2055,(R u128 Z2903 128),Z4073⟩⟩,⟨⟨(R u71 Z320 71),Z1225,Z2329,Z3323⟩,⟨Z574,Z1555,Z2573,Z3756⟩,⟨Z795,Z1799,Z2765,Z3971⟩,⟨Z1008,Z2117,(R u121 Z2942 121),Z4139⟩⟩,⟨⟨Z386,Z1341,Z2370,Z3486⟩,⟨Z628,Z1590,Z2630,Z3789⟩,⟨(R u65 Z853 65),Z1853,Z2799,Z3998⟩,⟨(R Z1072 u69 69),Z2191,(R u57 Z3116 57),Z4163⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u71 Z1165 71),Z2238,(R Z3209 u122 122)⟩,⟨Z484,Z1494,Z2436,Z3619⟩,⟨Z703,(R u128 Z1642 128),Z2677,Z3875⟩,⟨(R Z938 u3 3),(R u101 Z1940 101),Z2869,Z4042⟩⟩,⟨⟨Z187,Z1202,(R u124 Z2269 124),(R u128 (R u124 Z3297 124) 128)⟩,⟨(R Z540 u67 67),Z1520,(R u121 Z2523 121),Z3689⟩,⟨Z761,Z1756,(R u37 Z2716 37),Z3943⟩,⟨Z971,(R u57 Z2067 57),(R u57 Z2921 57),Z4105⟩⟩,⟨⟨(R u7 Z339 7),Z1233,Z2335,Z3337⟩,⟨Z581,Z1563,(R Z2589 u122 122),Z3761⟩,⟨Z800,Z1818,Z2771,Z3976⟩,⟨Z1019,(R Z2142 u58 58),(R u57 Z3010 57),Z4145⟩⟩,⟨⟨(R u65 Z424 65),Z1384,Z2375,Z3545⟩,⟨Z638,Z1595,(R Z2642 u123 123),Z3826⟩,⟨Z871,Z1868,Z2808,Z4009⟩,⟨Z1115,Z2196,(R u121 Z3136 121),Z1115⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570056 ok1570056)
