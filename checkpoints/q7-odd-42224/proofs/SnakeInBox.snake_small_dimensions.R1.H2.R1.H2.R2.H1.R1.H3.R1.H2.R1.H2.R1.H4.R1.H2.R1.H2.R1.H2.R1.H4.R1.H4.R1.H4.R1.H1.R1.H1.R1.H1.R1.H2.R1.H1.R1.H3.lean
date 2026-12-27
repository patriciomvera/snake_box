import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2480750 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 138550545711156) (lf 1204357) (lf 1204357)) (lf 1417261) (lf 120960574963860) (lf 679987)) (node (lf 1243039680132481045) (lf 1387141674136010772) (lf 139103322218701) (lf 14093884494345342271550)) (node (lf 121506840682637) (lf 68723839311917) (lf 13134568226422340206660) (lf 3178821)) (node (lf 125906229469349) (lf 1026937276696404100) (lf 59930565189677) (lf 2064508))) (node (node (node (lf 92918464454789) (lf 123157785346106) (lf 92918464454789) (lf 92918464454789)) (lf 12819243183) (lf 6510272585) (lf 974935)) (node (lf 117110136283269) (lf 105015642841255) (lf 69825364451415) (lf 17249050849)) (node (lf 8191210140627843104918) (lf 106115691372703) (lf 13208400242012188368994) (lf 3375461)) (node (lf 127005338443943) (lf 1044949476249731208) (lf 16980484269) (lf 139648178307096))) (node (node (node (lf 95118293082253) (lf 125357748158536) (lf 95118293082253) (lf 95118293082253)) (lf 11879702697) (lf 104576584825608357357961242) (lf 8523849851)) (node (lf 101715094462613) (lf 106115288703129) (lf 53332690051105) (lf 3326229)) (node (lf 123708011454621) (lf 35738356260913) (lf 7047274597) (lf 3375481)) (node (lf 1333122667527872548) (lf 14832738445) (lf 131407411994799) (lf 98967321215016))) (node (node (node (lf 14026940553) (lf 126458870415456) (lf 14026940553) (lf 14026940553)) (lf 3959873587) (lf 68725987057741) (lf 1711436586065690684)) (node (lf 120409073885339) (lf 1126002723126591642) (lf 1153045214430625952) (lf 3522869)) (node (lf 8338730055520019054755) (lf 1153027619828400288) (lf 15638241481) (lf 3441023)) (node (lf 1400875) (lf 14295916691) (lf 15906513073) (lf 109962706092076)))) (node (node (node (node (lf 9463472261) (lf 109963377180726) (lf 9463472261) (lf 9463472261)) (lf 90673421238059478307602444) (lf 1761367) (lf 2023635)) (node (lf 99516339626131) (lf 101167217918100) (lf 121510330736797) (lf 9445881521099734106334)) (node (lf 990879889489084556) (lf 68723570810909) (lf 13134568226422339960868) (lf 3244363)) (node (lf 125905692565637) (lf 15436677319) (lf 68726792233005) (lf 94568200896536))) (node (node (node (lf 92919001391241) (lf 139650460008506) (lf 92919001391241) (lf 92919001391241)) (lf 16040452267) (lf 6510256201) (lf 8523800631)) (node (lf 100615582834835) (lf 9076653869361651925158) (lf 123710025195679) (lf 1157564759124213952)) (node (lf 1297089471455658008) (lf 105015911309487) (lf 128108608413863) (lf 3539301)) (node (lf 127005875298467) (lf 1925339) (lf 130307497500845) (lf 100066027552796))) (node (node (node (lf 112711552966797) (lf 117661971955796) (lf 112711552966797) (lf 112711552966797)) (lf 11879686313) (lf 14832853147) (lf 8523833403)) (node (lf 101715631349909) (lf 833265998702641304) (lf 141302345490653) (lf 3408169)) (node (lf 123708011454609) (lf 1441187619047604256) (lf 7047274537) (lf 3473785)) (node (lf 101716705222823) (lf 14027432137) (lf 16040960233) (lf 109962437656616))) (node (node (node (lf 7674638256168252833928) (lf 138553766936676) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12148170899) (lf 68725718491165) (lf 141304224768221)) (node (lf 837756402579759250) (lf 35738222026781) (lf 7181492323) (lf 3473719)) (node (lf 55528894308389) (lf 117111747322053) (lf 1049465172316979368) (lf 1376296)) (node (lf 129204361732267) (lf 981902380739747986) (lf 1153052362330144944) (lf 125355869110316)))) (node (node (node (node (lf 10000375941) (lf 125356540198966) (lf 10000375941) (lf 10000375941)) (lf 792728653582860428) (lf 1108007568553951430) (lf 2056371)) (node (lf 99516339658901) (lf 1499191) (lf 8265136760400524181660) (lf 9445881518900173848766)) (node (lf 12819112095) (lf 69823350956091) (lf 1062977070778040484) (lf 3424597)) (node (lf 8412490009117514285188) (lf 128106595147973) (lf 15906726061) (lf 105563317338136))) (node (node (node (lf 756688309946753156) (lf 123158187999296) (lf 756688309946753156) (lf 756688309946753156)) (lf 8781505959783715651750) (lf 5704851481) (lf 17114783927)) (node (lf 118209782161559) (lf 9076653868811560468630) (lf 140202699612375) (lf 3449251)) (node (lf 106113677910169) (lf 140200551866527) (lf 135805189808295) (lf 3309933)) (node (lf 1035927981128999074) (lf 7315628109) (lf 201218077835366) (lf 116558702215196))) (node (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 106114751733905) (lf 14698569883) (lf 16980598971)) (node (lf 828750302635278484) (lf 105015911276699) (lf 141302345474257) (lf 3522861)) (node (lf 11208532131) (lf 141300197744817) (lf 7047028777) (lf 3391869)) (node (lf 101716705222821) (lf 123709085524113) (lf 17248936169) (lf 125355600674856))) (node (node (node (lf 14161191059) (lf 139654889193596) (lf 14161191059) (lf 14161191059)) (lf 12550824099) (lf 139103322218715) (lf 140754468946140)) (node (lf 18143888236565) (lf 68723570860085) (lf 15772475619) (lf 3440955)) (node (lf 125905424130211) (lf 117111478853765) (lf 15906726115) (lf 1523770)) (node (lf 129204361715875) (lf 6241820693) (lf 1153051262549885104) (lf 100067638165556)))) (node (node (node (node (lf 13221666949) (lf 105565599039546) (lf 13221666949) (lf 13221666949)) (lf 1062944631225090188) (lf 1108007568553853078) (lf 1126035161941164210)) (node (lf 117110136316053) (lf 170432221601842) (lf 9298167940976408625308) (lf 141304359002305)) (node (lf 14966579355) (lf 106115691405487) (lf 1062977070777794724) (lf 3244381)) (node (lf 96218610196643) (lf 936859236700815496) (lf 16980484325) (lf 123155503644696))) (node (node (node (lf 42334217805837) (lf 139650862661696) (lf 42334217805837) (lf 42334217805837)) (lf 97318524526761) (lf 598041) (lf 1144050110474928310)) (node (lf 963857191877664914) (lf 106115288719529) (lf 1144037465621479582) (lf 3383707)) (node (lf 106113677893785) (lf 9371810785588751483038) (lf 9076843046387410583718) (lf 3482023)) (node (lf 162730942472228) (lf 14832738501) (lf 17114718439) (lf 126454307012636))) (node (node (node (lf 9731940489) (lf 126458199326806) (lf 9731940489) (lf 9731940489)) (lf 7084346957107568115856) (lf 68725987057755) (lf 16846250171)) (node (lf 1269787) (lf 855786745484361882) (lf 1013431976714698912) (lf 3391797)) (node (lf 11476983971) (lf 1153027620231119024) (lf 128108608659625) (lf 3539325)) (node (lf 8560081976655523119240) (lf 1728595) (lf 17248919785) (lf 98967589650476))) (node (node (lf 29139004497941) (lf 1387141674136125476) (lf 139103053766813) (lf 14093884496544902529118)) (node (lf 121506840682651) (lf 35738221977645) (lf 57731139264549) (lf 3408193)) (node (lf 99517413531813) (lf 125907840311429) (lf 16040943787) (lf 1753174)) (node (lf 1053937981860438178) (lf 121510330785989) (lf 1007715) (lf 116560312827956))))) (node (node (node (node (node (lf 1335429) (lf 139650057355316) (lf 1335429) (lf 1335429)) (lf 59926672416811) (lf 117112082825364) (lf 13651140118577370775602)) (node (lf 86321931657363) (lf 101716973740197) (lf 123709890863261) (lf 141304358985951)) (node (lf 720662262378037388) (lf 68723839311901) (lf 13134568226422340206628) (lf 3227973)) (node (lf 125905424130181) (lf 1026937276964839556) (lf 68726792478765) (lf 2080894))) (node (node (node (lf 92919001325701) (lf 125356808634426) (lf 92919001325701) (lf 92919001325701)) (lf 16040468655) (lf 794711) (lf 974903)) (node (lf 6641530511650192507012) (lf 100617327796375) (lf 1576312652513886294) (lf 17249050817)) (node (lf 1318945) (lf 140200686117047) (lf 1612353544764842082) (lf 3391845)) (node (lf 127005875314855) (lf 181426532859980) (lf 15906480301) (lf 92369446043676))) (node (node (node (lf 112710479126669) (lf 126457259802696) (lf 112710479126669) (lf 112710479126669)) (lf 12953460911) (lf 14967087323) (lf 8389615723)) (node (lf 88520954929289) (lf 101716973658265) (lf 6510338081) (lf 3522845)) (node (lf 106113677861009) (lf 1441187619047702576) (lf 57731273498697) (lf 3408249)) (node (lf 97318121824421) (lf 15906480269) (lf 140203773485231) (lf 100066832859176))) (node (node (node (lf 11879587985) (lf 138553498501216) (lf 11879587985) (lf 11879587985)) (lf 12282405043) (lf 68725987057693) (lf 1711436586065559612)) (node (lf 102815008776339) (lf 9224227823600260169882) (lf 1859683) (lf 3359031)) (node (lf 1351717) (lf 1613893) (lf 15638241449) (lf 3539327)) (node (lf 58827831877675) (lf 14698602707) (lf 17248886961) (lf 116559775957036)))) (node (node (node (node (lf 10000343173) (lf 116560447045686) (lf 10000343173) (lf 10000343173)) (lf 97318390292621) (lf 135804653068487) (lf 2023603)) (node (lf 117108525670547) (lf 828761849185206420) (lf 139103053717661) (lf 9445881521099734106302)) (node (lf 990878240020267148) (lf 68723570745373) (lf 125909316706469) (lf 3260747)) (node (lf 125906229436549) (lf 15436792007) (lf 13429720636300764741676) (lf 98966247473176))) (node (node (node (lf 110511187435657) (lf 109964048269376) (lf 110511187435657) (lf 110511187435657)) (lf 12819226791) (lf 794709) (lf 7986798647)) (node (lf 118207768879251) (lf 9076653869361651925142) (lf 140202833862871) (lf 3187075)) (node (lf 88521357631641) (lf 105015911309471) (lf 127008828350631) (lf 3359079)) (node (lf 127005875364007) (lf 15705260236) (lf 139104127393965) (lf 102265050841116))) (node (node (node (lf 918820095555379332) (lf 123159530176596) (lf 918820095555379332) (lf 918820095555379332)) (lf 106114751766673) (lf 14967070931) (lf 17114833147)) (node (lf 101715094446217) (lf 864792845495894168) (lf 123710025212065) (lf 3424553)) (node (lf 7084274890716363292816) (lf 1441187618913386528) (lf 57731273269289) (lf 3539321)) (node (lf 97318121824393) (lf 15101206733) (lf 17248936173) (lf 116559507521576))) (node (node (node (lf 10134659219) (lf 139653278580836) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 105180088500219139439820828) (lf 141304224653533)) (node (lf 981871590655615122) (lf 68723839311931) (lf 15504023779) (lf 3522871)) (node (lf 55528894341157) (lf 125907840344261) (lf 1925227) (lf 1409068)) (node (lf 102815948431523) (lf 1744981) (lf 1071986469257216176) (lf 126455380754476)))) (node (node (node (node (lf 11074117765) (lf 126456051843126) (lf 11074117765) (lf 11074117765)) (lf 1062946280693907620) (lf 999917328870719638) (lf 1859795)) (node (lf 117108525703317) (lf 170428463505458) (lf 9298167940976811344028) (lf 9408965512754617893054)) (node (lf 14966595743) (lf 69823350956087) (lf 8707908163813707907236) (lf 3490133)) (node (lf 8412526037914533249156) (lf 110514274869385) (lf 139104127639781) (lf 109961363914776))) (node (node (node (lf 900803498022609028) (lf 125357211287616) (lf 900803498022609028) (lf 900803498022609028)) (lf 1450033) (lf 696345) (lf 16577781975)) (node (lf 118209782145171) (lf 106115288719541) (lf 140202699579551) (lf 3482023)) (node (lf 123705863954585) (lf 140200551833775) (lf 9076870068535266394310) (lf 3211631)) (node (lf 1035927981531660455) (lf 14027432133) (lf 16040943847) (lf 117658213859356))) (node (node (node (lf 1433745) (lf 139652204838996) (lf 1433745) (lf 1433745)) (lf 12953460905) (lf 16846119067) (lf 17114816747)) (node (lf 828746454143238280) (lf 105015911211163) (lf 123709890896033) (lf 3260721)) (node (lf 11476967587) (lf 141300197744801) (lf 13282128667113555558440) (lf 3416479)) (node (lf 128104447385737) (lf 14027399313) (lf 16040927441) (lf 126455112319016))) (node (node (lf 10403111059) (lf 12550824083) (lf 123709890977949) (lf 139105000063196)) (node (lf 15944730714125) (lf 33539064438813) (lf 15504007331) (lf 3522875)) (node (lf 99517413499043) (lf 125907571875973) (lf 16846266603) (lf 1572928)) (node (lf 129205167055019) (lf 5704818709) (lf 1007735) (lf 102266661453876)))) (node (node (node (node (lf 13221798021) (lf 109963645616186) (lf 13221798021) (lf 13221798021)) (lf 1062946280693858444) (lf 6510272597) (lf 2023543)) (node (lf 99516339626117) (lf 170432221659191) (lf 1826911) (lf 17249067233)) (node (lf 12819095703) (lf 106115691405471) (lf 1892455) (lf 3277149)) (node (lf 100616656707747) (lf 8560226109437932765320) (lf 15906676941) (lf 125354526933016))) (node (node (node (lf 147339658756109) (lf 116561655005256) (lf 147339658756109) (lf 147339658756109)) (lf 106114751783085) (lf 12691792315561036808216) (lf 974953)) (node (lf 963870386419851410) (lf 106115288719513) (lf 1144036915530088606) (lf 3260685)) (node (lf 123705863938201) (lf 9371810785588483047582) (lf 9076870068535266164902) (lf 3359091)) (node (lf 1333122667527872548) (lf 15906480325) (lf 16040911023) (lf 138548935098396))) (node (node (node (lf 10805715085) (lf 138552827412566) (lf 10805715085) (lf 10805715085)) (lf 1466419) (lf 68725718605909) (lf 16846119099)) (node (lf 87421711769747) (lf 1126004372998078634) (lf 1153045214564941984) (lf 3424565)) (node (lf 12013854883) (lf 1153027620231119008) (lf 15638257865) (lf 3359103)) (node (lf 8560118005452542083208) (lf 5839167571) (lf 15906709713) (lf 100067101294636))) (node (node (lf 46732801155093) (lf 1387141674136125460) (lf 123709890928845) (lf 14093884496544902529086)) (node (lf 121506572230805) (lf 35738221977629) (lf 59930162520101) (lf 3440961)) (node (lf 95119098552453) (lf 125908377182341) (lf 9224444023324234498218) (lf 1835104)) (node (lf 1053944579064430763) (lf 121510330785941) (lf 1007699) (lf 117659824472116))))) (node (node (node (node (node (lf 1335443) (lf 102266795671606) (lf 1335443) (lf 1335443)) (lf 59926403964965) (lf 990909030104334484) (lf 2056439)) (node (lf 99516071190675) (lf 101716973625493) (lf 139103322218653) (lf 140204578693311)) (node (lf 8117288054694580748428) (lf 33538661785629) (lf 13134550210374361710628) (lf 3162443)) (node (lf 99517413499013) (lf 127008023060679) (lf 68726792429645) (lf 85772107743256))) (node (node (node (lf 110511187370117) (lf 126456320278586) (lf 110511187370117) (lf 110511187370117)) (lf 11745452199) (lf 712777) (lf 8523800679)) (node (lf 7822230220957683957892) (lf 105015642742935) (lf 123710025195735) (lf 141304224555201)) (node (lf 35736342732825) (lf 140200686117039) (lf 131407277777063) (lf 3424613)) (node (lf 100617059360931) (lf 1794253) (lf 139104127590605) (lf 94568469331996))) (node (node (node (lf 95118293049477) (lf 138551887888456) (lf 95118293049477) (lf 95118293049477)) (lf 106114751766697) (lf 14832853203) (lf 8389615707)) (node (lf 101715631349911) (lf 106115288604825) (lf 6510321697) (lf 3277089)) (node (lf 123705863905425) (lf 1441187619047702560) (lf 57731273498665) (lf 3424633)) (node (lf 92919941079177) (lf 8707854109071898083468) (lf 140203773452463) (lf 102265856147496))) (node (node (node (lf 14027071633) (lf 139653010145376) (lf 14027071633) (lf 14027071633)) (lf 12550840499) (lf 68725718556749) (lf 14020088513050138345532)) (node (lf 120407194820755) (lf 35738222026805) (lf 6913040483) (lf 3408183)) (node (lf 29140078370853) (lf 55531042054213) (lf 128108474212521) (lf 1245208)) (node (lf 96218878664867) (lf 14430134419) (lf 15638077617) (lf 117659287601196)))) (node (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (lf 130303739125925) (lf 122609976533143) (lf 2056419)) (node (lf 117110136283283) (lf 99517749035156) (lf 139103053652125) (lf 9445881521099733975230)) (node (lf 990879889489035404) (lf 1564735) (lf 130307497435301) (lf 3293515)) (node (lf 6641602578041397330052) (lf 1646665) (lf 15906726117) (lf 100065759117336))) (node (node (node (lf 110512261177481) (lf 116561118134336) (lf 110512261177481) (lf 110512261177481)) (lf 16040452263) (lf 6510256153) (lf 17114783975)) (node (lf 100615985504407) (lf 9076626847213796245654) (lf 123710025162911) (lf 3285391)) (node (lf 106113677910173) (lf 140200551866551) (lf 135805726941351) (lf 3457383)) (node (lf 819750800968704162) (lf 1679437) (lf 9298226494919463764140) (lf 105563585773596))) (node (node (node (lf 918828891648401540) (lf 125358553464916) (lf 918828891648401540) (lf 918828891648401540)) (lf 12953460909) (lf 16846151899) (lf 16980599019)) (node (lf 6789122479188201341064) (lf 94905178124558541550665770) (lf 123710025113761) (lf 3457321)) (node (lf 8264866511433774596240) (lf 106115691389089) (lf 7047258185) (lf 3219847)) (node (lf 101716168335497) (lf 14027432081) (lf 16040960209) (lf 117659019165736))) (node (node (node (lf 10403094675) (lf 138553901154406) (lf 10403094675) (lf 10403094675)) (lf 12282388643) (lf 105181121517887267174711324) (lf 1153060609606910172)) (node (lf 981886983952621714) (lf 33539064504365) (lf 15772459235) (lf 3359035)) (node (lf 95119098552483) (lf 112713432342661) (lf 7449976939) (lf 1474612)) (node (lf 129204227498147) (lf 5704933397) (lf 1153052362329948336) (lf 138550008840236)))) (node (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 8707655931444491223180) (lf 1108007568553951382) (lf 1859763)) (node (lf 99516071190661) (lf 1396180759832092722) (lf 9298167940976811278492) (lf 17249067261)) (node (lf 10671579287) (lf 69823216705591) (lf 1044961022799544484) (lf 3277145)) (node (lf 8412526040113556504708) (lf 114912455598217) (lf 130307900350637) (lf 116558433779736))) (node (node (node (lf 900812294115631236) (lf 126456722931776) (lf 900812294115631236) (lf 900812294115631236)) (lf 35737416605737) (lf 794697) (lf 16577781943)) (node (lf 118209782210711) (lf 101717107974313) (lf 1144037465621479638) (lf 3514795)) (node (lf 123708011454623) (lf 140200551833759) (lf 9076870068535266394278) (lf 3260783)) (node (lf 1035927981531652258) (lf 14832771277) (lf 17114718443) (lf 123155772080156))) (node (node (node (lf 1433759) (lf 123159664394326) (lf 1433759) (lf 1433759)) (lf 11879653521) (lf 9224371956933029675162) (lf 17114816731)) (node (lf 828750302635278472) (lf 138001528610971) (lf 141302345474209) (lf 3326257)) (node (lf 12013838499) (lf 141300197695649) (lf 15638257893) (lf 3441021)) (node (lf 6789194545579406164104) (lf 15101206673) (lf 17248936145) (lf 138549740404776))) (node (node (lf 7748434236364146507923) (lf 6863008549520194945170) (lf 139103053766869) (lf 140754468831452)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 15772442787) (lf 3350935)) (node (lf 125905692565667) (lf 125908377247941) (lf 15906726059) (lf 1638472)) (node (lf 129205167022243) (lf 51132995510293) (lf 974947) (lf 105565196386356)))) (node (node (node (node (lf 7231862348606289805445) (lf 116560715481146) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702699) (lf 5839167561) (lf 1040503)) (node (lf 117108525670533) (lf 105015777091751) (lf 69825498701915) (lf 17249067201)) (node (lf 14966579351) (lf 140200686117051) (lf 61029942616163) (lf 3211615)) (node (lf 127004935774371) (lf 1044945627757707400) (lf 15906676909) (lf 126454038577176))) (node (node (node (lf 86321394720901) (lf 117661166649416) (lf 86321394720901) (lf 86321394720901)) (lf 11879702701) (lf 1794139) (lf 25233899624)) (node (lf 1253401) (lf 101717107875993) (lf 1843297) (lf 3227925)) (node (lf 106113677893777) (lf 9371806279240076607646) (lf 9076870067985174806694) (lf 3391859)) (node (lf 162734700568612) (lf 13758931085) (lf 17114718383) (lf 139648446742556))) (node (node (node (lf 10805715081) (lf 139652339056726) (lf 10805715081) (lf 10805715081)) (lf 3691421747) (lf 68725718605853) (lf 2072701)) (node (lf 102815008792731) (lf 1126004372998078618) (lf 9445746397716005126304) (lf 3473717)) (node (lf 15235080355) (lf 1153027620231053472) (lf 15638257833) (lf 3383707)) (node (lf 8560118009301034123400) (lf 14430150867) (lf 15906709681) (lf 102266124582956))) (node (node (lf 46732801187861) (lf 1387137825643986964) (lf 139103322218709) (lf 14093884496544902398014)) (node (lf 121506572230797) (lf 68723839311925) (lf 59930430971941) (lf 3522881)) (node (lf 125905692598437) (lf 954875284611965060) (lf 1941613) (lf 1867876)) (node (lf 1053944578930204834) (lf 121510330671253) (lf 1007667) (lf 125356405981236))))) (node (node (node (node (node (lf 10872832132) (lf 105565330604086) (lf 10872832132) (lf 10872832132)) (lf 59927477755949) (lf 120960574849172) (lf 2023651)) (node (lf 117108257235091) (lf 101167217918116) (lf 139103053717709) (lf 140203773386943)) (node (lf 990879889489084564) (lf 68723570810925) (lf 13134568224772871192612) (lf 3195211)) (node (lf 125906229502117) (lf 14362935495) (lf 68726792429613) (lf 92369177608216))) (node (node (node (lf 110512261111941) (lf 138550948364346) (lf 110512261111941) (lf 110512261111941)) (lf 12819226795) (lf 712729) (lf 8523800663)) (node (lf 87421443301523) (lf 7010591510958326464662) (lf 140202833862875) (lf 17248821441)) (node (lf 53330676293661) (lf 140200686117023) (lf 135805324288167) (lf 3457381)) (node (lf 127005338427555) (lf 1925325) (lf 139104127590573) (lf 98966515908636))) (node (node (node (lf 112710479093893) (lf 139651399532616) (lf 112710479093893) (lf 112710479093893)) (lf 97318390276241) (lf 16846135515) (lf 8389615675)) (node (lf 101715094462601) (lf 864792845495992488) (lf 123710025212113) (lf 3375401)) (node (lf 123708011454617) (lf 11806208975238779502624) (lf 7047274569) (lf 3449251)) (node (lf 128104447402149) (lf 123709085556937) (lf 1144045712696983726) (lf 105564391079976))) (node (node (node (lf 14027202705) (lf 126459138850916) (lf 14027202705) (lf 14027202705)) (lf 12148170915) (lf 68725718556701) (lf 1711436585126035516)) (node (lf 120409073868947) (lf 35738222026797) (lf 7181475939) (lf 3424567)) (node (lf 55528357437477) (lf 1459212463857270853) (lf 15638012073) (lf 1277980)) (node (lf 102816082665643) (lf 14698569875) (lf 1153052362330144976) (lf 123156845821996)))) (node (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 130303739076749) (lf 135804116066455) (lf 2056403)) (node (lf 86321931657349) (lf 101167217803412) (lf 9298167940976811344076) (lf 9445881521099197104318)) (node (lf 10805829783) (lf 35738356244535) (lf 1062977070778040516) (lf 3342667)) (node (lf 8412526040113757855906) (lf 114912455614661) (lf 16980484331) (lf 102264782405656))) (node (node (node (lf 110512261243017) (lf 117660629778496) (lf 110512261243017) (lf 110512261243017)) (lf 16040583343) (lf 696393) (lf 17114783959)) (node (lf 118208171548823) (lf 9076653869361651826838) (lf 140202833862815) (lf 3416479)) (node (lf 123705863954589) (lf 140200551866543) (lf 131407143297191) (lf 3228009)) (node (lf 1035923583082487970) (lf 6241755205) (lf 1957999) (lf 109961632350236))) (node (node (node (lf 918828892453707908) (lf 126458065109076) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879686289) (lf 14967070875) (lf 16980599003)) (node (lf 720660063086346376) (lf 94905178124558541550665754) (lf 141302345490593) (lf 3522857)) (node (lf 8265006124671624773776) (lf 141300197744825) (lf 7047258153) (lf 3375485)) (node (lf 128105521160359) (lf 15101206729) (lf 16040960177) (lf 123156577386536))) (node (node (node (lf 12013707411) (lf 139653412798566) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 123709890978005) (lf 140754468946156)) (node (lf 1286173) (lf 33539064504349) (lf 15369789603) (lf 3391803)) (node (lf 99517145063587) (lf 125908377215173) (lf 16040960235) (lf 1490998)) (node (lf 129205167038635) (lf 51132995624981) (lf 1153052362061512880) (lf 139649520484396)))) (node (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (lf 1062946280693907596) (lf 1108003719927611542) (lf 1728691)) (node (lf 117108257235077) (lf 1396180759832092722) (lf 9298154428528259072156) (lf 141304359002337)) (node (lf 12819095707) (lf 106115691405495) (lf 1062975421309026468) (lf 3359067)) (node (lf 8412526040113757855876) (lf 1044949476249747652) (lf 139104127639725) (lf 117657945423896))) (node (node (node (lf 900812294652502148) (lf 138551351017536) (lf 900812294652502148) (lf 900812294652502148)) (lf 167129056116776) (lf 794649) (lf 16577650871)) (node (lf 819742003801809042) (lf 101717107974297) (lf 1008928926708973726) (lf 3547567)) (node (lf 88521223381137) (lf 7084410014100092207262) (lf 8781695141208057757862) (lf 3285391)) (node (lf 1384489) (lf 15906513101) (lf 16040943791) (lf 125354795368476))) (node (node (node (lf 11678236816) (lf 125358687682646) (lf 11678236816) (lf 11678236816)) (lf 12953460881) (lf 1810525) (lf 17114816699)) (node (lf 828750302635262088) (lf 102816351084699) (lf 1153045214564942032) (lf 3375413)) (node (lf 15235063971) (lf 869299194036617376) (lf 128108608659657) (lf 3473789)) (node (lf 8560118009301034123428) (lf 1008921229187940496) (lf 16040730801) (lf 139649252048936))) (node (node (lf 1220629) (lf 1482805) (lf 121510733455517) (lf 2089087)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 1876069) (lf 3375425)) (node (lf 125906229436579) (lf 117111747289221) (lf 16846282987) (lf 1736788)) (node (lf 837765199746654370) (lf 12544200348022960848916) (lf 974899) (lf 109963242962996)))) (node (node (node (node (lf 84122371432581) (lf 117660227125306) (lf 84122371432581) (lf 84122371432581)) (lf 11879702695) (lf 712789) (lf 974951)) (node (lf 117110136348821) (lf 101717107859607) (lf 69825498701911) (lf 141304358772929)) (node (lf 14966841503) (lf 106115691372719) (lf 13208400242012188368994) (lf 3318163)) (node (lf 100617059377319) (lf 1044949476249747592) (lf 16980484301) (lf 138548666662936))) (node (node (node (lf 95117487743109) (lf 123158724870216) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 6376104027) (lf 2056315)) (node (lf 84122774184073) (lf 106115288703145) (lf 6510338141) (lf 3277077)) (node (lf 123705863938193) (lf 1581121) (lf 1908841) (lf 3252619)) (node (lf 162734700625961) (lf 15906611405) (lf 140203773485287) (lf 94569274638376))) (node (node (node (lf 11879456905) (lf 125359358771296) (lf 11879456905) (lf 11879456905)) (lf 3959857203) (lf 68725987057749) (lf 1711436586065690716)) (node (lf 102814874558611) (lf 1126004372998013082) (lf 1153045214564843680) (lf 3506485)) (node (lf 12013887651) (lf 9445602264933327044768) (lf 128108608430249) (lf 3408255)) (node (lf 8560118009301034107016) (lf 14698586323) (lf 17248919729) (lf 105564659515436))) (node (node (lf 1243039678521868309) (lf 11363464594523139899412) (lf 123709890928797) (lf 14093884496544365527102)) (node (lf 121506840682645) (lf 35738221912093) (lf 57731139018789) (lf 3547567)) (node (lf 99517145063557) (lf 1026932878649892996) (lf 68726792478821) (lf 1884262)) (node (lf 1053944579064422562) (lf 120960574963908) (lf 811059) (lf 126455917625396))))))
set_option maxRecDepth 524288 in
private def p2480750 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13942814a7f8d421a6c3dd86410f7929f6320866094f7097c178827f11c6198253cc7470ea929de33a86710b1e167c5164a75870a27b430985388d03046422784b88cff1a042f9867e94e719241664a718bee17f433e4a6f8a0a22ee45d827894db1a8442547138b7a09042f74711827204ec41846df8bf609fc2fe86010cc60fdc3aa86b58e8e1c422fdc6db0dbe1ac435a87550e2617ea535c629062a0a5a534c6a11359299e12e87c294cb17f43314a63895a015a530ca4f00ae297e06e832b05b9293e0f38a4e948b079c5224a5d84a6077a52dc22b03b929661b7850e92c31a644b04a5781be261252ac4ef0a21294e0f582d894a31c1c1d14a4f86520b6a526c2e7104d292e31882aa94930cbc1988056948f12ac317868c926709b44994a4581ba015a521c1eb05c129060498a3f891628f61ee84009477194432b887086370c6418d4a39893e19f251bc7db14461f7a50aca1501a9284616e82e10222284251ac23900ad28ce35c875b0cf928c63098400945f1934516c64f075527a62b289e89457121409d8988942b1eec3da83cf026627ec4f18a1500ad28a617c82e50fb9289e192832700ad28960ee815103bd288e18b82aa9443066c1564a1f833e015a50ec1eb0425286e12081dc94330be417e87ec942f09240be81de942b09044db4a1384e609c40034a11844e015a507c17103b528263118a08941b225c31e4a0b89d6143a504c63d112e2752503c1730519281630f86210fa60e143e64a0382e60a1a500c34b132e0a024ffc57d0bd527f62cc851093f709242d085f093f305e412481de93ef18c419a82aa93eb0eec1dc866c93e7068c0ed49f18c9619b24f7c5b90d15278e02b824103ba077c11689e28e931acc3a449ed870a18cc20b49eb8c82161c33049e986de26fc0b8800713cf021c4f2c3e10805233646685228dfb1bf41a549e3879e17ac28683a0936b25044da49e18c8e198a2fdc3f70bf6198a4efc7390ead27761b0811106b1276e1b7851493b306640ec49d7833609b415649d584ba09f24e9c4e50a8214124e8c3230c621a2a4e7c27d139b22ec28249cb8332015a18dc31b00ad27260cf89c193820c7c4e3c60b055d271611089c38222015a4e0c31f054d227611f819f03b91b0e35986dc8d6f1adc3614723913a1c8a4dfc36f134a14524dec23f00ad26ee3a98722937305c400349b783be07740a88194936b0b0c43a49b382de0a1a4d8c30b05e6209a4d7c267050d26b62d0866e93570f7c20049a9873e0e741d98382934f19bc33a864d1165269630984ef130e100a4d1c59d049a0f3c35385f091d718bc20a46fd8dfa23ac31e49a1811a26124cfc269133b0214144499b8492094c3ef49998b4e19ba4cbc8950df1265604380d293271844339499185860b143fa498f8a8218f24c6c3cf073d262e3fb8181108126261e784e0930f021c003498587c201d2392c7470e49260e419814710bd26060a380d492ff1f242b1884092fb1f1c0a387ce92f70264069497985820b0c3e3497784a617ba4bac593125125ce30a851492e30a6446386c692df0264305828892db0c5433e496b85520ab408d80b892d30d8c20149678ce225962cb88b292c7122c33849618c9619ba4afc8d7069525761ee841692b70c4c1a2495984d202341444957811a001a4aac269000d249e493875a926b1bf449a867c8dd71adc375495385120a3c134893c92a324f4145494f8eba1d6a4a6c6510c31252e189829692931d1c3a248cb91960d0a4a3c8cb0689251627585590a69250e1bd894184d224fe1338006927b05dc0c580069277023449cc0a1000d24de24d8678926b1adc3b1493384de001a498c3dd082924be2458672925b1d84495c7470dcd24a62d283aa924f1d7437b4925890611cc1d54923884e20f2490c6b70dc1247e1ee8410923b15f4330491b8eba1d3a48cc08707c2100248bc40107fe021c48ac019000d244e04c8095010a244600384ef121b14544868510921f119c331490d87760df2485c14500ad24262a48842920f094c098835e920b098418782969207027c14649018c5614842ff829891ff010410d48fd8262050c02b48fb82ca09e247cc04100d123de18388f582d609e2479c159036923c609a814900ad23be272852091db097414a48eb8d6e1d2a474c59d030e1442473c59d0a2123960b4827891c722a43aa48e184be09ea46fc21b042e054c0ff48dd88de236e23d83aa91b30d1446bc6f911ab1d4c3a848d3918e1d02468c2bf06b1233e1f38618919b1c84395c75d0e55232e14a88c98dee231e3ae86e2918b0004002819091871cac29048c1868a1d1445fc7470df522f628188bb8dba22e639c8726916f097413d48b58d6e1bf2459c475090e0eaa458c89b0dad22be2388481075522b623e866c91371ae444d48ab8752125a454c6b10db5229e3238660914b0f5412a85ee91471984450c63d113f1d4444ec7530e85226e3718296913311c41d548978e8622563a986d89127194c32a83aa912305041ae488f8a82153c42181a30f9122360b7817f000d222e2ae81a303b922260a98006910f0214003488588f212341d548819102220e21184351079220642a8425107d21fe21184370f2d21f64248423109521ee2118435107a212443cc36f07fd21de4068423101d21d61438289010a0254439c16f000d) (ReplayFast.packedGroup 6 0xdd428b470b85ce0d0a356c71b07461ab43854acd8092086a565c11501d922be30684ed115e19b2564c3730a291ac636d86dd0d621acc3aa8727158b19942fc850285db0bb45624ac783de0862562c25f11f50746275855903a12b0e36f818303b6144428a83bb001e0df2560c1831371242e099890a957f02c41568abd81a203540058932957702c41564ab989d618cc1c285570a712ade3158294956b18d431b884f083e2162559c503156317e43304aaf8a8a06ea556c8c90685152e2a581bc94ef29dc33783b9145d2aae2578a9095530654553c89704f126fe23a89be832f01ec140418f831e000c0cb4aa5860e09e2551c3bf0aea0eaa550c06d089203aa54fc14304a20b141af4a9d84ca0a1a54dc89f0cc12a660c181da952b044c543c06300ad29fe0c48a1582ea001a48dc60f123526fe1ef8404928f13ac1b785570a29246e1ff864d0c9e1abe1ba83aa832b2a1c29f89bf0f6a06543d785510a9a151c3d187b70f7213ac357842f084a10e43d887b30f0a18cc36f891b000e05c40ce85110b9614d248dc3dd010e02ac20084c908291b7e0c1837b0a291abe54381950f5e151c3dc854d0f6e13ac2a887a3137e1ed429f86af07960f54217842508721ec43d9878507ba18cc48d853503421b7a48dc5b30b760eac46e8057094a04cc26d47bd8b7218b444985330d1212ac1c346af950e06543d785470f7215343db85510f4626fc3da853f085e109421c87b10f661e141ee86330d5e095412086df80ae12b405784148d5f17bc2f885b30b3623741d584a509ad133e2dc862d0bde2a4419384af0d21065654389bf00df1ed429f806f032a1ecc1c28633079e0e5c1cf81c9099e0eac31dc5b309e214ca267c36906d61ec43db84330a9e1e1401787a2839312941f18410832b107c3d884270f0a01bc31d87b50a7e0f3c26787b70a9e1e8c01783a106d20dc436f819509e213cc46e81c8832b107c3d887b5079e109c3c2802f07420da41b886df073e133c0ca88dd07561abc4a387bd12361ea431a82bd126614d40ee82ad0b7609544f1c0ad00ad251e31685b9152a1a6c253868892371ed42138785079e107c3d884cf005e0e7c1d0837106d21b7c0ca88dd13c61eb435787b70626251c3ae891a93c71a9c0a384e0928f1b5c4a384009397048c1a2494780ee02643d389d502c605ac0ec82490f49246e371829704ba100404c87a68d73058c13c46af833a07260038087080106563db85b31236021c0ca8535034606843d481c90bde1a6c3538a7f0f7a1eb418986af0bd61a8435c857d0b221eec3a787a506021982357c6e30535072612a81c900ae04cc06b4195810e00142d9862d0c6a14c420087bd0f52115c23e87bb0c82251c2be85910cbe1e943a886af0df2065411982530f5a0c044dac313068506560ee81d9058606524a3c5e70bd6135412a8241019e029c02b491b8b66001c0ce85350c0a182c31686350f7a1ea44a385e70bd615ec35086a7049207840fa87bb0f5a1e943d5858706020c4c1308a7314fa246c37649478afa15d42c7859102c21eec3d2888d0f4e097418388f711c629f236fc6090c260f841ef8007075606742d98534899f13ac1b7850f0b36163446e83ab081f0f7c1ff406f8f6a14fc3dc85410f6e0f3c03787b30716107c1cb836f0f6101be3da83cf0a821edc2a487a30c7614fc54c87b108661e1401783a106d60dcc037861307c60f941d580070b1a07460b8851080df14fc3da83cf005e0e841b9836b03a201ba205c75b0eba1b5a0e8c60709de13b400383ab0156129420a406f8a7e1ed41e7802f07420dcc1b5839f081e1b7c00380ab128e12b4252840b0756163428884cf01aa033c0e8806f0bd615dc30c44cf899e05142f8895b8482015a4a3c02f079e14fc26b84d9082a1a6c35086a7024604cc0a286370f7a1eec3d689e30f520b0c18987a704ba0bf44a346df82e214442c683ab094a135c26c85df026605144e581d8881f1ed41e7802f07420dcc1b58363073e2a643d884570dbe15f42cc859d0a1a1eec24b87a50886111c2248a15000e256c207861902b607640ed85df018a137a4adc3cf005e0e841b98a990f620d8c3d28a15082a18dc31787a90f7a190432f87510d5e1be44da87a7014a0c1c0678123028e256c3d64a1581561054305863700ea1ea403b80850f4e0c1c12e85fb04f51b7e22b87b5079e00bc1d0837306d60d8c54c87b10a22058c0b8818102fa001c3d387a5015628543dd8497060e110c22486df082a01dc3058074942b00bc3da83cf0cba1a842f8825503a2285254cc3dd06de0ffc46e89e98b1a13b428749bf950e10d43d7842b086e108c3d887850f660f744df87b90a9215043d187b713d20dbc54bc097080526fe1ee853f070a18cc4f680ab1526001c2798539033a05443d189bf0a9e1eda549c02506e20e72545c8b315252a1e5458a870f6927be32589ee95172a2c31e4a958c1e224c23d8a9386d20ffa548c2570486015a547c58f151b167c1d54a8b95121ef430d861f0c42188c3dc87b30f5212ac54587850162105420c83dd070a1ec421787ae951710e421987af0f620e1448f4a898c3a18f2382c0630446015a355c6ab0e0a0e8a543ca87086e1e12543c63d0c36187c3108623085610d43dc87b30f521ec43d783dd150b02c41c284169507097c17282789503)) (q (ReplayFast.packedGroup 6 0x107c29f8b8d172e01bc1d585b30bce16345c7885680df107c215853f08ae120c4c1806f070a01f442e828116a719045a94b9790b22e3e2568a90961f124c3e7856704a62c3a5c6c5ef0be22e261df856f07552e06129824304ae298c3e64b7d8272051c2494b73885e1dd25b8c93305592d8618685af0cf52c0e08d8056955718cc1c28983091e2a8e22284430821299e215877a90df187443745c18c660e140e48983073e2c0c1d584c707a217045b9841893070ee41da8396926f18cc1c284eb0a6610642d7893692fb023c06b47bd86420c7c02b479d8e9e1b9e3ae86e317191a4634f862f0956137c1da83d111262dc2267c25d16c223ea0e7c6e716fa1a7c55181cf08661ef41e78691099e09743c6814709be12ac36cc41f10191a461e7869f097a05945c2878712fa158455584df0bde17c42218690899f1b9c5be8433039e2a8c3de84cf079e0c1c5c0869f097a115c13b82790dae1b643ae87530dc61b243ce8561171e1e6c4c184df0956107c42b479d8d3e0f3c5cb85ef0b7a2e24164878d0f3a23c4533835e972f0f3c1198aab03761e1a533c30d156d133e2ad84ce8f7b0c1c5c0845714ce1ef45c28b971022161c5cccb090d6209e25cbc30715c210bc4208b8f8b0e1ac25c2c16b02ca1f42267c5b90d3e2e1426747bd8d3e155427584cf07961ef2533c69f14ce2e3a5c9c42f17252e5606e8a9097271f244048b9184ba23ea5c7c42f0712107c41e862f09561044307868894cf16d453386d70eba1b8c2178809171b188c58f4a67860e2e3403e828104f605945334b8d860e2e2c0b282ed11f62b84402825b0f520c7432b82dd01c2120c1d54b8b924a1e8a5c0c53f17162e042dc8b89121324242a885470fa52e262da81470d3e2e225c5c53f0d3e1e1c2a885490f261e741e784ce97130f3c55584df0be2110c5c3c3bf0755242648487c897031a7c5c08b8587aa131c513868e970314fc34f85ef04ae2a4451384af0d1d2aae0a3869f1556137a5bec6e708661e445c08b7c96ff110c1d54b7d8d3610bc20f882b105e0f3c31784ab0d1a137c344822f12152a8e373869b039e1b9c5518b7f0f8e0c1c22b8b85065a20643238b7c970b1b9c5518b7f170218c434684ab1707107c4174b81839e1f1c18384570c7e195c5be881896ff1a7c0a382bb06460d6a551c631039e1b9c219830708ae1e443c3869f06462a8c346863f0cae1e3c5becb5305d926f612889bc96f70ccc19a805696f30f4426f4b77816203525bac25106c12dce057805696e3289c3464b658b7e0eaa0e7c6e708661a6c5b28253039e051c5b7c2c506c12da60148068839f2da434d8aa3039e0c945b641cf8d36073c0a484de954712ac20f87968d230efc2da83aa839f094c34d86910996110c257835f00ae16f438985ed039e2a8c11846918d362dbc347c6910c0a1a3a5b7c5bd0d362db647884de96d3094c34d83d5079e134c5b48b6b885e1e4a5b4c2c5144e0d7a5b2c6e708661e445b283cf16cf10bc4154b658d3610bc20f882b105e159c25587131216137a455c3a711551b9e21586e6964b1d5459246f1944a001a373c43310621e6437387cf0de20aec4078b6384ba05945708b618dae1d74371862305312d7e02b85bd0bd217b42b083b507ad1bc637387cf0de219741f5849302721a741ad4b5d8d9206e2458c5610a1d1bc6186831d06462084407826105da188c45846e78d3a0c1c22b8b5d101e188c12e8b5f061a0c744108647052e1b9c37187470eba1bc43aa86d7059a19941028ae096bf0b1432e83eb092604e41ad4499883e2152249c499074a124a5aec2c506462a7c5ae819f00ae04c41ad4b5d8c620aa41578611016202b43468443096d2a660138a9896b72d4c13d4b5989d62ce25abc5490f992d56129835e96a71b6c53c866296a31d743718298969f18dc30c4b4d8af207e25a5c1830a212d260f783aa968f05b40f58210968b07ac0b04b4381be041a5a0c255005a077259fc2a503b92cf6320867c9677010409b810c8e071cfc3814b398c5a16e42994b378c5a13cc30c4b358c0a167c33649c985722722599c41708320f8c25c4b318c8e2cbe2318662965b0afc147470f8e1e0e8a595c8c906892ca62b785ee964f09941464b258afa199a591c1f905c52b8e2728545155e2b8c2814b2184be0b9413d4b1f84ba0a6258ec48b0801073615581cd05612c6e23a845493870ab4155822b13852c6617889e0962f100c30b828c914f0bac4534b15861a0ac2589c28b1623185c2014b0f805e04e406b8a25161b023c585c083000d2c262fe85ff0cca2c1e3938502960b00bc1ce4b03870a072429984f107552b8612e8aa493ab05a44ea48e185e22382366c36515c11b0e36186cc9603092c11d805693bf1404393c9df0e4d2bfe04c828895fb183c27083b307fd2bee325878295f3046407647498e921b32359c6b30d992bde055807495eb068c15446cb8d960702579c181057e0a1a578c18705192bbe1de8516917f155428846cb917e1b2a576c0b305592bae1748ae695d3188c40b47098e120e8a573c12506892b962848ae393761b22570c4e50a012b7e307860515bb02c420b4acb80e62b2a56dc0b105552b6618682a890df187c4374ad781620af41554ad580920432569c0c303a92b460548006951728bc326860f15152b3e0cd82a88e37) (q (ReplayFast.packedGroup 6 0x2eb641c86310d362eca55fc26b14f319640f782da81fb2eb4529820b124a164422b8abf01fa206436dca790db52ece4498bb18b6a1a2a07ec9250b222afc40c82f104be238413c807b02c61e4410d82130276010407e81e90af2015c05681210992131c2f64bad975a294a5d7c6411512227c32f4bad861a24942c88457157e206412f864705e22c643a787590eba1bfc37686e1059a09e40f081630425294e3b9824d04161dcc388c42b09321d1452980b10e220aec1ab80d500561ef25d5c3b5077e17b25d4c38510692e8e2ce8518841701bc105876a955719642b7857515561a2a5cdc15d1727056c30c4b1f84ba2ba63118b929557182c16d42df885e206a105c20b05be144a4c0c2c906c1144e21784f988661e4a105c2df04160fb62178808841719741f58ae916fa2aac16f84570c460974217820b1036191c1788b1908321d3c3a88759090611cc492875d0ea61bfc39d87430dc218f447082790a7e01dc1f681630c06138c27c88410b2a144c1be8045001e040c56580ce841710bc20f883d04ba19741f58b7d08ae082c3d788610c7e19044c0884684172c7c11d824b04152c7e4928591157d082e02b831b04152afe49281ef0cb22afc10b4ae985be2d9a555c2df14a710bc215883e948b18cc4a249a38b3a05f428c42df80de0b7c3b949818d3e0c745234861861201f45ad4701815e12b4209441996321d443ac87530dfe1d0c370819500fa2382209c4130c121062355c45716322e8c41483090d231904331434f8c660e1420c403f96fa0f4401580691346010401f844309be0d3c4c080d700d602922e0c6ab0e01082e06e82d903d6082c586810285bf1a442e0874485b30b7c30882d88e8f18745744745885610cc3cc45c18d2217043a246e382d21fa22e0c6910dc600ac5d5865d07d62df405e824d06ba291434e85c109322aac5d4842b101e219418a88208dc71a44371874588561f9a371c6910cba0fac24c8aab0cba0fac5be824d09261fbc5d58a45017a0d7434e85c110c2115c3a087450eba1d1c371875516322c7c4024a458926291404180fb011e001c5098a52948b124c5cd8a45077e123a5d5c0bd0cba0fac1868a270636170424c8ba91557156c5554ba988ae0fac32e8ba910c318f4215886097531d043a2875d0e8e1b8c3aa8b19100a20945cfc25d156d1266215849894f329e458c4a4589262e6c24783c10206291410b4b9b88922d7c0818b6d808a284a5afc44708920b72531c6210c46203247cc8211052127c40f47ef87a623e236cc0570082040a348c45707d6197435383cf0d221b6412687ef14c602f45be8b9b0b82137c015849b08862db2531c24d0d4e115c13b82c9173e298c0a08ba916be10cc3d0878d0c8209745ad4ba986120bc41ac831b0f55298e1268a62974f168c2f64b9f82920d825cdc24d079e1a9c22b865d017a2df42e084df0936110c4d18b6d971a14fc31e87410e8a1d743a3875b0eaa2c641ae830d167a0c6c41449a380d20f0402084968fdf1a9c12683cf0ace17c42c887ef005e2e6c1e786a70be215f42f78457171a111c224844309be23c411782291346199c21987590f1a1bfc12e86e104f5268e18482f105be2e8a3f7c6a7079e09342b385ef13461fbc0bd8b8d03b2110c1168b6c8fdf0f3c2b385f1077e0fac3f74b9b924a2d7e03e807b0f091fbe1c183a08db31a441e786a707d619743f787db0c82187412e841f08661f943c48b7d09be110c2568a91171a14fc2b3855b0ac218f43df87eb0fd21d040b484e50eba282439d83ed0c051a4635386d917361a44461c41f0fc91b6633b83cf0d4e12f41f5865d049a2d7c36c86231742107c4618b9f1736150426f84ab10b12e9618e835c974724943d54ba18ab616e42f746d98d4e2e6c34886d8973b03bc24b48c3973e09341e78b9d124a09745cd869109be1ecc221830900fa2e341d5827b0ab6168c36b88590bda1d7427285af11852e7e42b8b9b0d212e762da85910bd92e6e265814911e2289c2de868e97272d443a04b5f849a16742b085f113460f4c2498865144e2d7c096835c961f0e1420846c3955e1b0c13e4abf808a03f450982e08a3b02ac20a43db94921a4a0e7c17d09d6144a037c1cf086601bc3b943d98cfa19ec24d851d0c060f641ed882f102f02c420a406f860e115c03788170c82198c3ac86ff0dc22afc5c98b0e972f003c28a4b93860e0fac32e842f083e1e4c3e4883d16fa0aec0b280b1050201dc0684b0f860e2e4a55fc3eb0cba094c217842b0f2620fc5be82c514c71a9c1b0481780de10bc42346b985560aa40568a1e80df19741f585c10d7201ba2e0c61b0c3a1884311886f0f42217440b855b16fa2aac1c280b10b820aec55f8419005606ac53146b9860e115c3a2874b0e8e1bfc3aa86e114ca198c33386410b0e1e84435856111f61f5c162802f04a61ae40ef406f860e115c58787a10c82198c3ac86ff0dc22e5c5cd878702ca18f4140806f00fa05043c24b9b879e1a9c22b86410cc61d6437f86e10e9e1d743ad856704a617bc5c685af08e619ec3c2830d00fa0d6415c827b04ba1e325cbcb0f08561e625c7c7bd05512e060cf82a8961f0fac32e8b7d0c7a14fc215841f00de2154555886190c2152458782c50f9d01be20f853f060e1a9c1e784df08862e345c081650a9e152422183cf0d4e) (ReplayFast.packedGroup 6 0x285c3b74c238d321e0a610c26305660a2260fc28d051e098c1654c1d8b4e19ca60dc5a70ed530660c2828e98130b946044c17862219f2493c927068930561908a90982713bc0034c118df20d0a458c36b1161303e1b585570a1d303632685930ce52bae1888aea98170d841ad83211601302659083111805301e4cb8342945b28b433846e382ca1b8a602c3b30755300e4cb834497f32fe420b4a0182ca2802600c4e50a8a140a5ffc6cf037d2ff632483110c4d2fee0b3850297f302d425c841097ef01ac0034bf5845606ba5f9c6490c4d28e642b81670fc9189e3138a3897e302240034bef8c5615145f6c4e50a452fae3268be98c9e24a25f3c5ab0b2e0eaa5f2c6f9112a23ea5f1c00717c309a4044828897bf10541f183aa91f323e45384bdd870a14cc5edc61308211c2e11a870a97b319c433a864d0c9e16ac1d541e383c61c1a5ebc16715c52f565ea87a505ce1eaa5eac2e905fe1f725e9c62d0b7e14ca07ac463024e03d25e8c85f0a9e1f3a5e7c11500e602ea5e6c60f0801032e0ec80cb03ad2f2e1238a3497930c5c15d8bcb06ae08ec58080ad17912f2e12282c506ad2f2613582a70556181431a82db03d606ba5e3c1eb11220eaa5e2c273178729e41d54bc190fe21542138798977f22543724bbd8cb611525a6c80908721e323d0c7a10872211a491cb4d12461e4a5a6c42508721e5a5a0caf70f3210e441f4af7886e2b1e21a879294f7104c20a86330711294627686188ebb00ac1e980688ea7021c57b474d877e0eec202473f81ba0cac16c40e38476092c39e40a784e60f8405380e300e91cf618d805701ba0b6239cc27105c11cde30784028e6b185c202453b8f4605a43db45378a6e181c29d40e781ce001a397c59107551c7e3238a7a8deb193c56346d58dea1b52360c6f50d810e8e38f83a28e5b1cdc39a46bb8e6e1aea38bc73f0e5d1af639f86bc8dff1d3452846cf8dfe1b3a368c6ff0da1180e3a986028ddf1d4c377470d8e721cb2220c75d0881180e39e860288831c5c22043a38e1a0e8a49bc557126d1ae615e86b894c309ac530487b885621ea57ec47b15f929d63198a74931f187c4c74907858a241a58dc5671681073e2ac81ce958f0f7c58d4aa18b2e2b1a540c5411501293e1358a4e940f099c5034a1784c229aa501c563142d227615c889c911f153444748f384ce280a43ec22511e5126624c887c8d4f08a45a6441981f62a82169c773007e0b4c3538418976b0c8c34e835e8dc3008c4994419885e10ac37084670832206c5da8820974b00a43de48658d3e1d1625584da8dc306543d5874b08321bfc1f886e111c11a9e3b98ba510ca0c5c1ae86a70e892eee31983850a652e963b9886505760c5c1ab486585a61dcc01f8865085e10ac5d28809176a203a582c38516092e96320825d0ece2186233886090cb1dcc01f8ba5085e10ac4238865176b1a9c4c44ba58d3a2e92169c2d30e2310cc3b2402180420752169c77305a60aec1b086a70ee61c44169c77305a62ee41ae46f383da084a16fc5af0a410b4e3b9803f05a62ed45138a670e8e0c34353898905be097c32386f30c8e238421786d709b628cc42342df8d4e262416f46f385e201dc1f88107163203643ac82cf0dfe1bca5dcc42b176f1a9c3bd489b84ba226a5dac2d3061a014c028804116760cf4084807701060364076844f08562ed434f84da976b203c410825d0c8e0bc447082cf0e671b5c376c75d0dd90b4e18d804116760b4c03b8083011e2ed42158bb70d4e1cca5dbc163101e1f3c5048a7f0a9e217a5dacb47000d271603189c4975b13bc0b04ba98bfe140a529c0b30555224e44983ab094e1a32519c49b146528de127823d00ad266e0038a13115707ac16d48918cb20b6a3f7c02b0fdd20e60f68160905316a42ca83aa8e670f542704707874616c4383874d0e651b4e1e784d88d8b253c3a042d382120b4c108406f8da61cdc362403f80de00fc3b5420b84d61f7c15d82910c6e02c451b407b876a2e3201fc20b00f600fc3b9475b883e10cc3cb47518c6e02d4155403f849a00fa355c6110d190f6622384430d1903f61df83c1042d00fe01f845707b21aac320803f01fa19741f5845704d62d7c24b83bf0782086c0b184330f0a0c2403e866311c60a02355c03f08ae1aac1ecc41907b11aae01f80fd0cba0fac249826b16be125c1df83c1042e079c478835d0d3e10cc3d040fd862e0c8c186865d07d622ac24984570d561d3c3ae875b01fa187459e849b0f7a052435383d509bd00fe32e83eb16fa0aec01f835681fb1064414403f84ee0fac32e849308ae0c5c3de803f08320b7a03dc20b14a601ec12680fc8e7702c420940fd81fa1a9c44840fd861a050422b80fd04be191c1788b190e9e1d643ae86ff0dda1b8416788e101b201dc08180410f7903f618b80fd07b310cc3c740fd862e1ef41f5865d04ee00fc16f407b8416294c49283d9157e2064178864704be03f4241806f08ae266c127823d0f8e2c6402b874f0ea21d643ae87530dfe1d6c3a186e111c209e403d81690f2220cc0568bad0c3a18f4217841f0a7e1524415882f126e20d21ecc0fd0442093c186820b08ae2dec02b88390656047c08d86410c3a206458c825f0e9e1d44217841f08661d743a9882b105e1e4439d875b0e8618dc209863d07b22ea25d9c02f01ad)))) (q (q (ReplayFast.packedGroup 6 0x36d647186669b670c6c16d4db1823e112c25c4daf8c0e144264dc1a30c6a326a6d6c31704d60aa2010c17b004136ae31b80729533159454c4da9916619ca6d3c5650a1d369604580069937156464d4da38b2619ba3a8c7bd0ea2015a6d0c26b033e0ca41544bf787fe100400c8bf69b3f123433a4d9d8c2e10426cdc0030016337400c81df0a2a087c27581b49b3313cc0ce85349b2f037c0854ced9a7633b24b9c00b001e25cc1454d6b9ad61e7a6cac2ad02360aa26c9c79f0f160bf43c84d91807a040a6c7c3e1111a185c1454d818dbe0dec6c084ed1b1b12246c5c47707553626201840106c6115c28087270ccd361e201840107720dfa6c2c1d7001a07726c1c17b03bd2b3e1368ace9b031b7c04e8613080935fe1f0806b0809358e0d182ac80e701cc6b1425184a21ef26bec0271af7060c0ef4d7992b222324d9c267136535de32889c69aeb0c044f54d7387760e0a6b8c3850739255e4ab84009adf0c946b6c5bd0d1535ae46a89ea9ad300bc0ef4d67805a077a082c08f008e04126b2c59914ee19bc30685169ac7045405c4d61894e357e32a868c9abb13c42d9853c9ab732cc0034d5984da06a41564d57806a03526aac0d1001603526a9c003035d354600783829a9f09b40034d4d800200140c94d4b83ae017c0ed4d4986120bec41b4d478c822cba576c26f15d9271e13282dc854f271c1534d458cb60eaa6a1c22704560582624c6550c5e3122577c3c315dd26be0bb89ae933b09a4160899c9a830f9c03684549a7f16443794d3d86e22c5a69dc6430afe1982157c2c504a208fc3de8057015a0aba69cc0a9132934de0a187bc9a6b2c1c4f54d278c5a349a677c45d19dd34ce0b58587154a17f433045818c6a1602698cc9d0e8134be211881e9a5b227c53e4d2b94ca09e2694c7230a05349e2e283250d1527ce15e89f298f70e1463d4d25812e001a691c2bd015a0352690c0d7021e034a68fc2bd0346077406b80d3021e256a4e6c40107fe01dc1b189cd050134760d18635057a0aa268dc2ad0c2e23aa4f7c6950c5a27ba68cc5f50bfe153c0b48aa70c7927ee35089fa9a2f09e42ff85049a2b15545054c5d8aaa3172689c48d0b3e19ca688c21b042216440ff4d0f8b6613c45dd4d0d84a60afc0eb4d0b8b6613c429a470589d62ae46378bba8d570c8c318835b06b21aac3824b598aaa2d62675cceb0cc134261c28c809a0f12ac34d86889a0b16e43168689023e1a2a681c61f0a9218f23a4c749037934063a088c7053533fe11981dc99fb09242f445838c86160c3304ce984f633a43314cfb8c82197a67cc9bb0a0133de12e86eb052933d6049840699e718242014cf188b233be322866299db198c33083b108b21c22675c5f90a0133a603b8ce788ae10025d4cba904f11aae08781130d55339628085f90cbd338e203840119c30dc466fc3e1000d3376005801703b5336e045809d000d336620a82ad0456047c19c4cd7830a001a66ac6130c0e2b72669ca7d06262362668c0991625333e2fc86628d571aac1554ccd86020d0a665c26d0c6a06a41584cc9882e104408e8cc780d602da662c393019d330e1dc8382998305940e04cbf812a001a65ec413082e2ccc30b811f0ea132ee0bc8286995732ac2874cb98132100265bc3dd07fd32d627886189967025c201800f01a532c623a8400995f0dc454b4cad8be2179c11185c6980305a46004cab80360df2654c25d11c9329e32784750ce128b65ec87dc934f269c2c7859f116628b2652c64d0cdd2efe5df82989947163c1d54bd7846a2f5a650c097130d327e2cc866f14ee183428749438516250c5894c9d8e56148a64dc4eb0a713266365834a992f185c2004c9583022cb25f4c675181a2fa433849fd8ac627f2649c8050c8e2052648c2fd05d61fca5f1c2eb17c507e611281f89337323c4cd48ab84e222aa647c27301be0b720fcc15903f1256e12a895a929709744a54a2384d6288a646c3cf07412836506827a8e1b1c343744c8b87fe1004644c01906fd321e23784a709b5321639b83b91799160615d87bd05520aac0d589e289cf16042734c8384c60adc1564c818c6e02c44ae4ba783ea05821e6c24f079a2e9a63fc099164d31f61b78c790a2931ee255891e98f3184c201495f92be199a613c5c30d152f8e17e830106061fcc3ee87ab184e06140b98be28a971acc2a5475798e2161c45c87570cc131de3308c7591c609e2639c24d06c131c62c38bfa98df08b40d64c6d830e2e8a635c4ef11d12fc63dc809b17e131a605983e513d9319e044828c98cb166c631c58d075531861f382690c31317e2d7867897e32fc43dc4c5d89d623a2273c4e717f5316e32382f7121d06fe11a81be98b309341694c57800e01140864c558ab6314e31a84f3035214d2613c287051e09a41338c268e630bac17887f48b170c5433d43a38b160e8c39846ad887220ea235c6ad08d5292e1918a4a98a30a643b74c4f89d6155c2884c4d88661dda5ffcbff0e95312e1918a4698930f8c30c4c47856630561b08c1506b531162778516988715841be4c4180920f1261fc045000d30f638887769877253c26d849b0cf930e62cc866c986f2f643ef4c3597ce1f62619c6230fe130c613182b3050d30be12f82e5059d30b61748127068930ae56683aa98530224613c09b000d1c2e188870a984b) (ReplayFast.packedGroup 6 0x115c2034e8d8be617dc44a8ce991aa33a2371cb850dc61efa745c17d09d6239a744c5f3165d3a1e23f8e8587ba21e26b8c4eb0b3a296245ec8bd04f1009e013836d1ae12b0e56188149d071a0420a4e1387ba384a740ca19106e0c1c3ef4e7f813a0ddc2034e7d9a921eec17e87ac9cf72afc1d54e79891622cc0f787a49cef0ffc00c840099130ffc20089f5191137661b88396889b113430c43558bea17dc1ff835508012d4e5a98278978f0eac4e7c4f10cb237621aac07706c6273a14fcbc7070a0a7a1a9c35506a60aaa14fc95d053e14e273ac3e3177939ce02e80309ce30dcc0034e6f8ab60f3c1cb4e6d880200644994e6b89e23762734c8151016122c3d44e6786de101a6c6c8511b1a1eea731c3111cc5399613582ac978f13cc309838513da247c5e3844317ed398e172834495af18dc1358ad69cc3006c1bf4e5f860a22da72ec24505a5396e30f88a29cb301140854e57861a22aa72ac2c115fd36ae1548dab054d394e0488e409ca30114047810c9c9f115c3484e4d82ee062c66f4e4b812a0a3a724c1590359391e4a78b3c9c8b098c15b828a9c8705941404e4184c638d615b828895b718dc56d4e2b890a19d2712c187164d38760bc8b2c9c370c5c1ad4e01846a0c044da4da192422a0a608c1690379150e27288cd0a85301e17e8a7c980302644a147238a821c8a5a3ce010db92a6e33b833a936b26d446b8a7c94d7098453588d30c7922ee0b488bb1801290e54d8d029007097413c473f9b2a368402b46c38ffa153c3e042d5980e07ac107872f0eda05cc36140e383d6083c39780e30e7e290a071c72f03d6083c16a80e310050b5639781eb041e304470d89c505aa05b45a3821901ba38aa16ac2d50ed1386e0f5880298231cbc0f5820f05b20374521ca3710050b560f58e3505aa3892401c5a3042d0b5639781eb041e0b54361c5a304310b564e28233061a28240018a4303d6083c70e816302e6386c32b82d50212040c22b807710061fd44198835100e0974361480398221ffc3fe8e411005304617e8e0d1821390631284e50a8a2abc64e86c69c47388c0814739843e06ca397c003148607ac10783ab0e7203743978a37042d1cbe0018a430e5d38fe3a0829b918e0a4e14d85f7052538ce36e88a911721d545594c079c6628246a1820f03d6000c5218e1b1c0619641198a37075603742d182d904320c344e281630206042403b8c071c7b00fc4164c0785fa301c1404e3b83d61cfc51b8e3583d6000c5218e349c7318d40d4800519960aa406280b89c6f18d40d48ccb01820aa271ac20f1c0538ce0f5820f0006290c0718e029c631f2c01f87c09c5f1f2c2a7884c9c5b1d9421687769c570efc0844e2980be00c214ac5ff0bea0a52713c8c7129528260018a431bb6000c52181eb041e387410c821702e605b471387d5146e037439f82d91412271403b81029c4f194470d4d019a0218f226ec4dd0ef528264008869102a05a42a78a089c4b0b64711c0dd146d2b0e17e8806841f000c5218049041e2b0a6efc19d1bbd388617e8d2c954f1c1412e8aa69a5b34b45444d4383d6350c16c80dd146e000c5218d43158601240f58e02968f2f2c5a34d43841e38846a182d51c351c8e31e8723150138860018a4303d6083c4e28e029c3f10dc3cf4e1d82ea20a410c4e1b84e207ac16d82e1022e083c0018a430e3728dc70145a982ea16a438d4d4383d6000c52181090e7212241d5420f83d6000c5218271009201041d5831b149213d439c8659022e298419d8d43045e083c2bd4e198916385e5f386729c2b05cc4814e1387fe03ec2014e1186d212241ff4e0f8cde0efc338499393260a32706c89511aa299413d4e0b84ca0a22521c0e10cb6284c52146278d8a189a704c6111add381e1bd87349c0b17bc1db85e89c07376c10b4e0191722a026ffc1f50e7137f607081089bf705dc1464df98b1e19d218cc659063207cc16d4bb18ca62ec2621c5170a220ee462147398cb21ce26fbc58d0a2137d613980069be705cc0034df183ce08426f7c65b1bdb038416e48918aea22426f5c13d007a0432581c36106b6088402f8b028a3b0f9428e4b43810a04ec5a14de990d60c4c4084de78b0a11843334de59b2a0aa40b082270671349e31685370a66183427989d11a4e06b26f1c2bb055537860b98cd69bbf09c4279816d1689152e6c68400853305a412e862b0532152c3744c85990a37426eec6eb0e51252e314894a9bb7168c3974dd983de16442d9857a85c719642ba82e2977b03845de4dd78c26143a6eacc790a1d347e52c836f18f12a1631b8a84974f13d45d34bf98aba347a5fbc61317ed2f1e31b8bf8958709c45e34a9995322b0a598c2f716611c16311863c8de7155c38240f5860603d2366c5950de5008612380208a87150c3664d7d8aca35f26b7c69d1add341e3178d0695bb18dc56e48bf89d622fa5d3c271174d319e1348c66981f13ac60748b18b3622c23a9c3e50ea52bb631b8aec9a1f156c6874d158b3234526e9c6a317b12f4e2788bd2814f021c0534dd18cb23512379c1750de5373e30286071b9b089c117857a9b970434083804501be001a6e4c159035d371e303890c9b8b1b3c0dd4dc3812a37060bf828a9b7f348405d4dbd80ba00d26ddc1ef05c136e61b784029b6f165c3374b2b965623b2393c7270cc9)) (q (ReplayFast.packedGroup 6 0x3aee27585551a2a2eec2f385e913ea3ace03383d69d630c341a24ead86d61452754c13700ad3a7e4ad888a8fdf122c67a424f849e04dc3f74e9d80ce17a2389c6570e2534160d485388d732dec35c4a0f8336283a5adc053029d29be2f985f707ba21e41b78b5a8853294435744218bea17dc537441b8842106c214883c88432124210883a99bb007c06b4bdb8056015a5e0c023057a068c15382ad168233744e280cc9533156454c4b798046355406989c5002e075258ac5af0a5e2c5433f486f8ada1c1a3a3c8d50d211c4e59d8a60886312c434640278e26187c5bc87130c3e188c409802710de2f0425584310c360f7448f8415071202d434d8567079e256c26b846f17191c4e38987470c4610cc40548ad8c961a5c34447478e261d1c05e80270c36188c53184ab123e0e145a6471397b61c4c21881a3004e186c4564bf78eb62122452c4390ee91c4e5ed84310346009c05e871309560f7447585b9004e10c40d1861b0aba229246ec4391089229629a8c5309e223745fb4713924616e42af861b0a6a183434d83cf1a0a2294389805697b7187475d861d0c42217421881a3004e02f430d87a10abe0e1453a8539039213c427983ab08f62fda456c8ad09562f6c356c4330d592f6e2af838517b614e2456c621115939b613b8e6d0e620bf440c4e6d9cda20da47fc8ff1d2f0bec17287aa90431a6432586aa804f009c7544247901e20c474382fb05fa0be417287b510c61f9c410832d04d6323c6ef82dd157e001c0708a6102f6091c1d54e8784ee1834307864b0cae28ec41b8731103139b617288269cd320b417e88509b0b20b4172881c91ff206417787ac848f091c2d588fe9783187c310885892cb0c14338866f12ca1f6a5a0c1a31b0a24ca013c61f0efe188c3b78bc11d3210c405e861b1682068c1ee8c69070a157c208853917a612c42798007004e0eaa708ce05075531ee4998618906b0f741f58815100a1ea473487db0c9619cc2d58597106a0eaa625c3eb116636324e5ce9b072d26fe275836f14b226fc4ba46d58e1e1b5411b48718d5e145241ac4b117791f5e1ee8e108e8b0f9430c44318c3a20d421887d70c42188c3e687c306461d1434f84ab148e183c63d89ca8e8b3a74218c835067e186c74f84311d321a7c3a2861f0c4600fc438832314c6204c40584ab08de236e46d86530b7e1a22438c33f007e187c34f861b1ac22d942558a470d1e194c46d8eac8e8b20d474f8e990d3e21c419183250e8a298a438c0bd106a3a7c74c887118792de6219884e8e8b23c43a248718d3e186c6b08b650956291c347865310e20eaa5b2c6210ef121c630784ab0d3e2bf443885c511e12c3e3298eb0915b10cc42448938d5e0ffa438c41109ae0f1c1c4486b8356015a218ce9f106a186c435869f0c3e18843118431102a21b442d83230956291c6b0868f0c1e194c2e283ab11e22bf45878e968863188c34f864b10e212ac7438a4706460c9c192880b086223c402b8b79101121c632588ad0902192c34f867090d720d474f88930c3a21c4435862102d2153c42e8ebb08fa0f741aa48939cda10cc44948ad8d3e188430f861b14c6216419189d11ac22d92449c8930c1e192c329865510a20eac357847b07fd224e34f86230c42224c40a8c4b10b5224e34f862311263a1c52383231015224e34f86210c3621245318eb3115a0c8c2c988929cdb188430e861b0e8e21bc42e887109d62bec7368ebb8866214a736c47d07ba18647368cb6955314ec5544eb98aa2153c420439b870a155c27583e307ca001c1d58373181e0edc28a800d07353ade75a8a629d1f3a3c3314eb58d3a16e44e84eb3890e16944f84eb18b7e2742757c36f1a293aae2458c1c9d1b13bc30c4d278d3a0e142dc855b1a4d39fe12b8e2987a62e325d0c4891cfd20d641a8ba108661f2a683c5b91a0d31ee31087cd0c3628142084ba1906a3a7c74c86210f9a12ac30d891f140a272e21c87c8906b188430f8e9f1d32186c2198439139620d4417882d18f620aa4e5c4390866188c310861f1d3e3a6475582fd174220ec41e884310120f74255869b0b721a3c1868b7b1d1a0f5437c89ca97433a6474f8eab05fa10cc30f80bd0be617dc71484ab0d360f3c26b84df08ae048c33187590eaa22d44908949069609ec11980791742065423f884e9c530bf47144eab887210cc755883b1d0e2112755c4331d5d3a1e34b8e869c53187c31083cf0d3609dc2fb88591c523aac42b857d02d2153c719ce3304f13abe34d86210c3e186c757885110da31ec42d4eaf8c3e186c3258eaf09561a247438eac9d5f188430f884914c6216423e89ef079e26241998ba1152a135a756c5b9109d3a1e325847d0ce12d661c38b5910b138a6424836f079e15841d083971c520e2c1ee84ab1d0e100c475800b00d6028a714c947174200347144eab8b72156c2f34ea9886e10cc4254ea790161ec43f1881d065a123423c8e7a9d4b0c344f74b398ab62ce2751c53f16713a861b884069d3f10dc3bd4a3b85fa0b945618827147609ac30c4b5b8806115c03b8b5a98ef17cc2fb855709d6251c52c81630afa31da74ec4370f9d2f0605e8bc09d370da41d54e998c3a1e0a4e5c9cb09bd3a5e74b88448d571aac4e84e978862214274ac84b090a1ec24d6c845135a1f82749c15103593a462dc85349d1f) (q (ReplayFast.packedGroup 6 0xbf43ea484b94521fcc17387d8907f1234023810c906b32447368800906334542cc837d003622fa410c051022203340068034901f194433747e78e0e19e23e7c99715051ed613580a914ad1eb611a8a008f3305943cc401d86f200723ccca83132e1c2a39bc63503560ca41584713910a041a355c2fb05011a0e145817f1b0d186e13783e501663a0c03a4421856a068c13184f302de3792123c64d1969056e2798d048043008430f877e804f2654069809712662884003402182b6008474c861b004e068c5b284ab1a9e02c415e8d1a8043188c010876e8417037c03a40219d32186c01381a300420c8c15c82a90c223ad2010cd4f1d32186c5b280b10416009c15e81a315da0ab430a861704da2a1434186990e260af435581a31d32188c30e861b048e212c41f800710be0d945bd8421004205ac3f347138a7e3a42355c42b14751a660588d5a8d0718540d18a991265009e01387688417353c5b280b1004e3b1c3e7820b0bef10d43e4420b81623b1c0138a051902041621587ca804f1a0c2fb820b1d32041434f833f0c46009c30d8a630f1a2054255814710ca00fc4058c8711b51a0e1058e990646009c31081050d3e186c6b086830576051c1ad46838d3e2c3c1918797075612ac523868f0b8a23c457e8c3c8bef082c74c81050d3e188c013861b0bee298c3c684ab028e22b426f84db0b7e0ed444c45f78416041474c864b0d3e18840138323148e1a0c3cb4105820a056e311876e820b1a641058e990c360c8c15d86ab1d32082c19186990576056c19f86210c36216c38986110cae194c32a8de30b020aa41d580a91596050c0d48007020a21241bb80970e6d041631085f30bee00fc43081050f651c4e1058eb71d311aae0588de3138202c455e4699841606dc74c8621004e1e5c3cc8d27158d10c600c851482b7082c74c86230bea17dc355871308621a64407815b1022153c0b482790dba22e4281857d12c1056e74c81b70c46056c34246999d32082c34c864b0c360c8c05882bb13a2378c15386170a5e2b72389c6ab1d32082c34c864b0c4610c4341880f0e2610ac4054713948225943d4468385762082218c6ab1d32082c34c864b0c46009c30d878d06462c3c21886828d573a6410586990c9618840138a630f2e0aec35543d98aa21dd2105c6231a9e082c3b78e9916ca12ac05888eb0c1e341a105cd4f1d32188c310861d0be617dc30d83d90e2620bc4038831106602c42a78169041620dc3da8279084222a41b187550cc6115c22f8463105a33d43d647b58f6a201a105c3d90e2620cc0b4854f1062188c4038621105e353c74c820b08420d8c1aa864b07ba100c04b8087000e24cc59b420b87b21c4c41981690a9e20c46a78e9904160d56215882c841718844178623100e02c430d83dd148210541aa87ad11fe12c42438305065a39ec10547b59d0e266a389ca6710aa0f646a781b71d32188c2f985f70f6a1c4c41a88111016203c40a854f02d209e421088a906c61d54744866318ee2aa241ac77b036e17dc41a8a3b139a2aa421a85f7108221140b48c751d11273604984351d7217cc2fb8841108a05a413c842111520d8c3aa8e8e906b3a641c28cd516711c4e17e82fb1cd22b0c73e8e6d1d02024c1968abf1b1a1c4a3dac85507b2353c0db8e990c4617dc3da88351022202c4078169148209e455488a9024e1bec62448359d32192c0db85f50c3602c441a8bd110be212c0b483dd084210544e683630962121c20183ab012e13c463d4835836e17dc41a8bd31552049c21a8e990bee21040b489ef04f20c346014bd381de361241ace990c9617d42fb838519023354751884d02d209e436e88b90a0615f433786951d311ed632e88551a9e3a6431182fb05f20b943da8bd3106a202a3dac84b14821ed25e9cd4f05f6188c74c82f905ca2f4c6c2c435107629043d74bd38c960e145428c8107c63a9c6c287e30ce60cb42d58e7a90ab0f646a7862110ae12640b4854f0c4221542f985f717a6216c17e8279084222a41b187551d12198c3d98c7788ae33d25e9c1690a9e298c74c86210bee2f4c13c842111520d8c37d87ef0f66049c624cea506892f4e17d82f905ca1ecc3f2881f0126122c3894929886a20aa0adc4eb070a1bcc2ab8ab917a6056c0a88c491252313a1ecca6707b12d665428c690aae2ae41f181a912ea001c1b98dd6933739b473e8e81065a266c5308a6f811e007c4c3c137019d1a0e70783aa87b3353c74c86230c42186c341882f100e0f6441646839a9e2d64341884b0c46202c74c8987147710d441d4987870a2a142ab8ab917a606a41cd468389d6353c74c86230c3a186c51d86230c363a641ec880f0d0620545378685886a2022341ce990c9616e434a85991d750f661ee8a9709d602c420a89330c32194c341868507b2332c4c34a3b87ba3a1c17e82fb05f20b9451d8619106a29041358e9696b33a6431186210c3e187430d88491d562d647578c7710b53aae74382fd05f60be442d87b31d561f92765c5950a2d353e013876493830aec47e81ab13812f065e08d4e9d93093c5304b71857a068c5e08b709a9f2bb46a782ac9d8f0af40d182a6952f0dec54b4ec583460aba218c65508610f66201840107b21aba583cb070cc13b0e1bd8ec18312145a75fc4031d7b003c6c34a238162288a67ec55d19f9) (ReplayFast.packedGroup 6 0x1ec42a8853f0c6a24dc1ee829f108a1f8452f87591553393c200493781621f8c4288e2f1076297c3208763126d010e02189d1893222044dfc9bf10ad010e13580430f610e4e42c842b0726213a389c4230e261d9a3dac3eb07ba091c3da84008d0302c41358a85069e1a046d882dc8e271db4135804d13a21c4c3d8877893a31de43a188d50e9609ac31b80b10c361dfc39b8a0914be2744215869108ae28f45544b2f9a321412554c7e31c762cec0038057008a04ac08649d184d61cdc4e887ec94bf1b3c63d4a0984d61cdc42f89d19c76001c0228a6f00ae258606e8aa88e271de4021c26b0ca2297c32e86370162186c3898a4116661cdc1c28057026e033c00f800719962824021404d809a1dea362c18b02ee0dbc2d3c9e5000d083e31b80b1197a1ec406989d1071101363b9820f138201342d380770132024c04b89610d8a049c2118ad9903e30243fd4a6185d22b624b0c63701620f744998cd90555169e10789c107d6013428d85a7072629843b6896111d5169e10789c107d6013428d83930b4e298613182888b4f169c3d6c4230ff5083e4e08a6101260264026851b0f5a2cbc10784230f9a2d6c44f8d02965f09ac31b80b107ba39941558b2f082a06946e4832b0d0212e432d82e08f5b298403b89c10132024c04b8087009a057421186510f9a1fec3d98c17000e1524093863d0f5a1d2c3f288b51cae0d120aec26b0c6e02c41ee8e65000e05744a64c7189ca15146384d0586de15841cb4a478eb222d45234b5b90b6351c3d94a61809a09ac3d887ee9467108c42449ef88561fe24e8c0251265270621587768f6318dc058805d81a6034402e89c2809b01343b940c18ac2347a026c42b056e01343d880c113821fe43f980930c920c4421187a70ff62bf431b83dd0dee28cc20a49c180ee27043e287cb1812024c09387a2938301dc681874b124233523d8c42b056e146c3d887f908461fec1c9c0b107251ec6026842b0f621da44b0ce6d1a061ddc4e080b112c127063a188d50e9622d43a0894f1337266c4e0869092c3146c1c948f182d22a0a3d8c04d08561ec405885a791d6152468187410e961ddc4a788b50d9e169c478853a8f6310ac28d87b10f960e4c475c4230f991ec6026842b0a36152468187410e96253c45a86cf11e21ddc29d83930b4f27bc36243938c6e25741ee8389082a10042018443072612e408980ce8a7729042458961179a23aa0acc2ff0ce616843ec404d856e01343b640e385fe291a026c7690856146c2a48d030e961d0c36788d5009a030407189d10a361524681874b12421b3c07188b502b21fba107c423182d0566328807704d618dc107828102ca14ec0938345061a056229dc6510f6214ec3d283dd0b4e29446d4420f85f20bec3d287b1012e021c1ee8007082a07ac34082e081c7024c58680e311e21f8a026c04d01621fba026cd030e862354026820f13a339f43b389879a8e1e024b2c74b116a1d044a78b3d068a049c3dd420f809a1524681874b116a1b3c478842b041e1fbe21187788f6b22cc3d8420f8ca2146c31b876b149e0564186832b16660e2402b8bdb019e048c4e2805b068a0bec3d883dd0b42100473c8216809b340c215851b009a340c10787b5157e1ddc3a188d5130e1fbc72789648fdf03bc3f78850930f03bc17e8e690fdf36344b247b59a061d0c46a874b116a1d044a7830d0f020bf44e88690841f340c3a586cf18f61daa026c74b116a108c389849914c222043da87ef0916033c1b88369021a00ac003820f00991c4e31b8b5b130e1c4a66acb210ee10566328826b02b132d63a0874b129e22d433e8c8789860d124c3c32b0652015c5ed898694c3048c09b8c751cc61f9440f865114c131ee11a8165037131de6e88a1098eb0be452347cf8f9e398a5adc0b10c6e0e2456e8b330826185c02a8051025636c406782b11aa600d219cc11116b60ce2624c2e905ca1e9a60bc7fb05f61eca601c95b1af92fd60c78afc97a704ac7544bd1943e0a9a5b2c649182d2ce672987b093a32cf4260c4c106891b160ca86c513a12cde2ce8a3704352cbe1358e6517ea0aaa587c2251b911c4e328826b0e252aa609581028e271c4c554415982b22aa254cc7fb0f661f9409382fb148d1c4e32882dd05b603840fa8d1307551b6606f86d8853b16642b08510831f0c443b841598562056416d40438ca2297c31b829d0652015c0c78ba70e26221407080430219063e328818f02ae054c30c83e315320434606804380860eaa54cc65100061234442837d15312bf60938c2d068a2b6647f87f2945328a456c87d905fe1e9a56ccabd05f61e92563c479020d2af617c823506852aa615882db044a06ba54cc5930cde143c2e8857a94cf18d40d18c830152098c15b888d0515295e3208303165d291e11a834a94530d0c1a28235024e1e92510c085197d286642d8007060206143f24a058e961d0c45a88d50d221f54413870b0fd9280615e81a30c6a00bc2af89f303ba058c11982790686096c56c49ef824e398c3b849d18f662ff43d549cd862230b2418c3b9106127063b883111cc6130459e499b90b62ff4413496581261ed46a18b3b14c2183c32c865b080a001c1bb83aa92c31f945fe87dc91e308d466048eb8b4219ca46dc2e50ee122b600388658c6a356242fca1910020c043ec48558f82))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6e03e88b696b323643484b33812a2c764798006962b010c3b74afd8bf234a256fc01506fd082e13980ab04152b6612d8296958f0be45f28abc958308d46664a9981c22b1a538c5390a66054463744e384ca29c414684e302c61412538c2651299297e3a08a3f918e31424e8c3131c7d1bc6189831110091a0649e828c84170f94105439b9b0e006c201420f82d60a02021c0430f0501c613182bd09321bc4439404380e2098c02182bd041e008c0148499073618d40d18c830e7e02a42108006893300bc0118099051605bc0c08cdf1b0d0e6e4e88043057a083c01783890d01083e038826300860af43788873041e0af413186f107361264439c0990516370c439420f93a2083a456c2bd0de20e744d482bd1159083e02182bd00e21bc424c82bd0162083c4eb8cbe93a318dc24c499b8302158c145809512191a0634084988de3021405480d280e31dec3b98043133601c40218a3f07161bc424c84231102305c42c8b5b005e27443aa88571292263a378ca3f0716010c15e84991102024c01789871a421bc251fc043057a18dc058820f0d02275c1c4802f147e270252bc423105d28fe4ca8d2480e328fc0384a478ab22b044f94a3f8086266e3f781a30c6a0af40588aed1d8e275c5bc80068de300bc3784071884601c2378c56712b62a4c3784071933601c250ac02f13a30dbc2b2839c939b256c0ee499b8c6e1de2456ca0f1ce11b160498b1c80e301c43f740a58ace22b2038c043057a02c44cd802f00e2275c05286c512cb1394285c541067334c431e4071808625944cd807107161df401782bd0aca283c1cf839d06e6001c49980a901aa01944e14071805e0af4058820f13ae01c4052815d88562132052c0b107ba265434c4071857a00bc05880d5014a0ce44e280711afa26540ae40a5857a00bc05880d505560a9c30b8933033e105454a8d7c80e3159415e802f01620354135865115ae270c4e280651afa077c1d080a50a1601c430c499b80860af41c486811101259602189650efa0af401789870aca283c003808f1a42300a4c3c0a90106034a4b2c043057a0e2434089650846215a4b2c04312ca0af41c486810836024c2458d81080228c41f089b913f925962b18042917b17f42fc88bc924f0d1437b86f9129e22545388278915b0f4c1cf4681816232f230dc2d5000d14ee03b828080871dec021877287370adc131804d81621ec44328a2080871da4021804d07360adc042809501321b1424c80b1115913063dc89cd10490e6e0218077009a14ec2608835124e10ac21a84230c7a14fc2a7839b0126025c0ca812715b224cc30d86810ffd249e4c3842b0ece024c3bb44c184d613042158435084618f429f854f0736024c0ca861b0ffe1fec68487f68c37049c0498e7d0efe1a0430d883d1ae2215a340c087012e18dc058895d07ba001c20a849b18a638dc58a830d124d0e6e24c884f01620e6a260c26b0e961d0c4c388b511aa27040498097010e1eec3bf87a7000e0bf43488e37061a13044b2453b809a14ec4cd86810a76010c03b87410e96253c4908cd513a11a0629d804d0d02266e24c899b137f10d4211863d107a153c75788569337108c42c46818a76010c026874b13361eb404984230d021eca4cdc53b09311b16215884e8a77010c03b804d081218dc05889c10126025c04383dd1266001c20a849b0a761b1449a819514c22bf437b86f9129e225433e8a710c9209ec3f949358e961d9c45a8afc8d8b0c341888e37104914ee4a684f309de1ffc3dc88670d02153c3a5863c80871da429d804304c60adc3d884990516169e21a84230c7a20f42a786c510ad0e4e0c581770b4d0a7e21a84230c7a24d442c40438a7610d4021804d053e1264211863d103e0e4c3fd883d0a7e153c3cc88571ae21f9249ac83d0a7e153c4df429f8a7610d42158043009a10240588393126a20d431e839b07ba34243fb8eb9053e2a5c499439b8a7e18dc41d8e2f13da0e14687815b073524d60588637086a10ac4cd8a3f07ba34240ca84151036049c530849b0c920c4449a83449337295c31e453b9c8214ea49bc177000d14ee3a588b5008614ec0778bf48a771d0c46a874b116a1d044a780430ece24dc4e8853b106a266a29dc0430e82253c49b89d10e96126452f853a93a31fcc5fe87fa926f010c49b8835085627443bb4a09886a1dd24e8c3dd19ce1d0c46a86910f0124de52089c0808709ac71a80428c372d6c52387e4808701340218a090c361ffc21587f9086a1fdc68487ac8c3703bc135842b05f6108c31e83930a7e153c4e88777053e2d6c44088570eb235c445a8a98853f18d429f861b0f6224dc1ee829f1d72167454b8a15117d27462a7853f13a218d42a8853f04d61ec452b83dd053e25342758eb894af38bc5ac883a9413261c2118a08930f1d0c46a898714ae20024c3c74311aa0bec4c34a098e961a043ff87fb0c6a02c421587f912ba0e14389c4350fed1a0645a812708560bec1a2830d0efe1ddc3bc863504d602c4158895d07ba14ac4a6404388461c4c135804d072618d402187fb0f6218f4215853f0aa21fe414f87f6808701343898393032a18f429f854f0856010c34084991102215c27580c106de22c42c68d8b080d1a062a8863504d602c430d8a09126e38ec340883b1d72001c1ee8a968d030e1456f8680926f) (ReplayFast.packedGroup 6 0x2f8e16a8c291c490566181878506022f8c0ac8c870f1127fe0c48b3691bf16742f840b387ca02cc20a43c18b5e27fa07ec0fd07822eac11488de973f12345cf4cb5870a2032658c7a30f7e321e16a8c2898cf098c15a8288945b19c43288a2c9873098c15a8cba982f10cc5d04bf588f239d25d0c0430ec92e7e2d2867296b319443384b2b88ce2d62418cc391062345258bc4791bf92aa627685109483123450cc5ab0ce526fe17e878086830d040dd497b81220a3a493c8f70b0e36d247cc007012a062c147439386de0e4c4a348cb86de0e4c58b488182c62c9a021c0430f0521de04b89a490e71d7c46a8aa88d8b185414546858dae1d3c45b84c587e21a420b6c16d033a0762021c0430ef512fe1348085051512660bf802303be08cc465434996960df214bc8f711c627aa0abc3df1961010e3b989c102ae030c02141599c162f8a061c2c3013235e41474063924233a2021c0631382010c0ac87ad0ede0c4c14b84231102216c320872f1a4e2e7c06183490c7a29f442b80930a7e15f468f429785fa108c42d41599a521db2061c641196a2e7c31e8a7d0d2213f426284bf124d018e5d089c10132055c1618e0b00c6010c59581590d0a0c4c061802f01ae048c1a286f7118e253c14b8a1711f1030e5d089c102ae2204031c2c301320f74520840108ea12643628a1910e6182c1338bf5082a001c061817f195e018c0ea83890a52077a439c2c310e51b1608984b88d070a2c0c0868289330b0c04c80d701a2008c24c80ab127d1a1643b82c307ba1a14017897b195e02ac4a088728677049c60b415982b20264161828f051205e430b82650d8a2f520acc9bf0f4e298417f86510fb2056423a84870756165c0f78249042e084c0b6817b000e012c053833b178926fe362848b0c1e0f7c4df4c17868a2f9e14d86f697431db4595cb2b0fdd018e06b8d2100c6053a5cfc74f0eb2253c45a8c8716792d2612e88608c37082c30d4b15918e285a514c17d1b5d2866161808507ca02ac069802f14f528161618cbb02f2392c4a04239847237c243ac2c304ca21d24e8c12705fe0d124dfc6731a26328a0abc1570ef52556320831319ee097417e8ccb0e961d643b18ac70cc629f421f863d0cf611942b6854f0745234e4698d02929b0e6c147415782ae1dca469c8d3173d24d66a186170c1e0f7c1f0800705b62e845a445a785b63364170429f89e609c44a641579382010c4df8157053e169c4754627824e0c0c1a245a790ee1eb4189842310b6169c320872f0691169e60b809910b2216c2d388570a9e18f4693830105d61f9440f8c7f02e628641f08401091211dc2fbc3ab0cb232f22d3c5f7103e0bac69385a7128e22022fbc2651c4a240c3f285a70602349a14fc29f0ed10d260ca86270f650a7e58a831302ae26fc4e08c170eda026471f829e848f006c0034157937e270402183dd048e0d243e187d50f820c4c39780990f461004201848908ee115c1d585f70fa2055c3e282eb0d22130614d874e82af0f7410582650cb2240c0b1801b000e38540ab87bf0c32161c31987230fa50d2612386a9138226fc0218349062613043c0872f824e118c5ac44c1862613043978e3f03291cbe04c83dd0802100c1dc8c1708ee1cbc4e8863d1d72153c1d58d0f10cd1cbe04c83dd080211dc20183b908ae305c54b86af06de1cbc21a863d108614fc2c685b30bce3acc2f4472f86261d2c45a872f17fa24d44aa8c5d140925563da818715e2319c49f493595821c2c41347b58fda0bac3ee472f982e21b469382eb17fa2092260c3130f4e13043618d008983024c1ee840306de1c4a1a4c3dd102a1fc404c84010806115c1dc83491a0e1a4440887550a9e252431e434986060bac18087a9100a1f6c397820b04ca335c4814247848e1da219dc0530675091e02189c107ba26fc68d8313182e1ed412383490c7a3ae42a786c310ce026431989ed070a1004057891f08ea12e21a4c12714820f743a58743116a26ec6168be5069208cc49a80990802100c23a848706c61304319895517ce22cc687839b15be086a4aac7e90fba153c27144c18132219c3f584c10a9e2f9c5038c7f09c606140038bc50756029c6e7833a926b049c3a588b5068a1ffc49a8a290ca2056423a84871cd60eaa123cd1b182e0f7454b84351a9e0264200840308ea0dbc3578975108618cc45f824702ee25526a7c7ff053a1fda56cc4750d5d1ed652087a7032a1ee404c87410c661ed44638ad89a3729041ee87f10f52026420183631a3620442a7863d0e961d0c45a89bb1a9e31fc27181630c66274c4094d4f8de230b44024d1b8132341a4dfc0431a3634a447589c11a522c541898c1719ee108c3a589bf10b134a60218b2b1a35349e3208313196917de201836f0bed346e3b78d1b0f0134962a7863c9a370c4c17e8ccb19ee1d6425f86909a0f100c1b786849657010c3b783131656010c4e08a410ede0654713874099cf1b944764cd9822e03aa444c0951111306604a8c1899ab02bc209492d8c92285c496867c919f09cc4674ccb862633dc3b18b3c997b09cc06f8dbb0755320e17387da943b05cc50e4c7b93a218f260bc9d11a05300e0478e58853b0e14319855709d629c414e4bfd81220994105868097eb182c6ce420b8106082a595c12705f62caa5f2c23505fe0d0a5acc30316b1)) (q (ReplayFast.packedGroup 6 0x1d3c3aa841f085e2ad44a789490c7a14fc3bf87e90f621f346f2883c8fd3098c04280951a360c3433d85af18a6001a3dcc7691ac21de2026c04d0f0106e604a818b051501363b2861d04c6305c02687b90fd21d2c3bf876718ba02443b5828b02c606e23f4c2630c7a06542a8841f012204ec6e487b101a220f41458025015224da3dcc765009a1df4131861d0a9e18f43a188d51aea1dac5f087668f6f013430e8c170f721edc048813b051e058c76887e903721d2c31e8551083e266a0dcc6cf046a06e23dcc04d04c6187460b854f0c7a1d0c46a8d750f72221c3d8861d0a9e18f43a188d51aea221c60b876702760a3c76888c2910f098c0488085012a1e9400384f3035205cc5a247b98fd61ee44bd82d5012204ec66b404d8c82098c30e8c1707d6243c3ac8755083e10bc55a88b5129218f429f854f1336013462e818718da31ac421828b06e6221a026c263197e013413187e5107a2f9418682ab055202a40d481ab000e02546c64cbf90b21fac56d830d17c9266e131886710ae210405887b118d2219465f48ad8eca3b1445687d51ac2349a456c7651d8a146c13183eb115a266c3b448ad9d8a187460b8d131b0a146c3b48d61071622b46ad8d9d8a8e15044204d5b8ed2187431e874311aa10bc6ad4d8b8f461f44048813b1aea0a3c3df8ded1a0d344e28d86490c82367441348ad99fe159c68988ac9b0b362c6c287d49b17146c131861d182e3b4c20f842f1daa1ec4042893d050d266e6b081811b860e2c1458d8b010a266a6cec263083e10bc76a80b11ac22b6c3e4832906562f6c6ce4ed58f9a20f40178d589b0b18746b0842f1b093b4e30e890f0eaa107c4a4863d0a821f446b088569da30b5466bcded19ad3b167628e530ecd3b3e2fc85229d9b1d043958bec9d8b3b1432087809d8b340c3a188d5121e1e0275dc2b515e9358e15a86351ac53ade1328d77056a0a1c14489b3002e01b40034b2782f22c9a5fac4a517e93ad6146843112193ace5ed83989ccb09ac56d82a91cca1f32755c8ff0f4d1f7617482ff0fba2982502c6eb142d1f763c787c5140a1f7251fca3f0dad3aa671f8a889d4f394c5998bd49d4b1fec3ff87f71d4702c41a74a679b8610844438a669d3303bc5ea8b3314c1339e3148ce69bfb071c6fe48ad805e22b2699c3071a65354e1808d52925b18a44964b718c6a2dc239fc26b0e7d1ae631886b8960b157c5824a61867e2982511c63714453a3e1da83b70ce9126616184989137008444d4dfd834637f2456c071115933de0108cf694d718a45354d538606354a4d6c6a11359358615b8d60925b0c544964927860e249a410c11b1041108631a84208d330f7434c4b718ab22dc26cdc1831b353a2e31a8ec49c7309b471c47238c3e1c8a052c2b7133d00b601680a494c303bc5304dc38586370a744c65105b93a1e1818e8894470aec5114e838aaa3a2a6b8c5551ae116a627785a891db008447640b38c6e02ca728c1b7121120d619f88348e6f09ac39b415b8c6a056a56fc3bd15bd39261128e4896670adc720899f166522ae64788ab1ca2001a73dc485090211c473d87a49cf32b5c73ac41f0ef122261358651056e390416d899f11122a72738c41f094538d63a088c71c6939ae0bc876a9aa70cfc17588350f6a1eac1618d5297fb1ea43f88bfd101935ce0178dc899d335cc6744e658346216262bc2d518ad0d0615b8ce902c60d026f9c4650b0a197a55dc637157505661318303060205647208e53133e0a1c04a8df30f49396641485109caf16844074295852a1402727ce4b145e26624d6c65d135a1f84326864f1c960eaa566cacd0cdd392e24085ab0ce938de3378671159b383c2c7889887030e04097801b146e2b326cbc7a31c6e365c683847307ce2ef26cbc7a30f7e38dc6588d971a0d2f8e3d98be30fc92fc64748c6b0c2a2fc45784e3b8afa29f2713c185164d365e7138d97009217da711c30319221e9c701c2d502762c346e584730906389c1d5800703de01147118e029c6f32c45934e3585261dba6e5c2d51b9537b606f8e27020d37466e88ded0755389e23984830bed1076058841d10b50fd61fa828092fb00944be4dfd833e070c6fe4e1593ea0e0a6fec5ef0be2163c2e34d678ace256c6b3819f03ad359e2b3895b1ace015a6f8c18113f937960178bf899ff00bc4c680d301620e2a1a3c12312160d1c0d08cfe9b9304ec04880d697bb18cc5ee4d73933e341a4fec6a113f932b60178567079e26343508c8d071636d40bf8d7307060e9c6564db58ace00bc0ed81df043e256c48580af01a936c601480d69b5f2de44994da981aa067c4854d9d921603521a4c6050c0e1a842b18599115e27d41a448af8d42158c2cc88af0a1d363648580d101ae02b45ed4d8b805e15944564d858a36305c1c58775005e26326b0c2630c6e02c43d889d71441244e27b897f1225356e42087af1aea354c3f04d59871626362b3898c9337001c277899a9aa705e44bd490f8606243a4fec599115e27f26a7c45b0cc5350e00b80069a531f5456b8d27883e216a68fc4e50a8a2fea68dc2ab01621f34567800695eb18d457a4d13801600646464d07911a37843df4ce984c60a1a52ac17714a9336600a837c982f19dc19f8c1699970c4c40a4be1850e0a245f080171be532f614489af185132ee578861511d1) (q (ReplayFast.packedGroup 6 0x1eba1a0c3410f4d0d3e444877086831a847158def0b3e0eac2428df882b30c4c188830d0e6e187419f815908ae1d941a7884d103a202c428826b0c820d043fc8e690cc61d544a4863d16662ce21a0c313069e202c188881d04d6214442687650e6e056422b830d0c3a0adc427863d0e961d0c36788d51aea1a441a08ce8869f1d9439b815908ae0c4c30e8677069e37a440a86410f6e1fc417e84ff0cc61ea43aa841f085e11cc2418949101a20241d5863d1a1e150440947b78de2115c189830d04ca10bc40487b706020c0c5af87db0f52120c5e147b78c8218743318cb50eaa1f6c4a48edb0c790d3e30e87650e6e056422b8311061a1edc43488230c8225ec3fe82fd0cc61d5420f842f1292215c420863d15ae02c41e7853f0fa2340c4338381069d25ee188882304d60c3415b804d115a1dfc75d87d08f6f0c443db877090b30c441868263056e01344568d6a8f6f1d9439b8159061a21643db87810c3a09ac5fc845712f61d544a4863d0a82153c361841f0fa6215427f87cd1a1e2e2a42cc7650e6e056422b830d0c3a3b6431e874311aa21643c0897b8d22217c17e8e2290b31cdc30e830d0eca3b6431e874311aa3b5c42c82b7009a0c0c45688ab92f61dfa39bc61d0cee0cfc0218c170f2905660ac877c870302c425683850e6e2f6c1cf404d856e22b4026415986260c3419f876502b20e0441a8df310be2b0c73e8abf04d604ec16a8dd1161a2b521c0c15907021d944558776966709ac5fc8e2e91570c4c1868b330fe21bc440a8cb50fb613fc3d4813b05aa22ac32c865b18812cce599878106221dc4186867704d62fe45a184ff1a7615042a787d30f7e1e8c4e7813b1bde3b2436983ab0c1e0124542810901ba12ea69dc4ff061a09ac5fc861d0c7a1d2c3a1892113762354348876b157e0fd43d1813b05aa37bc620c3ab00923104086836d16150fd60b483f5165d13fe320861d121e119c03e84fe9687190430e8dcb0d8622844874b3386220c343c0861d0c82161c5f688a30fe61b0c568c26b17f105663b28ed716660c041818ad1056e0562568c31315a12cce76b864107021d941898311061a18745a1881d1016099442788a30b0e2cca427c5411c5e3aec4274b438c820c4c30e8d3b0de232d43ed8edb0c7a1d0c46a890f16853b6e29f854f0f860b0c738c02f13f132d6320861d0b0e228c2a0854f10261f0c017841f196a263269dc30d056e3b4c4568eda89ff21843ac87550c02248435a894905020fdc27f863c97db161c4f5816b0eb21d54490872511ee0a042ff83f30a0d0e063be833f07022fb441a885f1b2637cc69d8e7c987f04346f68c3e9be7217c100883510020c0c6e54bed86261dbc3bb83110eca2fb43b84b2f82d22cba6e5c7d90f4e34ee09d82d5161a372a5f6c7810c3a0c3476c863d0e8623543a0894f097a190469d86911be6116c37f871d17da39c43f34bed8c3a1cac1868bed1db309ac59c4ed58c3a18f43a188d51aea34762178844967315042a7854d108634743e4438186263b5476b830106060e043c68ad18de22d0c3ed43819dae0c0c180838116721e521c0c311061a0e0415b88ad009a33a21c0c78f0f121e1416a8ad11852012462085a30702043276bc313061a1e7c4288815056e098c456804d1db13b56189885918af2024217880a96871ea409d80911686315a42cc8590f6e1e54599cb330fc51ede20f87b69ad7209475d87c48f6f0c343b282b71da622b43db48598626187476b88591ad6202476a88149ad70c346b58ed31db7107c3db4ed990da3aec3ea47b786220c343db8ed890b318743cf8ed50f251ede3cb885b10b20adc3db86351cc93b663c78ed3103d3b5e30e885110763b5632085870a9a228a769c263056e2b6a6b5c61d0a8222b431e82b71ad61d0a768c5ff0a0d3b162528bde9d4315b41d1417982f20b2a6fbc45b1bcb11941d14c7d8fb60b542fb800680170dbc1ce839700c200c4006800b18f931d630984f31ab5265e4cb8c7490df29f434883b1087e21ba235ca7d0d22160c1d8846a94a319645284d3582d634d26f0c59b0a1d372632d86189b87196c357451f8ada13a428f4c09824a01e46044da597c61fea6accd590801363604e810c9b0b0f846c34d67800e0b543f54d639bc21fb26b0cadf080d356e73b89569ab339dc6d2472f86261cba673c89519cd31061e585a3188134d62c38d349a37159c4fd4d1389da37da66ec36f0aca21de4ed887718f9335e3288672997f159c4ad8a24997b04cc6914c6d812e3a82635c37b18d5242e48580ce967f0af4195832912b6242c02b8029167e0352635c097080d30ee2758555117e143c0ad824693e700bc4c682bd13e636d41c54bf9857a00bc56b8af51ab12f862b0802506e632325d3c5a11c5514ee490853a8b530f7c3578407012e001c2d483aa9127183c32c865b11251f3e32483130042200c3e786d7024630ea5a2c09719b92b461358abf1ba106ce0fa8ba70af608b40d9499b85d60c043c78e250f11230e01780231b0d108619f86771186098c3b48d6317f2008c2108ad092f70cfc33b88c304c61cfc3d18cbd1b151cfe31a81a317f200a439f48c38c6a024404280950f46001c2ae81a3084205bc6a5873e910f098c0ca841f085e024409d80d10f6202a405687cd107a22346b347e98c82098c30e83eb121e) (ReplayFast.packedGroup 6 0xbc65e8a0f12b6001c0ee80a91b5104a61e0806f0ac606dc3b284f70e6e1064217867f07821a1427f87370eca1a142818e3f032a04a43b646858e6e1d94037856308321dba33fc8090a061fdc4c582c304ca244c145450385361a1220ccb3f15ae2b441fac41f085e20f21e0c76506220c4c186876f1cf21dc21c0c33f0f3e364c4cd830306020bac3c28789190e1e3a1a7c6410eb21d8c53e83c10cf50d1e27e8a7c82b30b0c2b38e7080df01bc3bb4129858635ca037c77d068e01bc20c815902520fd43b2861d0e6e1a843b48e3f0c7a065429f85410a9a107c09d848512f6210c26d84e1107a129425683d5079618cc02b81a11a160eaa1a3c06f02b204a41fa87650e6e0d1c17d82ff0fba19441a788750fb210bc3fb83cf1a350d3e53487be868f01bc20c815902520fd43b2861d0e6e0d1c71f863d0a7e15042a6841f069e26b41e7802f13f60e7c3f583850fc90d3e3e987c9069e1f321a3c06f0832056409483f50eca1cdc3b485030cfe1dd41e78567005e0e7c1a383810df2225420f84c102d61072260c7ff070a1fea1c0c3cf0d4213021a3c677058632b45f38567079e00bc3508343068e08cc1c0467f8c3a150468045038c3a153468044c186860d141198123070326242388b8c869f0f3c35086331a1e0e1438081c9073e0eac5ed859f0b76179a037c41902b204a41fa87650e6e0d3c3c0806f06020bac17e84c10a8215341c085030f821efc3e987c50f46273c658813b05aa2e2c61f450385fa0c0433f44c180de0bf417583010c3a18f43a0894f167a126c281842f0702130433fcd530cfe1e9c3ec8df30ffe11cc2418bc68cff00bc2b382c31ae627e43d245038c3a3b3431e44c18f82365c3e2406f8f02187425e8e3f0c7a06542a0854d027601bc37b86f9129e2c5444a88d5167a35d4348849b08ae0fc436988b7070101be1a1834500de13044f5434f9d5215042a684ff0faa21b4422841f005e0d3c42d44ff89820d9224bc2fb10011066094876e87eb18742a78e350c790e063d787f710361f84421813b01220b546f689cf000e0114492810c86cb190448741298efa1d94094861d02b21cdc33b83810e821d2c3a1894f116a24844dd83650832125c21783f505f213fc1e7897b0f46346c3d243f58a060fd427f450382d60a0403b87690eea0af45008cfe892f0bec21783f50ee91066350833f02d22af420e842f092e13fc4bd88ff0f4a19441358a4f0b42392c33a84711cf60eac19581ef17b6169c17080a90832242a27fc6a10f5e2e9c3f044978a9e1a841fa8502883b01f4355436586ca1db420f87b886cb1a843a189bb0e9622d43a0894f0a9e107424b87a7090a25ec5ec87f70fb20d940b385090afa38aa24bc6a11ca610bc3d783f51d4e194471b441d8e9622d45f286a10e82253c20e83f505d23a64516865115991086651866e883b1d2c45a8be5085e26b21fac3cf0d420d0c1a282330246262426f8471093619fc2d78a8f0bd90e0631e853f0a82153c2a6841f156a0e043e987c9046e1f321c0c6a10a7e0af420e83cf005e27cc65e8dfd1399093e2b385ee825304a43be42379a1e2a14634838507c639bc0ad800706da0eaa094c4970eca056439b84bd067e08dc1c08e6d049e1d2c3a188b5124226ec46a83f502521e021fac8f107ea209a127c61d0c7a065429f85410a9e153420f8ab508421f545f6824e884314fc15e841d005e27cc65e8c8d130e32fc123441d857a15342a0853f111e210c41e80b11781093e3e987bf0f921f3412780b1070a29d4380886a87031db415b804d115a0adc210877e846f125c3b2861d02b21cdc25e84ff04ee0e043a58743116a24844dd88d50f6e04a43dd87d502760af411b885f05aa2c346f6873f19fe001c4228023083a033211bc7d5068608cc11b85410a9a21b45008844846f1f5415e813b04ee34a4194832b00ae0f540148b69008200f43f689b70ace3b52094c2fd17da0d0c1a2806f846e01bc09447b7957a0fd43dd8e030fd90fd62a782fd07ea1a421c0c63d0a7e15042a7854d083e2ad41c082bd0f6d0e063e987c90f9a0e141e783810e7513fe27f876c8f6f2cfc73244ff892e1d9439b82b7009a22b427f87551292221a27fc04d056e13fc3db87bb10da024439f47b7856e22aa27fcd8b0fa9125e3b2861d02b21cdc07784ff10d219041818b2b121e048c20f842f0e9e1d643aa88571082253c45a89490c6e02c41e7867b0cfa0d0c31e85af093608cc29f86d3082a17ac1f183bf092d13fe19f884f0f6e39b427f47b78c3a1fa440087f30c821edc62d47e98cee0cfc13182b7009a22b43f4886d14ce1f52427c84f05f613fe27f8780909f187437188010c82243c3dbc41f085e1d3c3aa894f129219f431e849b0a823a92371c26b056e013445687e90faa21b42ae8b3f1d7505663bb831302b21dba1a7c3851319056618887710efa09ac39b830d062205643b2834f16e6219c1a086a117f21b8c4bd87a30a9e213c17c87b692f71a84515484f8c3a18f43a58743124226ec427486784d61874186886700fa0bec1e78bf90dc60a0444a87430c7a14fc2a0854f083e1f4c3e6889987023a8a371c6a10dc6168455f8e4b113219d2433c30d06220d3c3b647b79cf61eda427c28107e6345a3dbcdf90cea16845468def0f49140e0b48d19165e140c1b2857d1c56)))) (q (q (ReplayFast.packedGroup 6 0x196430c486f8c8218743a08743129e235459e886f0cf5242e31983dd0c32099c6ad48df99c2101a1a3c6d70e9e0d1c13c48d784ce186228fc6610cc60ec428f83a291931a8c6b248af824e0bfc1a548ad8b0e27ac3ac875512421c94768827883eb07d416d47478e8e0eaa455c62d1d2122661ef8dd71162318a443c3a5075216b243ac56311bd21b62c38ab290d736fc06947df90661f7c0b387c690cf1e7c431c42710b521863c78427103d216657e88a290ab1e1c427c4270f99210e3c88825884e20ba1a1c343106e1f7c17a88189027274c4dd8743131d1ffe49e89468fdb06042b181de8fd7051447e80428fd3098c15982a88fb7109c3bc47d98b3617c23e9c967101d1f3e4ac8d068f77165455447b984de294a3dbc56702fa0dbc5d147b59a9628d40eb47ab861e2cc446b86268f4f1abc6f047a59632238c47047a382e2075a3c4c16b10051e161a288c911d91d1e2da857a8e7f0c0c3b34737889e040a394c057149235b2386c8d70ccd1bae13086ea8e03097412f8804866f044419b44e9898a17e427284e90cc6379433046eb956e1c345f746e38b3615842f346d391b21982362c9f50b4a282a0bcc28d02f20a22210ce0f084115e62bc83aa8d6b1eec24188628d5728dc2f645458a8a31c40b38dc50e511a161318ebb0efd19fe32b87828c37062c146450388ca162433344c58c8a353a24bc2350ed110762a7877c88330bac3b843f78cb236ea1f8c10b020e01240208c768783126c3f343658606125a1a1c7b5060229321a0c85510be158c2ce817d0492086c5d181c1877a3362026c3410686187402683d90c79013639b806f009a1a847278365068607043a588b517ca1daa1b2c18f0e6e01bc02686a10b32203a1a4ccab0a210d0e026806f0e6e1da4350859914ee22ba1a0c04d00de1cdc35082378ac2327a0e0c04d0e6e07043b386a1090a082e5ec876a838308dc105804d0eca1cdc11a83490f5e06542a8874b116a1b3c38583430f560c3418987a904d622240e0816506810d2602687370d4201bc2cc8e2a846f01343b2873712f61d9a105c04d0eca01bc39b841f085e082c41e87c90f5e08dc3508df113fa0d2409d848510361fdc0b183c10f9e2022105c7370eca0134105897b032908de24286510ce62fd44ba420b809a1d940378737046e38fc10542378626082e105897b0f51082e4bd84190f4501363c0804d16e504a621787f6809b1904094861d00de1cdc1e78561098a0fdc20f804d06ca1d3c3ac8755129e22d44a48b3d0cf60d0c24d85af046617ac2ce87bf0fca340c5ee87ea809b1cdc30e876507ee107c262806f0ac20f3c3208129046e1074105804d052238fc0ca8d0307e2140c30d8b3d0cf6126c2d78bdd17e21faa30dc2910ec61d7c37588d514fa15f450b8a550de62092281c7ff0982186c55c43f18fca0fc43fd404d80de15843b2804d0fb61ea41f887f0809b01343b6420b80de1d940948561098a08dc20e873707ee107c5f083cf1b4a140c1488e3f04162ae41c2861b8de61c041cf81a717b510763d187c10f7e0fc60488cba846f1cdc3b283f7083e1314037856102521da430d867f07e21a443aa89490ede1de468182370efd0fc639b8765083e01bc2b0841d032a340c09d83f1103e201411b88248cff04a43b4861b083e140c3bc461b8c3a2552281c7370eca0fdc262806f17c215841e781290a061d0c20e87468a07065410588990de6126616a87da883b119422d86410c3a01bc27b87410e86253c46a867b1d4229f21f8c61d08ae0fc43698b210936391c36b43f7898a01bc2b081290eca1cdc18983f7083a12641b2841f0eaa252428187db0f861fc462e8d031025107618886f110b21fca1fbc4c500de1584320849908ce0d94430807d0eb21d5430089210d6a0fdc20e836302c613fe5d1876a89330c4c188830d098a1d9439b806f0c3a1584320812909ee107c24c861b0de2207c0588637046e20946818a430e821d0c4a788d509fe37dc348461b86262f842b087790c3606541058633070a0724737823706d631f230dc7410e86235453e869108b6119430d420b832a340c1058d668c37253c18986410ef219fc3ed861b0f5119fe30e84f7016218dc1d184ff8afa15ac2b68679093610545ef836b1bad12663e184990f89131630e81290eca1cdc262867f09fe1da233fc3650eb222d4560876889ff2b0437b86f90df6253c46a8949167a1a440ca849b08ae04ec36944c586221dc4189806f0ac21cdc3b28129083e131427f83650eaa252428187c3101a340c40984eb0c660e1468788b103920eaa281c6e30f821fec68182370ffd13fe189876500de2ff418687650e6e01bc5f085610c8204a41358499009a1e9c3fd8237041602c431b87ff000e0ac452184ef02a215f428844c5825213141b2807d0eb2248414081650ed11316189876f083e0c3403781290eca1cdc24c816509fe225446a84c5050113fe0b2823516b912661358be10ac21e8c3e680b10c6e082c158800709de0544288859b0b1a3b141d543c1857a02c44eb80d11aaa2c2a094c781078218740378563036e1d9427b812909fe10bc33f88091036140c13087f71316126416189130d8a243233fc7370eca0f0420f806f0d0a140c3bc867f0ed91a1627f876e8cff0b0c0c08db489ff1d94037873716e6106615e856317c2) (ReplayFast.packedGroup 6 0x1dea255c4ab0ef51326264877a87970f2c3bd447b88f61dea241c4830ef51206240877a878f0f1c3bd469b8d361dea23fc47f0ef504ee09d877a827f04fc3bd4485890a1dea23ec47d0ef51a86350877a8d2f1a5c3bd469f8d3e1dea0a0c1410ef51a96352877a97431a543508ba09a77164c52c4d378b4a2d7a69ac25306b934a631983850a71346e2b08d1714b124d616a89351ab12e863bd843700422e8268cc4370ec9345e1b789a4974b02847134b0985823062569c54914d509fe584827e939323f40cf8ad31391222e5d2888a91a309144684cc98c660e146644d158ace35a2687c1ef0b2a0862686c6410c3e15045344d0b8c6a36b2684c56113b5341e32088a282df05bc0ce855d1a1934062b28ac899ff050c6d84cfd843e3a4a67ac02903bd33ae0a1858099d3096c2c04ce1860e15042728d348eaf34643ab4b1b860e161c0b58541117927d60d182b904a62c6c3de89f499bb0ee41da83a0942b0dbc66e8a1502e2060c1c5800707ba021c2014cd9860e161c5a04cbf8c5a16e43454cbd89d61862358c30908ce199a13fc6b104fd32ee1238402996b1ffc046839298fb31f4658c131152132b61608c3c957f061455f4b69870a27ca30dc0950c352b3e2cc88be83730adc13181b8855f16e434440618c9a13c42d9857a80b30b140cd8acf055e0c7c3de8a2511fa01640308b68995713cc31a826d0c31009e01383891901326e12f82ef04f13236328892e990f0c6c16e4c7d98ee34dc1ac4ba5974a27d254fc323153d083e182820e98ef0aec60a4351858a0d444de8c75815a0a9a634c2bd15e92d860b28dc483930af40d181c8855306a45a18b610551317604c8a3c950f0c246a3410f86b6087c0878a868497092c4dc8131160131564ce80068b4f00140f582d50b4d314e1ee86330c31313e0b587229883087c0d64c3f926602c415d8d548f530c147214499900a12643d44a8d861222da500c5bd064a1a3a28dc51b15191dfe500877e9217242c3bf41c983921dfa4fac9f50efd1ffe3ff877e915722ac3bf46c58d8a1dfa522ca450efd30ee63a877e8c7718ec3bf41b38a3606ca613cc3b0efd305e6cc877e95eb2bd43bf4c0f99361dfa1c9c3930efd05b60b6877e853f0a7c3bf483190621dfa5fec51b1ca1291e523877e94e329c43bf429d853a1dfa5fccd090efd2196432877e97eb3a2c3bf4945928a1dfa5f8ceaf0efd2fb667e877e97cf3a0c3bf4be19d3e1dfa5efcec70efd282e505877e82b7056c3bf4b05960a1dfa5b8cb710efd1ce628d873897bb38e43bf4bc79ae21dfa4e7c9cf0efd2f0e6ef877e950b2a143bf4bc19aba1dfa5ddcc5d0efd2ed65dd877e8de71bcc3bf4ba79a1e1dfa5d1cd0b0efd22fe45f877e971734543bf45818b021dfa5b6cc690efd2d7e607877e96bb313c3bf4b4798aa1dfa5a1cc530efd242628d8908839f073c3bf41d183a21dfa4a3c9470efd2ae655c877e93db27b43bf41a7834e1dfa0d5c1ab0efd06860d0877e8a5f14bc3bf45298a521dfa0cec19d0efd06a60d4877e870b0e143bf45bb8b761dfa292c5250efd17162e2877e8b7f16fc3bf45b38b661dfa279c4f30efd068e0d1877e8a6314c43bf45278a4e1dfa316c62d0efd18ce319877e8abb15743bf45598ab21dfa2afc55f0efd15a628d85688c6b18d43bf45578aae1dfa2adc55b0efd21f628d887c835f146c0d741b58a3606d229ec53d0efd14de29b877e8a6b14d43bf45398a721dfa299c5330efd16e62dc877e8a5b14b43bf452b8a561dfa278c4f10efd13ae275877e8717146c1c545c78a36171a0d8c51b03610e2628d83889117222c3bf45558aaa1dfa31cc51b0c712d0612e88f502d62d1a59fc58d0bcd2ce612985630be10b661ae835b048a0b2207cc0f905b12cce0c384ed1d952cbe34e868c96570974506c02114192c9615d8e1a915b05ac4564b0f8b0e1ac458488fa961724640034b07862e09ac16d48178c6e205a57ec02f058a077a125c36106b6092c18d4af984be0bc413c4ad786b62b441b04ad581ba3a22568c25706350d1e0108741068e18f254fc2b904a61a745da8631153e23f470486b8959b008c6bd47a383361e8a562c077012e0a044d288a9164a143a43bc36f10ed2afe04a828c957b1a544f849a184d2268255ac64508b2197a559c0e7075525b6324896c95532c543a789ea927324e41474a8d84c622243288d7705b63adc5878daa84a30d84128835a94eb272447e80cc94d3161c4514a6781321ec2529c3010b0e33aa527c0451b1929361f5804d8866013251ac61101220b04144445f88be249a414c829188921b646a89bb02ce21b2516c3030a9e059c07186f9137623544364a2b937623545624a0f913e199a500c55b0b6617a2301c48906d233d21f7c3ef0c050726017855f03b5009e01782bd0c6e02c4013404380420f8c20881c90962010a4fec44f15f127ee00a83bd070527d62ae8b4115e927ce1f280ab082d27361918ed28e4f1c9c63849b986c20d640a1831a936f35546ab49ad82860d82393c5870e4d0fc6070810b16da0fc24cdc70104f126363298c26931733742b286df1371262601086210ff522f671988bd0bfe2c1a2c5c6490b150a5e1838296930f1d044bdc72b17dd23b618688ec92cf19646e14881910220624aac3dd1b1124961e985ee92270c44175886e921f)) (q (ReplayFast.packedGroup 6 0x18cc1ee8a890a7e13ac21b845708fe11ec237819506161a443a78759118e22d405181770316001c13483ab14a2206c50b8aeb169a20ac0598bb7098e18fa051cd1310e101ae544853f09d602f40db87f700d6115c23f819500f20c24348875912421ea414087e102c6239a035c7f70c660f74544853f09ee100473b8cb700ee01ac357856b1a262e8c0b18151031a356410089cf032a206c3d2871f08d211741d1406b80ee1fdc21e84a514f601ac051800701de2ef440d82f111c222a43aa8a7d08d615f43f08175117d1efe275836f116227a41d587b387be11bc43c47a186de3a144f482e68e0310cc0db87a10e02152454487828f43214c7178a888e03109c21b80bd0d962a242a78eb90cfa215a365c7a110ba19f61ee8633070a10442ad89ca8cd3098c31a86188c7f16cc59f45c18292095c1ae42af8c5a0aba2d2c63307ba35b224fc5c106cd123604c8a06878f19c46db88b2877b30ec48542e788f60ab623783aa84fb28f448c886a820b129c1d540db8b4a246c57d864f0c9a19443068105075609f406d817702e205d4156882d11622d9a156c84b009a1fe440e87cb0f321f8a13ec64d0c9e2bec08283ab17d616940b1891b0ca21834009818906f2062c287853f04fa1874425863d009a1d2c3fc8da1103909f6416842f085620ac24083c70789036e082877315f6041400385a502c6246c328827d055a036c2a482e7030e0ef440e87e3046a1b2c38543bd809a10cc5ea87651a06394c3a086f1118e0a4c641880485cf19343278afb020a0eac003827d0ca2246c2d282ad01b606dc30e863f0c1e18343f987f9031a340c188804d086622c43a08c490eca0e24463894f091a0124586810d142e19f409d87f1093e2b72156c2e70ff20ab43e042e78302061c3e287cb0f7e0b9c02640db8c9a193c1d580db0e01042e026877681b7155464f86690b4a061c57d81b717d62d7c48d864b0c9e1944302860f0c1a15545c586a1077a28ec026843317aa1d946148e53021629c456580db070e12e453d470197d6193432783ab16be246c1a9c1290ff109f613e86a90aaa327a13ecafb04ee1874326864f07562fac2d2816312361944306827d06a60b94541804d112a1f2c3a18da70c7a151c41d4353903a1f14156c04d02fa212a13ec277036e06343548777009a23fc2468bd8820b193c32683ab12362fac5308e2d11922bec6b58625020a194413e87010a92297c31e427d9ad604140db85a50c0a184415680b111922fac5308afb1ad6189408285a502c6193c32886050c22152431e874b1242108c40f825f05da326c13e87e50f6601dc1a942ad85760ab46f1831f1b7d2326464876c86a712346cf804906a535ae327864d07562fac5af8a61123635ac51d4dc3883e1fea6dfc151035d2b7656e87fa9b770f2c2704105820a28ba6dac001000a06326d3c36b1b4d04160828beb14c2246c3068db50ac6143c1b58a3a9b6b2fac6b5c42b14c104165f58a6112360412615c7bd1bc529863528d6a933b05243de499388661e1a464c5a502ee062c5f5891b0c9e19343518675000e0eac4ce8e2d09010d4e085810d15960d4a2d2c8c91236193c326860d13260eac41685a50a2e0dac5b349939236264c57d864f0c9a194430685990a221ddc0268a611096359475585e3185529b63568764932729b4517860d0b4a145c1dc89929b6301345b34aef8d5a1e52536cafb123628bc2d2860d0a2e14441dc853f15de18743288db10cea32b4536863d0e8236d440c8c3d056e2c544034db5886601343b2809117aa178c10d4a6d945e18342d2851707720dac33a891b107610d45364db18c220a1a63ec0ef0145246e32688b3123531de63e8c76889b12a426c444b88961132228c45108a618626d6c45301d936ae1e8814909bd36a61c283969b4b060425f4d99895a015c5ed83d1073d365e61d8d938c660e145d38aa31d3536361b8860907c20f7c0038e9b0b66305a4e5c3cf094a0e145d389ca9b17051c0684d89879e0264160814701a2138408e846f15222e326bdc44308960ffa6b9c3cb08f6135a513c3d5144d35c62ab84eb14b135b61c2841080cb136c03284d69ad7120433a417f82fe02545964c8988fa135c1e785990b9a322430486889ad30f3c2f84c0582ae100425c847c873b0e7c602839c9acf12ac3444d5d9516355e23e86709aa7135c27081130292353e02b8a910b7617ba6a5c14709c12c3e0b28b0e98b30cfc62c4a698c8229a2456c307115933fe19f8e5c8f4f0e943d349c9858a2722445c2c5111531f615d8c7c97430b1467f458b8c52162a4b6c62912d9094615c82508dc70f24371478985f21e22500c69d14011fae02987ea9347158c4d1477b88fa3a52354c6a3174112f625e86a8829b12f40a6414f897a053a24ac4bd0929124625e8490891f12f424743d7897a0f5a25cc4bd097112de25e84b6896b12f425a4493897a124a26fc4df0ef5136626c877a89b7136c3bd44d789ae1dea270c4e10ef505160a2877a829305243bd412f825e1dea099c1330ef504d609a877a894b12943bd447388e61dea238c4710ef5135626a877a88df11bc3bd4147828e1dea268c4d10ef5134e269877a87ab0f543bd44cd899a1dea1e8c3d10ef50f3e1e7877a8997132c3bd44c7898e1dea256c4ad0ef512be257877a895312a43bd44a7894e) (q (ReplayFast.packedGroup 6 0x32720cdc649062230ba098c2fb05f20bf43d787e1108a122c3548bd881cb008c6c1407580b20af429f85470a8220ac42080bf00ea280c3f080e5000e060c56681db04aa256c3fb80ad05f2034c04b8251003220ec09885190856211c63285df09522dec6af40e58a8e150442082bd0a7e01d450187e100b220ac0008b7104de02a43fb82f901ca20ec098884713ee1ae44ad80d3010610ac34d81451a5503962a38541108202a429f8075057a265203ac0bf00b220ac15e80230052001c5b8826f01521fdc35c884700ea058c0be81c50fc20a9c17c830d0262021c4c280d9022e015c194881b04be19241678733150501d60148023017e001c13786b9108e2dc43fb8059105606dc03a813106821aa46b24075815209bc01482bd010e261403a81cd17a2181c07280a280eb00a415e8075022e287c0eb4131809a20ea03ac0a904de008c15e895b0396365408b86091b8e021c03a40bf857a09b40cd8171175a1e8c10e895b049202b4153832b1a2607ea02cc1c7005e0d4405880bf02620c8c0aa817103a60164304839b0732107c21787508733272441d43238262071c1a880a9001a001a0e3c131057a0c8c0e380b10c6e2bb41cc89d71a85071e0e3842b06460af444589bd028e2a7c53a8d69176e12ec22187bd07aa1382191c131033e0c8c0cd80a91a862e82191c19f11fa0af406a42a586461e0a0e3c1c70eee2fd444e88fd02620af42188017073202b44de81dd054a0d5a5fac131057a054451289bd11170c8463a44318862001a0e3c5670262071c3ba888b17ea372c00b8399016227226e5c131038e0af40038155157627225fac2bd15da272621288489117222c1c48c8113921dd253ac1471ad22edc47f87bc939310943bc46e1828e035a218c0a9010e0e6615e8a7486a304c415e81c500521ef415342518c0e10c211fc02f01a904c60988251047e2722098c131084a0d440cf86e1174202a40cd8007012e0d440cf8ba10dc202fc05680570152222c09884090716066c20f883b000e00641cc842307a11b860988351033e2e8447e819b057a03546aa802f17ea001c04386e097eb1094098cbf506a2067c5d088fd033604c444582bd0ea2035469180a90162015c1c5883d000e025c00c8849073210ac1e84751857a00bc014875110792fd61a8819f174223f40cd8131057a372c06a8d5500521d44003808717e9372e1a8819f1742066c05480b1000e025c5fa4ba191fa0af45d089e301a10d4615e83511392075401487bd06ad2fd621788488dc3107c41d44318862371a151c443096d04c615e86e1026207544e482a301a904c637089bd0262348a445cbf51115371666f8d589b7f0514099805690bb10cc1f58afb01b601ba19bc62f10ba1a2403284db16f629241178336991f05141e884de8db3195c0418c8f14920cbc19881370db10676279819d1a512e565ca81069b6f0f3c270477b8ca21dea69acbb71a6936a623e89189b4f0c4c4374da5879e179a6d0c2c504a60d5a11fc23f11f9004608380110211367e4bc8791057e1e1a680c1831a01366627585108b6315b42d84d6d953a209a6b5c5990ce535a65db814706bd353e3548e56961b0ae41298b0d176e0d62586cbb71619320e2c38c829a170ae40d18d0a9a570f5401480690be20f0c0274cf587960df2522c5590292065409a83cf00ae16ec0d08537148a0e1a3a2c2690e89327e1848d2a963b23f406b499f933e306458e4c8382d622f25c0c52f0bd51d4631b87bd17021d42624c5870ccd24e64ac89b3111a24e261dcbb718e530a62b383cf07411fae5bb80b10fd6270a50dc1a114352fae2ae81a31745076e0c082c30006008c56681b903b609040da4b7185863692336c47d0cd9291e5b880a9148d04fe09f805697c70b0447cc9af133e23e25eac50f0766179a5dfc3d50bdd0abe25382ae96ff33d402b46c98602059c11a886d0d9206ea534c61d14d12cfe09a84ad09bd2cc62b3825317190ed626d83b509bd12462488146961b1ef40a4825095cf0e1c2994add8c660e145514ab186062b9a480c741118e1cac4804a5f8c3a2cf251dc1350292015a4e5c4a509ad216631188590e0925c60b58ae09237161c391490b879e0e7a47fc3d509bd239e02983d6919305041ae48b984ba00844b88c109167228459848718ace35a242ec62f09561a3236ec95b0bdd141e40186dd115222e43aa8ab10a0d214e184846316a50ec61d88ea08ef71dec338484b88e212041d5482d89d616cc68989e90b1a19642bd89cf1b6a054c123471f86020bf418182eb0e3d1f9631f84e10fc72dfc26f47a988260ef238fc7fb17c6207a209c0b115720e1420981ab1b311c0601587bd15b51b2e04c82c101a111ae12e816906122efc13c444d8c8e1c9a21ec09905820e6c06b8ebd16250ef62ad83cf174e18cc1c28da915721bcc1cf836b034e0eac5ed8aa3026611321d1c44f09710bc61e7855b070a06546d484e1073e260c6a84195976e052409a8d4e80d710dc21984270e0201ac42986ad10922a24681853f0c660e141e78ba71b520dac1d583e3094a1042035c701084e10e42198437017a340c365861d0c822a2429f87bf12460f74319806b05e2356c1de840104ce2954449809f0afa206c0ca82f70cc21d3c3ac894f162a22d45a68aeb05520acc41542f188722eec3f080bd1246) (ReplayFast.packedGroup 6 0x38743b54cff9c4a1daa578caf10ed532ce6ed876a8d9b1b343b54c739a7e1daa62acd110ed507e610081f894ff29fc3b54bc998e61daa51cc20114712f165e2876a96032c043b54b3b97921daa169c2d30ed51a9e10086a6946f28dc3b54b3396761daa550caa10ed5281e503876a93f327e43b5404180821daa0f4c1e90ed507960f2876a847b08f43b5423b84761daa027c201009d07be0f7876a83db07b43b545978b2e1daa2cac5950ed516b610085ac841b08343b54045808a1daa0f5c1eb0ed50916122876a832308040c8418d8402063212cc20104b107ee10081fa843308643b54215842a1daa10bc2170ed50126024876a8b5716ac3b541fd840207f2109c2130ed5086e10d876a8b2316443b545a38b461daa2d0c5a10ed505ee0bd876a82e705cc3b54185830a1daa0c4c1890ed50926124876a8e931d245444ae98b5e240255bc62f1acd292e507863c943b28743b5483989ea20e24ccccff0ed5250e05580d083e326643b5419989ea06640f8816083cf079c3b5491787ba245a360c6c100fd0846108876a926b0e14319855f033a2da454980068863009c3e587cd0f920f740588bf9196610c44998a4a8ddf201c374c0270f8d1ace49a876a8ccb02641ee8403028e0b043658943015605dc12342cd8a92188c166863c830f061c04c836f1a2e2ccc6178516859b09845744205858230642468c5484070bd43238261156e1b9437486ef11aa1acc1668665040a080c0dd499f933e1daa49ac47f1269371e0a38dbd858230ee61d876a9b5f0f3c2b085f09a2f184c6578d1698a30974628482990521daa589c2c1013224f4589436d86da3852480c5490c46240431e424d84ce37ea07ec5ab0d46093407e8dd29b53337c13786189b471ef41ac4d95894a136a6c1c3cf0ab606526b2c1811d592f562cd8bd4879b0f343b54d5f8ab62ed26aec1870ed52b260c58557159123ce479876a983b30743b54d5581b635aa2cec59d0ed5352e185886c9a8711f43394d2b87a600ac1d04be1879e2f8219bc4ab066d28a62b18a289a53051c1ee843c9a4711ec1d54cf5849a0d725f4c25d060e2d4c22b84da95b3190431183130cf61d8c45a8cf71582302a35ac4730d692ae61e781951992110c26f493789d618cc55c8ba3108a036c5678b8b003620c435487f70e8a24da418cb8b17d22b644184ce584ae17aa664c3cf1a9532fe32085870cc9214e12e8852993b2edc0ca85f109ba12a45484c75974616cc31983870a6d05d60ba876a985f36e473383df170d1b6e36d8af898171fdc474c8e90ed52d4627980068c5718ac5a8499981b626620bec17d0ed506d651281b48d6b0eac24086b49157048c4554bf5879e1a6c26b4be19b7e137a5efc7fd0a9a1fda539c40308020d8c22b8ce48caf098418a8a7287b7195c1ed483181b620c25eccec10ed52f46605876a9743195c18e868a92eb25d43364b7b849a1daa5bcc32f05b50896110868a83ef1a9c0fb82250a692d1e03c820e8673139430f854d06712c8e3e6878719021f2a09fc12f027d28be6df84e092c70f3c67a47d78e8a24fa301ce9d07ad034e0688dbd01a50a9e27981a90c6a2d1c15343c387861dd43bb86030fae28bc4b14b218e862a223ebc6a30ee51e6e21b879a8ef728f43f746038eee1dcc30187d710fe2b6a1e1c3c30eed1d363268da2837b1d2c36781bc878710d43b980ef0d4a05043a8877b0c1e193432783ab091619d4747874d0786137404589fd021107d632c827103e92c7e06d866e963b0f74160809912a62532576c3e107ba02ea54cc3dd1992055c54c4adb8d4a357255dc2c1013200ac58e4a9f86e20284201446b8c4611aa54cc6330f492a0e6b982ad09ad29d604c8406943f02641618bb286a30b0c0178350940710cc0374323890a0c8a500ca99011e284a4fbcb1f1a050e8e08c83a293af10143a68e610519272627782710c3126565478674921f1aa45f4490b8286095c03448df8c86191438446e78dce1b5a460c4a5075522ae24d84d8913b0f3c26f41bd8aa206f2423c0db19791f865db835b0fc20d62087c10f06b11f8609a8a908f5f2edc43847a587ba142a3d1c26d1d191d463528d5681731a745008a3b09b901ce05c807300aa2c8a39dc36f07ba3a14201845700ee1e92399c47d11be356a35cc1a909e6156c694419d8abe0672324c31101a9181e34d8cbe8a170e144f6850b123d17fe278890e8a17047425c440f88ea103a218c0b1190218dc1ee8389196610544998adb15761fac115811f17b50d462b281de86832edc51d835e822b045422a432989e215ea11fc567047d0c8e34b8670859f092468a42a7870e14f2150c53f0a9222aa128cda908fa091c203405d856e098c02e423f805e242a0e6ccaf000d068e0378782833f27cc00340d5918218f2013c2bd0ef2067c55d81a3004e270406a419f839a1de405882bd054236ba06ac1cd0ef218dc05882bd04a224cc55d819f034603544e18057047e047c1c4873a81ab00a40a280d484a31de40e6863701620af46aa8b79028a0a844e141cd8ef218dc05882bd15b6185c0e68933082a3554256814517a107363bc80b117be07340e9c4e50c3e142a0e6ca090ef202c45ef8027057a2b6c30a89331a0205720e5cd2317c103c63a58921116a1d043768e63033603c459041c7809a21220e2c7410bfe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd560f3820082bb03e40478617017a1e0c2a5806e81f304dc5e9813b025604e4091808f04ca09ac308860b0c2a0ea40f989cd0af605741aa89cf18ca299c5dc822b043e03e42ec877310be099413589cf0752182c5d884bd07b612dc51e84979866125c2158e2e986700846194497892e1bf25d8c3a70c2e182c05e8bb10bde1e0c1eb8caf00dd17662be853f0bb22ec43c1861d0ee6217c06a8d0719952ee613286110c16185429a853f0bba17641188729061a1e0c30e877310be0352533c60b0c2a06842ae853482f701140bd498d9492263252bc83305fa21a21aacbd303e6184430a89cd0b1e15ea11cc42b078505765e981370c160d543c18a49131a1a545e981f3026e0d543c18a4901f2023c09d812b0752182c4e683db096e28f430886150af609940ae417b82f608e20aec57d07521644632815d10d2313c400415d8eda2c6c0ae435597a607cc3088615139a15ec1d4813b027202f452b8c6500de0d5252bc3a9025604ec33b84b917a607cc3088615139a15ec09c812304ca09ac30b860b195e0e2448f858f0afa0ea42c88c6514ae217c53387f1189e2042533c42319a6216a4e6c5b717a5240e2e183da813f027c3b3487792061d9a332c7c9084a10e43e687870cca34a2280c0991b72393443b43af8e86235467785831376161c1d7866108d217e424f850092e302a406948d987ba36e2414c2b714cd1fae1b787b31051130e200845708fe198c26188d886db0e5c1cf836d1aa11c0613189cd0c6e1c02377ca911ad10abe157878289231b5c2488d688dd313dc3c183eb073b280c3b9427f805e159c5d38633070a010c1ce41cb82d613dc3c183eb14061aa40e58767177220dc3208587169209fc403854f083e1ba20e5c6a909ee1e0c1f58a030fd62ee425e88371a7e1f1c09d8ce113d61d644908971100e1bbc15e8425105600bc0e547eb8d5200842a7863d0e961d0c49088d51a661e02107c07d041d1c0638087ea9c0704ec3b34dfd960603426fdc24506c1088673682211cf9377e22b8463080e371604987668d6737143b3422188fe0b543598d5919be02740228a4f080e04fc00d82209ba7036c60e4d9588e23652582c2f91ba5279e1b98b0493170dbc4f3898a93b305c44ec4ceb8c6633aa6e9c30507861d9a667c47f0ecd278e6df80d701a200a44f14c7f8d5207c25afc1a503ca2eb213fc30908ce01f413f4aed82f20b2c5af4035806a0144576499f9b0636da282c2c1133d05060a0876681fb374c07e420b98fe382c0b18ddf041610041b18457199e14126fcc77102d2326a624c33f058a25e43e04b1385ee278255dcbb714761c6a0f0c1e10cad27962b38924934b2edc4d287e08e33099c746470386de02644f28b1288db014c55d43af860231221b3c3af06ce127c381871908da0c042c14ddb87be376a21fca7d0c8219ec52f843f076119b634b866c9bef39f46a78e969787167445f4b27964e2f0c49d4df387ba27b2675c19d16d2001a04ac095197b008c06b43e587ca32f2482c62312092f261248870946b2edc66448ed976e0f3c1b08b3f152121b61178dbe90bb0c044364491918e23b2142cb3b04d633aa105cddf050a100a07ec5a10cde269c3bb885d0ee637cc4d385a10cde1934327820b01fa1d941608a3509222f226f9c9a7189937b63958bef0ef9239e47385ea9bcf059c2c3830b145520a60ba88289bab01a43de4d058142375c30a8af099db09a40468af096bf028404688f3000d2b5e6108c31014202340b98006928b16ec0d089448fb30f2c3ec47a1952223222cdc3cf0ac20dbc68287b30f4227a41d5838b0b362d7a568c25d0edd269618d814915ad237e6768de711bd13fe2ce84ff0a1e375400b89a4937337b456889b89be3168c1d54ded86b632c44dc4c03804e203236cc0e10db20b5460180069bcb1e7c2198850836b06d40ee4cc38eca1dbc3b980590ed107b627a81ed0af52c262b18d1280330ff400c8cc2957f281c55f82c1161225041444abf800e20641328abe9837357460d85169bc31cd411384049a7b02840c28d3c9bbf06140b98cde9bb7183c5d285a719bd089e5038227051933d62cb83aa844f061466f4221844e088410843bb87760efc1ff476b918a12fa0c3c1870ed50816102876a81fb03f43b54a2994521daa38dccf50ed5080638d876a81cb03943b541f7840207da039c20100e50b3e167876a878f0f1c3b54b27964e1daa355c6ab0ed51b6636c876a943328643b54dd79d861daa246c48d0ed5353e6a7876a9ba7395c3b54d0f9a1e1daa125c24b0ed52afe55f876a983330643b54b0996121daa5d2cba50ed5169e2d3876a9ba338643b54bcb97961daa468c8d10ed536d61008db4839f073c3b54a7994f21daa0b6c16d0ed52f0e5e1876a939f273c3b54c5998b21daa5ddcbbb0ed52f1e5e3876a97db2fb43b542d985b21daa527ca4f0ed5221e1008886918b080446243f187e21daa6e5ce170ed520e641c876a90eb21d43b5434384020d0a3efc2010fbd05e60bc876a847308e43b547d38fa61daa3dac7b50ed51eee3dd876a9347268c3b547b78f6e1daa1fbc3f70ed505660ac876a8b5316a43b54d679cb21daa520ca410ed527fe4ff876a987330e43b5485f8402217a601cc030ed52cde59b876a8bef17dc3b54d3f84023a025f3cbe70ed50b5616a876a9a23) (ReplayFast.packedGroup 6 0x11c1d5401f811e32f2008c08f01f20574004801d003e1e0c1328781002215f401e897d06a6190413582650402057407c808f060e29f43ac8921060e096c45182790a7e035c011841b170900f6008857d011e03e40ae8009003a007c3c18781018e019c135826504b61b64183829714fa1d64490827902c62edc1638b09106500463c080c700ce00f404780f902ba002400e801f0f060994308825b0c2a15ec16b80110206004c00a851702762edc3fa413b852e00fc42640c780ce00f4132808f01f20574004801d003e1e0c1d483a70c22096c30a848f020e0b5c2bd858d018e200442881cb10d1031e21587f9052e2132033c08f01f200741d483a70ee6088c1ae8067091e2e52033c0f9003a023c3b9822306ba031c12180f9011e088c1ae800909be019c1ad82c50faa0994400826b102a09c462083a70c16185439e85750bca2f845d18349108a0a6443440c784d609940ae8009003a023c07c801f0f061dcc111835b058a031c3fc880b0f9605945f440c7811e03e400e877304460d7412180f9003a002413284db007e2f8409440bb95220d7201ec08f01f200743b9822304d603e400e87730b5e1dbc6d085b312021da200fc2710c22182c1aa868d0d261a9c2e1877307520e9c34f873d091e37aa00ec00901f2023c13886170c22182c05e801d0bb2007c03780c6803f007401e847309060eac135826502ba007c3b6861704e2176400480f9011e1844305825b0176031e3c183550d361a3205dc33f1a7e013424b8183161100f630b8271003a176400480f9011e185405e8bbd021a011c0098015075600f42c68516807b185c5de810d008e0eac01e860b00de1e0c2da83da803f185c138801d0bb203e40478611017a280441f848506460eac60681a2803b03e4047801d003e122c39a80150219007e07c801d1402023c41f83ab04ca02f400f878300de1d34354876c803f03e400e8a01011e20fc1d583550d2a152a00ec00902ba03e4047826504d6184430580ef0eda007400f878306aa1a3434985d10baa10ac21a876f107604ec01283730741007e19f8d3f02150076132815d0eda023c21a81f28013057407c808f04e20994135861704b6185405d833f003e1db400e8caf0bb2031c00a80090e6a115c16840c78c2e09c400e85d9195e023c07c801f04ca05743b6825b021a115c06382d1886a19ac42241f38c2e32bc3948844818f185c54b4009811e002200ec26b04ca02ec19f815d003e1db404780f9003a0d5469f861104b603bc3b780c7027607cc434816b154e1504215860683e707cc3038cd90ef907ce22f877c82770cfc69f861104b621444268c8302d623dc66c8587124e153428388a90eaa181c55a8366818f09ac0ae801f04ca02ec19f876d003a1dbc69f80f9011e185400486110c2a0434081844305ae319406383790e8d031e30a85170a1e058c29f8aa680130024009801501ae14542b182c6803b007c1358265017605743b680f904e2185c12d86150f060cfc69f801d011e17641d18103002a100a00ec08f017a01bc02684970306158c011801d161214541d580150e6d007e05d833f01f2023c132826b0c22185405e8a01107e0eac00f80d7058e163c497866f0d2a1e0c03785631695007e07c8a01011e20fc1d5800f003e0024086810312c212141d1813b00ad02ee07c808f0ee60f0c11180bb020e03745db87a08177023c07c877301760f0c3148473098e132420684bb018e07ca111c2d10635031e54889a506ba031c18d803d121507ce23984830756121422b826b04ca1e0c100861702ba03e404786110c161854067841714de00941c4831b00ae23240f98223043e08cc2bd85350afa14fc3c1863d0e961d0c36788d519f6200466087d4881b023c08e89610012033a05dc3c30ee603e4047827304d6182c1aa84ab095e1a7c05d88c91742088c5378056878710ac132876d02ba0f0c1358273011e03e43b9862904e218443058781081a007c004810312c20e8c6b78056881b1dbc3058615086a033c08e80bb081a1ca43e5883b13ee156c29c8c6f1abd1ca630b825b195e325c54b84570cd7249c4204629858a32f22ecc47f1ab1152e3088aab0cdd106e30a800d172d0d5652482d185a23642151c7f51c7a20da100c0210c521fc20bdcd1d10a104ee1d3805305ae1124308860b0c2a170c481898d027615ec151866b1c26123a0aec045011e03e4086810308920b5c4b082008277014c48184c9131903e65e9835502f605741aa8bd3027203e409d877d04d609943b68d3f02d6106c40a8541154d106e1328b1b0ed904ee2dd8a6681f304ec30a813901f20d54132876d011e008c0c1801d075634045e9860b128a158c1c48d810086106a00ec0470039057609d823901f222146aa8137025605721aac3550a9604dc09585d902bb1ca40ae485f94820eaa394c6110c161a5439446d984ca1db22ecc35501f218445cf83ab08f235aa2a5c1390ee50d5609c87730256048c132825b06aa152c02289fe8a97217c3b68769132e23ea24bc80b0f960c4c563435582ba04ac09d813701f22f4c091826504d6182c2de83db0a96040422183550756122424b454b82ba09ac132813b024609c430b854b0db2356424b454b8c16057409b8bd30b7a0f6c095813b01f2048c047826504d60eac25b8047147a0d5424bc85f092d)) (q (ReplayFast.packedGroup 6 0x1dcc65a836f13d213ac4588bc714b215f44a381630c820eac1ef8225060e19843ac853b1b7108964a384eb044a0a4421183230ff618cc5384225886e251c1b784eb178e22c44f483ab07be0d543c5878d02ee08921aac3df128e1c0c43c8caf0fe2111c0c686350f4508e600d82390ee50d4e03e846706930c247064337976e267a191c423098108e64e0823885270f4c672423987b210742a4853f09d62edc1e78d8311621f920adc3cf1b062edc1c287a9073e13840188add1cfd04c65db83cf0c7e13ac4588ab9075501ae23c87668037153c3be801b047201ac16b854909d604c413b815b1ae20dbc4a38ac918ca05dc66f8225927619a4223840482b715242a8884505a22e2c1128ace8263006c11c806b05ae152431a84090aa214fc0988387108a1fdc31d86a9106104c66b88c6508461eca035c01b05ae1e0c320854909d608e431a801b081218742a8853f05260e1c098815b0a6618ec2d787a707560f7c175881b0622244c33d806b10e632843b242eb84d63722149c4230f7d08e63b7823900361e0c2a4842306260a4c16882eb0022200412e8ac7178e0b5a175c42305a2152465a82d685a3154414fc01110890a4e3c18313003608e430e85490c820a7c52f867b09420b441498e010ada162438342d1853e108c2a785490aa214fc16882d7883e1dda168c31309d618743df81310fee097467b8ac70eb20b5a14fc3130a9215443b188b519ee2b0420f877705262f1c3fb42938a922eea11cc01b0f06153c2a48551067e14fc0db80c7108220446f48423002221a414f876505d61b0c04c8239125a297c41187630ebe099445a88d515820a5c6ed840084730a4c211801110d20f3c19f80c70472182416842eb90d2187419f8a5704ba33dc56387590ec60b5e21f869085a3184c320861d0dca24ac46a876114be19ec24d85af0a6a0a5c26c8c6d1b7e069c66f429f9c7e01aa11cc49b08460044434833f018e1b9446388d50dee2b0411c829788ae11fc39f869084730cfc20084d90132024c09187fd1bee1e1200dc7830a9e15242a8833f003608e418981c70c660a5c063884107ba169433e850b09362b74149892d1256208c3b08a5f10d22a6414f8916852f1e0c2a484eb003608e40e386330aa214fc0db829705a20e14538894685a30f7427586330f0606dc16882d7108a24dc5c58599159e0dd45388cfd1d2614bc47342d789d60c4c320872f02621d9c21b8765012621cc2618a5e85a30fac2758783002221140988ad91b4e01ac21d87150e5a0b442d88e0085a313ac18988e917861fdc0b18ce710050a5e2a48551036e1ddc21987650eea10ac1de41c78a9e15242a8853f107a215c14b8777038e1c7c42d829d8856004214bc4eb17e229645e3885b0afa380200dc01b0ef1072e23b8766809b0dbc44c401b8a9218d42a78551067e14fc026865d0396036c49b8b8b159e054400d824712660f920e5c6350f06031c42083dd039627b42d286b90f4a2db405a8c05122a103a026c7830a92153c2a8833f009a031c42083dd150a1e6c33e404d8f06152429f81b7009a0f7414b8385150a002a14bc783009a0f742a484eb0c6a154429f8845052e0a743fb866904c60a6440d891300d620a43b2429994a20a6214ec4eb036e09dc3cc881b04d620b462982998f4e351214bc4eb02621e0c474859d178605d43fb8a0b1bae058c4998c5312ce206c12f891316a601ac22b89170f2504c60988296809b152427585510a7e1ddc02684330702096c42282fd052f0c04605425b8c6a0e145b48a8507c6319461342398f06153c2a485510a7e06dc404880d102218cc1c284eb0de60a74538881513b61ddc02682eb06020c0c24c42258036036c275836f0fee05dc003826918a6108c41e400f812e0aec5a280d70b02003c5884223860e2e42100c1ab0a6907f61b98bd883d3333c51e401d83d215ea008c0110eca072c00e86ac83e72f742dd81ab03fa08c200ec01d08e21a841e789cb039600440aec15d0ec90046350801d08e200440e58147199236541fa839883970074327875100231a8400e864f1aae00420d1ca030eed057605e842717ed00763508a8f003a11f433a410592ba248a00ec01d002300442cc86a1163d03e61ce8776802300443c180c70dd21dda063c83314062132033c5410a921f4200ec067003902e66e1877680cf1a842c78ca4807b051c5b7401f989235a200ec3ab151e2982008c011007a167c0828067003e1a8405c8a270039019e008884a807b00444258abc803f192c350801f0cda00f424083cb166a36ec0338dbf1879019e2de82250bd900f600883ab003e11c455e401f8b3e004400f810510962fd200fc59f00220414008864b0d4232243ba8425085e212c19b8848803b1a3c2e689f0802316d42c7864b0cda1ddc20f864b0d422adc3bc400984e609c400380090022007411c4011803a00242428b590d4a1dca004c15d011e002430b82710bb2099421a8617195e07cc3fb4009803a002407c808f04ca004401e801f04460a8a00fc6110c16002400f808f01f2004401e8265003a2cbc1514047902a24043ea401f811e03e40048011007a007413282a300ce007c0234067858a0994023c76d0f06023c07c8009002200f400e815d04b6011c428842b01de1ad2023c457060e00fc5a981650f9500f630b8bbd021a) (q (ReplayFast.packedGroup 6 0x1dc2362c7990ee9166600880db106216642aa86c50b660fd23cdc2530f351e8621787768f370b1409c83608f3310d400847918ab624923c2c2e50ed90cae0f5832b0b4d1e0e317840d1261042602081088aaf156c6d2400b8f22229421984270aae1ddc417838500151d9e6e28ccf080114960f6852510711d8e6e28a3c813b027466f4117865e0cb40d640eb83de0ea41fb82db022e03aa045c08b013a001a3b0c1cb13551d46196868a8e9b37143a3cccf080d1cfe4718a8c8b4f07ac2d380e105c11cf622b8de7199d1cde08e84b88e6b037c003472d81be0fda012c025011e035a394c4f10b7e1a2429e840d070d1c7e0b1816b0f6a2f2c0d08b7e8e2b0104034432b8c1a0582090c32b01ba0482097c4db00ca04bc02b470789060eaa127c95b049d1c062c886aa8d3f16441d546778b7a1a2a0a6c3cf1b6e159c26b811305f2256c5948e9a81df03bc0a6414f81de053a24ac0ef0929052e077814a892703bc249404f81de013a025c0ef009503ae07780ea81d303bc074410382061d9a084c1090ecd04be0978766890b12143b3448389061d9a239c4730ecd04ae0958766825b04b43b3404180821d9a080c1010ecd0116022876681f703ec3b3408f811e1d9a04ec09d0ecd026e04d876681ff03fc3b3413d827a1d9a09bc1370ecd04e609c87668917122c3b3408381061d9a045c08b0ecd02260448766812302443b3404980921d9a244c4890ecd0386070876681bb03743b340df81be1d9a25ec67709790cf633b833c8c7319dc31c44b98cee12e225ac6770969171e33b85c6897719dc25d46898d121e0a346c68d0f051a2e34587828d1f1a3c3c144af895e1e0a34ec69f0f0516fe2df87828b87170c3c1432f865e1e0a198c3310f050c9e1938782864b0c943c1433386661e0a19ac3350f0512c62588782896712cc3c145c58b8a1e0a18ec31d0f0516f62de87828b6b16d43c145b98b721e0a343c6870f050cb619687828d2b1a743c146558d2a1e0a316c62d0f05194e32a87828c63194c3c1462f8c5e1e0a309c6310f05141e0048313155a252a154c26d05510d9e137836688630aec21842f585ea2aa227ac0090a0d06ce27a81b285f7000417d404d8c260132110cd3f04411ba62b087be877b1554416425b84b60ef2372c307161d16a61f085a88d07363c34142f18cfa0bc236cc0db12e91ae615e89e28d6b0adc38046a18a9e1da234dc1751acd1a0630b868083b7158c0ed44138aae104a34bc6410cf51a4e1838c828cdb157c6c6466b80121e12325c009154d18fe32d88ce86531964194425584aa2792314c17516bd025616180948b4f09c42d3460789d62b2203ac075121102fe2b180be86a306041a842a184a61eba00dc2a10035180e2aa863e8bef157450d45d989da34ea2eac24910e9170600488028b63337c4ab437589da0dd22d5c2651bb516562ce8a288b030aec445456d8c6a2faa2a5c63316d101862c780608a7718dc3dc41c3838633f2253c011106d11fe2b28d64887f115c23f873f0ccd105e30484c719150fc63048cb8869f345c4c542fd804e303c204838685f7021c4b8413f827e1d9a17cc4a70f050b9617284330eee10dc2cd88a4816b18dc05a84ad08290b9620b877c85ab22d41a74093812611d43b285a1125e335c16a40939ba2353c04983ab0b561d9416ac767086e19b416a87828127353c6e8876701261e0c3b282d598121dc2049c5971a3219b2037c4871431002617c82fb0ece26fc0048c3d0916236c3288c8d00de290467a406f85aa336c1f84009937e0bec3b382f9017a0024020813701260b543288b1705fa0e9c2cb8aa10bee323453f800700de023c3c182e5087d0bf617d8767001204dc17c8041137e024c58b865110bd0b964e08484812704dc0208051017a0bf44428b330212020c0498dad13fa270460e806f0f061a5c26d400985ca00243b842fd8c9a165c49789c100210aae34b8782801302f44df82fb0ece0be400482ab14f2165c5248c8d0f0631fc03742ab85f61d9c4df865105f20aac070885e85570bec3b38009137e194417c82d5017a0bf474482e1142229240f3878318fe015c03780a71896293c003410f8566098c3f4810f055514be0b5830715c2238c65f450b95ca06ea261c3a70f4d12062aa84ed0b6614d221fc009087e2ccc24044c18e8212ae46384a18ede008462844978c3a2d92240c05714922b5223cc61f0a9208d437e447790fa085222fc23516c110fe0f38b7888771d2c3ac8e870c790ca60f7832888371a6c3c14417886e10cc20b8427114a1ddc33e8778882f00844b2440d89561e0a01ec253176e00f2202cbb70b81064e0c98c5487eb180c2f342278c2e089a1f2c401192e089a1f1c3df08de10021edcdef0ecd0436086876687b30b044dc43c384860d641d1c5bb045614da178cbb705e1041e0838766873b129426f439985662edc623899d0fc10e06277817713b50dd62ca8dd686cf112c05942d1976e282c2dd85b314761abc2378c9d07aa015c25484da847333f44738e92844b39242bd401b803614fc2a88549083a08e43b9822506ce211416886a31716166441883750b66180c31f436786de2e2c3c042258a7e152420e8239044a1efc1ec42998532314a112c22507b10d565e188bf060e2472191c0ab01a508960db853f0f06006c2a4841d0472) (ReplayFast.packedGroup 6 0x6560088780820b041408dcbfd0afa2eba019cbb7057e094c2b181810fda25cc01940b7976e0efc008801b0eee046c05b85dd032a0ea45ce87a7058204620cac01b0eee046c05b855500220efc2d68dc70231046e00d8bb7008e0efc00883cf0ab617bc5bd811b05e2221c5ce82e08237156c023801b0eee13ac5da81310eb502de05b82c1003629b208cc6ad16d502de5db8047016e17bc0ca8a910fc203be08f84de816f2edc2f084d306c1006e023801b04d2023405b82bf0dba1a0a05bc397003609a404685910b1a2314146401b872e15d42c885730b1a02dc30586090c6618b4077801b0a7e156c08c81470879046608d8011199e26c42be8d2d020903be15f816f000e02846e0401b816e18b4319860b03be0e5c2b885910b1a2edc023801101de14dc1c383cf1b0617bc26f8a911b12047c08c82e300361f543e187d105ea1f1200dc011199e26c42be8867003634b20d3c57d1a5903be0ef8bb7008e14c40778c41035a17bc1d1859e81df14c431983970b1a000c0d38a3b0062182421e8922806311bc5db83cf1cfe137c018839e816f077c1cb85710ae616342378bb7008e0efc05b822b0a6a0ab41e78d830dba137c0778e7f000606841fc836d0063362401842ad976e0e1c1ee81a1000e028475f839b01de0afc52e40ef988203ba115c0b7072e16442b9858d199e2edc2be80110a7e156c29483870e5234a4082830b1a59041646e879e816f077c1cb85730c762f042ee855b0aba02dc0d68e93079102de02a822b054e02dc08242a7858235a20efc3970ae215cc02382b304c618d43348c5307f60fe41f082a70516001c006801306da1b841c3896b0c7606ac2ee85db147637541a040478ade0b9c3bb81df008e0b04159833f0b5e0ab42198d9f12021e32156c5cd0ade172c2e483bf032a1f8a023c1df0ade16bc1df80110f6a0adc16182ad0c0a20dc1d5804708e616e43d4c1a302160bfc2ce46058ade0efc30287b50b961ee40ef85cd0ade0efc2be8011173a110c22384490f521efc696810b0a9225e23dcc5cd0ade172c1df87b88f5317342e582f7060620644e3886d09bd173e2e6856f0b960efc2be84570606199c3ac88b50eb61f8c31781231d621a320efc1df0f690e5e1df82ac83bf15bc1df81df045b0ab43bb41df877e15bc2e685cb03be051c3f141df877e15bc30283eb077e15bc008822d0b5a077c2e685cb173a110c22285cf0f7e0fac3f2830b149a0e5c40345cf8b9a15bc2e585af077e00442e787a90f7316ec3dc47e5906e0bfc08547a98522011c480830b149a1f1a2e7c3bf0b9a15bc2e587be83bf173c2b785c900221ea40ef422d845a0e6411682630f6a2bfc3b9859d0f6a17342b785cb077e068c3dfc5bd0f7336fc3f147b58ade0efc3da422d8ade0efc11687b587561ece2378c3c845b16742e7856f0b9216bc1df857d08ae00443d9822d0b7616f43da8067175e011a3dac7a903ad1ece6df85cd0ade172c1df87e283bf077c68a84bf0046300448847af947630ea014c22f0b8e06d401487a28f5306042d68e6a8f4f05041b047a58132363c1cd8cd08f470c9c19280568dbb159c1e78bb712ed00660178bb3003230a2327c55d0c5a1a2434584c7023e1b72302c473075514b620d852b8c9a0abc1d5442d883610b2019c5ef03be0f540194527976e0a941af83410996124e2de868e885b184c3444405976e31da1ebc4eb0cd10e5e20f8817105d0a1e0a387e106c2090c1438a9086db0f3c2ad83a085c30a0c3f08bb70eee05041b0825304862a443ad8287823e2f840488821051d0a0e21687768387014c028833d0809046e5db8db305c201441ea8149089212ec26f4101976e18d4302860b0a4e14b47248db304ae2efa07fc425101903be2f781c3050e110c22280ef079e134c1ea835d063608ac19e81ad023613cc20a8ae681df03bc14384450bde03fc1eb8053034206b207fc0c5092617bc2f48e4905060d7408080ff110e13ac126860718c2001a141c22b06da0e5a080cbbb018a124c222835d06b22df408082110506061430c8e730a5626a2077c287088a072c23781a1035a014c02a822b06ba0d6416080ee850f070c14381ad00a608ac06285ef0c9e0d741ac84d305820f5c39b887e8c9f123c2cfc4d306b90a1e2f780c509e6099c0a88533050e0f3c269838718a61ddc1b082c10a250a1e24a8877091d070e2dc86950b3e2eac54881c318820c9c133868f095e12cc14382c110fd167e2cf864d8ca618c41d5459f8b721a5431680c50d161a24193832508862a4474981ad07921ddc5ce848f028210341b0842d85821d6a1e4c26703420f0e1fd828c871f0e3c2074115823a04521b6c777058210b43b240c58d8a03141c2836c872f0f4c2f089dd00ad0316062863306db1e8c3d2801082230e5c6a8839e818b0f2432787a30d4619c4035844506da04440d080c500221a8c63b8e2c818b1b1435187a30ab600440d68c4100a601541e183a306ba03bc06289ed0f4906862798b9282230db43d186c50342044401680568223094c35180110b3e04441b082c51c59167e3518011120e38b21b6c3c90d46193c33787a30d8a08dc2ad85370b9a0db21e4c6a308421b14351855b0c9a0eac1e4859f14ee0e5c3d186c500220e143d2c42b14651cde6f987370b491e8e35189a68f331a8c5d4857d101e)))) (q (q (ReplayFast.packedGroup 6 0x110c027805f0c8210bc20f883d14f602c44048b490fee00cc41580ef8606042a02fc46f002205ea027c0110836006c02785bd00be110c223846f08e62f8407787770b9e3792077c41b009e006c02f844308de004402383cf01de0a8a02fcb89009f106c1df804f0c9a077a027c01b0836013c221844708de11cc157868f05ae017a077c1ad09bd017e2be84570022216c424805f105e00fc07787fa80bf004442d861f07162fdc181823f16ae292a027c01b079e106c1df857d08ae004408d804f10b60eac42b859100be20bc18086670eb21d5445a8725020a093c3e686a11a3e0a0a082c41b00aa12bc3478be1061a1e5c5fb8345024a333a02fc3bf009e0eac2c8811b10ae004442d801b0836115c36e87cd0a9e1b943fd80ef04061a3c2578a90809f046c00d83cf08362e1c02785ef00be095c54887a3095e1a3a02fc01b079e106c2f782330b2215cc31080110afa041402f811110d22f5c41b41118c4215f422b85490a8a292c180883280bf006c1e7841b0bde08cc2b885910ae615f422b80110c5a14d4344868b043e12bc186805700be0db41b181110a9e21a441983010e1a2b02088c5910afa0044088886902ce142a088c1b70ae216442b980110036106c1df857d08ae292c18383010686045c3fa41058c42106c2be84570022041432787d50fa21f1c18086a11495041600d83cf083617bc310838d077e00441c58105047e044403383eb05ea333a082c3cf08360b8412784af0d1e271426f404f970e164431080110afa115c29f8105009e0ab442142e1884e1e1a156c867053718f41808a0e809f041400d855b0716159c2ee853f170e16442b986210022046c1e7838d08360efc2be82ad173a0fac14d82f505c210b411684cb095e015c759875d002a013a17ac7d50fa21f1c171c30b075e18f2170c77d17f61c843958bd717de201a14dc5f909ca21a43e8830b148508b630983330d15041600d855b0716159c2ee8b870b2215cc08d841b077e080c0d6822d020a12bc14d835c855b333c16b429b835a0f3c3d183250eba3acc4fd8015009e333a0d6ca3b064a06b2116c22d054a2602116c35f0d16184c16442038036106c07781ad06b9006e00d858d077e2dcc116401b80361dd2082c41b028e041200dc01b0f41041626f85cd07aa1e8c347401b8022106c1df846f003621141d585730ade04140efc40d0c5e1a2200dc1df1d72333c101830b00360a0c1c4822b1472246c42b428380220efc2d6856f0ae6106c2be84570c5a1a24345840d061a28e442b8b9914561fec37c80b7158220ba00dc011077e080c2d6856f0ae6333c0ef8eb90836115c14d862d0d160c3414186e51bce1be456084251056006c3fb429b84620a0e21288408463059c48d420388de0efc34f41df88de32cc00883bf0b5a15bc2b981df0462080c1c4822b105e1f3401e89228463077c1184259884a1f22118c409084a248c415803d0f91077e00883bf0b5a077c3c0422b881a18bc48f41df8ade15cc2be843f0eaa25240ef82030c3e367431e42038836193c31687cd081a1a220efc56f0ae6106c31084250c7a1f246ce864e8363184c3a84117879e09942ad862d0bde1a2c29a821f022e0964001805f06da0e0c1fc85fe835b2edc26584931475046e2c68b8681df2edc1e78047023615842f78a91138a03ba08dc0470dba02dc1cc806708ae15f402386dd02361da4018830d0eee00440d68dc70f5e0c945d784330f3d06b64d280b70022221c0d6822a823700c41868777008e1b74160834d02360c744c982b3176e00c43bb83cf016e00440d8822b073a349a0d8cbb7079e0acc05b83bf035a16443f141ad88ae1dbc101877082370acc01880470dba0f3c05b8bb70afa115c008828303be0e741184031808e1b7405b8bb7077e15f422b801108de333c2cd80310a7e177408d82b3035a06c4265840d03be0d741868231975e08ae2be88691966205468f829b0e4106c62cd86dd079e2edc00884df14760d341d5857d0d1e077c2c88575046206c40fa89b11a5a0ab20efcbaf0fa906b602380b70062046c15985dd08de1b745db83bf035a132c51d834d0d1e0eac2b985710aea08c40d881df04ce05441e141ad808e02dc018811b05820acc2ee853f0b3611bc36e83cf176e137c0d684bb06ba0c3418e8855199e11bc1df845700221a7c4d8822a835b2edc08f835c80631b741e78bb70bde090c5488a3b167e0e2c6ec8030823726942cd8ccf008e1b741e780b7176e115c008853f0bba046c61d84df06be26c43b4830d023e06b429387a3081a11b4115c8670456204464987268457080c43041ad88de06b41ee84ba8237166c667846f008e1b7405b83bf0996051c0a4869f0a7e26942be80110b5a26c42b9857104561e8c3de8d2d10d21f5441388150236347a115c9a5176e004434787691a5a1e7c43488271a3e109c390885b118e0f741158a1710290ab64348827102a0c54375422b84c62d3a0efc63911ae06c20d6c033153e11bc02386dd016e132c476838b097600c402a811f0bba0d0208dcddd142d00ce05b8bb70afa004401982c11b8e0f6401e8769050e2ff44d8811b08de1ddc6968d1c823700cc1608bb7007a0a1c3b480b7077e115c0088b9d023631944228d29020b109442d4033816e011c2be84570022144c3bb8105032a19940198d9d175d) (ReplayFast.packedGroup 6 0x842d9863d0a7e15342a7882b0f8e2e9c4178423002220dc21383390ec90cee010804305ca002431e87650a7e1df42a6833b068a31d44478809068f0974189889b068d0d165d38778867700843be8d25008618f429f85b30812108c19d83390ed10cee2a6853f034616cc1d3838718ea18ec44786091012322c283823300bd0ce61e7802f18520d8c4568591049217aa194c74311aa301c2be85b31aea0ca44898770862b085c10980130095048605681208623051c5db84de85eb0fe41bd893308510b8627681751bae36a453f42db8c5a1e8c326820c85af12bc66a42b181220a3a156c40d0d190a0e30b84330eee1e141348267000e2a7c45242598b721a2a128c53303be0e1a10fc2570d2a0d7a106c5b90d2a1a2a104c0211bf2225c6924203808a023c08641ef83ce0b6a0f0c9e719d5063e642810d020e325c2d38153808a1cd209dcccf02823584086404380861e02088c26b18d1010e02186c481e304ec3a6404380860042033cdc502ae372a021c067008601ce3c287648087068c03380430efa1db403981270c3a108c3f780f10ede0f740138a8504120382078c3130cd501ce328848b1b8a1d84030ca8f0ce5010e033877d0346187419f806100e618f44c78d2508461b0c3e68737070a18cc0214073834601843b883110e9601cc45a87ad185a0f742458dc5080103864c78d2508462fe43e6407386221d043a580f1129e24842458dc517e623c451e87cc80c30184211802680c31dbc030842300e6029e6e28a3d0ef101ce37881b7017a1f7419d40618de206dc05e861d090e11d424583ab0fba049c1a280d50dee150437689350846018440f81e11019019e3c081a300ce122c04f8bcd0ce6068c245806f07be2a3a037c09f0801019e03780670f0201cc08880a71d7218740d188a50eca02641f2847d024e10d4070881a814f18740538be48223068c00888a5086a1d9406187c881c30ba406a407380ce01cc0d180e1013207e2071c9d1002103860d18265051a04441cd83dd111a09643e6407380de019c3c081a30c3a01cc5f286fb129234944208435084a038423e8a3d10ad01ce03381a300e612340fc407383462e9403385ab1276361a037c0670f02068c30e833f061a0c4c1018073031e20243e186f1102219441328d7705b634943a588b501c2382c14682cb02a6094409380e3030a01bc0f78ab2831f0c340c7888903f322943b240e1813210e43b2407386220c340d1809f01c239043b280730872206a039c09f04c60a34720848b0ca235dc16d8cd701be08340a9889113ae07e430483dd00e60ac2070c48b061a1bc46bb8cd701c22a3a101c31300ce1e043b78311061a0ad41318af50a36206c19c882280cf1e041018066841313942a08d30840700440d1843701861d92033c0670f0102ae56e873680cf019c3b284370021029e37d89491a4a1df2033c0ab00ce029c0d1809902ae187472087c3102208d42a7863d0e9622d4457870b091620142038cd70b1e3a6a055c067034602640ab847d14ea0fc464b8a3106c63a6c720828d015620440b1881280cf019c00840ab8e662a2c6a1828d0ade054429e83910a69019e18980a7034602640ab861d08461de462e87370916019c09382ff01a9029e0d1809902ae281c7208d3d07ca089c3998007090e122c201826906c60a340b180a70fa2204c211854b0f99029e1d5859704060c4c21180a7185a0ba416686f700c21bb40f040a78756068c19f82091026215c41180ab014e2f1454d84b91b9e24c2104c54b139e207a101c8111026152c211880c82f7307c201816302f507a604f81e8835b027c66783e482f70d8c409413b95be043208dc9b31275045e06f8106822300046c241058346042c00488f9100102de01c84df0bda110c25d868680bf00e42f484d10bd500e600887810067013c2be84570c82197c3aa8949151200cc01c87750a9a1df201cc3bf00be318a019c033199e013c2be84570c82197c3aa89491512017c1df8039016e15042cd877c816f166c2be86410cbe1d544a48a890e9e231c33e80b7020a0eac419882f0b2215b421388070eca14bc063876c820b19f42be83ab0ada03cc3b280c709421db2079c303024a109c669880c818f00bc1618a1f0bee36fa05bc59b083a1a843e840398066166c1e78ccf009e15f422b86410cbe1d544a48a890a7e1d6436889210e9e253c02f861d077e00445db8031171a2cc4361823316f6090c0338309170a16b451d820916a60a042b584df01e600e4300849b08821f9a019c04f0afa115c320865f0eaa2524544853f00be0efc0088b9d018e0cfc5db814100660f3c5c68c631662137c5488e2f00ce12b420f803f016e1fea019c3bf009e017c2be84570c82197c3aa89491512031c19f8033075616342c88d9d17be04ec01f8ad10ada38ba063c777085e107c063882b075616340d140c798c6068c06383ab105e15045d3405f809e15f422b801108de11cc3d4805f176e177c3bb883705461c44320865f085e107c3aa882b105e252456e8a890a82152406383510f8d017e237805f020a1dda02fc7b3009e11bc23987a908860044428883700be051c44e41058f66017c22183cf09be051c5f0805508e611bc027857d08ae0044320865f083e1d544a48a8901de20bc1518add008e152412787c680bf1ecc239846f088a)) (q (ReplayFast.packedGroup 6 0x1d342708107072a033a032c2bb0259016e2ba805b15f614da02dc57502460abc172805b00ca200408d881480cb1dcc15780bd0efa15d4091813f060604940a685870f0a106c03281990be6187c53186d3061a1a120ccc13f055e15d43be81230ee605341f58282829b02f420d85ad114904fe157857502460534452841b013e333c6db858f00de101c5e68a31027e16d430485c91b9a1a2a0a6c785055d016e15780bd0aea016c0a6841b061d05362ba82af05ca016c4008123199e027c20d8199108a163c2b383cf080e16d40a685e6833310e4157405b8c461dcc157877d0aea0fac091805b03320a0e452838d050615041714283879e106c2dc8557049e00e425784d6833315d417281230eda0a0c667809f114a163c037840707c222341b88007033204fc294405b817a229415a82490836146c19a857300b50ad6148828305ca02f40bc876c82370ad408d8c6680df333c03742af8eca15d4091877d09960abc3b683b70836135440a8027065a109421644d5883605ac349891b0a9a165a1dbc4cb0aea14f4091877d083609244b283330ad60edc2c8852a899715d409182c30132363c461840101ae0b9c6df84d5099618c42e1896f0d110abe3b982af0bb61db2216c42d1089176e148877d0f12144e25586d6855f1e0420d876d0aea048c3be8513055e103411581df1ae60e2429542af84920e1c2ed83330ad60edc32682ae8bb7188c14885cf8a8214c22e4c03302990abe157862d0b72157431d8e108b5b0cd42c88bc882f3027c0bc4575802215d22d3ce750eed15d661e87770f02048c2ba840d085e106c3ba851b04822f822cfce0301222eca2bac123083615d45b945978b721dd4216c3cf085915d61e784d1047e093c1c585b88ad716e42ae85ee828b051447f451b879e146c4384331883e009a0f7c33103de015a298c4c10c790ac673582c3056112161d585b50bcd10b6268824e866716e45f6420b812225e4147414b836e380c04889791765048e3b484850416052c091841b00221d94187c06510c5052e20d84850ee6082c3be814b145a04943b2414b8efa12143b9812304160c3c309842d0c3e16e4199814a885b1dcc091820b0efa1214181854f061e1d9409286130c7a03543a0830d0e5615ac0a5c20b02461214345868f0c9a12bc23d8dbb079a052a187c54f060601cc187857502ce161c5168859024a1e32187c54f00ca298c31e874b116a1d94558876f061e1dc219ac3cf0b2e2a0a199c333066a015c1ea853105f210b22cbc2f91a46016a2c7c3e307563a6c23d84068aeb0994576456b8b5e23bc2dc44ad85be2052105c20b03290cb620d80110b6a16f42128dbf108a0b9c6db420b82461dcc242877d065a0b7c3b7854f06061c143a08743118e26ec46a885d041624143b8420b8132082a20bc5f512aa298a196c7730246121420d877d0a9e14f431e874b124215d42b5876f0c2612b40d8832f0b7236fc1c5832d0b6a0b9c20b45759bf21db22b5c3030a9e14f431e874b124232a43b642df81323902091c77708661d9420d81950efa1ddc3b984850606119c2a78b73079e1344091861f09ca340c52587410afa161c39582df0d55048e1e785b90ab6155c2f7857d006608cc4af81231b6d0f160088800822b004442d41138c261a243468c8f0b8a0cd402b405b9b6e0f3c089814b05f2016c29885b507563a6c2d183c480cb10343c183dd1ae6077c1d5865308de045426d80650295077e31885b503bd14c63808530885b10b434786530c620cd42b545738b6a12bc26387008ae3183c0ef42f785ee2062268c05509a112163b484850efa15c43b985730eca0b942198777199e0044400809f147a218a2b9c54f0d9115c624287110eee15b60d68072882f106c6dd84e109b60f542578417065e015a2b5cdf10d5514de1558d56890b14dc3c08afb0556121433845459376235452945378efa1dcc29b86a10d921da229bc5370eee333c701841b1b6e03c229ec989095a30ca29bce0308362dcc1e784e109be00e42578a370d5616f45ed871500ad14c61e683aa836319fc0d8452f8cfe09c219cc33103de0ce40864529883636da067c4db019e10345e7432f8cfe0cbc33b45278d2a156c3c88e0505b5006600c8a348a3700cc26b4513979200bc019814d1851142e2e28dbe8a0f0aec6b444d3879e156c2ab80331aa508f611e8a3709a312bc5f0432d879e184c33f832d03621a342de85b5095e0be474d8eb2895b02c43c1445f804218f422f874a8723094c2ae869d0721124e1b0844586b611061938b0082a7041c0a9810c81e3333c6e280f0887f1a341ae84af160109c613885a6887b0c74345442997a2267411d4427952226b2154c2a9000d10760a38dfd0dc102de05b84e087f71a54160813906b60d841938a9087f31a1c26e43c98d2a1a3c25786ee8787137401985ec877f17c42f68ae90ab50ebe206868e873f0d7426685ec873b16bc48085b887331224024810c872f321c06e8056872316e42f78e0507aa0b6a087c2a50c26043a096cbd1025a04f45808da284770d641ad823b14750e0e0a48b7486db36fc47f8056869b0004396876108063a6c6c3433b8b56198c33084570afa28746ad43318cfe0cc419d41ef8cfe0cbc0f743458caa03f219dc0dd05b90ce6020805686530ce43b9804306521df219cc33b1066) (q (ReplayFast.packedGroup 6 0xa0c3c0402d8efa016c01d80cf00d6038c049802d138101c62c38780805b00bc16185670132287c0388d2104fa33744ad814f092a077402983d3005a221c0da8b808127055c388877703a6195457d85670c5a16e40498c170d12095449d811f00ae09cc12783a3071e12da0abc6550ace0b0c017842b0eee026450f8d8f02ae1004690895b1c52053a12cca5b0369038e067803b00b61df4071826d00e5038e039803b00b61df403580cf0eda04dc0b5865515f6170432588a90a821bec049830d01c501ae0358258854f37143b08e9a84b3016c12c8d188507187c2a083010b0e263c72d829b0e8619143218461093e1512139c3dd1abe365c201425980761df402d80cf0ee609b4161809108561ddc6c782591412016a136c9c10eda1e0409b858702d60974136892680cf019c4154259995e250457f40cf80761df406785a10caa074c19941c984e61cb2067c05b086e1e043b9803b00b61df44e081c90eca15342a080cf04b20a9c3d5876d164e1dc212cc1370522096427e828284b30a441168258819f0ac43b6854d0a82033c27e8137055b0a44141c5130b81033e06781378846009c3b740cf80121e74453866708ae371421180cf1462207c09b881a84db13d41b18dde845b12ac3a741c993821d9421a822d0b0a15fc0db81c9050609b4153c76d1cd602640ac8e45101109b61818127087622d41a5826d0e090a0e1818127087622d41a581b7004218f4136c74311aa33c436a41c9845a0fac158876d0042002431e87410e961d0c49088d500ff1cac463802111be1af403f816309f612843ba8523039101fe03f8280845b1d941f5826d03e6118c181822d149509b601080090c7a292c451874308c211642fc8643093e33e212cc4630606199a116c61f0c42188c0138c03126a20220f9c2b10ed9033e6e28c97019d07be244814583960eaa07bca25048d019e13f882e80771da407b805b0efa1dcc033823502ce00ec09382ff0a9e3262035cafb0caa19c4707866f00d6328a049c62d04b100ee01d8afb00b6270424586550ce1019e01d8345007605143bb877315f61df403386550fa608243b6406795f6024c24580668127024c3c5414587d602ea09bc5b91abd033e0678338807700ec07bc43700b500ee01d876881eb0e145da854b15262d4201dc7810eca04dc01d82df017500ee3b281370ee602ec04c877d010200ec3be805b013202042a78227091a1064073845701ea1d544a48d03086a18f43828a6310122a7c2a5800681eb27843b840e781320f92040c54f0b0e0c0442e8743082e18f201dc2650cfe1df42a7809904ee0fac02d8ba50b5612340a2834d08c6049c181843b116a1adc313830d138e036407380f501ee2f141d6808100761aec35f4145891a2e9400341378ee602ec02d877d07d61db408dc54f004200240b4863d117a1d2c3a1857f0b0a248446a88e5050233c4532870f08c61b02067c13703dd02ee4e0805b8022016c3c040b78c5e0ab202dc0b70176016c34e825302360d046b480ce825f0eec645411b80b602ec05b869d058a04bc51d80cf8b7a033c08d868e825f0b1415f83910d3a0cfc3b6826d007200fc1508389124622941158794816f02dc02d87a302921a7447f40b780b61e8c34e80bb0706016c20687a3029202ec19389bd0efa1a7405b82c5057e0a9434387a302921e343c5839119b204ba087c65308de0f7c1f18d4101d21152067c5bd0db902ee05d805b019e1a74087868f0b7a28ec44e88a4821f10343ed40cf8d3a1e8c0678327152210343d18149064e1a7405bc8a5079e02da067cdab114902ee3c081450176016c34e877d019e1e340878787054a184c0b3854f0b0e1a741838b9908ae09b409a8a3b152216f4197822d0d1e1e3c318840d04be22ec0f9426d89c2136c1e7811b881a248a087c10f0f15033e3b4805b028a02ec3be80cf023609b409687f105820a9c37783c9095e175c188426d8616059c2a781470b0e1a740968b9908ae136c206826c8237033c0a2805b028e02ec34e828302360aec1ad428385061df2136c80d146a1094404411b82361fc2067c0bb019e016a0d7c0ad0b0206bc1368de2828b02ec0a28764847705041ae41998b6a0b9a0a2c05b0d3a033c11d82bb0edd033e152876e81771e043b4877d019e016c34e8199055e0ad43ca839d0d1e12bc17c8a91017613342f6814518e225ec39041458c5a051410683ab0c1e0eea05dc05b0d3a1a3c25780ba856b0e741d7875a855f1df402d8283073a0f24160876c8507153c34941998eca016c084c327152204220a6c51315c1033e0678780828b18b431885bf0d15033e02d80cf028a1e1c34e839d16f604bc51d83250d1e0e7c17c8cb2825f2dec34e835d064e04bc3d141458d3a051c1608492819f033c3b4413f88f636ea084c1470d3a0c9c08487a2819f1df4067846b0ed904261ea8145081a02da067c29100b6033c084869d027e32b411d413f8d3a0c9c5808cad0f4d04be1ea83cd0e020f0c17c83aa8213016c3b481410d3a1c6c0a082910d3a0c7419387a3064a2c041b082c9021211cc241839d07aa1c041d5410980820434084808313fa04ba096c69d028e0aec152835a8247161c0b389bb0e7a14241b18a7482370244160841c819f016c0a081ad0d3a033c16482d908820d82067cccf00b6050434e8dc501e2) (ReplayFast.packedGroup 6 0x5ae006819482af004c3be830114d1003607a800d0856055c3be830b0026351c3aa89490c3a1ddc21b8765018605aa0cec54f0e09055e21b80f50856055c06e8765036a1d94160876b00261df421181af033a03142a7870510a2216c3a0809907ba31742018d93162a0e6c6b641b581ea10ac0da8851102a074e1318e54836b1a8c3bb8ca71caa184421041af8026010c3be8423035e367c3c3876b033906be2a089870e09067616087cb0f9a395404c83dd04ce32ec1474197859a209a0c8c77d0a9e026400984230e0a20bc3a0874307ba18cc4dd840306c6138c58a881882ff1df4211882f10260f744b4415781ea10ac0098043036e1ddc6cf8938810325b432b858b093a078a006c43701ea0204215877d02ae161c009861d0322065c4e0800d0f0e153c6928743137623540bf419783220afc5968d7903222cb415f8795111a04e4211894310910646048809f0f290206215815701ea1ddc68c809f01021df20b5cd250ed1020672080c30ee602043b44157886e1d9407a80dd0f021a8c3cd800c829f0e1453840f58eda053c07a877d002605ac182819d0322190467089eb02ae1d644908ae1032e05ac64d8b470ee21e1c685878c833b03d4182877d02d6053c00981910c8227ac0ab875912422b840cb8405007a1f0a0cbc0130efa3384194830513d61d64490816b115a083c14083630eee01dc1738406832306540a7c76d01ea053c3be816b00262a1c3ac892115c21d544a4861d0c8210d40ab84370ede1d94211842b004e1ddc070c0e10f91053e009804301ea0c143be816b0c3a1dcc3c080c50a8218f43a58743124226ec64d879881eb1db4009877d01ea19040ab814f03221df4183801313d61d64490816b0eca065c45682810eee0d8c03b874683231df4183801313d61d64490816b115a0a041b183f30e9a1dda0abc3070a9e1d5a0a7c0f5086e1d94009877d060e27ac0b5875912422b84211876f004e1da207ac0f501ba055c0a7405b8e6e016c2d241578efa153c009861d1d9a349207ac0f50026010c0ab80110eca20dc5db8141002210cc4288ccf1b6e23720abcd1901eb03d40a780dc81eb1df406e80f515a21dbc0c88011176e1f540ab8253058a124447a41918efa1504009861d085618f43a5892111ea2c143c040f58272016415d87d50d46305206ec0130177010c3b94093846608ea038c35d05ba0374548406b813e12241bb8de080b7072c2278106805b18bc32984b10d19004e02d8437005a004c3b282c100ab1a540354051867e367c02887870f2a027c6884051856201c43e787ca8027016c21b801300aa00b402d877d00a202ec3b6854f004205a431e874b0e86248446a809308c6327a049c69516f6024a05dc7650eda1df4028854f005a0aec619853080a302ec07a876500261df402d802d00aa1db43b4802108c61a54125877100a2150445940518d2a091402886da8177015401680f50d2a02ea07ac0f50ec905fe43f83dd14e503d601680e3858a1da205dc0bb012609143c340bb812604e422240138176004c3c04051858a16e42ae8e050e3e014416d40cf8abe2bf2066c62d09e216fc29a401380aa00b46118afb078d0036160813901220a24705828f04ce06440068013019a043408184491595015602d80f500aa00b40ce8af70efa016c016805501ea033c0bf819d0a9e0fec6a5874308461c1421a880901c620f20cec6950b72149c5488243064e1a3c08e8a95096621fc16080d1013227020bfc055005a053e0628780819f033c3b440e3854a3b4a067c0e3019e015407a805b029e2bdc2af8423086e38b43cb85a5033a0e141ee84b11ab6260c24a40cf805a03d402d814f086e033a0a7c02d01ea016c0bf842b128239543bb40f58eda1df402a805b01c6053c2a7842b0d2621442dc8435108a10dc211855b0f3e03d442d414f81c60154016805b0efa06bc0a78692835f10d42dc87d5108a094c29341678cfe10f20a7c5b90d2a14fc2a6814f0c1a19340b38e0504a61f220b3c5b90ab6149c5da825311d5055e183879b0fa9053e2dc862d041a0c9c54885270ee904f63e580591015038e01680550189033e19f87871b3e10ac3ca809f12b22234596409386b20d8409e87a280ab015468c805a80e30cfc105406b829e0d64658835a80ab016c504809300d600b402d877d01c606d40b381d30c3e1a541ec8071035e184c15286b5019e055c345868f00aa194c25b41af902a06bc402407180e2347c390877104c218aa0e9cc2315f619bc2be82c115c610ac119877706b211b43d141b580d61da20d7c2f308c611320a7c327084e1e8a071c3fb0059024e016809301c6053c34a8c7682af16f4067414f8eda0c143b7877d195237b436b40e3805a01ac049869518ee00b434a87c1060a1df43e18cd916821f542be8afb0cdd033e15d82a50c2623f410f81af00ad024e016806b02721a540678613054a0aec04940cf8efa033c07187c104622002071c54109ca05ac568876f19b21f5431586c70dae1c845578ca9040e2fea067c02d0d2a016c4d389c081270d7c5488243035d01ae3be802d005e0b1402c84e504a61a542b38d15036a058c2de85e90afa150430f88cd150100ee6e28bb2805b1dcc02d8a0900b61df4071806b019e00ec049802d0ace1c443bb814f0c5a16e460b893b04e621fa0a7c711071a))))) (q (q (q (ReplayFast.packedGroup 6 0xa5a061c0130efa153c30e80c30c7a1d2c3678c110ed9030e00680e680db004c034861d0efa00dc03981b7001a34943a58743124223540ac876d0186098c080845708de11ec14b8b13075620644e7865907ee16ac0bd806d01d504060fc807300d2004c3b2861d0efa34943a588b5124205643b6854f001a048c06e830315d6049469686fd0afa08cc50e877081bb00dc3b940c380e600dc03480130c3a1df4692874311aa030c14b8772818701cc01b8069036e0b2c009861d0efa34943a5892102b21db4006815703f101a606e803780d200dc6678a3501e1028618d871a80d3003401b820500e6004c3be854f032a0284544874b0ede2484034876c8143101401b4069861232a2025c499000d00de039800d00261df42a7811f018604ec01b80691a7a2a243a189bb11aa012c1138a0707c629cc2018e9b0afa0d8c00380a104d2274c0b1828c814300345bd8bb70efd012e009800d15ae02845bd8bb700960f3c0e1846f08f600e42f68579062902860468d3d16f6012c01c8a1d000d01a608f876c806f047c006803715ae1db201bc0130186047c039877d0a9e0034544874311aa22943c5878d16f6028401b845708de11ec58983ab139e1e3a01bc8a5023e1e2c039877d0a9e004c544874b0f1a00345bd80a1020224ec01b8a6b0f1d00de0068de115be089c5bd8073036e09945d289d7006e0dfc10b83b303ce28ec55d80690635028603981b700262b4c48085690f1e16bc02f80a0820300345bd817318e6099c03981b7002613cc502878f0b5607ac50e81610b4604046a281a0814300341f280a10b6205cc2d581eb025d055e69e88f30b6104ee0ab876c825f00341ff812f15be0862061c11f00e60034061813b02d220540fc8b7b176e012c1e78039077d05a6352847d194e26520abc00d035904ee61082b31862023421486a51ac5047e039877d0a9e004c08f8a890e9624840ac80f50efa01cc009811f0a9e2a243a5892102b205a457c813b001a2dec039816b02ae206a0b5c317176e08ea09dc77d00e6004c08f854f15121d2c49081590ede275403b813a82b305a4184828100f21d920abc77d02d206f208fc11f03f1054604380a91b1505260a481ad0e621fca0a4c30305ed048e69e85b0823f2b6c3c040f78d4a37ea061c8010d4a11f46538c350ce901ce0398768809734f407a8bb716f636dc2d88a3b029205cc0f282110426168c0254073801a004c3be82490186187403980f70ace00bc614836906e225940b68007010e048c194811e824701cc07b800d02b21db208fc3e3075503de07b8073001a09240ca811f0246026473582c30f4a06bc6c7840115be27e40ea8039042a21f42ae41238026048c3be876d068e1dba091c30301e3380c07840f780e6003412482bd0246159c01782cf1a7203dc614412380e6009c06ac4250ee901ce0ca80130186187400682490eca07e41e7856702461dcc06a8073164e06b4378830305aa2ac206ac0130c3a19043be800d0a821e1454481ad0e86049418188d506761bc406a41238eca003461c8784823f030c3b940c78fe6031c4558496823b0b943b240c78c3a1fd43f988350c91030e01e80c280330b140a3801881872edc006824900260654320861d03f203d415086dd0a3615f401c85910b5e126c19b85c70cf208bc3af88d111aa1db41848a7c812b08a42e3406f907a02545108943000d00ee49a87fa80630b1409c803a801b030c452800d00de030c0b580130efa187408e830b13d61d544a480c70eee00c46928d0d05e2213a08ec00d00de030c62680f5976e05046678db681e72edc15f82530f4d01be06188a502d6004c061877d0b0e003407a80c70eee047433e806f061627ac3ac88b501e61a8453440f3904a2ac4186868501e501be08e855b001a031c3bb80f5018602f4667809f00de338c1f184070c1219b474d8ba302a2307a08ec16b00261df42a081b50efa150400680c70eee03d40b580c3017a07a40ab8842818f10cc061c765001a030c5db80f5028e0b040638b730eee02643658b030dc1031e3be816b0026003407a80c701862edc1608287061627ac3a7894f028e187432083cf146a137c22b849b0cf216bc26987270ed1031e3b2877d02d6004c061800d01ea0afc5db82530f4e0c2c4f5874f129e06dc30e8277028e007c18686970b5e1b745b98777013206bc06b40c38efa05ac00680f500261d9406186a102ae1f1c063882b085e1ddc0918b20818f030c009816b0efa0034350811f01ea031c3bb811d036b0c2c534411d81320f8c33e855b079e380c667874d07e2136415384bb0c76047466240c7801a0f3c061811f00260fac0d187c70efa153c0b580130c3a19042c3800d15122ebc3a0874308ae119c22d8465129e26ec70184e707821362061c0f5018e06d40618776836b004c1f581a316cd031e07a811f00260034063823f0eee068c1c28b82823f05ac3be85870a82047c0ab87df0e45047e3be854109ca05ac2c380f50586047c0da87770132363c4a641b58efa1504009861d07d6068c2a1882a823f03d4161877d02d6161c00680130b3e00bc1858c2913d60d8c4ef4031801a2edc00880f500260f3c36e82a10062221c2b78db709ae3a6c09a8cb70975011e15f89a504a62edc1e78d830dba0a844fa835f008e16ec26e811f067906be04c8d8f1185) (ReplayFast.packedGroup 6 0x1db43b2804100c901ae00080990725019600080650c2e09a41338a97000d01063b6801900d61d9404d8041000202641f18cb500e613ac2aa80a3031605dc2d882e718ea16cc620805e80831dbc0398769000215542808773084618741898301046a2b0443789b50dee18f421a85890dda253c0e38081008101ce000809909d6156436f82c3030201ca04dc00117761db203fc72f125101ce5b8893f051501ae3b6801900d501b65f1800080d700043b280990582254a034c0010c5a13ac2aa859d0b722f0c26182390a69019e5e3800080cb000431684eb0aaa16e4261864d0a66314c30c838707c21ffa02dc0010aaa344a029c0010c5a13ac2aa84c30c7614b2028c4090945010e000809f15e233b4126800706ea381c03581448083000431983dd0aaa13ac40d8265053100c60008bb70aaa16745bd82d10bd1009e00084eb0aaa130c31685b90d2a0b6c32685350a661a2402982570f223a4c1c384b101450066000876d196a2292009c00109d6224c629400d89ee00060068019002618743be80010086068c21b83030eca351c21a87551292019c01880271a4a0382018c76f0026010c000872f0031003603487770ee600c4032800d008201443f7801880a3004c30e800100d21df42048c8114460e24104838d08610036032803100820a4405e877d000200341428209198501060e9876c8077016415d8bf901620bec432869880631dcc01880130c3a1df402d8031002618743be85cf00ca00c4062876f0032004c30e877d000200ec2a0863d0e862354543878080771da4009801908460004006803b10b610d4429877502c601ca01dc019126a2822018c06500321df401887f5100e0264211882f07ba00ec2a7804103220b34440817e8083317404c83dd08060ee4009861d000200640068041092a22cc224881904ca1d4c55f403b8fea026400c800d0f8e25e473584bf051610d413381cd105500c6032800d040a1db2000c001002600c432e80ba806300ec03480010eee0064009877d008201fc01880511c420b94603811b0a9a1d943aa894900d901fe0008041007601a43bb877d00620144172876500fe150404d407f8efa006403482e50236004c3b280090c3a18f43a0874b0e86248446a843500fe1da204dc77d003201a4172811b0012004c2a6806d122621bc186876902221dc2036c2910032004c30e877d026e0382018c03b00d21ddc018876505be1db2033c4230031019668c8018807701a40008777001a004c01d865d0916010c61b86a90b421fd433980e70c2205e201dc77d0076150427280130c3a01946988d2480cb1df401d85410026187429880310eca00340f9876880770064000803b0ee6004c020877d0c3a153c31e891300d21ddc00680310eca046c6e280650fe220141138265174a0d3402540658efa004c30e854f18f500ee01d800100621d9403280410ee6004c1168c0680cb004c0008041003218743be80690eee00343b482b10fea1fc418984230ff624d45ef863d175e1d043a18ddf118e26ec1b1829480a300043b9403b8002004c30e857d00621d9401d85310efa15f4009854d09fa01443e387c30626339c2e040518082004c00c84bd001a2fb42d7842300ce0144404827f1019014630e83130b82102c34b403b800201040098019097a1874006876917da0ac401d85af0fea1fc431e83130e82253c34b403b803201a43bb800d05622f7c211803a8083004c021883680030004018c43700310016032800680031d94018800d02720aec02c8b3b00da37146108b7b06ae0c7c3de83210082043408181cb01da0004002819280631d94018806d001a01a400c809b00a2108c0638dc502721f0462487fb07ba230c06b40c780261df42a086250a61026e018877d0a82004c31284e50ede34c40ce405b89823492018c03100da1d940068139057601646e2828518422dec1ab831f0f7a0c84020810d0206072c56580ed10ca353462a403180d2006402d87690eee1d940188a0880db270400c405b80d20064009877d0a9e1ddc3b787651172371421181390eda1de402d8b1c80d310ac00c40378286270a00cc0370eee004c01b81a300321dca032c18501360a3200cc0650efa01a42a78013032a2a243a0894f002600640a0861d001a2dec5db835d01420c341ea8697167a16bc24d83c280cb065400c8141001a31640068019028201b4009877d00d2153c5448741118e031c5db80651849031e6de87f280db00dc61e406980da01a400c8141032a031c3b4404980920eaa063c00d13321db2034c01300d200640068dc701e6264a00cc0370eee1c44036800d0a0a0062061c5af0d55006600c876d0efa153c009861d0c7a1d2c490806d028e003403e820913aa2cec3b7401980da030c0638147001a31643e0801917bd031e061806d0026187400680e30c7a1d0c5db88d50496316c3b840c380da004c01b81a3001a1df406180c70a82153414f80c500321f52063c00d00da031c00980cf8c3a14c2063c14700b20aec3ea86a517a1030e0a387c11002264407b4073848a033a036c01300d303e401bc037001a01b466780c301ce3714701807300d2004c30e877d0a9e037431e8741129e1bb432e80f1020e063c1e780d90ee2066c06340c380da00342b6406d802601a4039877d0a9e00dc03680c30ee603ae30e863d113e)) (q (ReplayFast.packedGroup 6 0x17c2007c00f002612f4080806501ba019c055403b81320b64722400f8f02004c00c811d060e190430e8101057618d401d8151028e003c071857d14fa34b43a7853f129e0aa2071c10104ee0164071403b860e040401d8059028615f453e8d2d086a108c3ac853f0f9a20f4490809b11f634ac674414384ee040401d805905060e1c097c1f31b6a07a208ec013020200ec032410d86722292071c217040e0b4407181f282031d9468c810c814f18d410b82830202029c1c3410d84ce2292071c101168636d412340cd840e0d0412a83aa815718d410b820706820ca41fa810102ea16cc12380a786ce063a03fc5a105960b9c2d080db063e19cc00383fd140d016e19c8053842e0d0420d80530a5a077c1c3403182fa085c6598101031e18c42df82250199008634f80f680271e0405580190026016c110876f01c6008403f80e304ae15f41168a7c8043097410b803102c20434053802104ae0f8c2be80770e7e29f2071c53f1512369c3b940a7842e37143b38ccf07c6185c3078cdf037a0084659852480b71dbc05580190026038c69f805b00ff058c0a6405b8846085c106816100fe029c02d818e81c7006412e811d02c605d40c4877319be0024071411d841a01fc2118019042e029c010853f15121dcc0048da6814f072c05340ab823a0062009c0130f010146055818a8063058c0ba818919be1d9c1848b5308ae2c2a010c14303a6063a009c02100321dbc12e8031060e04bc0b18ae116a61b5c454889508ae231c3aa874300a22a243ba8425038624642a88007142e04ec0aa87c500261f32097c307040e190410b820d01460d1c3ac89210eea22dc21a807707c500c60338a090061038e5a98457122e038a010c781025e00640fd81630041014671d82828043098c3b783070c82008412e8ae110a62d4c36b88a9067211a422e894f0eaa160c37f87e712461c740284263860e2b4413c86d7115222543aa874314fa2a242be8283114a2d343ba889b0aa210d41868787028234d20fdc12f003208340fd8a09041a190410b8207068e07cc05180390eb224845a689ab00ee397a0fdc20d03f615f40f941fb860e29f43ac8923169a1dd4490825d086a09ec66780771479069e32d828e82c3050c07b853f034d04be68c803080d70bac003401980321db41318635042e081c1a0812f02c2337c199834b013201ac15b87b105ea0e1c31d83aa82c3083c10382630c6a085c09281a91686058402d80a30b7601040fd433383f2085c103812f0682098c31a809b066608dc66f83ab0696114400384471afe2682097c10d025e050a17ac1b908a6001c05489a080030bd4000434f8b3200021a6cc13000107860f0800086970f5c00042e185c20002005c00b00010d1e1aa80008683130c000433d8db2000219dc37500010ce62cd8000809b013400042d185a200020adc15b000107f60fe8000866f381c00043358902000217ec2fd000104c6098800086670e04000432f96720002196cb0900010ca65e18000849b093400043259a0a000218fcced00010c6e4a88000862b0d3c000430f89fe000217dc7d900010bde46c800085e71c0c00042f18fd60002175c71900010b9e60d800085cb276400042e38c5200020c4c189000105f60be800085bf345c00042dd95e200020c3c18700010b6e53f800085b3357400041f183e200020e7c1cf00010b562ca8000859f36bc00042cb9bae0002164c47f00010ad634d800082eb05d400042b3985e0002157cdd300010a9e6dc80008533181c000429797ce000214ac90f00010a3e4e48000817f02fc000428b8d020002144c35100010a164238000850735c4000427f8e76000206dc0db000109f65ea800083b7076c0004273948a0002136c4130001099e3748000801b00341d840a381460002130c6030001096e5b8800084af36640004255877a0002127c25b0001092e5238000848b343c00042438bb2000211dcacd000108e650a8000846f27a400042318c3600020dcc1b9000108be68d8000845334240004227846e000210fcd370001085e275800083a30744000421196ba0002107cbbb000108364a3800084171bcc00042099cce0002103c555000108165d6800083e722fc00041e9984e00020f3cac500010796006851e83c7175400041dd8dc600020eacc450001074e3dd8000839b268c00041c78f6e00020e1cc6b000106f62d48000836b3ad400041af94aa00020d1c8cb0001067659b8000833724f400040c1818200020c9c90d0001064654b8000831f1abc000418b9d0a00020c2ccff0001060e621800083031b34000417f935e00020bdcd7d000105e66cd800082ef2e2c0004173992a00020b8cc0d000105b6458800082d72bcc00041698dbe00020acc00d12fd055e2c68000828b164c00041438a2a000209dc171000104de0c18000825f062c000412582ee0002091c5610001047e1b9800082370de400041118a1a0002086c37b00010406287800081f3144400040f78a2e0002079c519000103c6006855281db13bc00040e789da0002071c87b00010386474800081bb167400040d98ac60002063c181000102ee1b5800081370dbc00040818aca0002039c0010aaa0dbc6b889e9185d0196000863509d615542618bc70b3a0e1c6eb8c27126618ec04380a9130a11441d5404187be0baa00cc7810032) (q (ReplayFast.packedGroup 6 0x47c1d0400f8112009c03080170b42000410b821103fa05d4003854b00fa003c3b98067055607c2050c189000d01a631a826f1b6a0a1410883e7151d0186005806100a3009c0dc82b7014a0142030c06100022704057406181120004030806900e7200407787f480c3002c0138089000201a4030406585fa00bc125406180021ddc40087f5001e029c0328e03040e273c066820300e601840038083022d02260058027001e101203ec001017101be00087f900de01ce1368dc280df00044f7404f8c6a085c2e28200808f047c0c480f2808309ac18b83da80670aac31680db08e20be426d850b0d11002e0078011001500c635281f08017003c00580ae803309a404482dc80171e04018800f0002006407780330eee002c217841f1056093c417400b800203bc00540338002003c01980310032083c185877708ce1a443aa8949151210bc29f804102621dd2020c00f00020464050875a803300c4019800f000200640208047009e0494032842f083e20ac105882e80cb0c04085404f808e003c019803100320104388809100020934146826504d20d0c085800705322d9a023c20f006501060138bb705820a1a018c7810066003c018800101de06dc3bb841f085e10cc6cf80410e2220bc0f0882a8083011c0b7827300de13e2018c0330aba003c02080010eee00c415887108063031c2ae8001042e00c4027834304ca06d2027cdb10eed00c600080310eee042c0a587108067003c027876d00ca01cc05d88150faa00cc18284ce806702ec40a800110a201f43168d4905de1a7441380330b8a059a05dc0bb0edd02be2dc8207083602bc1e781dd04c214b205dc309003201f63738b5a80e71db402787810ede0c240db801916b601cc1848b5b11521d5403e8b2b0b0633bc281842f01e21c5c384407391521d54233807d061217ec35883630afa073a032c76d009e003c03280730f0102862ad80ba80e700040338773176e01cc103806b10161f2c41d80e315de15445bd80dd028e2a242f88741162a0f54050881c80e700040338773176e156c1e78073101600fc6a94073800219041e7855b00ce0c243b980ab176e09745a487cb02ca2d4c22b8d5280cb1e04000876d00ce013c32080650eee2d2440340658eda013c0078065000201ac01e8aee80d719045a483ec80cb15740078064806728ec019404f8002003c035877708661d9470180730b72106c6db804f0aad01ce10380ae80d7000403580730eda034c3c080e98ede0c1c619825d0ed228fc47d40e3901621443e5883b0446154444a8b2081a7003c3b680190f02050462c40618002085c03040cd88e61c1a062c30710161f2c12e816516a6115c51a40bb8416000c0ad40ab976e0f3c5bd80dd0be101ce03980aa815f02bc10b85b9083609f432640af8c5a085c2dc841b04a102ae0008b730eed029e41a810a80e7009c0f080010b4d01ae3b680698ee6019e004810a80cb2edc1e782a10072354a030c1750325010615f816b02e605fc020405b817603ca028c17f000d01061348179000d00c61808772804f000461e401980021dda009c1570755003e4e08001801e004c06d80190c6a009c0008176804f003c0098031003318d406d810107be11d4655828504de009c0034013801e040410b80190c5a004c155833d016a0be40348133021e380a009c0410026220a018c0db00c1009e04b833680270064316800f01b6040410b83dd0322004c3a2806a802704040078217003218b4028803107ba064406d8c530026009c509805b090e0eac0a285bf0af601940af82c7000e021c1914065842e15740e881f680b732dc0b8818e80a30f7423a84b100d21d8c48c80510de900c60808315006100660078019002100d60e1840110d600d406940538ff610943fb4051882a02bc07440198fde003c06d8101042e18cc1ee8c5303221f5c00780510031005e00b876c8083003c04d855b043e090c20783aa8063085c2ad814f0419009e00785a101b6350c10b800f00fe168414180198e26005e354834e80270314007c00f0026009c00c827700ca18b410b85b9040e2d0c29980ab070e083400b8072804f004c007862d042e16e4103834101ba0ca45a185330c9a0b2c17080a7000d004e0078013040e016a00bc0170319004e009800f004e1e0400c82771a7e00c4029862d0202085c2dc8207068214cc29a864d070e0f7462981a103ee09d4043851d080612c405183ab022215ea018c01904ee19fc3168101042e16e4103803100d20102018c2170a66040418a8169182e00c41c34027801e009a029c10101360a0c1068ddf0afa058c33388e31335009e0808027058a0152009c00f00ce004c029406987be18fc0d38191000d014e103805280cf003c14b806700d102d617c846f09b500ce34e867f063a10fa018cdf518a5004e080855b041a00c40ba818907be001c04382a6801f004c00780330f01010610b80cc8067006413b80410202019431a8217040e0ce405583870a7214cc09781ab0b9a172c0198a2e8083006413b8041110602ae10382170682019431a810101620f7420a81911266112c05183ab031a06a419a4041840e085c1a086350202026c5fc820d1bbe08dc1d581630db60104697406582020c5417e400f8026003c0808635040e019406e832901620f7405a8175082a28dc48b84c9098e) (ReplayFast.packedGroup 6 0x9c005801d101203fc000800b071208ac62b401d803e006c00e8b630ed1007608480010016051c34e8389005a00c44048b7b003a00dc20680fe806f16f401b880d083e202c0cc84da806f0b5c1b6401d81ba1a3c2f682f9095e0072018c001120216bc34782f9095e32cc355801d87aa0f2c02b864d0756039c00e402d8036051c34e800b0f92037421787cb016a04fc1d585b50c620cec0f6868f000e15cc48c401b828e1a7406c82c500362d5200fc7f100161fdc34e801f0f820e7421287fb081a0424347401f828e06dc06c82530036007a015c0270042002c0008389124608ac536401b84a61a7400587a307aa0cbc2f7801b07f1009e0108027005200ac1e2802d176e00440188405102900c6000861f0a9218f43a586cf124205944698b9103760c341828092805700a4013802100021524015876d02ca1d22015c0010a921db40008a890e82253c320861f16f6033c0158506805b00c43c0402b81ba2edc18683210f7a19ec1ea80c2804f009c00580d48053002c0fc40278eda00840138029005600f43e6402b800200440058389005a0c1401e89090faa1f24015842f0f9500ae3208c8107ba00ac3e1402d828e2edc008800b067e00f43ea80370f9600fc07484e1057602c41ea89b68053002c49180270eda00a43b48021161a000418280210022002c01688450f3e20542a38079165500b6005806b15de0c1400583dd000222943c985470c822d34015ca8904ba1d2c0318742805300843b48141176e0364016800b14d9009e0008021176e1db406e8b7b0082051c01387cd01b205f402c82c50bd200ac1af40278002051c05e8b7b176e004430f800b07120cfc01389090faa0b4c5918530804f00045bd80dd00160e2406c82d502fa016416285e9047627cc013835f03ae00a400383dd0aee2e6a020c00116f600845db800b0712229449187930f0e10bc06c82d502fa1e5417d891f065a230201bcccf0ec500b61ee8ccf1cee136c35984a501da04ec051402b865a00a2013c00100160b1406c825302fa073406e81d7038211da012c0ed02ea03e2010c00b1411004e2d0807f063e0c941a6400b80161a8c113400b8f0200840008013067200941c58013001628d41e7812313060c442218b9c804b004c51a83cf176e2cfc01c80248043009c010815d00261a742068dab0f4600b405b863100b5009e00080270c820084009800b00ca0f3c5db812306161a443a78755129e2524015803905420b3c5488d03167e1d6c3e5402b80022edc31284d709c2126c09a8a9118be17ba013c0210016119c3bb402595220b3a010c0130671005e04d801680271fbc0098780802f048c1874013802e002c4e082f307ba064400982bb005618dc0588933006d004e00082f7010e01dc1ee819105be08e404d8463002618bc0128d030e860d246508021004d009631783dd0f82001c13f87c5004319fc14740138002021c03b84630c82004c681874311aa1a4432f8ca1061615f40ba81d480271f040038309002605d40b0401790fe1e04716801707ba2a7c17b808d069a24ec0928228802f38b400b800b05ee01dc010876d00020c2423184370f0e3834020402185ee026c15c802118fa094c0bd40218a7602cc19082a51af612e200bce2d0016005c17b80770eda000418484370f1a1e1c2a48b2a802f020417b80770316002c0e382530eda004c3178695002e00b42588327198e24c200bc07b0929004e54387591242397c3b7400b801601b43c0801700160084012833f146a0f3c5db812308e600fc0098a91167e370a012ca35079e2edc091802500a206dc0a08339176e01543fc8b25018900860008017001601442a48141067e00843bb876d05a6340c1198bfe80a30cfc19c8a35079e2edc2398b311c61002e00b800b187a333c04f8208804b120c01c84730909002e3c0801700c200943b68711176e0ce4028814100aa048c005405180020c1c568806f11f501063a18d0280270b3c17d80128017010413580510016016e02d83aa804b009461e4061802e0182032c12301550186388806101ea1f2a030c14105420f3c5db803909c1009604d8ccf05e2101c04e83fe802f005c036802480570aec31b80b116ee00ac61f8c2a804b005c215802500d22142010c13900410096012806080ab01c4000402580ca0094000805500d201c63fc881d05da01be44b8d0280d3048c03440558576015409c8a23062e010425a835702422a42032c001004a340c3a5892102461dbc11180690ff1009609c806505220aec09e809b1b8a100c679802501a2035c30b8cdf015a00ac5ed81a5171d019609c812300ca1f2c034c09b1b8a030411b82b280cb000409182c5005e3684129825880c304e43bb80218136371416f82a707321d841f082db0041001600c861501da001202ec0dd024606bc023800680b718340b64051862e09ac0fa86590632224458383970d4e0a4a00bc42b002e1dda027c17d0102168c02d4017802e027c0d1403387c20a2a00bce1f013610dc3b6887f002e32dc13f878f03de0bdc07d8dfe804f00043f887c1059a1fca00bc87f01160bda005c31700e1000600580510001003e722805d0152066a000c001002e0182000c00f0112002c013806500c2036c000855b00d201bc3b989c100ce09b4155804f0066044c1f484af19562f6c02b800707a2)))) (q (q (ReplayFast.packedGroup 6 0x119c00740178016206200ac00b0f8d004e15b801e801315240004003801e0a74006801d138200240068003003a2704009802f0061004e005800d003e019c053807301be07247018083019a041a001c00f053a00740018033001a000c00e89c10026019c01440138006004c00e8017000e008c0134003801a00744e08003001300ac3b64003801a000400e89c1000600dc00a8067083600bc1c489090012205401a87d480130004007801f001201dc30f863d165628343a1825f06a6023c0254015801a000c01b80dd003a27043f887c1004a00540168006806f036400f800101ba05f412480cb10fa084a019c03700661db201bc00f0662007a001c00d00061db400e89c1005700ac019c03d0ed100ae00680670062007c20d84d10056256c01c82ce80632dcc007402b803e000420d83cf047e135c206838a8007003c14e800300260374008801d005600b400b8029805200be00f841b01ba08f416740178002004406e802d0836187c1e287c10a92340c3a087430e56235400b800f000214bc0d883650b5e13a4290402d801600340ba8067014e01cc0f582710cb6196402482188057007400180070046009c014c781003e003c000800900ea187c31e87410e861cac46a84e90a45009e094800e802f003c000861f19221fcc2628026802b002c006801f0312019c0538073002d004e00f80d904920af405f80e5000d000e007829d00160004007861f0026004400a800300521da42a480250fe22054561863d0e961d0c49088d506a613a4025825f0c8e2c641f788e08053002c00f800d000205d400182c701ba00a408280a701de284c0f5832b0e72084a014c00b00021fd43e389f7100d00560508013002200543b4876f004b000420d8031061a234c3b6402381ba048c02340158016003400f80130022005403380a700e6001c00bce03008a080c12280cc802b0034000800f003e002c00882a30fea129c3e388070c820b345a488191c06054a009c00d01ba03640be8249039a0044009800712c6078c2f5841b002a005c02781810755005e006800103820df410a83a7012900560068001003e0e941d4837d0b8e00bc1724013803e00040be8023002a11dc0ec4011801a2702007c777001b004c0088029001a000401282350a92187c5ff863c801b000400f800d004a005c00981870712003c256829f083600b2007c01f0002002c0068013002e061c1c4822b035a02640c2803b004a152413b861f0c7a05243a087430e562354677800f192600fa007c001059a206c212881e801b00940148013001a065400f80011a061d2c45a870b046a15240db8013002e02641f180eb199a0c0453a83f11232070c5e68007062634b40c7800f033620142be81b2801b007c0008029004a005c04c803b030a1bc401b8001003e002c00b8099030a009468187410c3e004c0d6874311aa253c2a4827702921a5c696869119de0032014c00b004a004c25380010016004c19c882b071200a4115802a80530004005801f00260ce44158549002e026430f863d0e8623540148041061600cc3b34041803e002c00b869108ae3174015c425105d00a600f800b0002005c04c803b030a201c1668818804b007c0158017803e004c00e801700ee3714012801106ca00a43b6403f83ca0002014c0010a92187c0148d02806b00b414f4025802600440124029838a2832012c76d0ed21e0400f800101b2005c6e2801d06ca021c04b834d00ee187c01285470c7a28343a585fd1242396c140857d02c603e2012c01306721dd200bc0130022004c00e8025199e0d943c0800108ae005c2a4861f0c7a1d043a1872b11aa00fa012c01f00260ce400b81b707c6007448c81c3179a101c64b8a31000e063c0128029006a00f6000854908bd00d600f815700260b8c15a81ed1b7e17442e984e08053002c1638028804b004c51e833900a5005e00b80130021005e3b4800b0002007c009833907c60364012801702c604ec09b876d1a7e337c200840308ae063c01a87750a8e00f440a86b9048216dc02f403d8002187c31e874b0e86248446a8a65154900d6156801c8053007c48c8a3d0069009606c801307c60cb4051818f18f1005e00f830f02fa0cb40c740138002005c0128013007a007409382ff08f200a201bc1971029005e0008029003a005c01b812705fe11e200bc01f002e2822014c0290ed100f600f8dc5004a122c3bd4037804a122c14a876c804b1e04000861f004a00dc2a4801d0c7a1d043a1872b11aa00f42318303007f3b3c331403d8002187c2a4863d0e961b3c0df8042806f007c012802b81321da4000801f04b6076c161893f06350096000801f001600ac04b8dc508c6187c0128549141208bc00b857d05361dca012c001003e10d430f8dc508c6025c03b802506161db470687430c7a14fc3ba801f012e021c1a6809b0452058c0f3402b94120a9c091804c8053000400f843504721dd2012c001003e005c1c480dd084610d40ac883d0f92009416a819e804f191c0f2401f803e30f2010c00501c1007e3b28d19021900760058772803708ac00d400b801601b4014401b881a18bc26d83b515462e72005c021004e00ac09680210056009c00e80010d3a002c1c4829f0036007c0168011102900b600089010b5e109408a840d0c5e15c4208401f80221f5200ec0210056) (ReplayFast.packedGroup 3 0x61454e8045002628740f580370409001e0018041005a23cc025800680332284589400580060b640278005003209340c280dd00ba008407b8043000e08640ce821b0236087402685e30bca07fc00f810301fa0ea44fe803f09bd007e101801e8017002c253400d801a03ba027c091003d0136095801e8097306400f404997c2007a023c289003d0116510801e808700340e04001803e076c000404184b6007a01fc00d091d00f6118801e807700340854039801a064a01bc739000100d600681828067340c000400f883e003a018c61f000100b6161801e8057021400f40298192007a013c42f001d00961c480008047)) (q (ReplayFast.packedGroup 2 0x61401e802b069a00d2003c00b01ba001c0028003001a0044009882705d200ec0178027053d003600380150016001400182d9001a00640078011004e106c0178025103620f40c28a9d0052006a00ac0090ed1002e00a801100150056001800701ba004c00b80150012001400cc02300620062009c2d904ca) (q (ReplayFast.packedGroup 1 0x1da40018041018e03641968001069a00e407c80470592177c008824112b60eac2548048800b0014001800b000e0d14157803b05d21dc406e82d904ca) (ReplayFast.packedGroup 0 0x740028001001208d45ff80328003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480750 : (runProg 6 (evenMask 217) (s2480750,get4 s2480750 0) p2480750).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  intro h3 h28 h44 h58 h64 h94 h120 h122 h124
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u9 := (R u3 (R u1 Z9 1) 3)
  have u67 := (R u3 Z88 3)
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u7 (R u3 Z303 3) 7)
  have u15 := (R u7 (R u3 Z311 3) 7)
  have u23 := (R u7 (R u3 Z312 3) 7)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u33 := (R u3 Z3911 3)
  have u97 := (R u3 Z3912 3)
  have u39 := (R u3 Z3917 3)
  have u103 := (R u3 Z3918 3)
  have u60 := (R (R u3 Z3933 3) u124 124)
  have u4 := (R u7 (R u3 (R u1 Z89 1) 3) 7)
  have u11 := (R u7 (R u3 (R u1 Z99 1) 3) 7)
  have u19 := (R u7 (R u3 (R u1 Z100 1) 3) 7)
  have u35 := (R u7 (R u3 (R u1 Z101 1) 3) 7)
  have good : Claims4 f s2480750 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1076,(R (R Z2166 u108 108) u122 122),(R u57 Z2928 57)⟩,⟨(R (R Z464 u2 2) u9 9),(R (R Z1314 u28 28) u58 58),Z2369,(R Z3236 u64 64)⟩,⟨Z693,Z1515,(R Z2562 u58 58),Z3632⟩,⟨Z905,(R Z1762 u97 97),Z2760,(R u3 Z3935 3)⟩⟩,⟨⟨⟨Z179,Z4058,Z179,Z179⟩,(R u71 Z1163 71),(R u44 Z2228 44),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z486,Z1378,Z2394,(R u120 Z3304 120)⟩,⟨Z754,Z1585,(R Z2616 u19 19),Z3775⟩,⟨Z950,(R Z1870 u108 108),(R u120 Z2794 120),Z3959⟩⟩,⟨⟨⟨Z287,Z4108,Z287,Z287⟩,(R u120 Z1215 120),Z2299,(R u57 Z3106 57)⟩,⟨Z575,Z1432,Z2439,Z3420⟩,⟨Z800,Z1608,(R u60 Z2649 60),Z3858⟩,⟨(R (R Z996 u4 4) u28 28),(R u101 Z1940 101),Z2845,Z3981⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4148,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u57 Z1248 57),Z2343,(R (R Z3180 u58 58) u64 64)⟩,⟨Z635,(R Z1498 u94 94),(R Z2487 u108 108),Z3570⟩,⟨Z859,(R Z1658 u94 94),(R u120 Z2685 120),Z3883⟩,⟨Z1023,(R u121 Z2100 121),(R u120 Z2901 120),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4038,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1102,Z2170,(R u121 Z2937 121)⟩,⟨Z472,(R (R Z1337 u94 94) u122 122),Z2373,Z3258⟩,⟨(R Z702 u94 94),Z1519,(R Z2567 u58 58),Z3665⟩,⟨Z909,(R (R (R Z1814 u67 67) u97 97) u103 103),Z2773,Z3941⟩⟩,⟨⟨⟨Z184,Z4064,Z184,Z184⟩,(R u71 Z1171 71),(R u44 Z2234 44),(R u57 Z3012 57)⟩,⟨Z522,Z1389,Z2412,(R Z3313 u124 124)⟩,⟨(R (R Z780 u8 8) u15 15),Z1590,Z2630,Z3783⟩,⟨Z958,(R u101 Z1901 101),Z2798,Z3963⟩⟩,⟨⟨⟨Z293,Z4132,Z293,Z293⟩,(R u120 Z1221 120),(R u101 Z2311 101),(R u57 Z3118 57)⟩,⟨Z584,(R Z1444 u124 124),Z2464,Z3509⟩,⟨Z804,(R (R Z1631 u28 28) u64 64),(R u60 Z2656 60),Z3862⟩,⟨Z1001,(R u120 Z2049 120),(R u120 Z2886 120),Z3987⟩⟩,⟨⟨⟨Z386,Z4156,Z386,Z386⟩,(R u121 Z1271 121),Z2349,Z3187⟩,⟨(R Z646 u69 69),Z1503,(R u57 Z2499 57),Z3577⟩,⟨Z879,Z1749,(R Z2697 u124 124),(R u3 Z3899 3)⟩,⟨Z1053,(R Z2112 u97 97),(R u120 Z2907 120),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1123 u94 94),(R Z2217 u108 108),(R u121 Z2941 121)⟩,⟨Z478,Z1341,Z2377,Z3262⟩,⟨(R u71 Z739 71),Z1557,(R Z2589 u122 122),Z3710⟩,⟨Z913,Z1847,(R u120 Z2783 120),Z3945⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4072,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1177,(R u44 Z2238 44),(R u121 Z3038 121)⟩,⟨Z529,Z1393,Z2420,Z3333⟩,⟨Z790,Z1595,Z2640,Z3816⟩,⟨(R Z967 u67 67),(R u37 Z1913 37),(R (R (R Z2829 u23 23) u39 39) u56 56),Z3971⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1225,(R u101 Z2320 101),(R u121 Z3138 121)⟩,⟨(R Z595 u108 108),Z1485,Z2475,Z3534⟩,⟨(R u65 Z840 65),Z1641,(R u60 Z2667 60),Z3874⟩,⟨Z1007,Z2055,(R u120 Z2890 120),Z3993⟩⟩,⟨⟨⟨(R u65 Z422 65),Z4167,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1279 121),Z2358,(R (R Z3207 u94 94) u122 122)⟩,⟨Z653,Z1507,(R u121 Z2525 121),Z3593⟩,⟨Z894,Z1753,(R u101 Z2732 101),(R u3 Z3907 3)⟩,⟨Z1062,(R u44 Z2130 44),(R u120 Z2911 120),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4050,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1127 u94 94),(R Z2221 u108 108),(R (R u121 Z2945 121) u122 122)⟩,⟨Z482,(R (R (R Z1365 u11 11) u19 19) u28 28),Z2381,Z3294⟩,⟨(R u71 Z746 71),Z1581,(R Z2593 u122 122),Z3745⟩,⟨Z944,(R Z1866 u108 108),(R u120 Z2790 120),Z3953⟩⟩,⟨⟨⟨Z267,Z4078,Z267,Z267⟩,Z1209,(R u60 (R u44 Z2243 44) 60),(R Z3050 u124 124)⟩,⟨(R Z541 u67 67),Z1425,(R Z2432 u103 103),Z3341⟩,⟨Z796,Z1603,Z2644,Z3830⟩,⟨(R (R (R Z991 u4 4) u19 19) u28 28),(R u101 Z1936 101),(R u120 Z2837 120),Z3975⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4142,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1229,Z2332,(R u121 Z3149 121)⟩,⟨Z599,(R Z1494 u94 94),(R Z2483 u108 108),Z3564⟩,⟨(R u65 Z849 65),(R Z1654 u94 94),Z2677,Z3879⟩,⟨Z1019,Z2064,(R u120 Z2896 120),Z3999⟩⟩,⟨⟨Z452,(R (R Z1310 u28 28) u58 58),Z2365,(R Z3232 u64 64)⟩,⟨Z682,Z1511,Z2545,Z3615⟩,⟨Z901,Z1757,(R u101 Z2742 101),(R u3 Z3923 3)⟩,⟨(R Z1072 u69 69),Z2148,(R u57 Z2923 57),Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4033,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1080,(R (R Z2167 u108 108) u122 122),(R (R u57 Z2929 57) u58 58)⟩,⟨Z467,Z1316,Z2370,Z3240⟩,⟨(R Z699 u94 94),Z1516,(R Z2563 u58 58),Z3635⟩,⟨Z906,(R Z1763 u97 97),Z2762,(R u3 Z3937 3)⟩⟩,⟨⟨⟨Z181,Z4059,Z181,Z181⟩,(R u71 Z1165 71),(R u60 (R u44 Z2229 44) 60),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z487,Z1381,(R (R Z2404 u15 15) u39 39),(R u120 Z3305 120)⟩,⟨Z758,Z1586,(R (R Z2618 u19 19) u35 35),Z3776⟩,⟨Z952,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u120 Z2795 120),Z3960⟩⟩,⟨⟨⟨Z288,Z4109,Z288,Z288⟩,(R u120 Z1217 120),(R u101 Z2304 101),(R u57 Z3110 57)⟩,⟨Z577,Z1434,(R u44 Z2442 44),Z3458⟩,⟨Z801,(R (R Z1628 u28 28) u64 64),Z2650,Z3859⟩,⟨Z997,(R u101 Z1941 101),Z2847,Z3982⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4151,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1265 121),Z2345,(R (R Z3181 u58 58) u64 64)⟩,⟨Z637,Z1499,Z2488,Z3572⟩,⟨Z864,Z1712,(R u120 Z2686 120),Z3886⟩,⟨Z1032,(R u121 Z2102 121),(R u120 Z2903 120),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1105,Z2213,(R u121 Z2938 121)⟩,⟨Z473,(R Z1338 u122 122),Z2374,Z3259⟩,⟨(R Z703 u94 94),Z1520,Z2577,Z3666⟩,⟨Z910,(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z2776 u56 56),Z3942⟩⟩,⟨⟨⟨Z185,Z4067,Z185,Z185⟩,(R u71 Z1172 71),(R u60 (R u44 Z2235 44) 60),(R u57 Z3014 57)⟩,⟨Z523,Z1390,Z2414,Z3318⟩,⟨Z785,Z1591,Z2636,Z3784⟩,⟨Z961,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2799,Z3964⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4133,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1222,(R u101 Z2313 101),(R u121 Z3132 121)⟩,⟨Z586,(R Z1445 u124 124),Z2465,Z3510⟩,⟨Z805,(R (R Z1632 u28 28) u64 64),Z2657,Z3864⟩,⟨Z1002,(R u120 Z2051 120),(R u120 Z2887 120),Z3990⟩⟩,⟨⟨⟨(R u65 Z415 65),Z4157,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u121 Z1274 121),Z2351,Z3198⟩,⟨(R Z647 u69 69),Z1504,(R u121 Z2516 121),Z3579⟩,⟨Z882,Z1750,Z2700,(R u3 Z3901 3)⟩,⟨Z1054,Z2117,(R u120 Z2908 120),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1124 u94 94),(R Z2218 u108 108),(R u121 Z2942 121)⟩,⟨Z479,(R (R (R Z1362 u11 11) u19 19) u28 28),Z2378,Z3263⟩,⟨(R u71 Z740 71),Z1560,Z2590,Z3713⟩,⟨Z914,Z1848,Z2784,Z3948⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4073,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1182,(R u60 (R u44 Z2239 44) 60),(R u121 Z3039 121)⟩,⟨Z535,Z1421,Z2427,Z3335⟩,⟨Z791,Z1597,Z2641,Z3820⟩,⟨(R Z968 u67 67),(R u101 Z1932 101),(R u120 Z2833 120),Z3972⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4139,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u120 Z1226 120),(R u101 Z2322 101),(R u121 Z3142 121)⟩,⟨(R Z596 u108 108),Z1487,Z2476,Z3548⟩,⟨(R u65 Z843 65),Z1642,(R Z2670 u56 56),Z3875⟩,⟨Z1012,(R u120 Z2056 120),(R u120 Z2891 120),Z3994⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z1280 121),Z2359,(R (R Z3209 u94 94) u122 122)⟩,⟨Z657,Z1508,(R u121 Z2529 121),Z3596⟩,⟨Z895,Z1754,(R u101 Z2734 101),(R u3 Z3909 3)⟩,⟨Z1064,(R u44 Z2132 44),(R u57 Z2919 57),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4053,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1128 u94 94),(R u44 Z2224 44),Z2999⟩,⟨Z483,(R (R (R Z1366 u11 11) u19 19) u28 28),Z2382,(R u120 Z3298 120)⟩,⟨(R u71 Z748 71),Z1582,Z2594,Z3746⟩,⟨Z945,Z1867,(R u120 Z2791 120),Z3954⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u8 8),Z4105,(R (R (R Z270 u2 2) u5 5) u8 8),(R (R (R Z270 u2 2) u5 5) u8 8)⟩,Z1210,(R u44 Z2245 44),(R u60 (R u44 Z3060 44) 60)⟩,⟨(R Z545 u67 67),Z1426,(R Z2434 u103 103),Z3376⟩,⟨Z797,Z1604,Z2645,Z3833⟩,⟨(R (R Z992 u19 19) u28 28),(R u101 Z1937 101),(R u120 Z2839 120),Z3978⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4145,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1235,Z2335,(R u121 Z3150 121)⟩,⟨Z626,(R Z1495 u94 94),(R Z2484 u108 108),Z3566⟩,⟨(R u65 Z851 65),(R Z1655 u94 94),(R u120 Z2679 120),Z3880⟩,⟨Z1020,(R u57 Z2067 57),(R u120 Z2897 120),Z4000⟩⟩,⟨⟨Z456,(R (R Z1311 u28 28) u58 58),Z2366,(R Z3233 u64 64)⟩,⟨Z685,Z1512,Z2548,Z3616⟩,⟨Z902,Z1758,Z2748,(R u3 Z3925 3)⟩,⟨(R Z1073 u69 69),Z2150,(R u57 Z2924 57),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4034,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1083,(R Z2168 u122 122),(R u121 Z2935 121)⟩,⟨Z469,Z1328,Z2371,Z3253⟩,⟨Z700,Z1517,(R Z2565 u58 58),Z3661⟩,⟨Z907,Z1799,Z2770,Z3939⟩⟩,⟨⟨⟨Z182,Z4060,Z182,Z182⟩,(R u71 Z1167 71),(R u60 (R u44 Z2231 44) 60),(R u57 Z3010 57)⟩,⟨Z491,Z1384,Z2409,Z3306⟩,⟨Z770,Z1588,Z2627,Z3778⟩,⟨Z954,(R u101 Z1891 101),Z2796,Z3961⟩⟩,⟨⟨⟨Z290,Z4112,Z290,Z290⟩,Z1219,(R u101 Z2307 101),(R u57 Z3111 57)⟩,⟨Z578,Z1437,(R u44 Z2448 44),Z3472⟩,⟨Z802,(R (R Z1629 u28 28) u64 64),Z2651,Z3860⟩,⟨Z999,Z1957,Z2850,Z3983⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4152,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u121 Z1268 121),Z2346,(R Z3183 u58 58)⟩,⟨Z638,Z1501,(R u57 Z2490 57),Z3574⟩,⟨Z875,Z1726,Z2689,(R u3 Z3895 3)⟩,⟨Z1050,(R u121 Z2106 121),(R u120 Z2904 120),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1109,Z2214,(R u121 Z2939 121)⟩,⟨Z476,(R (R Z1339 u94 94) u122 122),Z2375,Z3260⟩,⟨(R Z704 u94 94),Z1553,Z2586,Z3668⟩,⟨Z911,Z1818,(R u120 Z2780 120),Z3943⟩⟩,⟨⟨⟨Z186,Z4070,Z186,Z186⟩,(R u71 Z1174 71),(R u44 Z2236 44),(R u121 Z3036 121)⟩,⟨Z525,Z1391,Z2415,Z3324⟩,⟨Z787,Z1592,Z2638,Z3789⟩,⟨(R Z964 u67 67),Z1905,Z2804,Z3965⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4134,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u120 Z1223 120),(R u101 Z2316 101),(R u121 Z3136 121)⟩,⟨Z593,Z1469,Z2470,Z3512⟩,⟨Z806,Z1638,(R u60 Z2661 60),Z3868⟩,⟨Z1004,(R u120 Z2053 120),(R u120 Z2888 120),Z3991⟩⟩,⟨⟨⟨(R u65 Z418 65),Z4160,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u121 Z1276 121),Z2354,(R Z3205 u122 122)⟩,⟨(R Z651 u69 69),Z1505,(R u121 Z2519 121),Z3589⟩,⟨Z891,Z1751,(R u37 Z2703 37),(R u3 Z3903 3)⟩,⟨Z1056,(R u44 Z2121 44),(R u120 Z2909 120),Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1125,(R Z2219 u108 108),(R u121 Z2943 121)⟩,⟨Z480,(R (R Z1363 u19 19) u28 28),Z2379,(R u120 Z3292 120)⟩,⟨(R u71 Z742 71),Z1566,(R Z2591 u122 122),Z3729⟩,⟨Z915,Z1857,Z2786,Z3951⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4074,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1193,(R u60 (R u44 Z2240 44) 60),(R u121 Z3040 121)⟩,⟨Z538,Z1422,(R Z2429 u103 103),Z3337⟩,⟨Z794,Z1598,Z2642,Z3822⟩,⟨(R Z969 u67 67),(R u101 Z1933 101),(R u120 Z2834 120),Z3973⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4140,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u120 Z1227 120),Z2325,(R u121 Z3143 121)⟩,⟨(R Z597 u108 108),Z1489,Z2477,Z3551⟩,⟨(R u65 Z845 65),Z1651,(R u120 Z2674 120),Z3876⟩,⟨Z1017,(R u120 Z2057 120),(R u120 Z2893 120),Z3997⟩⟩,⟨⟨Z436,Z1282,Z2361,(R (R Z3210 u94 94) u122 122)⟩,⟨Z675,Z1509,(R u121 Z2532 121),Z3613⟩,⟨Z897,Z1755,(R u101 Z2736 101),(R u3 Z3915 3)⟩,⟨Z1067,Z2135,(R u57 Z2920 57),Z4019⟩⟩⟩,⟨⟨⟨⟨Z87,Z4056,Z87,Z87⟩,(R u71 Z1158 71),(R u44 Z2225 44),(R u60 (R u57 Z3000 57) 60)⟩,⟨Z484,Z1372,Z2385,(R u120 Z3299 120)⟩,⟨(R u71 Z749 71),Z1583,Z2595,Z3752⟩,⟨Z947,(R Z1868 u108 108),(R u120 Z2792 120),Z3955⟩⟩,⟨⟨⟨Z284,Z4106,Z284,Z284⟩,(R u120 Z1212 120),Z2276,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨Z546,Z1428,Z2435,Z3415⟩,⟨Z798,Z1605,Z2646,Z3835⟩,⟨(R (R (R Z994 u4 4) u19 19) u28 28),(R u101 Z1938 101),(R u120 Z2841 120),Z3979⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4146,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1239 57),Z2339,Z3158⟩,⟨Z628,(R Z1496 u94 94),Z2485,Z3568⟩,⟨(R u65 Z853 65),(R Z1656 u94 94),(R u120 Z2680 120),Z3881⟩,⟨Z1021,(R u121 Z2093 121),(R u120 Z2898 120),Z4001⟩⟩,⟨⟨Z459,(R (R Z1312 u28 28) u58 58),Z2367,(R Z3234 u64 64)⟩,⟨Z687,Z1513,Z2554,Z3619⟩,⟨Z903,(R Z1760 u97 97),Z2753,(R u3 Z3927 3)⟩,⟨(R Z1074 u69 69),Z2161,(R u57 Z2925 57),Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4035,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z1091,(R (R Z2169 u108 108) u122 122),(R u121 Z2936 121)⟩,⟨Z470,(R (R Z1336 u94 94) u122 122),Z2372,Z3257⟩,⟨(R Z701 u94 94),Z1518,(R Z2566 u58 58),Z3663⟩,⟨Z908,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2771,Z3940⟩⟩,⟨⟨⟨Z183,Z4063,Z183,Z183⟩,(R u71 Z1169 71),(R u60 (R u44 Z2233 44) 60),(R u57 Z3011 57)⟩,⟨Z520,Z1388,Z2411,(R u120 Z3310 120)⟩,⟨Z774,Z1589,Z2629,Z3780⟩,⟨Z956,(R u101 Z1892 101),Z2797,Z3962⟩⟩,⟨⟨⟨Z291,Z4113,Z291,Z291⟩,Z1220,(R u101 Z2310 101),(R u57 Z3112 57)⟩,⟨Z580,(R Z1442 u124 124),Z2463,Z3508⟩,⟨Z803,(R Z1630 u64 64),(R u60 Z2655 60),Z3861⟩,⟨Z1000,Z2048,(R Z2858 u103 103),Z3984⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4153,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1270 121),Z2348,(R (R Z3184 u58 58) u64 64)⟩,⟨Z644,Z1502,(R u57 Z2493 57),Z3575⟩,⟨Z877,(R (R Z1734 u2 2) u33 33),(R u120 Z2692 120),(R u3 Z3897 3)⟩,⟨Z1051,(R u121 Z2109 121),(R u120 Z2906 120),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1121,Z2216,(R u121 Z2940 121)⟩,⟨Z477,(R (R Z1340 u94 94) u122 122),Z2376,Z3261⟩,⟨(R u71 Z736 71),Z1554,(R Z2588 u122 122),Z3670⟩,⟨Z912,Z1845,(R u120 Z2781 120),Z3944⟩⟩,⟨⟨⟨Z187,Z4071,Z187,Z187⟩,(R u71 Z1175 71),(R u60 (R u44 Z2237 44) 60),(R u121 Z3037 121)⟩,⟨Z526,Z1392,Z2418,Z3331⟩,⟨Z788,Z1594,Z2639,Z3795⟩,⟨(R Z966 u67 67),(R u37 Z1910 37),Z2806,Z3968⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4135,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u120 Z1224 120),(R u101 Z2317 101),(R u121 Z3137 121)⟩,⟨(R Z594 u108 108),Z1470,Z2471,Z3515⟩,⟨Z808,Z1639,(R u60 Z2662 60),Z3873⟩,⟨Z1005,(R u120 Z2054 120),(R u120 Z2889 120),Z3992⟩⟩,⟨⟨⟨(R u65 Z421 65),Z4161,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u121 Z1277 121),Z2356,(R (R Z3206 u94 94) u122 122)⟩,⟨Z652,Z1506,(R u121 Z2523 121),Z3591⟩,⟨Z892,Z1752,(R u101 Z2729 101),(R u3 Z3905 3)⟩,⟨Z1058,Z2124,(R u120 Z2910 120),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4049,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1126 u94 94),(R Z2220 u108 108),(R u121 Z2944 121)⟩,⟨Z481,(R (R Z1364 u11 11) u28 28),Z2380,Z3293⟩,⟨(R u71 Z745 71),Z1580,(R Z2592 u122 122),Z3733⟩,⟨Z916,(R Z1865 u108 108),Z2788,Z3952⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4077,(R Z191 u67 67),(R Z191 u67 67)⟩,(R (R (R Z1205 u8 8) u23 23) u56 56),(R u60 (R u44 Z2242 44) 60),(R u121 Z3041 121)⟩,⟨(R Z540 u67 67),Z1423,(R Z2430 u103 103),Z3339⟩,⟨Z795,Z1600,Z2643,Z3823⟩,⟨Z970,(R u101 Z1934 101),(R u120 Z2836 120),Z3974⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z4141,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u120 Z1228 120),Z2329,(R u121 Z3144 121)⟩,⟨(R Z598 u108 108),Z1490,(R Z2482 u108 108),Z3563⟩,⟨(R u65 Z847 65),(R Z1653 u94 94),Z2676,Z3877⟩,⟨Z1018,(R Z2059 u103 103),(R u120 Z2895 120),Z3998⟩⟩,⟨⟨Z440,Z1288,Z2362,Z3211⟩,⟨Z676,Z1510,Z2541,Z3614⟩,⟨Z899,Z1756,(R u101 Z2740 101),(R u3 Z3921 3)⟩,⟨(R Z1070 u69 69),(R Z2142 u58 58),(R u57 Z2922 57),Z4022⟩⟩⟩,⟨⟨⟨⟨Z178,Z4057,Z178,Z178⟩,(R u71 Z1161 71),(R u60 (R u44 Z2226 44) 60),(R u60 (R u57 Z3001 57) 60)⟩,⟨Z485,Z1375,Z2388,Z3300⟩,⟨(R u71 Z751 71),Z1584,(R Z2615 u35 35),Z3756⟩,⟨Z948,(R Z1869 u108 108),(R u120 Z2793 120),Z3958⟩⟩,⟨⟨⟨Z285,Z4107,Z285,Z285⟩,Z1213,(R u37 Z2278 37),Z3105⟩,⟨Z574,Z1431,(R u44 Z2436 44),Z3417⟩,⟨Z799,Z1606,Z2647,Z3854⟩,⟨(R (R (R Z995 u4 4) u19 19) u28 28),(R u101 Z1939 101),Z2843,Z3980⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4147,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1242 57),Z2341,(R (R Z3179 u58 58) u64 64)⟩,⟨Z631,(R Z1497 u94 94),(R Z2486 u108 108),Z3569⟩,⟨(R u65 Z854 65),Z1657,Z2683,Z3882⟩,⟨Z1022,(R u121 Z2096 121),(R u120 Z2900 120),Z4002⟩⟩,⟨⟨(R (R Z462 u2 2) u9 9),(R Z1313 u58 58),Z2368,(R Z3235 u64 64)⟩,⟨Z691,Z1514,Z2557,Z3620⟩,⟨Z904,(R Z1761 u97 97),Z2758,(R u3 Z3929 3)⟩,⟨(R Z1075 u69 69),(R (R Z2164 u108 108) u122 122),(R u57 Z2927 57),Z4029⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480750 ok2480750)
