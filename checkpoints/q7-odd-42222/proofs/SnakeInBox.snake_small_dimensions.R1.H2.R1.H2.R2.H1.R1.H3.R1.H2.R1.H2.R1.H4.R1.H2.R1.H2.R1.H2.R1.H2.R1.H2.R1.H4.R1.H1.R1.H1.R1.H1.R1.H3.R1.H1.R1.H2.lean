import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3539315) (lf 155653) (lf 155653)) (lf 123708011454617) (lf 140200551866551) (lf 1117020816129425608)) (node (node (lf 95118293082253) (lf 126454038577176) (lf 95118293082253) (lf 95118293082253)) (lf 100617059377319) (lf 128107668971721) (lf 7986798647)) (node (node (lf 117108525670547) (lf 17047126068) (lf 117108525670547) (lf 117108525670547)) (lf 11879702695) (lf 122610110881943) (lf 3326231)) (node (node (lf 102814874558611) (lf 126458065109076) (lf 102814874558611) (lf 102814874558611)) (lf 11437260579116744491030) (lf 17114587351) (lf 3227975))) (node (node (node (lf 2483200005) (lf 10200743943) (lf 2483200005) (lf 2483200005)) (lf 24741763391523) (lf 106115624206496) (lf 62129722662989)) (node (node (lf 1433735) (lf 125354795368476) (lf 1433735) (lf 1433735)) (lf 10920688686960707141640) (lf 7315497029) (lf 1007725)) (node (node (lf 17044108140563) (lf 109963645616186) (lf 17044108140563) (lf 17044108140563)) (lf 62125695672361) (lf 66526426767385) (lf 3195173)) (node (node (lf 121506572181645) (lf 136354743648356) (lf 121506572181645) (lf 121506572181645)) (lf 105015911276699) (lf 7181459491) (lf 3244369))) (node (node (node (lf 319495) (lf 1105987) (lf 319495) (lf 319495)) (lf 95119098552483) (lf 97926681115943859833552900) (lf 140203773452463)) (node (node (lf 11879587985) (lf 125355600674856) (lf 11879587985) (lf 11879587985)) (lf 10994736874783114616866) (lf 14430150867) (lf 3187075)) (node (node (lf 118209782210711) (lf 125357211287616) (lf 118209782210711) (lf 118209782210711)) (lf 864788446912512144) (lf 136903762026649) (lf 3211569)) (node (lf 10805829787) (lf 483373) (lf 1062977070778040516) (lf 3277151))) (node (node (node (lf 79791760605864921497911300) (lf 2080775) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8412490009117514285188) (lf 126457260597382) (lf 974899)) (node (node (lf 29138736029715) (lf 11543642156) (lf 29138736029715) (lf 29138736029715)) (lf 130304007577741) (lf 12544200349672429617172) (lf 3211529)) (node (node (lf 10330573015638421438472) (lf 117661166649416) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 12282388643) (lf 6241820701) (lf 3326269)) (node (lf 10625473221738958618640) (lf 35738356211743) (lf 131407277777063) (lf 3359083)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424633) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6644080675) (lf 140200551833759) (lf 1117020815994978472)) (node (node (lf 253969) (lf 92369446043676) (lf 253969) (lf 253969)) (lf 127005338427555) (lf 8560226109437932765320) (lf 206716776947830)) (node (node (lf 117108525703317) (lf 109963377180726) (lf 117108525703317) (lf 117108525703317)) (lf 12819226795) (lf 999917878962077846) (lf 3473689)) (node (node (lf 12550660251) (lf 15034138710) (lf 12550660251) (lf 12550660251)) (lf 11437512784544503480342) (lf 1013431976714764496) (lf 3424585))) (node (node (node (lf 10000343173) (lf 11274616839) (lf 10000343173) (lf 10000343173)) (lf 24741763391493) (lf 680003) (lf 7315693645)) (node (node (lf 2214731785) (lf 17046929436) (lf 2214731785) (lf 2214731785)) (lf 92919941079177) (lf 778319) (lf 893021)) (node (node (lf 47830836387863) (lf 15033909306) (lf 47830836387863) (lf 47830836387863)) (lf 62125695639569) (lf 119311441764505) (lf 3227943)) (node (node (lf 990879889489084556) (lf 17047535718) (lf 990879889489084556) (lf 990879889489084556)) (lf 104466155454634) (lf 15504007331) (lf 3391829))) (node (node (node (lf 1368199) (lf 14227767303) (lf 1368199) (lf 1368199)) (lf 125905692565667) (lf 125908377182341) (lf 70926084202545)) (node (node (lf 1204243) (lf 98967589650476) (lf 1204243) (lf 1204243)) (lf 102815948431523) (lf 14430134419) (lf 3252619)) (node (node (lf 7896026205551489900678) (lf 17047224384) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 3557187619) (lf 8265118743802991411352) (lf 3473717)) (node (lf 10671579287) (lf 532533) (lf 1062975421309026468) (lf 3228003))) (node (node (node (lf 110511187370117) (lf 94568200896536) (lf 110511187370117) (lf 110511187370117)) (lf 25841275035683) (lf 40136939708425) (lf 811091)) (node (node (lf 15944596496389) (lf 102266661453876) (lf 15944596496389) (lf 15944596496389)) (lf 1062944631225090188) (lf 121510330671253) (lf 3162383)) (node (node (lf 119307817394327) (lf 17047289928) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 15101304989) (lf 3277119)) (node (lf 123705863954589) (lf 11732417495893667069982) (lf 1071984270166769830) (lf 3211631)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (lf 11476967587) (lf 4362592289) (lf 7181459499)) (node (node (lf 385055) (lf 102265050841116) (lf 385055) (lf 385055)) (lf 8486285992611741450374) (lf 647245) (lf 16712007896)) (node (node (lf 99516339626117) (lf 15033876534) (lf 99516339626117) (lf 99516339626117)) (lf 16040583343) (lf 66526426882133) (lf 3277083)) (node (node (lf 6241361947) (lf 136353804124246) (lf 6241361947) (lf 6241361947)) (lf 104465887019174) (lf 1013431976446263456) (lf 3162443))) (node (node (node (lf 13221601413) (lf 12080021511) (lf 13221601413) (lf 13221601413)) (lf 55528088969221) (lf 55530505183301) (lf 15906668716)) (node (node (lf 5436088337) (lf 102265856147496) (lf 5436088337) (lf 5436088337)) (lf 1044931881915957412) (lf 62127843385361) (lf 17114579134)) (node (node (lf 84023517438318590189256710) (lf 136351925076026) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 106114751783085) (lf 136903762043081) (lf 3408169)) (node (lf 2214846491) (lf 855786745484361882) (lf 59930162274341) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 1835015) (lf 40133852209157) (lf 40133852209157)) (lf 125905692598437) (lf 125358554259588) (lf 13577380161132323242064)) (node (node (lf 10134659219) (lf 11543273516) (lf 10134659219) (lf 10134659219)) (lf 1417261) (lf 51132995624981) (lf 3326211)) (node (node (lf 13745439023113) (lf 14362001475) (lf 13745439023113) (lf 13745439023113)) (lf 3691405331) (lf 1810587) (lf 3408183)) (node (lf 14966841503) (lf 3557138461) (lf 61029808136231) (lf 3424613))) (node (node (node (lf 110512261177481) (lf 105563317338136) (lf 110512261177481) (lf 110512261177481)) (lf 56628003282983) (lf 12101460473106039095364) (lf 1859795)) (node (node (lf 46730922074117) (lf 12080242740) (lf 46730922074117) (lf 46730922074117)) (lf 4228259887) (lf 990909030104334484) (lf 3293455)) (node (node (lf 972861642219094152) (lf 15301640271) (lf 972861642219094152) (lf 972861642219094152)) (lf 12148162724) (lf 1826911) (lf 3440961)) (node (lf 88521223381137) (lf 140200686117051) (lf 128108608659625) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (lf 12013887651) (lf 106115624206496) (lf 7584194667)) (node (node (lf 1187975) (lf 10469629980) (lf 1187975) (lf 1187975)) (lf 22542605918217) (lf 1486246156383649858) (lf 16712007896)) (node (node (lf 7822122132367603810436) (lf 136351656640566) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 62125695688745) (lf 66526426882073) (lf 3277089)) (node (node (lf 88521223397517) (lf 1835120) (lf 88521223397517) (lf 88521223397517)) (lf 855784546461073558) (lf 7181475939) (lf 3293515))) (node (node (node (lf 7231862348606289805445) (lf 12482723847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88253503491431971867082756) (lf 55531042086981) (lf 62129856929839)) (node (node (lf 14026940557) (lf 11274936360) (lf 14026940557) (lf 14026940557)) (lf 1044931881915941000) (lf 1728595) (lf 8658034753)) (node (node (lf 118207768879251) (lf 12885549120) (lf 118207768879251) (lf 118207768879251)) (lf 106114751766673) (lf 136904298930389) (lf 3522857)) (node (lf 2080595991) (lf 532539) (lf 1603340847750348836) (lf 3539287))) (node (node (node (lf 40134926016521) (lf 15436144742) (lf 40134926016521) (lf 40134926016521)) (lf 99517413499013) (lf 98531217785703672605851654) (lf 13577380161132188794928)) (node (node (lf 14161207443) (lf 117659287601196) (lf 14161207443) (lf 14161207443)) (lf 95119232770189) (lf 12544200349672429731908) (lf 3490053)) (node (node (lf 10330320810210796666888) (lf 16643981379) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550840499) (lf 122060556353690) (lf 3359035)) (node (lf 35736342749209) (lf 11658630516849915559964) (lf 13208400242012120989734) (lf 3359079))) (node (node (node (lf 7379454313395251101828) (lf 116558433779736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 88859811084653856798556166) (lf 114912455614661) (lf 8121147495)) (node (node (lf 86321931657363) (lf 125356405981236) (lf 86321931657363) (lf 86321931657363)) (lf 4228243495) (lf 103367511432038939215151174) (lf 3522835)) (node (node (lf 32437539397651) (lf 2080847) (lf 32437539397651) (lf 32437539397651)) (lf 12148048020) (lf 15101321375) (lf 3195205)) (node (lf 123705863938193) (lf 140200686117039) (lf 136904835899593) (lf 3482023))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 286725) (lf 286725)) (lf 123708011454609) (lf 140200551866543) (lf 1117020816129425576)) (node (node (lf 95118293049477) (lf 10201464856) (lf 95118293049477) (lf 95118293049477)) (lf 127005338443943) (lf 128107132035209) (lf 7986667575)) (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 12819243183) (lf 999917878962176198) (lf 3375385)) (node (node (lf 10537361555) (lf 14227996756) (lf 10537361555) (lf 10537361555)) (lf 11437512784544503578662) (lf 140202699579551) (lf 3342663))) (node (node (node (lf 4630683653) (lf 10201653272) (lf 4630683653) (lf 4630683653)) (lf 29139809902627) (lf 12953452704) (lf 62129722662957)) (node (node (lf 1433759) (lf 126454307012636) (lf 1433759) (lf 1433759)) (lf 1333088032240467976) (lf 7315628109) (lf 1007709)) (node (node (lf 30238247673875) (lf 12482895930) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446957) (lf 123709622509781) (lf 3309861)) (node (node (lf 720662262378037388) (lf 17047519332) (lf 720662262378037388) (lf 720662262378037388)) (lf 105015911211163) (lf 106993846205060452603936802) (lf 3260753))) (node (node (node (lf 581639) (lf 13422878792) (lf 581639) (lf 581639)) (lf 99517145063587) (lf 125908377215173) (lf 16040902830)) (node (node (lf 14027071633) (lf 11275206696) (lf 14027071633) (lf 14027071633)) (lf 10994736881380318609451) (lf 1745107) (lf 3195139)) (node (node (lf 6715326495144419672198) (lf 126456722931776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1466419) (lf 136904298930377) (lf 3309873)) (node (lf 10805829783) (lf 483357) (lf 1062977070778040484) (lf 3318163))) (node (node (node (lf 84122371432581) (lf 2080903) (lf 84122371432581) (lf 84122371432581)) (lf 8412526037914533249156) (lf 126458200121478) (lf 1007715)) (node (node (lf 46730922074131) (lf 136350985551916) (lf 46730922074131) (lf 46730922074131)) (lf 792728653582860428) (lf 119311307530389) (lf 3227913)) (node (node (lf 88520954929301) (lf 15034024008) (lf 88520954929301) (lf 88520954929301)) (lf 12282388627) (lf 6241755165) (lf 3162431)) (node (lf 10625612834976808796176) (lf 34638576148527) (lf 1071984270166999238) (lf 3391851)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (lf 3422904355) (lf 9371810785588751483038) (lf 7315742819)) (node (node (lf 385041) (lf 94568469331996) (lf 385041) (lf 385041)) (lf 127005875298467) (lf 8560262138234951729288) (lf 1693423836756623448)) (node (node (lf 99516071190661) (lf 12214460470) (lf 99516071190661) (lf 99516071190661)) (lf 16040452267) (lf 999917328870719638) (lf 3490073)) (node (node (lf 12550627475) (lf 125358687682646) (lf 12550627475) (lf 12550627475)) (lf 100617327796375) (lf 8302034753247350751392) (lf 3457353))) (node (node (node (lf 11074084997) (lf 11275395112) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 811075) (lf 7315693613)) (node (node (lf 3288473609) (lf 94569274638376) (lf 3288473609) (lf 3288473609)) (lf 128104447402149) (lf 909391) (lf 1711438235333132380)) (node (node (lf 47832447000599) (lf 125356808634426) (lf 47832447000599) (lf 47832447000599)) (lf 62126769446929) (lf 123709622509769) (lf 3309863)) (node (node (lf 990878240020267148) (lf 16643981424) (lf 990878240020267148) (lf 990878240020267148)) (lf 104466155454618) (lf 126459139874978) (lf 3473749))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (lf 125906229436579) (lf 125358554284229) (lf 62129856716849)) (node (node (lf 1543675923) (lf 100067101294636) (lf 1543675923) (lf 1543675923)) (lf 95669055742114) (lf 1728659) (lf 3260675)) (node (node (lf 7896026205551422750854) (lf 13422362691) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187603) (lf 9150562459341049888920) (lf 3506485)) (node (lf 12819095707) (lf 4362444829) (lf 1062977070777794724) (lf 3309923))) (node (node (node (lf 110512261111941) (lf 98966247473176) (lf 110512261111941) (lf 110512261111941)) (lf 30239321546787) (lf 44535120453641) (lf 811059)) (node (node (lf 29139004497941) (lf 105565196386356) (lf 29139004497941) (lf 29139004497941)) (lf 1062946280693858444) (lf 990910679573217476) (lf 3211535)) (node (node (lf 720660063086346376) (lf 14227767375) (lf 720660063086346376) (lf 720660063086346376)) (lf 3557187621) (lf 14832803997) (lf 3309887)) (node (lf 106113677910169) (lf 106115691405495) (lf 1071983720075411622) (lf 3244399)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (lf 12013838499) (lf 35738356162593) (lf 109412288176133265261609002)) (node (node (lf 647199) (lf 105563585773596) (lf 647199) (lf 647199)) (lf 8486322024707295297670) (lf 876621) (lf 2040040)) (node (node (lf 117108525670533) (lf 125356540198966) (lf 117108525670533) (lf 117108525670533)) (lf 1450033) (lf 48934106603545) (lf 3326235)) (node (node (lf 2214830101) (lf 17047404630) (lf 2214830101) (lf 2214830101)) (lf 104465887019158) (lf 1013430876934635680) (lf 3195211))) (node (node (node (lf 11074183301) (lf 12080701492) (lf 11074183301) (lf 11074183301)) (lf 55528894341157) (lf 55531042054213) (lf 1941676)) (node (node (lf 5436219409) (lf 105564391079976) (lf 5436219409) (lf 5436219409)) (lf 8560081976655523119240) (lf 12396576851988690042896) (lf 140203706269886)) (node (node (lf 84023517546408279781031942) (lf 17047175226) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 106114751783081) (lf 119311441666201) (lf 3424553)) (node (lf 2214846487) (lf 4362559541) (lf 1603340847750594628) (lf 3408215))) (node (node (node (lf 40134925950981) (lf 1835143) (lf 40134925950981) (lf 40134925950981)) (lf 99517145063557) (lf 1630279) (lf 13577380161132323242032)) (node (node (lf 10403094675) (lf 109962706092076) (lf 10403094675) (lf 10403094675)) (lf 97318390292645) (lf 46734814781461) (lf 3350935)) (node (node (lf 18143619768329) (lf 1835075) (lf 18143619768329) (lf 18143619768329)) (lf 3959840803) (lf 1827027) (lf 3473719)) (node (lf 8191210140627843104918) (lf 434221) (lf 13208400242012121219142) (lf 3457381))) (node (node (node (lf 110512261243017) (lf 10201096216) (lf 110512261243017) (lf 110512261243017)) (lf 56628540153895) (lf 12101460469257547055112) (lf 1859763)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (lf 7449485359) (lf 990910679573102740) (lf 3326223)) (node (node (lf 972865490711134344) (lf 15435874383) (lf 972865490711134344) (lf 972865490711134344)) (lf 12148162708) (lf 192420910841886) (lf 3522881)) (node (lf 106113677893785) (lf 106115691372719) (lf 136904835915977) (lf 3408241)))) (node (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (lf 15235113123) (lf 12953567408) (lf 7315742821)) (node (node (lf 1302673) (lf 116558702215196) (lf 1302673) (lf 1302673)) (lf 26940786663433) (lf 5436448837) (lf 1007723)) (node (node (lf 7822230218758660702340) (lf 17047142454) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 62126769446959) (lf 66526426865737) (lf 3359011)) (node (node (lf 121506840682651) (lf 16644833400) (lf 121506840682651) (lf 121506840682651)) (lf 1531963) (lf 6778806307) (lf 3342667))) (node (node (node (lf 1105927) (lf 12483354682) (lf 1105927) (lf 1105927)) (lf 88255274414894044227608610) (lf 55531042021381) (lf 62129856897071)) (node (node (lf 10805715081) (lf 116559507521576) (lf 10805715081) (lf 10805715081)) (lf 1400875) (lf 5839167571) (lf 8657969217)) (node (node (lf 100615985504407) (lf 116561118134336) (lf 100615985504407) (lf 100615985504407)) (lf 106114751733905) (lf 123709622493337) (lf 3244331)) (node (lf 4228112407) (lf 3959857197) (lf 128108474425509) (lf 3277149))) (node (node (node (lf 40134926082057) (lf 917511) (lf 40134926082057) (lf 40134926082057)) (lf 125906229502117) (lf 98531217821735768159698950) (lf 1007735)) (node (node (lf 7748434236364146507923) (lf 15033794604) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 130303739125925) (lf 12544200349672429731860) (lf 3514795)) (node (node (lf 10330573015638421454868) (lf 2080835) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 12148170915) (lf 1810525) (lf 3244349)) (node (lf 18143888220177) (lf 1564735) (lf 131407277777123) (lf 3408231))) (node (node (node (lf 9887797121271134814221) (lf 117657945423896) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 88859811120685952352403462) (lf 114912455614601) (lf 8121147479)) (node (node (lf 99516071190675) (lf 126455917625396) (lf 99516071190675) (lf 99516071190675)) (lf 7449468967) (lf 103367511432038939215151126) (lf 3211543)) (node (node (lf 1270031589472165906) (lf 117661971955796) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 1499191) (lf 140202833862871) (lf 3227973)) (node (lf 123708011454621) (lf 140200686117023) (lf 136904835899561) (lf 3539313))))) (node (node (node (node (node (lf 286727) (lf 3375481) (lf 286727) (lf 286727)) (lf 1335331) (lf 140200551866527) (lf 1049465172316979368)) (node (node (lf 94567664820356) (lf 136349643374616) (lf 94567664820356) (lf 94567664820356)) (lf 127005875314855) (lf 8560262142083443769540) (lf 2039929)) (node (node (lf 86321931657349) (lf 105565330604086) (lf 86321931657349) (lf 86321931657349)) (lf 16040468655) (lf 999917878962176150) (lf 3408153)) (node (node (lf 12550643867) (lf 136353669906516) (lf 12550643867) (lf 12550643867)) (lf 11437512784544503578646) (lf 123710025212065) (lf 3375433))) (node (node (node (lf 4630814725) (lf 10469212167) (lf 4630814725) (lf 4630814725)) (lf 55528088969251) (lf 565315) (lf 7584194637)) (node (node (lf 95668115996806) (lf 10469900316) (lf 95668115996806) (lf 95668115996806)) (lf 1333091880732508168) (lf 663631) (lf 1056877)) (node (node (lf 47830433718291) (lf 116560715481146) (lf 47830433718291) (lf 47830433718291)) (lf 35737416572945) (lf 119311441764553) (lf 3162407)) (node (node (lf 8117288054694580748428) (lf 15435956326) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 102816351084699) (lf 15504023779) (lf 3342673))) (node (node (node (lf 1122439) (lf 647175) (lf 1122439) (lf 1122439)) (lf 125905424130211) (lf 117111478853765) (lf 62129856946257)) (node (node (lf 14027202705) (lf 136350717116456) (lf 14027202705) (lf 14027202705)) (lf 96218878664867) (lf 14295916691) (lf 3219847)) (node (node (lf 7895918115861830975622) (lf 12885819456) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3691421747) (lf 123709622395033) (lf 3375413)) (node (lf 12819112095) (lf 4362510381) (lf 8707908163813707907236) (lf 3342687))) (node (node (node (lf 92918464454789) (lf 85772107743256) (lf 92918464454789) (lf 92918464454789)) (lf 8412526040113556504708) (lf 1646665) (lf 1007699)) (node (node (lf 46731190509587) (lf 17047060524) (lf 46731190509587) (lf 46731190509587)) (lf 1062946280693907620) (lf 121510599237829) (lf 3326217)) (node (node (lf 84122774184073) (lf 13422690376) (lf 84122774184073) (lf 84122774184073)) (lf 12550824099) (lf 1567303803253391388) (lf 3211583)) (node (lf 88521357631641) (lf 34638576148511) (lf 1071984270166999206) (lf 3457387)))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 1204357) (lf 1204357)) (lf 87650737709102135901454371) (lf 1581121) (lf 7449960547)) (node (node (lf 647185) (lf 98966515908636) (lf 647185) (lf 647185)) (lf 127005875364007) (lf 8560262142083443769480) (lf 206716307161176)) (node (node (lf 117108257235077) (lf 116560447045686) (lf 117108257235077) (lf 117108257235077)) (lf 12819226791) (lf 1777753) (lf 3522841)) (node (node (lf 837756402579759250) (lf 126458199326806) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 1013431976714764448) (lf 3490121))) (node (node (node (lf 13221568645) (lf 11543085063) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 1613893) (lf 110016382146554406048989228)) (node (node (lf 5435957257) (lf 98967321215016) (lf 5435957257) (lf 5435957257)) (lf 97318121808009) (lf 1712209) (lf 17114710238)) (node (node (lf 47832446984211) (lf 126456320278586) (lf 47832446984211) (lf 47832446984211)) (lf 91882494649641645491191824) (lf 136904298930391) (lf 3326247)) (node (node (lf 990879889489035404) (lf 2080880) (lf 990879889489035404) (lf 990879889489035404)) (lf 104466155389082) (lf 1876069) (lf 3490133))) (node (node (node (lf 1122313) (lf 14362001415) (lf 1122313) (lf 1122313)) (lf 99517413531813) (lf 116561655931012) (lf 62129722499121)) (node (node (lf 1812127763) (lf 102266124582956) (lf 1812127763) (lf 1812127763)) (lf 102266259734699) (lf 1744981) (lf 3285391)) (node (node (lf 1253401) (lf 647235) (lf 1253401) (lf 1253401)) (lf 3959873587) (lf 1827037) (lf 3522869)) (node (lf 12819095703) (lf 532525) (lf 1892455) (lf 3375461))) (node (node (node (lf 92919001391241) (lf 100065759117336) (lf 92919001391241) (lf 92919001391241)) (lf 56627600613411) (lf 48933166964745) (lf 679987)) (node (node (lf 46731190542357) (lf 12080144436) (lf 46731190542357) (lf 46731190542357)) (lf 1433647) (lf 990910679573217428) (lf 3244303)) (node (node (lf 7969714099905612644488) (lf 14362001487) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3557072917) (lf 123709890928797) (lf 3350935)) (node (lf 123705863954585) (lf 106115691405487) (lf 136904835916005) (lf 3285391)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (lf 15235063971) (lf 4362477601) (lf 1941613)) (node (node (lf 647215) (lf 10469531676) (lf 647215) (lf 647215)) (lf 1384489) (lf 876623) (lf 2040024)) (node (node (lf 117110136348821) (lf 126456051843126) (lf 117110136348821) (lf 117110136348821)) (lf 26941189365801) (lf 66526426882121) (lf 3178785)) (node (node (lf 6241394717) (lf 15302656100) (lf 6241394717) (lf 6241394717)) (lf 100617260679318) (lf 1859683) (lf 3244363))) (node (node (node (lf 13221666949) (lf 12214255623) (lf 13221666949) (lf 13221666949)) (lf 55528357404677) (lf 46734143692805) (lf 1957999)) (node (node (lf 10805715085) (lf 11274838056) (lf 10805715085) (lf 10805715085)) (lf 1044928033423917192) (lf 123709085524113) (lf 140203706269886)) (node (node (lf 87421443301523) (lf 12885450816) (lf 87421443301523) (lf 87421443301523)) (lf 106114751766697) (lf 136903762043033) (lf 3457321)) (node (lf 4228128799) (lf 4362559533) (lf 1603340847750594596) (lf 3473751))) (node (node (node (lf 22541666230281) (lf 15301640199) (lf 22541666230281) (lf 22541666230281)) (lf 125906229469349) (lf 56630687899719) (lf 13577312605488510795824)) (node (node (lf 12013707411) (lf 11543371820) (lf 12013707411) (lf 12013707411)) (lf 97318390292621) (lf 51133264076869) (lf 3416479)) (node (node (lf 18143619751945) (lf 15301640259) (lf 18143619751945) (lf 18143619751945)) (lf 3959840787) (lf 1826971) (lf 3506487)) (node (lf 1318945) (lf 434205) (lf 13208400242012121219110) (lf 3506533))) (node (node (node (lf 6198790635083801870468) (lf 109961363914776) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 56628540137507) (lf 12101460473106039095304) (lf 1728691)) (node (node (lf 46732801187861) (lf 117659824472116) (lf 46732801187861) (lf 46732801187861)) (lf 3154468903) (lf 1761367) (lf 3391763)) (node (node (lf 972865490711117960) (lf 917583) (lf 972865490711117960) (lf 972865490711117960)) (lf 99517749035156) (lf 15101321431) (lf 3547567)) (node (lf 123705863938201) (lf 106115691372703) (lf 136904835915945) (lf 3441009)))) (node (node (node (node (lf 2483101701) (lf 3539325) (lf 2483101701) (lf 2483101701)) (lf 8338730055520019054755) (lf 12953567392) (lf 59930565189677)) (node (node (lf 1433745) (lf 117658213859356) (lf 1433745) (lf 1433745)) (lf 26940786647049) (lf 6241787981) (lf 1007675)) (node (node (lf 7822230220957683957892) (lf 105565599039546) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 35737416605737) (lf 48933972287513) (lf 3391779)) (node (node (lf 86322065875085) (lf 2080992) (lf 86322065875085) (lf 86322065875085)) (lf 3959840811) (lf 7181492323) (lf 3178833))) (node (node (node (lf 73735) (lf 12885426183) (lf 73735) (lf 73735)) (lf 88255274378863047984037892) (lf 97926090784102505085681668) (lf 13503521126143398363182)) (node (node (lf 11879456905) (lf 117659019165736) (lf 11879456905) (lf 11879456905)) (lf 32438747488291) (lf 5704933395) (lf 70926621089857)) (node (node (lf 118209782161559) (lf 117660629778496) (lf 118209782161559) (lf 118209782161559)) (lf 797232803100295312) (lf 136903762026697) (lf 3309867)) (node (lf 6375596055) (lf 3959857181) (lf 130307497681093) (lf 3162463))) (node (node (node (lf 79790579942186610048679940) (lf 1106032) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 125905692565637) (lf 127008023060679) (lf 974947)) (node (node (lf 1220629) (lf 125355869110316) (lf 1220629) (lf 1220629)) (lf 130303739125901) (lf 12544182333624451366932) (lf 3547567)) (node (node (lf 10330573011789929414664) (lf 13422420040) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 12148170899) (lf 6241820749) (lf 3277117)) (node (lf 35736342732825) (lf 35738356244535) (lf 128108608643239) (lf 3457383))) (node (node (node (lf 86321394720901) (lf 15033630744) (lf 86321394720901) (lf 86321394720901)) (lf 100616656707747) (lf 119311039013061) (lf 8121147447)) (node (node (lf 117108257235091) (lf 12080513076) (lf 117108257235091) (lf 117108257235091)) (lf 7449600047) (lf 103367511405016791359471638) (lf 3227927)) (node (node (lf 87421711769747) (lf 15034122324) (lf 87421711769747) (lf 87421711769747)) (lf 34638307680279) (lf 123710025162911) (lf 3342661)) (node (lf 106113677861009) (lf 105015911309487) (lf 128108474212521) (lf 3359091))))) (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (lf 2617548835) (lf 140200551833775) (lf 1117020816129196200)) (node (node (lf 139271) (lf 17046896664) (lf 139271) (lf 139271)) (lf 100617059360931) (lf 7969930299079227113608) (lf 1693423836756623448)) (node (node (lf 99516339658901) (lf 12214362166) (lf 99516339658901) (lf 99516339658901)) (lf 11745452199) (lf 972895731106496662) (lf 3424537)) (node (node (lf 102815008776339) (lf 17047388244) (lf 102815008776339) (lf 102815008776339)) (lf 11437512780695877238806) (lf 123710025179297) (lf 3408201))) (node (node (node (lf 78582687194285503361908741) (lf 10470088732) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 55528357404707) (lf 581699) (lf 7584194605)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (lf 1333091880732491784) (lf 647239) (lf 1056861)) (node (node (lf 30238650343447) (lf 117660227125306) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446953) (lf 136903762043093) (lf 3211559)) (node (node (lf 990879889489084564) (lf 136354877866086) (lf 990879889489084564) (lf 990879889489084564)) (lf 855786745484361882) (lf 15369789603) (lf 3375445))) (node (node (node (lf 1237127) (lf 1105999) (lf 1237127) (lf 1237127)) (lf 99517413499043) (lf 125907571875973) (lf 62129856946225)) (node (node (lf 7674638256168252833928) (lf 17047027752) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 102816082665643) (lf 1761491) (lf 3227907)) (node (node (lf 7896026202252887867526) (lf 136352327729216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 3959857203) (lf 136904298930329) (lf 3391797)) (node (lf 14966595743) (lf 4362510365) (lf 1044961022799544484) (lf 3514795))) (node (node (node (lf 92919001325701) (lf 92369177608216) (lf 92919001325701) (lf 92919001325701)) (lf 1368103) (lf 44535120453701) (lf 1007667)) (node (node (lf 46732801122323) (lf 100067638165556) (lf 46732801122323) (lf 46732801122323)) (lf 1062946280693907596) (lf 119311307415701) (lf 3195149)) (node (node (lf 119307280507029) (lf 136352864600136) (lf 119307280507029) (lf 119307280507029)) (lf 12550824083) (lf 15101305045) (lf 3244351)) (node (lf 106113677910173) (lf 11732417495893935505438) (lf 1044962122311188646) (lf 3309933)))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 1335429) (lf 1335429)) (lf 11208532131) (lf 4362592305) (lf 7449960491)) (node (node (lf 253959) (lf 100066027552796) (lf 253959) (lf 253959)) (lf 6715398561535624495238) (lf 8560262142083443753096) (lf 206716776947800)) (node (node (lf 117110136316053) (lf 117659958689846) (lf 117110136316053) (lf 117110136316053)) (lf 16040452263) (lf 48934106603593) (lf 3195163)) (node (node (lf 1286173) (lf 14362214486) (lf 1286173) (lf 1286173)) (lf 855784546461073558) (lf 1013431976714698912) (lf 3539273))) (node (node (node (lf 11074117765) (lf 11543830572) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 46734412161093) (lf 1941732)) (node (node (lf 3288604689) (lf 100066832859176) (lf 3288604689) (lf 3288604689)) (lf 792726454291169416) (lf 62127843418185) (lf 17114710206)) (node (node (lf 47832447049751) (lf 12483166266) (lf 47832447049751) (lf 47832447049751)) (lf 97318524526761) (lf 123709622509721) (lf 3375401)) (node (node (lf 1302559) (lf 17047683192) (lf 1302559) (lf 1302559)) (lf 102816283967642) (lf 55531981545509) (lf 3539285))) (node (node (node (lf 22541666164741) (lf 14362402902) (lf 22541666164741) (lf 22541666164741)) (lf 95119098552453) (lf 125357748953220) (lf 70926083956785)) (node (node (lf 82814444134824463330082835) (lf 105564659515436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102266259726498) (lf 51132995625029) (lf 3293443)) (node (node (lf 18143619768341) (lf 14227767363) (lf 18143619768341) (lf 18143619768341)) (lf 3691405347) (lf 1810643) (lf 3359031)) (node (lf 14966579351) (lf 532509) (lf 61029808365639) (lf 3391845))) (node (node (node (lf 110511187435657) (lf 102264782405656) (lf 110511187435657) (lf 110511187435657)) (lf 30239724216359) (lf 44535120437257) (lf 13651140118577370775602)) (node (node (lf 29138736029701) (lf 109963242962996) (lf 29138736029701) (lf 29138736029701)) (lf 3288719399) (lf 972894631594852500) (lf 3260687)) (node (node (lf 972865490711134356) (lf 1835087) (lf 972865490711134356) (lf 972865490711134356)) (lf 1387137825643986964) (lf 123160135106716) (lf 3375425)) (node (lf 123708011454623) (lf 106115691405471) (lf 128108608659657) (lf 3309935)))) (node (node (node (node (lf 89070240841860) (lf 3391869) (lf 89070240841860) (lf 89070240841860)) (lf 11476983971) (lf 11806492703664705503264) (lf 62129722712165)) (node (node (lf 9961593105864873607174) (lf 109961632350236) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 26940786663461) (lf 876611) (lf 16712007896)) (node (node (lf 117110136283269) (lf 12214730806) (lf 117110136283269) (lf 117110136283269)) (lf 35737416622121) (lf 48934106505241) (lf 3211553)) (node (node (lf 6241361941) (lf 15436873830) (lf 6241361941) (lf 6241361941)) (lf 104465886920854) (lf 6913040483) (lf 3260747))) (node (node (node (lf 13221798021) (lf 12214919222) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 55530236715013) (lf 62129856929895)) (node (node (lf 11879456909) (lf 109962437656616) (lf 11879456909) (lf 11879456909)) (lf 1044931881915957384) (lf 14027391120) (lf 8658034801)) (node (node (lf 100615582834835) (lf 109964048269376) (lf 100615582834835) (lf 100615582834835)) (lf 97318390276241) (lf 123709622493385) (lf 3506473)) (node (lf 6375612447) (lf 4362559517) (lf 1603336999258325028) (lf 3490135))) (node (node (node (lf 40133852274697) (lf 15301927012) (lf 40133852274697) (lf 40133852274697)) (lf 125905424130181) (lf 98530627489893313900199942) (lf 13577380161132323012656)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (lf 130304007577771) (lf 51132995510293) (lf 3482023)) (node (node (lf 48930482233353) (lf 917571) (lf 48930482233353) (lf 48930482233353)) (lf 12282405043) (lf 1728667) (lf 3522871)) (node (lf 18144022470681) (lf 368669) (lf 13208400238163494748198) (lf 3539301))) (node (node (node (lf 7379382255801213173892) (lf 10201194520) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 56628540203047) (lf 12101460473106039078920) (lf 15168323762)) (node (node (lf 46732801122309) (lf 15033860148) (lf 46732801122309) (lf 46732801122309)) (lf 4228243499) (lf 48934106488855) (lf 3490067)) (node (node (lf 1269787) (lf 16643981391) (lf 1269787) (lf 1269787)) (lf 99517749035156) (lf 17114603743) (lf 3178821)) (node (lf 106113677893777) (lf 140200686117047) (lf 128108608430249) (lf 3457393)))) (node (node (node (node (lf 4630585349) (lf 3383707) (lf 4630585349) (lf 4630585349)) (lf 1351717) (lf 106115624206496) (lf 7584194661)) (node (node (lf 1302663) (lf 15033663516) (lf 1302663) (lf 1302663)) (lf 1333091880732508196) (lf 6241755205) (lf 8255283293)) (node (node (lf 1237015) (lf 12482797626) (lf 1237015) (lf 1237015)) (lf 26941055115281) (lf 66526426865689) (lf 3178789)) (node (node (lf 88521223348365) (lf 15301738596) (lf 88521223348365) (lf 88521223348365)) (lf 94905178124557991190806554) (lf 6913024035) (lf 3211601))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (lf 88255274414894044026257412) (lf 97926681079912863791333380) (lf 13503516619794991923246)) (node (node (lf 14026940553) (lf 15033761832) (lf 14026940553) (lf 14026940553)) (lf 58827831861283) (lf 5839151123) (lf 3162371)) (node (node (lf 118209782145171) (lf 15033958464) (lf 118209782145171) (lf 118209782145171)) (lf 864788446912544912) (lf 119311307448473) (lf 3326251)) (node (lf 6375858207) (lf 483381) (lf 130307766132933) (lf 3211615))) (node (node (node (lf 79791760533807327459983364) (lf 16644104312) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 125906229436549) (lf 117661167575174) (lf 974931)) (node (node (lf 15944596496403) (lf 126455380754476) (lf 15944596496403) (lf 15944596496403)) (lf 97318390243469) (lf 12544200348022960848916) (lf 3178761)) (node (node (lf 10330573015638421454856) (lf 116561655005256) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 12550856883) (lf 51132995575837) (lf 3309885)) (node (lf 35736342700049) (lf 35738356211759) (lf 131407277777095) (lf 3539303))) (node (node (node (lf 95117487743109) (lf 125354526933016) (lf 95117487743109) (lf 95117487743109)) (lf 127004935774371) (lf 114912455598217) (lf 7986798679)) (node (node (lf 99516339626131) (lf 136351522422836) (lf 99516339626131) (lf 99516339626131)) (lf 11879702699) (lf 103367511432038939215052822) (lf 3277079)) (node (node (lf 102815008792731) (lf 125358553464916) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 140202833862815) (lf 3211591)) (node (lf 123705863905425) (lf 105015911309471) (lf 136904835670185) (lf 3391859))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe124d8c44309d5 0x17524d9c4fb0cda 0x5a4dac2770c76 0x84416549b781f6) (w 0x90c12980169373 0x26f60fd841e9377 0x26fe0fc81e90149 0x201c4e0c8190e8d)) (q (w 0x271640c88069387 0x200c3ca49c7902e 0x272600484990d8e 0x1ea24e5c0dd06ed) (w 0x1b743b949cd9032 0x273e263850a8ee7 0x1d244e8c7f90fa5 0x1b1a4eac5b513a7))) (q (q (w 0x1baa364c0090d92 0x2404b86c3102a 0x2766405877093af 0x8542d549db9012) (w 0x3400a826093bb 0x278640f874e93bf 0x1f344f1c81f0fb1 0x279e265867693cb)) (q (w 0x1a524f4c9e11009 0x206440b45418a82 0x1b6e36d87ac902f 0x2923d6c42d09b9) (w 0x2924f5c1ef0406 0x85c14949ed83ee 0x7ac0fe80a48527 0x25c36986f293df)))) (q (q (q (w 0xbaa4f8c7830de7 0x156c35549f38102 0x1754335838693eb 0x4541bb49f78d02) (w 0x1ba440986de93f3 0x19ba030c09700c2 0x7fc05247fd8ffa 0x27f622685c693f7)) (q (w 0x27fe07e84c509d9 0x1c12500c6db0e95 0x5743a387059032 0x281626085029407) (w 0x2582503c6dd0e99 0x9cc2ea4a098a32 0x283626186769417 0x283e0818117002d))) (q (q (w 0x2846125825f002d 0x284e0e480d70285 0x179250ac9e31009 0x19da50bc5a50be2) (w 0x202c4044a19898a 0x28761ab83929437 0xe4a3abc6dd0ead 0x40c00b4a1f826e)) (q (w 0xd7408183729443 0x289626085069447 0x13b2513c5ed0d25 0x7340a24a298ada) (w 0x1722515c391072a 0x20543c94a2d8c66 0x28be04b84990dd6 0x28c63a7881f0e05))))) (q (q (q (q (w 0x19da519c5270d29 0x27843974a358b4e 0x28e633985c6946f 0x1a624dbc10b136d) (w 0x17b434846998bf6 0x28f62bd86ac9477 0x28fe2fe82550569 0x29062a2820102e5)) (q (w 0x1f42521c83b002d 0x131406d47d19016 0x291e42580a4948b 0x2372524c5110d15) (w 0x27344034a4b849a 0x2512527c4dd149b 0xaba528c8e1066a 0xdca529c335049a))) (q (q (w 0x1c3a52ac35d01f6 0x276c20b470f902a 0x295e25d84dc93b7 0x8040b64a598a22) (w 0x2976228848a94b7 0x1ac252fc4c309d9 0xd6c1b84a6187e2 0x29961f883aa94c7)) (q (w 0x1f3a533c24306e1 0x29ae3f98a699032 0x1f3a536c3330149 0xd841ca4a6f938a) (w 0x7140524a7184fa 0x1eaa53ac30314e7 0x29253bc7d30ff2 0xfdc35743ef87de)))) (q (q (q (w 0x29ee1a2836e94f3 0x171a53eca0706dd 0x13142774a7f8886 0x2a0e22e85069503) (w 0x2032542c6bd11f9 0x1f4c3448a878dae 0x2a260e386b08fa7 0xe4a545c2850569)) (q (w 0x91c1b84a8d8812 0x2a461238376951f 0x19f434489c314f5 0x2a4e12282b49387) (w 0x5a54ac3090149 0x163254bc36706ca 0x280426e4a998aee 0x2a6e14080a49403))) (q (q (w 0xae254ec3eb0725 0x29254fc2b7041e 0x1074550c3f907f6 0xf141d988cc9547) (w 0x29416383ac954b 0x2aa60fa893e954f 0xe3a555c6b71105 0x10041c94aad87fa)) (q (w 0x2ac619780a4955f 0xeac1d781c51529 0xfbe1f683ee952b 0x1b4e24c86d30f35) (w 0x1632559c2c9075d 0x9041574ab58af6 0x2ae60bf80a4956f 0x252255dc57b0d61)))))) (q (q (q (q (q (w 0x1adc4cc4abd8af6 0x100c20280a4957f 0x2b0e308839e9583 0x71c0e286b11339) (w 0x9541ba4ac583da 0x2b261e688da958f 0x1ac2554c1f31551 0xff41d44acb8afe)) (q (w 0x2b3e3c98498959b 0x1702568c5ff0d25 0x156c27845c18886 0x2ae61638ab895a7) (w 0xeaa566c2c71599 0x2b34052817f07fe 0x160e2c180a495ab 0x2ada56bc2c90751))) (q (q (w 0x7940524ad9866a 0x11cc056847095b7 0x2b7e25d84fa95bb 0x2b8605580a9082d) (w 0x2b8e1d585550d69 0x2b9623185f708bd 0x16d2573c8150d85 0x4f45414ae98b2e)) (q (w 0x1b043c8849895d7 0x30418280a48f23 0x226c22e8a0495db 0x1434290851f112e) (w 0x226c28d889695df 0x141428484c108ba 0x14345778865027a 0x2bc61fb86b095df)))) (q (q (q (w 0x2bbc34786bd1126 0x228c44e888f0af6 0x22a433c867b0cfa 0x2bce35b88a495df) (w 0x2bbc4524af58d12 0x122a577c89f15ea 0x13ba57ac069088a 0x131c2814af7821a)) (q (w 0x171a57dc57515f3 0x19da57ec2570892 0x17bc2e34aff8982 0x13c2580c5a50886) (w 0x3040524b038986 0x95c15a41c7838e 0x1bbc3f68768960b 0x78402d84b28ed3))) (q (q (w 0x1ba436087150f3a 0xa7c15382f9012e 0xd641b841e18162 0xd7c1f583aa8d83) (w 0x1ec640f87b0960f 0xa7a584c2730545 0x1041c34b0b84e6 0xfec4f64b0d807e)) (q (w 0x264a4f6c41b0846 0x9cc1c14b0f8256 0x17bc2f34b118d02 0x1a3a589c5a508ba) (w 0x4f41ca4b158a42 0x7b60f689fa962f 0xad42e3802d0899 0x2c6657e825713f7))))) (q (q (q (q (w 0x11c431a84530bd5 0x27643834b1b8cae 0x2c7622385c693b3 0x203c385c7c70e15) (w 0x2c86347815b163f 0x148458a8b1f02b9 0x85c1674b1f80b6 0x9cc2eb4b23860e)) (q (w 0x9bc1f18382964b 0x1b143758097164f 0x49c33e80090d86 0x1e5a362c34d0246) (w 0x1eec366c4990d9a 0x2ca611482a68f2f 0x246a595c27d0721 0x19e433e89a915d6))) (q (q (w 0x19e428d868c95d7 0x2cbe07984dc965b 0x26a2598c5f10b85 0x151c34a4b338cf2) (w 0x2cde02d8160966b 0x17e43484b398a3a 0x2cf621684e09677 0xe4a59fc5350d29)) (q (w 0x10cc52b4b41827a 0x16dc33484dc9687 0x165c31185b4968b 0x2d2621985b8968f) (w 0x16ca5a5c13d0a0d 0x29a43984b4d8b2e 0x1c1638287a8969f 0x2d4639a87f90e11)))) (q (q (q (w 0x1f3e3d487cf1689 0x12625a9c6bd1359 0x19f448d4b558f2a 0x4fe09f839496af) (w 0x197c2db8a7709b9 0x1b54403868d0cba 0x96c1bb46d58f9e 0x2d6612a83708f9f)) (q (w 0x136a399c80b0e65 0x19ec25d868d149a 0x56c02a86c496b7 0xa141c846c582c2) (w 0x2d7e4f4868c96bb 0x25c3ce88130dd1 0x1b5e36b873496c3 0x1a4239aca870e69))) (q (q (w 0x4541b94a878be6 0x2d96087837296c7 0x1c32375c6eb012d 0x202c38346dd8dba) (w 0xce419880a48e0f 0x2da622a85d696cf 0x2dae09586830709 0x1a525b6c2670549)) (q (w 0x19b426d4b6f8a5a 0x1d1c3d48b7186de 0x10b430a85c896e7 0x2d362198b4c96eb) (w 0x275a5bbc22f14f5 0x78a5bcc1270246 0x1b1c38a800901be 0x1bb437488031026))))))) (q (q (q (q (q (q (w 0x199426d4b7b812e 0x1a5e2a1869696fb 0x2dfe2ce859f1391 0x174c13a86371391) (w 0x2e0621a8b7f0bae 0x13745c1ca770b65 0x2e1625d850f0866 0x2e1e08280f9002d)) (q (w 0x13ba5c4c0f302c1 0xdda5c5c3750cea 0xc345394b8d8cea 0x13b2539c3950726) (w 0xe1a5c7c4c10a4a 0x2d3c2da4b91868a 0xa9a5a7c5971616 0xd641bb4b93845e))) (q (q (w 0x1e6e3cd8498972b 0x25225cbc3c91291 0x106a5ccc8a9078e 0x131c2834b9b866a) (w 0x13e43d88784973b 0x16a433b4b9f88e2 0x293652684d89743 0x572371c8030dc5)) (q (w 0x4ac0ae4ba38246 0x2e9e33d8686974b 0x223bdc8030ef5 0x6b235fc8130d7e) (w 0x69a5d4c08103e2 0xb2410e4bab8302 0x2ebe16482e2975b 0x2925d8c6b71289)))) (q (q (q (w 0x1ac5824bb39076 0x2ed635b8688960b 0x2ede3158627133d 0x114c5dcc4bb09f9) (w 0x2ef633284d89777 0x2efe2da865d0d0d 0x20125e0c06d018d 0x2a843584bc38f62)) (q (w 0x4f40b94bc5896a 0x2f2625a8590978f 0x2f2e20384090149 0x2222536c33b14d9) (w 0x2f142c84bcd8ad2 0xfcc0524bc58af6 0x15342814bcf87ea 0x7340524bd18a9e))) (q (q (w 0x7cc100856e97a7 0x2f5e09b816a97ab 0xe4c1c8813b1535 0x2f6e25d84da97b3) (w 0x171612885a50b89 0x2f7633484d30b6d 0x2f7e1ea85691125 0x29343454be1927e)) (q (w 0x1a2a526c4bb0a22 0x11742814be393d2 0x220c5ea8bc497cb 0x1434288851f131e) (w 0x22925f3c85d099a 0x14ac5e281fb07aa 0x1adc42e8999135a 0x294198841e97d3))))) (q (q (q (q (w 0x15a44524beb9542 0x2fb635b899901ea 0x2fb45ad8be9131d 0x156c4d6899917ce) (w 0x14ac5e24be78d6e 0x2f9e5f38be0978b 0x107a5f4c5691121 0xf6c20f4bed87e2)) (q (w 0x2fc604081a297df 0x2fce33d867d121d 0x2a5a5fac5510755 0x15445fa81a30106) (w 0x2fe655c82e697ef 0x2c425fdc5111311 0x2fdc2b74bfd868a 0x300628f887c97ff))) (q (q (w 0xbac601c6150d55 0x2dcc26d821f0cca 0x206c2ad80dd0342 0x20643d488091016) (w 0x79c55341a1900e 0x66e2b78bff0336 0x1a2c1df81a11252 0x2a9e266856f1802)) (q (w 0x2b6417185f70525 0x1a2a149c241153e 0x2c4c4cb41a18342 0xb8c4ca8b11042e) (w 0x207c10f822f0e9e 0xd145da88051386 0x2fec48888bf1332 0x374266856f0342)))) (q (q (q (w 0x24542998be4953f 0x2a7c33e867917e6 0x3e408280170526 0x153c2a8854d0346) (w 0x27419c806f0102 0x13342b78bd50132 0x153e1df89288527 0xa4c54fc85307de)) (q (w 0xce420f429387b6 0x2b6614984cd17aa 0x25a377c7ed0ddd 0xca43b4c3e70ed2) (w 0x2f5420f4be58632 0x2f9c266829317f7 0x2e1c0d14bff97c2 0x5fc1d682c905aa))) (q (q (w 0x214c052854f170f 0x292602c4cd0ade 0x19f44884b87970e 0x2ffc1988c04980f) (w 0x2f545f3829315b2 0xf4c46d84cd17c2 0x6842a881a28527 0x2b660fb83390102)) (q (w 0x2a7c5ffc4cd0ade 0x300456c4a9f9802 0x2a9a56cc4cd0ade 0x2a9e54f8ad910a6) (w 0x292602ca9f0839 0x79c553833110a6 0x13342b78ad9180a 0x2f9c14988db180e)))))) (q (q (q (q (q (w 0x1642149c3d317c2 0x15145ea84b50a9a 0x2b6622e8508954f 0x24ca390c8150e41) (w 0x2a841f78c05877e 0x11408e816c9813 0x302400880470016 0x2f541b48aa70ad2)) (q (w 0x22a208ec545099a 0x13345fd4aa787aa 0xf541df889097f7 0x47608e8bfa9813) (w 0x290602380451481 0x29041f783bf17d1 0x12b431a86569483 0x2945658aa697f7))) (q (q (w 0xcc41ea88271482 0x4762b4811d0672 0x2fcc5ab88371789 0xf544454a418cfa) (w 0x47608e8569154f 0x187c45085fd0b95 0x199421686ab0c2a 0x2dcc26d84e1043e)) (q (w 0x2064079881b0f52 0x201c43288a51016 0x2f1634583d51012 0x2192605c3f11575) (w 0x1b4a606c51f07aa 0x1aac36886190c4a 0x88c33284bd0012 0x1ea45b984db045a)))) (q (q (q (w 0x202c40c80f31036 0x209444a88991112 0x20244038865114a 0x303434583d5178a) (w 0x223a369c55b0ad2 0x19f452083d503f6 0x2f9c149811d0da6 0x1c5208ec3d317c2)) (q (w 0xfba149c6e91026 0x146c4b146d397fe 0x66c0fb8bf69483 0x13342b781a10da6) (w 0x474520893f10a6 0x15bc3698b868337 0x13345ea83390662 0x10720d0ca4110a6))) (q (q (w 0xce419880a503ce 0x66c0d08a9f10a6 0x47449f84cd0ade 0x68614980968337) (w 0x301c1df819b1251 0x66e1e988db157e 0x2b2c5f5429397be 0x12f44e4456f87e2)) (q (w 0x2dcc26d822d0446 0xce42b746d38f52 0x15a445483f1083e 0x29061ea84cd17aa) (w 0xf545208569104d 0xf54149819b17d2 0xf544474293877e 0x6cc1f34a418ad2))))) (q (q (q (q (w 0x9d45c4815d0706 0x26d45c0800908d2 0x205445186c70eca 0x1e543c985f11006) (w 0x18643698499179a 0x225441283450cfa 0x12f433480251132 0x18542e5842f09b6)) (q (w 0x138421684331142 0x3cc5b9821f0f52 0x199435588a50ab6 0x206c38687a909b6) (w 0x2064079874f0fb2 0x225c40f880b0eea 0x2024408880710ca 0x303434583d5100a))) (q (q (w 0x66c2b483bf0cfa 0x29042ad8293023a 0xa4e5d8811d8336 0xfc420f85850d61) (w 0x27ac2b7442f935a 0xcc419c885d135a 0xa4c2b48c09085e 0x4760cd811d0d6e)) (q (w 0x47455385690335 0xb2400b411d87a6 0xa4e1af8ad48337 0x2fd2217c6790d0d) (w 0x153c1f5856f86be 0x1aaa2a7c93f023a 0x1cc0ba46c7938e 0x1c365e589488da7)))) (q (q (q (w 0x2f3a2a7c5690a9d 0xe3a3a7c3f710c6 0x14221c7c0470092 0x10044a44793827a) (w 0x224a3d4c91d0f2b 0x20262a787d987aa 0x30124e3c6b71359 0x30242b783eb07ee)) (q (w 0x5060a083928adf 0x2906288851f10f5 0x4742a7856f1011 0x153e35b88e0823b) (w 0x69a2b7cac11291 0xe8c1714809830a 0x87c53d4a9f8352 0x2045d48a9f01ba))) (q (q (w 0x20443ba874d0ade 0x19f441f811d0d16 0x2af449e4abf9552 0x2af628685110b1a) (w 0x2afc565c3bf1239 0x47449f8aa9157a 0xeba55ecbb1120a 0xb540418abf952e)) (q (w 0x2b560e281cb0352 0x3045b9c1850351 0x2b5656a80a50102 0x4745658303107e) (w 0x132c06d4abd957a 0x5c0bf80f9026a 0xb1c1648a97014a 0x2e0617582e50106)))))))) (q (q (q (q (q (q (q (w 0x2e025c3c0dd1011 0x2eba5c0c2eb0102 0x41453d8017043e 0x2045d480dd01f2) (w 0x6a455c82e29713 0x2ebe54b83a89573 0x2ae45e2c08305ba 0x27143444ab99702)) (q (w 0x20fc08e8b890e8e 0x2e1c1b747478cfa 0x1a2440887750e9a 0x4743a38ab9043e) (w 0x1d1e1a2867d107e 0xb9c07c81050335 0x6a20cdc0811752 0xb645d749c597f2))) (q (q (w 0x2e040cd89c50106 0x5c54b8ad68337 0x1d1a4e2c0f9020a 0x1d1e5d88acb1552) (w 0x20fc08e89c50359 0xb540418bae938b 0x2ae455489c49573 0x1ff23a3c83f0e8e)) (q (w 0x1d1c56547fd903e 0x15ba3a3c905157a 0x29ec10f8a9f0102 0x1a2c40887750e9a) (w 0x147c33e883f023a 0x15be4388bb101e6 0x24fc4df84031291 0x2b522b7c83f0ade)))) (q (q (q (w 0x20fc08e856f0606 0x27160c083aa8adf 0xb240418017152e 0x24fa55ec2e505d6) (w 0x2dcc56ac2c7137e 0x87c55e8bc505c6 0x20443ba874d14f6 0x19f441f811d0d16)) (q (w 0x2ec443880f30a3e 0x2e1e0c283ac9703 0x2b541744b8985ae 0x1d3453d821f1712) (w 0x19f434588110eea 0x20fc55c80f30a3e 0x2e0455c8b731762 0x21c441f811d0ade))) (q (q (w 0x1f6448287471596 0x2dca3a3c7950adf 0x1d1c0cd874d978a 0x66e3ec883f023a) (w 0x2b2c0cd8aa90fb1 0xcc0c0811a8337 0x2a7c3cac1ad0352 0xff41ff80a50102)) (q (w 0x47426683691596 0xffe0cd856f107e 0xe9a3a6c74d1579 0x1d343ca82d9030a) (w 0x224c1ff8acb06be 0x474266836907aa 0x66e0cd856f107e 0x20fc49f81f90e19))))) (q (q (q (q (w 0xf54449819b0ade 0xe9e0c283aa8337 0xf54449819b06be 0x2b2a0cdcacb0ade) (w 0x169c10e43ff8e8e 0x66c55c8b728e1b 0x2b2c1ff811d107e 0xa4c48e43ff8fb2)) (q (w 0x3042b7883f077e 0x29d20cdc19b07fe 0x66c3ec43ff8182 0x15be40f87588337) (w 0x1d1e40689d10b71 0x1ad20cdc4230335 0x194157474d8ae2 0x1b0e36180088eb3))) (q (q (w 0x1bea3cac6350d69 0x25a3ecc00915ce 0x4ac27d46ef8dde 0x108254fc4bb14eb) (w 0x165c2ea4ab987ee 0x1acc5fd858e957b 0x284a565caa10afe 0xc2c1654a13808e)) (q (w 0x51e023814695ab 0xa42147c049051d 0x11c0a442918092 0x50e02381428293) (w 0x5120a5c0470295 0x11403b4145808e 0x1d6022807480ef 0x2a3a03cc04500f1)))) (q (q (q (w 0xfc0984a8f86b6 0x4ce01f81328263 0x115a259c4a50965 0x10c22c44578086) (w 0x116e021845a88b3 0x17a02ec03d00b9 0x109421e405f807a 0x11062128440887b)) (q (w 0x18fa2b9c4a90ae5 0x109421f463f8956 0x168e21585a2887f 0x9ea13cc04104f1) (w 0x12ac31e427b8082 0x28fe0398a3e8c7b 0x2b32548c35b1521 0x14fc57a4acd86be))) (q (q (w 0x17162f885c495cf 0xe4a4dac6811369 0x144c54f4af586be 0x18601e8060953f) (w 0x2dfa5adc51116b5 0xfc5bc4b738856 0x2dfe1938be496f3 0x220f0c4a503c1)) (q (w 0x1b2c00446d18da2 0x2636780088d97 0x25a013c6d9004d 0x1ba404b46cf8dda) (w 0x25e37880968db3 0x33a374c6f5019d 0x1be406746ed8dee 0x1bc638e820c819f)))))) (q (q (q (q (q (w 0x1262106c71b0419 0x1f242d144998f32 0x168e3e585a28deb 0x184a37bc7e30c25) (w 0x1f8430946f98fca 0x1c6e3ff866e8c27 0x832337c8010cdd 0x207c309420d903e)) (q (w 0x1c763fc878a8c27 0x1fda3c5c7f90fb9 0x1fe437c47998ff2 0x1e363e3878c8df3) (w 0x9a3dbc7c70f6d 0x1f1c37640278f8e 0x1ba640c86e88ddb 0x1bda378c8190de1))) (q (q (w 0x206438d46f79032 0x1e2640587888e37 0x33a39cc7750e71 0x204c3de40cf8eea) (w 0x1c9640987248eeb 0x1b623b1c8130ec5 0x205437346d99026 0x1de640a87788dcf)) (q (w 0x2b3a361c8150d85 0x200c3c047bd902a 0x1bf640186fc8f03 0x1bd2394c8030e51) (w 0x1fb43d146f59006 0x1b2e3f686ca8f47 0x25a004c7c30011 0x1f0c24c40978f86)))) (q (q (q (w 0x1b963b686e48933 0x1c4a380c76d0e01 0x1db439647138eda 0x1cfe3b6873e8e5b) (w 0x1b423b0c76d0ec1 0x109c22b46d18eda 0x1166213845888af 0x115a22dc42708b5)) (q (w 0x129c22c4457894e 0x116e253845a88b3 0x5a3b6c841002d 0xec00b47c38096) (w 0x1f2642380168f8f 0x5a3e5c843002d 0x20ac00b47dd905e 0x1f8e43180168fc3))) (q (q (w 0x5a3f2c857002d 0x216400b47ed904e 0x1fe642780168fef 0x5a3ffc84b002d) (w 0x20fc00b48019066 0x202e41b80169007 0x5a409c85f002d 0x214c00b48159046)) (q (w 0x207e42e80169033 0x2baa415c683153d 0x6d40f04a9f8a66 0x2d54314823c83c3) (w 0x8f635f86c90e3e 0xe0a0c5c18b002d 0xd141c24acf868a 0x222411788a095d7))))) (q (q (q (q (w 0x2e2633a84f09703 0xeb255fc551157d 0x2ebe1f780a502fe 0x2f16460861f1185) (w 0x1ff2522c3671489 0xce45d74bcd8b36 0x10041d44baf8662 0xa2c3f14bd586be)) (q (w 0xd2c3644bdf9666 0x6145834be18692 0xd7c20083b0960f 0x1454290887a8763) (w 0x2f94504887497cb 0x221c29089689413 0x205428c87f897cb 0xdc31782ea97cf))) (q (q (w 0xcd42104be98892 0x2d9c09d8af497eb 0x28ba5fbc3eb0832 0x275a5fcc31b0c32) (w 0x2fee4a9896f10a2 0x52a5ffc08105c5 0xa9a603c1c901ae 0x26c19e4c0d8456)) (q (w 0x17b42d289fc867b 0x129c4f8845a981f 0x9ac11082a293e3 0x304e19086589823) (w 0x2de260ac43509c1 0x15c43584c1784d6 0x2dac41583db1833 0x30764f087b11837)))) (q (q (q (w 0x121a60bc26f182d 0x87c4e54c1f88ba 0xd7407f83729843 0x582612c8191847) (w 0x1c743844c2780aa 0x17cc29886909853 0x30b63118b489857 0x204a617c82b124d)) (q (w 0x136a618c11101fe 0x2aec46d4c33897a 0x15c44158c3591b2 0x13c1514c378d62) (w 0x56c02a8b789873 0x16c1534c3b82c2 0xb040bd839e987b 0x108c19c8aa2987f))) (q (q (w 0x31062198b449547 0x1fd2621c5970bad 0x9cc62147898f12 0x1e0422c4c458d02) (w 0x1dd438a4c478d9e 0x1540db81e30ae6 0x1edc0ae815b1056 0x4ac28987550e16)) (q (w 0x312622984708eeb 0x312e34a852d10f9 0x163a626c0dd06e5 0x18d43294c4f895a) (w 0x314e182864298a3 0x1aba62ac79918a1 0x2ae61fb8ab918a6 0x19da629c35706e1))))))) (q (q (q (q (q (q (w 0x3fc40140d981b2 0x31663d8870298af 0xf6c47b8abb1201 0x3176068814498b7) (w 0x317e1c88395039a 0xe5406e811f02b9 0xa9410f826706ea 0x16d2630c357054e)) (q (w 0x15dc3584c638456 0x319e296892898cb 0x150c4944c698d2a 0x3182636c92118d7) (w 0x1e1a630c7390dba 0x3144357478794d2 0xfc01e815c98a3 0x310628e8c4098df))) (q (q (w 0x99c638c11f0731 0x10741fa8b6698e7 0x19b45974c758846 0x1f5450386db06de) (w 0xd0263bc5b70fae 0x16d263cc0a30136 0x46a30bc6170b32 0x150c59d4c7b81a6)) (q (w 0x31fe2a18a8698fb 0x1072640c3130845 0x96c2e54c8387ee 0x321e12c8378990b) (w 0x16e4644c4390f79 0x16bc26e4c8b8c2e 0x1b0c25e8c8d8ffa 0x2d12647c2250462)))) (q (q (q (w 0x322664786171912 0x323e26e843b0d85 0x3224336835306aa 0x166c5ee87fc9913) (w 0x1ff25eec353044a 0x78a648c4290856 0x127c21f41a18342 0x1b0c25e84db09ba)) (q (w 0x324e36c86eb0eee 0x12ec25e87d90265 0xc940ef84168fb3 0x3256189829e864b) (w 0x325e214842509b9 0x326626d849f09b9 0x326e1348209053d 0x32760278025054d))) (q (q (w 0x1ddc1a98bcd087d 0x2f363cd87910da2 0x2b0e2b78ac30ff9 0x276e19389db0d1d) (w 0x327e24e849b09c1 0x328625284ab0cad 0x57a651c35706e5 0x175a652c03f007a)) (q (w 0xd344834ca78b3e 0x16c1514c919922 0x32ae307839e9953 0x32b646d825b1329) (w 0x1b24375863916a9 0x44440a4caf8d86 0x741524cb181fe 0x77c0b04cb3853e))))) (q (q (q (q (w 0x4445214cb580aa 0x16d265cc0ff196f 0x5441524cbb844a 0x32f6135834f070e) (w 0x32fe1908327119d 0x239a660c3db0d5d 0x15dc2c74cc38cfa 0x13ec08f8392998b)) (q (w 0x3326189841e998f 0x2ad2665c67b15bd 0x76c0b04ccd8a56 0xc7c1534ccf80aa) (w 0x300455a8a4099a3 0x126c2594cd38a1a 0x2d865b084b299ab 0x335e329865905f6))) (q (q (w 0xd5c66cc3f70725 0xd5c1fb839099b7 0x38c0908b2099bb 0x18843de4cdf8a3e) (w 0xe12310c6171916 0x19e42e94c8b87ca 0x31ce63982a499c3 0xa92671c6390ca5)) (q (w 0xa9a672c2a7040e 0xde2673c04f0462 0x169c2e44ce9843e 0x33b62d3801699d7) (w 0x108a565cacb17d5 0xc143574cef96ce 0x33ce38f823e99e3 0x33d61c18c170709)))) (q (q (q (w 0x33de110826b053d 0x1b24594c04f1651 0x18dc2e94cf999ee 0x33f6263867699f7) (w 0x28ba67fc3f71575 0x25564b8895510aa 0x28ba680c0dd0f59 0x170a681cc6f192e)) (q (w 0x1b62682c5a50bde 0x1b243de81210c72 0x12cc3d0879f0f3a 0x2f32090c6590ca6) (w 0x19743348a2f19be 0xa742da86170b72 0x13c02a81210632 0x201459c8b2102c2))) (q (q (w 0x201c53488110dba 0x147c347880d0f32 0x1c5c31c87bc9a0f 0x1ba2684c1e30342) (w 0x1e843648355097a 0x1aa459e85c89a17 0x13c6854d0d8c2a 0x6c458f815d0966)) (q (w 0x194c0588d090366 0x204436e88070cb2 0x147c347880d0f32 0x32ee2cd8cba9a17) (w 0x32944e68c971a0d 0x29a465d88110dba 0x341e28f868f100e 0x10ac687c5991391)))))) (q (q (q (q (q (w 0x38c07884d70b66 0x204436e8ca51a0e 0x1a3c4038a691976 0x12ac3284d078a3e) (w 0x15746838d11894a 0x205c34e861f0d56 0x1a3c4068799100e 0x1e742594d078a3e)) (q (w 0x1384027843e9a27 0x2f3268acb3902c2 0x19ac32e86690dda 0xa742da86170b72) (w 0x6c458f815d009e 0xc6419481a10366 0x20146378c971a16 0x273440886dd101e))) (q (q (w 0x1a3c4038a691976 0x2c3441a46ed8a3e 0x345e64e843e961b 0x1374328866d1955) (w 0x1ddc3ce843f0966 0x337c0dd81b90d7e 0x15bc09083191926 0x1e6440389cd100a)) (q (w 0x2c8459c8ca5101a 0x1b740b08055009e 0x48628f868f1022 0x6e60dd81b9073d) (w 0x196414e829b0419 0x6e436c879d0966 0x168415f86f90c72 0x20142b7812106a6)))) (q (q (q (w 0x2ce4652880d0f32 0x1b740b080551642 0x48628f868f1022 0x19a422b85d70c7d) (w 0x296418c829b0cbe 0x10fc328865909ba 0x1dfc3cf87770966 0x12643de87910fde)) (q (w 0x273440289e30242 0x2ce44068799100e 0x1b740b08055009e 0x48628f868f1022) (w 0x2d5c4888ccd1211 0x232a31cc67d17e6 0xd0c1a6837704b6 0x10a421284d88df3))) (q (q (w 0x24261ae880a8fdf 0x96c0d683770106 0x28ba655c8cb111e 0xe1c18c83290376) (w 0x20144f08cbd0706 0x19f413588110e72 0x1e6c36882051956 0x5441514cbd81ba)) (q (w 0x1bac16081b89a33 0x8fc61e83190652 0x1afc361873b0e3e 0x1ce4402856f0d92) (w 0x3fc445473b9022 0x97c12d824b0fba 0x346e1ab8ca306e2 0x6c60da81b1073d))))) (q (q (q (q (w 0x342c684860f06a6 0x31bc402856f0ca6 0x1e6468888110dba 0x342628f868f101a) (w 0xca468ec0b10cb1 0x345c64e873a9a3f 0x154194815d19ca 0x157431286aa8e77)) (q (w 0x6c438a81e29a43 0x32f42d086110d7e 0x1aac68f84d10ffa 0x348440687990ade) (w 0x32441e18807102e 0x2c3407880e30d3a 0x27841e080dd0df2 0x184628f868f100a))) (q (q (w 0x1c561bc82df0831 0x250430f86ed1a0d 0x201c40b8d211272 0x2c3634e851f0d1e) (w 0x325c6908d070241 0x20343cc8d11139a 0x1a3c40388170d3a 0x343c2d941218a3e)) (q (w 0x24d441e89411976 0x3fc08888189a1f 0x336c4864d23913e 0x212459086c5023e) (w 0x20144f0896b129e 0x13c34788110dba 0x1a3c40886dd02c2 0x1e5e3cb856499b7)))) (q (q (q (w 0x34960ae829b070d 0x11ca693c52112bd 0x2a443ff4d2980b6 0x2f3c38a4d2b8306) (w 0xd6c3ff47158102 0x254c5174d2d86ba 0x256c5174d2f90a2 0x96c1bc4d3190c2)) (q (w 0x38c07884d71a1e 0x200a687c93901ba 0x3fc0888d0d0b4e 0x34ce12d837901ba) (w 0x207a69ac0af02c1 0x20c1bb835d06b6 0x23844cf81ad04b6 0xd6c3f14d37914a))) (q (q (w 0x96c041837706ba 0x22a44d188e5035a 0x32ac1ad83769a73 0x169c6864cab84b6) (w 0x19f45ee89c89a77 0x23840d68715122e 0x1fbc42e885b114a 0x1c540d64d3d81ba)) (q (w 0x218c45488e51a7f 0x12643f34d4196ae 0x1d0c196462d8c5a 0x34f26a1c0970fcf) (w 0xd345884d3d92ea 0xee41df88ea9a8b 0x1541948ce49a8f 0x1d0c1968ce49a93))))))))) (q (q (q (q (q (q (q (q (w 0x1d0e37580970d86 0x20c1bb835d1029 0x32c443f81ad04b6 0xdda6a5c2051976) (w 0x353633985a71962 0x20c1ae835b1029 0x2d126a7c1ad06ee 0x29a44e6843b0462)) (q (w 0x354612d8370968b 0x2ce426e81b30fb1 0x1f6628f8433163e 0xde41ae835b196d) (w 0x60c5214cb786e2 0x32e40d681a70106 0x290c04181ac9aa7 0x34ec65c4d559972))) (q (q (w 0x224412d837901ba 0x24741e688cd079e 0xd741ad8d549a77 0x37407683771122) (w 0x35661bf82a49aaf 0x332c49b8ccd1279 0x6cc0db8949163e 0x81468583190342)) (q (w 0xde407f81111006 0x2c34090825b1a3e 0x20343cc88050f62 0x224c41e89351272) (w 0x233c687893f0786 0xee4355855d0782 0x201c53488170d3a 0xee44a2851f0d1e)))) (q (q (q (w 0xf0c6998892961b 0x187c3138941119e 0x1a3c40389cd0772 0x25d46814d0b8a3e) (w 0x209444a8a2e9a1f 0x2d542cd86c89a67 0x3fc08887c89ab7 0x169467089729abb)) (q (w 0x25ce25584a70b2a 0x83613482bd0419 0x19a425e85b10d92 0x136c2708b450cda) (w 0x832134c9cd0fde 0x1b241a982250b36 0x1fbc13480e301e2 0x2bc153420d939a))) (q (q (w 0x15427081610b62 0x342c1dc894484d3 0x135c2d947ef961a 0x29a468385990dda) (w 0x1a74355855d0786 0x1e646888807102e 0x2c3628f868f101a 0x48468f8c811a11)) (q (w 0x1aac2ae83c3081a 0x1e6440388170d3a 0x125c28f868f101a 0xe7c33e83e89903) (w 0xd4c2d082bf0ffa 0x1c3c361876b02f6 0x125c2b786eb012e 0x34fc31c86108e1f))))) (q (q (q (q (w 0x20b4652885508e6 0x10c01e803b104a 0x203c3c688110dba 0x34441e183c1081a) (w 0x135c06e880d0f32 0x201c40b869d0d56 0x338a308c51f0d1e 0x2fac4d14ce18632)) (q (w 0x338e0d6808110ae 0x19f4683c3e519e9 0xd741ad880b1a13 0x96c68d86f906ee) (w 0x6bc0d6808319c6 0xf6c33e8cf499c7 0x346c20f86f9111e 0x338c41388a116ce))) (q (q (w 0x34244654827835e 0x209c46e8d1b0df2 0x125c20689e10e1e 0x1c3e35f8cf28df3) (w 0xca4671cce5054e 0x338437c8cf380aa 0x38c07884d10c22 0x125c5868c8101ba)) (q (w 0x204439c880506d2 0x1aac1e183c1081a 0x344440388170d3a 0x147c347880d0f32) (w 0x2c3633485d68df3 0x18fc14d84dd0cf2 0x13c3288659087e 0x2c7c0ae84570966)))) (q (q (q (w 0x2440db81b31996 0x1e7c3f4877703c6 0x1bb468f877f0e2e 0x325c09087bd0f22) (w 0x1b7440289e30f62 0x15741e189cd1022 0x201c40b869d0d56 0x1a3c40687991a22)) (q (w 0x33a42dc41218a3e 0x324433e89068ddb 0x28bc4aa8d1b1903 0x237468d8cbc9a13) (w 0x1e6c368882706a6 0x209e06e880513c2 0x234444a8d3f1901 0xbf41cf4c819082))) (q (q (w 0x5ec18c82bd0ca6 0x20142b78827145e 0x1b441a986cd0e22 0x20343cc8d110f36) (w 0x32043cd86d11a92 0x3c426b86ed0c22 0x1be409080dd01c6 0x204439c88051a22)) (q (w 0x1034406879914d2 0x1aac2ae83c30782 0x1a3c40388170d3a 0x320c4d641218a3e) (w 0xd3437cc9170c23 0x342e30886390e36 0x16642d984cf0866 0x147c347880714d2)))))) (q (q (q (q (q (w 0x175c31e86f69a7f 0x9ac2d082bf08ae 0x1be431c8c9314b2 0x1df43f8804f087e) (w 0x1bcc0b08b390f06 0x125420689cd0342 0x184428f8c6f092e 0x168633e8916857f)) (q (w 0x125c24a834d1a0d 0x2c7c0d98b388c7b 0xd340938c8a8367 0x33d2645c6f91673) (w 0x12541a68c9387c6 0xd345934d49892e 0x322c15f86f91abf 0x278440386110b42))) (q (q (w 0x204436e880513c6 0x168215fc51f0d1e 0xfa456145a18c22 0xd5425e8123019a) (w 0x8fc38f87630d7e 0x2a8455d43e9892e 0x125e4ca88571316 0x25944c78b131349)) (q (w 0x1be413989ad092e 0xfa464e8a5908ee 0x3394206851f06d2 0x16841528267054e) (w 0x5740b080b1015e 0x22c04480a700aa 0x31bc69f82bf07d3 0x204436e8739100a)))) (q (q (q (w 0x203c3c68807139a 0x16ca15fc51f0d1e 0xc4c5f744978b32 0x135c24b8d368ec7) (w 0x201c53482bf01ba 0x342a15fc51f0d1e 0x197432f867d0fb2 0x147c4e68c9718de)) (q (w 0xd3404a8c928fb3 0x322c37c8d0f134b 0x20144f0851f192e 0x1b745a287d9139a) (w 0x147c34788071022 0x12f464682a697df 0x58436480af06aa 0x2fbc046805516aa))) (q (q (w 0x201465d8b450fb2 0x1b746378a690e72 0x201c4e68c971022 0x343a3ecc51f0d1e) (w 0x1be41a68b270a3e 0x1b7440289e11916 0x1a3c40389cd1022 0xe7a2d0c5a10a3e)) (q (w 0x2964336813306fe 0x464e817b09ba 0xa9c15282c1047e 0x1c8c38880af19ca) (w 0x5740b086fb0e7a 0x1543de84990d9a 0x1684046808b0112 0x15bc1b48c970fb2))))) (q (q (q (q (w 0x204436e8739100a 0x147c3478807139a 0xd346838a2e8113 0x1bb469b45a1934a) (w 0xafc04480dd09ae 0xf041e1855d0242 0x205c534869d0d56 0x22628f868f100e)) (q (w 0x6c421f80030581 0x34540f180910366 0x1e4438b873d0eee 0x147c27087bd0932) (w 0x6c612d85c88243 0xafe46a897112e6 0x1e4409087770e75 0x19b425e842d057e))) (q (q (w 0x1aa426d84e10786 0xda434e8c6f192e 0x1ce440289e30ade 0x201c4e688110dba) (w 0x1854206851f0d1e 0x1894313861f0c32 0x320c69486388243 0x19ec33c8d4108b6)) (q (w 0x1c6c18c8c9a88b7 0x1b2441383531a12 0x2d544088739100e 0xd4e40280dd1902) (w 0x104002823f0545 0x244a376c03d000b 0x35046418835197a 0x1cee06e86610cfa)))) (q (q (q (w 0x10fc02d800506a5 0x204439c836909a6 0x1e443bb84990e46 0x201406e8c810e76) (w 0x1607680e301e2 0x16c17e84b30cad 0xc6415e815f073e 0x34240f1817b0266)) (q (w 0x278441386c90b42 0x1e6440886dd0ade 0x1bec5aa840d101a 0x1c443de879f0e2e) (w 0x374640873b0d9a 0x19b4376868f100a 0x1cec0028a4d09b2 0x1ce41b484990e46))) (q (q (w 0x38c40389cd1022 0x3740768c8101e2 0x1628f868f100a 0x34e215ec08719e5) (w 0xc4c040841f1542 0x226465088d5035a 0x1aa415e8005108e 0x3b407180f11902)) (q (w 0x189c312812101ba 0xda434e86190c3e 0x1e644088739100a 0x1628f868f101a) (w 0x310426786391799 0x325c00382250daa 0x1545d140078a3e 0x1c5f786f90d92))))))) (q (q (q (q (q (q (w 0x29a44028b550c22 0x325c40886dd18de 0x1a3c4038b45139a 0x186c34e89750a3e) (w 0x340a003c0890c52 0x27845aa820d1916 0x9a464b8c6f100a 0x197c40887390dba)) (q (w 0x1a3c40389cd09b6 0x25468741218a3e 0x1c13481210126 0x273440886dd0e72) (w 0x186c28f868f100e 0x3292003c0890c52 0x1b24043808f03c6 0x1dfc38b845b17ba))) (q (q (w 0x103428f87bd16aa 0x37464080f101c6 0x186c34e84d712ea 0xa7a043c62b0c52) (w 0x34f2047c2fb05e6 0x1c07180f1010e 0x1a74315861b0c52 0x273440886dd100a)) (q (w 0x224407878d14d2 0x147c34788070786 0xd5425e871a800f 0x4863548088810f) (w 0x3fc68685a71015 0x232c447825b0222 0x1df421f420d9226 0x35243a186f300b6)))) (q (q (q (w 0x83465542698c7a 0x350a106c9131196 0x574151812705de 0x9a40278c9d004a) (w 0x184410683e918de 0x10b425082bf0c5a 0x13841e0865f097a 0x31bc64b812109b6)) (q (w 0x20144f189e10d3a 0x273440886dd0e72 0x1854206880f0f1a 0x1a3c40383c30112) (w 0x34da090c0070a3e 0x1c09080dd0782 0x1fbc04480050786 0x16342bd8986800b))) (q (q (w 0x143428c897d12f6 0x44407f87fe800f 0x141dc893a8113 0x349409381a08243) (w 0xce44f6420d8632 0x347c1068acb013a 0x21244be898719b6 0x20144f0840d12d6)) (q (w 0x20343cc88110dba 0xd3433e83c31136 0xf0446b8c75121a 0x201c5348cbb1096) (w 0x20c69542698d1e 0x9a406e81ad034e 0xf0446b83c31136 0xafe0bd8ac284d3))))) (q (q (q (q (w 0x49c1a9c04f02b9 0x5821aac6ef0c7a 0x1eea1f4c0551a3e 0x124c670856506aa) (w 0x13c67a435587d2 0x83420f816107b6 0x1e5a106c40d0626 0xd541068659093a)) (q (w 0x25ac4a7884907d2 0x20343cc88110dba 0x19f41a683c30d56 0xf0446b8c75121a) (w 0x212c40388170d3a 0xd56347880513c2 0x6b41bb80831a59 0x25fc12d835501ba))) (q (q (w 0xf0c46b889b04d2 0xf6c55d42698782 0x33d44bd898706ab 0x5840ad804f0256) (w 0x116e1a6896b129e 0x6844d2826f1965 0x253c424820d08b6 0x2ce41a6840d12d6)) (q (w 0x2c6c4af420d92fa 0x260464e85a51a0a 0x2c41338273057a 0x5740b082a50246) (w 0xf0c10680550652 0x20144f0894f06d2 0x1e3440886dd0e72 0x1a3c4068799101e)))) (q (q (q (w 0x187c4bf825b0c2a 0x235c63a890d0cfa 0x338a106c84b0c4e 0x226c189805b01be) (w 0x111c0d682eb12be 0x17243ff80310032 0xddc339835d06b6 0x235c12d820d01ba)) (q (w 0x185430f862712fe 0x1a3c408873904d2 0x1c4a7884906d2 0x1600281211306) (w 0x221a003c3b910e1 0xce4565412199a6 0xf6c20f88870626 0x3340bd420d9046))) (q (q (w 0x87415d839f019b 0x35346a78cb106b6 0x1c44644887f04b6 0x208443986ef0dd6) (w 0x5ee2b7886510ee 0x21ec328857b189d 0x6e4097860f110e 0x32c15f4269869a)) (q (w 0x1bbc0bd871109a2 0x221a0bdc8771042 0x5ec05383291596 0x8342b7834d04d2) (w 0x5ee4118c7510da 0xb041cf81b90199 0x5ec3cd87130e7e 0x8341c2838304ce)))))) (q (q (q (q (q (w 0x21cc3558d4b10fa 0xd341e1886510ee 0x1e6453489cd0ade 0x20144f08d5f101a) (w 0x1a2440388171a42 0x21a463a886d0cfa 0x33634e88230782 0x35346a780dd1a19)) (q (w 0x33430f887f04b6 0x201c4e683c310ca 0x31d4436867d0d12 0x220c41183c110d2) (w 0x21e4003812110f2 0x2a844804005800a 0x232420e84230672 0x351c1df88330782))) (q (q (w 0x34ec4954005800a 0x15dc49940cd8c3e 0x12b4494858f1252 0x1e6448e83270cb2) (w 0x249428f868f101a 0x2734066800510de 0x249428f868f100e 0x14497800510de)) (q (w 0xa6c0da8388819b 0x12cc0ae8b210cb2 0xfa437781b3024e 0x33846a982471aae) (w 0x248c48f88390932 0x204436e880513c2 0x205c690880d0f32 0x19f428f868f100e)))) (q (q (q (w 0x186436641218f46 0xf643ae875f0242 0xda4491891f031e 0x201c40b8d2105a2) (w 0x28ba090c51f0d1e 0x16940eb892d136a 0x1dec12d8d0d1a2a 0x187c30c8b551256)) (q (w 0x333c26d86ab0cd2 0x48444880ed0ac2 0x248c48f88391a42 0x204436e880513c6) (w 0x1a3c4038817139a 0x31d4481892f0a3e 0x103443789251076 0x15ec61789028243))) (q (q (w 0x163c49985711906 0xc8432c84ad1252 0x1e6440287b10c4e 0x5ee28f868f101a) (w 0x24ba0d9c59918c5 0x249409088cd02f6 0x8146aa412190de 0x2fac3ad817d0d92)) (q (w 0x20ec168808107b2 0x10341b4891f1072 0x126c5aa417b9122 0x24bc190865919f2) (w 0x6b40d3817b119a 0x3c464188911206 0x24cc06e80ed01c6 0x1a6c35084db09b2))))) (q (q (q (q (w 0x33409086650d46 0x1ce4491891f1072 0x1e6440389cd1022 0x249428f868f101a) (w 0x1372066c00510de 0xce44f94121897a 0x24a4565893282f7 0x66c1898339125e)) (q (w 0x1e6441d83d3119a 0x247428f868f101a 0x334474886f0792 0x1fda002c005124a) (w 0x34ba066c8a301fe 0xd7433b417d92de 0xf8c36741b98996 0x91c62b420d87ca))) (q (q (w 0xd5c62983730066 0xaee2898bda84d3 0xaf61ae835b1025 0xdda15fc35706e9) (w 0x144c52b42c181fe 0x223c088880a873f 0x228c08880cc87c7 0x222c61187dc819b)) (q (w 0x23645b788da87d3 0x314c2dd867688b7 0x97c3ee44d386ae 0xd741ad825b0acb) (w 0x1d522d0c37306f2 0x19a426c460f8f6e 0x18b621986118b66 0x18e626e870502b9)))) (q (q (q (w 0xa3a31ec52d0d21 0x179c2f1828f861e 0x1bb63158c628d43 0x290c65c835d06e5) (w 0x224465b8259048e 0xf341e788e9119a 0x2a8c46646f98792 0x2812382c83b0dda)) (q (w 0x2d7c1c447138af6 0x1b0a38bc12b0a32 0x275a39dc34f06a2 0x2892094c129024a) (w 0x12fc4e4473f827a 0xe523aac4fd0e87 0x18740d9475b86ae 0x13c07481608367))) (q (q (w 0x1d762b38a988c3b 0x1d7e2768035089d 0x50a3d1c78b0ea5 0x8bc63b47bb8386) (w 0x19a4500836e8fb3 0x1f6611787d90cd6 0x4623f7c35f1539 0x93436048278066)) (q (w 0x174c32284709093 0x1e9c3d589e30e3a 0x19fc22a8b85073e 0x191621985970a3a) (w 0x20aa165c2170595 0x2712307cb6b0c1e 0xd9456b484b86ce 0x8de11b836e9303)))))))) (q (q (q (q (q (q (q (w 0x115a165c3070595 0x1aba4d2c6c30efe 0x233a4e2c30d061e 0x351c1e0889304d2) (w 0x1be2134c91d0786 0xee447446f98772 0x4c24f9c3c913db 0xe0c36581bb0dfe)) (q (w 0x112400b46cb870e 0x295e12a83789403 0x179a54ec67509d9 0xd6c5004ac38b4a) (w 0x28061ba8b8b06ba 0x2b2e1538b5102bd 0x24a256bc5fb0d25 0x130c4d84b1b8a72))) (q (q (w 0x13ec62c815a964f 0x2c6e58d869496a3 0x290a5c2c5390d29 0x1f625edc103022e) (w 0x1ce461e47d981e6 0xc443214bdd8fae 0x15dc3588beb8d5a 0x30be29c869097df)) (q (w 0x136c27c89cd0f65 0x28c40ae4c418976 0xcec2114a31870e 0x2daa62bc1f7189f) (w 0x29a41ed85b50cd6 0x1cbc398841d13c2 0x4ac56582a703aa 0x320629e8a8698ef)))) (q (q (q (w 0x1df2644c6230ca5 0x17d43494c8b8da2 0x19b432f8cf4991b 0x325e1178ae89927) (w 0x174a64dc44515ed 0x47c2844c9d8cd2 0x32ae0838372994b 0x1e1265cc4c109d5)) (q (w 0x32f623885d313c6 0x24aa669c4bb09f1 0xdc266dc8e9045e 0x11542ec4ce3849a) (w 0x73c068814299e7 0x106a683c5070a06 0xfdc0f38d0996ce 0x87c1bb4d0b9906))) (q (q (w 0x9cc2f6892c9a1f 0x34565c982a51256 0x197433186c70d0d 0x43c12d8a008d8f) (w 0xa401982b49a3f 0x34a6117829e9a4b 0x1f62695c6f91239 0x319c4934d2d8866)) (q (w 0x198c3554c67873e 0x233269bc5b31a5f 0xf4c48e81fb18ea 0x20ec49486f91812) (w 0x79c5e78d089a73 0x187c64b4d0983ee 0xd5c6268c669a77 0x1f5436d84330d2a))))) (q (q (q (q (w 0x187c58d8925169a 0x17fc4908ad71256 0x23a4646892d0d26 0x151c4944b1b9a72) (w 0x1a5458d886f18cf 0x319e63386949637 0x34f669c8c5311d1 0x24cc1fb80d91439)) (q (w 0x34ac69c88e906ae 0x92c12f85bb1486 0x34e447486931a7a 0x29e42f0839081b3) (w 0x1be448e893307ee 0xd5c23280d90c0a 0x2c6c69c88e90d26 0x36634a8c6d125e))) (q (q (w 0x2e7a58dc78b0f55 0x319c4374b9f8866 0x16cc3c3847098cf 0x1ce46ac815e8f0f) (w 0x1e2423b4c6d8dba 0x3c436147898cb2 0x34f60ae8d3981c6 0x28de1528a370711)) (q (w 0x1a0409584551771 0x186c11289c89a7f 0x350e33684fc9a83 0x35261ad835d1485) (w 0x13240a181cd0d61 0x352e2bd85030a12 0x1e2c1c3866b0bad 0x1a043dc87b50eae)))) (q (q (q (w 0xe1c3d185d69a9b 0x353427e866d0cd2 0x1a04095851708aa 0x31a663489268f47) (w 0x319c13989210f46 0x1a526a7c0d91206 0x18e2635cd4f18d6 0x16c4928433189a)) (q (w 0x2484495850d0a72 0x24a463f8a270d2a 0x31ac4968c670256 0xd14474866d0686) (w 0x313663480d91206 0x5720a1c1cf0285 0x9ac4eb41cf8532 0x3a40d049d784de))) (q (q (w 0x9bc1358b7b96f6 0x353e1c3815d02be 0x2dda6a9c7530e12 0x2e144924a039406) (w 0x355e23b8d558866 0x247c4918d530e3a 0x4ac3418c4d1072 0x145c02d80d91206)) (q (w 0x17cc4908c6718d2 0x24b434985ed1256 0x354e37c892918d6 0x145c02d8d550f11) (w 0x17cc4908c6718d2 0x24bc2f6892b0c3e 0x24a4635892d0d26 0x57c0da8b6a8f13)))))) (q (q (q (q (q (w 0x4ac36e87571aab 0x35643c78d569ab3 0x31343c483291aa6 0x145c02d80d91206) (w 0x17cc4908c6718d2 0x1a4c49785ed1256 0x1e264948c6b125a 0x1a6c29c89f50b11)) (q (w 0x13fc3aa89250ae2 0x248c21b84670866 0x4ac3418839123e 0x31a428b80d91206) (w 0x12bc256892918ce 0x1ee42f989210f12 0x187c3eb8cbb103a 0x1a4c2f6892b125e))) (q (q (w 0x27aa3aacc6b125a 0x106c211893307f2 0x8ac4668b67103b 0x20ec0d787550b72) (w 0x24bc2f6892b0c3e 0x24a4635892d0d26 0x354e3eb86f9123a 0x1ef46b0c7bf0ae5)) (q (w 0x16cc24b866909f6 0x354c3aa861f0d06 0x247c49187b90fae 0x145c06c89030256) (w 0x17b44958c6718d2 0x24844978789095e 0x31ac49686930be6 0x1d5c6ac8d4e8eab)))) (q (q (q (w 0x1e2425887550dba 0x1be441c891f1246 0x240c0958683189a 0x145c02d892f01b2) (w 0x24b434985f31242 0x1d566338c6918d6 0x345410f837911d1 0x3745bf8789854e)) (q (w 0x1ce46ac815d16d6 0x20e449186dd0eae 0x364481812b189a 0x17cc490851700b6) (w 0x1a4c4978c6718d2 0x195268acc6b125a 0x1acc3b486350162 0xe1c1ed8b7f04de))) (q (q (w 0x353e095868316d6 0x16c06c87891205 0x24b434985f31242 0x2dea3c4cc6718d6) (w 0x1b5c3c483290632 0x13ec2b88d4f0ea6 0x3740ea87050cd2 0x247c491815d02be)) (q (w 0x4ac3418c4d1072 0x145c02d80d91206 0x319c63485f31242 0x1ee449986f9123a) (w 0x34543eb8cbb0ff6 0x17b4495892f0c3e 0x1c16635892d0d26 0x2a8c20d81ef16cd))))) (q (q (q (q (w 0x2dfc153822b119a 0x278436b8b6b07b6 0x248c38287030e12 0x364481883b1072) (w 0x17b44958c69189a 0x319c2f9892100b6 0x24cc37c891d1252 0x31ac4968693125e)) (q (w 0x80c550841a8e07 0x8ac4668aa316ce 0x17b4495883b054e 0x319c2f9892100b6) (w 0x24cc37c891d1252 0x6bc635892d0d26 0x1c2c6aa47058e06 0x4ac397873713c2))) (q (q (w 0x1c143278d568e13 0x34543c787030e12 0x16c28b89290eaa 0x17b449789211256) (w 0x313463486930be6 0x3644818c6b125a 0x18945fc40d998ce 0x7ec21147038656)) (q (w 0x20ec40e89288e0b 0x10740e386b08e13 0xcee19d83331542 0x22c441d87091266) (w 0x13b206ccd2b01b2 0x1762384c4c10a4e 0x29bc3464755942a 0x9cc33585d48f13)))) (q (q (q (w 0x19e4344478f9622 0x1cfe22e873e903b 0x107420d8a8915d9 0x7cc211483b87ee) (w 0x2ac056865896f7 0x313635e892e97f3 0x23a44488255196d 0x292633c3d307ae)) (q (w 0x16e2634c1f703ce 0x31343474c6b845e 0x5c2626c0d91262 0x1c4a65bc1750386) (w 0xfe4357471388ba 0x29bc2da4d158c82 0x1afc3bb843c9a57 0xa7c39a868c8eef))) (q (q (w 0x4f42948a249a9f 0x35562cc8d5a9aa7 0x19843358d2b0d19 0x137433485b29aaf) (w 0xd2c070836e9ab3 0x2df435540e1845e 0x73e0e783868697 0x132e26580d30ab1)) (q (w 0x1fe43e18047139d 0x92c53149cf802e 0x24cc1e188a894c7 0x358e1ac83aa9ab7) (w 0x95c12287c30bcd 0xd8c09f4d658b4a 0xac405e82b4827f 0x34b628e8d2c9acf))))))) (q (q (q (q (q (q (w 0xaea6b4c3610f85 0xa40b94d6b8ac2 0x1e40b9402982de 0xd8414583949adb) (w 0x7260e481449adf 0x10826b8c5131311 0x35ce0528aa11512 0x13b26bac3eb0835)) (q (w 0xd8c4014a219442 0x31a420c4d7786c2 0x35ee12983789af3 0x35f63f280ff1141) (w 0x299a6bdc1111af5 0x94c3f14a6786b6 0x95c15c4d7f8486 0x35c0e44d8180d6))) (q (q (w 0xefc1e088c881af 0x1ac22384888393 0x122658684fc80d7 0xae2595c3611655) (w 0xae619b8065049e 0x360e158802b056d 0x361614084070721 0xb026c3c0d70761)) (q (w 0xf0c44942c186ba 0x11c02483949b13 0x363622784ee9b17 0x26ee26289bb1719) (w 0x1ac25c6c07d0345 0xd8c0a24d8f87b6 0x364e02483969b23 0x1edc3ea4d95808e)))) (q (q (q (w 0x106c1fc8c688f6f 0x1aec49f4d978846 0x366e20086ae9b33 0x35f645081111af9) (w 0x21ac6cec3c910e1 0xe540e683909b3f 0x34fc3db85b69b43 0x2da26d1c5970866)) (q (w 0x6040d54da58b2e 0x10741998c689b4f 0x8cc5a34da98836 0x36ae33a8502968f) (w 0x1de6b380770569 0x28aa22fc04b08bd 0x1eb42e34a2b9b16 0x19423d6c5950cd2))) (q (q (w 0x187c3554dad8c2a 0x2b0e2f88ac29b5f 0x2f3e6d48c57179d 0x1d62582c5fd1609) (w 0xd7c1c84759849e 0x10cc26e4db187d6 0x36d61428ac29b67 0x13f26dbc3631025)) (q (w 0x32763d889e3193a 0x35ec3f14db988aa 0x105a6ddcc2314ce 0x1f142b947718ee2) (w 0x1e8a6dec6f30f8b 0x27640ad4dbf84e6 0x13f43c58b0c93b3 0x2c361c38d4d0ea6))))) (q (q (q (q (w 0x1d26a6c44309dd 0x32dc0a54075817e 0x11c425787429b83 0x36e43c684fd0c6e) (w 0x11543e687d50f62 0x11d4614815e8e87 0x36e612983749853 0x1ce414f4dc38216)) (q (w 0x175c58d84dc9b8b 0x12ec22a850f0866 0x7d45cc4b1b8b2e 0x1d5c3374b998402) (w 0x1e6c22b8cfa9b8f 0x85c1484cfb8f06 0x12f43688cfa9b93 0x24c606c893099f7))) (q (q (w 0x118a230c04b08c1 0x12c57244638096 0x35261ac8d4895cb 0x222658c1071961) (w 0x2f7c5ab4089822a 0x27c602189f097bf 0x9a2665c5111995 0x17f46c042698df2)) (q (w 0x1ae2fe806a9b03 0x2a223acc3370eb1 0x143c69f4a898812 0x372e33e86889a7f) (w 0x3592633c3c118cd 0x2c1458c4d658be2 0x29ce6c58a72960b 0x34c258cc8991a65)))) (q (q (q (w 0x10943bb4d3192f2 0x34ce28b8da28eef 0x4a264ec67f1939 0x1a0c38b4129807e) (w 0x1e3e340878e8e2f 0x275a649c4291925 0x1a0c4d949d78082 0x2fa60188be89367)) (q (w 0x32ba586c6831619 0x328466b4caf8956 0x2f362128bcc99af 0x368e024804b0bd1) (w 0x276a526c67b1499 0x27432149db8d7a 0x335e0208cd69b9b 0x15623a1c67f0e85))) (q (q (w 0x6140d54dcf830a 0x137461085b69ba3 0x2eb2610c7af0fae 0x2eb61b285a90482) (w 0x19d435685df0a05 0x15ec297858c9ba7 0x165c3c48c629bab 0x8b411186c88f13)) (q (w 0x376635c86889baf 0x4ce37786ff0265 0x107418180bd17a5 0xb8a181c0450846) (w 0x27345b84bd3858e 0x273440b834a9bb7 0x377e02a815e9bbb 0xdda484c35b1211)))))) (q (q (q (q (q (w 0x29f44084de18496 0x10cc28d8d5894fb 0x37962248b889bc7 0x33126f3c2c505c5) (w 0x1fd43294cc58ad2 0x37ae1f683ac9bd3 0x33126f6c3f10751 0x365c20e8aa1018a)) (q (w 0x244448d883703f6 0x16d432e8bb4998b 0x30f26f7c7d11436 0x201a39acb150e6a) (w 0x37ce3478df19bba 0x2d126fac0e31865 0x355c1b74df781e2 0x61454b8ab29bf3))) (q (q (w 0x37ee1ac83729567 0x27e26fec61f0b71 0x3c5594dff848e 0xd145b54ab38026) (w 0x22fc19389989c03 0x23f419388ac9c07 0x268430f89aa9c0b 0x2eb613f8bac9c0f)) (q (w 0x1dda704c3c91209 0x344a705c01f08de 0x1e7c2594d138f22 0x14c460f4e0d8d86) (w 0x19ac32e8382983f 0x384635d89489c1f 0xd02709c11d1275 0xd06171821d0602)))) (q (q (q (w 0xe0270ac0dd1bb9 0x37f21c0c3890cc2 0xa921c4c2310876 0xde270bc38102a6) (w 0x75420b4e19820e 0x384670889ac9c37 0x36a270ec1bb02b5 0xe1a70fcc5707de)) (q (w 0x2ba2710c3510246 0x43c50047d38fa6 0x389606583869c47 0x1a32713c22f0545) (w 0x1d1e28d84330e8e 0x209e62988271945 0xde2714c1151945 0x9cc1c04e2b849a))) (q (q (w 0x38be12d8b949c5b 0x38c602f86e30d9d 0xde2719c1370729 0x131400b4e358216) (w 0x38e6125825f1c6f 0x37e271dc6e300bd 0x7cc20c4df9845e 0x38fe0ea815e9c7b)) (q (w 0x13e2720c9d7070d 0x6741744e4388aa 0x243918238833b 0x388e2948e228e47) (w 0x38d2722c3350335 0x1b443c14e4784a6 0x392e05686569c93 0x2cba726c35716b1))))) (q (q (q (q (w 0xa6c0af4e4f8866 0x394669689828537 0x318a729c3c71139 0xc42264e558c46) (w 0x395632e8e549caf 0x39464cf8e5112c9 0x25844bd8d2d1315 0x3966696896292c3)) (q (w 0x396e2b484c71b9d 0x8bc30f89d506dd 0x26c2330c65d0cc2 0x10cc5c149d58a4a) (w 0x230428e8bc51c9e 0x197c32e88bb116e 0x2fc06282b69183 0x397628e89629707))) (q (q (w 0x16946b28b0500ed 0x13ac01a84ec960b 0x2c162f88b049cbf 0x224a730c42d09e5) (w 0x39961ea8e638792 0x399e1af8401074d 0x39a61e483d3119d 0x39ae44786831139)) (q (w 0x2434736c0f30cc1 0x244e45789171226 0x6b2737c5810d61 0x2392738c1a30aa2) (w 0xd945d04e7387a6 0x2414341893c9ceb 0x236273cc3c91cef 0x275273dc8cb0d06)))) (w 0x50c28149d58982 0x287 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,544757697216916351233681203241),(3,105563317297176),(4,14942159955973048942596),(19,129659803073003585993244677),(20,972865490711134341),(46,9740061028098951421956),(47,9740205143287027277828),(48,193140408490553001469529890820),(53,8449545644995675234437),(58,941344691298836612),(59,70125076996477583451422852),(60,900812294115631236),(67,126035018231857714397929491),(68,815240603533221972),(71,1333126515751460900),(75,14942214005766452543494),(102,8486317514509389709340),(103,130869245464505973024653331),(107,117658147291287),(108,16711630906),(112,11363649242107258019859),(142,995362043807137845),(144,12544182333623511449619),(148,1764762774112797123438590556241924),(152,10256777031044749778962),(153,1744480360882367976155257424183302),(159,118209782268051),(160,968378385771675807),(161,534855084482612888824553070738),(162,963857191877664914),(163,963870386017198226),(164,963870386419859607),(165,963870386419851410),(189,8707732492637753811089),(190,8264618768366909505552),(197,842262201163104388),(205,53199119357135653729468469),(206,71333006696414731956347029),(208,193137990638882247014594248710),(216,8707894651363544965293),(217,1603340297994346537),(220,15168086163),(227,1004400035360940166),(228,12081004603),(231,421996660355358394052522362193109764456468),(240,49183078907405711406854031606158688262),(246,1013405584475758726),(262,119686534117683002794442758),(283,11363649242107861958661),(286,148380725830664690675023189486668743753732),(308,12886425783),(316,10847144907794660253730),(317,10847144912193109418018),(327,1076460377775333538),(328,1035923583082487970),(329,6899906537417474179206),(333,693273020175810064036235780118),(348,1044930232648343685),(349,12544200349122673451028),(350,1116992225403764856),(351,100617461989524),(352,99516809453715),(357,11544125607),(385,106113610735753),(402,96718788228421267012919313),(413,1148524019731210374),(414,797232803100295327),(416,37554585544326720830197337870600110220),(421,940937193274409174616026816532),(425,84628054184642345204613125),(426,140202833797183),(448,1396149973036613654),(452,13134590742770135408645),(455,104465887019143),(463,12544177830023884120084),(467,104466155454621),(472,1148520721598988442),(497,55012803243485373355442204),(500,6678496062888065990684),(503,869299743993495686),(511,105015240040582),(535,1693423836756500568),(542,11953868503918762827780),(543,11953940561512800755716),(544,11953940565911115702276),(555,179226167279687),(556,179227241021511),(557,136900741087276),(559,14362935495),(560,15436677319),(561,15436792007),(580,7261949424761281316156492445171734),(587,1603340848153272388),(588,1824016128436437058),(601,1513254010118275088),(613,122060555853971),(617,1049464621353066677),(672,16711852185),(679,94566658023468),(690,69217681669002059599462444),(695,3383611),(697,23488880670),(705,9408843898517953052806),(720,125906229297196),(721,14905446649199623692322),(736,8707908163813708046537),(738,8707903660212067082409),(775,28412966877252667945926681),(776,881516070650809633275095195716),(777,124826092376219787239112746),(779,1603343596932341796),(782,84628054184646193965113349),(784,973128469445673669022462787620),(790,881516070650809633275095195721),(796,217903139613466025860607934472),(798,136904768757975),(799,1648378493627318318),(802,279805582444985181619504750612),(816,4390834051829660459028),(823,15938536383717355175986),(843,136904768757961),(844,136904567357609),(848,70126220951332925597876386),(863,14351864145614343290884),(864,12550840484),(865,14499438098204019703812),(866,1900504002602017413889458467353974282080275796031608766468),(867,4722911477804829474904),(868,14647012050793696116740),(869,3456776133339972999802994985281808532812906500),(870,1806001729926955074),(871,14610172612439680614406),(872,15089733908562725355524),(873,7969898756287098986644),(874,36573732682008922880770068),(875,3481897),(876,14351918195407746891782),(877,3514709),(878,3547417),(881,3252489),(882,3350793),(883,3219725),(884,126033542186047456325828627),(885,14462598659850004201478),(886,1603336999258136617),(887,14794640053176776130566),(888,126034132481866612198375459),(889,15089787958356128956422),(890,14647192232167689969698),(891,126035018195834416413818922),(892,1523777),(894,3252503),(896,3350807),(897,279807394985069789583725805574),(898,123708011577501),(899,3449113),(900,1121517267924459668),(901,3514649),(902,8449410519962276364451),(903,2028404384168011847711556643110916),(905,77077544409623341544677577),(906,3914958194269427472676168213307526),(907,4464503913093844484121),(909,15385134061506068627506),(910,3481929),(912,3219749),(913,1338767792904755849467804898082820),(914,3186983),(916,3252519),(918,3350823),(921,3449129),(922,38690090668523135130959897),(924,3547433),(925,14499438109751106387972),(927,69823436044575708728975513),(929,32611015415260446786770271848805858271620312907780),(931,36574359961388218787110948),(934,140203706007647),(935,106115691372688),(938,13909376516813083951142),(939,3547447),(940,779215655408902277),(941,100617462005910),(942,1148541614534860960),(943,68916889258320926755848389),(944,3350845),(945,106113610014769),(948,193137991266184144307630505990),(950,89070240825411),(952,15495841518406615826464),(953,3547457),(954,6308044813994540255788253755678740),(955,207996898847158477818741964804),(956,3219781),(957,3252549),(960,3252551),(963,267425577478545607964517515332),(964,299617156803701304300367355945),(965,3481959),(966,3514697),(967,108210298332287599078989865),(968,1751958534398509122),(969,8191327264457341984921),(970,140202632265839),(971,32039965692530637859733532),(972,3481969),(973,1837526927318548546),(977,3800421132487614578713),(980,864796144097034298),(982,841869352860943665953132683284),(984,3383639),(987,2924887),(989,819743653069250706),(990,1769972932907991106),(993,109412279795844),(994,27381194782),(995,89070240825351),(996,89070240825423),(997,900808995714924616),(999,1031423832416952468),(1000,3449189),(1001,38690090871218107872747556),(1004,30528623955069714821357593),(1006,774708206148550700),(1008,756693807639068712),(1009,139648849559684),(1010,1026909785281298532),(1011,122105640140007374858846224),(1014,729668911339962396),(1015,106115422937238),(1019,1035916984536039526),(1020,963859390498111574),(1022,15237560108916392214578),(1023,954852191243370580),(1024,810737003167514676),(1025,864780198695960640),(1028,990894733097410708),(1029,819744202422255670),(1033,1116981777828708472),(1034,729666712316706840),(1035,3416445),(1036,123156175143044),(1038,206716776947815),(1039,89070240825456),(1043,7822243745500931227794),(1045,12617996332616766644249),(1053,1148549309572505734),(1060,102816485318825),(1061,104466155282579),(1120,564564738362027280345977913369),(1156,819754649997312054),(1161,564564737697944493692501270553),(1176,12483231802),(1194,68912682878179236649353232),(1200,564565343267803042475728511001),(1209,1612414575914721359),(1216,104466155413667),(1234,212947450041573385342862540804),(1240,8449599696438547857609),(1241,846844682090604492249562013718),(1242,13208377720165357772847),(1243,815240603264786566),(1244,95669055742117),(1245,7859263334438789087366),(1246,1013416031782568093),(1247,1013405584475791494),(1248,3416373),(1249,4722911448664683872276),(1250,17114194087),(1251,17046708345),(1252,262466865186185459019685085188),(1253,99517749035029),(1254,3416405),(1255,999888187517075542),(1256,3481957),(1257,2924853),(1258,1031445275377049801),(1259,1582191373794258791636246970105860),(1260,11843206029682604687380),(1261,36574175403855696391118880),(1262,126459139874981),(1263,1026915284316102803),(1264,3383607),(1265,3383655),(1266,2941285),(1267,15168061587),(1268,3088695),(1269,1013416030708703366),(1270,102266661511220),(1271,869290396399902854),(1272,3763523139640452431888),(1273,12483723329),(1274,1711489363026591852),(1275,108210298332287598609088534),(1276,959366238378950813),(1277,574473397570472579473670979748),(1278,70126147164364328548991108),(1279,990910679572750483),(1280,69218973125743600217522310),(1281,2048741264040418498981349084528648),(1282,999917878962200774),(1283,3547445),(1284,963880281621602393),(1285,108203214782563297027088425),(1286,15168348338),(1287,959366237305086086),(1288,1031423831544316038),(1289,100065961246871),(1290,3088743),(1291,1071983720276500646),(1292,124259109585043),(1293,3449209),(1294,104465887043734),(1295,855784546460967059),(1296,544758907139085341769740632196),(1297,14295670931),(1298,972895731307823254),(1299,16711999717),(1300,8302007727800892760212),(1301,7896030720147173081234),(1302,1031448572636528804),(1303,262466865186185465617560240134),(1304,2393542227302386202213211216969736),(1305,16711868629),(1306,125908175700131),(1307,292172589650911815061104410632),(1308,1044961020786139300),(1309,136904701681880),(1310,140203706294487),(1311,8449514108801221181593),(1312,963853891261898837),(1313,837758600931737658),(1314,7859155233203050152083),(1315,954858789118541908),(1316,13872528070710259277909),(1317,8412530542063915925548),(1318,4722911469007931088964),(1319,13909241395078958186516),(1320,797230050293841964),(1321,7121258459103539544200),(1322,12147957907),(1323,125906229469332),(1324,12544330953511867547668),(1325,68010047216041584393093256),(1326,574473094970082794893887996036),(1327,120960776315028),(1328,140202632290491),(1329,15369412771),(1330,1148524020402372762),(1331,12148088995),(1332,3416421),(1333,3023205),(1334,869292046204256390),(1335,3088741),(1336,100616656674966),(1337,824256599149428880),(1338,846786653651262990050518294553),(1339,2924885),(1340,140203706032311),(1341,1387138925356941332),(1342,1697886199932551188),(1343,8560320698775009566884),(1344,972894630654935187),(1345,8523368657784919367830),(1346,810718859547385908),(1347,136904701575369),(1348,140200014782623),(1349,8560329682331811217544),(1350,1148518522240098454),(1351,12148121763),(1352,99517413482644),(1353,8560320667435773747336),(1354,6899884012822066233478),(1355,102816350781572),(1356,1148541614803320992),(1357,6752269531134546804870),(1358,990910679572963476),(1359,76774722591347080636080247),(1360,1148524020670529670),(1361,1148524019462701190),(1362,102266124640309),(1363,94568469405740),(1364,88521223381056),(1365,83571541745688),(1366,6899906540167461388438),(1367,1148520721599053974),(1368,6530926617748053295238),(1369,102815948365981),(1370,9408852908468806017184),(1371,6494033129601171218568),(1372,1148544361770180768),(1373,140202833797310),(1374,13208400242012121243686),(1375,995398333395681412),(1376,1148522920890466438),(1377,1040457421292904614),(1378,10805829785),(1379,1031423832416919700),(1380,15033794625),(1381,217891955536857465156974854152),(1382,102816619552941),(1383,11437512784544503603238),(1384,16711753897),(1385,959382182505381981),(1386,131403183644834),(1387,16711983273),(1388,8523395679932774949014),(1389,6420192103512862228614),(1390,12101460469257547055121),(1391,103367511432038939215175702),(1392,11806492703664705249289),(1393,1148548759615398066),(1394,128107467563177),(1395,8560248627436069265541),(1396,1603340847884836900),(1397,11437512784544503603222),(1398,1076457628526428294),(1399,206718655995932),(1400,140202632290487),(1401,85770565001244),(1402,104466155495574),(1403,7969952822025031721093),(1404,122060287959238),(1405,123709555400902),(1406,8560320698775009304709),(1407,124259244089522),(1408,1040457422299799716),(1409,120960574849172),(1410,69823915592343439161884818),(1411,106115422937245),(1412,10920936392636995239944),(1413,10920936392637465042980),(1414,255042247670868609510366560278),(1415,1144031956787470359),(1416,11437445230550093021225),(1417,1040457422434017446),(1418,1693423836756254745),(1419,968374537145335961),(1420,47152018017013026699575312),(1421,292184982837838984368496099348),(1422,8560320698774203957381),(1423,38690090668519285766406164),(1424,38690090736068332374638612),(1425,12483649703),(1426,108203214751035348977377321),(1427,1031445275444158665),(1428,10920688689159931633669),(1429,104465886945443),(1430,1693419987257696329),(1431,102761941677051505598177305),(1432,8707903660214080315556),(1433,139653412757623),(1434,16711950489),(1435,84628054328766330044620820),(1436,11437512782895235981337),(1437,136904567357641),(1438,12544673229832528240660),(1439,16711868569),(1440,968378385771675801),(1441,102762421305910970848714772),(1442,126034243333491479996956677),(1443,13134590743870720876589),(1444,13134568224771998818340),(1445,7969961829224420925593),(1446,13134568225872584286281),(1447,32644797613767974040444964),(1448,2393557092557860895820887300947988),(1449,139646634762305),(1450,1783483731790102594),(1451,139650191532151),(1452,125906229543081),(1453,544986138285875220),(1454,1040435979809603753),(1455,170982179258456),(1456,200569863221943473470368251910),(1457,117110136520861),(1458,117110136520857),(1459,869292046472691846),(1460,108203214751035350118375462),(1461,11437373172956055093273),(1462,1333157302144147464),(1463,16711950551),(1464,841892317396766186440424194068),(1465,31133492661725849324666884),(1466,1031448570488528965),(1467,11363649243207575085076),(1468,1582191373794443236556237485244420),(1469,106114684526745),(1470,12544339963460102823956),(1471,279798025256529416402686427142),(1472,8412471988114417819676),(1473,1044950023857815697),(1474,16711950549),(1475,104466155389085),(1476,990909029164671124),(1477,7969952814327443783828),(1478,5903665253400882323589),(1479,990910129817329812),(1480,11437512780696078565398),(1481,10920927384338698674184),(1482,102816485245076),(1483,17047224373),(1484,1144038011216011317),(1485,106115624181929),(1486,118761685827734),(1487,19608161693956804907843306213528379462),(1488,127007687327907),(1489,84628054247692739853574152),(1490,84628054391824420939399176),(1491,1693423836756377687),(1492,8117346601489669456017),(1493,8117409653533988520083),(1494,1040434329870999715),(1495,58337570675921678262050950),(1496,105561774301248),(1497,837765198806908986),(1498,206716307161201),(1499,15301713965),(1500,103367511405016791560798230),(1501,103370499912665271219429398),(1502,12544339963460102824004),(1503,931038508663463146525653925924),(1504,62870636635070971071570060),(1505,3088727),(1506,125355600748584),(1507,7969961814378463568008),(1508,8302034751047320469649),(1509,1148522920622030982),(1510,37726371519691933065122082431145185838202387218436),(1511,869295344739131526),(1512,121510532145350),(1513,6899875013320668119180),(1514,140200283398314),(1515,6752228991040648011912),(1516,57430728741759516167766150),(1517,7859150744447635071034),(1518,13171304057792448725017),(1519,9371698170855431282807),(1520,14647012061241271173124),(1521,1400689860977541208),(1522,1144024266716422233),(1523,64683508779089959310008409),(1524,959375034337828997),(1525,140203169398975),(1526,1148524020402356384),(1527,17114644705),(1528,6383294111765882896529),(1529,117659958976631),(1530,869299193298362528),(1531,58337570702943275355152518),(1532,13577380161132188278793),(1533,67701543152012896275398660),(1534,11437445230550093045801),(1535,6494033130150792765585),(1536,1008889887535603797),(1537,1711498159119614044),(1538,17047175221),(1539,117659959255191),(1540,12483526709),(1541,1148541614467588283),(1542,10920927381589718278152),(1543,75264155698213596261810308),(1544,10920720214357323309064),(1545,111225898279994890608025641),(1546,102762089264516543759417349),(1547,1582191373794258791633498526580740),(1548,17114316895),(1549,846844688030451579284428832793),(1550,124830999106547954676547609),(1551,75264155635161002522738824),(1552,8762449136872668587359761341235268),(1553,12147990675),(1554,1008905833206227076),(1555,84628054184646193696636945),(1556,217901628124159125295114403848),(1557,136904701567177),(1558,107598567364772951415431204),(1559,136904768757973),(1560,9150400301163470823544),(1561,12544200349672429223955),(1562,1148522370127544364),(1563,846828062902737954519361355801),(1564,10920657160113913798661),(1565,3122224120148755144278218918196238449356472324),(1566,10920801280799883427865),(1567,234989918842981036822025427380446757787547169712209938),(1568,292182262422707962826025648148),(1569,13208400238163696074790),(1570,13208332683067693391913),(1571,252563344724350988826827685894),(1572,12101960377063193518148),(1573,136903627309080),(1574,1693455720378802234),(1575,106114214789265),(1576,111230584099777781473050672),(1577,12282405028),(1578,15680808893340388786224),(1579,106114214764689),(1580,2810137),(1581,118209580097588),(1582,963857191877664917),(1583,7896030720147173081237),(1584,1072111389055504385188481409032),(1585,13134568224772871004201),(1586,17114603710),(1587,125906565013549),(1588,869290396399935622),(1589,13134568224770857803817),(1590,8782501254870698537471383854850056),(1591,1261056275853246471),(1592,855784546461073431),(1593,732917933985686815728478642184),(1594,869295345007591558),(1595,262715933889648863869908272741310588461064),(1596,105564995911839),(1597,7822230220408129495172),(1598,136904567431369),(1599,136904701649097),(1600,136904701550793),(1601,140200686051488),(1602,8707908163811694518445),(1603,99517413359749),(1604,111225898279995991528964141),(1605,11990680904179520684036),(1606,16711999657),(1607,534980375038277396597455464525082944225286),(1608,15237830327094399754299),(1609,6287752498754880331020211216056324),(1610,1333162799232499748),(1611,13134568225872584024105),(1612,12544182333624451440660),(1613,7969952822025367265413),(1614,124825649622825824359596054),(1615,12544182333624384331796),(1616,1657395039200469040),(1617,12282405012),(1618,999917878962077719),(1619,13208400238161615437859),(1620,10920801276951391404057),(1621,99517748977817),(1622,1008905833407086636),(1623,18777596976114776542098490935151214596),(1624,815240603533221912),(1625,1333091880732508165),(1626,84628054292737532555853841),(1627,972864940955304072),(1628,990910679707459780),(1629,1603340847750127651),(1630,2393596711172995706962154353115204),(1631,864785694038827049),(1632,17114710079),(1633,819754096349077556),(1634,106115087179830),(1635,6937054556978723549230385932722258),(1636,106115624075313),(1637,12618117933655130808342),(1638,9408852908468738793632),(1639,84628054184644544429195281),(1640,10920675176161690656776),(1641,103367511432038939215175750),(1642,1513254009849815056),(1643,61147084234342490247244311903898681360),(1644,1148524020133937302),(1645,8412553066102185599013),(1646,1148524020133961894),(1647,38690090722557533895204883),(1648,111225898279994892419981353),(1649,99517749108905),(1650,1333091880732483592),(1651,10920927381589449711621),(1652,12147916837),(1653,1062975419295498403),(1654,1031449119036588164),(1655,869289846577021062),(1656,140200484675759),(1657,108203214782563296289038374),(1658,421969742677092898114105378711087295365124),(1659,10920720216006859235363),(1660,65968943047493840774076926791644233734),(1661,2194621922925877764432064081780312815494373252957877616644),(1662,15168364722),(1663,1148541614467588279),(1664,12544673261168609632338),(1665,3791507817615213391808791284992709226062315536),(1666,1062976521022021796),(1667,65289927305006456155340949),(1668,7121267466302257340550),(1669,9408708772936878891142),(1670,841868446055898496036552482836),(1671,99517748903973),(1672,1657395039200706639),(1673,32039522943650171286208528),(1674,140203236270255),(1675,6572233602312347882243692461105177),(1676,89462023455653181838778389),(1677,1031424932128849948),(1678,111225898279994888460443665),(1679,69218973125743600821543046),(1680,14020102023849355944013),(1681,1008905833206161436),(1682,1044928033423794309),(1683,7822320273704750841881),(1684,10920927384338698674214),(1685,1697916439925375012),(1686,3726625148993387438105),(1687,1711438234393534556),(1688,9371423412789482602512),(1689,255046176679849920945535090713),(1690,84628054220671142089334792),(1691,114861087521690385507909700),(1692,118780098020886115820675078),(1693,13134590743870720876585),(1694,65304004585526153747135320181203599366),(1695,103366957998189880329822233),(1696,18112780159081065741274076363838504964),(1697,103367511405016790554009622),(1698,11437445230550361497641),(1699,12886376507),(1700,99517815881786),(1701,77077323008161509486805144),(1702,8449581680390569533588),(1703,36574359871287086228488228),(1704,125906229543085),(1705,968391031162069145),(1706,250093811727716662957159006212),(1707,4464598510128710705188),(1708,881516070650809631075870474260),(1709,17047175324),(1710,815240603533221967),(1711,11437512782895236112425),(1712,26307452958),(1713,104466155479194),(1714,8523427179288354660498),(1715,1044928033423917201),(1716,896316943174353028),(1717,12544177830021266874388),(1718,534850549461091679044652630148),(1719,127005875265686),(1720,1008923970248548377),(1721,9408708769088655196294),(1722,106115422937264),(1723,864791745782644800),(1724,7121298993149788790918),(1725,99517144998021),(1726,8412530538214551486492),(1727,1144013822497169554),(1728,1031434827398979717),(1729,1044931881915957381),(1730,1148518522240229545),(1731,77076917049169904617586839),(1732,105563585773627),(1733,12282380423),(1734,68916741670855888258367620),(1735,17114579007),(1736,7896030720696392024215),(1737,104465886789767),(1738,12752183431),(1739,1148524019664003206),(1740,123158188269681),(1741,140203705983159),(1742,105563317248024),(1743,105565197107224),(1744,100617260679327),(1745,130857454854279),(1746,108203214751036999385817126),(1747,8117409651884117090444),(1748,869299193029828742),(1749,999917878962077875),(1750,13577871061738245177424),(1751,14020102023849356075100),(1752,106115422937254),(1753,102762421305909871135760404),(1754,1040457421293019305),(1755,9150409317708909805688),(1756,815249400431542405),(1757,139650124816541),(1758,3505232680066530541574),(1759,3800421132487614603289),(1760,534854781217937638013594124424),(1761,815249400431583365),(1762,1950085029682266148),(1763,11474424317879643684914),(1764,1035923583283822759),(1765,206716776947767),(1766,16040902801),(1767,999920077649698973),(1768,990894732896010380),(1769,77077618223624532749115571),(1770,9408852908468738457753),(1771,119988322805682997972582406),(1772,206716307161153),(1773,1032535083446714748774889324564),(1774,126035239547747304305500180),(1775,84628054184646193696653329),(1776,1031423832416870548),(1777,881516071130456509336536031252),(1778,8449599694786998206597),(1779,6494042138999314997388),(1780,15495841544798116610096),(1781,869297544165146778),(1782,1148524020402372778),(1783,15532703507748009844772),(1784,113945981351601012558438420),(1785,38690090826173314499256340),(1786,12544200349672429264915),(1787,126034243333491479996997637),(1788,762607638190789223736091680788),(1789,12550840468),(1790,1603343596529418276),(1791,7859128224800969089181),(1792,11437373172956055117849),(1793,123156577132593),(1794,810740296265924657),(1795,136354743648365),(1796,105565330522165),(1797,207998410152006948694886785030),(1798,1643063366544856558554850835611652),(1799,1396170314471628838),(1800,17047224449),(1801,8154415749261861322805),(1802,126036014401079189015560277),(1803,6288279856375654338616573091389465),(1804,99516809453721),(1805,11806641357087226445872),(1806,84628054283725385901482004),(1807,869297543762387078),(1808,11437512780695071825939),(1809,69218936232255452798460038),(1810,93696104699460626340290579),(1811,10920927384338228887560),(1812,117110270763165),(1813,99517413531796),(1814,11437445230550092947478),(1815,1031427131153162388),(1816,1582206226354241226135316910358532),(1817,824256599484997779),(1818,99516809420933),(1819,959382729979379844),(1820,8449568168490229342342),(1821,14647039066893768007684),(1822,869299193499590809),(1823,10330901809197545078792),(1824,3456776132010745004018079223040450416768843780),(1825,846786653983331405525146026057),(1826,477897147441575258203233976373),(1827,99517144965253),(1828,12064467880474358890500),(1829,111225898279995987971940361),(1830,125906363785385),(1831,841829755338013664344149499929),(1832,68916594038302617490497561),(1833,963856087936147509),(1834,13134617770966043172905),(1835,116561655931021),(1836,67707225050959012769898521),(1837,1013431976378982557),(1838,1008916273667153945),(1839,990910679573217413),(1840,990910679572709445),(1841,105563585683484),(1842,12886179893),(1843,140200283398301),(1844,12886310965),(1845,963870386285371420),(1846,35969712552606171471880217),(1847,17114521790),(1848,87971467526284),(1849,17047060533),(1850,127007687401635),(1851,963875885588340800),(1852,963875885588340789),(1853,963870387359113260)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x319273ec3671031 0x1a0c4884e7f87b6 0x149c29c8e819312 0x243e33f890e9d07) (w 0x3a1648a86831319 0x2622487c681121d 0x13ca743c9970cfe 0x19fc4a14e898ab6)) (q (w 0x243c7424e8b927a 0x13042c08502921f 0x393e28e8e4e9d0b 0x265c746c6811221) (w 0x3a4633f89929d1f 0x372406b85dd15fd 0x2b3457a83ab0722 0x233c1af840117aa))) (q (q (w 0xf241e982691276 0x177674889a884d3 0x2bd606e842d1d11 0x1aba57fc1bb02bd) (w 0xd7c20083910bc2 0x265a5eac3b31262 0x3a42744c995169a 0x3a464ce89a90a5a)) (q (w 0x20ea749c83b14f1 0x9a41af8a791b16 0x1a141df89310d26 0x268c696898684d3) (w 0x29dc7274e95918e 0x17fc4634e97969a 0x14046c94e9992d2 0xfdc53c86b11076)))) (q (q (q (w 0x364e4e282909077 0x26744b48b851d29 0x13341348e829d2b 0x17cc74a8695029a) (w 0x9a634985f5144e 0x39b649d8e6d1281 0xfdc64185870d61 0x1a0c73689131d37)) (q (w 0x152446089611ca2 0xf2434a814d04d2 0x17d451385f31d2a 0x34b44be42698d26) (w 0x28cc45f899512c6 0x289c2f9826916de 0x243a134c6930bea 0x3a1c1e48e8b1d36))) (q (q (w 0x230634a82691d22 0x265c340883b1221 0x3a444608b6f127e 0x9a634a83c904d2) (w 0x261c07986611359 0x20ee6e680a48cc3 0x2306023804b0a0d 0x25864ca8e59117d)) (q (w 0x22c26e6c2691335 0xd846db4e518766 0x39661af86769b6f 0x24fa736c44509e5) (w 0xa2c5154e918792 0x3a761e489469d2b 0x19ec4c74e9f84d2 0x15b473084729d43))))) (q (q (q (q (w 0x3ac40788930f1a 0x16c58f868f01ba 0x117408f89371762 0x148c502850508a6) (w 0x15ec33c89430982 0x2f2a730c67b127a 0x11c2c486b1096a 0x250c22e852b0a12)) (q (w 0x15ec33e89050cf2 0x24ec08e867b127a 0xd7c5574ea39cc2 0x47c1df891d155f) (w 0x2ec433e8905163e 0x24ec0798ea3126e 0x3a445cb83c91cc2 0x1c4c49b4bb19d3e))) (q (q (w 0xf244a1893d1276 0x2ec4286851f0a42 0x19ec33c8e91172e 0x100472847139d3e) (w 0x19f445788b31576 0x3a445cb867b117a 0x39ba389ce9f0e26 0x1c4c4c4891107ee)) (q (w 0x26746e6867d0cf6 0x19dc1af8c049287 0x2ccc2d28b570982 0x9a44d7867b1326) (w 0x2c1c4e380049763 0x261c08e8b57029a 0x9a44d7840d1762 0x22a4389894303f6)))) (q (q (q (w 0x27ac3ae4b0787aa 0x148c4608abb07f2 0xfc41df89309183 0x2c1c602cc651763) (w 0x2302728c7131286 0xfdc5f9890d0982 0x398633e88c198ca 0x107c1c78b6711b1)) (q (w 0x7ec002835f07a6 0x3a8444e857f0d6e 0x53455d86b117e6 0x39841ea84cd0cf6) (w 0x1c4c4a18b071ca2 0x1435b8916871f 0xfc41fc883713d6 0x3984266838f07ee))) (q (q (w 0x1c4c4a18b07029a 0x23021c7ce510cfa 0x2c1c206838f023a 0x394433e87131286) (w 0x7542568c28871f 0x2f9402d858d0b12 0x114c22e811f12d2 0x148c2ba8afb0a0a)) (q (w 0x264c599814d0982 0x230613489af0cf6 0x19861c786611345 0x250c33085671181) (w 0x23064a18c650cc3 0x148c4b38d2d1309 0x1a0c4c88ab5199a 0x268442f891913d6)))))) (q (q (q (q (q (w 0x148c4894afb84d2 0x20dc2bd89eb0b1a 0xfe457d867d17e6 0x19841c788c107ee) (w 0x24321c7c7131286 0x47463283f70ace 0x19841c78c050cfa 0xe3e389840d1286)) (q (w 0x22bc1fb8c651285 0xe3c46288c70cfa 0x35a21c7c2690e26 0x35c1cc466186c6) (w 0x249c200835f0756 0xd7c1cc47138766 0x127c23848c18802 0x250e73389289227))) (q (q (w 0x2fcc4c682850e25 0x1982389c67b0cf2 0x19cc14285e71b06 0x264433f89a695f7) (w 0x19e433d898c960f 0x399c498498d960e 0x2c1e1e383b3114e 0x1c4e33d87131279)) (q (w 0x227a602c3c91275 0x24fc1e383b31286 0x373433e899d1222 0x30a61df89269287) (w 0x33361cb80471d25 0xe3c488828507ee 0x250c6e6867d133a 0x4400587f69287)))) (q (q (q (w 0x19e44a189969ad3 0x2c1c4a349439b9a 0x351c1e4891c960f 0x100455d4d4786d2) (w 0x2e5c58387131a8e 0x250c1c78269029a 0x2c1e5ab89ae8e27 0x1c4c704867d1d39)) (q (w 0x2ccc4d7471384d2 0x373635d89aa9b07 0x39462f58ae50bc9 0x3642693c51f1a4d) (w 0x2bc41cb83910afe 0x2fb26c8c28507ee 0xf4c49888e3066a 0x7ec4534e61877e))) (q (q (w 0x26bc1c78e6107aa 0x3986389894304d2 0x218c1de8bcf1151 0x2ccc1428db11266) (w 0x3984389838f16ae 0x2cce6c88bf2877b 0x223c1f883351379 0xf4c1ea89031196)) (q (w 0x2ccc2bd8af1077e 0x398433e838f029a 0xe3e3898943077a 0xe3c4c68cff1229) (w 0x398433c867d077a 0x9a613489430e26 0x3e4401438f90fa 0xffc01982ae877b))))) (q (q (q (q (w 0x1c4e033802902e2 0x2bec69283ff02d5 0x19c1428397072a 0x250e03780a4922b) (w 0x2e5a031c06302e9 0x22824dec69317aa 0x26f449f4afb8c3e 0x2cce59f838e937b)) (q (w 0x2f3e43d867f1101 0x2f561ed86350e99 0x26f64de8b331d0d 0x9a41e48b3510e1) (w 0x1f401c49bd937a 0x9f4549407d84ae 0x362c5e58bd89527 0x26f64de8e9c9667))) (q (q (w 0x15ec29784c70a09 0xcdc55b881299ff 0x19047284ab78eb2 0x41407c88129a4b) (w 0x1a0c625887a9b23 0x33f2730c26910da 0x16046e986ad0bb6 0x398473c85350d22)) (q (w 0x2aea348cb97137a 0x1a44747857b17d6 0x1a464de8b971cf2 0x2fae436868310f5) (w 0x220643686811101 0x374e12b82451025 0x1a0c4c88a3d1335 0x1a445cb89bd1232)))) (q (q (q (w 0x15a41ea88a6947b 0x28f432081ed1baa 0x1a0c4c8899b10be 0x26f448c8681134e) (w 0x1a445cb8269110a 0x1a542a3899c83db 0x269e1348691910e 0x26f61348b8510f9)) (q (w 0x17cc4de8e9b0a91 0x269c5f586950d26 0x15261348c4b04d2 0xfdc53c85e11999) (w 0x1a4c34a85471d02 0x152459f89a70a92 0x221c59f85dc8a93 0xfdc55d838e8bbb))) (q (q (w 0x15242ee8881179e 0x14d4743438f84d2 0x7b41c785490d2a 0x17861008ab88a6b) (w 0x14d42f08b6f121d 0x9a42a485dd071e 0xa341cb438f83da 0x7f40f58169014a)) (q (w 0x14d62c0850482d3 0x2a322a4c38f1335 0x31942a445dd8276 0x26bc5d8838f135e) (w 0x26ba0f6c38f03da 0x112457b438f9cde 0x2b0c33083948a93 0x23922f0c285122a))))))) (q (q (q (q (q (q (w 0x24cc43183bb18ea 0x19ec4c9813d0fde 0x7b4134888716ae 0x2e644ce4881972e) (w 0x22064408269110e 0x351c7328e671c11 0x243e44081ed0cfa 0x24561fb8d951d25)) (q (w 0x243c0f6867d1222 0xd42e349a79102 0x243c48a8880937b 0x4743ae890c947b) (w 0x21b42978201156a 0x7b433e826917e6 0x243c44089a7081a 0x160457c41ed947a))) (q (q (w 0x16062c186b084d3 0x1762398add00b9 0x3a522c1c18101b5 0x9643f1475d802a) (w 0xa9c18e88e5048e 0xa345564881843e 0x269e2618dce921f 0x28f607c81050ffd)) (q (w 0x2a3607d810b1025 0x5ac556c02b00f1 0x232255ac09b038a 0x2a9655288e9076a) (w 0x232255cc3c91159 0x28f2561c3c9079a 0x2ee44264a3d8212 0x311a56ec03f0086)))) (q (q (q (w 0x4144004af7894e 0x2e6655a837496df 0xe641d483070521 0xf1e1e3888a9763) (w 0x2f3e1cc82170751 0x440c08bf10149 0x250e0228942988f 0x2ec2625c455112d)) (q (w 0x7940d14bb1979e 0xc1e1838dc883cb 0x2f3e12f824b1031 0x2a6e6ca8a9b072d) (w 0x332c632cbc30d15 0x1b40f8816a999b 0x37565e184fe9b93 0x4146e48adb02d5))) (q (q (w 0x94c3ff4adb80ce 0x94c4014dc98486 0x3e440c4e618486 0x94c40c4e79820a) (w 0xa041574e818486 0x394e72988f49d0f 0xabc19783370149 0x19845a54e8f8482)) (q (w 0xd7c5d84b4b8cea 0x5bc05d8a729763 0x3a4e09e8e9182e2 0x79274ac5970dd9) (w 0x1140b841e582fe 0x17c46b28a8a9d37 0x4344014a8b850a 0x3ec09b81709acb))))) (q (q (q (q (w 0x3a8638e880c9d3f 0xdc2774ea388e6 0x13242c14ea59b1a 0x237421988d28b07) (w 0x3aa621d85b69d4f 0x179c007820f181d 0x2062607c5a50d42 0x83c1474eab84be)) (q (w 0x1362147c5e70bc6 0x392422c4ead8936 0xef608283bc9c93 0x113a607c5ed181d) (w 0x1041c040318062 0x26dc1b9444f807e 0x9641bb49b786b2 0x3ac6659805e9d5f))) (q (q (w 0x3ace125825f1025 0x122a754c2311d51 0x2af252eca5d006e 0x114c6524eb584e6) (w 0x329613985d913ee 0x32aa75bc45f181d 0xd9c4f34eb986b2 0x3af60858c869d77)) (q (w 0x30ca75fc0690071 0x12f40984c3381ce 0xee44664ec18976 0x359607e8d649d87) (w 0x68c0d382d9157d 0x3b161978bd285b3 0x200a090c0e70241 0x391e5338a551c8e)))) (q (q (q (w 0x3862763c20704f1 0x3741bc4ec9849a 0x1d7e3af8cb89d97 0xdd2766cdfb0df1) (w 0x2b22767c35d01f6 0x41c44f4ed19c56 0x1162768c3cf1da2 0x2e52769cbb90efe)) (q (w 0x42c3f14ed5843e 0x38e42774ed781f6 0x1f8a71cc4431602 0x299c52a8d7f1c6a) (w 0x3b6612f83789c6b 0x298c3f18edb8216 0x3a9464d87e29dbb 0xde41b9867506b6))) (q (q (w 0x33b264dc10f14aa 0x17e42e585c3088e 0x127c25185b8888f 0x253c597887299db) (w 0x172a4a7c429084a 0x27046ed45cb967a 0x2cf625e87fc965f 0x1e926edc04f02c1)) (q (w 0xd5c67146e58dca 0x3a9639d8cf499c7 0x94c126835d0fb9 0x3b7e533837906e6) (w 0x2acc07f81110fc1 0x207a770c8891156 0x4443b64ee38222 0x1dc2772c89501fe)))))) (q (q (q (q (q (w 0x3fc77147078e0e 0x94c121881e8ee3 0x27664ec84169dc7 0x31665dc8c5902b9) (w 0x30965338d7b1849 0x30c2773cab31961 0x3c46ed4c319566 0x212453383e89bb7)) (q (w 0x1be41b88ee10066 0x3ba61e683cf1d9a 0x1be2099c03f0265 0x30c44534eeb8d82) (w 0x83c40c4c3191c6 0x328c1c8803301a2 0xe02776cc53143a 0x160c4c4429b8536))) (q (q (w 0x348a2c1c11f0256 0x1baa777c18f1566 0xd5c50f4ef183be 0xea410b8016943f) (w 0xd5c1bc810b0722 0x1f826caca1f1b2a 0x3bce4558259048e 0x93412182530fb9)) (q (w 0x144426d42439de6 0x187c5a642538976 0x3bd610f8eca9de7 0x390a5e1cbc31771) (w 0x174a77bc4bb0a1e 0x207a77cc4270856 0x1a1a77dc24b04be 0x2a341b94efd8a36)))) (q (q (q (w 0xeba780ca8f1dff 0x3e45b74f038aae 0x3c161918c8896df 0x2e52783c111002d) (w 0xf8e44782c107c6 0x69c784c0811529 0x3c2e0c085691b4e 0x3345ca82590fee)) (q (w 0x2d82066cab31ad2 0x3c2a3fbc05500b6 0x96440f8b618022 0xa926b4c771172a) (w 0x15a40d34f0b80b6 0x327c3fb4f0d8302 0x55e01e815702aa 0x16ca787c9bf0351))) (q (q (w 0x1f92788c4250856 0x35f45ca825916c2 0xd6445088dd1566 0x3c4e7708b949afb) (w 0x3b847898b610485 0x20c40f4b6186b2 0x3b860d381ad0302 0x35a61ac8ab31ad1)) (q (w 0x3c0c33b4f15914a 0x228c06688de9e07 0x9645ca40cd86b2 0x3c5e0fc8a9491bf) (w 0x1ce40af8415054d 0xa3c2ca8c210dba 0x18e406e8b95043e 0x12ec095805b0866))))) (q (q (q (q (w 0xd6422f889d112e 0x3adc2968a3a9843 0x2d0e2878b429e33 0x279a778c1d91de1) (w 0x279e4198801152e 0x1aaa78dc3cf1149 0x24ba78ec55d0c52 0xf341dc88e11ad2)) (q (w 0x24b6066892c9ad3 0x35a61e78d691149 0xe9a770cab31dc1 0x147c3454f1f86b2) (w 0x365450f82429e43 0x3ae4424888a943f 0x3b0c76488909b2b 0x2ee275cc3b913e6))) (q (q (w 0x1cec1c24f23823e 0x16cc32684769e4b 0x2422793c59b0866 0xd6c6ff490986ae) (w 0x243e1af890e9bff 0x2ed25b7c10716dd 0x7b45674f2983da 0x2bae0f68aea959f)) (q (w 0x369239fc5250e7d 0x10c57b4da58cfe 0x3bde33f8ef695ef 0x1f4a58dc67f1635) (w 0x19403e47d38cf2 0x1f61b0875c80cb 0x2b6a3aec0131d1d 0xd5c7764adb8016)))) (q (q (q (w 0x17862f885e09d1f 0x2ad2389c00b0e25 0x10ac6aa4ab5839a 0x3ae61e78eb89aab) (w 0x1fda2c1c3670b05 0x7345cc403d807a 0x197e32f8cfa8fef 0x372a5ccc3591aa1)) (q (w 0x1a0475a4cfb8d7a 0x3ae61e68eb89d6b 0x1e226f7c61f1bdd 0x129401e47898cf2) (w 0x32963408ca4807b 0x27f232fc4bb0cbd 0x3bb61bb89bd937a 0x2e52795c2c50439))) (q (q (w 0x156c15d4f2d849a 0x86e10d85aa9e5f 0x2ffa798c52b15b1 0x6041d1811b0066) (w 0xe8e31485b28237 0xdd2396c72d0fe1 0x20523f8c10b04be 0x36325ffc1170206)) (q (w 0x21a26c6c07300ce 0xee41e6886f1c5e 0x165c6e38b109e67 0x18e08680629b8f) (w 0x5a79ac3611001 0x4347364f37806e 0x3ce655980889cdb 0xde41b8835b0111)))))))) (q (q (q (q (q (q (q (w 0x3cf628b89889e77 0x3cfe72f8101002d 0x1fb2514c56d1452 0x397c5104f41822e) (w 0x14e42618a289e87 0x2daa514cab31066 0x1c1c0af4d439a86 0x40408988188e0f)) (q (w 0x3d1e08981ac9e8b 0x350a79fcf3f09d9 0x350e09589e10f62 0x265a7a4c59d0ba5) (w 0x258c4c489111b7e 0x3d361b286769e97 0x206279ecf3d12c5 0x229a7a7c1170206))) (q (q (w 0x31cc0ae4f51874e 0x204a639c6dd0e72 0x27e27a9c1170206 0x284c2ac4f5586b2) (w 0x223c6df88a29427 0x317450e4f57913a 0xd5c62f80a3061a 0x19c42d48f429eb3)) (q (w 0x17462e883809eb7 0x2de27aec27d1025 0xe0c1c2827704ea 0x3d861ab8b409ebf) (w 0x3d8e008800b1029 0x23d278bc1811e2d 0x1a1a47dc8fb08ba 0x3b9c4374f658a2a)))) (q (q (q (w 0xf341dc886510d2 0x10346cf8f33079e 0x3b9e1dc88b09b3f 0x3c3a761c3cd1d85) (w 0xe9c1d780830612 0x20cc338867513ce 0x3c324f3c1851566 0x4407f8da71e12)) (q (w 0x35042d94da786b2 0x2926a0cd550b6e 0x114c6a141898312 0x212c1218f129e13) (w 0x2acc3b84f0f9112 0xfa46bd888a9e27 0x2662799c84914ce 0x2acc4474f159e2a))) (q (q (w 0x3c3a1f1cc5307c6 0x19ec6664f0f9e66 0x309661288be999b 0x24427b3c5570ced) (w 0x15543584e8f9d1e 0x3d461ac8f509ed3 0x348c4258eaf002d 0xd6455d889f10a6)) (q (w 0xe9c4544f6b9302 0xd641d3888a9edb 0x25444268a2e9edf 0x5c34b8842909b) (w 0x16ac12c805b0bb6 0x1b743e7837702be 0x20ac5a887b901ba 0x19dc6c786af0ae2))))) (q (q (q (q (w 0x144c25d8f0f1ea2 0xeac2ab86830256 0x25461ac83db1302 0x3dc61ac83db074d) (w 0x33346de80a70311 0x10443f689510016 0x260441283e107be 0x2aec44e812b0a26)) (q (w 0x222c44f83a9058e 0xf6c1ac83ab079a 0x30820c4c3cf1ee2 0x1abc4ee85db0d2e) (w 0x3c3c7a883770cee 0x155c44f837b1e66 0x228444e85130756 0x104644583590f9e))) (q (q (w 0x1f0420885731999 0x61c05280a70dde 0x4ac0c4801101a6 0xb1c55d889d0a26) (w 0x3dc4412888b113e 0xf341e783df07c2 0xd641ed83a90756 0x2aec06b8aae830f)) (q (w 0x61c78f888f113e 0xf6c1d583cf029a 0xd641ed8f6d06b2 0x19f43454187879e) (w 0x96406981188313 0xf8e44783e31946 0xeaa208c1111d5d 0x19da2edc3591ed2)))) (q (q (q (w 0xf6c2ed46978aa6 0x61e0c3840d1c22 0x176e33d8c6519a5 0x61c78f83cf1131) (w 0x140434a418787b6 0x1be2280ca1d0d62 0x334c4b64187830e 0x37143eb47c1894e)) (q (w 0x352a4a8ce950456 0x25b442649dd8a5a 0x30861e488f6909b 0x1f02632c1b51c39) (w 0x39fc47b47c18952 0xec26a5c3c9030e 0x10345cb43b18aaa 0x352c0c38dbd9202))) (q (q (w 0x352e115829e830f 0x31ca6e2c30b0c85 0x3c12708c153029e 0x29bc6f14e1d8fea) (w 0x15ec72d4eaf8d1a 0x1044611880a9cb7 0x1ae46e6480b9566 0x3c3e28f899a9b9b)) (q (w 0x232c44783591015 0x323e69c8c8e9017 0x1ab402585df1075 0x15ec4ee84050806) (w 0xe4231ecabb0c7a 0x100c4df483b8802 0x1fe407f8f0d1096 0xd644278ab30822)))))) (q (q (q (q (q (w 0x31f478c84609e1b 0x3cce7ac82909e3f 0x3c1a280c4010a01 0x212c6298ca30422) (w 0xd5c6c584010752 0x6042b48da69e0f 0x225c4ee8f569b4f 0x53463e8f1f1e32)) (q (w 0x1a0c6a149dd9112 0x2c00989ce9a87 0x190435749cf8022 0x121a78cc0a51796) (w 0x35aa572c48f15ca 0x14c434a4d6b81da 0x285650a868c8a63 0x323c1c082771de1))) (q (q (w 0xd441a78757139a 0x183c5a887b90f66 0x144c25d81871056 0x190a13bc6830256) (w 0x1eb42eb460f8b9a 0x234c6df88aa96a3 0x30c47664c8f91b2 0xee449883cd079e)) (q (w 0x3b3614a8ee89863 0x3b341e78c251111 0x87c5654ee986b2 0x311c5ca858303aa) (w 0x100c2028d231032 0x380c559841100b6 0x227c48889631ed6 0x39747748ac906b2)))) (q (q (q (w 0x3b341e7814d0c7a 0x2d84455458386b2 0x34e431c4acb9112 0x9ac7538b619de2) (w 0x28dc3838eb704de 0x144c095805b125a 0x234c46a8c8f0976 0x236473d882d11a2)) (q (w 0x323e1938187099a 0x34e473dc4330c71 0x9ac75b8ef11afa 0x28dc496870704de) (w 0x4ac3418dbf00b6 0x1f243e584bb0a26 0x369c78687c70eda 0x61c2668ab30822))) (q (q (w 0x2b2c647832706b2 0x9ac5b0492d9016 0x28dc383843304de 0x144c095805b1afa) (w 0x225c4ee8e6b0976 0x22544128899113a 0x1aec5658327125a 0x61c266880b1ad2)) (q (w 0x3b341dc83cd079e 0x75416c492d86b2 0x1aec5ca81810e0e 0x380c69188190256) (w 0x61c42989891e2a 0xd642088ab3079e 0x258c5648e5d00b6 0xf3c774889f1222))))) (q (q (q (q (w 0x160c49683591d9a 0x26fc5e480a48b07 0x100c20280130ae2 0x3dbc46a87dd04ee) (w 0xf3c46c882d11a2 0x1c1e1dc8931079a 0x1634496c55b1bb9 0x27642b8875103aa)) (q (w 0x144c09582771c5a 0x3c347728d5d0f8e 0x3fc08887071566 0xddc06e8543030e) (w 0x31fc0668b4f043e 0x31f46be8ecd1596 0xd641e683cf1862 0x1d4a383c3b91262))) (q (q (w 0x15c471686ad18aa 0x226444e82770256 0x3743838895104a 0x187c5a7821f06ee) (w 0x1aec1938d7d019a 0x18f45658c7d18fe 0xf3c0c3880b1ad2 0x160c1ac8ecd079a)) (q (w 0xee4498814d1862 0x16ac2288c1e819b 0x311c33b80c30176 0x100c2028e2f0992) (w 0x3dac69188191582 0xd642088ab310a6 0x160c56483cf099a 0x24c461883cf113e)))) (q (q (q (w 0x24c213bc0cd0772 0x114606683b91dd2 0x19c42f98f090d41 0x105c06d89970ede) (w 0x187c0ea8149169e 0x87c65682d9080a 0x1aec5ca81811096 0x380c69188190d06)) (q (w 0x53442989891e2a 0x3b341e683cf030e 0x10445598d710b06 0x16d206dc3591592) (w 0x36c44f42d98cc6 0x9dc2288911079e 0x30c41dc8931019a 0x222c1f183aa819b))) (q (q (w 0x3341bd8f070802 0xf341dc893106b2 0x336266814d079e 0x14d206dc6151bb9) (w 0x279c6e74277898e 0x23dc1f1c5770ad2 0xf3c4468ac313e6 0x1f72066c0cd0792)) (q (w 0x440058013079a 0x100c4df8a9888a3 0x16ae1e688d88b07 0x20ac31ec3cd1015) (w 0x12d42c785710b56 0x20143d885830a96 0x26fc5608bf31e42 0xe9c22884030802))))))) (q (q (q (q (q (q (w 0x33434284cd029a 0x396c4248359031e 0x160e2b480cd0d72 0x100c1d4830b0d69) (w 0xa541e682428617 0x84410a8f028b57 0x44407f801706e2 0x1c1e6fd845106b2)) (q (w 0x33d426d86a91aad 0x27345a28cb51926 0x204440389e10dba 0x215c06e821f100a) (w 0xdcc1b8867d0312 0x124460863d1732 0xd6428f8187008e 0x33435c82d11596))) (q (q (w 0x369c3b687c9002e 0x160c3838ab30822 0x69a208c359031e 0x2b222c1c1ab016a) (w 0x10441ac83731dde 0x10441f18ac28823 0x1e7a1f1c41111ee 0x10ec25983830e76)) (q (w 0xf241f1441199ae 0x1dcc1928cf487c7 0x3c84402881113c2 0x1c8c6ab463d830e) (w 0x14ac2824707869e 0x327c208476f8972 0x278433e8eaf1ab2 0x201c53489cd100a)))) (q (q (q (w 0x62440687990cb2 0x1a344f48b6a8823 0xf8e1f186f88f8f 0xaca405cf31112d) (w 0x228413388a30be2 0x1cec75783831ebe 0x278444a851f00c2 0x2bbc40389cd100a)) (q (w 0x1bac02682950cfa 0x13724dfc8251132 0x14400f88970ede 0x229418d8703137e) (w 0x49c095889d0af6 0x5840ad8ae1023e 0x226441288950a3e 0xc4c40389cd0dba))) (q (q (w 0x20443b98187082e 0x33435c83cf15de 0x15ec793880a80a3 0x47c0a88b791146) (w 0x2dac1c28f5f113a 0xcac18d861f0e0e 0x3c471788a1114a 0x105c02880dd01c6)) (q (w 0x225435c851f030e 0x20144f08899104a 0x201c53488110ee6 0x19f4577880f0f1a) (w 0x222c1268295019a 0x1461e7888d079a 0xcae2d285f11dd9 0x228c3108f311142))))) (q (q (q (q (w 0x1cec1c18f5f040e 0x61c2668ef116f2 0x93444c8825112a 0x47c0ef83cd1116) (w 0x1c0e1e7812b113a 0x327c1c1834f195d 0x2734329865905f6 0x16944da88a28edf)) (q (w 0x202e57d8d0d0b2a 0x22540c387030ede 0x93453489cd104a 0x7641e783cd1116) (w 0x1c0e091841503be 0x8ec03d8435004d 0x19642088c9f0966 0x189458c40038006))) (q (q (w 0x1c843ce80030c32 0x61c77886d90dce 0x22541e686b90a3e 0x27344078899104a) (w 0x2bbc4068799100e 0x10540ef81d9079e 0x228c798832a8007 0x194c208863b1142)) (q (w 0x15ec38180031016 0x47c0958153113a 0x1ae428f8187099a 0x278c4f08825112a) (w 0x1e6440389cd100a 0x33433e8aef101a 0xf34445824d052a 0x77c0ec83cf111a)))) (q (q (q (w 0xbd43094003882a 0x27247928caf1de2 0x136c26e86a9003e 0x19b41a8834f1a42) (w 0xe140ae86670cd6 0x61c45280030702 0x209444a86b90a3e 0x278444683591132)) (q (w 0x273440886dd100a 0x19f45778807102e 0x1440ef81d9019a 0x1c1a001c3cf111e) (w 0xe1445088a50c3e 0x38c078814f1c5e 0xa54028800301ba 0x209444a851f030e))) (q (q (w 0x27841e6888b111a 0x223c33e8aef100a 0xa6a001c0cd079e 0xc9420b831716f2) (w 0x10544eb8e16804f 0xd441a7802703b2 0xc944508df70c7a 0x147c0c388891732)) (q (w 0x27844038899112a 0x1ce436e8773100a 0x223c33e8aef1022 0x9c001889e804f) (w 0xf34445888d0d72 0x1382001c0cd079e 0x1aa430f86251a2e 0x3bc40ab87790cb2)))))) (q (q (q (q (q (w 0x3412013c1d9064e 0x18d432186530c2a 0x10041ac825b15c6 0x19642ae8d1280a3) (w 0x228430f8ddd19c2 0x2c7c44b802700a2 0x2264412889518e6 0x1e6440389cd0e72)) (q (w 0x1ae43b98325101a 0x22944ed83271c22 0x222c4248889030e 0x20441ac8401079a) (w 0x33428f83cf15de 0x1bac17d8652804f 0x33944508d390c3e 0x3740aa8e2f054a))) (q (q (w 0x276c19381d9004e 0x209444a851f114a 0x20343cc87391132 0x21244448325159a) (w 0x20443b983cd1116 0x33435c83cf15de 0xf3c4468003030e 0xe20683e31cca)) (q (w 0x9e1e783b91121 0x2232001c3e30006 0x2322028c3cb078a 0xfa2028c051078e) (w 0x6140d1407b8222 0x9640888b94819b 0x26745598da70fc6 0x54e00183cd11ca)))) (q (q (q (w 0x55608880ff0fc5 0xc0a983cf1151 0x54c1dc893282a7 0xe0018dbd0006) (w 0x308c79d8b631b91 0x54e0018ac306b2 0x54e0a983cd1155 0x3b0a0abcb85117d)) (q (w 0xf2c453415382a6 0x26220c3c8e302a6 0x227a0ecc97d0a4e 0xf3c0efc89b170a) (w 0x54e0a981870006 0xac20c3c00303bd 0x23fa11dcd671562 0x25fa14dcc310792))) (q (q (w 0x93477542b18c3e 0x1034602800311e6 0xbd600188bb02a6 0x28a418bc3cf1119) (w 0xa6c0a9884911ee 0xe20a9c2f50df2 0x54a192c08317d2 0x15ac6e841538792)) (q (w 0x55c17a432b8106 0x90a0a9c1530536 0xf3446b41579446 0x2eac12142f58006) (w 0x2daa1e3c1151eaa 0xf1a1e5c34d07ba 0x27e42b685ab1e2e 0xf341e783591116))))) (q (q (q (q (w 0xbd617a8ec308a2 0x2b0a1e3c7a10965 0x2bfa17acac905ea 0xd5c1c843e3836a) (w 0x104633d8b6887d3 0x364a20ac1ff1339 0x84c1c84451944e 0x14ec0ba45ab841e)) (q (w 0x70c0a24613821e 0x92c12f87c28c7b 0xd5c6dc46439602 0xd5c6c580168db3) (w 0x1be61e0891c8dcf 0x3512381cec3119e 0xa0c692470787ba 0x233c11588b28e43))) (q (q (w 0x11c74d476f9282 0x1f0e6e081708ef3 0x2e523aec27d0eb9 0xc846a5480b8206) (w 0x13e40968e489133 0x228e28884bb1996 0x5aa4dfca771685 0x5409a826501f6)) (q (w 0x39543444135801a 0x224a132c7d11436 0x91c467811507ae 0x276601981031006) (w 0x98c10a82131419 0x200a10ac9d90066 0x399473481010492 0x8544ec88eb0066)))) (q (q (q (w 0x200c0808e64842b 0x276447580330482 0x8544ec88eb1cd2 0x9060f68688842b) (w 0x2cea323c6471615 0x148434649d98a7a 0x261c001888693bb 0xd5c7998c5e93cf)) (q (w 0x28de1ab8ac69453 0x29de63482c71bd5 0x219254cc6371e91 0x91471b4ab19eaa) (w 0x169458089b115fa 0x19dc1ad8f42958f 0x37143574acb8982 0x1dec3d04ae18752))) (q (q (w 0x1a6c30d86aa95f7 0x2cee59a893e95ff 0x28ba5a2c3571d25 0x13fa5b0c3290632) (w 0x1ec46a18c9d17aa 0x1d5c1c34b698256 0x3c460a466f8cde 0xd3459c8e409793)) (q (w 0x15469e877e97ab 0x9bc0df8af708b2 0xe1c5b5826b04e6 0x20ac40886dd13c2) (w 0x12ec40287b109fa 0x49c1f34af78256 0x1a743fe4be9959e 0x165c139866e980b))))))))) (q (q (q (q (q (q (q (q (w 0x305619482a48cdf 0x9c42ec405980b2 0xa6476342718c76 0x30241e1888c8533) (w 0x30c61e48832983f 0x15541d64c47907e 0x58c06887ba98ab 0x2ddc4e98d3a8f77)) (q (w 0x31ce28c868c93a7 0xe1c1c181bb0261 0x36944f28ae88263 0x31f60148d6c93cb) (w 0x108c20d81fd07dd 0x323e1fb8f6098ff 0x4e626481390a0d 0x1bbe18c83290ddd))) (q (q (w 0x25c22a872b0531 0x73c00e80a900c2 0x5740ad8c6505f2 0x38041c38bb906de) (w 0x27843d88a070dba 0xd140f687a70f5e 0x3b4a00ec12b01e6 0x16945984061824a)) (q (w 0x1cc2fb82b4824b 0x20c0c088028e57 0x2cc655981ad034e 0x2cc2649c6c70b69) (w 0x351c7348ab3077a 0x176e28885da877b 0x4ce4f882730265 0x2da2598ce3b0fd5)))) (q (q (q (w 0x16ca5b4c67908aa 0x29dc0d44c9d8c3e 0x335e402868e996b 0x16e2670c0831e8d) (w 0x2fbc4cb4d13885a 0x3ec5eb49979352 0x2f5e2b082529353 0x108c20e83f514d9)) (q (w 0x349621d86c89a2f 0x30b269ec11706f1 0x19cc4de49bf937e 0x56a4dec37906e2) (w 0x377a6a1c12703ae 0xd646f64d4b83b6 0x35a61908b289abb 0xe126b6c6271825))) (q (q (w 0x42c1bb438587b6 0x35f6133870c9ae3 0x14a6260852909d9 0x29dc163819905cd) (w 0x15ac0d342e798d2 0x160655085809b27 0x108c20e833907dd 0x2f1e2998bc69b4b)) (q (w 0xea26d3c24f1d89 0x5d26dcc3eb06be 0x27ba272c4e509d2 0x2b52274cbf7159a) (w 0x15541d683ab0432 0x18fa10cc6af0d62 0x8cc4df472d8e5a 0x26fe4f58cee8467))))) (q (q (q (q (w 0x11c5d988c110c5 0x28404f80990092 0x148c40c48c1906e 0x2c0238011144a) (w 0x21724f5c04b0026 0x24246c54cef8d6e 0x230241bc8370016 0x20de41b8833077e)) (q (w 0x2062460ca2517cd 0x242600980110016 0x214c284857b10c5 0x443ff8511109e) (w 0x12c009800b008e 0xf543f645098a1a 0x8040b68a3d10a7 0x4c00580470022))) (q (q (w 0x1424266850d008a 0x1de251ec833188e 0x14342848a3d021e 0x2c02380111182) (w 0x1424286804b0026 0x4c00580111032 0x3be07782368a13 0x8de3e980250b65)) (q (w 0xa8a3bcc05b1611 0x5aa460cd4f0156 0x114009804716de 0x27346b54a3d83e6) (w 0x20dc33e8f21100e 0x5ac06e8bd696df 0x24241008045008e 0x20da5b7cb6f1046)))) (q (q (q (w 0x2422623c5090312 0x27345b787ed0ad2 0x2c0088c47100e 0x321442b4d8b8026) (w 0x1854313861f0fba 0x3216009800b0022 0x1acc4cb83db0ba1 0x321432886351b46)) (q (w 0x16342c784ad08fa 0x4c00580110fc6 0x210c42e812b13c2 0x20dc3d8882b0ae2) (w 0x163c2a5848108ca 0x13f42b88d8b0b1a 0x28f47b1812b1056 0x1e645b787ed03f6))) (q (q (w 0x201c40687b1139a 0x2c0088c47100a 0x20dc33e86850026 0x13341b489090a12) (w 0x1fb223ec4bb09ea 0x7d40b54481879e 0x11c1e787ed1962 0xc4118909008a)) (q (w 0x44005847d1006 0x15ec4e740478026 0x4c00580110fc6 0x11e0238909109e) (w 0x27c02389eb148d 0x299223ec0990142 0x2ecc6a483f11ed2 0x2c050809f0132)))))) (q (q (q (q (q (w 0x174610086128a97 0x17447b18e7f16d5 0x28404f8047148e 0x4c02289090132) (w 0xd34623880513c2 0x152c23e884f106e 0x291a2a5c83f10c6 0x264050809f16c6)) (q (w 0x352400980110902 0x20144f083cb0016 0x19f4345847d109e 0x1424023854b106e) (w 0x242429d8a5e88fb 0x291c23e8823021e 0x264050809f008e 0x11c52389090ace))) (q (q (w 0x11e04c80a1013e 0x2c00883bf1485 0x11f602388330026 0x1f8c240c3f10839) (w 0x20fc0fd847d0026 0x214c008800b1212 0x20cc009800b0022 0x11e0238c31008e)) (q (w 0x11a23ec35914c9 0xfc4357404799de 0x89c3a18b4c8a13 0x34cc2198623046a) (w 0x294c4cb8857105e 0x211c01d8c8d15ae 0x217c02480451082 0x20dc0958843008e)))) (q (q (q (w 0x2162022c003107e 0x12c14a8dbf181e 0x11c42f883706f6 0x289c4cb404988ca) (w 0x89e2e686068097 0x1802230c5cd08c1 0x1734301454b8b9a 0x118e2e684628ba3)) (q (w 0x265a2d2c5a5132d 0x179c4cb45e38bc6 0x17962f289968bcf 0x265a2f4c5e9132d) (w 0x173414845eb8bd6 0x17be2f789968523 0x265a2f9c5f3132d 0x17d44cb45f78bee))) (q (q (w 0x17c62f889968beb 0x265a2f6c5ed132d 0x173430245df8bbe 0xa1614289968c03) (w 0x265a2d4c5a9132d 0x11744cb46038c82 0xa2e145899688bb 0x265a13fc27f132d)) (q (w 0xa344cb42838506 0xa261448996851b 0x265a302ca3b132d 0x2c4c4cb46079506) (w 0x190658089968c27 0x265a3a1cba1132d 0x30ac4cb45c58b8a 0x20be68289969047))))) (q (q (q (q (w 0x265a350c6a1132d 0x32044cb4833991a 0x210668a8996907f 0x265a421cbad132d) (w 0x39d44cb484f960a 0x215e56c899690a7 0x265a183c5cd060d 0x17844cb48599ca2)) (q (w 0x5a60b489968bc3 0x3a22431c5cd1b05 0x285c4cb49098b9a 0x26362e6898c939f) (w 0x265a4f5c5cd1d15 0x35bc4cb407d80fa 0x243e4878996942f 0x265a39fc73f132d))) (q (q (w 0x3adc4cb4a27981e 0xa3e14789969477 0x265a51ec5cd1761 0x38e44cb4a839516) (w 0x2b666da89969517 0x265a580cb5d132d 0x3d6c4cb4a87950e 0x2c4e2e68f56960b)) (q (w 0x265a5aec5cd1e95 0x190c4cb4b6f9e32 0x1cae39589968c87 0x28a2570c5cd15c1) (w 0x4944cb4a298b9a 0x1c863908996824b 0x37124cbcac7132d 0x173410d4ac78b9a)))) (q (q (q (w 0x17362e68bee8437 0x1a54023c04710bd 0x393c56b87e490bf 0x21740228801003a) (w 0x143441b88470076 0x1f2c29687f90976 0x27c29c8a470a86 0x151c40a80990142)) (q (w 0x4c008800b10be 0xb7c738401d808e 0xde40fd82610e0a 0x200406e80ed0fda) (w 0x1f942198d2d0c72 0x743f0804900b6 0x4ac00184bb1006 0x1fe452387cb102a))) (q (q (w 0x14b429c85430a8e 0x2c008885f0a1a 0x28404f80990026 0x4c40c8047106e) (w 0x3bf2005c0110016 0x2c00b40118d6e 0x5e0a185068027 0x1a2a00ec3210ca5)) (q (w 0x1494281403b8d72 0x11e1588982808b 0x1a32024c457194d 0x4f401440998a3e) (w 0x8ac3a3409f9696 0x50e28a868c8143 0xb43188b670649 0x2c0898449006e))))))) (q (q (q (q (q (q (w 0x29600580a48563 0xa4a16fc00b07dd 0x2c54a42938016 0x71e00581c6864b) (w 0x2f621f7c00b15d9 0x2c55045078016 0x18c60058ac08a4b 0xffa382c00b1795)) (q (w 0x2c5fb43ff8016 0x20de0058bae8f97 0x2a5a423c00b157d 0x2c5b3485d8016) (w 0x62e005818a90bf 0x1c52523c00b18e9 0x2c50047158016 0x2a560058aa29403))) (q (q (w 0x342a54bc00b18d1 0x2c68f4aa18016 0xcee005833a9547 0x35ca55fc00b1a11) (w 0x2c5104ac18016 0x2bb60058da89443 0x365a5b3c00b1af1 0x2c5364ba18016)) (q (w 0x2eb60058e2294db 0x283a5d7c00b1c3d 0x2c2f04a0f8016 0x5a600581688bc3) (w 0x26da4f7c00b13dd 0x2c4dd49b78016 0x111e00584469377 0x3d0a545c00b1515)))) (q (q (q (w 0x2c5824bb18016 0x2ece0058f3e960b 0x8ea5b7c00b16dd 0x2c63f423b8016) (w 0x2f660058f369797 0x29da565c00b1595 0x2c5084a778016 0x265e00589969423)) (q (w 0xb9a5f7c00b1969 0x2c2c042e78016 0x2fde0058da48b03 0x345a274c00b09d1) (w 0x2c4df4c0f8016 0x229455988e08017 0x207a4dfc3d507a6 0x2662615c10b14aa))) (q (q (w 0x217a005c9450016 0x7ae5fb8bcb03d6 0x389c17880ab1c61 0xe1c5fe81bb1616) (w 0x2ae139834503da 0x26fe1df89bf125d 0xc040e180c10149 0xfac6ba8301883a)) (q (w 0x1ec44f184889797 0x10345288ba08913 0x2ee43db8b4c9863 0x348a3dbc4550cfe) (w 0x311e1bc837106b6 0x17ac22d86350039 0xe7c2d4820f048e 0x1f5436d80dd1a46))))) (q (q (q (q (w 0x355200ec7d10fea 0x35b21cfc12101ee 0xfc410c445b895a 0x31a609d80a48433) (w 0x29b263ac2850e55 0xd9473e4c7f82fe 0x321609d885e9903 0x3ad2646c5250d61)) (q (w 0x29e2653cb0b0c92 0x1af43444a798c1e 0x5740ed8b789963 0x3a0469e4cb582c2) (w 0x105a677ca231032 0x1a3218dc31b07be 0xd5c3f84417949e 0x4e622e81388fe3))) (q (q (w 0x2d22527c2591ae1 0x17e43494d0597ba 0x30b61158c2c9a13 0x227a685c29502a5) (w 0x345e7148d15879e 0x190e32181031515 0x347e1ad835d1031 0x18f40a2833d0841)) (q (w 0xfa42288287002a 0x35444ce83f7143a 0x345c49f414586ae 0x53445f8b5d028a) (w 0x2b5c34a853d0a4e 0x20cc35041458096 0xf0464388da88a3 0x1fc12c82e28d43)))) (q (q (q (w 0xc4c1908ac111b6 0xde410f8c76943b 0x21041678a1d1583 0x287630f899d00b6) (w 0x22fc50e83b9127d 0x3d3c22885f51332 0xd6c68f891101b2 0x2654339835706b2)) (q (w 0x13340ec850d028a 0x149c29e845f12c6 0x28767a7837288a3 0x8ac2dc84670ca9) (w 0x13f413385eb0c6a 0x318c3358669070e 0x27843d88a690fea 0x303439787310e66))) (q (q (w 0x4ac54788db0642 0x16a403e89111d06 0x22fc30f805b143a 0x26540a685f51332) (w 0x13340ec850d028a 0x149c29e845f12c6 0x18d46f4414588a2 0x5160a2869283b3)) (q (w 0x11461eb8b63113d 0x33ba0a2c1450d29 0x83c7a745f594ce 0x288c1b983711456) (w 0x149c0a68b5d06ae 0x51634a81450a7a 0x5160a285f5117d 0x14f62b080ed09c1)))))) (q (q (q (q (q (w 0x1f5436d8c25113e 0x258c30f84331212 0x1a4c28685ff1332 0x22fc0a2897d0d2a) (w 0x2b5c4ca45f58b5a 0x22fc41988bf0bea 0x17fe10f86c08beb 0x1a141e189310b72)) (q (w 0x10cc27087ab13a2 0x1a4c28685f312c6 0x25f407685610d2a 0x193c1534733828a) (w 0x347c35080d8943b 0x287400e837306b2 0x1e34239847708a6 0x2d243eb87d50e72))) (q (q (w 0x17cc4b1843300b6 0x17d434a86930a1a 0x187c3998c47043e 0x760a2897d1332) (w 0x1abc10882d315a9 0x1b041f88d5d0836 0x1a1434e89310d43 0xcc40e386b08e67)) (q (w 0x9cc189895111b6 0x71e747841b083a 0x10cc5a686291a81 0x29a46fb853112c6) (w 0x12ec25e87511312 0x3a341a68dc71622 0x71c1ed83f71222 0x254c4b786a101b2)))) (q (q (q (w 0x14342fa801d10a2 0x24fc4ce87330d2a 0x760a2897d0006 0x227c6238c231d55) (w 0x267435080d90786 0x25f4001893f14c6 0x7600e8995028a 0xd640a2c3c101b1)) (q (w 0x42c12c837311b6 0x236a0e3c01d10fa 0x2a3c44f853187ae 0x71c68f88191956) (w 0x71e00e887d14aa 0xdc41bc810b1a3d 0x7600e887d038e 0x2fba0e3c13b18f9))) (q (q (w 0x20dc42f82d502fe 0x39e47a2811a85ab 0x7dc0d68bef1a46 0x227c16f80811566) (w 0x17d61e988da8237 0x1cce20c8c7f034d 0x20ea4a8c2670bcd 0xc1c1d84a1d86be)) (q (w 0xc1e1af883b0d62 0x26e21d8c3c11251 0x38646f6841905fe 0x24fc1ac83f11552) (w 0xf5c5648929113e 0x17d447b88db0782 0xd3460242ff933a 0x28ae2fe8b1c9373))))) (q (q (q (q (w 0x1a221d8c3590761 0x2ebc49f4aa99436 0x236c1e08ac91252 0x78256ac531113e) (w 0x3a9439d8123039e 0x12cc3d0879f19f2 0x32ba0e7cb290162 0x56c04580910246)) (q (w 0x37464f81cf1876 0x214462983771222 0x1b7440289e1040a 0x1ce45948807139a) (w 0x1e643298d6d1022 0x1adc3138bb5101a 0x27e44be8f0f0642 0x254c4b788db1336))) (q (q (w 0x23dc00e835b113e 0x24617f887d0bea 0x73e31f86210fd1 0x25f40018cdd127d) (w 0x26744888e290516 0x22fc04886790cfa 0x266c298889f15aa 0x21f42fa88f7003a)) (q (w 0x246232899905fe 0x24a449f8ded1339 0x24410883c11592 0x17d447b835b11b6) (w 0x3745bc8b1e8123 0x254c62983771222 0x1cd4114821f12de 0x204439c82a505f6)))) (q (q (q (w 0xc84313865300b6 0x20343cc8d6d0962 0x1adc17f887d162a 0x17d447b801d1336) (w 0x23dc1ad820511b6 0x378c4ca41e18bea 0x25f41bc8b5901ba 0x201c4e68a6913f2)) (q (w 0x3a04298889f162a 0x2444b181e1117e 0xbfc43e801506b6 0x266435b88db0c4e) (w 0x17d447b801d1336 0x17d41bb88f68123 0x23dc46d8d230762 0x236c1eb80910bea))) (q (q (w 0x198c695868683c3 0x2f3c4ca82118cb6 0x266c4ce83f11096 0x73a1d8c21f003a) (w 0x1ce4534808f0366 0x1fd440888070ca6 0xc8413287890d1e 0x3c3c10f896f12a6)) (q (w 0x1adc0f082ff10fa 0x266c4cc88db0c4e 0x73e2fa88f7003a 0x244402a8cf9078d) (w 0x3241538d211ada 0x1ce440b87991946 0x2044403880d179e 0x73c3478735132a)))))))) (q (q (q (q (q (q (q (w 0xec45d788bf0642 0xf5c494889f1a46 0x3c3c001893f0782 0xbfc43e895310a2) (w 0x266435b88db0c4e 0x17d447b801d1336 0x73e0f0821f0122 0x184c52281af0291)) (q (w 0x3244ef818117f6 0x2440e7897d1e9e 0x33dc594873512c6 0xa7c139826f04ce) (w 0x204439c82a700aa 0x1adc488867d0d12 0x744cd81e1043e 0x266419085f511ee))) (q (q (w 0x22fc17f887d11b6 0x10f457d84b28123 0x2f5449443b18936 0x26545e780c90122) (w 0x15460b83b11bfa 0x2ca414f82a71ada 0x278439c8a690f32 0x20144088807101a)) (q (w 0x38a4488867d0d12 0x73c4be896f12a6 0x87c46d83210e6a 0xbfc43e88bf03c2) (w 0x23dc00e899b0d6e 0xf5c44f89990bea 0x114446d409191b6 0x3a041ae81cf12fa)))) (q (q (q (w 0x17d447b81e10122 0x73e1458cdc8123 0x33e415280550d9d 0x3d541dc892883c3) (w 0xc4be83c911ee 0x93461042ff9a2a 0x38ca17fc09105fe 0x1b459943c786c6)) (q (w 0x114609b8aae887b 0x308417f8ed110f9 0xd7c2008ae085ff 0x160c19281a68937) (w 0x320440c81810ad6 0x2672192c0911566 0x379a298c0810a4a 0xb8a2c1ca97033e))) (q (q (w 0x348c2c184190a62 0xcd41268e2b031e 0x14c604882ff127e 0x108a2c1c3bf11ed) (w 0x24419a8309152e 0x160a184c2ff127e 0x24fc57683090a62 0x6046c9430985fe)) (q (w 0x17d62b58ce08a63 0x6040cc8da71031 0x2445598a9714ee 0xcd418489290846) (w 0x66604882ff127e 0x2672184c3d5113d 0x106a309c41b07e2 0xcd4309478987e2))))) (q (q (q (q (w 0xbfe17f893f0122 0x227c17f83c31251 0xf0c44f41998332 0xcdc19780a485ff) (w 0x7f43a7841a8c27 0xe9a0fec93f0846 0x236e048808105be 0x24fc0488c8503f9)) (q (w 0x156c38a81ac83fb 0x227c69186ab152e 0x1a3c40383c3102e 0xa3430f81fd1802) (w 0x33646a883e9132a 0x25f41ab83f7039e 0x744cd86b70d3a 0x2441dc893f1332))) (q (q (w 0x38c26b8d40839f 0x156c00281d50d8a 0x187c1c48cbb0d56 0x1a7435b8d210736) (w 0x16845318d2283fb 0x26541e1809105a2 0x214443e8c0103fa 0x20144f0896f12a6)) (q (w 0x205c53488110dba 0x244433e8689100e 0x25f40cc88bf039e 0x266400e899b0d6e) (w 0x32465d89c883fb 0x185c40c861f0712 0x386410f8247195a 0xf0c44f81fd1d7a)))) (q (q (q (w 0x201c53488171a42 0x73c488867d0d12 0xb444b7895310a2 0x1adc34e897d0122) (w 0x22fc4cc801d1336 0x18dc37b41cf8332 0x197c3fe8bcd073a 0x242465d80870b66)) (q (w 0x16b430f85970712 0x19e44b7895310a2 0x3484534880513c6 0x22fc40e8807102e) (w 0x266435b897d0332 0x309c0be40878d3a 0x17543fe863709a2 0xe1c6ed812316e6))) (q (q (w 0xd346af8b3903aa 0x21f4600800504e6 0x214468d8e191222 0x278433c839b12de) (w 0x204436e880513c6 0xf0c44f869d1a42 0x22fc40e8807102e 0x26544cc86b70332)) (q (w 0x744cd8087195a 0x25f42ad809105a2 0x22fc02a817c83fb 0x2d84152417d8332) (w 0x357c59c861902fa 0x244443e86ab04e6 0x32b468d8e1903fa 0xf0c44f8087132a)))))) (q (q (q (q (q (w 0x278439c88171a42 0x20744028811100e 0x266c35b81cf0cf2 0x25bc4a98851003a) (w 0x66445f809105a2 0x160c34e899912fa 0xfb420d4087933a 0x2fdc0f38a9710be)) (q (w 0x20c64088da82fb 0x2e1a0e7c09105d6 0x244043892905b6 0xb4e169883683fb) (w 0xb4c04182e70199 0x20640fe80910066 0x2441f889811096 0x3360438929133a))) (q (q (w 0x79c54b885f17a5 0xb4e41b82e283fb 0xb4c0fe82d717d9 0x212c40c8083019a) (w 0x2444ce83f11302 0x262216bc0871252 0x2ddc4118745183a 0x258430f822f169e)) (q (w 0x172443e899b132a 0x37473c8035023a 0x68c47b86730686 0x24440bf847d14ca) (w 0xa4c052831305aa 0xb1c16b817b039e 0x20c06681fd05a6 0x66445f884b1032)))) (q (q (q (w 0x2604206899912fa 0x24a44ce809107e2 0xf5447b40cd810e 0x11f2066c0cd113e) (w 0x26741f880cd1ed2 0x2722066c0871252 0x205c65d838915fe 0x24fa0bdc61f14d2)) (q (w 0x30820e7c0cd079e 0x227c5598e791c5e 0x2440438929039e 0x33449f800310fa) (w 0x20c75f429392fa 0x258c0bd80c91032 0x87c21684330872 0x1aac33185b50b66))) (q (q (w 0x254c4288a69102e 0x36640cc88bf12de 0x21c4948ab31cf2 0x24fc001887d0122) (w 0x266430f897d019a 0x18d46cd891082f7 0x1fcc40386531b96 0xa4c4ca861f02f6)) (q (w 0x21c49481cf113e 0x24fc7018d99133a 0x5ee06681991332 0xea41e4835911ed) (w 0x20c0f280a5058e 0x2ea4318884b1032 0x158444f8ab31cf2 0x2674048817b0ab6))))) (q (q (q (q (w 0xc43e80871252 0x21e4be80cd127e 0x21c4cd801d1841 0xc92043c0cd127e) (w 0x33604380910bea 0x24a47aa82590649 0xf3c44f81150772 0x21c04883c911ee)) (q (w 0x73e5638c5482f7 0x20c12e81fd0199 0x2445598f45064a 0x15ac04340cd810e) (w 0xc920f2c3d5113e 0x21c5598f450656 0x2e241d4425d8122 0x2a5c17382b1058e))) (q (q (w 0xa4e16a8ce103ce 0x206446d81fd0a61 0x46c1498c8104c6 0x3d1406681e505aa) (w 0xefc44f89291566 0x664048836907aa 0x3360bd893f010e 0x1a3c08dca6f1bf9)) (q (w 0x13c4286842d03cb 0x40c10f8cad1442 0x3400a880b098a 0x266c043809105a2) (w 0x7f606688f7003a 0x20641648d5d1339 0x24fc06688f70122 0x237a0bdc1fd02f6)))) (q (q (q (w 0x29a416c41fd822e 0x2ed440d88070d56 0x32b433e8def0c3e 0x328c5ca8911043e) (w 0x156c00e899b05a2 0x33447b81fd02f6 0x211a131c091010e 0x5ec1318f4f0592)) (q (w 0x23dc043809103fa 0x45417f417b819a 0x24a406688f7010e 0x156c601426382f6) (w 0x19cc2248b890b92 0x23dc13183788527 0x2b4c35542b1819a 0x206430f842d098a))) (q (q (w 0x87c12c8cad1bfa 0x201c53488170562 0x2a44488867d176a 0x24a434e82631946) (w 0x23dc00e899b02f6 0x21c04882d1019a 0x266c00e8582819b 0x30220bdc0cd0d6e)) (q (w 0x2d7455083f7060e 0x22fc00e88f70122 0x266c2a0887d0332 0x36644ce80870d6e) (w 0x2f443844263819a 0x276423082630a4e 0x33404386b71336 0x33435b899b0096))))))) (q (q (q (q (w 0x5ec12e89288563 0x4ac50180eb113e 0x7447b82b1132a 0x66445f896300b6) (w 0x21f441f8f3d1312 0x21c35b899b0a82 0x2a84184417b819a 0x2440bd891104bb)) (q (w 0x1adc4cd801d11ee 0x28cc0668d99133a 0x33404386b71336 0x24a424d891082f7) (w 0x278c39c83bf194e 0x5ec69d87cd0fae 0x22fc1588995045e 0x7447b899d0332))) (q (q (w 0x5ee06686b71336 0x7447b825d0121 0x36644ce86b71336 0xefc5bf4091819a) (w 0x33d45bc8159036a 0x32ec1378329086e 0x27447138c3d18d6 0x1d244f0870b0dae)) (q (w 0x8bc5bb87450e96 0x25bc4a988510c3e 0xd140bd80dd03da 0x7447b80911222) (w 0x66445f896300b6 0x1adc4cd854110fa 0x26520acc0cd010e 0x21c41f81590096)))) (q (q (w 0x56606686b71336 0x98c29384c11a0d 0x1adc4cd854108c2 0x2440bd80cd010e) (w 0x274c4ca425d82b2 0x24440ac825d13b2 0x23dc0bd80dd0122 0x33435b899b003a)) (q (w 0x26640438199117e 0x2acc2618bb2803b 0x129c25585d2810f 0x742e689788123) (w 0x19b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,5704785945),(2,544757697216916351233681203241),(3,105563317297176),(4,14942159955973048942596),(5,783721453522387008),(8,13872496543863264682057),(9,10872832132),(11,65289927305006456155340946),(14,224),(19,12483526721),(20,972865490711134341),(24,125357748953229),(29,1693419988264353857),(30,24483551959483569500528649),(34,8191322759759008440518),(35,125358553538644),(36,886463599936526388546416984099),(37,16711983206),(40,98967590502465),(44,10920981438528873611281),(46,6653284008937552151285808593305604),(47,9740205143287027277828),(48,65139108669730006770340270708363567123),(49,7969952794534355280005),(50,69218235057809073017856133),(53,8449545644995675234437),(58,941344691298836612),(59,70125076996477583451422852),(60,900812294115631236),(61,54710239747192787537592348),(62,963870936511217766),(67,8117540287062253871261),(68,815240603533221972),(71,1333126515751460900),(72,1612353544697692239),(75,14942214005766452543494),(76,1693419988264329241),(79,7969961814379738693785),(80,299617156803692288304012959785),(82,11678236816),(85,28319894873788744829501001505161031357174101622788),(102,843855),(103,130869245464505973024653331),(107,117658147291287),(108,16711630906),(109,126039261028027365535162388),(112,11363649242107258019859),(119,11363649242107861999621),(141,1697919188704198692),(142,995362043807137845),(144,12544182333623511719955),(146,1062975417483559014),(148,1764762774112797123438590556241924),(152,6288235307460345269194200354848786),(153,14290783158438320202267231978667524112),(154,564552647812523042094487593096),(156,7969961824273598406758),(159,118209782268051),(160,968378385771675807),(161,1693419988264345673),(162,16711630893),(163,963870386017198226),(164,963870386419859607),(165,963870386419851410),(169,65975060070425),(170,1144013822027341973),(171,959366237505552424),(180,65591347013090629934850150),(190,106115422855325),(195,1121482073484525593),(196,1693423836756377655),(197,102815210102916),(205,53199119357135653729468469),(206,71333006696414731956347029),(208,193137990638882247014594248710),(216,8707894651363544965293),(217,1603340297994346537),(220,15168086163),(227,534850550014530033901852893328),(228,12081004603),(231,1076482919240261735),(236,15496341452603293270064),(239,136899667329052),(240,27038650109528130964339030010043689351921092673542),(242,38690090848696260438294564),(245,106115422855321),(246,974901),(254,959369537115234437),(262,119686534117683002794442758),(264,38690164671705201458741284),(266,959372284820365376),(268,140200686084268),(269,125359560679527),(275,1117020814115668071),(281,279804977465557526443383431188),(283,881451998062016935090862178309),(285,8560068465856641007774),(286,148380725830664690675023189486668743753732),(288,206716776947765),(289,815242252061605928),(297,12544330956260780974100),(306,127244165425920274380202025),(308,140202229817542),(312,108203214796074094030086185),(315,140202229817494),(316,10847144907794660253730),(317,10847144912193109418018),(319,92919941062758),(321,96218610196582),(322,100616656707686),(324,96218475946086),(325,100616522457190),(326,100617059360870),(327,70126036357782601903415398),(328,783718705347706983),(329,7707882690307532032794962535907450),(332,10847144907794593128457),(333,16643981377),(348,1044930232648343685),(349,12544200349122673451028),(350,1116992225403764856),(351,100617461989524),(352,99516809453715),(357,11544125607),(367,106115691405456),(378,774712049002676249),(384,869299193566781591),(385,106113610735753),(389,1148539963320975535),(395,98966516015156),(397,96718788444595699333849120),(413,140200686002345),(414,797232803100295327),(416,37554585544326720830197337870600110220),(421,940937193274409174616026816532),(425,84628054184642345204613125),(426,140202833797183),(448,1396149973036613654),(450,11437841578103627202582),(452,13134590742770135408645),(455,136353871806584),(463,462800802524099548774066176767828215111686),(465,1603336999258398788),(467,104466155454621),(472,3099417835540070924292),(478,66498004349191171386900533),(483,100616455266451),(485,11437373174605591011353),(497,10330573032681254363144),(500,104465887043750),(503,131403519107230),(511,12819243169),(520,108203325431499792375685158),(522,139648782508177),(523,36574359871307429945311252),(535,1693423836756500568),(542,9408663734191557648521),(543,11953940561512800755716),(544,11953940565911115702276),(547,9187541524126987747474),(551,170428463505415),(552,1148520721598849171),(555,179226167279687),(556,179227241021511),(557,13577744960948678271017),(558,118210990497894),(559,14362935495),(560,13423403111),(561,14362927207),(576,140200686084256),(580,1022574139561828382412160417814),(587,1603340848153272388),(588,1824016128436437058),(589,140200283398247),(601,1513254010118275088),(613,122060555853971),(617,1049464621353066677),(626,8154420255612885737608),(628,869297544702042265),(640,9408960992109137420469),(643,7010587004609315938448),(644,140203706032315),(658,140200686117008),(660,990910129816936596),(666,1148536666665402518),(670,12544182333623511523353),(672,16711852185),(676,8449581680390569140357),(677,1117020815994978407),(679,94566658023468),(690,69217681669002059599462444),(695,3383611),(697,23488880670),(704,1148536115432898704),(720,125906229297196),(721,14905446649199623692322),(722,15369789542),(724,15235047526),(725,104465886912675),(736,8707908163813708046537),(738,8707894634869326946406),(741,6896603643066257528706991261392916),(744,1117020815994716263),(749,4722911470107442716742),(750,1148518522240098457),(751,131407277514854),(752,8449433037409784873062),(753,1071984269831225446),(754,1071984269830963302),(755,1044959371652808806),(756,1071984267951915110),(757,1071980969417031782),(758,136904835899494),(759,128108474212454),(760,128108473950310),(761,136904835670118),(763,128106594902118),(767,12550840357),(768,1049464070926041191),(769,140203772993638),(770,136904567357542),(771,7969961829224621981798),(775,16040444007),(776,881516070650809633275095195716),(777,97318390276254),(779,1603343596932341796),(782,84628054184646193965113349),(784,973128469445673669022462787620),(790,881516070650809633275095195721),(792,140200551866512),(796,217903139613466025860607934472),(798,963858841145106578),(799,1648378493627318318),(800,1031441426146426982),(801,69218973125754597682880614),(802,279805582444985181619504750612),(803,732894659507017369365910986788),(816,109413689352324),(823,2474746156628341608171440798244886),(840,17047691288),(843,15168430258),(844,136904567357609),(848,140200686084277),(863,14351864145614343290884),(864,12550840484),(865,14499438098204019703812),(867,4722911477804829474904),(868,14647012050793696116740),(869,3456776133339972999802994985281808532812906500),(870,1806001729926955074),(871,14610172612439680614406),(872,15089733908562725355524),(873,7969898756287098986644),(874,36573732682008922880770068),(875,3481897),(876,824258248953725061),(877,3514709),(878,3547417),(881,3252489),(882,2760969),(883,824258248483946628),(884,126033542186047456325828627),(885,14462598659850004201478),(886,1603336999258136617),(887,121198982731834944844447750),(888,126034132481866612198375459),(889,15089787958356128956422),(890,14647192232167689969698),(892,105565599039533),(894,3252503),(896,3350807),(897,12886425772),(898,140200551833744),(899,11437445232199628939305),(902,8449410519962276364451),(903,2028404384168011847711556643110916),(905,65289041676625739242455173),(907,4464503913093844484121),(909,15385134061506068627506),(910,3481929),(912,9408857408767146664038),(913,1338767792904755849467804898082820),(914,3186983),(916,3252519),(917,7416352317238737576038),(918,1328622920084013102),(921,544751954966968740872713379988),(922,38690090668523135130959897),(924,3547433),(925,14499438109751106387972),(927,7933059328928937877606),(929,115460667629670),(931,36574359961388218787110948),(934,140203706007647),(935,106115691372688),(938,13909376516813083951142),(939,3547447),(940,779215655408902277),(941,100617462005910),(942,6752287546632903573640),(943,68916889258322026468884680),(944,3350845),(945,106113610014769),(948,193137991266184144307630505990),(950,89070240825411),(951,8412580083309285474341),(952,815240603533222000),(953,3547457),(954,6308044813994540255788253755678740),(955,207996898847158477818741964804),(956,89464311009554755215458329),(957,3252549),(960,3252551),(963,267425577478545607964517515332),(964,140200686084272),(965,3481959),(966,3514697),(967,108210298332287599078989865),(968,1751958534398509122),(969,8191327264457341984921),(970,140202632265839),(971,32039965692530637859733532),(972,3481969),(973,1837526927318548546),(977,3800421132487614578713),(980,864796144097034298),(982,841869352860943665953132683284),(984,3383639),(987,267426182052135883570458206230),(989,100066363891861),(990,1769972932907991106),(992,12618536781614682906703),(993,65289890285392777876488328),(994,27381194782),(995,299617156065759462315256070169),(996,89070240825423),(997,7121285486199130292377),(999,1031423832416952468),(1000,3449189),(1001,4722911477805097984036),(1004,30528623955069714821357593),(1006,774708206148550700),(1008,756693807639068712),(1009,139648849559684),(1010,1026909785281298532),(1011,122105640140007374858846224),(1014,729668911339962396),(1015,106115422937238),(1016,1031424932129742981),(1019,495233748600561796288919838868),(1020,963859390498111574),(1022,15237560108916392214578),(1023,954852191243370580),(1024,810737003167514676),(1025,864780198695960640),(1028,990894733097410708),(1029,959369537115160723),(1033,1116981777828708472),(1034,729666712316706840),(1035,3416445),(1038,206716776947815),(1039,89070240825456),(1043,7822243745500931227794),(1045,12617996332616766644249),(1047,1062975419631042662),(1049,16711491686),(1053,1148520721599053990),(1056,140200685985894),(1057,842268249416818790),(1059,121508585619588),(1060,102816485318825),(1062,64681442446477639754694672),(1063,69218382631766610765037670),(1065,115461271609446),(1067,8191327264457543041126),(1068,8781668110260619231334),(1070,12550824068),(1071,106114751766686),(1073,139654620700775),(1088,732937276724955180582960439304),(1100,10920981453922304860198),(1105,31240946853662787729694968644781354263002304528388),(1120,732897077616816405978017988625),(1149,7416487432919978786868),(1159,842273747377504358),(1161,99135348699158055144202310),(1162,17114341559),(1174,126038670732225802922532884),(1176,12483231802),(1185,905319193217540233),(1191,12544740816812287483957),(1192,1044959371652284455),(1194,68912682878179236649353232),(1209,1612414575914721359),(1216,104466155413667),(1222,136353804116071),(1227,574473397349129672136638931046),(1234,212947450041573385342862540804),(1235,999920077851025565),(1236,6752323570481449033864),(1240,8449599696438547857609),(1241,846844682090604492249562013718),(1242,13208377720165357772847),(1243,102816485228697),(1244,15237542083521692524599),(1245,959382731254734996),(1246,8560320691077555593380),(1247,10939662389),(1248,3416373),(1249,4722911448664683872276),(1250,17114194087),(1251,17046708345),(1252,262466865186185459019685085188),(1253,99517749035029),(1254,3416405),(1255,1071982616738316390),(1256,3481957),(1258,1031445275377049801),(1259,1582191373794258791636246970105860),(1261,36574175403855696391118880),(1262,1693419988264230937),(1263,1026915284316102803),(1264,3383607),(1265,3383655),(1266,32644797613785567904186404),(1267,139652205051969),(1268,3088695),(1269,963875881360351296),(1270,102266661511220),(1271,106114550341785),(1272,3763523139640452431888),(1273,12483723329),(1274,1711489363026591852),(1275,108210298332287598609088534),(1277,574473397570472579473670979748),(1278,70126147164364328548991108),(1279,990910679572750483),(1280,8449581680388623073428),(1282,999917878962200774),(1283,3547445),(1284,963880281621602393),(1285,108203214782563297027088425),(1286,15168348338),(1287,117110136389781),(1288,125906229436562),(1289,8191345276105998401687),(1290,197370458325080),(1291,100616253915238),(1292,124259109585043),(1293,3449209),(1294,140200283398310),(1295,57430876338236701049978920),(1297,14295670931),(1298,972895731307823254),(1299,616563358389612630462206115942),(1300,529893651848868175432467521639),(1301,8449626709787021705349),(1302,1031448572636528804),(1303,262466865186185465617560240134),(1304,2393542227302386202213211216969736),(1306,125908175700131),(1307,1031424932129874068),(1308,1044961020786139300),(1309,616563358463453651052084396134),(1310,7010605021756537356391),(1311,8449514108801221181593),(1312,963853891261898837),(1313,837758600931737658),(1315,106115154419872),(1316,13872528070710259277909),(1317,8412530542063915925548),(1318,4722911469007931088964),(1319,815249400700018821),(1320,797230050293841964),(1321,7121258459103539544200),(1322,12147957907),(1323,125906229469332),(1324,12544330953511867547668),(1325,68010047216041584393093256),(1326,574473094970082794893888233608),(1327,120960776315028),(1328,140202632290491),(1329,15369412771),(1331,12148088995),(1332,3416421),(1333,3023205),(1334,106114751733918),(1335,3088741),(1336,100616656674966),(1337,824256599149428880),(1338,846786653651262990050518294553),(1340,1148524020133904487),(1341,1387138925356941332),(1342,1697886199932551188),(1343,8560320698775009566884),(1344,972894630654935187),(1345,8449433037409314996326),(1346,810718859547385908),(1347,136903694819430),(1348,140200014782623),(1349,69218973125754596474650726),(1350,9150400301163202388088),(1351,12148121763),(1352,99517413482644),(1353,8560320675132556468360),(1354,140200685969568),(1355,106114550341789),(1356,13208400243661657137222),(1357,7010586999660775391376),(1358,990910679572963476),(1359,76774722591347080636080247),(1361,8449581680388623147161),(1362,102266662387777),(1363,94568469405740),(1364,231455788572790),(1365,83571541745688),(1366,900812295524974729),(1367,140200283398294),(1368,64382199792004273633722392),(1369,102815948365981),(1370,60453338393663073563123860),(1371,614070551762994123787824332920),(1372,98967321321512),(1373,140202833797310),(1374,13208400242012121243686),(1375,869295345007599773),(1376,2152268300684764564954369839312094971302191112),(1377,12081004609),(1378,10805829785),(1379,16040419431),(1381,8338919231996424790197),(1382,102816619552941),(1383,1396149973036736550),(1384,16711753897),(1387,16711983273),(1388,1031433178601300070),(1389,6420228132309881241733),(1390,12618536781614682906631),(1391,103367511432038939215175702),(1392,1148522371134931047),(1393,1148548759615398066),(1394,65289890402512759688601736),(1395,8560248627436069265541),(1396,1603340847884836900),(1397,1396149973036736534),(1398,106115624149149),(1399,206718655995932),(1400,140202632290487),(1401,85770565001244),(1402,972894623742074901),(1403,4203851097823481878875399682963338270123171846),(1404,122060287959238),(1406,8560320698775009304709),(1407,1711438234326442076),(1408,855784546461098086),(1409,120960574849172),(1410,8375812720143709413478),(1411,139654621216887),(1412,10920936392636995239944),(1413,10920936392637465042980),(1414,255042247670868609510366560278),(1415,1144031956787470359),(1416,11437445230550093021225),(1417,529893348694783285178199670809),(1418,1693423836756254745),(1419,968374537145335961),(1420,47152018017013026699575312),(1421,31133566489239492302782484),(1422,8560320698774203957381),(1423,38690090668519285766406164),(1424,38690090736068332374638612),(1425,12483649703),(1426,108203214751035348977377321),(1427,1031445275444158665),(1429,104465886945443),(1430,1693419987257696329),(1431,126033911292098154030465044),(1432,13540234422471194910724),(1433,9408663734191557648528),(1434,16711950489),(1435,84628054328766330044620820),(1436,11437512782895235981337),(1437,136902083813440),(1438,124826092412243085223149587),(1439,16711868569),(1440,968378385771675801),(1441,12544240881519320178708),(1442,7969961814379872854164),(1443,13134590743870720876589),(1444,13134568224771998818340),(1445,7969961814379738636420),(1446,13134568225872584286281),(1447,32644797613767974040444964),(1448,3992296213108250974287000304716656995897491476),(1449,139646634762305),(1450,1783483731790102594),(1451,139650191532151),(1453,544986138285875220),(1455,170982179258456),(1456,2292174752077824943373306961313798),(1458,117110136520857),(1459,869299193499730077),(1460,8377266552301981898016730900783129),(1461,11437373172956055093273),(1462,1333157302144147464),(1463,1148518520897798246),(1464,841892317396766186440424194068),(1466,1031448570488528965),(1467,11363649243207575085076),(1468,1582191373794443236556237485244420),(1469,106114684526745),(1470,12544339963460102823956),(1471,279798025256529416402686427142),(1472,8412471988114417819676),(1473,1044950023857815697),(1474,16711950549),(1476,990909029164671124),(1477,7969952814327443783828),(1478,5903665253400882323589),(1479,990910129817329812),(1480,11437512780696078565398),(1481,10920927384338698674184),(1482,102816485245076),(1483,17047224373),(1484,125906632220845),(1485,106115624181929),(1486,118761685827734),(1487,19608161693956804907843306213528379462),(1488,140200685994141),(1489,84628054247692739853574152),(1490,84628054391824420939399176),(1491,1693423836756377687),(1493,8117409653533988520083),(1494,8449577176788995702937),(1495,106115422822557),(1496,8117540287063797440674),(1498,206716307161201),(1499,15301713965),(1500,103367511405016791560798230),(1501,103370499912665271219429398),(1502,12544339963460102824004),(1503,931038508663463146525653925924),(1504,62870636635070971071570060),(1505,113945612326644796839477270),(1506,125355600748584),(1507,7933005275836261277832),(1508,102762089264516543759458309),(1509,869297544701993111),(1512,121510532145350),(1514,3456776132010745013923110694575492904293367812),(1515,12544330953511867228180),(1516,108312969625746),(1517,7859150744447635071034),(1518,13171304057792448725017),(1519,9371698170855431282807),(1520,14647012061241271173124),(1521,1400689860977541208),(1522,1144024266716422233),(1523,64683508779089959310008409),(1524,52843100537901394448051405783782596631),(1525,963870386016935960),(1526,1148524020402356384),(1528,6383294111765882896529),(1529,117659958976631),(1530,869299193298362528),(1531,106115422855328),(1532,13577380161132188278793),(1534,11437445230550093045801),(1535,7859128216003466666008),(1539,117659959255191),(1540,12483526709),(1541,1148541614467588283),(1542,10920927381589718278152),(1543,106115154387104),(1544,10920720214357323309064),(1545,111225898279994890608025641),(1546,10920981420936486068232),(1547,1582191373794258791633498526580740),(1548,17114316895),(1549,846844688030451579284428832793),(1551,102266662256699),(1553,12147990675),(1556,117660227125301),(1557,815240603264786544),(1558,107598567364772951415431209),(1559,136904768757973),(1560,9408708765239223386156),(1561,12544200349672429494291),(1562,1148522370127544364),(1563,846828062902737954519361355801),(1564,10920657160113913798661),(1565,3122224120148755144278218918196238449356472324),(1566,10920801280799883427865),(1567,234989918842981036822025427380446757787547169712209938),(1568,292182262422707962826025648148),(1569,13208400238163696074790),(1570,13208332683067693391913),(1572,12101960377063193518148),(1573,7379400247656378327068),(1574,1693455720378802234),(1575,106114214789265),(1576,111230584099777781473050672),(1577,12282405028),(1579,106114214764689),(1580,2393542236975084175330592359088136),(1581,118209580097588),(1582,963857191877664917),(1583,7896030720147173081237),(1584,1072111389055504385188481409032),(1585,13134568224772871004201),(1586,10330573032681254363156),(1587,125906565013549),(1588,824254399589310608),(1589,13134568224770857803817),(1590,8782501254870698537471383854850056),(1591,1261056275853246471),(1592,855784546461073431),(1593,1693419988264345625),(1594,7416415369282788204646),(1596,105564995911839),(1597,7822230220408129495172),(1601,140200686051488),(1604,111225898279995991528964141),(1605,11990680904179520684036),(1606,140202632290448),(1607,9408807857626910466201),(1608,15237830327094399754299),(1609,881451998062016933990746488868),(1610,1333162799232499748),(1611,13134568225872584024105),(1612,12544182333624451440660),(1613,9371972928921044164761),(1614,1603343596529664068),(1616,1657395039200469040),(1617,12282405012),(1618,7261870228035007897929715076751401),(1620,10920801276951391404057),(1624,1693419988264558657),(1625,1333091880732508165),(1626,3122224120148755144278218659919299570659557380),(1627,972864940955304072),(1628,990910679707459780),(1629,1603340847750127651),(1630,2393596711172995706962154353115204),(1631,864785694038827049),(1632,17114710079),(1633,819754096349077556),(1634,106115087179830),(1635,6937054556978723549230385932722258),(1636,106115624075313),(1637,12618117933655130808342),(1638,38690090763120720625704982),(1639,84628054184644544429195281),(1640,10920675176161690656776),(1641,103367511432038939215175750),(1642,1513254009849815056),(1643,226507986247768),(1644,1148524020133937302),(1645,8412553066102185599013),(1646,1148524020133961894),(1647,38690090722557533895204883),(1649,100617462063273),(1650,1333091880732483592),(1651,10920927381589449711621),(1652,12147916837),(1653,1062975419295498403),(1654,1603336998922854436),(1656,140200484675759),(1657,108203214782563296289038374),(1658,421969742677092898114105378711087295365124),(1659,10920720216006859235363),(1661,1693419987928621111),(1662,15168364722),(1663,1148541614467260566),(1664,12544673261168609632338),(1665,3791507817615213391808791284992709226062315536),(1666,267425576998862690459324809241),(1667,65289927305006456155340949),(1668,16711983305),(1669,92916786143257),(1670,841868446055898496036552482836),(1671,99517748903973),(1672,1657395039200706639),(1673,1603389776487817252),(1676,89462023455653181838778389),(1677,1031424932128849948),(1678,111225898279994888460443665),(1680,14020102023849355944013),(1682,982954919705794484847643869190),(1683,954873080286224409),(1684,10920927384338698674214),(1685,1697916439925375012),(1686,3726625148993387438105),(1687,1711438234393534556),(1688,9371423412789482602512),(1690,84628054220671142089334792),(1691,114861087521690385507909700),(1692,118780098020886115820675078),(1693,13134590743870720876585),(1694,117110136406149),(1695,103366957998189880329822233),(1696,59152694528940343391078687834539868164),(1697,84628054247696038992486420),(1698,11437445230550361497641),(1699,12886425653),(1700,99517815881786),(1701,84628054184644544429211665),(1702,8449581680390569533588),(1703,36574359871287086228488228),(1704,125906229543085),(1705,968391031162069145),(1706,30529029751918534737313796),(1707,4464598510128710705188),(1708,881516070650809631075870474260),(1709,17047175324),(1710,1148524020402397354),(1711,11437512782895236112425),(1712,26307452958),(1713,104466155479194),(1714,7859177755599434850368),(1715,1044928033423917201),(1716,10920981423135710715909),(1717,1531271707766267929),(1718,13577380161130309460009),(1723,864791745782644800),(1725,99517144998021),(1726,8449410519962142138407),(1727,1144013822497169554),(1728,1031434827398979717),(1730,1148518522240229545),(1731,77076917049169904617586839),(1732,105563585773627),(1734,564565947767651419570452988041),(1735,17114579007),(1736,9150314730021503279224),(1738,6899897528018926927900),(1741,140203705983159),(1742,105563317248024),(1743,125904282460184),(1744,100617260679327),(1749,999917878962077875),(1750,13577871061738245177424),(1751,14020102023849356075100),(1752,106115422937254),(1753,102762421305909871135760404),(1755,1116993324915392632),(1756,106115422937258),(1757,139650124816541),(1759,3800421132487614603289),(1761,815249400431583365),(1765,206716776947767),(1766,16644055105),(1767,999920077649698973),(1769,9150616477794412150904),(1770,113945612353666944493731862),(1771,119988322805682997972582406),(1772,206716307161153),(1773,84628054382809525573066757),(1774,126035239547747304305500180),(1776,1031423832416870548),(1777,881516071130456509336536031252),(1778,8449599694786998206597),(1783,1896081971160588324),(1784,113945981351601012558438420),(1785,38690090826173314499256340),(1786,12544200349672429264915),(1787,126034243333491479996997637),(1788,762607638190789223736091680788),(1789,12550840468),(1790,1603343596529418276),(1791,959366238043398301),(1794,810740296265924657),(1795,136354743648365),(1796,105565330522165),(1797,207998410152006948694886785030),(1798,1643063366544856558554850835611652),(1799,1396170314471628838),(1801,8154415749261861322805),(1802,126036014401079189015560277),(1804,99516809453721),(1805,11806641357087226445872),(1806,126941933934986170800283693),(1808,11437512780695071825939),(1810,93696104699460626340290579),(1812,117110270763165),(1814,11437445230550092947478),(1815,1031427131153162388),(1818,139650124816537),(1822,869299193499590809),(1823,10330901809197545078792),(1825,846786653983331405525146026057),(1826,477897147441575258203233976373),(1827,864790645600100416),(1829,111225898279995987971940361),(1830,125906363785385),(1833,963869286773473345),(1835,116561655931021),(1836,124258908332215),(1839,990910679573217413),(1840,7084364968756828586048),(1841,105563585683484),(1842,12886179893),(1843,140200283398301),(1844,12886310965),(1846,8117540287063193231493),(1847,17114521790),(1848,87971467526284),(1849,17047060533),(1851,963875885588340800),(1853,2048741273108432201362531124674568),(1858,1148536666665427142),(1859,6752301060730723270792),(1864,7969817696441138856084),(1865,7969961814379671527572),(1866,1603338098971090985),(1867,267426182052122370021991555097),(1868,1144051210186719272),(1870,136352327729205),(1871,7969817698090406273160),(1872,3088713),(1873,13909241388481083113480),(1874,4382518401253944540209882745913572929877098500),(1875,8412616112100734443564),(1876,13134536697925339521029),(1878,102762089264516544363896909),(1879,6896318882398371636432019523182612),(1880,6004246896784072951436411433779209),(1881,9150616484391481917560),(1882,13208364209366676987945),(1884,102265924034625),(1885,15168135315),(1886,99517413400709),(1888,10256772556582583205911),(1892,815246651652546713),(1893,12148047893),(1895,99516809420947),(1897,7951551351285401217082552576704534),(1898,102816485113893),(1899,1144013822027309205),(1900,125906229297285),(1901,125906229338245),(1902,1144040211581444242),(1903,99517144924204),(1904,66497819940298878983766128),(1905,815244452360765552),(1907,102265856204840),(1913,13134590743870721138761),(1914,12147007509),(1915,12618036868861838139465),(1916,1612353545167495235),(1917,1031423831544316016),(1918,13872528070710259261513),(1919,9150400309959899422840),(1920,9150400309960637620344),(1921,124257364754602),(1922,111225898279995991529103405),(1925,10920801280799883444249),(1928,195720318328899),(1929,6899897530218219479152),(1933,10469900353),(1934,14020102023848550637645),(1936,13872528070710259261465),(1937,103368729025234195102474310),(1938,7971754532725210340484412470247428),(1940,206716307120181),(1941,68310876637341842658328739),(1942,842272647731814548),(1943,12544781313474604245012),(1946,6752319077326712242228),(1948,6899897530218219479124),(1949,99516809453652),(1952,64381978345502597952192540),(1958,124258908332195),(1961,9150544426797242687608),(1962,959369537115160733),(1966,74960153085638142573183096),(1968,968378385771700377),(1970,13872528070710259277897),(1971,15168061595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x278c27c86690121 0x11d43c280918f62 0x12a425384a500b6 0x5ee59a801c82b3) (w 0x12942cb84331979 0x25d20ccc4ab094e 0x151c00e425d8c3e 0x6660cc897084c7)) (q (w 0x2e7a158c0cd1065 0x25ac4b682d38976 0x25c42a08b3f0a1a 0x17cc2f6869512ba) (w 0x129c25281ed0d26 0x7216ac0cd0952 0x34b44b582d7970a 0xb5443b85f312ba))) (q (q (w 0x22e4066804b12e2 0x150c00e42b18562 0xac6158869285ab 0x7216ccc8b0881) (w 0x3a8434642db985e 0xb9e290805b08ea 0x4f4282857b12f1 0xd5457542ff8982)) (q (w 0x25e42bd8505023e 0x25ac26082ff1216 0x145428d801d12da 0x2784407868d0a1a) (w 0xb9c43b87850f1a 0x129425382b112ee 0x1adc4ba42ff83da 0x107a184c689060f)))) (q (q (q (w 0xc4c19389390402 0x2bac1ed89751942 0x47c09e890b060e 0x25b4260857b0a0a) (w 0x20343cc880513c2 0x7b415889770612 0x744b589790613 0x21dc28685150a36)) (q (w 0x129c158897705ce 0x24e2192c1ed094a 0xdbc1e480dd14b6 0x7b43468811140e) (w 0xb62195c2b112ee 0x47c195822f0446 0x13e427f866d097e 0x25e400e853b0612))) (q (q (w 0x211425484a7099a 0x20143d8894d0922 0xac44bb81ed0d1a 0x4f4575890a85b3) (w 0x2aec1ed8cff023e 0x25ac3e0801d12f2 0x20144f087b105b2 0x1a34238804d00a6)) (q (w 0x21dc17f832508ea 0x129c25281ed05ce 0x49216cc2b112ee 0x187c4b842ff84a2) (w 0x185419188d505fe 0x20343cc8d111942 0x3340f686bd0d12 0x25dc4ba82d91172))))) (q (q (q (q (w 0x189c46a43098562 0xc8e30f897105fe 0x248c28a8c0b12d9 0x1fd450d83bf0d0e) (w 0xc8c35b8d1112f2 0xb6445c80cd03da 0xac44bb8975003a 0x1fd216cc3091272)) (q (w 0x7b468883099552 0x1adc158897712ea 0x25d416c86150647 0x179a16cc2b112ee) (w 0x14dc00e432588ba 0x7ee0fd801c8657 0x721aac5390039 0x14ec00e439d8a5a))) (q (q (w 0x7e60fc801c87db 0x720fac1f50039 0x15ec00e447d8ada 0x149e2bb801c89a3) (w 0x72296c5790039 0x15f400e45318afe 0x14e62c2801c8a6f 0x7225ac4b50039)) (q (w 0x14ac00e453b8a8a 0x14be297801c8a57 0x72291c5230039 0x80400e45438b0e) (w 0x15162b3801c8403 0x722a3c5690039 0x7bc00e45678aea 0x7a60f4801c83df)))) (q (q (q (w 0x72101c2030039 0x164c00e41ff83fe 0x15b62c4801c8ad3 0x722bac58d0039) (w 0x162c00e45778b1e 0x762c8801c8af3 0x307a2bdc53f1cd9 0x15ac4d3457d8736)) (q (w 0x4e629981388ad7 0x265a0a1c67f0285 0x19fc72145338be2 0x160e2008ae28aff) (w 0x4ca2c2c40d1c89 0x145c5b44133894e 0x1626340866e8b0f 0x228a17ac29505e9))) (q (q (w 0x8042b4458b8d06 0x129c2ed458d8a76 0x143434a458f8952 0x129c25282d28b23) (w 0x134442642d38952 0x12a425380908b27 0x173666b80918cfe 0x1a52217c6bd085d)) (q (w 0xc4430745db873a 0x15d4061856c8bcf 0xc4405285450187 0x141435886ad039a) (w 0x7364bc85230982 0x19422fac54509d5 0x170232fc6b70612 0x187c4aa85ef0b4a)))))) (q (q (q (q (q (w 0x254049808d0c2a 0x257406684950922 0xc8c4bb45c185b2 0xc8e2e082b18562) (w 0x95412f810f00e9 0x1904545848b090a 0x1d619586430886 0x197a242c3d71631)) (q (w 0x25b425584a50cf6 0x17064ba861f039a 0x1704321c2d712ed 0x2e400e45c192e2) (w 0x2b1c35985250406 0x235412d82e505d6 0x328430a86270626 0x25d425584a50ca2))) (q (q (w 0x19ec19188f10612 0xb5c4bb86b712da 0xc264ba81cd0b82 0x17d203ac5ef00e9) (w 0x13e423884b9085a 0x201440787b10f1a 0x1d44ae85150d0e 0x12a425384a50612)) (q (w 0x25b433d832311e2 0x170416b89770d6e 0xc264bc8975039a 0x17342fe851512b9) (w 0x22e412d82ff0b86 0x1854313832711aa 0x1e644b986511942 0x3764402880d13c6)))) (q (q (q (w 0x12ac25283091272 0x25b433d832311e2 0x170416b89770d6e 0x22e217fc975039a) (w 0x4ac02d890b15b2 0x2443c684ff08ea 0x117c402880f0f62 0xcac343887712ba)) (q (w 0x1adc17f850d07da 0x170416b89770cf6 0x12944ba81cd12da 0x1d7a0e6c4a9094e) (w 0x164c4bc42ff8982 0x24c046867b0613 0x12a624a8491012a 0xb9e25384a505cd))) (q (q (w 0x13e62a6855309d5 0x2443cc8dad0249 0x22e4402880d04aa 0x1adc25482e70d0e) (w 0xfb44bb896d10ee 0x129428683550a46 0x24619188f10956 0x25cc2388b750ca1)) (q (w 0x20344f1878d0f32 0x12943438805101e 0x13fe35b84ab094e 0x14844268bad10ed) (w 0x23412a84ff0a2a 0x125424880950126 0x13fc28a83088a9b 0x124404a8093011a))))) (q (q (q (q (w 0x12122a9c4a9092a 0x23543e489ff08fa 0x154c12f825b0496 0x153445c82e710ee) (w 0x254049808d0952 0xc8c47884950922 0x110c27c40918122 0x190c048895d0656)) (q (w 0x197a048c1cd12ea 0x25c425584a50c3e 0x25d40e684a90122 0x187c32840918c86) (w 0x21da0e6c4ab094a 0x5662c8815902f6 0x25ac4198ad70331 0x9743c341998122))) (q (q (w 0x129416984330cba 0x976048896b094e 0x2132169c2d50d29 0x12c4aa42e7873a) (w 0x25b433f825d0647 0x23434a8591073a 0x125424880950126 0x2132242c2d312ba)) (q (w 0x24c046825d0bb6 0x257424a8491012a 0x564173425d85a6 0x254049808d0d2a) (w 0xb4c4ae84950922 0x23412e8323090a 0x125424880950126 0x257424281991172)))) (q (q (q (w 0x25da0acc59105a6 0x3b3a0ccc15909fe 0xc1c2c7425d84aa 0x2444b5815912ee) (w 0x1174295826885cf 0x24c24882e7109a 0x25e424a808d012a 0x19f40cc897484d3)) (q (w 0x171c01a8a371216 0x16942f8825513fa 0x25ac0ac89770a36 0x257416c88f10122) (w 0x18540d8419984d2 0x35b4688842d11aa 0x20343c6879908e2 0x129435b868f101e))) (q (q (w 0x2444b5851b094e 0x5644bb82d911e2 0x25740cc88b912ea 0x34ba0ccc5a504d2) (w 0x37f42da8bbf09aa 0x1fd453488171436 0x1adc0e6861f0fe6 0x5644bb809112d6)) (q (w 0x6644b8821f12ea 0xb66295850284d3 0x5644bb85110611 0x24c248809112d6) (w 0xb9e24a808d012a 0x1602183c7bb06e9 0x24e425a89791082 0x242c1838cfb003a))))))) (q (q (q (q (q (q (w 0xb9c42b87931b56 0x213443b895d08ba 0x1434288851f0a36 0x124404a8093011a) (w 0x9a4048896b092a 0x1adc0e687f51436 0x25c430f82b111e2 0x25d40ac89770332)) (q (w 0x7343fa8a1b0d1e 0x6644b889750d6e 0x236066815912ee 0x24625a82030039) (w 0x292a049c1ef0149 0xc467409584aa 0xb1405240cd90d2 0x6665da888282b3))) (q (q (w 0x2acc0e6c3b910dd 0xc08880ff102a 0x9a608380cd020e 0x3fc0888a671005) (w 0x3040ac42b184d2 0xd6c67e415998f2 0x251c33c841685cf 0x10b42268447105e)) (q (w 0xc1e40184cd19d6 0x67c175815905d1 0xf6c3ba8b6a82b3 0xc2648e8905069a) (w 0x74c05282891e55 0x6a404083090d2e 0x151c2d481591ece 0xd34095862f0b12)))) (q (q (q (w 0x3746298905028e 0x91c0838871031e 0x12ec27a88b306b6 0x2acc48e89410d3a) (w 0x51e07f81111006 0x7e405282c50681 0xe1a0acc19f03d2 0x39dc1a6812b0eea)) (q (w 0x8741338c53120a 0x5647b381a905ba 0x51c2d383070a8e 0x37427a84bb0a26) (w 0x91c0838871031e 0x200c559891d06b6 0x51e45980ff0222 0x3fc08882e71005))) (q (q (w 0x18bc0ce4159927a 0x169c2d4821b0ab2 0x444401824702b2 0x159c2a384c701fe) (w 0x201a0a3c147127a 0x1adc3478005125a 0xe520acc4cd0a3e 0x58408f80af16da)) (q (w 0x1ce436e805502ba 0x9a41588146833b 0x291a0a3c107019a 0x12d4243419f957e) (w 0x2964216853b03a7 0x9a6051833c8437 0x2b64142813f08bd 0x3cc53e8098827f))))) (q (q (q (q (w 0xac60468b788513 0x8f2162c08d16fd 0x23461d423d811a 0xc1e04686ce85cf) (w 0x305a184c08d16a9 0x23404b4323811a 0xcf604686ea812f 0x1e6a1a0c08d0de5)) (q (w 0x2343de4447811a 0x124604686cc890b 0x126224ac08d0f21 0x2346814499811a) (w 0x129e0468620894b 0x28ba254c08d0f2d 0x23467a44ab811a 0x68604681a089ab))) (q (q (w 0x4a2106c08d0419 0x2343b44129811a 0x13fe04689d689f3 0x3a922a6c08d1aa9) (w 0x2344e44553811a 0x16260468d408b03 0x2d822c7c08d17a9 0x2343774591811a)) (q (w 0x2ae04680aa8b27 0x32d21cfc08d073d 0x2340f045c1811a 0x78609b875a811b) (w 0x173625d850f09b5 0x682310cd09126d 0x18d42f140a98152 0x14a44ff87c28bc7)))) (q (q (q (w 0x190e5828aca8a53 0x19da32ec10f1521 0x2e64472465f86ae 0x19be1e183d71266) (w 0x1a5e34288630d19 0x130422e85670089 0x2f944c38993008b 0x1b1628c851f029a)) (q (w 0x2072366cbb51359 0x26c2362c6c5138e 0x1a3a367c4c30a8a 0x2f7a362c6c5138e) (w 0x4f4749802901f6 0x1bae5ab8357162e 0x1bbe3428b070d99 0x1f8a379c10f02dd))) (q (q (w 0x285c0b7802901fa 0x43c5a246f78402 0x25246ec81ed1202 0x4f46a984610dee) (w 0x145428d8993130e 0x1bbc362888712d2 0x19ec36646f78a1a 0x1b14443873f1326)) (q (w 0x1b32384c6f70dde 0x1b36342870910c6 0x27c037874f1681 0x27e09e820102e6) (w 0x19d437581ff14e5 0x37640f68a9f1202 0x264c09e809f1292 0x1bdc36689870a22)))))) (q (q (q (q (q (w 0x1bbc36288870a1a 0x1bbe35c868e8d9b 0x24044c9852f0dd5 0x1a1a375c1ed0cf6) (w 0x252410086eb138e 0x1b1444386cd0dde 0x71e04d81c68d9b 0x7fc1ab813d14e5)) (q (w 0x19ec37589011326 0x14644bd46eb83da 0x1c265e587ee8def 0x1c2e16a839d08bd) (w 0x2fdc20d820305bd 0xace03882b285bf 0x1c561cb83610521 0xac239fc1fb083d))) (q (q (w 0x30441148315063e 0x9cc02d87791e16 0x17c451f89fa8e97 0x24923afc5a504aa) (w 0x34ac5da47698772 0x206c355865b0cc6 0x29232dc61f1bde 0x2fc23bac1ef0406)) (q (w 0x149c4c340898112 0x60470d80888f0b 0xf3c3fd889b0ee6 0xc9c02386bb0ca6) (w 0x96c12387ff1306 0xf6c356863504b2 0x22ec3c286b10c62 0x11e350893b1092)))) (q (q (q (w 0x226c35083cf1275 0xd6402383771e72 0x11745e84047930e 0x1a8630786ac8113) (w 0x29235dc2030a49 0x1e1610181ef1082 0x1da23c3c1fb0845 0xf0c44d4769808e)) (q (w 0x106a3c8c331152e 0x2a543c886bb8d76 0x11c49287691276 0x149420d4047930e) (w 0x1da60f7820310be 0x7bc4138a6d13bd 0x314c20d841d03f6 0x7c23783b08f23))) (q (q (w 0xa9c2dc865917f2 0x11be311822b0642 0x106c20e81ef14d9 0x1ce4534846e8f2f) (w 0x99440888070fea 0x80c607446f8d12 0x80c211479b8e9e 0x152c1338d668f7b)) (q (w 0xec423384651886 0x16cc32c821f046a 0x278c534879915d2 0x188c4028807101a) (w 0x165c33c80a70d0a 0x119e33e846e8763 0x17723e0c3f10f2d 0x7d40ba45dd86ae))))) (q (q (q (q (w 0x1f262ad85768f87 0x97c51484c90231 0x314c6518a6309a6 0x3b6c3ff44d38bda) (w 0x24ea3fdca6314aa 0x86449247ff879a 0x1ffc02388d70782 0x292023c04711ae)) (q (w 0x272c0ae47ff83f2 0x11e02389869033 0x17862f081371505 0x3272281c39d0a05) (w 0x1a6240dc61f0d8e 0x8040ba469984c6 0x209e1e789489047 0x184241bc6c11265))) (q (q (w 0x201c308c9cd14d2 0x1b442af8446907f 0x166c01080e509b2 0x378c2dc84970cd2) (w 0x157e28d84330b66 0x26b2422cce91925 0x105453948498c3e 0x212e29d8968882b)) (q (w 0x10565e3813d0829 0x35623e1c1070f85 0x213653489cd0c3e 0x27346dd853d1151) (w 0x3c8229ece35110e 0x264a428cb57138e 0x176c41989691a7e 0x246c42889af15a2)))) (q (q (q (w 0x201c3d98e35110e 0x21246ee453d8a7a 0x38d444380ed0ac2 0x218e74c869290a3) (w 0x24cc19a83c111c9 0x22a40fd8baf0846 0xc4a486b710a2 0x26bc4d68e35110e)) (q (w 0xa5429e843310c6 0x201c4e3818890a3 0x10cc43189af10a2 0x14f648d82950a7a) (w 0x36ec454866f1345 0x1a544d7453d8a7a 0x221c29e850d0a3e 0xedc454453d9c6a))) (q (q (w 0x21462a289868cdf 0x299c6bf8d3d0fc5 0x21de4c388639446 0x2d5c344453d8a7a) (w 0x338c3cd879090fb 0x14f471a88631c9a 0xc43b453d9292 0x14f671a88870a7a)) (q (w 0x1e4633a835d002d 0x2e42431c0551829 0x2a3c3f1487783da 0x30e244fca551d7a) (w 0xc644d648a38462 0xeba45cc26f053e 0x271c06d45518aa2 0x138421685a50b92)))))))) (q (q (q (q (q (q (q (w 0x10e42c040db939a 0x1aac33185b31d52 0x1bc245fcaff1976 0x1534112834f04d6) (w 0xbdc1c146f18d92 0x1bc4105826b0586 0x126418485810e7a 0x2bfc53488bf0c52)) (q (w 0x13e42a9420b902e 0xb0e4ad8861067a 0xe0c091826b0d85 0x2e5217bc73b1e4a) (w 0x13044c3455381ba 0x143428f8be50c0e 0x75c27f4607829a 0x170419180df02be))) (q (q (w 0x3b643f140df84d6 0x5565318c2302aa 0xc1c15887810091 0x1b32024c12b024e) (w 0x27c4239878d101e 0x32cc1518319004a 0x148c2fa46f1809e 0x10b421a89870982)) (q (w 0x1bc4137813308e6 0x204440787390f1a 0x13c09181270d1a 0x4ac4c9811f0c0e) (w 0x17d631f86548267 0x171c33885670a15 0x17543258477085a 0x201440789e30f1a)))) (q (q (q (w 0x87c11289a30d9a 0x1a3a285c59f00b6 0x278c40685d50c92 0x142c3bc872f0dae) (w 0x256c18c82b10b3e 0x1184139814d17ca 0x264c14a8685044e 0x142e08f89691b7e)) (q (w 0x163c71681b50585 0x84139895b1c42 0x111a0dac15d02be 0x12bc32585d50b3a) (w 0x142c1a0802508ee 0xc9c4f081b5024e 0x1de478588630632 0x278c36e87390f1a))) (q (q (w 0x1b344028811101e 0x2f944ad886104e6 0x6d64b4805b029a 0x4ce0da813312d1) (w 0x203423a864f0d1d 0x142e39b86d70f1a 0x1aac22084cf0ff9 0x12bc326864f0d3a)) (q (w 0x1e34161847308ea 0x201c40789e1102e 0x824112868d100a 0xac439d850b0546) (w 0xd0419e81330efa 0xc64194832713e2 0x5345f2895b10c2 0x2d5c0da896900b6))))) (q (q (q (q (w 0x4ce48d812b024e 0x39cc499817d1151 0x36c20dac3bf07aa 0x125436f42c3850a) (w 0x142e662888e8883 0x288c3f682591a79 0x181e28f81888b1f 0x2a60ad80a902b9)) (q (w 0x1e6c0f78a6d0835 0x2a3c2c741ef981e 0x19b41be84fa8b1f 0x170e2d285c286fb) (w 0x26c2324c2571455 0x2ac443c464b8a7e 0x1b7e0958ccc8c9f 0x21aa369c53b0da5))) (q (q (w 0x2f8c5b546f1877e 0x1cde1a2867d0a32 0x215c133811f10ed 0x9fc192479b864a) (w 0x149c2ba43258b52 0x192c25b856c90af 0x12d400e456d87da 0x29246ac1ff0c97)) (q (w 0x7fc05248db896a 0x23c6262801291bf 0x23de0ff8ac50149 0x2594367c32b0d9d) (w 0x242e2918e849213 0x14644c74911931e 0x24962b385049247 0x24a625b80bf02e9)))) (q (q (q (w 0x5ca496c2010841 0x1f1249cc0730a76 0x17640de863b0682 0x1ec44f184890afe) (w 0x303a2bfc4550cfe 0xfdc4d747c58402 0x25361fb841a927f 0x292272c4e50ad1)) (q (w 0xd8459949538502 0xcbe1978e8692ab 0x19c03689550ff1 0x3604062806a92ab) (w 0x25761f6854880d7 0x5ca4b0c53b0915 0x1d743fc496383fe 0x25545998da10eb2))) (q (q (w 0x23623fcc993078e 0x20ec3fc8927076a 0x1f1449e836104fa 0x3b2446c47f99326) (w 0xedc1da88f5113a 0xe9c72943b38766 0xd7c2008295143e 0x1f1449e83b3124e)) (q (w 0x26dc47a43b79326 0xecc49383b7078a 0xece3e2893d0ff2 0x237a1dbc52f1d25) (w 0x1c4e38981c50502 0xa429b81ff1535 0x19d42978b4b0a0a 0x14de1d9813d1682)))))) (q (q (q (q (q (w 0x14dc09e87130051 0x258a389c3b30a5e 0x11843c947f980da 0x29cc052893903a2) (w 0x2c5c14082850ff2 0x4f429787131696 0x3bf21d9c5370766 0x23bc56c84551786)) (q (w 0x14de33d84f508be 0x95c03589530569 0x178454984631002 0x13d429b80730bfa) (w 0x4ec09b811f0766 0x1d643ae88008e27 0x237e09d813700da 0x2e0a4a9c7050d69))) (q (q (w 0x2b9c246880104fa 0xb32246c06d0a7e 0x2ccc41d870d11be 0xd8453882451b0a) (w 0x91648083c71002 0x23f4217857f1009 0xfb447788f30976 0x7fc3fc89390a1a)) (q (w 0xd8c09b8b33014e 0x99c13e82851002 0x240434c88ff048a 0x254a122c8310766) (w 0x26c30789010a62 0x95c15a82810bc2 0x2d422bfc24500ce 0x201440389e3139a)))) (q (q (q (w 0x23fc4798455085e 0x98c1f688ef01ba 0x1fe4035816b0a1a 0xa042bf80a503fe) (w 0x118c12b82b504ce 0x19c2f0867f09ea 0x1ae47e83b3048a 0x95e64c84851ac1)) (q (w 0x5ac0ff87051535 0x2a640de825701ba 0x1ec44f189cd1dee 0x3bf44808805100e) (w 0x23b447984bb0a6e 0x19c2f084550cfe 0x23bc1d98515048a 0x17ec47f86bd0bfa))) (q (q (w 0x5c20dec8fd00d6 0x95a29bc3ed021a 0x273406e8ef71532 0x201c0b587b113c6) (w 0x3bf40d78ac5100a 0x14dc47981bd0976 0x23fc22a85150d7a 0x1ac2fe85fb11de)) (q (w 0x19c2f0867f11da 0x1ae47e83b3048a 0x23fc35e85110e25 0x1ac47e83b30d32) (w 0xfb4261854880d7 0x1ae122806b11e6 0x24020dec6750a0d 0x6f472f853912a6))))) (q (q (q (q (w 0xa0415783ff07de 0x32dc0ba81ff014a 0x1514279424587da 0x4dc007824517b2) (w 0x2402122c3ed02e2 0x20041b083ff9666 0x4dc0ff82450aff 0x5c61f6817102ea)) (q (w 0xa046c283c71e69 0x9160b880671202 0x29409d8ac502dd 0xfb40b8806d048a) (w 0xd8403683fe82e3 0x5c408680fd1002 0x1fe45398172848b 0x3f4400836107da))) (q (q (w 0xffe1228171021a 0x5c408680fd0afd 0x123c10f8d128aff 0x23bc25a85f70e56) (w 0x1fd45348a1b1eca 0x188c35e8f050fe6 0x23fc47e86350cf6 0x13d441985a910b2)) (q (w 0xfb403588f90766 0x4ec3ae88c904fa 0x43407e880107fe 0x123e2bf824502e2) (w 0x145435e83b1085d 0x123418988ef11fa 0x9f426688f9056e 0xffc09d875d1192)))) (q (q (q (w 0x5c408680fd1002 0x123c231857f048a 0xade03583b309ea 0x188c5748a6b1e09) (w 0x10be2a088fe8763 0x121a246c4b50a95 0x118c1f6854b09ca 0x10bc15b8685091a)) (q (w 0xffc0b1857f091e 0xecc27a8171048a 0x12d4572416380d6 0x10b421988ef0a76) (w 0xec4464417180da 0x23f410f824f0d7a 0x2dbc1408305055e 0x14c447f8067014a))) (q (q (w 0x1ac40bd88010c6a 0x1c141b183610d5e 0x1ac48088f91666 0x18d41428858848b) (w 0x16cc78285950b2e 0x201c4068a690f32 0x13d428886bd174e 0x5c40bd88ff0c46)) (q (w 0x23e40b188f3048a 0x23241d984f500d6 0x1234063417191fa 0x200414282b900fe) (w 0x184c0ff813711be 0x1fe036809b0eba 0x27344038a851ec9 0x1fc0b580dd1b66))))))) (q (q (q (q (q (q (w 0x14ec47f88ef0cf6 0x12ec47c850d04c6 0x1ac0b183b311e6 0x9140b881ff00da) (w 0x2b4458d88ee856f 0x1fc06e8267050a 0xadc3fc817511be 0x91403681ff02e2)) (q (w 0x1ac47c816311e6 0x1fe1e4806b8766 0x19cc1cb872118d1 0xecc27a8b330e0a) (w 0x4dc0094163850a 0x91604d8a7282e3 0x5ac0b7853b00f1 0xd5c00680fb048a))) (q (q (w 0x27f2006c13b0136 0x105c21989a3044e 0x2f7c4c3828b041e 0x37408584e31dae) (w 0x25a40e387f70a1a 0x368425c86710d0a 0xd5c1c9809b14e6 0x26b2122c5dd0276)) (q (w 0x204439c82a5064e 0x11ec00e42b78d2e 0xadc28889930f26 0x43c026828b130e) (w 0xa40b781730026 0x74446382450a76 0x3684539839304ce 0x177409d809b06ae)))) (q (q (q (w 0x144415b4029801a 0x14140b98993009a 0x167412b42458a76 0x104422a84bb19a6) (w 0x3743d889e3139a 0x5ac40288071326 0x1e428d8b2d0a5e 0x3c1228969038e)) (q (w 0x6bc04d80a30522 0x714463895b0276 0x26e13386eb03a2 0x3b5c0b5802b06f1) (w 0x4ec04d8a170fc6 0x17740e28029001a 0xd5c1c9813b0eb6 0x14ec0b7400d8276))) (q (q (w 0x43c1c981c50fee 0x4ec1ab800d130e 0x5ec4d7400d8bba 0x3a42006c5dd001a) (w 0x1aa426c402986ae 0x264c40384bb139a 0x1bac297868d0e8e 0x26bc219821f0a36)) (q (w 0x3943e188a88057 0x128c2cd85990b02 0x13642db804d00a6 0x1ce44e68a691102) (w 0x1a343a38811100e 0x264c09b867b0976 0x3740158e930052 0xd5c28d84330daa))))) (q (q (q (q (w 0x87c4d7895b10c2 0x1dfc25389ac8057 0x1d6a029c95b08b2 0x26e0148ed7041e) (w 0x297402985ad0ba1 0x2ee44408453009a 0x201c3d8873914d2 0x144434688051022)) (q (w 0x47c09b813d1326 0x16b426686eb0136 0xac4b4821f135e 0x25a429d88c702f6) (w 0xae0bd88c70056 0x12ec4e68ecb1b65 0x14bc3468993100e 0x26bc286884b0dd6))) (q (q (w 0x27347658a5880a7 0xc34360840a8137 0x26c4c98f61162e 0x146c219868d100e) (w 0x250a09ec357081a 0x3d8458b8415061a 0x250c4b141c586ae 0x71e1c6830d014a)) (q (w 0x74c0b984531e45 0x746052894303fe 0xdd2122c7c30cdd 0x24cc122839502ca) (w 0x9161ab81c707fa 0x1f8c03485d10915 0x114c1c8828d050e 0xd5c08f81371772)))) (q (q (q (w 0xe4c4d785110dd6 0x26c21681d1048a 0x1a3440288070f62 0x25a40e289930a22) (w 0x16b41ab86eb027a 0x5ec0158053135e 0xd5c1db402b801a 0x353c13381e080a7)) (q (w 0xc7402989930a22 0x92c4728ed70fc6 0x1bac3f8821f04b6 0x26bc01589a318a6) (w 0x261a015c8c702f6 0xae1ab802b16ca 0x1f72034c45f0bd5 0x26e3f8825b0496))) (q (q (w 0xd8413e8ab71665 0x1fc4a3413d802a 0x2a3436c41c58f8a 0x4f20e2c813038a) (w 0x4f64d78361087a 0x1b40b580fb00fd 0x7141b181371666 0x4f43e28947135e)) (q (w 0xd8c0ff8b32838b 0x78646281c5135e 0x19c127832f11ed 0x4f40e281e11026) (w 0xeec498413d918a 0x251c1ab835f00d6 0xd40ba41c58f8a 0x71459981ff03a6)))))) (q (q (q (q (q (w 0x13d463a84630a76 0x19c47189af0766 0x17342ad8856806b 0x47c5dc87b3139a) (w 0x115427a898d0ff2 0x1420e2c50f03fe 0x1f144a3810b1b22 0x15842e641d3801e)) (q (w 0x12bc22041e181ea 0x194216847100ba 0x2d1c4d081e1114e 0x115400c88c512b2) (w 0x2a646e1806b00bb 0x2734534871d0f16 0x26145dc87b30f6a 0x5ac28683ed023e))) (q (q (w 0x251c0a681d302ea 0x263403388e30f8a 0x259c1d9845509ea 0x7fc462813d006a) (w 0x1e2c54c805c80cb 0x1ed44e68a690e3a 0x47c0b38bb90f66 0x115427a898d029a)) (q (w 0x15c4350405d8a1e 0x229c06e85611882 0x19c4d78adb02d6 0x143c22a84f5131a) (w 0x59e1d9803512ce 0x1740ba80dd0389 0x238c4d783b302ce 0x4f401a896700ce)))) (q (q (q (w 0xd5c03581ff013a 0x23143e2894700ca 0x26141f6806280bb 0x1760ff805d00c7) (w 0x1960078a8d06f1 0xe403580dd0465 0x18c266844b00ca 0xabc4d080c1016e)) (q (w 0x251c02e828515b2 0x259c03388e30f8a 0x13d409e803508be 0x310201cc8c50766) (w 0x364445385611832 0x2634382800f01ba 0x143c0b1845509ea 0x26bc1d9803512ce))) (q (q (w 0x294544816a80bb 0x18e59982810716 0x18c1578cf1067d 0x26bc382806700ba) (w 0x25742a5405d8f8a 0x14da031c067056a 0x1744c280630716 0xe459981630cea)) (q (w 0x23144d78067006a 0x3d7441d4035827a 0xe66db89af08a2 0xe402ec3b51261) (w 0xd447187c5128e 0x251a01ac13d118a 0x238c46287c500ba 0x25844b3405d827a))))) (q (q (q (q (w 0x2684231862313ca 0xa1415482ab006e 0x20ec01c8dd304ce 0x87c02e835f08a2) (w 0x26bc1d984f5006a 0x26ac09e88e3118a 0x36dc49f8390806b 0x18f201cc2850eb2)) (q (w 0xe5c1b18421071e 0xcd401c874f1602 0x24fc5804039850a 0x24c41dd88ff06ae) (w 0x231401c88e30586 0x148c3214039806a 0xe40a9894680bb 0x221201cc035110a))) (q (q (w 0xd64a3803502a6 0xd41998a79135d 0x26ba01cc039118a 0xd601a8039129a) (w 0x108201cc2030841 0x289201cc0390126 0x361c55740638a46 0x19e16a8a8680cb)) (q (w 0x1ae434817b11c5 0x53406682d711ad 0x28ea049c8e300d6 0x11946df860506aa) (w 0x297a05bc29509ea 0x134447240c188fa 0x108c1898ac0827b 0x374076888b03f6)))) (q (q (q (w 0x232425d812b0c72 0x222c03d8ca282a7 0x87c629407b9192 0x35ac3d589d11692) (w 0x1a4c300807d00f6 0x34b446481531196 0x1ac0a6829500b6 0xe7446c850d0126)) (q (w 0x234c1aa88d71d4e 0x237430f88e305aa 0x328c464407b91c2 0x20cc3228e9701ba) (w 0x12ec16a88d300d6 0xe7446c835511ae 0x1edc419415391c6 0x22ac0a988cb0256))) (q (q (w 0x1ac46e861f00f6 0xb54469850d11c2 0xe7446c835511ae 0x238c56b807b91c6) (w 0x1fbc0e488cc82a7 0xda40798c59023e 0x2bc447241638cfe 0x15840768c410ae2)) (q (w 0x232c0b188c91a36 0x54c455805b1b7e 0x1ec025867f08aa 0xd5446c88d311ae) (w 0x1ac286839d05aa 0x238c34a88e30126 0x1ee3848db080d7 0x24e51181170fb9))))))))) (q (q (q (q (q (q (q (q (w 0x2d9a0a9c27310ed 0x340e341638626 0x234c0b3cb41162e 0x144428d88d90766) (w 0x334467806b0a1a 0xecc0b341c586ae 0x59e29d835711b2 0x3ec3ee820f06e1)) (q (w 0xd5c0298b170216 0x3745a188dc80a7 0xdc452a8ca30136 0x19ec3468807139a) (w 0x146c1ab805311b2 0x2324066806b11a6 0x74e1e7888a80a7 0x59c33d868d00d5))) (q (q (w 0x14ec74f416780d6 0x314c455824300e6 0x16844ef41e1819a 0x19ec5dd41ff81f6) (w 0x236408f81650436 0x16ac58b875b0e0a 0x3740858261041e 0x26c1ab806b1946)) (q (w 0x78414a88e503fe 0x20143d88807139a 0x3340e28c5302ce 0x14ec0e3409b919e) (w 0x232404d80528217 0x235c71488c880a7 0x14e46781d300a6 0x26ec04dc54509d9)))) (q (q (q (w 0x7162fb832482cf 0x28320e3c24b0ac9 0x187c47041d386ae 0x7fe29386b083c3) (w 0xa1210dc5231971 0x2392119c267157a 0x233c0288aa51cce 0x2362028c05306d2)) (q (w 0x245402840538a22 0xc0420d405191ca 0x7446808174848b 0x12ec29d809d00de) (w 0x375c37a8b3c84af 0x9860f6836f0446 0x2382143c61911c1 0x25409242a98c4a))) (q (q (w 0x1aa410f85ca8557 0x17c415588c914f6 0x204450388dd0c2a 0x19f43458807139a) (w 0xaae03580511196 0x8f413a8be910ed 0x13843348025136a 0xefc3548df509b6)) (q (w 0x1dac001882d14f6 0x278446882a90932 0x2044503880513c6 0x19f43458807139a) (w 0x22ac30f86b70556 0x1ac47080511196 0x299c08887dc856b 0xf0c44582c106f2))))) (q (q (q (q (w 0x232404a86c1119a 0x22ac470861f056a 0x48c1bf8c3e856b 0x15443180a919ca) (w 0xf0c6af85910956 0x20b41a6869d1672 0x1c4424c873d0006 0x15bc4f088d10922)) (q (w 0x204439c86dd100a 0x144465867d176a 0x86406642b780d6 0xaa415b88cd029a) (w 0xa1c47082b511ca 0xd4469284dc850f 0x2cf2154c66d069e 0x19f450542b586a2))) (q (q (w 0xae633e8a15056f 0x386446683c31115 0x25604a82c18d82 0x9409882750479) (w 0x1aa412984e11866 0x25446483451386 0x27844e683090dfa 0x1a2c1558805100e)) (q (w 0x19f4468882d052a 0xa1c43480511196 0x186403586b70c3e 0x375a04ac8e10c4a) (w 0x8f64e186a91866 0x9d652a81c70581 0x2734184823d1192 0x2544558bb5100e)))) (q (q (q (w 0x1adc30c862511ba 0xa1c43488e10c3e 0x232c33e88d1105a 0x89a04ac06b00a2) (w 0x48421f87ad08ca 0x9842c0877b056a 0x4861a285ad0612 0x18343fe84b910a5)) (q (w 0x144465867d0c6e 0x6ec162423d80d6 0xa5c1c1838704c3 0x4143ee823d0ca6) (w 0x234441681211012 0x7d44f0867d0d0a 0x8b410f88cd068a 0x14446589c30446))) (q (q (w 0x2eaa090c8ab00d6 0x2334351812101f2 0x201413a88c9077e 0x20343cc8811140e) (w 0x7d42ae855b139a 0x201c6ee85611116 0x144465867d176a 0x48604a806b0d6e)) (q (w 0xd340d381851199 0x201434d85990ffa 0x144465867d176a 0x33a11ec10700d6) (w 0x69c0b78177023e 0x8f418485810552 0x133c464853b020e 0x21346fc8cbb11a6)))))) (q (q (q (q (q (w 0x48446e8eaf0712 0x281c468882d03ea 0x156c4e68a691022 0x37742b0888b0aba) (w 0x19f44558bb5100e 0x1ac35b80511196 0xfc461b40cf812a 0x1ec402888cb11ca)) (q (w 0x232c33e8bb5100a 0x3472090c06b00a2 0x4840ac4177815e 0x33c43480cd03f6) (w 0x201c6ee85611116 0x25433e86b7176a 0x1ac02888cb1156 0x33e18982a4812b))) (q (q (w 0x2b0a04ac09511c1 0x33446787031b2a 0x33604a88cf079e 0x14941e18c571115) (w 0x4863e08797119a 0x4d653682ad0269 0x254066812111c9 0x1a7c15a8588812b)) (q (w 0x15742cb85b31d52 0x4861a88e24819b 0x6e00d80210545 0x324a0acc3a30b11) (w 0x25426b81e10a9e 0x19f4346880714d2 0x8f603580511196 0x29a411e8dfd11c1)))) (q (q (q (w 0x232c33e868d100e 0x56211ec06b00a2 0xc220acc669097a 0x33a411e42758d36) (w 0x168211ec09501ba 0x8f446e809501ba 0xa1e351871a847b 0x7cc1f8811d0e65)) (q (w 0xefc4668e691586 0x222c079886901ba 0x8f4464809501ea 0x9846a740f580d6) (w 0x98633e8acf10ee 0xa9c2d1860b17f1 0xc1c76083290e36 0xa5c0978c34852f))) (q (q (w 0x1ac02888cb0cfa 0x9d436186fb0012 0x26468882d0d92 0xf9c0df8ccb1869) (w 0xfc41a2800915d6 0x14446583c9119e 0x1d9c03583bf119a 0x26468882d0d92)) (q (w 0x18fc3328ead0ca1 0x124c2ae8d210c4a 0x162426b865a852f 0x1ce43d882970012) (w 0x205c53489cd1022 0x3cc403880d0f32 0x9ac36487eb04de 0x20144f083bf04c2))))) (q (q (q (q (w 0x22ac035867d0d16 0x20b402888cb01ea 0x232407388d101ee 0x9841398095047a) (w 0x19f4345880513c2 0x22ac1df80511196 0x20b411e88c901ea 0x232404a836d00d6)) (q (w 0x153c47088e5047a 0x1ac28d800980d6 0x39e2a28574812b 0x43c0848aa71191) (w 0x159c061856c81eb 0x21a42a282ff0982 0x143428a852111b2 0x194211ec46500d6))) (q (q (w 0x18542df85bd0bc6 0xfb407a8a5e84c3 0x232c6c78b6a81eb 0x20144ee429780a2) (w 0xd0c14bc29713c2 0x21a433e85a70cee 0x144465806b01ea 0x23341a682968553)) (q (w 0x1ac33e82a90316 0x236426185270ab2 0x3d44348a5f0a46 0x277214bc0511196) (w 0x1ac02888cb0cfa 0xa5e22482968553 0x4ac22a8dd513b9 0x341c26588d90ae2)))) (q (q (q (w 0x16942d384610fba 0x21a411e84650cfa 0x144465806b01ea 0xd6c0e442ab8986) (w 0x35442e87dd119a 0xa5c27382ab0cee 0x141206ac4c30892 0x130c29185671426)) (q (w 0x35606a88e4852f 0x2012155c5a51459 0x214c4ee82ad8b0e 0x13c408981010fba) (w 0x21a433e88d90986 0x144465806b01ea 0x3d32160c8e501aa 0x4043ee82c38b4e))) (q (q (w 0xb0426084f10226 0xab415442c181aa 0x40c08b87dd10a6 0x232c03580f510d2) (w 0xf5446442a980a2 0x13c410d88d90552 0x239416084c31116 0xb346be42a981aa)) (q (w 0xaac051835b0f46 0x45c0e3818d0fba 0x149c27884cb0ab2 0xaa410d88d90986) (w 0x14446580f510d2 0x45458141c781aa 0x23340e480d5038e 0xa5a06ac8e50552))))))) (q (q (q (q (q (q (w 0x31420e3c05101ea 0xf6c472873f0626 0x222c0e388d90e6e 0x20343cc83d51cd2) (w 0x277446488e10c3e 0x21a433e80d511ba 0x144465806b01ea 0x13ec0df8572838f)) (q (w 0x4ac333866516d6 0x65c0ca8b208393 0x1efc0e486ab0952 0x65e095867d090a) (w 0x13f41a184691031 0x1c8a0e4c7b10ffa 0xe1c06e8207163e 0x12e433684bf09e2))) (q (q (w 0x4ac0cb869b0392 0x10dc218821b11b2 0x16d42d9821f085a 0x8f426688d1105a) (w 0x1b7440287b113c2 0x201c40b8a691022 0x19f406a88dd13ba 0x232c03580f510d2)) (q (w 0x7260e3836900a2 0x15c14c8729060d 0x1274676849f08ee 0x13ec0df819705f2) (w 0x27840958b6b070e 0x205c53488050f62 0x2774407878d100e 0x17446c41978cfa)))) (q (q (q (w 0x165c2cc86c7032e 0x20b40e4866b0cd2 0x237411e84cd11a2 0x1ac07a886901aa) (w 0x3d60e380511196 0xe1c0d080e901bd 0x27841a68b391abe 0x1b740af815d100a)) (q (w 0x78407a40df9022 0x1f7206ac0d511ba 0xdcc7388213005e 0x7cc4648e1914aa) (w 0x2428f8869020e 0x302017c8c900d6 0xbc46b832b022a 0xcac4d8402f9192))) (q (q (w 0x3d675882a48183 0x235c26380530011 0x151c293856b1b9e 0x23341e7888b11ca) (w 0x18c2004c06b0772 0x148c276405391aa 0x1adc06a41978982 0x15a429888da81ab)) (q (w 0xb9a0d0c7750aea 0x230402441c78c3a 0x1cec17e8225070e 0x115c3bf82f70d86) (w 0x9cc75a8c451c42 0xdf41c341c98cfa 0x78638b89e10f62 0x1492103c53b1045))))) (q (q (q (q (w 0x14ac2688e6f0122 0xefc017888a8427 0xbe00488cf0786 0x233210dc4ff070d) (w 0x24467802f0432 0x55c1bc400991ca 0xc8c654402f852a 0x64c1bb815f043e)) (q (w 0x55e02d80dd01d2 0x1304291813d0a09 0x4f608f812b11b2 0x1b7402d815702ba) (w 0x19f434688110e72 0x23341ac8b6510d2 0x8f41ea88c90786 0x144465800911a6))) (q (q (w 0x24920abc8d100d6 0x352a0c9c4c10a46 0x204436e8157027a 0x144465867d0d1a) (w 0x1ac00488d3047a 0x23341ac8b6510d2 0x1461ea88c90786 0x22ac5338093005d)) (q (w 0x222c1ea88c900a2 0x2404a88d2805f 0x1aa017c02f11ae 0x25446b847d01aa) (w 0x2384017800911a6 0xbe0f487fe8013 0x50a028c4d1110d 0x2c40af406b900a)))) (q (q (q (w 0x204436e805708ea 0x29b2049c80f0f1a 0x25620e842307f6 0x252058c3c10011) (w 0x22a406ac33b0d76 0x55e1098900827b 0xc1a112c0911919 0x3a54004423d8f02)) (q (w 0xaa625685688533 0x23ca155c00310d5 0xab6475800305ae 0xac2160cd4511d1) (w 0x278c50589f70b3e 0xb9e139868113c2 0x15da17bc71519b1 0x11dc2b882f9895a))) (q (q (w 0x1f543d8878d09f6 0x156c2ae85890f9a 0xbfe21984bb09b2 0x6dc258866b0435) (w 0x13ec0af8477193a 0x1ec436e871d13a2 0xbfc3d387af0f56 0x38c076888d03f6)) (q (w 0x20c402d863901e2 0x1a0c09584bb11da 0x22b451388f90866 0x1c2c28688fd1066) (w 0xb54477835511e6 0xab41ce88f506f6 0x29a477988f88437 0x34fc45687b315ae)))))) (q (q (q (q (q (w 0x23cc47e821b1b7e 0x23d416a88ef06aa 0x2dc456421b873a 0x153217fc37b15ae) (w 0x3c4180c0e30aba 0x29a45a184d9193a 0x3c621984bb139a 0x23e407887510435)) (q (w 0x143447e883105fe 0xb54477835511e6 0x239a078c39d11ea 0x1a5415680f1122a) (w 0x3c40bd886a81e3 0x18d46608e0e81e3 0x27844f185d90bae 0x56426c421b8d02))) (q (q (w 0x10cc4e68a691bee 0x3c448042ad8a3a 0x4fc142884e81e3 0xbfe5238008827f) (w 0xc160fc84b50af1 0x27cc184c6310d69 0x278c2e98635060a 0x23e42cb8689100a)) (q (w 0x114c35c847d13aa 0x23fc33c84d1140a 0x23ec477831701e2 0x23bc28684d1140a) (w 0x23cc28c88f50a42 0x240407888ff0a3e 0xc140ab88ea860b 0x1484477851911ea)))) (q (q (q (w 0x2a20abc0f111fe 0x15842c080e318ca 0xc1640b8df71e3a 0x23aa18bc8051b95) (w 0x14cc4564325879a 0x1adc3138652865f 0xcee59d88708667 0x1952128c2510011)) (q (w 0x18ec3ce8f0b19aa 0x16cc15886bf0632 0x48c01f861f1976 0x9cc45188630b2e) (w 0x21ec001897a867f 0xd8e001887e86c3 0x8921bec51318b1 0x130c6a642258a4e))) (q (q (w 0x926124800886ff 0xef21c5c25f0579 0x5721c6c1f50a8e 0xde20aec12b0a26) (w 0x29545318efb1856 0xe8e12f87e2871f 0xec60958d391da5 0x25021dac2d10c65)) (q (w 0x241df892b02fa 0xede1ea88a107a6 0x3c447f8a850d1d 0x1ae2c3806a87ff) (w 0x102e32c82f30ca1 0x8561b8821506e5 0x3c72208ca8f0011 0x205c4e68439177a))))) (q (q (q (q (w 0x1af41328e1c882b 0x97c2f78b1c885f 0x10f635888868863 0x100443783f7000d) (w 0x22003c43d110e 0x189c2e4825b84b6 0x1344003443d8c2a 0x1e33d887b110e)) (q (w 0x3222220c6231825 0x85c148444b8642 0x28746cd8065061e 0x278c402819880cb) (w 0x32920ccc67d1d6a 0x176427b887b00a2 0x20144f089e313ee 0x9cc33e8883176a))) (q (q (w 0xd6c6f040518a1a 0x128455586c6842f 0x484368877d087e 0x21cc26d84d90036) (w 0x20144f086691042 0x201c4e688110e72 0xa46232867d0d1a 0x4b42c08cc91965)) (q (w 0x21943bf81fb08ae 0xa442b0855d090a 0x1ce4410887308ca 0x278433583871022) (w 0xa4633e868d100a 0x8fc178831f0955 0x105c2348b09054a 0x1c7c09880010196)))) (q (q (q (w 0x157424284950df6 0xe1c0dd88110e72 0x20144f08b1104e6 0x622a867d0d1a) (w 0x136c00d81210d95 0x278413984550002 0x27344088739100a 0x633e868d100e)) (q (w 0x21cc000829110e9 0x167c33483691042 0x2c4413983db0b3a 0x1a3440289e10cd6) (w 0xd043d240018cfa 0x127405982f10966 0x10f436386510ca6 0x119422188830d6e))) (q (q (w 0x221a090c5951042 0x21d422a887b1216 0x114c00088790242 0x2c441c385d90376) (w 0x19ac4f089e30f32 0x1a3415c8805101a 0x19f40cc887f00a2 0x367c43f400184e6)) (q (w 0x376440289e31d6a 0x600088710cfa 0x21bc004817d10c9 0x367437883d307aa) (w 0xeda000c00110d6 0x1a2440289e31d6a 0x267a028c3c90cfa 0x267a090c9e31d6a)))))))) (q (q (q (q (q (q (w 0x1a9409087cd192e 0xac2028c0510d6e 0x53c00d8c6d05e2 0x2692090c73902a2) (w 0x35720a7cf0b1966 0x6665f389270592 0xa46485821308c1 0x40c57783c30332)) (q (w 0x87c5c58117022a 0x16cc5748945085a 0x372c00486a5008e 0x201474a86c51bb2) (w 0x146428f815714d2 0xae43ed89e30a1a 0x433e85971d6a 0x1b1a028c051133e))) (q (q (w 0x11dc0f1864d032a 0xa8c2908b37004a 0x1e04027801b08ae 0x164c18382b10e32) (w 0x49c0a7840f0632 0x218c2cf88550256 0x3ad43c789f70bb2 0x1e347108ef9056e)) (q (w 0x27844f186dd0e72 0x2ed44028811101e 0x9cc33e80510d6e 0x19f463940518002) (w 0x1a320ccc9e3100a 0x84c4d641e38cfa 0x8f21dbc945061f 0x53c22b81270632)))) (q (q (q (w 0x17644fb859f0086 0x278c7108ef9056e 0x9cc431867d13c2 0x11dc25784aa847b) (w 0xb9e18c82e7004a 0x1de2207c6cf1411 0x148402d8f0b05ce 0x8f401f81270b3a)) (q (w 0x27dc77c82b710c6 0x27844f187390f1a 0x2ed44028811101e 0x1f9a11ec2730cfa) (w 0xdb411f4097812e 0x2cdc00d86bf0e3e 0x104c59b423f815e 0x1d2c11f8121012e))) (q (q (w 0x1ce436e82730ef2 0x4861788127007e 0xd04027801b1a69 0x115c3bf87830d86) (w 0xbc409386dd0242 0x9cc39c803f029e 0x8fe28f89828243 0x8fc36780631411)) (q (w 0x47c2cf84530242 0x3be415b85d90f1e 0x27844f18e2113ee 0x9cc33e88051022) (w 0x411e80510b5a 0x1184109846280a3 0x37644c189451222 0x8f402886c50132))))) (q (q (q (q (w 0x27da028c0010cfa 0x4ac28c819916be 0x402882730cfa 0x38f410f8c948003) (w 0x2a3c00940519c32 0x25a031ca551d7a 0x48614f88c105e2 0x1a220ccc22d1385)) (q (w 0x8b633e89e1100a 0xc5a11ec6e3060d 0x8b43c7823f93c6 0x43c5088b8a85cf) (w 0x2ae00d80aa862f 0x50a209c04711e5 0x3ad20a1c4550eaa 0x2ac5bb443d847e))) (q (q (w 0x1f7c50387570e72 0x2ae1398eb5045e 0x107c19881a11359 0x244f08bfd07b6) (w 0x47434683d3100a 0xf244a2867d0a22 0x2ac484899e823b 0x19f4139814310b6)) (q (w 0x260a055c001029a 0x251410080ab023a 0x44b283c90a76 0x263c33e82730286) (w 0x29a454a82988157 0x3ad421e87db138e 0x4760008201133e 0x28046a684c51df5)))) (q (q (q (w 0x2f5c4524299821e 0x47c0b780dd020e 0x19ac4f089cd070e 0x1a3415c8805100e) (w 0x14ec14c89830a22 0x9cc0a1896511fa 0x47400082010cfa 0x3c6a08ec98f0156)) (q (w 0xf340048e2f020e 0x23f44a283b9125e 0x2ae08e80ab0002 0x267c4a286b90879) (w 0x3d2055c11d0156 0xa94056846b047a 0x10c1ef83270cae 0x2964367893a823b))) (q (q (w 0x1b2400d801f047b 0x1ce419482c5041a 0x2ed440389cd1022 0x2b4706401f8cfa) (w 0x194c32b8cb30c4a 0x204439c86b7003e 0x19f45da880d0f32 0x9411e401f926e)) (q (w 0xb1410686c90036 0x7c15182a50652 0x25040a1812d126e 0x201c4e6843d127a) (w 0x10c15b859f1df2 0x8b44fb81bb023a 0x1e6440289e30bb2 0x2ed44088739101a)))))) (q (q (w 0x2ac35b82e70cfa 0x6e1398001029a 0x6c1ed892d0001 0xa9435b82e70626) (w 0x2ac5da88110e72 0x21a00dc67d04e6 0x2a8c47a401f88fa 0x244bd8a7b07da)) (w 0x195c6b68417053a 0x1adc236846b08d2 0x20343cc8811140e 0x43c67d176a)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5608355194442667712553),(1,5704785945),(2,544757697216916351233681203241),(3,824242302813659160),(4,1409068),(5,783721453522387008),(6,6752323574879898247233),(8,13872496543863264682057),(9,10872832132),(11,65289927305006456155340946),(13,64681995956901086109179912),(14,122060287901856),(15,972894630051160221),(19,12483526721),(20,7969817698090406297748),(21,9371770247693338878017),(23,11678261405),(24,125357748953229),(26,136351723749416),(28,106115624206510),(29,1693419988264353857),(30,24483551959483569500528649),(34,118211795820646),(35,14228562004),(36,32702415019453965663736731078552021874792435073028),(37,16711983206),(40,732918840938319514462075559974),(41,77077212327689370178379929),(44,10920981438528873611281),(46,990910129817165926),(47,9740205143287027277828),(48,65139108669730006770340270708363567123),(49,12148121753),(50,77076917049169904483369063),(51,16711753830),(52,8781668110262699606118),(53,77073485576417042873376793),(58,1031441426146566246),(59,70125076996477583451422852),(60,900812294115631236),(61,12953542839),(62,963870936511217766),(63,824257699197952065),(67,171377693264344729310835736563565871386439987209863177),(68,995414279334731878),(70,3300600133066815493287998084172159690492493830),(71,1333126515751460900),(72,999917878022512785),(73,113944505454437029980061713),(74,140200685936800),(75,277317913421027124641863434246),(76,1693419988264329241),(77,118761551708308),(79,7969961824276283056281),(80,299617156803692288304012959785),(82,11678236816),(84,46524764862987405681015556848033628166),(85,64681995965912136875958313),(88,1409083),(91,616563357282299010553739550745),(96,1031445275242807497),(97,122060556402833),(102,4605588465195271371207781513333319445730631686),(103,1333162799232499720),(106,17114341545),(107,117658147291287),(108,16711630906),(109,69291161579354175815278474902045892628),(111,34437948193366473902295547355900170450545387044870),(112,11363649242107258019859),(115,122060287942816),(119,11363649242107861999621),(120,16711581748),(122,732940295017587030204640067600),(133,7416451405776589930649),(141,1697919188704198692),(142,33617838343143499091111517203362803534147971432472),(144,27039129646338103253102696381720882156063387009030),(146,1062975417483559014),(148,215421515808933400127878594564),(152,6288235307460345269194200354848786),(153,42207045798738557773887285792612753431),(154,4624867287989058972553838895243411),(156,968384431072108646),(158,106114214756380),(159,8449509606301105324134),(160,968378385771675807),(162,16711630893),(163,7084364962158684577836),(164,963870386419859607),(165,963870386419851410),(167,402908613075560333039346160966726597099526),(169,11437445226701668032534),(170,139653346140317),(171,98962019614745),(172,7220787908480666450348918125412356),(174,84628017489329074265554952),(177,869299193365372977),(179,972894629648474260),(180,65591347013090629934850150),(184,824247802519543940),(187,13577380161132188409873),(189,2039961),(190,106115422855325),(195,1121482073484525593),(196,1693423836756377655),(197,102815210102916),(201,14430150806),(203,120960709206164),(204,38690090587461090617229317),(205,53199119357135653729468469),(206,1072111388944823916896859619345),(207,106115154419869),(208,9408830388270639095982),(216,8707894651363544965293),(217,1603340297994346537),(218,17047232565),(220,15168086163),(222,7785381783651287769232),(226,968384432145981542),(227,381130873798179934303072853734262124519444),(228,2194765611098959631999663781142547876599447844327285374980),(230,102264782463000),(231,1076482919240261735),(232,465542171180979666169953503517725845807189),(233,124259109626037),(236,15496341452603293270064),(239,136899667329052),(240,68623849746140586065909826145759731734),(241,206716306915383),(242,38690090848696260438294564),(244,10805829789),(245,106115422855321),(246,974901),(247,12953510057),(250,10805813401),(252,10805813393),(253,12953329821),(254,959369537115234437),(255,2089150),(256,12953329817),(257,12953329809),(259,905329638242418824),(261,2556434543397508756756200864717101414598402912578292465668),(264,38690164671705201458741284),(265,140202162593985),(266,959372285894344768),(267,125906229420180),(268,140200686084268),(269,15238159079418616012838),(274,140202229702849),(275,1117020814115668071),(278,170982649045047),(281,108205613125040442998374501),(283,881451998062016935090862178309),(285,8560068465856641007774),(287,197370928111671),(288,206716776947765),(289,815242252061605928),(290,106115624132759),(292,125905155678252),(296,125905424130092),(297,12544330956260780974100),(299,465562774214825195847267183219316640899157),(301,125906229436460),(302,1031423831812808851),(304,7464513586940744957133102812807248),(305,16711884953),(306,127244165425920274380202025),(308,97318323159199),(312,108203214796074094030086185),(314,217711557312578),(315,140202229817494),(316,10847144907794660253730),(317,10847144912193109418018),(319,92919941062758),(321,96218610196582),(322,100616656707686),(323,15385116036112107323442),(324,36574359857779036729409561),(325,100616522457190),(326,100617059360870),(327,70126036357782601903415398),(328,1148536116775231591),(329,7707882690307532032794962535907450),(331,990910129817174168),(333,16643981377),(340,120960775880785),(341,810731501515186228),(342,8458014896419112340029594484809734),(344,163424709612943488351884935172),(345,70125113921492577663877265),(346,124826092412243085223190547),(347,108203325463027739284398121),(349,12544200349122673451028),(350,1116992225403764856),(351,100617461989524),(352,767579046048839622079690473513),(353,125908175773859),(354,34154478955102280763031558),(357,11544125607),(361,2040009),(362,16711885001),(363,2040021),(364,999917328870744262),(365,16712007893),(367,106115422879917),(371,38690090835186559322873897),(378,94569341919257),(379,631407757716927348466458476647),(380,122060555944017),(383,106115154313260),(384,250093812281159495025304846340),(385,106113610735753),(386,1405402411772739697907716292597264256750527851680048053941088540606470),(387,1783450743219552262),(388,1148548761762881680),(389,1148539963320975535),(391,118210990448752),(395,69218973125751847695622290),(397,96718788444595699333849120),(401,163424709428498565612926271492),(402,105565196288045),(405,14564368585),(407,4645216558143371571892739855777832),(409,13577348635934931157037),(413,136902083084312),(414,1765436344710070278),(415,500954800757306895237770977631664171327511),(416,1841997538375368710),(421,940937193274409174616026816532),(425,84628054184642345204613125),(426,16711885013),(432,963886878691082305),(433,1026904284635766849),(446,292180146544188121310654791688),(447,1031443076219478164),(448,1396149973036613654),(450,11437841578103627202582),(452,13134590742770135408645),(453,9150616484392421597304),(454,864777450386096181),(455,125906229338224),(462,16711885015),(463,56494238589367620699950238495420882950),(465,9371977413275996668050),(467,104466155454621),(472,31240913380764592159845748161821230036170324484102),(473,100616656592982),(474,1941549),(475,118210989785152),(478,66498004349191171386900533),(483,100616455266451),(485,11437373174605591011353),(497,10330573032681254363144),(500,104465887043750),(502,14564368537),(503,131403519107230),(511,1693452421843918900),(517,13577380161132188794927),(519,8449572673187421823065),(520,12148039724),(521,14227767348),(522,126035239516222106913906765),(535,36574175502954679603929129),(536,8449626709787826757734),(542,38690090835186561940119593),(543,11953940561512800755716),(544,111225898279991042317328425),(547,224307486228546),(549,111225898279995991528939561),(551,170428463505415),(555,179226167279687),(556,179227241021511),(557,13577744960948678271017),(558,118210990497894),(559,14362935495),(560,13423403111),(563,316949224232519763310613471273),(567,316949224417041256591032426537),(574,14832803997),(576,140200686084256),(578,216061149020226),(580,1022574139561828382412160417814),(586,213862125764674),(587,1603340848153272388),(589,140200283398247),(594,462830544142482103492210170313256487518224),(595,118790096367880086550495268),(596,3911128624576359579676),(601,1513254010118275088),(602,14027399313),(613,122060555853971),(616,17114587351),(617,5050896940586398339453990550601880),(618,51509978324425546537373823031492870148),(628,869297544702042265),(636,19345137664821423367127046),(639,163424709428498568361369796612),(640,9408960992109137420469),(641,1121518367436062918),(643,7010587004609315938448),(644,140203706032315),(645,106115086336028),(657,14564384981),(658,140200686117008),(659,2089183),(660,66498890031611233592049800),(661,14564384969),(662,1826975),(663,14564384921),(664,17114587295),(666,1148536666665402518),(668,14967087265),(669,14564270233),(670,17047134377),(673,14967054497),(674,1810645),(675,1810589),(676,8449581680390569140357),(678,3726688201035088969732),(680,121508585685162),(681,102816485244949),(687,59157542131308132142980326755477463046),(691,1827031),(692,120960776274080),(698,122060556402848),(699,122060556337312),(700,999920078052524192),(701,990909029500002437),(702,12080873531),(704,32039338422143145293692932),(705,1148548759414038706),(706,58337054131051667261136949),(709,3813592142563889999606603900427650984375795716),(710,990906280721260697),(711,959366238043340828),(712,279806488216918093520376676358),(713,14794797680813739851782),(720,125906229297196),(722,15369789542),(736,381130873798179934302814576795383159128068),(737,1062977070777532518),(738,8707894634869326946406),(742,12544200349122673844244),(749,2040023),(751,131407277514854),(754,1071984269830963302),(755,16040583271),(756,1071984267951915110),(758,136904835899494),(759,128108474212454),(760,128108473950310),(761,136904835670118),(762,7464832940408710992644651044175918),(767,12550840357),(768,1049464070926041191),(769,140203772993638),(771,13872528070708044423193),(776,126034501646459158531842116),(777,97318390276254),(779,1603343596932341796),(784,1121522214182125632),(790,881516070650809633275095195721),(792,140200551866512),(796,217903139613466025860607934472),(799,1648378493627318318),(800,1031441426146426982),(802,279805582444985181619504750612),(803,732894659507017369365910986788),(804,1031448572972048517),(805,999917878022242449),(807,56523960527012504185045016),(813,4722911480553742762020),(814,959366238043398297),(815,124258908299445),(816,109413689352324),(840,17047691288),(864,12550840484),(865,14499438098204019703812),(866,206725232664601),(867,4722911477804829474904),(868,14647012050793696116740),(870,25235013753),(871,15369674953),(873,905316444572688532),(875,3481897),(877,3514709),(878,3547417),(879,316949223531484943365775482905),(882,2760969),(883,824258248483946628),(884,126033542186047456325828627),(885,1144014920934695031),(886,1603336999258136617),(887,206716306915393),(889,7969952806079697199254),(891,7896161293195117494297),(892,105565599039533),(894,3252503),(896,3350807),(897,12886425772),(899,11437445232199628939305),(903,2028404384168011847711556643110916),(909,15385134061506068627506),(913,1338767792904755849467804898082820),(914,3186983),(918,1328622920084013102),(922,38690090668523135130959897),(924,3547433),(925,14499438109751106387972),(927,106115624206493),(929,115460667629670),(931,36574359961388218787110948),(933,6003848280394318659732448968122391),(934,140203706007647),(939,3547447),(942,6752287546632903573640),(943,69218825407669225529745510),(944,3350845),(945,106113610014769),(948,140200685969569),(950,89070240825411),(951,8412580083309285474341),(952,815240603533222000),(953,3547457),(954,12953436321),(955,207996898847158477818741964804),(956,89464311009554755215458329),(957,3252549),(962,140200685871206),(963,12953452701),(964,140200686084272),(965,3481959),(966,3514697),(968,65289927250954464466985112),(970,140202632265839),(971,12953567401),(972,3481969),(973,51512290915309538372503199791937151029),(980,864796144097034298),(982,841869352860943665953132683284),(984,3383639),(987,267426182052135883570458206230),(989,100066363891861),(990,12953452689),(995,299617156065759462315256070169),(996,122059750637661),(997,7121285486199130292377),(999,1031423832416952468),(1000,3449189),(1001,4722911477805097984036),(1004,30528623955069714821357593),(1008,756693807639068712),(1009,139648849559684),(1010,1026909785281298532),(1014,729668911339962396),(1016,1031424932129742981),(1021,1031440875048345684),(1024,810737003167514676),(1025,864780198695960640),(1029,959369537115160723),(1033,1116981777828708472),(1034,729666712316706840),(1035,3416445),(1037,881451998062039451988883341380),(1038,206716776947815),(1039,89070240825456),(1043,17047224349),(1045,12617996332616766644249),(1047,1062975419631042662),(1049,16711491686),(1051,139650124775482),(1055,113945243450312866784780356),(1056,140200685985894),(1057,842268249416818790),(1058,7220985997929194215803819368611928),(1059,121508585619588),(1060,17046544485),(1062,126034686113897696402636820),(1064,17047461972),(1070,12550824068),(1071,106114751766686),(1073,10920981420936486133777),(1083,1396146124611698710),(1086,1693493110082895993),(1100,10920981453922304860198),(1103,139650124849305),(1116,10921616436181130879012),(1119,517288350962054748065344608136300712837126),(1120,732897077616816405978017988625),(1130,999917878022185105),(1144,117112149655684),(1147,11678261401),(1157,140202162692294),(1159,842273747377504358),(1161,99135348699158055144202310),(1162,17114341559),(1169,963836848227688473),(1172,7969934802126548181140),(1176,12483231802),(1185,905319193217540233),(1191,12544740816812287483957),(1192,1044959371652284455),(1216,104466155413667),(1236,6752323570481449033864),(1241,846844682090604492249562013718),(1244,15237542083521692524599),(1246,8560320691077555593380),(1247,10939662389),(1248,3416373),(1249,4722911448664683872276),(1250,17114194087),(1251,17046708345),(1254,3416405),(1255,1071982616738316390),(1256,3481957),(1258,1031445275377049801),(1261,36574175403855696391118880),(1262,1693419988264230937),(1263,1026915284316102803),(1264,3383607),(1265,3383655),(1267,139652205051969),(1268,3088695),(1269,963875881360351296),(1270,102266661511220),(1271,106114550341785),(1273,12483723329),(1274,1711489363026591852),(1275,108210298332287598609088534),(1283,3547445),(1284,963880281621602393),(1286,15168348338),(1287,117110136389781),(1292,124259109585043),(1297,14295670931),(1300,529893651848868175432467521639),(1304,2393542227302386202213211216969736),(1306,125908175700131),(1308,1044961020786139300),(1310,7010605021756537356391),(1312,963853891261898837),(1313,837758600931737658),(1316,13872528070710259277909),(1318,4722911469007931088964),(1319,815249400700018821),(1320,797230050293841964),(1321,7121258459103539544200),(1322,12147957907),(1323,125906229469332),(1327,120960776315028),(1328,140202632290491),(1329,15369412771),(1331,12148088995),(1332,3416421),(1334,106114751733918),(1335,3088741),(1338,846786653651262990050518294553),(1341,1387138925356941332),(1343,8560320698775009566884),(1344,972894630654935187),(1346,810718859547385908),(1347,136903694819430),(1351,12148121763),(1352,99517413482644),(1354,140200685969568),(1355,106114550341789),(1356,13208400243661657137222),(1358,990910679572963476),(1366,900812295524974729),(1367,140200283398294),(1369,102815948365981),(1370,60453338393663073563123860),(1372,98967321321512),(1376,2152268300684764564954369839312094971302191112),(1377,12081004609),(1378,10805829785),(1379,16040419431),(1382,102816619552941),(1383,1396149973036736550),(1384,16711753897),(1387,16711983273),(1388,1031433178601300070),(1390,12618536781614682906631),(1391,103367511432038939215175702),(1392,1148522371134931047),(1396,1603340847884836900),(1397,1396149973036736534),(1398,106115624149149),(1399,206718655995932),(1401,85770565001244),(1402,972894623742074901),(1403,4203851097823481878875399682963338270123171846),(1404,122060287959238),(1406,8560320698775009304709),(1407,1711438234326442076),(1413,10920936392637465042980),(1414,255042247670868609510366560278),(1415,1144031956787470359),(1416,11437445230550093021225),(1417,529893348694783285178199670809),(1418,1693423836756254745),(1419,968374537145335961),(1423,38690090668519285766406164),(1425,12483649703),(1426,108203214751035348977377321),(1427,1031445275444158665),(1429,104465886945443),(1431,126033911292098154030465044),(1432,13540234422471194910724),(1435,84628054328766330044620820),(1436,11437512782895235981337),(1437,136902083813440),(1441,12544240881519320178708),(1444,13134568224771998818340),(1446,13134568225872584286281),(1447,32644797613767974040444964),(1449,139646634762305),(1451,139650191532151),(1453,544986138285875220),(1461,11437373172956055093273),(1464,841892317396766186440424194068),(1467,11363649243207575085076),(1469,106114684526745),(1470,12544339963460102823956),(1472,8412471988114417819676),(1476,990909029164671124),(1477,7969952814327443783828),(1478,5903665253400882323589),(1479,990910129817329812),(1481,10920927384338698674184),(1482,102816485245076),(1483,17047224373),(1484,125906632220845),(1485,106115624181929),(1486,118761685827734),(1488,140200685994141),(1489,84628054247692739853574152),(1490,84628054391824420939399176),(1491,1693423836756377687),(1495,106115422822557),(1496,8117540287063797440674),(1498,206716307161201),(1499,15301713965),(1500,103367511405016791560798230),(1504,62870636635070971071570060),(1506,125355600748584),(1508,102762089264516543759458309),(1509,869297544701993111),(1512,121510532145350),(1515,12544330953511867228180),(1517,7859150744447635071034),(1518,13171304057792448725017),(1520,14647012061241271173124),(1522,1144024266716422233),(1525,963870386016935960),(1526,1148524020402356384),(1529,117659958976631),(1530,869299193298362528),(1531,106115422855328),(1532,13577380161132188278793),(1534,11437445230550093045801),(1535,7859128216003466666008),(1539,117659959255191),(1540,12483526709),(1542,10920927381589718278152),(1544,10920720214357323309064),(1549,846844688030451579284428832793),(1553,12147990675),(1556,117660227125301),(1558,107598567364772951415431209),(1560,9408708765239223386156),(1566,10920801280799883427865),(1572,12101960377063193518148),(1573,7379400247656378327068),(1574,1693455720378802234),(1575,106114214789265),(1577,12282405028),(1580,2393542236975084175330592359088136),(1581,118209580097588),(1582,963857191877664917),(1583,7896030720147173081237),(1584,1072111389055504385188481409032),(1585,13134568224772871004201),(1586,10330573032681254363156),(1587,125906565013549),(1588,824254399589310608),(1589,13134568224770857803817),(1590,8782501254870698537471383854850056),(1591,1261056275853246471),(1592,855784546461073431),(1597,7822230220408129495172),(1601,140200686051488),(1607,9408807857626910466201),(1608,15237830327094399754299),(1611,13134568225872584024105),(1613,9371972928921044164761),(1614,1603343596529664068),(1617,12282405012),(1618,7261870228035007897929715076751401),(1620,10920801276951391404057),(1624,1693419988264558657),(1625,1333091880732508165),(1629,1603340847750127651),(1631,864785694038827049),(1633,819754096349077556),(1635,6937054556978723549230385932722258),(1636,106115624075313),(1637,12618117933655130808342),(1639,84628054184644544429195281),(1640,10920675176161690656776),(1644,1148524020133937302),(1645,8412553066102185599013),(1646,1148524020133961894),(1647,38690090722557533895204883),(1649,100617462063273),(1651,10920927381589449711621),(1652,12147916837),(1654,1603336998922854436),(1657,108203214782563296289038374),(1659,10920720216006859235363),(1661,1693419987928621111),(1666,267425576998862690459324809241),(1668,16711983305),(1669,92916786143257),(1670,841868446055898496036552482836),(1671,99517748903973),(1676,89462023455653181838778389),(1680,14020102023849355944013),(1683,954873080286224409),(1684,10920927384338698674214),(1686,3726625148993387438105),(1687,1711438234393534556),(1688,9371423412789482602512),(1691,114861087521690385507909700),(1692,118780098020886115820675078),(1693,13134590743870720876585),(1695,103366957998189880329822233),(1697,84628054247696038992486420),(1699,12886425653),(1700,99517815881786),(1701,84628054184644544429211665),(1704,125906229543085),(1707,4464598510128710705188),(1708,881516070650809631075870474260),(1709,17047175324),(1710,1148524020402397354),(1711,11437512782895236112425),(1713,104466155479194),(1714,7859177755599434850368),(1716,10920981423135710715909),(1717,1531271707766267929),(1718,13577380161130309460009),(1723,864791745782644800),(1725,99517144998021),(1732,105563585773627),(1734,564565947767651419570452988041),(1735,17114579007),(1742,105563317248024),(1743,125904282460184),(1744,100617260679327),(1751,14020102023849356075100),(1752,106115422937254),(1756,106115422937258),(1759,3800421132487614603289),(1765,206716776947767),(1766,16644055105),(1772,206716307161153),(1773,84628054382809525573066757),(1774,126035239547747304305500180),(1777,881516071130456509336536031252),(1778,8449599694786998206597),(1783,1896081971160588324),(1784,113945981351601012558438420),(1785,38690090826173314499256340),(1786,12544200349672429264915),(1787,126034243333491479996997637),(1788,762607638190789223736091680788),(1789,12550840468),(1790,1603343596529418276),(1791,959366238043398301),(1794,810740296265924657),(1795,136354743648365),(1796,105565330522165),(1797,207998410152006948694886785030),(1799,1396170314471628838),(1801,8154415749261861322805),(1802,126036014401079189015560277),(1804,99516809453721),(1808,11437512780695071825939),(1812,117110270763165),(1814,11437445230550092947478),(1815,1031427131153162388),(1823,10330901809197545078792),(1827,864790645600100416),(1829,111225898279995987971940361),(1835,116561655931021),(1836,124258908332215),(1839,990910679573217413),(1840,7084364968756828586048),(1841,105563585683484),(1842,12886179893),(1844,12886310965),(1847,17114521790),(1853,2048741273108432201362531124674568),(1866,1603338098971090985),(1870,136352327729205),(1873,13909241388481083113480),(1879,6896318882398371636432019523182612),(1881,9150616484391481917560),(1884,102265924034625),(1885,15168135315),(1886,99517413400709),(1888,10256772556582583205911),(1892,815246651652546713),(1893,12148047893),(1895,99516809420947),(1898,102816485113893),(1902,1144040211581444242),(1903,99517144924204),(1904,66497819940298878983766128),(1905,815244452360765552),(1907,102265856204840),(1914,12147007509),(1915,12618036868861838139465),(1916,1612353545167495235),(1919,9150400309959899422840),(1920,9150400309960637620344),(1921,124257364754602),(1925,10920801280799883444249),(1928,195720318328899),(1929,6899897530218219479152),(1936,13872528070710259261465),(1938,7971754532725210340484412470247428),(1940,206716307120181),(1942,842272647731814548),(1943,12544781313474604245012),(1949,99516809453652),(1952,64381978345502597952192540),(1961,9150544426797242687608),(1962,959369537115160733),(1968,968378385771700377),(1971,15168061595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d2096c3291c95 0x189423584b30dca 0x1adc09686530cae 0x12cc24e86c681eb) (w 0x16420a1c6b70c9a 0x13dc0a186510c4a 0xadc2ce8ef908ae 0xc641a087a50f06)) (q (w 0x534408873901ea 0x4b42ec80430002 0x27dc0dd880d0f32 0x19f45da880513c6) (w 0x1adc173822d04e6 0x4c40658086825b 0x1bfc09684551316 0x6ec00d80f50b26))) (q (q (w 0x27dc33586690086 0x1ce43cc82b70bb2 0x2014408880d13c6 0x2ed411682e7087a) (w 0x534139867d0d6e 0x1a2200dc0ab0002 0x21e33e86d7101a 0x28c1fd82690071)) (q (w 0x5cc06881748147 0x13440da89488157 0x372c40289e3194a 0x6c29786b7045a) (w 0x4742ec40cb8002 0x20341f089e30f32 0x32c41738087100a 0x9cc33e80cb0d7a)))) (q (q (q (w 0x26b4065c001029a 0x17642298bd081eb 0x2c42096c7530f16 0x13442ba812d1b1e) (w 0x6c29782730cfa 0x3d40008201068a 0x32e1e480cb128a 0x6c5428c5b05cd)) (q (w 0xfc416040f58196 0x6c4808e6f07b6 0x4c606580f511d6 0x104c28d821311dd) (w 0x1a3422989011216 0x27843c588050bb2 0x3d447581310ea6 0x32c00d82730cfa))) (q (q (w 0x47c11f89f68197 0xc4c152804d02e6 0xb9c04383db0842 0x6c2978273138e) (w 0x20da07ac0010402 0x1dfc36186e902f2 0x115c577811f01ba 0x11b470c817302ea)) (q (w 0xa94659821f009a 0x10c27a8313053e 0x19ac334859f0846 0x3be415b85d90d1a) (w 0x278436b878b100a 0x80407a87510ea6 0x6c29782730cfa 0x2522021c0cb0002))))) (q (q (q (q (w 0x4744d640cb87ba 0x20344f187990bb2 0x21c1f08dd9100a 0x9cc33e8b5305ce) (w 0x10c4a48001029a 0x38b408f82768087 0xf6c139867d025a 0x1ab418888f70aea)) (q (w 0x14bc02184d11cde 0x240200dc0010036 0x32c4548051077e 0xf6c13988110e72) (w 0x20141a689e11622 0x173c10d40438786 0x3b04380844680a3 0x21c028871a810f))) (q (q (w 0xe1c4a286371a42 0x534403881704e6 0xf9434e8c910086 0x2784383837b1622) (w 0x19f400d834d100a 0x80454a80b080a3 0x2272021c04300a2 0x1cfc028c8650256)) (q (w 0x1acc268853110be 0x26b431a8945010f 0xf0c1ed83c10012 0x221c4318d308163) (w 0x6c31b873904e6 0x51c2d089408197 0x21c444988eb067e 0xf0400480cb010e)))) (q (q (q (w 0x10c05883bf1a42 0x1ce400d86350786 0x201c40b8a691022 0x357c383880d0f32) (w 0xf941ed8273070e 0x32441a689e11622 0x19f41bd869d100a 0x130429185348087)) (q (w 0x21a058c93b127a 0x4ac05880cb8786 0x2c61e08009023e 0x2405880cb10e1) (w 0xf6c38386350782 0xd344f083871622 0x25a2058c80504e6 0x268c4ea81331e16))) (q (q (w 0xdec23e89ad067e 0x356c095899304e6 0x6c0588887130e 0x29a440887390736) (w 0xe1c4068799100e 0x32441a689e104e6 0x19f41bd869d100a 0xb403c40b18086)) (q (w 0x13cc0b6847f017e 0xfb423e81090ad2 0xb4379888c805b 0x1e6209820107da) (w 0x24ec44981f50059 0x47c14a83bf00f2 0xd3440289e1070e 0x1c1c02180b10786)))))) (q (q (q (q (q (w 0x19f440289e104e6 0xc5c2248012805b 0x10e3fd8a5514c6 0x207a03cc15710d5) (w 0x7c00440b1937e 0x32e0da8b96803f 0x196a07ac2e30011 0xbf4567411d8d6e)) (q (w 0xb1c004412d85f6 0x4ce0bd89aa8263 0x308c5338d7b103d 0x98c25b801c8287) (w 0x6d616b898282f3 0x1e1a106ca231dc5 0x24c41dd840d14a2 0xf5434288a5175e))) (q (q (w 0x263c5a189648437 0x229407685db15a2 0x86c47e81b50286 0x259469f89168287) (w 0x176c56881ef131e 0x1e9c3d881b51066 0x2b5c4cf41438286 0x1a1409941438286)) (q (w 0x50e0a181339106 0x25143428d0b0265 0x3b8c1bc41438286 0x83479d41b594aa) (w 0x8362c2800883df 0x6d61e481b511f9 0x295c771813516f5 0x25140f98ec91c32)))) (q (q (q (w 0xf4c47e4135836a 0x29445bd4135826a 0x4d60da8945026a 0x23f408280f90161) (w 0x2512058c135020e 0xbd209ac8fd0792 0x27841e5892f1e5a 0x260c08a803b100a)) (q (w 0x19f41e488fd0006 0x220c0a189ab0a32 0x11f40cb898f0162 0x220c0018983022a) (w 0x25141e488fd0162 0x2a5c1fc8aec8077 0x38a448b4143928a 0xc01d88fd1306))) (q (q (w 0x220c0a1840d0792 0x7bc4c1403b8162 0x6d61e08c308287 0x6d60da8baf125d) (w 0x25141e4814311f9 0x25120a1c4cd036a 0x50c4c18003012a 0x26b405888830076)) (q (w 0x22941e1892e8077 0xf5447e40958076 0x50e109898e8163 0x2c601d80b11149) (w 0x229412683d70011 0x2c404a86c10076 0x2561eb88a48077 0x59a058c1eb0011))))) (q (q (q (q (w 0x82a0b3c10f07da 0x255c42d899f0876 0x6d633e803b1186 0x240da85a50361) (w 0xf0c1eb8615085a 0x27346ee8df509c2 0x1a2c402880713c2 0x1584076867d0a3e)) (q (w 0x6d6530892e8363 0x2f5c4c784d10786 0xc4a28807139a 0x2640d889c701da) (w 0x2620d8c9830cfa 0x13c36141eb8cfa 0x11641d8877f02ba 0x2bdc5dc834f06a2))) (q (q (w 0x1b7440287b10256 0x216c23281431022 0xec461851f12ae 0x50e00189450cfa) (w 0x33a0dac34d0369 0xf6c1f1841f09fe 0x149473740cf89aa 0x147c4ab80cf014e)) (q (w 0xec461805b0cfa 0xc4a284d1036a 0x38e0718ba2819f 0x2f2423b855b05f1) (w 0x7ec26880cf086a 0x20144f08003128a 0x1e3440389cd0e72 0x259402d80e3101e)))) (q (q (q (w 0x204436e88a50286 0xec46181b103d6 0x306a067c9830a3e 0x15c40018945036a) (w 0x1ec4067898f1056 0x260c0f5880513c2 0x50e7898ee0819f 0x230c4cf8bb70141)) (q (w 0x26b20d8c67d0076 0xf8c18340cf819e 0x38b418f83150d92 0x1d2c7858c110452) (w 0x6d6139805b0ef2 0x115c41581bf07cd 0xc335834d0bae 0x6fe17e87650efe))) (q (q (w 0x49c158831f0119 0x1b0c17e81bf070e 0x8841398e210452 0x175c0958456811b) (w 0x1dfc0468e0f0702 0x388411482210d86 0x1cec0df408d84e6 0x13c0248e2d070e)) (q (w 0x23415188c1011e 0x1ec400d851f036a 0x204439c86dd13c6 0x26440289e11c42) (w 0x1b0a027c67d04e6 0xd3c0df8d3906a6 0x2361398e21070e 0x376c65980af012d))))))) (q (q (q (q (q (q (w 0x14ac3c841b58006 0x2bc0b080dd0f9e 0x1542eb82a508a6 0x1c3c024899f0412) (w 0x263c09081b50392 0xbf4046812b024e 0xdec28f814d06d2 0x1b744f187b10036)) (q (w 0x278471088110e72 0x19f41398099100a 0xec461804f0012 0x2594001885b12ae) (w 0xbcc0da86c28093 0x49c22b814f0efe 0xe041a785d70256 0x147c0248b111c1e))) (q (q (w 0x1ce436e89e30036 0x20144f08e211022 0x13c33e82730132 0x216c4ab803b1186) (w 0xab421980cc8093 0x28e43e7408d94d2 0x2cdc23b80dd085a 0x2ce02d80af0166)) (q (w 0x25c09383e31c59 0xbcc046899f0166 0x1de47858227043e 0x24024846500b6) (w 0x1b7439c878d009e 0x2044403880f13c2 0x9cc00d8099100a 0x255c42d867d019e)))) (q (q (q (w 0xec461851f0d0a 0x1372024c9830006 0x67c452408d82b2 0x260c00189450ac2) (w 0x271a059c049122e 0x16c40598ddd122a 0x216c10f8ecb011a 0x37dc53489cd12ae)) (q (w 0x245c1ab8d51133e 0x147c00189450092 0x260c33c8099100e 0x37d2046c03b1186) (w 0x255c42d85810166 0x2ce4c189cd0a3e 0x33614f808f0659 0x1d04059826d0baa))) (q (q (w 0x255c765819d090a 0x204439c880513c6 0x186c28f8df70b2e 0x29a40468ae90c52) (w 0x230c33c8099100e 0x246a8899f0076 0xc024891706ae 0x230406640b39306)) (q (w 0x16043a0826d0baa 0x207c0648679090a 0x18a4059824704b2 0x37dc0468ae90c36) (w 0x246a8899f0b2e 0xc28f895710b6 0x278c024891706ae 0x29a44088739100a))))) (q (q (q (q (w 0x260c33c8099100e 0x252046c03b1186 0xd5c53183730ee2 0x23474a899f012b) (w 0x19e404c880714d2 0x12448b803b1186 0x58c14f408d9306 0x36c41158267051a)) (q (w 0x2294497899f07d6 0x1ce41eb83c1012a 0x251401d88c31022 0x2f2c66c40958006) (w 0x24ba059ccdd06ae 0x25436280b30782 0x2204ac003128a 0x23404a80b3833e))) (q (q (w 0xc4a28049122e 0xa343ba40cd9306 0x263c1878964819f 0x22942b08d6b055a) (w 0x216c40389cd019a 0x246a8899f12ae 0x245c1ab808d012a 0x260c00189450092)) (q (w 0x3372046c03b1186 0x2561fb8cd9048a 0x245c1ab808d0d8a 0x260c00189450092) (w 0x23602a8cd08093 0x295475e8a8f103d 0x29a470a8844819b 0x1bac647898e8243)))) (q (q (q (w 0x1bbc4a286870cf6 0x320a0a7c189122e 0x78c48b41598402 0x271c35c894502b2) (w 0xe3c441414f829e 0x1494301874c82c7 0x263c12b81d10b16 0x84c29d842d0876)) (q (w 0x3a544b28cbb0b72 0x19f40d88bb70456 0x2a5405189170012 0x8044ab885b02b2) (w 0x26b401d88c3133e 0x273440287b102c6 0x220c0a7880714d2 0x7d42a381428147))) (q (q (w 0xee449783cf114a 0x28c4a283cd0012 0x3408540a39106 0x3d8404f8b17128a) (w 0x6a04fc03b06ae 0x42e01d88c30f2a 0x1344085845d15f1 0xee4029892e8217)) (q (w 0x245c4d6810b09a2 0x2594288898f013e 0x260c051850d0a36 0x263c1db80491106) (w 0x28c28d851112ca 0x2a024c9830092 0xa341c989df07ea 0x1dc451480d109a6)))))) (q (q (q (q (q (w 0xcc62f820f103e 0x176c01d8ca318a6 0x1a5413183570d26 0xc4a280491356) (w 0x26ac4c1817b1106 0x2edc560400b8092 0x2e8454a83130012 0x37407688a503f6)) (q (w 0x2dc4cf84330c72 0x259425d812b00b6 0x98c16a898f1106 0x230c34a85db0a1a) (w 0x4ca019c9170076 0x2c01989450006 0x1244d58983135a 0xce19c80088017))) (q (q (w 0x22029c24d0011 0x964004409f866e 0x34612380088147 0x22085c24f0011) (w 0xb94004413385d6 0x53e17480088287 0x2120acc2d10599 0xcd4004408585a2)) (q (w 0x626164800882c7 0x22041c0830011 0xb84004419f8662 0x6d616e80088363) (w 0x22040c0810011 0x2a4400441bf94a6 0x74656680088393 0x220cdc19b0011)))) (q (q (q (w 0x217c00441e38f96 0x7be5fa800883d7 0x22104c2d1197d 0x2a54004420b9aa2) (w 0x86e16882ca841f 0x22110c9810011 0x1f3c00442279bfe 0x8b671780088453)) (q (w 0x39a211ecab30011 0xb44561423f85a2 0x9367808008848f 0x22127cb990011) (w 0x338c004423b8476 0x966168876e84af 0x22136c2d10e05 0xb444ef42778eba))) (q (q (w 0xa765fb80088533 0x22151c4e90011 0x171400442ad9086 0xae65cd8008856f) (w 0x22160c6130011 0x3af400441fd83fa 0xb265278008858f 0x22134c2d104d1)) (q (w 0x227c00442cb8cba 0xb762c78008859b 0x2216fc2df0011 0x1da4004417d82fa) (w 0x866168821885c3 0x22031c0630011 0x3340044087810e 0x33614c8ece8013))))) (q (q (q (q (w 0x224a168c3b91b11 0xb961e182e3828e 0xb5c34a826313cd 0xd7405187e285cf) (w 0xba6208837306f2 0x2dc0958e7b1345 0xbae02d84bb1236 0xbfc51480cf18bd)) (q (w 0xba406e82eb06ae 0x98c4c98411110e 0x1a542ed89870a1a 0x2524463896905ae) (w 0x33e16982e70a7a 0x33e06782e1041d 0x2192173c3631281 0x24c2174c871079e))) (q (q (w 0x51c342835905a2 0xde416b80cf008e 0x1b6c6b5414786e2 0x2d2461187d51126) (w 0x24f449b88030c3e 0xba2168c003128a 0xb9c16888151846 0x51c10f825b0146)) (q (w 0x11c1ce82d504c6 0x33c16b86950822 0x28e05188f0819f 0x21920a3c10f17fd) (w 0xdda168c8971626 0x13c4051c1c90146 0xb9c4bf42e99712 0x2434001886c85cf)))) (q (q (q (w 0x39426d42eb920a 0x19f43e342f3897a 0xbe601d88c285eb 0x257a17bc3f705ed) (w 0x19217ec8750006 0x33c07840658a02 0x25a2187c3bf0782 0xc5648d88c71b7e)) (q (w 0x1f8a18fc1fb0359 0xca608b81030822 0xcb61ae81030451 0xa9427f8c611235) (w 0x256c39c853d118e 0xf4c0588c088663 0x342c0bd88648163 0xcd609e88930d0a))) (q (q (w 0xdbc6358af50d55 0xcde4e08a69102e 0x73e53081cf0a11 0x14c43ba81eb17d9) (w 0xbda19cca611082 0xfdc08f8397138a 0x2c4c0798c4b18b2 0xb5c1ce889b113a)) (q (w 0x225c02d850d03da 0x1a542fc83351112 0x219402588a90d26 0xbdc0c3889285ef) (w 0x18942c0418790ca 0x5ec0c342f78c32 0x2c60588e64830f 0x22244328d2d03bd)))))))) (q (q (q (q (q (q (q (w 0x19c44b433f866a 0x61c45080b1067e 0x2d3c18987888163 0x2e0444780b11812) (w 0x399445488a50c3e 0xcd444481871142 0x2c673288a9122a 0x1cc45348c2d03bd)) (q (w 0x229405880f1019e 0x16c60683351112 0x17cc44b817b10ca 0x33c45283210d26) (w 0xcd444480b101e2 0x11943008692830f 0x61e19a81870b5a 0x61e0c382d3112d))) (q (q (w 0xe7416880650289 0x5ec34986950bf2 0x33c19a88891152 0x61c45080b101e2) (w 0x1960c388a10096 0x27bc1f9819f0835 0x191c57440b185fe 0x142445441458036)) (q (w 0x2ff444741878c6a 0x20144f083db07d6 0x77e03288a715de 0x15f2057c0af0cb1) (w 0x2b1c2c142d186d2 0x137a17fc35f1b72 0xdb43548625087e 0xa9414f8cb317f2)))) (q (q (q (w 0x1adc1628d3b00b2 0x21c0a68ec1114a 0xf9c3b3877b0dfa 0x18d409681bb09f2) (w 0x6c139815317fa 0x209445482ff111e 0x1ce440289e1081a 0x201c53489cd1022)) (q (w 0x229c577880d0f32 0x224444481df00ca 0x144447408785a2 0xfc43ba8e6f03a2) (w 0x56c16888911152 0x204436e81d50a3e 0x80443280f315de 0x21c03288a7041a))) (q (q (w 0x2bcc453408787a6 0x120444841bb80ca 0x77e100820f0782 0x13c44882e10539) (w 0x181c44a8825005a 0x19445381df10ca 0x354444402d8376 0xd5c04a402d805a)) (q (w 0x21c446802d111e 0x1d84223402d9152 0x187c452404f87b2 0x884163818a810f) (w 0x256200888d1ac6 0x2234043824f1141 0x224c1e483cd004e 0x13444544027805a))))) (q (q (q (q (w 0x22842ff87d2810f 0xee4448888d049e 0x19445386b9004e 0xf240168893079a) (w 0x22a2013c02d1126 0x1aa45b8402d8936 0x35628f80f31bf2 0x29a4376862b1a5d)) (q (w 0x3b3c3f6418b902e 0x77e29881ea8377 0xfc4100819b0d62 0x224c1e983bf1122) (w 0x83603288a70792 0x1dd41e981eb0335 0x9c35888410a62 0x2244001889307e2))) (q (q (w 0x229c1068865077e 0x378a106c8a900ca 0x29a44e68b491dea 0xf0410c8890858b) (w 0xb8645483cd1126 0x1dd435881df17d9 0x77e6ae813107e2 0xb840138785041d)) (q (w 0x83c1dc8892841f 0x21c2c5889c85ff 0x229c44a88250ae2 0x52a043c02700ca) (w 0x15a40b980ab0112 0xc2447b840500de 0x12b4043830b0d6a 0xe2432986590c6a)))) (q (q (q (w 0x1ec435b83271976 0x20343cc8a69100a 0x14ec4478359004e 0x201c30f82c5112e) (w 0x229c452820d111a 0x1be001886500ca 0x222402982ad0375 0x93c16388a100de)) (q (w 0x1944538aef004e 0xbfc4488095111a 0x83c449800310ca 0x9e454820d05c2) (w 0x170a037c1891e05 0x33b47054087876a 0x196465d8dfd0cb6 0x127448940898c3e))) (q (q (w 0xf3444940958952 0x5ce2618e588157 0x22320ddc35b1469 0xb7444d420d9cc6) (w 0x2ae055820d004e 0x9c44d81031e81 0x43c54083168207 0x2c9a106c4430a7e)) (q (w 0x1fb44488189108e 0x14fc08680fd077e 0x9c44d820d111a 0x9c261889a841b) (w 0x223c260865e841f 0x19f444685a5113a 0x229c0f686790cf6 0xbfe013889b00ca)))))) (q (q (q (q (q (w 0x1fb210cc2190671 0x6ec33b81030526 0x2bbc40388170986 0x1a742d28065114e) (w 0x22441e0832d04b6 0x302444680271136 0x6ee45480ab0432 0x1440ea851902b5)) (q (w 0x374106841d10ca 0x110c195820f09de 0x2bbc40886dd0156 0x9c44d8065114e) (w 0x2222028c88f113a 0x8040f786c7164a 0x1ac54c8865012a 0x14444b8c4b0a2a))) (q (q (w 0x39bc24d889d111e 0x2ac013889507e2 0x203c3c6880513c6 0x6ec17082ff15de) (w 0x1464548065114e 0x6a016c02d0375 0x229c0558889030e 0x22a200dc88f00ca)) (q (w 0x50c098877517da 0xb400d825102c6 0x6ec05580510c2a 0xb742be401b85c2) (w 0x9c44d801b1122 0x98200dc8a505c2 0x1e64407878d1892 0x6a016c42d101a)))) (q (q (q (w 0x6e03288a715e6 0x194c17782f1159d 0x4f40554051825a 0x51410c80aa80d7) (w 0x29a45c082d11122 0x22844528739100e 0x204403588890036 0x22a403288a715de)) (q (w 0x30f418c827a812b 0x1b0c3bb87271952 0x5a40f1412d81c2 0xdbc011812d10ca) (w 0x1a8c24f866b066e 0x196c65d85b507d6 0x34ec30f8dfd1812 0x226c44a88250d6e))) (q (q (w 0x1ce450380ab004e 0x2bbc4038a691022 0x19445388a1114a 0x6c0358b811112) (w 0x8e1e98095111e 0x3374133889905b9 0x1ce405580271136 0x1944538aef1022)) (q (w 0x2234452801b1142 0xb7204ac8a90046 0x222404a888f08ce 0x8c44686b700d6) (w 0x226c00d88a1114a 0x6e03288a7004e 0x8e30f8561117d 0x6cc65d872d04f5))))) (q (q (q (q (w 0x1ce45348899011e 0x188c1158811100e 0x1fd432986cd004f 0x188c19082650fa6) (w 0x2fe425940658456 0x99c18986590542 0x36c420c879f135a 0x24cc0fd848507d6)) (q (w 0xf042ae801b0866 0x6cc0c583d70b72 0x1ce44ad822b0c56 0x1e644038a691022) (w 0xa8c443406b901a 0xf0c09089330a3e 0x187c059801b0ac2 0x26b4366806b100e))) (q (q (w 0x5541eb810280d7 0x268c1058a631946 0x1ae4e3835700d6 0x1ee03d830f01b1) (w 0x261c4b48bdd1859 0x8ac34a82d705aa 0x14f446389ad0642 0xc5204ac9af019e)) (q (w 0x12c4c982d500f6 0x14f44a485db0d2a 0x1ec16b89e680f7 0x26bc0a680951346) (w 0x119a03dc9af0d22 0x22415340958d7a 0x7f4009821f0192 0x6c49982271eaa)))) (q (q (q (w 0x29a43cc83cf0772 0x2044403880d0e72 0xc9c26688610d9a 0x26b435e853d118e) (w 0x254032408980f6 0x13344d686bd0112 0x22629e88c700f6 0x2fe431f843b1661)) (q (w 0xc311842f0b72 0x9bc4d681b30456 0x1e6414f8b0b054e 0x201c406873914d2) (w 0x1ec232887d1022 0xc443802b1236 0xc741158089130e 0x268c5a9853d118e))) (q (q (w 0xb34443402b80f6 0x268c04489870006 0x36ba015c02b0113 0x1a7404ac9ad138e) (w 0x201c40b817d1266 0x1f8a055c07b0d9a 0x147c0c48887058e 0x8c06482f30aa2)) (q (w 0x29a44e6895b10c2 0x231c3668807102e 0x6c2ad807b0a7a 0x271c6ad885106b2) (w 0x156c03d80ab135a 0x261c1948ca28157 0x1ec29e88c700d6 0x23c41958bb08167))))))) (q (q (q (q (q (q (w 0x48c37440c98156 0x64433586690b02 0x16cc24b82310ac6 0x13ac2168dfd1a6e) (w 0x271c30f832b0986 0x6c44380dd135a 0x81411382cb0392 0x205c534895b10c2)) (q (w 0x14f446386cd100e 0x111417440d980f6 0x2ac06c80c9022e 0x6a064c0b31236) (w 0x141e180d983f6 0x271c29e88c71266 0xbcc011410380f6 0x40c0be801b0ac2))) (q (q (w 0x221c28f89ad138e 0x29a44e6895b10c2 0x231c3668807102e 0x40e4c3807b0a7a) (w 0x252405580c9059a 0x81c181816e8157 0x7ec08380c98a76 0x135415883048243)) (q (w 0x147c45c89c7012a 0x10ec0908887011a 0x2d5c4a4895b10c2 0x1b7440289e11236) (w 0x6cc40b88110e72 0x19ac11585b91976 0x201c5348c630cc6 0x1ec055862b0d9a)))) (q (q (q (w 0x119a04ac53d118e 0x14f446389ad138e 0x246c04a812180f6 0x25601589a30156) (w 0x254714806b130d 0x252403d853d118e 0xf5c00d40958056 0x268c01580ab012a)) (q (w 0x196c76a8d5a8057 0x1ec174855b08fa 0x231c0908064812b 0x1ec4e389ad0a7a) (w 0x170418c833080cb 0x6c093812303b6 0x37408a8b1f166e 0x256c2168437012a))) (q (q (w 0x32ec4e388110dba 0x201c53489ad0c3e 0xac4b4805b0d9a 0x14f4463807b00ca) (w 0x6a055c9a3099a 0x37408a8b37032a 0xc418f8d5a8243 0x156c0908095172a)) (q (w 0x2ac6fe881b043e 0x2f9403280b31236 0xac4b489a3110e 0x201c53488110dba) (w 0x133429e88c70d9a 0x19603d89c7135a 0x19603283ed1935 0x40a04ac62b0141))))) (q (q (q (q (w 0x6c2ad821f1c32 0x21842af862d0b72 0x201c53489cd12b6 0x146c4d184330d9a) (w 0xac4b4807b130e 0x1ac5ab80951092 0x25a44d18065130e 0x1ec29e88c70056)) (q (w 0xdcc2088a0e8057 0x25241e6808880cb 0x295476e402b8056 0x55400d40898056) (w 0x288c1d140958056 0x261c49986c114c6 0xac059806b0782 0x1ae03d853d118e))) (q (q (w 0x25401583d704b5 0xa5c5878b1e8157 0x130c2a280c112d2 0x1ac48d80ab0aa6) (w 0xac0448887138e 0x356c29e88c700f6 0x1292059c095031e 0x348430c80010c76)) (q (w 0x2df46ee8ccf01b6 0x147c2b080ed1a86 0x246c05580b3130e 0x221c4d689c700d6) (w 0x204436e802b0112 0x1b344038817139a 0x25403d853d118e 0x2402000c095104e)))) (q (q (q (w 0x31a2000c0010196 0x23dc0ba816f00da 0x1ae23e801a8057 0x21da036c23d0035) (w 0x88c13589c31a32 0x14ac2b3879a80f7 0x256084801a8113 0x7e6a3801f1cc9)) (q (w 0x2055c1f50035 0x115424440b3955e 0x32e1ad87428183 0x206dc1150035) (w 0x22c4456810383be 0x4261e183d707aa 0x3d2090c1ed1985 0x2e32093c2c10216))) (q (q (w 0x2512096c6310742 0x209ec31d0412 0x4096814383fe 0x2096c10503ea) (w 0x1ac400041458a4e 0x5a670988ea82ab 0xd9c1b2812d0025 0x5be1e988ea825b)) (q (w 0x24f2078c0f111fd 0xbf449b417d86c2 0x22cc00188ba830f 0x1eec0cb81488317) (w 0x147c37b41498386 0x1dd40e788408323 0x20cac3f10902 0xd6457041bb9216)))))) (q (q (q (q (q (w 0x4545c541c387e2 0xf0c10f842d0036 0x187c3e985970b66 0x201c534840f1316) (w 0x5340e18927103a 0xa4428c850d0d6e 0x53403c851f0826 0x89208ac3690002)) (q (w 0xfc47378a090a1a 0x4544c741c3829a 0x53450481a11082 0x6442a285190a1a) (w 0x14640e18c28822b 0x4560a6811500f2 0x180c35941918426 0x30c2ba85250eea))) (q (q (w 0x349c48584610a8a 0x143408a84d10322 0x64614685e4822b 0x118402e83c900f1) (w 0x408a890b126e 0x15140a68a091a4e 0x2c8c07a405d9a4e 0x6a03cc1bf02c6)) (q (w 0x12409a40f58a8e 0x6861e08930822b 0x6fe2d3824b14fd 0x6a0e1ca631dfd) (w 0x100400041ad835a 0x76e1e18930839f 0x77e12682c70579 0x26a0f1c3a70035)))) (q (q (q (w 0x26e08784c307da 0x28e2768a9d0145 0x20f7c5090001 0xf242094195832a) (w 0x2ba411b872283eb 0xa5410282ad0b2e 0x10443b883483f7 0x2454000403f807e)) (q (w 0xfa412283928083 0x4b400d41ff86ae 0x2096c9f3079e 0x7d2102c6350e9a) (w 0x6a103c0030a8a 0x13d422f402f805e 0x782104c3b315b2 0x1a20f0c5190256))) (q (q (w 0x24ea034c5a500ea 0x2e425b420b83ea 0x176290805c841b 0x23520efc0cf03bd) (w 0x1694218420f8a76 0x86628787b68427 0x2922111c521166d 0xef473242258cf6)) (q (w 0x28633e80a0844f 0x4fa118c5130dbd 0x157420a413f8412 0x7e11f801e8413) (w 0xbd2060c67f0181 0x113c79242378a32 0x91628d8eae847b 0x399205bc37b016d))))) (q (q (q (q (w 0x1a0c0f0424d871a 0x9863418af683c3 0xec2054cc6f0151 0x8bc19b42658d06) (w 0xa461fb800084f7 0x2150c3f10001 0x102400042a38c06 0xb3620380008597)) (q (w 0x2168c3f90001 0x101400042d787f6 0xb86201800085bb 0x2177c6b30001) (w 0x1ab400042f18d5e 0x6060c0801a8003 0x6a0c1c1830035 0x61400d417f82fe))) (q (q (w 0x41e083801a830b 0x6a07fc0ff0035 0x3e400d41018202 0x7ce0f9801a81f3) (w 0x6a0f8c1f10035 0x44400d41f783ee 0x44e089801a8223 0x6a082c1050035)) (q (w 0x20400d40838106 0x79e0f3801a8103 0x6a0fcc1f90035 0x69c00d41e983d2) (w 0x6ae0d5801a834f 0x6a0d2c1a50035 0x68c00d41a98352 0x6360c7818c8037)))) (q (q (q (w 0x200a08cc18f0231 0x8620c7c10501f2 0xe7462e41a38c46 0x36841ca82bf0d2a) (w 0x99c139890506ae 0xa9410f804b0433 0xbce02d814d187a 0x176c49e89eb19e5)) (q (w 0x159c77b893c85eb 0x18d400082ff8ae2 0x3c4025821905ea 0x278c6848937047e) (w 0x534342872f0f62 0x8fc17980f08433 0x4f43428d09126e 0x54423942198432))) (q (q (w 0x147422a86450346 0x2d343ea878d0866 0x176c49e41518c46 0x33c4a2894102a2) (w 0x1b9a0a8c33b126e 0x97c12585bb0372 0x2dc48282bf0d26 0x68e19d85db127a)) (q (w 0x862179c5670a05 0x2dc4828a290496 0x2cec2ed81a3127a 0x54449b833b019e) (w 0x179c0aa40b7852a 0x2b5c45941a38002 0x2de1698151016e 0x54608880ff1005))))))))) (q (q (q (q (q (q (q (q (w 0x2502033c067126d 0x341419d42198096 0x22cc09e82590c46 0x250406780b71066) (w 0x19e05b8067128a 0x19e03380b70095 0x2de05282c10565 0x1c425a8081018d)) (q (w 0x24f4322883280e3 0x23ac4a280f30bb6 0x2504568893700ce 0x2a2063c33b15ae) (w 0x2a61588aeb18ca 0xac62b381cf02a9 0x16d425380610a99 0x1d243d889d1192e))) (q (q (w 0x34b411781ed0e8a 0x6dc56f40618a26 0x102c094830702b6 0x1fd425982bb0d4e) (w 0x1ec436e819d0db6 0x1f343eb87d50fa2 0xd245f085b50f42 0xdbc48283430cd6)) (q (w 0x10ec21c806116ee 0x24d441e85130fb2 0x34b4079822f03da 0x22cc4a2806711d6) (w 0xac44824061818e 0x23ac1a38345123a 0x325c543412980ce 0x4a41b7874913a2)))) (q (q (q (w 0x8bc16a8061127a 0x22cc696893701e6 0x187c03388eb018e 0x9344754061928a) (w 0x186030887100ce 0x862094c5570755 0x4a433b415b80c2 0x18468489408253)) (q (w 0x6de0e78128833b 0xe745ce421986be 0xefc10c891c849b 0xbba10cc06711d6) (w 0x8142ec42b18c6a 0x93449e84551dee 0x2ff40a983db023e 0x7b43a887db0f66))) (q (q (w 0x118449b806711d6 0x56c06388b304e6 0x5b406e85cc82a7 0x5e42ba80bf0ab6) (w 0x13e200ec263003a 0x2ff402c8271077e 0x1ed43ab87390f16 0x20f400e82ff0f72)) (q (w 0x47c0a989cd03da 0x9cc22a8b0d025e 0x36fc43880ab128a 0xf5406388b302b6) (w 0x23ac1a289370a1e 0x131c179401d80ce 0x674230801d127a 0x7610c890502b6))))) (q (q (q (q (w 0x247408f81cf1479 0x36fc1df837d120a 0x7b4179893d08aa 0x1194230801d0ce2) (w 0x19c47580f302b6 0xcec06388b300b6 0x1660c08802803b 0x1844a0801d0c41)) (q (w 0x741aa820a803b 0x1861eb806a803b 0x1a52033c5171749 0x6141d7401d803a) (w 0x1ac27940bf8312 0x73c17840c7812a 0x54e2a28a5e825f 0x40608081131005))) (q (q (w 0x24f20adc1450345 0x2040d64045808a 0x2040d4415182a2 0x1c8c1eb80da82f3) (w 0x16cc10f802506ee 0x19ac1a783511aae 0x29a430f82370a32 0x9633e8bb5100e)) (q (w 0x16cc1cf82c511d5 0x2734534884d0412 0x1adc41e868f100e 0x744a3851b0c3e) (w 0x9da0c4c9410866 0x1ea209dc13b02ca 0x2cac08788eb0776 0x4ec1ca41659aca)))) (q (q (q (w 0x35946bb827d02ca 0x2fc48e413b821a 0x5960f98422817f 0x197a0cec29102a9) (w 0x14bc0a541a38b4a 0x2920b5c17502d6 0x108a0f9c2d705a2 0x37c4790420581b2)) (q (w 0x148c00b42198a3e 0x349c28d8874802f 0x98e1a68236849b 0x7d2000c5670001) (w 0xc40d641f58006 0x36c03580a284e3 0x36c0358b8e84e7 0x9f613880c684ef))) (q (q (w 0x4a159c1810755 0xea215dc4c90c92 0x4140d642c58262 0xf2447a42d38106) (w 0xd9440042d5927a 0xbd64f682f386ce 0x381402d8c6d13b5 0x111409388ef115a)) (q (w 0x2e240ea81c1074a 0x44c40881ad0356 0xf3c04180030416 0x27cc1af88e7048e) (w 0x4d40ab83ff05ea 0x1ac1e480f1081a 0x1034001820b079e 0x7540ee81ac8357)))))) (q (q (q (q (q (w 0x6ac1ac892e8383 0x1c7c392827883bb 0x166c39182391c42 0xc6c64e8dfd0b2e) (w 0x10b400c83c903ba 0x247c41c80310382 0x20144f089030cfa 0x201c53488110ee6)) (q (w 0x24c45c48445189a 0xd5c5078de51256 0x19d472f850d06b2 0x6ac1ad835d0026) (w 0x6620680030416 0x4ac2298017124d 0x6402d815f08e6 0x204440786dd0f1a))) (q (q (w 0xee44908903189a 0x397c286835706b2 0xf340e0842d0cea 0x37945c484450062) (w 0x283c0a6835d0026 0xd6c20680030416 0x33c6e640178356 0x81c1e680170356)) (q (w 0x662b38154802f 0x240a0d5c52d14d9 0x41c1bc41c18782 0x81e04080a483bb) (w 0xb9a13cc17f0755 0x6a17ac10701b6 0xb1200dc081030a 0xb7413c42c585c2)))) (q (q (q (w 0x2940f8801a84f3 0xd6416282f504f2 0x6e1e7840d05ce 0x6c173c3b91255) (w 0x6c1ae80648037 0x1f940fe82e685ff 0x103417a81c905fe 0x6e1e683cf0036)) (q (w 0xf1c4d4828d1285 0xea410d8390851b 0xb341c8421b839e 0xbd61e0892a85cf) (w 0x55217fc1cf0725 0xa8417a430387b6 0x80e1018c4e85eb 0xbd600d82f51281))) (q (q (w 0x107413483ef05e1 0x250417a87970836 0x67c3ba42698036 0x1dd217ac41b083a) (w 0xb4600d894105a2 0x108c019c03303e5 0x250413482f505a2 0x7dc052401b8036)) (q (w 0x7fe14881fe83ef 0x4ac34689e9070d 0x9c2134c67d0a32 0x9cc03582e90656) (w 0x3d4002427181b6 0xc1e1ac82c485a3 0x322184c2a305e1 0x2f455640c98402))))) (q (q (q (q (w 0xc2e1508154817b 0x572187c1f302a9 0x1b741a2826100b6 0x49a0aec0f31022) (w 0x23e2093c00f059e 0xa7218ac01b0792 0xc5618a894101b2 0x24ac00d83bf11f1)) (q (w 0x25413e4315862a 0x107213ec06b07da 0xc52019c4230066 0xc5600d88f907a6) (w 0x107218bc4790af1 0xc7606c831b8542 0xe4408f82670181 0x3061af81cf05fe))) (q (q (w 0xc5400d83d511f1 0xbfe16e80a48037 0xf2400e43118622 0xf344a343159d3a) (w 0xc5407881df02f6 0x4742ad822682f7 0x2ac00d8945045e 0x13a18ac8b302f6)) (q (w 0x1aac57f84390d3a 0x13e40b8a691a6e 0xde409b80d11005 0x292014c029058e) (w 0xbbc2f481cb061a 0x120c23d86510c6a 0x5b42b88579095a 0x20f449e8c070b16)))) (q (q (q (w 0x241449b853b126a 0x4e40e4880281a3 0x24dc29d802901a2 0xad431b858081a3) (w 0x20c0688597087a 0x1a8c0d681a70102 0x2ac027855b0aba 0x1ec433e8935107a)) (q (w 0xe244068799100a 0x372c4038a691976 0x24dc29d8029120a 0x187c35b88eb020e) (w 0x9c4105801b0312 0x301a014c0ab11d6 0x3462ba816d0ace 0x5ec18a80291289))) (q (q (w 0xaa422040299166 0x24dc2ad87f50a76 0x1adc0c4811d1bde 0x4de00d80ab128a) (w 0x119c4758ca31209 0x2544a283d30d6e 0xa412c81370416 0xa60bd801b1166)) (q (w 0x9e416282070359 0x156c66d812d026f 0x18445a483b901ba 0x1bbc4038a69109a) (w 0xf2447784330a36 0x1bba09cc01b0c3e 0x187c28d8b4914de 0xc1c13c80a48397))))))) (q (q (q (q (q (q (w 0x35240e58921040f 0x6b41dc80810106 0x41c674811d0ab6 0x200209cc01b0272) (w 0x27cc0e5c06d0302 0x3d40d681a70106 0xad601483c90156 0x3e4400806d13e5)) (q (w 0xa41e482b5020a 0x1fd41548658820b 0x1ae408e8def0ab6 0x41c674861f064e) (w 0x45409c853b020a 0x6c26680290156 0x1c7c11c410582f6 0x842cd839f092a))) (q (q (w 0x32744268021892e 0x133408a8bc51692 0x27345348829116a 0x4e628d801b0866) (w 0x378c2dc80210b65 0x4e2010c51b0866 0x146c34788070412 0xa435c801b116e)) (q (w 0x6b209cc10502f6 0x204331823993ea 0x29a440b82070b6a 0x33ec773880706b2) (w 0xa3412142a98d72 0xaa4457800d06f2 0x33a408386b90fa6 0x2f140558ab9020e)))) (q (q (q (w 0x13340828139022a 0x36014817b0036 0xfb413980950569 0xa41e6800d0416) (w 0x7600e8946801b 0x77c014c3c901e1 0x22140678028820b 0x5ee00e81398006)) (q (w 0xc9c2dc8bdd12cd 0x381c195821f085a 0xde417488851356 0x7406d80cf0146) (w 0x6c0bd820b00d6 0xa6006801d0052 0x117c30489511951 0x3bc291832b0eee))) (q (q (w 0x82c2ca866b04f6 0x37f465d85b519da 0x273453480e101aa 0x20444038a070e72) (w 0x90408e87d30d46 0x187c35b8685045e 0xbb419e40cf8036 0x58466f80a500aa)) (q (w 0x140ea81e903f2 0x16043b083d90736 0x185c25384d7088e 0x204436e84cd1bfa) (w 0x29a465d82091bee 0x1a3c403804f0ab6 0x15635b861f0a3e 0xd640368151040d))))) (q (q (q (q (w 0xb941bc40d5800a 0x7e40528307123a 0x15410f80d503d2 0x1a3c403804f0ab6) (w 0x24d441e84cd0a3e 0x23ac30f86b710e2 0x10b410f81e4809f 0x28c17483790a1a)) (q (w 0x13c105806b01b6 0x251435b80cf11d6 0x21c441e801b0052 0x1aa4597404f801a) (w 0x26414488071aae 0x1560f680f30a3e 0x34c04cc1110025 0x3d40368179035a))) (q (q (w 0xd64103808103f2 0xf2443583b910de 0x46c37740cf8006 0xde4286842d043e) (w 0x21ac06d80a305d2 0x72a069c3c91106 0x7e40bc81ad0226 0xb1413c80a50102)) (q (w 0xf2403583b911d2 0x19600b8065002e 0x33c105806b01a6 0x6c0068029009e) (w 0x74027c3cd0053 0x13541918304819f 0x33dc14f808f0366 0x29a46fb867d011a)))) (q (q (q (w 0x9c4f086dd0e72 0x355c4028811100e 0x47428f868f0422 0xccc31586b70fa6) (w 0x9e1158def0fea 0x11bc13b867b1279 0x23ac49b80270416 0x25141e986b70e6a)) (q (w 0x24d441e822b027a 0x21c400d80cf0052 0xdca014c04f001a 0x22b40c580db002e) (w 0x22cc00688670792 0xf54475400d8052 0xc1c17f81548053 0x96449b891d041e))) (q (q (w 0x251408e81890786 0x158400d8029003a 0x13e2b3820b001a 0x205c4a286b70045) (w 0x394346880714d2 0x24f433d8b5b0a22 0x7449a883d009e 0x3410585610036)) (q (w 0x13e1e1891c8047 0x34014809b0045 0x1adc30f8df28047 0x3b428f8945011b) (w 0x852047c01d0ac2 0xa41e1891d06b2 0x8c438808f0416 0x17d2011c01b001a)))))) (q (q (q (q (q (w 0x1fa402f808b015a 0xf3c006405f8dc2 0x22ca011c023001b 0x69a006c023001a) (w 0xa1a011c0ab031e 0x133c045c1ed06d6 0x15410c8d590b5e 0x8c438851f01e6)) (q (w 0xefc48e806d030a 0x2ed440389cd14d2 0x82c475816903da 0x8e00e86b70c3e) (w 0x15605581070da5 0x6c01182e31dbd 0x82011c20b001a 0x273453486110aba))) (q (q (w 0xd6410340218866 0x8e0118944811f 0x147c04640ad87aa 0x6c723887101da) (w 0x8c2b0801d001a 0x251405688eb0416 0x2b635b8ba68047 0x1ac067c0ab044d)) (q (w 0xacc40140d38046 0x356036810b10ba 0x7e440181130359 0xeac05281810102) (w 0x7440e7835f04f2 0x8ea070c06d00d6 0x35417781af0bbe 0x21dc1ed84f904ce)))) (q (q (q (w 0x118408f809315d6 0x159c0dd819308a6 0x241440289e1107a 0x1484232891d01c2) (w 0x12c405740e5803a 0x2be0af83e309f2 0xabc27c81af0581 0x354057804d00ae)) (q (w 0x9a409583db04ce 0x1484072893d16d6 0x204436e801d107a 0x3844828051068a) (w 0x27844068799123a 0xcac00f404d900a 0x2ed41df804d126e 0x7b400e861f0d6e))) (q (q (w 0x34c4a2887111d6 0x8c475801b001a 0x15e14082e6809b 0x8da014c0290099) (w 0x24141a185430606 0xddc1388871127a 0x36c1f68523057e 0x14c011801d04e6)) (q (w 0x2a72026c00d0052 0xfb408783750a8a 0xd440918384815f 0x24140fd82210cfa) (w 0x7f440582571006 0x278453483c3123a 0x24d441e8805100e 0x1adc30f805306d2))))) (q (q (q (q (w 0x11402e40d3803a 0x1a24347881d0cf6 0x251400e86b701a6 0x8c00d80af10e2) (w 0x134006802900a6 0xa60c489448047 0xa449b805502dd 0x82c006802307ae)) (q (w 0x418881548053 0x59c00640018ace 0x9f2026c029008b 0x13447540558156) (w 0x8c02a804d87a2 0xc5c06340558052 0x1341f6806b0156 0x8c49e85670376))) (q (q (w 0x15a2026c0550052 0x301c0d280850172 0x2ac04a857b02da 0x2be03983ed00d6) (w 0x23ac08785450a51 0x2bc03983ed07a2 0x8c02a804d09ea 0x552026c029001a)) (q (w 0x363454e81750a72 0x2741668507037a 0xfb4026813b0056 0xc02014c00d0052) (w 0x91430885b3046a 0x10cc28f862b0e8e 0x27744038a69139a 0x192a015c01d107a)))) (q (q (q (w 0x437c404d83f2 0x62b3852b009a 0x7e425a87c90d55 0xb7411b80a50cce) (w 0x205c0aa83db05c2 0x8c4403891d0ae2 0x19f435b8bb50782 0x24f44a2862b003a)) (q (w 0x82c01589370002 0x21c400e89050cfa 0xf5c00d80230052 0xacc73040018046) (w 0x24f4012837707b6 0x36c136819706b2 0x3414a83d311d6 0xa44388935107a))) (q (q (w 0x4035801d120a 0x64a2801b0046 0x600083d70045 0x23ac1ab821b04d9) (w 0x6000802307a6 0x2f0200ec2cb0281 0xb040528081096a 0x8e0558279058a)) (q (w 0x844778025825a 0x20c447a88e90a22 0x29a478883b90792 0x2fcc14a8bb5100e) (w 0x14c0ee40298c3e 0x9e416280a48057 0xac014803a809b 0x1fa014c105079e)))))))) (q (q (q (q (q (q (w 0x82c01483cf0056 0x7e404f80708053 0x21bc17e8055811e 0xf241dc802110d6) (w 0x208443982950c3e 0xc35c868b100e 0x1444010c3cf0076 0x82c0018beb0272)) (q (w 0x304498407386c2 0x143c5a683b90f9a 0x187c56882fd1066 0xc14a80351106) (w 0x8cc6388cca806b 0x4bc0aa86350ae2 0xee443781cf06be 0x2b440287b113c6))) (q (q (w 0xec288867b0006 0xa41b08073006a 0x9447440298416 0xac1e483b911de) (w 0x20fc3464025879e 0xac2ba81210ab6 0x10cc28d83cf0156 0x159c105861f004a)) (q (w 0xec27a83b30a5e 0x340008029020a 0x4e410540258036 0x93402a886e8057) (w 0x841e783b910d6 0xc436867d0792 0x21aa010c20b0056 0x4ca015c0030792)))) (q (q (q (w 0x2941e780810c5e 0xd5c00e80570582 0xa4010802b00a6 0x4105801b001a) (w 0xf34000401d804a 0x961e283248043 0x15da00ec0210039 0x2010c20d028a)) (q (w 0x8c13e40298792 0x2540358a9d1d72 0xfb4000800d0156 0x9400083cf003a) (w 0x11400e40258002 0x193c0e64025804a 0x21ac02983cf099a 0x9400e800d0052))) (q (q (w 0x3600083cd0002 0x741e683cf00c9 0x342000c001001a 0x31c2b481a708fe) (w 0x3641f6809504fa 0xca006c06b0002 0x96000801d81b2 0xa6455a80bd02d5)) (q (w 0xde410280c9083a 0x682014c0d9020e 0xae0128001032a 0x2e24338828f06ed) (w 0x182422f803109e2 0xddc01b80848063 0x15a454e84f3096a 0xf5407840338656))))) (q (q (q (q (w 0x408181da806b 0xac1eb802b006a 0x64c0a485748057 0xd629185450ace) (w 0x47c09581931321 0x194c29682b0806f 0x23a201dc31303d6 0xa841ea80458786)) (q (w 0x9400082f50002 0x15e1ea88e880ab 0xf0c02b82a105e9 0x1ce0a280e680cb) (w 0x40c03183c310dd 0x156000802500aa 0xdec01483c111d1 0x1fe00082a107a6))) (q (q (w 0xa8403f83c110dd 0x116c2c6407f8002 0x4746f7855b0fea 0x23bc47e822b0d6e) (w 0x41e984130142 0x34042c01b0c56 0x4015837b0052 0x6cc1c4805e801b)) (q (w 0x1ce453484a7054e 0x37bc40888070fea 0x220c115862b176a 0x28420f8313169e) (w 0x8ac315867d10f2 0xc202fc87301b2 0x6b41898033169e 0x21ac06d841f032e)))) (q (q (q (w 0x3402f806b07a6 0x1a1400080d900fe 0x8ac015862b06f6 0x11ba006c01b00aa) (w 0x47402440318d6e 0xf4c04284130ac2 0x52a019c01b0456 0x334379852d0ace)) (q (w 0x8041bd88fd01ce 0xc41e983ed0002 0x6c33e8033099a 0x47444140338056) (w 0x220a02fc22b0ac2 0x34019805f0062 0x6c02a802b0cfa 0xc61e988ac801b))) (q (q (w 0x219c01883d70051 0x1541bd8001001a 0x240c1df88e6801b 0x18c17a82a10522) (w 0x37bc0ec40298002 0x220c17786b70c3e 0xce18981eb0a5a 0xf5402ac0d9083d)) (q (w 0x7fc435822f0066 0x6c014886d0522 0xa6006802b0002 0xa445780b110cd) (w 0x702014c00d0002 0x3400082a10522 0x80420e40338052 0x21aa019c0330002)))))) (q (q (q (w 0xcc43683d303fe 0x36014800d0002 0x26ca014c3d50049 0x249c28c80338256) (w 0x23202fc5710ace 0x1fe28f856101da 0x216286809100b9 0x1ef2046c3c30049)) (q (w 0x416b81f303d6 0x71c06e80a2811f 0x75429c854304de 0x249c20f851903c2) (w 0x15c4296856703d6 0xa8c01c40918206 0x18d4329843d0626 0x32ec1e1809105de))) (w 0x1b7453487991e22 0x20144088807101a 0x1adc33e8bb500ca 0x658c3e)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867968),(1,5704785945),(2,544757697216916351233681203241),(3,824242302813659160),(4,99516070887468),(5,14228562032),(6,15302197272),(8,13872496543863264682057),(9,10872832132),(11,12013019161),(12,1761470),(13,1867876),(14,12952371228),(15,118761551560757),(16,120959702139021),(17,60755422319652336073801756),(18,15301181468),(19,164715442983908517978112726817447587553286),(20,15301255212),(21,1867896),(22,62644676799476308268678015313456529481),(23,11678261276),(24,98967321157672),(25,846844682090604492249562013721),(26,118211795665048),(27,9150544393254956376087),(28,106115624206510),(29,911182206595396243703437557804),(30,24483551959483569500528649),(31,170436516552711),(32,1581239),(33,1031443074071601236),(34,102266661404701),(35,14228562004),(36,116560380239984),(37,16711983206),(38,842270996517191708),(39,105565599039517),(40,911217565387935465091652558895),(41,99517145063468),(42,106115624206364),(43,102266661453853),(44,58035339153454128402268188),(46,109959283679257),(47,6937351674677705398041037504962585),(48,14832803885),(49,12147957804),(50,289952648095995322305434306592034139643929),(51,84628017435285878737109000),(52,71939535839743625263366246),(53,14832803868),(54,102815276302364),(55,1017916332069642284),(56,60755016450745369478135836),(57,14497259680),(58,1031441426146566246),(59,70125076996477583451422852),(60,477901076893251419556918919212),(61,6288279876325365364007478797557785),(62,963870936511217766),(63,4464621028126646050841),(64,79724055724060),(65,77524495597596),(66,8191223643177837338649),(67,1044961018638024749),(68,767592950393370124673956110389),(69,15385025961370042408997),(70,15301304364),(71,15302385708),(73,113944505454437029980061713),(74,117108257234972),(75,277317913421027124641863434246),(76,815240602996326428),(77,14295670937),(84,231995117137136835893511597158302801509885988044931076),(85,10805780508),(86,1693419987928809559),(89,12550856854),(91,574464933171080219927644454956),(95,58035007116514368512426012),(97,122060556402833),(101,115460868956262),(103,8117432167677592772636),(107,117658147291287),(108,12953329692),(109,117110136283164),(111,34437948193366473902295547355900170450545387044870),(113,84628054382817221684649992),(120,12080578612),(122,1810460),(124,84122639949852),(127,99515802738716),(128,7859177755599165718556),(129,106115422920748),(131,99516071190556),(132,106114146697245),(136,99515802624028),(138,116561118437488),(140,7822104116319625445405),(142,544997684097548324),(144,100067638714487),(146,1062975417483559014),(147,56221470840213115388338220),(148,124257566154930),(150,98968060239937),(152,102816082649132),(153,1062946280089681964),(154,12886376560),(155,66497819962816876515786780),(159,1031434278112927846),(161,190),(162,223),(163,959366237305085976),(167,1062942981554798636),(169,14497259668),(170,1818814),(171,98962019614745),(172,102266259726381),(173,103),(174,62641654368836540802130138625210523654),(177,106114751733804),(178,106114684493852),(180,8154415749265821212736),(184,824247802519543940),(185,124259109658807),(187,13577380161132188409873),(188,8117288053044708474908),(190,963886881375977558),(191,102815008776220),(193,10403078172),(195,954873085051469896),(197,954868685393428505),(198,837756402512576541),(200,8781695138456392818790),(201,14430150806),(202,1581243),(204,38690090587461090617229317),(205,53198639566129559195000876),(206,14899749047),(207,106114751782956),(209,1031439775671165030),(211,990879889287708700),(212,990879889287643164),(213,122608499957929),(214,990879888884989980),(216,130304007315500),(218,130303604662316),(219,124257364795570),(220,15168086163),(221,14430150854),(223,8560320691627378516131),(225,9150616484392354390136),(226,968384432145981542),(228,99516742271020),(229,56523923592980962855976988),(230,102264782463000),(231,12819325111),(232,102816619552812),(233,124259109626037),(237,12483231773),(241,104466155454492),(243,106113677910044),(245,106114751643692),(246,974901),(247,15973490875),(248,88520954880028),(249,12953575568),(250,14227611673),(251,869290396399943708),(255,12953510069),(256,12953329817),(257,12953395345),(258,12953452572),(261,14228652116),(262,14027391117),(265,1031434827734229094),(267,125906229420180),(273,84629271813875194875027476),(274,1693423836756369493),(275,8117432171531856248885),(276,1031423832416747564),(278,1031427131152957484),(280,38690090763120170735427609),(283,4464503913093844582425),(284,940882792350540414233114148892),(286,973114566983057902891163631620),(287,12885336109),(291,12080128045),(292,125905155678252),(294,7822320290749328597077),(295,125906632220716),(296,125905424130092),(297,12544330956260780974100),(301,125906229436460),(302,1031423831812808851),(304,513160432589508944064844662421438112931846),(305,4464503913094113058841),(306,3813566278777713033836862957217107513436184582),(310,12886425645),(314,217711557312578),(316,102816283877404),(319,92919941062758),(321,96218610196582),(322,100616656707686),(325,100616522457190),(327,70126036357782601903415398),(328,12953575607),(329,7707882690307532032794962535907450),(331,990910129817174168),(333,16643981377),(334,106115422748716),(336,12953575611),(337,16040452198),(341,810731501515186228),(342,842266049990410284),(347,8707894634869057962028),(348,106115624149036),(349,69219342069648768820912290),(350,1116992225403764856),(352,97318121750572),(353,125908175773859),(356,815249399357677612),(357,12819292319),(360,524942797611256037921134026780),(361,8117288052494147354652),(362,117660630548566),(363,12953575583),(364,999917328870744262),(365,16712007893),(367,106115422879788),(370,58035117733939961261416492),(372,8117526766917120065580),(373,954868686333870134),(376,1949886),(377,842272098378350644),(379,34156176091577611179835396),(380,917544),(388,12752117862),(389,14899749051),(391,14899749008),(397,12953542816),(398,12953542684),(402,105565196288045),(405,14564368585),(406,1031441424804110380),(407,4645216558143371571892739855777832),(409,13577348635934931157037),(414,1765436344710070278),(421,940937193274409174616026816532),(447,1031443076219478164),(453,9150616484392421597304),(474,1941549),(500,104465887043750),(502,14564368537),(520,12148039724),(521,14227767348),(549,111225898279995991528939561),(551,170428463505415),(558,118210990497894),(563,316949224232519763310613471273),(613,122060555853971),(618,51509978324425546537373823031492870148),(636,19345137664821423367127046),(645,106115086336028),(657,14564384981),(662,1826975),(674,1810645),(676,8449581680390569140357),(691,1827031),(699,122060556337312),(700,999920078052524192),(722,15369789542),(758,136904835899494),(759,128108474212454),(760,128108473950310),(800,1031441426146426982),(804,1031448572972048517),(816,109413689352324),(868,14647012050793696116740),(871,15369674953),(878,3547417),(886,1603336999258136617),(924,3547433),(929,115460667629670),(943,69218825407669225529745510),(945,106113610014769),(950,89070240825411),(954,12953436321),(966,3514697),(972,3481969),(982,841869352860943665953132683284),(984,3383639),(1008,756693807639068712),(1016,1031424932129742981),(1024,810737003167514676),(1033,1116981777828708472),(1035,3416445),(1047,1062975419631042662),(1144,117112149655684),(1159,842273747377504358),(1169,963836848227688473),(1172,7969934802126548181140),(1176,12483231802),(1191,12544740816812287483957),(1244,15237542083521692524599),(1246,8560320691077555593380),(1249,4722911448664683872276),(1254,3416405),(1255,1071982616738316390),(1264,3383607),(1271,106114550341785),(1273,12483723329),(1283,3547445),(1284,963880281621602393),(1286,15168348338),(1292,124259109585043),(1304,2393542227302386202213211216969736),(1312,963853891261898837),(1313,837758600931737658),(1318,4722911469007931088964),(1322,12147957907),(1323,125906229469332),(1329,15369412771),(1332,3416421),(1338,846786653651262990050518294553),(1341,1387138925356941332),(1358,990910679572963476),(1372,98967321321512),(1378,10805829785),(1388,1031433178601300070),(1390,12618536781614682906631),(1406,8560320698775009304709),(1418,1693423836756254745),(1423,38690090668519285766406164),(1436,11437512782895235981337),(1461,11437373172956055093273),(1481,10920927384338698674184),(1482,102816485245076),(1498,206716307161201),(1500,103367511405016791560798230),(1504,62870636635070971071570060),(1517,7859150744447635071034),(1529,117659958976631),(1532,13577380161132188278793),(1587,125906565013549),(1597,7822230220408129495172),(1608,15237830327094399754299),(1617,12282405012),(1635,6937054556978723549230385932722258),(1636,106115624075313),(1651,10920927381589449711621),(1654,1603336998922854436),(1659,10920720216006859235363),(1670,841868446055898496036552482836),(1671,99517748903973),(1684,10920927384338698674214),(1699,12886425653),(1700,99517815881786),(1701,84628054184644544429211665),(1707,4464598510128710705188),(1711,11437512782895236112425),(1716,10920981423135710715909),(1718,13577380161130309460009),(1742,105563317248024),(1743,125904282460184),(1774,126035239547747304305500180),(1778,8449599694786998206597),(1783,1896081971160588324),(1789,12550840468),(1796,105565330522165),(1823,10330901809197545078792),(1835,116561655931021),(1870,136352327729205),(1873,13909241388481083113480),(1881,9150616484391481917560),(1885,15168135315),(1940,206716307120181),(1943,12544781313474604245012),(1961,9150544426797242687608),(1971,15168061595)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2442044 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x239c08183c31205 0x9403f841300ca 0x340008029011e 0xf2012c01b0056) (w 0x196432981af05f6 0x7ac6948b9319da 0x1fd439c8a690626 0x474408880700aa)) (q (w 0x8bc79483d51bde 0xe2014c61f0d6e 0x1541e1805703a2 0x1a3c40687990076) (w 0xa440ff802902ae 0x435b861f004a 0x96006802b0036 0x1352014c04911f9))) (q (q (w 0x357c04b8ce71922 0x17c1a6869d1672 0x27843d88739089e 0x248c34688051022) (w 0xe633e83db0ace 0x25c673895709a9 0x24bc1a68b391abe 0x20444f08739089e)) (q (w 0xe4042868d100a 0xa841ed840d0cfa 0x448b81f3014e 0x9402081430036) (w 0x96006802b0002 0xf6c1488033115d 0x42402a40338a32 0x20144f087b10066)))) (q (q (q (w 0x7ac45e8519015a 0xce2b8852d0ace 0x4150808d1161 0xf61e188b08073) (w 0x1e6401d805505be 0x22bc33e8bb5101a 0xe40ce861f0d6e 0xbe4000801b0066)) (q (w 0x96006802b004a 0x20e4481802708cd 0x10341508291123e 0xbc435b83c10642) (w 0x37bc3fa844b0c6a 0x263a013c22b0d6e 0x20144f0891716d6 0x18ac491868d1aae))) (q (q (w 0x2fcc1ed80270456 0x30a019c2910ace 0x263c024852300c2 0x245c1e9823711fa) (w 0x214115862b1aae 0xf6c14881f30066 0x19a43764033804e 0x201c3d88a6909f6)) (q (w 0x1464095868d100a 0x159c5f98917131e 0x6c00080270ae2 0x400d803302aa) (w 0x19a41ab8cc68073 0x29a41e986ed11fa 0x1a3440288070f62 0x159c4c785190cf6))))) (q (q (q (q (w 0x401980270ae2 0x3401280390036 0x401c819d0056 0x9e012800d0056) (w 0x4242da80db1a1d 0x29a41ac84fb0cd2 0x22b445888bb0f62 0xf041188805100e)) (q (w 0x18ac35b8bb507a6 0xbe409585190cfa 0xce2b88567117a 0xcc1e0830b1161) (w 0xc200dc01b0002 0x9c00d88af03fe 0x340158001004a 0x6e13f8f52801b))) (q (q (w 0x54c265818d0ab1 0x5e2012c5450986 0x80c00640278aaa 0x60a1800103e6) (w 0x6b2006c16300a9 0x152015c17918f6 0x132018c1550356 0x78a019c13703e2)) (q (w 0x3fc04c4039839e 0x25454e80328077 0x1e003886c8067 0xcf202bc3c911cd) (w 0x7da02fc4f9047a 0xccc189841f03ce 0xa840f783090c6a 0x1960b1816480c3)))) (q (q (q (w 0x7cc05a80bb00f1 0x58c15c84230542 0x3324329405380a6 0xc240f789ef0c6a) (w 0x43440040798542 0x20c0e5407f81fa 0x220a042c1ad034e 0x19f400340098012)) (q (w 0xff406b83ac800f 0x162046c131121e 0x1660d681a70106 0x582027c3cf009d) (w 0x1440548bf902ee 0x406d8a5680a3 0x2463678000811f 0x85c17484490fc1))) (q (q (w 0x25e196808f01b6 0x403a832b065d 0x23a41ed82628133 0x25c14e841d11ea) (w 0x1ac14b80d90a16 0xc204bc001029a 0x22b447480318542 0x23c03088b0813b)) (q (w 0x1e6404b83c1013a 0x264504868b101a 0x142c33e806b052e 0x23e17c86b7029a) (w 0x23d42b884b914e9 0xbcc00c81550cee 0x1ec41e188e90542 0x17c457e868b100a)))))) (q (q (q (q (q (w 0x239c45681570242 0x6600086b70b4a 0xf5c02981030079 0x6617c808f0032) (w 0x19041ba801b00ed 0x17c457e8255057a 0x169400c80f1118a 0xa9200cc001029a)) (q (w 0x7200dc26f0632 0xf618e88e90782 0x17a047c14d0069 0x37c0af80e903ae) (w 0x278409580671a96 0x16c40886dd100a 0x17c04788f480bf 0x244477805b0036))) (q (q (w 0x23f45da88110e72 0x239c0ab8121007a 0x4a00dc40d1062 0x8201ec69d0526) (w 0x36c06c81ad00ea 0x37a010c00100d6 0x64c229811f0126 0x357c02f898f0376)) (q (w 0x1a3402d880513c2 0x216c4b2892f0cfa 0x1742068195122e 0x379202fc00100ea) (w 0x8a46a480678a8a 0xcb4114803d0002 0xf6000821704b6 0x130c5ed8d490e85)))) (q (q (q (w 0xf5c01e83c3022e 0x1adc3478807102e 0x40ca807500ba 0x6400d802100be) (w 0x8a403388128037 0x860008217065a 0x847a984c30195 0x11241da85c88043)) (q (w 0x842d28377057a 0xe2c50c405f8002 0x42d2805f1d66 0x874151815880bf) (w 0x92c1ad826700d2 0x17c06e8f531462 0xd3428b86830042 0xd4498805b1322))) (q (q (w 0xdc03a819512ce 0x448c814d0b4a 0x6600c801b01e2 0x169447580171419) (w 0x36c1bc40178002 0x9b200dc00104b6 0x6e06d801b1bf6 0xf5c000824f009d)) (q (w 0x6400b801b0043 0x660438000802f 0x6e00085a51419 0x69c2aa89290af1) (w 0x8041f6809500d6 0x92403f837e806b 0xde00086410a7e 0x19d42a482f30089))))) (q (q (q (q (w 0xdc1f680350036 0x1e6403c401b8002 0x2ed41e0880d11d2 0x6c47e86b70c4e) (w 0xca00dc0f10242 0xee447483cf00d6 0x6c475832507da 0x283200dc01710d6)) (q (w 0xd6c506403386b2 0x201c40b803d028e 0x169400486b7176a 0x21ba003c001000e) (w 0x221400383c1032a 0x1c1f68042800f 0x400d8017099a 0x169401981cc800f))) (q (q (w 0x1c04d800110e2 0x104003c01b002e 0x42d281728013 0x1c00488eb13e6) (w 0x5e12a80008013 0x200dc5c90001 0x171c000403384be 0xde57e8000806b)) (q (w 0x201ecd0d0001 0x298c000404398ce 0x17e3d68000808b 0x2033c22d0001) (w 0x367c00040698a92 0x1fe2f6800080f3 0x2043c6410001 0x20bc000408f8bde)))) (q (q (q (w 0x2564de80008127 0x204bc5a50001 0x2b640004099824a 0x2764e780008137) (w 0x204fc5f10001 0x1d400040a18fe2 0x28e324800080eb 0x2052c75f0001)) (q (w 0xb0c00040a784ba 0x2b610980008153 0x2025c04b0001 0xadc00040af827e) (w 0x2d612d80008163 0x205cc2290001 0xb400040bb84a2 0x2f60df8000805b))) (q (q (w 0x2060c1c30001 0xaec00040c38346 0x2b447880c28003 0x74a05ec08f017a) (w 0x12c0038009012e 0x2604181ac800f 0xb604c802d0069 0x72063c3b50131)) (q (w 0x60c2ac40c987aa 0x9fc26181450026 0x25c04f803700ee 0x38fa03bc06b010e) (w 0x40449e80590256 0x351c00f806d0a46 0x17449b88b300b6 0x3674065c06b0792))))))) (q (q (q (q (q (q (w 0x1dc34488110dba 0x4d435b808703da 0xf5400383690192 0x1de00383d3000e) (w 0xf4c066c0c91d39 0x241203bc00700ee 0xda402bc0570192 0x1de003807707a6)) (q (w 0x21c436e80eb0195 0x1a244e183c91022 0xda406481350d6e 0x15c064c0cd03da) (w 0x1c1b480bb0122 0x1c1e98077043e 0xdc75d876c80af 0x16c45a809f055a))) (q (q (w 0x26e43c6891f08e6 0x1adc3458805101e 0x21c4a5805d12ae 0x10942148427012e) (w 0x23b201bc67d0856 0x2d405d80910192 0x21cc4ac8037043e 0x3a8a01bc057120e)) (q (w 0x22d203bc68d00b6 0x252c02e8077018e 0x19f42128427010e 0x15c4398959120e) (w 0x1dc45a4087806e 0x1d400b894b00ba 0xdc04383d311da 0x256443989070cfa)))) (q (q (q (w 0xde02b8427084a 0xb604f80970059 0x8747b381b50351 0xbc080805880af) (w 0x1ac291808d00fa 0xdc1ea801f1a8e 0x1660208036803f 0x7e00383c9003e)) (q (w 0x1c00f8059047d 0x7e0208e9c800f 0x22d402d8ea31629 0x1adc4a580af00ba) (w 0x10942138957017a 0xf24020893480b3 0x21cc01b805911da 0xb6a003c00712b2))) (q (q (w 0x4a003c00700fe 0x130c75d80a900d2 0x166141809c806f 0xdc56280250155) (w 0x25c1f68073028a 0xa3c0494007800e 0x9604b808f08ba 0x53c007819f059d)) (q (w 0x6c72b844d0266 0x262007c007012e 0xa8c02c401b802e 0x9941a78260806f) (w 0x3a02cc8050f62 0x4a2007c0b50c2a 0x9202ec0970542 0x1c40f94025876a))))) (q (q (q (q (w 0xc40218163001a 0xbca006c037005e 0xee447480230146 0x23ac192800310d6) (w 0x1a6003820b012e 0x159c22e800105b1 0x12ec0454001812e 0xb5402f8a7b04a6)) (q (w 0x281c05d820b01e6 0x1a2c40389cd1022 0x1e4438405f8242 0x1a4175809f00be) (w 0x82c03680011482 0x1adc08a405f800e 0x1a411f800700be 0xd9c051801280bf))) (q (q (w 0x17c11f806d0046 0x1a46a38069012e 0x6c4058400d801a 0xb040bf81a91cae) (w 0xaa011c0070336 0x7cc040812701ea 0xbc003841d05ae 0x10a015c031006e)) (q (w 0xae01580318062 0xae015803100c9 0x8a018c2ab11d5 0xbc1e4802382d2) (w 0x1c1058031006e 0x1c10580311a8e 0x34021c031047e 0x17e003802b0416)))) (q (q (q (w 0x2045e084ad0059 0x4b413c804d0582 0x1a2c1dc88e9022a 0x23bc35c80bb0a36) (w 0xbc09088eb064a 0xb6003820b006e 0xf2400380230415 0x351c0168037005e)) (q (w 0x17c016823f005a 0xe0a006c00d0056 0xd3c1358cf70ec6 0xae07b81988047) (w 0x9c0f581f300a9 0x182013c0d90a5a 0xf0440688e90f32 0x1c00e8029176a))) (q (q (w 0x3e440040298242 0x3d4036808505a6 0xb605583b911d2 0xa447583250062) (w 0x72014c00711e6 0x22ca00ec02907a6 0x57449e404d9572 0x29044a783c91b3a)) (q (w 0x15640389cd0416 0xf2402fc169044d 0x25c04480550156 0x20144f0808f000e) (w 0x278401f8e09176a 0x4840268bb5100a 0xbda02ac007022a 0x16c03d805101c6)))))) (q (q (q (q (q (w 0x146c35b802b01e6 0xac06788708057 0x82c49a8169126e 0x13470483c9000e) (w 0x1b7439c8799007e 0x2014408880d13c2 0x45409086b70d12 0xa400e8055000e)) (q (w 0xf3c475400d801a 0xc243ba829c803b 0xf0c47482a107ae 0x341ea800d003a) (w 0x3b4033886e801b 0x64029402981ba 0x15a00cc09f002e 0x5c04b835b04fe))) (q (q (w 0x444004402b8036 0x3d40dc802b0026 0xed401b802f012e 0xd6402740098036) (w 0x5f404b84c70cee 0x1adc0048561149a 0x5c01a842d0092 0x64105809f012e)) (q (w 0x252004c007001a 0x29c13f8013015a 0x27c00b8009014a 0x4a004c00d000e) (w 0x5e04b80ad0372 0x51407a8179061d 0x25c00b835b1ece 0x164797401981b2)))) (q (q (q (w 0x249c48f886f000a 0x17456e89031162 0x201c6a487b1139a 0x290434583c1100a) (w 0x2b400c802517e6 0x11c02486b708ca 0x2e200cc0d9000e 0x8e200dc35d01fe)) (q (w 0x1f8434e81110106 0x3c168801b1162 0x36400380490d6e 0x3d9c0d4400f8206) (w 0x3640138577041a 0x25c007835b01ea 0x1adc3478807102e 0x1c023824d0092))) (q (q (w 0x1b2413a86aa801f 0x35a42ad84af01c6 0x146b6802300b6 0x247c41c886f0cfa) (w 0x18449089031162 0x1e6400786270782 0x278436e8739102e 0x20144088807101a)) (q (w 0x36400c824d0d1e 0x1c02380490d6e 0x5408c81c8801f 0x5600380ad002e) (w 0x21bc076803d0695 0x201c4e688170786 0x40c00a824d0d1e 0x12435b8097016a))))) (q (q (q (q (w 0xf5c00380470ac2 0xec1bc400f801e 0x352200ac0b50822 0xec1bc83730066) (w 0x3400a83c1008a 0x340078021002b 0xcc52140098012 0x295402283790782)) (q (w 0x18c18d83d7020e 0x1bc009400f8402 0xd645ca82c901f6 0x5404b804f016a) (w 0xf5c0068009001e 0x7140004009802a 0x7cc06282048003 0x51407a81550aee))) (q (q (w 0xa840ed400d81b2 0x34004814502aa 0x3414d8946801b 0x3602080098012) (w 0x3e04b82a30321 0x2da009c0a30cc1 0x2ec00983990596 0x1ec45dc83d3023e)) (q (w 0x5f45208225100a 0xa1404d800108a6 0x3c0f6820b012e 0x1c08a86b7011e) (w 0x4e0c588668003 0x5a4002835f0071 0x1c08a80130d6e 0x3c01780010792)))) (q (q (q (w 0x82c0188009011e 0x82a000c007001a 0x2ca007c0070086 0x2c7c0ea8005023e) (w 0x7d4079822302d2 0x4c6ce820b0062 0x4440886dd001e 0x40c381150d6e)) (q (w 0x82c01881ed0012 0xc41ea8007001a 0x6003800d0416 0x1647582470059) (w 0x2ac1e4800700bd 0x6000800d000a 0x3400083d50039 0xec17280be8003))) (q (q (w 0x82c1ab80b506f2 0x2472002c009000e 0x25c00283c1036e 0x1e2002c00906ae) (w 0x7fc10580050006 0x1600380090002 0x400281071945 0x131c06140058012)) (q (w 0xd42168a4d02fa 0x1c1058097016a 0x82c2b083d7011e 0x3772007c0070d6e) (w 0xa44e68561007a 0x201c1e183d7016a 0x1adc007824d0d1e 0x25c020820b0016)))))))) (q (q (w 0x240008005000e 0xe4c14581708017 0x2841ab829107d2 0x4002800b0042) (w 0x7c00440018012 0x2212002c00101e2 0x344a380030182 0xd5c0038001130a)) (w 0x56c0258009000a 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h48 h52 h58 h62 h63 h92 h109 h120 h122 h123 h125 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3841,(R u1 Z5 1),(R u1 Z5 1)⟩,Z803,Z1592,(R Z2694 u120 120)⟩,⟨⟨Z287,Z3955,Z287,Z287⟩,Z948,Z1861,(R u57 Z3014 57)⟩,⟨⟨Z473,(R Z4033 u63 63),Z473,Z473⟩,(R u71 Z1161 71),Z2203,Z3430⟩,⟨⟨Z631,Z4135,Z631,Z631⟩,(R Z1362 u28 28),(R u109 Z2420 109),Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3895,(R u1 Z43 1),(R u1 Z43 1)⟩,Z865,(R (R Z1657 u92 92) u128 128),Z2765⟩,⟨⟨(R u71 Z328 71),Z3974,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z993 u52 52),(R u37 Z1911 37),(R u62 (R u30 Z3167 30) 62)⟩,⟨⟨Z494,Z4053,Z494,Z494⟩,Z1195,Z2243,Z3489⟩,⟨⟨Z696,Z4155,Z696,Z696⟩,Z1485,(R u57 Z2506 57),Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3913,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z891,Z1737,Z2850⟩,⟨⟨(R u71 Z368 71),Z3993,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1046 u5 5),(R u121 Z2093 121),Z3318⟩,⟨⟨Z538,Z4073,Z538,Z538⟩,(R Z1233 u120 120),Z2265,Z3546⟩,⟨(R u71 Z733 71),(R u62 (R u30 Z1509 30) 62),(R Z2588 u122 122),Z3754⟩⟩,⟨⟨⟨Z164,(R Z3937 u63 63),Z164,Z164⟩,Z913,(R (R Z1814 u97 97) u103 103),(R u57 Z2922 57)⟩,⟨⟨Z443,(R Z4013 u120 120),Z443,Z443⟩,Z1118,(R Z2143 u58 58),Z3352⟩,⟨⟨(R Z572 u28 28),Z4106,(R Z572 u28 28),(R Z572 u28 28)⟩,(R u121 Z1276 121),(R u62 Z2348 62),Z3604⟩,⟨(R Z780 u48 48),Z1559,Z2627,Z3801⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3860,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u1 Z821 1),Z1598,(R Z2699 u120 120)⟩,⟨⟨(R u7 Z304 7),Z3960,(R u7 Z304 7),(R u7 Z304 7)⟩,Z956,Z1867,(R (R (R Z3074 u28 28) u52 52) u58 58)⟩,⟨⟨Z479,Z4038,Z479,Z479⟩,(R u71 Z1169 71),(R Z2221 u123 123),Z3436⟩,⟨⟨(R u109 Z641 109),(R Z4140 u48 48),(R u109 Z641 109),(R u109 Z641 109)⟩,(R Z1366 u28 28),(R Z2482 u128 128),Z3654⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3899,(R u65 Z63 65),(R u65 Z63 65)⟩,Z876,(R u37 (R u1 Z1677 1) 37),(R u62 Z2770 62)⟩,⟨⟨(R u7 Z339 7),(R Z3979 u63 63),(R u7 Z339 7),(R u7 Z339 7)⟩,Z999,(R u37 (R u7 Z1973 7) 37),(R u62 (R u30 Z3178 30) 62)⟩,⟨⟨Z500,(R Z4058 u48 48),Z500,Z500⟩,Z1201,Z2253,Z3501⟩,⟨⟨(R Z702 u94 94),(R Z4161 u63 63),(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1495 u94 94) u125 125),(R u121 Z2529 121),Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3921,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z897,Z1758,Z2868⟩,⟨⟨Z387,Z3999,Z387,Z387⟩,Z1054,(R u121 Z2106 121),Z3322⟩,⟨⟨Z544,(R Z4078 u63 63),Z544,Z544⟩,(R u57 Z1244 57),Z2271,Z3568⟩,⟨(R u71 Z742 71),(R u62 (R u30 Z1513 30) 62),(R Z2592 u122 122),Z3769⟩⟩,⟨⟨⟨Z182,Z3941,Z182,Z182⟩,Z918,Z1822,(R u57 Z2926 57)⟩,⟨⟨Z451,Z4018,Z451,Z451⟩,(R Z1127 u94 94),Z2161,Z3382⟩,⟨⟨Z579,(R Z4113 u63 63),Z579,Z579⟩,Z1288,(R u109 Z2359 109),Z3610⟩,⟨Z788,(R Z1578 u63 63),(R Z2645 u123 123),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z843 65),(R u30 Z1609 30),(R u37 Z2719 37)⟩,⟨⟨(R u7 Z314 7),Z3964,(R u7 Z314 7),(R u7 Z314 7)⟩,Z966,(R u37 Z1873 37),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z483,(R Z4043 u48 48),Z483,Z483⟩,(R u71 Z1175 71),Z2226,Z3446⟩,⟨⟨(R u30 Z662 30),Z4144,(R u30 Z662 30),(R u30 Z662 30)⟩,(R (R Z1389 u92 92) u123 123),(R Z2486 u128 128),Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3903,(R u65 Z68 65),(R u65 Z68 65)⟩,Z880,Z1724,(R (R (R Z2801 u117 117) u120 120) u126 126)⟩,⟨⟨(R u7 Z343 7),Z3983,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1018 u92 92),Z2030,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z515,Z4062,Z515,Z515⟩,Z1210,Z2257,Z3509⟩,⟨(R u7 Z707 7),(R Z1499 u125 125),Z2560,Z3716⟩⟩,⟨⟨⟨Z156,(R Z3925 u48 48),Z156,Z156⟩,Z903,(R (R Z1763 u97 97) u102 102),(R Z2880 u52 52)⟩,⟨⟨(R u65 Z415 65),Z4003,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1076,Z2124,Z3327⟩,⟨⟨Z548,Z4087,Z548,Z548⟩,(R u57 Z1251 57),(R u109 (R u101 Z2311 101) 109),Z3574⟩,⟨(R u71 Z751 71),(R u30 Z1517 30),Z2613,Z3778⟩⟩,⟨⟨⟨Z186,Z3945,Z186,Z186⟩,Z924,(R Z1839 u52 52),(R u121 Z2942 121)⟩,⟨⟨Z455,Z4023,Z455,Z455⟩,(R u7 Z1137 7),(R Z2168 u122 122),Z3388⟩,⟨⟨(R Z596 u92 92),Z4120,(R Z596 u92 92),(R Z596 u92 92)⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2382,Z3616⟩,⟨Z795,Z1583,Z2677,Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,Z3875,Z35,Z35⟩,(R u65 Z854 65),(R (R Z1653 u92 92) u94 94),(R u62 Z2755 62)⟩,⟨⟨(R u71 Z319 71),Z3969,(R u71 Z319 71),(R u71 Z319 71)⟩,Z973,(R (R u37 (R Z1888 u5 5) 37) u45 45),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨Z488,Z4047,Z488,Z488⟩,Z1189,Z2233,Z3472⟩,⟨⟨Z680,(R (R Z4149 u48 48) u120 120),Z680,Z680⟩,(R Z1393 u123 123),(R u57 Z2493 57),Z3668⟩⟩,⟨⟨⟨Z87,Z3907,Z87,Z87⟩,Z885,Z1729,Z2810⟩,⟨⟨(R u71 Z364 71),Z3988,(R u71 Z364 71),(R u71 Z364 71)⟩,(R Z1022 u92 92),Z2064,(R u62 Z3277 62)⟩,⟨⟨Z523,Z4068,Z523,Z523⟩,Z1222,Z2261,Z3515⟩,⟨(R u7 Z716 7),(R u62 (R u30 Z1504 30) 62),(R (R Z2567 u52 52) u58 58),Z3724⟩⟩,⟨⟨⟨Z160,Z3930,Z160,Z160⟩,Z907,Z1788,(R Z2885 u52 52)⟩,⟨⟨(R u65 Z428 65),Z4009,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1108,(R Z2138 u58 58),Z3336⟩,⟨⟨(R Z567 u28 28),Z4097,(R Z567 u28 28),(R Z567 u28 28)⟩,(R u121 Z1268 121),(R (R u109 Z2325 109) u125 125),Z3589⟩,⟨Z764,(R u30 Z1521 30),(R Z2619 u52 52),Z3784⟩⟩,⟨⟨⟨Z190,Z3951,Z190,Z190⟩,Z940,Z1845,(R u57 Z3001 57)⟩,⟨⟨Z467,Z4028,Z467,Z467⟩,(R u7 Z1146 7),Z2191,Z3410⟩,⟨⟨Z605,(R Z4130 u63 63),Z605,Z605⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),(R u109 Z2412 109),Z3633⟩,⟨Z799,Z1588,Z2687,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R u1 Z6 1),(R u1 Z6 1)⟩,Z804,Z1594,(R Z2695 u120 120)⟩,⟨⟨Z290,(R Z3956 u120 120),Z290,Z290⟩,Z950,Z1863,(R u57 Z3015 57)⟩,⟨⟨Z476,Z4034,Z476,Z476⟩,(R u71 Z1163 71),(R Z2217 u123 123),Z3432⟩,⟨⟨(R u109 Z632 109),(R Z4136 u120 120),(R u109 Z632 109),(R u109 Z632 109)⟩,(R Z1363 u28 28),Z2427,Z3651⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3896,(R u1 Z44 1),(R u1 Z44 1)⟩,Z866,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2766⟩,⟨⟨(R u71 Z330 71),Z3975,(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z994 u28 28) u52 52),(R u37 Z1913 37),(R u62 (R u30 Z3168 30) 62)⟩,⟨⟨Z496,Z4054,Z496,Z496⟩,Z1197,Z2250,Z3495⟩,⟨⟨(R Z699 u94 94),(R Z4157 u63 63),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1487,Z2511,Z3692⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3916,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z892,Z1752,(R (R (R Z2855 u103 103) u117 117) u120 120)⟩,⟨⟨(R u71 Z369 71),(R Z3995 u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1047 u5 5),(R u121 (R u109 Z2096 109) 121),Z3319⟩,⟨⟨Z540,Z4074,Z540,Z540⟩,Z1235,Z2266,Z3550⟩,⟨(R u71 Z736 71),(R u62 (R u30 Z1510 30) 62),(R Z2589 u122 122),Z3756⟩⟩,⟨⟨⟨Z178,(R Z3938 u63 63),Z178,Z178⟩,Z914,(R (R Z1817 u97 97) u103 103),(R u57 Z2923 57)⟩,⟨⟨Z444,Z4014,Z444,Z444⟩,(R Z1123 u94 94),Z2147,Z3353⟩,⟨⟨Z573,(R Z4107 u48 48),Z573,Z573⟩,(R u121 Z1277 121),(R u62 Z2349 62),Z3606⟩,⟨(R Z782 u48 48),Z1564,(R Z2641 u123 123),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z828 1),Z1603,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z305 7),Z3961,(R u7 Z305 7),(R u7 Z305 7)⟩,Z958,Z1868,(R (R Z3075 u28 28) u58 58)⟩,⟨⟨Z480,Z4039,Z480,Z480⟩,(R u71 Z1171 71),(R Z2222 u123 123),Z3437⟩,⟨⟨(R u109 Z644 109),Z4141,(R u109 Z644 109),(R u109 Z644 109)⟩,Z1381,Z2483,Z3656⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3900,(R u65 Z64 65),(R u65 Z64 65)⟩,Z877,(R u37 (R u1 Z1678 1) 37),(R u62 Z2771 62)⟩,⟨⟨(R u7 Z340 7),Z3980,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1000,(R u37 (R u7 Z1974 7) 37),(R u62 (R Z3179 u58 58) 62)⟩,⟨⟨Z503,Z4059,Z503,Z503⟩,Z1202,Z2254,Z3505⟩,⟨⟨(R Z703 u94 94),(R Z4162 u120 120),(R Z703 u94 94),(R Z703 u94 94)⟩,(R (R Z1496 u94 94) u125 125),(R (R Z2537 u97 97) u117 117),Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3922,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z899,(R (R Z1759 u97 97) u102 102),Z2869⟩,⟨⟨(R u1 Z389 1),Z4000,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1072 u69 69) u117 117),(R u121 (R u109 Z2109 109) 121),Z3323⟩,⟨⟨Z545,Z4079,Z545,Z545⟩,(R u57 Z1245 57),Z2273,Z3569⟩,⟨(R u71 Z745 71),(R u30 Z1514 30),(R Z2593 u122 122),Z3773⟩⟩,⟨⟨⟨Z183,Z3942,Z183,Z183⟩,Z919,Z1825,(R u57 Z2927 57)⟩,⟨⟨Z452,Z4019,Z452,Z452⟩,(R Z1128 u94 94),(R Z2164 u122 122),Z3384⟩,⟨⟨(R Z593 u92 92),Z4114,(R Z593 u92 92),(R Z593 u92 92)⟩,(R u30 Z1293 30),(R u109 Z2362 109),Z3611⟩,⟨Z790,Z1580,(R Z2646 u123 123),Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z845 65),Z1614,Z2722⟩,⟨⟨(R u7 Z315 7),Z3965,(R u7 Z315 7),(R u7 Z315 7)⟩,Z969,(R u37 Z1876 37),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z484,Z4044,Z484,Z484⟩,Z1182,Z2227,Z3449⟩,⟨⟨(R u30 Z664 30),(R Z4146 u63 63),(R u30 Z664 30),(R u30 Z664 30)⟩,(R (R Z1390 u92 92) u123 123),(R Z2487 u128 128),Z3663⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3904,(R u65 Z69 65),(R u65 Z69 65)⟩,Z882,Z1726,(R (R (R (R Z2803 u102 102) u117 117) u120 120) u126 126)⟩,⟨⟨(R u7 Z344 7),Z3984,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1019,(R Z2033 u48 48),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z519,(R Z4064 u63 63),Z519,Z519⟩,Z1213,Z2258,Z3510⟩,⟨(R u7 Z710 7),(R u30 Z1501 30),(R (R Z2562 u52 52) u58 58),Z3718⟩⟩,⟨⟨⟨Z157,(R Z3926 u48 48),Z157,Z157⟩,Z904,Z1765,(R Z2881 u52 52)⟩,⟨⟨(R u65 Z418 65),Z4005,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1103,Z2126,Z3328⟩,⟨⟨Z551,(R Z4089 u48 48),Z551,Z551⟩,(R u57 Z1253 57),(R u109 (R u101 Z2313 101) 109),Z3577⟩,⟨Z754,(R u62 (R u30 Z1518 30) 62),(R Z2615 u52 52),Z3780⟩⟩,⟨⟨⟨Z187,Z3946,Z187,Z187⟩,Z926,(R Z1842 u52 52),(R u121 Z2943 121)⟩,⟨⟨Z456,Z4025,Z456,Z456⟩,(R u7 Z1139 7),(R Z2169 u122 122),Z3390⟩,⟨⟨(R Z597 u92 92),Z4122,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3619⟩,⟨Z796,Z1584,Z2681,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u65 Z856 65),(R (R (R Z1654 u92 92) u94 94) u128 128),(R u62 Z2758 62)⟩,⟨⟨(R u71 Z320 71),Z3971,(R u71 Z320 71),(R u71 Z320 71)⟩,Z976,(R u37 Z1906 37),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z490,(R Z4049 u63 63),Z490,Z490⟩,Z1191,Z2237,Z3477⟩,⟨⟨Z682,(R Z4150 u48 48),Z682,Z682⟩,Z1447,(R u57 Z2497 57),Z3670⟩⟩,⟨⟨⟨Z88,Z3908,Z88,Z88⟩,Z886,Z1732,Z2813⟩,⟨⟨(R u71 Z365 71),Z3990,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1023,(R u57 Z2067 57),(R u62 Z3279 62)⟩,⟨⟨Z525,Z4070,Z525,Z525⟩,Z1225,Z2262,Z3521⟩,⟨(R u7 Z722 7),(R u30 Z1505 30),Z2571,Z3746⟩⟩,⟨⟨⟨Z161,(R Z3931 u120 120),Z161,Z161⟩,Z908,Z1791,(R u57 Z2919 57)⟩,⟨⟨Z436,(R Z4010 u48 48),Z436,Z436⟩,Z1109,(R Z2140 u58 58),Z3337⟩,⟨⟨(R Z569 u28 28),(R Z4101 u63 63),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u121 Z1270 121),Z2329,Z3601⟩,⟨Z769,Z1553,Z2621,Z3786⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3952,(R Z271 u5 5),(R Z271 u5 5)⟩,Z943,Z1851,(R u57 Z3002 57)⟩,⟨⟨Z469,Z4029,Z469,Z469⟩,(R u7 Z1148 7),Z2193,Z3424⟩,⟨⟨(R (R Z621 u5 5) u45 45),Z4132,(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,Z1341,Z2414,Z3635⟩,⟨Z800,Z1589,Z2688,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3858,(R u1 Z10 1),(R u1 Z10 1)⟩,Z811,Z1595,(R Z2696 u120 120)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z3957,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z952,Z1865,Z3052⟩,⟨⟨Z477,Z4035,Z477,Z477⟩,(R u71 Z1165 71),(R Z2219 u123 123),Z3433⟩,⟨⟨(R u109 Z635 109),Z4137,(R u109 Z635 109),(R u109 Z635 109)⟩,(R Z1364 u28 28),Z2465,Z3652⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3897,(R u1 Z45 1),(R u1 Z45 1)⟩,Z868,(R u37 (R u1 Z1666 1) 37),(R u62 Z2767 62)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R Z3976 u120 120),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R (R Z995 u28 28) u52 52),(R u37 (R u7 Z1962 7) 37),(R u62 (R u30 Z3173 30) 62)⟩,⟨⟨Z497,Z4056,Z497,Z497⟩,Z1199,Z2251,Z3498⟩,⟨⟨Z700,(R Z4158 u120 120),Z700,Z700⟩,Z1490,(R u121 Z2516 121),Z3696⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3917,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z894,Z1753,Z2862⟩,⟨⟨(R u71 Z370 71),Z3996,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1050,(R u121 Z2100 121),Z3320⟩,⟨⟨Z541,(R Z4075 u120 120),Z541,Z541⟩,(R u57 Z1239 57),Z2267,Z3563⟩,⟨(R u71 Z739 71),(R u30 Z1511 30),Z2590,Z3757⟩⟩,⟨⟨⟨Z179,Z3939,Z179,Z179⟩,Z915,Z1818,(R u57 Z2924 57)⟩,⟨⟨Z447,(R Z4016 u63 63),Z447,Z447⟩,(R Z1124 u94 94),Z2154,Z3359⟩,⟨⟨Z574,(R Z4110 u120 120),Z574,Z574⟩,(R u121 Z1279 121),(R (R Z2351 u45 45) u48 48),Z3608⟩,⟨Z785,Z1565,(R Z2642 u123 123),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,(R u65 Z21 65),(R u65 Z21 65)⟩,Z833,Z1606,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z306 7),Z3962,(R u7 Z306 7),(R u7 Z306 7)⟩,Z961,Z1869,(R (R (R Z3076 u28 28) u52 52) u58 58)⟩,⟨⟨Z481,Z4041,Z481,Z481⟩,(R u71 Z1172 71),Z2223,Z3439⟩,⟨⟨(R Z646 u69 69),Z4142,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1384,(R Z2484 u128 128),Z3658⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3901,(R u65 Z65 65),(R u65 Z65 65)⟩,Z878,Z1712,Z2776⟩,⟨⟨(R u7 Z341 7),Z3981,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1008,Z2011,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z509,Z4060,Z509,Z509⟩,Z1206,Z2255,Z3506⟩,⟨⟨(R Z704 u94 94),(R (R Z4164 u63 63) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1497 u94 94) u125 125),Z2541,Z3713⟩⟩,⟨⟨⟨Z141,Z3923,Z141,Z141⟩,Z901,(R (R Z1760 u97 97) u102 102),Z2875⟩,⟨⟨(R u1 Z398 1),Z4001,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1073 u69 69) u117 117),Z2117,Z3324⟩,⟨⟨Z546,Z4081,Z546,Z546⟩,(R u57 Z1248 57),(R u109 (R u101 Z2304 101) 109),Z3570⟩,⟨(R u71 Z748 71),(R u62 (R u30 Z1515 30) 62),Z2594,Z3775⟩⟩,⟨⟨⟨Z184,Z3943,Z184,Z184⟩,Z921,Z1827,(R u57 Z2928 57)⟩,⟨⟨Z453,Z4020,Z453,Z453⟩,Z1129,(R Z2166 u122 122),Z3385⟩,⟨⟨Z594,Z4116,Z594,Z594⟩,(R u30 Z1305 30),Z2368,Z3613⟩,⟨Z791,Z1581,Z2675,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z847 65),(R u30 Z1620 30),Z2753⟩,⟨⟨(R u7 Z316 7),Z3966,(R u7 Z316 7),(R u7 Z316 7)⟩,Z970,(R u37 Z1880 37),(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z485,Z4045,Z485,Z485⟩,Z1183,Z2231,Z3469⟩,⟨⟨(R u30 Z668 30),(R Z4147 u48 48),(R u30 Z668 30),(R u30 Z668 30)⟩,(R (R Z1391 u92 92) u123 123),Z2488,Z3665⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3905,(R u65 Z70 65),(R u65 Z70 65)⟩,Z883,Z1727,Z2806⟩,⟨⟨(R u71 Z362 71),Z3985,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1020 u92 92),Z2055,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z520,Z4065,Z520,Z520⟩,Z1219,Z2259,Z3512⟩,⟨(R u7 Z713 7),(R u30 Z1502 30),(R (R Z2563 u52 52) u58 58),Z3721⟩⟩,⟨⟨⟨Z158,Z3927,Z158,Z158⟩,Z905,Z1773,(R Z2882 u52 52)⟩,⟨⟨(R u65 Z421 65),Z4006,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1105,Z2128,Z3331⟩,⟨⟨Z557,Z4091,Z557,Z557⟩,(R u57 Z1254 57),(R u109 (R u101 Z2317 101) 109),Z3578⟩,⟨Z758,(R u62 (R u30 Z1519 30) 62),(R Z2616 u52 52),Z3782⟩⟩,⟨⟨⟨Z188,Z3948,Z188,Z188⟩,Z932,(R Z1843 u52 52),(R u121 Z2944 121)⟩,⟨⟨Z459,Z4026,Z459,Z459⟩,(R u7 Z1141 7),Z2170,Z3403⟩,⟨⟨(R Z598 u92 92),(R Z4124 u120 120),(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1338 u92 92) u122 122),(R u109 Z2409 109),Z3620⟩,⟨Z797,Z1585,Z2682,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3879,(R u1 Z38 1),(R u1 Z38 1)⟩,Z859,(R (R (R Z1655 u92 92) u94 94) u128 128),Z2760⟩,⟨⟨(R u71 Z321 71),Z3972,(R u71 Z321 71),(R u71 Z321 71)⟩,Z982,(R u37 Z1907 37),(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨Z491,Z4050,Z491,Z491⟩,Z1193,Z2238,Z3479⟩,⟨⟨Z683,(R (R Z4152 u48 48) u63 63),Z683,Z683⟩,(R u30 Z1452 30),(R u57 Z2499 57),Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3909,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z887,Z1734,(R Z2831 u63 63)⟩,⟨⟨(R u71 Z366 71),Z3991,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1034,(R u57 Z2074 57),Z3282⟩,⟨⟨Z529,Z4071,Z529,Z529⟩,(R Z1231 u120 120),Z2263,Z3524⟩,⟨(R u7 Z723 7),(R u30 Z1506 30),Z2573,Z3750⟩⟩,⟨⟨⟨Z162,(R Z3932 u120 120),Z162,Z162⟩,Z909,Z1799,(R u57 Z2920 57)⟩,⟨⟨Z440,Z4011,Z440,Z440⟩,Z1112,(R Z2141 u58 58),Z3339⟩,⟨⟨(R Z570 u28 28),Z4103,(R Z570 u28 28),(R Z570 u28 28)⟩,(R u121 Z1271 121),(R u62 Z2346 62),Z3602⟩,⟨Z770,Z1554,Z2624,Z3789⟩⟩,⟨⟨⟨Z284,(R Z3953 u48 48),Z284,Z284⟩,Z945,Z1855,(R u57 Z3003 57)⟩,⟨⟨Z470,(R Z4030 u120 120),Z470,Z470⟩,(R u7 Z1149 7),Z2194,Z3425⟩,⟨⟨Z626,(R Z4133 u48 48),Z626,Z626⟩,Z1353,Z2415,Z3641⟩,⟨Z801,Z1590,Z2689,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u1 Z814 1),Z1597,(R Z2698 u120 120)⟩,⟨⟨(R u7 Z303 7),(R Z3959 u63 63),(R u7 Z303 7),(R u7 Z303 7)⟩,Z954,Z1866,(R (R Z3073 u52 52) u58 58)⟩,⟨⟨Z478,Z4036,Z478,Z478⟩,(R u71 Z1167 71),(R Z2220 u123 123),Z3434⟩,⟨⟨Z637,(R Z4139 u63 63),Z637,Z637⟩,(R Z1365 u28 28),Z2468,Z3653⟩⟩,⟨⟨⟨Z61,Z3898,Z61,Z61⟩,Z871,(R u37 (R u1 Z1672 1) 37),(R u62 Z2768 62)⟩,⟨⟨Z334,Z3977,Z334,Z334⟩,(R (R Z996 u28 28) u52 52),(R u37 (R u7 Z1971 7) 37),(R u62 (R u30 Z3174 30) 62)⟩,⟨⟨Z499,Z4057,Z499,Z499⟩,Z1200,Z2252,Z3500⟩,⟨⟨(R Z701 u94 94),Z4159,(R Z701 u94 94),(R Z701 u94 94)⟩,(R Z1494 u94 94),(R u121 Z2523 121),Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3919,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z895,Z1754,Z2863⟩,⟨⟨Z386,(R Z3998 u63 63),Z386,Z386⟩,Z1051,(R u121 (R u109 Z2102 109) 121),Z3321⟩,⟨⟨Z543,Z4076,Z543,Z543⟩,(R u57 Z1242 57),Z2268,Z3564⟩,⟨(R u71 Z740 71),(R u30 Z1512 30),(R Z2591 u122 122),Z3763⟩⟩,⟨⟨⟨Z181,Z3940,Z181,Z181⟩,Z917,Z1819,(R u57 Z2925 57)⟩,⟨⟨Z450,Z4017,Z450,Z450⟩,(R Z1126 u94 94),Z2158,Z3373⟩,⟨⟨Z576,Z4111,Z576,Z576⟩,(R u121 Z1280 121),(R u109 Z2356 109),Z3609⟩,⟨Z787,(R Z1577 u63 63),(R Z2644 u123 123),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u65 Z840 65),(R u30 Z1608 30),(R u37 Z2716 37)⟩,⟨⟨(R u7 Z311 7),Z3963,(R u7 Z311 7),(R u7 Z311 7)⟩,Z964,Z1870,(R (R (R Z3078 u28 28) u52 52) u58 58)⟩,⟨⟨Z482,Z4042,Z482,Z482⟩,(R u71 Z1174 71),Z2225,Z3443⟩,⟨⟨Z652,(R Z4143 u120 120),Z652,Z652⟩,(R Z1388 u92 92),(R Z2485 u128 128),Z3660⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3902,(R u65 Z67 65),(R u65 Z67 65)⟩,Z879,Z1723,(R (R (R (R Z2800 u102 102) u117 117) u120 120) u126 126)⟩,⟨⟨(R u7 Z342 7),Z3982,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1017 u92 92),Z2023,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z512,(R Z4061 u120 120),Z512,Z512⟩,Z1209,Z2256,Z3508⟩,⟨⟨Z705,(R Z4166 u63 63),Z705,Z705⟩,(R (R Z1498 u94 94) u125 125),Z2551,Z3715⟩⟩,⟨⟨⟨Z155,Z3924,Z155,Z155⟩,Z902,(R (R Z1761 u97 97) u102 102),Z2879⟩,⟨⟨Z410,Z4002,Z410,Z410⟩,(R (R Z1075 u69 69) u117 117),Z2122,Z3325⟩,⟨⟨Z547,Z4085,Z547,Z547⟩,(R u57 Z1250 57),(R u109 (R u101 Z2307 101) 109),Z3572⟩,⟨(R u71 Z749 71),(R u62 (R u30 Z1516 30) 62),Z2606,Z3776⟩⟩,⟨⟨⟨Z185,Z3944,Z185,Z185⟩,Z922,Z1831,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z454,Z4022,Z454,Z454⟩,(R u7 Z1135 7),(R Z2167 u122 122),Z3386⟩,⟨⟨(R Z595 u92 92),(R Z4118 u48 48),(R Z595 u92 92),(R Z595 u92 92)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2381 u102 102) u126 126),Z3614⟩,⟨Z794,Z1582,Z2676,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3874,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,(R u65 Z849 65),(R Z1631 u28 28),Z2754⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3968,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z971,(R u37 Z1883 37),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z486,(R Z4046 u120 120),Z486,Z486⟩,Z1187,Z2232,Z3470⟩,⟨⟨(R u30 Z671 30),(R Z4148 u48 48),(R u30 Z671 30),(R u30 Z671 30)⟩,(R (R Z1392 u92 92) u123 123),(R u57 Z2490 57),Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3906,(R u65 Z71 65),(R u65 Z71 65)⟩,Z884,Z1728,Z2807⟩,⟨⟨(R u71 Z363 71),Z3987,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1021 u92 92),(R (R (R Z2060 u102 102) u103 103) u120 120),(R u62 Z3275 62)⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,Z1220,Z2260,Z3514⟩,⟨(R u7 Z714 7),(R u30 Z1503 30),(R (R Z2565 u52 52) u58 58),Z3722⟩⟩,⟨⟨⟨Z159,Z3928,Z159,Z159⟩,Z906,Z1787,(R Z2884 u52 52)⟩,⟨⟨(R u65 Z424 65),Z4008,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1106,Z2135,Z3335⟩,⟨⟨Z564,(R Z4095 u120 120),Z564,Z564⟩,(R u121 Z1265 121),(R u109 (R u101 Z2320 101) 109),Z3579⟩,⟨Z759,(R u62 (R u30 Z1520 30) 62),(R Z2618 u52 52),Z3783⟩⟩,⟨⟨⟨Z189,Z3949,Z189,Z189⟩,Z935,(R Z1844 u52 52),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z460,(R Z4027 u48 48),Z460,Z460⟩,(R u7 Z1143 7),Z2179,Z3408⟩,⟨⟨Z599,Z4126,Z599,Z599⟩,(R (R Z1339 u94 94) u122 122),(R u109 Z2411 109),Z3632⟩,⟨Z798,Z1586,Z2683,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3881,(R u1 Z39 1),(R u1 Z39 1)⟩,Z864,(R (R Z1656 u94 94) u128 128),(R u62 Z2764 62)⟩,⟨⟨(R u71 Z327 71),(R Z3973 u48 48),(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z992 u28 28) u52 52),(R u37 Z1910 37),(R u62 Z3166 62)⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,Z1194,Z2239,Z3488⟩,⟨⟨Z689,(R Z4154 u120 120),Z689,Z689⟩,Z1473,(R u57 Z2503 57),Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3910,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z889,Z1735,(R Z2832 u63 63)⟩,⟨⟨(R u71 Z367 71),(R Z3992 u48 48),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1041,(R u57 Z2080 57),Z3317⟩,⟨⟨Z535,(R Z4072 u48 48),Z535,Z535⟩,(R Z1232 u120 120),Z2264,Z3525⟩,⟨(R u7 Z725 7),(R u62 (R u30 Z1507 30) 62),Z2579,Z3752⟩⟩,⟨⟨⟨Z163,Z3934,Z163,Z163⟩,Z910,(R (R Z1813 u97 97) u103 103),(R u57 Z2921 57)⟩,⟨⟨Z441,Z4012,Z441,Z441⟩,Z1114,(R Z2142 u58 58),Z3351⟩,⟨⟨(R Z571 u28 28),Z4105,(R Z571 u28 28),(R Z571 u28 28)⟩,(R u121 Z1274 121),Z2347,Z3603⟩,⟨Z775,Z1558,Z2626,Z3792⟩⟩,⟨⟨⟨Z285,Z3954,Z285,Z285⟩,Z947,Z1857,(R u57 Z3013 57)⟩,⟨⟨Z472,Z4031,Z472,Z472⟩,(R u71 Z1158 71),Z2195,Z3427⟩,⟨⟨Z628,Z4134,Z628,Z628⟩,Z1358,Z2418,Z3644⟩,⟨Z802,Z1591,Z2693,Z3835⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
