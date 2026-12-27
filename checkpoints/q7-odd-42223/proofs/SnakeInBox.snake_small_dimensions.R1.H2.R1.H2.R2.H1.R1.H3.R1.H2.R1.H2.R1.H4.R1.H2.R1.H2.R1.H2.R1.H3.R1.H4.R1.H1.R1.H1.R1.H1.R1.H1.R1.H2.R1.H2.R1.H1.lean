import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2216610 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227943) (lf 155653) (lf 155653)) (node (lf 8265006124671624773784) (lf 126458065109076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 35738356244511) (lf 1876069)) (node (node (lf 112711552966797) (lf 3375461) (lf 112711552966797) (lf 112711552966797)) (lf 11745435815) (lf 125908377182341) (lf 16846250155)) (node (node (lf 117108525703317) (lf 15301640199) (lf 117108525703317) (lf 117108525703317)) (lf 7449468971) (lf 1728595) (lf 2056371)) (node (node (lf 51129237069837) (lf 138550008840236) (lf 51129237069837) (lf 51129237069837)) (lf 103915996881045) (lf 68725718605909) (lf 1153061709118554302))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (lf 15235080355) (lf 140200686117023) (lf 1062975421309026468)) (node (node (lf 5435957261) (lf 3408241) (lf 5435957261) (lf 5435957261)) (lf 128104447402149) (lf 12101532535098593296392) (lf 139104127639781)) (node (node (lf 1252017190627065862) (lf 10201194520) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 3288719405) (lf 121510330785989) (lf 8389615675)) (node (node (lf 8117414157133615939724) (lf 13087752250) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35737953542169) (lf 139103322218709) (lf 3195139))) (node (node (node (lf 13221798021) (lf 3375425) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 11806208975238511067168) (lf 1044962122311188646)) (node (node (lf 1812127763) (lf 3506557) (lf 1812127763) (lf 1812127763)) (lf 102816082665643) (lf 5436448781) (lf 140203773485287)) (node (node (lf 84628054252196339615170568) (lf 13892812828) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 106114751783081) (lf 14966907031) (lf 2072701)) (node (node (lf 14966595743) (lf 126456722931776) (lf 14966595743) (lf 14966595743)) (lf 9224227824150620029082) (lf 15101321435) (lf 3326221))) (node (node (node (lf 84122371432581) (lf 3457357) (lf 84122371432581) (lf 84122371432581)) (lf 99517413499013) (lf 680003) (lf 15638257833)) (node (node (lf 29138736029701) (lf 12080021511) (lf 29138736029701) (lf 29138736029701)) (lf 130304007577771) (lf 8707854109071898083468) (lf 1657385143260282928)) (node (node (lf 50031738707987) (lf 15033761832) (lf 50031738707987) (lf 50031738707987)) (lf 12148170899) (lf 15101272217) (lf 1153060609606779068)) (node (node (lf 10625612834976808796176) (lf 17046683715) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 139101174472885) (lf 9445746396616225063072) (lf 3490073)))) (node (node (node (node (lf 1335429) (lf 3424553) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 15436873830) (lf 1335331) (lf 1335331)) (lf 69823216705583) (lf 13134550210374361710628)) (node (node (lf 1302673) (lf 3506533) (lf 1302673) (lf 1302673)) (lf 15503581351) (lf 1026937276495052932) (lf 8389501035)) (node (node (lf 99516339626117) (lf 16912449543) (lf 99516339626117) (lf 99516339626117)) (lf 11879702695) (lf 14698586323) (lf 137454121795762)) (node (node (lf 10478164982626875768844) (lf 12080144436) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 846776247694688404) (lf 51132995575837) (lf 17249067261))) (node (node (node (lf 4630683653) (lf 3473717) (lf 4630683653) (lf 4630683653)) (lf 29139809902627) (lf 17114325167) (lf 65428391780391)) (node (node (lf 5436219409) (lf 3539313) (lf 5436219409) (lf 5436219409)) (lf 792726454291169416) (lf 1695949) (lf 139104127590573)) (node (node (lf 10671562903) (lf 125354526933016) (lf 10671562903) (lf 10671562903)) (lf 35737416605737) (lf 121510330671253) (lf 8255266875)) (node (node (lf 2214846491) (lf 15033909306) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 139103322218653) (lf 3293443))) (node (node (node (lf 188423) (lf 3522881) (lf 188423) (lf 188423)) (lf 95119098552483) (lf 141300197744801) (lf 7047274597)) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (lf 102816082649251) (lf 6241755149) (lf 1076488969238724782)) (node (node (lf 119307280507029) (lf 126454307012636) (lf 119307280507029) (lf 119307280507029)) (lf 106114751733905) (lf 122060287819926) (lf 1711436586065690716)) (node (node (lf 12819095703) (lf 1597519) (lf 12819095703) (lf 12819095703)) (lf 106115557187765) (lf 140202833862815) (lf 3260687))) (node (node (node (lf 684626317392527492) (lf 3473749) (lf 684626317392527492) (lf 684626317392527492)) (lf 8412526040113757855906) (lf 1728707) (lf 7449976939)) (node (node (lf 46731190509573) (lf 12885426183) (lf 46731190509573) (lf 46731190509573)) (lf 130304812884133) (lf 778319) (lf 974947)) (node (node (lf 102815008792731) (lf 139649252048936) (lf 102815008792731) (lf 102815008792731)) (lf 12550824099) (lf 6241869851) (lf 69826975227967)) (node (node (lf 106113677910169) (lf 1835087) (lf 106113677910169) (lf 106113677910169)) (lf 103915996946589) (lf 6778806307) (lf 3244315)))) (node (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 6644129827) (lf 138553766936676) (lf 6644129827) (lf 6644129827)) (lf 12953575611) (lf 128108474425541)) (node (node (lf 1433735) (lf 3457383) (lf 1433735) (lf 1433735)) (lf 31339370061861) (lf 5436399685) (lf 8389501029)) (node (node (lf 6641530511650192507012) (lf 85772107743256) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12819226795) (lf 1744981) (lf 2097384)) (node (node (lf 121508719730843) (lf 116560312827956) (lf 121508719730843) (lf 121508719730843)) (lf 12819161239) (lf 12839492372788972978204) (lf 17249067201))) (node (node (node (lf 10000343173) (lf 3227961) (lf 10000343173) (lf 10000343173)) (lf 55528894275619) (lf 35738356228145) (lf 108203214782563847118569510)) (node (node (lf 11879456905) (lf 3449251) (lf 11879456905) (lf 11879456905)) (lf 1044931881915941000) (lf 1794255) (lf 1135037413930401964)) (node (node (lf 1302679) (lf 92369446043676) (lf 1302679) (lf 1302679)) (lf 3288702993) (lf 990909030104334484) (lf 16980599003)) (node (node (lf 2080595991) (lf 139650460008506) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 139103053652125) (lf 3449251))) (node (node (node (lf 1237127) (lf 3457353) (lf 1237127) (lf 1237127)) (lf 125905692565667) (lf 1153027620231151792) (lf 7047274537)) (node (node (lf 1220629) (lf 10200743943) (lf 1220629) (lf 1220629)) (lf 1053944579064422562) (lf 14832771277) (lf 7449976913)) (node (node (lf 972865490711134356) (lf 98967321215016) (lf 972865490711134356) (lf 972865490711134356)) (lf 864788446778294416) (lf 15101272277) (lf 141304224768189)) (node (node (lf 18144022470681) (lf 1835075) (lf 18144022470681) (lf 18144022470681)) (lf 103916399665325) (lf 141302345490653) (lf 3391763))) (node (node (node (lf 24740957888517) (lf 3490139) (lf 24740957888517) (lf 24740957888517)) (lf 8412526040113757855876) (lf 6778626117) (lf 16040960235)) (node (node (lf 86321931657363) (lf 1597575) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488486540) (lf 1827023) (lf 1007699)) (node (node (lf 102815008776339) (lf 11543273516) (lf 102815008776339) (lf 102815008776339)) (lf 31339638464533) (lf 14967087323) (lf 14093884496544902398014)) (node (node (lf 123705863938201) (lf 15435874383) (lf 123705863938201) (lf 123705863938201)) (lf 7084401006900703232156) (lf 106993846205060452603936802) (lf 3490077)))) (node (node (node (node (lf 1089541) (lf 3391789) (lf 1089541) (lf 1089541)) (node (lf 12013838499) (lf 139654889193596) (lf 12013838499) (lf 12013838499)) (lf 12953575599) (lf 128108474179749)) (node (node (lf 927837191354318982) (lf 3391851) (lf 927837191354318982) (lf 927837191354318982)) (lf 89464347826474012186542088) (lf 7047094341) (lf 8389500973)) (node (node (lf 7822230220957683957892) (lf 102264782405656) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040583343) (lf 12544200349672429731860) (lf 2056315)) (node (node (lf 121508719730837) (lf 138550545711156) (lf 121508719730837) (lf 121508719730837)) (lf 11946737814) (lf 139103053766869) (lf 17248821441))) (node (node (node (lf 11074117765) (lf 3522875) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 11806208975238511067168) (lf 128108608413863)) (node (node (lf 7674638256168252833928) (lf 3391869) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 58827831877675) (lf 1925339) (lf 8523735143)) (node (node (lf 48930482233353) (lf 105563585773596) (lf 48930482233353) (lf 48930482233353)) (lf 4362477585) (lf 14564352151) (lf 17114816699)) (node (node (lf 6375858207) (lf 13893107776) (lf 6375858207) (lf 6375858207)) (lf 102816351084699) (lf 9298154428528259072156) (lf 3178765))) (node (node (node (lf 22541666230281) (lf 3195211) (lf 22541666230281) (lf 22541666230281)) (lf 125905692598437) (lf 1153027620096835744) (lf 7047258153)) (node (node (lf 46731190509587) (lf 11274616839) (lf 46731190509587) (lf 46731190509587)) (lf 11068532859376786243596) (lf 13758931085) (lf 7315529777)) (node (node (lf 1269787) (lf 13087604776) (lf 1269787) (lf 1269787)) (lf 3557187603) (lf 15101272217) (lf 141304224522429)) (node (node (lf 35736342732825) (lf 15435874371) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021037) (lf 8302034753247350751392) (lf 3375385))) (node (node (node (lf 95117487743109) (lf 3318163) (lf 95117487743109) (lf 95117487743109)) (lf 10846892702916925472774) (lf 55531042086981) (lf 16040943843)) (node (node (lf 117108525670547) (lf 14227767303) (lf 117108525670547) (lf 117108525670547)) (lf 3288719399) (lf 5436448785) (lf 679987)) (node (node (lf 1286173) (lf 116559775957036) (lf 1286173) (lf 1286173)) (lf 1387137825643986964) (lf 16846151899) (lf 141304358887615)) (node (node (lf 106113677861009) (lf 17046683727) (lf 106113677861009) (lf 106113677861009)) (lf 9298010295745849426076) (lf 15772475619) (lf 3178789))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3309863) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671624773776) (lf 138552693194836) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 69823350956091) (lf 59930162274341)) (node (node (lf 918820095555379332) (lf 3391845) (lf 918820095555379332) (lf 918820095555379332)) (lf 15503532199) (lf 1026937276964839618) (lf 9224444023324234498218)) (node (node (lf 99516071190661) (lf 15301927012) (lf 99516071190661) (lf 99516071190661)) (lf 4228243495) (lf 6107603027) (lf 1859795)) (node (node (lf 10477894764999764770828) (lf 139649520484396) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 103366241173668) (lf 51133398294557) (lf 1153061709118423230))) (node (node (node (lf 2483134469) (lf 3375413) (lf 2483134469) (lf 2483134469)) (lf 15235113123) (lf 12819325103) (lf 1062977070777794724)) (node (node (lf 2214731785) (lf 3441009) (lf 2214731785) (lf 2214731785)) (lf 97318121824393) (lf 12101532535098593280008) (lf 130307900350637)) (node (node (lf 10268893331) (lf 13892780056) (lf 10268893331) (lf 10268893331)) (lf 35737416622121) (lf 121510330785941) (lf 8523833451)) (node (node (lf 8117414155484147122316) (lf 12482895930) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 31339638497305) (lf 123709890928797) (lf 3227907))) (node (node (node (lf 7231862348606289805445) (lf 3408193) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88253503491431971867082756) (lf 1441187618644951072) (lf 1071984270166769830)) (node (node (lf 82814444134824463330082835) (lf 3539325) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 102815948431523) (lf 6241755205) (lf 140203773485231)) (node (node (lf 84628054252200188107210760) (lf 116558702215196) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 106114751766697) (lf 122060287918278) (lf 1711436586065690716)) (node (node (lf 10671579287) (lf 138551351017536) (lf 10671579287) (lf 10671579287)) (lf 9224227824150619963546) (lf 140202833862875) (lf 3162383))) (node (node (node (lf 92918464454789) (lf 3375445) (lf 92918464454789) (lf 92918464454789)) (lf 125906229502117) (lf 811075) (lf 15638241449)) (node (node (lf 46730922074117) (lf 12080701492) (lf 46730922074117) (lf 46730922074117)) (lf 103915460059301) (lf 1695823) (lf 1657385142991847472)) (node (node (lf 10404368998033204142098) (lf 125355600674856) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1532083) (lf 1794139) (lf 1139548160517701820)) (node (node (lf 88521357631641) (lf 17047249022) (lf 88521357631641) (lf 88521357631641)) (lf 106115557073053) (lf 1859683) (lf 3522841)))) (node (node (node (node (lf 1597573) (lf 3457321) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 16913268860) (lf 2617548835) (lf 2617548835)) (lf 69823216705567) (lf 13134568224772871192612)) (node (node (lf 1433745) (lf 3539301) (lf 1433745) (lf 1433745)) (lf 8486285992611741450374) (lf 1630279) (lf 68726792478821)) (node (node (lf 117108525670533) (lf 16912539772) (lf 117108525670533) (lf 117108525670533)) (lf 12819243183) (lf 14295916691) (lf 8523800679)) (node (node (lf 88521223397517) (lf 13087703092) (lf 88521223397517) (lf 88521223397517)) (lf 103366241058964) (lf 68725718556701) (lf 141304359002337))) (node (node (node (lf 4630814725) (lf 3506485) (lf 4630814725) (lf 4630814725)) (lf 55528088969251) (lf 17114325151) (lf 108203214782563847118798918)) (node (node (lf 9731940489) (lf 3359091) (lf 9731940489) (lf 9731940489)) (lf 1044931881915957412) (lf 1679555) (lf 130307497500845)) (node (node (lf 1253527) (lf 126454038577176) (lf 1253527) (lf 1253527)) (lf 26941055115281) (lf 990910679573217476) (lf 8255135803)) (node (node (lf 2214846487) (lf 125356808634426) (lf 2214846487) (lf 2214846487)) (lf 11585104751532957909034) (lf 139103053717709) (lf 3326211))) (node (node (node (lf 319495) (lf 3547567) (lf 319495) (lf 319495)) (lf 99517145063587) (lf 141300197728433) (lf 7047274597)) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (lf 129205167022243) (lf 7315496973) (lf 1144045712696787118)) (node (node (lf 88520954929289) (lf 138548935098396) (lf 88520954929289) (lf 88520954929289)) (lf 864788446912544936) (lf 122059885166742) (lf 1711436586065690716)) (node (node (lf 14966579351) (lf 1695939) (lf 14966579351) (lf 14966579351)) (lf 106115557187757) (lf 17114587355) (lf 3293455))) (node (node (node (lf 756683911430455428) (lf 3490133) (lf 756683911430455428) (lf 756683911430455428)) (lf 8412490009117514285188) (lf 1859779) (lf 7315742763)) (node (node (lf 46732801187861) (lf 12886007872) (lf 46732801187861) (lf 46732801187861)) (lf 6936768500368374268044) (lf 909391) (lf 974931)) (node (node (lf 102814874558611) (lf 98967589650476) (lf 102814874558611) (lf 102814874558611)) (lf 12550824083) (lf 6376087579) (lf 69826438225983)) (node (node (lf 123705863954585) (lf 1835215) (lf 123705863954585) (lf 123705863954585)) (lf 139100905971885) (lf 7181492323) (lf 3277083)))) (node (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 87650737709102135901454371) (lf 139653278580836) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115691405487) (lf 128108474425509)) (node (node (lf 1433759) (lf 3506535) (lf 1433759) (lf 1433759)) (lf 89462576903014139050622984) (lf 5973352519) (lf 7315693645)) (node (node (lf 7822122132367603810436) (lf 92369177608216) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 16040452267) (lf 46734814781461) (lf 2097368)) (node (node (lf 88521223348365) (lf 15033860148) (lf 88521223348365) (lf 88521223348365)) (lf 104465551376534) (lf 123709890978005) (lf 17249050849))) (node (node (node (lf 11074084997) (lf 3326265) (lf 11074084997) (lf 11074084997)) (lf 29140078370853) (lf 35738356228129) (lf 128108608643271)) (node (node (lf 11879587985) (lf 3187075) (lf 11879587985) (lf 11879587985)) (lf 1400875) (lf 1925327) (lf 1957999)) (node (node (lf 1253401) (lf 94568469331996) (lf 1253401) (lf 1253401)) (lf 35737416572945) (lf 990910679573102740) (lf 16980598971)) (node (node (lf 4228112411) (lf 12885450816) (lf 4228112411) (lf 4228112411)) (lf 138001528627387) (lf 9298167940976811344076) (lf 3482023))) (node (node (node (lf 1368199) (lf 3490121) (lf 1368199) (lf 1368199)) (lf 125906229436579) (lf 1153027620231151776) (lf 7047274537)) (node (node (lf 29138736029715) (lf 10201653272) (lf 29138736029715) (lf 29138736029715)) (lf 1417261) (lf 15906513101) (lf 7449976881)) (node (node (lf 972861642219094152) (lf 102265856147496) (lf 972861642219094152) (lf 972861642219094152)) (lf 1466419) (lf 1777877) (lf 139105067180221)) (node (node (lf 35736342749213) (lf 1835203) (lf 35736342749213) (lf 35736342749213)) (lf 103916399665309) (lf 141302345490593) (lf 3490067))) (node (node (node (lf 42334217805837) (lf 3244381) (lf 42334217805837) (lf 42334217805837)) (lf 1368103) (lf 6778691653) (lf 15906726115)) (node (node (lf 99516071190675) (lf 1695751) (lf 99516071190675) (lf 99516071190675)) (lf 8707709974640019669132) (lf 1958095) (lf 1007667)) (node (node (lf 120409073868947) (lf 13087637548) (lf 120409073868947) (lf 120409073868947)) (lf 1387139475112869924) (lf 16846135515) (lf 14093884496544365527102)) (node (node (lf 106113677893777) (lf 15436734566) (lf 106113677893777) (lf 106113677893777)) (lf 9298023808194401697964) (lf 15504023779) (lf 3522845)))) (node (node (node (node (lf 872488965) (lf 3440941) (lf 872488965) (lf 872488965)) (lf 15235063971) (lf 12953575583) (lf 1062977070778040516)) (node (node (lf 1187857) (lf 3457387) (lf 1187857) (lf 1187857)) (lf 89464347826477860678582280) (lf 5436383241) (lf 68726792429645)) (node (node (lf 7822230220957885309060) (lf 105563317338136) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 8781505959783715651750) (lf 12544182333624451366932) (lf 8523849851)) (node (node (lf 6936696433977169445004) (lf 139650057355316) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12752044182) (lf 121510733455517) (lf 1157564759124213952))) (node (node (node (lf 13221601413) (lf 3277119) (lf 13221601413) (lf 13221601413)) (lf 55528088969221) (lf 1441187619047669808) (lf 127008828350631)) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (lf 10994520702001000833058) (lf 1053962173398220994) (lf 7449927727)) (node (node (lf 84626873552489231146975240) (lf 10469531676) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 91880723694654925561987088) (lf 14967054487) (lf 16846250171)) (node (node (lf 10805829787) (lf 116561118134336) (lf 10805829787) (lf 10805829787)) (lf 138001260044443) (lf 1826911) (lf 3195149))) (node (node (node (lf 1677860873) (lf 3244363) (lf 1677860873) (lf 1677860873)) (lf 99517145063557) (lf 1597507) (lf 860201)) (node (node (lf 46732801122323) (lf 11275395112) (lf 46732801122323) (lf 46732801122323)) (lf 97318390292645) (lf 15906611405) (lf 1657385143260479568)) (node (node (lf 32437673631771) (lf 11274936360) (lf 32437673631771) (lf 32437673631771)) (lf 1482931) (lf 1777817) (lf 139104127525053)) (node (node (lf 35736342732817) (lf 15436636262) (lf 35736342732817) (lf 35736342732817)) (lf 139100906021021) (lf 9445746397716005191840) (lf 3408153))) (node (node (node (lf 95118293082253) (lf 3342687) (lf 95118293082253) (lf 95118293082253)) (lf 10847144907794593103878) (lf 125908377247941) (lf 16846282987)) (node (node (lf 117110136283283) (lf 14228185172) (lf 117110136283283) (lf 117110136283283)) (lf 4228259887) (lf 663569) (lf 13651140118577370775602)) (node (node (lf 18143888236557) (lf 15033794604) (lf 18143888236557) (lf 18143888236557)) (lf 1387139475112755220) (lf 14967070875) (lf 141304358756543)) (node (node (lf 123705863905425) (lf 17047347326) (lf 123705863905425) (lf 123705863905425)) (lf 9298023808193998979228) (lf 15504007331) (lf 3227941))))) (node (node (node (node (node (lf 1106053) (lf 3375401) (lf 1106053) (lf 1106053)) (node (lf 8265006124671624741008) (lf 139652204838996) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 69823350956079) (lf 13134568226422340206660)) (node (node (lf 9961593105864873607174) (lf 3424613) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11745419427) (lf 954875284410613892) (lf 1941613)) (node (node (lf 117108257235077) (lf 15435874311) (lf 117108257235077) (lf 117108257235077)) (lf 7449468967) (lf 5704933395) (lf 1859763)) (node (node (lf 10478164982626875818004) (lf 102266661453876) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 103366241173652) (lf 68725718605853) (lf 1153061708313116862))) (node (node (node (lf 4630618117) (lf 3391797) (lf 4630618117) (lf 4630618117)) (lf 8338730055520019054755) (lf 12819325087) (lf 1892455)) (node (node (lf 3288473609) (lf 3457393) (lf 3288473609) (lf 3288473609)) (lf 128104984289447) (lf 745549) (lf 139104127639725)) (node (node (lf 10268893331) (lf 116558433779736) (lf 10268893331) (lf 10268893331)) (lf 3288719401) (lf 117112149942421) (lf 8523833435)) (node (node (lf 8117414157133615890572) (lf 13893058618) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 35737953443865) (lf 139103322218701) (lf 3252619))) (node (node (node (lf 1105927) (lf 3440961) (lf 1105927) (lf 1105927)) (lf 88255274378863047984037892) (lf 141300197744829) (lf 1071983720075411622)) (node (node (lf 10134659219) (lf 3359103) (lf 10134659219) (lf 10134659219)) (lf 129204227498147) (lf 5167947789) (lf 140203773452463)) (node (node (lf 84628054252200188107194376) (lf 15033663516) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 97318390276241) (lf 122060287918230) (lf 208915598884972)) (node (node (lf 12819095707) (lf 139650862661696) (lf 12819095707) (lf 12819095707)) (lf 9224218816401005428890) (lf 17114603743) (lf 3211535))) (node (node (node (lf 92919001325701) (lf 3391829) (lf 92919001325701) (lf 92919001325701)) (lf 125905692565637) (lf 1614019) (lf 128108541542568)) (node (node (lf 46732801155093) (lf 12482723847) (lf 46732801155093) (lf 46732801155093)) (lf 130303739125925) (lf 663631) (lf 1657384043480219696)) (node (node (lf 10404369013426501148690) (lf 126455112319016) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1466531) (lf 6376104027) (lf 1153060608667254972)) (node (node (lf 106113677910173) (lf 14227767375) (lf 106113677910173) (lf 106113677910173)) (lf 139101174472877) (lf 6913040483) (lf 3162395)))) (node (node (node (node (lf 1204359) (lf 3506473) (lf 1204359) (lf 1204359)) (node (lf 2885984291) (lf 17047486590) (lf 2885984291) (lf 2885984291)) (lf 11732696719620923834398) (lf 13134568226422339960868)) (node (node (lf 1695889) (lf 3359079) (lf 1695889) (lf 1695889)) (lf 1384489) (lf 12027736546106338197510) (lf 59930565189677)) (node (node (lf 117110136348821) (lf 17046683655) (lf 117110136348821) (lf 117110136348821)) (lf 16040468655) (lf 1794259) (lf 17248887001)) (node (node (lf 121506840682651) (lf 12080242740) (lf 121506840682651) (lf 121506840682651)) (lf 12819259559) (lf 68725718491165) (lf 141304359002305))) (node (node (node (lf 78582687194285503361908741) (lf 3522869) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 29140078338083) (lf 9371810785588751483038) (lf 108203214782563847118798886)) (node (node (lf 10805715085) (lf 3391859) (lf 10805715085) (lf 10805715085)) (lf 1044928033423917192) (lf 1794253) (lf 139104127393965)) (node (node (lf 10671546515) (lf 138548666662936) (lf 10671546515) (lf 10671546515)) (lf 3288703017) (lf 990910679573217428) (lf 17114833147)) (node (node (lf 4228128799) (lf 126456320278586) (lf 4228128799) (lf 4228128799)) (lf 11585104751532957909018) (lf 121510330736797) (lf 3350935))) (node (node (node (lf 581639) (lf 3342663) (lf 581639) (lf 581639)) (lf 125905424130211) (lf 141300197630113) (lf 57731273498665)) (node (node (lf 10403111059) (lf 3473791) (lf 10403111059) (lf 10403111059)) (lf 1053937981860438178) (lf 100344827939109294114897932) (lf 1144045712428351662)) (node (node (lf 119307817394327) (lf 139648446742556) (lf 119307817394327) (lf 119307817394327)) (lf 864788446912544912) (lf 1777753) (lf 208915598770268)) (node (node (lf 14966841503) (lf 14227767363) (lf 14966841503) (lf 14966841503)) (lf 106115557187741) (lf 17114587295) (lf 3326223))) (node (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (lf 8412526037914533249156) (lf 1613893) (lf 7449960491)) (node (node (lf 46732801122309) (lf 1597447) (lf 46732801122309) (lf 46732801122309)) (lf 8707709976289488486564) (lf 1712335) (lf 974899)) (node (node (lf 120407060603027) (lf 102266124582956) (lf 120407060603027) (lf 120407060603027)) (lf 1482805) (lf 6107586587) (lf 14093884496544902529118)) (node (node (lf 88521223381137) (lf 15301640271) (lf 88521223381137) (lf 88521223381137)) (lf 139100905971869) (lf 6913024035) (lf 3326235)))) (node (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (lf 106115691405471) (lf 130307766132933)) (node (node (lf 1695903) (lf 3539303) (lf 1695903) (lf 1695903)) (lf 89464347826477860678582308) (lf 5436399625) (lf 7315693613)) (node (node (lf 7822230220957885309074) (lf 94568200896536) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 12819226791) (lf 51132995510293) (lf 1900760)) (node (node (lf 103914654638229) (lf 125356405981236) (lf 103914654638229) (lf 103914654638229)) (lf 12752142502) (lf 139103322218715) (lf 17249050817))) (node (node (node (lf 13221568645) (lf 3359035) (lf 13221568645) (lf 13221568645)) (lf 55528357437477) (lf 35738356162593) (lf 131407277777095)) (node (node (lf 14027071633) (lf 3219847) (lf 14027071633) (lf 14027071633)) (lf 32438747504683) (lf 1794243) (lf 7449960551)) (node (node (lf 18143619751945) (lf 98966515908636) (lf 18143619751945) (lf 18143619751945)) (lf 4362477609) (lf 14967054547) (lf 17114816747)) (node (node (lf 6375596059) (lf 13087801408) (lf 6375596059) (lf 6375596059)) (lf 105015911211163) (lf 8265136760400524181660) (lf 3514795))) (node (node (node (lf 1630343) (lf 3539273) (lf 1630343) (lf 1630343)) (lf 99517413531813) (lf 9445602264933595480224) (lf 860261)) (node (node (lf 46730922074131) (lf 10469212167) (lf 46730922074131) (lf 46730922074131)) (lf 11068532859376786292772) (lf 14832738501) (lf 7449944113)) (node (node (lf 972865490711134344) (lf 105564391079976) (lf 972865490711134344) (lf 972865490711134344)) (lf 3959857203) (lf 14564368537) (lf 141304224653533)) (node (node (lf 35736342749209) (lf 15301640259) (lf 35736342749209) (lf 35736342749209)) (lf 139100906021045) (lf 123709890961569) (lf 3178773))) (node (node (node (lf 9887797112474236461060) (lf 3277149) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 56627600613411) (lf 5704818693) (lf 16846266603)) (node (node (lf 117108257235091) (lf 1105999) (lf 117108257235091) (lf 117108257235091)) (lf 8707709976289488437388) (lf 1712209) (lf 811091)) (node (node (lf 981871590655615122) (lf 11543371820) (lf 981871590655615122) (lf 981871590655615122)) (lf 1387139475112869908) (lf 14832853147) (lf 14093884494345342271550)) (node (node (lf 123705863938193) (lf 16912449615) (lf 123705863938193) (lf 123705863938193)) (lf 9298023808194401697948) (lf 15772459235) (lf 3178785)))) (node (node (node (node (lf 2483101701) (lf 3457325) (lf 2483101701) (lf 2483101701)) (lf 11476983971) (lf 17114341567) (lf 1062977070778040484)) (node (node (lf 1140957193) (lf 3285391) (lf 1140957193) (lf 1140957193)) (lf 89464347826477860678565896) (lf 12101532530699875680264) (lf 68726792429613)) (node (node (lf 1237015) (lf 10201096216) (lf 1237015) (lf 1237015)) (lf 1450033) (lf 12544200348022960848916) (lf 8389615723)) (node (node (lf 8117288054694580748428) (lf 105565599039546) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 104465551376534) (lf 139103053766813) (lf 3162371))) (node (node (node (lf 11074183301) (lf 3309887) (lf 11074183301) (lf 11074183301)) (lf 29140078338053) (lf 1441187619047669792) (lf 1071984270166999238)) (node (node (lf 1812111379) (lf 3441021) (lf 1812111379) (lf 1812111379)) (lf 10994736874783114616866) (lf 1679437) (lf 8523735087)) (node (node (lf 84628054144109948558278664) (lf 13087506460) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 97318524526761) (lf 14564253847) (lf 16846119099)) (node (node (lf 10805829783) (lf 15033958464) (lf 10805829783) (lf 10805829783)) (lf 7010609527555859234970) (lf 1576312102422429726) (lf 3244301))) (node (node (node (lf 2751602697) (lf 3260747) (lf 2751602697) (lf 2751602697)) (lf 125906229469349) (lf 565315) (lf 15638257893)) (node (node (lf 29139004497941) (lf 11543085063) (lf 29139004497941) (lf 29139004497941)) (lf 103915728511147) (lf 14832738445) (lf 1657385143260479536)) (node (node (lf 32437539397651) (lf 13892911144) (lf 32437539397651) (lf 32437539397651)) (lf 12550840499) (lf 15101272277) (lf 1153060609606910172)) (node (node (lf 35736342700049) (lf 16912449603) (lf 35736342700049) (lf 35736342700049)) (lf 106115557138605) (lf 9445746397716005126304) (lf 3424537))) (node (node (node (lf 112711552868493) (lf 3514795) (lf 112711552868493) (lf 112711552868493)) (lf 11342766243) (lf 117111747289221) (lf 16040943787)) (node (node (lf 86321931657349) (lf 1835015) (lf 86321931657349) (lf 86321931657349)) (lf 7449485359) (lf 123709085556881) (lf 2056419)) (node (node (lf 51129505521691) (lf 125355869110316) (lf 51129505521691) (lf 51129505521691)) (lf 103915996995749) (lf 9224371956933029675162) (lf 140204578824383)) (node (node (lf 7084274890716363292816) (lf 15034122324) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 1564735) (lf 15772442787) (lf 3309861))))) (node (node (node (node (node (lf 1204357) (lf 3408169) (lf 1204357) (lf 1204357)) (node (lf 8265006124671490523280) (lf 15302656100) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 69823350956063) (lf 13134568226422340206628)) (node (node (lf 1187975) (lf 3457381) (lf 1187975) (lf 1187975)) (lf 15503515811) (lf 1026932878448541828) (lf 7315742821)) (node (node (lf 117110136316053) (lf 15436144742) (lf 117110136316053) (lf 117110136316053)) (lf 7449600047) (lf 1745107) (lf 1728691)) (node (node (lf 10478164980977407000588) (lf 105565196386356) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 99517749035156) (lf 68725718556749) (lf 1148555359906676926))) (node (node (node (lf 2483200005) (lf 3424565) (lf 2483200005) (lf 2483200005)) (lf 1351717) (lf 17114325179) (lf 61029808365607)) (node (node (lf 5436088337) (lf 3482023) (lf 5436088337) (lf 5436088337)) (lf 128104447402121) (lf 12175328519692063703106) (lf 139104127590605)) (node (node (lf 10671562903) (lf 15033630744) (lf 10671562903) (lf 10671562903)) (lf 4362477615) (lf 121510599237781) (lf 8523833403)) (node (node (lf 1302559) (lf 116560715481146) (lf 1302559) (lf 1302559)) (lf 1405154423310975000) (lf 123709890863261) (lf 3285391))) (node (node (node (lf 73735) (lf 3473729) (lf 73735) (lf 73735)) (lf 88255274414891845003001860) (lf 141300197744817) (lf 1908841)) (node (node (lf 10403094675) (lf 3383707) (lf 10403094675) (lf 10403094675)) (lf 129205167038635) (lf 7315628109) (lf 1144045712696983758)) (node (node (lf 84122774184073) (lf 125354795368476) (lf 84122774184073) (lf 84122774184073)) (lf 106114751766673) (lf 118761350283414) (lf 208915598884956)) (node (node (lf 14966579355) (lf 1695811) (lf 14966579355) (lf 14966579355)) (lf 9224227823600260169882) (lf 15101321375) (lf 3244303))) (node (node (node (lf 92919001391241) (lf 3424597) (lf 92919001391241) (lf 92919001391241)) (lf 125906229436549) (lf 1630403) (lf 1925227)) (node (node (lf 29139004465157) (lf 12483354682) (lf 29139004465157) (lf 29139004465157)) (lf 130304007577765) (lf 647239) (lf 1007735)) (node (node (lf 87421711769747) (lf 138549740404776) (lf 87421711769747) (lf 87421711769747)) (lf 1466515) (lf 6241869907) (lf 2089087)) (node (node (lf 123705863954589) (lf 14228774996) (lf 123705863954589) (lf 123705863954589)) (lf 139101174472861) (lf 7181475939) (lf 3195163)))) (node (node (node (node (lf 1335431) (lf 3522857) (lf 1335431) (lf 1335431)) (node (lf 3422904355) (lf 126459138850916) (lf 3422904355) (lf 3422904355)) (lf 11732696719070832476190) (lf 130307766132963)) (node (node (lf 1302663) (lf 3408231) (lf 1302663) (lf 1302663)) (lf 26940786663461) (lf 1035941177349128326) (lf 68726792478765)) (node (node (lf 117110136283269) (lf 17046757502) (lf 117110136283269) (lf 117110136283269)) (lf 11745452199) (lf 1728659) (lf 17181769944)) (node (node (lf 121506572230805) (lf 13893009460) (lf 121506572230805) (lf 121506572230805)) (lf 12013854871) (lf 12839352759550854397980) (lf 17249067233))) (node (node (node (lf 9463472261) (lf 3211577) (lf 9463472261) (lf 9463472261)) (lf 55528357404707) (lf 1581121) (lf 108203214755541699262988326)) (node (node (lf 10805715081) (lf 3252619) (lf 10805715081) (lf 10805715081)) (lf 1044931881915957384) (lf 1925325) (lf 1067481769849749676)) (node (node (lf 1237139) (lf 139648178307096) (lf 1237139) (lf 1237139)) (lf 4362477613) (lf 972894631594852500) (lf 16980599019)) (node (node (lf 6375612447) (lf 138550948364346) (lf 6375612447) (lf 6375612447)) (lf 11585104749883086422042) (lf 139103053717661) (lf 3424517))) (node (node (node (lf 1122439) (lf 3424585) (lf 1122439) (lf 1122439)) (lf 99517413499043) (lf 869299194305052832) (lf 860263)) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1053944579064430763) (lf 14027432133) (lf 7449976937)) (node (node (lf 720660063086346376) (lf 94569274638376) (lf 720660063086346376) (lf 720660063086346376)) (lf 864788446912512144) (lf 5973385241) (lf 141304224768221)) (node (node (lf 1318945) (lf 14228676692) (lf 1318945) (lf 1318945)) (lf 139101174472891) (lf 9371954918371161129118) (lf 3358995))) (node (node (node (lf 24740957921293) (lf 3359067) (lf 24740957921293) (lf 24740957921293)) (lf 8412526040113556504708) (lf 5704884293) (lf 109412288176133265261609002)) (node (node (lf 83418980732527781374738436) (lf 1105987) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 8707655931444491223180) (lf 1695943) (lf 1007715)) (node (node (lf 120409073885339) (lf 105564659515436) (lf 120409073885339) (lf 120409073885339)) (lf 31339638579221) (lf 104576584825608357357961242) (lf 14093884496544902529086)) (node (node (lf 106113677893785) (lf 15302516836) (lf 106113677893785) (lf 106113677893785)) (lf 139100905906333) (lf 7181459491) (lf 3391773)))) (node (node (node (node (lf 873787397950718084) (lf 3375405) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11476967587) (lf 139653412798566) (lf 11476967587) (lf 11476967587)) (lf 140200686117051) (lf 130307766132901)) (node (node (lf 1695919) (lf 3359083) (lf 1695919) (lf 1695919)) (lf 89464347790445215167578120) (lf 5973352517) (lf 8389501005)) (node (node (lf 7822230218758660702340) (lf 98966247473176) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 16040452263) (lf 12544200349672429731908) (lf 17181769944)) (node (node (lf 121508719763613) (lf 126455917625396) (lf 121508719763613) (lf 121508719763613)) (lf 12752142486) (lf 123709890977949) (lf 141304224555201))) (node (node (node (lf 10000375941) (lf 3440955) (lf 10000375941) (lf 10000375941)) (lf 29139809902597) (lf 35737953509409) (lf 131407277777063)) (node (node (lf 14027202705) (lf 3375485) (lf 14027202705) (lf 14027202705)) (lf 32438613270563) (lf 1925315) (lf 8523735147)) (node (node (lf 48930482233365) (lf 102265050841116) (lf 48930482233365) (lf 48930482233365)) (lf 3288670225) (lf 14564352199) (lf 17114816731)) (node (node (lf 4228112407) (lf 12885549120) (lf 4228112407) (lf 4228112407)) (lf 138001528610971) (lf 9298167940976811278492) (lf 3547567))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (lf 95119098552453) (lf 1153027620231053472) (lf 7047258153)) (node (node (lf 29139004465171) (lf 10470088732) (lf 29139004465171) (lf 29139004465171)) (lf 11068532859376786292748) (lf 15906480325) (lf 7449747505)) (node (node (lf 972865490711117960) (lf 11274838056) (lf 972865490711117960) (lf 972865490711117960)) (lf 3557187619) (lf 1843417) (lf 141304224653501)) (node (node (lf 18143888220177) (lf 15302418532) (lf 18143888220177) (lf 18143888220177)) (lf 103916399599773) (lf 9445746397716005191888) (lf 3277079))) (node (node (node (lf 9887797121270329483268) (lf 3162463) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 56628003282983) (lf 6778560517) (lf 15906726059)) (node (node (lf 99516339626131) (lf 1695879) (lf 99516339626131) (lf 99516339626131)) (lf 1433647) (lf 663629) (lf 811059)) (node (node (lf 981886983952621714) (lf 13892943916) (lf 981886983952621714) (lf 981886983952621714)) (lf 11363446580124630417428) (lf 14967070931) (lf 141304358985951)) (node (node (lf 123708011454621) (lf 16913129596) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401632412) (lf 15369789603) (lf 3359011)))) (node (node (node (node (lf 4630585349) (lf 3522861) (lf 4630585349) (lf 4630585349)) (lf 12013854883) (lf 140200686117039) (lf 1044961022799544484)) (node (node (lf 2214731789) (lf 3375473) (lf 2214731789) (lf 2214731789)) (lf 92919941079177) (lf 12101532535097922191368) (lf 59930162339885)) (node (node (lf 17044108140563) (lf 13087473688) (lf 17044108140563) (lf 17044108140563)) (lf 26941189365801) (lf 12544200349672429617172) (lf 8389615707)) (node (node (lf 8117414157133615939732) (lf 12482797626) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953542185) (lf 123709890928845) (lf 3187075))) (node (node (node (lf 13221666949) (lf 3350935) (lf 13221666949) (lf 13221666949)) (lf 55528894341157) (lf 1441187619047604256) (lf 1071984270166999206)) (node (node (lf 5570207763) (lf 3473789) (lf 5570207763) (lf 5570207763)) (lf 10994736881380318601250) (lf 7315529805) (lf 69826438324327)) (node (node (lf 84628054252200188107210772) (lf 10469629980) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 106114751783085) (lf 14161600663) (lf 9372081034554964132026)) (node (node (lf 12819112095) (lf 125357211287616) (lf 12819112095) (lf 12819112095)) (lf 9224227824150620029098) (lf 1576329145188204574) (lf 3293453))) (node (node (node (lf 2751668233) (lf 3342667) (lf 2751668233) (lf 2751668233)) (lf 125905424130181) (lf 581699) (lf 128108608659625)) (node (node (lf 46731190542357) (lf 11543830572) (lf 46731190542357) (lf 46731190542357)) (lf 97318390292621) (lf 15906480269) (lf 13577299093589848621104)) (node (node (lf 50031738724379) (lf 116559507521576) (lf 50031738724379) (lf 50031738724379)) (lf 12148170915) (lf 14564368537) (lf 1153060609606910140)) (node (node (lf 10625473221738958618640) (lf 16913031292) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 106115557138589) (lf 9445746397715736690848) (lf 3473689))) (node (node (node (lf 95118293049477) (lf 3228003) (lf 95118293049477) (lf 95118293049477)) (lf 127004935774371) (lf 125907840311429) (lf 15772442795)) (node (node (lf 99516339658901) (lf 1835143) (lf 99516339658901) (lf 99516339658901)) (lf 4228243499) (lf 123159329751244) (lf 2056403)) (node (node (lf 51129237069845) (lf 126455380754476) (lf 51129237069845) (lf 51129237069845)) (lf 99517816152213) (lf 1810525) (lf 1153061709118554334)) (node (node (lf 8264866511433774596240) (lf 125358553464916) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 35738356244527) (lf 8634112179769926238370) (lf 3211559))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5a50dc32f0875 0x79c04c44b7896e 0xed41784a1d83ea 0x22cc41043b587ae) (w 0x22ec41248218f86 0x28863908744943f 0x1d72511c7b1104d 0x22bc42d4a258b42)) (q (w 0x289e00184a70f46 0x2122514c8bb10c9 0x229c44348498f6e 0x181c516c8291457) (w 0x1e8e3d287a2945f 0x22d43e247a58006 0x28c600180850f42 0x614038815d02b6))) (q (q (w 0x22c44224a338312 0x1c008826a946b 0x28e62ad8712946f 0xe6251dc12f0731) (w 0x28f600b828b018a 0x1c4a51fc8c71119 0x154c3894a418abe 0x291645d88b89487)) (q (w 0x22ec4214a479086 0x292e523843c9493 0x21aa526c35506e9 0x288c45e4a4f8f6a) (w 0xd543a5837514a3 0x2956236851a94a7 0xdca52bc23f06e5 0x1ec04c4a598466)))) (q (q (q (w 0x2143d687cc94b7 0xbd23e6c84d0f5b 0x4341c4484d80f6 0x297e113861c94bb) (w 0x262530c8ab0df5 0x162c3a34a6383f6 0x299e527882a94cb 0x1d1c45588c7116d)) (q (w 0x22ec3ed48ab8df6 0x150a412c82514d3 0x1edc4164a6b8a0e 0x2102536c375105b) (w 0x14243844a6f918e 0x29ce2a9871494e3 0x190c2fc83190d95 0xd6c14183950c82))) (q (q (w 0x29de283870894eb 0x110a53cc5bb0ed9 0x1ae436e4a7b83b2 0x2236446862c94fb) (w 0xe5a53fc7330e11 0x231c4624a8186b6 0x2a16331861c9507 0xe5a543c12b0a8d)) (q (w 0x2a2e1b18a898256 0x1dbc462ca6f1189 0xd8407d838494df 0x2a3e541889e951b) (w 0x2282548c6dd0eda 0x141c2a34a93948a 0x2a5e2af8714952b 0x2a6638686190a5d))))) (q (q (q (q (w 0x110a54dc5530a5d 0x19743884a9d948e 0x2a862d0852c953f 0x1d7a551c5530a59) (w 0x16bc3b04aa58e5a 0x2a862ae8aa0954f 0x16da554c5a30a59 0x22d442c4aab8972)) (q (w 0x2ab604284a70f8a 0x1d92557c1c702e9 0x2ac6353862109aa 0x10fa559c35b0705) (w 0x19743874ab5918a 0x2ae6537843a956f 0x2aee4fe878f1409 0x2af64c387951331))) (q (q (w 0x26864d088e7002d 0x33a442c8b11109 0x273c00b4abf8a16 0x204645a8810939f) (w 0x1d7a560ca1f1085 0x29244414ac38d52 0x2b16458881a9493 0x2b1e1b080f30709)) (q (w 0x209a564c3e10709 0x22ec40c4ac5958a 0x1f9e45a87e69033 0x14b2565c58b0e95) (w 0xd7c1c14acd8a12 0x2b4620b83c0959f 0x220a569c24b0705 0x2b5e4508ad59176)))) (q (q (q (w 0x207256cc3410131 0x2b6e45f881d914e 0x20a23f9c7b70fe5 0xa041574add8f66) (w 0x6fc04c4adf8682 0x2302571c30b15c3 0xd941c94ae590fa 0x10641cd4ae784fa)) (q (w 0x229c4344ae98502 0x105404c4aeb910e 0x2bb65168608882b 0x10743c04aef86ee) (w 0x9f41b2839895e3 0x2bd645388be95e7 0x2b6e16c8adb0e89 0x2bde28e86f10e8d))) (q (q (w 0x1d1257cc7210e8d 0xf1a57dc71b0d3a 0x1aa43ae4afd8e72 0x1cb43ae4aff8e5a) (w 0x2c0e1f583829603 0x2c1626b84d50eb9 0x7f2583c42b072d 0x2c262eb85e10382)) (q (w 0x110c585cac106f5 0x1fbe45d87ee961b 0x1872587c24f1605 0x17cc30d4b118d52) (w 0x2c5656084429627 0x146a58bc3110131 0xa0404c4b1994ce 0x2c7620883969637)))))) (q (q (q (q (q (w 0x108620f84210131 0x113a58fca83116d 0x109c1cb4b218836 0x2c961ed87609647) (w 0x2c5a593c33d0131 0x2c5e1e083c5037e 0x1b8a20ac4130829 0x141c2964b298d72)) (q (w 0xb0c1e24b2b8b5e 0x2cbe12482a8965b 0x1e2c598c5c50f05 0x2cd613982249667) (w 0x1fc259bc7890ec1 0x108c1df47f18f6a 0x2cee1e883c09673 0x2a9242cc859094d))) (q (q (w 0x1a1416c4aa58f1a 0x140c2c0851c967b 0x2ce61608b38967f 0x2640b484250781) (w 0x1bcc3a34b399672 0x2cbe1a18b2e9683 0x1ed445e886b15ed 0x1ed6413882b0f62)) (q (w 0x22f4433c8b110cd 0x1be43a3851d15ef 0x1ed63da83790de6 0x2d0e18b830d055d) (w 0x2d160f781f11379 0x2d1e3048a2d06e5 0x1dc25a4c6ef0de6 0xeaa5a5c6ed0de6)))) (q (q (q (w 0x1b9c3b94b4d8e4e 0x1be428d47738eea 0x1dd6072854f06ea 0x71e0e3857b0b9d) (w 0x8061008089040d 0x1b2c18c8313077d 0x22c445e42078ce2 0xde45288744969f)) (q (w 0x1c6c3a24b5186aa 0x2d562f2860696a7 0x129a5abc35506e5 0x26242bc79f10ae) (w 0x14aa5acc0b3061a 0x73c21e4b5b8a12 0x2d7e093809896bb 0x17062e0850d0a85))) (q (q (w 0x2d8612f84810c3d 0x14aa552c3e11549 0x22cc3ea4b6388f6 0x3be00180ef0f3a) (w 0x20ea3eac0b30131 0x21420787c9113a 0x1fd402f81de881f 0xc0c04287c30f3e)) (q (w 0x1e7e0538295053a 0x115a41dc35d0705 0x5d25b2c1f90692 0x2da60638b678aea) (w 0x9a6134800904e1 0x9c61b184110781 0x14ca5b5c0e506f5 0x5d25b6c5a10aba))))) (q (q (q (q (w 0xef439e8b6f8386 0x14245b74b71877e 0x2ae25b7c709078e 0x1d1255cc6f30dda) (w 0x22e45b9c6070dde 0xec41fb48839106 0x291c21d48b9888a 0x25fc330894e96eb)) (q (w 0x18342f2823f0472 0xe625bbc6470c0a 0x7ac5314b798256 0x135c01a848483d7) (w 0x298e156861d0c3e 0x298a5bdc35b0731 0xbca531cb6104be 0x181a5bec3d9058e))) (q (q (w 0x22f4443874b0dde 0x209c41487b10f66 0x2dfe51a87dc8f63 0x1f825c0c13f0872) (w 0x70c0bb4b8390fa 0xc3c10e82d0970b 0x2e2604082f4970f 0x1e9e25387a710b9)) (q (w 0x9f41ca485d90ea 0x2e36353861c9717 0x146a0a5c14b0551 0x197c30e4b8f81ca) (w 0xf943ca87649723 0x2e563c98a0c9727 0x5125cbc5610e25 0x1c3a5ccc54f00be)))) (q (q (q (w 0x28e44974b9b8aae 0x2e7e3318710973b 0xff45d0c2730729 0x2e963c98b969747) (w 0x1c4c5d3c5571419 0x146a5d5c72d1753 0x11cc5d6c6090dea 0x2ec62ad8714975f)) (q (w 0x2eaa066c0cd1709 0xa525c2c72d172a 0x19543064bab84e6 0x1ecc4438bb388e6) (w 0x2ede37f8a86976b 0x24ba5dcc5e50c09 0x2b544034bbb8ab6 0x21925dfc60d177b))) (q (q (w 0x229c3ef486594d2 0x22c21647df9016 0x2f060ec843c94d3 0x202242dc85b094d) (w 0xa742208a35946a 0x2f1612e83829787 0xa725e3c8b11011 0x1c041c14bc9946a)) (q (w 0xe6418a83969797 0x1c0400880c5147a 0x2f363ca8710947b 0x202a5e7c2830729) (w 0x20417947b38f66 0x1784267852a97a3 0x4341c24bd38dfe 0x2f5e2f2862a97ab))))))) (q (q (q (q (q (q (w 0x2125ecc11d072d 0x210c21e47c58f8a 0x2f761d089c497b7 0x1f8a5efc55d0e25) (w 0x22c43ee47b78f6e 0x202402f829c8fbb 0x1d123f1c8451162 0x2b943f048098d22)) (q (w 0x221e57a88868fc3 0x221c3024af58e86 0xcec410808497c3 0xd1c19f80988677) (w 0x2f8e331861e9043 0x1b925f2c6911425 0x2f925f3c7451526 0x9cc14d4be58cc6))) (q (q (w 0x2fae2ab871297d3 0x2bdc28c4bed8f32 0x202a5f8c74b17df 0x2b765b5880b95ba) (w 0x2ee25f9c6f90a31 0xe841bd4bb988e6 0x2fde378851897eb 0x289a5f4c05717d1)) (q (w 0x18125fcc5eb0bda 0x221c3034bfb95d6 0x1bcc37b874b17fb 0x300601a806897ff) (w 0x14ba601c3df0715 0x9c2602c3870e0e 0xc545704c078e76 0xdd2570c399072e)))) (q (q (q (w 0x220a604c145104a 0x2dfc22148839176 0xe72606c1431817 0x195c14e4c0f84e6) (w 0xf441c44c118472 0x141c2974c1386ba 0x129e42f84a6982b 0x146242fc0dd1811)) (q (w 0x30661ba8c1794ce 0x151260dca3f1009 0xd0c2284c1d8aae 0x152428685ce983f) (w 0x1e740014c218a8e 0x1c6c3b8479d9166 0x30961aa83789847 0xbaa613c2c30449))) (q (q (w 0xb32614c2490586 0xdbc28d4c2b8cfa 0x2d3c3a3436f8df2 0x239c04c4827904e) (w 0x30b64138374969f 0x30be37686eb1831 0x1d32618c5f30c79 0x262435c86b15ca)) (q (w 0x1b22572c4290856 0x1c0433d83950506 0x19ee3c2878309e6 0x258a619c34915b1) (w 0x26261ac23f0466 0xe6a61bc41b0832 0x1acc3b74c39823a 0x209e38d88269877))))) (q (q (q (q (w 0x54261ec2810729 0x49c58d4c3f8256 0x190a58dc397072a 0x188a620c4f309de) (w 0x202c14a4c4388da 0x231c4464c4586ee 0xf2c20b8454911b 0x15cc2ba83c088ab)) (q (w 0x16ce26d85b2988f 0xef2624c23912f9 0x1f221dec3c30e02 0x12c42dc43c3913a) (w 0x1c6c3a345b98952 0x4a42e385488f93 0x22760758c2c8253 0x188a360c6c10f01))) (q (q (w 0x22cc3fa4c4b84b2 0x1812626c0850f86 0x96417a4c4f88e6 0x244c11c892898a3) (w 0x1cec16383be98a7 0x315262bc36318ab 0x316e1b18c5987ae 0xe4a5a7c9a5169d)) (q (w 0xd8c1c9c05100a6 0x15225a7cb4f0132 0x2fbc3a34c5d8256 0xa04380839497df) (w 0xdea62fc67b0f06 0xbc2630c74714a2 0xdd2631c4db09ba 0x15c43c14bf397e6)))) (q (q (q (w 0x2408c45738ae6 0x319e380878298cb 0x150a634c131072d 0x31b63b68c6b8b76) (w 0x58c00187a30fd1 0x31be16282248f47 0xefa638c73b077d 0x58c1d74c738586)) (q (w 0x29864638a6098eb 0xe5a63bc6f706ed 0x1bdc3034c79825e 0x31f62fb822498f7) (w 0x20d2571c0b315c5 0x212c41c4835918e 0x31fe46183ad1073 0x27aa597c067165d))) (q (q (w 0x1a141764c818bb2 0x18c1544c838566 0x1e863d08002990b 0xd641ab82370f49) (w 0x322639c8786990f 0x21244ec58b1139 0x19a43b643c38786 0x32362e285da9917)) (q (w 0x18b2647cbf70e8d 0x3202648c6b90bca 0x71a640c4f109da 0x63c5b441c789e2) (w 0x30ae1898c2a96d3 0x17fa247c467091d 0x13cc36645ff88d6 0x1b2e27986ca8d9b)))))) (q (q (q (q (q (w 0x1222363c4f30d8d 0x1194243448988ca 0x120e2328482890f 0x1b222e7c4f10b9d) (w 0x14c14546c989e6 0x13fe27684fe8517 0x1aa034c04f00d1 0x1194242406b809e)) (q (w 0x2c3e1af8b0e890b 0x30025acc4f316b1 0x109c6444c01809e 0x48602481209913) (w 0x12322dfc4e90b7d 0x13a42de448d809a 0x17c623185f08b7b 0x9ea13cc04b04f1))) (q (q (w 0x1a945be427b8096 0x324e1b1839696fb 0x81a5e9c59f17a5 0x118c5fc420789e6) (w 0x2ce61b18b3897f3 0x28f2531c00b14c5 0x13943cf4a3d8026 0x1eae3d580028f3f)) (q (w 0xb2001c7a90005 0x1f1c042402d8f5e 0x1ebe3e180848f53 0x30a042c7cb0109) (w 0x1f4c06147c38fa2 0x30e3e780c28f8f 0x1332109c7f70425 0x21c42b744cd90c2)))) (q (q (q (w 0x15be437856e8f97 0x19ba2f8c87f0be1 0x226c33747cf9132 0x19be44b866e8fa3) (w 0x30a37dc8ad0df5 0x231c10940c3918e 0x15be463856e8427 0x2142337c8c70cdd)) (q (w 0x229c44847d3914e 0x214645388a48fef 0x1f42266c8a70999 0x21f442947d1914e) (w 0x1f1e43e87c690a7 0x1f0a3e5c87d0f95 0x22ec3e747c39176 0x1bee45d86fa8f9f))) (q (q (w 0xb2427c8b1109d 0x212c40f402d9162 0x203e425880e903f 0x1f92425c8b310ed) (w 0x22cc3d747e59166 0x1eee45a87ba8f5f 0x21623d0c8b50f41 0x22bc3fd4859916a)) (q (w 0x200645788008ff7 0x17c2418c8af1061 0x21e43df45f1915e 0xe43c80028f7f) (w 0x1f02042c8790109 0x20fc3f647c1907e 0x20ce41f88328fdb 0x5a3d5c83f0f55))))) (q (q (q (q (w 0x119400b446b88d6 0x12ae255801688cb 0x5a234c469002d 0x119c00b445b88b6) (w 0x12d625a801688cf 0x5a41fc8ed002d 0x272c00b48619392 0x21c64b9801690df)) (q (w 0x5a43bc959002d 0x275c00b487993c6 0x21fe49e801690fb 0x5a448c9db002d) (w 0x26d400b48979316 0x226e48f80169133 0x5a452c9df002d 0x4c25d401793a6))) (q (q (w 0x2e00584ba8027 0x12ea00ac0150975 0x117c24644bb91e2 0x23dc437448d89ce) (w 0x123e277848e90df 0x119a22dc8ef08b5 0x11441f446780aa 0x218647a8860907f)) (q (w 0x21c225dc8f70975 0x236c43b487191be 0x21e6487887890ef 0x21fa43ec90310f9) (w 0x241c448487f91ae 0x229e47d89ce9123 0x226244bc8e3112d 0x234c44d489991d6)))) (q (q (q (w 0x229648588a49137 0x2d4200bc8ff002d 0xf5c59c48ad8e42 0x22c60068a3c915f) (w 0x22623cfc1ad0f3d 0x1a6c12248b38026 0x1e743d287f910b6 0x20e01d8082848b)) (q (w 0xb04161886f0131 0x1e7600988a68d37 0xf120b9c1730969 0x1cf425a817306d6) (w 0x24c411c894682e7 0x22d637f852e8ff3 0x5cc45dc3690789 0xef20b9c5750e7a))) (q (q (w 0x231e20a809902d2 0x231a46bc69112c5 0x237e1e5833f068e 0x2e2476c73915a1) (w 0x1ce41df48ef80c6 0x23d61b1842711e3 0x23ee0b484250779 0x247e1ab83590f49)) (q (w 0x24f61b583690969 0x25661b1842715f9 0x15f24b9c5f50e11 0x3154009457d8e7a) (w 0x31c400a498b86d6 0xd0c22749b58586 0x20840938c929393 0x272e20883cb089e)))))))) (q (q (q (q (q (q (q (w 0x273e1a2833d169d 0x116e22d88611461 0x218619386891559 0x27444f488fd1461) (w 0x275e503823113a7 0xbaa4edc6ff0a59 0x28c24efc3d700f6 0x5124f1c95b12ae)) (q (w 0x135c2424a3d96fe 0x17cc568c61f0c3a 0x1f342464afd8cba 0xcb4372448d89ce) (w 0x1f3623a851e89cf 0x26f2518c2b51461 0x1e7259cc7950f26 0x1cc4356879d802a))) (q (q (w 0x2d3e3b087650e5e 0x21fe00a801310fd 0x2d4600a80131341 0x1d9439787310d5a) (w 0x4c44d4c558ec2 0x2a0c3b74c95802a 0x3266194843a992f 0x544384c9b92f6)) (q (w 0x13d43724c9d8026 0x327e32386850bc2 0x1cbc39886ad0015 0xaf2650c7610eca) (w 0xe12651c003102a 0x5c652c36101ee 0xfbc4c98b0f194f 0x31566508c549953)))) (q (q (q (w 0x32ae1af824f0705 0xdd2656c6951765 0x287c52c4caf81ca 0x3152658cc991086) (w 0x544594c55934a 0x1ab435289b91942 0x22ce3b087310eca 0x22cc22c82e71605)) (q (w 0xfac3b287610e02 0x5400988969967 0x4c0058898996b 0x2c44b4cb7802a) (w 0x271265cc0150026 0x146265dc7950f12 0xcb414e4cbd8a0a 0x3306009887c997f))) (q (q (w 0x1cc44f78ca1002a 0x2c64e4cc38ec2 0x2d3e6508b4e993b 0x1c3a662c9e707ca) (w 0x1bc16c4cc7993e 0x196c14e432b8656 0x2c5a84cc980be 0x332e06f894a96a3)) (q (w 0x228a5d7c659175d 0x1ae43b74ccd909e 0x1e4c4934ccf8e16 0x1c4c2ab892699a3) (w 0x335627a85dc99a7 0x2c42668ccd119a5 0x333a588c5f30cba 0x336621d8cd7918a))))) (q (q (q (q (w 0x1b7266dc7270806 0x182266ec6850d66 0xc343644cdf88e6 0x190418b86ca861b) (w 0x98c5814ce18c7a 0x28341ad84031936 0xa743d988471326 0x1e243c9805f0cb6)) (q (w 0x264a671c3a5066a 0x89c30e87571566 0x1e4c2f9865d19c6 0x338e1d2843a8eaf) (w 0x338c672c4031419 0x196c14e87b3108e 0xcd43c4879300be 0x2c0c4bd4ce7874a))) (q (q (w 0x264c503835b046a 0x1e4c3ab8ce7044e 0x339e3938cce8eaf 0x21045418a0d1412) (w 0xcd43c4879319c6 0x1d5c3c4879319ca 0x17cc32e861c8eaf 0x33a618a828a99c7)) (q (w 0x3342675c3970732 0x3dc44c47578eae 0x22640978cea99db 0x33ae1ad825304ce) (w 0x33be09885cf0a85 0x2ce256bcad70db9 0x85414547578eae 0x26a2678c399062a)))) (q (q (q (w 0x28d414a4cf38f26 0x1d5c6794cf58882 0x326c65489448eaf 0xf43f183a51782) (w 0xe1411385570c8e 0xe9455987130e22 0x32843568cb48fc7 0x1d84398872f0eca)) (q (w 0x155c2f04c9b931e 0x196c372899309ea 0x25ac64c884710a2 0x2e1420187e31936) (w 0x1d943b086850e02 0x25123f1c3a5066a 0x37c5cc4c9b83b2 0x110c42287dd128a))) (q (q (w 0xfb438985571936 0x2cc2654c3a5066a 0x100c4c9899b170a 0x128a65ac43b07fa) (w 0x2adc27a899508e6 0x196c4c985570bc2 0x336c4cb805f0a9e 0x331a679c3a5066a)) (q (w 0x2e143ae89930aae 0x211c427885119e6 0x1f8c6548cb5108a 0x5023f1c3a5066a) (w 0xe1c1cc80d1023a 0xa7414d822704e6 0x8d43034ca986b6 0x32e64c78cb8996b)))))) (q (q (q (q (q (w 0x3342663c6a70d42 0x155c4d447e38fc6 0x32a267bc71319e7 0x21143ee8bc700be) (w 0x1f8e3f18cf699f3 0x44c1cc80cd0341 0x9ac26f8011042a 0x1cc430b803d0d5e)) (q (w 0x1d8455983850e5e 0x336388835b0eca 0xf8467bc5571379 0x1f8c6598713019a) (w 0x1c4c2ab89928fc7 0x181a3abc7570fc6 0x10ea3f1c5e50c9a 0x293450f884319ca))) (q (q (w 0x101420387a89967 0x33ee1198b0c99cb 0x32cc4d44cfd92da 0x1e4c07283a3066a) (w 0x17c6084cff8f12 0xff41398c389a03 0x33be67785469873 0x10f267fccff1671)) (q (w 0x2c545264d039582 0x2c3437e8a5e9a0b 0x341467e86a90eba 0x33f61198cc894bf) (w 0xe8c387855712f6 0x100c5c2875d0d52 0x287c3d988430876 0x3941d18a4d1052)))) (q (q (q (w 0xfbc62a4d07866a 0x342e405829c9a13 0x34364b6823316d6 0x24dc02f865b1a12) (w 0xe8c52f81d91a0e 0x297e19a8cff01ca 0x34144d582391619 0x155c6808a069a0f)) (q (w 0x20a43d983a30e1e 0xcd407283a3149a 0x1a545da88289a03 0x8e4684896d16d6) (w 0x76468089ab126e 0x3941d18a5f1a0e 0x327a52fc33519fe 0x1acc3c08cb30aae))) (q (q (w 0x2e143ae86850dba 0x210c21d83fd0806 0x29344148a1f10a2 0x191c19a80e50746) (w 0x7646058b98976b 0x17c6868d09126e 0xcd407283a3176a 0x11c0a04bb58c8e)) (q (w 0x2ed452f4c0b8092 0x8cc6244a5f99fe 0x21fe005887e976b 0x340a624cac10875) (w 0x2e6264fca4d0806 0x2eba412cb6b104a 0x34064be8cb38a9e 0x1aa45c98cf70e1d))))) (q (q (q (q (w 0x341e5e688b29a07 0x20a45278a2b175d 0x1c3c657854d1056 0x26744df83550472) (w 0xe8c6818d0707ca 0x155c2a34baf81ca 0x20ac5c18141023a 0x17c2a78caf137a)) (q (w 0x23ac4ce848f06aa 0x1aa43ae8b930dfe 0x340e07283a30cba 0x13bc683c64513e5) (w 0x1b2c61b8ccf04e6 0xd1c1fe8a83188a 0x114c411831d067e 0x12ec11c837708b2))) (q (q (w 0x1cc45c283551986 0x1ab437e87190e5a 0x22cc3b08c550d4a 0x28ac65948b38eca) (w 0x32bc4158829149e 0x26744df83550472 0x191c68188b307ca 0x33fc07283a3175e)) (q (w 0x2ebe4dc8cb69167 0x14140ae811f0f8d 0x216c25387a50f5a 0xd5415b82b50572) (w 0x4741ce47c781ca 0x1ecc6644c4584e6 0x287c1bd4cb79052 0xe8c661ccc9100e)))) (q (q (q (w 0x339c4c14d0381ca 0xe6c1fe841d1a13 0x50414d811d04e6 0x20a45418b830f66) (w 0x153c65788231056 0x25b44bf835500be 0xe8c681823312de 0x1c4432e864701ca)) (q (w 0x10745418d089a07 0x32bc22b882307fa 0x25bc4b6897f06aa 0x1974681831d065a) (w 0x33fc45987110746 0x340e29e839899ff 0x22cc67f8bb51985 0x33441d180e514be))) (q (q (w 0x330c1968d009987 0x20ac4148a4f1456 0x22cc67f8bb506f6 0x334452f80e50746) (w 0x114c20d88209167 0x1c43e34a5f88b2 0xcac16c82d500e6 0x2dac414881d1056)) (q (w 0x2e3a039c2330746 0x20b452783770df2 0x1f1e304888b1112 0x27f23abc8b30ead) (w 0xfac5a748b38f26 0x33e42214cc393ce 0x26ec4a183a503b2 0x3341f083ed065a))))))) (q (q (q (q (q (q (w 0x1c4c2a687110c8e 0x24944598cc312f2 0x330e1f68760819b 0x250c06e81d91a09) (w 0x2d3e4f38b4f07de 0x1e0267cc55713f9 0x1b741fe8cff8d66 0x211c45186850876)) (q (w 0x28143d98bc70eba 0x280466d8cc9170a 0x33e43878ab70c8e 0xcd45a789790466) (w 0x7643cf4cf98746 0x210c37284430876 0x20a450f87b310a2 0x27fc32b869514b2))) (q (q (w 0x2d3c4bc823319f2 0xd541d188f9066a 0x100c5e0479f9322 0x1e76005879c969f) (w 0x249267ccac106e5 0xdca3cfc9a70f3e 0x8cc1d1832d196e 0x26ec4c88cc512f2)) (q (w 0x26441aa88b30f3e 0x1d5c4d38925019a 0x1d5e54786dc819b 0x1e7e0498089069d) (w 0x22ce32886b91521 0x181a548c30504f5 0x1db2662c6870bce 0x16ec680c6b90e16)))) (q (q (q (w 0x3436400827a9a13 0x3122687c7991415 0x312619a8a4d0806 0xe8c4d78d0f1386) (w 0x24b4501899901ca 0x344e3c78a0a9a23 0x34466888d159432 0x345e1aa83a3195d)) (q (w 0x344468ccbeb1415 0xf407b88a49a23 0x32a268dc385042a 0x2f1c02f854f0cb6) (w 0x347621d88450fba 0x343c4e183a50806 0x343c4e14d1f925a 0x343e68a8d1f066a))) (q (q (w 0x346268ac5571415 0x26bc5018d111a1e 0xf9452f40cd819a 0x1c4c2ab89609a1f) (w 0x347e3c989609a23 0x21da690c40319cd 0x348e00580150026 0x327a688cd1f1a21)) (q (w 0x9841c54d1f81ca 0x348e4ae8d229a4b 0x3360668d1112cd 0x1c9c20486bd0edd) (w 0x13ac274876c9a4f 0x78662681e09a53 0x34ae0d681af0ee1 0x34b628185650a31))))) (q (q (q (q (w 0x10ea697c6a90ec5 0x10f2698c32307fe 0x146a699c1d50802 0x16f2230c46108ba) (w 0x21d42c84d359a5a 0x130c28d4d378f4e 0x11ac3844d398a32 0x13ac3714d3b88d2)) (q (w 0xd6c1c24d3d89ca 0xf841f689389a7f 0x25ec1318a069a83 0x3dc084889a9a87) (w 0x34de69c8d369a8b 0xa526a3cd2d0a32 0x32526a4c273044e 0x3256491872f0e62))) (q (q (w 0x303a6a5c2271991 0x8ac3034c0f87fa 0x353648f885a8457 0x353e196833512dd) (w 0x18b26a8c355195d 0x2c64a4d5384e6 0x3256398872f1246 0x10ea3cec9e70f39)) (q (w 0x355e2018d55866a 0x5400580131149 0x1acc3414d5993ee 0x35428d4d5b8dba) (w 0x180c25387ab0a0a 0x289a349c6930d0e 0x311414d4d5d81aa 0x35266a4863e988b)))) (q (q (q (w 0x357e14e820b0535 0xe526b0c1dd0f51 0x24045564d63842a 0x2ab26b2c9ed13aa) (w 0x8aa605cc0b08c2 0x13ac36d422b8bd2 0x3dc4994d6789ca 0x99c131825310e2)) (q (w 0x35a61ad8d3f0706 0x35ae2c386970e85 0x251407b8109002d 0x6c60d883ac9adb) (w 0x25ea2c7c85d0b1d 0x110a42ec94507d2 0x35c61998d6f83ba 0x35ce47e89d11559))) (q (q (w 0x35d648689e11559 0xa5a6bbc5030a2d 0x16ec2ec4d7984f6 0x7541838aac9af7) (w 0x10ec38e871f0b0e 0x35c43a2874d0886 0x17ec143863e9afb 0x360640887c49aff)) (q (w 0xc8e19184050875 0x2ab40ea84070879 0x141463a4d838646 0x24ec5564c758df2) (w 0x17a43d24d8591aa 0x179c3024d8790b6 0x362e0d483ac9b13 0x229a6c6c72114c9)))))) (q (q (q (q (q (w 0x10f26c7c10901ee 0x32d26c5c4011b16 0x35c46c14d918bce 0xcd46be86dc9b07) (w 0x21361a3884c9afb 0x364e4a480f71121 0x145a6b9c9e91ae5 0x147a6cac8bd10ce)) (q (w 0x1d1a6cbc8bd10ce 0x16046ae4d99953a 0x8ec37a85170a36 0x359c026845f09ee) (w 0x8ac3068d890c0a 0x2214428849f0946 0x22f445f884f10ce 0x17c34884730e8a))) (q (q (w 0x30dc229423b8a9e 0x10743c884529abb 0xf41278cec9acf 0x33b61ad8ab3070a) (w 0x36260ad81d10309 0x33b253dc33514f5 0xd6c1c34ced87d2 0x25240848d929b37)) (q (w 0x24cc65288709b27 0x367e5f68a089b3b 0x36864bd83e31289 0x368e34c832d17cd) (w 0x36963c785571919 0x140c2c08d950e8d 0x37c0ec8b989b2b 0x1fb42534da7874a)))) (q (q (q (w 0xeb433587ed82c6 0x3061d680c10756 0x2acc1c2824f1ad9 0x36a61ad885d12f6) (w 0x36ae30286f50a2d 0x32d26d6c4730cb2 0x294457c4daf8d3a 0x365c6c64d179a2e)) (q (w 0x2aca6cbc0df0b16 0x36ce1318db187d2 0x36d63a28a5106e5 0x1b6a6dbc6910472) (w 0x1d126dcc7451526 0x1a746ddca2b117e 0x93c6c74dbd9b5e 0xd6c1f483851566))) (q (q (w 0x1c6c323823a9b7f 0x1db427a8d7a9b83 0x35ee45488cf0dc6 0x26141ca8353195d) (w 0xa6c65483fd04e6 0x203c3db882d0876 0x1ae43858d7b1092 0x19744d6805f0a9e)) (q (w 0x26c438d8dc11356 0xe94323870d0f1e 0x35f26e0cbeb066a 0x288c4288843117a) (w 0x8e45b58829143e 0x1b726bec3a50d22 0x37165a98dc39526 0x37064d38dc11351))))) (q (q (q (q (w 0x24da6e3c6c30f01 0x2a743a6493787be 0xd941b38464953b 0x372e16582249b93) (w 0x36426e6c12b1529 0xa245af468d8d1a 0x2d7e61b8395072e 0x364645a84d513b5)) (q (w 0x14b46e7c03f090d 0x33c45404dd18a56 0x1f1e11c87c699e3 0x6cc03b87bb0f89) (w 0x199203bc1850312 0x2c641bb47bb8c4a 0x8e43e386f70dea 0xd8c58e47c78746))) (q (q (w 0x2c7655989989633 0x369c3ee884514f5 0x44a6eac3a51ba7 0x37544e14dd7807a) (w 0x37665058d190f32 0x376e50f8a290ee9 0x18ac0a284950dc5 0x211c51f87dd10a2)) (q (w 0x2aca6eec841108a 0x37742214ddf84aa 0x1ae40ec854f01be 0x23146904ddd8e16) (w 0xf441c148c5969e 0x4fa6f0c25506ba 0x1f6c21e862d1872 0x26646ed8843111e)))) (q (q (q (w 0x260446289af1bc2 0x153c06f8ddd065e 0x231638586b903b2 0x1a1c1d6815b1559) (w 0xce437c85670b12 0x146c28f8605064e 0x20e45148ad5087e 0x1c9c46788c91092)) (q (w 0x37844d784031a42 0x17944fa89dd1212 0xcbc56b86048d0f 0x266434389810d2a) (w 0x76435c88c50742 0x1e643c789c31432 0x153c50580df0c8e 0x11cc3308a150bca))) (q (q (w 0x37644b386631422 0xb32343ca0b17d6 0x5ac1e048c5843a 0xda46394c3986d6) (w 0x3766120837698e7 0x28f2462c30f1189 0x3845868443003a 0x37763c78bea947b)) (q (w 0x378e18a83170f01 0x25ba6f2c55314d5 0x2b046a84ced99da 0x1d126f3c3a1087a) (w 0x1a6421f8de9948e 0x21444234deb865e 0x1d2454986e09bdb 0x2a4e24084648e93))))))))) (q (q (q (q (q (q (q (q (w 0x2a4a5e4cbc90885 0xe1c602836106be 0x30163ca87129527 0x37be1d283351991) (w 0x1c4a6f8c7890e25 0x1d661ad83850eb2 0x37ce2d087930ec1 0x366a6fac7930e21)) (q (w 0x33a45404df7844e 0x37ee3c487809bf3 0x1a26fec72d0e11 0x37fe15582ad0162) (w 0x141c6364e018442 0x2f161f08bc498db 0x1b72701c54d0e29 0x47409d4ded9bda))) (q (q (w 0x381e2dd8de49c0b 0x76428c8865027d 0x38263c98bea90cb 0x2eaa3e3c0e50f8d) (w 0x32dc5b54bab8f66 0x38244d44e0b8466 0x383e1f08d3e9c1b 0x38460f9834908b1)) (q (w 0x30dc0f28ad908a1 0x46a56cce111aba 0x25b208ac115000e 0x1a5436e411b98aa) (w 0x3576560837498ab 0x2aca709c6610e21 0x385e12a8e1587d6 0x1f8a70cc0410909)))) (q (q (q (w 0x39441247e38472 0x386e17f840e904b 0x414297803502a5 0x387e2fc87089c3b) (w 0x14aa710c7251559 0x38962bf8e238a0e 0x3882713c2271565 0x14f43204e218e46)) (q (w 0x38ae25684869c53 0x1ebe3d787b900e9 0x38666718e190c35 0x38b62f984af0d42) (w 0x31a2717c2551605 0x151c6108707039a 0x2a0c61d4c218a92 0x187435384849877))) (q (q (w 0x1142718c5f70c3e 0x1e440f28e339042 0x26826b3cd67083a 0xe5a71ac25104ca) (w 0x13ec5564c6798ce 0x1db420284070aca 0x1c2c35c8ccf0dc6 0x26ac67189ad0ca2)) (q (w 0x1a1426386890d22 0x268c38d8b530e8e 0x38344d788e5133e 0x2104541899d066a) (w 0x211c4288843148a 0x38e6443874c9c6f 0x247c71dcce50879 0xdec1b980e1026e))))) (q (q (q (q (w 0x4dc3d28e3a9c7b 0x34ac21e413781a6 0x1bb448f87a919ca 0x8dc114813706ea) (w 0x20b46b883231c7a 0x22dc4618a831092 0x38ee2dd8a6a826f 0x1c2c35c8c6d134d)) (q (w 0x198424789ad0a9e 0x26bc38d854d11ce 0x254c38a8c6d9c1a 0x2d4c45b81371506) (w 0x26a43c789b10e36 0x26bc472899f1346 0xa6a472c54d1c1a 0x4e41fe899f9742))) (q (q (w 0x254c19a84430876 0x2a0c424880f18da 0x2d4c32388b71186 0x26144d8835b0e2a) (w 0x26bc4d488e50f1e 0x26a2472c54d1c1a 0x2a0c63649a38f32 0x254c5a98715116e)) (q (w 0x23943c783a51362 0x26bc4d1899d1352 0x3432472c54d1c1a 0x2e86672829b1abe) (w 0x37241fe880f133d 0x38dc01f843b1af6 0xe9438d870b0d72 0x38d4296852b066a)))) (q (q (q (w 0x174c2e8899d1362 0x141c3cc878f025e 0x269c4d48a9514d6 0x26b4247854f00be) (w 0x191c331865d12a6 0x1a644d5896d0e2a 0x26bc47388e50d22 0x2672472c54d1c1a)) (q (w 0x1dec2a2496d9346 0x41c1318a92933f 0x26141cf8db69347 0x2dec4d5895306a6) (w 0x18e432e86610732 0x38344d788e7091e 0xe6418a842c98db 0x1c1c2e383971abf))) (q (q (w 0x31b471ac5470a92 0x153438a8c6d8256 0x25b421788e51232 0x26a43c789b10e36) (w 0x3242472ce0d135e 0x1ae45eb4c918c92 0xe5a5ebc6490e16 0x2a1c2a487070ef6)) (q (w 0x1c6c6364e3d8256 0x15844ce89b10e2a 0x26bc4d487990f1e 0x171c6af4c6d9c1a) (w 0x357e2a385490e0e 0xd4c1ad8db71309 0x254c1cc8e3f874a 0x197433086391356)))))) (q (q (q (q (q (w 0x38344d788e7091e 0x35ea71ac42f1c6a 0x1ae4385857f039e 0x2e0c4d687470286) (w 0x2034407865d148a 0xcd414d89ab100e 0x191c02f83a50476 0x8ee70689af0e36)) (q (w 0x1a445a988871771 0x198433189ad1356 0x38344d7823b12a6 0x1edc6bd423b8c8e) (w 0xcd435c870b0282 0x254c4d6805f074a 0xfc4d0827d050e 0x1744295852d01a2))) (q (q (w 0x269c53585070ba6 0x191c47282730476 0x1e6c71a812f023a 0x38344d7871b085e) (w 0x31b448c870d0ece 0x14ac24089aa8477 0x38344d78dc11b6e 0x2c7c5a9480d8742)) (q (w 0x1c2c348876d11cb 0x198c4d689ab0d72 0x174440689530cc2 0x26144d085bb0ba6) (w 0x1c1c1ad83650a86 0x4bc11d839506a6 0x1c6c217879b1c6a 0x1c343b38e0d135e)))) (q (q (q (w 0xe5211dcc6d1232 0x18e44d589531c7e 0x8ec247865d0cc2 0x1c6c636891911ce) (w 0x37ba11dce0d135e 0x38dc5e3880d844e 0xe9419a843b108a 0x239e2178c6d1232)) (q (w 0x333c472c69111c9 0x198c4d689ab1343 0xff447389530cc2 0x38344d7871b0476) (w 0x26c43c789a88477 0x155c38a423b8476 0x26ae56e8dee91cf 0x8ee11d88e71351))) (q (q (w 0x2f9a4d7c6491771 0x25b256ec6910caa 0x1cfc384423b8476 0x25b625684af0bf6) (w 0x10b2636c6b91b71 0x190a6bdc7790632 0x19dc16846438cc2 0x95c03f82f505d6)) (q (w 0x198c12c82aa9b83 0xc401e82ac9c1b 0xdec64383749c6b 0x1af435b8aac990f) (w 0x38fe38e87449c6f 0x39061938861155a 0x2ab271fc6891c7d 0x39162028e43880e))))) (q (q (q (q (w 0x391e32b82390529 0x8e43068b491b75 0x8ec3894b49873e 0x35f632b8d7c8477) (w 0x1f1a724c53b072d 0x1a2c42d4e4b88e6 0x32bc3788c169c9b 0x305e0728b410e8e)) (q (w 0x22f4416886717e5 0x305e0728c171186 0x38ca11dccf30475 0x33ce0f981e5186e) (w 0x319e0de81c118cd 0x2d56348823916a9 0x1e8448f80d306e9 0x247a719c7c50f52))) (q (q (w 0x393e5fa837301c2 0x3946068857f0a59 0x2902729c7910e25 0x197438a4e558f22) (w 0x396638f87469caf 0x2e5a72dc6630e29 0x2a0c6674e5d8f1e 0x398652288069cbf)) (q (w 0x398e66786b90ead 0x33363728ccd0945 0x1dba732c5811559 0x43455447578eae) (w 0x39a62858aa89ccf 0x39461ba8e510e8d 0x1c5a735c7991735 0x1a5c4304e6d8f32)))) (q (q (q (w 0x221c5a948618672 0x39c63248e629cdf 0x1a3e38e868f0e89 0x1d2a739c5071545) (w 0x319c5ac4e758de2 0x2d6620e845308a2 0x39de0f981e50131 0x182273cc2390c19)) (q (w 0xdd273dc3730dee 0x247c3d08e7d81ae 0x18b273fc2310482 0x150a17cc2fd05f2) (w 0x20043d44e818b8a 0x11b4576837a9d07 0x3a16296852b01a2 0x3a1e0ab81bd02a5))) (q (q (w 0x1e02744c12702a9 0x182220fc6c5083e 0x14b423680d118ee 0x1bcc3a24c778a56) (w 0x8fc34e83731d17 0x16142c68e4c9d1b 0xd5c5a087a50e8a 0xdcc06b80e70de6)) (q (w 0x161472c4e4d86f6 0x2bea747c85b1cb3 0x155454a4e9197fa 0x49c1cd4e938256) (w 0xd241a08c370132 0x3a5e35c862c9d2b 0xaa22f3c5e71b0d 0x140c28d4d8784e6))))))) (q (q (q (q (q (q (w 0x1812301c6030d26 0x3a6628d86938dea 0x3a6e38e868b0e89 0x8e41ac80d306ed) (w 0x3a7e1f48a5c9d3b 0x442750cbf70e85 0x2b3a751c0130016 0xc541124acf84a6)) (q (w 0x1cf46ac4ea58622 0x6ec3ea4ea78e66 0x15442d08dd08377 0xe7c21d47d58a0e) (w 0x198438a4ea9866a 0x21fe4a0887e9d57 0x29141b986f30e95 0xd7459d4941943e))) (q (q (w 0x1e2421383f69677 0x190c3bc8a749d5b 0xd6c1cc83950a7a 0x1c5470982831882) (w 0x18c04c4eaf8cc2 0xe5469d81c90632 0x1bf438285fb0732 0x198462086430c82)) (q (w 0x379a758c04f0506 0x26f44fe89931936 0x8ec0318c37124e 0xd941b183fd08ce) (w 0x3ac429e83990736 0x3abc1418c41009e 0x1c542ab855b0aa6 0x2b545d64eaf8cc2)))) (q (q (q (w 0x119c3204bad9452 0x97e2f9825f049a 0x18fc29e87050731 0x3ac614186610c86) (w 0x17e41ca87790d95 0x2241a647058e0a 0x111c2338d7b04ae 0xe641cd836506c6)) (q (w 0xa0c38286410a7a 0x3abc15682af1686 0x1c547588e130506 0xd9c51d47798cc2) (w 0x1de614187791477 0x1c125a1c3a10879 0x119a6bdce130506 0x2c41564eaf825e))) (q (q (w 0x4413642ad8556 0x19647254eb3800e 0xd942334e4b8a9e 0xe7c1d1891a9d6b) (w 0x25541d089129d6f 0x31ec1bc4eb99d6e 0x10c464b4ebb910a 0x1ae45a98dc5116e)) (q (w 0x123a64bc71b0e16 0x1a644a74ebd8c72 0x8744b289df192e 0x21dc08c8215050e) (w 0x55404c80310162 0x171c287896702a2 0x15243c98d5f0ba6 0x3af46108dcd0a8e))))) (q (q (q (q (w 0x25741cc8397062a 0x3ae4095836d11b6 0x277e4b4864712aa 0x357e0a8803102a9) (w 0x151423389610ba6 0x1c1c1b28367150e 0x38f26e6c12b0a9a 0x37341cc89df1d7a)) (q (w 0x236c75c812b1c06 0x1e644b049df8a9a 0x3afe03581549b9b 0xe624efcdcd13bd) (w 0x1e0a6e6c365050e 0xe5a760c5c30e6e 0x19243164ec3825a 0x22dc51f8ec58bca))) (q (q (w 0x2802764c6b91d8f 0x7fc22b4ecb8d72 0x3b3e0e087829d9b 0x26e2761cec30131) (w 0xe2a768c98f0742 0x30dc7614ed387d2 0x3b263858ec89d87 0x270a761c3671d85)) (q (w 0x2f744cd4ed58742 0x3b5e3858c9097bb 0x3b662f286490c0d 0x221430585131155) (w 0x3b62289c743117a 0x14c157460b8d22 0x2ce450548ab809e 0x14ac07d84649db7)))) (q (q (q (w 0x1e545014edd8a5a 0xc6c73b4edf9376 0xd9c44c431b889e 0x39dc2274ee186ca) (w 0x39bc3054ee3879a 0x22f47504ee58d22 0xcbc4be4ee7949e 0x96c1c54ee9937e)) (q (w 0xd741ea83c09dd7 0x3dc4a34eed8e66 0x335c21f4eef90fa 0x1a646d44cd79412) (w 0x3bc63a387450b16 0x3bce06f858b17dd 0x89c12e8ed9140d 0x162c43585189deb))) (q (q (w 0xf4c1c2486b81be 0x3147568a809def 0x3bee1a682b09df3 0x3baa77ec6911b89) (w 0xd7c5694eff8212 0x92c12d887895a7 0x3c0e390823a9e03 0x39c638d86911ce1)) (q (w 0xe5451f82731d89 0x1b741fe889f1e0b 0x1ae434886491ce2 0x301c1664f078e16) (w 0xd2404c88c70386 0xa0413e8ee30686 0x10441e68397072a 0xe844e041c386c6)))))) (q (q (q (q (q (w 0x1a645a948c7932e 0x3b8e1418398980f 0x26f2784c6850c35 0xe5a785c9930742) (w 0x1c0c2984f0d818a 0x2e2a787cb610216 0x95c1584b8b86ca 0x3c2a031c34500c6)) (q (w 0x1c22788c7910f1e 0x14e436486798cf2 0x32241ca83970502 0x3c4e39c842706c6) (w 0xabe1558033055d 0x3c563488dbb0c15 0x3c5e0688227070d 0x1de43bd848f0a95))) (q (q (w 0x32c06280f71502 0x27ac5724f19801a 0x26278dc78f1502 0x18c78d813113d6) (w 0x1e3c3c8878907ee 0x14ec5404063800a 0x18a78dc4271e26 0xe0c0898e350502)) (q (w 0x18e1ad83871e32 0x3c6614084290729 0xab615582ad0699 0xfa4156827d1ad9) (w 0x1e4478d806302f2 0xd6c1c383831e32 0xab2031c7150f1e 0xe0c141877907d2)))) (q (q (q (w 0x154c031434d86b6 0x3c6438a8791069a 0x3c54504406386b6 0x1dec2a5434d940e) (w 0x5c097850f1502 0x1e3c0298283091e 0x5a78dc25b0496 0x96c78d8399025e)) (q (w 0x1e3c1ad80630496 0xd8407b838680c7 0x18e0318f109e37 0x3c765c5877b14d5) (w 0x8ec50587210699 0x89c1508395084e 0x1984331878f0f12 0x3c6c77c434d86b6))) (q (q (w 0x3be66cd8ab30f22 0x3ec0878f1d002d 0x1e3c5dc8f1d93fa 0x1a443a288bd110a) (w 0x281c78fc78f1412 0x1e3c6f0823b0e42 0x18142398f1c9e43 0x89415983ab0dee)) (q (w 0x150c41a88850e06 0xff43bd88b7117a 0x1c8413e8b8b0e8a 0xf4c084823b002e) (w 0x281c3488ef906b6 0x3c763c78d9b1566 0x35b44fe854f10d5 0x2e2c3788d3b021e))))) (q (q (q (q (w 0xfdc7568f1f0e72 0x3be450386911e3a 0x1e3c3c887891e42 0x123c6cd8ab306b6) (w 0x191c3c787891416 0xd3433086630e1a 0x1440298398869b 0x18c1ad834d1d5b)) (q (w 0xd3676a899880c7 0x14bc29684d5090d 0x15fc71c86049dab 0x3be6297852d08da) (w 0x18c7884f1d8a0e 0x3c0e781874480c7 0x17d42d6859b0015 0x2d865b084811e1e))) (q (q (w 0x249a787c5531cb5 0x11a2031c0630f1e 0xe1a788c24b04b6 0x3c7e2858f110e0e) (w 0x2eca669c06319a5 0x219c4428e9906e2 0xde21b8c65508e6 0x22146d54f21847e)) (q (w 0x36ae3a588bd10ce 0xd8c15082ef07f1 0x2a041cb839b0eba 0x19f42a9853b0b6a) (w 0x1b2425784b90ce2 0x384c389871115e2 0xfe620e84510cf6 0x2b41fc87011c91)))) (q (q (q (w 0x1c4c22b8c670132 0xe6a1fcc41d0cf6 0xd2415280990396 0x1c4433d83f90693) (w 0xd0476643f9883a 0xfe2633c08b0126 0x1074633867b09e2 0x1c0429d878287f3)) (q (w 0x319e20e8ae91e32 0xfe473b834908ad 0x19ec278871117d6 0xd2620e871318ce) (w 0xfe602880530735 0xd26031841d0692 0x346233dc53b0cf5 0x155c7854c6780c6))) (q (q (w 0x16d43ae4d198e26 0x2acc257867307da 0x1c2413e82a10bfe 0x14ec2e585350732) (w 0x1cb47098711173e 0x1c4c2a9855706b6 0x1d7c1f685b49d9b 0x12bc25c86710eba)) (q (w 0x3b343bf85b58d92 0xd6c78c85570aa6 0x384c3898cd31a32 0x16d268cc72d00c6) (w 0x1cb43c1877f0632 0xd2468c8c668b6b 0x34661e98f0298cf 0x3c4c21383631c91)))))))) (q (q (q (q (q (q (q (w 0x2ee44438ef09c93 0x1a447858a0913fa 0x154c724823b0e42 0x191c7098cd30aae) (w 0x319c03187130e22 0x42477743498692 0x2fac5034bb9928e 0x18e0318b9f0692)) (q (w 0xe521a4ced11245 0x289a633c3990392 0x2492238c47108ee 0x5ac0d144778aa6) (w 0x3ac438a4cd387ae 0x3ac61b18bce9c93 0x3b36287812f0a95 0x121a768c1c50859))) (q (q (w 0x2c7c6734ef1895e 0x114c1a08e769e07 0x15c46e84f1388a2 0x3c8e6f28cef095a) (w 0x154c3318661091e 0xe6a792ca730a0e 0xf9460f4f27888e 0x8fc34a8ed8983f)) (q (w 0xe5438385429e53 0xf9c2d887649e57 0xfc062846a9e5b 0xe52797c52b0a5a) (w 0x3cc61b182810846 0x31a661b8c690131 0x3cce045806915bd 0x338425786711c31)))) (q (q (q (w 0xbba31ec5f30c7a 0xcc1554e1985a2 0x2b7c14083411e66 0x1c1c1c7854a95bf) (w 0x180e11886029e67 0x178c37a8a550c3d 0xabe22382ae94ab 0x1444758f271155)) (q (w 0x3c9e3ca8a429157 0x3cd639786a10ebd 0x18442408dc914e1 0x3794677852b0af2) (w 0x3cde53985530a0e 0x3cdc79cc57119dd 0x95c6424f379bca 0x3cee1b18394990b))) (q (q (w 0x11cc28d4f3d8822 0x3d0635482f49e7f 0x2e4270818d02e9 0xb8c16d82e50782) (w 0x1e400380410066 0xfbc352876480f3 0x2d263488b489e87 0x21e253dc3a514f5)) (q (w 0x3d166528ad31dfe 0x21e27a3c55d0909 0x3d264fd80150026 0x3d2e2c9859f0029) (w 0xf127a6ca510e99 0x2bc0354f4f858e 0x40c12d83869ea3 0x5440f8894c9ea7))))) (q (q (q (q (w 0xdca7aac0d101d6 0x162c4324f579016 0x194419a829490cb 0x3d6e10e828a9eb3) (w 0x3d264fd800b1e91 0x67c03f816b10f1 0x123a7aec3d7034a 0x1364041448f80aa)) (q (w 0x3a9e39d8ea68107 0x2d4275ec0531d79 0x25dc64e4b51934a 0x351607f8d44993b) (w 0x12326c7c10d1b1d 0xf8c426448d809a 0x372e1b48dca909b 0x22c2642c3451909))) (q (q (w 0xe946b848b1800e 0x365638f8d949ae3 0x3a7212fc65f04bd 0x3ab45704e9d8746) (w 0x26d61b489b495c3 0x36124f1c8d913c5 0xe8468f4d85927e 0x35d64fc8d749a3f)) (q (w 0x37026b3c3e31acd 0x247184dc18012 0x20961d188249c63 0x3b0a5aac65116a9) (w 0x1c0c7974ec3801a 0x116e41f845a9e5f 0x22ca51ec3a11479 0x13ac71b48b38e16)))) (q (q (q (w 0x33ce1f18cf29c6f 0x11c24d5c3a11355 0x1bc463a447188ba 0x380610d8e0098eb) (w 0x360a6a3c4e91a8d 0xce47204d83874a 0xd2c04583509c83 0xd462fe8dca8697)) (q (w 0x3542550c5071541 0x19847244dcb8742 0x355e1cf8d569c93 0x33aa63ac50318e9) (w 0x247004ceb84ba 0x219606f88649c03 0x15f2230c4611a8d 0x392c508457d82de))) (q (q (w 0x17ec1248c269a8f 0x2ef45d94c2786d2 0x2b4c77f88a49ebf 0x1adc2304f61994a) (w 0x1aac27e84e09ec7 0x313662681de9ecb 0x3d9e11b82290f49 0x8927b4c79917bd)) (q (w 0xa1c2fd83951172 0x11a42338a869173 0x1cfa45ccead1172 0x3dae69d84b7096a) (w 0xe5411283110859 0xa1c2fd8f6d98ce 0x3ab445c83d11ed6 0x40c07f80f306b6)))))) (q (q (q (q (q (w 0x15845cb8e5d0702 0x16e62dc8c809173 0x4827b7c07b05e1 0x1f5e1e181218fae) (w 0xf0233bc67718e1 0xbaa638c73d02de 0x1cec45d4f718582 0x28a45228ea09177)) (q (w 0x3dce407829c9d43 0x3dd634e84731b55 0x2b6a7bbc07f05e9 0x6827bcc69d046a) (w 0xb2c45d4f7b82de 0x3dfe11e891e9efb 0x39ca7c0c48f0a95 0x2041784f8381a2))) (q (q (w 0x3e1e28085189f0b 0x2e143b04f898e12 0x1ae456b4f8b8b52 0x3e3e20983bc9f1b) (w 0x32f2478c41711e1 0x180c1bb4f9181aa 0x2cb2301c0e51bb2 0xf5c0b7873d127a)) (q (w 0x2cb6073891e927b 0xe12555c4af1555 0x2d041ba4dd986ba 0x24ba5a0ca1f148a) (w 0x26f27c9c9270f1e 0x23f27cac9c50f1e 0x1d127cbc90d0f1e 0x1e3c4c14f998dce)))) (q (q (q (w 0x1d7c26d87609f37 0x3e7e3c4872d1f3b 0x3e8606e81d91619 0x19643488bbf1991) (w 0x270c4df89551d72 0x18325dfc91b130e 0xdec4ca4fa38d22 0x3e9650f8ad51f46)) (q (w 0x3e967d288071bdd 0x3e9e48b8b491251 0x196c7d383a51f49 0x3e8c516837a9f4b) (w 0x25444b18eb90caa 0x2b5463b4fa59f4a 0xd346f78807143e 0x24b44cc8a110cb6))) (q (q (w 0x20845df8fa512ce 0xbc41138249063a 0x11b426b847b17a2 0x344080810d0a56) (w 0x36442d6808102d2 0x31cc4da83bd0e66 0x3c004893d07ae 0xedc3844d918586)) (q (w 0xbc410d8ae30342 0x135c26a84d917a2 0xda40078009090e 0x527d2c2c307ae) (w 0x14ac2d6818f1176 0x24f41eb8ed51f4a 0x3644161800f0012 0x16b435180149f4b))))) (q (q (q (q (w 0x17dc128852b0c42 0xbcc0e28a5a9f4f 0x11ec00a86a31176 0x9442fb8ea51f4e) (w 0xf5c1b48d911f4a 0xb0c0078009127a 0x258c324896494b7 0x195c3288a0e9b23)) (q (w 0x1aac00a4d919b22 0x3a7e1278e9e9d4b 0x3e9635686a50029 0x1ec00a873b115d) (w 0x3c004893d0102 0x3a963518ea49f4f 0x3ea632d865512c5 0x296e283855314b5))) (q (q (w 0x3eae48b8cc912a1 0x210a7d6c33512c1 0x25424a0c43b1282 0x1c6c6674faf866a) (w 0x2a0c56a8b551426 0x3ec675488411086 0x3ece1288ea505e5 0x258c4b48e7112c9)) (q (w 0x25a477289649f6b 0x26fa7dbc96312ce 0x232419a8ad50c16 0x3ee638d8ccf1cc6) (w 0x266a7ddc733154d 0x3ee67dc89c51f62 0xbac34282270c0d 0xd145934fbd85e2)))) (q (q (q (w 0x3bf2593c00f1852 0x9fc6134fbf8d72 0x3aa44418842984f 0x343467248838cae) (w 0x9cc2f182249a1b 0x249a7e0c2950c0e 0x25844c989fd1c96 0x3f16725892e9f87)) (q (w 0x2de47e1cfc3140d 0x2449e8fb30b52 0xda4127821514b6 0x3c7d382f30492) (w 0x1ccc3b183d70586 0x392c48d4fc787ae 0x8541b48b789f93 0x296c5018e4b125a))) (q (q (w 0x2449e8fb31422 0x259c1278999001e 0x3e9c16182f30492 0x1b2a7e3cfc707ae) (w 0x1b327e5c73b0e72 0x122c6354fcd91ea 0x28fc5418bd71a02 0x3f3e143822498d7)) (q (w 0x1f8c3038a150bc6 0x3f4611c880715aa 0x285447a8a7d1431 0x221411288a30bf6) (w 0x3f4414a8fc104e6 0xb0c1b48239073e 0x28441eb8b1d0cae 0x68253ec9c3063a))))))) (q (q (q (q (q (q (w 0xf145718ea709b6 0x259c5938169077a 0xda446f82e714fa 0x3ecc7e38fa50d0a) (w 0x3c49e82c31f4e 0x1c4a53ec00907ae 0x15842ec4b1d8f36 0x195c7c687e29f83)) (q (w 0x392c5bc892c8fc7 0x284452d8a0306d2 0x85461489671f66 0x29f4175824f1332) (w 0x3e9416183d71f4e 0x3c004893d1f8e 0x30ee61d882294fb 0x2ecc7e3c57f15e9))) (q (q (w 0x2644348848909c2 0x26ec2398bbe9fa3 0x1bdc4428606977f 0x1d146db8fd3917a) (w 0x220c1fe8c730e32 0xda45bc8eb7177e 0x1a4418e82490e82 0x93c7d982f10cae)) (q (w 0xe525dfc2c3044e 0x228c6ad4fd586d2 0x2ecc00a88850e76 0x264434880091fa2) (w 0x3f54185834f016e 0x195c5df899b0e36 0xbc418e88df11ea 0x92410d822714fa)))) (q (q (q (w 0xb0c7d38fb3049e 0xf5c0078009127a 0x2de448b4bbf94b6 0x2ecc445880f1bde) (w 0x3ef26adc9871322 0x36dc45e86f7110a 0xff463987190e8a 0x3ef632b82c31106)) (q (w 0x3adc7de8fc91375 0xda479e8d5b16f2 0xb9c6adc68507ae 0x29f4113824f177e) (w 0x3f0a75bcfa714b6 0x3ecc52d81f703de 0x309c7d382eb049e 0x2449e82c311be))) (q (q (w 0x1dba0fbc3d7001e 0xbf414b4fc39192 0x318c0d242fd860a 0x10444e589b5022e) (w 0x237c175824f03ee 0x2449e83d70022 0x296c7d382c3001e 0x6945bc811683ef)) (q (w 0x93c7d38a5b0022 0xda42fd8287044a 0xc161eb80090586 0x258c4af84730f69) (w 0x26fc19a89408f6b 0x24f47d38fb31d6e 0x7dc53e800f0012 0xa1c112822707ae))))) (q (q (q (q (w 0x25061b482c30bf6 0x89c0fb8eb90f6a 0x26d41fe857f0d0a 0x89452d8a7d16f2) (w 0x318c1b485fb050e 0x3e9c7d982f1060a 0x3c004893d0586 0x25423dacc2707ae)) (q (w 0x89c61389951ab6 0x17ec1438225049e 0xb0c1eb82f106d2 0x15fc34289409f93) (w 0x318c4da83fd05e2 0x3ecc52d8a7d1f92 0x3c004893d0586 0x244a4a0cfa707ae))) (q (q (w 0x1ed44a0895f01ca 0x2de40fb8fc91d72 0xa1c52d8a7d060a 0xb0c7d38fb3184e) (w 0xf5c0078009127a 0x39bc5d9430586d2 0x1ed64b1895f12d2 0x1ed46ad88251251)) (q (w 0x93c17886851f92 0x17ec1438225044e 0xf5c16188f506d2 0x3ef44ff4825984e) (w 0x1ed475c88251376 0x23d46138fc916f2 0x17ec1438225044e 0xf5c178868506d2)))) (q (q (q (w 0x3ecc18281cf0586 0x3c004893d1f4e 0xf5c0fb8a7d14b6 0x235c3da43058586) (w 0x1c6c5378ea88f6b 0x26ac5bc8928904b 0x1ed45df89ff137e 0x23d40fb8c2714fa)) (q (w 0x24f47d38fb3044e 0x8941738a5b0012 0xc141b485fb050e 0xb9e1eb82c3001e) (w 0xb9c4ca8eb712a1 0x2449e8fa71f66 0xa1c112824f184e 0xb0c00783690bf6))) (q (q (w 0x22f45b942e787ae 0xc164148a231456 0x153c14d87df0281 0xc241a747b580be) (w 0x265a3efc2eb044a 0x3ee2441ca0f1106 0x93c441894191ea 0x1a144da83fd044e)) (q (w 0xb9c6c88a7d085e 0x22ec0b48b271f66 0x3c004893d002a 0x29be1eb8fa70586) (w 0x220e2178fb91105 0x2efe5078239132d 0x3ec44ca8e711335 0x2acc4418c27977e)))))) (q (q (q (q (q (w 0xb9c6c88a6f11ea 0x26d41fe8fb3066a 0xb0c45d8169164e 0x5434283d71f4e) (w 0x29f40078009127a 0xc7447a8fb494df 0x356e1fe82c305d6 0x356c11388f51f6d)) (q (w 0x29bc17387410586 0x2c9c4da8fb314fa 0x3e9c16188bb02d2 0x2449e801507ae) (w 0x397c4404a6f801e 0xf5c20889b49ab7 0x397e0078009127a 0x397c17389411381))) (q (q (w 0x29f41618fa71f66 0x2449e89b507fa 0x29bc34283d7001e 0x26fc11c89869283) (w 0xf5c11382eb11be 0x195c0fb89be9cbf 0xb0c7d38fb31b22 0xf5c0078009127a)) (q (w 0x3ecc72f89409d6f 0x5a45938a6f1d6e 0x2449e80151176 0xf5c7d382c3001e) (w 0x271478389c09283 0x26fc1b488f5050e 0xc745378fb314fa 0x8941eb8fa705d6)))) (q (q (q (w 0x542fe8941049e 0xb0c0078009127a 0x93c17588df06d2 0xb0c1eb800f1282) (w 0x356c30549419f4e 0x25a44b282270e36 0x237c47881f705d6 0x29bc4a0896312aa)) (q (w 0xff453e8fb306d2 0x22ec0b48b27136a 0x3c004893d002a 0x7de1eb8fa70586) (w 0x1a0c18582e71f99 0x17f439d81f705e2 0xb0c7d38015136a 0xf5c0078009127a))) (q (q (w 0xc2e3488a0e83ef 0xa346c88fb11106 0x1f8e34887e29177 0x3ed24a0cb7f0275) (w 0x85418d49b5863a 0x3e9c00788df05d6 0x270218dc2c307ae 0x104418d4a6f9f72)) (q (w 0x3edc4418a6e8637 0x397a441cd910e82 0xbac18e89b5184e 0x26524dac3d7044e) (w 0x271245dc6911176 0x22ec4df89c11ce2 0x220c34282f1063a 0x1d041eb89b51f6e))))) (q (q (q (q (w 0x3ecc363831b1956 0x29f40078009127a 0x2c9c47a81f7095e 0xf5c7d382c311f6) (w 0xda46b182ea9107 0xb0c7d3888307fa 0x1f8c4c348bb87ae 0x1f8e4df89c1138a)) (q (w 0x26d64ff80e51251 0x1a44537cf8d1db1 0xe525bfc9971336 0x2652613c1bb0612) (w 0x16044ff4b7f96fe 0x28c18186911aca 0xa543a287471c7e 0x288c3d988bd053a))) (q (q (w 0x2c341bd81ad1052 0x3c61381a501a2 0xc743f18b7f07fa 0x3edc3f18b7f073e) (w 0x1f8e18e8d910e82 0x2cc0d28a8b022d 0x89c17987df09b6 0x31cc37e83690022)) (q (w 0x1b1c18d888307fa 0x7dc45d8a5b095e 0x3e9c47a88fb164e 0x1f7e16183d70012) (w 0x1f8c26d8d6305e5 0x12f452d83690fbe 0x2449e8fb3164e 0xff46398719077a)))) (q (q (q (w 0x1b1c18d88bb1106 0x3e9c0fb88fb095e 0xf5c16188f5001e 0x6dc09f41f794fa) (w 0xf5c65581f6836f 0x2bea18dc2e703ef 0x384a363c43b148e 0x239c50547df8f36)) (q (w 0x14dc38447e38cc2 0xda43f187330e2a 0x17ec13f86610c82 0x14de1268a8484ff) (w 0x1f8e34286951422 0xf3470884151e25 0x27dc00781c29107 0x93433182ac9177))) (q (q (w 0x3ca43248ad691f7 0x1e6c26b8f46927b 0x2e7c72d861d0c3e 0x24f4508824d0cc6) (w 0x1f8c0048a190d72 0x2b4a3f1c9c3065e 0x109c3f14a8587a6 0xda4217827d072a)) (q (w 0x26644fb831b1302 0x1f8e13f8a15150a 0x1f8e3f188bb1385 0xd4245dc55d0e1d) (w 0x187c26b86b104fa 0xd4612686630c3a 0x109c50c86b91279 0x270a56bc695065e)))))))))) (q (q (q (q (w 0x28441df8ad70822 0x1f8c37e85f70446 0x260413f8a1506d2 0x2a144cc89f70636) (w 0x24f634a893c964f 0x27dc18d85f706a1 0x2b5c110839486a3 0x270c1a88a110fc6)) (q (w 0x26044cc8b27079a 0xda44fb8a150636 0x24ba110ca8504fe 0x10bc21d8bdd0256) (w 0xcbc794888b1092 0xff4213899b1306 0x2a141b48399072a 0xb2c47a435184fa))) (q (q (w 0x1e247cf875f0d5e 0x1ccc13f8351142e 0xd46300822107b6 0x13c44fd87890efd) (w 0x14d438947e389e6 0x19c429ac7090efe 0x1d842ce80150bfa 0xda43c48f9f0ebe)) (q (w 0x2b5e39987e307b6 0x1a8400a8a711c61 0x934331861d0d4e 0xd4456b8a130bee) (w 0x1ccc1b487e30636 0x23ec35743518442 0xf143b1821d0592 0xda400a816f0b3a)))) (q (w 0xb2618d83db0e66 0x26423f1c32f1279 0x26bc4bc48fb935e 0x228456a88fb127a) (w 0x25ea47dc6490dba 0x282435c88fb065e 0x2b5e1398b7891f7 0xb278c5a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14942159955973048942596),(5,1053962173398220933),(9,1053962173398220947),(10,1053962173398220963),(11,123156175143044),(22,127241951433774327643832325),(49,140199075184697),(52,83572548509828),(53,92368641532036),(57,9866139701226494640779349021149481066978768789510),(59,25942680003083386629978382538154258800297690316804),(60,22838394147670992534588661047346903572227323732101),(65,108312365498509),(66,14942214005766452543494),(96,28683330126454147512456834814838538996538088325143),(97,124824616366432827151122451),(102,66498742336053757865033852),(119,1703885825068828578298268649308164),(138,954862087519273109),(141,77380587498732848811556908),(144,219904339009554),(148,1013428676703019161),(155,4248464844035011808515281588562801746610692102),(165,53198971810228306418278551),(185,66801232054392092378579076),(216,94905178124557991190716439),(219,693273020692386448246155976724),(221,7600855791170697257094),(225,7600927855912097652870),(227,139653010940059),(240,193137990638882247014594248710),(245,8301962670360853946502),(251,8486430118245580431517),(256,1008911880453062808),(259,76776013994056423057088690),(265,124825206662251983023669283),(272,9298001279199604875388),(277,13134568226422339739683),(285,1523770),(290,11419197076555677939049360733958707010131013451780),(303,8523427179288354660498),(308,1026919682631073957),(312,1126006022332702874),(316,1324083581899038754),(317,1324114368627269666),(319,1040434329602515068),(325,1035923583082487970),(342,70124781871093701105991844),(343,77682044068789868492537989),(356,5132029047929465021756727494992029),(371,8523323606392999534749),(380,108203214755541699262816303),(382,89464606297067124970258440),(386,11400650846886532259876),(389,1035953267010281574),(390,131407344877745),(397,927844339186688157),(401,11806488200064675471401),(405,90673421170501635002310673),(413,1582186420220897410657437207363590),(420,932350688062799929),(421,105564995944616),(422,9298023803242437615641),(424,56523517800653887126863937),(439,102761941677043808278585395),(440,127243427466071588481736757),(457,12752142471),(474,584365431650461100515561529484),(478,855787295844155546),(481,14794640053176776130566),(508,1556615),(519,311984466277949301900057903110),(522,7600927858112328761478),(527,9445881521098727104687),(528,9408767325230800699526),(554,77380661164111403284799648),(557,3286111874179291240596150509764612),(560,6896326306411350215975420320514068),(562,887298196832829572),(563,109412279795844),(564,950348591616016516),(565,1022406185653944452),(568,262473817026211139639362863110),(571,119307212849176),(577,125358554316997),(578,116561924366468),(579,125358017388676),(580,125358554259588),(582,459406197741830160),(583,1884359),(595,15053020595190753755202),(597,923326993851793540),(602,986377388634980484),(603,1058434982672908420),(605,128657491853447),(614,128452353245149422426816524),(627,13577290084189959725097),(639,15034097868),(649,170161456580996710507124760424439295016981),(666,9445881521099197137074),(667,1062975421308805283),(695,124826092304153396034289690),(697,1153061707172241598),(702,8191345281055680061597),(711,262471399174598936929398964252),(729,9298226489421435977940),(730,633902378470203585729769668789),(732,9298131907231251431580),(734,192420910940190),(735,192422991355934),(736,123709756735686),(743,1144037465621479582),(755,2048768509300306193827614299308036),(760,14647192232167689969698),(767,1053968771944571042),(769,31060344256422155993830572333275958307556545470470),(773,1603350193733672996),(798,9371990951566964850886),(801,1071983718196125862),(823,124826092376219787239112746),(827,8744815141316982169778),(828,1126031314254446770),(829,77380661272199443474882711),(835,9298208420038216753177),(838,13134563722822712401961),(839,208915598762029),(841,13134568226422340083780),(845,463041867043928677747883294852),(864,9445881521098995851454),(867,314474552636884617939814580269),(868,131407344877742),(869,139654017663150),(870,139654017630382),(893,15385134061506068627506),(898,9482702941206479224998),(932,37783433363966485653487664),(939,314473646569911892749278756912),(940,1139532216256602260),(953,1720444884026638398),(954,102770058244436240414187545),(956,15503532188),(974,1053962173800874068),(975,105564995911839),(976,14499438098204019703812),(977,1825580282690812405835944039596036),(978,14647012050793696116740),(979,14794766178158820032578),(980,14610172612439680614406),(981,15089733908562725355524),(982,15089787958356128956422),(983,1582216129874555527191914881269764),(984,93394131737694472273362980),(985,3481897),(986,2109581065513184785441608668725268),(987,3547417),(989,128108406833255),(991,3318029),(992,3350797),(993,126033542186047456325828627),(994,14462598659850004201478),(995,257522056795314166893839196185),(996,208915733127260),(997,129661795582611912733114394),(998,12544200349672429223941),(999,126035018195834416413818922),(1000,128452869835063674763231274),(1001,3481929),(1002,1139536065151541452),(1003,23575750718060684598444038),(1006,3449113),(1007,9372081023559176552617),(1008,3121433),(1009,4058747622507420229677),(1010,3186971),(1011,3219739),(1014,2150158270771006118226433197432850),(1015,3416349),(1016,3514653),(1017,3547421),(1019,3481959),(1020,8412471988114417819676),(1021,3252517),(1024,3252519),(1028,208915598884965),(1029,2531625),(1030,1333156203773370393),(1031,3547433),(1032,3219755),(1036,3416365),(1038,3481901),(1039,3547437),(1040,7600927850414807957638),(1042,314474553264276580078841143337),(1043,169883070341212),(1046,3547445),(1048,3252537),(1049,3350841),(1050,3383611),(1052,3547451),(1053,103366643851428),(1055,89070240825351),(1060,3547457),(1061,3187039),(1062,8707732492637753811089),(1063,3449161),(1064,3481969),(1065,3514697),(1067,14352044320389790793794),(1068,14499618272979467206722),(1069,14610298737421724516418),(1070,1008910232526880796),(1071,217894373831281602579405152264),(1072,2535571098588731946571302363709446),(1074,2535519103596072255525511036608534),(1075,3449173),(1077,37782916756040584928665625),(1079,113810326306948),(1080,774708206148550700),(1083,756693807639068712),(1084,1144003375592931454),(1086,1026909785281298532),(1087,1053962173263609884),(1089,77378853383192179278848134),(1090,3449189),(1091,3121509),(1094,124825944802264998271008806),(1096,1035916984536039526),(1099,810737003167514676),(1100,864780198695960640),(1101,729666712316706840),(1102,37783433251347905049411613),(1106,1134996176338190460),(1107,954852191243370580),(1109,9482671381920133210176),(1110,4612172439626294001684),(1111,75565464626740940365758598),(1112,1130529961582698643),(1113,38387896264763852340985897),(1114,1130522268021588116),(1116,623991603567814031597748035733),(1117,140753059455189),(1122,128654404575399),(1123,8486367063997740949529),(1131,1026913082406707240),(1135,510089633756252594936701231238),(1138,210565000568933),(1139,1900769),(1142,9408708775686597656730),(1143,62870636635070970534658181),(1144,9408708775686597656746),(1146,140200350539946),(1149,4665508870057194090001866446118977),(1167,14647012061241271173124),(1179,7121294495048188510236),(1182,4058747622506614882349),(1184,97018363203539180187713544),(1196,140200283291802),(1206,628949710806950531974747799715),(1209,1126029114828538034),(1221,539804124335263322627856769171),(1231,9482774990553039233174),(1232,4686036011752769757246),(1233,69218973125743600821543046),(1237,3136239255646212751385),(1239,1603340847884836949),(1242,8412670144302153113621),(1252,7121298999746791547040),(1253,62266800995634103197048966),(1255,62266690270133665270054970),(1257,67701543152012896275398660),(1259,4624944002790145084021426039685124),(1261,1130524467246309524),(1263,9482383107556200849448),(1265,415961757322706005379592093700),(1293,1441187619047669805),(1294,8301962670360853979270),(1295,3416373),(1296,208915598770235),(1297,3449141),(1298,9445872513899808170197),(1299,2150158270771006118228631549427716),(1300,3416405),(1301,3481957),(1302,2924853),(1303,11400574283493642354724),(1304,106179065807071620372715647736749119029252),(1305,25942680003081725013854013281011702741382419578886),(1306,2629929),(1307,1026915284316102803),(1308,2097305),(1309,1360019),(1310,26598766346968594762637317),(1311,3383655),(1312,17181614233),(1313,2097365),(1314,3416445),(1315,3121473),(1316,2924865),(1317,1715907196317270048),(1318,1387141124581662740),(1319,3514709),(1320,3121461),(1321,309521886043754398440942379028),(1322,841869352860943665953132683284),(1323,11363649243757330972717),(1324,11363446580124630491177),(1325,7859240819739455676573),(1326,7859159751647963676829),(1327,77378853383192729303122054),(1328,15237560108916392214578),(1329,8560320698772056490117),(1330,1711436586065502237),(1331,2793781),(1332,9371810785588751351953),(1333,122060287942854),(1334,1950089428534181908),(1335,38387379737915390433820708),(1336,1126024166355148978),(1337,1900757),(1338,76775349875223930735075497),(1339,137454121820338),(1340,14094316844858177667182),(1341,1441187617638162457),(1342,7600900826617349382268),(1343,1139534964633067698),(1344,12752167062),(1345,3383679),(1346,842272647463329949),(1347,118761350283417),(1348,12752142489),(1349,12752216217),(1350,117110606307475),(1351,3137905),(1352,1324119320187691042),(1353,69218973125743600217522310),(1354,118761551610006),(1355,15571001497),(1356,77682081124419699876339860),(1357,117112082825364),(1358,37782916774043986577195040),(1359,17181761765),(1360,139103322153108),(1361,120960574963860),(1362,1148557009039663285),(1363,9445872513898264363165),(1364,8302007727800892760212),(1365,1135036313747824796),(1366,2150158270771006118235229424582662),(1367,1004422574141300882),(1368,77380587539286137454952612),(1369,12617949348),(1370,1724914395571945504),(1371,140752992379096),(1372,38387453349228756796334128),(1373,141301472280660),(1374,1157524068602740788),(1375,7859114700806403817619),(1376,2629941),(1377,9445872513899338105005),(1378,2531629),(1379,103366240968851),(1380,1139516820744978580),(1381,14020088513050138288157),(1382,990912329042010260),(1383,125906699329699),(1384,8560320698774942154884),(1385,103366241099939),(1386,3416421),(1387,11946631207),(1388,77378853383192729034662022),(1389,37783433354926297895436300),(1390,563017030409257008),(1391,1044941228167471256),(1392,927839390578950288),(1393,927846538478362758),(1394,1148531167496110214),(1395,104464947372182),(1396,106114617516182),(1397,2924885),(1398,11400556267445663858724),(1399,2109620692288900960889202582781972),(1400,1153061709118554305),(1401,11342733462),(1402,1607853794636169308),(1403,3121493),(1404,208915598639163),(1405,1711437685778587693),(1406,1040457422232387716),(1407,9445881522747860549805),(1408,1153061709319864540),(1409,1139510223473844388),(1410,1153060609606656197),(1411,140199679221910),(1412,5192853998051396058752934149816464),(1413,1445686270268571668),(1414,19647110842791150504640532),(1415,139100369035427),(1416,1139537714687090852),(1417,1062977070912282820),(1418,1391648022743875616),(1419,5071112489035516588560464538108038),(1420,12953542806),(1421,62266690274635064800313478),(1422,1144052858851360960),(1423,3137917),(1424,869298093987987615),(1425,140200283357334),(1426,9445872513898734117021),(1427,886418870972540299617319575650),(1428,13577375652584423555120),(1429,1139529467276009620),(1430,119988322805688494993874950),(1431,58337054131054968615149713),(1432,1153061709118447806),(1433,1148557009979449534),(1434,8338730055519884828711),(1435,1148557009979408572),(1436,17249050688),(1437,9224227823600461521050),(1438,11069113823728717037580),(1439,12544348970109400285204),(1440,15385147558008480768020),(1441,11806208975238309609497),(1442,88521223381056),(1443,257522057164172480577295237156),(1444,37782769240625443418578985),(1445,1720444882952634419),(1446,11585127269531094761514),(1447,96718751334931471333040153),(1448,1053962173263855674),(1449,208915733127276),(1450,13134644787066249322537),(1451,1387141124581662756),(1452,9445881515048862974086),(1453,990912329042010308),(1454,1441240395807178808),(1455,69823067010595798060761222),(1456,70126147105814232777859205),(1457,8449599696438547857613),(1458,9445602264932320223377),(1459,995382389537726610),(1460,121506639339669),(1461,11363577186163292930073),(1462,1139534415078654100),(1463,41542959220268933917647492475379703954),(1464,470474041341850409802881228946),(1465,114861087508179586827198500),(1466,1715907196317270064),(1467,107602994903118861514080309),(1468,11946737817),(1469,12148064406),(1470,9335110950025413558412),(1472,1785012996066870552296478654775316),(1473,3514649),(1474,16980598910),(1475,128655344099495),(1476,71334187369106840803901597),(1477,12752068771),(1478,9335097462319832735908),(1479,102761941677051505598177305),(1480,8707903660214080315556),(1481,1139540462862344365),(1482,141304291893374),(1483,17181712537),(1484,84627943571740694122012692),(1485,17181769953),(1486,140754535039000),(1487,17181745321),(1488,221505097969796911592105703293667018625725422299578374),(1489,11945893927),(1490,16980385945),(1491,17047429246),(1492,17181950078),(1493,128454530014980119596441636),(1494,1032473428561955796014757871636),(1495,1053962173263904832),(1496,1900697),(1497,1603340847750488100),(1498,1026915276597567525),(1499,138003206422681),(1500,8412530538214551486492),(1501,139652540383256),(1502,2924841),(1503,8486529193584326156325),(1504,11806208975238510911513),(1505,2109531549725297279084583215955976),(1506,9335083931726721204393),(1507,3449129),(1508,257511175282179366483094929416),(1509,138001327235236),(1510,16980443329),(1511,127006345150633),(1512,71334187369105191335133341),(1513,77380513734289947086135456),(1514,959370086871089309),(1515,1612358492500041798),(1516,12752142359),(1517,1873533183275237408),(1518,9371810779537410039833),(1519,17181712597),(1520,14056905430107817787460),(1521,1031448572636504228),(1522,9371995421074818834541),(1523,4612235516962534981680),(1524,89466672481053505231388713),(1525,2097377),(1526,1843393),(1527,37783433282890696774795284),(1528,309521886043754414385807376404),(1529,841892317396766186440625659924),(1530,11363487112520337137684),(1531,12544339963460102823956),(1532,255045572327589054522597621764),(1533,12581165904211053658180),(1534,14056905430107817787428),(1535,37782916828106975730884644),(1536,108312097063049),(1537,869294244891959444),(1538,16980312257),(1539,208915733127213),(1540,217894373831281602579136675848),(1541,254443782487278882599412736104065745586019662980874256),(1542,217897094025047192737782349832),(1543,97866601717799),(1544,89464237146016167670128648),(1545,842272647731773588),(1546,118761551593620),(1547,37782326460230224478380057),(1548,227807566732857310913233305620),(1549,2941225),(1550,123709958013078),(1551,9445872482560639344809),(1552,9371954914522065059990),(1553,14093884498194169839678),(1554,1387141124380196884),(1556,56826413396899792099238028),(1557,131403183644834),(1558,37783433282873102441005076),(1559,35968937730808280716320788),(1560,1071984270167023814),(1561,7600927850414539522182),(1562,1026913077574344741),(1563,927847638929375366),(1564,9224227824150619857043),(1565,11401164267690621059134),(1566,104465551450281),(1567,118757994471572),(1568,127558852665510),(1569,1062977070777532485),(1570,6004063713696859037839148072493064),(1571,8154447273364238590130),(1572,38385793115237226436173844),(1573,8707908163811694452905),(1574,193132549993065123368197554182),(1575,13134568226422340206677),(1576,71335072812822378862420108),(1577,8412471985915394564120),(1578,13577299091390623776813),(1579,1058450378654703789),(1580,8670825501388973645981),(1581,1058450378587480221),(1582,122060287819929),(1583,1153061707239112873),(1584,37783433282873102440890388),(1585,8154384221869138354346),(1586,7822230224806444441746),(1587,11946737823),(1588,7600927850964630765702),(1589,124829560814476053739004005),(1590,38388007008281438832091216),(1591,71032730632416633300484259),(1592,8080529691580627828893),(1593,9224227824150619988131),(1594,777511577077821967731574161436),(1595,484613270235919058516339010521662338015268),(1596,12752142483),(1597,13134568226422339821604),(1598,8449410519962276364451),(1599,14056968457410037825562),(1600,120960776265888),(1601,6936768500367971164203),(1602,779215655408902277),(1603,983017480915924713164960333830),(1604,140203706269883),(1605,115457101795695841451532382),(1606,9445881507354093748384),(1607,114860497212360430954651668),(1608,13208440778806814089254),(1609,12752216214),(1610,1139548708125474840),(1611,38388006945228844958228537),(1612,11806208975238511042601),(1613,1008892082800304153),(1614,1053962173263740972),(1615,38385793115237226436100116),(1616,77380587498742744551366789),(1617,2150098839976533167854894152990724),(1618,103366241001619),(1619,8264988121268500013188),(1620,49187115366896639304656391275802730504),(1621,103366241132707),(1622,1603336998385721380),(1623,11363577186163293044761),(1624,19647332217233583620071465),(1625,881516070392483130608086884372),(1626,107598382910851810972770345),(1627,11400340065522666471449),(1628,1053962173263806516),(1629,141304223744064),(1630,12544200349672429223955),(1631,89464347826476211411124232),(1632,579424855200984272337409966180),(1633,9445872513898734067869),(1634,1603340298196131876),(1635,9335119980317432512564),(1636,10920724719606218129433),(1637,9297861642866909192213),(1638,32644834448723071541313544),(1639,1720444884832018494),(1640,16979787800),(1641,66497819940297229112336524),(1642,9445746397716004733009),(1643,569520122603195815302435045408),(1644,38387896242224961335787568),(1645,4685936901221933056048),(1646,1657456070417514544),(1647,13134550210374361849892),(1648,9371999959316109738182),(1649,129757876101284),(1650,119688341966159519812812806),(1651,1720444883556614203),(1652,1035932928931324066),(1653,8486533703786325909568),(1654,864790644794064940),(1655,9371954915622247874758),(1656,8486317523306758316182),(1657,77378853383184482160582790),(1658,2109531549725297279084583350206496),(1659,14564196416),(1660,1445686270268686372),(1661,160949132024145109882421641236),(1662,89462576925535985947975705),(1663,1153061709118161007),(1664,1720444884832018526),(1665,119310367735974),(1666,19647221536769141228437524),(1667,8781668106414274691174),(1668,1720497661725851751),(1669,93393356740225405496360968),(1670,21103563432003405450316180622955118598),(1671,77380587435685201935859846),(1672,16979918888),(1673,141304358994044),(1674,16913211516),(1675,37782326446705131743682585),(1676,14020376775865171681388),(1677,623978605991876633357194600572),(1678,448159986293330453932131295257),(1679,38386531012023421849829401),(1680,1720444883556638779),(1681,1053962173263708200),(1682,846776247359012997),(1683,1720444884563222575),(1684,1720444884832141391),(1685,14093884496544901898271),(1686,12544213862120780636180),(1687,9335178527112722612397),(1688,11806208973589243617321),(1689,11806208973589243486233),(1690,105793553430140524098207764),(1691,3791295481418356150638031437196180165270667284),(1692,12544182333624451440660),(1693,9224173766658688598148),(1694,202317119479856),(1695,12617949332),(1696,1139514621720789020),(1697,1008905833407086636),(1698,815240603533221912),(1699,76170738909512336157253657),(1700,49186263632001558428172425497808338985),(1701,10921215616364117827609),(1702,2150158270771006118239079124484100),(1703,105564659392553),(1704,11363577187812761837593),(1705,108205022599515166275854434),(1706,1441187619047669801),(1707,11806488200064876847145),(1708,1135035763589218428),(1710,1445686270268686356),(1711,972865490711134341),(1712,980472087565787576298069237766),(1715,9408767325229592846470),(1716,1031427680907919388),(1717,1711436586065502285),(1718,1008905833206161436),(1719,11806208971939439124497),(1720,1441187617638129681),(1721,67703757013528611200942096),(1722,628911625031406149845175746576),(1723,12544200351321898524740),(1724,49187399129987718439399391146604249096),(1725,1076487319769694377),(1726,20771236167982662500094916836267859974),(1727,130857454854307),(1728,11031504262140027600902),(1729,435582533303392589543607963695420784451590),(1730,386269332112014665571836854288),(1731,792726454156722215),(1732,85837127659277656353087508),(1733,792376530320781444725915140127),(1734,1711436583582261277),(1735,815240603533221972),(1736,126459139391593),(1737,8486317514509389709340),(1738,562999987106652228),(1739,37782178872757490272149529),(1740,37783433282878050444640288),(1741,12148048020),(1742,56826192017950459277180956),(1743,15436619878),(1744,1008912432087007260),(1745,4612235514761900826665),(1746,140202833838240),(1747,10330559522982555000857),(1748,123157449375772),(1749,2535603290470878943056946906439748),(1750,881516070650809633275095195689),(1751,107599010100150317097525289),(1752,99517413490845),(1753,125906229502109),(1754,37783433354930696478933028),(1755,37783433323405499087339561),(1756,4612235518062315241552),(1757,196271215165548),(1758,37783433336941040000933929),(1759,954862638415978580),(1760,465521676315952699018717667461),(1761,1715931938416295984),(1762,4686036005156035559472),(1763,9445881521098995515567),(1764,108313908920452),(1765,11363577191111498047513),(1766,15503483030),(1767,125358017388693),(1768,8412706208291128754380),(1769,3136239257295480135705),(1770,382841705206095897),(1771,7822162666963474751634),(1772,103366643851412),(1773,15384967400829246414873),(1774,2089185),(1775,103366241132713),(1776,102816485318825),(1777,1153061709118038183),(1778,14899912902),(1779,25692072022796068251238425),(1780,176480005865580),(1781,4612235493320216125472),(1782,1445715960774066224),(1783,1333101226581327897),(1784,17114833112),(1785,1139548159779446972),(1786,16980443361),(1787,12147916837),(1788,8486317517809133043862),(1789,1148557009979556030),(1790,1148557008368713906),(1791,8560050449808729768068),(1792,1044959919462441112),(1793,1900633),(1794,84630378541953475510697992),(1795,14295810143),(1796,2072801),(1797,25691739940864296982224921),(1798,1031421083302305958),(1799,139101174407316),(1801,17181761705),(1802,139100369035428),(1803,139100369035433),(1804,4787228078621724427735860405092492),(1805,311984466277949300250790461446),(1806,7969952822022146015365),(1807,1126029114962755762),(1808,2576170576490284032236265043787782),(1809,120960776315076),(1810,118761551593565),(1811,12617949221),(1812,8560329705974532456599),(1813,125359024021636),(1814,9335110974768318030036),(1815,1139510223473844393),(1817,3434420939639462207996009697555111797843869700),(1818,1044928033423794309),(1819,314470320990737138909272211462),(1820,196271215050844),(1821,118761551609951),(1822,1157565306463895705),(1823,25502392427),(1824,63140865323836744350787136037151031302),(1825,172881056492390895521514969161321307832326),(1826,21103644591356310488466182758950109190),(1827,89464237146016167670128678),(1828,15973802153),(1829,454910295165706265),(1830,517280375533215471646319354610761683148806),(1831,8052879203663587305158078852440070),(1832,63144577316795908696795696862088044594),(1833,17114529985),(1834,140202028310681),(1835,15504023768),(1836,208915598630941),(1837,15369699497),(1838,17114603673),(1840,3121449),(1841,38387896264764402700894256),(1842,170158797617887948390144828080598986915846),(1843,8302007727800892956829),(1844,8302007727797335916691),(1845,15571099841),(1846,127558450086081),(1847,196271349407852),(1848,4686036001307274756144),(1849,14765695124),(1850,1711436585126035539),(1851,7600927848764735201414),(1852,107598382910851808959569961),(1853,881506399096678750455733854244),(1854,11363446580124630360083),(1855,65970911040402277311290003809024319494),(1856,1148541614534836422),(1857,10883930309550351187974),(1858,36558151411985504444145716676465696804),(1859,972864940955304072),(1860,972865491113812104),(1861,208915598770227),(1862,114859316620744659197927469),(1863,980563363679048010365646946333),(1864,314474552895314696800511041572),(1865,14295810201),(1866,62266800950595908302741638),(1867,108203546859985970909691942),(1868,7221379650771543236786418746949652),(1869,208915598762085),(1870,11363649242107258019859),(1871,7859128224800969089181),(1872,126035128867282862048190484),(1873,579421832443704357601647198357),(1874,8744788135113588580515),(1875,138002401026172),(1876,1441187619047645225),(1877,15503917225),(1878,1458311),(1879,109412279836804),(1880,127006345224361),(1881,1026919682362613907),(1882,109413420646532),(1884,864783497632882741),(1885,1042438604351365667722918920212),(1886,15637995687),(1887,65288193085858804929790084),(1888,1153061707440677054),(1889,927847637788549264),(1890,13208400242012121243686),(1891,14056950469402760618022),(1892,1715941283929563174),(1893,1035944471051493460),(1894,14899789971),(1895,9445881521095975379103),(1896,9371810785588751483035),(1897,815246651317002388),(1898,8412688192243149996164),(1899,1612358492500041766),(1900,1603340847884836900),(1901,141302277570624),(1902,544758907139085341769740632196),(1903,1157541660788949056),(1904,105565129834560),(1905,127005539770518),(1906,572025879065829412),(1907,1062279495530088269697377804308),(1908,1026926279700283441),(1909,846776247090577541),(1910,1139515171880214682),(1911,68915450169053607925415964),(1912,129207918698628),(1913,37783433264874648796110873),(1914,107602662902291470788427879),(1915,842272648067260564),(1916,4381527900319562712592897033412706),(1917,574462213087999599460150804616),(1918,4686036005155767099440),(1919,846776247090651269),(1920,9371761233896812986494),(1921,1715941283929243707),(1922,124828601439664084158832741),(1923,6567612916119666204720),(1924,1044961022799544429),(1925,1008911881727320089),(1926,104465551237267),(1927,15369674921),(1928,7785341243557791547526),(1930,563017030543646756),(1931,99517747994645),(1932,140199679353001),(1933,99516809453715),(1934,534854477731978012912031408226),(1935,7859263334438789087366),(1936,11363649242107862163476),(1937,76775202269751642232078534),(1938,1144037464949989510),(1939,16980287681),(1940,1603338098971156525),(1941,999917877821161638),(1942,9445872506201146138781),(1943,68614657803417266240544902),(1944,12550791337),(1945,122059079704743),(1946,1153060608600219836),(1947,628942759225260356822481027206),(1948,76775054691298201908691142),(1949,12752216230),(1950,12953542822),(1951,12544240882069076066324),(1952,76473007546184552854880396),(1953,9445872505652396794013),(1954,9371792765691542872190),(1956,1144042962843959422),(1957,8634089657922559262883),(1958,169882935984220),(1959,75566534542408513138040986),(1960,92369782382724),(1961,815249400431583365),(1962,5152289177632842347292056032288789),(1963,1337599879211794468),(1964,89464310973526507952324644),(1965,1035923583283822759),(1966,5152276789468475225108085965226110),(1967,1337628469735628836),(1968,9298005789396704665724),(1969,56494765993921269300101993004179619860),(1970,567044548187548226914440323212),(1971,119988322805682997972582406),(1972,15101239489),(1973,628949709146599426510627586180),(1974,628941851350168897899961024675),(1975,71333560125763489681875089),(1976,56826413396900891879309452),(1977,130870057148278909912252424),(1978,309521885896220996392001904685),(1979,71333560125763489279221893),(1980,37783433323401100503883788),(1981,66499000599488434414002316),(1982,1058449279075770522),(1983,119988322805688496067747846),(1984,126458737082518),(1985,14765694997),(1986,71334187369106840803950749),(1987,12544736280227311427604),(1988,841874792916514513888654041108),(1989,9445872500152691040382),(1991,7121289991997915218074),(1992,12544200349672429264915),(1993,141297445748760),(1994,141300130103360),(1995,17248010247),(1996,208915598860396),(1997,1157548810836099116),(1998,1153060609606656188),(1999,140204712763580),(2000,19647110842791150504615961),(2001,13134644787616005259300),(2002,9335119974269313196195),(2004,15302197353),(2005,732914911117618367752728608804),(2006,123156577132593),(2007,810740296265924657),(2008,628942453340841138439009509417),(2011,76776087740495372103254052),(2013,9445872493555621519517),(2015,4686036001857165107248),(2016,8302034753246813487257),(2017,15348263093557152038974),(2018,76772397923236444388106281),(2019,1607906571395743852),(2021,138004749836462),(2023,8523413673437543301283),(2025,14056905430107817402404)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2216610,get4 s2216610 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2216610 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141c47dc8fb140d 0x157c7004b7f950a 0x1c2447d852b0e1a 0x1a1435384d716fe) (w 0x3e742d887930ec6 0xf6c3998a8506d2 0x157c0ab4b7f8636 0x1ccc2fe8a76984f)) (q (w 0x10bc5bf82c906d2 0x2a1434286a111f6 0x10bc5bf82c90636 0x1b3618c86cc91f7) (w 0x2a163c985a90ec1 0xf6c54289eb11f5 0x17dc29b48fb8e66 0x1a0c36683be8a6f))) (q (q (w 0x27ac16485fd0596 0xda447d87630b62 0x10bc39983db150a 0x88413f83510ece) (w 0xb263ca888284ff 0x1ccc1ed8a851379 0x1162164c00f0592 0xb0c1a183c5031a)) (q (w 0x1d7c3b08b9f0d5e 0x12a425989b90f2a 0x1ccc1ed827f0592 0x52110c3690442) (w 0x2d5a13fc5b10b3a 0x42443742c9945a 0xd461418c408597 0x1b3627784f11bc9)))) (q (q (q (w 0xb5247dca4716a5 0x21ba516c3290466 0x3b325bfc399018a 0x50a6adc4ef09e2) (w 0x15c72d854d17b2 0x13bc2798c308287 0x358e0838a929863 0x2d446b2cc8913f5)) (q (w 0x12a427987210e36 0x380625884b309e2 0x1c22708cad5135d 0xe5414585f70a72) (w 0x25c38a835b1502 0x375c69f4e319862 0x397e1f08dd79566 0x3ade127826110dd))) (q (q (w 0x304a789c2571eed 0xf541c24f4784c6 0xbd403f869a9eef 0x944437469b85da) (w 0x8cc1bd4f8d84ca 0x3ece5f689ea9f4f 0x1d1a618c65d1861 0x2a0c522876d0aca)) (q (w 0x3ed638d889f1142 0x2f434b8569144d 0x1d1c71f820d046e 0xeac5ab83750e8a) (w 0x20d450f8a45075a 0x3ee675488411086 0x300a7dece0913d5 0x2bdc3a14fc981fe))))) (q (q (q (q (w 0x145e23986910a2e 0x27aa7e6c2271791 0x40c1c54fd197d6 0x13c47668eb69fab) (w 0x341a7ebcab309de 0x9ac78a82150436 0x89c27784f313de 0x2dfe1458b7e9a0f)) (q (w 0xf46838c31159e 0x1e644f54d079a7e 0xf145b487629fb3 0x8541ca842d0e66) (w 0xe1401e826b042e 0x25c04a835b1566 0xa3425984a90d5e 0x3f443c48fd71f66))) (q (q (w 0xe141338b7e96d3 0x30c41ad8ab3159e 0x2da6146809716d2 0xd6c5598e011a0d) (w 0x3f5c5b489f7012e 0x126c14b4b69851a 0x2214322860d04e6 0x230c45e85e3101e)) (q (w 0x38043a28dbd1b46 0x26e419a84ef09e6 0x8d434a86571f66 0x27aa5bfcc3113de) (w 0x2dfc683c9f70f26 0x48c75b4b7f9fa2 0x22e42168d9b1502 0x29ec49189eb0f1e)))) (q (q (q (w 0x1c843a288c31092 0x21fc4fb89a50d22 0x25dc1f483eb07a2 0x12a461889ef16fe) (w 0x12c404b80950966 0x2da47d989b91fa2 0x13c42798c8896ff 0x3f5e3c789ea9d6f)) (q (w 0x3f447df8fdb93f6 0x19447d989b9066a 0x2a027dfcb7f13e6 0x3f7e1fe8fdd8256) (w 0xfa44d181cf0b71 0x21244bb870d087e 0x233c34c8e311246 0x336c6738dc5074a))) (q (q (w 0x1cfc21686b90806 0x12cc4f5878f13f6 0x23dc2588097012a 0x26e419a8fd1051a) (w 0x27cc3288b691f66 0x3efc4f7874116fe 0x142c23449a3934a 0x2a6412982671c63)) (q (w 0x2a662af8a971526 0x214436e86b91fb5 0x41c54c4fe1908e 0x1b7435c8d649533) (w 0x162c3a688bf10a2 0x29ec4918a9913ce 0x21fc4bb86991fc2 0x27bc4d183d307a2)))))) (q (q (q (q (q (w 0x13c425484f31f7e 0x3f4447b84b10966 0x2da47d989b9066a 0x268e5bf89f30ca2) (w 0x2ad62018ab519cd 0x268e7e889a31a0d 0xc147268fd306e5 0x138c32b82390d22)) (q (w 0x3ef44fb89c711e6 0x12a425884b310fe 0x20925b4c9a3131e 0x27ec1ca86b907fa) (w 0x8ec1a986ed1912 0x3d645ab837304e6 0x13c42798bc71446 0x2da44f78c3113e6))) (q (q (w 0x263c1cf8fbd13ee 0x15fc3e44b7f9346 0x1e3c7e089fb1a0f 0x110c6b2c1cf13d6) (w 0x248c5bf8845117a 0x3f4427684f11f42 0x12cc43f8fbd13ee 0xe7c19a84a90962)) (q (w 0x248a5bfc9a3131e 0x22f453d84431aca 0x3f4427684f1108a 0x12cc43f8fbd13ee) (w 0xe7c19a84a90962 0x3a3a6b2c9a3131e 0x210c1ba8a45123e 0x2a244918a7b01ba)))) (q (q (q (w 0xd8c1fe86890d2e 0x336c4128dc50476 0x23cc27186b90e16 0x21fc7de89f7138e) (w 0xcd425484b10966 0x27bc61889f30ca2 0x2dfc11b839f16d2 0x359451189a3131e)) (q (w 0x2dfe7b3885a96d3 0x2da67e88b691fb5 0x26e26b2c2731e79 0x2da67e88b691fb2) (w 0x13bc278855b18b9 0x391c115827a9c9b 0x3e341eb869a9d1f 0x8ec342869912ee))) (q (q (w 0x194435c8cdb1b8a 0x35f44f78c3113e6 0x27dc4dc834f066a 0x27ec4f587930f32) (w 0x279c49183a31fae 0x13c46f28ecd1c9a 0x138c04b8095011a 0x271c47b88f309de)) (q (w 0x268c4c78fd1051a 0x3fc69f44e396d2 0x9ee741827a8d37 0x113a479cb2d06f5) (w 0x1a643a248f783de 0x1eb408f80c29347 0x1a5c2c6874c823f 0x2cb61f4869a938f))))) (q (q (q (q (w 0x279a5b4c6970e99 0x15742bf8923182e 0x177c2ee854d0ac2 0x23222eec4ed09e2) (w 0x279c2368ccf1bb6 0x1574491862313e6 0x32047e086631862 0x1c6c27684f113d6)) (q (w 0x27bc12c868513f6 0x25dc271895d0d22 0x177e2bf81cf0d32 0x333c4f982830c85) (w 0x13cc5a988b71506 0x1c6c271895d09de 0xa0c32f8c4089df 0x22dc5418ccf13e6))) (q (q (w 0x1a442ef89ef0f92 0x1c6c271895d09de 0x198462044ef93f6 0x177e271895d0506) (w 0x2e7c72d85610f35 0x27cc783864393de 0x13bc21b83490bbe 0x1d04271895d06c6)) (q (w 0x263c75b89fb085e 0xd2434886428cbf 0x2124522843d0e8a 0x138c4ae88cf1192) (w 0x27ec38d842f0e82 0x248e2ef89f28c87 0x1c6c32f8643199e 0x396a32fceb713f6)))) (q (q (q (w 0x138c4ae8c318aae 0x32063cd8b9e9883 0x1d04271895d1882 0x155c3cd4c41885e) (w 0x22da766cb9f1cb6 0x27bc3488b531e0a 0x27cc38586b91882 0xff41b189fb0bbe)) (q (w 0x320232fceb70cbe 0x39c42bf89ef1f82 0x13bc21b87470692 0x23243218a45039e) (w 0x13c44fd84031a42 0x1d04271895d09da 0x2694390898f085e 0x39341a444378cbe))) (q (q (w 0xc9c7194349885e 0x13be1fe8b5c89db 0x27ac3c787850bba 0xd2421b84f109e6) (w 0x1a443a288c31092 0x263c32f89a50e42 0x25747eb8b9e8693 0x10dc1a489ef09c6)) (q (w 0x11cc4f343499246 0x19242f286050d9a 0x22f444285df13e6 0x10de70086910e8a) (w 0xe6416e81470551 0x21bc13e85f7044a 0x40c07f80f307ee 0x257412e83870706))))))) (q (q (q (q (q (q (w 0xaa22eec35b09c6 0x89416e85df80d2 0xe0c046886f0bee 0xd6c271895d04ba) (w 0xb743318e3485bb 0xe1c1c1842f07ee 0xd6c271895d04ba 0xb3c63e886e85bb)) (q (w 0x31416e83e90212 0xe0c04b84b30732 0x138c4ae825d070e 0x25e21785dd06b6) (w 0x16e2165cf1b0595 0x21bc08789eb0aae 0x9f416581fd1ab6 0xe1c04a808d012e))) (q (q (w 0xd6c271895d04ba 0xea421b89ef0bba 0x2363a0842f0692 0x25619786991b89) (w 0x27ec04bc6b91b89 0xcbc27984f11912 0x2d446f089770d32 0x12cc25884a9011a)) (q (w 0x248c271895d0692 0x138c1a8895c811b 0xb2c32789f28597 0x366a046c08d0c8e) (w 0x1ff412142cb84ba 0x3ecc4dc42438006 0x1e4451c408d811a 0xb762ad8e5a859f)))) (q (q (q (w 0x27221a4c5551ac5 0xce4221435183de 0x12a635b87d0886f 0x3392258c3391add) (w 0xfb434d44b39002 0x2f34152845089c7 0x1e541e78f3d0822 0x13ce3c9871289e3)) (q (w 0x15563ca83cf0ebd 0x2360468fbd13ed 0x2e3a2dcc661152d 0xd8c1cc45dd88e6) (w 0x197e201843c8c87 0x21fa34dce731405 0x1b362d785990b56 0x36da3e8c7330ec5))) (q (q (w 0x110a3fec6e70dda 0x26d2437c6ed19f2 0x2802491c0d11ce6 0x8e4491495d9ce6) (w 0x25de376837306ea 0x1bb406e8d5d14f5 0x153c60c498f8746 0x16bc4fe89a581ca)) (q (w 0x1bb4505898f128a 0x26d62bf83a30dd6 0x26e63768f570539 0x1fe6146898f0ff1) (w 0x191c1d18ab71372 0x153c61749e78e1e 0x279a4f5ca0101ca 0xe8c02f89eb066a))))) (q (q (q (q (w 0x16842d4870b0f26 0x269450149e78afe 0x279c4c7894b0b46 0xe8c37586ed136a) (w 0x39460c49a58afe 0x1bb42ab855313fa 0x15342bf83a30dd6 0x2e8c75449a5934a)) (q (w 0x3e45348b08936b 0x1c2455084cf0e66 0x18cc2448487073a 0x171c5cd8ab70c72) (w 0x15141b380070f26 0x1226287812f0a8e 0x39cc4c780f91289 0x1d9c099848913fa))) (q (q (w 0x31244d44633885e 0xd942fd87090e66 0x39cc068803f002e 0x1d924f3c9fd0a0e) (w 0x2c145e98111032a 0x2a843ea803f09ae 0x30445de8608832b 0x27fc19a805f0472)) (q (w 0x2e6c55b8647032a 0x1ba431989e70f26 0x11b41d1813306da 0x73c68f823a8c67) (w 0x133c58285e10e66 0x14443c98ab70906 0x1f4c245849e8907 0x1974716886919c2)))) (q (q (q (w 0x196c5038b8f0be6 0x1bac02f8e4b0a9e 0x1d9c31984830a22 0x2ef46f7448388da) (w 0x21b44168cae8c67 0x154c4fe8b8f0fab 0x11b4241854d0aae 0x120e1d186eb0dda)) (q (w 0x197430f82271355 0x27f47258a070be6 0x26e24f3c5570aa6 0x8e41d1805f066a) (w 0x27be4058dee93d7 0x27ce1d186ed06ee 0x1cc47d286ad1981 0x3d0c6508a850eca))) (q (q (w 0x251c4f98bb507de 0x191c4f58923131e 0x4cc3c98b9b156e 0x248e046848313ce) (w 0x197430f822713e5 0x392c50349eb8be6 0x248c4fe80e513d6 0x120e24189e71c46)) (q (w 0x248e06880e512b9 0x1ccc4f3cd570475 0x211430386850eba 0xddc4148a231456) (w 0xe8c37486ed0472 0x28243c98b9b0c8e 0x27ae38584831246 0x25fc1f786a90ec9)))))) (q (q (q (q (q (w 0x27cc4c782331292 0x1e4c49189eb141e 0x269438584831412 0x8e472b8a108907) (w 0x344072869a93d7 0x285468a89eb13e6 0x120e38589a50906 0x1ff234dc5811b05)) (q (w 0x1a6a4d2c4830746 0x22f43e48e3f1ad6 0x1bb46578a23108a 0x1a6e24183a30dce) (w 0x27c44ec89051402 0x11b478449eb8e16 0x22f428d89f396a6 0x153c4158a23149e))) (q (q (w 0x1bac37680e5195e 0x4dc427849e93ef 0x1a142368b53117a 0x26e41138ce30c3e) (w 0x23e44e683350cb6 0x18f424589f713ca 0x1d9c37385f30cba 0x27ac02f84830746)) (q (w 0x275434d89fe93d7 0x26944f589ed1202 0x154c3cd870e8d37 0x1d9c24187410d36) (w 0x141c74249a5885e 0xa6a4f5c6e90472 0x2e8475449fb9a1a 0x27ac4f68901066a)))) (q (q (q (w 0x15fc4bb88290f66 0x22f41918d710f92 0xe8c3858133108a 0x196c34d805f0906) (w 0xdcc2d187f893d7 0x1bb44f58a2312ee 0x1a6c2ae83a30266 0x338c351887e8ff3)) (q (w 0x296411380dd1266 0x230c416837306ea 0x168c2cf85930e8e 0xe8c37386ed0afe) (w 0x1bb47c1837490ff 0x1a144068ce292ef 0x288c3d988bd16a6 0x1fe443f89771052))) (q (q (w 0x1a6c24183a3134a 0x21fe3fe8a06901b 0xe8c406865d0ff2 0x22f468347f98906) (w 0xdcc32c8a231d0a 0x1ba43768bbf141e 0x2036385850706da 0x252409b81d910bd)) (q (w 0x1bb42bf85a30e8e 0x17c24183a30dce 0x24144ec89f10d36 0x4de38587f91412) (w 0x2114384873b13cd 0x288c6e485f7002a 0xdd401f847b08ca 0x4dc491895d1c46))))) (q (q (q (q (w 0x2a54028812f101a 0x123c2ab85070b82 0x1a6c28887f91412 0x120c1d1870b0dda) (w 0x195c65a4137811a 0x11b45c744838d2a 0x1fe632b86068d37 0xe62241c6e90905)) (q (w 0x89c671480d9c52 0x15f6286857c90bf 0x352a491c6ed06e9 0x13ec0f0861f064a) (w 0x127c25081ab08da 0x214c3d98b990282 0x248c41588291706 0x153c32d848b113a))) (q (q (w 0x2ce431e89c300be 0x17cc32e89bd1736 0x26dc1d186e70dda 0x6ae4dd80e511d2) (w 0x26ec0d58e4b137d 0x4dc38587671382 0x6ac5f68a068357 0x28bc1bb44a19c96)) (q (w 0x1bb411c86570d22 0x27cc24f49238dd2 0x20ac5118853117a 0x14f458c823b149a) (w 0x153c32d8e571db6 0x4dc1d1871100be 0x18f424585f301ca 0x6ac25087670cba)))) (q (q (q (w 0x128432e81ab1cd6 0x89c3428ce28943 0x2fb44fe495d96a6 0x6ac6cf81ab0942) (w 0x3c9c50a41ab8e16 0x25de32e8a728943 0x6ac3858f691412 0x27044bb81aa934b)) (q (w 0x25de09b870b134a 0x27024d2c449072d 0x12240ca44a18942 0x1e4c2d0852b032b) (w 0x270c4de85070aa6 0x3da476d87128913 0x1c2c25084890aa6 0x25dc099836d0ece))) (q (q (w 0x39ca244c1370356 0x1a4406886071f8e 0x26fc11c86571246 0x21fa250c6e90dce) (w 0x122409b84a11ed2 0x4de1d181ab12ee 0x14ac068846d15dd 0x141c37486ed1ce6)) (q (w 0x209c1b941ab8aa6 0x15e438444898dda 0x259472d8a0e8943 0x198432e8962904f) (w 0x248e09b8a7310ff 0x4dc539866112c1 0x2a540288f2492ef 0x4dc4bb8965091e)))))))) (q (q (q (q (q (q (q (w 0x2d4a4bbc7670e16 0x279e348837514a2 0x1e4c0ca49eb92ce 0x6567b485070a56) (w 0x1bb438a866113d5 0x27ce3308a7293d7 0x18040ca89eb1d72 0x39cc068836d1246)) (q (w 0x3da40998767026e 0x279c50a419592ee 0x209c4638a430f26 0x1bb44bb8f69032a) (w 0x4dc73980d106da 0x4dc4b041958e16 0x30b24bbceab1247 0x3ae44b3893101ba))) (q (q (w 0x25dc7b485a10b46 0x4cc37386ed1d56 0x279e0ca857f026e 0x290c2b885d119dd) (w 0x1d9c4f3848f1bca 0x25820cac1950a0e 0x1f542ee49e79d56 0x1bb43c98ab712c6)) (q (w 0x27da534c54f0dd6 0x259c43f89630be6 0x25dc5f68eb913d6 0x3aac4af80e50266) (w 0x3ae45348137032a 0x6547558bed12be 0x21fe099813712ee 0x25de2ee847317f5)))) (q (q (q (w 0x27ae385887f1411 0x231c5a98a51195d 0x27de385836d0dda 0x39b4323854f12ed) (w 0x13cc50a869113ee 0x21fc500882713d6 0x4dc38586eb0dd2 0x2c546574137832a)) (q (w 0x298c6ff4195865e 0x203212fc5f304be 0x19841b18f311af6 0x1772413c2831c92) (w 0x29344158a07149e 0x21fe07286eb0742 0x97c413823b137a 0x2f342a689fd1476))) (q (q (w 0x248c33082830aa6 0x27f24bbc133026e 0x27de09b89eb8aa6 0xd941cd82af096d) (w 0x1b2c320880d0a7a 0x28ec3cd8adf0e0a 0x97c43f88ab0506 0x39244138a3b0476)) (q (w 0x15343b381331c26 0xa0c3308977026e 0x4dc2ab89f71246 0xabe2ab8a0884bf) (w 0x4de09b870b04be 0x14ac2968b051b9d 0x14ac01f852c84bf 0x1c161ed8fba8d97))))) (q (q (q (q (w 0x315c4c5800b1a75 0x12ec69d4827811a 0x23462380130016 0x99423f862290ff) (w 0x42c23e85329157 0x22ae35588aa9247 0xbac631803d0349 0x1a4430349778102)) (q (w 0x15d40bb46078472 0xdca4fbc19b034a 0x23450e4a2f945e 0x2660468098943b) (w 0x1052534c08d14e9 0x2344574415811a 0x29d60468b16915f 0x2b820f5c08d03d5))) (q (q (w 0x23458d4a85811a 0x108604684209543 0x2b8a56fc08d15c9 0x23461b4ae1811a) (w 0x272e04689ca95c7 0x237a00ac08d0029 0x2344e748df811a 0x20860468820939f)) (q (w 0x32824c5c08d1315 0x2340094ae5811a 0x2e046800a8027 0x2d7a577c08d1a1d) (w 0x23452f4b05811a 0x2c260468e7694bf 0x308258ac08d1acd 0x2346794b17811a)))) (q (q (q (w 0x2b660468ad89637 0x31a25aec08d16c1 0x2347614b5f811a 0x70e04681c296c3) (w 0x3a525d0c08d1d45 0x2340dd4ba3811a 0x296e0468a5a8377 0x3d2a53ec08d14f9)) (q (w 0x2347524bbd811a 0x2fee0468fa497a7 0xb9a610c08d1865 0x2340fb42e7811a) (w 0xc6e046831a83ef 0x9fa441c08d1105 0x8e40d5408d811a 0x372438486111426))) (q (q (w 0x168c2838e230d96 0x9fe3238557121e 0x184609b898f1389 0x121a4c7c6810449) (w 0x1d8c365852b0d5a 0x39ca616c3ef0b5e 0xdac00b4c2f8afe 0x14cc30a875c9867)) (q (w 0x30d45da894e986f 0xb1459a829a9883 0x2cd65228e50858b 0x311e37386ed143e) (w 0x12fc34481611559 0x1b7441180d30186 0x18a471989d30dc6 0xa6c0ea8303081e)))))) (q (q (q (q (q (w 0x8a4221843b1ae2 0x282402f89b9046e 0xcd447e89d113d2 0x30e09b86eb0dda) (w 0x3be446180d114d9 0x30ba25fcf9902c3 0x168412f462981a2 0x29b61f78ac284bf)) (q (w 0xa6a57fcaff12f5 0x302c1818c5780be 0x153c2ee4c6381ca 0x10ec71f8c628bbb) (w 0x293c3d98845117a 0x16040ee81d51706 0x20ac4148a230b0e 0xca44dc4c639812))) (q (q (w 0x1e246894c698466 0x31f45ca8a1898fb 0x3d2263ec137172b 0x11ec4038879058a) (w 0x1c044588c470d96 0x388c73985c10dfa 0x395c247827f0a0e 0x89c2ae85a30e2a)) (q (w 0x305a13fc9691372 0x3942a78caf18c6 0x3e6c13f8a05058b 0xcd432d8a1318d2) (w 0x2714308894d1b6e 0x28341d1879900be 0x1b9c37689f912d2 0x30a13fcc7d026e)))) (q (q (q (w 0x47442188071142 0x123c2838a95188e 0x281c539870d0cba 0x196c37386ed1b6e) (w 0x30c1628aba8187 0x27a47d6865b00be 0x1e3c75c8f9512c2 0x1bb463e827f0f22)) (q (w 0x2832061c1370266 0xb163cc827f8f22 0x2f947cc850702c1 0x396c38a864f1426) (w 0x1e6c4f9855d142e 0x10bc3a086e90dda 0x4dc0618c7d0742 0x9646218b8e82c3))) (q (q (w 0x1c547cd8a130a9a 0x1a145f286990d22 0x288c52788bd0e8a 0x28146578a0d1056) (w 0x1b9c37683a102c2 0x31f406181370dd6 0x58416289c482c3 0x1a4425f4161826e)) (q (w 0x141c3278e5b140e 0x1ba43768a090aa6 0x27cc63e878f00c6 0x12fe09980c302c2) (w 0x198c311854d0d35 0x25ec50382591cb6 0x1d1434286990d22 0x20ac5118a4f117a))))) (q (q (q (q (w 0x1bb425f8abb195e 0x31f409b86eb0dce 0x1e3c061813300c6 0x1e3c50340c382c2) (w 0xb147ca41619426 0x1a942ce879c897f 0xfbc3af8f9f0ec2 0x37411f894312f2)) (q (w 0x32bc1ba837313fe 0x184639680c30dda 0x188e50389af1411 0x17c2bf8c6915fd) (w 0x27f44b080e51832 0x155c1d086eb0dda 0x2e9c2a687110c8e 0x30c3898553026e))) (q (q (w 0x27f42ee8a068d37 0x20ac527855715ff 0x1bac34d86118c22 0x154c09b8ba70742) (w 0x184234dc0c30e26 0x2e9c2a9869b173e 0x30c38981370dd6 0x17c63146118742)) (q (w 0x3eb40728c17195e 0x1bb44f489fd12c2 0x191c5cf85570742 0x34542a9854d0e22) (w 0x184606187130c22 0x1bb44fe87d515fd 0x18442ab869b8dd6 0x30c38983a10aa6)))) (q (q (q (w 0x1f565c28aa68c23 0x25a45098e4b1409 0x2bfe6208372954f 0x310e4d78aeb0bb9) (w 0xa2a58dcb1b14bd 0xe5c1cd83651bc6 0x311e20e87830a76 0x14ec3c283170d91)) (q (w 0x1c0439a8397072a 0x27f218bc41d188e 0x290c4b08a071c96 0x1c443308a9f17d6) (w 0x18c34d4c638186 0x2fac4de8317173e 0x18446318ba70aa6 0x4dc09980c30e26))) (q (q (w 0x4de405829a8187 0x202218bcb5915e1 0x1542a346118dce 0x155c740469b80a2) (w 0x2e9e1f78d2e96b3 0x318e39c83630e11 0x2c8a634c30506e5 0x16b44914b2386c6)) (q (w 0x181e37486069247 0x31f62d586a71601 0x12ec009801508c9 0x5a23dc48108f6) (w 0x3206009800b002a 0x32262a8847b1c45 0x2c009846714d5 0x32862cf8551177a))))))) (q (q (q (q (q (q (w 0x3d2265ac3671d69 0xf6c1e04cc18b32 0x33e6140809899e7 0x341e21383630739) (w 0x3cf2687c16f1901 0x32820e1c1c300a6 0x1e2c3bf4ca18b26 0x36c7b34d138e5a)) (q (w 0x30b62838c2c9a97 0x356e497870b1255 0x3576095848f162d 0x249a6b1cd5b0ab6) (w 0x35ee2ad8d678186 0x360e0618d631cae 0x387431c8cb516f1 0x2bfa6e7c5071d26))) (q (q (w 0x68c42183ef143e 0x54c0e7802f0cbe 0xbe37680fd02a2 0x2834017839f12c1) (w 0x15c46af82031db6 0x73421685cf0116 0x32d411d8545038e 0x2de41cd86430e0e)) (q (w 0x4ac38a8b170c72 0x360c3a08d670ab6 0x197e3328714805f 0x360c0178d5b0ab6) (w 0x19645a3402f8186 0x280c508823908e6 0x1e6a57fc6e90dda 0x35ec389402f805e)))) (q (q (q (w 0x24a2017c02f168f 0x18e458b4d7b8ffa 0x378e704802e9b07 0x3aa41918e3f1c85) (w 0x288c0518845117a 0x21bc4dc85810b0e 0xcd4376848906e6 0x155c72b8d7a8913)) (q (w 0x244c75c8d5b125a 0x174460e486f8186 0x196c11c85070356 0x6ae4b38a1115fe) (w 0x26e60958dcf14e5 0x17ec14382e71ed9 0x357c078887d06ca 0x89c62081f102a2))) (q (q (w 0x27fc44e8489128e 0x1bb44f6890113aa 0x4ac0d589b90dce 0x21bc2b08e570cb6) (w 0x6ac3fe802f1bc6 0x21bc2b0812b1cae 0x184257fc02f1bc6 0x2f86239865517c2)) (q (w 0x2bfc4af896311ae 0x395c09586e90356 0x378c43785611372 0xdc445e41ab805e) (w 0x277c4b388d70c22 0x6ac1cf895f12c6 0x21bc2b08e571372 0x10b20d5cde3005e))))) (q (q (q (q (w 0xc54145897f0636 0x2de41cb89490466 0x1c1c2e3889d0912 0x3a4c54385491402) (w 0xe7c38a8647091e 0x259448289d913e2 0x1c2c09581ab142a 0x21bc2b086e70dda)) (q (w 0x4da0d5c02f1bc6 0x5541ba827300ae 0x1c1c2e98f5516f2 0x3a4c5438549140a) (w 0x1c54323848f0256 0xcd43fe8a131cae 0x6ac4b48b95073e 0x378c43785610dda))) (q (q (w 0x36ec3034137805e 0x395c4df865b0d22 0x25544e1870b1382 0x15843738137138a) (w 0x4de0178de310de 0x6ae5bc8639150d 0x21bc2b081370e25 0x337a017c02f1bc6)) (q (w 0x100c11d41378cb2 0x4de37481368913 0xa4a308c17d0759 0x123a149c43b181e) (w 0x21be38a87fd8cc2 0x359c2ad812b162e 0x24a43488be095ff 0x37d472d8925125a)))) (q (q (q (w 0x356c330855714e6 0x2f8657f80c30dd2 0x174c5bc82a702a9 0x123c54385490e0e) (w 0x3aac09587150e26 0x2bfc5f082a78ac2 0x2f862ad8eaa95ff 0x54c570803d0551)) (q (w 0xba570c0651abe 0x35ec496402f95fe 0x2bfe06189131d72 0x262607cdc30e89) (w 0xe541cb8289024e 0x359a66fcead15be 0x1e245a34d7b9762 0xe6c383899e968f))) (q (q (w 0x156c71e863916f2 0x2bfc2ad87130256 0xbc6bd865d168e 0x267e4b9847a8c73) (w 0x156c389848f1c79 0x22c1014aff9ace 0x156c71e87128407 0xbc31c8afe968f)) (q (w 0x2a8231cc02f1bba 0x3e4a57fcead15be 0x2d1a6b3c7670186 0x359e6b3855b10de) (w 0x35ee0618ddd124d 0x156c5a387fd0e2d 0xbc31c8d671af6 0x18e6051829a805f)))))) (q (q (q (q (q (w 0x1ba43028aeb0a39 0x1cb46fd4aeb8dd6 0x25ec3528c809acf 0x370e1ec875e9af7) (w 0x2c009801510f9 0x378e0f680989b9f 0x15f26fac0131135 0x156c493457d8b96)) (q (w 0x30c3cc8e571bf7 0x38063488e6e9bff 0x4ac58c46078c0e 0x24a430389129c53) (w 0x357a303c0c3125e 0x2de41cd8cb50892 0x1e640958b171d7a 0x198450586070f22))) (q (q (w 0x1e543cc87150c8e 0x37ec0178dff0f22 0x181e061802f0f32 0x37fe50c870b1429) (w 0x1e643c886071ac5 0x37ea017c02f0186 0xbc06187130aae 0x7e40f48098805f)) (q (w 0x120413286208187 0x358e39c8c388c0f 0x53404c82890735 0x1d120a6c1f903d2) (w 0x173404c4dfb97fa 0x1b0639a86c09c5b 0x29b64a68a6d1305 0x188271ac2830735)))) (q (q (q (w 0x12ec4134e3d8d46 0x9ee025827a904f 0x37d2721c307081d 0x25ea6fac00b002a) (w 0x38b43c14e49847e 0x39362478e929c5b 0x394607d810f1a75 0x360e0978d831475)) (q (w 0x387a595c10d1655 0x96c76a4e1f8e5e 0x6c40604e6b870e 0x227437c8bee8183) (w 0x33ea0d8c0eb0e36 0x3f44524cfb8652 0xa241ca4e6d81e2 0x3ab44578099076e))) (q (q (w 0x3ea21dbc16906c6 0x18f2737c6470c7a 0x2b045ab463d8cba 0xdca6abc39f1aae) (w 0x352c52648f391e6 0x39de7b388f29a97 0x3a160e981db0f51 0x1f52749c33319c9)) (q (w 0x3f444b47d587de 0x3a8e13388a49d2b 0x5a752c3290885 0x7140cd4eb584c2) (w 0x28c6264eb793ee 0x3b0e1878f5a8147 0x3c161b183bf072a 0x2fce50f8a2917e5))))) (q (q (q (q (w 0xe5a6e1c7331b85 0x3c261b1864319d2 0x3f0a0d8c58b0361 0x1afe2f586bf0df6) (w 0xe6a674cce916f5 0x378a67cc3f919f2 0x7b40a74de383c6 0x78c04c4f2580ce)) (q (w 0x19407e8f25029e 0x92c12d88989e87 0x3d5607880169e97 0x3d5e3d087ff04f1) (w 0x5a7aac0fd1ea9 0x10b27acc24b04b6 0x260a0dfc1bf0406 0xd1404c42039e52))) (q (q (w 0x3d6e12482a9067a 0x32d63838cb5150d 0x250a7c6c3330f51 0x2bc54246cd8d9a) (w 0x2be095815302a2 0x36ba7c9c3d50705 0x110a326c5e50c9a 0xc8c742843d1d26)) (q (w 0x39dc1ac8e7c9b5f 0x14b273ecdaf1cef 0x1b362888e1f0d9a 0x373270fc3d11301) (w 0x37342334e93823a 0x32627cac12b162e 0x3e661cf82331616 0x3e96424882d1cf9)))) (q (q (q (w 0x3ece079810308cd 0x4ac0578b171b9a 0x3ab469d4fbb86b6 0x3efe0958b169f7b) (w 0x13ba7e1c33519b5 0x16ec3b888cf1092 0x1c1c11d85450e4e 0xe6c1cc864307fa)) (q (w 0x3efc7ca8ebd1abe 0x1c542ad812b1b06 0x3192277c55b1aba 0xcd47834c658022) (w 0x3e563cd8a389b07 0x35727e3c3d912d5 0x1ac0ab4fd19f76 0xe5421681bf0116))) (q (q (w 0x142c234821518ce 0xe1c299852d0082 0x3ab408387591eee 0x3daa0dfc4e306b6) (w 0x9841278ed50a16 0xe7c27744e387a2 0x13be4b089bd1326 0x28ba3accc1b0c61)) (q (w 0x13ba517c6f30dde 0x3e92277c55b1fa2 0x230c3e44c1b873e 0x12127d2c58b1836) (w 0x276c61b44858016 0xfe4321842c986f 0x144029808f0122 0x24635c87e2811f))))))))) (q (q (q (q (q (q (q (q (w 0x38d45798ae108cd 0xa0c0958fbf1476 0x190e1b3801687f3 0x13bc6ae808f07f1) (w 0x48c0a943f98ab6 0xec411244ef81e6 0x9f45c585f71eda 0x18b43778d008763)) (q (w 0x14ba3f1ca3f1506 0x1441258f1108ca 0x41c0a983871ea6 0x9747188ed49abb) (w 0x13c08383870496 0x13bc6ae404f80ca 0x260a027c35b009e 0x29344d8831b1f4e))) (q (q (w 0xfe61fc8a0c89df 0x357676a80410a5d 0x5a718c35d14fd 0x29c6264f1184ce) (w 0x1c6c6b58e369ea7 0x2b3c6528ea29fa3 0xd747bb4ea38716 0xee01d84869faf)) (q (w 0x21da525ca4b0f91 0x30627ecc0f30206 0xd7477b4fdb8a0a 0x1a547948e8e9fc3) (w 0x3fc7f04e8f8cae 0x5ac7a780129fc7 0xfbc4b54f4f86d6 0x3fc1c24fe587da)))) (q (q (q (w 0x283c38d8db69fcf 0x40c6924fe9942a 0x7160e281749a4b 0x38da65ec0db1979) (w 0x1c963b987710e4a 0x388671b8e210edd 0x29fa3f1c6b90fc5 0x135c3574feb86d2)) (q (w 0xefc0e283c49fdb 0x248c163800a838b 0x14242858469077e 0x296c1eb87070dfe) (w 0x123c79c8de49247 0x221c73c4a5b9ce6 0x3ce634886570e86 0xe2a7f7c6851765))) (q (q (w 0x25146b68ca51d6a 0x3fc619e8f709d6b 0x49438a87fd0a8d 0x13a43b941258a1e) (w 0x36c7ed44e989d6 0x3bae0818eea9fb7 0x3fce19786950ead 0x1f143d48e7f11e5)) (q (w 0x12b42cc8dd091e7 0x2a5472d81cb0b9e 0x21be43785071bca 0x39ae1c3825d1cd5) (w 0x290a0e0c1c10b9d 0x20b459a4e7f8f36 0x295c5288afa966b 0x3fde0758c4c9feb))))) (q (q (q (q (w 0x3bac7fccac7002d 0x3cc1c34eeb95a6 0x362c7fb4ffb86c2 0x20b441c843d06ea) (w 0x233c19c83271092 0x3fde3938d2119b6 0x2512479c1d311e5 0x39dc7c64ffd8b16)) (q (w 0x3e36424882d0886 0x3ffe079810310f1 0x2b1c7808fd510f1 0x3fc7694fd595a6) (w 0x1fa63f481649da7 0x21ea800c91f06e5 0x1c8c23047ab8f56 0x40163b990038de2))) (q (q (w 0x1dba7edc3591fb5 0x1ab43b150079c6e 0x17d430e50098b62 0x40363798378a017) (w 0xaaa807ce5b1251 0x209a808c6610506 0xd8c62d8cf302de 0x209e39990090636)) (q (w 0x1f3a679c8c50729 0x3d023e7c85b0d6e 0x1ae47628a0704b2 0xe6413982831412) (w 0x4fc18e8fad023a 0x16747bd4f418882 0x2df403f84b69ef7 0xc6c47f8c811e9e)))) (q (q (q (w 0x1af44e94b7d8e66 0x3a7437983570ede 0x1bc4803437786ee 0x20ac52784611a5a) (w 0x1f1c23c872506ee 0x95c50389610cae 0x12dc11382650032 0x32047a78b7d0cce)) (q (w 0x3d040e781d51ef6 0xd8c457809b00f6 0x23fc47e89d10e82 0x402418d80e50742) (w 0x2ae21bbc9450e66 0x32bc37c8b4b1ec6 0x210c5418a1f1452 0xe841978a1b1082))) (q (q (w 0x21cc2c8446181ca 0x2df401585630f4a 0xd641138b8f1a72 0x32bc5b586f906ae) (w 0x1d0450f8a2917e6 0x5e407288fd13a2 0x1f6c464837688f3 0x402423c8843111e)) (q (w 0xe843a0846112f6 0xdde2a781790e66 0x8e44bd8b11140d 0x28243bc89610466) (w 0x2dac3798227199e 0x210c5418a1f195e 0xe8464d8b431082 0x1eb443d85bc88c3)))))) (q (q (q (q (q (w 0x349c3b8856b08f3 0x75441a8a83075a 0x1c9c1aa882303ba 0xddc4d48dcb1bce) (w 0x249c47e89e908c2 0x1a9c640437787f2 0x8fc3b18a070d42 0x287c5f98b6b0afe)) (q (w 0x3dfc5b5472581ca 0x15fc7c347c7995e 0x19dc33f87d10e12 0x293c6798733077e) (w 0x77467287c71056 0x27a439288430886 0x3941d088fd13a2 0xf040b7897b077e))) (q (q (w 0x8ec39983fd06c6 0x25ec197854f0806 0x1fbc037818282df 0x8f41ac884313a6) (w 0x3e840ca8443045a 0xcbc0b789451936 0x101c07283a112f6 0xd8c1e08159080a)) (q (w 0xff4201823b0e66 0x1e9434287ce82df 0x1bdc1ab83590ec6 0x160c2c480230de6) (w 0x60c6578b6b0afe 0x3943f78a1f17e6 0x1f6c5ec813e8307 0x23f44e889e90306)))) (q (q (q (w 0x326c2a780e50742 0xacc0b78827128a 0x1ccc1e083bf02b2 0xff4201823b06c6) (w 0x5be1fc892706ee 0x60e69c85690b21 0x286a1bbce4b12c1 0x372c2018a23108a)) (q (w 0x50c77d45838742 0x1f74331809b1e62 0x25844228a0713a6 0x8fc11e835306b2) (w 0x101c2028227045a 0x65467d844307fa 0x251464d84611f42 0xcbc2c1823b07b6))) (q (q (w 0x50e07283a112f6 0xfbc4d4840308c1 0x58a0a1c14307b2 0x5ba0cac5030a0a) (w 0x27f41fc89270286 0x28244ae8b6a8287 0x281c35c8a1f148a 0x3aa46be88251086)) (q (w 0x23f44e889e90742 0x281c4d08a0882df 0x258438d8b9f1c26 0x249c3cd8a0b02de) (w 0x249a0b7c14307f2 0x38fc732446187f2 0x77445e87c91ad6 0xe845b58b0d1446))))) (q (q (q (q (w 0x35322c1c71b01ca 0x287c5a083750b02 0x160445e87c88b13 0x35c47198aad1446) (w 0x1a5c34485891086 0x38ca2c8c0e50742 0x230c424882d1ae2 0x8a411b859116a6)) (q (w 0x25847d6867f8b06 0x23f44e889e90742 0x1ae47638b528e4b 0xe54504869104e6) (w 0x1c945cf8e13140e 0x11843cd8a0b06c6 0x5bc1fe8407080a 0x1604710416f8286))) (q (q (w 0x22f457c8d271ad6 0x274447e8a0b1506 0x7544118a2313d2 0x249c68f8dcb03ba) (w 0x5bc11d87270806 0x292a0a1c14307f2 0x251464d816f8b16 0x50e0a189fc8e4b)) (q (w 0x18b23e7c7331649 0x1a5c71b47d18606 0x50e0a189bc904f 0x31410a803d1135) (w 0xe541ea8f770706 0x100c11d835b1502 0x37e451d487387fa 0x50c4c9495d818a)))) (q (q (q (w 0x1d84399811a9343 0x2ae600d87ae8237 0x21da588ca2917ed 0x253c18d80f70212) (w 0x85c69d4b259262 0x2d2e559808f007a 0x3bb45becd3f018e 0xc547684bd9877e)) (q (w 0x2c3c75a4bf3819e 0x33ce69b8bf6961f 0xd6c5698d6d0709 0xfb4587897a9a5b) (w 0x81c3224b0f928a 0x14fc53787631412 0x38c432b8695031e 0x81e1f68733078a))) (q (q (w 0x15fc046872f1f11 0x1d045c081cf019a 0x1d3c3aa86828a7f 0x15340668713011a) (w 0x210c514853f040a 0x10b464c808b0632 0x25841948741040e 0xe54503811d01a2)) (q (w 0x86c129839918ce 0x2acc6b68217042a 0x25141f6835b1a7e 0x268423083f9161e) (w 0x30e45a583be811b 0x8ec1ad8d3f0e66 0x3361f683fd0806 0x81e5698eff194d))))))) (q (q (q (q (q (q (w 0x81c4b083a50119 0x11844a283ed019a 0x195c67a408d9342 0x3141cc82731f5a) (w 0x34fc6a1803d0226 0x25844bd83eb1606 0x1f745cc40cd86b6 0x3341948439108a)) (q (w 0x258406f81d902f2 0x1ccc1ea8bd8819b 0xff4201823b06b6 0x3bd434a8a068a7f) (w 0xf5456a8ab304ba 0x336c21c823b1086 0x1de44bd8a09065e 0xb52341c1791c2e))) (q (q (w 0x281c1e286950566 0xe0c7ac825d018e 0xf16399835d1fae 0x3360ec86830199) (w 0x339c11d83d50789 0x21044218a831032 0x25ec504832f087e 0xd6c4b08e2f0ef2)) (q (w 0x76429f80cd074a 0x11844d0808d02f2 0x424452408d87f2 0x143c0978544819b) (w 0x2acc10a8d44878b 0x3672230c3d31a7e 0x21f2341cde115a6 0x21da3a7c3fd1e1a)))) (q (q (q (w 0xf41278397025e 0xf446f08383070a 0x1243eb475586ba 0xf4413183828faf) (w 0x143c5f98a809343 0x94c7b5812f1476 0xd6c756838704ce 0xf4c68d8382961f)) (q (w 0x93c7b54b4b86ba 0xe0c1c28ca5007a 0x93c4524b8187d2 0xe0c1c28ca5007a) (w 0xf4c7b04bd987d2 0x1bf42f98f0497e7 0x33d61ae8f92994f 0x2b4c066c0cd1295))) (q (q (w 0x346e4a58f1b0716 0xf40628215002d 0x2acc5408d3f072a 0xca42c58d989a6f) (w 0xd741fe8d369a73 0x50c4c984031352 0x35363b3842f0a22 0x251464d871b1a71)) (q (w 0xf441e98a0b12f6 0x100c4d48d4d07aa 0xe9428881431326 0x10bc3b383f9124e) (w 0x36666b68d3e9a73 0x32644218a451345 0x50c65589929347 0x25ec3b3842f0a22))))) (q (q (q (q (w 0x5e40a189931b32 0x249c1d28d390e4a 0x14440468a0b07f2 0x1c6c4d18767085e) (w 0x249c1d2808d1416 0x10bc2888d3907f2 0x50c4c98e270ece 0x36663b3842f0a22)) (q (w 0xfac1f487251415 0x37e60ee87c49bcf 0x210c52286991a31 0xca43928e178876) (w 0x34e46cc8de712f6 0x264c1fc8927074a 0x1d9c21785110286 0x21143ee8da68e4b))) (q (q (w 0xfb44a28c9b0872 0x25ec19487251416 0xe9469c8d991bce 0x249c28881431326) (w 0x1c96217876707f2 0x1c944b08ddf12f5 0x10bc28881431326 0x7646f54d398ece)) (q (w 0xfe438d89271a5a 0x10bc28881431326 0x34e439289610ece 0x389c0464d399a9a) (w 0x50c4c98d391416 0x2363b3842f0a22 0x2e7c6cb8473140d 0xf44505879b0476)))) (q (q (q (w 0x153c4bd885d07d6 0x22f444286229a73 0x1e6c5a98e13173e 0x35363b387410d32) (w 0x326c3bc872719ad 0x14fc1ea83ed0476 0x34e41978d4d1416 0x25844938767085e)) (q (w 0x264c04683f90e4a 0x1d9c21785110286 0x93c062889a811b 0x3f7401e89151502) (w 0x8ec1ae83850706 0x98412788768e4b 0x96c4384cd7929e 0x335e66b82550496))) (q (q (w 0x1c9620183fd0e49 0x34e648c83d11229 0x1c9620187251fbe 0x44a6a6c3d51c3d) (w 0xe54062803d08c2 0x36661ae8a811a7e 0x100c48c83fd1566 0x377e34c8c969b4f)) (q (w 0x1c5472b86471256 0x8ac15f4de78aae 0x155c38a86470d1a 0x24a411a869d05aa) (w 0x20c440883a71bce 0x6240378ce50f8a 0x10142018d9b01a2 0xdb42188433080e)))))) (q (q (q (q (q (w 0x20c62c5892111a2 0x5962b6850502c9 0x207c3f988310119 0x1d1c45e88851186) (w 0x369c1e989110b16 0x100c48c85110e4a 0x11cc28e45058e36 0x144a0b2c18502ca)) (q (w 0x3643d285e9041e 0x33943e287e702ca 0x3de434e806f05aa 0x100c00c82671252) (w 0x24744688407080a 0x230c40f87f31242 0x162c3a388bd10ce 0x226a0b2c2270e36))) (q (q (w 0xff45408165025e 0x974656892882cb 0xe5410a81651226 0xd74218843307fa) (w 0x162c3a388bd110a 0x1c946d383d31222 0x1c6c20189190a22 0x5967ef8505044e)) (q (w 0x83e4a983d31261 0x10ce48c8cf51259 0x8d4282c69514dd 0xff47ee84328a27) (w 0x226a219c1650806 0xf41df80c7042e 0x3f5c1ea87331dda 0x10cc7ee8919125a)))) (q (q (q (w 0x59420183fd06b6 0x10ce618892882cb 0xe54141892b1e0e 0x245c48c8eb906c6) (w 0x100c1fe808d085e 0x25a0b2c1650862 0x2a2c11d456d8d32 0x25aa392c3fd0806)) (q (w 0x592418c9971bbe 0x192477e41658e4a 0x382449647258d72 0xd8c544808d12a7) (w 0x594201823b07fa 0x268434c891482cb 0x19444948c9714df 0x24426d3c3351ce2))) (q (q (w 0x29146c689151702 0x371446489190d32 0x333c32886b91b4e 0x10bc0478165066a) (w 0x1c6c3a0835b0ece 0x366c0688b3e9b4f 0x2ecc69582271c42 0x21244338885087e)) (q (w 0x22dc46188bd1506 0x2d4c27d84f70d7a 0x1a442398add1dfa 0x196c2ab8e571252) (w 0x1c6c6d3892b066a 0x24744688165011a 0xf42344da79242 0x38c467a8fd70196))))) (q (q (q (q (w 0x379e06281129bbf 0x2344898da712a5 0x387e2c087469b4f 0x1a5c3448a4510b2) (w 0x193c6678c971192 0x155c7554e2f8e36 0x248448e8e2e9ccb 0x20bc732892b12a6)) (q (w 0xdb46d3828d074e 0x10ca417c165011a 0x10ce3278c970d22 0x10cc6d3ce651255) (w 0x245c4a9842f1d72 0x325a219c08d105e 0x2684216482f8d22 0x3fc5408933062a))) (q (q (w 0x2bc5bc812b0b8e 0x15fc2c581cf1f82 0x1d9c2178747087e 0x1c6c046856106b6) (w 0x232452288cf1092 0x398c371869909ea 0x2342b087150c8e 0x333c46688510d72)) (q (w 0x20cc25349538e36 0x255c4ad83a70b02 0x35ac19a87471c7e 0x18944a98664874f) (w 0x20ce04685610e2a 0x117e22f84630c55 0x232452283a71065 0x594219836d199e)))) (q (q (q (w 0x16ec62e43a78e36 0x15845418c230c57 0x1244249851a9067 0x34413985010c62) (w 0x1b8c0578b79150e 0x233451487f710a2 0x2342b08ccf1192 0x18aa248c3350d72)) (q (w 0x254e046862b8ac2 0x1dcc46687f7164d 0x123c24886ef12a6 0x5941d389670d72) (w 0x191c279862506b6 0x23421985610e2a 0xe9e219808d054e 0x25f4248c2551da5))) (q (q (w 0x156462e4b27928e 0x40c07984689c5f 0x2a1c0478af31cc7 0xd6c2ac812b015e) (w 0x39c45798fb29ce3 0xd6c2ac812b015e 0x2acc45c8d9a9ce3 0x1a446dd8fa29173)) (q (w 0xa1c7314dbb88e6 0x3a765bc80af0356 0x158404787150cca 0xd6c0468767085e) (w 0x2c7e58f8a649d6b 0x3fc2dd89491846 0x395c24780af18ba 0x1c6c1ad808d0ac2)))))))) (q (q (q (q (q (q (w 0x2852768ceb51d8f 0x1c5404784f31d3a 0x3a761ad842f0ac2 0x3b46768808d0ece) (w 0x3bb621787671ce1 0x3b4277ac5611cb5 0x2343b3842f1ce2 0x2bc6e68fd89ce3)) (q (w 0x3b461ad85590256 0x59421983a71ce1 0x3bee2b08e56874f 0x253a786c5610cbd) (w 0xc6c418839f180e 0x46418a8a45085a 0x2de41cb88c91a76 0x143c61181511abe))) (q (q (w 0x16ec2e985c70e0e 0x4ac62e8bb7150e 0x10bc04781650a22 0x191c389848f0ece) (w 0x23421985610e2a 0xe7c4b34119874e 0x13cc08c850f9332 0xe9c04684330ac2)) (q (w 0x20c60788e948233 0x10fc59f81d31c41 0x212443384f709f6 0x230c45e8add1506) (w 0x20c449a8a65116e 0x2624470871b01a2 0x1c4a4c4c473131a 0x5443838c1d0ba6)))) (q (q (q (w 0x4ac6e68989015e 0x3ebc34887570d7a 0x1c6c1cf865b132a 0x158477d84f30a1e) (w 0x277c5f54757811a 0x235c5a988bd06e2 0x143c3ab895112c6 0x2342b08efb09e6)) (q (w 0xe9c21981650232 0x596153808c8233 0x3aaa08cc1190866 0xcbc62a43718ac2) (w 0x1a5470888a0874f 0x22144d74433874e 0x2bec34e850f917a 0x2214349851c8eaf))) (q (q (w 0x37aa349c8bd10ce 0x36412187a51d0a 0x1bd42f4851d01d2 0x36ec43388850c0a) (w 0x11cc532858b117a 0x3c0a06cc6550d22 0x24c411d8a650806 0x1a644a78db31342)) (q (w 0x3a638d835b11ae 0x2594074864f192d 0x34474c4243874a 0x22f46cd8867110a) (w 0x11cc6dd8745044e 0x17a64b188d71f52 0x17a44c4c5571cad 0x1c6c12189df8a9e))))) (q (q (q (q (w 0x3a62121c3a512ce 0x1d1445e8867110a 0x251a5dbc69108e6 0x2e042018ce7163e) (w 0x1a644be8de10476 0x1c6c5db8a0f192e 0x100c7f94b1f8ece 0x2f6411d89810e4e)) (q (w 0x1a1c35c894b17e6 0x191c58f8a151422 0xd6c04785570e2a 0x234121842f1cca) (w 0x34408c854f0ece 0x307632a8dba963f 0x3ba44be864f0ad9 0x315638d8c1d141e))) (q (q (w 0x2604327832f0a09 0x95462a8a151422 0x399458f8d9b044e 0x23408c8243085e) (w 0x46404682431862 0x20be324882e8a0b 0x14160468e090a09 0x2344178c311329)) (q (w 0x231c1d083a512a2 0x399421781190a0a 0xe941d08951011a 0xd32417c5050232) (w 0x10bc282882f1c12 0x2eda08cc119011a 0xd3632a838701a2 0x33e0968167019d)))) (q (q (q (w 0x24b44958d831251 0x197c2b0891302cf 0x29bc6e2450586b6 0x19447e186b91232) (w 0x20be496892b066a 0x1c5432383290ad9 0x20ca537c08d0ac2 0x23453288b71fbe)) (q (w 0x268411d48338e36 0x29bc41989331f86 0x29be07f835b0232 0x123c5378fdf1ce1) (w 0x21044a987e294df 0xcd47ee83fd0876 0x9cc2478a6f142a 0x20bc2b087150c8e))) (q (q (w 0x254e046811906b6 0x259c07f88331261 0x141424789531226 0x2de44174833811a) (w 0x244a4a9c35b0232 0x1414419895316f2 0x3362419c35b011a 0x14140464953866a)) (q (w 0x1c6c7ef895294df 0xff40918a80963f 0x46458f8ec71122 0x48c784823a963f) (w 0x2c7c50a88a51f86 0x94c1ad8119105e 0x20cc6cd8a6f04ce 0x1ae41978dc4905f)))))) (q (q (q (q (w 0x25944a780e90c9e 0x29bc131882f12ce 0x2a22417c8331b36 0x3c1c4ca8fb107fa) (w 0x336c11d836302ce 0x20bc08c8767066a 0xc1428a837a9067 0x2d247f4869117fe)) (q (w 0x20cc4cb8a0f177e 0x14566c8882f0232 0x28fc42289b51921 0x8e41bd88231446) (w 0xd8c057836301a2 0x158411c8d570476 0x24b44cc8a151422 0x20bc08c808d0a2a))) (q (q (w 0x12ce25982788a2b 0x28fc5418c91199e 0x2d4c19c8327116e 0x1c6c46b87250462) (w 0x259c4b289631f6e 0x14544a888d912b6 0x188228ac82f0ece 0xfc01e8833994e)) (q (w 0x245408a811707ae 0x4ac1b18397018a 0xff43428699072e 0x46428889531b8a) (w 0x1ae432883350e36 0x8ec28a882f06c6 0x45608c833519b6 0x1cf417880811be9)))) (q (q (q (w 0xa2c78282c10612 0x245418d83d718b6 0xff43428699072a 0x3e9441289111b8a) (w 0x234448e8921122e 0x2ba28ac363066a 0xd8c08a85150ac2 0x194435c8cdb0476)) (q (w 0x20bc08c808d066a 0xe545d58828822b 0x3e6411983fd06f6 0x312411d45158652) (w 0xd9428a897f0636 0x34407e80f11122 0x8cc7b988c2936b 0x30fa537c335180e))) (q (w 0x252432381f1136a 0x265c2b08fa50e2a 0x24ac48289f113b2 0x20bc08c808d022a) (w 0x4ac6328f08822b 0x14544c049b58a22 0x3444da8e6d0636 0x26d61b189990232)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14942159955973048942596),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,123156175143044),(22,127241951433774327643832325),(23,974901),(29,125358017388685),(39,972894629648474265),(49,140199075184697),(52,83572548509828),(53,92368641532036),(57,9866139701226494640779349021149481066978768789510),(59,25942680003083386629978382538154258800297690316804),(60,22838394147670992534588661047346903572227323732101),(65,108312365498509),(66,14942214005766452543494),(70,1008876143438897217),(71,17047224455),(72,4685936921013544984621),(74,4686036005155766804525),(75,4686036004056255488048),(76,95668115996806),(81,193132549993065123368197496838),(87,118759202431124),(96,3501383072076922303766703468608220092350824471),(97,869290396399902854),(102,76169005086741383913373724),(103,7748434239113395339411),(108,11419342024592990282183652222111699473072107266054),(116,3671532124502159184238712210333736),(119,1703885825068828578298268649308164),(138,41875347237419931087545457026053513240),(140,572022029566877753),(141,9445872497403911159852),(143,4605660599075025442605731966523623822646706182),(144,219904339009554),(146,118758598451347),(148,1013428676703019161),(155,13134617764367899631652),(161,76775054641742657115570229),(165,53198971810228306418278551),(166,69823472838972017277608070),(176,141302546022500),(178,6235688617483724038209),(179,5111736741453631665302231190937624),(183,314474552046588807581108797469),(185,66801232054392092378579076),(193,57828314142946322554349905513990545428),(202,10404346509172259651611),(213,8597223188623923757209),(216,38388006855146403896139805),(219,693273020692386448246155976724),(221,797232802361991302),(223,5152358504695218541333062987612313),(224,1144037465621479585),(225,106115422822557),(226,619035913036677177452637946002),(227,139653010940059),(240,193137990638882247014594248710),(245,1013405584475758726),(251,1035930730243580061),(256,1008911880453062808),(257,107603769666379853054386229),(259,1008909682772091037),(263,6973684503757633945628),(265,124825206662251983023669283),(272,842266049990860924),(277,13134568226422339739683),(285,1523770),(289,5111724347847991383533034777550873),(290,11419197076555677939049360733958707010131013451780),(303,633901773896604307323023433938),(308,1026919682631073957),(312,1126006022332702874),(316,1324083581899038754),(317,30830486299435568262791184),(319,141302278135934),(325,1035923583082487970),(329,53175123865391306912757654808139431944),(339,15100879001),(342,70124781871093701105991844),(343,15436816486),(354,17248559230),(356,1607817506322817060),(357,125906229469332),(359,17114341529),(366,15369314457),(371,1040434329870950557),(380,108203214755541699262816303),(382,89464606297067124970258440),(386,11400650846886532259876),(389,1035953267010281574),(390,131407344877745),(395,9445881521096176926854),(397,102815948365981),(401,11806488200064675471401),(405,90673421170501635002310673),(413,1582186420220897410657437207363590),(420,8449568151996413976710),(421,105564995944616),(422,448188097471375583718899646549),(424,58337681405925716353327257),(439,102761941677043808278585395),(440,127008693887129),(443,8264898005290319257625),(457,12752142471),(467,13577299091390623916077),(472,628942758044547119670925492387),(474,584365431650461100515561529484),(475,8523238030302424293520),(478,855787295844155546),(481,14794640053176776130566),(482,14899937427),(508,1144037463540572278),(519,311984466277949301900057903110),(522,869299743993495686),(527,9445881521098727104687),(528,1148524020670529670),(537,33249297426095926552305709),(539,1441187618644819985),(554,77380661164111403284799648),(557,3286111874179291240596150509764612),(559,13208400242012188368963),(560,842272647329062936),(562,887298196832829572),(563,109412279795844),(564,950348591616016516),(565,1022406185653944452),(568,262473817026211139639362863110),(571,119307212849176),(572,28715308981086772334297094),(573,1053968221517553861),(577,1603346895064113193),(578,1053962173800874181),(579,125358017388676),(580,102263104741439),(582,459406197741830160),(583,1884359),(584,815246651652546713),(592,1017936126030790834),(595,15053020595190753755202),(596,128453054356547607387193386),(597,923326993851793540),(600,1441187618644762641),(601,21103076621985871698679991323070693382),(602,986377388634980484),(603,1058434982672908420),(605,128657491853447),(607,17248010304),(614,128452353245149422426816524),(625,2832537682726624852710283599872585828775657606),(627,13577290084189959725097),(628,210015244378174),(630,28134776337527969850263133977852919256965829410820),(631,6247611080734191458175028751048724),(632,139101174456489),(633,16980386008),(639,15034097868),(642,5111736741455365789872093231849496),(647,1715930838569099349),(649,38387232159458098061615145),(650,440738088455234318524083413012),(651,37783433323425292645736530),(666,9445881521099197137074),(667,129757741392035),(671,76776124462820892407767103),(682,1139548160517480635),(694,4686036001857164673069),(695,124826092304153396034289690),(697,1153061707172241598),(702,1148538865956905117),(705,11602063158597916142066056915541267563296248242182),(708,4649875532691090536349992809426827608953241604),(711,262471399174598936929398964252),(712,778601280822088509999584936153655040504716594353075699716),(729,9298226489421435977940),(730,633902378470203585729769668789),(732,127007888580761),(734,192420910940190),(735,192422991355934),(736,123709756735686),(743,1144037465621479582),(750,12544240880419607060505),(751,53198971810228305814225028),(755,2048768509300306193827614299308036),(756,564555368006139993120102326312),(760,14647192232167689969698),(767,1053968771944571042),(769,31060344256422155993830572333275958307556545470470),(771,8707894651364685750405),(773,1603350193733672996),(776,777463220340090712152300855325),(785,13135117733754854801493),(788,14294949909),(789,123708346933343),(793,1607820803850928153),(796,732891937394506634678946242577),(798,1144041314314780870),(801,123157316124804),(806,13134644787066249257001),(815,126459139784872),(823,124826092376219787239112746),(827,8744815141316982169778),(828,1126031314254446770),(829,77380661272199443474882711),(831,95044101395234129035805145681265530697341140224647174),(833,56826413419415588728832028),(835,9298208420038216753177),(838,13134563722822712401961),(839,208915598762029),(841,943342954769967045938040569876),(845,14497235079),(863,314473646569898379200141180978),(864,1153061708111863998),(867,314474552636884617939814580269),(868,131407344877742),(869,990910679573217413),(870,5132021623311875980964822426746908),(893,15385134061506068627506),(898,1153060607123480733),(914,572025879065829424),(932,37783433363966485653487664),(935,68915339488589165668106303),(938,855786745685712936),(939,4686036001307274944557),(940,89767096033440752204300326),(953,1720444884026638398),(954,102770058244436240414187545),(956,15503532188),(974,1053962173800874068),(975,105564995911839),(976,14499438098204019703812),(977,1825580282690812405835944039596036),(978,14647012050793696116740),(979,14794766178158820032578),(980,14610172612439680614406),(981,12949911596012417368068),(982,15089787958356128956422),(983,1582216129874555527191914881269764),(984,93394131737694472273362980),(985,3481897),(986,2109581065513184785441608668725268),(987,3547417),(989,128108406833255),(991,3318029),(992,3350797),(993,126033542186047456325828627),(994,14462598659850004201478),(995,8052879209406021841815715455377414),(996,208915733127260),(997,129661795582611912733114394),(998,12544200349672429223941),(999,1153060607593242781),(1000,886400735498763035597200678959),(1001,3481929),(1002,9445872493554614640766),(1003,2877899257575767162896),(1006,3449113),(1007,9372081023559176552617),(1008,3121433),(1009,124826276879687122061869094),(1010,3186971),(1011,3219739),(1012,14610226662232278917138),(1014,2150158270771006118226433197432850),(1015,3416349),(1016,3514653),(1017,3547421),(1019,3481959),(1020,13134568224772870971428),(1021,3252517),(1022,15637995689),(1024,3252519),(1028,208915598884965),(1029,2531625),(1030,8560329705974532554918),(1031,3547433),(1032,3219755),(1036,3416365),(1038,3481901),(1039,3547437),(1040,869292046472691846),(1042,314474553264276580078841143337),(1043,2576175538225296778784306335186950),(1046,3547445),(1047,5111736727248384237353927052894232),(1048,6641557535997004259380),(1049,584376916777851891462626934948),(1050,3383611),(1052,3547451),(1053,103366643851428),(1055,89070240825351),(1060,3547457),(1061,3187039),(1062,8707732492637753811089),(1063,3449161),(1064,3481969),(1065,3514697),(1067,14352044320389790793794),(1068,14499618272979467206722),(1069,14610298737421724516418),(1070,1008910232526880796),(1071,129757876101157),(1072,2535571098588731946571302363709446),(1074,2535519103596072255525511036608534),(1075,3449173),(1077,37782916756040584928665625),(1079,9372085523309976527017),(1080,774708206148550700),(1081,76471236496596944869122072),(1083,756693807639068712),(1084,1144003375592931454),(1086,1026909785281298532),(1087,5071181823651981825033096855437474),(1089,9445602263283052814470),(1090,3449189),(1091,3121509),(1094,124825944802264998271008806),(1096,1035916984536039526),(1099,810737003167514676),(1100,864780198695960640),(1101,729666712316706840),(1102,37783433251347905049411613),(1106,1134996176338190460),(1107,954852191243370580),(1109,1044961021390069893),(1110,4612172439626294001684),(1111,9224214305103387164806),(1112,1130529961582698643),(1113,38387896264763852340985897),(1114,1130522268021588116),(1116,76170850044899173242011801),(1117,140753059455189),(1122,128654404575399),(1123,8486367063997740949529),(1131,1026913082406707240),(1135,58337570675921678262050950),(1138,210565000568933),(1139,1900769),(1142,9408708775686597656730),(1143,62870636635070970534658181),(1144,9408708775686597656746),(1145,3434452247611263781821642612525445547888345094),(1146,140200350539946),(1147,7121298999746992775321),(1149,176480140107884),(1167,14647012061241271173124),(1169,534854480056560543610554261638),(1179,7121294495048188510236),(1182,4058747622506614882349),(1184,97018363203539180187713544),(1193,38387896242224961335787561),(1196,140200283291802),(1198,8486317517808797393043),(1206,628949710806950531974747799715),(1209,1126029114828538034),(1211,507612242114560930430376452229),(1220,15504023777),(1221,65893984296366659362726035),(1223,75868766168444007664091299),(1231,75566313316601913243377842),(1232,1031427131153203373),(1233,37783433161279211238170665),(1234,1157531219052994710),(1237,3136239255646212751385),(1239,1603340847884836949),(1242,188589798426383757131449238350250998801378076254543913),(1244,127008090267801),(1251,208915598516253),(1252,7121298999746791547040),(1253,7121285480700699680902),(1255,7010559980262772686906),(1257,67701543152012896275398660),(1259,4624944002790145084021426039685124),(1261,1130524467246309524),(1263,4685793746171306295643285552955417),(1265,415961757322706005379592093700),(1267,127008627163176),(1269,15034163284),(1271,1391648021737144345),(1273,15503892649),(1275,465521675725584822268471689356),(1277,1814569762568576299762529921381720216581942669374287577094),(1293,1441187619047669805),(1294,1013405584475791494),(1295,3416373),(1296,208915598770235),(1297,3449141),(1298,9445872513899808170197),(1299,2150158270771006118228631549427716),(1300,3416405),(1301,3481957),(1302,90673421260580225223573545),(1303,37178453918299658727628836),(1304,106179065807071620372715647736749119029252),(1305,25942680003081725013854013281011702741382419578886),(1306,2629929),(1307,1026915284316102803),(1308,2097305),(1309,1360019),(1310,26598766346968594762637317),(1311,3383655),(1312,17181614233),(1313,2097365),(1314,3416445),(1315,3121473),(1316,2924865),(1317,38388006873149807692021792),(1318,1387141124581662740),(1319,3514709),(1320,3121461),(1321,309521886043754398440942379028),(1322,841869352860943665953132683284),(1323,11363649243757330972717),(1324,11363446580124630491177),(1325,76775276056727937070284948),(1326,7859159751647963676829),(1327,9445602263833077088390),(1328,15237560108916392214578),(1329,8560320698772056490117),(1330,1711436586065502237),(1331,2793781),(1332,9371990951564884222121),(1333,122060287942854),(1334,633902076238838756807358644252),(1335,2576175536108053127850685689569288),(1336,1126024166355148978),(1337,1900757),(1338,619026846056096037842839535750),(1339,137454121820338),(1340,14094316844858177667182),(1341,1441187617638162457),(1342,842268249014116476),(1343,1139534964633067698),(1344,12752167062),(1345,3383679),(1346,97867340628112),(1347,118761350283417),(1348,12752142489),(1349,12752216217),(1350,117110606307475),(1351,3137905),(1352,1324119320187691042),(1353,69218973125743600217522310),(1354,118761551610006),(1355,15571001497),(1356,9482657895311513690246),(1357,117112082825364),(1358,37782916774043986577195040),(1359,17181761765),(1360,7010564481662302945414),(1361,120960574963860),(1362,1148557009039663285),(1363,76775202215682052584808473),(1364,8302007727800892760212),(1365,1135036313747824796),(1366,2150158270771006118235229424582662),(1367,1004422574141300882),(1368,77380587539286137454952612),(1369,12617949348),(1370,4685936901221932990496),(1371,140752992379096),(1372,1582216129874555527191914881294342),(1373,141301472280660),(1374,1157524068602740788),(1375,7859114700806403817619),(1376,2629941),(1377,9445872513899338105005),(1378,2531629),(1379,103366240968851),(1380,1139516820744978580),(1381,14020088513050138288157),(1382,990912329042010260),(1383,125906699329699),(1384,8560320698774942154884),(1385,103366241099939),(1386,3416421),(1387,11946631207),(1388,9445602263832808628358),(1389,37783433354926297895436300),(1390,563017030409257008),(1391,140200551514246),(1392,534847829414918055874192785541),(1393,106115691053190),(1394,9445872497403912102021),(1395,104464947372182),(1396,106114617516182),(1397,294662374184427781890899476500),(1398,11400556267445663858724),(1399,9445872482559498387590),(1400,1153061709118554305),(1401,11342733462),(1402,1607853794636169308),(1403,3121493),(1404,208915598639163),(1405,1711437685778587693),(1406,1040457422232387716),(1407,1148515772857000080),(1408,1153061709319864540),(1409,1139510223473844388),(1410,8523265054648699060358),(1411,140199679221910),(1412,869290396399935622),(1413,1445686270268571668),(1414,19647110842791150504640532),(1415,76776087735971982475698324),(1416,15385138550811373772820),(1417,1062977070912282820),(1418,1148524019462676614),(1419,1144037465151553686),(1420,12953542806),(1421,9445602263833077063814),(1422,1144052858851360960),(1424,869298093987987615),(1425,17114292374),(1426,56523960545025250742829084),(1427,68915450200581002192322588),(1428,13577375652584423555120),(1429,1139529467276206237),(1430,99517413433497),(1431,58337054131054968615149713),(1432,1153061709118447806),(1433,1148557009979449534),(1434,71952923571517774386859628886835503154),(1435,1148557009979408572),(1436,17249050688),(1437,9224227823600461521050),(1438,11069113823728717037580),(1439,12544348970109400285204),(1440,15385147558008480768020),(1441,11806208975238309609497),(1442,88521223381056),(1443,17114382489),(1444,37782769240625443418578985),(1445,9298001285796943077500),(1446,11585127269531094761514),(1447,96718751334931471333040153),(1448,1053962173263855674),(1449,208915733127276),(1450,13134644787066249322537),(1451,1387141124581662756),(1452,140202833756358),(1453,990912329042010308),(1454,8560320691625230835845),(1455,869292596295499910),(1456,106114550227088),(1457,8449599696438547857613),(1458,9445602264932320223377),(1459,995382389537726610),(1460,208915598639181),(1461,11363577186163292930073),(1462,1139534415078654100),(1463,41542959220268933917647492475379703954),(1464,470474041341850409802881228946),(1465,114861087508179586827198500),(1466,1715907196317270064),(1467,107602994903118861514080309),(1468,11946737817),(1469,12148064406),(1470,628949104905095594524336808091),(1471,17614096554156082120614530692296097798),(1472,628949709146612946107414847622),(1473,3514649),(1474,16980598910),(1475,128655344099495),(1476,71334187369106840803901597),(1477,12752068771),(1478,9335097462319832735908),(1479,102761941677051505598177305),(1480,8707903660214080315556),(1481,1139540462862344365),(1482,17248010364),(1483,17181712537),(1484,84627943571740694122012692),(1485,17181769953),(1486,140754535039000),(1487,17181745321),(1488,70730204146705234585125013),(1489,7121240442505805373574),(1490,16980385945),(1491,9335178527112722489501),(1492,17181950078),(1494,1032473428561955796014757871636),(1495,1053962173263904832),(1496,1900697),(1497,1603340847750488100),(1498,1026915276597567525),(1499,37783433336941039330172948),(1500,8412530538214551486492),(1501,139652540383256),(1502,1053966022695624867),(1503,8486529193584326156325),(1504,11806208975238510911513),(1505,2109531549725297279084583215955976),(1506,9335083931726721204393),(1507,3449129),(1508,257511175282179366483094929416),(1509,138001327235236),(1510,16980443329),(1511,127006345150633),(1512,71334187369105191335133341),(1513,1067479020399337635),(1514,959370086871089309),(1515,1612358492500041798),(1516,9297974262550314066044),(1517,1873533183275237408),(1518,9371810779537410039833),(1519,17181712597),(1520,15503532185),(1521,1031448572636504228),(1522,9371995421074818834541),(1523,4612235516962534981680),(1524,89466672481053505231388713),(1525,2097377),(1526,1843393),(1527,37783433282890696774795284),(1528,309521886043754414385807376404),(1529,9298001285797077295228),(1530,11363487112520337137684),(1531,12544339963460102823956),(1532,255045572327589054522597621764),(1533,1139541012483776675),(1534,14056905430107817787428),(1535,37782916828106975730884644),(1536,108312097063049),(1537,869294244891959444),(1538,16980312257),(1539,208915733127213),(1540,217894373831281602579136675848),(1541,254443782487278882599412736104065745586019662980874256),(1542,217897094025047192737782349832),(1543,4612235518062315241520),(1544,89464237146016167670128648),(1545,842272647731773588),(1546,118761551593620),(1547,37782326460230224478380057),(1548,227807566732857310913233305620),(1549,8782597818727640525625098340900870),(1550,563017030409297956),(1551,9445872482560639344809),(1552,869292046204256390),(1553,14093884498194169839678),(1554,1387141124380196884),(1555,959354691829006472),(1556,56826413396899792099238028),(1557,131403183644834),(1558,76473782489601626667851933),(1559,14295400541),(1560,15369773225),(1561,1008909132882002052),(1562,1026913077574344741),(1563,633901773269419509667746979988),(1564,9224227824150619857043),(1565,11401164267690621059134),(1566,104465551450281),(1568,1026915284315185189),(1569,32644797613784468996661273),(1570,6004063713696859037839148072493064),(1571,77380661420840224296542376),(1573,8707908163811694452905),(1574,193132549993065123368197554182),(1575,13134568226422340206677),(1576,71335072812822378862420108),(1577,8412471985915394564120),(1579,89464347826477860678582297),(1580,8670825501388973645981),(1581,1058450378587480221),(1582,122060287819929),(1583,1153061707239112873),(1584,37783433282873102440890388),(1585,140202900865211),(1587,11946737823),(1588,309517654655852325396332036132),(1589,124829560814476053739004005),(1590,38388007008281438832091216),(1591,71032730632416633300484259),(1592,8080529691580627828893),(1593,9224227824150619988131),(1594,777511577077821967731574161436),(1595,484613270235919058516339010521662338015268),(1596,12752142483),(1597,13134568226422339821604),(1598,9445881522747860492493),(1599,14056968457410037825562),(1600,128657894621388),(1601,6936768500367971164203),(1602,779215655408902277),(1603,983017480915924713164960333830),(1604,8634107674520561860821),(1605,115457101795695841451532382),(1606,9445881507354093748384),(1607,114860497212360430954651668),(1608,13208440778806814089254),(1609,12752216214),(1610,1139548708125474840),(1611,38388006945228844958228537),(1612,11806208975238511042601),(1613,1008892082800304153),(1614,1053962173263740972),(1615,38385793115237226436100116),(1616,1053966022762799317),(1617,2150098839976533167854894152990724),(1618,103366241001619),(1620,49187115366896639304656391275802730504),(1621,103366241132707),(1622,1603336998385721380),(1623,11363577186163293044761),(1624,19647332217233583620071465),(1625,881516070392483130608086884372),(1626,118759269539972),(1627,11400340065522666471449),(1628,1053962173263806516),(1629,141304223744064),(1630,12544200349672429494291),(1631,89464347826476211411124232),(1632,76776124651994072762384510),(1633,9445872513898734067869),(1634,1603340298196131876),(1635,9335119980317432512564),(1636,10920724719606218129433),(1637,9297861642866909192213),(1638,32644834448723071541313544),(1639,1720444884832018494),(1640,16979787800),(1641,66497819940297229112336524),(1642,9445746397716004733009),(1643,815242252061605928),(1644,38387896242224961335787568),(1645,4685936901221933056048),(1646,1657456070417514544),(1647,1148544910519115920),(1648,9371999959316109738182),(1649,129757876101284),(1650,119688341966159519812812806),(1651,1720444883556614203),(1652,8486362560952299438230),(1653,8486533703786325909568),(1654,864790644794064940),(1655,9371954915622247874758),(1656,8486317523306758316182),(1657,3791295484243229313005825138832281482633117716),(1658,139100771754148),(1659,14564196416),(1660,855776848537370768),(1661,19647110842789501572743188),(1662,89462576925535985947975705),(1663,1153061709118161007),(1664,1720444884832018526),(1665,119310367735974),(1666,19647221536769141228437524),(1667,140200283259030),(1668,1720497661725851751),(1669,93393356740225405496360968),(1670,21103563432003405450316180622955118598),(1671,8634085144975337824411),(1672,16979918888),(1673,1148557009174143198),(1674,16913211516),(1675,37782326446705131743682585),(1676,14020376775865171681388),(1677,76169263426737805091373084),(1678,448159986293330453932131295257),(1679,38386531012023421849829401),(1680,1720444883556638779),(1681,1053962173263708200),(1682,846776247359053957),(1683,1720444884563222575),(1684,1720444884832141391),(1685,14093884496544901898271),(1686,1008909682772090908),(1687,9335178527112722612397),(1688,11806208973589243617321),(1689,11806208973589243486233),(1690,105793553430140524098207764),(1691,1008910782753579186),(1692,6973684494961540956184),(1693,9224173766658688598148),(1694,202317119479856),(1695,12617949332),(1696,1139514621720789020),(1697,1008905833407086636),(1698,815240603533221912),(1699,76170738909512336157253657),(1700,49186263632001558428172425497808338985),(1701,65969186483454131038848320650711703558),(1702,851283146057941036),(1703,105564659392553),(1704,11363577187812761837593),(1705,108205022599515166275854434),(1706,1441187619047669801),(1707,4685765761137155317796),(1708,1135035763589218428),(1709,1144040759390822424),(1710,8412688192243150135444),(1711,972865490711134341),(1712,980472087565787576298069237766),(1713,9408695264887715373203),(1714,12953542695),(1715,140204713033918),(1716,1031427680907919388),(1717,1711436586065502285),(1718,1008905833206161436),(1719,11806208971939439124497),(1720,1441187617638129681),(1721,67703757013528611200942096),(1722,628911625031406149845175746576),(1723,12544200351321898524740),(1724,49187399129987718439399391146604249096),(1725,9335119977568653639724),(1726,20771236167982662500094916836267859974),(1727,130857454854307),(1728,11031504262140027600902),(1730,386269332112014665571836854288),(1731,792726454156722215),(1732,85837127659277656353087508),(1733,792376530320781444725915140127),(1734,1711436583582261277),(1735,815240603533221972),(1736,126459139391593),(1737,8486317514509389709340),(1738,562999987106652228),(1739,37782178872757490272149529),(1740,524944007570250975805013426200),(1741,12148048020),(1742,56826192017950459277180956),(1743,15436619878),(1744,1008912432087007260),(1745,4612235514761900826665),(1746,140202833838240),(1747,1013402835092291608),(1748,123157449375772),(1749,2535603290470878943056946906439748),(1750,881516070650809633275095195689),(1751,8032626523057476888863786792099846),(1752,99517413490845),(1753,125906229502109),(1754,37783433354930696478933028),(1755,37783433323405499087339561),(1756,4612235518062315241552),(1758,37783433336941040000933929),(1759,954862638415978580),(1760,465521676315952699018717667461),(1761,1153060608666984621),(1762,4686036005156035559472),(1763,9445881521098995515567),(1764,108313908920452),(1765,11363577191111498047513),(1766,15503483030),(1767,1053967671761666148),(1768,8412706208291128754380),(1769,3136239257295480135705),(1770,382841705206095897),(1771,7822266263499068080274),(1772,103366643851412),(1773,15384967400829246414873),(1774,2089185),(1775,9335070417629304078470),(1776,102816485318825),(1777,783714856385847430),(1778,14899912902),(1779,7822122132367738052740),(1780,176480005865580),(1781,4612235493320216125472),(1782,1445715960774066224),(1783,1333101226581327897),(1784,17114833112),(1785,1139548159779446972),(1786,1053962173263577112),(1787,12147916837),(1788,970568567251504534098876243974),(1789,37783433354957087979618340),(1790,1148557008368713906),(1791,1144052859253260407),(1792,196271349407845),(1793,1900633),(1794,84630378541953475510697992),(1795,14295810143),(1796,2072801),(1797,25691739940864296982224921),(1798,1031421083302305958),(1799,139101174407316),(1801,17181761705),(1802,139100369035428),(1803,3833823596839337416446230869180461),(1804,4787228078621724427735860405092492),(1805,311984466277949300250790461446),(1806,7969952822022146015365),(1807,1711436586065551445),(1809,120960776315076),(1810,118761551593565),(1811,12617949221),(1812,12953542809),(1813,125359024021636),(1814,77380661420818231177904262),(1815,123709957914777),(1816,1139534964633067701),(1817,3434420939639462207996009697555111797843869700),(1818,127006345076886),(1819,314470320990737138909272211462),(1820,196271215050844),(1821,118761551609951),(1822,8671001163216125796516),(1823,25502392427),(1824,63140865323836744350787136037151031302),(1825,311994440469385969397242396678),(1826,21103644591356310488466182758950109190),(1827,89464237146016167670128678),(1828,1008900881309409317),(1829,454910295165706265),(1830,15436783769),(1831,8052879203663587305158078852440070),(1832,75565722854139123649912966),(1833,17114529985),(1834,140202028310681),(1835,15504023768),(1836,208915598630941),(1837,15369699497),(1838,17114603673),(1839,76472380379406792505098386),(1840,3121449),(1841,7785341239708695568518),(1842,15503990953),(1843,8302007727800892956829),(1844,8302007727797335916691),(1845,65289853518020815200002196),(1847,9371986437519896281193),(1849,14765695124),(1850,1711436585126035539),(1851,983017480915924713164960407558),(1852,107598382910851808959569961),(1853,881506399096678750455733854244),(1854,435612607512698110753791309850351847579654),(1855,1144052858851336384),(1856,1148541614534836422),(1857,10883930309550351187974),(1858,119686534126683053747314694),(1859,972864940955304072),(1860,972865491113812104),(1861,208915598770227),(1862,114859316620744659197927469),(1863,59156650133610707781687827023289229353),(1864,314474552895314696800511041572),(1865,15503482903),(1867,108203546859985970909691942),(1868,7221379650771543236786418746949652),(1869,208915598762085),(1870,76775091395597775407988801),(1871,7859128224800969089181),(1872,126035128867282862048190484),(1873,76170776091283643266400380),(1874,11806208971939237928992),(1875,138002401026172),(1876,1441187619047645225),(1877,15503917225),(1878,1458311),(1879,109412279836804),(1880,127006345224361),(1881,1026919682362613907),(1882,564555368006266096660461035585),(1883,472949921383446610264605212812),(1884,864783497632882741),(1885,1042438604351365667722918920212),(1886,15637995687),(1887,65288193085858804929790084),(1888,1153061707440677054),(1889,126455314186407),(1890,13208400242012121243686),(1892,1715941283929563174),(1893,1035944471051493460),(1894,1144052859186708649),(1895,9445881521095975379103),(1896,8523409171487049064488),(1897,815246651317002393),(1898,8412688192243149996164),(1899,1612358492500041766),(1900,1603340847884836900),(1901,141302277570624),(1902,544758907139085341769740632196),(1903,1157541660788949056),(1904,105565129834560),(1905,127005539770518),(1906,572025879065829412),(1907,1062279495530088269697377804308),(1908,1026926279700283441),(1909,1008909682772091033),(1910,8301850077620853530689),(1911,68915450169053607925415964),(1912,129207918698628),(1913,37783433264874648796110873),(1914,125909182259353),(1915,842272648067260564),(1916,4381527900319562712592897033412706),(1917,127008962781337),(1918,4686036005155767099440),(1919,846776247090651269),(1920,9371761233896812986494),(1921,1715941283929243707),(1922,9224407969235293659304),(1923,6567612916119666204720),(1924,1035930729908027542),(1925,1008911881727320089),(1926,1035953273721651353),(1927,15369674921),(1928,8449617691592382234770),(1929,71333560125763489614766213),(1930,563017030543646756),(1931,99517747994645),(1932,140199679353001),(1934,534854477731978012912031408226),(1935,7859263334438789087366),(1936,11363649242107862163476),(1937,76775202269751642232078534),(1938,6235706646178032681105),(1939,16980287681),(1940,1603338098971156525),(1941,999917877821161638),(1942,9445872506201146138781),(1943,68614657803417266240544902),(1945,122059079704743),(1946,1153060608600219836),(1947,628942759225260356822481027206),(1948,37783433323425291303297065),(1949,12752216230),(1950,12953542822),(1951,12544240882069076066324),(1953,52594508859882547132285061),(1954,9371792765691542872190),(1955,1031427131153162388),(1956,1144042962843959422),(1957,7084364968756828586048),(1958,169882935984220),(1959,619035913626977496358974627987),(1960,92369782382724),(1961,200569862114963179866100531206),(1962,1008895387510186133),(1963,163421989308510949497330778116),(1964,1008905833676054674),(1965,52292277445516784579969158),(1966,5152276789468475225108085965226110),(1967,1337628469735628836),(1970,567044548187548226914440323212),(1971,119988322805682997972582406),(1972,15101239489),(1973,628949709146599426510627586180),(1974,628941851350168897899961024675),(1975,71333560125763489681875089),(1976,56826413396900891879309452),(1978,309521885896220996392001904685),(1980,37783433323401100503883788),(1982,1058449279075770522),(1984,126458737082518),(1985,14765694997),(1986,71334187369106840803950749),(1989,9445872500152691040382),(1990,4828217514547808703458181253297458381840424966),(1991,7121289991997915218074),(1992,12544200349672429264915),(1994,1144052858851164313),(1995,17248010247),(1996,2398355981899217051668),(1997,1157548810836099116),(1998,1153060609606656188),(1999,140204712763580),(2000,19647110842791150504615961),(2001,13134644787616005259300),(2002,21104029944759379108411043335368843270),(2003,11363446580124294914068),(2004,15302197353),(2005,732914911117618367752728608804),(2006,123156577132593),(2007,810740296265924657),(2010,13614269152277721628763),(2012,1393962645664533123203868924180542559697051654),(2013,9371986444118174113945),(2014,1125997774250328196),(2015,1144037465151553689),(2017,4685936901221933056041),(2018,76772397923236444388106281),(2019,9334903784443023360044),(2020,869294244891959449),(2021,138004749836462),(2022,408551647433814428627658604552),(2023,8523413673437543301283),(2024,63140905975321728558710826870551740422),(2025,14056905430107817402404),(2026,9371792765691542839422),(2027,139100771754132),(2029,3394597273062768812051),(2030,12752167065),(2032,102816485187732),(2033,102816485187737),(2034,1139514620110077996),(2035,846776247694631065),(2037,1139534964633067683),(2038,1067481769849692332),(2039,1603411766250479652),(2040,56826413392396192471875724),(2042,38388006913677255932002349),(2043,1416237530566495640249226634818944651579555846),(2044,8264988121268499980420),(2045,99516809420947),(2046,1008892086827327573),(2047,9371761230047717007486),(2048,983017480915924713164624674820),(2049,6896333739492785165717875596689428),(2050,520007951421187897068667363314843475214356),(2052,9335178513916435472541),(2053,1062978720246833316),(2054,1387176308752285716),(2055,972870438445940760),(2056,127005405552804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2216610 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3aa422184071899 0x2ba58fc3350646 0x336c11d8363136a 0x28542b083350ca2) (w 0x4640468115125a 0x34247174115905e 0x1c6c2c58b411192 0xd542018ff6936b)) (q (w 0x26d607589b49757 0x24c40fb812b1e11 0x253c5d5823b136a 0x1c54323848f012a) (w 0x259c4b285610d72 0x244c4a888d912b6 0x464046882f022a 0x20be5238a64822b))) (q (q (w 0x2ee469f49b594f6 0x251c4be83d303ee 0x24cc1e98d68987f 0x30fe1b18c3f1342) (w 0x160c11b82290b21 0x371420284070b23 0x235449f893b104a 0x1c6c4da8335126a)) (q (w 0xc247c28cb89893 0x3c14145873d0582 0x1a141fe839518b6 0xd8c19a8dc512a6) (w 0x25ac1eb81f70e36 0x315632886b9012a 0xe5408e82730f69 0x39441283fd072e)))) (q (q (q (w 0x25461f8c4918aa 0x46438d8f07136a 0xd8c35c8651066a 0x44c0628f089893) (w 0x2acc69f803d049e 0xd8c4c08d4d17b2 0x144e328851297b3 0x28ec7518acf0199)) (q (w 0x1a1c4a58b4b07a6 0x144c5088d150e2a 0x336099851117b2 0x333a5eccdd51295) (w 0x2a0c51483fd200a 0x9cc3ec87db072a 0x3c2408e87b50282 0x5e428a898114fa))) (q (q (w 0x3942a7805f17b2 0xd8c62480cd1332 0x194435c8cdb0476 0x33608a8119066a) (w 0x5ba28ac5e51b79 0xff4363416f83b2 0x854507897f072a 0x34fc6c98253049e)) (q (w 0x301a363c35b1566 0x25fc2018c99148e 0x1b1c1e983e90476 0x1622523c949066a) (w 0x27ea53eca451c7e 0x201c1918ea91ae2 0x8a42c38a7d1086 0x17c4d58c17046e))))) (q (q (q (q (w 0x265c072854f0cb6 0x1c6c19a89b5148e 0x24144f889d9142a 0x33608a8119019a) (w 0x26844a7864f0129 0xe541398ec512c6 0x3484667823b07fa 0x1d1445b8a3f1506)) (q (w 0x1ae438d835b01d2 0x77402d8c0c81d3 0x16c7228cd880b7 0x1ae438d8dc50d12) (w 0x1f8409f405b8c9e 0x101c21a8e410fc3 0x376c23a8a7c93f7 0x153c60b858701ca))) (q (q (w 0x4744fd805a88eb 0x8ec1fe8363072e 0x11d44648d21199e 0x153c60b85870b02) (w 0x1c6c074895101ca 0x255c4ad896712ca 0x46408a80cd11b2 0x3d3c39d801280b7)) (q (w 0x3a62cb85a7019b 0x1ec53a873d0199 0x3a4669819f0102 0x25d42c840cd82d6) (w 0xcd44b5897111ba 0x12c3ac829a81d3 0x34f208ac04d008e 0x19fa2c8cd29151e)))) (q (q (q (w 0x165e19a8405080e 0x1622066c00d0199 0x110c5868843046e 0x19fe015891e8b13) (w 0x20b44338caf167e 0x16043a388c3117a 0x193c6e2475981ca 0x33943ac8e450d12)) (q (w 0x10142c186b90e36 0x48409d49fb880e 0x400e85810f4e 0x29f45a087dd1c7e) (w 0x110c4218845148a 0x160c07289fb03ba 0x340200ec407080a 0x1d2446484f908f2))) (q (q (w 0x12942c386971682 0x39435c871b003a 0x318200ec407080a 0x48607285810eb2) (w 0x20b415d8357195d 0x22dc46185eb0cde 0x20441978e4110b2 0xaee43083390f8a)) (q (w 0x22dc54185bd1a01 0x21ec090886116a6 0x7419c8ce50f5a 0x7638d8405080e) (w 0x160419381d50575 0x311409d41219ad6 0x16442287dd178e 0x24a202cc1dd1ae2)))))) (q (q (q (q (q (w 0x2acc69c82351312 0x230c4078295044e 0xcd44888a650cb6 0xe5413984611fba) (w 0x245a15dc23b06c6 0x2341cb82bb0256 0xff438d805b0232 0xaee201823b06c6)) (q (w 0x1d1c71f85811c89 0x1c6c58f8843148a 0x18e422144619f4a 0x67223cc843100e) (w 0x34448a857f00fe 0x291453e8c070e8e 0x67600c891d0e36 0x67423cc65b08f1))) (q (q (w 0x26409681691136 0xe5c19a84610136 0x8ec1b1839504e6 0x244450e83fd0806) (w 0x10bc047891d1f4a 0x11e4626412d8ece 0x1a5c6b58a9d148a 0x24747d2812d0b0e)) (q (w 0x101c20283350e36 0x8ec1b1839504e6 0x2d22096c3fd0806 0x67622e89d50cae) (w 0x31342c386971539 0x26c0ce8fa508c2 0x4b477d81270132 0xe5c1ca8289050e)))) (q (q (q (w 0xcd43b3842f011e 0xd8c203840507fa 0x1472096c4030476 0x89c37c861f08da) (w 0x20b4433837b06ea 0x11863a388c3117a 0x464046812d0575 0x36641c1412d80b6)) (q (w 0x235215dc363122e 0x201c07e8a4514ca 0x195c030829b02ae 0x240441f809903d6) (w 0x49c0918289050e 0xd8c1cb83951df6 0x12c02288d10ac2 0x100c11d812d008e))) (q (q (w 0x16c08c808d07fa 0x338a022c3350e36 0x4b632e85f31a92 0x1a1434886cf1252) (w 0x2f1c3b78b530d66 0x210c4228a83148a 0xcd438d843b1082 0x251c596897c88f3)) (q (w 0x2ba27ccefb132a 0x1eb4695858901a2 0x2754480871b0232 0x6840408dce8b13) (w 0x22bc1db873d0e76 0xd8c1eb85890136 0x355a1dbc08d03e2 0x23c1db45899a96))))) (q (q (q (q (w 0x2342b08767085e 0x216c27c85890476 0x251c4ea897d094e 0x15fc2c0812d1202) (w 0x1af434286910d9e 0x2d4c3a38e3f0d66 0x1dbc6038a651ad6 0x2a0c50f8a45178e)) (q (w 0x10ec4208843108a 0xcd438d8119011a 0x16c08c804508f2 0x24c448f889c808b) (w 0x55c08180fd12a2 0x6404d806119ca 0xa1c43b809903d6 0xe5409381230512))) (q (q (w 0x8ec1b1808f072e 0x1d9c21783fd0806 0x15844ab88d90e36 0x254477d8eb4876f) (w 0xac4f144f9811a 0x10ec1bd851d064e 0x74c421882d10ce 0xd6446188bd03b6)) (q (w 0x292c5a086f906ae 0x3ac2c5889d14ca 0xce462645898e36 0x10ec21e86bd035e) (w 0x2a0c424876f1846 0x16f638d88b71186 0x16f45a98efb11ad 0x244c1db84f90b12)))) (q (q (q (w 0x464046804511b2 0x196c2c8404580b6 0x1c6c022895b066a 0xa6c0258d0c808b) (w 0x101432b822b00be 0x35c445e8885101e 0x1c6c3a288c31092 0x4243a743b7866a)) (q (w 0xf4c1ca8385050e 0xd8c1fe8995128e 0xede34883b689f3 0x1c6c4da898909f1) (w 0x18941db84030476 0x11402d808d0232 0x9841278eee89f3 0x251c1f48ab31a7e))) (q (q (w 0x4b44ca897d0b13 0x1acc36786850d22 0x2f1c3b78c0716a6 0x210c4228a83148a) (w 0xcd408c843b1082 0x37ba2f5c71b136a 0x13e42f546399ebe 0x181227cc05b008a)) (q (w 0x21f222ec45d08c6 0x2ee46098261019a 0xd744a3897d0636 0x230c4078c56819b) (w 0x674480859688c7 0x25c446e85968bd7 0x235449d8e328b2f 0x262c005845a8d9f))))))) (q (q (q (q (q (q (w 0x1b3c17383d718e2 0x187c26b85970d46 0x89c119823719c6 0x32bc5b5835706b2) (w 0x26d4424882d1ae2 0x101c20283fd0e36 0x17cc32e84030476 0xa4c7578ce085cf)) (q (w 0x302c6c2813918b6 0x7745c187b3108a 0x2c3441588291446 0x89c132825116d6) (w 0x2d4c074868519c6 0x21b44618c071c7e 0xcd43b3836305ce 0x10141fe836d136a))) (q (q (w 0x161c201823b080e 0x3942f984610b02 0xedc2f5871b0cba 0x24045bf40e98c4a) (w 0x8e43428ce3033a 0x2d4c2c08359044e 0x2d046578b6b1ad6 0x1adc4218a1f148a)) (q (w 0x39407488251d52 0x1c6c02d811909f2 0x2dac4c640e9808a 0x1a1430e822704c6) (w 0x301c37085f312ea 0x20b4522885113da 0x232446686470cae 0x13ac6948591119e)))) (q (q (q (w 0x46419a80e909ca 0x3a6022871b00b6 0x304a09cc71b13bd 0x2320cec94f164a) (w 0x12c44f141398272 0x2dac1ab83590482 0x230c424882d195e 0x101446b896316a6)) (q (w 0x11b43ba4293880e 0x219c5b582270c3e 0x197446188bd105a 0x217c2c142e78be6) (w 0xb9c5a98e410d0a 0x17cc23085870b02 0x101420382930cba 0x256c4ab88d90e36))) (q (q (w 0x904719429381ca 0x1af40ea81dd06ae 0x1dbc5a18caf16d6 0x230c5418849105a) (w 0x235c4b18b53116e 0x255c46c871b0232 0x1b4c21d445b92b6 0x288c54188450ede)) (q (w 0x338c1138e4f1046 0x38fc5a9885b0d0a 0x11842c3858105ce 0xa4c22d865d0be6) (w 0x256c09c895101ca 0x11407488d912ae 0x11638d805b0232 0x18943b38e9d1331))))) (q (q (q (q (w 0x3a6046804500b6 0x55c73e80fd1295 0x2f1c0308a1f108a 0x7ac4528099100e) (w 0x284409381231c8e 0xe5c1398289050e 0x8ec1b183951df6 0x277448483fd0806)) (q (w 0x158419a890b13ea 0x55c0f8894a80c3 0xdec02b80d101d6 0x158419a82391822) (w 0x21145e38843143e 0x337431f41399d52 0x3bec508415799c6 0x23408c80610272))) (q (q (w 0x259c02d892d01d2 0x332c3da4061808a 0x4741398b4b0cb6 0x8ec1ae8a81072a) (w 0x266419a83fd0806 0x1f745e38ca881d3 0x4e4422843a8273 0x347209cc54f00be)) (q (w 0x2eb440341eb866a 0x195c2a784731bde 0x266407481ea8527 0x18402289670232) (w 0x3aa45608b6a81d3 0x116e0ea8d6085cf 0x18407489891a8d 0x23402d804512ce)))) (q (q (q (w 0x37c3f08a64808b 0x3824022405b83b2 0x165465c4045811a 0x3a62d487ce80c3) (w 0x46c7ce86a500c1 0x25ac1d487331b86 0x2c7c02e8c1080c3 0xcd4424880f1836)) (q (w 0x1186704808c8237 0x25fa258cfc31291 0x200474744eb9f86 0x12c69e83231b5e) (w 0xc8e1948233052a 0x307227ccfc3141d 0xd361a68583844e 0x24a448a87571b4d))) (q (q (w 0x193c2194597925a 0x2994348850e8867 0x1ae421989810e36 0x284404a897c8867) (w 0x10ce35c864f0866 0x252c4a387571265 0x3bb42cb44338866 0x2024496450f9bc2)) (q (w 0x232452282a70b2f 0x11404687271a42 0x301c6c68b268bd7 0x29142f58a111252) (w 0x17ae0228d211192 0x16f45418d2701b1 0x24744908597116e 0xa3408c892d11a2)))))) (q (q (q (q (q (w 0x100c393804506da 0x366022808d1dda 0x24a42dec371141d 0x11404685eb01b2) (w 0x114046850f0476 0x25477f868281b3 0x10cc0bc8bf307a6 0x10ce6f086b90c92)) (q (w 0x1c6c1a6c54f0699 0x399450a450f86ba 0x10ce219850f0bd7 0x2e2c4a38bb91ded) (w 0x10ec22183fd03b2 0x3ba460388c31092 0xd742198a1112fa 0x346a219c42f1bc2))) (q (q (w 0x26044a5825507d2 0x21445a783a71012 0x23244668849148a 0x1ae46908649119e) (w 0x128a287c23b0e4e 0x153c2398bb7026a 0x10ec21e86d50dae 0x2a0c424884f0ede)) (q (w 0x202445b88c3117a 0x8ec20187270232 0x464046850f0bd6 0x16247744135808a) (w 0x100c0b7842f19b6 0x143e7328a0e82df 0x8ec09a8a1102de 0x11408c808d0866)))) (q (q (q (w 0x82c25940d981b2 0x2a0c648876f0096 0xce419384e5147e 0x3b943928db9116e) (w 0x1ae4348871b16a6 0x5be14681358c92 0x11404682a71255 0x5bc022808d1cca)) (q (w 0x594022420b808a 0xce419388f282cb 0x2124416843b087a 0x82c0b2892c8867) (w 0x5be0b7804482cb 0x247c719845b086d 0x32bc12082310417 0x24144ec899716d6))) (q (q (w 0x101420384379cca 0x1af40d784368967 0x12cc3b78c23087a 0x2a0c424882d1a52) (w 0x2345a988b71186 0x1a4438d80450232 0x10de0b2816f82de 0x180a259c1d51bf1)) (q (w 0x17744d786038df2 0x20b45148ad50a9e 0x28546488895111e 0xd8c1ca82730506) (w 0x2424022811907fa 0x3a6230ec9f513ba 0x28a456a85dd0c06 0x39446788c9105a))))) (q (q (q (q (w 0x3242301c4730a9e 0x229451f8c8504e6 0x400c45783c510c6 0x333c3b987190b76) (w 0x1a1c4a581f70c06 0x24242a78d150e2a 0x39448589f513ba 0x260432486b90c4a)) (q (w 0x187402281190122 0x59421b89990bd6 0x24a20b2c045011a 0x7de022808d054e) (w 0x2754480801d0a1d 0x48421e401d93da 0x21245228b410876 0x1ae466788cf1192))) (q (q (w 0x7428780e50e36 0x27544f6899503ee 0xea40b28a111202 0x3640228119011a) (w 0x245c1b88996803b 0x58c3f287f48243 0x3ac1d681df0ad6 0x484526835501b6)) (q (w 0x10ec21e81af0672 0x2a0c424882d1846 0x1d1445b88c3106a 0x4640468691026a) (w 0x100c3938045051a 0x2eac7558a1482c7 0x27d449689990ac2 0x46404681631212)))) (q (q (q (w 0x34842f54163808a 0x26646a888231506 0x464046816302de 0x2eac2de4163808a) (w 0x5964f689011252 0x1dbc611856b1fa1 0x20d454188bd075a 0x7540ee88231446)) (q (w 0xd540b28d1f1aa2 0x284448089d5132a 0x8ec393840302c6 0x11408c808d003a) (w 0x38c2f3401d81b2 0x195474c860501aa 0x18206cc54f08e6 0x118400e40619f8e))) (q (q (w 0x46612e8ab2803b 0x7433188e70119 0xcd409a401d808a 0x28a022c6b91dfa) (w 0x1bc4679408d808e 0xcbc5ba8c068147 0x77419c844082c7 0x5be1ab820a82cb)) (q (w 0x6be0ec80df027d 0x2620efc1db0885 0xdd20fbc0510262 0x36e06d820b86b2) (w 0xdd21b8c0670551 0x136401d44378de6 0x11861af8e9e8077 0x20c2287c7330aa9)))))))) (q (q (q (q (q (q (q (w 0x1564094455581fe 0x15660288f2e8253 0x4022092c55b0249 0xd9c06745bd87de) (w 0x179e2ad89b8819f 0x3a922f5c00f1eb5 0x147a14603873e 0x1a0e1ad8d368c3b)) (q (w 0x3d72343c39f14b1 0x156c0d546cf8636 0x1b560028ae08357 0x2ae236bc39f1961) (w 0x154c4374749813a 0x1d5e38587e28e9f 0x393a272c4e51ea5 0x1c2c35f47598742))) (q (q (w 0x1dd61b28f6c8d7f 0x2df21d8c3650761 0x22403c47a786b6 0x1eb61cf8e7c80f3) (w 0x2682271c37d09c5 0xe847d047cf86ba 0x1f8e1cf8cfa8fc3 0x2092023c0470e91)) (q (w 0x1c8c35f4749805e 0x144e19685128d7f 0x1e21d8c24d0761 0x98c2714079895a) (w 0x1c8e1cf8f8c89c7 0x1f2a3f2c2c30389 0x34e415d47f58a06 0x8ec4968917012a)))) (q (q (q (w 0xff401785111516 0x74201823b0ed2 0x3ac448942bb8cb6 0x1d9c15d8a8b1ab6) (w 0x74201823b07fa 0x2a2c43989168577 0xff4201823b0576 0x313a15dc01d005e)) (q (w 0x249c4c489290d22 0x196c53288bd110a 0x30745678928904b 0x2acc69f82271a8a) (w 0x2094489483187a6 0x368a412c9110ef2 0x1f7a272c65b09ca 0x139448987df9cca))) (q (q (w 0xeb45a681a9056a 0x301c6f588b7106a 0x20c411d8b81122a 0x23c1ad882502f2) (w 0x24b44688d5b122e 0x1b9c3768767085e 0xaec00e802f0dd2 0x25fc24b8da289cb)) (q (w 0xe0c28c851d07a2 0x2bc433821501a2 0x2de42ad88bd1e12 0x37fc2c58a650256) (w 0xd7414686eb0dce 0x3cc23481aa904b 0x37340a88d5f0e2a 0x10fc0e7812b0ab6))))) (q (q (q (q (w 0x1b9c53288c31092 0x2c72418c42f011e 0x10bc418855b1d3a 0xd7419a88251063) (w 0x2bc73181aa904b 0x4ac2ad8dcd0e2a 0x191c5d841ab9292 0xd747f181ab104a)) (q (w 0x2baa412c42f011e 0x162c5f78be7092e 0x15543488657126a 0x395c057899501a2) (w 0xd8c095855b1b9a 0x1b9c4128999132e 0x155619a802f0dd6 0x10b43cd848f0251))) (q (q (w 0x2de42ad83150e26 0x20c2375c35b1512 0x3bec3cd482586b6 0x156c0574831953e) (w 0x20940d5883f81fe 0x1bac217835b011e 0x36020d5c335085e 0x8ac0d482bd014e)) (q (w 0x22141d68b4d087e 0x1adc35e88351092 0x2f9c45b88c3117a 0x195c4048dbd1dfa) (w 0x238441889950d22 0x6ac4cc8997131a 0x10bc19a85550476 0x1ba437386ed0ece)))) (q (q (q (w 0xaec00e870b005e 0xa9c7ca41ab89ca 0x3b447ca42bb92ca 0x265a15dc2bb0ef2) (w 0x1556017895117c2 0x15541ad883f0575 0x1d9c21784e50356 0x33440d5c01d0e16)) (q (w 0x2c5c7dd848e8577 0x264c5d2812b0ab6 0x6ac15d8ba5005e 0x264a0d5c01d0ece) (w 0x26d452342bb9c12 0x1c2c37387671bfe 0x13960d583a5003a 0xcd406f865b0f69))) (q (q (w 0x1f3c2c44555874a 0x196c04a89331dfa 0x15543b483351296 0xe5c08e839504e6) (w 0x6ac00e835b07fa 0x119c73787b48aab 0xf4c69f80d10212 0x4bc13982870aaa)) (q (w 0xff41cb8395023a 0xcd4146835b0a22 0x13943b381ab074a 0x7ae1d281ea88cf) (w 0x6aa233c1ab08ce 0x7ae11d840303d6 0x3b34507446788ce 0x10bc6ff8965069a)))))) (q (q (q (q (q (w 0x1c2c37381ab0ece 0x1396233835b003a 0x17a454f89890f35 0x13943ef89670a9e) (w 0x6ac3b3842f08ce 0x2652233c01d0dce 0x26644c98989076e 0xe944c6870b132e)) (q (w 0x7401784670356 0x75435e848c876f 0x228c220849f0dba 0x221427d884910a6) (w 0x1814666888b1112 0x26244ca869108e6 0x153c32d805f1326 0x119c4cb89990dd2))) (q (q (w 0xcd400e870b005e 0xede1db81ab074a 0x153c28b858701b1 0x1f7c4a8448d8d22) (w 0x1c2c2338997076e 0x1d9c217801d005e 0x119e7048a08876f 0x377a149c293140d)) (q (w 0x382414985f3159e 0x3f5c11380d108ce 0x10bc04783d519ea 0x6ac00e870b03d6) (w 0x34ea0d5c3b70ece 0x18e20f5c00b002a 0x10bc29f4293846a 0x1de44b044e58ece)))) (q (q (q (w 0x2b4c6c9453f9412 0x340c534455592ca 0x258433082831d56 0x5e41f68d3f0aaa) (w 0x743858e090a7e 0xd6c0d583b70ece 0xe941d089508357 0x1863c980608a7f)) (q (w 0xeda2aac02f0039 0x15540d589931c12 0x134025862e876f 0x40c13383868097) (w 0x155635c8094809b 0x18b437b86110e8d 0x20e452287f704e6 0x232446685f70eea))) (q (q (w 0x339c55a889b119e 0x246408780fb0806 0x245413187cf1b36 0x194435c83350aaa) (w 0xd6c3b3842f02ce 0x1c2c312871b0e82 0x1626328855482cf 0x194c28a8b0f1251)) (q (w 0x2f541e983e9122a 0x24940b38911021a 0xd6c1db8767085e 0x10b20b3c71b0e82) (w 0x1dd41428a890252 0x94c2fb87cf091e 0x3c1c2c489ff12f2 0x40c07988a7066a))))) (q (q (q (q (w 0xfe4312835b020e 0x3ce3b3842f0e16 0x18943a0828d0a09 0x1d9c217870b07f2) (w 0x157c45a412982ce 0x48c69d8465114e 0x98c13383f71e12 0x4a41c2838704a6)) (q (w 0xedc2178ead01e6 0x18943a0828d06b6 0x39a2282c17902ce 0x24cc43889790abe) (w 0x94c13182670b12 0xedc0798129070e 0x1c2c0b383f906b6 0x3ce2828767085e))) (q (q (w 0x57c1138bff0759 0x2ef439d89190eea 0x74c2ec8aad0afe 0x1504384843f039e) (w 0xe54322850707fa 0x226c1438dcd0bf6 0x43408780fb1222 0x2474468835b085e)) (q (w 0x141c6ae41299242 0x21240948167870e 0x13ec45b88c3106a 0x1adc35e84f509ee) (w 0x1a4456e85970d66 0x395c32d89291dfa 0x1d041ad87670aba 0x24ac49383350e36)))) (q (q (q (w 0x4a607983b7124a 0x3e8c24d8ad7052d 0x22f4113880f110a 0x2f9c3a288b91186) (w 0x27fc50083350d22 0x1c6c3a0835b085e 0x14162b087150c8e 0x15842828107015d)) (q (w 0x4a407983b706b6 0x20c454c8a008a0b 0x14141ad8ead172e 0x1d041db8767085e) (w 0x10bc7ca812901e6 0x3ce09487410ece 0x3942094c55d09e5 0x3ec44d45058436))) (q (q (w 0x4a44934515821e 0xedc0798925125a 0x280c54c865e8a83 0xfe45cb8561174a) (w 0x1d9c21786250e16 0x165e1ad8ead051a 0x280c2f4c5e71429 0xedc07985410b2e)) (q (w 0x28042ad8fba8c23 0x18bc2af81be8c5f 0x10bc2cb8611174a 0x3cc14683b70ece) (w 0x1c2c09a40f38a82 0x4d4755892a826b 0x154c72d89290a83 0x4a43a745979226))))))) (q (q (q (q (q (q (w 0x244c2cb892d0c23 0x3cc1db8767124a 0x3bd409a89fe8b2f 0x2f84500870b07f2) (w 0x18be3b3842f12be 0x18bc083855f015d 0xd6c1db859701e6 0x280438583f88c5f)) (q (w 0x257c5018be1174a 0x4a40df46398ece 0x18e42af804f12ce 0xedc3b3842f0c5e) (w 0xe1a027c59701e6 0x1b92079c38509c6 0x2144306829d0936 0x21144238ad5178e))) (q (q (w 0x6fe34a82351086 0x1bfc64a84d70a55 0x6fa271c7610eca 0x1d8a2cbc657066a) (w 0x7423b462f97f6 0x2d4a23bc917005e 0x1a4472386399cc2 0x442373c335073e)) (q (w 0x39cc64486cb18b6 0x29ac2e0812f0ba2 0x123c2aa89150a0e 0x1b9c4948e571256) (w 0xd8c1ca839704e6 0x1c4c1fe84031232 0x249423b87150c8e 0x1b9e48b802f003a)))) (q (q (q (w 0x1b9c23c89531255 0x245c38d839f005e 0x1d9c21787130f36 0x2d4a23cc74108ee) (w 0x36dc34886f717fa 0x1b9e38d839f0cae 0x1b8c72c84fb1c89 0x1a5c60d88a91186)) (q (w 0x1bae19a8dc50d12 0x76c02e8fcd19c5 0x39645a988270d0a 0xe7c60d86eb1186) (w 0x76e32d8407066a 0x165c191880b0f59 0x1c141ec8911122a 0x355c44588a91232))) (q (q (w 0x23444948c530236 0xe7c1468921123a 0x24943c985a109c6 0x37d208dc02f003a) (w 0x183c35386a114e2 0x24641b187330eba 0x46c32e892b1f86 0x1e4c2d0870f0c8e)) (q (w 0xe7c017801d124a 0x11dc23c892d124e 0x1504489411b922e 0x244c80784770236) (w 0x1d3a191c4770236 0xc8c496876709e6 0x249408d891308ee 0x13c48b802f003a))))) (q (q (q (q (w 0xc8e1db89908237 0x8e43734477809e 0x280c153895f08f3 0x1d9c21783f9174a) (w 0x1e72271c02f003a 0x31c4453830912ee 0xf5c0918ec30516 0xe5462d81f10636)) (q (w 0xd8c4bc8943072e 0x269c04a86eb07fa 0xe7c7e186b912a6 0x1c544af8a010c8e) (w 0x138c4ff8ef51df6 0xfe45d28a030e36 0x279447c8767085e 0xc26017801d139a))) (q (q (w 0x11da271c68516a5 0xc2608d855b0612 0x1c9423bc5e7132d 0x4d409045419f5e) (w 0x11da090c541051a 0x1e4c52044778e16 0x11dc1fc81211332 0x4864ca8767085e)) (q (w 0x1d9c2178f0d07f1 0xc243128121005e 0x4822a0c04f0236 0x179c4b2459788f2) (w 0x46c18485410b2e 0x189432f4597809e 0x283a376c55b0dcf 0xc242cb86ed0bce)))) (q (q (q (w 0xa9c1fc45978236 0xa9e0178767085e 0xc2409085970236 0x17a22cbc04f0236) (w 0x10bc1fc8a410f26 0x165c2a0802f0ece 0x13c08d83090242 0x46c1848121054e)) (q (w 0x18947264121809e 0xa9c77d8996854f 0x10bc3b3847707f2 0x150623d852a88ef) (w 0x165e37f873b0e7a 0x10bc1fc8efb1c99 0x46c23b802f0ece 0x13e0908309009e))) (q (q (w 0x119208dc47f0955 0x211475441218082 0x19a442d8e771446 0x1d1c72c876f098e) (w 0x306c46188cf16a6 0x77a184c71b005e 0x18e46f743338666 0x27fc4af84778d22)) (q (w 0x1fe22f4c01d1406 0x27fc4af86910c66 0x17a437483b71406 0x18ce6f48a7a8bd3) (w 0x1a444bc8dbf1286 0x27fc4af871b046a 0x17a41db89911406 0x11450045e9809e)))))) (q (q (q (q (q (w 0x280c3b3842f0fbe 0x744ff8655003a 0x18e634e8e90808b 0x2802022c0450bd1) (w 0x11438583b70fbe 0x1162f48767085e 0xbc00e847913fd 0x10bc73281428bd3)) (q (w 0x4d4500802f0ece 0x280c4ff85e912be 0x116022802f003a 0x1894146855d0cbd) (w 0x154c2838f228bd3 0x123c3b385e90cd3 0x29ea2f4c0450c4a 0x10ea376c69111f6))) (q (q (w 0x24cc42483d10912 0x89c11a88c31566 0x1a4419a847716a6 0x1d9c2178e7f1cce) (w 0x141c2a9804f074a 0x11dc0274489808a 0x372418d896c88ef 0x1b2c07c8465090e)) (q (w 0x1a6c2d18aa91c46 0x25ac4c987058a0e 0x24d44cb8477046a 0x1d9c2a986ed0912) (w 0x11de02785e9008a 0x308a111c2230ee9 0x22141fe86050dd2 0x22dc45e8b8b1506)))) (q (q (q (w 0x388c5a9889108da 0x39ac2e88691021e 0x290c323812f0b76 0x1c5454a8de506b6) (w 0x154c4b2848f132e 0x174436544898a0e 0xa1c75e88771bca 0x141c5408395025e)) (q (w 0x290c2a9871506b6 0x2acc1e887748bd3 0x21dc66b85fb050e 0x253c079810f01f6) (w 0xd6c2a985070d36 0x37ac0ec89308ddb 0x17a41fe86ed1cce 0x10bc2448e6512a2))) (q (q (w 0x141c2a9871b0ece 0x1d9c21781351cfe 0x11de23b8045009e 0x14ac36580f908c9) (w 0x17a62d18aa90913 0x17a2376c6cb1db9 0x15544be47698636 0x34470283988f37)) (q (w 0x89c14d8d9b04e6 0x21145e487dd178e 0x251c0ec8a7b066a 0x39fc38a8e670c8e) (w 0x141c2a9842f06b6 0x13c3b3805f074a 0x22c60047ad808a 0x9f42f58de1085a))))) (q (q (q (q (w 0x388c376879b1716 0x2a546f281310ba2 0x3aac32387fd141e 0x258c73f8a731486) (w 0x240c2a985070f5a 0x1d9c2178477132a 0x11de022804f0266 0x3daa3cdc3291791)) (q (w 0x43c07d813b1d26 0x366c3ee8d4d01a2 0x89c11a88451566 0xd6c4858bc914f6) (w 0x197c19a83a503b2 0x191c508828d00be 0x88c177465f8e2a 0xe9c18e89811a9a))) (q (q (w 0x23344248851087e 0x121c3b984d7119e 0x9f471183fd0076 0x1744569824b1716) (w 0x379445286b90b76 0x1ff408780fb142a 0x197c4b38e6b1d56 0x399c323894b03b2)) (q (w 0xd6c73f87151486 0x141c5088767085e 0x13c23b89990aa6 0x2c2c21e4223808a) (w 0x92e1d081d901ba 0xe9e07c810b002d 0x1d6223bc9230ed1 0xa7422d8807143e)))) (q (q (q (w 0x31a2243c3a11792 0x1a4432a8b531fa6 0xce427d8adc8cbf 0x241475588d88ed3) (w 0x34a422e87691c66 0x22f4541882d110a 0x19545a988b71186 0xe840178691026a)) (q (w 0x4d620284070e36 0x3a6c72c83590489 0x287c522837516a6 0x76406e843d1086) (w 0x8c4120823f0742 0x25845e78a0888bb 0x8c412081348ed3 0x13c1d085530cbe))) (q (q (w 0x1a445a9413588f2 0x24c4274845c8ee7 0x23644ab8c410e0a 0x16ec6f2848f1d56) (w 0x13c3b388e50ee2 0x11e42a9871b005e 0x197c0228223026a 0x4d6111804f0742)) (q (w 0x4d433489e7091d 0x154c111876708f2 0xcd42434135808a 0x27b44ea89010cb6) (w 0x216a22ec40500be 0xf147b385bb1916 0x39cc36581110176 0x1d1c72c84c70afe))))))))) (q (q (q (q (q (q (q (q (w 0x306c46188cf16a6 0x11745da8477128e 0x4cc1fe84030476 0x1a6c38d802f06da) (w 0x27b44ea89010a0e 0x8ea22ec04f0aa6 0x25f4382831b09f2 0x17a455480d11f32)) (q (w 0x1d9c22e8309128e 0x275448085070d36 0xe842a9813513da 0x281c1118045009e) (w 0x293411d445d826a 0x444232882d0636 0x1b2c4be88cf01a2 0x2543b68e731c46))) (q (q (w 0x1ae409785bb0ba2 0x123c3238a951bca 0x1c5473f8a43141e 0x4d422e89631d56) (w 0x1c6c2a985070d36 0x1140998767085e 0x88c1d0802f06da 0x11dc11d4095809e)) (q (w 0x69209ac3fd0806 0x1ec452845d8216 0x17a450e80990a16 0xc6c1eb84250846) (w 0x108e2d1890b08ee 0x287c56a85a318ed 0x37bc3f088071296 0xe842ae8507066a)))) (q (q (q (w 0x109632c8239009e 0x282a23cc4890a59 0x2545088045084a 0x9cc76b44258446) (w 0xff44118395147e 0x252c06e824b06f6 0x285404889810846 0x15741d083631d56)) (q (w 0x3aac6678a148123 0x208c541824b8aba 0x8ec201872716ae 0x24602783a10122) (w 0x2124416816f06e9 0xe541398ed7112a 0x1de41b180dd142a 0x101c20281351296))) (q (q (w 0x242c02783a107fa 0x157448489dd13ea 0x24411f89810482 0x92c50f8436826b) (w 0x10cc21e88cf1086 0x108c4a581d901ba 0x24244ee89f50742 0x260402781350aba)) (q (w 0x10944b38091047e 0x2541118a11008a 0x59469984ec826b 0x233c424882d19b6) (w 0xe84755824b142a 0x157448489dd13ea 0x4d411d87270806 0x13c04882410462))))) (q (q (q (q (w 0x259c1118a11008a 0x39fa048c095084a 0x1140488767085e 0x14fc121895e808b) (w 0x28d46644091874a 0x1b1a04ac33514f6 0xf4c4c48c3f0b12 0xedc19a89911286)) (q (w 0x3444a041358c02 0x2a046cd8a7b023a 0x89c1db899100be 0x4d609a81d9012a) (w 0x24409a83b712bd 0x280209ac3fd1862 0xedc38d89531312 0x24604883b712be))) (q (q (w 0x1baa09acc31026a 0x279447c81db1d96 0x196c017801d139a 0x694062811a82cb) (w 0x2cc1ce808709c2 0xb04761834f016e 0x2045e88ce31712 0x31c43ce86ab0b4e)) (q (w 0x250c62d831b07ae 0x29bc113897902ca 0x10bc19a865b090e 0x27344f288f90742) (w 0xbc00e895f00be 0x21e20283fd06c6 0x1d647b380d3190d 0x20b46b88ce5016f)))) (q (q (q (w 0x4b208dc3a11092 0x29145e38b530d0a 0x1acc42188451402 0x1d24754865b12a6) (w 0xbc00e871b066a 0x744af80870742 0x21e09a8c31005e 0x8ec2018c310121)) (q (w 0x21e022804f010e 0x21c048c3b713f9 0x4b60178142810f 0x4d64b28555129d) (w 0x1c5472b87cf0c8e 0x25220b2c3a50a7e 0x30fc2c486c707a6 0xa6c5e3884514f6))) (q (q (w 0x13c02f8601066a 0x254c0b1897e82df 0xe541fe81638e36 0x191c09a816f04e6) (w 0xd8c38a8e570f9e 0x5be027855d02ca 0x1c6c34c8e071165 0x2a0c7038d0083b7)) (q (w 0x24d453d88410447 0x265c0ed896b08ee 0x238c2ae871b091e 0x165c2cf8cb883b7) (w 0x254a120c73b0e7a 0x1c6c4cb81db07fa 0x76c2f98a7683b7 0x5bc4a88faf0482)))))) (q (q (q (q (q (w 0x13c2ae816506c6 0x58a0b2c087008a 0x58e1d2840305a6 0x9cc02f83350535) (w 0x21142fb8bc70eea 0x43c07d8bc11ed6 0x36cc13180f30962 0x13c1d2816309d6)) (q (w 0xd6c11d8403010e 0x191c3b3842f011e 0x58e0228e570e2a 0x39641d6815b10c1) (w 0x9cc31686f7192e 0x2d3c21f85f70eea 0x29143fb81d910ee 0x43c07d88491072))) (q (q (w 0x233c46488cd1262 0x333c6d9826301e6 0x259409a870b0d72 0x58c4ad88d912ae) (w 0xd6c0478e570c8e 0x13c3b3842f0e2a 0x100c043871b008a 0x9cc0ab408f8476)) (q (w 0x3eac079c29b044e 0x19742f98bc710a2 0x10ec4cb8845108e 0x3ebc02f8fc30cb6) (w 0x4cc047853f12a2 0x21c2ae8045009e 0x23e0b2823b0806 0x17c32d80f31bdd)))) (q (q (q (w 0x3ce19a85f30cba 0x15740228e5b011d 0x1594680408f810e 0x391446188cf0f92) (w 0x24ec34b86890236 0x35c408a85911b8a 0xbc38d833514f6 0x390208ac6b90742)) (q (w 0x29145a08e590b1a 0x37942dd8d011192 0x24c40ec80dd0886 0x4544ad88d912ae) (w 0x45620383a10e36 0x18b40258e7704f1 0x3741ba86f706ae 0x159442d858f1002))) (q (q (w 0x2d4c3e48e3f0d2e 0x291422f8d291a02 0x210c51f8a83143e 0x1c6c35c81151082) (w 0x10141d0802f0a22 0x339450f8e768097 0x37453d80591086 0x27644828949066a)) (q (w 0xe84025896513e2 0x2592025c3fd091e 0x322202cc64f0cb6 0x45628385c112e6) (w 0x4d62d1811b8b2e 0xd8c2ae804f0096 0x2d0a025c059091e 0x24c446781d91092))))) (q (q (q (q (w 0xe8438d8953199e 0x2414184894882af 0x55c4b289f113b2 0x12c09a81578742) (w 0x123c1b1804f0aba 0x165c2e88ca08097 0x2adc28387090e76 0xd8c02581358be6)) (q (w 0x23c04380450aba 0x23242838b348097 0xe8438d8d21119e 0x34c3d1416386aa) (w 0x308c52681b50ad6 0x20d45418a1f075a 0x21044218229046e 0x27644828ea91aae))) (q (q (w 0x55c0bc816312ca 0x100c1d0802f0e36 0x338a0abc55d06aa 0x210c1138a4509c6) (w 0x58e2018ea91aae 0xe840ec80dd193d 0x35fc61d8a4c82cb 0x141c73985e901a2)) (q (w 0x58c46d89310b46 0x100c017855d0e36 0x5941d081570cba 0x114027804b0476) (w 0x157472d808f010e 0x2da025c087008a 0x1cf423d408f8742 0x21e2a98086816f)))) (q (q (q (w 0x1b2c38485f708c9 0x3142b8873d1c46 0x296c54a8de519de 0x141c34d8363091e) (w 0x141c34d8f3682af 0x1d9c2178b1c82c7 0x5a025c04b010e 0x3ca043c10f01f6)) (q (w 0x21144238bc710a2 0x100c7e1843b142a 0x25ca079c335074a 0x46c2cf8d591d4e) (w 0x123a08dc5070b82 0x8ec1b1811b026a 0x1574022804f01e6 0x259c02583b71406))) (q (q (w 0x280c2ae8e5b0096 0x282c0258045076e 0xf4c52e40458096 0x3ce11a879a8097) (w 0x2fba08dc23f0c71 0x25ca09ac5810a06 0xd7402541658e76 0xe8427282ba8097)) (q (w 0x3a40ec893482df 0x196402f879301e6 0x76e4a889951326 0x257c4a182390129) (w 0x743c980e913fe 0x10bc191802f0286 0x1844c940958ece 0x344643406183b6))))))) (q (q (q (q (q (q (w 0x201c366845b143e 0x37bc1b180f31292 0x24ec49f805f0a26 0x1f84498894711aa) (w 0x154c61a8fa9065e 0x17f47f640e98a0e 0x11e43b18e231fd6 0x3a42d780f387b6)) (q (w 0x141c34d873305a6 0x8e450340e98aa6 0x76e02f8c9b1792 0x76a120c79304bd) (w 0x15620edcfa9066a 0xe741e2813116ce 0xf04247863b038e 0x19a41ec8c7314fe))) (q (q (w 0x141c120894f06c6 0x9040ed87330aa6 0x71e39985530a0e 0x1ccc2d78c2d01e5) (w 0x71a079c5070d36 0x1d9c079806101d2 0x10141fe80950aa6 0x50a030c4e502de)) (q (w 0x10bc191802f1c12 0x8fc3f040958ece 0x9043a740e9865e 0x139404a85530a0e) (w 0x186399876700c2 0x183c61b8a711741 0x289438786a70d42 0x50e3c9855d0b42)))) (q (q (q (w 0x123c0ab85a10229 0x1ccc1b18a7f0be6 0x139404a85070aa6 0x1d9c201823b00c2) (w 0x2d5a030c045009e 0x8e432c8d0b0472 0x1cbc3988540812b 0x382402241158dfe)) (q (w 0x33d42828d5c82af 0x154c2838e310d36 0x5be399835d0122 0x3cc1d281db1325) (w 0x3ce0b780910aa6 0x281c0df8e1512f5 0x326c2208bc3044e 0x2cac1d2833500be))) (q (q (w 0x5be32d80910aa6 0x17c4c98095140d 0x8ec0b78335074a 0x184022815701e6) (w 0x34440224061809e 0x3824048406180c2 0x395c2474091808a 0x154c079c163012b)) (q (w 0x11404887671c12 0x2b4c453406180c2 0x55e1f68eff194a 0x2420b7c6610e1d) (w 0x1143b380610c22 0xf4c1e88932808b 0x246522880880c3 0x25720dfcac10c05))))) (q (q (q (q (w 0x17dc72841c78022 0x90e41c83aa83b7 0x92e39983d50ec5 0x35da12fc1cf0885) (w 0x8b41b942bb8b02 0x4a116c7a5123e 0x19fc5b543098e62 0xd3e38f8e1e8647)) (q (w 0x2cc21cec58716d1 0x335c0ce43c58e72 0x18449889691ac6 0x100e3c783c4833b) (w 0x243447e8f970789 0x367477f8932878b 0x10160308de115a6 0x101e38f85810fe9))) (q (q (w 0x281a211c78f1661 0x2dca066c061019a 0x98c06686570d22 0x3360308ab3044e) (w 0x3344c1840312f5 0x110c4218ad5148a 0x114202819d066a 0x10140ce40cd87fa)) (q (w 0xff402280cd074a 0x16c3788864819b 0x6c265807680b7 0x1fcc0a28189014a) (w 0x1d345fb886d0f6e 0x1242c580df14ca 0x131403b419d80b6 0x62428f80a50036)))) (q (q (q (w 0x1edc3f98867028a 0x37c0ce88c3117a 0x6e02d80490b16 0x28a45228bf714c9) (w 0x37c00d84431086 0x3e6c598401b8b16 0x2cec4c1804992f6 0x61453281590e32)) (q (w 0x1de2c587ef148a 0x6e066854f0035 0x1de06f804500ed 0x210c00d82fb0885) (w 0x6e1fe80cd00ee 0x1d544c18063129d 0x114099801b074a 0x3f844a6401b87fa))) (q (q (w 0xcbc00d40778e72 0x25342118944814b 0x37743d340cd87a6 0xf04217819d8d06) (w 0xd741fe80cd077e 0x274421189e0880b 0x1c640228404884b 0x210c52286990e8a)) (q (w 0x101600d80a50886 0x6c05286991539 0x12aa052c4050b16 0x3d2407b8b8b0212) (w 0x1dc4b4890f129a 0x1de39c873b0e7a 0xc1c37084990db9 0x83c031894c880b)))))) (q (q (q (q (q (w 0x2aca107c3a907a6 0x87446284b7007a 0xefc6ec8395018e 0xe4c03b820f0782) (w 0x101428f407786ba 0x214445e886701be 0x380c2c5874d117e 0x103c18386dd0c8e)) (q (w 0x6140c481b300de 0x230c45f87f310a2 0xff41e286990e9a 0x10c42c580df0752) (w 0xb4c05283a500ee 0x4cc02283fd0036 0x25341e98f448037 0x19ba03bc73912d2))) (q (q (w 0x215c123871d0bde 0x212c2df840701b2 0x1d43de87b90ff6 0xb5437080230982) (w 0x219c442885105ae 0x22f445f88c1103e 0xc1c34c88b71186 0x8c03a40a585fe)) (q (w 0xe22011c2d705aa 0x38c5138213044e 0x146a06ac0d101aa 0x228420280d50a9e) (w 0x205c40d881910ce 0x1bbc37887b90046 0xe743a288570de6 0x564052834f0d1e)))) (q (q (q (w 0x103c1e0830305fe 0xdb41e280cd084a 0x1dc34c835d0752 0x7540ec804507fa) (w 0x1de00d843503ba 0x230c40f8e2705a9 0x228432d86dc814b 0x129c3e080231032)) (q (w 0x2941a7868f073a 0xff406684250d32 0x21e2052c2ff060e 0x2acc1c2803d042a) (w 0x25341ca83d3194a 0x103a066c35d0e72 0x3341d483c5014a 0x764022807707fa))) (q (q (w 0x6c21a81dd03aa 0x31c084887880ef 0x169c04086cf0342 0x260c4a68f490636) (w 0x1ce439d873d141a 0x6741e040a580c2 0x2941ae8061077e 0xff4022842f00ee)) (q (w 0x6e00d81d9039e 0x18608483931a75 0x366a03bc57b155d 0x100c4fc40a58226) (w 0xff400d89e9008a 0x1e0c29d87128037 0x96c6cd40cd9502 0xe4c5c58d3b00c2))))) (q (q (q (q (w 0x2a04097896106b6 0x1841fb8dd680c3 0x14442178133025e 0x1862118a810e82) (w 0x13fc26984af1c31 0x3c640fb834511de 0xdc4b080d58012 0x366c1f481130402)) (q (w 0x4cc0978cd71566 0x2a041ad8511085e 0xde211806105a6 0x1a643a2865b08c5) (w 0xe94390833512f6 0x26d442e868280c3 0x1c84030c06105a6 0xdc1ad839504e6))) (q (q (w 0x6c11d83fd0846 0x198c1a68a12806f 0x1d1206cc04512d2 0x2e044c1869908c6) (w 0xe944da8335129a 0x1d04473864701b2 0x1c8406cc045121e 0xd6c1ca82730476)) (q (w 0xff401b8045141a 0x39046b740378036 0x67671f839d155a 0x35b2100c67b0e25) (w 0x3d642a68d9b00b6 0x123c10087770a86 0x1bfc099812f00c6 0x47478c8b8b179e)))) (q (q (q (w 0xff46ee8701072e 0x1844b0405b806e 0x16c6ee839504e6 0xdc38c870107fa) (w 0x36202dc01b0476 0x114506839504e6 0xdc380871900b6 0x210a00dc3fd0036)) (q (w 0xde51e844314fa 0x161c07281dd0672 0x39401b405b982e 0x108a01bcc170b0e) (w 0x18d4247406187fa 0x17145cd8b590f0a 0xff403086ff0f1e 0x366031853e80c3))) (q (q (w 0x39020dbc1ad036d 0x22f40ce4201917a 0x6761a783a1108a 0x153c62186f1176d) (w 0x1e3c70942138caa 0x6c0308992848f 0x28b45628b6a85af 0x1da219cc3a10466)) (q (w 0xbfc36483390c4a 0xdc0ea840f05ee 0xff4022832f0d32 0x23f44e889e900b6) (w 0x22aa1c9c3a100c2 0x1da46be8a070cba 0x30e436480170c4a 0x22bc18d83d70116)))))))) (q (q (q (q (w 0xff4257839312f6 0x23f44e888ff13d2 0x162c4a2823b06c6 0xe4e03083a1182e) (w 0x207425982ff0045 0xcbc34c8829006e 0x216402487c70f82 0x199c62d885b094e)) (q (w 0x16c11d83fd008a 0x160447e89d113d2 0x305c2c589450b0e 0x8e03082d70742) (w 0xe5c503853b1cb5 0xce44b08769127a 0x754207830705fe 0x1141978699006e))) (q (q (w 0x27444f4805b07fa 0xf061d0806111fa 0x273c78984d311dd 0x1aac41943c580fa) (w 0xf144b08d7d140e 0x73c0d2803f007a 0x6dc20782fb006e 0x5c00c8a7d0fb6)) (q (w 0x1f418d83d71872 0x17341e0897b115e 0xff402283930f0e 0x8ec1b188ff01ca) (w 0x23f44e889e900b6 0x162c4a285870afe 0x18416b83a1182e 0xdc2be8c80806f)))) (q (q (q (w 0x15fc2c589450046 0xb5c11d83a1182e 0x77470d402380c2 0x1143f1833903aa) (w 0x29f201bc69901ca 0x210c11b8a45073a 0xcd42218b0d00fb 0x8e2a7802285f7)) (q (w 0x288c0cec8bd0339 0xffc2008dcb0673 0x274447e80230727 0x8e03082d713d2) (w 0xce206cc13301b1 0x26a452683ff0802 0x3944f489d111fa 0x8c39c82d70742))) (q (w 0x6dc721402380c2 0x29f444787db0c5a 0x19242f288790032 0x284c50b812f04e6) (w 0x2e2c5e78397072a 0x27e448683fd1cb6 0xd8c072802f13c2 0x18660b85871362))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14942159955973048942596),(5,128657491853445),(9,128657491853459),(10,128657491853475),(11,123156175143044),(13,6678284351369885769753),(14,69826907906113),(17,9408402474278899408921),(22,127241951433774327643832325),(23,974901),(27,170155308090113346795496019128003894386694),(29,15302434957),(34,1040449),(35,23576857594766550171230217),(36,9408965481963862343724),(37,959369537115160733),(38,1031423832416788613),(39,8523358232),(44,15436415081),(45,170155806692620820712484103553629305315334),(48,23203747203161343048789899898555156270669594042384),(49,140199075184697),(52,83572548509828),(53,92368641532036),(57,9866139701226494640779349021149481066978768789510),(59,122606016749714),(60,340316931007193313763440874919893052563589),(62,436943330038117081303349920977067461214214),(65,108312365498509),(66,14942214005766452543494),(67,1008923426667380885),(70,23575750731575332442406921),(71,983017480915965245561606709254),(72,229256563998821),(74,15369699527),(75,4686036004056255488048),(76,95668115996806),(81,462804624541409828247781389015412656799764),(82,64079746899606140114583684),(87,118759202431124),(91,9261319493223376789691),(96,3501383072076922303766703468608220092350824471),(97,869290396399902854),(102,1153061709118161077),(103,945843343459516563),(106,347125236416208155602557136918079840813189),(108,1148516865388519449),(109,1387155418232823827),(116,3726535066005186781209),(119,1703885825068828578298268649308164),(121,1144040214467641557),(138,9335183030712350212309),(140,125906699329705),(141,38388006927212796845662253),(143,4605660599075025442605731966523623822646706182),(144,887299847174111366),(146,11342651539),(148,16980386005),(150,9371954912322101698613),(154,4612235507615612444692),(155,13134617764367899631652),(156,3671373655481195728626050148933657),(161,5132068668962820474532482310701208),(165,53198971810228306418278551),(166,69823472838972017277608070),(171,9335007363935180660820),(176,141302546022500),(177,9371977436918919635142),(178,1058471820607840434),(179,8412688192241204084884),(183,140752992272553),(185,66801232054392092378579076),(193,57828314142946322554349905513990545428),(202,10404346509172259651611),(206,571695147338808712835178306916122754228230),(213,99514325835841),(215,693273021504083733080027897878),(216,38388006855146403896139805),(221,797232802361991302),(223,11400380600668360351776),(224,1144037465621479585),(225,106115422822557),(226,619035913036677177452637946002),(227,1035927431373037715),(237,619039239021644250672329302150),(239,11806208971939439157265),(240,193137990638882247014594248710),(245,75566497784037700388667526),(251,11678179472),(256,69787005302761323715306171338552754182),(257,107603769666379853054386229),(259,1008909682772091037),(261,1387139475112624147),(263,467997858810346698925062553628),(265,309517654618958853191831330836),(272,842266049990860924),(273,15237969980464894525543),(277,13134568226422339739683),(278,8052879203663255250249553943773188),(285,1523770),(288,76473782489606574671831250),(289,15975429841075831193642),(290,11419197076555677939049360733958707010131013451780),(291,140203236532393),(293,1139540462862295221),(303,1441240395807129648),(308,1026919682631073957),(312,1126006022332702874),(316,1324083581899038754),(317,30830486299435568262791184),(319,141302278135934),(325,1035923583082487970),(329,32644723754739582521122841),(339,14295441511),(342,70124781871093701105991844),(343,15436816486),(349,12544348970109601751108),(354,17248559230),(356,1607817506322817060),(357,125906229469332),(359,17114341529),(366,15369314457),(371,210469454010731880315867136025),(380,108203214755541699262816303),(381,170155308090115823279963712717373814505478),(382,89464606297067124970258440),(386,11400650846886532259876),(388,1139548710139166867),(389,1035953267010281574),(390,131407344877745),(395,9445881521096176926854),(397,102815948365981),(401,65969186483455037991467448655197446150),(405,90673421170501635002310673),(409,11806208971938969395217),(413,1582186420220897410657437207363590),(420,8449568151996413976710),(421,105564995944616),(422,54710460941469241165127705),(423,208915598630997),(424,58337681405925716353327257),(439,102761941677043808278585395),(440,6494015113553259995281),(443,8264898005290319257625),(457,20770911632094216709011473896801771526),(462,208915598581837),(467,1008923425392271509),(472,9371977419324921290915),(474,584365431650461100515561529484),(475,8523522113),(478,855787295844155546),(481,14794640053176776130566),(508,1144037463540572278),(519,311984466277949301900057903110),(522,869299743993495686),(527,9445881521098727104687),(528,1148524020670529670),(554,77380661164111403284799648),(557,119686534126683053747281926),(558,66498779238544706290942085),(560,959366238043398301),(562,887298196832829572),(563,16980426854),(564,950348591616016516),(565,1022406185653944452),(568,262473817026211139639362863110),(570,8458074315425119568009462508888070),(572,66498890031626627358892166),(573,1053968221517553861),(577,1603346895064113193),(578,1053962173800874181),(582,3969995450129125533705715962815197705874382854),(583,1884359),(584,815246651652546713),(592,1017936126030790834),(595,15053020595190753755202),(596,128453054356547607387193386),(597,923326993851793540),(601,118477608307068424572575750),(602,986377388634980484),(603,1058434982672908420),(605,128657491853447),(607,17248010304),(614,128452353245149422426816524),(627,13577290084189959725097),(631,6247611080734191458175028751048724),(632,139101174456489),(633,16980386008),(639,15034097868),(647,139104060186811),(649,572013784303247401),(650,7859128216003466666008),(651,37783433323425292645736530),(666,9445881521099197137074),(667,129757741392035),(684,8375812720143709257879),(694,4686036001857164673069),(695,124826092304153396034289690),(697,1153061707172241598),(705,743162666180976725),(711,262471399174598936929398964252),(715,9261296970277639069883),(729,9298226489421435977940),(730,633902378470203585729769668789),(732,127007888580761),(734,1139548158436941981),(736,123709756735686),(743,1144037465621479582),(750,12544240880419607060505),(751,53198971810228305814225028),(755,15503892633),(757,6383334649110935617672),(760,14647192232167689969698),(767,1053968771944571042),(769,11806208970289970487328),(771,8707894651364685750405),(773,1603350193733672996),(782,6420228132309881241733),(785,13135117733754854801493),(788,14294949909),(789,123708346933343),(791,76473782453573927482794147),(793,37783433354935643475779609),(796,38388006927212796845596708),(798,1144041314314780870),(801,123157316124804),(806,13134644787066249257001),(820,1144039664711803078),(827,8744815141316982169778),(828,1126031314254446770),(833,123158054535349),(835,11363487112521276825641),(838,13134563722822712401961),(841,943342954769967045938040569876),(845,14497235079),(863,4685954936512707018802),(864,1153061708111863998),(868,131407344877742),(869,990910679573217413),(871,628940037776913478527738871934),(874,65289041676625739242455173),(875,2398355981899552628777),(883,125358822457447),(886,66498890031626628634001542),(893,15385134061506068627506),(913,589382020818824303714407374620712511971334),(914,572025879065829424),(935,1144053408607150249),(939,15237582619218283315238),(940,983017480915965245561271164934),(953,208915733127269),(954,76775128338643663489106083),(956,15503532188),(974,1053962173800874068),(975,105564995911839),(976,14499438098204019703812),(978,14647012050793696116740),(980,14610172612439680614406),(981,12949911596012417368068),(983,1582216129874555527191914881269764),(984,93394131737694472273362980),(985,3481897),(987,3547417),(989,128108406833255),(991,3318029),(993,126033542186047456325828627),(994,14462598659850004201478),(996,208915733127260),(997,129661795582611912733114394),(998,12544200349672429223941),(999,125906632220845),(1000,886400735498763035597200678959),(1001,3481929),(1002,9445872493554614640766),(1003,2877899257575767162896),(1006,3449113),(1009,2398315445104255696916),(1010,5071142199596459437693659790934162),(1011,3219739),(1012,14610226662232278917138),(1014,2150158270771006118226433197432850),(1016,3514653),(1017,3547421),(1019,3481959),(1020,13134568224772870971428),(1022,15637995689),(1028,208915598884965),(1030,8560329705974532554918),(1031,3547433),(1032,3219755),(1038,3481901),(1039,3547437),(1040,869292046472691846),(1046,3547445),(1047,1445724208050642973),(1050,3383611),(1052,3547451),(1053,103366643851428),(1060,3547457),(1062,8707732492637753811089),(1064,3481969),(1065,3514697),(1068,14499618272979467206722),(1069,14610298737421724516418),(1070,1008910232526880796),(1075,3449173),(1077,37782916756040584928665625),(1080,774708206148550700),(1084,1144003375592931454),(1087,5071181823651981825033096855437474),(1089,9445602263283052814470),(1090,3449189),(1091,3121509),(1094,124825944802264998271008806),(1099,810737003167514676),(1100,864780198695960640),(1101,729666712316706840),(1102,37783433251347905049411613),(1106,1134996176338190460),(1107,954852191243370580),(1110,4612172439626294001684),(1111,9224214305103387164806),(1112,1130529961582698643),(1113,38387896264763852340985897),(1117,140753059455189),(1123,8486367063997740949529),(1135,58337570675921678262050950),(1142,9408708775686597656730),(1143,62870636635070970534658181),(1144,9408708775686597656746),(1146,140200350539946),(1147,7121298999746992775321),(1167,14647012061241271173124),(1169,534854480056560543610554261638),(1179,7121294495048188510236),(1196,140200283291802),(1209,1126029114828538034),(1211,507612242114560930430376452229),(1220,15504023777),(1221,65893984296366659362726035),(1223,75868766168444007664091299),(1231,75566313316601913243377842),(1233,37783433161279211238170665),(1234,1157531219052994710),(1237,3136239255646212751385),(1239,1603340847884836949),(1251,208915598516253),(1252,7121298999746791547040),(1253,7121285480700699680902),(1257,67701543152012896275398660),(1259,4624944002790145084021426039685124),(1261,1130524467246309524),(1269,15034163284),(1271,1391648021737144345),(1273,15503892649),(1275,465521675725584822268471689356),(1293,1441187619047669805),(1294,1013405584475791494),(1295,3416373),(1296,208915598770235),(1297,3449141),(1298,9445872513899808170197),(1299,2150158270771006118228631549427716),(1300,3416405),(1301,3481957),(1302,90673421260580225223573545),(1303,37178453918299658727628836),(1304,106179065807071620372715647736749119029252),(1305,25942680003081725013854013281011702741382419578886),(1307,1026915284316102803),(1308,2097305),(1309,1360019),(1311,3383655),(1312,17181614233),(1313,2097365),(1314,3416445),(1316,2924865),(1318,1387141124581662740),(1319,3514709),(1320,3121461),(1321,309521886043754398440942379028),(1322,841869352860943665953132683284),(1323,11363649243757330972717),(1324,11363446580124630491177),(1327,9445602263833077088390),(1328,15237560108916392214578),(1329,8560320698772056490117),(1331,2793781),(1334,633902076238838756807358644252),(1336,1126024166355148978),(1337,1900757),(1339,137454121820338),(1340,14094316844858177667182),(1341,1441187617638162457),(1344,12752167062),(1345,3383679),(1346,97867340628112),(1347,118761350283417),(1348,12752142489),(1350,117110606307475),(1352,1324119320187691042),(1353,69218973125743600217522310),(1354,118761551610006),(1355,15571001497),(1356,9482657895311513690246),(1357,117112082825364),(1358,37782916774043986577195040),(1359,17181761765),(1360,7010564481662302945414),(1361,120960574963860),(1362,1148557009039663285),(1363,76775202215682052584808473),(1365,1135036313747824796),(1366,2150158270771006118235229424582662),(1368,77380587539286137454952612),(1369,12617949348),(1371,140752992379096),(1373,141301472280660),(1374,1157524068602740788),(1375,7859114700806403817619),(1377,9445872513899338105005),(1379,103366240968851),(1380,1139516820744978580),(1381,14020088513050138288157),(1382,990912329042010260),(1383,125906699329699),(1384,8560320698774942154884),(1385,103366241099939),(1386,3416421),(1388,9445602263832808628358),(1389,37783433354926297895436300),(1391,140200551514246),(1393,106115691053190),(1394,9445872497403912102021),(1395,104464947372182),(1396,106114617516182),(1398,11400556267445663858724),(1399,9445872482559498387590),(1400,1153061709118554305),(1401,11342733462),(1402,1607853794636169308),(1403,3121493),(1404,208915598639163),(1405,1711437685778587693),(1406,1040457422232387716),(1407,1148515772857000080),(1408,1153061709319864540),(1409,1139510223473844388),(1410,8523265054648699060358),(1411,140199679221910),(1412,869290396399935622),(1416,15385138550811373772820),(1417,1062977070912282820),(1418,1148524019462676614),(1419,1144037465151553686),(1420,12953542806),(1421,9445602263833077063814),(1422,1144052858851360960),(1424,869298093987987615),(1425,17114292374),(1428,13577375652584423555120),(1430,99517413433497),(1431,58337054131054968615149713),(1433,1148557009979449534),(1435,1148557009979408572),(1436,17249050688),(1438,11069113823728717037580),(1440,15385147558008480768020),(1442,88521223381056),(1443,17114382489),(1446,11585127269531094761514),(1448,1053962173263855674),(1449,208915733127276),(1450,13134644787066249322537),(1451,1387141124581662756),(1453,990912329042010308),(1454,8560320691625230835845),(1455,869292596295499910),(1456,106114550227088),(1457,8449599696438547857613),(1458,9445602264932320223377),(1460,208915598639181),(1461,11363577186163292930073),(1462,1139534415078654100),(1463,41542959220268933917647492475379703954),(1464,470474041341850409802881228946),(1465,114861087508179586827198500),(1467,107602994903118861514080309),(1468,11946737817),(1469,12148064406),(1473,3514649),(1474,16980598910),(1475,128655344099495),(1476,71334187369106840803901597),(1477,12752068771),(1478,9335097462319832735908),(1479,102761941677051505598177305),(1480,8707903660214080315556),(1481,1139540462862344365),(1482,17248010364),(1483,17181712537),(1484,84627943571740694122012692),(1486,140754535039000),(1487,17181745321),(1489,7121240442505805373574),(1490,16980385945),(1491,9335178527112722489501),(1492,17181950078),(1495,1053962173263904832),(1496,1900697),(1497,1603340847750488100),(1499,37783433336941039330172948),(1501,139652540383256),(1502,1053966022695624867),(1503,8486529193584326156325),(1506,9335083931726721204393),(1507,3449129),(1508,257511175282179366483094929416),(1509,138001327235236),(1510,16980443329),(1511,127006345150633),(1512,71334187369105191335133341),(1513,1067479020399337635),(1515,1612358492500041798),(1517,1873533183275237408),(1518,9371810779537410039833),(1519,17181712597),(1520,15503532185),(1521,1031448572636504228),(1522,9371995421074818834541),(1523,4612235516962534981680),(1524,89466672481053505231388713),(1525,2097377),(1526,1843393),(1528,309521886043754414385807376404),(1530,11363487112520337137684),(1532,255045572327589054522597621764),(1533,1139541012483776675),(1535,37782916828106975730884644),(1537,869294244891959444),(1538,16980312257),(1540,217894373831281602579136675848),(1543,4612235518062315241520),(1544,89464237146016167670128648),(1546,118761551593620),(1547,37782326460230224478380057),(1548,227807566732857310913233305620),(1550,563017030409297956),(1551,9445872482560639344809),(1552,869292046204256390),(1554,1387141124380196884),(1555,959354691829006472),(1556,56826413396899792099238028),(1557,131403183644834),(1559,14295400541),(1560,15369773225),(1561,1008909132882002052),(1564,9224227824150619857043),(1566,104465551450281),(1568,1026915284315185189),(1571,77380661420840224296542376),(1573,8707908163811694452905),(1574,193132549993065123368197554182),(1576,71335072812822378862420108),(1579,89464347826477860678582297),(1580,8670825501388973645981),(1581,1058450378587480221),(1582,122060287819929),(1583,1153061707239112873),(1585,140202900865211),(1587,11946737823),(1588,309517654655852325396332036132),(1589,124829560814476053739004005),(1590,38388007008281438832091216),(1591,71032730632416633300484259),(1592,8080529691580627828893),(1593,9224227824150619988131),(1594,777511577077821967731574161436),(1596,12752142483),(1597,13134568226422339821604),(1598,9445881522747860492493),(1599,14056968457410037825562),(1600,128657894621388),(1601,6936768500367971164203),(1602,779215655408902277),(1603,983017480915924713164960333830),(1606,9445881507354093748384),(1607,114860497212360430954651668),(1609,12752216214),(1610,1139548708125474840),(1613,1008892082800304153),(1614,1053962173263740972),(1617,2150098839976533167854894152990724),(1618,103366241001619),(1621,103366241132707),(1622,1603336998385721380),(1623,11363577186163293044761),(1625,881516070392483130608086884372),(1626,118759269539972),(1627,11400340065522666471449),(1628,1053962173263806516),(1629,141304223744064),(1630,12544200349672429494291),(1631,89464347826476211411124232),(1632,76776124651994072762384510),(1633,9445872513898734067869),(1634,1603340298196131876),(1635,9335119980317432512564),(1636,10920724719606218129433),(1639,1720444884832018494),(1642,9445746397716004733009),(1647,1148544910519115920),(1649,129757876101284),(1651,1720444883556614203),(1652,8486362560952299438230),(1653,8486533703786325909568),(1654,864790644794064940),(1656,8486317523306758316182),(1659,14564196416),(1660,855776848537370768),(1662,89462576925535985947975705),(1663,1153061709118161007),(1664,1720444884832018526),(1666,19647221536769141228437524),(1667,140200283259030),(1671,8634085144975337824411),(1673,1148557009174143198),(1675,37782326446705131743682585),(1676,14020376775865171681388),(1681,1053962173263708200),(1682,846776247359053957),(1683,1720444884563222575),(1685,14093884496544901898271),(1686,1008909682772090908),(1687,9335178527112722612397),(1688,11806208973589243617321),(1689,11806208973589243486233),(1690,105793553430140524098207764),(1693,9224173766658688598148),(1695,12617949332),(1696,1139514621720789020),(1697,1008905833407086636),(1703,105564659392553),(1704,11363577187812761837593),(1705,108205022599515166275854434),(1706,1441187619047669801),(1710,8412688192243150135444),(1711,972865490711134341),(1713,9408695264887715373203),(1714,12953542695),(1715,140204713033918),(1717,1711436586065502285),(1718,1008905833206161436),(1720,1441187617638129681),(1721,67703757013528611200942096),(1722,628911625031406149845175746576),(1724,49187399129987718439399391146604249096),(1725,9335119977568653639724),(1726,20771236167982662500094916836267859974),(1731,792726454156722215),(1732,85837127659277656353087508),(1733,792376530320781444725915140127),(1734,1711436583582261277),(1735,815240603533221972),(1736,126459139391593),(1738,562999987106652228),(1739,37782178872757490272149529),(1741,12148048020),(1743,15436619878),(1744,1008912432087007260),(1745,4612235514761900826665),(1746,140202833838240),(1748,123157449375772),(1749,2535603290470878943056946906439748),(1750,881516070650809633275095195689),(1752,99517413490845),(1754,37783433354930696478933028),(1755,37783433323405499087339561),(1756,4612235518062315241552),(1758,37783433336941040000933929),(1760,465521676315952699018717667461),(1762,4686036005156035559472),(1763,9445881521098995515567),(1765,11363577191111498047513),(1766,15503483030),(1768,8412706208291128754380),(1769,3136239257295480135705),(1772,103366643851412),(1773,15384967400829246414873),(1774,2089185),(1776,102816485318825),(1777,783714856385847430),(1778,14899912902),(1779,7822122132367738052740),(1782,1445715960774066224),(1783,1333101226581327897),(1784,17114833112),(1785,1139548159779446972),(1787,12147916837),(1789,37783433354957087979618340),(1790,1148557008368713906),(1792,196271349407845),(1796,2072801),(1797,25691739940864296982224921),(1798,1031421083302305958),(1799,139101174407316),(1801,17181761705),(1803,3833823596839337416446230869180461),(1806,7969952822022146015365),(1809,120960776315076),(1810,118761551593565),(1812,12953542809),(1813,125359024021636),(1814,77380661420818231177904262),(1817,3434420939639462207996009697555111797843869700),(1818,127006345076886),(1819,314470320990737138909272211462),(1820,196271215050844),(1821,118761551609951),(1822,8671001163216125796516),(1823,25502392427),(1824,63140865323836744350787136037151031302),(1828,1008900881309409317),(1829,454910295165706265),(1832,75565722854139123649912966),(1833,17114529985),(1834,140202028310681),(1835,15504023768),(1836,208915598630941),(1837,15369699497),(1838,17114603673),(1839,76472380379406792505098386),(1842,15503990953),(1845,65289853518020815200002196),(1849,14765695124),(1850,1711436585126035539),(1851,983017480915924713164960407558),(1852,107598382910851808959569961),(1853,881506399096678750455733854244),(1856,1148541614534836422),(1857,10883930309550351187974),(1858,119686534126683053747314694),(1859,972864940955304072),(1860,972865491113812104),(1861,208915598770227),(1862,114859316620744659197927469),(1867,108203546859985970909691942),(1872,126035128867282862048190484),(1876,1441187619047645225),(1877,15503917225),(1878,1458311),(1881,1026919682362613907),(1883,472949921383446610264605212812),(1884,864783497632882741),(1885,1042438604351365667722918920212),(1886,15637995687),(1887,65288193085858804929790084),(1888,1153061707440677054),(1889,126455314186407),(1892,1715941283929563174),(1894,1144052859186708649),(1895,9445881521095975379103),(1897,815246651317002393),(1898,8412688192243149996164),(1899,1612358492500041766),(1900,1603340847884836900),(1901,141302277570624),(1902,544758907139085341769740632196),(1903,1157541660788949056),(1904,105565129834560),(1905,127005539770518),(1906,572025879065829412),(1907,1062279495530088269697377804308),(1909,1008909682772091033),(1912,129207918698628),(1913,37783433264874648796110873),(1916,4381527900319562712592897033412706),(1917,127008962781337),(1920,9371761233896812986494),(1921,1715941283929243707),(1922,9224407969235293659304),(1923,6567612916119666204720),(1924,1035930729908027542),(1925,1008911881727320089),(1927,15369674921),(1928,8449617691592382234770),(1929,71333560125763489614766213),(1930,563017030543646756),(1931,99517747994645),(1932,140199679353001),(1934,534854477731978012912031408226),(1935,7859263334438789087366),(1936,11363649242107862163476),(1938,6235706646178032681105),(1939,16980287681),(1940,1603338098971156525),(1941,999917877821161638),(1942,9445872506201146138781),(1945,122059079704743),(1946,1153060608600219836),(1948,37783433323425291303297065),(1949,12752216230),(1950,12953542822),(1951,12544240882069076066324),(1954,9371792765691542872190),(1955,1031427131153162388),(1956,1144042962843959422),(1957,7084364968756828586048),(1958,169882935984220),(1960,92369782382724),(1962,1008895387510186133),(1963,163421989308510949497330778116),(1964,1008905833676054674),(1970,567044548187548226914440323212),(1971,119988322805682997972582406),(1972,15101239489),(1975,71333560125763489681875089),(1976,56826413396900891879309452),(1978,309521885896220996392001904685),(1980,37783433323401100503883788),(1982,1058449279075770522),(1984,126458737082518),(1985,14765694997),(1989,9445872500152691040382),(1991,7121289991997915218074),(1992,12544200349672429264915),(1998,1153060609606656188),(1999,140204712763580),(2001,13134644787616005259300),(2003,11363446580124294914068),(2006,123156577132593),(2007,810740296265924657),(2010,13614269152277721628763),(2012,1393962645664533123203868924180542559697051654),(2014,1125997774250328196),(2015,1144037465151553689),(2018,76772397923236444388106281),(2020,869294244891959449),(2021,138004749836462),(2023,8523413673437543301283),(2026,9371792765691542839422),(2029,3394597273062768812051),(2033,102816485187737),(2034,1139514620110077996),(2035,846776247694631065),(2039,1603411766250479652),(2040,56826413392396192471875724),(2042,38388006913677255932002349),(2044,8264988121268499980420),(2045,99516809420947),(2046,1008892086827327573),(2047,9371761230047717007486),(2048,983017480915924713164624674820),(2053,1062978720246833316),(2054,1387176308752285716),(2056,127005405552804)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2216610 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x45c01f8f651e91 0x1b3c03d8c711872 0x73c62d83d7115e 0xdc17d8a131306) (w 0x253403089691afa 0x16c60b857f0b16 0x2434288813306c6 0x3944f0890f13f2)) (q (w 0x10bc5ee89b10aae 0x6c4cd8a0d07fa 0x45e2a780450046 0x5ac5e8826510f1) (w 0xf5c04081a10776 0x260c0e786ab0636 0x35f401b82fb1426 0x15fc2c58969129a))) (q (q (w 0x243402d8c1700c2 0x3d2407289e113f2 0x155c08b873b0e7a 0x266c5ee8a0d1362) (w 0x8c217801b008a 0x266c4f083930a9e 0x6c011890d13f2 0x8144fb401b808a)) (q (w 0xde6ee8a0a8047 0x1e24066405b8036 0x7aa030c045170a 0xff403040cd8026) (w 0x16c5c28b331326 0x3e2a030c3fd008a 0x12ec06641178f16 0x19f418986c8819b)))) (q (q (q (w 0x1d7c33880cc836f 0x1d842b981eb9f3a 0x2cc10242d78f02 0x281c5cf89608167) (w 0x2c8a102c23f0466 0xf6c4a281af023a 0x8145b5882b1706 0xd8c16b80610742)) (q (w 0x16c0228b850f12 0xf64024854f07fa 0x1e24599836305ae 0x1141fe805b170a) (w 0x1d7c3388c80835f 0x2c0217dc7891f3e 0x12f42d88047167a 0x3f6c3eb404782f2))) (q (q (w 0x1d7404c857f0136 0xfc2189c6710d86 0xb4c102832f008e 0x27a43c4836d085e) (w 0x62404e87d68673 0x25143ae857f1fb6 0xce402483ef0d5a 0x4fc0a283131902)) (q (w 0x1fc45c180e50742 0x372c414881d1056 0x23fc4f485cd0476 0x1e243c185cb05f6) (w 0x1145c28d671666 0xffc1fe805b0a9e 0x1840d7823b0802 0x43d782d8813b))))) (q (q (q (q (w 0x50458087d70d0a 0x625e80470b62 0x31d400f82b713a5 0x15fc7ed8c190a3e) (w 0x19c4189875d0282 0xd5407280011902 0x153c47f89e911fa 0xfbc3f38049040a)) (q (w 0x27a464d82fb0966 0x2ccc2e585cd11fa 0x2e143c487830742 0x208c41a8d67008a) (w 0x20744158a4f1706 0x7740ec8dcb1052 0xffc200809d086a 0x16c03081af0476))) (q (q (w 0x1145d4400187fa 0x6c5ca8001003f 0xd3c7204001808a 0x10f421d81d5073a) (w 0x377469689608037 0x21741978e16808f 0x11e00080471bba 0x11c024cddd1289)) (q (w 0x85c0848d3a808f 0xefc61c8ab31a7e 0x3ab439c842707a6 0x268c6d4405b86b6) (w 0x377402d823b0e42 0xdc02380490002 0x12634a8292808f 0x26b448388af12fd)))) (q (q (q (w 0xc8c2a78b8e80b7 0x288c4338caf0df2 0x754193819d08b6 0x2744000843d0876) (w 0x210a030c8fd13d2 0x27a447e806108ea 0x11c6ee899313a2 0x19cc29a4037806e)) (q (w 0x3e742ce80cd03d6 0x1145c28cc30ebe 0xdc3c4835b07da 0x2652023cddd128a) (w 0x91c5cf8997135e 0x287466a86de80c3 0x3b0468984290d66 0x265204ec5a90b86))) (q (q (w 0x196c04e8cc70092 0x2b54428806112a2 0x1a144718843108e 0x3f9419785a91602) (w 0x3692024c045022e 0x40248439039e 0x45c7f2832f0b52 0x11c49a8037008a)) (q (w 0xdc3c480471326 0x281c11f8bb2808f 0x1cac051404992f6 0x60c60c40618e52) (w 0xf0c3f58875032a 0x1841d583ad056a 0xddc503406186aa 0x109c1b182d6813b)))))) (q (q (q (q (q (w 0x153c03040a387b6 0xcbc21c81d503ba 0x293c411883501ca 0x23f44f489d11056) (w 0x46e58a23108a 0x1d842ce8d7a80c3 0x25ec1f785bd0ebe 0x1d04051823b00c2)) (q (w 0x11c0228037170a 0x1e246ee89451bba 0x18c4b04037806e 0xe940998beb008f) (w 0x1e3c4b04061806e 0xdc1d2806100c6 0x20bc21e40378266 0x2b7c362878080c3))) (q (q (w 0x2c4442140cd8132 0x1862c5843d00c2 0x4400482150149 0x2a041cc84290516) (w 0x29244d740a586b6 0x2f6a08bc6950872 0x35ea0c1c4731bb6 0x25ec1f5875f1f3a)) (q (w 0x6541978116832b 0x374c4b04117940e 0x2e7c2e58116832b 0x282c5ca8b850b6a) (w 0x4288854f00c2 0x11401b80df03b2 0xdc0ca8ddd1412 0x60c50341179bba)))) (q (q (q (w 0x153c0308b95173e 0xdc06f81d90002 0x264c0ca8ddd008a 0x18608b8ddd006e) (w 0x1840bc87790329 0x258201bc0371bba 0x18c1d280619bba 0x3fba01bc0370266)) (q (w 0xfac581875f044e 0x212445e801a822f 0x6e000888b110a 0x1bd44048af70919) (w 0x19546ca86050dde 0x285a0c1c54f08e6 0x396c5f28a13135e 0xcd409c41959cca))) (q (q (w 0x191c00d819512d2 0x45f58715172a 0x155c4f089f9121a 0x65209cc037008a) (w 0x1c545f58b950036 0x155c4f089f9121a 0xb9a00dc037008a 0x24340008d5500fa)) (q (w 0xdc02289e113f2 0x8cc536400181ca 0x144455389ab1ba6 0x1145c2803712d2) (w 0x25a40008a19172a 0x11409c899b0036 0xdc0228a0d006e 0x6e34881828003))))) (q (q (q (q (w 0x26c44a6820f1e89 0x1a44378872110d6 0x153c5ee835b069a 0x4cc1d28969085e) (w 0x1f601b80450002 0x286403e8ecd1425 0x41d28969085e 0x2faa000c045006e)) (q (w 0x43a08a0d172a 0x1fe2000c045006e 0x67a01bc7430dde 0x188203ec1a3015a) (w 0x1e3c5ef413997a6 0x65611f8ed88307 0x6761ba80d30459 0x330c2d7815712bd))) (q (q (w 0x2db42368b7682af 0x247c0ce419f9176 0xb5417f845a833b 0x212440f84430876) (w 0x1a7474687591186 0x9f46c741a3847e 0x97478c8d9b055a 0x2e7a0d7c66306b6)) (q (w 0x77600087671576 0x7ae0008ddd13f9 0x5b44ac83f300f9 0x1f6285853108f6) (w 0x5b62d6859b1901 0x3c6404c82cd00fa 0x142c1b380cf12e6 0x1f647f83a7002e)))) (q (q (q (w 0x43478f85531cd5 0x33e0c188ff06b6 0x264c11f83050345 0x23f41978655019e) (w 0x282c50389d113d2 0x33e0f58f0f0306 0x186a03ec42f00f9 0x1bf439b873508f6)) (q (w 0x1e3c0ee8b5d00fa 0x2e7c33181af0a6e 0x1f63428001085e 0x1f434c86951421) (w 0x25e203ec061019e 0x2e2c43840cf9e1e 0x3be43bd812f0216 0x141c5218de50a8e))) (q (q (w 0x17943fe86550aa6 0x29cc4a7866112fe 0x253c067897d12f2 0x1a4403e89810002) (w 0x26044a780cf12fa 0x3ca203ec00100fa 0x2804067c23f0592 0x28220d1c9ff1322)) (q (w 0x60c5038993019e 0x1e2470980010346 0x33c5218978819f 0x28c11d8001173e) (w 0x14aa067c72d0f12 0x25842ae88bb0c2a 0x31f43508d230a12 0x1e243ae800112be))))))) (q (q (q (q (q (q (w 0x3f3c23441a38e5a 0x3e408587030e0e 0xacc2ae819f0482 0x3ca416a896512c2) (w 0x20a440e8a2b065e 0x258c1348c4106e6 0xd543ae86850346 0x236c4a789510b5e)) (q (w 0x55c11d80cf12be 0x1f439687890146 0x191c539407d8002 0x45f589fc8147) (w 0x55e05a81fc819f 0x67e57c8a511499 0x7aa067c789019d 0x3a44c941a39486))) (q (q (w 0xd6c7288e6a81d3 0x25ec0748160835f 0x1dec5c581af128a 0x379472d869b0eee) (w 0x1e3c3b385530a0e 0x68c0f58779091e 0x68c3c7896100fa 0x15a4070824480fb)) (q (w 0x1d14106866b017a 0xeb45268b5715f2 0x20d450f8a450756 0x1c8421e88411086) (w 0x154464640e986aa 0x16342c2820082c3 0x10040cf8d051446 0xd146e041a3949a)))) (q (q (q (w 0x9546cd41dd8116 0x8061b38c7883fb 0xe6c141848f1e65 0x8c2e68131160e) (w 0x1fc1008ddd03ba 0x2e2c0d789928047 0x1ff46f287770ef6 0x141c5218a730d36)) (q (w 0x4c60f581830aa6 0x68a0d7c6a32015 0x2aaa074c0e901ba 0x318c2ac85ff18b6) (w 0x60c2a985071cb6 0x2e2c1b18bcf1646 0x68e0f5807d084e 0x3214154833d03ed))) (q (q (w 0x8c0cb80d5071e 0x14bc76a803b006a 0x15fc0cf80d11aba 0x1a6c72d818308f2) (w 0x2e2c2a98a950a0e 0x29cc3fe8de50ef6 0x23f407440239486 0x326c4a289d113d2)) (q (w 0xb4c21781330046 0x282c11d818300fa 0x4c40d181eb0306 0xd740ed8f468047) (w 0x394453887e4806b 0x3d1c01a804b01f6 0xd61ae83d104c6 0x316c23c85ad10fd))))) (q (q (q (q (w 0xee1b1831b07ae 0x33a011c02300c1 0x8e01187891486 0x5842eb81bd02ad) (w 0x15442e285070a8a 0x67411e87588097 0xe41f1819a80c3 0xe5203ec269007a)) (q (w 0x34fa067c2150432 0x4bc55f40d5821a 0xd6c756846a81d3 0x366c0208a9a8263) (w 0x1cd438485fd0262 0x434074835b1902 0x16b42cd85a306b6 0x3ef2020c0d50322))) (q (q (w 0x141c02040d586b6 0x2552020c10d1ce6 0x3a64df896f046a 0x2882098c69d16e5) (w 0x270c4b7899d0d3a 0x157c76a4157937e 0x1ccc398817682c3 0x65e13e85ea8323)) (q (w 0x122c1fe85bb1e55 0x2f5c6678d0104e6 0x67651f8a831dae 0x14aa0d1cb390ebd) (w 0x15742d08a250dfe 0x77607d8f4a83b7 0x1c220f5c73b0389 0xc7c16a420f8e5e)))) (q (q (q (w 0x207c1958a33056a 0x1c843a588c30fe6 0x47c3d2422d8d3a 0x22dc03780710302) (w 0x1bdc37a885b094e 0x1adc35e815715b6 0x26dc4d98dc50c72 0x25bc1d4869511d2)) (q (w 0x16342c28721137e 0x16ec3e540719386 0x7440bd85d9155a 0x13d4260806f039e) (w 0x1af437a822d1182 0x55c5f38adb0d6e 0x27146e2863900e2 0x1c844de81830aba))) (q (q (w 0x23a44db89b31386 0x26fc34a86571236 0x25bc1d489551a9e 0x1c62a98e2280df) (w 0x2214306811f88da 0x1a544aa8657117a 0x1bc09489bc82f7 0x22641048253049e)) (q (w 0x43449c803d01f6 0x89c068810703ba 0x1dcc47a89c480df 0x12e4357412982f6) (w 0x92c39981c5095a 0x1bc4ce81291386 0x85c4b789bf021a 0x89c1c0837f04a6)))))) (q (q (q (q (q (w 0xf407d8899049e 0x2ef458e406f83ba 0x7140f587330e72 0x4a644c88eb02e6) (w 0x21402f88031af1 0x221416a8ed9056a 0x230c45e881f101e 0x8b43a581d103ae)) (q (w 0x26dc4d989c30e42 0x1a5432b891b11d2 0x26744aa8d4f137e 0x83c5d7417392de) (w 0x4a40b985ab0b32 0x1bc2bf85270a46 0x94c12782170436 0x77444c89390412))) (q (q (w 0xe041bf80fb021a 0xf40688227020e 0x4a63488c6880df 0x5ce5d2872d07f1) (w 0xde444286f70ff1 0x1a444048305117a 0xbc38c81731386 0x1a44456417b8cae)) (q (w 0x714317899d1386 0x5ec3848a710a46 0x5ee4c380d10222 0x18bc4e187211b6d) (w 0xd543848a710a46 0x36dc4e14181933a 0x6820ebc99d06aa 0xbc43cf81770166)))) (q (q (q (w 0x2ebc3b280810f26 0x1cbc3988bfb0b5e 0x3ae40c0871903ae 0x8640bd81010636) (w 0x9b475982170436 0xf411389bf04d2 0x2064aa806f130e 0x45430d870d0ec9)) (q (w 0x11ec5d785ab0d4e 0x2ce37e872f0e62 0x157438a86190a55 0x5de3a3857f137a) (w 0x22642cb8bbd07f1 0x3d42af873b0e72 0xdec6128eb9133a 0x89c0bb88c3105a))) (q (q (w 0x261c017803d01a2 0x270c38c86ff00de 0x1c42059c0810166 0x5dc309871b097e) (w 0xdec51188bd0e12 0x32c07a80c91d72 0x1bc4c380d1044e 0x23d44ce417b9386)) (q (w 0x60638d8721138a 0x7141bd81011d71 0x22b4461899d105a 0x6040688a710e8a) (w 0x85c10c896f0d32 0x5ec44c85f704a2 0x261c01e82271386 0x206059808100de))))) (q (q (q (q (w 0x26f20bdc6170e2d 0x20604080b31be6 0x2712059c7410441 0xde403186f70236) (w 0x1a54051830506f6 0x2702051c0b31386 0x20a45158f2913e6 0x28c4ce835506f2)) (q (w 0x3e444c824d137e 0xf406882270202 0x28e040806f130e 0x270c47a84f307f1) (w 0x1bcc1aa8745133a 0x221441688bd06f2 0x157c4e08f291116 0x26fc34a802f0b72))) (q (q (w 0x4410b811101a2 0x261c01e822704de 0x25bc051808100de 0x1d3a051c0811e1e) (w 0x4032059c4f31be2 0x46e3488f15060a 0x3aac4e080b31386 0x3442a989bf0caa)) (q (w 0x89c04080a304b2 0xc12040c06f130e 0x2fea051c9c30d22 0x15fc08f40b38e62) (w 0x1d940598760823f 0x16643508bae8167 0x6063b0875f1f3a 0x226466482511a9d)))) (q (q (q (w 0x89c08080f91236 0xc043b741c5807a 0x26f20ebc4090756 0xe6415087150aba) (w 0xf444c80c50192 0x341c2138b6e83bb 0x13cc77289c283d7 0x60c2ae89c1138a)) (q (w 0x26fc53989bd0cc2 0x77611381dd049a 0x288c4e188bd0ee5 0x3ae4088837b07de) (w 0x22f2107c98701a2 0x1a4440483051d76 0x5cc3ae42218e36 0x7aa116c5a11672))) (q (q (w 0xb8c75983f50e72 0x86c10a808104d2 0xf4300826d0432 0x7ae4e281dd00de) (w 0x1e246fe85230eb9 0x28c1bd423d970a 0x34411381011d72 0x8644e2823d130e)) (q (w 0xba401e826d0436 0x1bc0ee860104d2 0x271411e81eb0102 0xf4136821b0432) (w 0x774300826905d2 0x255432c808100de 0x196411040a383ba 0x83c1fc822d1386)))))))) (q (q (q (q (q (q (q (w 0x3acc17480a30ece 0x344113860104d2 0x1bc4c3802f007a 0x28e0ee89550102) (w 0x2ce44e1871b02ed 0x71408880cb097e 0x20a451187b3117a 0x3441138eb906f6)) (q (w 0x25540378987007a 0x5de05189bf03ba 0xfec3c9878907f1 0x3d4080889904a2) (w 0x261c017803d02ee 0x28c4df808100de 0xfe40bd822c82ef 0x1bc4c3802f0abe))) (q (q (w 0x1d9c0bb80a3137e 0x15742d0811482f7 0x44406489bd0286 0xdec41487b3038a) (w 0x344113817b1d72 0x25540378987007a 0x50e05189bf03ba 0x2ab43b781b90ed9)) (q (w 0x24e434b86d30b0a 0x1f2471f8337064a 0x22f466481c516a6 0x20a45118a830f66) (w 0x246c75c837b1046 0x89c47489b71366 0x7744aa802f01a2 0x1bc4c380a3137e)))) (q (q (q (w 0x5ee0a189c30e36 0x40444c825107f5 0xf40a1817b01ea 0x28c4df808100de) (w 0x185c11e83fa8287 0x1c3c2fb82510432 0x3d4080855f1132 0x26fc040806f007a)) (q (w 0x50c4e281770146 0x76c4ac83f482f7 0x31c4de88bb0c32 0x353c08882e305d2) (w 0x20a43d98cc9038a 0x5ec48d8eb906f6 0x26fc0bb8143138a 0xf406882270146))) (q (q (w 0x2554040806f130e 0x4497408183ba 0x2c5a051c045140a 0x4ac6f887151d7a) (w 0xd6c5d2855b16f2 0x25bc6a78cfc818f 0x5de3318c4a8287 0xf5c58482c11f1d)) (q (w 0xb1c46f82f082f7 0x76e1aa8a56838b 0x102c1d681b50ee1 0x776638898a836b) (w 0x1e020f5c657181d 0x83e39c83bf036e 0x323a10cc55b02a9 0x1d3210dca29148a))))) (q (q (q (q (w 0x2a64520422d8d32 0x1f243488692847b 0x270c2c587150c8e 0x39742b089c5174a) (w 0x24e406889bf08e6 0x2ba120c9bd01fe 0x904122c55b06b6 0xcdc1928aac8483)) (q (w 0x2a0c315876c848f 0x1c6c38587c9116e 0x39744e289c10d72 0x9044de8efb091e) (w 0x9361318ed28497 0x25bc6a78699181d 0x92c2c58939049a 0x1c6c32389550d72))) (q (q (w 0x271438a8e5b1382 0x26f472e85611df6 0x31c4e142418482 0x41c12240c78482) (w 0x91606389bb0483 0x2b4205bc73b016d 0xf4c49c424b8bee 0x4b609689c4849b)) (q (w 0x246a134caed06f1 0x194c62b426d9472 0x38e07187cc84df 0x147a149c35b19e1) (w 0x1d0c46080df149e 0x1e2409642ad8b16 0x8e460e412d8f26 0xb1e4ce82b58e42)))) (q (q (q (w 0x36dc4e085e71d71 0x1c8411c828d1e2a 0xb1c4dd899d06aa 0x353c1198294858f) (w 0x1a8c5d742c992de 0x4ac59142cd8d56 0x1d6c5ad8bae85af 0x3ca171c6a10c2a)) (q (w 0x1a9c17142e79be2 0x1e4c08a875d0302 0x60638a82e70b42 0xb8e36e86b9097d) (w 0x17602e83370535 0x156c5bc8707150d 0x28bc37b8dfa85cf 0x9c71942e998d2))) (q (q (w 0xb64262860c85f7 0x11a429543018d3e 0x54005801308ca 0x1cd46e343138976) (w 0x2ab472081de863f 0x77e71f8e59138e 0xc8e39a86790f01 0xc9e1b080fb1cd5)) (q (w 0x19b410680bd1945 0x9c5a683ad0ede 0x1cb459b40bd83ae 0xce634e8af48657) (w 0x28c21a6cd5f1d7d 0xeb45a6815b02ba 0x7e420a415b8e4e 0x19321b6c45908a2)))))) (q (q (q (q (q (w 0x48c1cb43398672 0xae42544377883a 0x172c1fc42b98e4e 0xbc28685430b82) (w 0xe9e2f98b908727 0x2a42069c0d30415 0x196c60782c90d72 0xd6401087a10ffe)) (q (w 0x26cc1b9837b06ae 0xcb456d82d311d2 0x230c407882d0466 0x1a644e2871b0e8a) (w 0x164171420b9386 0x1664c48b971382 0x1e943df80d700e9 0x28415f8813102a))) (q (q (w 0x368c01086bd0752 0x33141158301058e 0x26fc32b822103d6 0x221442882d500b2) (w 0x22f445f83f9103e 0x1d1456d8eb91186 0x8cc19686990416 0xa3401788e91366)) (q (w 0x864e289c30e36 0x16634886550c09 0x291456a82350261 0x6b4181808c80eb) (w 0x212421d8295053a 0x4e42344131901e 0x8a09cc7030a16 0x8c50b41eb80c6)))) (q (q (q (w 0x157c72d420b808a 0xf5c0bd81a08443 0xa763c88782852b 0x2bfa15fc07f08b9) (w 0xb1e09183671e4a 0xd9413e837115fd 0xd5e44280588593 0xd6650b80451381)) (q (w 0x1e6450b81ab1381 0xabc38941ab8f1e 0xd620d5ca090356 0x6ac5008f690306) (w 0x33a41cb41ab9412 0xabe1ad80110246 0x4e628485250271 0x1c421b8c10f0715))) (q (q (w 0xd7447843c18cca 0x22c04981fe8787 0xf6634c84e6878b 0xbc21edc355075d) (w 0x2c240bd82c10316 0xf3420888f687e3 0xfce2108e2c879b 0x29ea0dec1bd1925)) (q (w 0x231c1058b411086 0xfd60d589971382 0x1ccc1e787950ec1 0x100e1b2870887f7) (w 0x1c7c09a44058bee 0x114c1a38414826b 0xf94697440788b2 0x108e12b8ff08843))))) (q (q (q (q (w 0x25946c88bbf05d1 0x109630081ab132e 0x3b0c09181ef16e1 0x10441b189cb0796) (w 0x1092218cf3d1632 0x15d413844258d22 0x2304444803684e3 0x10ce2a68712806f)) (q (w 0x31ea21ac65505d1 0x10de52b823f0d2a 0x49c0a78be90735 0x53e227831d1042) (w 0x1cb420e878d0f05 0x6ac6cf88c68873 0x168c73944419256 0x34450480dd1292))) (q (q (w 0x6ac4cb80e51402 0x1e3c1ac445b9256 0x28221acca090f32 0x27040228a171b4a) (w 0x285c1ac804a88bb 0x27040008a01008a 0x16a025ca091256 0x341450789ad0b2e)) (q (w 0x7d419a84250fc6 0x110422e81cf0096 0x116c4cb8467142a 0x27040008a010aba) (w 0xa340d58a091256 0x168c1fa89488097 0x4500804b0afe 0x28544958a091382)))) (q (q (q (w 0x2822025c45b08ce 0x367c025405b9ed2 0x11cc6188a0e8097 0x265c0728a090a3e) (w 0x2e7a1fac54f0356 0x1bd402c442586b2 0x283c23985dd08b7 0x20a45278a2b084a)) (q (w 0x6ac4cb8d511056 0x12c4b2892b0882 0x2802212c467142a 0x220c4d6842517be) (w 0x27045048359120e 0x259449584410416 0x2e7c18544258096 0x22f465786f30e96))) (q (q (w 0xfd44368867105a 0x252402d8a010b16 0x259410589c1084a 0x119c50a83590096) (w 0x110449581ab132e 0x287c73b885a8097 0x16e72c8e3f138e 0x12c5048359172d)) (q (w 0x293405e83728097 0x2f641a8a83105a 0x2a520d5c01505a1 0x154028820b8aa6) (w 0x345f6801680a3 0x234a168c00f000a 0xb4444c800105ce 0x140068051114e))))))) (q (q (q (q (q (q (w 0x1602a8053001e 0x3613185f51c79 0x4a2007c4fb0dc5 0x2a7c02540518472) (w 0x156312848e80a7 0x12a094c5f30095 0x190402542d18bf2 0xd6631f804a8617)) (q (w 0x1b221fac6450095 0x189414544258c4a 0x1106330804a8517 0x12a22ec65d0095) (w 0x17ec02542838506 0x118e362804a88bf 0x12a233c6370095 0xa240254287850e))) (q (q (w 0x11de55b804a8513 0x12a243c6251161 0x1894675448999c6 0x1266582804a891f) (w 0x12a253ce570095 0x1de402544a99c26 0x12ee57e804a8963 0x12a20fc41f0095)) (q (w 0x3aac02544c1901a 0x134e3128ec28997 0x12a270c5b90095 0x53402544e38bce) (w 0x1396589804a829b 0x12a274c625188d 0x38d402544eb8d82 0x13ce312862289db)))) (q (q (q (w 0x12a27cccdf0095 0x18f402545039b9a 0x14363128f048a0b 0x12a28dc6251e11) (w 0x2f3c0254523a022 0x14d6771804a8a4f 0x12a29bcbe10095 0x18940e3416f82de)) (q (w 0x336066804a838f 0x3e02052c6250149 0x1894107453f8c4a 0x12e1d3804a841f) (w 0x6da149c6250525 0x189415741b78c4a 0xe9e31283c0855f 0x10c2186c6250619))) (q (q (w 0x1be45f843c18c4a 0x288c77344318de6 0x3ac21883791056 0x2e7c27445418b16) (w 0x1c4438986af08ba 0x1cb425584b707ca 0x143c48b010656 0xc4c2ae80168657)) (q (w 0xcac44c8001114e 0x1425584b5096e 0x67c6318b508657 0x14bc18980d10afe) (w 0x12ac23284b5096e 0x229c1d0846908d6 0x1402288790002 0x11ae00088a70aa6))))) (q (q (q (q (w 0x1040c185b700e1 0x1d042558465096a 0x4453846b112e 0x60e002804510f2) (w 0x60c452872d01a9 0x2a6a06ac04510f2 0x35419585af0222 0x11a4232804510f2)) (q (w 0x229c0c188a50266 0x26206ac0050002 0xb041dd83b900f2 0x20844bb82f5076a) (w 0x136c03f8169031a 0x1e600283d709a2 0x60e093855f02a1 0x636094845d0c3d))) (q (q (w 0x32d4195c12b1abd 0x2660028098876b 0x22ba1dcc0050829 0x1455043bb800a) (w 0x11960028ade882b 0x272a235c00515c5 0x1446f44ab800a 0x11a60028468896b)) (q (w 0x2bba25bc0051041 0x1454944d1800a 0x1266002849889d3 0x2c222a2c00514bd) (w 0x1458a4547800a 0x15560028ad88aa3 0x3b722acc00516bd 0x145d1456b800a)))) (q (q (q (w 0x6ee00281ba8ae7 0xd222bac0051841 0x140a64349800a 0xc5e0028316829b) (w 0x3c7a061c0050185 0x14491457b800a 0x162600286ec8afb 0x33223cc00508f1)) (q (w 0x1401d40cd800a 0xd600280348077 0x4821b6c00506d9 0x146f14121800a) (w 0x5ee002817a8b23 0xa520e2c0050389 0x1409c4295800a 0x8f6002823c8273))) (q (q (w 0xfca1f8c00507e1 0x1458d43f3800a 0x101e00284068b33 0x53a1e0c0050781) (w 0x151c0d04005800a 0xdb40f484b6829f 0x1ff454a41a1880e 0x264a1b6c55314e6)) (q (w 0x6a2d0c98717da 0xd7c6b6401b9c02 0x169e4a28c030706 0x23f44f489d10035) (w 0x1a4430080488b6b 0x15f401d404985a6 0x1c8c73b8e848077 0x27ac38945b7905a)))))) (q (q (q (q (q (w 0xe8c02345b98a22 0x2e542dc4047924e 0x16fe02a8de48b7b 0x194c41487b3197d) (w 0xe8c1198fa700be 0x170606e8b9f12c2 0x17361d184a912c1 0x1d8400b86ad0611)) (q (w 0xf940598ae51726 0xe8c52089268167 0x11476d85b88613 0x170402945b98b7a) (w 0x176651c89268b7b 0x25ec4a285bd8b7a 0x2cc3538f2d0bbb 0x26f4398872f1902))) (q (q (w 0xcb403985d88bcf 0x158c388866312c2 0x1a9c4bd89451902 0x10841f386850d42) (w 0x8ec2f387610eba 0x23f44e889e907f6 0x15144bd4073937a 0x251460485bd039e)) (q (w 0x25842d883a300be 0x1cc3978b9f1902 0x26f42a780e506aa 0x3e743508c808843) (w 0xb52210c4210ebe 0x2e7c15b8961065a 0x1bd423782b9144e 0x146465e80e30a3e)))) (q (q (q (w 0x20ac4148a4f103a 0x23f44e889e906f2 0x25ec10280e506aa 0x1cc43af8ac30d0a) (w 0x1cc2bf84210ac6 0xf9c2ee40e38a9e 0x28e449380e307ca 0x3202071c9fd137a)) (q (w 0xf3c7ce86a104e2 0x38c11d87330a1e 0x1ce4de89fd00e6 0x38e1f28e4904d1) (w 0x222c4bd882d1e41 0x1a1439789af0166 0xd5407187650ec2 0x179423983fb0476))) (q (q (w 0xc440d540e38c96 0xbb4398872f09ba 0xd0c60f81a305ea 0x8fc287897b07ca) (w 0x13cc3048685044e 0x15fc28f88691456 0x12a42f2864b01c6 0x26f4239854f013a)) (q (w 0x249c071c0e5140e 0x1ce4fe80731472 0x251407185c108cd 0xf941f3839b12f6) (w 0x1c4c57883170a76 0x26f421c841d0e22 0x2e1450689fd124e 0x28e450585b900e6))))) (q (q (q (q (w 0x38e00085d880e7 0x1ce2dc89fd00e6 0x1cc59c801d1729 0xbc50585b913fa) (w 0x110c1198130803b 0xda461940739092 0x6ae23584568263 0x27444f48e331899)) (q (w 0x74c21e426991fa 0x117c20141d38802 0xade033815484e3 0x2a3400b8f5906e1) (w 0x264c0818ff88573 0xd6c02642d5803a 0x14e41498502809b 0x34fc1ad87091ada))) (q (q (w 0x5e42d382070e26 0xf84397875f0ce6 0x32043ca801d1326 0xc4650585b10b3a) (w 0x319c20c8191029d 0x35b426f82150d06 0x1cc43978ac91902 0xc4466187650e02)) (q (w 0x1e540bc8ca50b4e 0x744c98a0b07c2 0x28dc5218e5e829f 0x6461f083830f2a) (w 0x6441508a3b1eb1 0x185c39780b3029e 0x1d843808383179a 0x264c1f087950eca)))) (q (q (q (w 0xb52059ca0b003a 0x3bac0a483a70a06 0x185c3898ac90166 0x1d843808383179a) (w 0x264c1f087950eca 0x282a059ca0b003a 0x383c50541499e4e 0x114a0c8c01d1326)) (q (w 0x15c40e085cf039a 0x14c30b853f154a 0x7063ca871107c2 0x1bbc5c28a790a95) (w 0x2ecc08b86d10916 0x128c24f81370c12 0x21a454187d31456 0x28dc239851f10c6))) (q (q (w 0x31406581c1140e 0x89c01e837f0226 0x37c2a680b30afe 0x191c0a7894513fa) (w 0x1c444b0819100be 0x282c3ca801d1326 0xf8455989270292 0x45e505801d1326)) (q (w 0x1a141138bcb0345 0x21a451589af0c12 0x281c2f284730a3e 0x191c08b86630882) (w 0xf843ca842f0e22 0x15fc00e89931416 0x27f406f854d0166 0x53c4a289270292))))))))) (q (q (q (q (q (q (q (q (w 0x7650587950e26 0x72059c2351959 0x7650587951472 0x1145ca80e313f9) (w 0x7aa071c01d137a 0x290c0714117851a 0x744de8045172a 0x17dc043852e803b)) (q (w 0xd6c3bb8709133e 0x1546f285cb0e26 0xd8400b40e38a0e 0x38c253413786be) (w 0x45c50640e381e6 0x38a079c133008a 0x1d440340e38aa6 0x11450641499bde))) (q (q (w 0x38c0438166829f 0x6d411d41918aa6 0x1ba479e827b106a 0x13ec17e88b70dee) (w 0x1c6c57d863904e6 0x12fc14b83d90dba 0x201c45088c9137a 0x64410480750292)) (q (w 0x1a44323871313d2 0x281c11a805f003a 0x258438a832d01c6 0x68e1ad85530996) (w 0x8ec4de87210c65 0x32ac1e8885d07ba 0x68c4bd835b0322 0x740718a070d22)))) (q (q (q (w 0x6462a984cb12c2 0x394c4de81170dcd 0x68e07181910266 0x3a0a0e0cad30571) (w 0x333c68082790372 0x8bc51f8a831dae 0x25ec1988321116e 0xf743928b531e2a)) (q (w 0x23f44f489610382 0x1a4402289bd0e36 0x32ac04341c1803a 0x25ec1ad83dd070a) (w 0x1144de81c10a26 0x38c50381a3141a 0x317a043c5530322 0xd6c20e83970a76))) (q (q (w 0x11441ef83c481c7 0xc8c186842508ae 0x64629d85390f0a 0x38a0d1c58b1ee9) (w 0x44de8e530f22 0x38e4b0808713fa 0x28344fe85b50039 0x7ae1ef82068383)) (q (w 0x38e07180870381 0xac41cb80311bcd 0xd6c165844b088a 0x198c12e8119173e) (w 0x7ac09980e3140e 0x27f400089bd12c2 0x153c6d640e3810e 0x1d0c45e8867110a))))) (q (q (q (q (w 0x27f4071801d0b16 0x160c2d34119810e 0x1a4408c894507be 0x27f400089bd003a) (w 0x6ec2294119810e 0xf2420b88ed08a2 0xb1411d841f06ba 0x1c6438d8721141a)) (q (w 0x44de801d0232 0x30aa08cc08713fa 0x11443c0821705b6 0xf2441d84170786) (w 0x6ee38c87210476 0x26f4506841d0d05 0x70604389fd0002 0x25144bd858b0671))) (q (q (w 0x7040f5c3df07ba 0x7450682c50376 0x21c4fe8001137a 0x720e0c11901c6) (w 0x22f457d41eb83d6 0x740e0864d110a 0x71a103c0e30232 0xe146558017051a)) (q (w 0x81c4bd8261026e 0x740e0871b03d6 0x44de80e30232 0x7ac559808713fa) (w 0x46400e81c10e36 0x27f400089bd01c6 0x31400b4119810e 0x34fc5598293007a)))) (q (q (q (w 0x281c56780e3051a 0xcb46e241c18232 0x7041ee897b0d32 0x7425f86b90ca2) (w 0x21c4fe8001137a 0x64405241eb81c6 0xd6c04b8a0d083a 0x194434c832d0e26)) (q (w 0x7ac071828d0266 0x26f41ef83dd12f6 0x21c4fe801d0002 0x169c6528f10814b) (w 0x2940e04191928a 0x26f45678190814b 0x281c04389fd0002 0x3cf439f41918232))) (q (q (w 0x1ac414b84ad04e6 0x139433a805f0cb6 0x3a84384846d100e 0xcb41c280cb055a) (w 0x350c09b80170d32 0x1d04113826704c6 0x1534094845d01c6 0x12fc38d8791094e)) (q (w 0x26f456780a500a6 0x162c08c8a070002 0x27f40c880df003a 0x5a065cab3010e) (w 0x63413382530402 0x8ec4a28d9708da 0x32c1e483df088a 0x29425380530a9a)))))) (q (q (q (q (q (w 0x44de8119140e 0x21e00e808713fa 0x249c052c55b094d 0x48c14940cb810e) (w 0x99c00b80cb01bf 0x32e043892704ba 0xddc1638b2307ed 0x1d0412a8f590246)) (q (w 0xe040438927003a 0xb5c1fb40e386fa 0x5c68c82610233 0x38c1d380df058a) (w 0x182c5068885117a 0x21c49387411dca 0x281c00e8691044e 0x7b408c40df8196))) (q (q (w 0x22841ec84f50172 0x743a0834b00ea 0x2e64b0897b140e 0x27f44a2854d0345) (w 0xf7c72982c50376 0xcc4bd80b91caa 0x195400e82610072 0x13e429b80cb140e)) (q (w 0x37c0438927141a 0x142c6ae403986fa 0x1c8460e89fd0abe 0x9ac00b83d10476) (w 0x281c1c08227003a 0x2e604389270196 0x12640fc8c2713f9 0x11438d89bd183a)))) (q (q (q (w 0x14dc05c80330072 0xdf41c08227003a 0x249c06f80cb140e 0x34647fe4033810e) (w 0x5c0818d9a8073 0x21c49380331ff6 0x7401c874c8067 0x25c1628a388073)) (q (w 0xf744bd8699065a 0x7404389270ca2 0x249c02a8b468173 0x26f40228a0d010e) (w 0x38e44d740b98172 0x7450386910197 0x198c56840df93fa 0x162c00480df0bee))) (q (q (w 0x27f400e80ff128a 0x25847ac8387020e 0xcc1af80110172 0x147205cc087124e) (w 0xe1c06880ff1ffa 0x2ecc30282270dea 0xe445e8867110a 0xd7c34884730caa)) (q (w 0x7404389270066 0x281c12984ba8073 0xcc00485110072 0x141c76a40398172) (w 0x27f4083855f047a 0x249c01980090072 0x4842974033810e 0xe141c5870706be))))) (q (q (q (q (w 0xe656381070abe 0x249c01981031a7d 0x39d428e40b9810e 0x22244428a4f117a) (w 0x1a7423986590c1a 0x344503897b0b16 0xe145678cab128a 0x2e409b80171fce)) (q (w 0x2584563801d044e 0xcc01c89fd1dd6 0x4da05cc087124e 0x2e41c1838b0206) (w 0xce04389270066 0x132a043c7b106f1 0x32e2ad80b98196 0x49c1a640df8d22))) (q (q (w 0x26f43c88fbe81c7 0x46602a8a868207 0x12dc16f81690529 0x12fc5cf4137896a) (w 0x3cc4de8191885e 0x70c19689608347 0x12fc4a289a9012e 0x42a088ad137a)) (q (w 0x1a6449389eb01ca 0x6ee327854d003a 0xaac0728a551aa5 0xc744f58a3f10ce) (w 0x1ae404b88b7117a 0x8cc4b081a316a6 0x193c38881bb044e 0x25ec34c8927005e)))) (q (q (q (w 0x298a0d1c54d003a 0x8cc25d89610506 0x2c644d48c25044e 0x1414461853d105a) (w 0x26f425f879116a6 0x27ac2a980e50002 0x14c094801d0d32 0x68e4bd89270346)) (q (w 0x8fc00e86990609 0x293c1b741bb8caa 0x11cc5b588891e42 0x154c4fe804901ca) (w 0x68c503823f0376 0x15344bd8927003a 0x68e5b589ea8093 0x22f45a98a0d008e))) (q (q (w 0x7434c8927110a 0x10da0e0c70d040a 0x6ec0e081950b9a 0x191c00e8699124e) (w 0x287c0d141958e1a 0xe8c1968cc9100e 0x654503866312c2 0x1243868205124e)) (q (w 0xd544d4404992f6 0x26f425f8f3d1fea 0x19244b0828301e6 0x7434c82e90cae) (w 0x3a2c52c4195847e 0x33244038a1f148a 0x198c4b08233065a 0x7434c89270e2a))))))) (q (q (q (q (q (q (w 0xe8c72d89608347 0x132a0d1c9270346 0x11c4b08a0d1dca 0x281c493801d0746) (w 0x11c0ca8712808f 0x1240d18a07047e 0x10d2023c97b124e 0x25ec11f801d0d32)) (q (w 0x1c8471489a88093 0x7452089fd183a 0x6564bd8047047e 0x3b9460e84e313f9) (w 0x11c11f801d0e36 0xb140ca41a392f6 0xa9c27041958346 0x70616b89a88377))) (q (q (w 0x6ec4fe8c1d0e42 0x6544de839f12c2 0x8fc02481a3141a 0x12600e897b008e) (w 0x2562ad8095168d 0x28340248a07008e 0x25841968096832b 0x1c5472d84a70c8e)) (q (w 0x6542ad801d0d32 0x11c4bd8049140e 0x26a47818b52808f 0xff420e8411141a) (w 0xcc4c94049803a 0xbba023c047032b 0x2ec449341a3970e 0x6ec3fe8b468377)))) (q (q (q (w 0x3cc493804f141a 0x3ce04a8a06809f 0x1c07e807f1d6d 0x56463f8af88377) (w 0x1c840d2819b0afe 0x1ec235415986aa 0x11c1f1815903d7 0x28820acc01d07fa)) (q (w 0x20d445e83ab1906 0x293412488231446 0xd540ac80d11eaa 0xff420889a90e42) (w 0x2d1424883511326 0x26f41f18343003a 0xbc20f6c047009e 0xff41d582b303d6))) (q (q (w 0x74390804707c6 0x27220f5c68506aa 0x11c02789bd07c6 0x6cc2b487ec8403) (w 0xeac1ed80bb0d16 0x9641598017140e 0x64c17a82f10492 0x131c78981eb0402)) (q (w 0x288c45e8a210d0a 0x27440688a4d033e 0xf8c0bc834313d2 0x1c84023804f137a) (w 0x7205dc355003a 0xc3c2ef41938d22 0x281a0d9c25905da 0x151c0f981b30326))))) (q (q (q (q (w 0xd0c3428f1303da 0x11c02789bd07c6 0x26f41f18343089e 0x1a20d9c047009e) (w 0x113c5ae82b103e6 0x26f41f183430cc6 0x7ae0f68047009e 0x349c13c8ed70a45)) (q (w 0x26f41a1828d097e 0x89c0178047009e 0x8c400188030462 0x38411381eb140e) (w 0x34c5268b5713fa 0x28fc541882d195e 0x6cc51088b71186 0x7b449389d111fa))) (q (q (w 0x562001c355003a 0x2ec00180e18892 0x281a001c04f137a 0x89c070819303d6) (w 0x2d5c51089fd01a2 0x288c45b8caf149a 0xd540018837106a 0x249c02789bd003a)) (q (w 0xf8c2aa819503da 0xe023804f137a 0x5ac0c58423002d 0xc6c1f1854702f6) (w 0x104422740bb808e 0xc4d480bb01c3 0x13c4de834307c6 0xd0c0704003808e)))) (q (q (q (w 0x13c4de80470796 0x281c3428c508177 0x11c00e877316a6 0x281c2a68e5a81c3) (w 0x28fc3db8ed7027e 0x47407088b71186 0x3cf425f89a504e6 0x11441b18527039e)) (q (w 0x11c1e583430822 0x249c06e804f137a 0xc4a281f9015a 0x7fa09fc04f137a) (w 0xd8c09f81bd082a 0x26f400180bb0822 0x230a05dc195009e 0xbc39088b7017a))) (q (q (w 0x5fc1d640bd86aa 0x233c4168839149a 0x4fe1aa872119ce 0x383404181af0345) (w 0x35cc04d81770cc6 0x12c09f840b0812 0x1dcc3428a0704b2 0x288472c89c71c7e)) (q (w 0x13c4de834315f2 0x251405d89a9008e 0x1382025c01d0006 0x281c1188f571dae) (w 0x39c06b89270442 0x10245268b5701ba 0x230c05e8a3f105a 0x22744fe804b116e)))))) (q (q (q (q (q (w 0x23f4019899306aa 0x11c14682d313a2 0x7405d89a90e42 0x12e5068003128a) (w 0x11cc28f8a671499 0x290c4fe858b01d6 0x26a40018945003a 0xcc4c984bf0176)) (q (w 0x13c4de8191140e 0x12fc219804b0ece 0xe027804b0ece 0x12e239845b0a39) (w 0x1d3445e8867110a 0x396c503801d0d22 0x1534075801d0b16 0x27f415384ca809f))) (q (q (w 0x19a2041c54d009e 0x154041806302c6 0x27f42a680030996 0x3832027c195009e) (w 0x281c37a888f1aa6 0x162c00d8ef30436 0x13c4f489d111fa 0xd0c4c980dd005e)) (q (w 0x11c00180331e16 0x7438d86b90c9e 0x19a44f58e5a8037 0x154506801b13fa) (w 0x5e400180630962 0x28ac02c401b924e 0x147c6d588690dde 0x13c34884730caa)))) (q (q (q (w 0x264c075801d0b16 0x52c574404f8066 0x6a041c0c30502 0x395433440bb85ba) (w 0x15400d804f13fa 0x2ec50381790962 0x2a5c02789fc8177 0xd9c09183990542)) (q (w 0x95c12c8017140e 0x4fe00d80470492 0x157c28580f51df1 0x1794027869113fa) (w 0xac43238663140e 0xd9c57f834500ce 0x4fc00e81790962 0xbc00d80bb07f2))) (q (q (w 0x52e02380331326 0x29842af85011c39 0x202402788b713fa 0xac43318a070bca) (w 0x19409f81790962 0x26a41aa801d0e42 0x6c05d83f91646 0x13e0198993005e)) (q (w 0x11941cd82a51761 0xfe4023804f068a 0x6c0198993005e 0xcf404c404f8176) (w 0x4ac027416b868a 0x319c0b5404f8036 0x5c13e82c906ca 0xfe409f814b009e))))) (q (q (q (q (w 0xcc4c9802f0176 0x190a00dc0470036 0x49c57f8b8b0c3a 0xcf40b583f908ca) (w 0x264c01783450686 0x6c4a280470922 0xb2420d83f8809f 0x2ee093824915ce)) (q (w 0xb1c1fc8da11641 0x187405d80171eaa 0xb4c04981e3024e 0x11c2488993005e) (w 0x24e027801b128a 0x26467c841907f1 0x48c0788f25058e 0x5c13e8b2e8177))) (q (q (w 0xf3422781bb08d6 0x13c1698da103de 0x264c01780930176 0x6c4a280470922) (w 0x18741c88c84827f 0x11940338197002e 0xfe404980bb0852 0x12444c9802f027e)) (q (w 0x4fe00d8945008e 0x26447784cf09fd 0x10c15482810b22 0x3d5412b806500fe) (w 0x2ec09f8b8b002e 0x12444c9802f0126 0x13c00d8945008e 0x232452280e08087)))) (q (q (q (w 0xff42358ce700f6 0x151c0e1844f1352 0x283414082831b42 0xb4c01980631e16) (w 0x6c4a28003008e 0x3c2a00dc043124e 0x11c019801b0686 0x6e02189270006)) (q (w 0x29ca027c0550cd1 0x16d44fe804f0882 0x28341a18e0d140e 0x7401980631e16) (w 0x10c4938003008e 0x156c6af40038036 0xe6c1cb821f002e 0x7a4093841b16c2))) (q (q (w 0x11c25b8347067e 0xe7c4de83a3124e 0xc4b080331326 0x1e4420e84568037) (w 0x14c11b89d68087 0x6d46738c2502ba 0x2a0c41681d7075a 0x26c45b88c3106a)) (q (w 0xff42358d8d01d6 0x116422b89fd1b42 0x1c8401782d31482 0x11c25589a906aa) (w 0x283400e83a3124e 0xe7c4de801b0086 0xc4b080331326 0x12ac15a89a8809f)))))))) (q (q (q (q (q (w 0x741d18927008e 0xcc4c9839f137a 0x2512031c00312c2 0xeac6c682b31ede) (w 0x233c4648839148a 0x2940248ccf0d0a 0x1c844fe8063140e 0x11c25589a906aa)) (q (w 0xff450683a3124e 0x10c027844508d6 0xe7c4de801d0036 0xc4b080331326) (w 0x18e153845c8093 0xe8c4938065952e 0xc4b080331326 0x8e477284e28127))) (q (q (w 0x249c0248093140e 0x6c0218a0d0746 0xcc4c9839f137a 0x12600e800312c2) (w 0x328c238815f07b5 0x75c7d18cc50456 0x35c41a8a83110a 0x309445b88bd01ce)) (q (w 0x8e43488773060a 0xb4c4f489d111fa 0xbc0018961008e 0xcc4c983550e42) (w 0x281a049c647003a 0x249c54b809300c6 0x264c00189610746 0x15408140638066)))) (q (q (q (w 0x156c11c8a07094e 0x3ac461882d184a 0x368403189fd1b1a 0x28340278049089e) (w 0x7425589a90086 0xe8c493804705a6 0xcc4c9839f137a 0x6e00d800312c2)) (q (w 0x15404a855b1f7d 0xcc4c983a3124e 0x129a021c00312c2 0x7e42358043029a) (w 0x26f41d189270036 0x25840198993073e 0x2ffc04340438006 0x8e434886570093))) (q (q (w 0x162c0758043140e 0xe7c00d8b45128a 0xc4b083a3124e 0x10e00e80331326) (w 0x26a479e83c10511 0x27f418484bf00c6 0x2d1406189450086 0xe8c49380470036)) (q (w 0xcc4c9839f137a 0x343a00dc00312c2 0x10e023819b038a 0x1ec00b83b903b9) (w 0x13e023831b00fe 0x11c00085511379 0xd54390889d128a 0x6c4fe80331326))))) (q (q (q (q (w 0x36c7b34063803a 0x36dc079408796ae 0x18c493800312c2 0xcc4c983550e42) (w 0xe6a031c01d0036 0x174060827307fa 0x22f408e81e11442 0x288c0a08d27106a)) (q (w 0x201c4648d2b1046 0x35442c385810fb6 0x345c07284751812 0x264c0178355113a) (w 0x153c02f865b0066 0x25844f489d111fa 0x74390801b0006 0x27f40318a0d076e))) (q (q (w 0x196c27d8b288127 0x281c0498927014a 0x35cc41488511b6e 0x2a0c0da82471a4e) (w 0x216c0438823106a 0x283401783550036 0x1c846b58e3f11fa 0x18c1a7800312c2)) (q (w 0x27f400e80331326 0x12043c9d113d2 0x203c1fe8a4d01a2 0x196c46180bd105a) (w 0x25146d081ef010e 0xcc4c98355113a 0x11c16989d111fa 0x1c8400d800312c2)))) (w 0x28341db89bd003a 0x24c49389fd00c6 0xb 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,1835177),(2,15034122299),(5,128657491853445),(6,1058471819668267181),(7,1657385142991585297),(9,128657491853459),(10,128657491853475),(11,123156175143044),(13,1835065),(14,1835132),(15,17181950017),(16,76776087569268418592219177),(17,1148453642865803289),(22,127241951433774327643832325),(23,974901),(25,1835189),(26,9224403478279982850221),(27,129359674871228040349032484),(28,117110606307481),(29,75565833678725352730763421),(32,140202028212381),(33,39216769640544109860886863295657705612),(34,1040449),(35,1835180),(36,309517654655852345187541221396),(37,107606942294677603977175060),(38,125906229338245),(39,554658799937940701240834105485),(40,37782769240618845543481385),(41,17181745254),(42,1630311),(44,1603350193599430724),(45,69293716905446713819922045414892871686),(46,10920940896786378440721),(48,8052879203663587305158079456419846),(50,15369674905),(52,83572548509828),(53,92368641532036),(55,7859177766045600620608),(56,14765695172),(57,589386341053199520841767007741374208639000),(58,15385147564608570368041),(59,122606016749714),(60,547231461933678811951114969221),(62,4624867288895605745295073609990277),(64,959372284820365376),(65,7121235938906043850905),(66,14942214005766452543494),(70,23575750731575332442406921),(71,983017480915965245561606709254),(72,229256563998821),(74,17114636441),(75,4686036004056255488048),(76,11678236816),(78,8412724196292767948825),(81,139652205051969),(82,15369183334),(87,118759202431124),(89,1603336998385721385),(91,1130529414847176891),(92,65288229821696223090540629),(94,63307059474781241594218370960810409990),(97,106114550341785),(99,864790644525801536),(101,51082761145413971582091349),(102,9445881521093827756134),(103,12752036003),(105,1387139475112665107),(106,729663412841750553),(108,1148516865388519449),(109,1387155418232823827),(111,6235688616383071617109),(113,7969750132551526326416),(116,8412580083309285474341),(119,1703885825068828578298268649308164),(138,9335183030712350212309),(139,1148510823913103385),(140,118761349914727),(141,37782769249650783809732628),(143,14294949957),(144,108312969625746),(146,11342651539),(148,15369789542),(150,9482765981153552236597),(152,123157853134980),(154,562999987106652180),(155,8117436689976502100125),(156,69218862436267560658968708),(161,732918538042254847462787588121),(164,309516445619190110690195308569),(167,17047486529),(171,114857251049329201851498560),(172,554655475318023667431510597685),(173,28683385836118142332270315980964047803659843584004),(176,8412674679791175237764),(177,9371977436918919635142),(178,1058471820607840434),(179,8412688192241204084884),(181,97318390276254),(182,1053965472939810973),(183,140751985254502),(185,1139548707320176758),(192,9335083944373252522048),(193,959354692231700628),(198,125907236061286),(202,1835060),(203,779215655207682184),(206,15237983452230778151013),(207,4612100382032457539604),(208,9445602263834016719001),(213,1153027619291398288),(215,1058473471150235812),(216,38388006855146403896139805),(218,945881095376892777165056524319),(219,16040419431),(223,11400380600668360351776),(224,140202766180410),(227,815243901531218023),(233,11806208973589243486237),(235,945881095376892777165056524335),(237,11363649245406799765549),(239,517282369375152200151507230492823107379206),(240,193137990638882247014594248710),(251,11678179472),(254,99517413531796),(257,107603769666379853054386229),(261,14295810198),(263,77380661150601154896740455),(265,309517654618958853191831330836),(268,87971199107208),(273,15237969980464894525543),(277,13134568226422339739683),(278,208915598639149),(285,1523770),(286,125908377051289),(288,14295670937),(289,15975429841075831193642),(290,105565264224320),(291,2150158270771006118236879430336518),(293,8560320691075139526788),(294,7084401007450525270044),(303,1441240395807129648),(308,419265095566424337983878069804341680799748),(310,140750373781528),(311,89464310932989713259479065),(312,137453047668838),(319,141302278135934),(321,11342766182),(323,11208515686),(325,783718705347706983),(334,1148555358832697534),(339,14295441511),(343,815243901799653479),(347,7969754636150751019153),(349,12544348970109601751108),(351,66498779238551853317988485),(358,8744788135112649056320),(359,17114341529),(360,15772442726),(363,17114292377),(369,111230657517445712055894064),(371,13288915097),(372,37782916828106973314981924),(380,108203214755541699262816303),(381,28134776337526474407903312349213437034445483933702),(384,881503981245039526144649830436),(389,1044959371652808806),(393,8634067138275356352716),(397,102815948365981),(399,1153061708111528111),(401,9445881512850980585650),(403,7969952822024025219219),(405,118757994471557),(409,11806208971938969395217),(413,1582186420220897410657437207363590),(420,1031441424804249753),(422,7969750132551123648656),(423,208915598630997),(427,1896084169378512964),(428,1071984269830963302),(438,14295572630),(440,959370086870974597),(457,8080646790668832940085),(462,208915598581837),(472,9371977419324921290915),(474,118759269597337),(475,8523522113),(477,1126002722790940816),(478,855787295844155546),(492,13577366645383625023529),(493,11585104749883287748634),(504,584366036150313937223810293917),(505,9445881521096176812176),(506,1071980969417031782),(514,137454323122339),(515,9445602263834016719008),(519,311984466277949301900057903110),(530,131407344418919),(536,37782916774056632907096084),(554,77380661164111403284799648),(558,15638241382),(559,15235047526),(560,959366238043398301),(561,140203772993638),(562,17114325136),(564,116009349562500),(565,12953575568),(571,140752858054758),(572,8117540287063797285021),(573,1053968221517553861),(577,1603346895064113193),(578,1053962173800874181),(579,1130495875447152743),(580,129757741351014),(582,3969995450129125533705715962815197705874382854),(583,8449473576404305895488),(584,815246651652546713),(592,1017936126030790834),(595,15369699430),(596,17181253734),(600,11342676070),(601,118477608307068424572575750),(602,7121285482900595490973),(603,106114751766686),(607,17248010304),(608,8560307183025976033382),(613,14496899174),(614,128452353245149422426816524),(616,1153060605781188768),(617,94019519832167),(624,117109331009638),(625,14295441510),(626,1062977070777794662),(627,13577290084189959725097),(628,8449581680388623073428),(629,1153061708111528038),(630,104464947265638),(631,6247611080734191458175028751048724),(632,139101174456489),(642,1144040213662187622),(646,9224227824150619947111),(650,7859128216003466666008),(651,37783433323425292645736530),(653,842265500167880807),(666,97867877498982),(675,106114550341789),(680,140200685969565),(684,106114818883728),(693,66498890031626628634001540),(694,4686036001857164673069),(695,124826092304153396034289690),(697,869292046204321945),(698,106114751733918),(701,959382731254734996),(702,65289853522529363233710237),(708,8117540287063797440674),(711,262471399174598936929398964252),(715,9261296970277639069883),(716,1153027620096811165),(720,12080119860),(729,9298226489421435977940),(731,589382020818824304621360016271662265901062),(735,14899912807),(760,14647192232167689969698),(769,11806208970289970487328),(771,8707894651364685750405),(788,14294949909),(796,38388006927212796845596708),(827,8744815141316982169778),(835,11363487112521276825641),(838,13134563722822712401961),(863,4685954936512707018802),(869,990910679573217413),(871,628940037776913478527738871934),(874,65289041676625739242455173),(875,2398355981899552628777),(883,125358822457447),(893,15385134061506068627506),(939,15237582619218283315238),(953,208915733127269),(954,76775128338643663489106083),(974,1053962173800874068),(980,14610172612439680614406),(981,12949911596012417368068),(983,1582216129874555527191914881269764),(984,93394131737694472273362980),(985,3481897),(989,128108406833255),(993,126033542186047456325828627),(994,14462598659850004201478),(996,208915733127260),(999,125906632220845),(1000,886400735498763035597200678959),(1002,9445872493554614640766),(1006,3449113),(1012,14610226662232278917138),(1017,3547421),(1019,3481959),(1020,13134568224772870971428),(1028,208915598884965),(1031,3547433),(1032,3219755),(1038,3481901),(1039,3547437),(1046,3547445),(1050,3383611),(1052,3547451),(1060,3547457),(1062,8707732492637753811089),(1064,3481969),(1065,3514697),(1068,14499618272979467206722),(1069,14610298737421724516418),(1075,3449173),(1084,1144003375592931454),(1090,3449189),(1091,3121509),(1094,124825944802264998271008806),(1100,864780198695960640),(1101,729666712316706840),(1102,37783433251347905049411613),(1107,954852191243370580),(1113,38387896264763852340985897),(1142,9408708775686597656730),(1146,140200350539946),(1167,14647012061241271173124),(1179,7121294495048188510236),(1209,1126029114828538034),(1223,75868766168444007664091299),(1239,1603340847884836949),(1251,208915598516253),(1257,67701543152012896275398660),(1261,1130524467246309524),(1269,15034163284),(1271,1391648021737144345),(1293,1441187619047669805),(1295,3416373),(1296,208915598770235),(1297,3449141),(1299,2150158270771006118228631549427716),(1301,3481957),(1302,90673421260580225223573545),(1308,2097305),(1311,3383655),(1312,17181614233),(1313,2097365),(1314,3416445),(1318,1387141124581662740),(1319,3514709),(1321,309521886043754398440942379028),(1328,15237560108916392214578),(1337,1900757),(1339,137454121820338),(1341,1441187617638162457),(1344,12752167062),(1345,3383679),(1346,97867340628112),(1347,118761350283417),(1348,12752142489),(1350,117110606307475),(1354,118761551610006),(1355,15571001497),(1358,37782916774043986577195040),(1361,120960574963860),(1366,2150158270771006118235229424582662),(1368,77380587539286137454952612),(1369,12617949348),(1373,141301472280660),(1374,1157524068602740788),(1379,103366240968851),(1380,1139516820744978580),(1381,14020088513050138288157),(1382,990912329042010260),(1385,103366241099939),(1386,3416421),(1396,106114617516182),(1401,11342733462),(1404,208915598639163),(1420,12953542806),(1430,99517413433497),(1440,15385147558008480768020),(1442,88521223381056),(1446,11585127269531094761514),(1449,208915733127276),(1450,13134644787066249322537),(1451,1387141124581662756),(1457,8449599696438547857613),(1458,9445602264932320223377),(1460,208915598639181),(1461,11363577186163292930073),(1464,470474041341850409802881228946),(1468,11946737817),(1469,12148064406),(1474,16980598910),(1476,71334187369106840803901597),(1477,12752068771),(1478,9335097462319832735908),(1482,17248010364),(1484,84627943571740694122012692),(1486,140754535039000),(1487,17181745321),(1490,16980385945),(1491,9335178527112722489501),(1495,1053962173263904832),(1497,1603340847750488100),(1499,37783433336941039330172948),(1501,139652540383256),(1506,9335083931726721204393),(1507,3449129),(1508,257511175282179366483094929416),(1510,16980443329),(1518,9371810779537410039833),(1521,1031448572636504228),(1522,9371995421074818834541),(1523,4612235516962534981680),(1525,2097377),(1530,11363487112520337137684),(1532,255045572327589054522597621764),(1538,16980312257),(1540,217894373831281602579136675848),(1543,4612235518062315241520),(1544,89464237146016167670128648),(1546,118761551593620),(1547,37782326460230224478380057),(1550,563017030409297956),(1554,1387141124380196884),(1555,959354691829006472),(1556,56826413396899792099238028),(1559,14295400541),(1566,104465551450281),(1574,193132549993065123368197554182),(1580,8670825501388973645981),(1582,122060287819929),(1587,11946737823),(1589,124829560814476053739004005),(1590,38388007008281438832091216),(1591,71032730632416633300484259),(1592,8080529691580627828893),(1593,9224227824150619988131),(1600,128657894621388),(1603,983017480915924713164960333830),(1610,1139548708125474840),(1614,1053962173263740972),(1617,2150098839976533167854894152990724),(1621,103366241132707),(1625,881516070392483130608086884372),(1626,118759269539972),(1627,11400340065522666471449),(1628,1053962173263806516),(1629,141304223744064),(1632,76776124651994072762384510),(1636,10920724719606218129433),(1639,1720444884832018494),(1651,1720444883556614203),(1654,864790644794064940),(1659,14564196416),(1663,1153061709118161007),(1664,1720444884832018526),(1666,19647221536769141228437524),(1681,1053962173263708200),(1682,846776247359053957),(1683,1720444884563222575),(1687,9335178527112722612397),(1688,11806208973589243617321),(1689,11806208973589243486233),(1690,105793553430140524098207764),(1695,12617949332),(1696,1139514621720789020),(1703,105564659392553),(1706,1441187619047669801),(1711,972865490711134341),(1713,9408695264887715373203),(1714,12953542695),(1720,1441187617638129681),(1722,628911625031406149845175746576),(1731,792726454156722215),(1732,85837127659277656353087508),(1733,792376530320781444725915140127),(1734,1711436583582261277),(1739,37782178872757490272149529),(1741,12148048020),(1744,1008912432087007260),(1745,4612235514761900826665),(1752,99517413490845),(1754,37783433354930696478933028),(1755,37783433323405499087339561),(1756,4612235518062315241552),(1758,37783433336941040000933929),(1762,4686036005156035559472),(1768,8412706208291128754380),(1772,103366643851412),(1776,102816485318825),(1778,14899912902),(1782,1445715960774066224),(1783,1333101226581327897),(1787,12147916837),(1796,2072801),(1797,25691739940864296982224921),(1809,120960776315076),(1810,118761551593565),(1813,125359024021636),(1817,3434420939639462207996009697555111797843869700),(1819,314470320990737138909272211462),(1821,118761551609951),(1823,25502392427),(1829,454910295165706265),(1833,17114529985),(1834,140202028310681),(1836,208915598630941),(1837,15369699497),(1839,76472380379406792505098386),(1849,14765695124),(1851,983017480915924713164960407558),(1852,107598382910851808959569961),(1853,881506399096678750455733854244),(1856,1148541614534836422),(1858,119686534126683053747314694),(1859,972864940955304072),(1860,972865491113812104),(1867,108203546859985970909691942),(1876,1441187619047645225),(1884,864783497632882741),(1892,1715941283929563174),(1895,9445881521095975379103),(1898,8412688192243149996164),(1903,1157541660788949056),(1904,105565129834560),(1906,572025879065829412),(1912,129207918698628),(1913,37783433264874648796110873),(1916,4381527900319562712592897033412706),(1920,9371761233896812986494),(1923,6567612916119666204720),(1930,563017030543646756),(1931,99517747994645),(1934,534854477731978012912031408226),(1939,16980287681),(1940,1603338098971156525),(1942,9445872506201146138781),(1946,1153060608600219836),(1948,37783433323425291303297065),(1949,12752216230),(1950,12953542822),(1951,12544240882069076066324),(1956,1144042962843959422),(1958,169882935984220),(1960,92369782382724),(1962,1008895387510186133),(1971,119988322805682997972582406),(1976,56826413396900891879309452),(1980,37783433323401100503883788),(1982,1058449279075770522),(1985,14765694997),(1992,12544200349672429264915),(1998,1153060609606656188),(2001,13134644787616005259300),(2003,11363446580124294914068),(2006,123156577132593),(2007,810740296265924657),(2010,13614269152277721628763),(2012,1393962645664533123203868924180542559697051654),(2014,1125997774250328196),(2018,76772397923236444388106281),(2020,869294244891959449),(2021,138004749836462),(2026,9371792765691542839422),(2033,102816485187737),(2045,99516809420947),(2047,9371761230047717007486),(2048,983017480915924713164624674820)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2216610 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x151c25b841308a1 0x18e1e5840703ca 0x2e2403f8131009d 0x13e02383cb05ea) (w 0x113c5a2809d124d 0x16cc64081370d56 0xc3a08c5918e2 0xcc4c983cb003a)) (q (w 0xedc4de80470822 0xd8c00289a913fa 0x3a5a043c0051352 0x11b4503818d0ca2) (w 0xdec28e82270472 0x3cf4416886704e6 0x2d0446188bd111e 0x2b2c37b86f90127))) (q (q (w 0x25142c5889d01d6 0xc4b08685010e 0x1c6c00289a90036 0x27f41db89bd003a) (w 0x21e0198993005e 0x1bdc37c80930f91 0x25842c5889d01d6 0x144d4801b0006)) (q (w 0xedc4de801d0e36 0xcc4c9802f13fa 0xc2698f3c8127 0x27f41db89bd096a) (w 0x251402380051352 0x122404e40bb8126 0x66c7aa89270176 0x12d4226816905be)))) (q (q (q (w 0xf2c001804f096e 0xc6c04380331326 0x24c023894500c6 0x26a44fe83b7137a) (w 0xb6c25a404f800a 0x18c1f8844e80c7 0x24c4a28411009e 0xedc4de83cb010e)) (q (w 0x144d489fd008e 0x1f403c8042809f 0xf2c00183f1034a 0xf4031826100fe) (w 0x23d2021c04704ca 0x358c00b804305ca 0x11c1e5841718e6 0x26a40278a0d0e72))) (q (q (w 0x12dc7b84043800a 0x18e1e581e50a8e 0x1e61e584b505d5 0x18c170879108a9) (w 0x5c03f804300f2 0xf2c20b8c731ac6 0x11c0278a0d0e72 0xeea031c0051352)) (q (w 0x11c0218063109a 0x26a40278a0d0e72 0x1ce41f94043800a 0x144d4804f141a) (w 0xd1c0278a0d0f22 0x144d480470582 0x1f639c8ece80c7 0x153c02f84311811))))) (q (q (q (q (w 0xc4b082f50d0a 0x26a42c583cb0036 0x740318047000a 0x10c4a289fd01d6) (w 0x1a4432b87b0810f 0x89c1328b6b140e 0x1f40ff80ad010e 0x11540e780c3124e)) (q (w 0x105c00d800312c2 0x27f42c5804f141a 0x144d480470582 0x10c4a2899300c6) (w 0x13c5068791003a 0x1dc14e40638066 0x1ce40038063077a 0x283420b80470796))) (q (q (w 0x10c00289a9009e 0x1144027827e8087 0x4c44768171096e 0x105c6398043002e) (w 0x13c50687390796 0x5e02380051352 0x321c7b380ed2001 0x283400281c08087)) (q (w 0x27f40008927009e 0x16a002c017137a 0x154c01d4017948a 0x109c39c8005008e) (w 0x29ec16b8926809f 0x13c4a280171086 0xcc0228993141a 0x744f489d111fa)))) (q (q (q (w 0xce001801b12c2 0x74c2db88c303bd 0x13e00b88431a62 0x274447e8945032a) (w 0x6c001896113d2 0x16e00e80331352 0x1060028041029d 0x18e1aa87211f71)) (q (w 0x291452686290e8d 0x1c840028843143e 0x6c02d80411326 0x1f601989a9003a) (w 0x1884240806b184d 0x159c49386fb0bc6 0x9a42c7809b1ae2 0x89c11486850d2e))) (q (q (w 0x1d1c3a280d1004e 0x29145268b571c7e 0xbc0bc8511143e 0x1c841aa8db7140e) (w 0x18c20083ff000a 0x258402d80411326 0x73c47e89d113d2 0xc7d6807d0886)) (q (w 0x6c00e80331352 0x6c7c18a4c80d7 0x189c3714087800a 0x17c404280a700ba) (w 0x84415e8813102a 0x208c41a8a6107b6 0x15a42b3865b010e 0x1d142bf86970b1e)))))) (q (q (q (q (q (w 0x11c1698e3f0e8e 0xbc0bc80050a22 0xffc39083551b6e 0x27444f480630802) (w 0x3eb403e844311fa 0x1ac45088070036 0x26a402d80411326 0x7400189610066)) (q (w 0x129c3138a60810f 0x1742af80bf0dc6 0x29c49380ef0cb6 0x9c11482691ae2) (w 0x230c4168a4d16ae 0x201c4508087116e 0x100403e844300d6 0x36dc503806307fe))) (q (q (w 0x1044c9802f06aa 0x26a4390805b02f2 0x274447e8fad0066 0xc4b0801d13d2) (w 0xce00285110036 0x36844a28159089d 0x11c1698033137a 0x328c12188ce8083)) (q (w 0x1ae420586bf0ede 0x249c0698551141a 0x69c25b8041168a 0x11c16989d111fa) (w 0x9c0178033137a 0xd545ab89450452 0x34400189610e42 0x16e00e801b149a)))) (q (q (q (w 0x1a5c3448fb5144d 0xcdc27d80970dc6 0x9c01780d305f6 0x17635c86510452) (w 0x7bc0c184b70081 0x1544506805d124e 0x11c4f489d111fa 0x2d5c4a28033137a)) (q (w 0x344002800312c2 0x17600e801b149a 0x328c5a6405b80b6 0x2f44678e3f1072) (w 0x1544506840b199e 0x23f402d80bf00ba 0x26f402382d313a2 0x251411480270066))) (q (q (w 0x2584390835516ae 0x7400d8a4d0006 0x75c2a88a0c80b7 0x1c8402388351506) (w 0x157c743405d803a 0x9bc14d892700ae 0x10425b805d100a 0xbdc19282770a8e)) (q (w 0x26f4002804700b6 0x3441aa802f0066 0x2584328801b149a 0x3a020c9450006) (w 0x339c20589d3066e 0x395450686b91a4e 0x35c45088c9124e 0x1944020801701ba))))) (q (q (q (q (w 0x144f489d111fa 0x9c0178033137a 0x6c5ab8229149a 0x3e0018961003a) (w 0x3744a2816d1ce5 0x11740d78a97124e 0x3c52680d1008e 0x1c841aa8db7140e)) (q (w 0x6c5ab8227000a 0x3e0018961003a 0x9cc24e848b0615 0x17c66482990db2) (w 0x139454b846d124e 0x4a4244845d044e 0x196c34280050036 0x58a00bc00312c2))) (q (q (w 0x14444f58a430f22 0x5c02a89bd000a 0x1ecc45e80178e8a 0x20ac4148a2310a6) (w 0xd546db8a07001e 0x6c00189610e42 0x3b92007c01d0066 0x27ac0b140278472)) (q (w 0x10600285110916 0x203c5228853002d 0x18c444a888f1126 0x1ae40138a070082) (w 0x7401787670e36 0x359400189610ca2 0xcc4de800f1352 0x99403f8078802f)))) (q (q (q (w 0x1441de8a0700ee 0xd4c098836b036e 0x105c1078781053a 0x5c50684bf0e72) (w 0x26a41e5801b003a 0xcc4de8047001e 0x3e00189610ca2 0x1400bc45d14e5)) (q (w 0x8e41744005801e 0x281a007c6910cae 0x258400e800f000a 0xe0ca801b0006) (w 0x2862002c3cb0341 0x1a94660401b801e 0x11e200ecf9d0ec2 0x452013c31b0afa))) (q (q (w 0x1e545cf40338aa6 0x11e02289b68083 0x27e2028ce090005 0x2fac3c78799008e) (w 0x1e3c00140478006 0x16e2ad871300af 0xa02ec7990005 0x3a040014063974a)) (q (w 0x1de2ab800280d7 0x1c4403cc7930005 0x1fe3cb800280fb 0xa043c55d0005) (w 0x16a400140938ac2 0x2760fa8002812f 0xa053c1f10005 0x169400140ad8b46))))))) (q (q (q (q (q (q (w 0x2f62cf80028177 0xa05fc5d10005 0x170c00140c18b8a 0x3862e4800281af) (w 0xa073c5d30005 0x13f400140ed8b8e 0x3ce2ea800281df 0xa081c5930005)) (q (w 0x79c00141158b2a 0x4c60fd80028253 0xa09bc5e10005 0x176c001413f8bae) (w 0x45e09981168007 0xb8a0a5c7270369 0xe8c0a1414d8c9e 0xde34880368287))) (q (q (w 0x1d920a7c655176d 0x1dc38940bb8176 0x4fa0b1c07f02b3 0x3742001c003016a) (w 0x9747fd40b58a0e 0x2454000896e82d3 0x5c61278db082db 0x3dc07f80011136)) (q (w 0x5de07f816d0212 0x22620bdc5770941 0x5dc07b810902e2 0x397a07bc0ff02da) (w 0x3e9a084cd3f090e 0xe8c1968233196e 0x114793889882e3 0x4c00a800b02ef)))) (q (q (q (w 0x4420bfc6210d4e 0x16ac298411182f2 0x1cbc37f803d0016 0x540bb41838e62) (w 0x11ec0c18b850026 0xca0bbc72f0e62 0x11ec0bf81770b56 0x2e14398872f0dfa)) (q (w 0x5de02285a08067 0x11fc089417f970a 0x121c3108173175e 0x366c3a983e107da) (w 0x1cc439786fd1566 0x2e1438580450066 0x5cc3a8805282e7 0x2e7a0b9c17f1566))) (q (q (w 0x198c5c6417f957a 0x5fc5e28183975e 0x1c0437e874102e6 0x2e1402287310e5e) (w 0x1cbc37e818282e7 0x1045c280450e62 0x5fe3a881588083 0x1d043ce8edf1561)) (q (w 0xcc398872f0dfa 0x60e0bf8b85008a 0x1212096c7950259 0x1bf4310876509aa) (w 0x4b40bf87310e5e 0xcc5c2804502e6 0xe8c65b837882ff 0x28e464a418b81ca))))) (q (q (q (q (w 0x3274119832d0316 0x5fc35386a91a46 0xd540208183025a 0x1ccc022823b02e6) (w 0xcc5c287310e5e 0xedc5e688988083 0x2c00a80330f3a 0x10430b86a70026)) (q (w 0x5ce3978731170a 0xa2a03fc07f0175 0x11c20740bb842a 0x60e0238bf882ff) (w 0x216a0c5c0470f51 0x11c0424191808e 0x64e02387c4810b 0x163a0cac04710b1))) (q (q (w 0x11c556419b808e 0x68e02381e08343 0x38ca0d2c0470f5d 0x11c19d41a7808e) (w 0x6ce0238c4c835f 0x2320dac0471d09 0x11c259408d808e 0x6ee023848c836f)) (q (w 0x56a0dec047144d 0x11c123415b808e 0x1ce02380728383 0x562023c047009d) (w 0x2e14022804f825a 0x28e448a41c38066 0x2e140e18176838b 0x2b1c084805282ef)))) (q (q (q (w 0x3b7c4538f2d07c2 0x1cbc3a0879d1376 0x1140b980330e62 0x5dc1298267170a) (w 0xf8403f41098082 0x25c049811280ff 0x1c4c3b2807f0026 0x1c043ca8ac907c2)) (q (w 0x5cc01987310e5e 0x70e020817704ce 0x1140208177091e 0x130438a41d3970a) (w 0x2154407829704e6 0x186c245846d093e 0x153c0e9845d0a0a 0x353c32d891b00be))) (q (q (w 0x1bf408481c3018e 0x89c019872d0e02 0x98c5c2804502e6 0x348a019c04102ee) (w 0x5dc019895500fe 0x1140b987310e5e 0x198c03e4033970a 0xd6c38440338066)) (q (w 0x25a444280b28083 0x162c11680b9117a 0x1f634a8b950126 0x1f44a680ff1b35) (w 0x307439089b080ff 0x1fc4a682271fc6 0x2b4739407d80fa 0x2e61d483f700ff)))))) (q (q (q (q (q (w 0x2e44d8835d02cd 0x1f45028039020e 0x10bc03c8b950126 0x260a03eca1305a6) (w 0x363411689b10f9e 0xf644c140b98b16 0x146421684970f9e 0xa1428080ed0a3a)) (q (w 0x2de45438a8918ba 0x22f445f886710a2 0x3fc4a6858b0172 0x1c54323838701a2) (w 0x28143898b9512d2 0x13443c8253047a 0x24c72d84a7055e 0x24c253805506b6))) (q (q (w 0x3740b840b9885e 0x2f40818f48818f 0x22604480e281db 0x1e0a071c39f001d) (w 0x1c8452940ff8182 0x59e1f185988213 0x355434886571bd9 0x3843c14171866a)) (q (w 0x57c0de41738856 0x1dac2b7415d82ba 0x6940ad815d0b0a 0x349c012814b1c6e) (w 0x371437b86f50142 0x1a3411583010c1a 0x368c6de8f790906 0x1a5411a832d0cae)))) (q (q (q (w 0x9654188350e36 0x64a04ec09d0131 0x1dc2a140a185fe 0xd941b388788297) (w 0x3f4078887882b7 0xac014837a81e3 0x13412588788053 0x5a412e85110cc6)) (q (w 0xac1a48a048057 0x41c6cd402b84ba 0x13412d8160809b 0x13601581070af6) (w 0x32a07ec1251e01 0x28644c1858b0d3a 0x3f241f083dd129a 0x1340158a051426))) (q (q (w 0x28e2065c0fd1faa 0x32c4e2802b00fa 0x28642c580de8197 0x260c24883eb129a) (w 0xac5098fd50196 0x21e2015c04d140a 0x2a345698f0106e2 0x11ac61e8558809b)) (q (w 0x37e25f81588197 0x1c844c18de11361 0x22f421f8809065e 0x16444588851092) (w 0x150c05f8e2308da 0x290c283855307fa 0x12c45c585e500aa 0x354086894d03b2))))) (q (q (q (q (w 0x28146cd810f01f6 0x37c015892f0002 0x3f41d88a1281fb 0x366c08780fb01aa) (w 0x4502804d085e 0x136015892f01be 0x3c042858553064d 0x37c0008a05009a)) (q (w 0x290a026c02b125e 0x37c0008a05172a 0xae026802b125e 0xafc23c850b10f1) (w 0x3f61f4808708c2 0x2b1c6928cab10f1 0x57e1308d9a824b 0x5440af812310f1))) (q (q (w 0x10b20afc0931ffe 0x2a045bd83150112 0xe1c015842f028e 0xf440af835f049e) (w 0x552044c093024a 0x73c04980890256 0x253405680fc8113 0x22449780a303b2)) (q (w 0x743af4089839e 0x2b5473d401d970a 0xf844ce40fd943e 0xd04061415f87aa) (w 0x5a649b899c82c3 0x5a60b483c90499 0x11a20bbc4650f05 0x141c03541938a16)))) (q (q (q (w 0x156c1da406b810e 0xa8c2b941a58106 0x156c74441a5834a 0x6f62ba81e9034a) (w 0xe3422b870d02a9 0xaa41588083071e 0x2a240d2c1a5037a 0x19c38682b0837b)) (q (w 0x6f60de846b088e 0x32a0e1c1a516f1 0xa04061812b056e 0x32e0d281bd0386) (w 0x262041c1610105 0x32c093839116ca 0x6aa093c1c30502 0x20c06580670546))) (q (q (w 0x49c04182190386 0x19c235839a8107 0x862041c083053e 0x4ac57480830186) (w 0x30e101899a8107 0x462065c0451335 0x4ac54484ed0e0e 0xe3454241198ab6)) (q (w 0x4ac6af86d50262 0x552093c0930232 0x3172033c0670262 0x19c04c81cd00aa) (w 0x32d45bc82810506 0x4640958093024e 0x4661ad853480cf 0x22147d18f170095)))))))) (q (q (q (q (q (q (q (w 0x8ec6c688bd10ce 0x4944a683d10b16 0x1f45ca8983165a 0x284c239865906b6) (w 0x9045028a390172 0x221c510407d92d2 0x17f44c787088173 0x3e443d58d34824f)) (q (w 0x58676487728263 0x22f440f88850049 0x963b988b71186 0x1744c1804512dd) (w 0x303a0d2c1c500ae 0x1aa0d5c71d0d6a 0x6f623b806b80aa 0x25e44c180571485))) (q (q (w 0x1140d2813302da 0x1740ac416d92de 0x1c4a0b6c16d034b 0x117427241c380ba) (w 0x69e6b881a6838b 0x396473b8e3f0321 0x2a40d741cd938e 0x202463588b68153)) (q (w 0x1b7405486da835f 0x1c7438f81908153 0x75e056813683a7 0x290a0eec23f0c19) (w 0x3d440a941df80f2 0x4a404e415182a2 0xcc04b8ba6813b 0x4a618387d0812f)))) (q (q (q (w 0x5b2061c0c31425 0x1ae4054415387ca 0x246048884283c3 0x1e0c35983fd02e1) (w 0x24421d41718efe 0xff421389850e42 0x2464c380451336 0x78e55e80451729)) (q (w 0x17402b80cb130d 0x7963dd84e28197 0x1c4a0f3c3cb02d9 0x5da0f1c07703c6) (w 0x5de06b81030006 0x156c4c88001122d 0x7ae4c381e98aa6 0x2744248a7b1269))) (q (q (w 0x3bc36e81371152 0x1acc23180cd017a 0x5dc3c080e11972 0x254432d899102e2) (w 0x78c04884eb0d22 0x1eec4ca80d91f5e 0x261c08b80010e1e 0x212412f8136813b)) (q (w 0x2f9c05e88c309ea 0x1c6439b8cb91012 0x1a4404884eb013a 0x3ebc4c880d903c6) (w 0x1eec4ca89510cb6 0x261c08b80010e1e 0x244035845c8123 0x261c00089910e1e))))) (q (q (q (q (w 0x394c4c381e90196 0xb3c48b406b80ee 0x15c38981eb00d6 0x1bd41ab88bc80d7) (w 0x1c6c34885170e86 0x59c0b6409188e6 0x1140e18986813b 0x5b2035c06b1336)) (q (w 0x1dc03540cb89a2 0x17b413a8e9680d7 0x366122891a819b 0x36d2070c25102d9) (w 0x1144df40ef8d32 0x2041c241179426 0x83415e41378706 0x5c6697816c82cf))) (q (q (w 0x5b20f1c5650335 0x98c0b6400d801a 0x7ae34a84e683d3 0x25520e6ca450399) (w 0x24c0e141ed80ce 0x7c66f0816c83df 0x10920f9c5fd18dd 0x15c0ac41f58632)) (q (w 0x7ee1f4816c83f3 0x5b20ffc3d702d9 0x93c0b6420184c2 0x8161e8816c8407) (w 0x5b2103c2d307ed 0xbcc0b6420d85de 0x846169826a841f 0x5b210bc3ef02d9)))) (q (q (q (w 0x1ec0b642198586 0x86e614816c80f7 0x5b2110c2d31a9d 0x11840b6422b8d9e) (w 0x8c618d816c845f 0x5b211ec7d502d9 0xd40b642418f9e 0x7f60fe816c806b)) (q (w 0x55a074c2d301d1 0x7cc0b6415785a6 0x65e0cb816c83e7 0x5b20a1c2d30285) (w 0x4e40b64243859a 0x5ae0b5816c8273 0x5b201dc03b02d9 0x9c0b64005800a))) (q (q (w 0x7600e816c804f 0x5b2123c60702d9 0x2240b64125824a 0x30e16980c28113) (w 0xeba04bc09702d9 0x6540e883ad0142 0x1d1c72c813d02fa 0x18b431886f70926)) (q (w 0x22dc41c87f70dc6 0x233c46687d9113e 0x22cc68087570d2e 0x4740fb85bb0136) (w 0x1ae43858a951bca 0x60a04dc05f0ca2 0x1b4016815d0f86 0x26c18e8291041a)))))) (q (q (q (q (q (w 0x232454a811d00be 0x1bd437b89c71196 0x23343fb862d1cb2 0x22dc38586b91a02) (w 0x19446f285bb0eae 0x16ec3ab88b71c7e 0x9cc10e82851bca 0x26cc38c86fd0eea)) (q (w 0x8ec328804511d2 0x39640e0402d8412 0x4ec13789c703a2 0x1f6440288b70cce) (w 0x16ec0bd875708f6 0x9cc54a8de5023a 0x3ec44c802d0eea 0x154274805f01a2))) (q (q (w 0x1884123846d016e 0x36438086fd03d2 0x194402288e91366 0x3b941478160805b) (w 0x1c0401681171e0e 0x1b60d78116805b 0x26e38c86ff1cb6 0x28626b84db0a55)) (q (w 0x2845d785790b7d 0x26c4aa802d0cea 0x21c02e80450dfe 0x81410c820e805b) (w 0xc4c39f84d709b2 0x3bc437f852b0b12 0x14ac365806f1c56 0x26e02286ff0a5a)))) (q (q (q (w 0x11b42948df70c19 0x226414382248143 0x14bc03780fb021e 0x22f434088850142) (w 0x40c05e8743175e 0x1a4432b809b0afe 0x132c4aa8017022e 0x24e44dd8087005a)) (q (w 0x1c0437e805d008a 0x15aa016c7190dfe 0x9cc6cd87750a52 0x17405b848104de) (w 0x21c1d286ff0dfa 0x12fc0268969066a 0x14ac00680ec80df 0x284c0f4801700de))) (q (q (w 0x21145228bc71012 0x25a453d80871086 0x13425f892f140a 0x1c6437f802d129a) (w 0x2b40868aa2801b 0x1be05189ba805b 0x142c29981210711 0x2b4086822f0e0e)) (q (w 0xb604381fb005a 0x307403781930a5d 0x26ea04dc9c50e36 0x26c2a680871de6) (w 0x1fe47d186f508da 0x1c6c3b988bd110a 0x1e44e18691138a 0x3644aa805d0cae))))) (q (q (q (q (w 0x26e02e8939048a 0x28c04381931da9 0x45c04d804500fa 0x7a4100820303f6) (w 0x7f46cd8d3f044e 0x1b4138409b80ba 0x43c2838fbd080a 0x1bc006808701f6)) (q (w 0xd6c38d805d00f2 0x153c00c813080db 0x34044aa8113019a 0x129c72d81c70e16) (w 0x1c54323804b022e 0x219c4428d8900ee 0x22f451f8a830fe6 0x36342c588b71186))) (q (q (w 0x33b449c806d0a22 0x26cc47489c30e36 0x1e44e2824501b2 0x6604d80d100ba) (w 0x134288807d0145 0x6403c80451432 0x17dc404811680db 0xd7c4218709148a)) (q (w 0x253443c8a7b0a0e 0x3ec087892f001a 0x1b45028107005a 0x286402689690e42) (w 0x1e404d8019008a 0x125c0a2401980ba 0x1814372805f01a2 0x178c34886571df2)))) (q (q (q (w 0x45c56a87dd10a2 0x210c42288470e12 0x29ec1d28507006a 0xe44a6892f001a) (w 0xd745028087005a 0x1e450c8089040a 0x7c40228969066a 0x3602e80190476)) (q (w 0x3428881250145 0x6411d8205008a 0x22f44428cb2801b 0x162c01b8743149e) (w 0x3dc11386911272 0x37641c1811701a2 0x364102835d0482 0x6411d81f112aa))) (q (q (w 0x344e189c50e36 0x4da016c07900ba 0xb44dd820506ba 0x17400c823b001a) (w 0x226a006c1f902b2 0x2e009800b01aa 0x2a009c04500f9 0x2ec106400b802a)) (q (w 0x266c2778878802b 0x344085810d01f2 0x134c0978b708033 0x3cf420883631632) (w 0xd619281a2805b 0x1744a680451271 0x129a01bc15900ae 0x10c0c8403980ee))))))) (q (q (q (q (q (q (w 0x36c1a7839d1c7e 0x43c06a85148087 0x62a026c10701f6 0x132030c1b300c2) (w 0x165c2838e73080a 0x34c469981a6809b 0x1b65ab82370452 0x28c0ef81491431)) (q (w 0x195c00682350266 0x2712037c02b12d2 0x1be037807d834a 0x13203fc10d00fd) (w 0x2acc11682070afe 0x2f244218227148a 0x1c4c03c8b9514f6 0x10bc196865b00be))) (q (q (w 0x21c0158969074a 0x1fc01b81d9001a 0x284c03e80a300fa 0x912026c13300de) (w 0x13449781ef0026 0x2e5400e40138056 0x2902015c741003b 0x3e9c06e892f172a)) (q (w 0x4c4cd87410056 0x7ac24d8c108057 0x195c196869503ba 0x74009899b1426) (w 0x20a43d98a2b10a2 0x290200ec7410056 0xe8c1cf892f1976 0x76009899b003a)))) (q (q (q (w 0x4c4cd8a391f89 0x284c00e8b95140a 0x1d045ca401d8e82 0x3cd408a8f488057) (w 0xcc0158f9d0ec2 0x287c0e6401d803a 0xff428684a6809b 0x165c02688431d52)) (q (w 0xe7c02380870476 0x286414689e1121a 0x24ba037c0131336 0x1fe1d1807d854e) (w 0x2dc2037c06f097d 0xe5c1ca812309a6 0x210c1b18ea907fa 0x11c02680a50476))) (q (q (w 0x243425f839f0146 0x28640bc828d13c2 0x226009899b003a 0xefc0e284d30729) (w 0x1c241fe85210cee 0x1cec2fa83631d52 0x134076823b1086 0x2784486839f008e)) (q (w 0x4c4cd8a19051a 0x37403e409b80de 0x2864009899b033e 0xb411d807f0afe) (w 0x1bc04d89c5002e 0xa34009899b0112 0x2eea00bc01d02f2 0x1be009899b0746))))) (q (q (q (q (w 0x1bc44e8a431409 0xb411d83550e42 0x4c4cd871300a6 0x2712016c179051a) (w 0x5c0168053803e 0x12200bc01d1432 0x2902016c58b01d6 0x24bc0168a05097e)) (q (w 0x38c348800f0746 0x284c016c6570472 0x266c00e8a19002e 0xb44cd40178026) (w 0xa9c253401d8026 0x2814032892e805b 0x4c4cd80eb01ba 0x6d2032c01d1426))) (q (q (w 0x110c73b86dd060e 0x1be1cf83351d52 0x67c7d381e70475 0x1fe25f8a3880fb) (w 0x271403e83a3125e 0x20b4428806500de 0x1d3446188bf1092 0x4c4cd89e1121a)) (q (w 0x21441e406f802e 0xbfc0d6809f081a 0xf6c1d68185030e 0x309411b822902ba) (w 0x19441a882d0fe6 0x1c8457c88b71186 0x27140f3823b06aa 0x266c00b89e1121a)))) (q (q (q (w 0x1a2434b86990026 0x1b8c24a863080cb 0xc0c18384a70536 0x24bc0bf855b00fb) (w 0x3aa42218a7b035a 0x223c40388a10666 0xcd4023804d1086 0x24340378065073e)) (q (w 0x4c4cd802f13c2 0x19632d801d1426 0x5fa037c4bf0e25 0x3aa422181ad00fa) (w 0x223c40388a10666 0x196c023804d1086 0x21c037839f066a 0x284c032858b140a))) (q (q (w 0xbc4f0890d003a 0x1c4a00ec0131336 0x2e54389402b8056 0xac50c40478ab6) (w 0x156c04380a28057 0x31c4cd402b8056 0x32ec0a98b9d0026 0x7450c802b138a)) (q (w 0xcb47054017802e 0x12fc043809d140a 0x1fc49783a300de 0x5c01b80131336) (w 0x1d04023401d938a 0x1a1c0d681be8057 0x1bcc38f8d750dae 0x1d1427d84f70d76)))))) (q (q (q (q (q (w 0x22a446186e50dba 0x196c25381ab00e6 0x3c34c8a130ab6 0x28641948133073e) (w 0x5c01580131336 0xac00d4047803a 0x4c4cd801d073e 0x13652280428057)) (q (w 0x2ba032c0a70655 0x34c4046406f82b6 0x1ecc4228d8b0536 0x20a45118273106a) (w 0x17dc07087751046 0x3440788a4d1a0a 0x26c41aa872100de 0x19432d83350266))) (q (q (w 0xe7c217855b1432 0x1be01b80131336 0x8c443c81230a35 0xdc146806500de) (w 0x284c04b855b094e 0x5c01b80470056 0x16bc0b8402b803a 0x2812019c2170066)) (q (w 0x26c2023c001015a 0x20b403680190456 0x2a7446181cf1092 0xe7c4f0890d0e9a) (w 0x28140198a19066a 0x11c009899b0002 0x26c40e7822a80cb 0x230c424806d0886)))) (q (q (q (w 0x23c00c81d30e8e 0xcd41cf89e1121a 0x1a5c02380131336 0x28140198a1900ca) (w 0x21c01340658002 0x3aa457c83fd1362 0x1945118845117a 0x28140198a19008e)) (q (w 0x9e009899b0002 0x15a41ed81671bdd 0x1a5c0db81a11022 0x26c43908a211a62) (w 0xff40d680870076 0x35c475484431c7e 0x20d43d98845117a 0xe7c41188291446))) (q (q (w 0x28140198a19066a 0x2784009899b0002 0x7ca01dc027121a 0xa6c2b1847b04e6) (w 0x66c23c852b044e 0x21c6f7805f0cb6 0x1c6471f87450d2e 0x1ecc45e87010dfe)) (q (w 0xe7c4148a230076 0xcc50c8047066a 0x4c4cd8001140a 0x9e01b802713c2) (w 0x11c01380191ce5 0x4c4cd839f006e 0x8f200cc001140a 0x64509801b00f2))))) (q (q (q (q (w 0x4c4cd839f006e 0x281200cc001140a 0x6e497800103be 0xb643a684c90335) (w 0x1c7c38e881d117a 0xdcc07788291446 0xbfc03040278d32 0x180c6b88a2d03aa)) (q (w 0x2124416881f1436 0x9c37987451186 0x8cc00d8a190d32 0x24bc00083350032) (w 0x5c00e839f0056 0x4c4cd89e1121a 0x32c0798760802f 0x2e140298153180a))) (q (q (w 0x1a4407282128033 0x290c5098a050952 0x4c4cd805d173e 0x1c200dc01712d2) (w 0x18146f2846d017e 0x290c3a288bd110a 0x179404387150c8e 0x181408f874c803b)) (q (w 0x20a45118a2b117a 0x266c00e86f306ea 0x21c38a86470026 0x34478e401d8bca) (w 0x284c5f284cb0bca 0x25a438a86471cb6 0x27140518087002e 0x740998a190036)))) (q (q (q (w 0x396c02a8be51426 0x28c04384cb0e2a 0x4cc00d89c517ba 0x5c4b480131432) (w 0x76324811a8037 0x25a400d8067125d 0x2b401b401b802e 0x6c03c8018804f)) (q (w 0x271427889b08033 0x1e400c801f03b6 0x5c4b480131336 0x12a200fca130036) (w 0x28ac03c80190186 0x25a4009801f1052 0x2f7200cc01b002e 0x6c009892f02c6))) (q (q (w 0x4e00d80630032 0x25a45cf80790035 0xda009c0170026 0x79454b40178202) (w 0x4a40dc80a88033 0x19246808ccf1e52 0x255427086b90bca 0x9144c3802f11d2)) (q (w 0x2d54271401b808a 0x2a0c44288510036 0x22dc45e88bf147e 0xb44df86910ee6) (w 0x11412289870e36 0x195c73c401f8026 0x2a0c44288510036 0x22dc45e88bf147e))))))))) (q (q (q (q (q (q (q (w 0x261c38d86910ee6 0x26ea00dc045048a 0x4c02281c3003e 0x20c4b3401f8ab6) (w 0xae2af8c05003e 0xac4e180791481 0xae00f8013008a 0xac019cedf1471)) (q (w 0xae00f8013008a 0x7c00980450065 0x270c0c081168067 0x284201dc013008a) (w 0xcc2af801f005a 0x157c00f803b180a 0xa3400c401f8066 0x7c30080330056))) (q (q (w 0x1140f789c28033 0x4b4389401f8026 0x4c0228245130e 0x301400f80190a22) (w 0x2c400a402b803e 0xd34269808b0156 0x4ac173824302aa 0x9144c380550726)) (q (w 0x39c62e40159cb6 0x25540108713002a 0x70c12289871cb6 0x1543a08013008a) (w 0x540f789be802b 0x56009802b008a 0x540e180a5022d 0x208c45b8042802b)))) (q (q (q (w 0x562ad80148043 0x11409981ef01b1 0xb60e189c28057 0x8fc019c71b1839) (w 0x7c00c802b00d6 0x2eca00fc0150026 0x221403389550472 0x1ac0228773117a)) (q (w 0x6400a86910056 0x162c025403b8026 0x27401b404381d6 0x221443380190086) (w 0x543488a21117a 0xec02e80050476 0x7c009802b00d6 0x4c0228093005a))) (q (q (w 0x1e54122806a800b 0x1140028a39025a 0x1600c85110026 0x201a00ac12302a1) (w 0x21c0eb401981fa 0xae214831e803f 0x34406e80271ce5 0xee05e8b62805b)) (q (w 0x4a021c59b006d 0x2aec0ac40478182 0xf4c01b404b808a 0x1760ff803680a7) (w 0x1882030c08702ed 0x4a031c7030a4a 0x2e540de406581ae 0x40258013010e))))) (q (q (q (q (w 0x27bc5fa4067808a 0x646f7406b81a2 0x284432b823908da 0xe84009802300ce) (w 0x30540254019808a 0x21c00c806b0002 0x12c0338a110472 0x11400980230002)) (q (w 0x33fc37140198742 0x7c29584f50dfe 0xff401b81cf015a 0x21146aa8a7b0886) (w 0xcd44148a2310a2 0x4025870f0c8e 0x1ce421380fe803f 0x8c00f8a4d0476))) (q (q (w 0x11406883a10026 0x21c022801300ae 0x12a00fc0010096 0x7c60a8001010e) (w 0x18200fc0010096 0x30409f40238e6e 0x3040014061899e 0x5cc0158099010e)) (q (w 0x15c000804b0e6a 0xc8a001c0450026 0x67c11d842706c6 0x1484056803701ba) (w 0x12c00f80030afe 0x11400980570002 0x135403040038742 0x15c01180030016)))) (q (q (q (w 0x40258133010e 0x6400f80450026 0x287c026400180a2 0x2e07a80148007) (w 0x1200ac04b1375 0x254002401980b6 0x60008142800b 0x6aa003c0070015)) (q (w 0x1ce4009400b8d12 0x8e39a8012803f 0x4a015c7370025 0x1df4009404b884e) (w 0x1463bd8012809b 0x4a02bc0570025 0x1e0c009405b8f02 0x19e3bf801280c3))) (q (q (w 0x10b2009c7870025 0x16b401b406b8ece 0x1be07c803680db 0xda038c199006d) (w 0x63c01b40738216 0xde03d803680fb 0x1c5203dc17902e9 0x15b44e1407f80ee)) (q (w 0x88438980790c9e 0x20e03b8955001a 0x1e44e1871b0339 0x26fc34a89af1102) (w 0x33dc00687131cb6 0x11c0a540838106 0x20e04180de810b 0x18603381f500c1)))))) (q (q (q (q (q (w 0x11cc6cb80791385 0x1e6041803880cf 0x84444c80c50231 0x3f2c035403d807a) (w 0xfd40208319009a 0x127c79f848b0a02 0x11cc4448853149e 0x195c2a7805f0166)) (q (w 0x33c10a895518ce 0x26fc01e8ad308be 0x3441ad8ab300f2 0x20c06c800d1a7e) (w 0x270c2c58090807b 0x153c033815f097e 0x1064df803d01b2 0x16415d86f50375))) (q (q (w 0x219c442854f08e6 0x270c3908157117a 0x1046a0816900a6 0x36400689b311d2) (w 0x1e40ac89bf007a 0x106331807e807b 0x3944e1871b029d 0x144406f804f0a9e)) (q (w 0xf44c38041137e 0x1040f6891a8083 0x392c4c34041851a 0x9b40208955007a) (w 0x8e401984be809b 0x261c026812d1386 0x1044aa8511007a 0xcc01c89be8067)))) (q (q (q (w 0x9dc27d81a08067 0x1944137800b0dc6 0xe419b80348073 0x1db43b78b990372) (w 0x1f6c40388a10b0e 0xc09a8c171506 0x1c6c35c802f0042 0x11c2a781b101ca)) (q (w 0x50408e80770a92 0x1544d988e90fb6 0x39475c89c30066 0x255402f803d130e) (w 0x6448d854f0082 0x270c4d988e90006 0x255401e89871d72 0x144402780190082))) (q (q (w 0x26fa001c03d130e 0x77c00a4005800a 0x12c00940218006 0xecc53b4013803e) (w 0x18e401285e3133a 0xa5c13984bf072a 0x4dc02f8075100e 0x1c4c1ad89bf01d2)) (q (w 0x544d988e9094e 0x270c06c8cf70006 0x34110828d0042 0x38ec45940258cb6) (w 0x5438984bf0e36 0x270c34c8cf70006 0x15400682210042 0x67445b4025804a))))) (q (q (q (q (w 0x26fc06f871b16a6 0x944aa84cb1cb6 0x844e1800d0d32 0x17410d400d99ee) (w 0x22c01b805100d6 0x51c08880691bca 0x2e2c0e4816b032e 0x361a004c00915e6)) (q (w 0x12fc7838161063a 0x1c4c01089c30062 0xc00a808119ee 0x340048898804b) (w 0x33dc00180150e26 0x24062836c8013 0x34400e823f004a 0x344c380211386))) (q (q (w 0x3c74001801500aa 0x270c34885e50c92 0x33dc00180150042 0xbe40f084be8013) (w 0x214448d8d89029a 0x41411f8a3f0fe6 0x230c45f80d100e6 0x288477c8f15116e)) (q (w 0x1b2c4ce857f0e42 0x243838ee106c6 0xc00a88e90e26 0x344c3802f19ee) (w 0x270c34885e50c92 0x33dc373828d0042 0x3df44ce40098c02 0x1cc03e8a4d1132)))) (q (q (q (w 0xc00a80d100de 0x2ebc60a800d130e 0x33dc00180150086 0x255200ec46d097a) (w 0x1c0c5f181391f4e 0x14ac068808100e6 0x33dc00180150a66 0x3052012c00d130e)) (q (w 0x54012801d00e2 0x244df8cf70006 0x270c34b8f4d08da 0x270a00ec4c30042) (w 0x1fa2012c02116d2 0x61c0c4891f0352 0x1fcc069802906ea 0x92014c0dd105a))) (q (q (w 0x37408480291186 0x261c4d988e9003a 0x270c34b84a5001a 0x7626284c30042) (w 0x4cc00e8e5b1d71 0x26fc006898719ee 0x24002401d8012 0x212002c01d1236)) (q (w 0xdd451188bd16a6 0x542c680171d72 0x1a5c00689870006 0xa3406880211386) (w 0x26fc67b8e5a803b 0x12c02d40298012 0x36e435986b9003e 0x13dc01089c30d2e))))))) (q (q (q (q (q (q (w 0x261c1aa899d0de6 0x31b425f4031801a 0x844e186970062 0xf1a018c6f309ee) (w 0x4bc0e5806500f6 0xe541cb805d09a6 0x4c00f804b0a1a 0x26746dc86b30d72)) (q (w 0x261c1a986f306aa 0x844e18697001a 0x4e27b89550ca2 0x271c00e80730271) (w 0x844e186970e9a 0x255400180150102 0x4c00489bf00aa 0xa44372401d8052))) (q (q (w 0x20b4428837506f2 0x261c00e88c3117e 0x844e18697001a 0x4c27b89550ca2) (w 0x2009c0d10052 0x3ae41bd88290f66 0xa44aa82331236 0x4c006898701a2)) (q (w 0x30bc00a40018032 0x1d32000c0010006 0x1a5c00084cd117e 0x13dc00280211386) (w 0x426480248003 0x3ae401683748003 0x261c00180151236 0x230c4168019001a)))) (q (q (q (w 0x255432880310002 0x1b471140018052 0x16001801519ee 0x3400880190221) (w 0x64c01d4011800a 0x33dc00180150022 0x2f8a008c009137e 0x31c4aa803b0e06)) (q (w 0x261c67b8003002a 0x4e00489bf001a 0x4400981051235 0x1400180150102) (w 0x90c031803a800b 0x33dc5d7847b000a 0x540408009137e 0x6448d40058006))) (q (q (w 0x2f8c1218955018e 0x26fc00689870c42 0x82c00a40118012 0x3408880c50006) (w 0x44240801900aa 0x17d400180150102 0x4600489bf000a 0x208c3ab81e3033d)) (q (w 0x9f44ce8eb9149a 0x49c0b2802304e6 0x26cc2928ee1080a 0x344c380211386) (w 0x199c04080d10002 0x1bc44c8017000a 0xc00a801100e6 0x388c00489bf0c9e))))) (q (q (q (q (w 0x540088cf7004e 0xa3c44640058006 0x38fc00586b5116e 0xdd464386f70322) (w 0xe2005c02f06f6 0x340466781b90382 0x182008c71b0d72 0x440158065097e)) (q (w 0x1ecc42888bd1c7e 0x208c4148a231506 0x23a448d8eb90016 0x270c00689871366) (w 0x12e406880010042 0x255432780050ac6 0x3b82000c0190052 0x141c29789730902))) (q (q (w 0x26fc67b8003002a 0x3792002c0010012 0x11ec02a8acd0ae2 0x26fc67b8003002a) (w 0x2eba004c0010012 0x14cc2978509017a 0x33dc00180150012 0x88c45b40098002)) (q (w 0x8c2bf87c900aa 0x24002871913b6 0x33dc00180150002 0x129a000c0211386) (w 0x2552002c00119ee 0x15fc79c80098996 0x1c6400289bf1ba2 0x33dc00180150dfe)))) (q (q (q (w 0x844e1800d130e 0x22005c001095e 0x39e400440118472 0x261c67b88bd110a) (w 0x270c3488001001a 0x1a443a640098042 0x844e186550012 0x2d2009c9bf08da)) (q (w 0xc00a80130afe 0x39ca009c4af19ee 0xc00a84890102 0x87c44c40178002) (w 0xd6453b8e730192 0xc00a80170ce2 0x5e000845d05a2 0x5c2908ee10e11))) (q (q (w 0xb4400580130902 0x11b40008003002a 0x255405c8e788017 0x344c38cf70996) (w 0x844e186910002 0x3cea009c9bf0caa 0x1c0258899050e 0x542658eb90036)) (q (w 0x33dc01089c30006 0x1e000800d130e 0x270c006800f130d 0x12fc0b7400f8042) (w 0x3c00489550ee6 0x33dc009899d000e 0x844e1846d0002 0x1e00289bf0caa)))))) (q (q (q (w 0xfc23e8acd175d 0x33dc0018015000e 0x243a640078016 0x1a4432a80070afe) (w 0x844e18005137e 0x305400a400588da 0x1e0028cf70006 0x261c67b80110091)) (q (w 0x270c34880d1001a 0x6344df86550042 0xc00a80070102 0x1471280050002) (w 0x6001801519ee 0x2001c05702b1 0x18045034a 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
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
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h30 h36 h48 h56 h58 h64 h91 h92 h100 h107 h122 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2216610 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3501,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z807,Z4135,Z807,Z807⟩,Z1556,Z2541⟩,⟨⟨Z293,Z3775,Z293,Z293⟩,(R u91 Z948 91),Z1758,(R u101 Z2746 101)⟩,⟨⟨Z479,Z3927,Z479,Z479⟩,(R u7 Z1145 7),Z2064,(R u121 Z2941 121)⟩,⟨⟨Z661,Z4015,Z661,Z661⟩,Z1331,Z2335,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u65 Z853 65),Z1589,(R Z2592 u122 122)⟩,⟨⟨(R u7 Z338 7),Z3827,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1000,(R u36 Z1843 36),Z2784⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z3949,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,(R u56 Z1186 56),Z2148,(R u57 Z3112 57)⟩,⟨⟨Z702,Z4052,Z702,Z702⟩,Z1406,Z2367,Z3319⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R u65 Z71 65),(R u65 Z71 65)⟩,Z884,(R Z1631 u64 64),(R Z2644 u123 123)⟩,⟨⟨(R u1 Z398 1),Z3878,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1051,(R u37 Z1909 37),Z2843⟩,⟨⟨Z570,Z3970,Z570,Z570⟩,Z1213,(R u107 Z2214 107),Z3158⟩,⟨⟨(R u71 Z740 71),Z4074,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1496,(R u107 Z2409 107),Z3380⟩⟩,⟨⟨⟨Z178,Z3675,Z178,Z178⟩,Z907,(R u37 (R u1 Z1677 1) 37),(R u124 Z2682 124)⟩,⟨⟨Z454,Z3903,Z454,Z454⟩,Z1106,Z1957,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z618,(R Z3992 u48 48),Z618,Z618⟩,(R u121 Z1271 121),(R u124 Z2268 124),(R Z3207 u122 122)⟩,⟨⟨(R Z782 u48 48),Z4101,(R Z782 u48 48),(R Z782 u48 48)⟩,Z1539,Z2487,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3510,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,(R Z4148 u48 48),Z811,Z811⟩,Z1568,(R Z2565 u58 58)⟩,⟨⟨(R u71 Z320 71),Z3782,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u91 Z961 91),(R Z1762 u100 100),(R u56 Z2755 56)⟩,⟨⟨Z483,Z3935,Z483,Z483⟩,(R u71 Z1161 71),(R u121 Z2096 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z678 u30 30),Z4020,(R Z678 u30 30),(R Z678 u30 30)⟩,(R Z1339 u122 122),Z2347,(R u124 Z3291 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3568,(R u1 Z44 1),(R u1 Z44 1)⟩,Z866,(R u91 Z1597 91),Z2612⟩,⟨⟨(R u7 Z344 7),Z3832,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1017 u92 92),(R u101 Z1889 101),Z2797⟩,⟨⟨(R u107 Z526 107),Z3954,(R u107 Z526 107),(R u107 Z526 107)⟩,Z1193,Z2161,(R u57 Z3123 57)⟩,⟨⟨(R u7 Z707 7),(R Z4058 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1447,Z2371,Z3325⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3619,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z891,Z1642,(R u56 Z2648 56)⟩,⟨⟨(R u65 Z421 65),Z3882,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1060,(R u37 Z1914 37),(R Z2855 u120 120)⟩,⟨⟨Z576,Z3975,Z576,Z576⟩,Z1225,(R (R u107 Z2221 107) u123 123),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u71 Z748 71),Z4083,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1527,Z2418,Z3386⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3712,(R Z189 u100 100),(R Z189 u100 100)⟩,Z912,(R u101 (R u65 Z1703 65) 101),(R u37 Z2703 37)⟩,⟨⟨Z458,Z3909,Z458,Z458⟩,Z1120,(R u37 (R u7 Z1973 7) 37),(R u57 Z2920 57)⟩,⟨⟨Z628,Z3998,Z628,Z628⟩,(R u121 Z1279 121),(R u37 Z2285 37),Z3229⟩,⟨⟨Z790,(R Z4118 u48 48),Z790,Z790⟩,Z1543,(R u57 Z2497 57),Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z830 1),Z4156,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u91 Z1580 91),Z2570⟩,⟨⟨(R u71 Z328 71),Z3789,(R u71 Z328 71),(R u71 Z328 71)⟩,Z981,(R u36 Z1819 36),(R u56 Z2764 56)⟩,⟨⟨Z487,Z3939,Z487,Z487⟩,(R u71 Z1169 71),Z2117,(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z688,Z4025,Z688,Z688⟩,(R u91 Z1384 91),(R Z2353 u48 48),(R u124 Z3297 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3583,(R u65 Z63 65),(R u65 Z63 65)⟩,Z873,Z1611,Z2619⟩,⟨⟨(R u71 Z366 71),Z3861,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1022 u92 92),(R u101 Z1895 101),(R Z2803 u120 120)⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z3960,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R u56 Z1198 56),(R Z2168 u122 122),(R u121 Z3137 121)⟩,⟨⟨(R u7 Z716 7),Z4064,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1475,Z2375,Z3333⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3656,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z897,(R Z1654 u92 92),(R u56 Z2654 56)⟩,⟨⟨Z440,Z3895,Z440,Z440⟩,(R Z1075 u69 69),(R u101 Z1933 101),(R u56 Z2862 56)⟩,⟨⟨(R Z595 u92 92),Z3981,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1234 u120 120),(R u107 Z2250 107),Z3188⟩,⟨⟨Z759,(R Z4089 u48 48),Z759,Z759⟩,Z1531,Z2464,Z3403⟩⟩,⟨⟨⟨Z264,Z3739,Z264,Z264⟩,Z916,(R u36 Z1724 36),(R u101 Z2729 101)⟩,⟨⟨Z467,Z3914,Z467,Z467⟩,Z1126,(R u101 (R u71 Z1999 71) 101),(R u57 Z2924 57)⟩,⟨⟨Z637,Z4003,Z637,Z637⟩,Z1302,(R u101 Z2304 101),(R Z3234 u64 64)⟩,⟨⟨Z797,Z4122,Z797,Z797⟩,Z1547,Z2511,Z3456⟩⟩⟩,⟨⟨⟨⟨Z35,Z3528,Z35,Z35⟩,⟨(R u65 Z845 65),Z4167,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u91 Z1584 91),Z2583⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3803,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z994,(R u36 Z1830 36),(R u56 Z2768 56)⟩,⟨⟨Z491,Z3944,Z491,Z491⟩,(R u71 Z1175 71),(R Z2140 u58 58),Z3105⟩,⟨⟨Z697,Z4032,Z697,Z697⟩,(R (R (R u91 Z1391 91) u92 92) u123 123),Z2361,(R u124 Z3309 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,(R u65 Z67 65),(R u65 Z67 65)⟩,Z879,(R Z1627 u30 30),Z2630⟩,⟨⟨Z386,Z3874,Z386,Z386⟩,Z1032,(R u101 Z1901 101),(R u56 Z2811 56)⟩,⟨⟨Z564,Z3965,Z564,Z564⟩,(R u56 Z1202 56),(R u107 Z2200 107),(R u121 Z3144 121)⟩,⟨⟨(R u7 Z725 7),Z4069,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1490,Z2380,Z3372⟩⟩,⟨⟨⟨Z158,Z3663,Z158,Z158⟩,Z903,(R Z1658 u92 92),(R u36 Z2663 36)⟩,⟨⟨Z447,Z3899,Z447,Z447⟩,(R Z1102 u30 30),(R u101 Z1938 101),(R u56 Z2875 56)⟩,⟨⟨Z599,Z3986,Z599,Z599⟩,(R u57 Z1245 57),(R u107 Z2256 107),Z3200⟩,⟨⟨Z770,Z4093,Z770,Z770⟩,Z1535,Z2483,Z3432⟩⟩,⟨⟨⟨Z285,Z3756,Z285,Z285⟩,(R Z938 u27 27),Z1729,(R u101 Z2738 101)⟩,⟨⟨Z473,Z3921,Z473,Z473⟩,(R u7 Z1135 7),(R u56 Z2027 56),(R u57 Z2928 57)⟩,⟨⟨Z652,Z4008,Z652,Z652⟩,(R (R Z1313 u30 30) u58 58),(R u101 Z2316 101),Z3246⟩,⟨⟨Z801,Z4130,Z801,Z801⟩,Z1551,(R u121 Z2525 121),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3505,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z808,Z4138,Z808,Z808⟩,Z1557,Z2560⟩,⟨⟨(R Z295 u69 69),Z3776,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u91 Z952 91),(R Z1759 u100 100),Z2748⟩,⟨⟨Z480,Z3928,Z480,Z480⟩,(R u7 Z1146 7),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨⟨(R Z673 u30 30),Z4016,(R Z673 u30 30),(R Z673 u30 30)⟩,(R (R Z1336 u92 92) u122 122),Z2336,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3563,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u65 Z856 65),(R u91 Z1590 91),(R Z2593 u122 122)⟩,⟨⟨(R u7 Z339 7),Z3828,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1002,(R u36 Z1844 36),Z2786⟩,⟨⟨(R u91 Z522 91),Z3950,(R u91 Z522 91),(R u91 Z522 91)⟩,Z1187,Z2150,(R u57 Z3116 57)⟩,⟨⟨Z703,Z4054,Z703,Z703⟩,Z1408,Z2368,Z3321⟩⟩,⟨⟨⟨Z87,Z3615,Z87,Z87⟩,Z885,(R (R Z1632 u30 30) u64 64),(R Z2645 u123 123)⟩,⟨⟨Z410,Z3879,Z410,Z410⟩,Z1054,(R u37 Z1910 37),Z2847⟩,⟨⟨Z571,Z3971,Z571,Z571⟩,Z1219,(R (R u107 Z2217 107) u123 123),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u71 Z742 71),Z4077,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1497,Z2411,Z3382⟩⟩,⟨⟨⟨Z179,Z3707,Z179,Z179⟩,Z908,(R u37 (R u1 Z1678 1) 37),(R u124 Z2688 124)⟩,⟨⟨Z455,Z3904,Z455,Z455⟩,Z1107,Z1958,(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R Z621 u5 5),Z3993,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 (R u91 Z1274 91) 121),Z2276,(R Z3209 u122 122)⟩,⟨⟨Z785,Z4102,Z785,Z785⟩,Z1540,Z2488,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3512,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),(R Z4151 u48 48),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1569,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z321 71),Z3783,(R u71 Z321 71),(R u71 Z321 71)⟩,Z966,Z1765,Z2758⟩,⟨⟨Z484,Z3936,Z484,Z484⟩,(R u71 Z1163 71),(R u121 Z2100 121),(R u57 Z3010 57)⟩,⟨⟨Z680,Z4021,Z680,Z680⟩,(R (R Z1340 u92 92) u122 122),Z2348,Z3293⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3569,(R u1 Z45 1),(R u1 Z45 1)⟩,Z868,(R u91 Z1598 91),Z2615⟩,⟨⟨(R u71 Z361 71),Z3833,(R u71 Z361 71),(R u71 Z361 71)⟩,(R Z1018 u92 92),(R u101 Z1890 101),Z2798⟩,⟨⟨(R u107 (R u91 Z529 91) 107),Z3955,(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,Z1194,(R Z2164 u122 122),(R u57 Z3124 57)⟩,⟨⟨(R u7 Z710 7),Z4059,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1469 u30 30),Z2372,Z3327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3620,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z892,Z1647,(R u36 Z2650 36)⟩,⟨⟨(R u65 Z422 65),Z3883,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1067,(R u37 Z1915 37),(R Z2856 u120 120)⟩,⟨⟨Z577,Z3978,Z577,Z577⟩,(R Z1230 u120 120),(R (R u107 Z2222 107) u123 123),(R (R Z3183 u30 30) u58 58)⟩,⟨⟨(R u71 Z749 71),Z4084,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1528,(R u107 Z2420 107),Z3388⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3713,(R Z190 u100 100),(R Z190 u100 100)⟩,Z913,(R u101 (R u65 Z1704 65) 101),(R u37 Z2710 37)⟩,⟨⟨Z459,Z3910,Z459,Z459⟩,Z1123,(R u37 (R u7 Z1974 7) 37),(R u57 Z2921 57)⟩,⟨⟨Z631,Z3999,Z631,Z631⟩,(R u121 Z1280 121),(R u37 Z2291 37),Z3231⟩,⟨⟨Z791,(R Z4119 u48 48),Z791,Z791⟩,Z1544,(R u57 Z2499 57),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z833,Z4157,Z833,Z833⟩,Z1581,Z2571⟩,⟨⟨(R u71 Z330 71),Z3791,(R u71 Z330 71),(R u71 Z330 71)⟩,Z991,(R u36 Z1823 36),(R u56 Z2765 56)⟩,⟨⟨Z488,Z3940,Z488,Z488⟩,(R u71 Z1171 71),Z2126,(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z689,(R Z4027 u48 48),Z689,Z689⟩,(R (R u91 Z1388 91) u92 92),Z2356,(R u124 Z3302 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3587,(R u65 Z64 65),(R u65 Z64 65)⟩,Z875,Z1612,Z2623⟩,⟨⟨(R u71 Z368 71),Z3866,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1023,(R u101 Z1896 101),Z2806⟩,⟨⟨Z546,Z3961,Z546,Z546⟩,Z1199,(R Z2169 u122 122),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z719 7),Z4065,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1477,Z2376,Z3335⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3658,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z899,(R Z1655 u92 92),(R u36 Z2657 36)⟩,⟨⟨Z443,Z3896,Z443,Z443⟩,Z1076,(R u101 Z1934 101),(R u56 Z2863 56)⟩,⟨⟨(R Z596 u92 92),Z3983,(R Z596 u92 92),(R Z596 u92 92)⟩,Z1235,(R u124 (R u107 Z2252 107) 124),Z3193⟩,⟨⟨Z761,(R Z4090 u48 48),Z761,Z761⟩,Z1532,Z2471,Z3408⟩⟩,⟨⟨⟨Z267,Z3745,Z267,Z267⟩,Z917,(R u36 Z1726 36),(R u101 Z2732 101)⟩,⟨⟨Z469,Z3918,Z469,Z469⟩,Z1127,(R u101 (R u71 Z2000 71) 101),(R u57 Z2925 57)⟩,⟨⟨Z644,Z4004,Z644,Z644⟩,(R (R Z1310 u30 30) u58 58),(R u101 Z2310 101),(R Z3235 u64 64)⟩,⟨⟨Z798,Z4123,Z798,Z798⟩,Z1548,(R u121 Z2516 121),Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3530,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u65 Z847 65),(R u91 Z1585 91),(R Z2588 u122 122)⟩,⟨⟨Z334,Z3806,Z334,Z334⟩,Z995,(R u36 Z1831 36),Z2770⟩,⟨⟨Z492,Z3945,Z492,Z492⟩,Z1177,(R Z2141 u58 58),(R u57 Z3106 57)⟩,⟨⟨Z699,Z4033,Z699,Z699⟩,(R (R (R u91 Z1392 91) u92 92) u123 123),Z2362,(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3610,(R u65 Z68 65),(R u65 Z68 65)⟩,Z880,(R (R Z1628 u30 30) u64 64),Z2636⟩,⟨⟨Z387,Z3875,Z387,Z387⟩,(R Z1044 u5 5),(R u101 (R Z1904 u69 69) 101),(R u56 Z2813 56)⟩,⟨⟨Z567,Z3966,Z567,Z567⟩,Z1203,(R u107 Z2203 107),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z733 71),Z4070,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1493,Z2382,Z3373⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3665,(R u36 Z159 36),(R u36 Z159 36)⟩,Z904,Z1659,(R u56 (R u36 Z2666 36) 56)⟩,⟨⟨Z450,Z3900,Z450,Z450⟩,Z1103,(R u101 Z1939 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z602,Z3988,Z602,Z602⟩,(R u121 (R u91 Z1265 91) 121),(R u124 (R u107 Z2259 107) 124),Z3204⟩,⟨⟨Z772,Z4094,Z772,Z772⟩,Z1536,Z2484,Z3433⟩⟩,⟨⟨⟨Z287,Z3757,Z287,Z287⟩,(R Z943 u27 27),Z1755,(R u101 Z2740 101)⟩,⟨⟨Z476,Z3922,Z476,Z476⟩,(R u7 Z1137 7),(R u56 (R u36 Z2030 36) 56),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z654,(R Z4010 u48 48),Z654,Z654⟩,(R (R Z1314 u30 30) u58 58),(R u101 Z2317 101),Z3247⟩,⟨⟨Z802,Z4131,Z802,Z802⟩,Z1552,(R u121 Z2529 121),Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z809,Z4139,Z809,Z809⟩,Z1562,(R Z2562 u58 58)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3778,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u91 Z954 91),(R Z1760 u100 100),Z2753⟩,⟨⟨Z481,Z3929,Z481,Z481⟩,(R u7 Z1148 7),(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨⟨(R Z675 u30 30),Z4018,(R Z675 u30 30),(R Z675 u30 30)⟩,(R (R Z1337 u92 92) u122 122),Z2339,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3564,(R u1 Z42 1),(R u1 Z42 1)⟩,Z859,(R u91 Z1591 91),Z2594⟩,⟨⟨(R u7 Z340 7),Z3829,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1003,(R u37 Z1875 37),Z2788⟩,⟨⟨(R u107 Z523 107),Z3951,(R u107 Z523 107),(R u107 Z523 107)⟩,(R u56 Z1189 56),Z2152,(R u57 Z3117 57)⟩,⟨⟨Z704,Z4055,Z704,Z704⟩,Z1411,Z2369,Z3322⟩⟩,⟨⟨⟨Z88,Z3616,Z88,Z88⟩,Z887,Z1636,(R Z2646 u123 123)⟩,⟨⟨(R u65 Z415 65),Z3880,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1056,(R u37 Z1912 37),Z2850⟩,⟨⟨Z572,(R Z3973 u48 48),Z572,Z572⟩,Z1220,(R (R u107 Z2219 107) u123 123),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z745 71),Z4078,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1498,(R u107 Z2414 107),Z3384⟩⟩,⟨⟨⟨Z181,Z3708,Z181,Z181⟩,Z909,(R u101 (R u65 Z1692 65) 101),(R (R Z2696 u100 100) u120 120)⟩,⟨⟨Z456,Z3907,Z456,Z456⟩,Z1109,(R u37 (R u7 Z1962 7) 37),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R Z625 u5 5),Z3994,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u121 (R u91 Z1276 91) 121),(R u37 Z2278 37),(R Z3210 u122 122)⟩,⟨⟨Z787,Z4114,Z787,Z787⟩,Z1541,(R u57 Z2490 57),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3514,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z817 1),(R Z4152 u48 48),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1578 u27 27),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z322 71),Z3784,(R u71 Z322 71),(R u71 Z322 71)⟩,Z970,(R Z1791 u43 43),Z2760⟩,⟨⟨Z485,Z3937,Z485,Z485⟩,(R u71 Z1165 71),(R u121 (R u107 Z2102 107) 121),(R u124 Z3095 124)⟩,⟨⟨Z682,Z4023,Z682,Z682⟩,(R u91 Z1378 91),Z2349,Z3294⟩⟩,⟨⟨⟨Z61,Z3570,Z61,Z61⟩,Z869,Z1603,Z2616⟩,⟨⟨(R u71 Z362 71),Z3835,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1020 u92 92),(R u101 Z1891 101),Z2799⟩,⟨⟨(R u91 Z531 91),Z3958,(R u91 Z531 91),(R u91 Z531 91)⟩,(R u56 Z1195 56),(R Z2166 u122 122),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z713 7),Z4060,(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1470 u30 30),Z2373,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3651,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z894,Z1652,Z2651⟩,⟨⟨(R u65 Z424 65),Z3884,(R u65 Z424 65),(R u65 Z424 65)⟩,(R Z1072 u69 69),Z1931,(R Z2857 u120 120)⟩,⟨⟨Z579,Z3979,Z579,Z579⟩,(R Z1232 u120 120),Z2223,(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z751 71),Z4085,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1529,(R u107 Z2427 107),Z3390⟩⟩,⟨⟨⟨Z247,Z3715,Z247,Z247⟩,Z914,Z1712,(R u37 Z2716 37)⟩,⟨⟨Z460,Z3912,Z460,Z460⟩,Z1124,(R u101 (R u71 Z1988 71) 101),(R u57 Z2922 57)⟩,⟨⟨Z632,Z4001,Z632,Z632⟩,Z1288,(R u37 Z2294 37),(R Z3232 u64 64)⟩,⟨⟨Z795,Z4120,Z795,Z795⟩,Z1545,(R u57 Z2503 57),Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z840 65),Z4160,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1582,Z2579⟩,⟨⟨(R u71 Z331 71),Z3792,(R u71 Z331 71),(R u71 Z331 71)⟩,Z992,(R u36 Z1825 36),(R u56 Z2766 56)⟩,⟨⟨Z489,Z3941,Z489,Z489⟩,(R u71 Z1172 71),Z2135,(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124)⟩,⟨⟨Z690,Z4028,Z690,Z690⟩,(R (R (R u91 Z1389 91) u92 92) u123 123),Z2358,(R u124 Z3303 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,(R u65 Z65 65),(R u65 Z65 65)⟩,Z877,Z1614,Z2626⟩,⟨⟨(R u71 Z369 71),Z3868,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1025,(R u101 Z1898 101),(R u56 Z2807 56)⟩,⟨⟨Z557,Z3962,Z557,Z557⟩,(R u56 Z1200 56),(R u107 Z2197 107),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z720 7),Z4066,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1487,Z2377,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3660,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z901,Z1656,(R u56 (R u36 Z2659 36) 56)⟩,⟨⟨Z444,Z3897,Z444,Z444⟩,(R Z1098 u30 30),(R u101 Z1936 101),(R u56 Z2866 56)⟩,⟨⟨(R Z597 u92 92),Z3984,(R Z597 u92 92),(R Z597 u92 92)⟩,(R u57 Z1242 57),(R u107 Z2253 107),Z3198⟩,⟨⟨Z764,Z4091,Z764,Z764⟩,Z1533,Z2474,Z3412⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3746,(R Z269 u5 5),(R Z269 u5 5)⟩,Z921,(R u36 Z1727 36),(R u101 Z2734 101)⟩,⟨⟨Z470,Z3919,Z470,Z470⟩,Z1128,Z2011,(R u57 Z2926 57)⟩,⟨⟨(R Z647 u69 69),Z4006,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1311 u30 30) u58 58),(R u101 Z2311 101),(R Z3236 u64 64)⟩,⟨⟨Z799,Z4128,Z799,Z799⟩,Z1549,(R u121 Z2519 121),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3531,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u65 Z849 65),(R u91 Z1586 91),(R Z2589 u122 122)⟩,⟨⟨(R u7 Z335 7),Z3823,(R u7 Z335 7),(R u7 Z335 7)⟩,Z996,(R u36 Z1841 36),Z2771⟩,⟨⟨Z493,Z3946,Z493,Z493⟩,Z1182,(R Z2142 u58 58),(R u57 Z3110 57)⟩,⟨⟨Z700,Z4050,Z700,Z700⟩,(R (R u91 Z1393 91) u123 123),Z2365,Z3317⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3611,(R u65 Z69 65),(R u65 Z69 65)⟩,Z881,(R (R Z1629 u30 30) u64 64),(R Z2641 u123 123)⟩,⟨⟨(R u1 Z392 1),Z3876,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1046 u5 5),Z1905,(R u56 Z2815 56)⟩,⟨⟨Z568,Z3967,Z568,Z568⟩,Z1209,(R u107 Z2205 107),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z736 71),(R Z4072 u48 48),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1494,(R (R Z2404 u43 43) u48 48),Z3375⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3666,(R u36 Z160 36),(R u36 Z160 36)⟩,Z905,(R u37 (R u1 Z1666 1) 37),(R u124 Z2675 124)⟩,⟨⟨Z452,Z3901,Z452,Z452⟩,Z1104,(R u101 Z1940 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z605,Z3989,Z605,Z605⟩,(R u121 Z1268 121),(R u124 Z2261 124),(R Z3205 u122 122)⟩,⟨⟨Z775,Z4099,Z775,Z775⟩,Z1537,Z2485,Z3434⟩⟩,⟨⟨⟨Z289,Z3763,Z289,Z289⟩,(R u91 Z945 91),Z1756,(R u101 Z2742 101)⟩,⟨⟨Z477,(R Z3925 u48 48),Z477,Z477⟩,(R u7 Z1139 7),Z2052,(R u121 Z2939 121)⟩,⟨⟨Z656,Z4011,Z656,Z656⟩,Z1319,Z2325,Z3252⟩,⟨⟨Z805,(R Z4133 u48 48),Z805,Z805⟩,Z1553,(R u121 Z2532 121),Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3509,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z810,(R Z4147 u48 48),Z810,Z810⟩,Z1563,(R Z2563 u58 58)⟩,⟨⟨(R u71 Z319 71),Z3780,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u91 Z958 91),(R Z1761 u100 100),(R u56 Z2754 56)⟩,⟨⟨Z482,Z3930,Z482,Z482⟩,(R u7 Z1149 7),(R u121 (R u107 Z2093 107) 121),(R u121 Z2944 121)⟩,⟨⟨(R Z677 u30 30),Z4019,(R Z677 u30 30),(R Z677 u30 30)⟩,(R (R Z1338 u92 92) u122 122),Z2346,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3566,(R u1 Z43 1),(R u1 Z43 1)⟩,Z864,(R u91 Z1592 91),Z2607⟩,⟨⟨(R u7 Z343 7),Z3830,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1006,(R u37 (R Z1888 u5 5) 37),Z2796⟩,⟨⟨(R u91 Z525 91),(R Z3953 u48 48),(R u91 Z525 91),(R u91 Z525 91)⟩,(R u56 Z1191 56),Z2156,(R u57 Z3118 57)⟩,⟨⟨Z705,Z4056,Z705,Z705⟩,(R (R Z1418 u27 27) u60 60),Z2370,Z3324⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3617,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z888,Z1641,Z2647⟩,⟨⟨(R u65 Z418 65),Z3881,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1058,(R u37 Z1913 37),(R Z2853 u120 120)⟩,⟨⟨Z574,Z3974,Z574,Z574⟩,Z1222,(R (R u107 Z2220 107) u123 123),(R (R (R Z3181 u30 30) u58 58) u64 64)⟩,⟨⟨(R u71 Z746 71),Z4082,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1499,(R u107 Z2415 107),Z3385⟩⟩,⟨⟨⟨Z184,Z3710,Z184,Z184⟩,Z910,(R u101 (R u65 Z1698 65) 101),Z2700⟩,⟨⟨Z457,Z3908,Z457,Z457⟩,Z1115,(R u37 (R u7 Z1971 7) 37),(R u57 Z2919 57)⟩,⟨⟨Z626,Z3997,Z626,Z626⟩,(R u121 (R u91 Z1277 91) 121),(R u37 Z2281 37),Z3211⟩,⟨⟨Z788,Z4115,Z788,Z788⟩,Z1542,(R u57 Z2493 57),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3515,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z828 1),Z4153,(R u1 Z828 1),(R u1 Z828 1)⟩,(R Z1579 u27 27),Z2568⟩,⟨⟨(R u71 Z327 71),Z3786,(R u71 Z327 71),(R u71 Z327 71)⟩,Z971,(R Z1814 u100 100),Z2762⟩,⟨⟨Z486,Z3938,Z486,Z486⟩,(R u71 Z1167 71),(R u121 (R u107 Z2106 107) 121),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩,⟨⟨Z685,Z4024,Z685,Z685⟩,(R u91 Z1381 91),(R Z2351 u48 48),(R u124 Z3296 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3582,(R u65 Z62 65),(R u65 Z62 65)⟩,Z871,Z1606,Z2618⟩,⟨⟨(R u71 Z365 71),Z3854,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1021 u92 92),(R u101 Z1892 101),(R Z2802 u120 120)⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z3959,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,(R u56 Z1197 56),(R Z2167 u122 122),(R u121 Z3136 121)⟩,⟨⟨(R u7 Z714 7),Z4063,(R u7 Z714 7),(R u7 Z714 7)⟩,(R Z1472 u30 30),Z2374,Z3332⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3654,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z895,(R Z1653 u92 92),(R u56 (R u36 Z2653 36) 56)⟩,⟨⟨Z436,Z3886,Z436,Z436⟩,(R Z1073 u69 69),(R u101 Z1932 101),(R u56 Z2860 56)⟩,⟨⟨(R Z593 u92 92),Z3980,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1233 u120 120),(R u36 Z2238 36),Z3187⟩,⟨⟨Z758,Z4086,Z758,Z758⟩,Z1530,Z2432,Z3401⟩⟩,⟨⟨⟨Z261,Z3733,Z261,Z261⟩,Z915,(R u36 Z1723 36),Z2722⟩,⟨⟨Z462,Z3913,Z462,Z462⟩,Z1125,(R u101 (R u71 Z1997 71) 101),(R u57 Z2923 57)⟩,⟨⟨Z635,Z4002,Z635,Z635⟩,Z1291,Z2299,(R Z3233 u64 64)⟩,⟨⟨Z796,Z4121,Z796,Z796⟩,Z1546,(R u57 Z2506 57),Z3452⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3527,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u65 Z843 65),Z4161,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1583,Z2580⟩,⟨⟨(R u71 Z332 71),Z3801,(R u71 Z332 71),(R u71 Z332 71)⟩,Z993,(R u36 Z1829 36),(R u56 Z2767 56)⟩,⟨⟨Z490,Z3942,Z490,Z490⟩,(R u71 Z1174 71),(R Z2138 u58 58),(R u124 (R (R Z3103 u92 92) u123 123) 124)⟩,⟨⟨Z694,Z4029,Z694,Z694⟩,(R (R (R u91 Z1390 91) u92 92) u123 123),Z2359,Z3306⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3593,(R u65 Z66 65),(R u65 Z66 65)⟩,Z878,Z1623,Z2627⟩,⟨⟨(R u71 Z370 71),Z3873,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1028,(R u101 Z1899 101),(R u56 Z2808 56)⟩,⟨⟨Z559,Z3964,Z559,Z559⟩,(R u56 Z1201 56),(R u107 Z2198 107),(R u121 Z3143 121)⟩,⟨⟨(R u7 Z722 7),Z4068,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1489,Z2379,Z3339⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,Z902,(R Z1657 u92 92),(R u56 Z2660 56)⟩,⟨⟨Z446,Z3898,Z446,Z446⟩,(R Z1100 u30 30),(R u101 Z1937 101),(R u56 Z2869 56)⟩,⟨⟨(R Z598 u92 92),Z3985,(R Z598 u92 92),(R Z598 u92 92)⟩,(R u57 Z1244 57),(R u124 (R u107 Z2255 107) 124),Z3199⟩,⟨⟨Z769,Z4092,Z769,Z769⟩,Z1534,Z2482,Z3427⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3750,(R Z270 u5 5),(R Z270 u5 5)⟩,Z924,(R u36 Z1728 36),(R u101 Z2736 101)⟩,⟨⟨Z472,Z3920,Z472,Z472⟩,Z1129,(R u56 (R u36 Z2023 36) 56),(R u57 Z2927 57)⟩,⟨⟨(R Z651 u69 69),Z4007,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1312 u58 58),(R u101 Z2313 101),Z3240⟩,⟨⟨Z800,Z4129,Z800,Z800⟩,Z1550,(R u121 Z2523 121),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3534,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u65 Z851 65),Z1588,(R Z2591 u122 122)⟩,⟨⟨(R u7 Z336 7),Z3826,(R u7 Z336 7),(R u7 Z336 7)⟩,Z999,(R u36 Z1842 36),Z2772⟩,⟨⟨Z494,Z3947,Z494,Z494⟩,Z1183,(R Z2143 u58 58),(R u57 Z3111 57)⟩,⟨⟨Z701,Z4051,Z701,Z701⟩,Z1405,Z2366,Z3318⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R u65 Z70 65),(R u65 Z70 65)⟩,Z882,(R (R Z1630 u30 30) u64 64),(R Z2642 u123 123)⟩,⟨⟨(R u1 Z396 1),Z3877,(R u1 Z396 1),(R u1 Z396 1)⟩,(R Z1049 u5 5),(R u37 Z1908 37),Z2817⟩,⟨⟨Z569,Z3969,Z569,Z569⟩,Z1210,(R u107 Z2211 107),Z3155⟩,⟨⟨(R u71 Z739 71),Z4073,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1495,(R (R Z2407 u43 43) u48 48),Z3378⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3670,(R u36 Z161 36),(R u36 Z161 36)⟩,Z906,(R u37 (R u1 Z1672 1) 37),Z2677⟩,⟨⟨Z453,Z3902,Z453,Z453⟩,Z1105,(R u101 Z1941 101),(R u56 Z2882 56)⟩,⟨⟨Z609,Z3990,Z609,Z609⟩,(R u121 Z1270 121),(R u124 Z2265 124),(R Z3206 u122 122)⟩,⟨⟨(R Z780 u48 48),Z4100,(R Z780 u48 48),(R Z780 u48 48)⟩,Z1538,Z2486,Z3436⟩⟩,⟨⟨⟨Z290,Z3769,Z290,Z290⟩,Z947,Z1757,(R u101 Z2745 101)⟩,⟨⟨Z478,(R Z3926 u48 48),Z478,Z478⟩,(R u7 Z1143 7),(R (R Z2058 u100 100) u120 120),(R u121 Z2940 121)⟩,⟨⟨Z659,Z4012,Z659,Z659⟩,Z1322,Z2329,(R Z3258 u123 123)⟩,⟨⟨Z806,Z4134,Z806,Z806⟩,Z1555,Z2537,Z3500⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
