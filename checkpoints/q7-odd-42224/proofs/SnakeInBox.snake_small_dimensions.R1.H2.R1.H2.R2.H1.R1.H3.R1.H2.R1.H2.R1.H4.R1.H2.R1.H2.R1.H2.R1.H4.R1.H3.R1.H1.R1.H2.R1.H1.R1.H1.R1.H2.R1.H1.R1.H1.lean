import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2366294 : Store4 := (node (node (node (node (node (lf 57349) (lf 12282388643) (lf 15772475619) (lf 138551351017536)) (node (lf 11879587985) (lf 106115691405495) (lf 208915598770236) (lf 11879587985)) (node (lf 121506572230805) (lf 12175328519692063703106) (lf 3440993) (lf 121506572230805)) (node (lf 12282290339) (lf 123709622395033) (lf 15302098972) (lf 12282290339))) (node (node (lf 4630814725) (lf 99517749035156) (lf 16846266603) (lf 1867976)) (node (lf 46732801155093) (lf 9371810785588483047582) (lf 1153061708313116862) (lf 46732801155093)) (node (lf 12819095703) (lf 15906480325) (lf 10469212167) (lf 12819095703)) (node (lf 101166882275464) (lf 123709890978005) (lf 15302230060) (lf 101166882275464))) (node (node (lf 1188959098322862084) (lf 12416622745) (lf 1135037413930598604) (lf 138552693194836)) (node (lf 7822230220957683957892) (lf 565315) (lf 3162383) (lf 7822230220957683957892)) (node (lf 106113677893785) (lf 14430150867) (lf 1753095) (lf 106113677893785)) (node (lf 130303739076749) (lf 9298167940976811344076) (lf 12483739706) (lf 130303739076749))) (node (node (lf 112711552966797) (lf 33539064504349) (lf 2056371) (lf 112711552966797)) (node (lf 6789122479188201341064) (lf 8412670170696942895236) (lf 3277119) (lf 6789122479188201341064)) (node (lf 11611185315) (lf 119311441748167) (lf 14362542104) (lf 11611185315)) (node (lf 16040583343) (lf 123710025212121) (lf 13423296570) (lf 16040583343)))) (node (node (node (lf 1106053) (lf 6863008549520194945170) (lf 129757741859012) (lf 14228676692)) (node (lf 1812127763) (lf 106115691372719) (lf 140754468946156) (lf 1812127763)) (node (lf 121506572181645) (lf 1925325) (lf 3408241) (lf 121506572181645)) (node (lf 15503646887) (lf 14832853203) (lf 98967589650476) (lf 15503646887))) (node (node (lf 11074183301) (lf 7010591510958326464662) (lf 16040943787) (lf 14228774996)) (node (lf 99516339626131) (lf 1441187619047702560) (lf 141304358772929) (lf 99516339626131)) (node (lf 35736342732825) (lf 663631) (lf 12080701492) (lf 35736342732825)) (node (lf 102816082665643) (lf 121510733455517) (lf 12215287860) (lf 102816082665643))) (node (node (lf 13490004101) (lf 1414164371881811994) (lf 1135037413527748780) (lf 16913186940)) (node (lf 100615985504407) (lf 1859779) (lf 3408153) (lf 100615985504407)) (node (lf 106113677861009) (lf 14430134419) (lf 1867911) (lf 106113677861009)) (node (lf 1062944631225090188) (lf 1826911) (lf 1638582) (lf 1062944631225090188))) (node (node (lf 647215) (lf 35738221977629) (lf 137454121795762) (lf 647215)) (node (lf 1269787) (lf 8486430125394151096454) (lf 3440961) (lf 1269787)) (node (lf 125905692565667) (lf 999917878962176150) (lf 94568469331996) (lf 125905692565667)) (node (lf 11879702701) (lf 141302345474265) (lf 123157785346106) (lf 11879702701)))) (node (node (node (lf 1335431) (lf 169328347742228) (lf 1062975421309026468) (lf 1884227)) (node (lf 10403111059) (lf 140200686117023) (lf 141304358887615) (lf 10403111059)) (node (lf 990878240020267148) (lf 1925339) (lf 3375485) (lf 990878240020267148)) (node (lf 12416589991) (lf 9224371956933029675162) (lf 11543273516) (lf 12416589991))) (node (node (lf 1105927) (lf 855785096552431766) (lf 8389500973) (lf 1884239)) (node (lf 99516071190661) (lf 141300197630113) (lf 3285391) (lf 99516071190661)) (node (lf 53330676293657) (lf 1695943) (lf 12886007872) (lf 53330676293657)) (node (lf 1053937981860438178) (lf 123709890928797) (lf 13423247412) (lf 1053937981860438178))) (node (node (lf 13490135177) (lf 1126004372998078618) (lf 1076488969238724782) (lf 138553498501216)) (node (lf 118209782210711) (lf 125907840344261) (lf 3490077) (lf 118209782210711)) (node (lf 11208532131) (lf 186923151433796) (lf 2080903) (lf 11208532131)) (node (lf 11879702695) (lf 140202833862815) (lf 1753270) (lf 11879702695))) (node (node (lf 1433745) (lf 68723839311901) (lf 16980598971) (lf 1433745)) (node (lf 120409073885339) (lf 972891882211819716) (lf 3342661) (lf 120409073885339)) (node (lf 15369347237) (lf 123709622509781) (lf 105563585773596) (lf 15369347237)) (node (lf 106114751766673) (lf 9445746397716005191888) (lf 17047175226) (lf 106114751766673)))) (node (node (node (lf 873787397950718084) (lf 101716973625493) (lf 130857387704486) (lf 1638479)) (node (lf 29139004497941) (lf 140200551866543) (lf 140203773386943) (lf 29139004497941)) (node (lf 12819112095) (lf 14027432133) (lf 3506557) (lf 12819112095)) (node (lf 828759099600830600) (lf 53332555767837) (lf 13892943916) (lf 828759099600830600))) (node (node (lf 1237127) (lf 12953526455) (lf 139104127590605) (lf 2080975)) (node (lf 117110136348821) (lf 1153027620231053472) (lf 3547567) (lf 117110136348821)) (node (lf 106113677910169) (lf 114912724066449) (lf 1638535) (lf 106113677910169)) (node (lf 90673421238059478307651596) (lf 139103053717709) (lf 15302295604) (lf 90673421238059478307651596))) (node (node (lf 95117487743109) (lf 35738222026797) (lf 663601) (lf 2080996)) (node (lf 1261025489527685140) (lf 125907571875973) (lf 3424565) (lf 1261025489527685140)) (node (lf 15235080355) (lf 990910679573217428) (lf 102264782405656) (lf 15235080355)) (node (lf 12819226795) (lf 1843297) (lf 16912924796) (lf 12819226795))) (node (node (lf 10805715085) (lf 1564735) (lf 16846250171) (lf 10805715085)) (node (lf 85835946946058649289785356) (lf 972891882211803272) (lf 3391829) (lf 85835946946058649289785356)) (node (lf 99517413499013) (lf 123709622509721) (lf 13892812828) (lf 99517413499013)) (node (lf 12550840499) (lf 9445746397715736690848) (lf 116561118134336) (lf 12550840499))))) (node (node (node (node (lf 155655) (lf 12282388627) (lf 15504007331) (lf 17047224384)) (node (lf 14027071633) (lf 106115691405487) (lf 208915598639164) (lf 14027071633)) (node (lf 121506572230797) (lf 1695949) (lf 3490145) (lf 121506572230797)) (node (lf 15503515811) (lf 1008925627905540248) (lf 15436316700) (lf 15503515811))) (node (node (lf 10000343173) (lf 101167217803412) (lf 15906726059) (lf 1884360)) (node (lf 46732801187861) (lf 1581121) (lf 1148555359906676926) (lf 46732801187861)) (node (lf 14966579351) (lf 15906611405) (lf 10470088732) (lf 14966579351)) (node (lf 101166882259080) (lf 139103322218715) (lf 15436447788) (lf 101166882259080))) (node (node (lf 9731907717) (lf 12953526425) (lf 1135037413930598572) (lf 15034138720)) (node (lf 1237015) (lf 1614019) (lf 3211535) (lf 1237015)) (node (lf 106113677893777) (lf 14698586323) (lf 1753223) (lf 106113677893777)) (node (lf 792728653582860428) (lf 9298167940976811344028) (lf 12886392896) (lf 792728653582860428))) (node (node (lf 253969) (lf 68723570860085) (lf 1859795) (lf 253969)) (node (lf 7969822186296669536392) (lf 8412670172895966150788) (lf 3326271) (lf 7969822186296669536392)) (node (lf 12148056227) (lf 119311441649815) (lf 15302066200) (lf 12148056227)) (node (lf 1450033) (lf 123710025212113) (lf 13893058618) (lf 1450033)))) (node (node (node (lf 1335429) (lf 1482805) (lf 129757741858980) (lf 1753283)) (node (lf 10134659219) (lf 106115691372703) (lf 140754468946140) (lf 10134659219)) (node (lf 720662262378037388) (lf 1794255) (lf 3449251) (lf 720662262378037388)) (node (lf 127005875298467) (lf 16846135515) (lf 12215222316) (lf 127005875298467))) (node (node (lf 13221666949) (lf 855785096552530086) (lf 9224444023324234498218) (lf 1753167)) (node (lf 117110136283283) (lf 1441187618913386528) (lf 141304291885280) (lf 117110136283283)) (node (lf 53328528777241) (lf 778319) (lf 1490951) (lf 53328528777241)) (node (lf 102815948431523) (lf 139103053766813) (lf 102266661453876) (lf 102815948431523))) (node (node (lf 10268844169) (lf 105015911211163) (lf 140203773485287) (lf 2080982)) (node (lf 118208171548823) (lf 1613893) (lf 3424537) (lf 118208171548823)) (node (lf 123705863905425) (lf 14698569875) (lf 1884167) (lf 123705863905425)) (node (lf 1062946280693858444) (lf 123710025195735) (lf 1491023) (lf 1062946280693858444))) (node (node (lf 9961593105864873607174) (lf 68723839311925) (lf 17114833147) (lf 9961593105864873607174)) (node (lf 102815008792731) (lf 8486466157489704943750) (lf 3522881) (lf 102815008792731)) (node (lf 125906229436579) (lf 972895731106496662) (lf 98966515908636) (lf 125906229436579)) (node (lf 12953460911) (lf 141302345474257) (lf 15302344762) (lf 12953460911)))) (node (node (node (lf 1335443) (lf 1387141674136010772) (lf 129757741613220) (lf 1884355)) (node (lf 14161240211) (lf 105015911309487) (lf 141304358756543) (lf 14161240211)) (node (lf 990879889489035404) (lf 1053962173398220994) (lf 3391869) (lf 990879889489035404)) (node (lf 11879637129) (lf 1810525) (lf 13087637548) (lf 11879637129))) (node (node (lf 73735) (lf 855784546461073558) (lf 139104127639781) (lf 1884367)) (node (lf 117108257235077) (lf 869299194036617376) (lf 3416479) (lf 117108257235077)) (node (lf 53330676293649) (lf 1827023) (lf 1597447) (lf 53330676293649)) (node (lf 1053944579064422562) (lf 139103322218701) (lf 13893009460) (lf 1053944579064422562))) (node (node (lf 7379382255801213173892) (lf 1126004372998013082) (lf 1144045712696787118) (lf 17047486560)) (node (lf 6715326495144419672198) (lf 112713432342661) (lf 3522861) (lf 6715326495144419672198)) (node (lf 11476967587) (lf 186923151433748) (lf 94568200896536) (lf 11476967587)) (node (lf 12819243183) (lf 140202699612375) (lf 15033876576) (lf 12819243183))) (node (node (lf 927837191354318982) (lf 33538661785629) (lf 17114816747) (lf 927837191354318982)) (node (lf 981871590655615122) (lf 936859236700815496) (lf 3195211) (lf 981871590655615122)) (node (lf 12148056197) (lf 119311441764553) (lf 13087506460) (lf 12148056197)) (node (lf 12953460881) (lf 8302034753247350751392) (lf 13087801408) (lf 12953460881)))) (node (node (node (lf 2483101701) (lf 101167217918116) (lf 127008761233574) (lf 14228717652)) (node (lf 46731190542357) (lf 140200551866527) (lf 1153061709118554334) (lf 46731190542357)) (node (lf 14966595743) (lf 14832771277) (lf 3539325) (lf 14966595743)) (node (lf 101166882275492) (lf 68725987057693) (lf 116559775957036) (lf 101166882275492))) (node (node (lf 1368199) (lf 106115288719513) (lf 139104127590573) (lf 14363033684)) (node (lf 117110136283269) (lf 9445602264933327044768) (lf 3178761) (lf 117110136283269)) (node (lf 123705863954585) (lf 123709085556881) (lf 1105999) (lf 123705863954585)) (node (lf 97318390292645) (lf 121510330736797) (lf 15436513332) (lf 97318390292645))) (node (node (lf 95118293082253) (lf 35738222026781) (lf 1657385143260282928) (lf 16913318012)) (node (lf 1261025489527685128) (lf 125908377247941) (lf 3506485) (lf 1261025489527685128)) (node (lf 15235113123) (lf 972894631594852500) (lf 105563317338136) (lf 15235113123)) (node (lf 16040452267) (lf 1585320401457348640) (lf 2080950) (lf 16040452267))) (node (node (lf 14026940557) (lf 35738356244527) (lf 16846119099) (lf 14026940557)) (node (lf 85837127663781805736280084) (lf 647245) (lf 3424597) (lf 85837127663781805736280084)) (node (lf 125906229502117) (lf 119311441666201) (lf 116558702215196) (lf 125906229502117)) (node (lf 12148170915) (lf 15504023779) (lf 14362869824) (lf 12148170915))))) (node (node (node (node (lf 286727) (lf 12550824099) (lf 15772442787) (lf 1638595)) (node (lf 14027202705) (lf 106115691405471) (lf 1711436585126035516) (lf 14027202705)) (node (lf 121506840682645) (lf 1679555) (lf 3514795) (lf 121506840682645)) (node (lf 12282355879) (lf 1008925627771322520) (lf 138548935098396) (lf 12282355879))) (node (node (lf 11074084997) (lf 105015777091735) (lf 16040943843) (lf 16913072252)) (node (lf 86321931657363) (lf 11806208975238779502624) (lf 141304359002337) (lf 86321931657363)) (node (lf 1318945) (lf 14832738445) (lf 11543085063) (lf 1318945)) (node (lf 32438613270563) (lf 123709890977949) (lf 138550008840236) (lf 32438613270563))) (node (node (lf 110510650499205) (lf 864792845495992472) (lf 1067481769849749676) (lf 1867990)) (node (lf 1252017190627065862) (lf 1630403) (lf 3260687) (lf 1252017190627065862)) (node (lf 123705863938193) (lf 14295916691) (lf 15033171975) (lf 123705863938193)) (node (lf 1062946280693907620) (lf 9298154428528259072156) (lf 1491011) (lf 1062946280693907620))) (node (node (lf 647185) (lf 68723570860061) (lf 1859763) (lf 647185)) (node (lf 7969822190145161576584) (lf 127008023060679) (lf 3350935) (lf 7969822190145161576584)) (node (lf 15369281699) (lf 118211661586583) (lf 15436283928) (lf 15369281699)) (node (lf 4362477613) (lf 141302345490653) (lf 116560715481146) (lf 4362477613)))) (node (node (node (lf 1597573) (lf 169328817643556) (lf 1062975421309026468) (lf 15033983072)) (node (lf 10403094675) (lf 140200686117047) (lf 139105000063196) (lf 10403094675)) (node (lf 990879889489084564) (lf 1794243) (lf 3187075) (lf 990879889489084564)) (node (lf 127005875364007) (lf 14832853147) (lf 102266124582956) (lf 127005875364007))) (node (node (lf 13221798021) (lf 855785096552530070) (lf 1941613) (lf 1753295)) (node (lf 86321931657349) (lf 141300197744825) (lf 141304157438144) (lf 86321931657349)) (node (lf 53330676293661) (lf 909391) (lf 1491079) (lf 53330676293661)) (node (lf 129205167038635) (lf 123709890928845) (lf 105565196386356) (lf 129205167038635))) (node (node (lf 110511187435657) (lf 855786745484361882) (lf 131407411994799) (lf 15302656096)) (node (lf 118209782161559) (lf 1459208065340948484) (lf 3490073) (lf 118209782161559)) (node (lf 123708011454617) (lf 8043744303020015894674) (lf 1884295) (lf 123708011454617)) (node (lf 1433647) (lf 140202833862875) (lf 1695926) (lf 1433647))) (node (node (lf 1187975) (lf 35738221912093) (lf 16980599019) (lf 1187975)) (node (lf 102814874558611) (lf 119310502125765) (lf 3547567) (lf 102814874558611)) (node (lf 12148121765) (lf 999917878962077846) (lf 12215091228) (lf 12148121765)) (node (lf 12953460909) (lf 123709890896033) (lf 15436562490) (lf 12953460909)))) (node (node (node (lf 1597587) (lf 101716973740197) (lf 131407143526599) (lf 16913031292)) (node (lf 1220629) (lf 105015911309471) (lf 140204578824415) (lf 1220629)) (node (lf 4228112407) (lf 6241755205) (lf 3416479) (lf 4228112407)) (node (lf 12416508041) (lf 68725718605909) (lf 13423181868) (lf 12416508041))) (node (node (lf 188423) (lf 12416639157) (lf 130307900350637) (lf 16913129596)) (node (lf 117110136316053) (lf 1153027620231119024) (lf 3449251) (lf 117110136316053)) (node (lf 106113677910173) (lf 1958095) (lf 1105987) (lf 106113677910173)) (node (lf 1417261) (lf 123709890863261) (lf 116560312827956) (lf 1417261))) (node (node (lf 9887797112474236461060) (lf 1126002723126591642) (lf 893009) (lf 1884388)) (node (lf 7895918115861830975622) (lf 125908377215173) (lf 3375413) (lf 7895918115861830975622)) (node (lf 12013838499) (lf 186922681532436) (lf 98966247473176) (lf 12013838499)) (node (lf 16040468655) (lf 140202699579551) (lf 1867958) (lf 16040468655))) (node (node (lf 1140957193) (lf 68723570810925) (lf 17114816731) (lf 1140957193)) (node (lf 981886983952621714) (lf 972888033719779464) (lf 3260747) (lf 981886983952621714)) (node (lf 15369412773) (lf 119311441764505) (lf 13423050780) (lf 15369412773)) (node (lf 864788446912544912) (lf 9445746397716005191840) (lf 13423345728) (lf 864788446912544912)))) (node (node (node (lf 4630585349) (lf 101167217918100) (lf 130857387475110) (lf 1753288)) (node (lf 29138736029701) (lf 140200551833775) (lf 1153061709118554302) (lf 29138736029701)) (node (lf 10671579287) (lf 15906513101) (lf 3383707) (lf 10671579287)) (node (lf 96768164659336) (lf 68725718556749) (lf 14362705964) (lf 96768164659336))) (node (node (lf 1630343) (lf 12416639129) (lf 130307497500845) (lf 15302557780)) (node (lf 6641530511650192507012) (lf 1153027619828400288) (lf 3326217) (lf 6641530511650192507012)) (node (lf 123708011454623) (lf 123709085524113) (lf 1695879) (lf 123708011454623)) (node (lf 130303739125925) (lf 139103053717661) (lf 138550545711156) (lf 130303739125925))) (node (node (lf 112710479126669) (lf 68723839311931) (lf 2056419) (lf 2080998)) (node (lf 1261025489527668744) (lf 125908377182341) (lf 3522869) (lf 1261025489527668744)) (node (lf 8338730055520019054755) (lf 990909030104334484) (lf 13423018008) (lf 8338730055520019054755)) (node (lf 12819226791) (lf 1585320401457250336) (lf 105565599039546) (lf 12819226791))) (node (node (lf 11879456905) (lf 35738356244511) (lf 2072701) (lf 11879456905)) (node (lf 88521223397525) (lf 745551) (lf 3490133) (lf 88521223397525)) (node (lf 125905692565637) (lf 123709622493385) (lf 14362574876) (lf 125905692565637)) (node (lf 12148170899) (lf 15772459235) (lf 15302393920) (lf 12148170899))))) (node (node (node (node (lf 9518817198302440767492) (lf 12550824083) (lf 8634112179769926238370) (lf 1597519)) (node (lf 7674638256168252833928) (lf 140200686117051) (lf 1153060609606910172) (lf 7674638256168252833928)) (node (lf 121506840682637) (lf 1794253) (lf 3285391) (lf 121506840682637)) (node (lf 15503581351) (lf 14967087323) (lf 17046929436) (lf 15503581351))) (node (node (lf 13221568645) (lf 105015642841255) (lf 16846282987) (lf 2080968)) (node (lf 99516071190675) (lf 1441187619047702576) (lf 141304359002305) (lf 99516071190675)) (node (lf 35736342749209) (lf 8707854109071898083468) (lf 11543830572) (lf 35736342749209)) (node (lf 58827831877675) (lf 139103053766869) (lf 17047060524) (lf 58827831877675))) (node (node (lf 10268778629) (lf 1531963) (lf 1135037413930401964) (lf 1884374)) (node (lf 100615582834835) (lf 1728707) (lf 3162391) (lf 100615582834835)) (node (lf 123708011454621) (lf 14698602707) (lf 15033491552) (lf 123708011454621)) (node (lf 1062946280693907596) (lf 9298167940976408625308) (lf 1597622) (lf 1062946280693907596))) (node (node (lf 647199) (lf 35738221977645) (lf 1728691) (lf 647199)) (node (lf 7969822190145161560200) (lf 7896134315035445444742) (lf 3408193) (lf 7969822190145161560200)) (node (lf 99517413499043) (lf 999917878962176198) (lf 17046896664) (lf 99517413499043)) (node (lf 4362477585) (lf 123710025212065) (lf 14362820666) (lf 4362477585)))) (node (node (node (lf 1204359) (lf 169328817643540) (lf 125909249589412) (lf 1867971)) (node (lf 12013707411) (lf 140200686117039) (lf 140754468831452) (lf 12013707411)) (node (lf 990879889489084556) (lf 1925315) (lf 3219847) (lf 990879889489084556)) (node (lf 8486322024707295297670) (lf 14698569883) (lf 105564659515436) (lf 8486322024707295297670))) (node (node (lf 7231862348606289805445) (lf 828762948696850582) (lf 8389501035) (lf 15033172047)) (node (lf 99516339658901) (lf 141300197695665) (lf 3195139) (lf 99516339658901)) (node (lf 35736342700049) (lf 1712335) (lf 12483354682) (lf 35736342700049)) (node (lf 129205167022243) (lf 139103322218709) (lf 13087703092) (lf 129205167022243))) (node (node (lf 13490069641) (lf 1126004372998078634) (lf 140203773452463) (lf 15436873824)) (node (lf 118209782145171) (lf 117111747322053) (lf 3391773) (lf 118209782145171)) (node (lf 123708011454609) (lf 1744981) (lf 16912539772) (lf 123708011454609)) (node (lf 4228259887) (lf 140202833862871) (lf 14228570196) (lf 4228259887))) (node (node (lf 1302673) (lf 68723839311917) (lf 16980599003) (lf 1302673)) (node (lf 120407060603027) (lf 119310502125705) (lf 3178821) (lf 120407060603027)) (node (lf 11611185285) (lf 999917328870719638) (lf 102265050841116) (lf 11611185285)) (node (lf 11879686289) (lf 141302345474209) (lf 138550948364346) (lf 11879686289)))) (node (node (node (lf 1597603) (lf 101716973740181) (lf 130857387704518) (lf 2080963)) (node (lf 46730922074131) (lf 140200551866551) (lf 140204578824383) (lf 46730922074131)) (node (lf 10805829783) (lf 5167947789) (lf 3441021) (lf 10805829783)) (node (lf 12416491657) (lf 68725987057749) (lf 11543371820) (lf 12416491657))) (node (node (lf 1122439) (lf 101717107974297) (lf 139104127639725) (lf 2080847)) (node (lf 99516339626117) (lf 1153027620231119008) (lf 3514795) (lf 99516339626117)) (node (lf 123705863954589) (lf 1712209) (lf 1597575) (lf 123705863954589)) (node (lf 90673421238059478307651620) (lf 139103322218653) (lf 14362771508) (lf 90673421238059478307651620))) (node (node (lf 86321394720901) (lf 35738222026805) (lf 892977) (lf 16913301628)) (node (lf 1253401) (lf 117111478853765) (lf 3391797) (lf 1253401)) (node (lf 11476983971) (lf 990910679573217476) (lf 12215058456) (lf 11476983971)) (node (lf 11745452199) (lf 8265145767599913156766) (lf 1884342) (lf 11745452199))) (node (node (lf 3288473609) (lf 68723570810909) (lf 17114816699) (lf 3288473609)) (node (lf 1286173) (lf 972891882211819656) (lf 3342667) (lf 1286173)) (node (lf 15369281669) (lf 123709622509769) (lf 10469629980) (lf 15369281669)) (node (lf 12282405043) (lf 9445746397716005126304) (lf 13893107776) (lf 12282405043)))) (node (node (node (lf 2483134469) (lf 828761849185206420) (lf 1925227) (lf 15034024032)) (node (lf 46730922074117) (lf 140200551833759) (lf 1153061709118423230) (lf 46730922074117)) (node (lf 12819095707) (lf 14832738501) (lf 10201653272) (lf 12819095707)) (node (lf 101166211170440) (lf 68725718556701) (lf 123156845821996) (lf 101166211170440))) (node (node (lf 1122313) (lf 12953526453) (lf 139104127393965) (lf 15436775508)) (node (lf 7822230218758660702340) (lf 1597507) (lf 3195149) (lf 7822230218758660702340)) (node (lf 88521223381137) (lf 941365585509941392) (lf 14228185172) (lf 88521223381137)) (node (lf 130303739125901) (lf 139103053652125) (lf 17047126068) (lf 130303739125901))) (node (node (lf 95118293049477) (lf 33539064504365) (lf 2056403) (lf 17047715964)) (node (lf 119307280507029) (lf 7822338331541218279556) (lf 3359035) (lf 119307280507029)) (node (lf 1351717) (lf 990910679573102740) (lf 13892780056) (lf 1351717)) (node (lf 16040452263) (lf 1585320401323032608) (lf 13087752250) (lf 16040452263))) (node (node (lf 14026940553) (lf 1432179320012783646) (lf 208915598770268) (lf 14026940553)) (node (lf 121506840682651) (lf 876623) (lf 3408225) (lf 121506840682651)) (node (lf 125906229436549) (lf 119311307448473) (lf 123155772080156) (lf 125906229436549)) (node (lf 12550856883) (lf 15369789603) (lf 15436611648) (lf 12550856883))))))
set_option maxRecDepth 524288 in
private def p2366294 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x83a0c3c28b051201ca0a8c4a9079e0fe418d833d0cce1df209ec1510ed20cbc19f81870ab6147c2af828d04720aec24f84610456061409e82b685770f9c1e882bb07c307cc3584187847a061c0a6828d0e360aec0f583ed07c60f843bd43ed8942127c19a8461084e08ac0c4845083eb0a7414f8072830f14c42fb85f3047a06d42fe85ff0bea0fec0c4876f00a20e040c38419034204ec24c81f5078f0cf41fc433f8952156c11e85310bee17cc2fe85ff07f606243b7849108310cbe0a8832f0952170a197c1510ed21dd42ab85c30ba20fb412183c704860c6c1f6832f0cda0cfc0f580510d3a00e4065c0cb00e51df6148849e8eeb1da42ab81510b860534121877503e607ac3bd83810a72173414882b68ef70fe419983d100e600e401b80e48eeb053433647718096021a336c2430579142e184866c82a3054427dc5fd0bfe17d42fd876d0b85054623e834f036a1dd41c9876904ea0544218848509b2145c28584fb02be158c20982cb06a1054623e834f036a1dd41c9827502a2057c3b88413059610c424285170a1613ec1a8477783fe09423b8c15f0486175432a81890c4201440cf4151872609d426c402d88fa0d3c0da87750ef20f0c016822d045600e406381510ee100b623287770072102401686888ef30c1418683c08eef08c401d8689015a009407047758646111c3b9c3110781061e0c3844f08311dc60bb801889b3136410643c783e60af21e1c3c7060e0f0a3b7c18907f608ac118841b0d120334173871580921c523b6c1890e411dae29780728ed309d4050820f072602843424703841e136626c870309051d9e06183c906d11d9621481b08ec705840d581c28ec306ac0ae475f809e068209fc05b027e044a3aec40308d11aee11c86ba8eb707b415a4759841e1a16342835287070d741af834107051d5e1cd84828eab08fc11144f784d6180a180c4f706011d4e05084d68ea307e411044d781ba135c107474f84ae083a3a6c34106e60d6235ac22f045a077435a471f88f21c7a3a5c26309051d2613c8232899b061435d80c301b2133428284db0e5e066a3a3c05105e91d161cb83528e870b941e5841708020c4a3a0c263041d1c0638083528d37060434d46b78d6e1332265c50b0995130e261806a8e7f10fc394473d831208aa39dc175047e086a39cc17b04411cde067822e8e6b03341b5473382620362398c1e505551cbe0af82108e5b0184089472b81420d52237c46b0c2e18e4237872b08721962395c46b0cb211ac30b863908de1cac16886268e57117420444f5830208aa258c301096213d2394c06103951c9e28284cc8ce70b6420742a5845e08ac061827901b20a9433984ca8e4b06b40e4414b8e2205dc0cf840b081e0c8401382de827704ec0a54723819a08ba390c3fb0d551c4e1d387128e3f07fc14082508e3b0c8c211831281e702341c680f28e3705240f9824305751c660fc821a8e2f01ac13f84c50a0e138238ac177033d05f60be816900311c4e1a1835c8e2305dc387c2dd081d0f2e1e5870d868e0d9a385c5810b0615d41fd857d0ada0b940c4841a8e1302040ea80728e0f0334362470584ae0832381c50b0a2d1c0628b86ff8a1613ea37ec1ed0dd50a4e1498073052b03ac14a8250852706a414946ed83521bb237dc2d508111be6172836e89a30ffc20542938526093a25bc4b709a11bde12c85ee8deb05d410f44b38556139c25984f906a9097e2e0825f0b150a6e14c829b00e51bce238847709551bc625286ef879e127a344c2010d111bb607580728dd705840cc46d583560952142c47108ee197a141c28305090466128825502321b520f4c1e900e51ba614b822c88df11b423783128ce315fc2c285870ad2129433846e784ce095c2c64291851e0a4403946e5834205440d146e3872e0f7a370c28104591b7e0c280728dbb1a141aa46db84ce09ac2d246d982e2068a36bc207040a006236ac1d900e51b4e0b2819e8da31a8c15546cf87f61022267c515099d1b3616a86cb87f6103a364c189033d1b1e23584868d8b0b941b5467188d619c2361c2d5081d1b060c08201045d1afe146849c8d7b006416182c505e90a1614280728d77061414482308d7300640c0820104511ade282851883a7074c35ac11900e51ace0f5818503411ac60f580728d5f058c10d46ad83f6086a355c2e508351aa60fe80a704391a5634a84f88d4f10ec24446a582e20672351c66b09cd1a860b685a08c13182400c469f8bbe14bc00c469d87020534072450d848205d40cf44c78a1a131a279c06b0602130c28784f28d3708ac117812101a919c6244848b086e19c234cc3bd09151a5e33b82aa8a071414281451387b6144c34ac51509fd1a4e1a0836a8d2307f4055821c8d1f11c4234468d823a0244069468b82aa1a2610180188d0f0d041b344d789ae145426446858cfe136a260c39f0905052e0a58072897701ac02084c10a1a12ea341c0eb04a1053e02d81ca827b04f40a780728d0312d428b467f896e13f233ec1cb038e054c0d9467b82620aa433cc4830cef139c33ac5150a2519ce28584e889d7001c03584af0a1e130a25cc4b909d519c61d383b9062519be28a84f88cdb0c441e244b5896a1362335c51509ad19a612581c68ccf11cc23a8312826f051409b80728ccb0c3c00c466385aa0d5a330c1e5054d) (ReplayFast.packedGroup 6 0x54616282e881e7076c3b240a5820203ca037c0390d1900b6016806f02a208a4385406f89f60294016806e82fb0b9420b40bf85ca1d1a035c1f100d501be0e3856c805b13ec037802d066a0ccc1988639051a128c319845d082d01b623b84a2805b01bc03684fb005a0d3c105817d03760a2414580bf030d05f603784fb014b0a040dd406f8b9a01b427d802d00de02942ab85c10142098c3a085db09aa12a428e82b909be09e4148824900b603a4087413f87f6102a003c4af000d02fe02d810f0226023407a80bf0622002c0b7813e814b01bc03684fb005a0d3c10580a5057212a42ed406f80da13ec016806f0aae174c2e080a1028f0e5c1318758827f06cc0e140ad80860662037c34f041602941a7820b0b8e155c2e98147014201ba052c2ad050501b627d806d0b9a08ec159828d0c7101b627d802d08fa01b411d82b305020a24145818700b604fc08780a5015a03d41838311061a19f400c844102fa070c0ab804b0df901b627d806d07d901be0af810280db13ec016806d0522176a036c06d00de016c09f810f014a02b407a830d0032012c1f3406d88fa0a0c02d813f00da043c05280ad03a619a2081c3970205074e3b8876302e20c7400c830f0881071604081d2832707bc0f44147838a064c0a342ad80b601b4089810f005203b405f4229873e0ab20e3c39f0701064e0308192828f051c089810f038603c40768423017e0c4c011831d010d07160e28729039606ac0d6805f00320c4c36b80ed08f609420dfc1ab049d064e02f81bf0dae093412780f10711051e08786ed0385042623c824e81970cf41f940a38e4217d2036c10f0496070a026c04701c900b6016806d009a163c0658569014609dc1c987028197051c06584a90b4d032e0a380cb072604240c9855301421c0c131858d0b32149c0f981eb0de601cc07587768327051c06582af056204242cc85270b2607cc0f5819300e6029405680c90d71032e08485990a4e032c2a980a104720acc0928143026a133403940cb82120d3c23e80cb04760aca0a3c393021216640e38553014208a43818263047207cc0f582b7026a051a114c10904720ad20e3c109069e11f4065833e832708ec0f981eb00e60324070804703261a241144109851a169a026c06d009a071c0f68108870f0344116433f84760ada18dc461093d0af601c803b04650426084847d069e0f0c11c82bc8607118411542bd85660fbc15a410985020a341c981090be1071e0268393070215c207fc7010905013603680ff038e07b40264147828e01cc0ff8039007608a20a3c5e30ed501360a381bb04f2051c1c9804d04c61d2c288851b0a3a13b426f84dd04921d0407480950142042c02d82bd0abe147c0c342bd851a08ec15e83e901ce00dc31c8186809b0a041d283930bc614bc2ef818700b601342ac80a10206057c0e5871d0385013614085e30a5e061c1a7847d041601342f041c780da17f42ff85fb0eda17d2083c1ff020b11e40d6824e81ff03fc0f680ff00da041401c803b047215441468230820b03fc23e834f06061de40368105038e08e415982b5020e050c09a84ab00e6061411584610d1205bc0e581c30e3a076c1c384a28617028438141c788fa0d3c181877907260a340c3814300b617c4131870309b202540af810b0396070c1c6871c820b11f41a78281020a06ee11c82b282071a1410840ff81fe17741c98263069e11f438180a10bf617fc2ad833f0be903fe23e834f00da14c430181ff06061de423b8297049e0944149830b03561c7407f8101020603b41e08019063e0c6c0e381bb00fa00ba0e3c1cb004a0f120a8c27704c615ba036c06d0b9104160a18105038d01b62e1806d072605441c081470ad905462e885db0b8e14b42e68150870309dc156c0a30e0504263a5851b09da137438580a30e8103060b781a280b30b941b6404d8702032c19e804d010e0f1402d8059070e0fe4156869d01ce022c060406d805a170c036858b08fa0d3c3bc83c30726176c29685d30aae0284381835304c613e427e85c10a2a141414384ff0a32136c23f82110baa1154216815f08261b8c0f6831f024a072c1e08109071501b6016858b0b8607b42e1847d069e01b406583ed84860aca0f8c507098901b60f6806d0a5a11f41a780cb06060a44255866c80db11f41a783c301961de403681f1009a016c043831b07820e3408580a5015a00641f3c2430dc9094e21681ca838f0f0c18181c701fe04d403981a9049b094c230824c87c7072c216847e838f1de41e1838b038e0c9619183c0838f0c0c3bc83c307160f04192810b0dda071a1c5c38d0616042c02f86d686170e2c1c6825086070c0c18583c0878b021c192805b07890b8e16182e282a30ddc0a8438988f20c4a15dc1710d9505360b883fb08190506116822b01921b7a09ec0c701c1032e0a0814d078500b609e86270ed211f41a780cb027a0f0c32e82bb0ef2014419f85fb0c5a150c2e881410486062435981a1033e19140f981770d1600b40398121045d0cfe1bd82e5065e0f041c4838706cd0aee2b0855703121c842b140cb827a1da42b382bb0bfe1da409e85670576014429885f70be617ec1c082e507960cbc17b874306260f8c19e844d01960db2197c31f06360bc215dc39304ea10c4242851b09da13740288381029a090c073809504ea)) (q (ReplayFast.packedGroup 6 0xcd6102840302c21d82140c0f108a501c6038828086630cc419a841c8887110c1848448850300f414042bf860e0afa01bc239006d074623181d0823708e408d4109840a0422298c5e30d69052e38a814a8a170dec38340138022004a056c1ef015913d60fe8530889b11342ed44558802115225fc599097d06ee01e81ba82a300f40a843f98226043402f80ed06650cf631c800d067902c60588173043d0fc60d68254870f0e841d68016867b18e400b801506650c2e1cb826b06150a061148151067a0fe41f881450a1507ce0c4855e83d70a040ff822a815b05bc056403783120b9401b841b03e607ac1c3403783121aac2328189006d0e1e2328386836700f40d94387830e0e1c03940538b8e014c0cf41d186ae0d64015808b0591063e005802309ba00ac0d1840f03a20fec0c74013802613d2309c0ed0221035610180d48c1f0d143068467043d18360b18173058d178e01c803b045d06160c2829d045500960cd8025034113d6100869a818307bc02180c0881b080427a411d831208ba048c0910bc500de01b822b0342013c0c3411b83fe0a04116822b030a060408d81ed03e601cc206811d0e3e06c2305c16302e60cca304c1fb0d5d181e19f80a90b01181623885788bef15b4262821b043a058c29a42b38bfe07942d1411b82360aca2f9c2e505e917ae1ac835701560b0a01bc037007606822f1c11d01a90f361e68475093d17861cb84828bbf080416245c7833601f40cf427784ee09a430045b384061cda2d7c3fb02ee0594162841a8af307e4128434d8af20d320eec2e5083907660ec81dd02b9141623a85048b5b05ac35640d38626005400b82c7058a0e241e7836f06ce0de40694243802a003405e40c9848607cc0f5818700e603241184523819a0dd43494409873609dc04c8702851f113c147849c863708f436442b789ce19ac10742b58552030c3a4411b8286046a144c5ed0bce170409ac1890a45048621d8171027d046e09a8072822f0a3415b82b5022e0a2204fc1310555025e1e7836706da117c1a480d30242127a003c097013e001a08bc11702360c6a109c3fb027e10240af82cb0dba084a217c42f0901144e289848289bb008c014819e86370c6c116412386d60d9c091808b01a50f6e0b6821a87330e6426e869507b5165e1a083568b27100423440b381660d6c01380e28abf0fec20d454782ea1d52132c26b04ba16aa0ebc1310ea5027604d839f0e020992010c1d70abd006e04e801b01ba1324335866f04220084395401b803600742a345918ae60f5c0dfc205037d15ce10380ed04a1157e0ab81b08ab705b438c455983fe1b822a3c6dd042114fe393850301b21d9c1ed453d8402080c161453985aa103c231835a890b1a5c242420d89021a0410645378ad2131418845278b0602dc29345358ada02dc1e24533819e0d24362453181520882297c3970cf50d2e1a581fd08d1149e2c180a90701148e2f587210bc1099613284c08a3f02a405b830c87eb0f3c1fa451d8806062c20c451584ba098c2d645118afe02a405b80188a1f07f41e2450d8b2e14942c884f28a0f11bc24543f586ee0fd2282c34708d1036e31a8017001a00541eb403582ce1ca400b4033806a00cc06d4353858e0b24234432b86520cac1ee431586a60c541aa44fd85820d5227dc43b091911b62368433091913e635182a6869b00341a644ed8e9e095c36844eb887210cc26ac5b309a91396115822f0242022c06a44e3826204a42bf44df8b9a005c00680150789137604d839906a513660bf867283bf07dc10d41d3882e106c0ef81d2897f003425f44d5802e0054006838a89a7028410744cd816e044a262c1fd0152087225fc015002e0c4225ec2e5082e12ee2318366869b005c00a834c895712ac2b482590add12be207840b06420922255c25b04da163222ac44b082d0afe15f830d09d504260d58109002d041610381050029114e23d839088a3081c102830486bb0c8c190835c889b19740c58332888307fc14b8477049d109e0218086881b0a0c03980eb0499101e102825487df117c1ad43ed8c5206ac0d6800d002a0f9a166c579059900662a3801887af153c1eb43c58a5a0f121e1c53107850e2e294838a87cf14fc30443898a860e221c0c54d07010d36291834c867f152419f43338aa20cca188c52706210c3e29c830e862714f4189430d8a760c32183c031060d0b1601e82c4857f14d415f41bb866206ea0d9c331036505461988150862714dc1894017802e0c4a006c00d0625005600a83128033183400c43d78c2a00621e2c5c700310f0e2f98018871716bc00c43898c1600621c0c61300310d362b98018867f183c00c43338c2e0062188c59300310c3e3028018861b181c00c43078a660062182c30d00310b161628018857f0afc00c42c7858e0062175c30500310b0e161801885930b2400c42e989ca138a173c4e50979001e287800685c3143c25f42df89da134a0a0c23d0281052e006814a852707fc14942cd8ae619c2158c03309750abe21b8724855b0144286429185820b32020c0330081031601a80c480db0a5c0364289866a1c22124c2c305bd014e01b805281ab00e406a40d38072034a114c33508a1063e01d818e83e30b1c1a641e985860b820e9c33508a5071e164840683870ccc1eb41bb858a0baa0d9c2c505cd) (q (ReplayFast.packedGroup 6 0x364061822d08ca080c1c082dd02ee003421984108247083401f869d01ae0cc42ea81230b910cde13182750b82162c23b8287050615cc1e2433181ae062417882390b660b360298620804b11940c4841b004a177a091c2f106820dcc17282d502460d6a106c03f0d3a17440c4828d047208ac2308467038e191201fc69d007e17fc2fd85c305e217d201fc03f041a191c1358655056b188c1a0837305aa19a2106c03f04d60ad42ea820d0b910ad634e82cd05e200fc30f82f104d604c4310818906820fec2af81c7083211842398475092e0ad416d8233012a0d8c1f742f183120d041b9853305ca07741b58367083611541e9849508ca100c1a985f300190b3601f826b0ba20624140c645041a06cc2af403f807e17fc2e185fb06821a74300846b0bfa071e1fd8711042211a2082c5d10c8e19240c486a2807f00fc08281c70cb6193c311853f0ca9071e34e81c70ba619440c4861f06820dcc172836b0d8a0d9c20d845507a6100c0e883b90d2d071e34e80d7038e17642e4834106e60b94091835908aa18520e3c1310d3a071c310818906820dcc172836b0d8a106c22a84650806074415a809905e1071e0c4869d01ae0fec39087110832084422582b50a0a025404c82db05e20e0a082c03f06821a74134826704ae0a040e381050ca20b342cf85e908d60ef414b81ff091a0944083843f01e21a5a0e3c65b0b06168c2f6846b077a18d414b866d09f6041c0e341058d3a00fc082834106621882140c341069e17642e0856d0752162c235848d087e10dc14084de866b0a5c0ff82328663095c134834f07f619c4388846b08d2084429685c1075211442cc42118312177c2af41058262095c133826906820dcc10882e5020a115404a835905e30d3c19883348423095c13382690682196c2eb85830b4617b429f82970c6a041c0e3866c820b0d041b9836b05ca1b141b3845501860f241e980d90512132426582850cd6140410883dd02be0cdc36682f10baa0b3c14b81ff097e005c082403f8d3a035c2e886430c8e19240c486a30c3a191c01f80950c8a0fec16a86fb0e2610cc21c83ba807f04c432385d103120adc26b8663013e00fc322859d03c61a92351c46b04ae179c14b81ff0d46094215ac20f09b612d439384e9056a0362140c3d305011a8e04882328d3b1a7432c40498142030c067835f06a61324024866b0e5e067234ec64b0cba176c0c4869b8e42189a34cc34908d1177e10185de8d130eb41b88387001a005416286868b2f0dc416d8596889b0b9404b43b387661a221ddc00d002a005c1c441d38cba0fec32585db06ee1c84172853303a6113421983ba881310243854697802a003400b80188d2b196c32784090b050b6e16e82db0d270c4c346c015002e0b0a345c3b90d1310e43634685894e1a62340c3ff08d119f60ff86e88cf7129423583af091519b623b866c8ce309ac12b811f0bde0a14336c1ff08d119a62e6835b07260254381420d87f61b3437d815f085a083229fc13106e60d0416a85cd06b60e4c1de80950a7e160c26d8269041d0dae01c803d06d5045e08b86be8c3300e401d8230876f194c1db85868267186c30c81328ccf07bc149466383ca027a099c4d3096a13a426d8727014204c40eb873300360aa409982ab056304540e782b080e300f41e786ef093601c40fa466185ca115231cc0ed06a507261d883410b9904260e48108806f072401b43e183920f8231ac1c90c690e1e0e4838682d307240b440c983920322121c1c90485034e0e480d28237072408d4035839200d2006c1c9001900560e48014802f072400b41878392061a0e2c1c9038907d60e481f48537072414d414183920502298c1c90a6104ee0e4813a8233072408c429383920a4a039c1c900e504de0e481368c67196c13585fe8be7012416985f2823f047c2ec462d88ee08143ae40f58216044c1c680f48c531b6c30082750b1d0ce602282d306720be213bc2770b0a09ac2b844f789ee197a082c1c9020e04140068352833716bc0cd435f81421cca013c16f033a009c011c02306bd17de1ab802b06b1014e1fd85af0296014a2e6c3730cc510d61d28407868e0a021ddc2d90d9d0ea62ec85cf077a15b21a6c6450876167219ac6410b0a0eec1d480da86630ef41d383b90699079e1338660826704cc0f382aa854310c424041c983920cc431941cb82de072a0ecc2350ab5072631981890b9906ae11a821a832708fc3044109866a00440d5810903b21d8c0e281610326072407582a083b306ac08481d904990cd6008800b0bee005c08481ab03b2101a191c4030316106a150c323021d05a60b08011001617dc0d5810902d207243168656823f09ac2e141098022002c2fb8061023e0422141c1830669076607581938022064c3b141c187620fca0b4c169039210d4314411f8356004400585f7040a018402d801705060a6c202840708f2047c14982a103b207840e0842a8c6b004400585f708e20ef4246862d887e10dc00b4629887a005a30bc4890646122a184c3090ee518561d383b909bd17de078847b08a21b522ccc47108da123421c84de832b06542fb4507876e141a0cac0f7098a06540b98452832b088c10d81fb0a6905961ff8165032a0572287c1af080d072e02f81ca88a707ec287440788f2101a224c47b01e2094220ec23b0459) (ReplayFast.packedGroup 6 0x82c01f865b009e18fc26984db096a19fc28b872b09020b2c216841302e210c42d1404f86e20d04343836902a2033c16a81c90b9a0d6c1d683a1017a090c1fe8710807f00dc2eb801b0cba191c1e7802708d6129433d807f0dde18fc14e80a10eb20e4c1148433090d00de01b85d5006e013c2e7802709a6136c33f872b059612d428b803f0bb21204216814d0862162a01fc037009e173c01385c309a6136c33f872b059612d427485db007e09e415d81e70b1501fe23584a50935013e01b85db003617441e783710d0e0b942e44037804e00dc027807f0312006c04283cf01021894310861b09a6136c25a867f0a2e1cac24082cb085a10c40a68594810b192431d84d309b612d433f85170e561204165842d0c8a0534218859c80ff013c01b80270312006c04283cf06e20bc41a083690d0e022c22584150c420d041b883cf06d2033c3438711038e01fc162408b803606241b8834106d6106428e840103a20e8434440858502192203fc475070e165a027c1890c961a6c32c40378312009c00d8037009e01fc1e780810c36134c26d867f0e560b2c00d8189079e0204235862103120fec20781770b5e084434c408186ee0b9425d841a80ff00fc13c80270bf618ec05082b703ce19141a68212809f19ec00d403f8036129423586ef093a0f3422583bb0766191201bc01b0cb2074c3134027804e175c013865d0c8e006c04085ff0c66095c25285ed052e1bba013c027023e009c2ed801b094a170c13485070ad9009e00d80d7006e13dc040803f005a0a5c0ff82bd004d00b6105802d0a2a09ac2ee402d81161802013c2770c52009c02783cf0416128c225844f026e01fc28a826b005a199c2ee407f8c5209dc30082570bde07fc2c8829304a2017c02181ef01e2021c19d80da804f0dc41a0836b079e0dc4343834103120da406780d1004e128c14e81f5044a04dc0f780ad03820b1403f86ea804f0ec42278073026e07bc0e0802700fe0b140b0819c807f17ec1358104806f006c06b847d006e020425281050dde0a5c283803981ea09a412b856e806f11f41ec85510c0609a413382570b0e0edc2d385f1050a0a0c149814503de016c08780f101da0ccc0b78427055e0cec19e401b8d3a00fc00d80370c7e175c32780a1051a08e4206803901461d641cb80850cb5028e1468239081a00e4042865b0d2a098c08d85ec810b129c23581168073003c0048380806f006c34e80850c86174c0c4828d047208c401c80370c3d021600d803f0d3a021405185cf01421d641c983970bb2129c235848a8147021400d803f0d3a035c0c4828d047208c411580390406040c05180a10eb20e5c0608648814718ec05180530c79040e0c4869d00360a3411c822b08c208c401c84a7022d021600d803f0d3a02142e780a1020e17642048103072e1d1413a833702be1bfc2c5805f0a2e07b41f14107807e1a7400d80850b9e129c2358107050e097c35385d4820f11ac253828f0a5a174424f83c907aa0f8403982b9028604941cc856c810b035c0c4828d047207ac118822b007211841018117094e0214060c0370599021632482630bcd006e00d80498c9e190c2e981890c9a1c8430f401b807e0124042863f003617fa051c7210c7902160428049007e170c00d85ce810b01240c48085003617ec05185fc8037134c26d84b509d2140c393813103ae0d7c155801b06560aa403b82b0810b0624024803f0bf218ec31e87210265012601f869d0102012431f85ff0bae18cc185826904ce095c2c185a30bda05a414b81ff020e15cc15e825107020a4c078816f03de1cfc00640818416117422f846b08ee19c40914049807e1a741058049023e0624027808501020a5c06081238c0214542ee40c18616022e12b85ee810b003c00480110a9e0c2c1e14081807e013c050811f04ee082c040860102060e5c3a2851504ea057c37f85dd0b1e145c149847f03de016c12940818616095c36d85ef052616440f7816f00860672027c5f904d61902024c69d01ae082c23e81050102012412285c304d2099c12b856d0b1617042e4852d0536016c0f7828305ca013c22a80c10346026404583c48093020434e82970092003c00480110786095c34f4049807e1a7404082970246035c23e8105010a1a740fa818905ca1c840ee84550836124424c846308ca100c30b848906de11140f78048824717e412b85e4810302042e1826904ce095c2b6858b0b820a0c2b983c500be05bc157809909f6175204cc3ab077e137a040c69d01ae11f4082803f0312026404282e50836119415e818905ca106c232823301a2100c34e81dd089e1154390808100e601240f781b108821b9c07ac5dd04c215c2042c0d70d3a11f408285f504ae18840c4869d07f6157c144833506ca19b2040c1890d3a1c8417281dd08aa106c2278465080608cc06780d1059201cc0218057009207bc040808503620bcc220802b01e9012602485fc820b04142fd40998bf209a413382570af6166c2f281ff08820a0c2b98251057a0f9c078829302de0fb40f7843f029d022e1a482070c2603b412a808b037a1be4249848e807f048c32a81230d3a00fc2eb864f0132196c3238695023617b413182b4823708e408d803b03d5026611c828d081a191c253846b0d0a1d6c345849f0b06168c1e98099025609cc10784db0e4e)))) (q (q (ReplayFast.packedGroup 6 0x11ec32985a70b0e0cf408483b500c2063c087808d016e0cca035c6530b4e161c0df81ad089215cc19e833300ab0ed403084cc806b0e7418b8350806711dc2248573093a093c0f880f302b611a200fc1b9036e007c02a402188520082000c00100660aac2738675054100ce0f28000800b11dc2ed81ab0cb100061238001000a073c0b082aa800b059c08a839f000a19e41554005873e026c13f84e10402132401980dd00ee01aa000c001039e0aac27386750e1612042168093012a02dc25982cb023e1b3c09c85268007077418a84f28003082c000811501b21324265867509d20aac22b84808003082c123827904fe13841748093006a01ac0008003000a149429080a9016e042415f4035806a0aac25984e70582077407f8675073a10bc180403583f2078c03b80dd099219bc33a820109fa05241ce870b0962120422480a9083e080c216803503b214d2100c6750905024e0498200841702540fc82790126080e2c581d10b4508062d081ab0b1507d623c83f0832b07e400780a90c2606540cc40c1818209bc37b41ed8796137a0f5c5bb05ca16da0f3c1d10bd9078616a8175081e14e422e83ff0049077e2fb8357059e1a4a0d5c1ff02ea06aa0eec39501fd075e137858a83a716642ea41d1846a1cf208ec2350239048609085d4819f08d40e8821b043a182430c80cf00520d4a0e4c47103f2093c30282350392086c10e86090c3200a4046866483a308d411641c9821608d40108230812705b43a8408b8126022a006c00d002e0d4a015c02b095d07162c181210b0100e601c856a817f02fc2b64071854601c203fc20100fd009e0048026831f04241fc417782ee063a040c23d0101070e11b86a8838307fc14a407181ee01c2058c241016106f61388756805b0a8c01641a383ee114a0d0c589033716e409085ba826b179c09a85ec831704a404d80d8828f05d4350414589be017c0a84141828e077a08cc3b50e5903c60938140817f162c29681f90212062c05f821908f603c41d2810d028a046205fc56d0b1604240c5817904320f140c6861300c202fa0b3c1290136059c0a6411b8b0a02a408d419981da0634086419580c2016c08c847b017d06361d283b5017f02fc23c8014831715b427a85350ea105a60bd82230b5a149a0b3c6b701b1058633b814c82bf00340a8c3b50225053613884c082930e5424141478d52050e0b6816302e60c420a0c12f098504e60b584d08237046c2c24133846a1762095c1f9044208d42c5856d021213d429a412384360874262802902ce0f5a08fc5810b420424303411b816e0f5a082c3bf0209045e0fb82350439042e0fb823507b5041e1d58406820b10e424640f5877e10fc24640e585a600ba071c1fd014e087a070c3ff0d8503560ca856c8193058c0b983c48183169412e858c817f081c07683f1002902f60bc8220816707e434740ad80be044c085802f071a0302041c1890b5e0c6a027c65500a208f402782f705ea0b6435e853d018e0394041853081170e3c0f8407184b601c2042c4670bbe1cd203fc23302ae093a038c0390b5501661348568809b195c0b5817f07ad011e36d85bd04de1622016c265005a16f2012c0ab01760d4a00dc01b004a191c32e85650bae0334023864f079e0de41b6815100b201c4254804c80b30f3c066837906d2117c1b6803d094a01fc37781e1011607d2023c0250c8e175c00d8565019a1974026828d047602b420e86190bda1184233820304020e04059863f0d76035402380bd094e038432d8095028d01360128655004a191c00d8565009a0dec311404d804a191c00d85650bae1974066823d0cfa17b431185ff00a2038c0728095024a13b40f186d90565009605f8189004a0164066823d02090096026801b0ac208f40c48085051a186411580c9004902160c4801b0ac201342fd808504f20a5c2f380f50366157c3224085803602142b040bf809a174400d8557017e172206ac71b01aa127a05fc37b05ca014405f845505ee0c6426f83d30e19041611784670a16040c31040b3819a0dd429180b30589040e23281890296084201dc37b007503d612b8189047a014418d81a102be078c27c8704810b062411e80db0456103406384650712052c3224059803606242b085630e421572015c02b081d00ee06682e50a1614cc390805908aa0d1c01d818d03160f54163807306720032026c01b0bb6159c2a8864b019a013411e818901b616cc0e28084806f08f40c4803701e90136325801b0ace01341bd8626809b006c2b3864b0bb6033411e8189009a16cc1178201066503d62af85df045d036e11e8189046103260c480c881ab0f5403940d388ea0f4c25140d188ee15ca060c31f078102f60a4813900e502b606685588147003400a8017067d028600680d280e303341bc83cf06da0da41a0845f00e1022e09d83c68103178c0fa8140809f0604369403f8386128a01bc047047a0624118822f004a13740e280e0804f011c02680e3038a00a40cc401b8036009c34e84a9006e191c2eb83cf051a08e424f84a108c211cc0404037804e006c34e84a901ae00fc1e78037009e172201fc4a9007e1742042c19b0cb102060c28228809f0ddc226403f83120a3411c8037046208ac1e880d4806f062414682390606127a013c0370caa00dc2eb801b0cba191c1e7802701ae) (ReplayFast.packedGroup 6 0x2a4305821a800300d400380350002197c13c846f00ae022c32540578bb600d600d8034808b07fc2d44035806a01aa01fc259034100d602b803f006a07e40fb8061051100d601f8057008a00d42be826d00b500d6022827900da00d2022c03f00ae0114030c25b0ad9011614485d100ae00d401f827908de093c030807f0b2a168c02285a080c306d413685830aea1604022c2e50e420fec0108416807f015c01a803f04b201140fb808c808b09e4046804500b7042c2ce404580da023201fc05b026a016c0fb82790002015c01a804508de0d3c22481c100ca018401f406580b600d413c807c80b70a2413c803501a209e430281f900c9011623784a50de2141c022857d04b6179a01ac0010b7a015c02d846108ee00d4060825b0b0a04cc091405b800219242de827900b6022e0fb80ce80df13ac2dc406183f218141278449011610a40ed80b302b606c407a800d8626003202bc27900ae16dc03085d080af015c035827900fa11bc378834f0ba604c400a856d013601bc046c58b00ff04842eb406f83ca12cc2eb85d5059605d436540158de203dc06a808d08ca119c0d18215042e024c06b848d002a01fc26f83d3072201bc1b4836f070a0bbc176840f005e017c222408d811a024e04c85c9012319842eb408d81ee1bc406b801500fe137c1e980d3068e14141c880ef00de03241b4836f04420e1420a82ef0a6a08a40ac81d5033901fe23685d4802b04142ea400d802a003203ec1f700db11bc0674057800216f400082790bb207dc02b406b803216a2034c3d3020d019e04881c880cb112407580c9044202940e9405b8002176202bc1d10cb501160fc8649094a185c244848b049e108c1d183ba806b11ac23b85ee800f006c2df40018036000400380198b7616e42d881eb03e5001e0008003803616a2000c2790032118403f801908c209e4001800104f609f411a822d0186059c02240018032118413c80030002079a001c01908e611d422e800704f609f426f85cb0b8a14ac2ea80030b1605ec21e840a803309e400c85db03ee015a00cc279003200d413d827d00b604a4022c1f703a2011430886310a96000a02dc25d00b60aac2738675013a1204218804480c307dc0e8864680b702740f2804583ee074411a820302d2195201ac001003209e40fb81e6803311f413c82a3006a001c12e85d302620e5c00c8512806b174413c83cf0946001c13d827d0b96171429585d50006162c00fc5d708960aec2e482d106ee0b940f6400384ba079421884810a3612e415581290005001e00085c08007097424085170dfe146c16f812f01e20b8400181b9006a007a001c1a7034a001c0014001800218dc23b82ff05fa0bec034806700ca09e402d862f02620cac27f86750bc206f41378577008a143202dc6370c5611dc17f82fd05f601a40338065065a0ca41e784a300c2143402d85790aee03a4094827101360e7c07d84b70a32053202dc53b03f211242b98251049e03ac0ed842900e604dc0df805b0a3e057c186406184de0794218845b0a12005e33a8480800307e4000827104de005c23b85a70b0e0424018833301521ce432c4031816e02f200bc00104de09c40fc827904a2093c00b85510b4e161c0df81ad035211242b980eb06660cf403980b700be05e40188626802f000400b805584e21c2a00cc3c90031005e000827104f2005c022c1f9037e15cc022873900aa05e411182350ba901560fc8739037e15cc19f404583f214d415e8114806301140724019895a127a00bc1f904f20004127801704de162c00c8157006100660fc824f07b211f415180f3095a127200bc00104de09c40fc8279002e11dc23c847b00c2154432985a70b0e0cf409b81090352093407e80ed044205e41754017800209bc13881f904f2093c00b85510ca6169c2c381bf035a06a4224857306660cf409b8054802f07e413c8001049e0944137827101ae005c2b4856d0afe06b40d480a100f9005e13782710ae6005c2cf85d3037e144400c8179046a088a00bc57303f21124127826f04e20d3c00b81bf035a06a4036806a80fb0244056406d83f20af409b807c80d714b409b8092802f07e4046824e800b0ddc187400183f209e40008125025204c40028061049e01ac13c8001024a04a4098800500c204bc0938247002e1c5c0e6806c815b08d433e40938ba614d40a283c480db0494094813100c207e4127834f00fa138c2b4856d0afa06b4036407d83f20184127825108fa11242b980eb011a06fc0d68093057a0a4c02d80ff0a2200640898179064a02b403e814e81ff01840fc84490ae6094407581bf049e06b404982bd0526016c05080fe822b02dc1a940ff87120eec05b8150814307e4036c3cf00da074411440938ba6028429a8118811b07e42cf859d0b160f3c2518021006308d4115401783f2093c01885250a4214ac2a281bf035a0a4c2248573060e016c05b815e800b00140fc8279002e01fe2ed805783a2197200bc001026204bc0938129024a1c2c0fc8279049e09440da824701ae15cc07580170ba215043218091057a1c5c03f81cd01e60e24039806d093a02dc02b83e50225005e0fc8279002e174c0e8864e802f07e412880eb0892093c0da834f079e128c0ed842901e6002c008815302b6005c03983b506760fcc1bb8077895e1882030c47708f2)) (q (ReplayFast.packedGroup 6 0x19cc1f34083805605d4156814b095d02060fb8468801b0d04006407f803a00bc2d981b280f7154c000858e80f305d401c403380561bea006c033001901261d0804880ef0dc40244075879e0122039c3ad009101c61d78048803f00ac2344019803e0062036c01f0c1d00de00f8036804b007c012406b803e0f82034c01f0c19019e00f85ea80cb007c1614063803e0b1a030c01f05d5017e00f818680bb007c039400d86e60d9a002c333003e006c1c582c705d60c1416283c503460074006800480b70474002405983a2001202bc6cb000901560418004807700ec002405382060012027c0db000901360e38004808f0c8c0024037806e0012022c0530009010e2d78004808314cc002403f827e001201ec455000900e63668004806b060c002403385ca0012018c403000900be0c48004805b1004002402b87f60012010c7210009007e296803d0a9200760f98005800a006c2dd401184821aa2002c0050bad002e111821b08ca00aa002c00503ee1cec32a40058bfe001431f80010aca08dc32e800b0c9e07dc2a68185010204ec0258011014e04f2008c5ff000a18fc0008565046e07dc32e80b1010200741c081810b8d0016005864f03ee153431180050ca9002e32e801f0c7e002c2c185ff03ee08d4008865b0042087c05a80090ac9008611a816302e61a441c040118bfe007c31f800b0b0604b4085846b0b4609b4159802100221952010c23503ee153404a80b5004a15940c082a4803f17fc0fb854d0002159411b80b1003e087c07183810d82037c06681bb009e188a00fc1750ca9007605881630701006616b82cf0d19005e00d85b6802b118c20281de802307dc11a86f4801309c4008809f073604c40de85190a060022008c4e70cea06f2007c17f0e1d003605184730b25002e05c8116800f006c2da400586fa0782000c001000a0a8c00585bf09ee09a413385a704ae17c423785870aa2001c14981ef001a016c0a7400d82e21962005c0050002002c2c3826d0b4e042c003400b800a00d4003c5db000b00041518007001600140388038800b001c0058005000212ac006825b0389003600084ab036a003c2e0400b800e000400580050512095c01f400b80020034003800b021603dc11a81170c1202dc29b400f82161632006c005000e01fc000858b001709641444007801e0014003801b0002066c0064007801e002c14b81ff000a11bc008801b000d0046000800b001e004400d85888023099c00c400f81ae0014237800b052e07fc12880cf00cd003600680590b11003613682670ad5002e002800b00fe00042c5826d0e15002e002846f0ba2175403481050b92024426f4005800200142308477005a002c2f7825b00c9002e00284770015001600082a3000a09dc006858504da1694007810b0b79003e00285d9001b0154000400580020014016800d02160302006c0050bb2002e000825d0511001600d8004801311641ef4005800a00040238009008a001a004c2970b5100160028009036a03dc0b6812b0ab50026000800903f20d3c005822102c60034076857304aa0a6414d800f061206c2007c11100f20432005c00101ee02dc054800b0c1208d40eb85d8801b013413781428017005408d400583f200041a78005001e002400583b5074a0fa41f5800d0022088410e817502e6065c17182f90c4100460fc80b7015204042878352801f03dc0da810b017e156a005c001001200141a7800f03f20f3c0058011026e005c14d868300e5004614c824f03b6128a005c3cf086a07e4005829909220a6c09b8011001a0074110810d02e6058c31c401d83f202dc054824906a6058c0d784050856103c221401183f20cec02e8113021e02dc054824b06a6058c304801107fe05940ae8191010d002e1e78435049e094425181db004203ac21480f3026e01cc006822900160cec02e862d07e60d842af8011888607a4193400583f200141da83a5001a00440b68751020207d2008c001000a003c1d281f9076a00341e7849b084a10a4234825506920404110816d00121832002c00101ae001400f81f9069e00cc14b85d0801f1924137859c800b07e43778297001e0424018806b058a001404b400f8dde0a641e7849b086a07e41a78009026e0a6c1fb83f5067601ec0068113084a02dc05484690c1a01da004c00f001200442a7801584de0c42003c1090a5215cc127844904a20e2c0d481ad09aa03ac02f807303de072c18e8321084e03f4021816f005d000600a8007002a000400e81f7006a161c09482a90cba13a402b811c803b176c00ac015013604a400082a909ce13a4267866f09960d5418a818b01ba007414884ef09e2131c173804100c601d4062808901f1005e1bb80ca802b006c00a80190b520056385801708de005403081f7046a045c26286090229005600b846f069e01b42e885d70baa00541fd85c9092205f2036c46f091612242ea84330131005e036801700fb006c00c406d802e000a035c0ed031a065200fc1f90a8604240188389015206640688299026d005e00f81f7002e01962c28133098a013410d4017803e1c2c0fb8001002e08d42628143043501860fb82350bc5007e2ec80010a5e17442e983cf002e17542c5801f0bae17241bb84bc802f079421882a7002e139a02dc43b0cb1015e06184cb031500d60fb8117046a) (q (ReplayFast.packedGroup 5 0x7c00040338066000201dc069000100ae01580008017002c0004039807e000201bc0390001008601080008063015c000402d85b60002012c177000100762a38000802f1cec00040158e220002009c4330001003e207800080130b54000400782ea0002002c0010b5201e42e440018002006c2dc4001800217f42ea8621006e013a000c5d50546000401d81f7046e02c40028001054600ec0fb80b100fe01ec02e804b00a20052002c22d081a011a000c645002e158c0008013000e0d04007805500ea002432b846f08d20014310400f8026003c3a68620801f0d0400380170ac6000400780950082007403b80090cae11bc0188468803b0d04094826d06d2030c06c84cb09d21cc200bc013016a0904036835906fe1882009c017002601c432b8393001e001c13681e508621884242812500a5005e009804900e6028c2b18001008a19141a0802d08d1004e00380170ac600040048657074e0ee405185d508de004c23484050082045a00bc0b5002d001e1518007002f045c2ea401583860cfa007c0250ba9001e041801d007500161a0837300b200540304001802e07dc2ea801703f607f40028001000e1194007406b840e08141c5404580d60114051408180560202041c0af0e1501fe14e869c80f70a7c34e407587a61a72035c4750d390116239869c804f009c02240698482020a033c02b09b1014611a805080c3018c033401388be004a02dc06106b9005e00d801680ab01d434e404d87fe05ac3614047818e0cfa00ec0b90e15006600e802f005601343888018808707ec3404041815602ec002403d8b86173c0008556807718f402d85fc804b042c0124023836a111a00cc341068a018c0d9804301c1005e2df8017001a16a42da80010b62155401d85b8801b16fc00b85a90b6200340f5837307a600f4023804109aa00641c5832f0046015202fc08f0411016e0008562808b01fc017804480b30b5c05d835a80a702d41208086804b00942c5401f88de007a027c1f700b100960278595004a00de0178036809f009401785a10472014c11540258036013a009c341068a07dc11a8069043e02d40098024809f016c2cd8589046a1824027811680b7162403d82370281013e34880bb062100de11c828b00be01ac3af4027806e009c1bd80cd0036016c2d84027806e08f4044804f006e033411e8227004e0212044c02f0e45013e01b80cd009d016e0fb805a806f191401b861c80a306040b1819e806f014401b4063868a018a043c05106fe039a030c0ab0176018202ac2f706320bd2003c087000d00de01b80c700a9021e31e81750c36021c10d82350b9d021e23281fd03f6) (ReplayFast.packedGroup 3 0x1000607dc0028237000e086a002c003000207dc0178023022e08d401084e4800701f4000c003000a00240158007001e0004120803b002200d4032803f00150026000803c800b000c11f80170326007400381fd004a01940184001800a00042378018800b000400d800908de00ac00a8007007200c4009802d06860d2c00240098b6200dc00380370066002403783430e26007c014815500d6017a000c01b000100160208064800300140068001004708d40134001806600dc021803f028e018c000805b0842008a000c0810001010e026800080330064000404180860002013c027000100fe0338000803f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2366294 : (runProg 5 (evenMask 217) (s2366294,get4 s2366294 0) p2366294).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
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
  intro h28 h44 h52 h56 h58 h60 h64 h84 h94 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u59 := (R (R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have good : Claims4 f s2366294 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1276 121),(R u121 Z2525 121),Z4077⟩,⟨(R u71 Z368 71),Z1580,(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 Z368 71)⟩,⟨Z685,(R u37 (R Z1888 u5 5) 37),Z3760,Z685⟩,⟨(R u84 Z945 84),Z2267,(R Z3974 u50 50),(R u84 Z945 84)⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1339 u94 94) u122 122),(R u101 Z2734 101),(R (R Z4108 u36 36) u50 50)⟩,⟨Z456,Z1604,(R Z3262 u123 123),Z456⟩,⟨(R u71 Z748 71),(R u101 Z1937 101),Z3897,(R u71 Z748 71)⟩,⟨(R (R u84 Z1021 84) u116 116),Z2356,(R Z4011 u50 50),(R (R u84 Z1021 84) u116 116)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u84 Z1434 84),(R Z2800 u120 120),Z4138⟩,⟨Z491,(R u37 (R u1 Z1666 1) 37),Z3382,Z491⟩,⟨Z796,(R u121 Z2093 121),(R Z3923 u43 43),Z796⟩,⟨Z1121,Z2376,(R Z4034 u27 27),Z1121⟩⟩,⟨⟨Z293,Z1506,(R u121 Z2941 121),Z293⟩,⟨Z593,Z1762,Z3610,Z593⟩,⟨(R u84 Z891 84),Z2198,(R Z3952 u43 43),(R u84 Z891 84)⟩,⟨(R u71 Z1175 71),Z2462,(R Z4053 u36 36),(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1282,(R (R Z2588 u116 116) u122 122),Z4086⟩,⟨(R u1 Z398 1),Z1584,(R (R Z3206 u94 94) u122 122),(R u1 Z398 1)⟩,⟨Z696,(R u101 Z1892 101),Z3827,Z696⟩,⟨(R u84 Z952 84),(R u101 Z2307 101),Z3999,(R u84 Z952 84)⟩⟩,⟨⟨(R u65 Z69 65),Z1388,(R u101 Z2742 101),Z4115⟩,⟨Z472,(R (R Z1629 u28 28) u64 64),Z3300,Z472⟩,⟨Z770,(R u37 (R u7 Z1962 7) 37),Z3904,Z770⟩,⟨Z1051,Z2362,(R Z4017 u27 27),Z1051⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1470 u25 25) u61 61),(R Z2805 u120 120),(R Z4145 u43 43)⟩,⟨Z525,(R u101 (R u65 Z1704 65) 101),Z3433,Z525⟩,⟨Z801,(R u121 Z2106 121),(R Z3928 u50 50),Z801⟩,⟨(R Z1127 u94 94),Z2382,(R (R Z4038 u27 27) u36 36),(R Z1127 u94 94)⟩⟩,⟨⟨(R u7 Z316 7),Z1512,(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 Z316 7)⟩,⟨Z599,Z1814,Z3616,Z599⟩,⟨Z897,(R Z2219 u123 123),Z3961,Z897⟩,⟨(R u84 Z1209 84),Z2473,Z4058,(R u84 Z1209 84)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z1312 u25 25) u28 28) u58 58),(R Z2592 u122 122),(R Z4093 u51 51)⟩,⟨(R u65 Z424 65),Z1589,Z3246,(R u65 Z424 65)⟩,⟨(R Z703 u94 94),(R u101 Z1901 101),Z3873,(R Z703 u94 94)⟩,⟨(R u84 Z1001 84),Z2325,Z4003,(R u84 Z1001 84)⟩⟩,⟨⟨Z88,(R Z1392 u123 123),(R u56 Z2768 56),(R Z4122 u51 51)⟩,⟨Z480,Z1652,Z3324,Z480⟩,⟨Z777,(R u101 (R u71 Z1997 71) 101),Z3910,Z777⟩,⟨(R Z1072 u69 69),Z2368,(R Z4022 u36 36),(R Z1072 u69 69)⟩⟩,⟨⟨(R u84 Z187 84),(R Z1496 u94 94),(R Z2855 u120 120),Z4151⟩,⟨Z538,Z1750,Z3456,Z538⟩,⟨(R u65 Z840 65),(R (R (R Z2138 u41 41) u44 44) u58 58),(R Z3938 u63 63),(R u65 Z840 65)⟩,⟨(R u71 Z1161 71),Z2418,(R (R Z4042 u27 27) u43 43),(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z321 71),Z1516,(R u121 Z3138 121),(R u71 Z321 71)⟩,⟨Z635,(R Z1865 u116 116),Z3641,Z635⟩,⟨(R u84 Z903 84),Z2250,Z3965,(R u84 Z903 84)⟩,⟨Z1222,Z2482,(R Z4064 u63 63),Z1222⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1328,(R (R Z2642 u116 116) u123 123),(R Z4103 u36 36)⟩,⟨Z452,Z1594,Z3257,Z452⟩,⟨(R u71 Z739 71),(R u101 Z1932 101),Z3878,(R u71 Z739 71)⟩,⟨(R u84 Z1017 84),Z2342,Z4007,(R u84 Z1017 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u84 Z1425 84),Z2796,(R Z4131 u63 63)⟩,⟨Z485,(R Z1656 u94 94),Z3339,Z485⟩,⟨Z790,Z2050,(R Z3916 u36 36),Z790⟩,⟨Z1100,Z2372,(R Z4028 u50 50),Z1100⟩⟩,⟨⟨Z285,Z1502,(R u56 (R u52 Z2878 52) 56),(R (R Z4157 u50 50) u63 63)⟩,⟨(R (R Z569 u28 28) u44 44),Z1754,Z3566,(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z853 65),(R Z2166 u122 122),Z3944,(R u65 Z853 65)⟩,⟨(R u71 Z1169 71),Z2435,(R Z4048 u27 27),(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z362 71),Z1553,(R u121 Z3149 121),(R u71 Z362 71)⟩,⟨Z673,(R Z1870 u116 116),Z3708,Z673⟩,⟨Z907,Z2256,Z3970,Z907⟩,⟨(R u121 Z1268 121),Z2486,Z4070,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u121 Z1277 121),(R u121 Z2529 121),(R Z4078 u63 63)⟩,⟨(R u71 Z369 71),Z1581,(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 Z369 71)⟩,⟨Z687,(R u101 Z1889 101),Z3762,Z687⟩,⟨(R u84 Z947 84),(R Z2274 u124 124),(R Z3975 u51 51),(R u84 Z947 84)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1340 u94 94) u122 122),(R u101 Z2736 101),(R (R Z4109 u36 36) u51 51)⟩,⟨Z459,Z1606,(R Z3263 u123 123),Z459⟩,⟨(R u71 Z749 71),(R u101 Z1939 101),Z3898,(R u71 Z749 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z2358,(R Z4012 u51 51),(R (R u84 Z1022 84) u116 116)⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1437 84),(R Z2801 u120 120),(R Z4140 u43 43)⟩,⟨Z493,(R u101 (R u65 Z1692 65) 101),Z3384,Z493⟩,⟨Z798,(R u121 Z2096 121),(R Z3924 u43 43),Z798⟩,⟨(R Z1123 u94 94),Z2378,(R Z4035 u27 27),(R Z1123 u94 94)⟩⟩,⟨⟨(R u7 Z304 7),Z1507,(R u121 Z2942 121),(R u7 Z304 7)⟩,⟨Z596,Z1763,Z3612,Z596⟩,⟨(R u84 Z892 84),Z2205,(R Z3954 u50 50),(R u84 Z892 84)⟩,⟨Z1182,Z2463,Z4055,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1288,(R (R Z2589 u116 116) u122 122),(R Z4088 u43 43)⟩,⟨(R u65 Z415 65),Z1585,(R (R Z3207 u94 94) u122 122),(R u65 Z415 65)⟩,⟨(R Z699 u94 94),(R u101 Z1895 101),Z3861,(R Z699 u94 94)⟩,⟨Z958,(R u101 Z2310 101),(R Z4000 u27 27),Z958⟩⟩,⟨⟨(R u65 Z70 65),(R Z1389 u123 123),Z2748,(R Z4116 u43 43)⟩,⟨Z476,(R (R Z1632 u28 28) u64 64),(R (R Z3311 u120 120) u124 124),Z476⟩,⟨Z771,(R u37 (R u7 Z1973 7) 37),(R Z3905 u27 27),Z771⟩,⟨Z1054,Z2365,Z4018,Z1054⟩⟩,⟨⟨(R u84 Z184 84),Z1487,Z2843,(R (R Z4146 u43 43) u63 63)⟩,⟨Z526,Z1712,Z3434,Z526⟩,⟨Z802,(R u121 Z2109 121),(R Z3929 u51 51),Z802⟩,⟨(R Z1128 u94 94),Z2409,(R Z4039 u27 27),(R Z1128 u94 94)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1513,(R u121 Z3132 121),(R u7 (R Z317 u5 5) 7)⟩,⟨Z628,Z1817,Z3619,Z628⟩,⟨Z899,(R Z2220 u123 123),Z3962,Z899⟩,⟨(R u84 Z1213 84),Z2475,(R Z4059 u50 50),(R u84 Z1213 84)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1314 u28 28) u58 58),(R (R Z2593 u116 116) u122 122),(R Z4094 u51 51)⟩,⟨(R u65 Z431 65),Z1590,Z3247,(R u65 Z431 65)⟩,⟨(R Z704 u94 94),(R u101 (R Z1904 u69 69) 101),Z3874,(R Z704 u94 94)⟩,⟨(R u84 Z1002 84),Z2329,Z4004,(R u84 Z1002 84)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1393 u123 123),Z2784,(R Z4123 u51 51)⟩,⟨Z481,(R Z1653 u94 94),Z3331,Z481⟩,⟨Z778,(R u101 (R u71 Z1999 71) 101),Z3912,Z778⟩,⟨(R Z1075 u69 69),Z2369,Z4024,(R Z1075 u69 69)⟩⟩,⟨⟨Z189,(R Z1497 u94 94),(R Z2856 u120 120),(R Z4152 u63 63)⟩,⟨Z540,Z1751,Z3534,Z540⟩,⟨(R u65 Z843 65),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3941,(R u65 Z843 65)⟩,⟨(R u71 Z1163 71),Z2420,(R Z4043 u27 27),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1517,(R u121 Z3142 121),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z647 u69 69),(R Z1867 u116 116),Z3663,(R Z647 u69 69)⟩,⟨(R u84 Z904 84),Z2251,Z3967,(R u84 Z904 84)⟩,⟨(R u84 Z1225 84),Z2483,Z4066,(R u84 Z1225 84)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1336 u94 94) u122 122),(R (R Z2644 u116 116) u123 123),(R Z4105 u36 36)⟩,⟨Z453,Z1595,(R Z3258 u123 123),Z453⟩,⟨(R u71 Z740 71),(R u101 Z1933 101),Z3879,(R u71 Z740 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z2345,Z4008,(R (R u84 Z1018 84) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1426,Z2797,(R Z4132 u43 43)⟩,⟨Z486,Z1657,Z3351,Z486⟩,⟨Z791,Z2052,Z3919,Z791⟩,⟨Z1103,Z2373,(R Z4029 u51 51),Z1103⟩⟩,⟨⟨Z287,Z1503,(R (R u56 Z2883 56) u64 64),(R Z4160 u51 51)⟩,⟨(R (R Z571 u28 28) u44 44),Z1755,Z3569,(R (R Z571 u28 28) u44 44)⟩,⟨(R u65 Z856 65),(R Z2167 u122 122),Z3945,(R u65 Z856 65)⟩,⟨(R u71 Z1171 71),(R (R Z2458 u44 44) u64 64),(R (R Z4049 u27 27) u63 63),(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z364 71),Z1555,(R u121 Z3150 121),(R u71 Z364 71)⟩,⟨Z675,(R u37 Z1873 37),Z3710,Z675⟩,⟨Z908,Z2258,Z3971,Z908⟩,⟨(R u121 Z1270 121),(R u121 Z2516 121),(R Z4071 u43 43),(R u121 Z1270 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u121 Z1279 121),(R u121 Z2532 121),(R Z4080 u36 36)⟩,⟨(R u71 Z370 71),Z1582,(R (R Z3184 u58 58) u64 64),(R u71 Z370 71)⟩,⟨Z691,(R u101 Z1890 101),Z3763,Z691⟩,⟨(R u84 Z948 84),(R Z2275 u124 124),Z3978,(R u84 Z948 84)⟩⟩,⟨⟨(R u65 Z64 65),Z1373,(R u101 Z2738 101),(R Z4112 u36 36)⟩,⟨Z467,(R Z1627 u28 28),Z3293,Z467⟩,⟨Z758,(R u101 Z1940 101),Z3901,Z758⟩,⟨Z1028,Z2359,Z4015,Z1028⟩⟩,⟨⟨Z180,(R Z1443 u124 124),(R Z2802 u120 120),(R (R Z4141 u43 43) u50 50)⟩,⟨(R (R Z519 u27 27) u43 43),(R u101 (R u65 Z1698 65) 101),Z3386,(R (R Z519 u27 27) u43 43)⟩,⟨Z799,(R u121 Z2100 121),Z3925,Z799⟩,⟨(R Z1124 u94 94),Z2380,(R Z4036 u27 27),(R Z1124 u94 94)⟩⟩,⟨⟨(R u7 Z306 7),Z1510,(R u121 Z2943 121),(R u7 Z306 7)⟩,⟨Z597,Z1799,Z3613,Z597⟩,⟨(R u84 Z894 84),Z2211,(R Z3955 u51 51),(R u84 Z894 84)⟩,⟨(R u56 Z1197 56),Z2464,Z4056,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1310 u25 25) u28 28) u58 58),(R Z2590 u116 116),Z4090⟩,⟨(R u65 Z418 65),Z1586,(R (R Z3209 u94 94) u122 122),(R u65 Z418 65)⟩,⟨(R Z701 u94 94),(R u101 Z1898 101),Z3866,(R Z701 u94 94)⟩,⟨Z961,(R u101 Z2311 101),Z4001,Z961⟩⟩,⟨⟨(R u65 Z71 65),(R Z1390 u123 123),Z2753,(R Z4117 u43 43)⟩,⟨Z477,Z1639,(R (R Z3316 u120 120) u124 124),Z477⟩,⟨Z774,(R u37 (R u7 Z1974 7) 37),(R Z3906 u27 27),Z774⟩,⟨Z1058,Z2366,Z4019,Z1058⟩⟩,⟨⟨Z185,(R Z1494 u94 94),Z2845,(R Z4147 u50 50)⟩,⟨Z529,(R (R Z1735 u36 36) u50 50),Z3437,Z529⟩,⟨Z803,Z2112,(R Z3930 u51 51),Z803⟩,⟨Z1129,Z2411,(R Z4040 u27 27),Z1129⟩⟩,⟨⟨(R u71 Z319 71),Z1514,(R u121 Z3136 121),(R u71 Z319 71)⟩,⟨Z631,Z1846,Z3620,Z631⟩,⟨(R u84 Z901 84),(R Z2221 u123 123),(R Z3963 u27 27),(R u84 Z901 84)⟩,⟨(R u84 Z1219 84),Z2476,(R Z4060 u51 51),(R u84 Z1219 84)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1316,Z2632,Z4100⟩,⟨Z440,Z1591,Z3251,Z440⟩,⟨(R u7 Z722 7),(R u37 Z1910 37),Z3875,(R u7 Z722 7)⟩,⟨(R u84 Z1004 84),Z2335,(R Z4005 u36 36),(R u84 Z1004 84)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u84 Z1422 84),Z2786,Z4129⟩,⟨Z482,(R Z1654 u94 94),Z3333,Z482⟩,⟨Z787,(R u101 (R u71 Z2000 71) 101),Z3913,Z787⟩,⟨Z1076,Z2370,Z4025,Z1076⟩⟩,⟨⟨(R Z269 u5 5),(R Z1498 u94 94),(R u56 (R u52 Z2871 52) 56),(R (R Z4153 u50 50) u51 51)⟩,⟨Z541,Z1752,Z3563,Z541⟩,⟨(R u65 Z845 65),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3942,(R u65 Z845 65)⟩,⟨(R u71 Z1165 71),Z2427,(R (R Z4044 u27 27) u50 50),(R u71 Z1165 71)⟩⟩,⟨⟨(R u7 Z335 7),Z1518,(R u121 Z3143 121),(R u7 Z335 7)⟩,⟨(R Z651 u69 69),(R Z1868 u116 116),Z3666,(R Z651 u69 69)⟩,⟨(R u84 Z905 84),Z2253,(R Z3968 u36 36),(R u84 Z905 84)⟩,⟨(R Z1232 u120 120),Z2484,(R Z4067 u36 36),(R Z1232 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1337 u94 94) u122 122),(R (R Z2645 u116 116) u123 123),(R (R Z4106 u36 36) u43 43)⟩,⟨Z454,Z1597,(R Z3259 u123 123),Z454⟩,⟨(R u71 Z742 71),(R u101 Z1934 101),Z3881,(R u71 Z742 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z2346,(R Z4009 u43 43),(R (R u84 Z1019 84) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u84 Z1428 84),Z2798,(R Z4134 u50 50)⟩,⟨Z487,(R Z1658 u94 94),Z3359,Z487⟩,⟨Z794,Z2055,Z3920,Z794⟩,⟨Z1109,Z2374,Z4032,Z1109⟩⟩,⟨⟨Z288,Z1504,(R u121 Z2939 121),(R (R Z4161 u51 51) u63 63)⟩,⟨(R (R Z572 u28 28) u44 44),Z1758,Z3570,(R (R Z572 u28 28) u44 44)⟩,⟨Z859,(R Z2168 u122 122),(R Z3948 u36 36),Z859⟩,⟨(R u71 Z1172 71),(R (R Z2460 u44 44) u64 64),Z4050,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z366 71),Z1556,Z3158,(R u71 Z366 71)⟩,⟨Z679,(R u37 Z1879 37),Z3713,Z679⟩,⟨Z909,Z2260,(R Z3972 u43 43),Z909⟩,⟨(R u121 Z1271 121),(R u121 Z2519 121),(R Z4073 u50 50),(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z1280 121),Z2537,Z4083⟩,⟨Z386,Z1583,(R Z3205 u122 122),Z386⟩,⟨Z693,(R u101 Z1891 101),Z3823,Z693⟩,⟨(R u84 Z950 84),(R u101 Z2304 101),(R Z3979 u63 63),(R u84 Z950 84)⟩⟩,⟨⟨(R u65 Z65 65),Z1378,(R u101 Z2740 101),(R (R Z4113 u36 36) u63 63)⟩,⟨Z469,(R (R Z1628 u28 28) u64 64),Z3294,Z469⟩,⟨Z764,Z1957,Z3902,Z764⟩,⟨Z1032,Z2361,(R Z4016 u63 63),Z1032⟩⟩,⟨⟨(R u84 Z181 84),Z1447,(R Z2803 u120 120),(R (R Z4142 u43 43) u51 51)⟩,⟨Z522,(R u101 (R u65 Z1703 65) 101),Z3422,Z522⟩,⟨Z800,(R u121 Z2102 121),Z3926,Z800⟩,⟨(R Z1126 u94 94),Z2381,(R Z4037 u27 27),(R Z1126 u94 94)⟩⟩,⟨⟨(R u7 Z315 7),Z1511,(R u121 Z2944 121),(R u7 Z315 7)⟩,⟨Z598,Z1813,Z3615,Z598⟩,⟨Z895,(R Z2217 u123 123),(R Z3959 u63 63),Z895⟩,⟨(R u56 Z1202 56),Z2465,(R Z4057 u43 43),(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1311 u25 25) u28 28) u58 58),(R (R Z2591 u116 116) u122 122),(R Z4092 u50 50)⟩,⟨(R u65 Z421 65),Z1588,(R (R Z3210 u94 94) u122 122),(R u65 Z421 65)⟩,⟨(R Z702 u94 94),(R u101 Z1899 101),Z3868,(R Z702 u94 94)⟩,⟨Z969,(R u101 Z2320 101),Z4002,Z969⟩⟩,⟨⟨Z87,(R Z1391 u123 123),(R u56 Z2755 56),Z4118⟩,⟨Z478,Z1650,Z3319,Z478⟩,⟨Z775,(R u101 (R u71 Z1988 71) 101),Z3908,Z775⟩,⟨Z1067,Z2367,Z4021,Z1067⟩⟩,⟨⟨(R u84 Z186 84),(R Z1495 u94 94),Z2850,(R Z4148 u51 51)⟩,⟨Z535,Z1749,Z3452,Z535⟩,⟨Z804,Z2117,Z3936,Z804⟩,⟨(R u7 Z1137 7),Z2414,(R Z4041 u27 27),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z320 71),Z1515,(R u121 Z3137 121),(R u71 Z320 71)⟩,⟨Z632,Z1853,Z3632,Z632⟩,⟨(R u84 Z902 84),(R Z2222 u123 123),Z3964,(R u84 Z902 84)⟩,⟨(R u84 Z1220 84),Z2477,Z4063,(R u84 Z1220 84)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1317,(R (R Z2641 u116 116) u123 123),(R Z4102 u63 63)⟩,⟨Z444,Z1592,Z3252,Z444⟩,⟨(R u71 Z736 71),(R u37 Z1912 37),Z3876,(R u71 Z736 71)⟩,⟨(R u84 Z1010 84),Z2341,Z4006,(R u84 Z1010 84)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1423,Z2788,(R Z4130 u63 63)⟩,⟨Z483,(R Z1655 u94 94),Z3337,Z483⟩,⟨Z788,Z2011,Z3914,Z788⟩,⟨Z1098,Z2371,(R Z4026 u43 43),Z1098⟩⟩,⟨⟨Z284,Z1501,(R u56 (R u52 Z2872 52) 56),(R Z4156 u50 50)⟩,⟨Z546,Z1753,Z3564,Z546⟩,⟨(R u65 Z849 65),(R Z2164 u122 122),(R Z3943 u27 27),(R u65 Z849 65)⟩,⟨(R u71 Z1167 71),Z2430,(R (R Z4045 u27 27) u51 51),(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 Z340 7),Z1519,(R u121 Z3144 121),(R u7 Z340 7)⟩,⟨Z652,(R Z1869 u116 116),Z3670,Z652⟩,⟨(R u84 Z906 84),Z2254,Z3969,(R u84 Z906 84)⟩,⟨(R u121 Z1265 121),Z2485,Z4069,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1338 u122 122),Z2700,(R Z4107 u36 36)⟩,⟨Z455,Z1598,(R Z3260 u123 123),Z455⟩,⟨(R u71 Z745 71),(R u101 Z1936 101),Z3896,(R u71 Z745 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z2348,Z4010,(R (R u84 Z1020 84) u116 116)⟩⟩,⟨⟨Z141,(R u84 Z1431 84),Z2799,(R Z4135 u51 51)⟩,⟨Z490,Z1659,Z3373,Z490⟩,⟨Z795,(R Z2060 u120 120),Z3922,Z795⟩,⟨Z1112,Z2375,(R Z4033 u63 63),Z1112⟩⟩,⟨⟨Z290,Z1505,(R u121 Z2940 121),(R Z4167 u63 63)⟩,⟨Z576,Z1760,Z3589,Z576⟩,⟨Z864,(R Z2169 u122 122),Z3950,Z864⟩,⟨(R u71 Z1174 71),(R (R Z2461 u44 44) u64 64),Z4052,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z1579 u27 27) u63 63),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 Z367 71)⟩,⟨Z682,(R u37 Z1880 37),Z3759,Z682⟩,⟨Z910,Z2264,Z3973,Z910⟩,⟨(R u121 Z1274 121),(R u121 Z2523 121),(R Z4074 u51 51),(R u121 Z1274 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2366294 ok2366294)
