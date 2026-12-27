import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s2462187 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 1564735) (lf 1080992019110461640) (lf 3424613)) (node (lf 10330573015638421438472) (lf 12175328519692063703106) (lf 13577312605488510992464) (lf 16107044888)) (node (lf 125906229502117) (lf 1777753) (lf 141304224768189) (lf 16912449600)) (node (lf 131953275027600) (lf 12986944727638820388896) (lf 3522841) (lf 131953275027600))) (node (node (lf 581639) (lf 4362575921) (lf 68726792478821) (lf 3482023)) (node (lf 85837127663781805736230924) (lf 15906611405) (lf 811091) (lf 548904)) (node (lf 89464347790445215167578120) (lf 6376087635) (lf 14093884496544902398014) (lf 16643981391)) (node (lf 103366241173652) (lf 1876069) (lf 3457325) (lf 103366241173652))) (node (node (lf 112711552966797) (lf 55531042021381) (lf 139104127639725) (lf 3506557)) (node (lf 53328528777241) (lf 62128917192721) (lf 140754200363224) (lf 13087637548)) (node (lf 90673421238059478307602444) (lf 53332555767837) (lf 141303956250849) (lf 131956831289446)) (node (lf 1531963) (lf 108203214782563847118798918) (lf 3227975) (lf 1531963))) (node (node (lf 10109185075051814354963) (lf 1035941177416278210) (lf 62129856897071) (lf 17046683655)) (node (lf 12013838499) (lf 121510330785941) (lf 16980599003) (lf 12482773050)) (node (lf 12819226791) (lf 139103053717661) (lf 3227913) (lf 12819226791)) (node (lf 68723570860077) (lf 66527500754985) (lf 3490133) (lf 68723570860077)))) (node (node (node (lf 13020446852) (lf 69823350956079) (lf 7449960491) (lf 3359079)) (node (lf 50031738724379) (lf 1794243) (lf 13577312604388730732592) (lf 10469310492)) (node (lf 1368103) (lf 53332287234073) (lf 139104127525053) (lf 15302418532)) (node (lf 1482931) (lf 6913040483) (lf 3391773) (lf 1482931))) (node (node (lf 40133852274697) (lf 565315) (lf 62129722662989) (lf 3391859)) (node (lf 2214846491) (lf 778319) (lf 2056419) (lf 1695784)) (node (lf 58827831877675) (lf 14967087323) (lf 140204578824383) (lf 125358553464916)) (node (lf 12752142502) (lf 13134568224772871192612) (lf 3522875) (lf 12752142502))) (node (node (lf 647215) (lf 117111478853765) (lf 139104396091565) (lf 3408255)) (node (lf 53330676293657) (lf 5704933395) (lf 140754200363224) (lf 136350985551916)) (node (lf 8707709976289488486540) (lf 68725718556701) (lf 3195139) (lf 138555109113976)) (node (lf 138001528627387) (lf 128108608413863) (lf 3457353) (lf 138001528627387))) (node (node (lf 46731190542357) (lf 44535120437257) (lf 110620845065368920025317422) (lf 12080021528)) (node (lf 15235113123) (lf 121510330671253) (lf 17114816699) (lf 138550948364346)) (node (lf 26941189365801) (lf 1826911) (lf 3211535) (lf 26941189365801)) (node (lf 68723839311917) (lf 62129454227497) (lf 3211615) (lf 68723839311917)))) (node (node (node (lf 2483200005) (lf 11732696719070832476190) (lf 16846266603) (lf 3211631)) (node (lf 120409073885339) (lf 1679437) (lf 9445818463007429755056) (lf 10469629980)) (node (lf 10847144907794593103878) (lf 16711950553) (lf 1139548160517701820) (lf 16913031292)) (node (lf 1466531) (lf 6913024035) (lf 3178785) (lf 1466531))) (node (node (lf 79791760605864921497911300) (lf 1614019) (lf 68726792429645) (lf 3449251)) (node (lf 6375596059) (lf 1958095) (lf 1728691) (lf 15435874344)) (node (lf 102815948431523) (lf 14967070875) (lf 1148555359906676926) (lf 138552693194836)) (node (lf 3557105689) (lf 130307766132901) (lf 3408193) (lf 3557105689))) (node (node (lf 5435957261) (lf 125908377182341) (lf 130307497500845) (lf 3539327)) (node (lf 1335331) (lf 46734814781461) (lf 8389615707) (lf 13087703092)) (node (lf 4228243499) (lf 121510733455517) (lf 3293443) (lf 4228243499)) (node (lf 9224227823600260169882) (lf 1908841) (lf 3260747) (lf 9224227823600260169882))) (node (node (lf 83417800140907063963435012) (lf 99135754527527676485861384) (lf 8855513644349823500462) (lf 1597464)) (node (lf 55528357437477) (lf 990909030104334484) (lf 2072701) (lf 647232)) (node (lf 62125695672361) (lf 12913153249393756454942) (lf 3326223) (lf 62125695672361)) (node (lf 103916399665309) (lf 62129453998121) (lf 3375457) (lf 103916399665309)))) (node (node (node (lf 13221666949) (lf 139650796044462) (lf 9224444023324234498218) (lf 3375473)) (node (lf 18143888236557) (lf 5167947789) (lf 974899) (lf 11543085096)) (node (lf 126455515504802) (lf 136903762026697) (lf 69826975096895) (lf 126457259802696)) (node (lf 103915996995733) (lf 15772475619) (lf 3326247) (lf 103915996995733))) (node (node (lf 42334217805837) (lf 1613893) (lf 139104396091627) (lf 3391869)) (node (lf 35736342749213) (lf 62128917192781) (lf 8523800679) (lf 17046683688)) (node (lf 26941055082509) (lf 68725718605909) (lf 141304358969569) (lf 126459138850916)) (node (lf 8120705065) (lf 1044961022799544484) (lf 3522881) (lf 8120705065))) (node (node (lf 11879456905) (lf 1630279) (lf 1957999) (lf 11543085063)) (node (lf 3422904355) (lf 12544200348022960848916) (lf 8523833403) (lf 131953475846196)) (node (lf 12819243183) (lf 123709890928797) (lf 3424517) (lf 12819243183)) (node (lf 35738222026781) (lf 57731273498665) (lf 3375445) (lf 35738222026781))) (node (node (lf 117110136283269) (lf 8560262142083443753096) (lf 1974385) (lf 14227767320)) (node (lf 99517413499043) (lf 1827033) (lf 14020088513050138345532) (lf 15301640256)) (node (lf 62125695639569) (lf 1144037465621479630) (lf 3277077) (lf 62125695639569)) (node (lf 139100905971885) (lf 136904835915977) (lf 3514795) (lf 139100905971885))))) (node (node (node (node (lf 1335429) (lf 35738356244527) (lf 7449976939) (lf 3457381)) (node (lf 1269787) (lf 1679555) (lf 13577312605488510992432) (lf 16643981336)) (node (lf 125905692565637) (lf 53332287332425) (lf 139105067180221) (lf 17046683712)) (node (lf 1466419) (lf 141302345490653) (lf 3195163) (lf 1466419))) (node (node (lf 1122313) (lf 4362575905) (lf 59930565189677) (lf 3506545)) (node (lf 121506572230805) (lf 15906480269) (lf 811059) (lf 1597480)) (node (lf 32438747504683) (lf 6376087579) (lf 141304358985919) (lf 16644694136)) (node (lf 99517749035156) (lf 13134568226422340206660) (lf 3522861) (lf 99517749035156))) (node (node (lf 385041) (lf 97926090784102505085681668) (lf 139104396091621) (lf 3539325)) (node (lf 35736342732817) (lf 101553310987325458780586000) (lf 17181909224) (lf 11543371820)) (node (lf 130304007577765) (lf 53332555702301) (lf 1157564759124345056) (lf 136354877866086)) (node (lf 94905178124558541550665770) (lf 108203214782563847118798886) (lf 3342663) (lf 94905178124558541550665770))) (node (node (lf 1220629) (lf 1646665) (lf 69826572574767) (lf 10469212184)) (node (lf 15235063971) (lf 117112149942421) (lf 16980598971) (lf 13087752250)) (node (lf 16040452263) (lf 139103053652125) (lf 3178765) (lf 16040452263)) (node (lf 68723570860061) (lf 57731273269289) (lf 3539285) (lf 68723570860061)))) (node (node (node (lf 1089541) (lf 69823350956063) (lf 109412288176133265261609002) (lf 3408231)) (node (lf 50031738707987) (lf 1925315) (lf 132507192107241) (lf 94568469331996)) (node (lf 56627600613411) (lf 66526963769369) (lf 1153060609606910172) (lf 15436636262)) (node (lf 12550840499) (lf 7181475939) (lf 3440925) (lf 12550840499))) (node (node (lf 40134926016521) (lf 581699) (lf 62129722662957) (lf 3252619)) (node (lf 4228128799) (lf 909391) (lf 2056403) (lf 14227767336)) (node (lf 10994736874783114616866) (lf 16846135515) (lf 1153061709118554334) (lf 126458065109076)) (node (lf 4362510377) (lf 13134568226422339960868) (lf 3277119) (lf 4362510377))) (node (node (lf 9961593105864873607174) (lf 125907571875973) (lf 132507057627309) (lf 3441023)) (node (lf 53330676293649) (lf 1745107) (lf 2056315) (lf 138550008840236)) (node (lf 8707709974640019669132) (lf 68725718491165) (lf 3227907) (lf 139654620758136)) (node (lf 138001528610971) (lf 1071984270166999238) (lf 3490121) (lf 138001528610971))) (node (node (lf 46730922074117) (lf 48933703852041) (lf 110621361574202983892762670) (lf 12482723864)) (node (lf 8338730055520019054755) (lf 990910679573217476) (lf 16846250171) (lf 548928)) (node (lf 62126769446959) (lf 69825498701915) (lf 3244303) (lf 62126769446959)) (node (lf 68723839311901) (lf 66527500738633) (lf 3277151) (lf 68723839311901)))) (node (node (node (lf 4630814725) (lf 12819325103) (lf 16040943787) (lf 3244399)) (node (lf 14631010459) (lf 5436448837) (lf 1007735) (lf 116558702215196)) (node (lf 11745419427) (lf 16711885001) (lf 1153060608667254972) (lf 17047249022)) (node (lf 12550824099) (lf 15504023779) (lf 3359011) (lf 12550824099))) (node (node (lf 1155085) (lf 1630403) (lf 68726792429613) (lf 3187075)) (node (lf 6375858207) (lf 1712209) (lf 137454121795762) (lf 16107044904)) (node (lf 129204227498147) (lf 14698569883) (lf 141304359002361) (lf 139652204838996)) (node (lf 8120606761) (lf 128108474179749) (lf 3440961) (lf 8120606761))) (node (node (lf 5435957257) (lf 7822338331541218279556) (lf 139104127393965) (lf 196615)) (node (lf 2617548835) (lf 12544200349672429731908) (lf 8389615675) (lf 116560312827956)) (node (lf 7449468971) (lf 139103053766813) (lf 3326211) (lf 7449468971)) (node (lf 1548349) (lf 62129454243941) (lf 3342667) (lf 1548349))) (node (node (lf 99516339626117) (lf 128106595147973) (lf 9372026984762365821102) (lf 13422362648)) (node (lf 55528894308389) (lf 14967054547) (lf 1711436586065690716) (lf 1695808)) (node (lf 62126769446957) (lf 12913288357382577569822) (lf 3358995) (lf 62126769446957)) (node (lf 139100906021045) (lf 66527500509225) (lf 3408225) (lf 139100906021045)))) (node (node (node (lf 13221798021) (lf 4362592317) (lf 1941613) (lf 3408241)) (node (lf 51129505521691) (lf 14832738501) (lf 1007715) (lf 12080021544)) (node (lf 26940786663461) (lf 136904298930377) (lf 69826438225983) (lf 131954818023496)) (node (lf 99517816152213) (lf 15504007331) (lf 3408169) (lf 99517816152213))) (node (node (lf 9887797112474236461060) (lf 46734412161093) (lf 132507057873069) (lf 3416479)) (node (lf 53330676293663) (lf 62128917192777) (lf 2039929) (lf 102266124582956)) (node (lf 59926672416805) (lf 68725718605853) (lf 141304358904033) (lf 131956697071716)) (node (lf 8120705049) (lf 1062975421309026468) (lf 3547567) (lf 8120705049))) (node (node (lf 11879587985) (lf 12027628456416746422278) (lf 62129856929895) (lf 524295)) (node (lf 87650737709102135901454371) (lf 12544200349672429617172) (lf 8255266875) (lf 136351522422836)) (node (lf 16040468655) (lf 139103322218653) (lf 3514795) (lf 16040468655)) (node (lf 68723839311931) (lf 62129454243913) (lf 3391829) (lf 68723839311931))) (node (node (lf 116558702747780) (lf 647245) (lf 62129856716849) (lf 15033171992)) (node (lf 125905692565667) (lf 1777863) (lf 1711436585126035516) (lf 15435874368)) (node (lf 62126769446929) (lf 1843297) (lf 3375385) (lf 62126769446929)) (node (lf 139100905971869) (lf 136905372803301) (lf 3539297) (lf 139100905971869))))) (node (node (node (node (lf 1597573) (lf 35738356244511) (lf 7315742763) (lf 3506533)) (node (lf 32437673631771) (lf 1794253) (lf 13577312605488510795824) (lf 16912449560)) (node (lf 125906229436549) (lf 53332287332377) (lf 141304224653501) (lf 14228676692)) (node (lf 3959840803) (lf 8302034753247350751392) (lf 3277083) (lf 3959840803))) (node (node (lf 40134925950981) (lf 4362477601) (lf 68726792478765) (lf 3539313)) (node (lf 8117414157133615939724) (lf 663631) (lf 679987) (lf 13422362664)) (node (lf 32438613270563) (lf 6107586587) (lf 141304358887615) (lf 16913129596)) (node (lf 846776247694688404) (lf 13134568226422340206628) (lf 3227961) (lf 846776247694688404))) (node (node (lf 647185) (lf 117111747322053) (lf 132507057823917) (lf 3359103)) (node (lf 53330676293661) (lf 1728595) (lf 17181909208) (lf 116559775957036)) (node (lf 6936768500368374268044) (lf 68725987057693) (lf 1157564758855909600) (lf 136355548954736)) (node (lf 94905178124558541550665754) (lf 108203214782563847118569510) (lf 3408201) (lf 94905178124558541550665754))) (node (node (lf 46730922074131) (lf 48933703852103) (lf 69826438324327) (lf 327704)) (node (lf 11476983971) (lf 121510599237781) (lf 17114816747) (lf 125356808634426)) (node (lf 16040583343) (lf 8265136760400524181660) (lf 3244301) (lf 16040583343)) (node (lf 68723839311925) (lf 66528037642341) (lf 3359067) (lf 68723839311925)))) (node (node (node (lf 2483101701) (lf 69823216705583) (lf 16040960235) (lf 3457383)) (node (lf 10404368998033204142098) (lf 1925339) (lf 9445818464107210014928) (lf 102265050841116)) (node (lf 56628003282983) (lf 14564368585) (lf 1153060609606910140) (lf 16107724912)) (node (lf 12148170915) (lf 6778806307) (lf 3490077) (lf 12148170915))) (node (node (lf 40134926082057) (lf 680003) (lf 68727060930637) (lf 3408249)) (node (lf 6375612447) (lf 1695943) (lf 2056371) (lf 15033172008)) (node (lf 10994736881380318601250) (lf 14832853147) (lf 1153061709118554302) (lf 131955623329876)) (node (lf 4362510361) (lf 128108474425541) (lf 3350935) (lf 4362510361))) (node (node (lf 13825851536) (lf 125908377247941) (lf 139104127590605) (lf 3473791)) (node (lf 87046200935750735069642768) (lf 14698586323) (lf 8523849851) (lf 102266661453876)) (node (lf 1433647) (lf 123709890978005) (lf 3252619) (lf 139654889193596)) (node (lf 9224227824150620029098) (lf 1044962122311188646) (lf 3195211) (lf 9224227824150620029098))) (node (node (lf 46732801155093) (lf 99135754527527676485877828) (lf 140203907735787) (lf 524312)) (node (lf 1351717) (lf 990910679573217428) (lf 16846119099) (lf 1597504)) (node (lf 35737416605737) (lf 53332690034719) (lf 3260687) (lf 35737416605737)) (node (lf 68723570745373) (lf 66527500738601) (lf 3318163) (lf 68723570745373)))) (node (node (node (lf 78582687194285503361908741) (lf 17114325179) (lf 15772442795) (lf 3285391)) (node (lf 14631256219) (lf 6241787981) (lf 974947) (lf 123155772080156)) (node (lf 15503515811) (lf 123709622493385) (lf 2089087) (lf 116561655005256)) (node (lf 1482805) (lf 15772459235) (lf 3309861) (lf 1482805))) (node (node (lf 24740957921293) (lf 1728707) (lf 59930162339885) (lf 3219847)) (node (lf 1318945) (lf 53331750395977) (lf 8523817079) (lf 16643981352)) (node (lf 1053937981860438178) (lf 1810525) (lf 141304359002353) (lf 131956428636256)) (node (lf 8120606745) (lf 1062977070778040516) (lf 3473729) (lf 8120606745))) (node (node (lf 5436088337) (lf 8412634141899923931268) (lf 9298240007368016167116) (lf 10469212167)) (node (lf 2885984291) (lf 12544200349672429731860) (lf 8523833451) (lf 125356405981236)) (node (lf 7449600047) (lf 123709890928845) (lf 3350935) (lf 7449600047)) (node (lf 35738222026805) (lf 66527500755045) (lf 3178833) (lf 35738222026805))) (node (node (lf 117108525670533) (lf 7969930299079227113608) (lf 9372026984762097385646) (lf 647192)) (node (lf 55528088969221) (lf 14564352199) (lf 1711436586065690684) (lf 14227767360)) (node (lf 35737416572945) (lf 17114603743) (lf 3391763) (lf 35737416572945)) (node (lf 103916399599773) (lf 136904835916005) (lf 3440993) (lf 103916399599773)))) (node (node (node (lf 73735) (lf 4362592305) (lf 62129722712165) (lf 3441009)) (node (lf 51129237069837) (lf 15906480325) (lf 1007699) (lf 12482723880)) (node (lf 57727649128487) (lf 1794139) (lf 14093884496544902529118) (lf 15033172047)) (node (lf 103915996881045) (lf 15772442787) (lf 3522857) (lf 103915996881045))) (node (node (lf 9887797121270329483268) (lf 55531042054213) (lf 139104127639781) (lf 3441021)) (node (lf 18143888220177) (lf 53331750363153) (lf 1693419988264484952) (lf 11543248940)) (node (lf 59926403915789) (lf 53332555767885) (lf 141304224751857) (lf 136354743648356)) (node (lf 8120508441) (lf 1062977070777794724) (lf 3178821) (lf 8120508441))) (node (node (lf 14027202705) (lf 12027736546106338197510) (lf 69826572574827) (lf 15033171975)) (node (lf 11208532131) (lf 121510599237843) (lf 17114833147) (lf 138550545711156)) (node (lf 11745452199) (lf 139103053717709) (lf 3547567) (lf 11745452199)) (node (lf 68723570860085) (lf 62129454243881) (lf 3424597) (lf 68723570860085))) (node (node (lf 116560313360516) (lf 745551) (lf 62129722499121) (lf 15301640216)) (node (lf 125906229436579) (lf 1827015) (lf 141304224768237) (lf 16107044928)) (node (lf 132503030849709) (lf 12986944728738600517664) (lf 3408153) (lf 132503030849709)) (node (lf 1135011022429913260) (lf 136904835899593) (lf 3375461) (lf 1135011022429913260))))) (node (node (node (node (lf 1597603) (lf 69823350956091) (lf 7449960547) (lf 3539301)) (node (lf 32437539397651) (lf 1925325) (lf 13577312605488242360368) (lf 17046683672)) (node (lf 1026915284114751620) (lf 48933972287513) (lf 141304224522429) (lf 15301640259)) (node (lf 3959840787) (lf 1859683) (lf 3326235) (lf 3959840787))) (node (node (lf 22541666230281) (lf 11806208975238779502624) (lf 68727060930661) (lf 3359091)) (node (lf 8117414157133615890572) (lf 647239) (lf 13651140118577370775602) (lf 647208)) (node (lf 58826892337187) (lf 104576584825608357357961242) (lf 141304358756543) (lf 17046683727)) (node (lf 103366241058964) (lf 13134550210374361710628) (lf 3359035) (lf 103366241058964))) (node (node (lf 647199) (lf 125908377215173) (lf 139104396091597) (lf 3383707)) (node (lf 53328528744465) (lf 6107603027) (lf 16712007896) (lf 131952938975276)) (node (lf 8707655931444491223180) (lf 68725718556749) (lf 3162371) (lf 139654083887216)) (node (lf 94905178115550791936065562) (lf 128108608643271) (lf 3424585) (lf 94905178115550791936065562))) (node (node (lf 46731190509587) (lf 57729796874309) (lf 69826438291503) (lf 11543085080)) (node (lf 15235080355) (lf 119311307415701) (lf 17114816731) (lf 131953878499386)) (node (lf 1450033) (lf 9298167940976811278492) (lf 3162383) (lf 1450033)) (node (lf 35738221912093) (lf 62129454227529) (lf 3490139) (lf 35738221912093)))) (node (node (node (lf 4630618117) (lf 69823216705567) (lf 15906726115) (lf 3457387)) (node (lf 10404369013426501148690) (lf 1053962173398220994) (lf 8892402629997261095088) (lf 10469507100)) (node (lf 10846892702916925472774) (lf 16711885013) (lf 1153060609606779068) (lf 16644595832)) (node (lf 1532083) (lf 7181492323) (lf 3522845) (lf 1532083))) (node (node (lf 79791760533807327459983364) (lf 811075) (lf 68727060930605) (lf 3424633)) (node (lf 4228112411) (lf 1827023) (lf 1859795) (lf 15301640232)) (node (lf 102816082665643) (lf 16846151899) (lf 1153061709118423230) (lf 136353669906516)) (node (lf 8120705077) (lf 130307766132933) (lf 3375425) (lf 8120705077))) (node (node (lf 1187857) (lf 125907840311429) (lf 139104127590573) (lf 3506559)) (node (lf 15033704604) (lf 1744981) (lf 8389615723) (lf 12080119860)) (node (lf 7449485359) (lf 139103053766869) (lf 3285391) (lf 7449485359)) (node (lf 9224218816401005428890) (lf 1071983720075411622) (lf 3244363) (lf 9224218816401005428890))) (node (node (lf 46731190509573) (lf 99135754527523827993837576) (lf 140203907735783) (lf 548888)) (node (lf 55528088969251) (lf 972894631594852500) (lf 9372081034554964132026) (lf 13422362688)) (node (lf 26941055115281) (lf 69825498701855) (lf 3293455) (lf 26941055115281)) (node (lf 103916399665325) (lf 57731139051561) (lf 3342687) (lf 103916399665325)))) (node (node (node (lf 11074183301) (lf 17114325167) (lf 16846250155) (lf 3342703)) (node (lf 1286173) (lf 5436448781) (lf 974931) (lf 131951865233436)) (node (lf 15503581351) (lf 136904298930389) (lf 69826975227967) (lf 125357748158536)) (node (lf 103915996995749) (lf 15369789603) (lf 3309863) (lf 103915996995749))) (node (node (lf 24740957888517) (lf 1859779) (lf 68726792233005) (lf 3375485)) (node (lf 18144022470681) (lf 62127843418185) (lf 8121147495) (lf 16912449576)) (node (lf 1417261) (lf 53332555817045) (lf 141304358969585) (lf 136354475212896)) (node (lf 4362412057) (lf 1062977070778040484) (lf 3506497) (lf 4362412057))) (node (node (lf 5436219409) (lf 8412670172895966150788) (lf 8855504637150434525356) (lf 327687)) (node (lf 3422871587) (lf 12544182333624451366932) (lf 8523833435) (lf 126455917625396)) (node (lf 11879702695) (lf 139103322218709) (lf 3416479) (lf 11879702695)) (node (lf 35738222026797) (lf 57731273498697) (lf 3260753) (lf 35738222026797))) (node (node (lf 117110136348821) (lf 8560226109437932765320) (lf 9372022478413690945710) (lf 1695768)) (node (lf 88253503491431971867082756) (lf 1777875) (lf 1711436586065559612) (lf 15033172032)) (node (lf 62126769446953) (lf 17114587355) (lf 3490067) (lf 62126769446953)) (node (lf 103915996946589) (lf 136905372803303) (lf 3490145) (lf 103915996946589)))) (node (node (node (lf 319495) (lf 4362592289) (lf 68727060930667) (lf 3457393)) (node (lf 85837127663781805736280084) (lf 13758931085) (lf 1007667) (lf 524328)) (node (lf 3288670245) (lf 6376104027) (lf 14093884496544902529086) (lf 15301640271)) (node (lf 103366241173668) (lf 8634112179769926238370) (lf 3195179) (lf 103366241173668))) (node (node (lf 95118293082253) (lf 55531042086981) (lf 130307900350637) (lf 3473789)) (node (lf 35736342732825) (lf 62127843385361) (lf 141303956185305) (lf 11543273516)) (node (lf 90673421238059478307651620) (lf 68725987057749) (lf 141304224751841) (lf 139653278580836)) (node (lf 1405189057927249944) (lf 1892455) (lf 3211591) (lf 1405189057927249944))) (node (node (lf 1812111379) (lf 15503794375) (lf 69826572574823) (lf 16643981319)) (node (lf 11476967587) (lf 121510330785989) (lf 16980599019) (lf 139650057355316)) (node (lf 12819226795) (lf 121510330736797) (lf 3178761) (lf 12819226795)) (node (lf 33539064438813) (lf 66527500755017) (lf 3473749) (lf 33539064438813))) (node (node (lf 1677893641) (lf 876623) (lf 62129454063665) (lf 15435874328)) (node (lf 99517413499013) (lf 122060287918278) (lf 141304224768221) (lf 16643981376)) (node (lf 132503030833297) (lf 12986944728738332016672) (lf 3424537) (lf 132503030833297)) (node (lf 1135011022429847708) (lf 136905372803273) (lf 3391845) (lf 1135011022429847708))))))
set_option maxRecDepth 524288 in
private def p2462187 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x63c10a84e90399183e35784270d650cb619684ed05120ab60c981ce851f12ac177412f83ea04ba130c2ad04c10086153802084b70a9c12d40218456008212dc22b04b5001e003828e800b001414740098e1a0022306c711001117e633880088bdb1c3c00445e78dda00222f2c6d10011175e38580088b971c2400445c98e2600222e3c6a3001116b6360800885130a2400442338466002211ac23500110a0e1418008846308c40044237846e00222a9c5ad0aa516662d685988b0f16b42c3404b8bda012a000c5ed0001170630a85d68b4b18ac2d245bb8c5617022c6c6350b19156631985588b3b16ec2ce45a38b76168a00ac6310029164e31885c6894f18ec25345658c7615922b5c5f90ad5159e2fc85668aef17e42e5440b8c42102a2bac6210c3d15ce310860c8adf18842e443278c8e0c9a06dc64701b501863238060894f18a4253440b8c1e102a193c5e5064d15ae2f3832681b7164c06d40618ae601822b3c57700c115962ba8060809715bc02545598ace012a2a8c56b009500562ac80148003154400045538aa6000223bc1df0ac904be0c7812e88d30aac234446b845e2082088c18d0f6d00c600e8030803f007c088410f803e043a1b9c2ab08d50dc6154837284bb0aa41b842438452090a017c01d005d0086010825c84b7008412d42c3854a0b0a158c2b108ed1ed62a0881c88e306343da42538462094a1bcc2b108e10abe157837884ab08c412a4473856211ca23ac2b108e91d6611b8758873f08dc1cf4261846609823ecc0a30fb11e3622f8389078517a640d84f68aaf155c025428185021e342f445a98b7616a22d3c6470b4d1e8602d87a08abf191c2af483d811a071a41dc1310399173627581cc826704cc0754469850211a42e686350c2120e61b482fe906f0cac194852e86eb0dd42984819903213da0bfc0f30e7505f60bf817d00991c6622283bc8c7308f41d145918096159c31985908adb133427b45578c2a15b212bc23104ad0fce25082d1074d0f862ab863887bf0f841f983df0d610f8635283e10e311e8e0da81b30cc9085e10b804c8bc317843d184fa906b0aec244483389d21f1223bc393072a11da418c4cd0a41151e319854700011586315856088df11bc1e5482f873612ca416c4d310570d1427b45d38ba60a02414c18b03de0692413c4c7098a0ffc2a145ff8c7617fa412c1a309620bba24fc49f094613e4411c603074920861c783910ea5207e19f82d4903b0ffc18d84c89037127416a47eb847a1faa40cc5dd05a9205e18884c4902b13d4409c77909111ea61d186038f52180a408c3090fe5203e21384f48b0306dc35c457f8c6215fa2aec55d0b01203618b84c490170c3c17645698ad2012a404c3890781201e03b81a0812b0254052480587f21302401c0410295200626e87f68bab012c2ea86330acd1ffe18984c68ffb178c2dc82268ff7005c03d427784ee0bec13c47f9862613123fbc6870d7206dc38147f58f020e023f9c2bb07011fc607681a28b9f173c14047ef895a067a3f6c6b9036e1a1a3f5c3890745058e26f84dd0952130c1e583cd0a7a058a3f4c23d07ce0eaa3f3c3410fc11f961d384a105ad1f8e18984c08fc30c0c11e82da8fbf0ff4260416382c611ca2e8c24d0775153e140854f0ba11f762558245061a0baa2ffc5ff0c721f6e1d2849b09e91f6619680928b57062c0cf4211809608442b686150b551f5e16682ea8fab05ec16084888fa7133427a44078806101c1d147d189b2070a2eec63d042718c42ee412f809a04bc1094247848e0ed23e7c2c706720b623e6c45f09011f2e3ce84888b1b17341404213842607322adc55b0b191f26299850e8f8f075c37444438df2110c37e47c586ea14ba3e1c131039d1f061b082cb05d91efe1ff84c08f7b080411347bb8eea18da3dcc33f07011ede21584270d6e1a643dac0f90f65162631d85888f6707e40cf47b189ba142a2abc5570c5a12f23d7c4cd086613d23d6c4d309ed1eae24e84f68b4305042d084f48f53188431f47a7848e0ee23d2c6030c42177a3d1c5f90c811e860ac804c8b1f15742c745a18c7e18842d0479f89120eac3cec61b0f3718ec2ff4799831a067a3bdc4490a19160e31a85828bb70e043bd85da889f113c286459f8c6a167a382c7050011180631886008dc71b8c00446458c8a089a2f8c7750be11e5e0c4819e8f2b0e5c1dc4793873a12ca3c8c46108b61e3e02582810ad21e3631a85cc8f170a341b34789861e13121acc35905d91e1e1fd84c08f0b1374286478387ea130a3c0c5b70bef17e42fb43b3897e0ecc177477f86fa1df631c877b8c7617ca3bcc75b0c351dde241851d0ed71dd430c46458ed619123bac6470c891dce27184b28c5f18c43174771859612ca3b7c30f098d1db616684b28ed7191c2d7476985960bfa313c4a709ee189c32386368ecf0d2427b455f8c4e129a018c04b0062159c319855e8ecb01dc0d245718b86155602585550ae11d8e01f804c8ec30d141be475f8ab617823aec5b10eb718ec31c46098c8e18223acc0e3073d1596050809f006e021c04285498002012c2a486350ad11536027803d8142027c01e80870aca152e000854d0a951d5e31086028b7315742dc47558c76176a3a9c0010502152c31585ce8ea3134c27a428b851600221a1c2b906860e023a7c24705d5) (q (ReplayFast.packedGroup 6 0x861f3823d09420aec10384d9060a032435086570d4e00a411381730d321ecc07683a700421812014c497094a13642d785b30b4e1dd42c987d1038a148428f827104da054c0588029054d05360c481d303ae1e5c0d08699002e11c42e34117897e14fc35682bb0d3e14cc35c82070cae043c35781170d620f6c42d845f0ca2192432685b90eaa15d411382d7090205cc11c841b0d3204041de4117897e1a7c0c486a9022e0e4c17a84b30a0213f43f783b5020208e434c82d702e61ff2087c2bb040e08f41f382d70bb2178c2ef87550eea16e42b785f310b6089c136837f02f605ac1b782a681af1a7435c84d90d3e1a843538263109a0f3435886af07a6216c22f84b907121924326879b0ae60f041e1825b0212170c2dd81a90b3208640a6810f01ae034c25383a5083a0b1c21485ce90bf19940d6869e90bb001400385c690b7081c201485986221ab242bc489090e106c215850b0d5e20043c1845f0d61009601288568fc70ffc3f1485790ae1a123dec0c106820aec3de4857836e1c02425c31b109521560e981d70f2e1b2c07f80f90c19214e34281b10db9213e1f88834804b0094427451d83621b6a053c45f0972147203ec07d014d107620e838b07490cde163833705a921461078520909f1fd437f477787ba117c3bb47f5836e1a0a3b5c76b0905025608280fd0bd9009601280950cf11c4e0fd850e812b06dc37a4025804a06c404a42fb8de61c4a151c2090416154204ac02505f60a8c04a8709836e1b3a303c38907b20e9204ac0250c0e1c2426284c307a202540fd86fd0d7a1a3c1fd83f700d21be437d838901e217ee18883130dee1bbc1a087e1076308f42ef8757074d025626181890e12144c28787970342025421c844709c20ec400b81070de6001a151c2fb0c0e1b3c3038479004a1c24262809503f61a3c034830106220c4c37b86ef01820d0401682bb070217ec2ae8080812b130c0c485130a1e1e5c0d084df09c20ec400b84570546025403d469581e20e92323c0c9017e1a5217dc0250a7a0bec0db86fc85f7009417d81b70dc10bee01286070d9e0bec3db86fb08be0f7432383050fea1be41c4884f03f21af40b880f108560e943cec79d0905213e3db845f03121e5c0d080ed00c6005c4278403040206a406e85e6909f0e243db84b90a6614fc324864d0eaa1e6c2b987e5074a0f0411e841b04b21bbc288831309561384157c2af05fd1fd63db86fb08be0f740c48647060a0f3437782bb0b8a1e5c3d981fb0d7a1a3c0b880c106821ef642384868f3f17dc31145c581fa04142f34505860a01a41a082d485f714143238305109a0bec01686ee8a0b062407687970f66141435e85bf01e21be217dc647109a1bbc15d83f103120bec37c823d079609c435e85c503f21d543cd81a100c61f9217dc6f305f5181e0db80248b7f0e4c1fa83b68af3000c03d440389b221221e6c3fd0ffd01c608087b2804b01c401243cb82e210ac15d879e867b08f41d34071835619b2012c66b0cd20f2c33484c307a21314180818906220c4c33d8673079a1a041fb83fb0cfe19f411e83890b7e0e9c2fe86070c0a1dd42dc85770ebe17dc33683d10cd219d4329866f004a1a1c400850f0a16074c0fc81fb0916199c331852d02da03143de402589b2081c25c85210a3e119c232802500570af415a8820804b0dbc11e8271005600942ab88210af20cf43f082d307020b240628070879b1fd4336818909860f4426283130ce60c4433d82bb079a19f43c1867f08f20c0420188010a1e142c0fd841b0cc612241a080c5108f188c2fb83808807145426c820708050f361e685bf09121e743f447f582e205dc38486668b7f03b407887b30ccd0f3620d842b0a2607e433343cb8cd614cc336868709b2081c29e85330a7e0624201867f079a03b43d9866701e20f2c33e44038cda1a040bb86870cf6062422f83dd109219342ba848709060aec3398313098e0ff433e842b108d0f36336853d0d0205dc29f867b031219fc426867305760c0c1e680630342074c0fd8663068203143fa8226879b14fc33d85330a7a19fc426867306061a0415d83f10cda05dc34386750ca619bc1e5867d047a008431186050c9e122424387e5074e100c21484630bbe12542b7852104e200ac4104021847a0c0c15d85770ebe09b43f087e505ae008419b833d0bfa125c2df87750a3e11742c643cb8cee0bee1fa84c702c70bec08bc3f5072614f4299818902c60f341e584b3022a045c2398235081a04141db484d8626212e1fc84c6909312e422f851e908f199c3d980f901fe17e2422c5930c39210e18987de9083038c259483f867a2082338c0050ce120861b5836f0f1d05be0b780350281207616482d48f6f14cc3814713800e00142f3470983f2143c270851308a611043798709000e179a388c42b0fd11c3e1fc87e28e1b0634385c0f9033d1c26287851309be138422980048ddb14f4368c3f709851b063ba851e84eb001c2fc425f84be09d2351c20106d214ba338c0070bd9191e29f86f68c77048c2a442a7854e15c4010463582e612220f3c1e70d16075c34643b987ea0e4c129c3b9076e0a7412941e783b2079c35d44c18a7a0fdc2604633868a031404f46318d4e1a842a4462b89560bb2314c16b083e1e3a2e6c1310b9a001a310c3950965187e0c982888c2b) (ReplayFast.packedGroup 6 0x22641be478d89721e32466c4b91199233e2f281ad0bcd233622f86370c12232e1c483d30785136e116822905b102362ab85850f1e023426d81c487930f2413046c1899a12e422f87d30d9a18dc10e86c091930cfc27b48c790be23160d588c3836219b2460c093039d22fe1a2877e9057133441547e5847a0f9c243861b0eaa1e6c3f2416182be0584075479981fa1e6245ec1df038922ee40d84f28ecb07dc3b248af85ae12841d146c387161b0a411c45f078516f641187ae8a8f0cec45742438a8e16f412148b986c6111c288480b8596202a45bc539102d153e2a785eb06e1215e1e988b28f57180c3e946298eb61d5419f87ab10ad05ee0bd842d0c5122d6182833f06f917c629085f106f90d6603b83588ed71dac28f48458912211413848b39092117c3b548b18a6e130a457c4d109ed22b61fa84c68f0f15043c348ab80c6222a454c1711027204c27d48a787f6130a452c2f90a5d0ec61c483b0883f107c26784f491470c6426348a188c611743c7477f8efe13da3e6c2bb07b61f3203fc26900fe0b6a44cc8990be5227e21383e710291df63be84fa90130f4c25c845f10111e361e9878c8ed30da43b4489d831221940d080ed03a60e943cac60309f5158e1fd87948ab3117c36644d7867e13ea26ac1e9071221d21bfc2bb06fd00ee2ac85630075123626a848c89230b2c175448d89ae1e3a1ccc39909650ac625083a882b71244246815b0561181e0798606912f225c34e489b8856120a402c319100922663aa82d4912f1b840db866a912b1e9416948938a7e205a448c36910f91e7e1a082bb060603143cf488f89ba12ca446c53d0985222e07688648f3f0e043cf8488911306240d088878a0e1312442c5330989220e18782ee90ab068c412818d10a9220626f84b290ab0944118444983b611222dac227091215d42da475d82e610bc113875d09e9075642a81d50db9077637081e303ba0784347887f90c61af243ec30f0ed121ee11e83ef0fc21e941d5413582ba04d241dc193107504d607281348ae3150440b43c187860f04086857104b5034e06983c28c57006412a428f851e0a6c315483d884620f243cc19104611de625582fe8d9b1f4c346c779090511260e981e503d207ac36686bb0d1a06243cb81a101f2112243bc18903ee06843cb80f90ff921d6438843310e71d5c31f84f490df0404435c1f70f2d0fce18182db066e08ec3c740d786060cfc27b863d0c02084c31b823d07de1f84437886b05a610c421084a5092e0b241f985d301ae03d42a9484780d20d24423872490e310cc34a471982021c62437c23d07de21b61d184a105a521ae1638339107e13da434c42f02e22052433c3fd0636131a432c1890345218e0fb864e90bb1c943be885c818f0c1416080c70f71218604280b7013d217618382bb01821ee23c8c48909060b0415c87908c9f06243cb81a1002e193a42cc79701fe03e40044857860a207a428c75b09ed211e31e821305b520fe31e821305a50c7e0de831e907b0e2c34a47fd80e61c12392c4d303c61d9a371c38b07451b0e2e7838d0a951afe25282c9107916ee2e785bb04b5007e00f812083bb076c0ee86ce8d170b1c16945ad820a040407e85ac8cb308b411482d289030e34240464f81f2179a2ecc6c30cb21afc3c7402180420a542cc45d581fa171a2ccc66503761a7a22dc45b078110a61cb8236883b0e5c1dd4025883a0094214858c8adf18441b9455f8baa0b0a27ec725000e0014306427589c2137c33b800504e912fe17d84470df9129e0b881770d79120607783a4889301cc371429580420a5418f4405812e01ea13ac67709be138413a439381ba06a218fc1b90cd90bd603985f8854f07ec3314295837a0082149c0ff001109b60fd868e84bb06240d0423f854a0aac243420d852a0a4c16d416b83f207ec3454163846a08dc259414d854a0aa41bf40ad815a097209dc18903421fec0cf4117845a08a416b40ad858e0c7c16a40ab815602b4290410f89b20dbc42840d781de0e341f9855e80e3136410684630a3d009620e83ab047e1632010c0250d6e008435a40298d522172010c6a90d56199434e885f0d36062408b80210d6614f426184c50d3e0f441ff83fb07ee053435286af0d6208f41c4802901ae07ec344810f0bbe01c43ab82070746200420d850a821f0c0416d831106821ab206bc53d09860fec0c485130f2e143c0d084490872111c2708017000e041a038c5e30bbe16e43ab822707460e9c09d80708053032442c40218d3a217c34d86ab0cca00a434f885f0d36053426284c303121fe4010885880e31a6407687b280431a9418083d10d56199406482bb0042200428781f903f61a6434481730682211c42b40218192045c32b80208053062434e853301ae1a9434f853f0d5a14cc35c80c9060a05340c481170cae00a4263802180e21abc010810e80e3081c1fa86b110b619442dc822702e601c434c411780c601a40d081fb0d1100a634f814d0a7e1ab415d85330d720324182820703121a8432b86a7022e129401086af02c61ac41ed885b08be1944327864d0b7216a42fb8575044e1f441bf8381005212020b1c6a902c5008625084a50576081c18280c90d42195c353823d07ce008442d86510c92193c2dc85a90eaa1e6c2fb82270fa21f841d1837f005305ec0b58405107d))) (q (q (ReplayFast.packedGroup 6 0x3ec07982ac8a4b07d40018091026200fc07d83e90df103ce37c80f30d9d0ab621d8241083607d400180910b9a080402c8131007e03ec0a182ad0df510ee12080030122001c21d86fc8483000c048800708760904359847583561c8c36c424180060244003843b03ea00fc09885cd01f60164120814309e204c423a80ed01f218540b04475840204c40a281670c2a1742120c05900060244003843b083607d401f81310b9a080407d81770286029423a86150f2e090427ec4fd03561b5442b86de89fb1ce407986d684831c5c120447583ea00fc09880030122001c07d843b0286029402c841b0b9a080407680f904820ab630a8716848306ac36b418187d203d412088ea82af051407581570301050e463813103260e6c08a80eb01f2017634d88c510061b3a02cc03f0262000c04881f500b213f40be814880b3000c0488059055a04c40fa803f028601740a2447387d21e7430341438006024402c82ad02861adc38081f503561e5c36e425f8c121dd440480a704b220e212bc61508e901b627584e908e5016602c81f5007e04c40a5805d8d6e03e44294059826200fc0fa814b01f2017402c88e080bb04c401f81f5029603e439d405983ea04c401f814909c6052c0c981cd0f42028c00180f900fa07d4098803f0292138c0a58193039a05640c0805d00b2059c07c80e301da028c001809101f60d6c1b18257000e106422c850d0a4a151423a825f00da1f9633e81b70d5d01b648386650d4a1a6c35586ad06060aec03687e4900706dc334425f8626097a27ec2ad09f9028e45d8193051e028c40181b903661b3a45dc0a30d6a064c14781ae90071b6c3b2c1ab0dfd06be34d81af0d3d05fe359817f0db11d8e3b186d903561bf23b1c7170dae06ac37d47178e2e1c0c0d586de8e77231c36c4717899a2124459864902ee1e6c31386f882c31a6c35786b70d661ae435881610d3d174635786b30d72215c35840fb81f601040a5445381f611442e841cb8576227a051c2cb061e028a097c4790e2e0f9c3574041887e072a01fc0030122010401f800709d604ba156c4530882001a147c0f90ec9072e22880068147000c0488193014622ec003839d09d612ca0b0c1e50f55029605281610e720f7439d416187b20fa43a040a58d5e1acc1e986b0814704c4001809103ea064c14780a301f60e5c0b080a5049a001c21f8763029502961cb80fb05d60eec1af843f000d028e1478131000602440fa88ef014a0bac1af80a3055a001a052c13103ea064c0018255053a0a6c14f88030292038c3d080a5039612ca147c003012207d441d85cd051e01dc38dc8e1120e231c34d47178e360fa41f887168e371cec1f7871a920f06dc47fc1ab0cd123ae21383aa91c3231c36748bb848a0d7c1754075849201d417748a1803608c23e1c53309ba1e2e28682a10a1d1d2e33085390cb91d1638185390ded14ee3a587370a761d1230fc18b03410a1e143878a812307d404884ed0c3e1f0a40ec06510391e7622f879c90b308f41e543b5886603c42d0415b87f6056c1da482d886608f443647bf8eaa1d6c45d42ad89d60ab23c8c72d11c21efa3aec1b70d55057e0d480eb02be086235fc16305160a24277459187fe228a066c591019913f6225843b09f916ee16386be879703c41e544db83d21d72115c22b0b750fce26d83f2847f08fc3c846bf893a1afa3dec3070f790f2e1f883ca80570aa40154821860a23aa3cac3d70f290aae15588a08eef12e43bb47fd855220822ddc2a90b7509ae18388fe80ff09ac03f42438452090a318c6570c6117360c985cc8fd7078c416472383ee2162319c1eb0c6519c61eb87ea83bb11240ee41d583b6075228ec8d90ded06d628e81b48b8701dc3fe445b8e4619c212dc2c70592154c12d411981ca046212dc5c30ba6096c22d477b8a7a1dea482c5410991240e1a68355000d21e61c483d707490b5e11e82d68b770dac2dd451d837a14720dac6b5036a1a6a157c2cb10fa21e419482ae90f31dbc18782cb10fa0abc175832f075a094443c876c9203137c21e850c8e130cd43f044b1918e1c2434d42ff835212c417f462b90fa0abc1428329101618ac17548ff81820d042ed88fd80d21f9a3ddc7bb08051e963d287e891f71d6c27d48f9850e095219ec3d707120cf2065c2bd01960e023dcc6850f7219a21b2c8f509ba14bc295816506f20a1c146840d0a1614340fd836491ef032415d85b491eb0be4262486d89f218f4109860110d923ce03c85f88f7307943364795867e1e543f5422585760c0c19f881309f6089432085f70f7123c617782ed04720cd43ca83a291df0bbc176829b04a91df615d83090ef923b60f1868e91d703243dc86290be51df606083450efa0e023f8c3d7071208f410986010fc20e9c03187f091d3109c439862691ab10bc3e946d391aa1b4a465c4b908be109c1e988570906080430c81a90c120424465446789720824233851e913303141a0889891cf03143314857899a109c42b45e1884e1b3216ac0690692178416a48e580d20d2440c48e3843e1dfa470c7310a7a1cb246fc4270c4e1814300875f0c7a22ea3d5c4270f56189a46ec6fd0a7a1c0246dc7030a6e1bf246cc5410df9235e11882ea91ab06b437a48d38a66130a313c42711a10b46279863d0c020ea4168862691a30e241e983a49133) (ReplayFast.packedGroup 6 0x3e42e3483f8626209a417c1f104ba1e5c06e82f48f4307ac33181e908921f2c2d786668dab19a40db869a8be320e42d9c4390d0516be00182f4856308f415884f28b13080410388970312138c0f9889880fb01f436a83b1836e1ab203ec82f0daa0c14064807d03f607e40f980cf107e225c26c82070afe01a41a085f1055206dc34c844700d207cc27880210d66141c376888d0fc6229c35883d10d4a1abc1d887e68aff07ec24dc1b70d1101f636a882f107e09743cb8017080a01f2223c1d9060a03241a0885102e61e8411385af0b6216cc3ba85890afe01c40508037006a00c6018808085ef0aec135407d836e09743cb801711720bdc44b885b0d12126c35984e109be14f42e3807d088e001a42dc1d7040e1e5c0648173044e16bc3ba885b036e1ac442685d500b31a9402c86ae85ef138c24d818b033e05cc06680170b8e175407186af0f3a016421582f70d4a131c42683d102fe1ac245cc6990d1211c4429825c89371acc344853d093522660e6825d0f2e005c06f8162912b01cc00448718d121a64001885380e6171a428c36f017617c42f98755103520fe36a883983761c1e0db86b4875308bc11483a90e0d20be463869b036e1b5633288c70cd210e434188030cf6062441783010606131426386730a7a0f441e6884d0d0219f433f817702fe10ac33381f90daa1eca417c4390d06231c334880300c603ec33d84f1105e074c0fd81f903e6033c3318667052a03140b685090a0e089c26285b10b6e0c4c3aa85f70ce61f9c33e834102b70b6c1c086d704720acc0ad8680905f231c334818908721a0c401819f0dab005c03d82758312067c33d82f504ea1e6407c86810cfa199c25386d508560fa4339817f109a19fa401c665019a225c26c80fb0cf6194c33784f104ba074c0fd81f9019e198c3338295018a0d040b68889044e0c042d785b70db21dd42fb8313070219cc15d80cb056a1a0423286ed0cfd10e60dc866484eb14f421c827506c6111e223851281f708041038897031206a40f980fb033e037400b85f88da7199c07c85f88cef1bec38786ee8bdf147c290836f0555154e1b183530ced12fe0d58664887314f445c850f0a1a0d4c21c867688531b4c33c43b78aa617ba125c3fd077a0edc1258428872b0e5425f47cb83a6187c22442b18c7a180410982b105a518d61f3842b057618d205dc36f01751e860b987f30f02089a02cc42b02e6016438841938736064a123c3fd048d064e0c987728d971b2c0ed86ba8e77117c39d46d9868203142f8849d0f411236155848d0a3d1b5e18187f289831b5c26086d884471334111821b11c5088e26688310be2192411188508f8303fc0d247a189b2226444b8063019b062c07d405580aa03323cec18b0ee5126e287878b0a1a0d4c21c8028855b177c24d82ac8bab04142ea476391de006c177473b8c121dd41e1849b014d1ce60f780ff0e6b03e435f41cb82ee072a391c177119510ee1a7843a8e2f0e241ec887087c30f8427b44658a3e119c23287fc82bb0e2411e8895074d04660c781cd0352057408c43ed87da12f2385c0c503d622fa1bec5f70fe50b761a7835d05ba1b7c2598005000e08da05dc0bb06f91bce26384c507ee150a36fc4df07311b7603b87c08dab1e64238867d10b2199a354c07902c51a361ae8677800a001c2fc437789ca139c003425189ce0ddc298410384a2040c1dd46458a6e14e439a4607800a001c2e545dd86a209322e8c493119113f603184fc8b9b1a3427a4595892e08f418182d28a93026c0e24545907e15b2292c687097219fa27ec33f103112fe21e83ba88eb1394310424d84a20934239c0070461112e37e8439097d09c611c827088770d7417d42df895e0b7c1dd40a3866a202a03ec0a300f9000e05180028083028c02044198146240a002c0a30009001e0518006842f028c10b404d814601321c9c4e9032620ba1adc2eb00320bb2156c7570745095e1fb890484830fd435741f587f21a920bac49502e905f61f483a482eb10ac1f4869481ef14fc26240018002165407b416182e610bc366405f80be1522051c0a30d510566216834b09f5055e21784f482931914201414581fa041411a4143847a109c16985dd09e503ee0f981a081e7040441440e782ea089a051c6f3036e19da048c1f3033d01f61b18353000d016e29f835b0a1d01661f382bb0f9500fe07381a88007050c0fa81930e1601640fa81310c2a00fc0ac8149028a000c04880fb02c204c40fa8003007e05640a48145014603cc100883b0952064c076814b02ae0a8402d807c82c3059c05284f102c205f412b81ab04821b5212bc47502f9090636b86df084e05fe3ce88d082fb1be437d87030dfa0904367414583ea04c401f8159029203cc1008193072605120a4c17d08960522079c1f5007e04c430a80590006024407d870d09e207d40798161055a106c0a4816702fe1be437d870310ae1bf20bfc475084e06ac36a40f383ea03b40bf814502ce095c27e80f2855b0294278876302c1095e0b3817d0ba10906213847282b307d40018091026200fc00385cd073a13ac1208149083205f40ac814304ad0906120869f032604c40018091000e0e7415680f901d607d401f814502ce090421d80fb00b21be40c98615022a1c0c46586fa855b07d401f813100060244120843b0a4a)) (q (ReplayFast.packedGroup 6 0x7401342098316082202ac2a500a90dae25c873a82d705ac45c4333872e114a097c263025d0a3e0c6828e8527032c334406b83d61a5c0f481db0d8e0a4c373405b83f6016a032c307047a0f9c45783a300ca01ac36143258d0a1e8440742d1863603da15ec0ff10510a4e0018292845f02ec34c8871105108a6114822f074503560c7866901aa067a149c895052620a2013c027005a157a15ac69903ee02ec0cf81a7031a214a09cc3dd027105860f4816085471a14340867f0e4619f20a4c0870ea500be10381d90291004601781bb0e0e00440178279836e06b434d40118022224c01782210021039e1f380e6844306dc35b84cd089208840c1884b0d4a0c1c111823b862222b2111c6a50d661abc307812f047a039c27a80ed0c7a2194109860100c622ba110c1b70ae21ac422486b304421b0405283db10ce1a92110c6b3099a0624307842f0d3221bc0468689112e05fc10387ba8417131c262854108010826271879d11820ccc0e740e7847a109c43988ea8187030c07341bf83d223520bfc1eb0ecd036626686c1044222ca017c5b3005e0362055c33909ed00be0088665005e224c342402f8cea19bc329802f002213343d0817f0cfe212c33981830d0205dc1f88311115a19f4213823d113e17843e982bf056e118c31b86430c7a1dd42dc82130c02089c3f480ab01da123443280630f9d060e2a086d082ff1e8426684f10312145401780110ae21a040bb884907ba117c0bf86cd0c9219ac217875b0e4a199c1dc866282ff1e840bb885707ba19f4360808d085e199a0adc45f07a61782017c02f01b3231c334402f805e081c100818901b219ac34280cd03e6138c00b81cd01be17e206cc02f040e036209cc0f1085605fa06cc66b01221a12033c8990d39017e1c483d90d2900be2d9815b0436081c33582cf00be04e40f886630316087410f82010352042406e86650bf203b4266834909ee18f410986430b3a168c2c786750cde194c1058209040e004400581050cfa0ed42198035027e0a8c2b485610b0600bc033854b071a0364168402f813e0c4404784c705b20f4411e802f0241056e10d84cd040e19ac167805f027207c4331834909ee18f430086430b46163c008815b0b65023e19282c9011d056e1a486750ca6065410d821d043e082c10482070976219403180a1006a0a8c2b485a50b3e06fc0ad867d01e210cc09f8311098e0f4441e84810259056e18884c7115a1e1c1e8867f0d0210bc3604139840e19ac10085ab01ab062c12e81a9002e20bc03d405f840e017c065c66b03de199a05dc69901fe214202fc207112e062c0d0819f002e1b4a008c0110d5a00440db867a80570c4c1ff82788023231c36a801100be00ac03ec1bb0d69017e332802b80fe004605d805f00fa004401580ed01961e5c35b81fb019e195c18287970afe1b6444b82a910ca018c0c487b30d32111c18282cf0afe1b641a08189112e136435080210d66141c37687e3114e1ac435286af0fe209ac32582bd056a1192065c6650177017c03e8011005603b428a82cf036e047c342880303121e5c03187b303a607ec3338663019e03c40628341052a19f411385070a1216c42db84c510861d542fb830102b619ca02fc01100be00aa03ec01100fa00aa048c18b012101fe0db81b90d0501f6103889700bf062c076819f03e6053a008c8c70daa004441c85b300230cfc278802b01da145400880c9060a06dc432844900c615b4314863d0afa17cc1098381111a01fc0404011867e1334278802b01da1454329866f0cea1e842b686370c8220fc2d387750bee19cc18180cb044602ec1b5807d112e081c28f813900c600440d181830fa207140a980d500bd04e619f856d0c6e1dd426682070a3e0dac18186410bee032c31e82130b4e207c16d84a504761f442f7846502a61024234407d867e1e842b686410bee02ec31e82130c86163c2dc86750ca603b40e0818b0346067c03181ef03e2207c333866305920314319808f0142161409c85570412089a015c515059e01f4015814e877307dc0cf81a1002e1cd20a7c68500af06dc35b402b8a2a0b3c2f888c700fa1b5402b883f0cca0cfc26687a109ee19042fb8673060602ec11180cb0c8616e431b87750cea19bc3298515059e035c33e81890056147c22c8127112e053c062866310de199c222806300e60bd41f980fd08ce0ee433f44458312068c08280fd0d7d0fce2b4858306060cfc27b863d042618dc2d3881907e604a42dd414f8606089c36b838102ce05b434082b30cce0fec222848e824f0234333816d044e031433181f103421e6417a402b831219bc26687a10ca619d406b867d06060cfc27b86410bee032c32185a304020874103821f04120a8c0d48897070220bc0158663011a199c2128141027e00dc093854b00ce0b2440c408d83de04040cf4057867e133428a82cf0be2231c03e86d5036e0324182822303120aa41b7836b117e112427b86370c8618f432085a70eea16e42ae82130bee147c1138659103a0e040a78057111a01fc15a8081117601a403588970cae18c40c2808c889307a40f587cb10e2112245fc1b703120c14064833f099a1454103821b112e13dc321863d0c82157410985f7070222ee446807f0102018c03481a1113307c4344488d907e1a9242dc18b03de067c0d0801710a3) (ReplayFast.packedGroup 6 0x15e02b80cd8e0e0162017c173005d02460f980cd05ca143a02bc09100ae09d40c186ab0a2a224c18782af115a098207bc05501ee0042048c05904f209d402c8057029e224c28a81830d56024444b818f061e1b7434481d90d4a1acc09782cb061e1ab4357876f0f1206240f38401078e12cc28084ff0f2e089405d811102e623da048c2cb061e138c0c580908307015400886b309721bb435840f7918e12e426040918f3a024407b876282f712ac26f84e1032d053e02c8057035a162436a40d9886e10942e9405780b21c1c02b808d84ea1ada02bc08d029e015c06c851504760aba06cc30f029d0356276824c811b02340a7831700ae01643c38279112e076c103814f099a015c02c8515098e062445683d104ea1a9c32b86a10d621acc06a84b908be2124437810103061944324864d0d1201e42dc85a90eb615cc05f85c7044e0e5c0af81090786128c06c8547038a02140bd408d829e015c02c83170f0e023206ac0d50d6502360db8279098e22b4359808d07a2035635880d50d31053e0a7805700b2088444b81db0eba004424b84cd0a2a06dc13c888d088a1ab418384fc84431d7400884970382133428a81b704f222343568449060e0cfc472881900ce018c12e414f80b206dc13c82210d55015e02c81ad00ad00a61af802880af01640a78056844b0bac1ad82308417062c0f88806829f09d40a780590a2a082c12b82cb061e133428a86b1044a1a6c35982a304020adc1ac84db017e1a2215bc1890d32060c03c85c701760e6c08a879703de057a151c789061e131c0c482cb035204541e485c710fa0e0c1ad420b877e098418785150416079a13ac1b700b1095e18781e704771bcc1304225862e095a0f3c30f059618aa0a7c1e700b208ec13c8225029e016424b81b70d5e1a943568449060e08f419f854484770044112418d834e067c0c685c2844b1d7402c4223886616f20f3c0590ae2079c0db86b283cf01543ae41cb8d8a21dc34941bf85d60eb42594197849a0baa02cc059032723fc33240f383b607a433580f30ccd060e0d08197034502e60fc877a80b319940ca8059017219e434186850b12030c33d81830cfe1bb43408177061e0b2c36e876f109a22b433183d10ce619f406282bb032623cc444880a832711c40c9866703ce10ac2da418383061a040c7c53d0f11060e061867b031205dc18782cb0dba198c062802f0cd60244066877309c603de07186a881870c5c07b40b98186065402c86790d0619fc05c816187ee1dba05cc7a1099a13c428a868101721bcc33d854306321e0c33981cb0cf902e60bb87a1099a13c40c4851510960c5c33988ad07e219f42f08427113e0c9422c845d08c60acc15b82bf0c6e190c2d385b90172068c165876281731e8433a866f0ca6062403b80790cc617e408a839b03520f3c165820105fa12cc11380b501720e143c78335083213ac335815f011203b424f81c481f70f6426a40c3899a13c40c4819500b2145433c86830186198c03b880703e207dc33380fb0d02164433983e309aa111433e40fb87ba0352061c7a10cde194c25c83bf099a03ec2c8867304c20f8c093867b068a058412e876f07f619f41c4889d09aa13dc21880cb0c6e190c10387750b7220c4061846482c312e426680790bf2060c33e84d509ee058431b82070eea2244418418387f6131c17380fd0ac5058633380cb0e19049e2a0880c81f71e8425c83bf099a13c40c4851505461a041ee845f02ee03543338101011a21943358079040e100c01785f90ca21924326839702be16a43ad857302120f0c251854909ed035622f816080b31a0c00880550a2a016434086ed0a490166334801100b2015428a86810a4a0fdc0c184c70602062424b84930d0a19ec1eb87a1067e174440c86430c7a018c2dc82130b2a19f422281270cc901660088519040e225c10080550a2a03ec29280590cd2063c0d480d5105e198a06ac68509260f5c33d83030e15016634081830d05015602c84b100a9016602a81bb00b1016e20a80e9073d016602d86b500b6035402a8011092e12e444981bf012e07ec0b587970baa03b4358884d00b21ab20dfc6470d62213435286ad0d120c1c15d85050682176a0bfc005000e058a06ac8c701aa016c34d4065884e0c1c0a1834700c9035600884b501aa016c35a40d588f2004424980550a2a016c06a86b7109a1124352830704461e0c11d854281ab016c00884b90d61016e0db80558cca004402a8515096a1a0c449867b07ae231c33480d502ee016c44b817f0cc607ec3cb825d01da09d20bfc1d901530d0406282270f021b5a02dc4e303e6024406680ed0152016c13a40a9819a024400b82cf00f5015606a8011096a231c24a84930932145434286530a4a1a0c33483d703121e840bf809705ea225c1dc8667037e136c31b85a7038a1f4405481230cca10bc1f88869044a01520bfc66302fe199217ac1f10f2e097407682f501ce1e6433e417f87e205dc0bf86430c7a16e43008227018a19ec11d867d084e18e206ac8c701aa03ee07d866881ab199400884b50a2a03541f883d78a4a1a0c426867281ab004410385170402231c16788970d0a19a40b080cb01a90a96163856a804f0a94013420983e6082209cc171027105761eb815c811b062c046425b892e096a0cbc1970e71057e0c8815e804f)))) (q (q (q (ReplayFast.packedGroup 6 0x5fc00280070c0e12a411983e508de002208bc36100ee062419a835106be04440e981f103ee04bc08b80c9000a001c0dd85f8822f01dc0c48135034601dc177835f0312045c450413586c201dc0c4833506a20d7c08881d303e207dc097813503721ada09ac301026a124c26984bd0d761b94316843311f504d618083e1096e06ec33f412f8e021af437082fb09a61394064862109661bec37c8387096e0f5421983e1060223c208bc377108104460c4880681e7134c07d40e981c21a7c0de866c81c306ec21c40d38dfe1fd435a402986a200a2064c4e5073102fe06e80e10351023e074808f03a102ee17785dd05d902be1a287f2812709341dd4053884e1df2023c2bb07b61222018c539101900360798581001a074c07981b7037609e40c4804703b207ac44b86b70062085405d4047808e225c0ed81d702d61ada023c215008e0912021c04107750036079800d0b0100762198794801b20e413c81b7008601a405f88b70d5a014c359800d109a1a9415d882104d61adc12088d2801b20e40db8043017e01a413c80530d6622dc35681ad059e1ac400686b70a660d92006c341060a1a8432b8069017e00744108629057616c4305857d0d4a089c04083cd02e611f423d847f0d5e0b541c488df092e0b2400680d30001014e45b86ad0682062429b87e301b222c445380930d4a1ac41e886af112e0e243f3823d0fe2177c31e858b0eae02841d383a301da04f43cb869903f21fac35b4043803a06dc02988390a6614e413c85370d6e1a2435682b500861acc064889709a6136a029c1bb036e03cc02986b710021ad413c88850d12062438981fb06c60d4c286817f015e103c29582f30965014e0db801d022220e413c86890d5a0ad40c480430192225c26984db00a5044640b883881b30fdc45840c787fe22c2021c18909d208540f881cd0f2e097406f8042812713a410a8044808f04dc117401d808e03cc00e81b70d6e20040dd820101261ad205dc6b50a6614b42878837015f1e2c286840d02fd024e299804480930d0404f403189ba13a4374401d84f2011c0dd801c80131394273800506ee002200ec01d112e08141018031099601240498707036e11e40ed80f30d5a1a9c32b80c9060a0cfc3bf84f70c7a190410985f7018e1b5c2ab86a50bd60cfc42683cd06e21ac435780a50c1e0cdc1c480631139024e024801d112e076c01884cb095a1c1c0db80538d5a1acc19f85371162229c27b83f707fe1abc31e86b10fe21a92024c8b70e0d00c60dd8031008f06dc07986b88063007444b8205040608040db8707112e063c023813703b60b3c02280bb0a6e1e5c43281f700c601ec323800b0d661ab43538689060a18a4410885d0afa0b0401840478e0e063c44b84d303b613c416780450a6e1acc02381ff0275011e35682b501920c1419f877f02e610bc27b83690c7e190429885750bee116424186d707a21ffc352404591ea14ba00ec201003a0aa40dd872101261c7406480450d2207ac03481ca808b1c84049871d01e61c9c274827f04fa09ec0248047008a062c0f881cd015e176441d805302c502be0648305029a17cc3ad833f055207a40e584fb00c610cc0d2871f01be04140b1409381e60444393408f8662024a029c0730f81010e0398162803b086c10f81c1040203cc0f38137036e0914034834900860c1431481cb0afa17cc059838101020074029821102aa05443508349060a01a431485f30702072c182806901e602bc21b8425011e02ac2a7408f8c8618f42c782130c66207c19b8117011e161c06c40af869201a427d82d50c7a18fc24e822d09420b1c109840b06e20834140404381e608040f38137036e06ec122821d040e0d240348097026e0704100812f026a10bc27d86430c7e163c2ba809f014202bc01a80390422055424183d100860c0426386b4808702bc1a484fb0c7e15d431e821300d20b5416d808f008617042c2413583161ae40d48221026a074404983310a5e191429d4135882604d2110c221047509160c582071132073430f81a901ca04d414580170f2d010e0218155090a120c13382c284770dd439b42218c8a14b2103c4e90d71079e0db885b0d31072e31485f31169063e29c87c48307134419c82a4825f197c330865d0e9620ca088c539106502ae26880aa81e706ec02a40cd8d9607a43e3406b8d0a1ee407981eb03d2076c33186670b5e19aa008c0110cf1016619c868a8023015425a801080af138c0f9851080ab0334017c05500ae01ac017805904ea09e418c84c50f2e062412e80f700f2171a07bc2cb01c612cc26f84e109fe1f74003405580d6015c189805501ee10a202ac057062601ac0c184f1005e13143cb825d0a7a0f34426801700f601543c887290e5621dc09c86c480ab015400884b90e8102361ad82eb048a11ca035c08d00d6015c1898515104d01ae02c827900ae0c4c02c811103d601ac1658359093501ae02b87b5022201ac02a81eb03d2072a088c0570f6a219c088402f805e09e402c402f831e07cc44b812f00b207ec32381f900ae0c4c26383ff07f206dc34c86890d6600bc358419782e61aca0c1c1830d55063e0cb818f0989065e09780570a2a150c1ff84c7031f0c4c02b414f899a203a097c05705a2015c43380570f6a074c088c05700b206dc42586b70c1e1acc35880a50d81) (ReplayFast.packedGroup 6 0xc0c1c4823d07de01241d3815d0c0a12743af88fd0d1e097443181d3105a1af204cc6fd07fe0c4c02584c88093012c37e80490fc61bba024c04900c6012c37e80c30dee229c37c80d50dea08f426183d107ee1bec1c488c70d9e01ec04b809881ab012c3c4409990c6032404c83a70e021814136875f0e120442024c0490dee030e02588168093006400b806300921c0406188e100f201cc34786f50742012c37e84c30f2e131437683d103f21bec06483890bf5030e37e86f908860fec1de404980921bd403c88e08093018c02586fd0092130c04cc6bd067e0fec1ff869f0df20324377843310f50126470833f0032005c005806300961bf432d86f10dd601cc336868f060a030404c86f9098a130c3cb818907a20fdc1ff869f03a607bc37d86ef0dc21fc41c4823d09a6162c2fd886d009203bc21884210112052204cc3fb0e31012e46c86fd0a6e19b446e851d0096026406a868f00461bd429e80c281ab012c43188e0813323840e9864e8097236437e85370cda236c46e84cd0a3a14f435e88e10096074c0f6868f0f2e097406f80ed00e61bd406a833f060a1be404c883f0ddd012e46c86fd0a6e14f402580c38b22030c12b404b91c219b402586bd0a3a237437a80f70046041e0f8868e81ab1e642f3404b81aa1af434f80f701be012a07bc8db11ba133437e85370a3a236429e86f5118e0cfc18286cf0f2e097441f80ed002e1bbc04c85e70f321be206fc797003e097206ac6fd0a7a07fc0fe80290d7a236c46e80d50dea164406180770dde1be443284330f5e03b431e860110f2058437d40d58dfa14f40fe866d03fe1af446d88dd099a14dc28e88d9059e0cfc18280d50c7a20fc10986ef01be1be43f088ab0131037e29b853d07f611140ce80730bce0e5c12940d58dfa14f401488dd01a613dc061833f0de9030e37e83fb0edd02c627580d481571ea4279402b885e07b427d402381820c141a480690de21bac05e85f307021d8401185e30426163c31e8049014220ac05584f701620a5c267854e804701a4182834905b6030440d84f70c86163c050800f017a17cc1c0863d0472141424b820d056618b42be802b0dfe12f41e882670dde020401182768057180411c84a101820c142f9834907020acc2be860b00d2196c37886eb0102008c13486ef109a0f3401586fb014a1be434f86fd04b6109c24040bd8eaa1d6c2f440b5841e07140588520813b0d3c346409988660ac2041c0550e6600343434061810e090a02bc3190fbd012e46286ce8073005c2f340358a1e14343c5834f087a0bea013c8e1003f005c03180ed033a066c03b85e70d1e1a7c06880fd01f2037c07186f90d7a020c23c83e9006a0cd417282e100ae007c1ae834f11020bea00fc6bd0dc2077c34f84a70df210ac1f4866d0cb61bc4375870109a6049c09d84f9016e02f4321863d0c7e168c2ce86010aea04fc0a088d10912048c01c804b004e165c00f4057866a1a3c2f3832d1182045c26584e309d21064380854303da13dc43a84c50c7a12543178106806b005c2f380f901da06740cd80fd01be038c35e808308f21be403b80350dc20184380805709c62304142828d08ad018634781ed00c2053c30a8702806b03b403180770d1e005c2f380d101fa03e40ce819b01be038c35e8083006a1a7c37c80e90dfe030c37b82cb0f120c3c17580f704720f2c377406188561a7c1f4863d0c020eac11c812f006f0c3c24840358d7a077c0e0869f094e1be421583e90cda196c37886eb0e02134c09386f701d21bfc01883170e061b34111803701a620542d0845d08c6128409d864105660a5c01a80b5016e02641c2878f06d215aa01bc70106960cec26986f90d7a077c0e0842b0cb61bc437586cd0446117406985a1094612842e78637006e0274030854a824f03040a640838df2179c068869f00ee1a3c33680630cb61bc437581270dee030409a80830dc204f4380814d868a04ea09ec4f10222237409740838cda1bdc34f808304121c02041c68f018210cc1a281ed027a13b40e78083013e162c2ad86010c82017c41586fb0e060b341c9413d8d1e07b41a284330182230408b84cb05f613e4321855d0fba1bbc184802d010104d62f380d10d3e1a3c031833505ca0b8409a86e1065a230426584e309d21c0421981ed09f218f4300805f0df61bcc0974135866a19b434786f701821a7c32d86f10dd604d409d843b0e0104ee0ef843309a613e4321858f0b4605bc23b812302d204fa09ac881050d049e37e8127025f03a437f411789d62302088c5130a1e138422541078cda1bdc37f830b07d903ce30487750f1a202442480a702120964100836905fd034e37c87010d7a1b842198750819b10cc3ed40c98df21af4078869e801301dc004880b017703a4069407582da065a014c0cd0e021af40f086e080130b2c004401b8312058a004c11103ee07c41af835106c201dc0048029112e062403a84e5019212cc1ce823700361bfc35a86c90e921d0c079873c8037219400d888280eb0014003810710c900a6004835f06a2062403b847508b60c3c05d4009822207dc0f881d306be0d441b08335031201dc097800908ea06e4014400983120d441af8117001201d4004813502761e4c0bf407587be0c3403a413b8bae0f542e5413589ca0ddc002860707aa175a004c3d10192)) (q (ReplayFast.packedGroup 6 0x14c43088201052e054c0e14001826e0ad415280990a6e1acc34486650d6e195c3508003112e065409b833510ca018c03c82e905c20b942e384c701a20004357816909ce0102000c0c509a6076c029880f03ea190c0c788e90b1e004c0008087013d0266152804908f209a4001889701321a7a001c18b03de20a411884e90d5204c41968002813301243368701054a063437c8099016a0ca41a8868f03c6081c20d877d0dde0c6412083fd0f4e0e5c1444207840e092c0ef40b590c62194133833301690266166809905bd0636165870100920cd423c82690cda1bac32d82a5026e063434781e30182014c37782910656078c21383e909a613cc31e86010902190c2c7818910ca12cc10780630d520e1c01f88e901420e8c10b80f505321532148c66d0e02012434781e300a61bbc060842707d2134c19a84f30c7a180424086430b1e196c1678267052221941078063071223a404f83a301ea01820c6c2cf03ee0632152c0f901fe0872151c4bb0cda1a14331867300aa134c062868709ee14dc340837d0c81042e1c8810b1045050e19f84f2826b08f42668427028613cc25081350c79092629b84c482230444334408d86320232120c24900f20bba01ac24100690a5e1d186e307120dca146c0050a1d097e407825f0c6d07861fe88a282f31af433381b70d31056e06286d6821f1334407863f0aea18dc3ba8609084e117c25c838902b61f34087817902f500ee0f0814f0c6e190c31e85a30c0200ea145c8cd029d02b640e83b701590a0e341872f0503003437f418f87a60e2421384d3031e0e8a105c33f11bd05d61a480bc82a31a04006872c822319e4335820b0cc5041e08386e081ab07cc37040b580f20a0a04ac74504d501c621984fa80a3054404a403b8eea169c0f084cd085603c40b883e910d221d41da8175107a120406a83ab0d9a128c250805100e2003c05a82ab007604440d7833b0a360c9a13cc097018a07fc113837f10021a8a0d7c087011206ba127c1f90f0906ee0db867883731bd40dac75d0cf106ce0dc8054806b0b34110874e805f06242594017861e00d2003c54b002d001600384bb100200bc00285c5000e12ec400802f0d9e001c40081b3097600bc34f41b3800e12ec400802f1185044613c8110835f09e43a9406584f2019201dc279007505ee13c83c081af09e406b402584f20092082c2790b1903f613c8554812b09e42b4401784f21542008c27908d5001e00380110db61d9400b4011800e005c0d98010802f001c34d87a30d69001e0028095000a175400280fd020a06f42fc4005800a217c4628005802e20040038055000a138426f84a90f2e219428181fb07760bec127807a802f200400380550d9d00460da8668800f001400386f5037619e2003c31f000a2004008869e800b138426f84a9049a0a0426f84e1049a00140038017051a05ec14581ae851b03f4141428b800e0d7426f84e1049a12ac17881b9004d05ee40080550dfd005e003835d02f5001e26f84e1049a0014003821c800b138426f84ab002e00141ae82f085030eec2268007000a0872039c073050207dc143870d0bcd0a1e1408073001a17e407c886a8503199c00686bc84ff074c12e427d87a2131a13cc2790ce909ee0e684c684f31a9c0db86f084ef095c262427584a61312135c2330989012e1ed804a816b136405a40d38052034a116c4b90459030e1ee80c284d30dec2a1426786f60d9a067c37b019d08861a6822084c30d54110425b8a82088212bc3170441094e29f8220848b14e41104241862a088211dc31b044108ce188822082f70c3c0bd423180f20af2117c23d05b2128409340eb822a03aa110c2210cf508b626683dd085e05c422f876a84430ec437b421f81e21c420b0c1fd02c1077e0cb887c800704c400188c08223077c088421d8bce06462fc80318062183411a82370376233c0c48055111e1722018c1bb00aa17242f6800d0e0a06b42f284f1050608c4144800900620d9c01b40ab867e0f9c11e84270322127425080aa80b70efc02d413d8da204f206cc0d9027904661df811884370b7409e42118dbe04f20fac1f5027902961df80a4841f213409e420d900a04f2104c8ad0279081e2df813c84071c3c09e4115822a04f20fec39b0279079e1df8400839f0fd409e41cd87f204f20e5c3bf06f106961e7813c83370efc3ac4197877e09820c8c23d06060cfc0a182ad05a500460068010831f180c407414d89a605320b7c33f0f5902be06280ae82d710bc4544169872e05860c884b282af14d43d8414d83c2055a0a4c7a511f9010e16682e3008505062998788827b1bec35881b70cfd04ee29b8788826b1804093404180821072021c4af008608d2066c75b0f3603c40664127884e0f9c1d1411787d60f9c02486fe80570d14015411189b207143e88085010e18ea086c4dd0f9103de0038005046208d417540d5886a050414c83aa8187118408683c48097120c244845f05761d1201ac4c700960d5c29f817b0a1600d422680c28097221402540c3887a0ebc28487d705f5012e26383f507fa012a04cc451087e0bea025c261055d01260258099098a035437d869f0dfa130c1fd86f911c21e2418886f70dde1bd411e866d07120f8c024886504ba03b406183a70e021814136875f11f9035636886fc81871bd419f866d0dde) (ReplayFast.packedGroup 6 0x1aa41878037007e131c293887d04e6065a020c4af05da0bc418c81a30b5a02a447c819a806b00d405480b3043900d60c4886500f2021c0c88115035200563b885230f11002e042800a8023026437c400b84d6002c44b800300221bd407c818b004d0046167800b112e03e40c5861f033e01cc3fd400b8976002c02a87ec801700d403181c104b612ec0aa82530e0619b4375865b0e02133443f81dd0d1e00441678725069218dc321863d0c121dd42c782130c02218411984c707a200540958209079a12e4053869f0dde01ec0858307001602b200ac4cd045e03cc10786ee80230624266825b09760554129801f0022095c03c82cb02c605a400a8160806b096c25d815504a6219412e80ed0b5a02a405981d3012204ac01a80550e9a020c26988e904ae08d410788ee806b1a3c336869f04b612ec0aa83e904a61c042138703099a053c31e860102fa23ac2508239006a0c0412b88e50de900d638187ab099a12ec13d86ef01ce007c11a82ee8067076c476401f81061bd2008c0110fda1d12008c4cb095612b425484bb00aa1a3c37a825700221a7c019812b084e0fa401a83350442098427982fb0c7a105c300804105de007c03c80eb0bcd010611c82e911160eaa01ac4bb00aa12ac25682ed044a0bac1ad801f009a00d408a8040809b0a1413d8254806b12ac175822501ee13bc14e829f01f204c40a3403384ae0822008c25709760154255869f0022104401982fb08aa00d419781de80670a7415082ea802b097c0954011897612b4008812b09760154465802703a61eac08d828a802312ec02a866d095216b41dd824702061fbc11c80b1032e1bbc0e9885500c6179c06884bb112e0f7402a865b0dd6132c254815f02120394089887d06d20dac31b841f07ba21f41b4836b0c6e12e422f80a70c9a15cc1e185470942128c0ac864b0c9200b40268167023e04cc0198015035e1594008404d805a0f7422f84b910fa01341b4804f0eee029c1b5842d0ca219342bd86190c6e16a42b9848707860f14251826509ee151c040809b020a02dc0e28051038d04de12781788207040c0bc4043808605e2020c04102f100a609b802881a704dc06940c9826e03220bdc77b02f1055e147817882a304dc253414b888205e2098c13102f1051e0a581788267051c0bc40ff826e07fa07cc1ef02f102ce07c8178815303fc0bc409183ee05e2042c24504d501be0b281ca808b054437e4041873a04ca01ec685000f03a4341803d000e19b405786870082036434040418cda02bc34380e90d0600f40038665010a12fc33481890986073c0e6867d0ce60104331800903f619e40d08859050d01060748683007a001c25f86690986073433981cf0cfa131418083d1031219940bb80af10021a1c04280410cf2024410d866b021a142c0ec81f9083620d431286230b7217dc13c404182ee21643cf81790836093a01ec53300dd001e336803d01d21a0c05786871002130c26283ff0ce6011417c852b0916001a01ec6650d02055c33e866d007a03a434184c509860ff405986790cca0f740208673000a02a410088a4815305dc04281d3035602a41538668816703a43c48682808303a434184c307fa19cc0028665010a02cc14689010082143433c855302f2106c33181710f3e19b20abc0e90d06131426183a10626079a05cc1f902f102760b8889a810b05ec119827480df1a1c009c0af0cd9001e236866d042e013c10a866b0402194c33783fb0cfa199400980b902f2055c0eb80f1066a154c04e86630cf2131411e833d060217f4302815d0b4e1d7c252849d0592070c45e82db02460494042806f000d004e33e86650cda085433586530cde1a140ea84d3118e19a426280130cf2035c11940138cda09dc00480130cc502e605c817b81d21a0a05cc4dd0cda02e40c94101883610bc2d683ba81df11c40bc40b3851a240404e40af81c2015201ec1b30d0d004e1a281eb0cca02bc340807f007a0c3c009403d860200f2057c3ef02ee0aec2138812807b12ec02a82490d0d004e33684bb00aa1a1c00982490d01004e3368345018a07ac00986430c7a18fc32085b90c0215d42fb8761015e0d0c339866d059e194c33788c7098e083c332805d07a20ff40bb867d044e0e2431384270e2e02cc07680ef01ea22741d1823f0f2e090c031832306420a4c0c38566802719b41a284bb00aa1a1c0f584f109f600ac21381790cfa131446384c700ba040401e818910ca01e402188f3002606fa013c19f004e0682061c3dd08be0aec16082b906de05ec1c787fd0456030a0c6c897020e187a0aac74700aa0122095c73f00aa1be205ac67307e21a02000c00102f10266006867c810f07f411b4041800a113a01ec0990002000e25d80550d0e12ec02a85808003026400081b70005003e1fe84c68007002400082a50132000c09b800f10ca23cc170816900270ccc1bb400f912e14dc009800f0d01004e19a830106320b9415187cb0d09003e44b86850cfa134c0ed81770976015419a842707d2203c40985cd0c6e190c31e82b90582169c2dc858f0c02120411480130082055410280870cc6076c062882500c6194c050800f0079021e11484070746128c14b86110c2e167c08280fd0256195404481c6808305dc4738226802708a422c82390536101c1d1826709460c741958329020a))) (q (q (ReplayFast.packedGroup 6 0x7f405f80dd0d3e083c1f486ef060e00b410f823d0c0a15dc3af826f05ae096416281a5005e0594030806d00e9002e024823d05ee211c1298700800b00a400587b70e02003c3368019060a0014024825d0f2e0f3403180ed04161be2011c1ed0045003e0058019000a000402481d306261a7c01487b70e0210bc26b863d0c02017c00740298ff20012005c029003201240028001059e1bac32d83130d3e00f4380800b03e601dc44382948053012400087970d3e171409c86f880331a7c00c8005047600040248139001f003c37c4019800a08ec3a284c4800b020402580290dde19b41838001059e000c34f8069010606242e2819f03a600143808015067e02f430d40058b8a21942628003000a01042028019072a0be4039806f00e1020e02480030f6e1c0400a842f067e1efc30d408180520252034c69f009619b4031806901060104040826a80830014136828d0f16240402082fa8103012437782bb07b600040408700810700a402486ef07b600043db87450e020aec040c33f04fe05aa025c69f0dde012400086f9085619c4300861d000600cc0f3804b098500a60018081098e00a40f340818d3e08cc00080030066012422f86ef07b619b4375865b10b200f43de86f901021c02014c69f0002000c019804908be1bbc1ed866d098a00a412987bd0103002c03dc5c50f2d00a634f86ef07b6065c380842f0ab21334116877703a600a410083690ef2046203cc1cf0466131a03bc097019d002e0fd800a80eb145410c40738a561fda038c52f0fed019e12287f680c314a43fb4023801a008a02dc3e90139015e34180030d0100d601a81b480a707c4005404f83d210ac31a83e70bfe186a026c0f1071a04940c2848101b6047409f40438cfa0fa4340404186a6002a00fc01f0e0100fe1c584230749006e00d86ee802b1bbc00a8700806705b40a886fc802b00cc37e401180ee002a004c009007e1aaa004c00900821a7c12e81890f2e004405f80e30029010625d87f700aa1a7a004c03f0d56166435a869f00aa1fdc00481410d6d00262cc869f00aa1fdc004889709d21ad401f86ab0596062c25981f100ce0c3c00080030d6610bc278807503a61e243b7824507a2031401586430c7e16e42ba8227106a120c10086a503ea116429883cd0482016c128808f11ae07443ec804e801300fc35585990d6a000434f84f100aa1fdc0e0800901fd00fe026869e807b05c4266842f02861ddc1ee845f097218dc31f86090aea030c243403382e210bc4274031867e0aec0b5401d83d201c2008c079006223ca005c6890cc606dc347400388f20124001813b037214dc23c8049006604ec00f803d01b2002c063801b007e229c00e8010807f000438d403d83ca07a4000805c806b0034003403388f20124003813b00a1007e342800d0e61006e339800d0e29002e29b826a8003010c00081b909760154006801f0d02002c05c880102f5002e00081b9001a00d4039801f09761a0400586630682020c34281eb003619943378653000206e400584c5114e031c09e83010cfa19cc06b849d09a6057444b80ed007d007e00f80010372003401e401f8016000400d81b9001a00d40398063067e007c0f584c5060205d42f9815b0ff219ca00fc00103720034331401b806a000400584bb0036020c0208033003d010600084bb0036020c336401b806a018c000800b0a6614dc022804300a619e434280730f4215e43318041112e00fc27480a900350106062866502ee0cfc337865302de190c31f86410b72163c2ba85f7044e18cc0ad8205011219cc1e6820f0cfa0294020405380020146006875c808700d4000800b0cda1bd4019c87f00661e5c054807a8083109c11f4035806a0004021801180221ca201ac0350002010435580010375010601a8051001a12ec000800b0106194c337800704ba219434281d3019603b40b784d30c7a035c3008673018e01040224051806a01360068664806b0004005866d0dea0974019c1d30172024438080230d1d0006005803500ae074c05c80910e020124336868f000200cc37780530df2010e2d68864806700d402b804901721c0407c889709a6074c0f086f9101e18f4300803301da0106313820e80672194000c03500861bbc18c803500ae010c37780790bce03440ce80b90e02002c048868f068a19b406080f9112e074c01984c5098e00041e880410d3d010e01a805700f2179c0ce819901221a3c336804901721c040e980330016014c3be86f908360e5c0218475009a0142020c06309a6196c02482cf04c6083c02086f9084e203c47483890c8618f407a858f0c02028404f83a30532018202bc03501bd0106021874e806700cc05c80ef043a01e405481a6806700cc05980a9006a179a019c033007f03e43cb4033912e00cc0c4803f10c900ce01a800b02ae1c0434780330d3e012423c82690cb619b438184bb008204ac02983e90dde043c1064041809211e41cb8345009219b413480c100ae1bbc184802d10220fc43be82bb0bea04042c98270806b12ec02a80350fd900fe03c86be806b062400580410f12000429b803f009a00d4165830f0966139404684c705d609340f340518b5a024a027c80b061e099c14d82ee809b139c3b64041817213742998137021a1f0c1a7814b02fd00fe3c484a9006a002c29980010082) (ReplayFast.packedGroup 5 0x2400c84c70466000c0228001003e006c00a80b50061008e0098021803a03a4141401d817600643b7400b83c2002a00cc1cf00150056035800a80270f34005c01500320074070800b0025007600a80af0d3d006600a801780aa0082004c0090d69005600b869f0032005200bc0e9002a06dc0104015800e005400b869f003306b434d800900f9005e00a81b7001d005633286850cda00540138017003203840ca82cf00521a0c02b80f10866013c339820f01f6017c2698601022218f40154019920e19b200ac665003e005c33680e1004603c40b681b9004e0cfc21981e9003a190c31e863f0b4618042ba813f00be0ea402b8653002a010c02d8025090200fc0a98018804b03c40f4843302da0cfc00e86430b4604fc09181290c7a180431b804d00be18fc2ba864107d206043ea805b06e6184c30886170a96009407e808b06da060a014c0010d05009e013869f01c21ad4004871a804f03a4010807f00ce09aa011c02103560174000807e8043001437f40178fca1be200ac00308f20a0402b400f800a04ba005c005037a1bfa002c8e10d3e000400b800f0e0200140dc80490042002c37c87170272180431e84c5002a1d12005c00b002e00140dc80230022131c2628865028a0eca011c021032e1bbc0248001000600cc0078701085e19b400b8005037207b43be84c50e8a13343b487768043005c13e8001000600cc0078701009210bc3368017000a06e4375865b041e082426281890dde1be40648027005a074c066859b0c36048441a81090e8a06a4111803b070e1b840e48770802f001418781b8802b053401580110319003e47080050372005c00281b900060054131800f061e079c263400f8cda003c12980150612012415d86f9022e000421580050372000c165869f006600b44228239031200dc108843a802b1bbc10786f9002a012400081390d3d0066096859f0add00563db800f800a1e240dc400b800a07840dc40058cda1a7c00281b10d9d001600c8049001e002c136870103a6000421784d70c7e15d400280030d3e083c00a400b80320014005800f0cda000416780770046073c38081f30986141c01040198016001403c400b8cda000402486f90856002c064801900521bbc0a4826a80530014005820280330014005867700921be4375865b00021a7c007826d0e02041c01d80ab0129002e37c800f0cda000402486eb0cb6002c136810700a61c0426980d30c7a084c3008019060e08f4093805909420192005c6f9001600663778005041d002e007866d00920c1c00582f701aa1d1438083490269003e002866d00020124001825d00c61e5c03d86f90072)) (q (ReplayFast.packedGroup 2 0x11c00d4009800e03a4007805100261a0a003c003000203a438d800f00121a0c02b800b02e619cc1ed80070d0a005421788350c361d6c01584fb0022028a004c00f01d21c6c0db80088003003c074871b000201fc004400581d2005a001c01d0042000c01a80048007007438d81b90042001400680230976) (ReplayFast.packedGroup 1 0x400280268003001c0018001003d000e007800700690006001800f000203a4003805100ae05cc0dc81e9085e135c31f85750012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462187 : (runProg 6 (evenMask 217) (s2462187,get4 s2462187 0) p2462187).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h64 h75 h84 h91 h96 h107 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2462187 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1553,(R Z2696 u84 84),Z3778⟩,⟨(R Z568 u11 11),(R u37 (R Z1888 u5 5) 37),(R Z2880 u64 64),(R Z3956 u76 76)⟩,⟨Z908,Z2223,Z3188,(R Z4077 u96 96)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z2461 u64 64),Z3439,(R (R Z1233 u84 84) u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u28 Z1617 28),Z2758,Z3830⟩,⟨Z678,(R u101 Z1939 101),(R u57 Z2926 57),(R Z3985 u84 84)⟩,⟨Z993,(R u37 Z2287 37),(R Z3234 u64 64),Z4126⟩,⟨(R (R Z1337 u92 92) u122 122),Z2541,Z3531,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z293,Z1732,Z2788,Z3878⟩,⟨Z771,Z2031,(R (R Z3099 u122 122) u123 123),Z4004⟩,⟨Z1102,Z2342,Z3307,Z4158⟩,⟨Z1447,Z2615,Z3645,Z1447⟩⟩,⟨⟨(R Z410 u11 11),(R Z1814 u67 67),Z2813,Z3937⟩,⟨(R u65 Z845 65),Z2150,(R u121 Z3137 121),(R Z4050 u96 96)⟩,⟨(R u71 Z1172 71),Z2374,Z3353,(R u71 Z1172 71)⟩,⟨Z1509,Z2656,Z3713,Z1509⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1562,(R u37 Z2716 37),Z3784⟩,⟨Z609,(R u101 Z1898 101),(R Z2885 u64 64),(R Z3960 u84 84)⟩,⟨Z917,Z2241,Z3204,Z4092⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u57 Z2490 57),Z3452,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z159,(R u37 (R u1 Z1666 1) 37),Z2765,Z3835⟩,⟨(R u7 Z707 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z2939 121),(R Z3989 u84 84)⟩,⟨Z1032,(R u101 Z2304 101),Z3252,Z4134⟩,⟨(R (R (R u91 Z1389 91) u92 92) u123 123),(R Z2566 u58 58),Z3596,(R (R (R u91 Z1389 91) u92 92) u123 123)⟩⟩,⟨⟨(R u7 Z316 7),Z1753,Z2794,Z3882⟩,⟨Z777,(R u57 Z2074 57),(R (R Z3103 u92 92) u123 123),Z4014⟩,⟨Z1126,Z2348,Z3319,Z4165⟩,⟨Z1477,Z2630,Z3656,Z1477⟩⟩,⟨⟨Z453,Z1831,Z2829,(R Z3942 u76 76)⟩,⟨(R u65 Z856 65),Z2161,(R u121 Z3144 121),Z4063⟩,⟨Z1183,Z2382,Z3384,Z1183⟩,⟨Z1515,Z2660,Z3752,Z1515⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1579 u27 27),(R u101 Z2734 101),Z3820⟩,⟨Z635,Z1905,Z2911,Z3969⟩,⟨(R Z943 u27 27),(R u107 Z2255 107),(R Z3209 u122 122),Z4100⟩,⟨(R u121 (R u91 Z1276 91) 121),(R u57 Z2503 57),Z3469,(R u121 (R u91 Z1276 91) 121)⟩⟩,⟨⟨Z164,(R u101 (R u65 Z1692 65) 101),Z2770,Z3861⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z2944 121),(R Z3994 u84 84)⟩,⟨Z1054,(R u101 Z2317 101),(R Z3263 u123 123),Z4138⟩,⟨(R u28 Z1408 28),Z2580,Z3615,(R u28 Z1408 28)⟩⟩,⟨⟨(R u7 Z338 7),Z1758,Z2798,Z3886⟩,⟨Z811,Z2126,(R u57 Z3111 57),Z4021⟩,⟨(R u7 Z1143 7),Z2362,Z3325,(R u7 Z1143 7)⟩,⟨Z1499,Z2647,Z3666,Z1499⟩⟩,⟨⟨Z461,Z1844,Z2855,(R Z3947 u76 76)⟩,⟨Z877,(R Z2168 u122 122),Z3158,(R Z4068 u96 96)⟩,⟨Z1195,(R Z2404 u43 43),Z3390,Z1195⟩,⟨Z1532,Z2666,Z3758,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1603 u79 79) u96 96),Z2748,Z3826⟩,⟨Z654,(R u37 Z1912 37),(R u57 Z2922 57),(R Z3980 u84 84)⟩,⟨(R (R Z966 u67 67) u84 84),Z2263,Z3230,Z4109⟩,⟨Z1320,(R u121 Z2525 121),Z3506,Z1320⟩⟩,⟨⟨Z267,Z1712,Z2781,Z3874⟩,⟨Z761,Z2025,(R u57 Z3010 57),(R Z3998 u84 84)⟩,⟨Z1088,Z2335,Z3296,Z4153⟩,⟨(R u28 Z1412 28),(R Z2591 u122 122),Z3619,(R u28 Z1412 28)⟩⟩,⟨⟨(R u71 Z366 71),Z1765,Z2806,Z3901⟩,⟨(R u1 Z828 1),(R Z2142 u58 58),(R u57 Z3118 57),Z4030⟩,⟨(R u71 Z1163 71),Z2368,Z3332,(R u71 Z1163 71)⟩,⟨Z1503,Z2651,Z3707,Z1503⟩⟩,⟨⟨Z486,Z1870,Z2859,(R Z3951 u76 76)⟩,⟨Z895,(R u107 (R u75 Z2203 75) 107),(R Z3183 u58 58),(R Z4073 u96 96)⟩,⟨Z1201,(R Z2432 u79 79),Z3417,Z1201⟩,⟨Z1544,Z2681,Z3763,Z1544⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1555,(R u37 Z2703 37),Z3780⟩,⟨Z599,(R u101 Z1890 101),(R Z2881 u64 64),(R Z3957 u76 76)⟩,⟨Z909,Z2234,Z3193,(R Z4078 u96 96)⟩,⟨Z1235,Z2464,Z3443,Z1235⟩⟩,⟨⟨Z141,(R u28 Z1618 28),Z2760,Z3831⟩,⟨Z685,(R u101 Z1941 101),(R u57 Z2927 57),(R Z3986 u84 84)⟩,⟨Z1025,(R u37 Z2291 37),Z3241,Z4127⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z2562 u58 58),Z3534,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z305 7),Z1734,Z2790,Z3879⟩,⟨Z772,Z2033,(R (R (R Z3100 u92 92) u122 122) u123 123),Z4006⟩,⟨Z1115,Z2344,(R Z3314 u96 96),Z4159⟩,⟨Z1469,Z2616,Z3651,Z1469⟩⟩,⟨⟨Z440,Z1818,Z2815,(R Z3939 u76 76)⟩,⟨(R u65 Z847 65),Z2152,(R u121 Z3138 121),Z4052⟩,⟨(R u71 Z1174 71),Z2375,Z3372,(R u71 Z1174 71)⟩,⟨Z1510,Z2657,Z3715,Z1510⟩⟩⟩,⟨⟨⟨Z35,Z1563,Z2722,Z3786⟩,⟨Z618,(R u101 Z1899 101),Z2886,Z3961⟩,⟨Z921,Z2242,(R Z3205 u122 122),Z4094⟩,⟨(R u121 Z1268 121),(R u57 Z2493 57),Z3454,(R u121 Z1268 121)⟩⟩,⟨⟨Z160,(R u37 (R u1 Z1672 1) 37),Z2766,Z3854⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z2940 121),(R Z3990 u84 84)⟩,⟨(R Z1046 u5 5),(R u101 Z2310 101),(R Z3258 u123 123),Z4135⟩,⟨(R u28 Z1405 28),(R Z2567 u58 58),Z3610,(R u28 Z1405 28)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1754,Z2795,Z3883⟩,⟨Z778,(R u121 (R u107 Z2093 107) 121),Z3105,Z4015⟩,⟨Z1127,Z2349,Z3321,Z4166⟩,⟨Z1489,(R Z2641 u123 123),Z3658,Z1489⟩⟩,⟨⟨Z455,Z1836,Z2832,(R Z3944 u76 76)⟩,⟨Z859,(R Z2164 u122 122),(R u121 Z3149 121),(R Z4065 u96 96)⟩,⟨Z1191,Z2385,Z3385,Z1191⟩,⟨Z1516,Z2661,Z3754,Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u91 Z1590 91),(R u101 Z2742 101),Z3821⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R u37 Z1906 37),(R u57 Z2919 57),Z3971⟩,⟨(R u91 Z954 91),(R u107 Z2257 107),(R Z3210 u122 122),Z4102⟩,⟨(R u121 Z1279 121),(R u121 Z2516 121),Z3477,(R u121 Z1279 121)⟩⟩,⟨⟨Z247,(R u101 (R u65 Z1698 65) 101),Z2771,Z3866⟩,⟨(R u7 Z725 7),Z2011,(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z3995 u84 84)⟩,⟨Z1056,(R u101 Z2320 101),Z3291,Z4139⟩,⟨(R u28 Z1409 28),Z2583,Z3616,(R u28 Z1409 28)⟩⟩,⟨⟨(R u7 Z341 7),Z1760,Z2799,(R Z3895 u76 76)⟩,⟨(R u1 Z814 1),(R Z2138 u58 58),(R u57 Z3112 57),Z4025⟩,⟨(R u7 Z1145 7),Z2365,Z3327,(R u7 Z1145 7)⟩,⟨Z1500,Z2648,Z3670,Z1500⟩⟩,⟨⟨Z483,Z1847,Z2856,(R Z3948 u76 76)⟩,⟨Z879,(R u107 Z2197 107),(R (R Z3179 u58 58) u64 64),(R Z4069 u96 96)⟩,⟨Z1197,(R Z2408 u43 43),Z3401,Z1197⟩,⟨Z1533,Z2667,Z3759,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u28 Z1607 28),Z2753,Z3827⟩,⟨Z656,(R u101 Z1936 101),(R u57 Z2923 57),(R Z3981 u84 84)⟩,⟨Z971,Z2266,Z3231,Z4110⟩,⟨Z1322,(R u121 Z2529 121),Z3509,Z1322⟩⟩,⟨⟨(R Z269 u5 5),Z1723,Z2783,Z3875⟩,⟨Z768,Z2028,Z3052,Z4001⟩,⟨Z1089,Z2339,Z3298,Z4154⟩,⟨(R u28 Z1413 28),(R Z2592 u122 122),Z3620,(R u28 Z1413 28)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1787 u43 43),Z2807,(R Z3909 u96 96)⟩,⟨Z833,(R Z2143 u58 58),(R u57 Z3123 57),Z4031⟩,⟨(R u71 Z1165 71),Z2371,Z3337,(R u71 Z1165 71)⟩,⟨Z1504,Z2653,Z3708,Z1504⟩⟩,⟨⟨(R (R Z488 u73 73) u76 76),(R u37 Z1873 37),Z2869,(R Z3953 u76 76)⟩,⟨Z897,(R u107 (R u75 Z2205 75) 107),(R (R Z3184 u58 58) u64 64),(R Z4074 u96 96)⟩,⟨Z1202,Z2435,Z3432,Z1202⟩,⟨Z1545,Z2684,Z3764,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1556,(R u37 Z2710 37),Z3782⟩,⟨Z602,(R u101 Z1891 101),(R Z2883 u64 64),(R Z3958 u76 76)⟩,⟨Z910,Z2236,Z3199,Z4086⟩,⟨(R u57 Z1253 57),Z2483,Z3446,(R u57 Z1253 57)⟩⟩,⟨⟨Z157,(R u28 Z1623 28),Z2762,Z3832⟩,⟨Z702,(R u37 (R u7 Z1962 7) 37),(R u57 Z2928 57),(R Z3987 u84 84)⟩,⟨Z1028,(R u37 Z2294 37),Z3246,Z4129⟩,⟨(R Z1339 u122 122),(R Z2563 u58 58),Z3583,(R Z1339 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z1749,Z2792,Z3880⟩,⟨Z774,Z2064,(R (R (R Z3101 u92 92) u122 122) u123 123),Z4008⟩,⟨Z1123,Z2345,(R Z3315 u96 96),Z4162⟩,⟨Z1470,Z2619,Z3653,Z1470⟩⟩,⟨⟨Z444,Z1823,Z2817,(R (R Z3940 u76 76) u84 84)⟩,⟨(R u65 Z849 65),Z2156,(R u121 Z3142 121),Z4059⟩,⟨(R u71 Z1175 71),Z2377,Z3375,(R u71 Z1175 71)⟩,⟨Z1513,Z2658,Z3733,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1568,(R u101 Z2729 101),Z3789⟩,⟨(R Z621 u5 5),(R u101 Z1901 101),Z2906,Z3964⟩,⟨Z924,(R u107 Z2251 107),(R Z3206 u122 122),Z4096⟩,⟨(R u121 Z1270 121),(R u57 Z2497 57),Z3456,(R u121 Z1270 121)⟩⟩,⟨⟨Z161,(R u37 (R u1 Z1677 1) 37),Z2767,Z3859⟩,⟨(R u7 Z714 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121),(R Z3992 u84 84)⟩,⟨(R Z1049 u5 5),(R u101 Z2311 101),(R Z3259 u123 123),Z4136⟩,⟨(R u28 Z1406 28),Z2570,Z3613,(R u28 Z1406 28)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1755,Z2796,Z3884⟩,⟨Z780,(R u121 Z2096 121),(R u57 Z3106 57),Z4018⟩,⟨Z1129,Z2356,Z3322,Z4167⟩,⟨Z1495,(R Z2644 u123 123),Z3663,Z1495⟩⟩,⟨⟨Z456,Z1839,Z2834,(R (R Z3945 u76 76) u96 96)⟩,⟨Z864,(R Z2166 u122 122),(R u121 Z3150 121),(R Z4066 u96 96)⟩,⟨Z1193,Z2386,Z3386,Z1193⟩,⟨Z1520,Z2662,Z3756,Z1520⟩⟩⟩,⟨⟨⟨Z61,(R u91 Z1592 91),(R u101 Z2745 101),Z3823⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R u37 Z1907 37),(R u57 Z2920 57),Z3973⟩,⟨(R u91 Z958 91),Z2260,Z3211,Z4105⟩,⟨Z1288,(R u121 Z2519 121),Z3495,Z1288⟩⟩,⟨⟨Z261,(R u101 (R u65 Z1703 65) 101),Z2772,Z3868⟩,⟨Z758,Z2022,(R u57 Z3000 57),(R Z3996 u84 84)⟩,⟨(R Z1072 u69 69),Z2329,Z3292,Z4149⟩,⟨(R u28 Z1410 28),(R Z2588 u122 122),Z3617,(R u28 Z1410 28)⟩⟩,⟨⟨(R u7 Z343 7),Z1761,Z2800,Z3897⟩,⟨(R u1 Z817 1),(R Z2140 u58 58),(R u57 Z3116 57),Z4028⟩,⟨(R u7 Z1149 7),Z2366,Z3328,(R u7 Z1149 7)⟩,⟨Z1501,Z2649,Z3689,Z1501⟩⟩,⟨⟨Z484,Z1866,Z2857,(R Z3949 u76 76)⟩,⟨Z880,(R u107 Z2198 107),(R (R Z3180 u58 58) u64 64),(R Z4070 u96 96)⟩,⟨Z1199,(R u107 Z2414 107),Z3403,Z1199⟩,⟨Z1534,Z2675,Z3760,Z1534⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u28 Z1611 28),Z2754,Z3828⟩,⟨Z661,(R u101 Z1937 101),(R u57 Z2924 57),(R Z3983 u84 84)⟩,⟨Z977,Z2276,(R Z3232 u64 64),Z4118⟩,⟨Z1331,(R u121 Z2532 121),Z3515,Z1331⟩⟩,⟨⟨(R Z270 u5 5),Z1726,Z2784,Z3876⟩,⟨Z769,Z2029,(R (R Z3073 u58 58) u64 64),(R Z4002 u96 96)⟩,⟨Z1095,Z2340,Z3301,Z4155⟩,⟨(R u28 Z1414 28),(R Z2593 u122 122),Z3632,(R u28 Z1414 28)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1791 u43 43),Z2808,Z3925⟩,⟨(R u65 Z840 65),Z2144,(R u121 Z3132 121),Z4032⟩,⟨(R u71 Z1167 71),Z2372,Z3339,(R u71 Z1167 71)⟩,⟨Z1507,Z2654,Z3710,Z1507⟩⟩,⟨⟨(R (R Z490 u73 73) u76 76),(R u37 Z1879 37),Z2875,(R Z3954 u76 76)⟩,⟨Z899,(R u107 (R u75 Z2214 75) 107),Z3186,(R Z4075 u96 96)⟩,⟨Z1212,(R Z2458 u64 64),Z3433,Z1212⟩,⟨(R Z1548 u96 96),Z2687,Z3775,(R Z1548 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z1557,(R u37 Z2712 37),Z3783⟩,⟨Z605,(R u101 Z1892 101),(R Z2884 u64 64),(R Z3959 u76 76)⟩,⟨(R Z913 u84 84),Z2238,Z3200,Z4091⟩,⟨(R u57 Z1254 57),Z2488,Z3449,(R u57 Z1254 57)⟩⟩,⟨⟨Z158,(R Z1630 u64 64),Z2764,Z3833⟩,⟨Z704,(R u37 (R u7 Z1971 7) 37),(R (R u57 Z2929 57) u58 58),(R Z3988 u84 84)⟩,⟨Z1030,Z2299,Z3247,Z4130⟩,⟨(R (R Z1340 u92 92) u122 122),(R Z2565 u58 58),Z3589,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u7 Z315 7),Z1752,Z2793,Z3881⟩,⟨Z776,(R u57 Z2070 57),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4013⟩,⟨Z1125,Z2346,Z3317,Z4164⟩,⟨Z1472,Z2623,Z3654,Z1472⟩⟩,⟨⟨Z447,Z1830,Z2824,(R Z3941 u76 76)⟩,⟨(R u65 Z853 65),Z2158,(R u121 Z3143 121),Z4061⟩,⟨Z1182,Z2379,Z3382,Z1182⟩,⟨Z1514,Z2659,Z3739,Z1514⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1569,(R u101 Z2732 101),Z3806⟩,⟨(R Z625 u5 5),(R u101 (R Z1904 u69 69) 101),Z2908,(R Z3965 u96 96)⟩,⟨(R Z938 u27 27),(R u107 Z2252 107),(R Z3207 u122 122),Z4098⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u57 Z2499 57),Z3458,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨Z163,(R u37 (R u1 Z1678 1) 37),Z2768,Z3860⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z2942 121),(R Z3993 u84 84)⟩,⟨Z1051,(R u101 Z2316 101),(R Z3260 u123 123),Z4137⟩,⟨(R u28 Z1407 28),Z2579,Z3614,(R u28 Z1407 28)⟩⟩,⟨⟨Z334,Z1757,Z2797,Z3885⟩,⟨(R (R (R Z807 u76 76) u79 79) u96 96),Z2117,(R u57 Z3110 57),(R Z4019 u96 96)⟩,⟨(R u7 Z1139 7),Z2361,Z3324,(R u7 Z1139 7)⟩,⟨Z1498,(R Z2646 u123 123),Z3665,Z1498⟩⟩,⟨⟨Z458,Z1842,Z2837,(R Z3946 u76 76)⟩,⟨Z868,(R Z2167 u122 122),Z3155,(R Z4067 u96 96)⟩,⟨Z1194,Z2392,Z3388,Z1194⟩,⟨Z1531,Z2663,Z3757,Z1531⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u91 Z1597 91),(R u101 Z2746 101),Z3825⟩,⟨Z652,(R u37 Z1909 37),(R u57 Z2921 57),Z3976⟩,⟨(R u91 Z961 91),Z2261,Z3229,Z4108⟩,⟨Z1319,(R u121 Z2523 121),Z3505,Z1319⟩⟩,⟨⟨Z264,(R u101 (R u65 Z1704 65) 101),Z2773,Z3873⟩,⟨Z759,Z2023,(R u57 Z3001 57),(R Z3997 u84 84)⟩,⟨Z1076,Z2330,Z3295,Z4150⟩,⟨(R u28 Z1411 28),(R Z2589 u122 122),Z3618,(R u28 Z1411 28)⟩⟩,⟨⟨(R u7 Z344 7),Z1763,Z2802,(R Z3899 u84 84)⟩,⟨(R u1 Z825 1),(R Z2141 u58 58),(R u57 Z3117 57),Z4029⟩,⟨(R u71 Z1161 71),Z2367,Z3331,(R u71 Z1161 71)⟩,⟨Z1502,Z2650,Z3692,Z1502⟩⟩,⟨⟨Z485,Z1867,Z2858,(R Z3950 u76 76)⟩,⟨Z885,(R u107 (R u75 Z2200 75) 107),(R (R Z3181 u58 58) u64 64),(R Z4072 u96 96)⟩,⟨Z1200,(R u107 Z2420 107),Z3408,Z1200⟩,⟨Z1543,Z2678,Z3762,Z1543⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u28 Z1612 28),Z2755,Z3829⟩,⟨Z675,(R u101 Z1938 101),(R u57 Z2925 57),(R (R Z3984 u84 84) u96 96)⟩,⟨(R u28 Z981 28),(R u37 Z2278 37),(R Z3233 u64 64),Z4120⟩,⟨(R (R Z1336 u92 92) u122 122),Z2537,Z3519,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z287,Z1729,Z2786,Z3877⟩,⟨Z770,Z2030,Z3095,Z4003⟩,⟨Z1098,Z2341,Z3302,Z4157⟩,⟨(R u28 (R Z1418 u27 27) 28),Z2594,Z3644,(R u28 (R Z1418 u27 27) 28)⟩⟩,⟨⟨(R u1 Z392 1),(R u107 Z1799 107),Z2811,Z3933⟩,⟨(R u65 Z843 65),Z2148,(R u121 Z3136 121),Z4033⟩,⟨(R u71 Z1169 71),Z2373,Z3351,(R u71 Z1169 71)⟩,⟨Z1508,Z2655,Z3712,Z1508⟩⟩,⟨⟨(R u28 Z560 28),(R u37 Z1880 37),Z2878,(R Z3955 u76 76)⟩,⟨Z907,(R (R u107 Z2217 107) u123 123),Z3187,(R Z4076 u96 96)⟩,⟨Z1224,(R Z2460 u64 64),Z3434,Z1224⟩,⟨(R Z1550 u96 96),Z2690,Z3776,(R Z1550 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462187 ok2462187)
