import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2464210 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3178833) (lf 141839281831940) (lf 141839281831940)) (lf 62125695688745) (lf 999917878962077846) (lf 68726792429645)) (node (node (lf 14228324498) (lf 3408249) (lf 14228324498) (lf 14228324498)) (lf 11585104751532957843482) (lf 51133398294557) (lf 1085498367919390896)) (node (node (lf 14966595743) (lf 1638472) (lf 14966595743) (lf 14966595743)) (lf 117111747322053) (lf 123710025212065) (lf 8523849851)) (node (node (lf 10847144907794660253730) (lf 136354877866086) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 8707854109071898083468) (lf 62129454243881) (lf 3211535))) (node (node (node (lf 110512261243017) (lf 3359067) (lf 110512261243017) (lf 110512261243017)) (lf 132503030849705) (lf 66526426865737) (lf 8855504637150434525356)) (node (node (lf 819742003801809042) (lf 3383707) (lf 819742003801809042) (lf 819742003801809042)) (lf 69823350956091) (lf 139103053766869) (lf 811059)) (node (node (lf 53330676293661) (lf 109963645616186) (lf 53330676293661) (lf 53330676293661)) (lf 1646665) (lf 6778806307) (lf 16846250171)) (node (lf 11342766217) (lf 123709085524113) (lf 128108608659657) (lf 3424547))) (node (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (lf 3959840787) (lf 136903762043033) (lf 140203907735783)) (node (node (lf 32437673631771) (lf 125354526933016) (lf 32437673631771) (lf 32437673631771)) (lf 106115691372703) (lf 69825498701915) (lf 8121131109)) (node (node (lf 123708011454621) (lf 117661166649416) (lf 123708011454621) (lf 123708011454621)) (lf 114912455598217) (lf 13134604257418382426180) (lf 69827243663455)) (node (lf 1053937981860438178) (lf 14698602707) (lf 132506789159081) (lf 3408183))) (node (node (node (lf 1812127763) (lf 3285391) (lf 1812127763) (lf 1812127763)) (lf 104465887019158) (lf 1794139) (lf 111225344864161882050265136)) (node (node (lf 1286285) (lf 125355600674856) (lf 1286285) (lf 1286285)) (lf 4362592289) (lf 122610245099679) (lf 8523800679)) (node (node (lf 15235080355) (lf 123159664394326) (lf 15235080355) (lf 15235080355)) (lf 6241787981) (lf 131407277777063) (lf 3195139)) (node (lf 7449600047) (lf 14832804037) (lf 16846282987) (lf 3227975)))) (node (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (lf 62126769446957) (lf 48934106603593) (lf 132507057873125)) (node (node (lf 47830836387863) (lf 3506553) (lf 47830836387863) (lf 47830836387863)) (lf 12953542829) (lf 53332555767837) (lf 1007733)) (node (node (lf 12819095703) (lf 1867876) (lf 12819095703) (lf 12819095703)) (lf 116561924391109) (lf 123709890961569) (lf 8523833451)) (node (node (lf 127005338443943) (lf 139654083887216) (lf 127005338443943) (lf 127005338443943)) (lf 62128917192781) (lf 66528037642341) (lf 3326223))) (node (node (node (lf 1155085) (lf 3318163) (lf 1155085) (lf 1155085)) (lf 132503030833321) (lf 53332287234073) (lf 69826572574827)) (node (node (lf 2214797335) (lf 3506559) (lf 2214797335) (lf 2214797335)) (lf 34638576148511) (lf 139103322218701) (lf 2007267)) (node (node (lf 87046201075363972919787536) (lf 125356808634426) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 48933703852101) (lf 15504023779) (lf 1711436586065756268)) (node (lf 11879653513) (lf 1080978823225868432) (lf 132506789404841) (lf 3326247))) (node (node (node (lf 5435957261) (lf 3539301) (lf 5435957261) (lf 5435957261)) (lf 12550824099) (lf 136903762026697) (lf 140203773485231)) (node (node (lf 50031738707987) (lf 139648178307096) (lf 50031738707987) (lf 50031738707987)) (lf 105015911309487) (lf 69825364451415) (lf 7852564565)) (node (node (lf 123708011454609) (lf 131954818023496) (lf 123708011454609) (lf 123708011454609)) (lf 7969930299079227113608) (lf 15906676933) (lf 14093884496544902398014)) (node (lf 11068532859376786292748) (lf 1744981) (lf 9150634525732254580904) (lf 3440955))) (node (node (node (lf 1237139) (lf 3408241) (lf 1237139) (lf 1237139)) (lf 4362526745) (lf 14967087323) (lf 132507192107241)) (node (node (lf 1302559) (lf 138549740404776) (lf 1302559) (lf 1302559)) (lf 12953575585) (lf 1144037465621446814) (lf 7986798647)) (node (node (lf 15369347235) (lf 136353804124246) (lf 15369347235) (lf 15369347235)) (lf 5167947789) (lf 1071984270166999238) (lf 3326211)) (node (lf 16040468655) (lf 52232775721031) (lf 62129722712165) (lf 3408201)))) (node (node (node (node (lf 40134925950981) (lf 3490133) (lf 40134925950981) (lf 40134925950981)) (lf 62125695639569) (lf 66526963769431) (lf 130307900350637)) (node (node (lf 100615582834835) (lf 3375485) (lf 100615582834835) (lf 100615582834835)) (lf 16980074653) (lf 68725718556749) (lf 1007735)) (node (node (lf 1318945) (lf 2064508) (lf 1318945) (lf 1318945)) (lf 56630687899719) (lf 8302034753247350751392) (lf 8255135803)) (node (lf 127005875364007) (lf 62128917192721) (lf 66527500738601) (lf 3326231))) (node (node (node (lf 9887797112474236461060) (lf 3440993) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 106114751733905) (lf 119311441764553) (lf 69826438324327)) (node (node (lf 10805780631) (lf 1245208) (lf 10805780631) (lf 10805780631)) (lf 69823216672815) (lf 139103053717661) (lf 2056403)) (node (node (lf 106113677910169) (lf 117660629778496) (lf 106113677910169) (lf 106113677910169)) (lf 99135754527527676485877768) (lf 15504007331) (lf 1711436585663037532)) (node (lf 32438747504683) (lf 6107603027) (lf 136905372803301) (lf 3195179))) (node (node (node (lf 82209907429036952849055752) (lf 3457383) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3691405335) (lf 123709622395033) (lf 1144045712696983726)) (node (node (lf 981886983818403986) (lf 125354795368476) (lf 981886983818403986) (lf 981886983818403986)) (lf 140200551866527) (lf 12913288357932669026334) (lf 16980549861)) (node (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (lf 8560262142083443753096) (lf 57731273482311) (lf 140204578824415)) (node (lf 15906218125) (lf 12544308436063486623812) (lf 7449976939) (lf 3375425))) (node (node (node (lf 10403111059) (lf 3506545) (lf 10403111059) (lf 10403111059)) (lf 8120623129) (lf 14967070931) (lf 132507192074417)) (node (node (lf 6375612447) (lf 116559775957036) (lf 6375612447) (lf 6375612447)) (lf 46734412161093) (lf 53332690018385) (lf 136905641238745)) (node (node (lf 15302230184) (lf 126458870415456) (lf 15302230184) (lf 15302230184)) (lf 14027432133) (lf 1071983720075411622) (lf 3449251)) (node (lf 12819226791) (lf 103367511432038939215052822) (lf 59930565189677) (lf 3162443)))) (node (node (node (node (lf 9740205152083120300036) (lf 3424599) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 97318524526761) (lf 66526426882073) (lf 139104396091597)) (node (node (lf 118209782161559) (lf 3473789) (lf 118209782161559) (lf 118209782161559)) (lf 16979959965) (lf 105181121531399715726917660) (lf 1007715)) (node (node (lf 18143888220177) (lf 117659958689846) (lf 18143888220177) (lf 18143888220177)) (lf 127008023060679) (lf 1013430876934635680) (lf 16980598971)) (node (lf 1384489) (lf 132505178579145) (lf 62129453998121) (lf 3522845))) (node (node (node (lf 385041) (lf 3539297) (lf 385041) (lf 385041)) (lf 8855234388183685070992) (lf 136904298930391) (lf 13503584176538450182190)) (node (node (lf 119307280507017) (lf 109961363914776) (lf 119307280507017) (lf 119307280507017)) (lf 106115691405487) (lf 9298154428528259072156) (lf 1728691)) (node (node (lf 106113677893785) (lf 131954281152576) (lf 106113677893785) (lf 106113677893785)) (lf 119310502125705) (lf 107598678076773038304280644) (lf 16980549853)) (node (lf 58827831861283) (lf 12470404365078758055954) (lf 136904835899561) (lf 3440943))) (node (node (node (lf 11879587985) (lf 3441003) (lf 11879587985) (lf 11879587985)) (lf 93696104730988573316399126) (lf 8265118743802991411352) (lf 62129856716849)) (node (node (lf 1279072873855819802) (lf 109962437656616) (lf 1279072873855819802) (lf 1279072873855819802)) (lf 9371810785588751483038) (lf 140202833862871) (lf 8523817079)) (node (node (lf 1466531) (lf 131955623329876) (lf 1466531) (lf 1466531)) (lf 1925339) (lf 108203214755541699262988326) (lf 140204511707326)) (node (lf 4228259887) (lf 121510330785989) (lf 16040960235) (lf 3522881))) (node (node (node (lf 14295441555) (lf 3473779) (lf 14295441555) (lf 14295441555)) (lf 8120508441) (lf 53332555817045) (lf 132507057660081)) (node (node (lf 6375596055) (lf 139649520484396) (lf 6375596055) (lf 6375596055)) (lf 55530236715013) (lf 12986944728738332016672) (lf 136905574121688)) (node (node (lf 56628540153895) (lf 136354743648356) (lf 56628540153895) (lf 56628540153895)) (lf 15906480325) (lf 57731273498697) (lf 3383707)) (node (lf 1450033) (lf 119311441649815) (lf 62129722662957) (lf 3293515))))) (node (node (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (lf 62126769446959) (lf 999917328870719638) (lf 68726792429613)) (node (node (lf 14228357266) (lf 3424633) (lf 14228357266) (lf 14228357266)) (lf 11585104749883086422042) (lf 68725718605853) (lf 1085498367650955440)) (node (node (lf 10671579287) (lf 1736788) (lf 10671579287) (lf 10671579287)) (lf 125907840344261) (lf 123710025179297) (lf 8389615723)) (node (node (lf 100616656707747) (lf 138553901154406) (lf 100616656707747) (lf 100616656707747)) (lf 1712209) (lf 66527500755017) (lf 3244303))) (node (node (node (lf 92369178460297) (lf 3277149) (lf 92369178460297) (lf 92369178460297)) (lf 132504104607919) (lf 48933972287513) (lf 9298226494919463764140)) (node (node (lf 963857191877664914) (lf 3408255) (lf 963857191877664914) (lf 963857191877664914)) (lf 69823350956087) (lf 123709890928845) (lf 679987)) (node (node (lf 53328528744465) (lf 116560715481146) (lf 53328528744465) (lf 53328528744465)) (lf 44535120453701) (lf 7181492323) (lf 16846119099)) (node (lf 15637749927) (lf 132505178546321) (lf 128108608659625) (lf 3522851))) (node (node (node (lf 1433759) (lf 3424613) (lf 1433759) (lf 1433759)) (lf 12550856883) (lf 123709622493385) (lf 132507192058031)) (node (node (lf 32437539397651) (lf 126454038577176) (lf 32437539397651) (lf 32437539397651)) (lf 140200686117047) (lf 69825498701911) (lf 8121131093)) (node (node (lf 106113677861009) (lf 123158724870216) (lf 106113677861009) (lf 106113677861009)) (lf 119310502109321) (lf 13134604257418583777348) (lf 69826438225983)) (node (lf 1053944578930204834) (lf 14430134419) (lf 136904835670185) (lf 3424567))) (node (node (node (lf 3422740499) (lf 3309935) (lf 3422740499) (lf 3422740499)) (lf 100617260679318) (lf 6376104027) (lf 13577312605488510795824)) (node (node (lf 14832345229) (lf 126455112319016) (lf 14832345229) (lf 14832345229)) (lf 4362477601) (lf 140202699579551) (lf 8523800663)) (node (node (lf 12013887651) (lf 125358687682646) (lf 12013887651) (lf 12013887651)) (lf 7315529805) (lf 128108608413863) (lf 3227907)) (node (lf 91277957943850287122169894) (lf 9003002018649834406084) (lf 16040943787) (lf 3293511)))) (node (node (node (node (lf 1170973287317045253) (lf 3391829) (lf 1170973287317045253) (lf 1170973287317045253)) (lf 62125695672337) (lf 66526426882133) (lf 139104396091627)) (node (node (lf 47832447000599) (lf 3539321) (lf 47832447000599) (lf 47832447000599)) (lf 12953542813) (lf 68725987057741) (lf 958563)) (node (node (lf 14966579351) (lf 1884262) (lf 14966579351) (lf 14966579351)) (lf 125358017413317) (lf 123709890896033) (lf 8523833435)) (node (node (lf 127005875314855) (lf 139654620758136) (lf 127005875314855) (lf 127005875314855)) (lf 62128917192777) (lf 62129454227529) (lf 3490065))) (node (node (node (lf 24740957921293) (lf 3342687) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766673) (lf 66526963769369) (lf 69826572574823)) (node (node (lf 1677910025) (lf 3539327) (lf 1677910025) (lf 1677910025)) (lf 69823216705591) (lf 123709890863261) (lf 2007251)) (node (node (lf 88521357631641) (lf 131953878499386) (lf 88521357631641) (lf 88521357631641)) (lf 57729796874309) (lf 15772459235) (lf 1711436586065756252)) (node (lf 15637815465) (lf 1080987069898653840) (lf 136904835915977) (lf 3375401))) (node (node (node (lf 5435957257) (lf 3359079) (lf 5435957257) (lf 5435957257)) (lf 12550824083) (lf 119311307448473) (lf 140203773452463)) (node (node (lf 10404368998033204142098) (lf 92369446043676) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 105015911309471) (lf 69825364451359) (lf 16980582645)) (node (node (lf 7084274890716363292816) (lf 136352864600136) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 8560226109437932765320) (lf 16443547845) (lf 14093884496544365527102)) (node (lf 1351139265060642828) (lf 102762974726248130400632900) (lf 9150666052579047833768) (lf 3506491))) (node (node (node (lf 1269907) (lf 3441009) (lf 1269907) (lf 1269907)) (lf 8120705079) (lf 14832853203) (lf 132507192107217)) (node (node (lf 2214846491) (lf 1409068) (lf 2214846491) (lf 2214846491)) (lf 12953460897) (lf 1144036915530088606) (lf 7986667575)) (node (node (lf 15369347241) (lf 138552827412566) (lf 15369347241) (lf 15369347241)) (lf 7315628109) (lf 1071984270166999206) (lf 3350935)) (node (lf 11745452199) (lf 103367511432038939215151174) (lf 68727060930667) (lf 3424585)))) (node (node (node (node (lf 40133852274697) (lf 3539285) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446929) (lf 53332287348761) (lf 139104396091621)) (node (node (lf 118207768879251) (lf 3391869) (lf 118207768879251) (lf 118207768879251)) (lf 12953428125) (lf 51132995575837) (lf 974947)) (node (node (lf 35736342749213) (lf 2080894) (lf 35736342749213) (lf 35736342749213)) (lf 179226167279687) (lf 1013431976714764448) (lf 17114833147)) (node (lf 819750800968704162) (lf 12396644407632368042000) (lf 57731139051561) (lf 3490073))) (node (node (node (lf 94568470151309) (lf 3473761) (lf 94568470151309) (lf 94568470151309)) (lf 132504104607913) (lf 136903762043093) (lf 69826438291503)) (node (node (lf 10268893321) (lf 100065759117336) (lf 10268893321) (lf 10268893321)) (lf 69823216672799) (lf 8265136760400524181660) (lf 2056371)) (node (node (lf 123705863954585) (lf 123158187999296) (lf 123705863954585) (lf 123705863954585)) (lf 99135754527527676485861384) (lf 15772442787) (lf 16980599021)) (node (lf 32438613270563) (lf 5704933395) (lf 132506789388489) (lf 3309867))) (node (node (node (lf 10805715081) (lf 3506535) (lf 10805715081) (lf 10805715081)) (lf 4228309031) (lf 136904298930329) (lf 1974385)) (node (node (lf 1286173) (lf 1376296) (lf 1286173) (lf 1286173)) (lf 140200551833775) (lf 123710025195735) (lf 16980549845)) (node (node (lf 10699552943005631823907) (lf 123159530176596) (lf 10699552943005631823907) (lf 10699552943005631823907)) (lf 181426532859980) (lf 61029942616103) (lf 140204578693311)) (node (lf 1433647) (lf 12544308438262509879364) (lf 7449960547) (lf 3408193))) (node (node (node (lf 12013723795) (lf 3539313) (lf 12013723795) (lf 12013723795)) (lf 4362412057) (lf 16846151899) (lf 132507191877809)) (node (node (lf 2080595991) (lf 117659287601196) (lf 2080595991) (lf 2080595991)) (lf 55530505183301) (lf 53332689952801) (lf 136905574121688)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (lf 14832771277) (lf 1908841) (lf 3514795)) (node (lf 16040452263) (lf 119311441748119) (lf 68726792478765) (lf 3195211)))) (node (node (node (node (lf 92919001391241) (lf 3473751) (lf 92919001391241) (lf 92919001391241)) (lf 106114751783085) (lf 53332287332425) (lf 132507057627309)) (node (node (lf 100615985488019) (lf 3506557) (lf 100615985488019) (lf 100615985488019)) (lf 105565599924380) (lf 123709890978005) (lf 1007699)) (node (node (lf 53328528777241) (lf 123157516910646) (lf 53328528777241) (lf 53328528777241)) (lf 14362935495) (lf 1859683) (lf 17114816747)) (node (lf 3288670247) (lf 132506252353741) (lf 66527500509225) (lf 3211553))) (node (node (node (lf 385055) (lf 3195235) (lf 385055) (lf 385055)) (lf 1466419) (lf 123709622509721) (lf 132507192090855)) (node (node (lf 10805780617) (lf 116558433779736) (lf 10805780617) (lf 10805780617)) (lf 106115691405471) (lf 9298167940976408625308) (lf 1126034062429536434)) (node (node (lf 123705863938201) (lf 136352327729216) (lf 123705863938201) (lf 123705863938201)) (lf 128106595147913) (lf 13134604257418583777378) (lf 16980484317)) (node (lf 10994736874783114616866) (lf 14430150867) (lf 128108474212521) (lf 3522863))) (node (node (node (lf 14027071633) (lf 3457387) (lf 14027071633) (lf 14027071633)) (lf 105015642742935) (lf 9150593986187843240088) (lf 62129722499121)) (node (node (lf 1279072873855819788) (lf 116559507521576) (lf 1279072873855819788) (lf 1279072873855819788)) (lf 9371806279240076607646) (lf 123710025162911) (lf 8121147495)) (node (node (lf 1859747) (lf 136353669906516) (lf 1859747) (lf 1859747)) (lf 15705260236) (lf 108203214782563847118569510) (lf 140204511576254)) (node (lf 7449485359) (lf 14832804051) (lf 16846266603) (lf 3547567))) (node (node (node (lf 14295474323) (lf 3506547) (lf 14295474323) (lf 14295474323)) (lf 1531963) (lf 68725987057755) (lf 1085498367919587536)) (node (node (lf 6375858207) (lf 1490998) (lf 6375858207) (lf 6375858207)) (lf 55531042086981) (lf 12986944727638820388896) (lf 16712007896)) (node (node (lf 56628540137507) (lf 138553766936676) (lf 56628540137507) (lf 56628540137507)) (lf 13758931085) (lf 57731273498665) (lf 3178761)) (node (lf 26941189365801) (lf 999917878962176198) (lf 68727060930637) (lf 3342667))))) (node (node (node (node (node (lf 1327250) (lf 3195219) (lf 1327250) (lf 1327250)) (lf 26941055115281) (lf 1777753) (lf 59930162339885)) (node (node (lf 14228357272) (lf 3449251) (lf 14228357272) (lf 14228357272)) (lf 12819325099) (lf 53332555767885) (lf 1085497268139327664)) (node (node (lf 12819095707) (lf 1753174) (lf 12819095707) (lf 12819095707)) (lf 125908377215173) (lf 123710025113761) (lf 8389615707)) (node (node (lf 127004935774371) (lf 139653412798566) (lf 127004935774371) (lf 127004935774371)) (lf 53331750395977) (lf 66527500754985) (lf 3260687))) (node (node (node (lf 109961364504713) (lf 3211615) (lf 109961364504713) (lf 109961364504713)) (lf 106114751766697) (lf 66526426865689) (lf 1957999)) (node (node (lf 963870386419851410) (lf 3441023) (lf 963870386419851410) (lf 963870386419851410)) (lf 69823350956079) (lf 139103322218709) (lf 111830139851395718072385586)) (node (node (lf 53330676293657) (lf 117660227125306) (lf 53330676293657) (lf 53330676293657)) (lf 48933703852103) (lf 6913024035) (lf 2072701)) (node (lf 128104984289447) (lf 132506252353681) (lf 136905372803303) (lf 3211559))) (node (node (node (lf 11678236816) (lf 3457381) (lf 11678236816) (lf 11678236816)) (lf 12282388643) (lf 136904298930389) (lf 140203907735727)) (node (node (lf 50029725442067) (lf 136349643374616) (lf 50029725442067) (lf 50029725442067)) (lf 140200686117039) (lf 53332690001951) (lf 8389566565)) (node (node (lf 123705863905425) (lf 125357748158536) (lf 123705863905425) (lf 123705863905425)) (lf 128107668971721) (lf 15369789637) (lf 14093884496544902529118)) (node (lf 1417261) (lf 14698569875) (lf 9150666052579048063176) (lf 3522871))) (node (node (node (lf 5570256915) (lf 3342703) (lf 5570256915) (lf 5570256915)) (lf 104465886920854) (lf 6376087579) (lf 13577312605488242360368)) (node (node (lf 1810589) (lf 131952670539816) (lf 1810589) (lf 1810589)) (lf 1441187619047604256) (lf 1008928926708973726) (lf 8523800631)) (node (node (lf 11611218083) (lf 126458199326806) (lf 11611218083) (lf 11611218083)) (lf 6241755205) (lf 131407143526599) (lf 3252619)) (node (lf 11879702695) (lf 1761367) (lf 9224444023324234498218) (lf 3342663)))) (node (node (node (node (lf 1122313) (lf 3424597) (lf 1122313) (lf 1122313)) (lf 35737416572945) (lf 48934106603545) (lf 132507057873069)) (node (node (lf 47832446984211) (lf 3187075) (lf 47832446984211) (lf 47832446984211)) (lf 16980123835) (lf 53332555702301) (lf 958547)) (node (node (lf 14966841503) (lf 1966192) (lf 14966841503) (lf 14966841503)) (lf 125358554316997) (lf 123709622460577) (lf 8523833403)) (node (lf 100617059360931) (lf 53331750363153) (lf 62129454227497) (lf 3522835))) (node (node (node (lf 24740957888517) (lf 3375457) (lf 24740957888517) (lf 24740957888517)) (lf 132504104607917) (lf 66526426767385) (lf 62129856897071)) (node (node (lf 2214797321) (lf 92369177608216) (lf 2214797321) (lf 2214797321)) (lf 69823216705583) (lf 139103053717709) (lf 2007219)) (node (node (lf 106113677910173) (lf 109964048269376) (lf 106113677910173) (lf 106113677910173)) (lf 99135754527527676485877828) (lf 15369789603) (lf 1711436586065690716)) (node (lf 1044931881915957384) (lf 1728595) (lf 136904835915945) (lf 3408169))) (node (node (node (lf 5436088337) (lf 3408231) (lf 5436088337) (lf 5436088337)) (lf 1499191) (lf 136903762026649) (lf 1080995317913796782)) (node (node (lf 120409073868947) (lf 1277980) (lf 120409073868947) (lf 120409073868947)) (lf 140200551866551) (lf 69825364418591) (lf 16712114405)) (node (node (lf 8264866511433774596240) (lf 138551887888456) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8560262138234951729288) (lf 9003074085041039229124) (lf 14093884494345342271550)) (node (lf 1417357) (lf 12544200349672429731908) (lf 9150666052578913616040) (lf 3277119))) (node (node (node (lf 1466515) (lf 3457393) (lf 1466515) (lf 1466515)) (lf 3691323417) (lf 16846135515) (lf 132507192107185)) (node (node (lf 2214846487) (lf 102266124582956) (lf 2214846487) (lf 2214846487)) (lf 106115624206496) (lf 1843297) (lf 2039929)) (node (node (lf 11544101026) (lf 139652339056726) (lf 11544101026) (lf 11544101026)) (lf 7315496973) (lf 1044962122311188646) (lf 3391749)) (node (lf 12819226795) (lf 103367511432038939215151126) (lf 62129722712109) (lf 3457353)))) (node (node (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (lf 91880723694654925561987088) (lf 66526426882121) (lf 132507057823949)) (node (node (lf 100615985504407) (lf 3416479) (lf 100615985504407) (lf 100615985504407)) (lf 16980123821) (lf 68725718556701) (lf 974931)) (node (node (lf 53328528793629) (lf 109963377180726) (lf 53328528793629) (lf 53328528793629)) (lf 179227241021511) (lf 1013431976714698912) (lf 16980599019)) (node (lf 1035923583082487970) (lf 12396716465226405969936) (lf 66528037642313) (lf 3522841))) (node (node (node (lf 112161730035853) (lf 3490145) (lf 112161730035853) (lf 112161730035853)) (lf 132503030800529) (lf 119311441764505) (lf 13503521126143666995246)) (node (node (lf 14563877015) (lf 102264782405656) (lf 14563877015) (lf 14563877015)) (lf 96111964126363120197550110) (lf 9298167940976811344028) (lf 1859795)) (node (node (lf 123708011454623) (lf 125357211287616) (lf 123708011454623) (lf 123708011454623)) (lf 114912455614661) (lf 1053968771944571042) (lf 16980599005)) (node (lf 58826892337187) (lf 6107619411) (lf 132506789388457) (lf 3457325))) (node (node (node (lf 11879456905) (lf 3539303) (lf 11879456905) (lf 11879456905)) (lf 4228309015) (lf 136903761928345) (lf 62129856946257)) (node (node (lf 51129505521691) (lf 100066832859176) (lf 51129505521691) (lf 51129505521691)) (lf 140200551833759) (lf 140202833862875) (lf 16443547861)) (node (node (lf 1368227) (lf 125358553464916) (lf 1368227) (lf 1368227)) (lf 1794253) (lf 108203214782563847118798918) (lf 140203773386943)) (node (lf 3288719403) (lf 12544308438262711230532) (lf 7449960491) (lf 3440961))) (node (node (node (lf 12013756563) (lf 3359091) (lf 12013756563) (lf 12013756563)) (lf 8120705065) (lf 9224371956933029675162) (lf 132507057856721)) (node (node (lf 6375596059) (lf 131952938975276) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 12986944728738600517712) (lf 16712106216)) (node (node (lf 56627600613411) (lf 126459138850916) (lf 56627600613411) (lf 56627600613411)) (lf 15906513101) (lf 62129454243941) (lf 3522821)) (node (lf 16040583343) (lf 122610110881991) (lf 68727060930661) (lf 3244363)))) (node (node (node (node (lf 110511187435657) (lf 3490135) (lf 110511187435657) (lf 110511187435657)) (lf 132503030849709) (lf 66526963769429) (lf 139104127590605)) (node (node (lf 118209782145171) (lf 3539325) (lf 118209782145171) (lf 118209782145171)) (lf 138550948757660) (lf 139103322218715) (lf 1007667)) (node (node (lf 35736342732817) (lf 125356540198966) (lf 35736342732817) (lf 35736342732817)) (lf 15436677319) (lf 6913040483) (lf 17114816731)) (node (lf 10920940892388331929608) (lf 132505178579089) (lf 132506789404901) (lf 3277089))) (node (node (node (lf 148437157003280) (lf 3228003) (lf 148437157003280) (lf 148437157003280)) (lf 3959873587) (lf 136903762043081) (lf 140203907735787)) (node (node (lf 972865490711134344) (lf 117657945423896) (lf 972865490711134344) (lf 972865490711134344)) (lf 140200686117051) (lf 1826911) (lf 2007157)) (node (node (lf 106113677893777) (lf 139650862661696) (lf 106113677893777) (lf 106113677893777)) (lf 119311039013061) (lf 13134568226422340206660) (lf 1139548161054703836)) (node (lf 10994736881380318601250) (lf 14698586323) (lf 136905372803273) (lf 3178801))) (node (node (node (lf 14027202705) (lf 3211631) (lf 14027202705) (lf 14027202705)) (lf 855784546461073558) (lf 9150562459341049888920) (lf 13577312605488510992464)) (node (node (lf 14832345243) (lf 117659019165736) (lf 14832345243) (lf 14832345243)) (lf 1581121) (lf 140202833862815) (lf 8121147479)) (node (node (lf 11476983971) (lf 138552693194836) (lf 11476983971) (lf 11476983971)) (lf 1679437) (lf 128108608643239) (lf 140203706269886)) (node (lf 7449468971) (lf 14832836821) (lf 15906726059) (lf 3227973))) (node (node (node (lf 14295474329) (lf 3252619) (lf 14295474329) (lf 14295474329)) (lf 11585104751532957909034) (lf 53332555816989) (lf 1085498367919587504)) (node (node (lf 10805829783) (lf 1523770) (lf 10805829783) (lf 10805829783)) (lf 55531042021381) (lf 123710025212121) (lf 136905574121688)) (node (node (lf 56628540203047) (lf 139653278580836) (lf 56628540203047) (lf 56628540203047)) (lf 15906611405) (lf 66528037642343) (lf 3178765)) (node (lf 35737416622125) (lf 999917878962176150) (lf 68727060930605) (lf 3440973))))) (node (node (node (node (node (lf 4630585349) (lf 3227987) (lf 4630585349) (lf 4630585349)) (lf 62125695672361) (lf 53332287348821) (lf 68726792233005)) (node (node (lf 1237015) (lf 3473785) (lf 1237015) (lf 1237015)) (lf 9224227823600260169882) (lf 68725987057749) (lf 974965)) (node (node (lf 14966579355) (lf 1835104) (lf 14966579355) (lf 14966579355)) (lf 125908377247941) (lf 123709890961617) (lf 8389615675)) (node (node (lf 100617059377319) (lf 136355548954736) (lf 100617059377319) (lf 100617059377319)) (lf 62127843418185) (lf 57731273269289) (lf 3293455))) (node (node (node (lf 109962438246537) (lf 3277151) (lf 109962438246537) (lf 109962438246537)) (lf 97318390276241) (lf 66526963769417) (lf 62129856929895)) (node (node (lf 1253401) (lf 3473791) (lf 1253401) (lf 1253401)) (lf 69823350956063) (lf 123709890928797) (lf 2056437)) (node (node (lf 87046200935750735069642768) (lf 123157785346106) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 57729796874311) (lf 13060772241828668530722) (lf 14020088513050675347548)) (node (lf 128104447402121) (lf 1008921229187940496) (lf 132506789404873) (lf 3309863))) (node (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 123709622493337) (lf 140203773485287)) (node (node (lf 50031738724379) (lf 138548666662936) (lf 50031738724379) (lf 50031738724379)) (lf 140200686117023) (lf 69825498701855) (lf 8389566549)) (node (node (lf 123708011454617) (lf 126457259802696) (lf 123708011454617) (lf 123708011454617)) (lf 8560262142083443769540) (lf 15906709733) (lf 14093884496544902529086)) (node (lf 59926672416811) (lf 981902380739747986) (lf 8855486620552901755048) (lf 3359035))) (node (node (node (lf 10109185075051814371347) (lf 3375473) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 4362526761) (lf 104576584825608357357961242) (lf 13577312604388730732592)) (node (node (lf 14832345229) (lf 136350717116456) (lf 14832345229) (lf 14832345229)) (lf 12953575601) (lf 1144037465621479582) (lf 7986798679)) (node (node (lf 15369314467) (lf 131955757547606) (lf 15369314467) (lf 15369314467)) (lf 7315497029) (lf 131407143297191) (lf 3285391)) (node (lf 12819243183) (lf 48934106587207) (lf 1941613) (lf 3375433)))) (node (node (node (node (lf 40133852209157) (lf 3473749) (lf 40133852209157) (lf 40133852209157)) (lf 62126769446953) (lf 53332287348809) (lf 139104127639781)) (node (node (lf 10256777044239291965458) (lf 3219847) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 12550774941) (lf 68725987057693) (lf 958515)) (node (node (lf 8191210140627843104918) (lf 2031736) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1630279) (lf 1013431976714764496) (lf 8255266875)) (node (lf 127005875298467) (lf 62127843385361) (lf 66527500738633) (lf 3277079))) (node (node (node (lf 42334217805837) (lf 3408225) (lf 42334217805837) (lf 42334217805837)) (lf 132503030833297) (lf 123709622509781) (lf 69826572574767)) (node (node (lf 10330573015638421454856) (lf 94568200896536) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 69823216705567) (lf 121510330736797) (lf 2056419)) (node (node (lf 123705863954589) (lf 116561118134336) (lf 123705863954589) (lf 123705863954589)) (lf 99135754527523827993837576) (lf 15772475619) (lf 14020088513050675347548)) (node (lf 1400875) (lf 5839167571) (lf 128108608430249) (lf 3522857))) (node (node (node (lf 5436219409) (lf 3424615) (lf 5436219409) (lf 5436219409)) (lf 3691405351) (lf 136904298930377) (lf 1144046262788374702)) (node (node (lf 981871590655615122) (lf 117658213859356) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200551866543) (lf 12913153249393756520478) (lf 16712114389)) (node (node (lf 8265006124671624773776) (lf 139651399532616) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 8560262142083443769480) (lf 1892455) (lf 115457101795695841518534718)) (node (lf 1941677) (lf 12544308438262711230546) (lf 1925227) (lf 3350935))) (node (node (node (lf 1728659) (lf 3482023) (lf 1728659) (lf 1728659)) (lf 8120623145) (lf 14832853147) (lf 132507192074449)) (node (node (lf 4228128799) (lf 105564659515436) (lf 4228128799) (lf 4228128799)) (lf 1613893) (lf 53332690051153) (lf 13872496543863466164312)) (node (node (lf 15302230178) (lf 125359358771296) (lf 15302230178) (lf 15302230178)) (lf 100344827939109294114897932) (lf 1071984270166769830) (lf 3416479)) (node (lf 16040452267) (lf 103367511405016791359471638) (lf 68726792478821) (lf 3490121)))) (node (node (node (node (lf 40134926082057) (lf 3408215) (lf 40134926082057) (lf 40134926082057)) (lf 91882494582086001678942224) (lf 48934106505241) (lf 132507057823917)) (node (node (lf 118208171548823) (lf 3441021) (lf 118208171548823) (lf 118208171548823)) (lf 16980123805) (lf 68725718491165) (lf 974899)) (node (node (lf 53328528793625) (lf 116560447045686) (lf 53328528793625) (lf 53328528793625)) (lf 179227241136199) (lf 1013431976446263456) (lf 16980599003)) (node (lf 1035927981531652258) (lf 12396716473473078755344) (lf 66528037642281) (lf 3195163))) (node (node (node (lf 253969) (lf 3514795) (lf 253969) (lf 253969)) (lf 132504104607889) (lf 123709622509769) (lf 13503584177088541573166)) (node (node (lf 119307817394327) (lf 105563317338136) (lf 119307817394327) (lf 119307817394327)) (lf 106115691405495) (lf 9298167940976811278492) (lf 1859763)) (node (node (lf 88521223381137) (lf 126456722931776) (lf 88521223381137) (lf 88521223381137)) (lf 114912455614601) (lf 1876069) (lf 16980549869)) (node (lf 58827831877675) (lf 5839151123) (lf 136904835899593) (lf 3522861))) (node (node (node (lf 14026940553) (lf 3359083) (lf 14026940553) (lf 14026940553)) (lf 3691307031) (lf 9150593986187843240136) (lf 62129856946225)) (node (node (lf 1279039888305635340) (lf 105564391079976) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 7084410014100092207262) (lf 123710025195679) (lf 1135043461982748884)) (node (node (lf 1400995) (lf 126458065109076) (lf 1400995) (lf 1400995)) (lf 1925325) (lf 108203214782563847118798886) (lf 140204511707358)) (node (lf 3288719399) (lf 121510599237843) (lf 109412288176133265261609002) (lf 3506497))) (node (node (node (lf 10537345171) (lf 3391859) (lf 10537345171) (lf 10537345171)) (lf 8120705049) (lf 1810525) (lf 132507057856689)) (node (node (lf 4228112407) (lf 136350985551916) (lf 4228112407) (lf 4228112407)) (lf 46734143692805) (lf 12986944728738600517664) (lf 16712106200)) (node (node (lf 56628003282983) (lf 131956697071716) (lf 56628003282983) (lf 56628003282983)) (lf 14832738501) (lf 66527500755045) (lf 3547567)) (node (lf 8781505959783715651750) (lf 122610110881943) (lf 62129722662989) (lf 3260747)))) (node (node (node (node (lf 110512261177481) (lf 3539287) (lf 110512261177481) (lf 110512261177481)) (lf 106114751783081) (lf 53332287332377) (lf 139104127590573)) (node (node (lf 118209782210711) (lf 3359103) (lf 118209782210711) (lf 118209782210711)) (lf 1564735) (lf 123709890977949) (lf 811091)) (node (node (lf 53328528777233) (lf 138550679928886) (lf 53328528777233) (lf 53328528777233)) (lf 15436792007) (lf 7181475939) (lf 17114816699)) (node (lf 11879653543) (lf 132506252353737) (lf 136904835916005) (lf 3359011))) (node (node (node (lf 1302673) (lf 3375461) (lf 1302673) (lf 1302673)) (lf 3959840803) (lf 119311441666201) (lf 132507192090799)) (node (node (lf 1269787) (lf 123155503644696) (lf 1269787) (lf 1269787)) (lf 106115691372719) (lf 53332690034775) (lf 8389599349)) (node (node (lf 123705863938193) (lf 116561655005256) (lf 123705863938193) (lf 123705863938193)) (lf 128107132035269) (lf 13134604255219359170628) (lf 2089087)) (node (lf 837765199746654370) (lf 14295916691) (lf 136905372803241) (lf 3359031))) (node (node (node (lf 7674638256168252833928) (lf 3244399) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 104465887019174) (lf 9150593986187843141784) (lf 13577312605488510992432)) (node (node (lf 1319069) (lf 123156577386536) (lf 1319069) (lf 1319069)) (lf 4362592305) (lf 140202699612375) (lf 8121147447)) (node (node (lf 12013854883) (lf 139652204838996) (lf 12013854883) (lf 12013854883)) (lf 5436448837) (lf 131407277777095) (lf 1148555359906676926)) (node (lf 7449468967) (lf 14564368581) (lf 16040943843) (lf 3211591))) (node (node (node (lf 10470228114) (lf 3375481) (lf 10470228114) (lf 10470228114)) (lf 11585104751532957909018) (lf 68725718605909) (lf 8892402629997261095088)) (node (node (lf 12819112095) (lf 1572928) (lf 12819112095) (lf 12819112095)) (lf 11953940565911115702276) (lf 123710025212113) (lf 2056315)) (node (node (lf 10846928735012546469922) (lf 131956831289446) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 14832738445) (lf 62129454243913) (lf 3162383)) (node (lf 62125695688749) (lf 972895731106496662) (lf 62129722466349) (lf 3457357))))))
set_option maxRecDepth 524288 in
private def p2464210 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x170c5a7c02106992d362bf82f7169615642aa817b0c4e26ca5a5c5230a4a26ca5a4c6c7090e0f3a5a3c5bd168b113c37d4b4382e6098a588c2f516212d063638b3f8e5e2cf655783ce967710e437b4b398d4e270259bc729166b281c3334b3383062852598c3110ab11ef6115821b0089085610a87bd00792cbe4228538965b046c27d4a6b8e4e2116535884494b310a458c479394b21e4a595c6c50f2b17d439447778eee1e523c0c78100792ca61b88684964f0c44592c51d0aa92c8e3ec82e49643062c12f4b1f8dde294455f4b1d8d4e1bd258dc087053e098258cc38b09f52c5e29f8b1594c20f42589c09d04c51fd63fa83529623147429c4b0f8e26244a586c09907fd2c2e22a86f896130bd42c58542960f12245804b058a7e1a7c1e84b0188362c02581c2f5147d2c0617a83cc95ff0a7c12f4afd88821bda57dc4530ded2be636d898495ef02641304af584661a12579c5c10d091fde0c1825e8ecf0d4c3b387f695e31ac4353830108620f8a4dbc6d10d5e14ac4db873c93af04cc4eb4aef8b320e2c1984aed8132098a575c529063216842b64a958e0e0aac3728a950e512ba6020822b05b60bb2573c53b0d321ca2538c6c514e12b9636685b10de91fc61c4839106a600c43f8888d0ef92056450881495c7050c11882ec8f9b1e1443087cc95c316242fa86ef134e1ca256fc6b115bd0c1e18383e295bf0f8c38a871715bb0c1c1ad4adb8c7a2b66305867a95af025402249db93b61f1a56ac7bf11210886110804495a71824568c52b0a992b3e0c5856c959b08dc1118044959700d402f4ac987460112563c727158b1a6c1e74ac3813229ca560c62b09861d2a55fc6c113692af61c8866695770c7c2d7831a95731c0439445d38ba2174c29c4ab7875e0fb2025c32f00960cb23a6c6a307a11d2e3a686910e952ad6386827c95671a5c34e8748956307cc0f481ac8fa71cac3e982e4955f225c406c88510192ab61d683fc955707c40d64aa9860a1532553c3b108fe0f4a552c62b0cb92a8e18c84028f231fcc1a9476f8ede202c1e842d1859e0b44022476b8f220d4c3b587fa857717e448442b985720aea550c4c30e91227e16682608ef31de444f874884bb061c164825c953f170c5434a9d81be02f254dc71515331c5c1ad4a9782ce242254ac749152727f44484a91858a0b1c0224a8f82aa06b250fc48709f5212e50f884a951b0adc1304a8b830e0112544c22103592a1e22a86fa950b240c3648908950714a42a64a8181b6179c23b873c94ff0b541304a7d86f20ddc39e4a7b88a61bf253cc7130e7929de36686f894eb1dbc44086ee94e70c641ff4a718e02180c3944a6f938a1562536c7070e551ed60e587b50e5129ae437889894d3060c12282628dfb1b2c37e4a678a3a15dc29f4a6585861d62531c6c112110aee15d804494c32114437880e94bf061c52ec2bf04c9296e0c1824504b9296641b889a94af079c52ac0ff0089294e10f818703591e663bb87988f6b226443787b494a326944204a4f843e0112526c6670a86292e4348a49912a2102523c1ad02aa05ba522c34f069a0dc418647718ee220c2521c52d146129062058a3f875e0f4251ec3190ad90f56244841d07a91e5e4478796941713ec47aca0b101523be4778225045224e2477c8ef046623d251dc003010528e62db86f88f63223c3d84a37921228d60b588ea94670e7c1a74a3180f20012421c885108528be119867c945b24242d9890c945708cc3414a298b3e1bca513c745144b27f44164a238a661aea510c4330ded287e4508866943b0aac3a44a1b8c5a189c50cc03d06a61e0444787f2942f042c3ad4a1584be098c08480a29427167c37a4835906e20d2508c44d0df1283e27b8a0d9126282e44a882e94130eec1ff4a07939621a2502c65f0e8a280e4fe8866940309a448a484f910a213a3e2c7770f8927fe244812109ed27f6450889e93f7213c4fcc885114927de442888293eb14a42d1856a93e7270c43f49f1820601c405049ef898613da4f6c4bd0e8927ae1dd83fc8f87229444287c293d30fb44f3c8a513cb221440c49e3820a11d24f0c68b0d0e05e42ab49df883225024eec3bb07f5276e450889093b3125439549d7828a01124eac6cd0de926be16189ae90eb21d4352477b846604c41764019807a00643bf888d0ef5274e3f28789807a1dac3c449d1891e13da4e7c135029201124d7c2c70466011400d89ae939b0bbc1e847738ee620423e9c7d31397225444949c9889a1b3c37b49c78dd214740bc853b0aae271641f89c39142212a3dfc8a10f7d27062df86f48fab220c44287d4937f036c06c802d018603043b2c001007a1d8444787808ec700043b28762937b21bc42247d98eee1f624ddc4a1095a0d6a4dcc895101526de24e84a906b526d628e853a936700041a9876310fa1fd24d8c359097126be0d68155032d26b6383872893570e9411a8682935322043b788410a75269e44989a5912a220210bc03d042e1ef63bf888d0f79268e09f812f008926862d4818b0359267e375808b08260fba1e6c3cd0d1a0f524cec17d0c5a155a4cdc389091a13ea4ccc47d097e13da4cbc9970822109c4a0499792c210544a14995882210ac45e499392a210444a94991860a0f8a4bfc97f12ea15f44bb497f8b1215dc4bf498f84d6243a4c6c2691161) (ReplayFast.packedGroup 6 0x183c1ad4c4f848e09140024c4d8e1a0a845504c4b8bb21932624c0690145311e4dc83cc988b292c32f4c43813e139c1fd4c27984e1992620c83510e130fe20f8489079d30f613988b098771c345504c398e1a307a61bc5690ada07cc3274c358ad207cc0aa8192986712f4618c745185f279c1f54a4d840e17e41c58a4c985b07a43264c2b897a0e0c28a4c29871a0e145ed4c2790e2309641a84fa984718a43c84c218a521fb43fe86670cca179c312854d0ad20bbc187832c95431b8c5504c1f8dc218ac3a34c1d8eda1f6c18a4c1b8fd621aa60cc51d0ab1305e2c982f5160930563f588a498170414086847497b713042638a1889e713cc3334b8384da22c23c1c1b30a4a1e0a5afc625138d2d3e24484f6969b081401581ca955b10e460549f987660f3a4efc297119926be14a88fe932317e458448a1807a218c31a489587122862447c59313f122362d286f4910b27f43a3487d897a2ab23b4c01708522bba008c02d05ee00443b4487b904e133a43cc4bd0eb521de0d8876490df1b2c488486d840e199a18bc9d3062d216e1048666847300fc11c405180560e340284859840617ac50c4857874a1a12428c6470a5e179241ec83d13be22e241ec415085a22f241dc6d50a561aea41bc01d0746017a414c6d51321208647085f511c920763748b4c900f0b144d748058dd62d3a3f1c6bf17051f3e38b8b5e80031f3c00047a98f9e1ea21a9c82906a500f6414803c8fc320a43f1452790fa149a1dcc87d07711f6e43e87e08f3f223c3cf478d911e1e323c8c88f0f211d8644787608eeb22343ba41e38fb6078a0a9c7db02a5019e3ed806680171f6c00547af8fb61eba3dbc7db0f6d1dfe442877e8fd722143f547b9912a1ee23b4c8950ed1014641b80508fff20dc40e47ef906e1fba3d0c86f0f411e2e437878a8ffb21bc43647f990de21423f6c86f0fd91e8e45087a288cf2284233478391421e0a352c8790d491eee43d86a48f7321dc35245d790b2175a3d1c8570bad1e8642d85d68a4f20f4293479f9076149a233c82108cd0ee640383b88f1b20141dc436f8ffa0dba3c5c7ff06dd0d4e3fc835283c71eec0f147878f72078a0a9c7a302a51e0e3cf81528eff1e840a940678f1a019a028c78b00a100f63c3803c8eeb1dfc01e476d8f0600f2005c77500151da63b6800a80031da40004b4d85e22d32191c40f06452e863608ba096df1b9c5b74ae18d8a2b82582c6c916092e7e3638b9e96ab1b245aa49c78af6271a5a7c40d169d1d36347874c970710445c14b098d922c225c0c6c117010f5636183d4933b1ba44ce4b8b8b822e2a5afc3bd16bd2afe2bb8abe84bb090c12e4aa78d8e2a9a520c6c31481299e3608a66971b16a45c647cd859a1f32514c6cd145128863678a2093272f6c4c94a138d9a284a5c7c1ef171d304e1c18664982318ac607c51d0aad303616182ec981713642894c09863215a25a7c3af01160fb252bc319169d1e163c2803c8f9b1c7c3af42b58f9a0ad23b0c761000127e617a832e9107220c4fc87468f8f22843e349a580b2295a449c893134a2f8a603c8970e5d301604e826090eb228443a4c03845e087402247f386a618d43f9888f10b930064fe887e97ff12f41fd4bfd8816109445e4bfb813e09825fcc6b30eb52fde0f9825e97eb097c0c389ce97e72eb43ad818717e31acc12f4bef8d6609825f6c09101052fae322868097d302642004be7934e1c9a5f2c37306fa1a025f1c6db0afa1bba0afc15f0d752f8626684c914310c8e27a832307d521864d3872a8f9b1f3401e478590c21e125efc6250add2f7620e8425117d2f6e20e840b12c12f661778383061e0d2a5ebc6dd0dbe246230dc61b0d012ba601f814905122ba25eac30d06a12f4e2d386410d052f4606984b8979f1c043954bcd8d361c9a5e5c09307f92f260438ab690171bbc4418881110a225444b880b158b2b143954a7594ea224a545c26104be02545454bc797460dfc01a4bc5975e097a5e1c18704bd2f06341868506fa17641ad4bbf967a1caa5dec3af079d2eee14f86250e8d2be636c8af89773008405e4bb7810e0fb25dac37706e60d1a5d9c08704c92ec61d7840b079d2ebe16082bf0089293e1188a4e975b1d743ad86b30bc2097c0c5864c975702541304ba985a60b540224ba7813202f25d2c81510fd2e8e00d805e93630d5c4d84ba18b1214ec34986ee973f220c4408885112a225c4058b9d8e562e6e34d83ca973308c40224b97875e0fba5cac38b0ccd2e4e2948568897716cc2a644b589760d5425a4b9185de0d425c7c5e303812e3635481890c8615aa5c5c2351713007c0d64acf8d522b3a5c3c3b5097e0faa5c2c7010e912e0e36e86ee9083220c4408885112a225c4208ae68fbb21f43ee4b818dba2dfe2c486ee96fb044427d4b7b804206b25b9c89516e52de6441888510d52dde04383ee96eb11542e1802106a12dce4058b489023204441b889b0e612dc6320856896df15fc188832d07d620543f3481989ee1dc63b8881896db186439e4b6b87fe10041e084e696d3270c44847ab93861eaa5b3c5bf0df52d963838b63891e1caa3fdc7fb06a52d861d78b4896bf128423a4b5d871a0cc252ac26304c207c452a4b5b96922abc3954b598d8a1a74350872f16af211429d4b55875e102417a8b5387a2298429c4b5188aa)) (q (ReplayFast.packedGroup 6 0x2da65b48ab89b0f15fc188862d1a8936162bf83110661360e41a8323079536063938a0d09e91dc63b883ea9aff15d4370862b164930462ba8c10964f1b8c3158b269afb0d542348cf897cf2f9c3774bf997f209826bdc7451146272c55c4d79871613e26bac3ff1aea0fea6bbc377061935d60858069014135ce60f86990aa92dae20083ff16d61ae40868bfa93d3097c131829f010e27a43a54d71863e10f418e477d86121532018c7750efa00c26b7c069014935b6177854c9ad71adc1304d6991ea0f2a5a1c23b168535763848d5c9acf0ebc1f54d65865a15544e187e69ac7021c05e4d6187760f8a6afc62b183e1d2c3848bda94970e2c28e85f705e62a9452585389abb1c2c50c4d5b89862f6c18b82f3065934d669a88a29ab30fac6abc69f0aa9355629786ba9aa7313c1314d518e161d1244ac3911129150634f85409a9f1a1433d81e90ca1353618783f09a9716f45434c35986a15b269bc5790a3a34da6a4c3110aa9351e2d686f49a8b34e43324d43897a1d5a6a0c38b0b32199269fc5f90cbd34f64dc83ce9a77130c27a4d399096155269bc8171a6b292429f4d338aaa214c42787ff114a0fac698c69b19b934be1d783cf1a560faa696c3cf1a5726e440b4d298d961bda693c5391a4b29841e54d23820213aa690c6cb0de9347e2dc86f49a3b111437b4d1b848a097a68cc1590d75345e4fe8aa09a2b30844534d138ffe214a688cc5519b9343e3f6883299c7338c3ab4d0d8a5215b2685c2870516033a684c0bd026e020a59ec6c7092a2cf46564d0788662772682c1f103e61d62681c695075e0ecc2ac87610fbf1f7c1894d0187320e0267fc1eb02ba0702110c23504412fd65fa82ec99fb0bd4364851d08461b9c1888b55147e202440789c30fda155432a832c951b090c5464aff82e62bfa67dc3130fb61fd24e9c5570aaa05dc4e9831299f30c2c1f14cf7975e2b5e12f826103222b5a62fc5f118bd33d61da83b7136533ce04c8a088c37091c002422f845e0e7430d4cf18e021b1c243838b18d2130c5134cb98e0232e2677c74514061972676c6490eb133ae55c8ce9940e197a673caaf198133963fe866699c718942aa4ce199a2180c66fc9bd11321ca266ec6e309861d1266dc729140e1972619c6e3102a27f41f58c330e89336620d83cd18ba0bc450c4cd7890e1b1c66ac72b112e20345804cd38dea1ab41304cb18d8e12546588cac99a3180c29d46f388721bca667c5390d3e0f2a666c4bd07d5332e2fe8207166d2cfe1008c7114061992513ca2709e910361d7840d0d8e121c59f4cc9813a0f0c5394a3f881a28fa663c6c7083e121c662ccb10e4d330e3f6880e998310345de4cbf883e0e440918a1e9437199c32f83910712286a65ec3190ad215b461e81f306b2193a634c38b0b321c9c44b889911361fac3fe883515de199c32e84f5040208443158c68997724042d5890a99731b1c2fa82f50e5232de44b88430a8532d620f8b4899671aac2a640f1818e03c2658c897101a0f32657c4bd170903b607680f909ed32b638389d899571a7c2ac4ca98c7a1c6c3ab4ca78fea14843b14c6f8f220ac46378a18994b1ec43c04ca38b4e3286298818f0ad5327e13c88b0960b29244dc82fd1609327624a8c9b91d60a4c4664c9985561d1a64bc3b107953256216893e992718a43a34c9185860982647c4910bf61c9a646c5210a750aee15d88d29917189c2aa4c6d98c231b42fb8790991312f43a44c878da2184c39e4c839906321630e835a990725dc640c61906b531fe4868613121131f636e8ab698f712f448388fb09b220144824c798dbe23ea158c2b305621e0215dc2bb1161308e3338c2307221e0224cc479079e208c24c4c7786c20d7c1e64823879e0d941e844998ece208c24c44818762031c240847908cd31d623c84ce857709e415d4c73853223aa23cc3b108c60f3a078c3b108f2130423340ef81de03c43a44c5b8e1a131c62d4c238cce197c1c48c2298e31c341568c6f8c5e1d1a636cc610a860bec3c842bb8576234a635c8a70ff21552634c4c7062d319e1508c3885770aec4884c27823612241c58c2698cb113c2d586f885770aec4874c638c561b843a24c618bd2317e28f853a98bb0ec423c83ce98b70abc3a444bb860612ea62cc3030b421532502c5810c56281262bc0bf097a11d262aca030cbd0aee15d890298870fe41314c3d98860ffa619c30f0c4a15a215dc8b10d960aec486827311fe2b9414b86f70dea2a1448488cd080a15cc2de85a51202242c00b82f50a3a14fc42387ef0ee60cbc1e6831109122414615c439120d2c5628e857b0a752c26197853f135f29243f44849901e26f429f476b909214fa1b6c9b916010aee5c188b10d9630f447d88ff11fa26bc47586f70dea081c2028573052e23341b68905075e1dac2278901002e2c54485859f05762a145848908962b0ebc373831118562c5432f86650bce0e0c39e85150dfe30cc5874b158c4a18ac4898b0f14c91dae48283af0ae6241c22c85ab0b6e242c15d8a85121214743b5436d880a0f9421c843d120e0db44804b0985ea2c545844c2b86221b9c433886b102a1fac1f58c2b06611dae61f8a610a750db608d8489002e0e2c27d883910661e643bb87fd01b2036c05786670cca018406080c706da023c2e8876a98a70a644664c518c3a) (ReplayFast.packedGroup 6 0x399638388fc9cc71b8c72fc4c311e939761558c3a9cb71b142fa8cea9b5b1b146d648118d8e125440883ce9bbb12545df48f5875e23d40548ddd169123d620988f4977f1b1c5df4e5586f20c32698c3af0dce130c698862b02e627a26d6c5f51b5a3942698c62b0dc638d4698884f010e2294130829f1581378614588fc9bbb34ac55b48f596c223d46ee4ddf947a242a673c6c51211283e1558c3885bf170c45886fb0892113c21e8e5b1caa0b7c50788fd1c86034c482890712061b1c38384870dea1b3464d89090c06339c3974a0f8516390a16fce5b0b861bec21e844f089210144588d1f0dea1ab43538a0f11fa397c48288ff05be240c4838de112260b3412f82610eb6062c04384bd1216377c373882d102a2ada507c5c30dea1a9c37d84491a3e2a1472d843d089e101445881f90e0e397416f82e3120a240c48383af1bc2121c489872b141e225c44d84bd101a20d43ad83cb09f62ea41778383003e06b41a58e61831635c272ece5b0b861bd437d8e55087a113c4588e330e0e347c0698909120a241c47f8c9b0c06103272ace5b0b861bec22788b11cba347c48386f50df610f42248e551c660ebc4824e55950a1bd472a8e329cbf1bd435682b704be0554144816e9cab233424386f50d4e1bec2028c3f1012203440a889710622f3c72f86910e0e23f448289131caa0b3447f875b097a377a72fc4870e55397647d8e5b0b861bec21e844f0892101445881f91c86240c4828907119a1b1c1d7808b0dd6046c61f880910261efc40a8777100a02bc25e84c3001a244c0d686f502e61a9c3ad829f057a096411e88fc9cb7170c72cc86f0de9395e1628df29cab0b0c3ad8cd3097a2eda729cba904bd394636285f51369393e14488fc9c9b1b941588781098e1d2269ecd3d09ed392e54781968cb71b8c261881513fa2adc12a8aa08cb3179c34246578e02130c32d8cdd0cb2195c6c0465b914622a44e588350e4e196c27a4b5b8d8e2d6a724c6590aad38e62fa87011c71391e3708c109bc31b1c3808487154237844514cad8d8e32b23e1c6e301160aac71b87c31541026e123809a9c8b240c4838905121217d42064e398e4e1b8471c4da18d9e368204dcbaf0135390e4c688fe8137026c0224e41808a2a4417681010eb51e4e3c980ae9c7f1a1434181f31c7b17643284e3b829a0bb271cc62b1122270c71a4d31898618ac71a8853109e1ffc4528d3107d938de11e82ab04b138d628e85750aad026e04d8260931b263447d4e338d9e240a718c103014513c644c87fd112227f42ba862b154a13c43a24e2f848a38b60c78262804f009c05e4e2b95262e12442c7010dc218ac55c8ceb11220b7c4424e23861a0d1a70fc49519812fb60c58d470d5a1b3c1318bed1a8e1ab42d686a903161b34567825f0ad607d41318109008a1bec13183f91c3e28540d68003044e05ba2b2c5651c4538a609087011c4f123c5074b638e022d8a589c247162538960b380049c47062c2d6856d1c4314c40024e1f86720c6a6b4cd6909e9387638086e30bea162c62a86290c5e1b143948d9311220e1c1c789fd17c21d2270dc5ad159e1be2699c3110dc6103c2618d330d321a7c6184e198c32182c1ad4e17878a01ac23a4e158e0617bc3944e1387a21a7c29c4e1188fa130427b4ca78a3e329a707c231043e2ebc0228e0d812a0992705c099086a2822704c7130eb5274625e89d096af2d5c5384dc989063722703c47d098213d2702c9a7157123b62fc88ec9c07192c16287589c03025405e4dff8b3a37f62948dfb8da215325e9c13d17a537e631d852f181137de31d852f0ad52f4e096804495932f4c6fa8ac899e70c646794aa98daa2aa26fac6410eae04343ac4df38c8a1d626f8c9f30ab537be4408a49157d37b64e589b9179b2f341e546638c52198a6f5c4330df137a638185f30e5134763678d1c9bcf04441764de58bd62f6a6e8c5751ba1376636784331b421be42d6831d1bb12f7e190838b0b320c6c5ef8cee9bc71a842ac4de1937233026efc1251bbb107c24384f69bb71d2451284f69bb30eec2198d749baf1ba40458dd586222e5a62acc550e8d374e4518a490a71306e3338c1b0665374660f862b18a9373e2268dca9b9b1b3c50849af8a7226bc1964b2f8e621a7c5974dcb8b7229da6e4c7050e55371e4268dc593720f2a6e1c727140e2a926e0c5b10df536263158d888ee31dc427a4dbf898a12fc50c4dbd8ff2203a6ddc9c319c712f46714b6996d215626dcc2c3159a19c4532875d1b6f1acc0858a7e9b6b1acc38d871d04c2097c27280a30eba000c2b081950b7e19325fcc0fd02022fe268fc6cd1a3d2cd659a87309b6716b45678d469b63073c3424daf87ee09826d6c843112e2ae26d5c2f507a136a63b983ce936b15d44da4da7876a1324371862b062230c26d2c2a7143136862e18da09b4717ac6d148598406216450c8da38e061ca26d0c4490df1367e317862914312d6e1d7848716b5283e507872a9b3b0e2c2bf8aa49b37046c4e84d998b5a15ba6cbc1730ab536561e68cc399860cca66cc38b090e1c0439388971132226c40687fd106a197465f84fb0c5e18a408b8cd8998f17d417a8cc69a7b34f44174d938bea162c59b4d91887a363e2e186f89b1b0bc41964d8b802a0e3c6c28c1b0cc90a9631582a502ee362660f89fb0ab5))) (q (q (ReplayFast.packedGroup 6 0x33324d1c071120222c44088903120a1bd42b98d4715a9246e05588110dee1bd42b98d47116201c450f8b53143e240448d89068f770fbc3ff87ba8baf189c0db85d6923717d437b84051a8e268c46685f50d8a0a2c47e87070e5232ac48541a5875e12545a040ab9a3e24240d289110156390a134c91b04d224ca2efc2f50716330c58042e3922e09a449740ab9022351c4588d1f00e202ac38986f7080a1bd42b989011216241428e84390866241c542890307160bd42ef8333015a2eb42f38b1105c623fa5d6c38b0e261cf423b8a0b1601177e17a87e91372292429c85e70e7a11dc58040ab8e26204437b84050dea15cc6a388b100e20f94480890b0dce0c442ef84bd175a11641ee873d0bce31241f883eb01561a343f48a4913693126483838b097a206c40a87ed105a36140568d788bbf01c432988111202351c48583110dce147438986f70dea15cc68f875b0eae0b4c312864d0aaa177c2ec884d0e7a26e46248d39989e1aea055c4050156361467e838b120631ee2228906989311dc20283ad07ae2a141e78902975b12f418886e7080a111427e89030e7a0ebc2f383eb133e2c42556c10b1891267e3ff8846834b204432988b100e2069455682c71222351c68f86f70dea15cc14b829516a623ec48088cd11d617e4483890b0dd2147438986f50ae6194c5d68b11120628844828311133e214c2aa86250eae13941aa83590942188439e499f862217e43ff899f0d1a26d25d6c6e90a3a1bdc20286f50ae620fc423881513861dcc583890314422414188808b0aaa0fc45ccc6251a852d4e2228b3b120624144808ad599fa242a556c6531022069437b807115aa087c17689110e260a5c3ad850315592b5639f8ad5161e244256ac6531a8e1d6c3ac86250c9a0d5c1ac85d912221bd42b98d470dee1cf414b829509fa12cc4838a2109ca241401f8e4103f2240448588fb11d60e2c28e86e9062217e469c8660834b0b0c37b8b53175a1bd456a81a496a70b0c0218a5f146e1acc123875b07ee028a56ac6f716762b540218a5f146e091c0514ad585862eb428184dd17323032556c0410086087c71d41a5955a08c40d2804502160992556c2c3175a1bdc37a82ed17f22ab43598daf1b692ab616182ed17f22eb46a386f70dea2994326835909ca0fdc0d182649023287c408886e943f347c484481180e2240436788111205268e1c58ad490230bd445884230b1617d435e807118f6390c4d188cd092a204434d8e66934731ec47f85f50d7a162c50f89070d5a28dc17a842313462d4c733872908ee225c556884306362c446f6cdb312152d4e2fa86bd0b160bd421186990d362d4a63dc4230bea31ec1c58cc715aa1c1c6f0cde1119931ee2fa842305ea162c35486bd120e37b44668141051623f43838e6708ee2ab4482831b147e33f45aa880912161a8434987bf102a16b46d9856d11f631ec0b9808b04b20a7c7434e678e5e225c4068843199d37b621182f51cce071436586a70d7a034c24a829d1bda0f3415e8817101e1d6c4de8c7b16222fb65f6890a9ccf1af44758c9b0512125447e83cd0e0e301e4068c069ca32dc4320831b07ea1d5a718c045175229fc0858e8699bf03f40224cb59a721972588c6c916210b8e1c58847108620d443586670cba0b8c3128d431af132ae44b88431ca12e76362848716662c42506c48f0242283250fc38b0836287a5a2c9b913962e7250fc487166a0ce4171889b106a287a599c84506712b5608d848f141b13ec5068338940328044964a37830e0b4c12f47cd8bea337c72843f38e3e0b3412187cd04be09840c383f30c9a177c35d48f5848a2cca3fbc2450fed1f4e002806904c11cc665583ee8e5b17f42fa8a3686731cc4344872c80e3170c690807085bf1c1c5a0407195aa368471888b105be170c488891312061b1c5a28907090e107c03889c11cce1bec35686a711fe10f450b8125120a0ce43e9890b1d0e1b9c47a40718b8601c474189049097212c32f407191622b546d08903083e121c3638e3112260b7c2e183e51d0a23fc09287d3196a1cac348807111eb12f447a40718dfe1c1c3af807111f932d645883af112e203465a40718486097c130818b030e01c432685e3050d3a1e37a86a70eb51f4e14f82cd11fa1c1c3e94e85883e1bd416186ad0d4e1d6c12f84bd031623d4373890a95ab38c445885c31c86244c73886f50d7a1a9c36786cb0d9a1bec4818405087a2414743801f0462399c0d6890d02e6244447d89091d0a121c2fa86eb011612f43ad829f057a23f411e870704b22b543934e87916238c448985c31c861bd436789030df610f448284050d961a9c7388e85152221e2742c91111f61bac47a4e83887a1bea740c291119939fe04d80049cfb17f455c4e7b84860adc73cc25f1cbf062c4854e319b4239c445885c30df61bd4202843d1cbd01c60388e309cbf21bc48286e31cbe240a73bc231175d39d612f81ad003e2eba739c44f120d39c62e18e6f968a241a6e8c6e10c5617d42ba8dd10cbe0a7c433825f138605cc71a4e6d914608ec3dc4d118aea18ac6884e6b8f72228c66e4e698d96270219cc5c30df6062c6d983390359285e11a82211752285c1304e678b861bec21e89c10d4e2b946d08e5704663904564801f07460c7c1a58e550d0934f609084891a79374638085f51ba1) (ReplayFast.packedGroup 6 0xe2c60d866705ea219c48189fd08662a8448243d7942624242ae859907162d4c60d83d705ea240a1ebcb530dee10cc48286e30986313c1eb455d8bf21f0a1ebc25f04c2157404386bb075a0f5c1f6873d1036179c6724b699416241451089030c5616642148b53184e277a5a9c2070f870a54475423b836a24043e18405089210f448189050dc6398c1d7886f0dea16dc65d8909150a18ac28e8d310476090c47e870d1cd51f0e3e18b319c661bda3e1c7c3036a240446983c9166216dc65d8909150a1bdc356886f1ba2121c0cd8e3896630f240da87c31202234c27686530e7e348453b86f91222339c48486a90d5a1aac38084871c8a32f44858e3903363742590c25f0d720fea3e1c0a700e224023d1c8af077610cc2dc85ad063a1d966838d7d187906d60538a3f0cc601c40da89008cc7243c13888fa836b0c8451f80a70ca62c8469089110e0223ec5a981b5120638cc6ec89050636198c48485f50ca61c0433189090b16339c26186e5071610a467786250ad236640b08d81000a01ee247807b1199198e39f85290ada30dc2b48173030a00142f087c3077e1aec12588fc836b1b94380838b08521b1c50b848712122cc43938891112e226444d89fd101a1ff441a84f5197e130426383cd079e0bdc178869f076631bc6cf816b0cc61e8c3a388eb03b206d43b24b53964234844888429147e242c2bf8a0b120a22bc48186c7142e33644848b318bfa28d2590ca3f0b5a242c50589050b720e2c21480a71c8624246ec8903142e28044ef891095d3147469a4a3f91f628de13688d2942f1c046634a0b8afe18ac6994a01823612245058b06939f2a4c61c49c58c5612f451349ab8a6206142b549a38af2306247ac00311e9246e0db87a291830f0c04e8402917f1a545df48af8d9e37aa42bc24316410e361c684f8902301ec00244458af2147459842df84ae1562082c10505be390a1fcc2f305f226ca1f9c2f50d9214fa171c4c315421a6c1f542df85be08a42df86fb014201c468f89c10d7a1ab435586cf0d960b8411082e307ea05cc1f988b91192230445e88c3118e22bc2bc851d0dc60c443018b6887e7242448589051226240448182f50af21474370831107e615621fac2630212097a1f9c84d137228fa171c31d0442027c5fd810d08050b7e2df86fb020a01c416f8d470d5a390c170cdb30316310c18d42df8b7e028403882df0706347c17042df8d0a0b7c34142e18b7e1bec1708439088a1014050807105c6189433e85e7150a241448089091216240c17a83110af214744d742e3920a244c48089091216240c17a86e3062215e428e8d6485c316fc37d8405020a02840388d1f13821af436786cb05c619f4342862507060b8448889011212241c485890305ea121c2bc8b450fd220bc19980ad09f50b8645c88c91176231c46088bf118622dc38082f5090e1b845a2882f114613ec170874685c701c42df80a11a3e0b7c3418375074e015c0e78a46820b04144e042df8bb219440208025156109a63808744820b16fc37d80a100e21af436786cd020a10e4489890310de241c380848712023354484410580e2028413486cd0d961b3c35586a90b7e08cc37d8b3908b20c6c16f8569171a18ec4e782ed05c6011415c810d020a23f41f9839b0a0e11d41ad43f38df6101434285150bce11dc36789131206241438683af168221ba171c03f15d20e94342862306aa0df4275851485bf08cc16f81ad004a01044d583a50ca2176434242df846638fc28683a505da07c40cb8025151d09a635685bf04661bec134843917ea0c6c5d78db305c60e9471f826284d31b3c35685bf04661bec22c826905be0fe4171809f1b660bb412f8e3f030e016c02242e38d5208cc15f8baf04b606b42b680570d0a38f434142df8d561ab41318e61080509a636686cb0d5a16fc11986fb07ee0fd452f8cd304c636cc1608baf1c7e139c1ce83590ca219f4055c1cf0c45028605082df10de2702050c0ab121a347c05089090d8a09a403885bf13821bec7218901120e1aa435686a70d9e10147288a371c62285c481890b090e0bd42bc851d05c6179c33e86850c4a015c0d681730a7e20fc42389c30ee6155c34a83ca85c7347c484807113821aa435385bf0df63944485851d120215e4367890305ea09a44838487080a1b1429c884710861dcc44b8bcc814309a468f807105be16fc4e08b390466395c37d86a90d561b3c7208e5108b20c7417186850d0602841618e8707ee334a050c0a1039e05ba050c03f00062a3c050805308061d5417642e38466015c02d81ad151e30340cb42df81562432134c269015624342df89c1167208cc72b86fb0d9e273c720840508720bb44d583a510ae240c48282bd0eaa14542f383af11fa11dc16f42698156347c03889091c86240448685bf13821bec35486ad0d4e1b3c7288439146e285c481890b120a38c442b85790a3a1b9c18889ab0bce189458889c50aa902ae68f8909123602ac40886f7080a1bd42b98d470ca622c403889a3087210cc13482e31202241c47e8707198e240a171c3f3059a090c6d742698bea1b1450082e304d2121c66382f50d321a6c6934ad58e3e0b343ac49a38156204437b89a3088a17d436284050dea15cc6a388b100e224044858907120a14743738311071632ac65a87290c4a1bfc34d87571892)) (q (ReplayFast.packedGroup 6 0xe442ab86990a461d143a381d917b501ee487842b00f602b25c9c167172523d60c58aeb11ea2e4e5c98231043e026c7124b938b76186c73a4aef9202075c36c86c10b121bbc44387fd0cbe07e4577890b031616bc6278e7495df162436086d9163d11f635b818b0b5e39d20ebc62b03ae242c35b818b0b5e11f20ebc6250c56242c0c585af0ad501ee2f385bb03ae244438086bf02ce0014123807b0e4e225c4fb8be31216062c23ec25f1cee39d20ebcc51077a12844148431060a1c5c36a85e7051a23f438681d702ce001412386ba83af241426185bb0db2146c35b852912160c7c2be862b19ba33bc45383830ff20d2c2ab801f02e62f12056c90f085602b4466811b03ae1b4c146829511fa23ac23e89090b76287c55486af13761b4c39e447d8e1a1b64360858916d22bbc377847d091a21fc44389fd0ffa316c6388c230416367c50c851f12352e362dd854c95df1b6436085890dde21fc44489c3106a13dc25e84c3120a10c44ee830f063235fc4854ad18bf207fc32f4a1f860a16ec56841d7921e1b644888701091e1afc57081d70e5502b648786d9052e244438086bf015a2b8455c81d79212225c36a85bb060a27dc2a68be3022f14a448540ad81a62e32054c23b121e09dc47f842b115e234c0da81d7022e046c05681230152233450f828b11fa2bbc14b8b8d92222cfe2fe8c9a95df1c3450589050642153c18e862b121e16541c586d9154a33bc43384bd13fa230461c829f14a71fdc0024a1f8642242c14588fd143e2bbc4844a1f8e1a16541c586d90d821bbc43f8889102a27f43f78c7106660cc41798317098633741f683b51b3d075e48785950db210ac0eb8b3f12121b043778b69143e0c3c5294b698bea17e45a4c7c312212cfe485832115df062c500816706362ba6589800494a70e2c44488870fde20d43fe8331065a13ec27c865d00260d9426084c71b3d287e485818b0b2a0e2c36c8a0112121b043778889110e1fbc41a87fd09f2197426386250c5218bc2b88d5b0d6e011c5e241d7921e16541c583210db2153c505831d120a287c5f186bf12221a2c344862b052e0a5446688eb14a622a445388350ff21ff427c899b0aae2a9433281d70bda082c5ed4a538c56307c3a2829f097a1fdc525c8c10009287e315890f0db221fc444888713fa20d43fe84fb09f22a94332836b0982131c50f89110bfa2eb250fc28d052a23f44758c71041617b450c4a178912277a500c5a31a1922be13c890e8fa7021c05747a3909e229461c46118d6e09a21ebc5290ad230dc1ab85d90ef90096020802514a509a65d78bfb008908ee134823b11a60f5c2c58a1e87af08ec308890907ae21bc50b8e3287af184448488af0a3a1b843158aef0aae05cc0da823b04d2234c3e9838b08520c84276873f0f46240c5428a1705ea2804525891115d2233414b88ff18ce23f412189c504be0fd414f8045183e1d2c023869b0e122f6c10183d70cc92bbe457862b0c2224240da823b04d2234c3e9838b08520c84276873f10a6270c3f7883510ce2a9433285f50bd217dc43789110f46240c17a8a010666233400980ad052e35e447f820317b5271612181870592097a457c611121206d411d826911a61f4c48585ad115e240c50b8e588fa70c84482831b141637b2308c26908f7347c46943d790d226e461f8e8084d308ec21480170b3209a469089110e020f5c23d8aef040e23ac3088905115e271459f461187160c84329873f07ca282c18d890b0fa614a44548c370fde18446b6833295df11ec1eb82691a422444380823b0b320e2c214832115de2714482831b14161f4c68a890a938b06d41348d211222179c23d83d70df21c0411d8599002e0e2c21488af1206121c5a482ef0a9a27142948d709693121c1c584291b2927162a6815b0a52001448588c10dc22712577c47b04d2348448887010476166400b838b0852199c433886b13fa1fac577830f0fa624144578b3f92061b1c66c47d3941633744858625172511ee0da826907ae1be469089110e0208ec2cc8017071610a4190890919ce285c2fa890317ea22bc245847b120a0c6c3718a0b0986242c6778bdf0c4a063c2b4851b0d6e2cfc5c6829f0fa52cfe2cc84290422367c29d8117108e20d46bc43d784d23484488823b0d9a38cc50b890884d309cc47f823b002e10a41eb82691212339c2fa8bf5091e2cfc1038c9a84d30f5c11d8017085206d42cf890b16d209a45a4824311f92da6108820116d12fd6380838b18d2130c6c04bcd99860f2a5d6c48f19352da6380838b0dc218ac50589051442240c2438cf1144e17ac2fd8bda96930f5c13988ff0476166421481b504d223f415b825f02e62cfc2cf890b0dc218ac5058d41120a219c4348a21138626e448185570d3e2d2259fc23b0e020e2c59f4b53898635e2134c701071609a44858a13167f24246738d9284d3166400b838b08521b843158a0b1a822cfc482886710d621c451089fd0fd620d4481826906660bc465f8de519e10f5e13988ff0476166400b838b085206d443789110dee2da44858a1312120f5c35986ff16a62eb412f8173002e10a414b88cd023628044818433120a130c27c88390f5e06725d6c29f0aba2e321ebc273036a08ec47f886f12222da44858a1312121bdc2cc8017085215741eb829f056e23f43868b53171b) (ReplayFast.packedGroup 6 0x257c37189509d2f000c74b4da79b4e244a770c01506613b7e0c58d529dbb138c3ae4edb812a29fa76cc18b1c1d3b5e11b86849dab062c70781ac9da71a543488bbe9da3050c0988044955b0b0c6698aad1d0d26264c486e312cd3b3e04c8a8c9d9b1fa41964ecb88821bea0b1c1630bc91d4e35986b104c21d4c1fe4ec98d2a1a4c343853914c20f4a763c5f916a93b1611089a09d8719ec760c05d0cf93afe03e895a9d7b063c2b64a8b97522a2a75dc0211489053e020814e9d7320ec56e4eb79d6e101c20d89409d6f2544207893e95af2ea456b4eb5803a0112674cce90e513ace1078d409d6311047574bb9830e0c744eb8bb89d5f062c73186ad15d93ab62d685c3063915962b6856f0d6e098c04885649d5716b437d40d581aa09fa2b1caed0ac62c32754c07700093a9e2208ea70d5a1bda753c44101322bb437d856316d5342637c86ad0d562bb413083fd03e204340ca80450006007468449858ac6313c57648c9930a1b8437189649187232437088c2992b109464a4ea58ae22aec2b54ea38b5219042b74af995f2262a4c0c9810db61b744b2498192d21b9c4c045298a5234e2750cea112ee163c4a44ea18b2a16244a24e9f8b3616444a24e9d878600121cac39509e93a6e29686ba913f090c44f4e9980d201fa74bc18f14293a5630c83990cf53a4e161875b07ee098413282451a0a0652748c66914c93a2623b8e889d17029c05049859d162612747c1731d1b0a7c1324e8b8dce25b203ac07508e93a262f38a789d0b19042b54e838dd21b9c48c4e5987763962740c5290c2e2aa2567c5af06322b3a73bc3e314fa0c2a73ac9bd0a7139ae2d286fa9ccf015c02e81ac8b5716b42d588d89cc716b437c4e6188e61aea72cc4311051391634986870bf238fe2c6853a86c313dc1b084f89c77090c13142e19a8e1bec35682e0942316b45084e3986222f7a3d0c6290f412ece0b98bb29c6f1afc2fa85891a4d370e1c5857f090e1b1c3808dc29c630c441f54e158e0e1f32709c5fb092e0ce2701c5fd0e5130460bc8c109bff0efc0024df98d8e0bd42fa8c07079537b614688fc9bd7021c1f84de58122098a6edc43513b937664d486ee908321043774a6f8a3a0c445378b10841b08341724dd7912e210c55f4aef9726241a4bac97515de25ba6e8c3f5138a01126dec90911a6164448747f18fe226d26dac487198d36ce2c686c505fa35c26d7c1df03b606726d3c6e31209366647f8d9584ce23ea5ffc9c313fa35fc631830f17fd364e0f4864e9b1709d447f4d8786a20d242d5831e927b243410788d292731c045504933926624e4496893d141624da6c0c90d183e242a6becd7d0b1a16644a24d7d92ee164c4a44d718bea150a6b6c44108aa0c6a6adc01516b9084613086ad0d661cf44884201842208045ed4ac7958e2202622cc0115411fc63158c4483931fc40e44a4d8d920bd45264d578d66395a6a1c68306ea19f2698c5770ddd349e243841d17cd1ed636286030f6934564fb86ee83c31d240f0874490c700f44314bcb8c060bd46704ac79372272c563478f87862f2a047c7850f1e023a686c27311b5342e24781210986103c6ed4d038ade15a4357853114ca380c0c94cfd8b7a1bea67dc45316cd32ce35a8cb299e32c3c677c6d309421cf2637c6e518dd33662038d3089e31b84278476d842233622efc41b0bbd0c8e24386c70e021cac44889fd19ba101c40a83af0dc6130c1f58897101a0f2c44d883506462a840f08ab701ee13dc27a804d0eda1f6c18a835f0eea2004315839490b3084c42c49e98dc627a2672c69f1a050f5e36683d699c31b1c73342a58dc20a9266cc5991b152d862038b60984f108c6134c6d8d9231b2526c5991499177e2c585de85c71b8c171465b880e196a66ac6c91c252b1e3638ac6973b15e45ce4cd18d8a364a666c6e71b0d28163708a048e231b1467044818e221202618c6e31861184637386108f9b1b143e64b458d8e2d12663c6c51c712d6e2038b5a99871c2c6d34cbf8afe33f2028c11f00a12b0e21f8ac2964f15d45934cbd8812375a5fcc2d517f132d63628cd0991f1b1c64740f18e2203c23c1c23f0f05287e36a8a1e99571b1470a4b118af22c42645c6e51c6d31662948c588977185425d4c7d881631f2634c8af11a521462d38df88fcb184c6ff43138e362142000c3b1076600043f287fb0626322a624c46909d5310e03480bc987b2c5c4be4c378a3a1b241d7831108120bd42ac8c1b9b7a0f4258bc409075e1b2428e857905ea2c5a60ccdc50fd12fd61828347069a015c0114bdf871615fc19640a5807e006c05280bc978b0be429f4bad814e390a268c82b09a12e4e4808a0b12092bbe4a28a0b12c5292e0538070947b0a1c0818d0a91eb15fc1888611902a270c6ab83ee88fb062c500423b8306001210fc18b04be1fdc30d41b5856e090c12f40ad8b5e062c18c847d0ada08c410f861081530594002407b847622bc46981b5121e09dc47f80a9120201ec0568b69121111f60c585af08fa28f20ebc4c3098233ea056c90f0bce02b448186c303ae1b6421580a711ea242c2be8b9317c605cc0c1887f138627f42ab855b0d320c3c66e8745120a12f4525407b9202075c48786d90856029c577890911ea242c2be807b12061b0c5f1887f110e270c4fe87fd1726197432f81730712)))) (q (q (q (ReplayFast.packedGroup 6 0x1b4c35e833b05323c644c98905127e08ec3778577121508ee261831f0da621fc40a89fd189a08ec0108997010e025463e83ed12461a6c4e2804512ae318c7a08958932f1ab477280bc847721fc4fe8c4d127e130c4858577047524fe3688908869b008418285bb0699248611081ac847737ac1888291124105861f88311127d053e19d829902c2265c010823b029e0c7c487890b120a233436085770986104409086ef10fe22244fe88351e6e13e4121838315fe0d3c7a7c5c112193d062e08f409e9329a45184f478a6e2a1448284c3121e242c4c985770dde240c4668f231111053e11d833b132e00840b085370532026479d8a69017a0c3c5188a85029e05cc487890b120614742bb841d0ab227cc3774e3b93e615620a7ce3b029e099211dc33b02c201dc7a5807d00ee14dc542890f1216241448189930aee1bbc43f823b1df5265e0b08299063a3cec487890b120224144cb86c10aee0c4426182a79e8e1bba0b0c33b05323d241538161063e2424171c0210b76059c1a78005189e024405e805b14a9058614c89090042026405e8f4d029e0b8c03c81609e9b02641b0cc4f04c10b8e2dd8021013202f4121871914aa016c1a880830a8a01bc35d42a785320c7479d89050986243c4858901119a265c2c183111e2604841718d331bd61a243188633105a1d241c682a706c13d2619d8f4912113d2e04c8f149e9301dc7124f479bd621fa79fcf2b12150cee19d89069d1f101c4ff4deb902a37ac7474f358e02335a499c31d12663cec498433b9e6a272419d4ea780fa233257fc62b138627f471a8aff15810cee481833b1e7e3c3a19dcf351d4e0a6479a8f3f06763d1678789029e870c8c4824f4187460d3a684c6cd0ded0cee04c8f3b063a342479d831d01320cec05e86f70d5a2bb41308a5503e204dc51d81949e7f3cd414c8d289e7b12246294f3b81322daa07bc0f707d93ce636189029e6f23f462689049e6b3ccc47f436186c2266450c4161848602641dd8e3b000a05847974cb58a3a15ec65a487d90fa2efa799cef5121d3cc626183ec9e5f1c6436986ba85330a644894f0d94ea1caa14cc299120d306e1d782f518362c9a6d2c5b90b7e25bc59389728d4b1fe435242999b4a3c3414c80b514d223fc485844d08aa11042028ea91e2324144808903119a130c7884f2d94162562795cb931219053e07f814f05b125d64ba89769b4b36944834e8f93fa3a3a794c57714e93c9e41a88889e4720d44ff4da59b4a23fa747c81513860fac34d869f0e923a3c2ac4da59b4a243a5d2cf231e4a242c48089050b060c443778ba507e13c9635f89109e27160c1888f129b4b02d46d24f238986241278dcf231215369678d8da50896240a6d2cf1b1b4a130c79389049b4b3c6c14c84051b4a1a24346890b1202240c2c18435120a0c44699807d1e260fac3188633119a1d2440a8121054e20b41b08e11071a28626d2c29912163c6c7928f27080a0b8e48088cd120a0c442c181211e261bbc699887f111218c43198815106a0b8c5c3838d06c23692793c43512053c9678b8f0c9e47240447e89050622160c7898c4c9e4331f45d28f209e1f3c3c4824f1b816a3c6a790c6ef0aee3c7e71289089e373c7478d8f0d189e10fc202826303063aa448284c3075e34f669e88cc9e3b1b0c4874f1b8792115c04c82991e1a101478d8f1f0486243c78e82a111f93c7e1e482991e1a3c6c22b8099080a098414f890f1e3b0c7448589010b061bbc43f888113fa26e464483cf09122332644c3ad0d3632242014f1b8792115c78cc0991e2f01dc78acc4f0476098a785c6c91e15349628e82f51a4a14fa789c8a9114a1ffc4fb83eb0d1a1bba788c3110242122440c8d669e1b241c7828299080a243c489890b08821154226890512022e4c48184c3075e0c4448683eb15ca3c32787c32312213c364818a8512123c2e17a8d369e131c1c5ad476f85ea1dba783c969089a2542782cef511fd3c0e0fa8ea49e031b042c886ee9dff04847134ef7898631f214cc8ff0532241a5dbc87f0ddd28064828901063635e45008831121227dc5c0429985323bdc0c5840512263be448284c3176e3be4482818b0dda101422b8903004216bc3618efb035a21fc3778eff11fa0a846c9808704c638bc30d4eff8316090c71d83f5012208847128efd9dfa243277cc18b1c5b02645898e2c976f112c480831b14022424360858f0dde21fc40a89fd189a3be447e869b176e38ea77ec58912113bee261881513fa31f462680871c7623f277cc4c303162a843a2829f0c4a097c35b8ea49def3bdc47f438d823e0e3277bcef505311f863f087a69acf130c6b3437786ee3bc277ac27511a53bce2738402982f29244dc8c169de30c243f24d0b8e02342a6c9c4c31876279c55b42998532159448748398ada15bc2978d928acb062c6b685ad0ac90a662028ee7121e113414c890711fe244c4828903119a130c090848909ee20b441c881513fa1f6455b8c4d010e23f41218261053e24e44888ee9127a0b9214cc44d1ada1154483891311a6241448089030646244414c8ee911d624341eb8a4d12113bbe0f087f30e893bb60e2816c9dd70bd46e24d83875e228c45489b90ffe360a1ebc59f07ad3ba6365888c9dcf11044874e2d989e38b40024ee5826e29526aac7151aa93af62988ebc9dc7) (ReplayFast.packedGroup 6 0x319e188862b0afe330c332865f0aaa0d8c1c78523143130de048800497bb15e461b49d793ae3ccc228802117b93066153858306221d0c6f886ee974b0a8c5d288fa982b06240c289d717bb310c0024ba5974a22c2508c90b11d628444864b2592162c944864ba5854223f4121829f04c2097c048815500092dd613a890e964b18ac5808900963317f43158cea960310241888b971a26156a57fc5f90fe12bbe53886031bad28462fe88849007200c48349199162284448c48038e7e0b74401812b142322c403d82731287243408288d292830f0c04e83fc8a830bd42a08726926701ec48648039006246613b890e900704ac45843958f122f6c4018394917716b41704377990e0ddc3f247bb87620ecc06540d78056035a24cc69b0e121262385cf39121d1a9638584c10e910f5e2158bdd117504ae0958912875718ac4e189fd1ae50b7e18885790a3a1ee43dd884d05bd0a4628e86a48257241c47f83ab052224cc0958aff1442244447d82a3153e24144808d0b1d4d0eae148893302561b4c57f844d14222d9c1eb89191e7e113401085c316a20d3c18083aa92330f5c3698d911a0e28246e5810b09ce0d5425086fd86163582148c90311fe24cc5928a9f164a0a4437e82a31e1e24cc2208dcb12221c0424386c7179e224444b87bf13fa20345c28747097a18944a08943123125062d685bf1b01246637c86a90d560ff41fd89011212021c18e82f50ad60f2c0b986a304b11bf6095891f0646246422086fc922b263c47d45418a82225a37ec12b12661b1c2438bcf112e20346e5891d160224522a0c843101a15041e542918522240a1ebcead0df90a4614888fe87570eac020805d1c96399a148cb250d9624cc148840708362892148caef054624cc5928291174a2d9c75583d7120a24344a0890a87af2d9c151812109121b2c58c429195de0a8c4998b25182a3aac5ba831f119a2d9c14883d7120a23f401085c316a2364c1a7808706e20eac09b80bc96eb24cc5928c151d5623345ba890a982b110422a8d6d07af2334482890118e60a4479b88a9114e1ffc3fe8d670622242c1eb8ee912122e6e486885b8b1617e41c5885a944b24146c8890092832b045128940963324346c88dcb12022a144848b1905ea20b441789fd13722e6c6c04ba58912034c22084551ada3c44482890112160ebc4a083d7105e2a14775890896eb2d9c48686cb1b221be46e589010ae62a1448482f50a3a0a4447e8d3518cd2c9657f88fe960715dc5924aff931e2bbe09588fa8a8732dc393453d8a7a1a2c2a14a9d91221caa4f4c53104923cba4cbcf25121d25d62508adc834f18ac0d34973862e36324b8c58b05ea3064196496f9b3e35743a3495382220b9204bc0970801250e20d89009283130c747493782f2111249acd130ab124ce09589319b32234a1ebcee907ad24be17d8be0925b203c34c8e74924f0bf429f433b85ea299a14ccc4f14a904ae0958912834f270c4fe85570d32318a0b0c6c9160504ae19d82990256372c7558161126e24d4493892f034e008418e892d1e762c5c49849279d5637346d085bf1265069e7558dcb12820c7c4ab8eab128224c44978dcb126a24dc58b892c82c30a6419d812b1d56372c0b0896f12e225d44b08997003600844a18b1712a637342df81a71b4a25cc42788a518ce249c1218dd0932f0a6419d812b1d5605844ba8971132e37346d085bf15de25ca4cbceab12ea0c7c6e58953132e255c4a149979d5625d44b08dcb12de2c5c4b849759e76264c4a0802106390586095833b0532242c4cb890312ea003400d8021063a240479d841b02c23c424cbcdcd1b42264c2df8f3e92eb0cec09582991b96250418f8957120624146e5890912162c5c48049419b96026479d80bd1d5a0c7437c86ad0d5629541fe803f00b6139c5ba83550619058614c833b1e3204ac6e58f17010e025402289c511fa0a845b386fb12ea15cc0b0896512a225044b382f50716319c60a833292af170c5224161898631346c988a912ae1ffc0b049218b7e24820b0cab702c104ae0958906932702647a4412b825623fa3eac6ef1802318a095c90f02560cec79287d51df2264c48284c30822265a4c9c07d1e891f5609587d5132627a4500c411120927a648284c31e4a265e4668e291221264e09587d5132e01f44c9499780fa04ac3ea833b120a130c4cb801b00423c6c5d2808704ba011403b82cb14b600124cbc12b0faa24142618f25067601dc4cb808712163c84481499785322a723eac33b0532026478c8a6914621f5443ec41d12051f567928903119a2444243870110fa3bfa095c12b11fd0a9e2c18311054d053e27b8f270ddd04ae095814f121e0cec77c8905098623340908c4f0316098c1fa825f01221f5400d8005008a14c478147d58316097c14f826301220fd42088ec5121a28042d781ad1c4a07e448482e50faa2e02095c2990676053c77c818b0256354c4b4808701223afc261818b075e101c1f689e5114a313447e824313d218947108ea4825701f40c58f39132624144818efb09860ebc43f86ef132e24245c0858f121a24040108ec5025638024cbc18b189e27d431289e8847702645898f14829f243c0a786d10da61aac3568299047624247a3890b0aee147404c8f3b07fa098c18784bd02e6156448188cd10a61074791423b829e)) (q (ReplayFast.packedGroup 6 0x279e2048c1a93b31b2469249d78da639da4dbc6c515cd26363738b00834f1b840d343ab8dc20eaa4c3c6e71e25158e2208562930715e453748f58dce23d22ebc70f0bad25963618d34924f1b2449349378dc6359a498c6eb126d24561228e9691cb10fc52b48cb8dc23042442c6e717b921663628d7090931b0c5d8482b8dce344a410c01f1e8111163738444900710c4679479b8b3a3a021ebc4ed07ad1dae04f80448e9b307c28e8dd28e8324142d5c087172d0b660c5896482c30ebc364816105b22022170c2e112150b66188881516ee0b62170c5bf168e0b82227c5ad05c2113c6c743d38bce2ae2171c8b108a639aa08ec82b099d003e01c8277023a243a005c02d001e002c3b5411d807209cc053880311a60414038890d120204744378b3b1a8e347c482890b197e242208ec2dd0072029c13988d300e22eb445d803905ba2eb462782dd0072242c38086c7014e09cc46980711202108c082890d175a200c68589091b9610e44828311023a05cc12f8263053e021c6c089e7172d047648083110afe2c9458d8d8882271b1c2fa82f50e52225c406884319a900e601c891510062e9401c811d131a114c5918e6b1a52044c2d686f90d7a1aa4484890d12220b8c480802107a5126664588fc87a71c042fa8803157222444fe87470c4a30542b542e390062c8c22989091cd624342c58d291972244208ec039122a0474089880319f624344858ba50226047440184531b96200c1e48a851212342c4888a7b05c6170c48042e387922a144848d0b12221b2c4018b3b120a15fc18883ab10120a96204816085330e1c5f0411d80722632089c03905ba24c201cc8030e7e0f244588039022604740c582990f36240214cc18b1c5a108419086c3120a0c6c23e89090b1e34d444089b902c108361048d3e823b044c01c88b1174a200c08e890108a200841068099017a051414c420d8042200c228890b0d861bb427683c9120a0c7c20582e3146625fc484890d0dde18ac6c68d0b10fe220438689fd137223f43a589c513ae000c04180d309310476089890b0d8600e44588ba5064210842c1831d0dde21fc44089cb023a08341528904841b27f440a832110060f241d7831107561d045cb890d0e8e021c3128a6905b224242da8ea9119a2764106411d82261b0c2c184210dde21fc4fe8815064200e44588ba510060f2421d8905075e0c441d58741172e24343a380870c4a0b6448485b5023a08364888c7f0b560f4c33d411d8226200c458843b120a1b0c21085830dde21fc18887411102272c01c89d9041a2332089c03911622e94401873f0792044c0c5811d0e9a252c3cdc4510b5e00846a981ad0122025471282210f362ac4327804506ae0e845ea479b8b5e3284002474d8792200c08e870b03160c846a980990122241418d83af081211f44bc82f51042261c2c5879b0e9a1a640548ec711ed20862d487d19d7a00123cdc321063611f43cd89788e9b27f43a386251d4a146c43a88490e9904762298eaf1c3616b4543831a822700e445888030792044c08e890e84bb097414d411d88a633ec6c88d29150a047418f87d1128a25244a68d0b128d1f466c884530b863aea08ec45315f6026408e86ad1772098a089c113121d1e6e40481608e831a644e187411bd516ae36885b50c2626dc2a643d387360c2216cc9c30a3a268c5a18874854b0264586821394d23a72106c0b51e2d044e190831d007222c440184531b2234a408e811312f6260c093cb1712d504762298afb0d562c32089c90b0e020f2440188b1007236445428cfb174a13b4089896312ee0ebc20483110c5615fc4428cc3196e0eac61885fb0f361f444338891099a276442c82e50cca013409341139a162c5c4b3403991622e944018f3308a634a448886c70e0200e45918e6b0226083446c88e1104216ac4728c6515721aac448889d112e2b0c4fe87d9101a23743a38b850c4a18a43178ca1023a3aa4465411d875e1b1c24a83d305f62f8408e821305c9083608988031e66114c7358b230a9e34a448887010d8e2424480890d127a32ec632858d0bea315435486250c5218bc6048ca1120a0ebc754820d1199044e469832110063ccc2298e6b164634a448887011afa2424486893d0bea315431782a5120a026471782f50e023aa446689d91122227444b8cd113fa1f644068387071e0b94553811312dd0a96486893d1c3900e64858f33100622c42298d2912221b1c01c82a514ee16dc48042a59e6624244808d0b168e243201ccf33100622c42298da514ee15cc6e08321063a1cfc16e83c90d8e00e404c8be9161a136c35c83c315da098404181f105b20a3c50840398e021b1c5d2880309da0a9446e88e5196e0ebc20483110c56221460f8cc30f360eac61885fb114e1f444338891099a1fe44ec885918ce0b9401c8126854b1c043638905121a0ebc20483110c5622143b682a5186217ec2f58be09b4b0c8418e8f331006114c37b86ab161a24246c9cb1712092c8e2298a28925f2c8c445420d892a2764448889d112e27f43ec880d170a083449783d29b23114c6e54d8d983e30045f14d738bce2afa3a0c7410aa928ce2e08a32841b04741064d0b8aea342a4ecc6c713b134d621086ee9a270ebc2048e309a1717d44424cb78e021b1c2bf8c1f110a228c2fd85eb13961e44639c47f0e55) (ReplayFast.packedGroup 6 0x10447984d2b890e29b205bced1016e297a1a6c44b0699342e2448d0a83b3367c0ec865e91bf10fc5d347058e0a237a693c3a3008217043418e3d15e534961198c0d15c63b446ab8a8a9a3b16cc5544d1b8bfa21b250ec70d1439344e5bb89909a1b10f437b4d0b822a13da681c48916592466406891899f712544244cf585de14f242bc2af10ad276e4218cf28e5309fc4ed8728936f29244e589b699e71b142fa858b0a7133b64d383388f431c340db87a086f70dec18640938786024c1ff4c6b891e3192535c6c514d632d2617cc6b0e9e1a7c61748778e1a09fc55a80c1018621da662c9c91205330e2d286411a0529ae3018a6a876b0edc1da8cf507f203ca635cc6b0e9d32fe38d8cec99731b744824cb782e205547524ca78cc622c21b4c2771161072e30281cb06d214f2652c62d02ee156a64cc70d1931325e04c889e83db1d640f685e4991312546624c73875e31ca641c707179531ce24389d8923320c448c46f98b7e1be2633cb451d9931962fe83388e071c0c2f78726958b1b1c4dc89cb1589311e1d186829837000c03f4c15905230460b38dfe8de7130c1f840f5855e09fc07a87488a831b1c30185408c4f189c3794779853e1de242cc58910b13026528853c980b097c5c58ba897bb0a140f681be97ab113469441dd855a09f40ee8746977316a47424bb186aa0d643104ba5886635825bfc35506b2188a5bbca6105491fc636085f90fe12c864e189fd1c8e35fc60f8c6302e60c3c14f84bd164107663a2874b03b235725bac48f1e1926de30189b681fb03f405148b796ea235c13c88b696eb09dc13a88ac8a8b151435d486190c22f8a5b8c1551a3504ae0a28ed102552dae36e83110b0615625abc387071e25ba431c6c9084a2dfa1b2c3650a7118de431863696ab18543424b53903e21546ac475f8d661d7a5a3c247180900a601480da8ecb2b743b2418b83163a8a4f8c9f10596244a49fc93f1221044e2fa858b16aa1a640894b4390de243a592c04505a237ca591c6c71c3d2aee1a88abb06912bce1d18af2963712f469743138c160c4a165c27705952c5e6288c830c1625da07fc0ff05ad2c0600f834a95ff12f44154afb8b7a1bd2573c2cd04bd2b3e30a85b30cf52ace53e861d1bf9178e2be855685970b2c48741ef8bc607bc326478382ea1e0a553cc4711010b2e05380a105952a1e1528d2b105529ee2d28b7094ef178c67f4a258d8e1c1463949f184ee22ca0d9c23f03662ad24a3c947194e14fa4f7c40b12092626360858f082a1bba4c2c90b063224124a3c47f192d250e481803991661b6401c4919882627ba459c00f121d1d361f1830186020d6a171c701165509ce2ba874c801f003c17180a700e209ca007c00f121d215e38680c1098e2acc13f420f95ba03841c0400f801e0b8c05382cb1232241c082820f1a3a215c45948e3880627c423a45f38c0e17cc3fd48df88fe0ec45df400f801e243a1cbc77510020e5a3b2c6150a991bce2918554889f133c3c68824887310e44718599128d10e62bf858111b1003e0078d1f04e70b2c171412582e6391a007c9111212003c17182dd1759003e139800f0872049448044398d9e10cc21c890b1cc6234a21cc6cf0e7e153c6d6831d0eca243446985bf0de50496139800f05c6029c4c2844f1216250c21c86c50bea2ae445d889b11be237441a812516a5113e367890b089e234a4c2cdad0d9e24344b0c9c111a509ce13982e2918709b447d47658d9e10cc1dd8764887310a420b896085c3034c03f400f85c6029c0078919120d003e21c88c31206003c37086e505c223ea463c6c50c062d5a461c90301d6243221cc2e311861cfc45986e11b4e242c21c8e6a918724340758d0c9167003c48148578e7e3b8c07589888fa317041108a8e8f2b18ac2bf85548d2f16743e84687875e10241e742e3921e22c44e48903121e003c37286e10d2a1a1c075873f1162243447d8da71216026422085a505c638bc37c8f3b120e1aac18c83fd12023aa425e841b1a7903ce3008538811f25ac04c88c680c303cc030808e8acb034c04242cb84e6234a075c73f001e1b8437186e50db2243c47d890b1b4e03ac46982cb064222ea165c901159e2892075c273001e1b6437286e10e7e03ac458890f05961b2c47d890b1b4e02642208b6b130a1be2165c4531a51083e21c8d2881d7003c36c86e50dc21cfc45880eb041d0a862b28e62841f243c47d88d312163ac46d340eb91620a8400786e50dc21a4c34886970d0e1cfc10782cb11fa24445ba890b142624242fa858d0f2a1c4472d8b371122227444b86290c5e1f1c3ec884304fe2ad41728c8d01d606ec0268ca48597083c34a86910d0e24445ba88fb1216369c1218af70132110416582c91c5e28a44848ea90bea16344668495177e2cdc764838305de0ca4480831905b33ad41a442a1801e0a8447e829f0dca1b8c370873f14ee215c47d824315ee097c16c88dc90af22cc4618857115929de00782a111fa0a7c16e88b11b321b8c1218af7120900061d780008af7081c2bd49e78d92279a4ecc57913b129be3638d26930f10544c345298daa14a24c1c6e71305175e2f685d6926f101c49b48e58b5e2392000c69500010b7e37382de80170be40054a57881e360a519c6e11b111fc62ba87f08af715ec57f49718d9225c2508c6951911))) (q (q (ReplayFast.packedGroup 6 0x582153c6e1054d0eae37083aa985f1b9c61747298e0e1ca20eec70d03b903d638680f48d231a24348476586aa1d925a9c6e716a538c63708e8e8e9b110c3a64b5d88522d72652c6e71c611bce2c08ca48dc71b8c37947958dc21e52742c5c11d79386e21f8e849933050c70d4af98dca326250ec6e514391c0e3628702959f0e64567499788863b1a095c0410255241e392899689db1b8457c445789da115a22dc4ed08b50536276814c896f13b425b44b389da12ca22fc4ed08bd11662768458874f13b41d344e789da139a272c4ed09c913a627684e8896b13b425a45178a2e241a288c511120d145628a89068a27144c483450f8a1e241a28cc519120d05160a2890682930524483412f825e241a099c133120d04d609a890689a7134c483449f893e241a24ec49d120d126e24d89068a1314244834147828e241a281c503120d10be2178906887710ec4834437886e241a228c451120d142e28589068a0f141c483450d8a1a241a1d2c3a5120d1416282890687430e84483439f873e241a280c501120d13fe27f890689b7136c48344dd89ba241a26bc4d7120d135626a890689b31364483439b8736241a251c4a3120d12ae2558906895312a448344a7894e241a09dc13b120d04fe09f890689fb13f44834447888e241a252c4a5120d114e22989068283050448344438886241a56cc63b15b13166368861d18b13b1e35887150e2e1d326b6c5a51d4635b437d4ec58ac2097a761c70d1bd93afe2138be29d7b08cc5bd448b870a122c27d4bf58b6634745218bf4882f105c6c242278b4a1aa43538d990df5086611382190089268671089a09d7712547864eb1901e1a644de8cf29d5f024444f4ead83e6065a6f2c2471bc937660ca825e977314c40c28bb88d231a4434c8dd89c071c1c35f8e03134e35c2564cacd15913aae78089b711013a962d780211ba1062e0c58df100420c6a751c88d0d5229ea51cc6cd08aa28e2573c24315cd2e2e72f8b8b175e087a74ec16714613a5e72b80449d27045c35d4931812a009a148c3af052224c2747c7010b0217f4103862b18a93a3624a8a6a980f1b1c24a8c0716453a1618c80929d0315c42d0831a9cef19043ab492f841224bc3774e758b5215ba539c43114e539ae1dd83191ae91d3636989bb0e99398e38a852f0c761792608c2330d0114a660885289cb7183c50f4e518b5208cc305863b0cf9392e0d988769c7b3b4405e4e2f8a62091435d4e2d8e2638b260ac44b182938b632085a90eb21d5c33e8ec3021a0b440f38ba905ad38a63868d8c9c43087c00d8bae9c3f2ebc1764d258586349270ec0930105365e368860f14f10eae4e1862b0afa0c446cb83aa9b7736ec404425793ca213c5cb82570ab5343e18185b71bf532862e386f49777063c6508bbb04bd2cee59d890694b329646878768933f0c443738b97133e2c42617c70d055a18cc6174b5d80262d72398c81513861cc270dc231174537fe0aa819481df131c07784f69bfb10c41fd4d3f840e197a693cb0d013210ec7794b018b820e8c58043ab8622160c31588f5010e3a341d54b418b52397c2b64b2f8c8a0b143ae469d8d3a1a8c5a0492d890e1b1c2c582f50bea2cbc496454f8a9e34fa21cc54f087130b62a78d269217153c61641ef8a9e07ba446c88d121532de65b890a97732ee44854cc39986242a625c54f18950c4e189890a8317062c4854ab39566242a53dca7b12151a5e34b890a935726ac48542a18542242a23ec47d121527a64f4890a86ef0ddc48548399072242a61acc35121537de778890a9007200c4854df59c5e242a6aacd55121537ce76c890a922b24544854ad795ae242a4c0c54f130127d64fa890a843f087c4854df19d8a242a57cc54f15f123262a788c89bd7153c7494a839506242a294c5291215158e2b1890a9ba73af448548e591ca242a6e8ced51215373676f890a9b4b3a9448548bb9176242a3cdc79b121502b6056890a95472a8c4854d818a9e3602561cac312153666728890a9a9f153c6a74ac99592242a428c851121536466fb890a8fcb1f944854d479a8e242a6c7cdf5121530ce619890a99ef33dc4854cc99992242a62ccc591215328e651890a994332844854c219842242a575caeb121529ce539890a945328a448541918322242a0c4c1891215159e2b3890a830b0614485418f831e242a18cc3191215190e321890a8ac31584485464b8c96242a323c647121518ee31d890a8a6314c448545c78a9e171a2afc55f1215167e2cf890a900f153c40345a98b52242a2d1c5a3121516b62d6890a8b5f16bc48545c98a9e17222d0c5a11215169e2d3890a832b153c0ca464d8a9e19320cbc54f032d15c62b8890a8adf15bc485456b8ad6242a2b6c56d121515a62b4890a92ff153c4bf46418c82242a29ac54f0a6914be297890a863f153c18f46518a9e19422e2c54f0b890c762a7831c93432684485459d8b3a242a2d2c5a51215172e2a785ca9427284c485492d85ea1b2420d84871bf224b41e54a6194c214f26acc2bd1ab13626304867a9b0708cc2da86848fc30c543f081808247048c27d403993e200e26bec62717c135c62ca8964908b21145954d678216009a6acc71f0eb1044e20481129aaf1c1c7014d3f83ea194269ec0210132237c52f8ed096171c4c161875a887315cc58584389a6b) (ReplayFast.packedGroup 6 0x15cc2c18577121a31fc4808bbd84663a1433e8021151e3ab254bc9fd1cba37b252bc26f11a61b7c208826b04e22a5c68b88b114ae244447f8ec304de234c13888b10dbe10441358a971a2e295c48888ff0cb6202450b8bbc94af0ebc2618701170a121c32d88a914ae202441687ff12020f2c27a8937004216bc5ec4d178dbe09ac1378271120622c446988ff1eca345c4808f6713123c7a7b3c26b11fe21fc4fe8e5d127223f414689109a2f1044002818502ca3a1471288eb121a24245c085f90b1221fc3488d169ecb09c403c88b0952f1b0436189031162234c54b8a30809b013427a41e5975e051c22982ed12621bdc02286ad03ca097a43dc14705d91d9e3b3887a904f1d9c4134f63884e1bba666c6750e79080e1018ccc92e30ebc18889709ec3052409a80451ebf190c0c489f493531b6c2c086c10a3a17e44d48f009787045c2b5413b873e04ec22885188cab109c2c78f0c84d32ebc5e182688c6f1afc276858316e9174e188851d05ea1b2443f8881111220544e18a490fde20ac5cb84450aaa2c44025832d01f2077c2e986550c6d3d762e0839f06a104ae46f809902562952544c18915113d6e2d48e5f1b213d660ef8636999f26e45248cce8d0f225c40686869eaf114c6e54f558da6129439e4f5389b230ac1fd4dcd9b9a3d460488e249e8f071414d4f458c56318c32e84bd0706143a7a0c54d06e219ea0a7c583029d332e09a84db0a2d32fe0f38cbe978317041198bc09407144c1b98516829f12f426c84270242053a43bc4a90e791ed620a84c3054d01265528a03187100c64fe87c70e0217e4103858d19961c443da8e4518be32340e5853d19d61a8434f804918e2002407a8d9f006221dc79d84830e86119a79fc5c71d8937be2fc8dee9e77030c06389b29e6f06dc50c4f31863615a2601cc030d013cbe09a814900893c9e60087448e831d046434f238dba2622790c39f069d3c6e1d285169e332b34111809504c23c5e1328245032914361d2850d1c3d3b861888ee09d9317047644f1589b21d6a789ce7318560c6a77dc49d1df312a41ad4377801e0dda779c45101322bac18c840103223be2498c03f12613b7e04c8147017a313c00e8baf15ed3a3e03e829c9bfb0e7c6874d89873e169c21b83191a1e3bec28c8bb50619343e0a481351d1d309e1de849b10512c761dd83191bfa169c7794a158c7636223eec3bb1dbd1eae3ee87f48b63128c107c49b06b5003e3a086ed0f0e083c48187410dda2c3c00788ff052a1d043768b0f001e1c5c38a86b30da211941ad8d0f11fe23ac4698297119a2c7448085730b62167c48682070f5622c457e86f71e56114a3d5c62b0dc2029c00b826d11f61eac6138b3a8f57241450a831102e6156c3d5819c9a1f1d0439986af1a1d375634b88fe8e8305b43a088fe965319443404741961e083c34bc03912050c0e1318261057e37fa0b6c90f0e2a1c5c1818199052a0d6c107870b161e1c6437f86b30d5e1b4447e89030d2e316425d890d04de23ec0b6873598d222c20b6c16d190a2bb44f78d8c8d2f083c3858303033231a44588b0f0e2e0664480820f12061b642cd826f11f61a5c35986b10e260c743a0890506221cd440a887f12c91a5e14a84650e261c5435986af19ee1a5c18d80991bea001234bc04108ca1a5c327816d0ae11d0657b82c11a4d1cd618e820f12062404210871911fa2c3c36c829508ca1cd439987130e2e1bfc35886b30e4a1d046ff8c8516523634486474180860afc6938741042105b60aa816c965324041318aed010e0c6c5948904990b0a7c155825f11f52e961cd851886070c0c4694b299baa1a5a232c00302d90c0e54d87330d5e1b441818465121d0c0e1818b8c88cb2c3c36c8b2902ce001414a835d041e1c6437f86d111fa240c475890d120210842ca896510fe221c3e389fd174a23ec15584651b02168a5d2c9fd121a240423e8d8107560a7c5a3890488cb2434638823d0556287457c80f51b0209fc2328d9f16ae082c6104b298e661abc2da8233165237ea23ec47d1cbe2c4c18d4adf975e09823c3cd1f121d08e602182388b7306c40fd8177055a18cc3c3420f8b72083c46948d79dea235a107c20f121e362c10786d1153612b44878adf0b721acc14b829502da055460d80b504c60d1613788fa841f1b4454d84ad1e26083c19087150e2e2b7458785b10b3e3c5c5d28f2a841f1c5438b8add1e2a321448086d10e2a1c5c78c800306b612b456f844b068a083c03f4f198e2e1c5456e85b90da22a6c2568adf068a0e040e6816c9e271c5438b8add1e2516e638a871715ba1abc2dc87331bf516e62dc8167034628c43598005116201a41318662990b1c5438b8c849e2f1b442528c7b15bd3c5638b87151e271abc6428dfa9e230e841a44e6188e23982787c62d03fe1992405c41d0d86121c4054f0388762fa277fc3a10292145a77dc319086e0d1a77cc43f09b6011475a83a1069d3bce1cf844309a60c644288301068d3bc65668bc09dd711a423883e29dd30e6c251850e9dcb0e945484ee38b42045c5544edf863237f276cc51300b6143a76ac4d919513b363a689970c161cf2764c39f0d093b1e4b8869f135d3af6287851902020524747c045159a190c3414c1988a2051c28c49478d8a251a1dac6c5076912be3708c18841f12bc10741618dce)) (q (ReplayFast.packedGroup 6 0x67c19f8a4f035a15cc04781a30d860f1c36d86ed0b8a11443fb829f05860adc377887f13fa220c4898c3b158224aa1e7c3a50b89067e0cf8183186d067e46482b705860b045d7829f030e3b4405e8405033e060c04781a30d860f2437683c71226001475488fd00de23343868d8d121a1e1c616831d08ae24044608d270b0618dc2398469079e321c48848c984c2060c30d41a383462324481478788761e1a464ca3102aa383c547433f858238320d1c3c70ae6068c69e85c10b760c7c481844b00f20cfc1a4838311e22324002808f14c60f1c0b287f7053e0adc2768923125224342fc88f911db1b6c2fc862b11e61044476492992fa258c4bb8929082238a2491cabf12fa25dc024892889db1b6c41f8a4913fa2204276888291e30f1c69e831f08960d2403c83a1175e294a464c2c314a50cfe22585bb0ae60bbc19f88c9011e298c69e83c70db623c450086ee91e322045248a67121123260a381ab87c214620d1c1a312022324491808f1e72068c0d586ed078e00140ac816502ce2bb447889550b8a2544692895f0f6a2bbc0a3887b12ba2ebc14b83a512d23262491c08f078e091c0488b131e72297c1328c9112a23b4414f82b712be105405e89230f6a1c343c38d8d12b1232603c88c9000a023c1e386ed02ce1714692891291930f1c18e8e0b1202241403c88c9088e01f44a4800492d7051c43d8f1b175d25260a381ab011e1bb41e3816502ce171443d8baf074a233e5e385189193023c1e38a0b0f6a1b04268453f8e623d6430844ed88221bba05cca5f1c79023e48780b9011e240205cc3c7004234f42e18da11472115418f8a44811f023c04c8a5f03423b4477380bc811f243c27680911c4a13b404a808f016e02e446783c7149e30344648453089a1014043853f12da2524468c3111e162e5a467ca4f1242096c17643f38a3a15e41f9453f811e114c1e38f0712c60bd4364851d0af214fc42388430ee6225c58388cf05160a5c47e8d2b12d5023e27688d10162023a4b6c97d141625da468c0b309d9023e0478baf11ed023e2768095149e024419083c71422023c00288d1151d023e4c58a1109da025452783c7014e372c6068cb700fa0a5c047896d187a257a047c909158a023c2618966996f13b404889c901052b165058dad12d528465b3890e931713b404a8a4f012223dc161825b035a262c1d280a9134314640728bc6931713b40488321078e029c46889c91b961bdc04186cb01ca144c25e808f12da257c543897c811f24240478dad12ce2a1c4ac408f811e2a1c4ae48d1800a059c2e244ed94be3b440d080bd09da243a3c3cbaf0462297c768850d17460734070896889db068422684ed08a506860d0801b175e0992276ca5f1da21e1c1e384ed04662b942df89031cd206b40b988d112da22144be48d1920a2214191897a89db297c768878714d23aa4468817309d92526796895e91a3098c12380828f0f0b0c60681ab19a513b648983c706422414505878712910f3e276831d080a28c422b898b12aa1b0c4b28ea910fe220446889fd1372122450883ce93171b04377887f110227f44dc8a111b56240a4b4c0350c5b0dfc19344d1921a16d448440f986221b9c3e3881513861cc46528b6b0ab603e434c862d04fe1e2406384d0929325244ac888512ed253e0108451017924963778c01187523de1768e01149d220e4b3896d18722492327c46909c9178624a8ac4878f38841b38143007e01046e885ad0ae637346f989a11cbe313c73c8aed04c60a7c161809112d205942988cb70c4a193c1ac85d90bc213ac1e388831cf63a3a441c6d31aaa0f6c39e43c79be6268473d8ea5078e38bc36b88f71106243247bc7391d59220e6d388830e1623dc4c5894f12be23e43778a51132123de38588f711db1bbc43f89fd0e8e1a4438688ec9d5b101475b8512910725e44aa897d125225144b2870d110525a672f895b989e30dc13148f7929625e44b4895b1a2623da1b3cc4f19ed0d8e1b38363065939760a28133008903fe3ab875b17520b440fa80fe9a9b05141d0851697870e8428c41858a6206146ef455382e615cc3128553178512e607284b8982b0e9415c4aa989d6145254bc443073e1462193c3550736145408684ea8547343c28a425590fe205437142519552240454b891104a20a8c47f82ab11fa3c9436f82550e02130c208828b119a123c5b18b751122226c40a883507e20c9c27a4aa9952e24443808251054623fc15588fd08221b7c191890315522424137827111a622c40108ae1121a08cc2e08289148d2aa629b8321152e24443808f2504a2130c20886df0792397408b85a1182a2aa423b85e70e4e09bc12a827111220d3440a8d4c9cbb0f9418f826f04e20d3260acc151a2f09bc4694c15982a2f6613888b0976f112c4144a9784a20a8c155855094af277c47f404d809a13da32dc00f190d154647e828d11fd094626183e504de09c452b831f04a2154434486c11542261c1a645518aa21c0454b89108aa309441f28a57063e09c413784c308221b7c55088a5130e27dc3778577069b240c45888d312020d34484425188221b7c3618bd912221c0432d8bb7075e1b0c52b84c30dbe2a8445188a90ffe31f449b82510aa21ee25ecc6c3152f295c138826f04d6104445888d311fe2f6454b887e97b31b7c12686ef17c6) (q (ReplayFast.packedGroup 6 0x6640068021003602cc4808a8b1bea369c489851d0af20c444598a63082a2624153887f111213244e187ef1346155419786330c620bcc0bf87a90ff502ee05d8167000a01e434b40f98042114479040bb8072016c4898f57121e02ec0b981831cbe001412380911d5e29fc545826111fa011c00d81450a9605bc14f894f080a111c06989010172240c38583af01f224341d2822102d6048456540f986221b745f1887f1386378c07c41218a6e2434268822116a902ee6f28e24807302ec0488e2500b604ac48784110176025404389090242244c0a78045003607f401c8e5f1be206b4486883917020c3c12a41fd80b6048448984c30256243c53184110dba02ec04385730dde21fc40a89fd07da313434d88fd19ba1d24121829f03f9053e02d81211226130c484812b121e298c20886dd017602540488087029e15cc377887f102a27f41f68c4d0d3623f466e8243059207f673c87b50c563d3c480414f80b60f940a780210636240400287b51ba5053e0c3805b07ca2ac40d681f9044208640f3890d11d61fc46d286b71cf1048605d8091029e0484484812b121e298c02d8411017602541f280391cbe062c054890d11d62e042c485f91102221c52487fd0a76083428d86250ad500e600d89090256243c531805b08221b7401c80bb01220f9418f85770dde21fc44389c30ffa0754480844502e602a40d688eb046a2e6a0eac01b08960d3c00281831ccd0486095890f14c6016c20886dd007202ec048857303aa1704486807d000a23343fb816502420a7c49788ea83ab016c095890f08221b7453185730dde2204524887f102a1cfc48480bb012a021c1f2890103aa24340c583110c220fc431284bd098a07f4023853f0ba22afa0fecba90ebe2a2a0eac90100b604ac48784110dba298c2b986ef110e1ff448480bb10b623ac054c091015104ae01c83c900b638cc2268dcf1b421be44848901121a103c1c58bd5122217d45068ea6807302ec048800502ce02ec0488005030602540ea89030072244c1228a8b003624844868047010e24240958a9f1201075605d809103fa096c0ea800483fb02ec0488a5283ab029c05d890300b6101c4878f511286244c48486dd0e16021c12287f702ca0a7c47581d5121a30145dc88d11201075636e8407170216242fc820910fe221c49788150ffa13cc55b414f9752294a095c38b00b6101c1d782f5125a21bc150899f0a3a2dbc2f485f7040636fa05dc0bb14b6186c13040e79022233205dc0bb1cbe060c14f805b033204ac44f8ba911fa011c0b781211e92240c1d784070912039c34586a10d321494291814f07962024409880d0f8e1f643cc8831026e09f4172899909f603040ea8895137e085a0a7c68b0d322d6c488851d1212146c49f82ef02d623ac244840702420f9418f814f05e20d7c48084fb16a22e34418890f18fe27dc5f1414f8a4604840a787d70f960b9409b81fd0343031c0608a18829f1a2c2448407075e36a2073c0bb030604ac5d4816f1e92240c244805b0242006c44f88fd1cbe0f9418f817301ce243c0a7890103423c2448841a1880e39a44868d1f071625c4484414f88aa28e44ab40e780b6240c20383af1752006c16a86e707ca0c7c14f8f39029e24040d080e71116220444487d9137220d417283cb09f60bbc1c18b01069624342b98e4881cf3ce42a28be30ae615dc486890916020e8c11080e6834321344e189b910fe0f2c5f182ef160224320a7cf390dce2dac2c189c310fe151209bc6a10d3209fa095cf49025502ee534895a80b7241404c8a6900b610fc05d831d1cbe2ba205dc90500b6110405d890e8257240c01c8912817704ac482807700b610d448180bb119904ae7a589048177241402d843f12021b5c24481a30d86241401c80990176100c27689130eaa04ac72f85710d6e2bb2095c6db029d02ee48280990425016e482809914d2016c049800480b724146278aed1cbe264c31b809914aa016c09b80bb09da269436b81a314d20c7400283c30f1e211479c86db0f0e04ac2b987530eaa0684341897e908b24146278aed1cbe0c7454f890e8f0f12f436d85451112240c41a841d13fe233231bc4ed120a026405e80210036313c57681871cbe18dc02246d789da241404c843b189e2bb40c38e5f0a962954022894f0c6f043418e8be88a97006c0a280bc8a8b21f437744ed9e9a24121e3c1111af108ee1878e3a834702dc47f41a18b760d442a58544833f0bd4583880f137a299a0b7cea9119905660e2816e824f15d428e86c50bea1c1c422853881cf152434240b98b06240205bc0b70166068205bc19f047602dc05c8091000a067c19f8a4f035a049c2e0816702ca023c0d180e7083a02dc05c8091010e15cc36183c9078e1b6c04187f705160a7c16184ed12522afc48986ef11da21fc4b388151ded049e0cf833f149e06b41e3808f0346039c05b80b9012215cc0b383c90db6020c405829712f6049c4a640e7816e067c19f8a4f035a023c37683c7028e039c0b381590b8a3494316c96b10f613ac2348baf08af0e9428c4159816e02e404881a30792020c0a388f7175e03945e140e7816e30dc05c40b7833e256c05b819f067e293c0d183c9011e1bb40ac816502ce056c31b8e851a4a115c43d850d175e2e8c3168035052e039c36b85151cc213aa31bc167080a) (ReplayFast.packedGroup 6 0x1ba4383823d0f721f044268e3504da18944588759053e2a4412c8143003a358a186c6fb197624042db89090a3a07bc47d85c311a605e43748573121a1bb468686bd0d4e2d0c71985f50536244c35b8487061a23f4383823d0e4e224444b89c310ea210c6468db319c90c365af8d58853705e46da829a83df24344808d2912221bec2b98cbb0b8616dc4698ce7121217d437b86ad0d4e1aac719830d03de244c380857b17fe23ac44882930a8b1c9c24a88cc83df147448685f50586299478a875b15ee2d1c0f78487097a137c45885450672107c47e889b0e0e20d43888d9b19350c3648686fb0b8634a42db89090dee1b3c35386ad063e232c48982c314ca32443ad825f03e6042c02281950c9a000c1ab835901460c342728eb51e21232e6d68910831b38cc4f888ff0d9a24243768b430d561ab419084230f560c747a983fb07fe1bec48984db013a171c3808acd113e097c104818d0009227e17a86cb0d9e0afc5d78f2f074a146423b88cf19c20a4c2f389b11651204e3d58c2a87a31fa44dc8a49160a03cc1e847ab8dda2d0c71986cd121224b448683210d9e1a9c35487ab11a62d9c2df889f11a2232a2a0c7010836121c2a047ab8d9a24242c986ed168638cc20d84870f56204c46648d18dda2d0c71986cd121224b448683210d4e1aa41198b670b7e227c6cc8e57100e2b8c72048cb88b2232c6cc48cf979623aa44fc6ed168638cc3668909125a243408286ed1686244c71986cd121224b448685bf1d963d0a409c6ed168638cc366890910263cd448948138dda2d0c71986cd121224b448686ad03321f4c4588d6d1c661b34484841b090e0bd444f83cc8fa7106c00b811b160e28fc4098c910eee1f4a465c6cd121238cc2028c2b087a121c48085790f56232646688c5960e227e40789bd07e51eae36689091c66034c14588fd1906326a0f5cb8f037e07ac2b54217862215d428e82f5042e25c2000c51d05ea0bec00045518aa2244217fc7ab05fd221654d8f54910710bc4ee487d8d82163c5e2485b89823542031c06307dd174631e85d11951211645d88fa90731c3413f81b31e750cee17a8421079a203c4de833a8faf3b041d347cb8a62063c65180a88f53082c55e479384a223ea3c3c29f05d91d7e2ff865c8ea723ec12889048e630a5c47f47038852109c46246f9871e199a375c7570eb20b1c27246d7949e2dea35bc43709b23c5477f8a908cb308f4155870d04fe315c50e4657891e2cb231bc65311de170433e43b58d3e0ed22fbc4a51bfa2a5a2f4c443184d0a1631e85e5050a1d622efc7030e4e18043fd43f1885e0fc2296c52d04921aea2e8c759021a13921d9c143046e017a079c69f076603cc4a3436d8b1e3d8c1b68880809f197c027865c8b8b166c4b244ef801e13ba2acced1042b3ad446f405b875e114402089cd00b5048672f85af0241013e02782148a97091474d41259cf2049412f454584860b0c51e8a8c8a7f2cbc79785148a4b05cc6078e5e8a13063c29885a71bbd13ce1cf850e830b16bc0c244ef8da23a4a268c7010cae344223ec4890bbd0fc60a084a71ac21bf41b88518879f31ec37b42e5858630346dc8acd09ba3a1a164cb7310d10a86785882b097a1d5c3128d650aaa13bc6e3429b82f217d42c687011196331c4e1884f08ee219c4528f44811b0c4420d84870d8e319c17b82f1011a2a7212ec2c30eb61d74359871b17ee1932046c6eb102a270c3988b870ab202345a5425b89421c5c1de89d684ab225c42189b484330ebc20384c31865085e74489ae80631b141718891113a225c3db88430061084e016802b047a392a106c2c314ca1d7438e84e484133cbc17640fd8d720efc1dd80fd04c1080e32c8ce083fb052417641d5862218ac3a788a9114e1ffc3fc83eb0d3e1e520d5c50905d906964e78d5683172dfc275417f85da050414e416b82361e4c5b1414f820611d2095c707034904861608baf149e2e2207cc47d1c4902ee1148db0816b170407c40b389aa127428a40a9863615c202dc0451d6a051478880bd061e16aa01cc039025602d402d80a90a95016e01c80bb0166016c48183af150a2424202845308a2243c48086dd1b5626e44408988816b00e40958145003600fc05d80a70166250c489805b120624241f28121121a062c11083a5063e017c1bd8b01120204cc02d80b5110a29a400281731bc904ce0a289a0824323ac02d83e5007202ec48480b3120604ac0908a85029e243c2c48132829f114c6948e711222044c48041338bf20f942058b811102221c52487fd0a72083428d851d0c4a397c6d2412b814e02cc4a18913189e2a2a090c01b05de0bd4480845107422aea059c0bb0072016c1f2807900fa0014059812101620594095813302d6053c376817f063e111c46782350b8a06ac1a4417f87420f3a0b5c9c9121d053e05d8a6300b60f94099831f025602cc03c800502ca23ac0c18909035a075411a8901121a10546f78be2826704ac0598079000a048404a816511d6060c03e8039088e02ec484805b07ca2fb46f885311b4a243c48686250dba16242fc820d10d221ac52489f7131224041d085af19ea0d42095c079000a048404a816500fa011405b89c5053504860598079000a01f401c8447016e152c05e8133008a059412e40b380f2001412281510176242402d83e5049a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31ec21988d3120a09b4373831111f636e41768bf9041a1894322855517a621344668a49139632d4475828916ca23f22e3c5631162049c0958901051e23fc1508ae51212171c482881318561bd44e0848711a619c417685d10082010c72b814d0dfe034c5358c9a8ce32b343388edc8ba3234c1768a3717a623ec4668deb0d661f4a2e3c3c90ac6049c095828f11fe0f9422c85c711a62ce41198e570411171e1e4856302560f9422c8901051e23fc1508ae512120bd44588ce704da34dc47d882b05ca12f45978f2e8ac72b940958901051e23fc1508909080a11342208453120631cc482412795ca339c0958901051e23fc150890905860af447d88fd0e0e08f42b188b10882114c66289050f56049c4b04563851e23fc16188fb0ac638cc2e34563851e23fc16188fb057a23f411e870715ca339c0958901054224242028563120a204c2e3c9c1146d158e1d782de82572b9414788ff080a1bb4224843d1a9616f457d8e73120622c469086a71686395c2b18e4107461a14341812b0eb60b0c461807111a504ae2f3803f120a1d5427282ed16fe04f414488cd025623f22b1c6ed15f62d0c3538ae508922a142de828f11fe0a84484822d046e2b3411988eb1522234c301875b0eb2042c3128cd3138e23ea150c88d0b4a1aa43538e571b1e2b246cc428f8abe158c147831b1d450a3e2b189010abe24145728909080a1bb4373851d062215e415088d313823a2c35e86a7168638cc45883af05ea114c4768487051e36ec1e545639a960a42150c2a1059622c2150cae51212102422684530542240c37f8cd68abf11041484545845a23aa204c86f12c2244438982a115ca2422150c537011e099c2028455089a11044808903150a24146b683af05ea164c28e83110dce0a82168c91108523a2c469801705a2240c4f888ff182e1fa4447830f19860fce1f988470ee60ffe58389de85a32444389886f059623fc1ff82d1080f12b45b643ff8e261cfc678826d11f63a4437a42d186b628842e841e58a6e079447f8267052327c4458426788a6023a0f2c1e518f6240c6158905075e14dc5428405122236ac113c80f137a26443e141e590de1bda089c07b1225023e37b86a7022624240f786ed011e23fc459891303ca23b41668879051d0796089808f11fe24240f78e330d560c840f2831d161a364a0f2c6ed1166244c01c86fb0ae638cc5a186ab0d5a1af40f785a50ac62b5c486893d120a05142fa83af081223c423b85190706199c3b78868811f044c37d86a70d5a07bc19086ed011e1eac0a381e5058629941728f3e83cb044c0f783210f561bb404781e50df615cc7198b430d5624244898701044e0c742e38b0d046e241443d8409113d089e3768b430e02023c46981ef0f561bec2b98e330d561ab435e85a50ac60b44486890511fa23c40188c9c822724240f786ed11f61bdc35e86a7168638cc17a811311fe1eac0a386fb0ae6089c48685f504ce16b414882d111fa232c2fa814705ea225c1ff89130e5e11dc28984d911e624121ffc8a5112e1b941558b850e4e12f423b851285a3234c48685f5028e0a2447589911086225c43587271a3611dc1c18518852317d417a86990e021c1c679891311fa210c15e886b0eb20bb431281f90cbd099e484890d0bea051c19085c71622210c44b82670e021c1c48988fd057a1d6c17684dd149d099e2fa840705161512113c8fb022623fc0f787ab0df638cc17a86ed16861aac35e8b670b4a234c11382d105120a2c48988eb119a1c04746422791f61bec2d28b6711a605e40f78321063a23f4383823d024e24147a983ff1226021c64587c114920fca093c6e90521044e0f78e3305ea1bb45a186ab0d7a0c84459891311de044c47e8707047a049c4868227063a3d4c48283af08120b7a093c12704ce234c2d686fa822723bc0f786ed1166244c71982f516861aac35382d1121a157c08989048abf1bb4459891303de0c8426c8f530eae0c742af86fa91e70a942fa858b14c123c620483af05ea0f2c7588df885a338cc35386a90d7a07bc19082d1097a136426e890506362c941d7840914f60e940a28ca50a32205c23b8dc485a31a9c3ad82cf05a2397478d48ef83de1bb445989131c660bd45a186ab0d4e1af4190892d090e106c48688ed051e12f473b87570af20c7428e86e90c4a0fec4828311075e371c2aa48ed8dda2d0c71988fd0e0e335a147c6ed168638cc4598913125a243420d848705ea2d1441789ff119a0a3c4758603173a35b2468c28911d5233e01f81311acd232e421853c90970eec5ff47d99d4e240a2e1c48f1d4d101e70a88fc83df1bdc37681ef11fe22cc48989010d9a2d0c48489f111621bec2b98cbb0b8616f4469893d121a17d420388fd1b2a2b9c64b8ad502e6241431286e7109638d2203c6fb0dda07bc47f88b30d5a1a9c5a186cd121227c44588cbb120216f42e188d3127a101c00e890d0bea15cc35e89130e0e049c1338b2b19d22cdc17788fb113a18941c187d90eb2361c14f895311bd101e4598913080e01141338edb11f5101e45989131a0a394c6ca41e783ce1d620f7c90119fa07ba186c04d03c20e5214dc407079507be0f788fb12021bec65d830d120a1bdc37d85b71212170c469890d0dda1af43538b431c6617d414d83af1226232c47e82bd16be1d62465c51d02f2) (ReplayFast.packedGroup 6 0x22c412e808d11fe049c48680a1042e10142af844d08a6241448183af14262424542892d05ea24444378d4711a62934475871307163cf41e58d69101e12f43fe87570c4a3aca10bca29011d028603888b10142342404740a1824e243403888b104ba15fc04688ff080a157c2268453120a240c1c580a1075e0c4437386cb0e26085c68f88d3127a089c40a89c3051e20ac5c386f30c4e1a2c25e84c50eae1894759876d10d228644dc8822842f240c4848a85042d089e3898867044e3a245ca425d920211540f740a180e222c46628127121a244404688ff00e222c449689090d9a347c469893d01422bf44824227871620b443384f517323aca050c911090e106c486857f07160ebc18886e70ee212f4050875b0eae07d4312864d1d661db46a285cf10ce21a434c89c313961bcc6478dbe81431b9c20d838b075e244424383110ee212fc26286c70afe1c7c38d871d11fa0d6c6958b3506ba224444b85eb13861fac3c886f31ab61e02046c0711162049c48689c91206028468f86cd1472284c46984390dee2bf4480840508a624141c583af06221b9c11386ff0e2624442438771097a097447d81790119089e03888b10142284c3668afd120a1b9c51c89010622272448183af024e243437b84530716101411389110d8e121c3b884bd0eb60af447e86871a55089e03888b10142284c3668afd120a1b9c51c890106221bdc2298405024e243468f843911a627244818295142e23ac11382f1054a0b4434582e50c9a0b1458d875a85cb1a2c48286e706222c6c3ab42d1921a081c3738311051e1f9c4338d5b05a229943ab88fb097a05e449a882a85a31b9c188838b0c4a1934330855503a617b44298dbf0ffe20aa152c35706b2365c14b84b2851f1b9c18888151386338c415422786220ebc1c58b6f17be12f43f387e90eae2c2c4e189b90c4a23ec4f083ca814301c445889c91206049c4868909011e2a14133840508aa11044808905125a0bd41d78911142e089c1e54071825601c40f780a10f561bda050c0a1120a01c40f7812b024e243437684d9051e240c21182a50eb62a440a48ed90a2e11dc1c182d10d7a1aac3668b431ea62424187858b05ea17d476342d180e21bda152c0710d4e1bda147c0a1120a136403881ef064204ac05386cf1a0e0eec18e83fd14520fc474c40a180e20284598420d936e21a2050c071041a028437d85ad147d083605088fb00e207bc1368cbd11a6205c68f80731211028603881ef0256049c48686ed0dee0b0c35686a70d9a2d0c37d825f14ca24242fa817313061582038c12b024e24340388c7b1ce630ac4818901120a028447d820d0d9a284c12e84bd0a0613f426e84d51056303440b87bd1372272c475828f1222314453c428f8d8e2c8c144c8cd0516355c47e420d8256028447d82c300e230ac4828e73120231ec4818405024e242403988170fd208344698017111e0c44144875d0eb63a1c3598ec4851304ac05088fb00e230ac7398901120a049c4868c7b1206242428184dd181a1ef468988ea841b22ec57f8bf28143029c12680a1147d01ce4dc82a480e30834480843d00e232ec0398a4b147d01ce09580a7155901c61068901087a029c038812b014e049c1448a3f058609743a8828f09ca0d643268d0514ba097c03980a2851f0b0c021810b1e2e3242144c8d30256049c147420d8256049c4868289041a242468f88d3040e326c093890d041a242409582891a3e234c10388eb052a24441c584050236195c247882f14b2272c5098311120a10cc4818cad1c9d0836144812b0f56049c486838b080a162c1688d4711a6081c475820d0c4a0a4c46682e5052a2442172c5f50cae310432e420d824e2434144812b0f560b446a388d3040e23ac00b820d0866240c496847d18a62442106c28902561eac6a381f9041a28fa168c1270a6e04ac3d583211d163282150c10105d908366068bf904190a2605382890142234a144c127121a0e2c2028599002e0a2448482d110d60a843f58d850666241417a843312050b461448909002e049c486859902560e2c172891105a2240c23e89de85a310cc16842e58bea2e52168c73f0e26157433086250dd60d541ac8cf1052a1882150c2891212005c093890d0b3204ac3d5838b080a21cc43587af0fd60ccc17a890308660a84168891105ca128425686eb0c8e0d6a172c017033229e414a8bb1033a28fc0b982c31616099408584e485a304ac14488691396049c486859912122cac4db87070597393c47542a19212049c486838b0dfe1c4c66889108513284c093890d051221ac3f5876910e220d443489cb02560e2c2028311120a10cc48182a112221b1c24384f5097a0b2c3ad86ff0e550b2e0cc82c3147d0a86486886b0fd61da418889050e2606641368deb11f50a26093890d05120a843128d408543284c09580a7064211640cc8127147e299412e86b307ee3242144c3210256049c4868433063635043128289051f09b447d8a65041a36dc12e4289822e167c2b4412b859623fa093c1271b82023c4588e8b024e370404788b103de234c37b86a713e223fc3d58e570511049e5728909051e23fc0958901024e244420487131cd222c472b88d305a20a26797826d05ca23ea093c28f11fe0a845728909025624042bc851d19ce049c2b188b10b8e38cc48186f51382)) (q (ReplayFast.packedGroup 6 0x287c2ed807f00da20ea038c017121e24444f888ff1e4a10944818419120a0eec2168901085610140388073121a0e7c6658acd0112179c764808d84f2234a044cdd7157101ce38082e317fe2242038c017121e1064482842d120227c447f8663015a31a2033c017121e15dc58e8589121901360f0804d0f01005e0468067121a22340468071020a0284039890905ea1b2404788b1084601c4033890d031616fc46980170a3a15e40468b090622044a038c089120a01cc48480a100e2244c37688b311fe288448180af11d60a4c46440af80e6242405086ed00e2244c45988ff0a820fcc4884089811e22c4050842900ce24340c585bf11a6005c03989090a3a15e403889130dc21bb445988ff098609b418888fb015e32945c386e30d460edc043808902f22a3422288fd10aa214c61787ef16ba0cbc3c4878105f20bcc3fd87610372054a057c08f01420234033890d0dda01c448988b311fe22c40c585bf11a609b447d83110852005c03989090a3a15e4370881f102e206c3cc8a490fda1fe45ae832f088a155417c82f302e605d40ef8631036a23f4057822d159a19dc47580e907ea32d43c08a190d66244439887610e7a2334064847702360362057c07112261bb445988ff0142023c4588067121a062c2df88d304da23ec039890910361fe42228173036a23f43868179002e10a44f288a5103e1ddc057811105da0a7c550408f80e2244c0398909014202341338afd011e1134482890306223c2c49b418b811a1bd2093c29f170903ce24386c70e5501ce0338ae51219019e0338a13014202343768071122622cc47f80f300ce351c46985991212099c0f288b10e02339c2fa80170dee10146158c7b120a369c48188f1180e0bd40398477092211fc46688170fd221a4451814106660e0c1c78515097a2adc04481d880cf03cc050808d00e2244c03389090dee30ac63d890513ce240a033c0f3011a019c082c3cf1205019e23d8071122606340ce890501420414458806712220c44380857f04da049c47d8179031628ca0cec0f3011a2cea0c6c067122201c44898701014203cc0468c6311521ffc415811396762412033c10511620284211857f00e2244c31586e101e61bb445988ff022630ac4828311075e347c469801704da23ec14688fd0e1a06346528b5303aa30bc40d82af0fda1fe420b832f0ab61e54313835f071e0bdc0ba81790d4228643c087610192019a0c6c0a1020a22c407981131856241468f88d304da23ec3768071122622cc47f828d11fa0c442bf862b0dc2049c0bc855b0ff2062c4538c388317021c14f836082f3021c0b98d52824f005c18884230afe18ac3708611172e26343f3881b02ee105c19787f906be0e3c6be4113811a1bda082c0f3011a114c37b40f38ca602841908071122603cc45881131e5611040478dcb01e622c4038891301420c8432981131e561104047831d0126041438086ed116623fc04688d3024e240c68383bb1c16282425e88cf11f6021c63184e7000a05e445584730f8a14b424c412781e622c4038891301420c8432981131e56110431586e1063a0414380838b0836121c51384bd07f60eb46e185fb0bd608041648d408227041407988b10142284c4e48909125a240a082c6ed00e2244c45988ff01e622c40508321011a244457e8b931a8e284c4e488d31212240c52687c281e701c408940a19202028448485b713a902863768071122622cc47f80a112223b0c050891103de240422489030d9210f448283af1ce601c448984c304ba22c437688b311fe03cc47d8805102e26e461f89de81e701c448981ef1202112448186c9087a24141d78e730986369c04686f5197616f428e890d19b239b463140a183de240421e89050892240c12e88b11ce6023403889130e0210342fa8afb12190236376807112262d0c719808d120207bc21e8f431ce5023604680f311a60284082890c814303cc46986ed00e2244c45988ff014238cc04688b108461b3448482f506422d0c38086a90d7a17d464488cd051623f470a88450b5a1bec4098f13120a15b4039808b02e61f0464540f38dda01c448988b311fe0284719808d1162108c366890905ea2d0c38086a90b26005c0c686f110263c4c4828da701e611dc24a88cd0282049c4868073109a1fa44518b27066615a41c1862513da1452093c0a10dda01c448988b311fe2d0c71980f3092a23340a08477031a204c48286f1011a1b3448486cb024e0bb41498b8311f60b04286851503161a12093c59305ea08b4475860316ee14f2079c6ed00e2244c45988ff031a204c48280a11e261bc404688b1002e1b3448485931c66108c17a8b430e021aa435e80f3024e0a3c1c187ad0fd2243444783110ada05cc10181f90339063604688b1002e1b34484859303321bb40388913116623fc0508e3308462d0c35e86fb042e049c3f4888f044e2414147890d0b4a06345c188fa851f0bd438085f51bf21c9c34f89db112d089e719808d1162108c03889130dda2d0c38086cd12120ebc18885a51bf22432093c59308460bd44dc8a49160a049a079c0170b26108c17a8bcd06661fa44dc8a49160a03ca10bc0170b26108c17a8477092a23340a0851907060f44199412781e60f2a050c07112261bb445987ab11fd023636686ed00e2244c45988ff04ba1eac133407180e2) (ReplayFast.packedGroup 6 0x3be407f812b02761c4c00b8c870a7e079426e8acd008a1a0434286410eaa2b8c2e4413b81fe1c4c7aa8157028a04ac797817d0a7e04ec26e8acd1d92234a0bec14501fe04ac79780b301023be20a2c0ff074a2a44389814482af22c400b88ae828b382426e8e968277005c29f851909b21172095c22317d503fe389813b028a03fc254839b174a055c72e812a81ff020407f835a82af19140f3868081ff04ec38980fe828b04ec3898e1901ff135424e85131db203fa09dc13b09aa38640a2812b825622c20a2c8ff028a38b400b8f32828b04ec27e8a790e4a24fc3898f55120604ec26c8451120a12f4543890082771c4c09d85070eae19ac0be413b91fe04ec04089f11162051477d85148277020477d871301fe1452040c7130c7a1d5c389860b0c7a3b5400b84dd03da2b6c3408cbf0442011402a808109fa055c18985e5063e14ac09d415789ba18f430581ed0e2611343ac8157087904ee1a485c8810318f430581ed0d0213743898cbf04422b342268adb1eaa3b5400b8c8714f21aa42f28759050a10f416b8f4700061f2c2e4813b010107b626e860b0e2613fc1d28a79008a1aa40f6434987c20d222cfc017121d166637288fa8143028447d4593916624ea2c3c6bf1aae165453a416b863a37d200cc01902d515fe202840b1dbe23722bccacd10f5095e20586df04ad0f3640c83ea865712242f08bbf105e220434a84fb0dde0cac1e6456d882224922b1c6410a59157e1e480d30a6e020c2aec00302b1150628d851d1681029600d80a4809f03ec027452d8a32312428b452796c63a9a187c49d061d149601084228a47170421145039da2310a145c28b119901de03b88cc898f081c2fe84c689a30e2c0bc440f881e38e20a0c1411199131e2cc8b94898b164475544bf8b1e3d8a253c6d918e112661dd8a7289171b6438086250c861d1c14f820888fb0b9407c405b807e016a23dc707177d11ce1cd8b5486ab08cc2da80250411032e06587970f010c2e1f1830b06aa0e6c7748d230a3111960a38931159a18b20d6c5871a91062e0c581ac88b3000c1238dd888ab2bcc72a8b0087c30f846bb437992323302000c2fd000107ae1bc837d07c507160e281ea817702ec4754453838a2ec20bfc1c502fd04ce0e28132889b300c4754239838a08e2224c1c508c911063cd88ea887b07145ee4439838a29da219c1c519fd10b63de88ea885307145c74423838a291a10ec21d11d5086e10d88ea806b071401a41d183a223aa20dc1c50c45089611288ea8067071401941c1838a07020dfc1c5037d05c60e28170838707140e1429d838a0a7220cc60d11d5073e0e788ea839b07344754229845223aa115c22b11d5105e210858f05ea2e7c4b244138876144a206c1f50c99102628b851306e60ea21f9c7a31c8d0fc618c8c34830b386c0c2800482cb059447543d18d861b643778881137231721e7c6d90c5615f411343cb8e12324a1dbc067116103ce38380f287630e7c2d98684875b39745d243a78bce187c32f820711d50e462c7896505ea2a9a1c7c5f910d90d862be84c30e1a1f5219ac9fb0a490cce2c4899114a22592187c4d30a250b96090821e85c7082c37c42d1873e169c68742c98b6a1df20bec17d14f10a9630a8f40845f08bc4754295888620a2149c61711d5076e33381db0cb905f6135828f002e243c3538e770e4a24fc2bb86d312061b6c3ad829f0eae189454882bd046e2c2c47e88fb0526240421082f50cc609bc45888d3100e050c00d866f0e720a5429f848902fa20241ea417d91d6017c11e804701a614743e389c30aae05f44ec80350d360ec41ae827f04fa030479b42938d4e1d6c5858e7711f6005c487866304de22c446985c1100d0a3e466826d852e09ae12e88fe84cf1b6c581408f873e023a12ec017121e09dc4588017121e09ac77a822d807223ea113cf270ddd085e13588fe82531e143ce8128834f1604315838b07220e2440a89c313fa216c10b81a70e961d140bb86990d361c246ae85550f2202bc3ef42178b0218ac1c583910712130c26389d30a462f6c0eb86f280cb094421382ab047a1b6438386bf179e3c34448889b0b0616543e389fd106a06cc13e827f01ea1a943a381dd036e1fcc31a848b10be217443285270f2e1e2443a811f0f7601943c64203873e114468781e508d2145a100c7410fca25d41bb41ef916623fa0f2c39f18310766380811b0986104c71341d59a1e1a1428a84d7159905a60b488ea814b310c05241b9840e2c620cec5f509a1065e3418d43031b0e9c733804100ae062e547819682f317f468d8a070671044e2fe865e820b148c2eb40f78db23ca453840c98b2a3d8a057c4c501ed028600b898f11fd023e72e8516811324242c7890080e708f41558ab480e310bc4254067880a005c487842b083224142128903085a240403880a701121b4c4cb84a50e7a179c48280731226396448480671ac20bbc00b890f14c60eec1878985066a1474287853909a620fc76689c31afe2432044c6d3132e0eec1fd8a091aea134c74c8c4f0e9a288c40840738da612946b084d913ba0cd42874071802e243c2168901084a240c20c8905085627c447f807112261adc38d871d06b6128c5784071802e243c2128903083224141dd842d120210ac20280a700e224242f48829094e128c1ad827911a6))) (q (q (ReplayFast.packedGroup 6 0x2c9c4f989888443005c340867b0442172206dc0591219036626a8912813f027c26d83fc805b036406d802d1e750a5e069829c850b1b541ab87648503042c05e41038daa17a422183050b662b4c1ad87650d6a040a13bc4d9122509b601082330a45032e24886070e4d0186314811280330774065827e80131c0421284870e56226c41a86d9112227f40778897101a22743cc87c704f232c46ee811b0d460cac06c80db03ba0184004801884c71f5c33d424186f60d2a11fc64303e215ba10ec5f1123508665d782e7074a1a12108c3a31dad075636a8a830c8618ec7978add093607541d2804509ae0f7c28941fd860a1b5408b844109762b4c1ad88b1077a1b545db88fb08da152c77641f78dda2444480890d127e316400787410f860a5c77684b302aa11ac5758e2f0ea5079e10c88091091070e47d8251130905f62848e1b000905b636187071d7505866288f5482af02646fa8a308297136c022413789a6385a081c6d509460c1a07fc1910ad502fe35f8bce810b134c20940818c8619f203fc1c303ed0166136807f010a167c13580590e2e127439281370e7a1aac0408acd04660b9c26b88d308ea09bc081821111f5020602c8717093a1cf435586a901660204489826b01fe23f438680bf0876241403f89031b4e10140a3835910f60a7c0a581570d0a1a0428a862503ea153c25e874f05b6158445482630ffe2f220abc26b10f602044898059093a03fc47e870d017e10ec482807f12060ebc0f28901002e1d04484831b080a1c2c1d2850d008a23ec0fa81f1047a0b7c2b8414b89ae278a09bc059093a09ac00b874112120794480858f017e10ec482807f1206179c03e40ff851a09aa05fc26b051a005c02c849d0e8209ac03f814703ca0c3c28984d7159a14641d2859f008a0c6c3858081122621ec15f81f503e2242448188fd120a240447d870d08160ebc11e826f05be39d4469407f84d6005c02c849d0e8201fc0f2844704b501fe2cf801700b212743a0826b11620a5c3698359017e0e7c2218a970a1e0b4460d807f0a6a01b473040bf802e016424e87410e2e09ac04089130db20a347aa85e704b610bc05f89091202262448240bf8636298c1de871710fe22043e389fd1492242447e89010cb2163c47d853b0a820232005c6a1048208fc005876281631c3423081b30e9212f43e780bf04fe04dc14082410a7206dc1fc407d85ea14f442387731481016607f80591c8605840ab80ff1c32052c7aa871900fa39747a3821c80b3055c0b08059134a38640a584a5016602c412f82610322337a0b0c08101fe38640a584a5110a0e6c05985190a2a111c21784eb064e042c1308e4282af020448980ff1c32052c2528885073602c400b85930d0a1a042d48643116e111c1d6414b81fe0582058c081002e03fc0588741094a052a058c0ff02ae02c407f835b0c32037c0b0c0810297375448940df932e3d52058c0811226005c07f8593063a055c1ad8efb0c32058448186d31eaa1ac4058830b088e22c406f82770e61037e18e80ff0102055c1ad8efb0c32005c0b089031eaa1ac405887190736353c2e48f4704521a0432880410086052a058c42f14122e9406f80b11d31052e36980ff01020c2c223814b1551058607f808112260f246ea41578102244c3058357110a375207fc59f01fe05840ab858511a5055e07f816102fa15cc00b81e70da205b4559837702ae0d6a0f3c161002e36f407f417d8ae6005c252874102fa17dc74f88d90b1e23820bec5770b0a23820b0c0ff002e194c0b084a50e8205f42c18577162e04ac4a2417d846603fc2b98e51190205f20b0c1611ca232040b08e51046603fc2b9817d8d0a0e6c1ad4161846603fc2b986530b0615dc58b812b0d0a25141cd817d06b503fe07f860b0e2a3d542cf828d03ce22c414282d7025605f47aa812b192a08cc04089130db2005c48188fd12022424386833b08ee02cc3318161120a09a41d2814903fa1a0428a8519053e189425e83f70e9e0cd413142d791620b2600b8c68850b005c7288c6883cf03fc0f38e510f86182c38a83571eaa055c6fb817083cf051c07f82970f86182c38a8f5506ae079c21d8285073e332c56686810c7e011401a8836850b0c7470e41ed89260dba0f3c0ff0c161c547aa890301fe182c38a8f55002e1c2c14b859f0f86079c05b88d3050a2404482808108ca051c1ab89130ca607b4566857909d614345d785150d0211dc3128047006a017c006831108161b644248d2f1012203c26689c30fda156c197833102ee0bc41cb41ed816e07b2142c0b7028e0a5c30587151eaa02041cf84510a5a07b6021833f147606520f3c7c3052e233430587151eaa0d140f388d5122e04ac0be855f1239079e04089130c161c547aa80170e160d1416e872503ce234c2a8890502561c3411e840b075e05f448082df1211079e30587151eaa240a0bec60b06ae14ac36882c882af0e7c2d38ad8825708cc76440ff8b3e03fc640835b095202cc0958c9e828b09f413f81b1034104ee0fc8de6825712a41cd8081028e2e9428a843b09d60c9c0858261068903fe6408081002e0d6c254839b11a608cc34286810b52153c32881f310f622c4059825f0cc502ce35686b30e79020604080b309aa3862059c0b301fe14fc7728e0881671cec040c14501fe04ec0a380810166) (ReplayFast.packedGroup 6 0xb1c56682c5008a177c10082c30ada19f46a186830c161cdc02b835b08e2137c18d856f00a2108c0c9400d801a169c14687c300463a5401f80530b4e328c1ad852f038a0b7a029c05906b621440e9403f80461f0c146800d0b4e0d6401f8acd0bbe1a0c02280530b4e02cc0c4856f066e0c2a059c59f00ff0d1446940538322328c15f807e807f1c5c0ae8059002e00fc0848053078202cc0e980950e6900fe01f805902be0f040a78baf03a5057e006871702ba302c0df814f804600342d38059029e057a0dfc4e11545057e0e98d6b0ad1053e00680590632074c627805904c2074a059c00d002e2e2c3bd8ca680a7042c0a7402382ba008c335800d073218ec32d89df0f86014c2ae808280a71b4c54c873c804718ec0ae89df001a016401186190e6619b402980b306b60ef41708e1700d212642748c0b054102ce02980230cda1ccc30c86430c7605744ef87c3001a3b4401a835b106e0ef40228c0b05d9014e006801700a62e2c05985671d0a329a059c00d00a6008c33687330c32190c31d815d0cb61f0c2d38059002e388c11a852501660d6a029c017004619b439986190c8618ec0ae865b051a00342d380590e4a0d6c0af81bf03860aec0298e550695070e01f8ed11d6a090402f41bf802e00340ae8643004619b418c87351da20bb414f859f002e1c2c32d828d00b223f416884131209057e022815f0632159c0e9833f0e69057e71180b31da210fc70f81d28167011422d83c109c2057c47140238c8618ec0ae865b13be1f0c146800d0b4e0164392821101661a141c8804505d606fc01181c31c460aec67b843f03a5008e00685a70f86277c0ae863b04220e440df868505d6190c02280b3051a016439281c303c200cc6808023069e10fc15d40238686008c049c093010507860e9809b1ba600120e1c3190ace07820dfc6d30e7a1c5c180835b00660e020aec00d0b4e1cec0ae8081844602020aec1f70f860a340ae81bf05be26ea0aec00d03ee128425685a706b618ec16f8ca302ba15bc00680590386167a0fbc059001a0e343f2859f0a6e169c39d83210e4a194c0fb823307220ddc0b3867d067a0d0445880050c86140a1c6c9031212277c2af87c286ef003400b8b8b0cc5081621984290ad507861fa81d38ea6167a0afc76b154502c620e841112a10146298815e802b12642d687dc801b01641bb859f0db20804329828d0f86277c47e890101122424531870d1ec621fc44588811112221c05889fd0f5e292470c8c5b0bd6234c2f18c5f0bee078426184c1120a00343a382ad185200bc50c8015040a0142006c59f00b2194c3128681070600bc3f9827903a636bc458800d1da210d45d3402f8c0a123401782f30f15078636c8f63111220d443f89fd084e089c0f0838d114117de11b827906ce22c22f5c70d0b5208cc33e862515f21d1c47d829f043d080602c800f0402184c2ce83490c76098a1c8c5a915e90dde1bb839087ff26e41ff439180b2167c481890112121b644ef84890721178e47d85e184de167a2efc5a7188d02c643f89fd09421c5c369828d11fa0ef42cf80590f8e196447d87c313be215c36c873d0bce196c531890908c22204524888b0f6e240404480b1053e0ab410f88d318be2d3429e82f31431175e2cf86d90ba6196c49945d38b3e24245318d308ba310fc18f45c78db2316c2c885f9040e31c41e88c228b7f1354166854e809f18ac4488899138627f43fe899d18c6013c60f45bd8c4a12f42b645ad8216139a2d2c6250a810a6e1d7829a8b270e8402f458d89661cf20d2c2ab034910362b6840d0ac504be2898ed9025e011209fc13f093e1452226c41908991606291854e829b148c02240d381a60532259c0d3096512de06984b68107034c04144b581a612d201ac0d3006900ce0698032819f034c06740d181a60342097c12f119904fe09f88cc895712ac466449f893e2332096c12d1199038e07188cc81c3038446640e581ca233209ec13d119904e609c88cc896312c446640dd81ba233216dc73f05b5139e39f84e689d31cfc27445718e7e1942275c73f09d515b63ab89128ac71d6c489454f8eb2244a2a0c75d1225137626e89128a7f191c48945398c92244a167c2cf12250b1e1638912858b0b1448942d385a6244a16ac2d51225137e26f891289c7138c489452d8c96244a15ec2bd12250b0e16189128a471914489450d8c7a244a284c641122513fe3aa8912859b0b3448944db8e3a244a26cc71b1225135638f891289a710c44f5404d81de01321c8c421072112be1228bba88ab10542574235846a11520d3c6e1034d12fe37385d2854f1054153446d8cde158a113c6d9044d0676362819c86c31b841b044658d8a177a1b6c6c906d911063608654875710541d5443d8d7e3c3220fc6bf16e90d5605b8354837316040dc44138dba15b2203c5971a7d03de35f80f6860702dc18143f78d7e21821efc6db0bc5032e36380ca875b2c746c4421d8e1e08720b0c00f02c106b637381ac87471b0425f438f8b1a0e3a047c451011d080600b820087371b7469a43978b423bca1bdc7010e8d0d263688ab28677107c68143358bda1e82197c6d910c50cae3698406864f114476f431388a23532187c59d14290c2e2d48a88860f08d45794025816e0092044c0890b3d0b7e3058e6285a3005c6de429d8db2)) (q (ReplayFast.packedGroup 6 0x1bbc43f89fd12720dec3a486310c66362c25e859f0db6161437788890fde22044e58147017e2ae423b836b03ca14545f0890107063b82031c0a702ea018c2cf858503320f9418f86db049e094426188fb1542261c45488a7114a24043ff87f90ffa27dc3778d8b0d161a3479c83ed066e112c1828087121a18ac1ef817303360cfc52e866507060b62127c00f0b3e161436d8059121a18ac6c687471e72229c3fe83a71ea905d6031859f076e104420a840b1202167c4818103121a18ac2c286db02ea081c7188c551222179c06f4175920605a60b48a3080c7018c12783b680c7242428e82630b3e298c2c286db1b1a243402c89110ba621fc4408889102a270c4fe8a4913961fbc1bd87490c6218cc2648341068e24041888445009605d417c83f9076a018c43a43478b3e1b6c02c89110ba621fc4fe837b0c4a24244408a49196a0e7c1a388ff0a8a35cc340434784ea167a1a0c4cd09922f843c4860106ca1192127c2630b3e298c48486db080a1054480824f073e0c343a484bd1b160c660a38516861b0164488859f114629244e58cb51b160794468847714da23f2127c59f121224343158d8b1b02229c3fc82671c8e0fa40cd8b691409068e1f2831f0b3e1b6c46981a31212298c28e8263016a24343158d8d04ba360447f88a3114e02dc3fc88fb04ce391c1f3824f0f71098e2cf86db082231142e941a391a60f9418f80a70b3e005c29b8e9d03f61c2c6c6890d016a094412e81a311f507ee2cf841508160d320d4c147003607140d482ec83c713642b140ef90fe27f4444883501de0c320bbc4111a75047e1ac8357096e12cc23b85cf03321bb46c5860b0f860034146858511fa0d1c137831911f6047c480831d0682172408d8263116218947058d331209047e1ac8357096e362c00684b3051a23f41a3826f11f60c643e1865308ee173c190802d076e10444828099189e134c13082c109cd00b64848a630db6174c43f888b110222243e389fd0f061e64524883510ae2c54302802d023e0e540d88177055a18cc0fd81e2868f0d641ab84b71b161c540cc850d00fe0d0e161854e86330d641ab84b3096e182c2958d1d1b160a3447e87c30e2a173c13788fb06320b0c286854e8633003413788fb063a240436d84770e1a0d04088811b1162382c48284c30632261c3c38748868309bc47d8901084e0c742c286db068209e437788b10d1a382c482831109860f321a0c88913ee20d427d84f70b7230a219ec3d9189e3ae219bc613116224042258bf48633066456682231bfe0cfc64f430b838a008c15d40978876137404b402f870a00ba173c4dd149d0b7e13b856285af3a8448689790b16252a124c24b049200120a7c569029e0c6a15fc23705d90aee284854e85430b0c1764241875e1b0c22883130a3212f423b8d2d18f9083e75388b0841310c40c28e6a83ef051c02b80b70132313c5768931004e07dc57b81f1159a0e940af82c304321a041ab85710b39080602b85170d0211a427584fe83ef051c02b801712622b342bc815f04322f942e4856115da11b20b8c53702e1078619f8578826721ec14b82b9074a04ca0e9c87b052e00d415c83a5193107461078902829f09dc2b640e384ee220a055cc95084222e202bc0ab0cda17643348625029e015c23b8059002e329c135887b053e0374284859f0b3224441bd8a93017d03760fa85710316006c0e240ab80ae09ac0e18017029e329c02b805906fa0374135823310f602ac23b859f122216c41ad849f01c602fc4d381918db62404481858312c9038e02c82bd038a0a5c1d281d1193103760a78017194e10641ac80ab01ba15cc33b8675029e015c1be85e708ee0164050887b028e0644202844708762f4474180e3174607142cf81ab1221071616382c50089064614f81470a2e04cc25e810d008a0b14370859f0322244206ec057083201640e2823310f61a0c1d282b901b907160a780a0838717041cf8a2a837f114401083e11eb902ae0558419037e015c2d489ab02b102ae0df805906fa02aa0dfc0570b520df402c82930c1209ac1198f6105da1a0c1d282b9052e127c1ad41ab8d7e1c045f3419399da1bba0c8ce2b017d05fe2c1815c829f015c1358233029e0b0c17682090a02148c2a0414f80ae09ac0e7837d00b2053c20d854908fa16d4119805900a606ac176835502fe05242858347048609a418f414f80ae005c48786091eb6179c23b8107017e225c4218abf1211041e02c891080af234c16b814f0b3e01fc0a3837d00b2015c202815f10f615e42a286790a2e11a408380e506b60a5c2ed85dd04860a1a0afc14700b22ebc1d2851708d203945e883db02bd015e1be847700b2015c235835b0bb206441618baf05ce0e94341857302ba24420c8c6b9175615e202bc14708ee016402b849b088e057c43d85790cf224c428b810309ba2444168815c82bf111c0a382c3175e0b041d2851709d60c9c6278b0d15da01e418e818f0009015e1be805900ae11a425c4057828e0df423b80591222057c43d85790cf2025402b415f85862ebc0ae83130b3624020aec6d90e0210f20a7cf050b3d037614b80e480af145c087844701ba11bc5e84053975e0afc17383a50ae21a0a028c2c30ac5008e26d84d906b5003601185a9001a2c3c284854f007f0b0c0594023801a2c3c284854f0f86) (ReplayFast.packedGroup 6 0xdc051833e806f09ac01b8b0f007e01f419f805c80fb014417382a080bb00fc01b8059161e09ac45880b7028e01742238f55094a14641ba851309ba09dc1c880a507510176135803f006e22c40a38b0f00ba04fc176405d806e09ac45889df00ba09dc21d878f010501761358037007e016416388b1016e24340a387c30722241448489031a26240202ac0b7028e029428384fd025d00fe2cf86ed0e6a09ac01b8b0f0166014426e8343028e0a840f4804500ba05c4059826b028e0a8401b8b0f00a213741a181e9008a015402e80590b3e3bf416c803f05be24244868b69120a240c0cd810900fa24020cdcb0f05be24142058059121a32e425484fd06b602f41e68087033609044804171888e129428c41498a5a153a01fc03f04d504be0a48c990a2a0dfc01a4037922205c41358037025e0d9405182a1044a073414b412f806e167c0b8826b025e07d448642018dda329a0fac2330dda07d2097c0370b3e05c41358909025e080414b86ed044a07d2100c6ed039a07d61768147194d073626a813f949e13742b1412f8b1204bc0fc8225149e13742a08625041a044a097c14105d900de097803704d6038615e8296806f04bc01b826b038a05240b882c7149e0b0c15e859f0dda03841d281f50a2e14542868057025616c416b8a4f040205240e68ba281c304bc01b826b038a052416382c3057a167c3768171121224342c485f501c204fc16bc43b194d04fe76c8a030a2e11dc1c1833911321ff432e8625004615b2070c1490dda0b5c07083b5194d04be01b826b038a05240b882c7149e0b1416182bd0b3e04bc48683a503ea145409f850d045f12ac1ad412f8dda0e6465380e588760394097403784d60af401b8297045d0ed60a483b4845f00dc135817109fe036413b82c30b3e1bb4331822e8403052452786ed01c211741d28200845f09ac0e28149058e0b0c15e822f05ae038445883b5888e029216bc6ed0722329a117c2c7038a0e94117844d06b503865eb86ed05ae241447e8901120610540b6403784d607140b882c7149e13fc13b814905860af42cf86ed073224341d281c30d02080402b8037149e11740708ba28733326c5eb81490dda329c1c880a5088e23f44808e0312050cfe00b866282e30b240b84261909224120b8c90902e20ed4135839907a622c448f814705860bb4115842d04360d9c0cac095067e065412282608733235445682c3028e0e621e9c8b10b3e09ac48483d307b20f7e486854510f50f660a385910d8217d403f88d1054223f40fc842d0e0e13742d28ce887a70b0c03f43cd89b214fc2a743b5849a02ca121c4a3174904261d08c18819f14242df82968123051c16182ed06d60a5c11c84d504862a3408482d90122033a087c4dd021d0e66150842d09ba02545f78050866313541984395993609aa1c8cd6f129d0dde1cf83771d910e362c485f503250b5616a8bfa833710842c486c1097e1bba0c3c18703350e1600b88d711cd0b3620b8900821313542df82cd02120a1a047c043011d0b3e26a82cf0b010df62d385df1a860c2a0dfc1bf03c904d605182a1044a293c14b84dd09aa0142051c2c3016e04d4797818714be097c5f8824700a209dc051437780ae143a1b5c579052e0254546408f89ba023a1b2c14105860bb41198a4f09ba158c2a086b309b2242c73c41d1846616a40e840158da60eec00a87171c5e00121a7c29f187204821a6c02108a20d1e621808286830af42a74085893a051c0424337838a158a198c2bd0ac50c3638b8cee85b30364028420184021462131c4ff0a2907d628a80570d01075635f857d0c562f8c5bc811283a314243418d43074a0c2a09ec13d0089068e35d854f0a1a14d20cdc2d304bd042621c825e816b0f2431280591222167c38086d91e4a005c4828109097a1d1445289f7016a190c31d8f2f03a20d6c54b84d712020c6c02284151e460e9411389090a32166c08b844711a62d0465340b5914a27dc48280590b3e1b64792831f130e240408189090ba60edc05a830d11a5042648283c90c4a04240cd81a31e5e051c31f88b1076e0744279817483470164488859f0a26145c23b839f120210540bf419b8c8618ec79781d10a25042648283c90c4a10142218447116205d4321863b1e5e074428a86730cde19ac0ea810882eb240402c89110b3e1b64792858306221bbc43f89c313fa18442ad837b010e022c0b9829f04ca23ea084c0590b3e3c941cf8911074a242404481750e020bb42cf86d91202189414f8baf057207d43a382db114a042408689f70dde25947918405120627ac4824175838a0bb2031ca3511a500de2cf81c505860e9447d8519088e2f62009c59f0b060edc45880370026133c198806307063044469404b80c6234c2cf819b02ea3c946c6890d12221b6c0d189010b060c44377887f110222244fe8a4913961fbc49c837b0e9218943188633097a098c484851d0682012c17a8903088e097447f81470a2611dc05f42638b6a09ac127c3d3145d066e031859f076e10540d1890082eb167c0ba8059121a1b6c3158747114a27dc45387f90afa36342e9868b1e72003c2aa8f55062231442f4890082eb018c2cf841109862a844c388a9114a240441a89f70346097445888ff0bae11dc27b811b13bd018e2cf8c9f02ea167c2c286db00c63c944888d8d121a)))) (q (q (q (ReplayFast.packedGroup 6 0x24342cf826100fe0a3447e88d3001a15dc28e86d90d82240410a8f01057a21fc44085e70c0a17c43c189b91492299c17780f1120600b4369844b08ee0f8c358873c81e3006c484848901e2249c4fc89b2842b104448281f1989e2bb457b81f105820ba410a42619212006c12e88ff121a2444006851d0b3e052436c80b70aa223ec155823d04da24041d1887f1102221c3e389fd149200bc0398af910fa08d62ea8838843b18c410e41cd9206060e70589048293006c2cf86d912121b04376890d0306180c0e6825d11fe2ae444b89f7029222c41db8ca7059208c611286ee8293006c48486c10c062ae444b89f70db2028437780a10036097447f870112123a9c48187110816108428e8905075a2402050c9090ae615dc04482d1073e052405081e504062f020e6c59f0036060c4848603121a1b6436086ed04d6073445883b718d2198c1128e050ddd08964848577171602220e6c59f030609ac00d87011212180c36c822505a20732112c01b0e021b6405b88fb04a224140d181cd94de1f620d1c9090aee0614044418384ba295c488413f890a181409f415983ae099a0a4c0210306056209ec791056103561b582b7052d00de26d84df0ac5006e06a859f04f2234c135801b027a035405383b7002e167c0a480371212198c161821f0aee1b6c4688e65083d03560a4801b04d600dc48480d50332167c2c888b1193601fc16182cb0d8a2d9444b89f70fc613b206ac13d0b3e22c400d826b05960524484803704d6006c46980d5121a02dc63c848f0d8a1c1c1c684410822240448287cd0309035605b8c79044a123c16e88d111fa1c1c22089010042170474280d5031607cc0e7863682cb0594518419f8a4619f20bcc2c30fed05260a4891082c711a4206414980361f0c135413d80360e5206ac5090a8a0df200dc01b04d600dc484859f027a03540cc859104f201fc45882c302922444067848f121a26dc0bc888107161f8c480890515861ae457b4149858616443608b0f001a0d0c0a4890d0c4a3b442fc840710d221ac52489f71c8a2e847b184110462240206ac59f0dda006c13588d3033e00dc2cf88d301aa24444848603027a123c19c889713ee1b0400d826b016e053463c8efd1ec61f8c097c90101fb061448240d5827a167c376801b04d600dc484800d1dfa067c006890d0bf22c3c36080b7051a058c47d8c7911fa1bbc11e887f1102222444387c7106a1ff407e87a9071604bc32e81db022a18943c4854f0ada219414f84bd0c7213d438780d481fb058c006890d0bf224040d18903089603f20d1c90113721b042448ccf05de23941304163880a109c07e8900827b167c135803712120a3c09e8de10b22244430186c10e0e1c444db826f0d26220447d81cd0fc63d8c1db8905120204e401f413d806e167c147891112121b04376801b04d6234c0b1890d1dfa04f40cfcca70586087a09ec0b718f204f40cf86ee827b10743ec412d825a04f20cfc88113960a220b1c0370b3e0a3c48889090c061b0400d826b0a1216a4119828b06fa350c47e89010112008c4d684270686225c63c8d14829b142414b84d50681050e3598cf68203236c05b891681fb2c3c0108185028607140a485631da20a040224033820a213c313401b803624242cf8033076e053448840338b3e006c64f859f1212006c01b88b100660b54486403384d6006c2cf88d311622c3c37682330cc60b0c17687f70066240c36980fd0c36068a019c26b0b3e1bb400d8909006e277c45886630066234c11982c305da2c3c0288101008a0f244628901060e08d470c84df063d00ce58782c50b01006e01980371212167c00d89011222109c0a6c6030579006e2cf8909006600dc00d85f905ae240200dc26b0b3e006c0cc890d00fe02965878300803709ac484859f006600dc48689df1202234c0cf890302c609ac587832b006a05343698233016e2c3c0e282c505d2006c05283b303160f74666416384d62c3c19586d300660c7421a8ddb0dfa053412d84ff0e760d6c03c83db000a14cc0b186ba829b2c3c3bd8ae3029a153a111c22305d90c0612a834283d7180c2478b33196900ce019826b006e24242cf81eb11a626a4208807f120a0b0c7a642558a4606520f5c26b006607ac2cf890d00fe065429182cf06862c3c14b419585863b4415f8195008907ae019826b006e242409c81eb0b3e234c4d4841100fe08c601f890483d7243413580330b3e04e403f82c31e320bb2019c909006e0dd4486859f0d8217e413583510066244412a8c6a828702dc0a180a482b72c3c1188a4f038a0902019c909006e0dd4486859f04d60d441a589030da6112c58786c10aea17e401089b5057a210c208886b120a0eec0ad81431da200cc0e283bb0da62c3c2b1854f09be189429c865d06b60c041c184ad03d60e020adcc43000a056c68c437584da09aa1a8c021016e04e4173890d0b3e3a9c481834b8bf2107415e42e7846617040fa82ec85af109c15e42d58bf210ac15e42d387060bbc10642bd8d8215dc36d8b1e8483138c2b1420d86a217441a541f59556062a0c1c183048a0fd43e841cd8d82210201cc8ff007202820cdc17304b105c622f8cf8827f0bec667412f871635e42de865c823f047c1ad40a98d6a0eec054405d920a200c480403f989e2bdc16a82d3042900de135803f00ba) (ReplayFast.packedGroup 6 0x2f4223801b00021c04005859f0ca63bf448486c10bf200845958159112e16bc421842303f22cdc1c18b9110b102f600d80010e02002c2cf86d912122b8400d80010e02167c484800b0bf210444808ea718d613c407e40af92062424005859f00361b64000870115c2167c480840b007216bc0108405130a2912054ca6f120500be00d80010e02002c2cf86d9121200bc024c8b100ce2b8201cc159000100be01c8384805b375400d40158016006c2cf86531dfa24243178ad08003006c12e800b0b3e1b6448480010642244447f802f002a234c13c83331162240c1378147088e129401688fa802b006c12e800111fe2444017800b0b3e194c77e86d912121b040248903051a23f4386801511f602dc1db89df0dde21fc44389fd02f631c40548905053a397c00d800b1212167c14e86d90d82194c77e86ef110e1ff44408a490bf214f429d82f30a363694312865f044e082c5f040a98016006c484842f1642397c58982e0802b0004488825d11fe167c376824d194e00bc02489030da61294190801b0b3e24240a38447051a146428988fd002a12f44828a1d18023c8a017c3210016006c2cf86531dfa1b6437689090bf2109c1d1838b10fe222444389fd0fde20d43fe8d9d0f520e3c0ed865d11a61894314804912061b4c05788fb016e397c73d80a911fa316c05e835d005e0bcc258832d02e20f9418b40bd9432381c4ef40af8036167c376824d04a22414653804912060eec484800b0bf2006c2cf86d90746221c3fe8d9d0716194c77e865d0f52222441a887f13fa1f1c2138ea71462381c01789e91b3e215c47e40498016006c329859f1dfa24242fc86d901e100566b083710df9000600d825d0016167c48486c1002a244448088ff000215ec2f088fb0092240c13c84a5116201e40848005048a33da024c5e111f6002c10389091202006c2cf86531dfa1b6436085f904f222c4193890513be0a3420588fd1e0221fc4458881110e1f1c4fe87b714921ff463881cb169a38fc1c783930d42200407a87748003006c12e88ff1202244400a800b0b3e194c77e86d912121b042fc88d30002240c14688fd009223ec05783b70dde21fc4fe834f01be02b473c89150c35012647f8911051a23f4252844311a62f64155824d0042051c60c80bd0a260e0c0858049030a0e42000c8d30036097447f89011222002c2cf86531dfa1b6448486c10bf2000447d828d016e23f445883b713be0cbc43f8881110e20544fe89b9149205ec1a7848119aa0bec3fa87db01be02b472f8315120a16ac132400184ba244400a859f0dda09340008ca681bf167c00589090bf20af2000c8d311fe2404005801b0b3e194c77e86d912121b040108451028e0a3405e88fd010e0aac0008185120a0ebc20586ef029221fa057c00b0ca6006c0808447016e051c19388e9094a037c084851308a62ebc275803b84720bb200ac00b0036167c48486c1007615ec48889010bc223ec09f8903015e005448240af9212167c360800b003615ec3298efd0db217e4261841117021a4443f8881110e089c40a89fd14921ff43178aa1015e38fa09fc00b040e242400d859f0ca63bf436c86c10bf210741e88f0110fe222c4408889110e27f43db8a49027e20d43fe85c7191a317c29e8353080e1ea41c782fd0f6618bc6cf8bdb037a342c0e4403b807609ac46988fb0036002c05b81b180f622c20bdc00b0036242428f8334815f1ea434f83eb015e307201dc9010036167c128824d0076240c46989050412002c00d859f0ca63bf448486c10bf21fc44da81ff041620fc42189c313fa21ac7238aa504a60e246af403b8b3e242400585f90d82194c77e801b0db21074377888114920f4444387fd0f5204fc43f89fd0d2231846368c6f007639320b5c493070e0dba0a2c70d0f9209f40db81b104fe030406388a510d62d5c333820b03da0512000c9090d92006c155800082b3006c380800b0f9a24220a4c6e50f7e1f1c40a8c8b00e606cc1f781b10fc10006484800b0aea147411e801b0e1a1b942fc8c3907e609cc45188a702f61ee43fc8000826700841a340158862332400a40f78d8a125c179854281e30bd46048964804f115c01340a1847a0aac039823515f1002e00d89090b3e1bb436086d90292002c4868059122229c444b89f7014222c41db825d0dde329c164822511fd0286484801b00b22444538889713ee1b6436080a10dde097420288ff01e2035403f40f180b208cc09940d7852e122c43d8c150d0500b612d89310a2613ac705809902d628c2005c1490036167c36c86ed121224340058701091e09ac2208901005a22c41db8c690cc603dc5c5402d9212006c538889713ee1b64380848f08822404135860304da234c168807f03d629bc3f189850399002e486859f0036052436c89090d821bb412e891111fe003428e8577005a22c41db8ca7023631a4377828d10fe222c444888711fa27f43cc883518b6384407888c50f6a00bc10e801b0e1a27f43e389090fea002c43a81dd0772286406180d681e3003411989010b82006c36c89090d8215dc3778889106a2204524887f13860af462f85e70c0a1a1433e83830c4a056427c402d8b3e242400d825d11fe2434488800d0db21b04130807f005a0c841d187b5063a22044828e0b07fe240a016c9090292244400d825d11fe)) (q (ReplayFast.packedGroup 6 0x29c02f88d3049a10440398ee30b42170c2f381fd0356165c486407380022414261859f08221c0465c811712020c6c2cd8f63044e221c31287fd0ad2131c2ce890c80e3017c39a406389b60b6202fc47d0001017619f88b10b3e016e47d8d17009f3a74000403d8bfa16540c9402d82d2000200dca350001004e0318000801714dc000c59f04ba00b448188ff009e016c0008b49121202dc46985910026006c36c86c100161c04247805d007a241420884c30fc61ed40d5819d0bde1804077403d8026006c36c89090d82002c1f283bb086a026401e83fd16ca12f44488c4f13fa049c57b405d8016004c247801b0e02242405b88d30b221b6420f84410822017202dc8ff068a013c00d8013000223ec02d82511692013c469801300361b6448486c100161c04247805f00e224342fa81ab09e21c9a038c01300e2109c4808e8502aa28c2038c00b0026123c0ae801a80bf002c009848f00361c0402786d912121104024405b9212163c2bb801300361e4c024404f91fe00043e18013040222c4215800b00362444247827911a601ec486822502b9002e00d800b03de016c13a805b009e093402f822d11a5017e1b4805b801623fa027c02d1206083c0058bac805b006c1e4869711fe00043e1802d1221012609788d2805b012400d87010792004c484859f005a1b6471b40498026121c00d87011212167c36c841d0b2210f201ec9051d9e23f2009c0130b3d00c6205804e802b22044dc887f102a0c9c482840b00b60d9a009c01b00261a5c47f800b002a004c48140158092327c00a84950036012401886d912121b0437680130002017c4868ca711a223f46568417112e27dc480803d084a08c4634403d807a22b202fc49500361c0436c89090d821bb42c485f50e4e06ac6538891080a10940558bfd164202b445640498062006c36c8909009206642c880150e02125403f843d082e102c480804f864e2412024c03100361b6400986971212012400a805f11a6013c48681bf0599013e46980b711f6006c38086d912121b0400085f501e21c9c0d58901081624140c2851d009d017e77e88d3037e022200ac015006101260188001092a2d22018c01b00263752014c6d9055a18cc1bd401384d6000464d859f00e2004c0008031088e051c48683df048602ba009c0010062242400980150092006c0cc85910bea02ec03f88fd0d8226b444889fd112e210c0398477094e22743cc87c70db2051c05382dd1462091455f8b5919ee03d4023822b003a0e84094802900bd01ce0188079121217d400d86d9088e051c0028245157e33dc0c783a1190a32bc2884071868a004a024c0bb121200040188b490bea006c38080170ca6004c0cc85cd0db21b0448088fd00fe26b45708891082a27f44828071095e28c2018c59f193e004e46980a904d600c4738890f0026012400a403184d6005c487801b006202dc2cc800b00260f2400089090d82005438085f511f6240405d88fd135a0aac11e889115c22a5439487c713fa105406380c100e60f2c253809f099e148441287b1037502ee00088d080630974018859f00260126484801b0db21c0402440138026234a057cbaf02be115a009c01304d5027e36c8701055608f404f4013802602a60008164813f1f1c4fe887501ea09fc3a480c3018e113a009c017121e243400082290036021c38089090d8a1b6400984430256070c1bb85e70c4a12f46bd4013810e243400b88b100020224480801b0db208a438089090d8a019c377887f110222244e189cb0fde198c46880a911fa326c5368dc9135a32ac24b85e70f22027c4128905062211140ba82a70c4a077c3a1801317c1027e18e801b0db21bbc43f89fd085e0eec1fd809f097a089c3a48625053e088428282ec815316a410f81cf0431021e083890c807b0e7c2e080ba80732d1c460829f195d00b64698039090e167c00d86d912120db42cf8039005a00f44868bd9120200042a285c11162021c5c588fa810f121c20e801b0e021b6448486c10aee29bc37785e70bde180443f8889138620d407781d704ce1894319867f17b60e0c091403d805a00e4243859f083a006c48686d9121200f41b68900807b02dc000854500361b6448485c100423a1447d8a8f02e6094400289051c3610fc0d1851d0ba608ec522403980361a5c018c8ff002b0054488402f897a089a00ac0010f85002e64d8001803624242cf86d900020054262859f0016000400a81991dea2424360801b0af623fc1db803111fa09bc47d81b5151a063c61b401591a6006c00087010016167c36c890915c20edc01780b711f602bc2cf80a9082a24141dd8ea7007228c40a8801500360acc484800b0bf2167c36086531dfa00043808b2b112e210c44888c701ee216434f82f90652334466d820b0e860ac46cf87610906031423340159212006c00087010016167c59588990ffa00542fc86531dfa225c421889113fa1efc20280a90db20f2c3a484bd07fa021c46380f710b21a84194825919a2060410587a50f4e1e44265803c815f02a400d80010e02002c2cf86d912122b842108902815302a401788d3120200e400d80010e02002c2cf86ed12122cac65388910242270c62781248153240405480bd11a502a6484859f0016194c77e801b000200bc48087010db217e405480af11b601fc2bf8ae0817b) (ReplayFast.packedGroup 6 0x24342cb8c9b120a102c3778015019b121c20e890d0bfa2b1a063c9110db2028400180b700ba1c2c48188d3018e05940668015120a243420585970ddd031e0508003016e234c02e89030e021b6405a8597167e29ba05ac05d1206121c380813f022e24340be81e71209028605080b48177045c29680fe814302ec05080028177000c07c873481430b9439a407589b603641898336806b036424f85128007000c2cf40239e5e10ec0a5400d80de0a2a001c26b0006008c050800d00fd007e007809f017621da006c9df0f86003c04f805d022e055400681491e5e035c16381c5149e007c0618123018e0d6c24e80d9000a0f1403a817a803f00d400f859281af003c2b183cd01b20d6a050c05d0006008c02c80d700fe000c01189df01ca017463c8059001e027c08b8155121a05246538147051a03ac09188fb0bce277c02e8903120223f42ca8965047a0aac43f89f70f8e27f410980a105ee0512075c05d0699039602c805d0f86035e481890d01d623fa050c2ab0142084c17885ff02d501be11981bf03a5008e011807e8093220447e89cb18ca2342011c0d700de01744818911092a23ec63c8003009224040118421121a16546b8816d110223f44e58c6511a2085a024c0d7122223ec037821700ba240c24a800303a22434653801b00922abc63240d780fe01bc488805d0d2e23fc481849511f61c2c63c800302aa006c5e78891112e27f440689f704e222c402489011ae2243411980d68093066402e8903064233ec024406f80de01fa011c12f0045033609f81e5073e080c0af822e815b0e7c2a280ad0d0901be037826a8047033435381170a1205a401140cd822e14240a740b5852223fa037c003016a01bc02e8c7903a2243464d80bd920624446f08e03120102d605a805d1ba902d6037805d0e16000c1458ca70282055463c805d022e240c47d8911120223f43808c9b1c06243411982ed037e0c2405a831b120a08fc1d782db017a22444d68bcf049e179c23b863b0246042c1ad86a7181502f6155823d0f8e27f443a827d03ba06cc57c81b70c6a03dc42e40b583860b6c08680e480df09ac0018ca702821144036c02100d7310c08440038b3e09ac00189df00ba020c036806f02f500f6284837d024a08dc185400380fe000c488803d120a006c02e8903090e1074035814d121a319444b880d109101ae02e8903075e121c145847b11f900f6488805d1206121c20e8ca703321c2c63c800307ca012400d806b007a243203bc5fd032501ae0aa85090466350c33e802303b601aa006c52d02a1000e135800300ba1c2c03f8ca711f6003448681550036066404f86d900ba094448280491206109c2ca80c907160f4443f8889110e27f43f780f5018607fc1058005078605ec12488fd0556316c4b9896e800709ac3a980770db20f9400185e700fe329c48881990e0201ac486805d120601242ca8a6e80d702f4032c0df06b5000e0f5805d194e0334488806512221c0403f815500ee329c06681eb00ba1c2c36c81171206240420e848705162d8c20f8891113a225c2ca89fd101a24344fc81c30492054c041806b177e0f5438280030d461a7c17782f705e202d43538287035e07042e78d91136605cc3bf415380fe08cc20e86d90e02107c243829f05720dec352862502e219fc1ce835b0b9e1c842f281af177e0f54351869f05ee0bc40a989b2819b06140e4407780ba1c2c65381eb0ea61b6403f89110212033414b8076819b017412580cc80cb240c47d88fd1202121c03240cd83121c040aa872307820d6408b810900060334145820508ea2d8c14384bd0ef222420f5c01b00fd062625a828a80bb167c0c48c4f00ba07ac1ed817a83d701740c481eb00be003c080873c83d7003c02f83bd1c5e07aa0e4c117027e0fc20c4c1c900fd05460c481508393013c00b8ca700ba003c45881c918d107ae002824702f5077e063835a815702ac48641db89be15b2033c0670e0622e20ebc4271201073e13d82b4829704bc75e8513074a052a02ec01700b9000619e80008017002c0fd41cd8cb600020b0c1610001040e08180008397360c00041c98a5200020e1cf5f000106fe2398000837b0d540004065801601920ddce5b000106d6521800083470e9c000419d876200020c7c295000103e607c80008303152c000417b89de00020bac00b05fd05c62a98000801f003c0004169854a00020b3c5e9000105961cb800082bf0c3c00041599b9a00020abcd1d000105562d1800082a327d40004117822e00020a4c349000104fe2d08000825f167400041299bf60002093c00b127d0496567800082471df400041219cb20002085ccb3000104267128000820f12ec000410198a2000207ec00b18fd03de005879e81eb308400040f1801628b206fc6090001031e3078000818b151c00040c382ce0002060c5b3000102f630a80008177187400040b58a9a0002057c52b000102b61498000815716d400040a98c26000204fc6d100010226182800080e716ec00040718b6e000202fc6d5000101761358911120e0174038802d00e60b0c02f844916e20012039c0010b3e055c65c805f11a6045c380807300f20014122818f036a097c47e829f011224342cb82071aae17f44488c5513fa189474084ae8113000408b859d050a02d43e540738002055c482859f1972))) (q (q (ReplayFast.packedGroup 6 0x640d8890c8033003c054832b02520c340244009801200c400c8910805b028c03e4019808e00b400c859e802b051c05b82c30122018c15088d1043608ac216809b002900660018009028e006436d803d006e017402f80b7012201ac481405d8012051c228801904ee144c501807517a100de001803700c900f600480190792013c0b38081028e0b0c03c80910542234401e402d920e011c2cf80030dc200240a3801900ba00b402f80b7064e240c03581b911a501ae001857d11a2241447e840b02d9017e228813300fd00b600183c90102093402e857d0c561c0400c82dd005a17f473e8ceb1122082c0ff89fd18c6307c14b80fb039d0176001800900be0174032c31f121a0024228801903ca0e7c0608bb5063211a45e8405d8012114448681e5073e017202fc10312190176665805700b900de004843704ee3bfc0e2803705be13641ad80951219011e00c80470ac90176566819c808f02d40048103121a241c00c805d08ee011a02ec18f077e0b82023c0030b3e0edc46986db0afa1cb40c94009802e0022011c0030d861044261870d06c21bbc1138881111218c44dc883501de0a6c1af8176801324442cf8003008e2604004801900be01740018585091e008c481405d836a000c2c286bf091e2414208841f03261c1c02e82ca80bf0024057800900b601fc00180190012006c01080730d7e123c02389810ea6240c20e805f00ca2432023c9110b3e002402381f100fd00a610881c5048200a2023c0030d7e1b6c00c848f016e01cc010801b008e0194486805f083a0202032c003016e08cc14b82cf0315011e001802100e602dc35f848f087e1c045e788971136203441a8081083a0fdc4868233151e0014621811109f60b4c1ea400992221cd400189070032123c004831f121e2654023890308b6329c03288bd0646008c5ad81790afa1c1c48688b51042271473f4065891e046c4828cc106f20ebc4068b3d106223f46cd84d5097a0142023c003120e0064247800913022654653801b00be24344588003063e24140ec804680bf01dc00140478586030c044823316020bb400280d30086026a004c9110e6a017c65389070032243c481824d07ca22c40618005048e02745a38269151a0b0c023800911f9017e653801908620224170803580be2d1c4a082c105863bac273403180e239ba00cc0170b3e244400c80a11d4e1c2c64d800300620504228803500ca1f64035890d068a0c9c145890511fa102c4498d5680cb07941cf80c1011e3bc2018c7d900d60194001890d04de081c47d803103a90196001870100d6161422881e5073e030418c8057093e019433d84bd159a18941138ccb13dd01ae0578451028201ac03688d480d711440a080bf00fe06a403540bf8006326c05f890d034a378205fc1e5073e127c5e088d28177283c00140a18b3e244405080b583321cd2032c19d037e0192050c0031e4a1b6c00c814105ba0edc4698c9b007e240c653824d06ca1c04050890d0afa17f40ea83cf1b1a2f8c0d5820b03fe03ec15a89f708fe12440828a188143000c039812b0466037c02982ec8033167c00c8f250fb2326c4888003083a1b6c09c80a1003a02bc2c286ef120a0c8c05680cc815f02dc46940ad80060b0c05b82230329007604c88df003a313c56f40a18006121c20e86db0142243403bc57d00ed028603f813900060084173408180fe013c481404580e61b5a014cacd033e011200cc90f1222000c0408487083a326c653828b07921c2c47e80f30e0e225c1fb880d0e6a24344fc82330186001412380190586061c09682ec8033000c12386db0e0e03cc44b880d112227f43e38487083a00a462d8b61120a09a45a38047053e1e2435280190be61a7204ac6af0d4e041a040c903007e1cd202ec5e70bfa055c4864049815e0d6a01fc0c301cd000e00b8003121d00f6216801581a202540874003802a000c05081591e09005600180a1002a00f40ac805d0f861124041403d93be0052011c41d1da6202a00ac0030142056478280a100ba1c2c0018015004602dc02e89031222234c24a803d1202166c01f8091019e1344486403f816e234c01e89010b3601744818421092a234447e8707117e05b201ec05d1206125405b88d3027e00f405d890d1da2165c01f8cb9120a102c377816d0091008e00a80a10006008c05b805d120624444698901092a166c210815c8047005400180a10102059436c80b700ba240c48888d3120a125420580ad01aa008c48640ad80ba240c0b28905081602dc469813f11a202b447e890d0b2e05b2040c003014202dc02e89031222234c05a841d090e008e2cb815c802b000c0508139002a008c05f828b1936017448189111202243404088fd084232e42c340bf85860aec15f814280c317f470240238db200540508003016e017438589031222234c48087010b361714210887f1102221c40a89cb0ffa031c011890d191e02044828c9b040e044c6ab85fd05c6018431788fd17c22f245464081813237d40b740238db2240402e8903016e234c2e28881139621fc4fe8701022e194c0978c9b01962ae405f8a251bd23bbc2f38477097a086404082a310f6008c3398f30818f0054480805d120624440508003016e234c210859b090e057200ac0a10006017438580c7122204e401f8cb9007a02dc02e890311a6) (ReplayFast.packedGroup 6 0x240446980c91102221c4e587fd098e234447e8b65193500660018f25000a002400380b700ce2f8c44488350db6244448088b10716195c14588fd0b0e006a003c07f194e00740018001003200140048901194e0a3447e838b084e23ec3e186db0ca6032444489f7106a041400382c50006277c007809f009e240c24484f5097a15b42068c4b06ae0d642c6401d809e1c2a003c003111220d43f78881137221fc4e18815001224041c5842713be1b6c00e8905081e36141888007170e00940ba848913f22072012c003110e1ff444488350fde0e2c213857d06c6266c09d8666803b003c0ad856305da12f41e340199e4a0014488807f00061b6c0048901019222044e584270036161c6358de0800b167c00180050002006400e80b70055007600e800480330014000800f121a073465388b1068601442868469039a02a41ad837303960232002c59f0002001400c80030586002405c80b71e4a1b6c4888901121a109c7b180ad04aa22242a08111027220d44e84019800a0004486807f0006002405582330032065c2918ed08033000c00480ab04660bb40cb850d01b90016000800900ce00140008ca70586243439a8009015608cc17680250259004600d8734800b000c79286db0012244448088b10b061bbc4408889139620d45b28d9b11fa12f419840018b3e00140008f1d0022000c20e8be310fe27f42be88870ffa222441a80091202006445887c3008e00a446980b711f50066004890107160cec4ef40118002001478e801100310076018807e8023000c20e83c90dc2002418e890d120203f44ef828d142e064447e887f1102222438689fd137220d44fc801d116200d405b88d30f6a1e0c00889050ec2026402684bd08061ae41814035806202ca00ec003079200240c88889106a0cec13c83830396234a00cc7c3000b167c0018001083a00244888901090e05fa000c903000a007400080190b3d008e00188151386329434f81ac8033000c004831d1c1602dc001800911a62e4c00c4001800a007400087348033003c07e890d13be0734195830d023d0006458807b001e243405580fd039a00641868000800b240c001801d00120c740028e0b0006167c48089051e4a1ed2002c735003a243c00180c31e4a1b84004831d122224042c187b51ec6241443f89fd0072001200ec01d0046329a018c0030012243405580a9039a08cc34283730319008e00180090b3e240c47d89010166109c2c18ea7004618ac1c587c3006220b44338e071b3a199478785ff0bda082c5ed8a19022a35e2018c0030c56194c2cf85830dc2270c4fe802910d627dc75f86890d16360412985568053000c370862b10b60e2c6ce86651e1e17fc2f6820b027a357a011c003001e002407e890d015608cc195818d0395007648189110006167c00489010b06075c37086bf0dde22044e58527194d002600e800900e2348200ec59f003a00c43858029028e114400487c3004602dc193828d01b600dc481890511a623f42058207006900de0018029003a02dc0a380310012277c00782c306860a840f48459010500d6001857d0e1a18ac1e78be3097a221c28b87fd1825008e00e80310052051c004805f13bd008614688fb017623f200ec59f000600a4004800f013e008405b80230ca600743e182c30686014431284bd006e00d4385803b016213943278be306b21cf444488871216277c2f388350ffa0bb42038111169e236a01dc0990ab207cc13240358012027c044844b1dd600d42724037826200ea01ac00f013e0eec01a8181000900760118029004200f43858003007a02dc004890311a600dc20e801d17c6044409c887f111212240d38c24807b002401e8037800618ac2be86db120a130c01b86890d161a34631804b1152229c14f87ff0ff20e6c5d98556806f000c4828411016e234c2be8be30f8621fc44387fd008d008e0018029004202dc0048023005702944864023800600ac05b86db00120c84486890311a603f4078821113be12242c2828d175e23f40118905003a026476882eb04ca07cc33e402b806e2432010c02900561c2c03f80030012016c146802100e6010c4ef857d0ca61f0c36d800f013e240c47d88fd083a12245f1887f1112221c4fb87bf106a1ff4082804500ba1cf403284b314fa0dcc1064045847a03a415480ed03360112032c00306b2058a02ec0030bce04042308a1b03f207fc0fa889516fa0bb202dc0030086020420e8be310fe27f4001862b001223ec57c8dec808f000c31580468087243403f8003018200240548bbc8057016c014c59f001200a40078ca7005600b439a402b8006002401488b10062036c2be86db13be1c2c3e1800f013e18ac481842517c621fc4458881110e27dc4fe879913721ff4020828d11fa12040828c3918e20abc50c8119041600ac540865e808331dc3af40318012007c007816703be3d52014c59f1162000c020870b001200c44ef800f0236329c02884bd008624340e680c1005211a4259831f08b62ed2021c00307ae2f8c444883509ee122448140298012003c05480c10051010600180090062277c01b800f194e0b0c1a187350376242c32682ed0082010c0694047834e081c3324031806215944ef8008806300c439a403d801e027c1dd8121094212b40248d38806f022400480c1003100c6044800900e6)) (q (ReplayFast.packedGroup 5 0x329c00581350e69002e653800500020d9439a4007846607141d281cb0d06015c13140058002001400580070006021c31585850332002418e8901122201fc146800f11fa1c34006886710fe068c7aa8190801b000c4fe83ab18c6241425e8f02800f000c005800503320004004831d0e02241c0068007040e17f4480807f03aa28142028415097a2fa44824007800600340cc86db00120c74480807f1936001c6b88be3120610540c14007800621fc1d58006801b1c040cc890d00060024480807f001a051c004843b013207dc013400d920a012c22a829f02e60782005c0b5000b0014006800b11a602dc001891111f60a3447e870d0556012a005c001000a003448380110026000c0538009063a002c00e4011921a000c02c88d3122208cc380887b053e012a006c005000200440068021000615f4315800907ca20f436d890112220064188800f051a219c43f88fd17c6064438680330d1a3d5461885e70cbe197417181ff05310086001800d0022002400283e5107a241c00ec06117c50066001862b00120f9441e8901116223d404583ab11f5001e00187010c561b6c43f888113fa272c1bd8c631b92368c7098006801b243439a80010156329c00481bd0006014c06f8218800f03ec3b3400580060004004890111a6241400280070026006405b88fb001a02140108161114a27dc0c8400d800618ac2c186db1e4a244400687011cfa17f44488cdb138627f41928c1f04a6156a00cc0030c5600244808583120a00041db800d051a23f438680190e16240c0c88d8d044e220444389f701f626e43fe810518ea11e402088268033003c2528f55020204dc170400d9e4a003448840078006241400280091202160c4ef8f251222326c003800d800617f438086db03aa36341e781ab03fe082c07d84630f120472003c4210fb20eda002c003001224042c188d30db60c7448680ab00b23c9448887010026001403783b7087a1bbc24a88811206272c2178ab905c2179c0348a2f080218940174005800601644888f25001200fc0028191016e003443f888111f623f44fe89cb15f218941274005800601644888f25001224042c186db076e1bbc44089cb17b223ec0de8ab90bce0862000c59f000a000400480070586006400787c30ac60d0c25e8625003a02dc001857d063a240446984270716081c332886710d6008c4fb89051c16064200ec00700020064002800900ce277c458811b001e0d0c31282c30ac612f43e18009051a000c2be890111fa0e2c6bc882d106220cc3e389f70ffa3afc787865d0cca1a2434785ff0bda082c0e381a105050066002801900063c9436d80091222) (q (ReplayFast.packedGroup 3 0x2404486890511fa10542c34007800e01fa007c27708760fec35882de800f000c00080050016004400481a9000e0b1c0e28a4f03ea24445a489df013e003c0098018800f000c0038653028e0bb452784dd0a82078c485401980aa031439e401380060c74071843b01250046000800b000a001c03f88fb0e4a006c00880e10006194c00489010b06051c18e8ae305da07e452784dd012e150420489050c4a111c18881131206095c435401180061b6c0048ea70179001e486807f028e02ac119800710f5002e002800b194e0036001800100c600244888127001e016400f8101005a01247aa85cb0245002e00080050e4a) (ReplayFast.packedGroup 1 0x4d6005c2cf8001000a002c003800d00060b0c0a38009063a003c0568725002a326c14580030db6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2464210 : (runProg 6 (evenMask 217) (s2464210,get4 s2464210 0) p2464210).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h28 h64 h74 h82 h94 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have good : Claims4 f s2464210 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3689,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z1189,(R Z2221 u123 123),Z2770⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u90 90),Z3859,(R (R u74 (R Z490 u66 66) 74) u90 90),(R (R u74 (R Z490 u66 66) 74) u90 90)⟩,(R Z1471 u30 30),Z2336,(R Z2909 u128 128)⟩,⟨⟨(R u71 Z740 71),(R (R Z4022 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,Z1749,Z2465,(R u57 Z3106 57)⟩,⟨⟨(R Z940 u3 3),Z4159,(R Z940 u3 3),(R Z940 u3 3)⟩,Z1957,Z2654,Z3384⟩⟩,⟨⟨⟨Z187,Z3733,Z187,Z187⟩,Z1215,Z2237,Z2802⟩,⟨⟨(R Z540 u67 67),Z3881,(R Z540 u67 67),(R Z540 u67 67)⟩,Z1557,Z2361,(R u57 Z2927 57)⟩,⟨⟨Z774,Z4053,Z774,Z774⟩,Z1818,(R u57 Z2497 57),(R u121 Z3149 121)⟩,⟨(R u82 Z999 82),Z2055,Z2676,Z3481⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3776,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u57 Z1254 57),Z2259,Z2837⟩,⟨⟨Z602,Z3954,Z602,Z602⟩,Z1585,Z2385,(R u57 Z2948 57)⟩,⟨⟨Z800,Z4106,Z800,Z800⟩,Z1857,(R Z2566 u18 18),Z3225⟩,⟨(R Z1072 u69 69),(R u121 Z2102 121),Z2692,Z3574⟩⟩,⟨⟨⟨(R u1 Z398 1),Z3823,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1390 u92 92) u123 123),Z2276,Z2882⟩,⟨⟨(R u94 (R u74 Z695 74) 94),Z3993,(R u94 (R u74 Z695 74) 94),(R u94 (R u74 Z695 74) 94)⟩,(R u28 Z1612 28),Z2421,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z853 65),Z4140,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u37 Z1907 37),Z2627,Z3319⟩,⟨(R u7 Z1149 7),(R u74 Z2161 74),(R u101 Z2740 101),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1197,Z2225,Z2780⟩,⟨⟨Z500,Z3863,Z500,Z500⟩,(R u94 Z1528 94),Z2342,(R u57 Z2915 57)⟩,⟨⟨(R u71 Z748 71),(R (R Z4028 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1760 u66 66) u97 97),Z2474,(R u57 Z3116 57)⟩,⟨⟨Z950,Z4164,Z950,Z950⟩,Z2025,Z2658,Z3390⟩⟩,⟨⟨⟨Z247,Z3756,Z247,Z247⟩,Z1221,Z2241,Z2808⟩,⟨⟨(R u28 Z552 28),Z3885,(R u28 Z552 28),(R u28 Z552 28)⟩,Z1565,Z2369,(R u121 Z2932 121)⟩,⟨⟨Z783,Z4059,Z783,Z783⟩,Z1829,(R u121 Z2516 121),(R (R Z3180 u30 30) u64 64)⟩,⟨(R u82 Z1008 82),(R Z2060 u103 103),Z2680,Z3506⟩⟩,⟨⟨⟨(R u7 Z338 7),Z3783,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1279 121),Z2263,Z2847⟩,⟨⟨Z618,Z3959,Z618,Z618⟩,Z1590,Z2394,(R u57 Z2954 57)⟩,⟨⟨Z804,Z4110,Z804,Z804⟩,Z1866,(R u82 Z2586 82),(R Z3234 u64 64)⟩,⟨(R Z1099 u18 18),Z2117,Z2697,Z3593⟩⟩,⟨⟨⟨(R u74 (R u65 Z415 65) 74),Z3827,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R u28 Z1400 28),(R u101 Z2304 101),Z2886⟩,⟨⟨Z705,Z3997,Z705,Z705⟩,(R u94 Z1635 94),(R Z2433 u103 103),(R u57 Z3014 57)⟩,⟨⟨(R u82 Z897 82),Z4144,(R u82 Z897 82),(R u82 Z897 82)⟩,(R u37 Z1912 37),(R Z2641 u123 123),Z3327⟩,⟨(R u71 Z1165 71),Z2175,Z2754,Z3653⟩⟩⟩,⟨⟨⟨⟨Z157,Z3713,Z157,Z157⟩,Z1201,Z2229,Z2786⟩,⟨⟨Z522,Z3873,Z522,Z522⟩,(R u94 Z1536 94),Z2346,(R u57 Z2919 57)⟩,⟨⟨Z758,(R (R Z4032 u26 26) u90 90),Z758,Z758⟩,Z1773,Z2483,(R u57 Z3124 57)⟩,⟨Z961,Z2031,Z2662,Z3430⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3760,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1225,Z2251,Z2817⟩,⟨⟨(R u74 Z573 74),(R (R Z3942 u26 26) u90 90),(R u74 Z573 74),(R u74 Z573 74)⟩,Z1571,Z2374,(R u121 Z2940 121)⟩,⟨⟨Z790,Z4071,Z790,Z790⟩,Z1843,(R u121 Z2529 121),(R (R Z3184 u30 30) u64 64)⟩,⟨Z1025,(R u57 Z2070 57),Z2684,Z3519⟩⟩,⟨⟨⟨Z360,Z3789,Z360,Z360⟩,(R u28 Z1344 28),Z2267,(R Z2858 u103 103)⟩,⟨⟨(R Z650 u69 69),Z3974,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1595,(R Z2406 u39 39),(R u121 Z2977 121)⟩,⟨⟨Z811,Z4132,Z811,Z811⟩,Z1870,Z2597,Z3251⟩,⟨(R u82 Z1121 82),(R Z2141 u10 10),(R u37 Z2703 37),Z3614⟩⟩,⟨⟨⟨(R u65 Z424 65),Z3831,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u28 Z1404 28),(R u101 Z2313 101),Z2892⟩,⟨⟨(R u7 Z714 7),Z4008,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1723,Z2440,Z3092⟩,⟨⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z4148,(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,(R u101 Z1932 101),(R Z2646 u123 123),Z3333⟩,⟨(R u71 Z1172 71),Z2195,Z2760,Z3661⟩⟩⟩,⟨⟨⟨⟨(R Z164 u3 3),Z3719,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1209,Z2233,Z2793⟩,⟨⟨Z529,Z3877,Z529,Z529⟩,(R u94 Z1546 94),Z2353,(R u57 Z2923 57)⟩,⟨⟨Z769,Z4042,Z769,Z769⟩,Z1799,(R Z2487 u128 128),(R u121 Z3138 121)⟩,⟨Z970,Z2049,Z2666,Z3458⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3764,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1231,Z2255,(R Z2832 u39 39)⟩,⟨⟨Z581,Z3948,Z581,Z581⟩,Z1581,Z2380,(R u121 Z2944 121)⟩,⟨⟨Z796,Z4075,Z796,Z796⟩,Z1853,Z2562,(R u94 Z3203 94)⟩,⟨Z1041,(R Z2086 u33 33),Z2688,Z3539⟩⟩,⟨⟨⟨(R u71 Z368 71),Z3805,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1367,Z2271,Z2869⟩,⟨⟨(R (R Z675 u10 10) u30 30),Z3987,(R (R Z675 u10 10) u30 30),(R (R Z675 u10 10) u30 30)⟩,Z1603,Z2414,(R u57 Z3000 57)⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4136,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,(R u101 Z1901 101),Z2618,(R (R Z3259 u123 123) u128 128)⟩,⟨(R u7 Z1137 7),Z2148,(R u101 Z2729 101),Z3619⟩⟩,⟨⟨⟨(R u74 Z470 74),Z3839,(R u74 Z470 74),(R u74 Z470 74)⟩,(R u28 Z1414 28),Z2330,Z2901⟩,⟨⟨(R u7 Z723 7),Z4016,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1728,(R Z2460 u64 64),(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z926,Z4155,Z926,Z926⟩,(R u101 Z1937 101),Z2650,Z3341⟩,⟨Z1182,Z2205,Z2766,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1191,(R Z2222 u123 123),Z2771⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),Z3860,(R (R u74 (R Z491 u66 66) 74) u90 90),(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,(R Z1472 u30 30),Z2339,(R Z2910 u128 128)⟩,⟨⟨(R u71 Z742 71),(R (R Z4025 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1750,Z2468,(R u57 Z3110 57)⟩,⟨⟨Z945,Z4160,Z945,Z945⟩,Z2011,Z2655,Z3385⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3746,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1217,Z2238,Z2804⟩,⟨⟨(R Z541 u67 67),Z3882,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1560,Z2366,(R u57 Z2928 57)⟩,⟨⟨Z776,Z4056,Z776,Z776⟩,Z1819,(R u57 Z2499 57),(R u121 Z3150 121)⟩,⟨(R u82 Z1000 82),Z2056,Z2677,Z3486⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3778,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1274 121),Z2260,Z2839⟩,⟨⟨Z605,Z3955,Z605,Z605⟩,Z1586,Z2388,(R u57 Z2949 57)⟩,⟨⟨Z801,Z4107,Z801,Z801⟩,Z1859,(R Z2567 u18 18),Z3231⟩,⟨(R Z1074 u69 69),(R u121 Z2106 121),Z2693,Z3575⟩⟩,⟨⟨⟨(R u1 Z401 1),Z3824,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R Z1391 u92 92) u123 123),(R u37 Z2278 37),(R Z2883 u64 64)⟩,⟨⟨(R u74 Z696 74),Z3994,(R u74 Z696 74),(R u74 Z696 74)⟩,(R u28 Z1623 28),Z2427,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z854 65),Z4141,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u37 Z1908 37),Z2630,Z3321⟩,⟨Z1151,Z2164,(R u101 Z2742 101),Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u18 18),Z3708,(R (R Z61 u10 10) u18 18),(R (R Z61 u10 10) u18 18)⟩,Z1198,Z2226,Z2781⟩,⟨⟨Z503,Z3864,Z503,Z503⟩,(R u94 Z1529 94),Z2343,(R u57 Z2916 57)⟩,⟨⟨(R u71 Z749 71),(R (R Z4029 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1761 u66 66) u97 97),Z2476,(R u57 Z3117 57)⟩,⟨⟨Z952,Z4166,Z952,Z952⟩,Z2028,Z2659,Z3397⟩⟩,⟨⟨⟨Z261,Z3757,Z261,Z261⟩,Z1222,Z2242,Z2811⟩,⟨⟨(R u28 Z554 28),Z3886,(R u28 Z554 28),(R u28 Z554 28)⟩,Z1566,Z2370,(R u121 Z2933 121)⟩,⟨⟨Z785,Z4061,Z785,Z785⟩,Z1830,(R u121 Z2519 121),(R (R Z3181 u30 30) u64 64)⟩,⟨(R u82 Z1009 82),(R Z2061 u103 103),Z2681,Z3508⟩⟩,⟨⟨⟨(R u7 Z341 7),Z3784,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1280 121),Z2264,Z2850⟩,⟨⟨(R Z621 u5 5),Z3960,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1591,Z2398,(R u121 Z2973 121)⟩,⟨⟨Z805,Z4111,Z805,Z805⟩,Z1867,(R u82 Z2587 82),(R Z3235 u64 64)⟩,⟨(R (R Z1102 u18 18) u30 30),Z2138,Z2698,Z3595⟩⟩,⟨⟨⟨(R u74 (R u65 Z418 65) 74),Z3828,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R u28 Z1401 28),(R u101 Z2307 101),Z2888⟩,⟨⟨(R u7 Z707 7),(R (R Z3999 u26 26) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u94 Z1646 94),(R Z2434 u103 103),(R u57 Z3015 57)⟩,⟨⟨(R u82 Z903 82),Z4145,(R u82 Z903 82),(R u82 Z903 82)⟩,(R u37 Z1913 37),(R Z2642 u123 123),Z3328⟩,⟨(R u71 Z1167 71),Z2191,Z2755,Z3654⟩⟩⟩,⟨⟨⟨⟨Z159,Z3715,Z159,Z159⟩,Z1202,Z2230,Z2790⟩,⟨⟨Z523,Z3874,Z523,Z523⟩,(R u94 Z1540 94),Z2347,(R u57 Z2920 57)⟩,⟨⟨Z761,(R (R Z4033 u26 26) u90 90),Z761,Z761⟩,(R (R (R Z1787 u3 3) u33 33) u39 39),(R Z2484 u128 128),(R u121 Z3132 121)⟩,⟨(R Z964 u67 67),(R Z2033 u39 39),Z2663,Z3437⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3761,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,Z1226,Z2252,Z2824⟩,⟨⟨(R u74 Z574 74),Z3943,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1572,Z2377,(R u121 Z2941 121)⟩,⟨⟨Z791,Z4072,Z791,Z791⟩,Z1844,(R u121 Z2532 121),(R u94 Z3193 94)⟩,⟨Z1028,(R u57 Z2074 57),Z2685,Z3524⟩⟩,⟨⟨⟨(R u71 Z365 71),Z3791,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1346 28),Z2268,Z2859⟩,⟨⟨Z652,(R (R Z3981 u26 26) u90 90),Z652,Z652⟩,Z1597,Z2409,(R u121 Z2978 121)⟩,⟨⟨(R Z833 u18 18),Z4133,(R Z833 u18 18),(R Z833 u18 18)⟩,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2601,Z3253⟩,⟨Z1129,(R Z2142 u10 10),(R u37 Z2712 37),Z3615⟩⟩,⟨⟨⟨(R u65 Z427 65),Z3832,(R u65 Z427 65),(R u65 Z427 65)⟩,(R u28 Z1411 28),(R u101 Z2316 101),Z2895⟩,⟨⟨(R u7 Z716 7),Z4009,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1724,Z2444,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z917,Z4149,Z917,Z917⟩,(R u101 Z1933 101),Z2647,Z3337⟩,⟨(R u71 Z1174 71),Z2200,Z2762,Z3663⟩⟩⟩,⟨⟨⟨⟨Z184,Z3721,Z184,Z184⟩,Z1210,Z2234,Z2795⟩,⟨⟨Z531,Z3878,Z531,Z531⟩,(R u94 (R Z1547 u90 90) 94),Z2356,(R u57 Z2924 57)⟩,⟨⟨Z771,Z4043,Z771,Z771⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),Z2488,(R u121 Z3142 121)⟩,⟨(R u28 Z975 28),Z2051,Z2667,Z3470⟩⟩,⟨⟨⟨(R u7 Z314 7),Z3767,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1235,Z2256,Z2833⟩,⟨⟨(R u74 Z583 74),Z3951,(R u74 Z583 74),(R u74 Z583 74)⟩,Z1582,Z2381,(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z797,Z4076,Z797,Z797⟩,Z1854,(R Z2563 u18 18),(R u94 Z3204 94)⟩,⟨(R Z1046 u5 5),(R u121 Z2093 121),Z2689,Z3543⟩⟩,⟨⟨⟨(R u71 Z369 71),Z3806,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1384,Z2272,Z2875⟩,⟨⟨(R (R Z678 u10 10) u30 30),Z3990,(R (R Z678 u10 10) u30 30),(R (R Z678 u10 10) u30 30)⟩,Z1605,Z2415,(R u57 Z3001 57)⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4137,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2619,(R (R Z3260 u123 123) u128 128)⟩,⟨(R u7 Z1139 7),(R u74 Z2150 74),(R u101 Z2734 101),Z3620⟩⟩,⟨⟨⟨(R u74 Z473 74),Z3840,(R u74 Z473 74),(R u74 Z473 74)⟩,Z1447,Z2332,(R Z2906 u128 128)⟩,⟨⟨(R u7 Z725 7),(R (R Z4017 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1729,(R Z2461 u64 64),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z932,Z4156,Z932,Z932⟩,(R u101 Z1938 101),Z2651,Z3351⟩,⟨Z1183,(R Z2217 u123 123),Z2767,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),Z3699,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,Z1194,Z2223,Z2772⟩,⟨⟨(R (R u74 (R Z492 u66 66) 74) u90 90),Z3861,(R (R u74 (R Z492 u66 66) 74) u90 90),(R (R u74 (R Z492 u66 66) 74) u90 90)⟩,(R u94 Z1475 94),Z2340,(R Z2911 u128 128)⟩,⟨⟨(R u71 Z745 71),(R (R Z4026 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1752,Z2470,(R u57 Z3111 57)⟩,⟨⟨Z947,Z4161,Z947,Z947⟩,Z2022,Z2656,Z3386⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3752,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1219,Z2239,Z2806⟩,⟨⟨(R Z545 u67 67),Z3883,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1562,Z2367,(R u57 Z2929 57)⟩,⟨⟨Z777,Z4057,Z777,Z777⟩,Z1823,(R u57 Z2503 57),Z3158⟩,⟨Z1003,Z2057,Z2678,Z3500⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3780,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u121 Z1276 121),Z2261,Z2841⟩,⟨⟨Z606,Z3957,Z606,Z606⟩,Z1588,Z2389,(R u57 Z2951 57)⟩,⟨⟨Z802,Z4108,Z802,Z802⟩,Z1861,(R u82 Z2577 82),(R Z3232 u64 64)⟩,⟨Z1076,(R u121 Z2109 121),Z2694,Z3579⟩⟩,⟨⟨⟨(R u1 Z405 1),Z3825,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R Z1392 u92 92) u123 123),(R u37 Z2291 37),(R Z2884 u64 64)⟩,⟨⟨(R u94 (R u74 Z697 74) 94),Z3995,(R u94 (R u74 Z697 74) 94),(R u94 (R u74 Z697 74) 94)⟩,(R (R Z1630 u30 30) u64 64),(R Z2430 u103 103),(R u57 Z3012 57)⟩,⟨⟨(R u82 Z891 82),Z4142,(R u82 Z891 82),(R u82 Z891 82)⟩,(R u37 Z1910 37),Z2632,Z3322⟩,⟨(R u71 Z1161 71),Z2170,Z2748,Z3651⟩⟩⟩,⟨⟨⟨⟨Z141,Z3710,Z141,Z141⟩,Z1199,Z2227,Z2783⟩,⟨⟨Z509,Z3866,Z509,Z509⟩,(R u94 Z1530 94),Z2344,(R u57 Z2917 57)⟩,⟨⟨(R u71 Z751 71),(R (R Z4030 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1763 u66 66) u97 97),Z2479,(R u57 Z3118 57)⟩,⟨Z954,Z2029,Z2660,Z3410⟩⟩,⟨⟨⟨Z264,Z3758,Z264,Z264⟩,Z1223,Z2243,Z2813⟩,⟨⟨(R u28 Z563 28),Z3940,(R u28 Z563 28),(R u28 Z563 28)⟩,Z1568,Z2372,(R u121 Z2934 121)⟩,⟨⟨Z787,Z4067,Z787,Z787⟩,Z1839,(R u121 Z2523 121),(R (R Z3182 u30 30) u64 64)⟩,⟨(R Z1021 u92 92),Z2064,Z2682,Z3509⟩⟩,⟨⟨⟨(R u7 Z343 7),Z3786,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1341,Z2265,(R Z2855 u103 103)⟩,⟨⟨Z644,(R (R Z3962 u26 26) u90 90),Z644,Z644⟩,Z1592,Z2401,(R u121 Z2974 121)⟩,⟨⟨Z806,Z4112,Z806,Z806⟩,Z1868,Z2588,(R Z3236 u64 64)⟩,⟨(R u94 (R u82 Z1119 82) 94),(R Z2139 u10 10),Z2699,Z3610⟩⟩,⟨⟨⟨(R u74 (R u65 Z421 65) 74),Z3829,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u28 Z1402 28),(R u101 Z2310 101),Z2889⟩,⟨⟨(R u7 Z710 7),Z4001,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1657 u92 92) u128 128),Z2435,Z3052⟩,⟨⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z4146,(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,(R u37 Z1915 37),(R Z2644 u123 123),Z3330⟩,⟨(R u71 Z1169 71),Z2193,Z2757,Z3656⟩⟩⟩,⟨⟨⟨⟨Z160,Z3716,Z160,Z160⟩,Z1203,Z2231,Z2791⟩,⟨⟨Z525,Z3875,Z525,Z525⟩,(R u94 Z1541 94),Z2348,(R u57 Z2921 57)⟩,⟨⟨Z762,Z4038,Z762,Z762⟩,(R (R (R Z1788 u3 3) u33 33) u39 39),(R Z2485 u128 128),(R u121 Z3136 121)⟩,⟨(R Z966 u67 67),(R Z2034 u39 39),Z2664,Z3439⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3762,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1227,Z2253,(R Z2829 u39 39)⟩,⟨⟨(R u74 Z576 74),Z3944,(R u74 Z576 74),(R u74 Z576 74)⟩,Z1574,Z2378,(R u121 Z2942 121)⟩,⟨⟨Z794,Z4073,Z794,Z794⟩,Z1845,(R Z2537 u97 97),(R u94 Z3194 94)⟩,⟨Z1030,(R u57 Z2076 57),Z2686,Z3531⟩⟩,⟨⟨⟨(R u71 Z366 71),Z3792,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u28 Z1347 28),Z2269,Z2862⟩,⟨⟨Z656,Z3982,Z656,Z656⟩,Z1598,Z2411,(R u121 Z2980 121)⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z4134,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,(R u101 Z1891 101),Z2615,Z3257⟩,⟨(R u7 Z1132 7),(R Z2143 u10 10),(R u37 Z2716 37),Z3616⟩⟩,⟨⟨⟨(R u65 Z430 65),Z3833,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u28 Z1412 28),Z2325,Z2897⟩,⟨⟨(R u7 Z720 7),Z4013,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1726,(R Z2456 u64 64),(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨Z921,Z4153,Z921,Z921⟩,(R u101 Z1934 101),Z2648,Z3338⟩,⟨(R u71 Z1175 71),Z2201,Z2764,Z3665⟩⟩⟩,⟨⟨⟨⟨Z185,Z3722,Z185,Z185⟩,Z1212,Z2235,Z2796⟩,⟨⟨Z535,Z3879,Z535,Z535⟩,(R u94 (R Z1551 u90 90) 94),Z2358,(R u57 Z2925 57)⟩,⟨⟨Z772,Z4044,Z772,Z772⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u57 Z2490 57),(R u121 Z3143 121)⟩,⟨(R Z993 u18 18),Z2053,Z2674,Z3472⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3769,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,(R u57 Z1248 57),Z2257,Z2834⟩,⟨⟨(R Z597 u92 92),Z3952,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1583,Z2382,Z2946⟩,⟨⟨Z798,Z4078,Z798,Z798⟩,Z1855,(R Z2564 u18 18),(R Z3205 u128 128)⟩,⟨(R Z1049 u5 5),(R u121 Z2096 121),Z2690,Z3545⟩⟩,⟨⟨⟨(R u71 Z370 71),Z3820,(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1388 u92 92),Z2273,(R Z2880 u64 64)⟩,⟨⟨(R u94 Z688 94),Z3991,(R u94 Z688 94),(R u94 Z688 94)⟩,Z1606,Z2418,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z849 65),Z4138,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1905,Z2624,(R (R Z3262 u123 123) u128 128)⟩,⟨(R u7 Z1145 7),(R u74 Z2156 74),(R u101 Z2736 101),Z3635⟩⟩,⟨⟨⟨(R u74 Z479 74),Z3854,(R u74 Z479 74),(R u74 Z479 74)⟩,(R Z1469 u30 30),Z2333,(R Z2907 u128 128)⟩,⟨⟨(R u71 Z736 71),(R (R Z4018 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,Z1732,Z2462,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z935,Z4157,Z935,Z935⟩,(R u101 Z1939 101),Z2652,Z3372⟩,⟨Z1184,(R Z2219 u123 123),Z2768,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z39 1),Z3701,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1195,Z2224,Z2773⟩,⟨⟨Z493,Z3862,Z493,Z493⟩,Z1499,Z2341,(R u57 Z2914 57)⟩,⟨⟨(R u71 Z746 71),(R (R Z4027 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1755,Z2472,(R u57 Z3112 57)⟩,⟨⟨Z948,Z4162,Z948,Z948⟩,Z2023,Z2657,Z3388⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3754,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1220,Z2240,Z2807⟩,⟨⟨Z546,Z3884,Z546,Z546⟩,Z1563,Z2368,(R u121 Z2931 121)⟩,⟨⟨Z780,Z4058,Z780,Z780⟩,Z1824,(R Z2511 u33 33),(R Z3179 u64 64)⟩,⟨Z1006,(R Z2059 u103 103),Z2679,Z3505⟩⟩,⟨⟨⟨Z334,Z3782,Z334,Z334⟩,(R u121 Z1277 121),Z2262,Z2843⟩,⟨⟨Z609,Z3958,Z609,Z609⟩,Z1589,Z2392,(R u57 Z2952 57)⟩,⟨⟨Z803,Z4109,Z803,Z803⟩,Z1865,(R u82 Z2580 82),(R Z3233 u64 64)⟩,⟨Z1080,(R Z2112 u97 97),Z2696,Z3589⟩⟩,⟨⟨⟨(R Z410 u10 10),Z3826,(R Z410 u10 10),(R Z410 u10 10)⟩,(R u28 Z1399 28),Z2299,(R Z2885 u64 64)⟩,⟨⟨(R u94 Z698 94),Z3996,(R u94 Z698 94),(R u94 Z698 94)⟩,(R u94 Z1634 94),(R Z2432 u103 103),(R u57 Z3013 57)⟩,⟨⟨(R u82 Z894 82),Z4143,(R u82 Z894 82),(R u82 Z894 82)⟩,(R u37 Z1911 37),Z2639,Z3324⟩,⟨(R u71 Z1163 71),Z2172,Z2753,Z3652⟩⟩⟩,⟨⟨⟨⟨Z156,Z3712,Z156,Z156⟩,Z1200,Z2228,Z2784⟩,⟨⟨(R Z519 u3 3),Z3868,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u94 Z1534 94),Z2345,(R u57 Z2918 57)⟩,⟨⟨Z754,(R (R Z4031 u26 26) u90 90),Z754,Z754⟩,Z1765,(R Z2482 u128 128),(R u57 Z3123 57)⟩,⟨Z958,Z2030,Z2661,Z3427⟩⟩,⟨⟨⟨Z267,Z3759,Z267,Z267⟩,Z1224,Z2250,Z2815⟩,⟨⟨(R Z568 u10 10),Z3941,(R Z568 u10 10),(R Z568 u10 10)⟩,Z1569,Z2373,(R u121 Z2939 121)⟩,⟨⟨Z788,Z4070,Z788,Z788⟩,Z1842,(R u121 Z2525 121),(R Z3183 u30 30)⟩,⟨Z1023,(R u57 Z2067 57),Z2683,Z3515⟩⟩,⟨⟨⟨(R u7 Z344 7),Z3787,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 Z1343 28),Z2266,(R Z2856 u103 103)⟩,⟨⟨(R Z647 u69 69),Z3972,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1594,(R Z2404 u39 39),(R u121 Z2975 121)⟩,⟨⟨Z808,Z4113,Z808,Z808⟩,Z1869,Z2594,Z3237⟩,⟨(R u94 (R u82 Z1120 82) 94),(R Z2140 u10 10),Z2700,Z3613⟩⟩,⟨⟨⟨(R u74 (R u65 Z422 65) 74),Z3830,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u28 Z1403 28),(R u101 Z2311 101),Z2891⟩,⟨⟨(R u7 Z713 7),Z4002,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1712,Z2437,(R Z3073 u64 64)⟩,⟨⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z4147,(R (R u82 (R Z915 u66 66) 82) u90 90),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,Z1931,(R Z2645 u123 123),Z3331⟩,⟨(R u71 Z1171 71),Z2194,Z2758,Z3658⟩⟩⟩,⟨⟨⟨⟨Z161,Z3718,Z161,Z161⟩,Z1205,Z2232,Z2792⟩,⟨⟨Z526,Z3876,Z526,Z526⟩,(R u94 Z1542 94),Z2349,(R u57 Z2922 57)⟩,⟨⟨Z765,Z4041,Z765,Z765⟩,(R (R (R Z1791 u3 3) u33 33) u39 39),(R Z2486 u128 128),(R u121 Z3137 121)⟩,⟨(R Z969 u67 67),(R Z2035 u39 39),Z2665,Z3443⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3763,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1228,Z2254,(R Z2830 u39 39)⟩,⟨⟨Z579,Z3945,Z579,Z579⟩,Z1580,Z2379,(R u121 Z2943 121)⟩,⟨⟨Z795,Z4074,Z795,Z795⟩,Z1851,Z2541,(R u94 Z3202 94)⟩,⟨Z1032,(R u57 Z2080 57),Z2687,Z3534⟩⟩,⟨⟨⟨(R u71 Z367 71),Z3801,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u28 Z1349 28),Z2270,Z2863⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z3984,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,Z1600,Z2412,(R Z2998 u90 90)⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z4135,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,(R u101 Z1892 101),Z2616,(R (R Z3258 u123 123) u128 128)⟩,⟨(R u7 Z1135 7),Z2144,Z2722,Z3618⟩⟩,⟨⟨⟨(R u74 Z467 74),Z3835,(R u74 Z467 74),(R u74 Z467 74)⟩,(R u28 Z1413 28),Z2329,Z2898⟩,⟨⟨(R u7 Z722 7),Z4014,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1727,(R Z2458 u64 64),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨Z924,Z4154,Z924,Z924⟩,(R u101 Z1936 101),Z2649,Z3339⟩,⟨Z1177,Z2203,Z2765,Z3666⟩⟩⟩,⟨⟨⟨⟨Z186,Z3724,Z186,Z186⟩,Z1213,Z2236,Z2797⟩,⟨⟨Z538,Z3880,Z538,Z538⟩,Z1553,Z2359,(R u57 Z2926 57)⟩,⟨⟨Z773,Z4048,Z773,Z773⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u57 Z2493 57),(R u121 Z3144 121)⟩,⟨(R u82 Z997 82),Z2054,Z2675,Z3477⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3775,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u57 Z1253 57),Z2258,Z2836⟩,⟨⟨Z599,Z3953,Z599,Z599⟩,Z1584,Z2383,(R u57 Z2947 57)⟩,⟨⟨Z799,Z4105,Z799,Z799⟩,Z1856,(R Z2565 u18 18),Z3211⟩,⟨(R Z1070 u69 69),(R u121 Z2100 121),Z2691,Z3572⟩⟩,⟨⟨⟨Z386,Z3821,Z386,Z386⟩,(R (R Z1389 u92 92) u123 123),Z2274,(R Z2881 u64 64)⟩,⟨⟨(R u94 (R u74 Z690 74) 94),Z3992,(R u94 (R u74 Z690 74) 94),(R u94 (R u74 Z690 74) 94)⟩,(R u28 Z1611 28),Z2420,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z851 65),Z4139,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u37 Z1906 37),Z2626,(R Z3263 u123 123)⟩,⟨(R u7 Z1148 7),(R u74 Z2158 74),(R u101 Z2738 101),Z3644⟩⟩,⟨⟨⟨(R (R u74 (R Z487 u66 66) 74) u90 90),Z3858,(R (R u74 (R Z487 u66 66) 74) u90 90),(R (R u74 (R Z487 u66 66) 74) u90 90)⟩,(R Z1470 u30 30),Z2335,Z2908⟩,⟨⟨(R u71 Z739 71),(R (R Z4019 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1737 u33 33),Z2463,Z3105⟩,⟨⟨(R Z938 u3 3),Z4158,(R Z938 u3 3),(R Z938 u3 3)⟩,(R u101 Z1940 101),Z2653,Z3382⟩,⟨Z1186,(R Z2220 u123 123),Z2769,Z3675⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2464210 ok2464210)
