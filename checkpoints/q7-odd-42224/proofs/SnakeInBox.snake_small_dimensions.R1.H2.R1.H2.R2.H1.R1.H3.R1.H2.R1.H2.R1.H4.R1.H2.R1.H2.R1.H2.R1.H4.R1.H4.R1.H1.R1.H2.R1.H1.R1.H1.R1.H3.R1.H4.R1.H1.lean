import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2444212 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 97318390292621) (lf 15772442787) (lf 125355869110316)) (node (lf 29138736029701) (lf 103366241173668) (lf 909359) (lf 29138736029701)) (node (lf 88521223397525) (lf 1564849) (lf 3514795) (lf 88521223397525)) (node (lf 125905692565667) (lf 103367511432038939215052822) (lf 3514795) (lf 125905692565667))) (node (node (lf 13221666949) (lf 16040468655) (lf 108203214782563847118798918) (lf 1736788)) (node (lf 117108525670533) (lf 1107989974220161190) (lf 679987) (lf 117108525670533)) (node (lf 12819112095) (lf 21878325319) (lf 3178785) (lf 12819112095)) (node (lf 30239724216359) (lf 6107586587) (lf 3482023) (lf 30239724216359))) (node (node (lf 95118293082253) (lf 11879702697) (lf 15638257893) (lf 95118293082253)) (node (lf 963857191877664914) (lf 1548349) (lf 7986798647) (lf 963857191877664914)) (node (lf 10805813401) (lf 13758931085) (lf 3506485) (lf 10805813401)) (node (lf 1035923583082487970) (lf 6241820749) (lf 3408255) (lf 1035923583082487970))) (node (node (lf 11879456905) (lf 12148170915) (lf 893029) (lf 11879456905)) (node (lf 972865490711117960) (lf 12684992669) (lf 208914457788476) (lf 972865490711117960)) (node (lf 55528357404707) (lf 1744981) (lf 3342663) (lf 55528357404707)) (node (lf 1044931881915941000) (lf 6241853521) (lf 1277980) (lf 1044931881915941000)))) (node (node (node (lf 4630585349) (lf 8707709976289488486540) (lf 13134568226422340206628) (lf 116560312827956)) (node (lf 99516071190675) (lf 103366241058964) (lf 7449976881) (lf 99516071190675)) (node (lf 8117288054694580748428) (lf 104466222547104) (lf 3162383) (lf 8117288054694580748428)) (node (lf 125905692598437) (lf 9076770979996205891734) (lf 3457381) (lf 125905692598437))) (node (node (lf 22541666230281) (lf 12819226791) (lf 128108608413863) (lf 126458065109076)) (node (lf 7822230218758660702340) (lf 31339772813353) (lf 2023635) (lf 7822230218758660702340)) (node (lf 12819095703) (lf 1794253) (lf 3424553) (lf 12819095703)) (node (lf 56628540203047) (lf 14832853147) (lf 3449251) (lf 56628540203047))) (node (node (lf 148437157003280) (lf 11879653521) (lf 128108541542568) (lf 148437157003280)) (node (lf 48929945329673) (lf 4094124061) (lf 2023607) (lf 48929945329673)) (node (lf 87650737709102135901454371) (lf 663569) (lf 3424567) (lf 87650737709102135901454371)) (node (lf 89464347826474012186542088) (lf 121510666338508) (lf 3539327) (lf 89464347826474012186542088))) (node (node (lf 82814444134824463330082835) (lf 12282388627) (lf 892973) (lf 82814444134824463330082835)) (node (lf 50029725442067) (lf 4228341807) (lf 210014640521278) (lf 50029725442067)) (node (lf 55528357437477) (lf 12544200349672429731860) (lf 3342667) (lf 55528357437477)) (node (lf 58826892337187) (lf 1585317652275527712) (lf 98967321215016) (lf 58826892337187)))) (node (node (node (lf 78582687194285503361908741) (lf 4228259887) (lf 130307766132901) (lf 102266795671606)) (node (lf 117110136283283) (lf 34638307581975) (lf 1657385143260479536) (lf 117110136283283)) (node (lf 1302559) (lf 1459212463857246212) (lf 3326223) (lf 1302559)) (node (lf 99517413499013) (lf 5973401685) (lf 3457383) (lf 99517413499013))) (node (node (lf 92919001325701) (lf 1450033) (lf 9076843046387410583718) (lf 92919001325701)) (node (lf 47832447000599) (lf 11584834534455804051498) (lf 1859795) (lf 47832447000599)) (node (lf 18144022470681) (lf 1679437) (lf 3457325) (lf 18144022470681)) (node (lf 100616656707747) (lf 6241869909) (lf 3391869) (lf 100616656707747))) (node (node (lf 11678236816) (lf 3557187619) (lf 16846282987) (lf 11678236816)) (node (lf 88520954929289) (lf 12685107381) (lf 1908953) (lf 88520954929289)) (node (lf 11476983971) (lf 6107603027) (lf 3522875) (lf 11476983971)) (node (lf 128104447402149) (lf 778327) (lf 116558433779736) (lf 128104447402149))) (node (node (lf 7748434236364146507923) (lf 33538930286629) (lf 7315497005) (lf 7748434236364146507923)) (node (lf 102815008792731) (lf 11732412989545260630046) (lf 3252619) (lf 102815008792731)) (node (lf 29140078338053) (lf 990910679573217476) (lf 3490133) (lf 29140078338053)) (node (lf 102816082665643) (lf 6778806307) (lf 116559507521576) (lf 102816082665643)))) (node (node (node (lf 13221568645) (lf 7449468967) (lf 1044961022799544484) (lf 125356540198966)) (node (lf 99516071190661) (lf 93696104703966975552176150) (lf 974931) (lf 99516071190661)) (node (lf 4228112407) (lf 116561924366468) (lf 3522841) (lf 4228112407)) (node (lf 8412490009117514285188) (lf 14564384981) (lf 3375473) (lf 8412490009117514285188))) (node (node (lf 92369178402948) (lf 3288670225) (lf 7047274597) (lf 92369178402948)) (node (lf 118209782161559) (lf 9224227824150620029082) (lf 2023543) (lf 118209782161559)) (node (lf 2214797329) (lf 7315628109) (lf 3375413) (lf 2214797329)) (node (lf 127005338427555) (lf 761941) (lf 3506557) (lf 127005338427555))) (node (node (lf 5435957257) (lf 3691405331) (lf 893035) (lf 5435957257)) (node (lf 720660063086346376) (lf 103916399665309) (lf 25502253148) (lf 720660063086346376)) (node (lf 24741763391523) (lf 14295916691) (lf 3178821) (lf 24741763391523)) (node (lf 1044931881915957412) (lf 6376104017) (lf 92369446043676) (lf 1044931881915957412))) (node (node (lf 29139004465171) (lf 11363464596172608782356) (lf 7449960551) (lf 29139004465171)) (node (lf 981886983952621714) (lf 12819292335) (lf 3350935) (lf 981886983952621714)) (node (lf 95119098552483) (lf 990910679573102740) (lf 3318163) (lf 95119098552483)) (node (lf 1053944579064422562) (lf 15772459235) (lf 98967589650476) (lf 1053944579064422562))))) (node (node (node (node (lf 1335429) (lf 6936768500368374268044) (lf 1876069) (lf 100067638165556)) (node (lf 46732801155093) (lf 103366241173652) (lf 16040935654) (lf 46732801155093)) (node (lf 88521223397517) (lf 1564833) (lf 3547567) (lf 88521223397517)) (node (lf 125906229436579) (lf 119311441649815) (lf 3375461) (lf 125906229436579))) (node (node (lf 13221798021) (lf 11745452199) (lf 108203214782563847118798886) (lf 1753174)) (node (lf 117110136348821) (lf 1107989974220161174) (lf 1666396739890462770) (lf 117110136348821)) (node (lf 10671579287) (lf 1753287) (lf 3522851) (lf 10671579287)) (node (lf 56628003282983) (lf 12765570287955625000986) (lf 3539313) (lf 56628003282983))) (node (node (lf 95118293049477) (lf 11879686313) (lf 128108608659625) (lf 95118293049477)) (node (lf 963870386419851410) (lf 4094124085) (lf 7986667575) (lf 963870386419851410)) (node (lf 10805813393) (lf 15906611405) (lf 3522869) (lf 10805813393)) (node (lf 1035927981531652258) (lf 6241820701) (lf 3441023) (lf 1035927981531652258))) (node (node (lf 11879587985) (lf 12148170899) (lf 7315693645) (lf 11879587985)) (node (lf 1269787) (lf 103915996946589) (lf 7449862207) (lf 1269787)) (node (lf 55528894275619) (lf 51132995624981) (lf 3195211) (lf 55528894275619)) (node (lf 32438747504683) (lf 6241787937) (lf 117658213859356) (lf 32438747504683)))) (node (node (node (lf 4630618117) (lf 8707709974640019669132) (lf 13134568224772871192612) (lf 117659824472116)) (node (lf 117108257235091) (lf 1499191) (lf 7449747505) (lf 117108257235091)) (node (lf 8117414157133615939732) (lf 1613893) (lf 3211535) (lf 8117414157133615939732)) (node (lf 99517145063557) (lf 9076798002144061472918) (lf 3539301) (lf 99517145063557))) (node (node (lf 1188972292932182020) (lf 16040452263) (lf 9076870068535266394310) (lf 125358687682646)) (node (lf 1237015) (lf 31339772813337) (lf 2023603) (lf 1237015)) (node (lf 14966579351) (lf 1925325) (lf 3522857) (lf 14966579351)) (node (lf 10846928735012546469922) (lf 16846151899) (lf 3187075) (lf 10846928735012546469922))) (node (node (lf 1302673) (lf 1466419) (lf 7449960491) (lf 1302673)) (node (lf 48930482233353) (lf 4094074925) (lf 16577781943) (lf 48930482233353)) (node (lf 11208532131) (lf 1712332) (lf 3522871) (lf 11208532131)) (node (lf 89464347826477860678582280) (lf 121510666272924) (lf 92369177608216) (lf 89464347826477860678582280))) (node (node (lf 10134659219) (lf 12550824099) (lf 7315497005) (lf 10134659219)) (node (lf 50031738724379) (lf 4228341791) (lf 3162371) (lf 50031738724379)) (node (lf 29139809902597) (lf 12544200349672429617172) (lf 3375445) (lf 29139809902597)) (node (lf 58827831877675) (lf 1859683) (lf 100066832859176) (lf 58827831877675)))) (node (node (node (lf 9463472261) (lf 7449485359) (lf 128108474179749) (lf 1490998)) (node (lf 86321931657349) (lf 65425170161703) (lf 1657385142991847472) (lf 86321931657349)) (node (lf 4228128799) (lf 1459221259950268420) (lf 3358995) (lf 4228128799)) (node (lf 125906229502117) (lf 48934106603545) (lf 3539303) (lf 125906229502117))) (node (node (lf 92919001391241) (lf 3288719401) (lf 9076870068535266164902) (lf 92919001391241)) (node (lf 100615582834835) (lf 11584834534455804051482) (lf 1859763) (lf 100615582834835)) (node (lf 18143888220177) (lf 5436448837) (lf 3522861) (lf 18143888220177)) (node (lf 127004935774371) (lf 761947) (lf 3416479) (lf 127004935774371))) (node (node (lf 1187857) (lf 3557187603) (lf 16040943787) (lf 1187857)) (node (lf 119307280507017) (lf 12685107373) (lf 16510681304) (lf 119307280507017)) (node (lf 15235113123) (lf 5704933395) (lf 3277119) (lf 15235113123)) (node (lf 128104984289447) (lf 778271) (lf 117657945423896) (lf 128104984289447))) (node (node (lf 1220629) (lf 31339638464533) (lf 130307900350637) (lf 1220629)) (node (lf 102814874558611) (lf 12819325111) (lf 3285391) (lf 102814874558611)) (node (lf 55528894341157) (lf 990910679573217428) (lf 3359063) (lf 55528894341157)) (node (lf 102815948431523) (lf 7181492323) (lf 117659019165736) (lf 102815948431523)))) (node (node (node (lf 11074117765) (lf 7449600047) (lf 1062975421309026468) (lf 126456051843126)) (node (lf 117108257235077) (lf 105015642841239) (lf 974899) (lf 117108257235077)) (node (lf 6375596055) (lf 125358017388676) (lf 3162395) (lf 6375596055)) (node (lf 1368103) (lf 14564384921) (lf 3408241) (lf 1368103))) (node (node (lf 24740957921293) (lf 11215841098488869093392) (lf 57731273498665) (lf 24740957921293)) (node (lf 118209782145171) (lf 9224227824150619963546) (lf 974951) (lf 118209782145171)) (node (lf 10625473221738958618640) (lf 15906513101) (lf 3391797) (lf 10625473221738958618640)) (node (lf 127005875298467) (lf 6241820701) (lf 3539325) (lf 127005875298467))) (node (node (lf 5436088337) (lf 3959840803) (lf 7315742765) (lf 5436088337)) (node (lf 972865490711134356) (lf 103916399599773) (lf 25502253116) (lf 972865490711134356)) (node (lf 29139809902627) (lf 14698602707) (lf 3195205) (lf 29139809902627)) (node (lf 8560081976655523119240) (lf 6376103969) (lf 98966515908636) (lf 8560081976655523119240))) (node (node (lf 46732801122323) (lf 11363446580124630417428) (lf 909419) (lf 46732801122323)) (node (lf 18143888236557) (lf 12819292319) (lf 3424517) (lf 18143888236557)) (node (lf 99517145063587) (lf 1761367) (lf 3408225) (lf 99517145063587)) (node (lf 1417261) (lf 15369789603) (lf 100067101294636) (lf 1417261))))) (node (node (node (node (lf 1335443) (lf 8707709976289488486564) (lf 57731139018789) (lf 102266661453876)) (node (lf 46732801187861) (lf 99517749035156) (lf 16040935598) (lf 46732801187861)) (node (lf 121506572230805) (lf 1548465) (lf 3211529) (lf 121506572230805)) (node (lf 99517413531813) (lf 9076798002144061571270) (lf 3391845) (lf 99517413531813))) (node (node (lf 13745036271621) (lf 12819226795) (lf 108203214755541699262988326) (lf 1867876)) (node (lf 117110136283269) (lf 1107986125593821334) (lf 2056439) (lf 117110136283269)) (node (lf 12819095707) (lf 1884359) (lf 3211559) (lf 12819095707)) (node (lf 56628540153895) (lf 14967087323) (lf 3359091) (lf 56628540153895))) (node (node (lf 112711552966797) (lf 97318390276241) (lf 15638257833) (lf 112711552966797)) (node (lf 1253401) (lf 33539064438813) (lf 2023655) (lf 1253401)) (node (lf 10805780625) (lf 14832738445) (lf 3359031) (lf 10805780625)) (node (lf 1384489) (lf 121510733455517) (lf 3473791) (lf 1384489))) (node (node (lf 7674638256168252833928) (lf 12550856883) (lf 7315693613) (lf 7674638256168252833928)) (node (lf 32437673631771) (lf 1564735) (lf 210014640652382) (lf 32437673631771)) (node (lf 29140078370853) (lf 48933972254741) (lf 3244363) (lf 29140078370853)) (node (lf 58827026571307) (lf 1585318752055656528) (lf 126454307012636) (lf 58827026571307)))) (node (node (node (lf 2483200005) (lf 8707709976289488437388) (lf 13134568226422339960868) (lf 125356405981236)) (node (lf 99516339626131) (lf 34638441930791) (lf 7315529777) (lf 99516339626131)) (node (lf 8117414157133615939724) (lf 55531042086981) (lf 3244303) (lf 8117414157133615939724)) (node (lf 125906229469349) (lf 9076798001593970114710) (lf 3359079) (lf 125906229469349))) (node (node (lf 84122371432581) (lf 16040583343) (lf 9076870068535266394278) (lf 126458199326806)) (node (lf 30238247673875) (lf 31339772715033) (lf 2056403) (lf 30238247673875)) (node (lf 14966841503) (lf 1925339) (lf 3195179) (lf 14966841503)) (node (lf 10847144912193109418018) (lf 14967070875) (lf 3219847) (lf 10847144912193109418018))) (node (node (lf 1433745) (lf 3691421747) (lf 13355938164705535475754) (lf 1433745)) (node (lf 84628054252200188107210772) (lf 4094074909) (lf 16577650871) (lf 84628054252200188107210772)) (node (lf 12013838499) (lf 1728595) (lf 3359035) (lf 12013838499)) (node (lf 89464347826477860678565896) (lf 1826911) (lf 100065759117336) (lf 89464347826477860678565896))) (node (node (lf 10403111059) (lf 12550824083) (lf 7315693613) (lf 10403111059)) (node (lf 10404368998033204142098) (lf 4228309039) (lf 3195139) (lf 10404368998033204142098)) (node (lf 55528894308389) (lf 119311307530437) (lf 3391829) (lf 55528894308389)) (node (lf 10994520702001000833058) (lf 6913040483) (lf 102265856147496) (lf 10994520702001000833058)))) (node (node (node (lf 10000343173) (lf 7449468971) (lf 1062977070778040516) (lf 116560447045686)) (node (lf 99516339658901) (lf 93696104730989123407855654) (lf 1657384043480219696) (lf 99516339658901)) (node (lf 6375612447) (lf 125908377247941) (lf 3375385) (lf 6375612447)) (node (lf 125905692565637) (lf 5973401625) (lf 3359083) (lf 125905692565637))) (node (node (lf 83572548509828) (lf 3288703017) (lf 9076870067985174806694) (lf 83572548509828)) (node (lf 100615985504407) (lf 7010609527555859234970) (lf 1728691) (lf 100615985504407)) (node (lf 2214830105) (lf 7315497029) (lf 3178801) (lf 2214830105)) (node (lf 100617059377319) (lf 6241869853) (lf 3441021) (lf 100617059377319))) (node (node (lf 5435957261) (lf 3959873587) (lf 1941613) (lf 5435957261)) (node (lf 119307280490633) (lf 12685107357) (lf 16846250171) (lf 119307280490633)) (node (lf 8338730055520019054755) (lf 14430150867) (lf 3350935) (lf 8338730055520019054755)) (node (lf 128104447385737) (lf 14967062686) (lf 125354526933016) (lf 128104447385737))) (node (node (lf 29138736029715) (lf 33538661720085) (lf 130307497500845) (lf 29138736029715)) (node (lf 120409073885339) (lf 12819325103) (lf 3293443) (lf 120409073885339)) (node (lf 55528357404677) (lf 972894631594852500) (lf 3424599) (lf 55528357404677)) (node (lf 129205167038635) (lf 6913024035) (lf 125355600674856) (lf 129205167038635)))) (node (node (node (lf 13221601413) (lf 11879702695) (lf 1062977070777794724) (lf 1523770)) (node (lf 117110136316053) (lf 100617327796375) (lf 811091) (lf 117110136316053)) (node (lf 6375858207) (lf 1630279) (lf 3195163) (lf 6375858207)) (node (lf 30239321546787) (lf 14564368537) (lf 3441009) (lf 30239321546787))) (node (node (lf 24740957888517) (lf 97318524526761) (lf 7047274537) (lf 24740957888517)) (node (lf 118209782210711) (lf 9224218816401005428890) (lf 974935) (lf 118209782210711)) (node (lf 10805829789) (lf 14832738501) (lf 3424565) (lf 10805829789)) (node (lf 127005875364007) (lf 761933) (lf 3359103) (lf 127005875364007))) (node (node (lf 5436219409) (lf 12282405043) (lf 59930565189677) (lf 5436219409)) (node (lf 972861642219094152) (lf 12685058221) (lf 25502122044) (lf 972861642219094152)) (node (lf 55528088969251) (lf 14430134419) (lf 3211591) (lf 55528088969251)) (node (lf 1044928033423917192) (lf 6376071249) (lf 100066027552796) (lf 1044928033423917192))) (node (node (lf 29139004497941) (lf 11363464594523139899412) (lf 909415) (lf 29139004497941)) (node (lf 85837127663781805736280084) (lf 105015911309487) (lf 3449251) (lf 85837127663781805736280084)) (node (lf 125905424130211) (lf 103367511432038939215151174) (lf 3440993) (lf 125905424130211)) (node (lf 26941055131685) (lf 15772475619) (lf 1409068) (lf 26941055131685))))) (node (node (node (node (lf 10872832132) (lf 8707655931444491223180) (lf 13134568226422340206660) (lf 1474612)) (node (lf 86321931657363) (lf 846776247694688404) (lf 7449976913) (lf 86321931657363)) (node (lf 6936696433977169445004) (lf 1548449) (lf 3178765) (lf 6936696433977169445004)) (node (lf 95119098552453) (lf 8191327264458147414166) (lf 3424613) (lf 95119098552453))) (node (node (lf 22541666164741) (lf 16040452267) (lf 108203214782563847118569510) (lf 1884262)) (node (lf 7822122132367603810436) (lf 1107989974220062870) (lf 2023651) (lf 7822122132367603810436)) (node (lf 14966579355) (lf 181426532859980) (lf 3408169) (lf 14966579355)) (node (lf 56628540137507) (lf 14832853203) (lf 3252619) (lf 56628540137507))) (node (node (lf 918828891648401540) (lf 11879686289) (lf 15638241449) (lf 918828891648401540)) (node (lf 18143619768341) (lf 4094124077) (lf 2023639) (lf 18143619768341)) (node (lf 2617548835) (lf 663629) (lf 3408183) (lf 2617548835)) (node (lf 89464347826477860678582308) (lf 121510330736797) (lf 3506559) (lf 89464347826477860678582308))) (node (node (lf 1543675923) (lf 12282388643) (lf 893005) (lf 1543675923)) (node (lf 32437539397651) (lf 4228341815) (lf 210014640652350) (lf 32437539397651)) (node (lf 24741763391493) (lf 12544200349672429731908) (lf 3260747) (lf 24741763391493)) (node (lf 32438613270563) (lf 1585318752055656480) (lf 94569274638376) (lf 32438613270563)))) (node (node (node (lf 4630683653) (lf 3288719399) (lf 128108474425541) (lf 126455917625396)) (node (lf 117108525670547) (lf 34638441930775) (lf 1657385143260479568) (lf 117108525670547)) (node (lf 8117414157133615890572) (lf 55531042021381) (lf 3260687) (lf 8117414157133615890572)) (node (lf 125905424130181) (lf 1777753) (lf 3408231) (lf 125905424130181))) (node (node (lf 92918464454789) (lf 8781505959783715651750) (lf 8781695141208057757862) (lf 126459138850916)) (node (lf 30238650343447) (lf 31339638497305) (lf 2056371) (lf 30238650343447)) (node (lf 1318945) (lf 15705260236) (lf 3309867) (lf 1318945)) (node (lf 96218610196643) (lf 1810525) (lf 3375485) (lf 96218610196643))) (node (node (lf 1433759) (lf 3959857203) (lf 16040960235) (lf 1433759)) (node (lf 84628054252200188107194376) (lf 4094009373) (lf 2023641) (lf 84628054252200188107194376)) (node (lf 15235063971) (lf 5839167571) (lf 3440955) (lf 15235063971)) (node (lf 92919941079177) (lf 778331) (lf 1245208) (lf 92919941079177))) (node (node (lf 14161207443) (lf 1482805) (lf 59930162339885) (lf 14161207443)) (node (lf 10404369013426501148690) (lf 4228309023) (lf 3227907) (lf 10404369013426501148690)) (node (lf 55528088969221) (lf 121510599237781) (lf 3424597) (lf 55528088969221)) (node (lf 10994736874783114616866) (lf 7181475939) (lf 1376296) (lf 10994736874783114616866)))) (node (node (node (lf 11074084997) (lf 4228243495) (lf 1062977070778040484) (lf 117659958689846)) (node (lf 117108525703317) (lf 93696104730989123407855638) (lf 974947) (lf 117108525703317)) (node (lf 6375596059) (lf 125908377182341) (lf 3424537) (lf 6375596059)) (node (lf 125906229436549) (lf 5973385241) (lf 3285391) (lf 125906229436549))) (node (node (lf 92368641532036) (lf 3288702993) (lf 1908841) (lf 92368641532036)) (node (lf 118208171548823) (lf 9224227824150620029098) (lf 1126035161941164210) (lf 118208171548823)) (node (lf 2214830097) (lf 5167947789) (lf 3211569) (lf 2214830097)) (node (lf 127005875314855) (lf 6241820749) (lf 3473789) (lf 127005875314855))) (node (node (lf 3288473609) (lf 3691405347) (lf 7315742821) (lf 3288473609)) (node (lf 119307817394313) (lf 103916399665325) (lf 16846119099) (lf 119307817394313)) (node (lf 1351717) (lf 14698586323) (lf 3547567) (lf 1351717)) (node (lf 792726454291169416) (lf 6376104025) (lf 126454038577176) (lf 792726454291169416))) (node (node (lf 46730922074131) (lf 11363464596172608782372) (lf 1957999) (lf 46730922074131)) (node (lf 981871590655615122) (lf 12819325087) (lf 3326211) (lf 981871590655615122)) (node (lf 55528894275589) (lf 990909030104334484) (lf 3359067) (lf 55528894275589)) (node (lf 1053937981860438178) (lf 15504023779) (lf 126455112319016) (lf 1053937981860438178)))) (node (node (node (lf 11074183301) (lf 12819243183) (lf 1892455) (lf 125356808634426)) (node (lf 99516339626117) (lf 855784546461073558) (lf 811059) (lf 99516339626117)) (node (lf 10805829783) (lf 21878194247) (lf 3522845) (lf 10805829783)) (node (lf 56627600613411) (lf 119311374647448) (lf 3457393) (lf 56627600613411))) (node (node (lf 9887797112474236461060) (lf 11879702701) (lf 7047258153) (lf 9887797112474236461060)) (node (lf 819742003801809042) (lf 9224227823600260169882) (lf 974903) (lf 819742003801809042)) (node (lf 10805829785) (lf 15906480325) (lf 3473717) (lf 10805829785)) (node (lf 819750800968704162) (lf 761885) (lf 3383707) (lf 819750800968704162))) (node (node (lf 9731940489) (lf 12550840499) (lf 7315742765) (lf 9731940489)) (node (lf 972865490711134344) (lf 12685058205) (lf 208914457788476) (lf 972865490711134344)) (node (lf 29140078338083) (lf 14698569875) (lf 3227975) (lf 29140078338083)) (node (lf 1044931881915957384) (lf 6376005665) (lf 102265050841116) (lf 1044931881915957384))) (node (node (lf 46731190542357) (lf 11363464596172608667668) (lf 7449927727) (lf 46731190542357)) (node (lf 85837127663781805736230924) (lf 1564861) (lf 3490053) (lf 85837127663781805736230924)) (node (lf 99517413499043) (lf 103367511432038939215151126) (lf 3490145) (lf 99517413499043)) (node (lf 90673421238059478307602444) (lf 15504007331) (lf 117659287601196) (lf 90673421238059478307602444))))))
set_option maxRecDepth 524288 in
private def p2444212 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13b4292471986a20ec41e783a2822b044c08a84e88df7125424883470df51c5e17487158902139a389c457081a0c34295471188ee10b2387c19105111c3623e84bb09c9115e22b83ef08111c2e05580cc8e13194c24847038e060e22383c16908111c162c284088b6716cc2484703817a0f541c2470187ee110420b46ff84ba0a0237ec42b086208ac24246fb88f614aa344c4bd0d111be625d847d09cd1bde1e783d30cc51bd60148139019d1bce01381c880d30d4c05680688de30d4c1b446e9897e068424082950ca2139a297c08304f1112e130817f050107be1a386628003112c000852f03dd19de2de84e68b7f06842df463d83c613c22dfc19d015d16b611a84948a531254294859c8b5711041fb85a98832105c19f83188b4f12fc14a45a1824601b406144a585b60104101423f85e60b4c2cf8309047e1ae405a84a48b3f090c18444a584ca0a7c15184a509960adc0f981c08b2b07cc374832e8a1f09b4287832e8b230fe425b455584da15522c0c25104a613ba2bcc579068a08241a083768af30d0c19f8376848f0b4c11f82470ac515de25586768ac70bdc02880f10569157e13582bc8ab712b41ba4557896a0dda253c24d052910be21784a70865155613580068727130c1c944f78aaa13da000c579000114ce2d3855e8a5716b42b144ed8b5a13b2291c5ad0ab501262d580488a3716ac28d41498aae0522289c5570a5514362ab8532802316a400844f58b0213d2284c5a10b3d13fe2d08590889b16fc22643a38b7e0e8a034c5bf00d111362ca844c874715dc1d141498a460522034c51300d10126284804889f71434024401189f6004227ac4ff0021000627a800089ef13dc0004551858a18f21c9c3930aa106a626081a88d23095434846478446191a377c47d07da108a2a8c34f01620dfa15dc4e7092208cc2728491023a08e415d82f089db13b4000454d8566155c2a841218b7e1532031c06302411bb605d82a2894716fc25146eb83e60ada374c4d5056d1b9e26680bd05451b0e3618278868b0d0c1a282088a430994287c4d503ea0ada257c2cd0586177a09dc049027614242d585208717069423e8426870f0e1c254838a8577143c02442b5857612bc15a46a9849a1aa2372c34f06d119f615182a1016a19f2371c0b901b519be0da82a0874f0e9c1d2838485f70bec17c805082cb05cc0b285f48a7b092433743ad8a7a0eb426e46e182f207cc10146df83e60552275c5ab09d6000236ec38907160d6c1ea4569877e1372193c569064d1b6e12682988db30a7c0e782848daf1b3434984dc8d4b135435246d585861372369c285096a0dd2368c49f09be1b3e0ed84088d9b0ee41b446cb849a199a057c0af015a13c2364c16d0d8f093413d46438586190a362c27b0d8712841b446c189be1a4c1b446bf89b6195424a46bd8362198235dc0b109860a5a35cc247047e014229ac23b0a6a01222c4c4d903b7076c2c446b785ba0a0228cc46109b5145e2d485168a07140c28c450b8a16012235ac3ed08411ace0db82a08a5316a429446b1831a0a02357c0bb054915962b283268d5701b435546ad8886105a068c0d103ad159e0d882a082cf059c0e644f3864e13cc2b346ab824603e227ec53d09fa16d426f417d87ee110c0be46a98982069414a468585ce12fc34284da8d4f0adc15a84d7024603da2b9c5bf0ae51a9613282f30571199e16582768b2f0b44333450f8a1e165c2a941dd888e063c0ee46a3816a01420bec17d082d1a8622884b68d3f0fb4204469d8692125234dc24f058609f434cc57109b50eb62d485b4844f113c242822d044e0ada093c127075a0f5234bc34f06fd1a5624d84e8844308ac11081de8d2716d42b7c5a90add1a4625f82e7052d1a3e23e848e8d1b0fec20b45638ac60c9a345c1f305790bde17a82f68d130f442744687847a0142342c4e90d0716f42d7468187720fa233fc2f3054519f60da80508cf71324269467987ee1052143c17f050d19de25282b88a6307fc29884da83b716842db41af82f208f40d781da85ef0bdc0284673836a19cc17c867589560a9a090c21f02420142339c2f9053d19c612081b503bd147e281851e8a6316dc2d085308cdf090402845b38b3616162d9858482f705ec140466d84c20a02335c35706e514762d6851c8cd3098c04482828a5b16b4296466784be0a022c3c5a90b0d19960c6828888f311fc23c866380920c9c28585ad0ac5198615082a50252030232fc30b06e91976258836d083115fe2c0857e8827134420983748cb70e74269465987ce16c62d885b30af5195e1aa83888cab19042cd46538b7a1662048c26301220a0a2a5c5030a9516f62df85bc8ca3170c2a4c5a90a91193e2e185758b5215d2326c357096d150e28185428b4b0d541c2408b81160d641b944a38b4a128a288c56109f3012427c85108c9701040284649877e0f9a323c151038519160b682768c670e6c31145718c6616d2280c5010ae1190e12782788c8316cc2d8435f86be12da31fc5830b1b16fc2c645458b7e151231ec0ff01fa00f407380e509e3000402484ed0b5a142a277c00109e213ba31dc4090a7e18e62d085888c6f093413c456d8b6615b231ac001064e13bc2d385648c6713f429e453b8b6614ea29ac5090b5614d2318c1850501062e0bd818b000d06a60d4847f0845) (ReplayFast.packedGroup 6 0x1c0c7841909660a840da8051049200bc0f0427188fa0ee421c84610f3a1ed42be820f028e05dc13881ab06a61c6a194c4c90d4a0d541cc8447088a0c942ae870306520e9420ec7830ea20dc21bdc4c9018a0dec1ca83d106460d74106841d0e8e11dc23e8627036e10ca20ec4c90b82171c320857f09b6192416185e10247048c30e420d88aa118423486250bfa111c12181890ece078420b841d036a006401a83f900be083410382d303f11ef6230861908aa11a438081890bf5180e3d88603055a17a23d8c2ab055e17aa3c3c5f50c1a0aa430c46a5898e1e1a1aec0050d4902ee1ae80bb071910b6264842d09a51ebe30982ab0c0d1cde26f85b50ade161c39b47ad859605cc13e475b86ea0dcc19e831a8d7b076400b81de8d4b099c35e456784ce159a152c1b7054919563d786d683ef093c0fb40c188d2136a036c06d018107de04183b90f59048e13282f305aa0a8c15081b503621ec4121824900a2158c09186a503ed15f623083b90922195426c4273887211f43ad4271877209c413986c0890f0e441dc83d10b6a15f42e184d907ca121c3a347b988721ee20bdc26102f51eee17386888f7311843a642d985b20a0a3dbc07f07861b5a3dac4610b121e8a3d9c4610e921e8a3d8c2d500b20c223d7c4a10f5b0eb413e47ab861208bc02c47a98c8213623d3c2e70df11e9623e87468f47118424547a1897e1c84285879f87a613a2245c3ed08721022244c3d10f3e1d1c24584890b611e7e2e085c70c8215fc26c848d07c91e76230879c8ddf12ec377479d89b21e6e25d847d0b5e16343ccc3ed0872108a3cbc1ef09161132060c12301811abe1eb83e10ca50f762db85090b5e16f421c847d0d1e0f7427246a1806e037a116c0970f05005606d801501bd08860db8445044208b415084b30d4119d6042807d0ba108b62228675036e08b41fe86a1864610c233ac1b7064610ca32cc3bf0cb101be13482a1045a0a9403783fd0d421212110c1b7044209a43574221888a134c21681b70cea077c11081b707fa10c41c1830104490ff61fe8484885b06dc2228433085a0e0c25982a48ceb111426981b70cea0e0c152822504ce001c01782fa8ceb06dc2228433086212cc1ff82a50542001c094822d005e014214fc4c5088a134a112c675053d0556112822902a919b60c1866c8f2b0b14159479382da094c03a827a8e530fbc394479188fa108a153c24904820bec02880b5054d1cae265872a89d713ac2ac83108f1f02d406f478d81c2047c06e478b84220fa41f3805d023a13ea0b1c16309dd1e260b6840c80b3050c09e805080af015c02c84948f0f0e642694785828e09da3c1c35507320dca3c0c45f09b51b0e1dc83970d850686263839909a6111419286dc833b06840ce84f0817f04ac05f477f872e0ee41f346dd86aa0e64263855d0cae1b740958373074a0f52384c70909cd095e12b82988efb16f437c477b888e134a3bcc141012e036a3bbc3b309b90ce626e84db06720ecc2b24775898a1104269477388ee1d1a34fc46102da1a7a361c08309ba16ec2da85430ade1b0a3b8c3b906d5071e21f816d038d07b60f6844c8edf0db43a784b68edb10f423f84928ed7116426d4769890211ec33146598cb213723b3c44703120762324c1350c9110ce2228432825b04b43b38429054a0a9c134826706060bec003802d01bd16c626c85b107c91ad621c84bb08fa1ad2377c4390ddd1d9e1cd84c90ecb0c9409646dd87120e14095806b017d15262a485c30d1104b61c383890dba12d409686e68ec31c04283c761082900fe0248507007d1d8e1aa837083df0d240f7437f81620e5435d84a106fd102e24e840a87030c741c0476180460c623afc465092119161268644814b0294003475d826a0332328c6510df11d6e38487468b4b0a14369826304c216923acc4b506e5169618b80068abb131c1cc85a4884b12641a78353084a13b42ae831e8eab088c3aa475782ee09ea375c26b0dd51d560a881f68cff099433f4753863e14cc2b24511884610840d18511063d1d46010831a8e570bec15082a3037a1a8a22ec45d0e551d3e1338269000d095e12b825909d9141618885230a09177e16f85de8ca71394329848e8e9b136c32a84908a2f145c2be474b8e7a11b43a4c6390b6e136a3a3c4bd07a213923a2c4db0caa123a3a1c46102da1d0626d857104ed14be161852f0e7f15c436a473d88da1c1a063c397018d1cee262843108561ce611581be8e6f101c24e83668d7f11a411a86be813f027c2f0472d872e0ee439684d88e6b09741424681872e0d2409c86808263039409880fc88f312542488349068e11e2063c3b9069e12f41e886cd06fe031c1f3473385ce095434486510d751cc61dc84d90b6a15bc2c3825d0dfe0a0c0ab807308121274366452f855e14ba397c3970d991cb62da856f06d51cae1f787068e5315941f884ee8e2b14ac39087150cc51ade0c986b68e4f0b9c273472586121b9c35c43c18782059e23384d882bb098c003415987e20572013c15909de009c0b3415982b206740e345bf852a16fc14b41cd804e05bc0e64723839a051c0e54713835a072a231c4570e26118c295452f849e14ba390c2ef05da142a0aec15d081104de09b83e88df7125437d83490a151c7e046809f813e001a1d8c3b107cd1c7612e82828e37)) (q (ReplayFast.packedGroup 6 0xa5e03980830c5a1e0c3144295888a131432d4137869204da146c1410b3d096603a808109ed091e1cd84c70ef50916150834d044908be0a08308815b194405641af813a0e7432d85a50826060c0cb817f86b2001a0aac47d087a08d40a7c4690e99046634984d8820309542d340ad85521aa2054c259015a0a62031c6a5064500d60548034809b04640664035806a018c1958483009901962d9848a809b0bcc080403580c60cac01a82db00061a2c0f9814f009a091c370820904060d1422a815702fe120c08082e505ee050c087807300ca055430c406580ca06bc30687870c5e093413d877d0a7106be0d7860f08fa122c26086770b0506be15486610a7215143548626820307cc16d814f048e080c0a587aa80cb192c2fa85f10bee17ac2f484bb07da11f4245824d0b06162c2c3858d0b7a128c2a185b50846139c26c828d06c61b1a031c2db03e6053c38d82db029e07cc001868b065e0e9407881010b2a0b9402680630bea091c05482030bee055c032406384d6018c0bf82db0501018e0a781f300c60b6c0ab82470405018e001868b065e115416d814f03e60e9407881010b2a0b9401a804d048e02a417982f700c61e1c0aa82a90c12183c0d283b90f39055630d80658f461df42c1406380c6183430c862f0ca21aa2031c14300a6018c245862680c7160c2de80630df2183a031c58b0a86160c3be861b00ca018a0a8c62f02da183a08dc43f02de0c3c0dc4065849a0aa421f8073021e0ebc10181570412115426c81550b6a151c2e08587037201940078497035e0a5c03384e902360672054c151006a000c00281f305b6053c123820302fe1a2c117810f015208fc082820908aa013403985ef0c4a181c3108613077219842b884d8845f0d141e4415185b6000c34581f3048e04140a7820302fe013401a81510282016417a822f0b2a11dc198820302ae082422a82450be217a42e5802f044d091610181570412115412285d50ba210fc1dc857d09b216bc2da85bd0b0e115c0328657092e1392122c607055e1884113c08307720e5c26c85bb0b6a150c2b786c4843f12f4305420b875e16220d9c4c906f506be24f84970529055629d86410cc2136403983af021d053e001868b05b601140d78594820b06cc36f41018dc2091434340658412080c22a81570811018e317860f0cc2186a026c1810072082a01ac4a904d607cc001868b05b600d404b839d020a12c425682b7057a06bc02680630412080c01c814b073a089c22484d280c70494031821f00a20184070404d835e07cc16d82470dc100d616d80030d1600d42ca86eb03e60ad425680f10d7215e40808308806b07cc1238034807311cc38a4035835e12a413581f300061a2c16d803502aa00e410482030822052c0a7844906960cbc17b833b009a01640324227896e089c181434b89aa113c25b8303886a0d5419141af80820bda0aac1f300061a2c16d826b02f21b842528045065e10041d28155069500d60f980030d160b6c18181790dc212940228035065e06bc1d2834b824a0142181c003007207cc16d830305ee0104032820906760d2a254c4a9099e041238ac475065d192e325843f087a18ba325c5f5087217da082c1f300061a2c16d826b0e2a04140c083fb02aa1d4418a832f08e60e9410581250c951d461fd818106e2106c1e38473065d04160f980030d160b6c3ad875106e20f1c08283a5065d1d460f982db00060c6c19f83410e37091c104471583e6000c34582db0b2a0ad41e3804501e20dc419f86b90411158e21f8624837311842064151829605440dc84a50ac51c461cd83228b4f0b9c2d346e784be0a0a345c2db01ea135c2aa868a80ef01dc3784657847208cc37b41ad89da14940d645b388fa16ca297c3b90a5d14c623681690a6115b6274821b09c9157e2b686c4874b13542af42bf82fe001a0a9c1f10405049e26b80f5057101ae13284cd06aa195c2ae86e7024e135c32683a5057e054c035415b82d6056c27746df84d60ffc0bc86de8e07066c388441589621052322c03301b116fe25f871487bb12ec1ee4329898a0ca2216c44508590df6154864480d301dc0344321877213742d785bd0e8e0e442b9834f097a0f441be85b90afe1a2410d869702320f9c1f2805b09f614cc23e8320884b12742124027855a009a261c2ad0b7d0dfe261837e80d712c4035469f887a1a7a373c4cd0e05158e16a85628b2b09ac2ca46c9855e1e4a164c2c90ad119c6119876c8cc30aa4364406984b201a20e0c1510381087609780da83bb00c40ee81e1043a070a32fc78d0185159e039865e891b07d415e443381620e543ae438d891a1e5a1bdc2f304ca0a821a6c4cd00d909c61e883cf0ea5090633881b5048209c400b81d880df10c421784b300de1982194c3f708561bf4195844f0ec10bf61fb839f064610ac37e8451089e105418b876e84e3013401a867084930c2c22a872c84430bec3738050817b09940da82fd054101ae1b88373004201ac003402f805e02f2106c2a1096a0e1205ec5ef055e181a017c7af005e181a05dc17308ca122a017c4c9044203141bd8623065218840418397038a132414583250c4e09c43128447005e11a410685fd0362090c3b3402f88fa12ec1dc83970e5a136418585af0b6a16f42b784e50df20da41e682e5069a02ec1c68567017a) (q (ReplayFast.packedGroup 6 0x6de0db86268883110431344c5898a189a222c4450c4d143e20f86468387107c0e14435886a189a217c42f0c4d10c62188626885710ac31343f787ee189a192c41f0649141e040875682bf0b2c0af40c185960302251c3490472125223fc5b909b1088e0d9867f05e6099411f82d3044602cc0a086a6884713ec211866288df00c4003442382c6115a13bc24f058609da19cc2cd08450c6e18d810a82e30b54179822e82bf0ce40af808102e1109e1d984d8860711a42d642bf858e0302034c0e700d104ce144828109660c0a052c13301fd024604882bf08960294144433784be1ac2175c669000d094e03a8252828f0fdc356410180b2093c2514067877e0baa00ac2b305620394073863c801b00543504001842a0034173869102020ac42738067028e00020ffc46f03fe0cdc206412d8e82127c09641a388fe068c21344f78472072a277c3c309b216e403f850106d510ce03e8432850f098414344e1826a13da119c2390466198a175c469059e1382174c035008a010402182f7000e1554093850e822f0bac159811709d107d60fa871a842b0ba4158821509cd1356264865a8953127c17a431d87321d8a106c58d0b7a1bbc35a86f90e1a066c18e82e5079a083219cc7810671037632f80dc829b052c0a682a0882b0db420a43f988e60fe2249c2690dd909e636a85710c85057e2c0827900ea057a0b1c17702c50ede1db849288a70974318436986a20da207ec3bb01f90136089804c840f113c229820684b7096c0f382b0891b135424644718a0e105a13fc0350bf505c60b8827e82bf13bc2c0815f0ccd0dfe1e8837e884715a403e84a886ff152435d842306fd117e238845f064d01b6132806d0545125e21e85ee838312fc24b406d80da0702265c19b0ddd103e011800687230dc420784b686370f1c1e2831a854b132c1524303860616a2032c23500c9077e26581de83bb063c0ee434587220d120c9c25f03251046266841080cb10ec03244f7859a1962221c2ed0dd107de16181f685fb132c17e431b85b60c6a07cc44301f1129e0a2864486970164253401d86820072129c25304f1070613282a106960ad426a81c10ea912e63918712895315c413f431b8636135419744a58066038224dc47d0f7101960b4846500c90e8626586b281df0e841a980ee857f064415f44978a8a16f4080870309cd060e0c1868c83270b5c0c982808847193c34a4217842e108a249c30d06d5122e1db834707d1120e22281b703b10fe61fc8416881714ec2af4367879e13a20eec003088e077211ec5870ade102c1b34153847a054a224c461087e13640ed878881ef0adc07b82bc86bf1da4273412580f61bc207bc12501ed026604c870e84db09b41af431b84da03cc246832e83df07bc24942d9812a097c16c401d803a0c6a209c4c50882104a214c4310856052c39c441387ee1cec2188003029616aa1d8c1970306001a1d6c75b00460dd20e0c1f103810e962de870c86c70f3c1d841ab89da14940d5434b84ca0adc1508223844607021a2c3bb010a1b9219dc017009600da194c44106510c560438093000d087e02c821e8607008420c42fd836e0a9a0efc1b7054e077a096c6cf09b501ae0a2813f00a1016602c84b900d60c5419d8345075901ae02c806b06060d2a035c36305fa12e42698437088a104c1d2812d00d60e92096c0b902590e9602c85d5074a172a209c05905fa0d8c161861d0972134c22284370b9e1044035c4bf00d508b600c875a80d7186411685eb08c216240354411817219fa1b1c36305fa12e4269829f086e12f42f9862b074b01ac230874886c701641b183a505860b2c30e82650e56051411f84bd0bfd0bf602c877505fa0c0e1cd85ce85fb1dd422084b9074a0d8c17e83028247164409144018c420e4431143c9805a03821d6c4bb097e186a116c3af07720efc30a822d0bb90e9625f84bd0c2d0dee222832486c712f42e94345873602e43b2433b897612f431643158976175a181c71106510bf63ba839d05f90a5e0db86bd0e9d048e18a832e80d7125c03541198772046207cc3f70312106205fc0bf070901be083810f075203e2035c16d08c2102202cc4bf00b20a5c25e861707321854041806b0bd612ec30d84990605016614b838f00d612f425d80590bee18b41cc8629010612ec24c84b907721b5c16682c30246179202cc06f00b206dc0418297071e12641dc86d7058606cc30e406f80b20a5c06281b7088a12e4037862080b30a5c1c7806b097a12642f983990be2020c1dc86d705820b3416182cb0bb217b42f3826503660bcc0de80590e4901be1cc806300dd0c0e1dc872f0ade16d43de84d88233046439742978976189c035820b0972134a137c6270d4a082e22285ee82a30eb413b406b868a0abc0e284bd097609bc24b806b02a218bc325833b08c20a5c105840880d70d2c1578303068a12fc309849b0d4a01ac312861d069b0b0c3a1434b897a188a035c39903660bcc214806a868b0c0c25d80c509720d1431382fd88821dd435282fc868b12ec25f84bd0606186c30b84410d490c0e25d86270c420c0c22084bf09720ca419186130a5e1dd430e83830cfd0cee24b849b02da10fc230863b04f50c0e04182af09360c0c13d816d0c490c0e04184990a8214043974299892e0a6217ac43f08110a66232843f0e0d) (ReplayFast.packedGroup 6 0x84c24741a3887a11f41a4834707a20f4c28883f30dee09c40d1403f881e155c1bb84ad007d07be22c823303dd0b4e30e83b50dcd0a9e09a83d1072a19620a8c24d02a10a9623485b30ccd06060c085fc852f15c427e42778e7e09da142c0b10c4509ce1e8847d072615d42e1874683270ee4310414f832617f411a82cf029d06260c485fc829711840a5426986f61a920b3c3bd02cd099e2b6805b0a15067e1fa819f0f21096e1dc87a884af0db426884c507ee0c5c250842b0e9e11442c8425387ee1352128c44f0855073e2628441039d03e6223824301f206240f080190af9076622a846903b217f20cec3b909b105be25f82ef0e42067412b40e785a617f2057c29101ce05bc057413f83760a82006c04b027e04ac006402788fa10f40d284c108d208d42d2849105da0bbc2cc85a30a8a144c0548026848b0f3c27242178436085a11bc2370d39017623e831f0ac20914347849100ba13e417786f8848b116c235827109c908961ec848e840f0d641aa80c28003000413b41df8922075c247411f823e01420ebc05d0a6907561d084cb054105e623081788357094c0d582510f09074e1e783630ada016c08a813a83a310f41c541cf87ee10ac2bc8429089e14ba0d8c1a50d3e18fc377418b8dea145c34041798d9210fc2c282f5081a0564275849f0a0d052e2448272829306940ff403d8882157a00ac2c70a3216bc2dd85b50a1a161c00a403b807a00ec12a825a82031e6c28c40df85820b0c18482f30c3903461ca84e0816b09142bb4089840e1212043c0eb01ca198a02ac25d054900ce04481570316132402a86070066021c310865b050a074431281b30f660b0c30e40338112075401980d30cf5021e04380b9073619cc2c5408780aa181c0448623010e18940c485fd01270b2c19040878c460d3c02a86070112062c1f680b5010e001c0a58179036617f42b4861c810f062c1f6834f00aa181c26480b30cfe024c30e8087020217842b58344816b02240c380550c0e17f4165818b0112055c3d9405580aa0222049c67300d60362019c089039e00cc17d8224811302d406f819b036206d40a4809300d602240e983d103161c342e284c90ef613fc06841d383160c54264877b0bc618ac1df879c811302e42ca8088829301ac25286a301b5037e2c481d700660bec04984c90cf902d605a82fb060200cc0a440b581be02d4069853d029313440f040df8126132415140d18dde1892049c1df0126075c0f080d1053a134406f409b80421d3a049c53d027e077c05a80d900e61e3c25582a703a612cc0c5874f0136024c0108419097609741c784ab054e066c12182650316099c302860d0bf218242ed84390291099e25582a70336090c0c5847d04ce09a42e0839b0e8e18aa134c64104ca09742714267831611f43cc858f0b0a02ec2fe41df84d2099c237418b85fa120c17e81df0066075414b853a80ab01540c541df888a077a271c60d0c3e180423484fc894f129417b43e580b604ec1f343b585a2177a02dc05b07cd0e060cd8291070210ba10ec21d07cd016e02d83e4844311b411043a3836e06ca0b5c16b01021b1a0ecc243088e062410281d90a1e14ba175c2af02da118411342b785961b0a0b7c16f0de508860b9812c83ff016436d40e7805213da05fc4b504c602fa044c4cd05f619bc1104055811202cc253403f85ee0ada00ac5bd02420b1c2328169046a10fc35f874b0a620a6422e815903fe10343a6849f093a015438b800b022e1da401f801501ce0ed427183a281cf039c075863481330b7404c82ea82a30b341df8150875b012c2d5422d813a0eb4070822d0da500ae282802a8623148c18845d5887e1cc220ec3550839000625f80008ba30b1412d447f88c211fa089c1130275169625d85a488670aac21941a3887a068a2e5c4bf0e4d051e0c481468b670b2c34c44d5885615e4227855e884b1674247441f88fa160c2c385bd0b3a0aea0e0c2e703810136026879e8637118421f816d025909f6368827c81a301ac0da80d10ce50a1622384d4839703cc18d4161813a0a120a4c3ed08da0b1c1e181cb0e6e1b0426f841f0b1e0c3c2dd842503ce05840a441cb8c820b3c1e184de804f009c0e5802909f512960a284a48b5b051429d44a784ba19cc253806b05f61b6406c43298a921c4419445ab816a003227ec2c309b509f627e827c8b4f19a404e839d05060a2425a8261081e0dd2209c5490e22104a2d2c43d08d208d423e870887ff13141ff864d00090ec61ac83b10cb9096e12d80148b2b00cc06f458b80d6037a15cc2f705711626180853d016a08922b4c1010b0602ea07bc2cd0ad1001600281f3006a03da270c3d109c1005616280148b030fdc220841884ff184413f85dc822b0f4c08a83e6894313442bc407d80fa0b3431b40bf817e0e2220fc4a10d81088e20f8222828f051c313406d883e01b20e0c1c10c4d0a96152862687430e8431344838906189a0eec41f03b910a6214862686530ca431344138826189a17ec2fd0c4d0a5e14b862681f303e431341df83be189a105c20b0c4d0a5614a8626853f0a7c3134105820a189a1fec3fd0c4d10b621686268afb16ac31345798dfa189a2afc6790c4d15263ba86268a831cec313453b8e56189a297c7010c4d05f60be8626837b06f431341bb8376189a1ffc3ff0c4d)))) (q (q (ReplayFast.packedGroup 6 0x6600183b909760c9400c84c709a610dc23e8625048e17bc05980b70172184c01884dd0b5e16dc2c685bd074a142412283d30346123c338846703dd00c623e80a70c3a00c4303814f006b0b642f04031858202b416682cb05ca17841ac822e80330d8420084bb0772188c243834f07a21e942b785750d9a171c34b80730afe02ac10e400380060e74310400f823a077a001c0030c41003606f82cb06b1000e00684030062011c230814b098a196c21b80190c0e000c14585ef02da003c039809700d609f2001c0310806052c00c860708c2011c26c85bb0a86000c0a085e1059a004a001c0310806052c00c8607098a196c21b804708c213642da85870b76150c0018013014e0b34165861d0bc2025c3bc81cb0bde1e2418583750ab612d41aa82b8802717bc1be8612800700c4201814b0032181c262865b086e011c23084d90b6e14242da85870b5e16f4160830500260d54001803501b601cc13e4013858211842f7816d0f12159c13e40038582052c23084b106aa081c191804f009600d413e807301c200dc0018017002606fc21a847701121d1c11985f2806b100c0b2816d01ce17ac2f687bb0be500662d3809d00320c1c07080db00f212d4103833b02c1003601a800d0c4900662d383070459003626380310a9206bc19286070aba0f34006870d07aa17041d38641003203dc2f040358c4600c402380350081006604b801906f1011e1d781b100320efc2f04019812e05043bc80e106e619ac00c80370096018402f8207021205c435540418082136201ac03108d20084303808b008203dc26e85e1058200d2020c5af0b7a1e940378624806b11a422a809702821de40708047078e0f1401a8043065e041c0fa86aa806b011c1e28041006a072c00340418d56041c020803681170ebc1df85e1012e05043bc82e1008f042c087866b05d21aaa018c033052a12ec23e814b0062011c23480210c0e022c2d785bd0f4a13941e680c3012218ac30e80e703b1030e134855c8117137407b86d50582178430e828d012e129a023c4d9052a16bc2de87a50c46091c312403180660ebc1df81b10116178404b81410ef21e0c25280dd01861684018812902120bf41a08046829711f425d846107da10e40a584070b06161c2de85b50b3a139411284d8829710e41f6846108fa12ec18581b109b216bc2db85b907ba16342de85090afe052c08a842109ca1be4122848f08f20c7c1ef85330f1506c61d783bf06f2025c2f0419185c2178202bc13900ae033a0c2c24f0549021616683c3010a09f20a6c2190922083c108834a828b1154102413f8c8211b426c406f8a921104262806300de073a059c389070e0d6c00683d480df095c129402d898a0fdc2a484a104a214ba007c461098a100c269843700f2181c01685bb0b6a150c2c38409001e127c34d87ad0c3a08fc13285ac805b131427e861d04ca06cc33f853b037602cc0a280e1005a001a007c4c509a610dc230803308120fac007814101b603841d680b301720c8c2f7806f0536099414e861d086a029c23b874d046208d4170822e80df050429d8061005a017c0b8806f000e0bfc09f400f880601e4007860680f31314019802104ba1c7439a853b05fe0c1c0a683c90331003e26284d3086e118420483f10372003c2f08079010a0c2c31084eb073a0cc41ba837906ae0f2a035c2cd059612bc2ee81b3047e06140de806a830b07140d885dd0992088a0bcc2af02da05e2076c0ed0a3a142a0aec2cd0d85044e27c845e817f0b3c153405b87720f44190868907ce016c2b682cf0225029e16182c70133008430340918e8e172c30b402181221884010861305ba026412e83b506f60e5c31284610baa17ba010c02101330b741f980990b9d00860c280a70322097c30e802103b60e5c0ae80730772118405f872d0f5212641a8830d0af617041738681022a0d7a05fc461023100861458185014e076c31281910686057401081910b02031403984b30956106420d84d1064a115405f8119069e188a0edc0910c4106160488621030a098c1bd8624830b100c1cb815d011a098c1dc84610f5217842bd85c1068604d4340877f0916055c0c283d3079e17bc2df84d90ac6076c22b40a7818a057404880a705c60fcc38f415d85ba0a1c144819102ba0a0a12fc25f05ae0a02048c2dd01210d0e16e8280807300e420b433f867e0d0c1b842fd85fa17f207cc0f90bf9022604485fc812302442fe4099813217f21fac3ff0bf9001600285fc8397072c2fe4147828e17f21f9c44b0bf9041608285fc8447088c2fe41f583ea17f2174c2e90bf90a3614685fc850f0a1c2fe415382a617f21dac4530bf90e861fc85fc872712342fe4035806a17f201cc0390bf90e2e3b385fc86f71adc2fe436d8e4a17f21b1c59f0bf90d6635c85fc847f08fc2fe43158a4217f2020c0410bf9080610085fc848711cc2fe4043808617f20f9c1f30bf907ee12185fc833307ec0cc404783f6011a104c2090bf9011602285fc860311d42fe4205840a17f216bc2d70bf9061e0c385fc832306442fe4195832a17f20c2c1850bf90b8617085fc85b70b6c2fe42e385c617f216ec2dd0bf90bf6170828c84f30ee413c421b87fa10c20f8c1f10bf9086610c821b0695080e10185fc85731684061804b057104ee09d848a846708d43af4213892a) (q (ReplayFast.packedGroup 6 0x7c0dd8198804b1894008843f0c0e028c01780198006173a00bc625002210fc11a816908ca0064303801706c2000c08585af0b7616d42db85bd0a26161c28481b9060608dc04485cf068e120415687a1039a0c4200bc625002210fc00c8607046a05a40e284650c42064c00a819d08fe04fc30e85af0b6a14042cd85c105a21b9c2c38237011201cc39e811b02b2120424e87a10e5e118c27685cf0e3203a400b40198552028a008c0190bde004408585af0b1a16f401286250c26132412e81d505ca1a2437c862307320a7a012c0190022000c2f7828b0342000c2e78623006202fc0204011803217bc31284650c42064c0ce85af0b6a16e42b9858d0b7a15bc2bf80110c261324019825d0b9e075406382e505f2188c37c829f088a01540db842d0706086a008c62508ca06742dc857f0b6a15bc2d785bd003217bc25f8035053e0e3c08a80250b9e1a0403b80110c3a165c16886e702ae01cc11e86cd076e0da418787690b7e00ec24e844c807707940f484f080231894232819d0b7215fc34084bf0b5e16f409082c70d0a095400882e700f500961c780c500b618ca00cc6250c0e05cc16587b30006006430385ef0c26173c1d1802f030a187200cc62508ca181c0b982cb09b616ec2a1828b0095004603f83c30c4a0b3c28c85bb0a3e16bc09085b505ce01e400c803b02ea0c3c012801080f70f3c03d4035897e16dc28485b50b0e16bc2de858d0c4a119423e83ed08721e8c38681a90922123c1228034816b02d403440cb81ae0ad200dc4610b46166c2a187a9077a030a00bc0df01c6025414186e7051209840cc80170036036403780f307521aaa034c0eb021d012e2e7861305561b2a00cc46d04aa01fc1e1801909be15bc2d785bb0b720484034851f05620acc09881e703d6078c2a8804b0a1603ec18684ed06d605d406584f4823f158c2f7411d872e062a089c08f0142001a086c0db0219014e17282fb00a604ec1af408584d60212087c0e500a102f6215844f016d02d613281b5016a02f2086c0f104020ad206ec4c50882094401e40cf88c2136c26c8167084e13f421c80a307da123c1a483e107c6037428a85830f46101c004c2750012033a06ec43909220fb402c85450b1a05343cc823b034e14dc29681ed0a55003e23e85af0b6e16342de850903521c3400786f8810b02140f9800501ba0af2085c2bf00ce010602082d2817716f402c83d1072a02ec23b84e482130d5419f841c817715cc2a280b107a20dfc05d81fe820f0e9428a4103871204ac1ea40ff81aa0e4a07ac3f708821314218842b0a8208ac242844f030503ce08385e081e304342f040ed82161782075c13d0bc1010e02185e0814302842f040e582861782071c1410bc1038616a85e081bf0b7c2f0408f811e1782046c08d0bc1025604a85e0808b01142f040dd81ea178206dc0f10bc1035e08185e081ab03cc2f0404b858a012a018c2c700610066163801881a7045413340af851e02ba061c2eb02f1016e25e805a804f0ab4013403b858a00ea05dc293070101761de805c817309ac1fa40b7899e1282059c24f069901f6155807c810f0eec043404f8992013a016c441005902ae25d819e8073060401c40a589760742015c2af02d50026004802a81470b2c110409d89ae09b204bc2a9029100161358004812700cc120409185a20cda045c4cd092502262348490810f01fc09a80fe810b0b6c2f0407b842a03b4159407984aa00ec05285d080e3049c2f0406f821e1782035c2cf0041018614b864280bb0cd419985b08003093416180010c85013e15082a3037a047a025c2b10f2a078c0434047830e054a020c0a30bc100c623483d10d0900662a785b505620acc26f81e301d60394089401384221242001c019000600c4303805908c206742d785b50b6e16342de85870a12004c1f6843908fa02ec34f870d0df21a3c24883d3006f085c0eb401380321184001819d0b7215fc2da85870ade16bc2de83b90062181c02c83610026010401b84370416188c200811b02b20f44092811509da099a020c059018a0e3c319811507a20d142b683e480270e6c14f8019000600c43038013073600da009c39b08c206742dc857f0b6a161c2dd85430b5e16f41dc8059018a10dc105816d0892046c17a8085061a17840a08013014e187420886130cc201ec1b28040802709f400980730dc501060e98728806f1314269403583fa0f4c1c64031804211940ce85b70a1216d42c385af0b7a00c43198623098e134c21b80350416046c11a830308ba05641198299002a0d241a384810c3a1bdc20882d909d2184c2f082ef0e421bec27680e90e3100d631185bd0b1a12ec1f6820d0d6a1be410b805d0c2500c60108321058e0b3c01a861c8033000c1b0801900620084312832908fa18cc3a3846904b61702018c0310006181c00c839b043e0d84312832900820b2c01b4041864218ca01bc3b9071e031401b85c10b8e1714320857f09fe029c166819d078218742f08459028208fc30980ad05da0744177827107c900de23e87470c6500c630380190c4a000c1b083290bde00cc309824d06c200c4049863280630e6c019861303ba111c23e81fb03120e2c2d481e1096212cc1fd80d701aa034c00381c300e208a407183090582039c30e809105ce15342e4401980060d8400c83290c49) (ReplayFast.packedGroup 6 0x19402fc06308510026262804b00aa002202dc05f04050026004867b04ba016c031807d096d00260258063005a002403d407d89920154218842b037a1144242400181ba000203dc0f5000101e60488000805b00b40004077832a000203ac189000101ce1c5800080df03e40004065828e000201cc039000101860c08000807b00f4000405d86f6000202dc3b10001015e209800080ab0fdc000405182660002027c17d0001013629780008097110400040478b020002021c1230001010620a8000807f0e84000403b88e2000201bc391000100d62d48000806719b400040298cca000200ec2430001005e0c780008027065c0004005800a0c4a008c3010001003e18b8000801b111c0004009831a0002002c4030003004c00185cf000a189400880210c0e00240b68001055e0ce2004c0110042181c02c80010c4a002423e8439077e0b3407b849b020211842d785b70b72083c1ee85bd0a1215fc08a81de801300242f7400580260004312800d0c0e005c0078041005e0b3418d862500020b3407b80050671003e00b800d0c0e003c00082a90c4a05b40a8400f8c4a10e41f68001002203dc230800e80330f440838432802f003430380010c4a005c020802f003205b419c4019808200042f584450d4a034430b4017801a181c00080f70b76150c03e8018801b0044010400989920152000c6250012003421d84bb00020a2c00c80110042181c15784610d3e02cc20f400d801a002431280010516006400880210c0e0164157816d04ee118421f847f006a13643d4857f00ea02042da85270b3617042c382bb02b2120427681ad005207240648114801b0ef40048019002218940108607001a17242e0854301850036312846100120044010860702da016400b800d08f6115c272858707b21092006c0010c4a004401086070012006415780b30c3a0bcc132831b00b20ef41d9828b09e6154c00e84e90ada0bc408880330019007600086250012006415780b30c3a0bcc1328461002e00440c883d90366066c00e8231061200ce072804e803b14a40e340178ac6002631280010022004c010860700b2118400484d90b5e16dc2dc858d0b7a14242bf801707da10e423e83dd0df21a3c2488115006d005e312846109b216e42bf85b70a1216d42c385af0b7a132400c8011032200cc0238115003a00ec1a380170bde115c0fd8157090500ee00883e90426125409c8534803b00742f740178992011c312846109b216e42bf85af0b7a14ac02180d2801318940008461002200843038059003200fc21c847d0d5e11f4312843907da0ef40088021005e118430380590076005c38686530b9217041a483e30a0616143208409080e002428c403f8c4a00042308011002600843038059099200640628033008e00fc1f7847b002e13942e086410bde13f400d861c802f0044010802f0c4a1184264860707b20f6c2478745002e168c053804c807f006401f8000808f0e3c023403f87660ef42b2862500220084303803f00ea058c025403f80220084017862508c2181c030803e80870f44021404d8c3a140c385867e8097004c0198011004200bc31284610c0e04b4053803f8c3a0e8c2f74033899210dc08f8063012606dc026401d80220f3c1b383e705ca04bc1b1401b83220bcc05a83628003000430940058202126c2dd8177041e150c0d540018022006400d80210c0e000423e8625087211841f682ab00760044007851909b2033c2cc85a30b3616342de85030b0a1bbc37c870d0f460a441eb83db04ea0332000c0190022004c00d80210c0e0aac3128461000a187427e85af0b76151409085bd0a860002002c0110322001407580e505ee01440f882b501ae03542f78105007d001600c8011000a0284047804b006600742f98105000d0076008819107320c7400e8109000e03c40f980db06b20822019c2ab002206441bf82e500660c22025c4c506de011e10584d2800b18942308019055600440c88005075e13642d7820b0176010e1378622807f011c003401b8022026400d80128057064407580e506b20bdc02881f10196082200dc019055e00440c886250166187400d827f0226012c30b839507a200ac1d7800501d603941ac805105ee07c415a80d701aa00fc101402b8c4a10fc230816d055e00ec01a844909b201d4040805d0b6a13ac2c3815880371894230843f0036128c0b682af049a110c02b83b3077a016c330807300961894364802b00ae0ef4157824d00b2030c2a384c3050a05ba002c01101da01bc06a8043003a001c002837680b7189429c853f0b7a18e43d084570a55015e156824d0886189421f816d08c212fc01a84d90f5201d404085b50a8e149c2c384c302de05640574055836e11140498063009b10c41fe842e80970e641aa878306ea0ebc18584488083000c2e640298a4a142c0148239097100ee1b08012806b189423084d90b7616d42a18587095209ea019c191021a0d62002c4ad06ae0012018c75901361d8a012c3a7003f040c1c2401788c2123c3a2859b04ea1c12009c0110042000c303862100b2189423080110042173c0ce8397005e020c2d785bb0b6a16dc113872d023216f428185870a121014186835106a6013402b87690846004c273401580a207c415a4011804a005c008862500ca071430980150c3a165c0d982d10dce))) (q (ReplayFast.packedGroup 5 0x7e05386430eee1dac12c8326801b06442648607001a006c0fd807506ba024c30e803f03f2051427e4019899215741aa83990d4a007c01283ab006200da007c001001e0c9436e86070b9e188c01783d1074a14e42d7815e801f000419286dd0c26181c00780010b9e0064311400f80020c9436e800f0c2500260008191001a07ec03a800900e60c240f0850f00b60bda007c001032211f430385cf0c4600bc1bf80b10e661d1c172861d0b92152c04b85ef00120d8a003c61d000e0cba004c07500d2002406b815280171e9c000400981c2003a003c2f306290006262804b00120154269802d0096131400384d3071e00240008621000b008403382cf08d216bc2dd85b90b7a147c2bf85cf077604dc03f81350f6e13bc0438649091603f424c800b000a0f4c2ac851b00921c5c0774007898a012c004805509a600b402584c509a60e3c3038001001219d401a83bb01ee001c2da81570ade011c1858770800f0b3432a40018002001c00bc0df0dfe00cc00b4007898a012c004805509a6001c016c711085602dc195844f0075001e3038007007200d2003c0010c0e00d40258009098a134c1cf8191007a1874127838f00b20ee4016815700c201dc16186d503ee16bc2dc8007024216f42bf87170116045c0e98052807b012c26284d300aa0bcc18a867f070602da016c04b07721314269838f008e0134185845509b216d42b787710106173a000c0010096002406f803300a2005e00a80138026001a00ac263011a0a0a000c015098a012c004805509a6015c38880b7005a0cac00080170631005600a80350c0e00e62e78023805e0ada00ac0350b9e002403786030c0e020c13c861d002a01dc0238249009900560c8804b004600540088045000e00f401580d5067a03c201ac0090c41008e2aa84c500aa008c07f80888047012c02a802309ae00e40034023810a001a00ec26505e603840384015801201540308034801f039407582f700290026001801d0012008c00786070096131402a804108d20b2c26d85af0d4a018c2de85d30ee610aa020c04d00961314011805500f6017a011c4c50096015403184d3005a10ac05b807d065a113c000804100461d3c021400f801e0076262804b00aa018c05e84d2801f003c262804b00aa013402f804d007a008c0ab804b098a00243038055009e018c269802f02fe10ac05b832d08a2010c12582a4801f0194008801d0102003c26b832e8103002403286070c3a01ec3d884550102184a007c00f098a015407380b9000e022604e832e801f003c03b804681031314025805509fa07042d7407b809601d4031802c80cb012c2628055009a) (q (ReplayFast.packedGroup 3 0x4c1444009800200242f78007004e0082004c00701be00a40bd8015013d001e001800d0c0e173c3108023001a173c00484c90c0e1884041802f02ba09e40c8861d00360994179801d003e0db400380110055002630386210046000401786210c2609cc303824d01060e5c02c819302ba09e430e80090bde069408e8443015a0bbc27c84fb0ac20c7c05285930b1e152c20580a902b50036000800d064a003c00c86070c460f44000847d00b2139434180c0803f0094000400d8002181c192800f003211f426485cf0c4600bc0688747032217242e085c50a86190427f8167001a17bc24b80ab003e1874012c2f300d9) (ReplayFast.packedGroup 2 0x300020c940048007000a0064005825d00ba173c05f8622800b002c0038621000a0e5c2e7400b800e005c004c001000e184c004800b00d60554010400b8012001c2f780790c3a002c2e086410591002600380df0012173c04a86690066)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2444212 : (runProg 5 (evenMask 217) (s2444212,get4 s2444212 0) p2444212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  intro h32 h36 h56 h58 h60 h62 h92 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3915 u36 36) u100 100)
  have u67 := (R (R Z3916 u36 36) u100 100)
  have u96 := (R (R (R Z4067 u32 32) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u39 := (R (R Z4103 u36 36) u100 100)
  have u103 := (R (R Z4104 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have u48 := (R (R (R Z4107 u36 36) u100 100) u112 112)
  have u63 := (R (R (R Z4113 u36 36) u100 100) u127 127)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have good : Claims4 f s2444212 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1105,(R u121 Z2532 121),Z4011⟩,⟨Z454,(R (R Z1336 u92 92) u122 122),(R u63 (R u56 Z2815 56) 63),Z454⟩,⟨Z679,(R u128 (R u96 Z1641 96) 128),Z3337,Z679⟩,⟨Z897,Z2195,Z3763,Z897⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1165 71),Z2615,(R (R Z4105 u36 36) u100 100)⟩,⟨Z484,(R Z1389 u92 92),(R u57 Z2928 57),Z484⟩,⟨(R u71 Z739 71),(R (R (R (R Z1788 u3 3) u33 33) u36 36) u39 39),Z3469,(R u71 Z739 71)⟩,⟨Z922,(R u37 Z2294 37),Z3830,Z922⟩⟩,⟨⟨Z287,(R u96 Z1213 96),(R u124 Z2675 124),Z287⟩,⟨(R Z541 u67 67),Z1500,(R u57 Z3014 57),(R Z541 u67 67)⟩,⟨(R u96 Z796 96),(R u101 Z1938 101),Z3569,(R u96 Z796 96)⟩,⟨(R Z966 u67 67),(R u62 Z2346 62),Z3882,(R Z966 u67 67)⟩⟩,⟨⟨(R u71 Z366 71),(R u121 Z1270 121),(R u62 (R u56 Z2764 56) 62),(R u71 Z366 71)⟩,⟨(R Z598 u92 92),(R u96 Z1540 96),(R (R u62 (R Z3184 u58 58) 62) u64 64),(R Z598 u92 92)⟩,⟨Z871,Z2117,Z3651,Z871⟩,⟨(R Z1022 u92 92),(R u48 Z2446 48),(R (R Z3968 u36 36) u100 100),(R Z1022 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1126,(R Z2563 u58 58),Z4025⟩,⟨Z469,(R (R Z1340 u92 92) u122 122),(R u56 Z2863 56),Z469⟩,⟨Z700,(R u96 (R Z1653 u92 92) 96),Z3382,Z700⟩,⟨Z903,Z2220,Z3780,Z903⟩⟩,⟨⟨Z158,(R u71 Z1172 71),Z2630,Z4135⟩,⟨Z490,Z1396,(R u121 Z2937 121),Z490⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),Z3510,(R u71 Z748 71)⟩,⟨Z935,(R u101 Z2311 101),Z3861,Z935⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u96 Z1225 96),(R (R Z2696 u100 100) u120 120),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z561,(R u62 Z1510 62),(R u124 (R u121 Z3029 121) 124),Z561⟩,⟨Z833,(R u56 (R u48 Z2031 48) 56),Z3575,Z833⟩,⟨Z994,(R (R Z2376 u112 112) u126 126),Z3886,Z994⟩⟩,⟨⟨Z410,(R u121 Z1277 121),(R u62 (R u56 Z2768 56) 62),Z410⟩,⟨Z606,(R u63 Z1568 63),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z606⟩,⟨Z877,(R Z2140 u58 58),Z3670,Z877⟩,⟨Z1030,(R (R u48 Z2461 48) u64 64),Z3981,Z1030⟩⟩⟩,⟨⟨⟨Z61,(R u7 Z1137 7),Z2580,Z4034⟩,⟨Z476,Z1358,(R (R u56 Z2881 56) u64 64),Z476⟩,⟨Z705,(R (R Z1734 u33 33) u36 36),Z3390,Z705⟩,⟨Z907,(R u48 Z2224 48),Z3789,Z907⟩⟩,⟨⟨Z181,Z1182,Z2644,Z181⟩,⟨Z503,(R Z1469 u61 61),(R u121 Z2942 121),Z503⟩,⟨Z759,Z1905,Z3531,Z759⟩,⟨Z945,(R u48 Z2330 48),Z3874,Z945⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u57 Z1244 57),(R u101 Z2740 101),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z577,(R u96 Z1527 96),(R u128 (R u124 Z3095 124) 128),Z577⟩,⟨(R u65 Z849 65),(R u57 Z2070 57),Z3596,(R u65 Z849 65)⟩,⟨Z1000,(R u63 (R u48 Z2388 48) 63),Z3951,Z1000⟩⟩,⟨⟨Z436,Z1299,(R u62 Z2773 62),Z436⟩,⟨Z628,(R Z1574 u32 32),Z3322,Z628⟩,⟨Z881,(R Z2164 u122 122),Z3713,Z881⟩,⟨Z1051,(R u57 Z2497 57),Z3990,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u7 Z1148 7),(R Z2591 u122 122),Z4044⟩,⟨Z480,Z1365,(R u57 Z2921 57),Z480⟩,⟨(R u7 Z722 7),(R (R Z1760 u97 97) u100 100),Z3439,(R u7 Z722 7)⟩,⟨Z913,(R u124 Z2252 124),Z3826,Z913⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),(R u56 Z1201 56),(R u56 Z2648 56),(R (R Z191 u67 67) u100 100)⟩,⟨Z529,Z1496,Z2999,Z529⟩,⟨(R u48 Z776 48),(R u37 Z1913 37),Z3563,(R u48 Z776 48)⟩,⟨Z956,(R u62 (R u48 Z2341 48) 62),Z3878,Z956⟩⟩,⟨⟨(R u7 Z341 7),(R u57 Z1251 57),(R u62 (R u56 Z2755 56) 62),(R u7 Z341 7)⟩,⟨(R Z593 u92 92),Z1532,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R Z593 u92 92)⟩,⟨Z865,(R u121 Z2100 121),Z3632,Z865⟩,⟨(R Z1018 u92 92),(R u48 Z2437 48),Z3960,(R Z1018 u92 92)⟩⟩,⟨⟨Z446,(R Z1311 u58 58),(R u56 Z2807 56),Z446⟩,⟨(R Z651 u69 69),(R u96 Z1584 96),Z3328,(R Z651 u69 69)⟩,⟨Z891,(R Z2169 u122 122),Z3756,Z891⟩,⟨(R Z1075 u69 69),(R u121 Z2519 121),Z3999,(R Z1075 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1123,Z2541,Z4017⟩,⟨Z456,(R (R Z1337 u92 92) u122 122),(R (R (R Z2853 u103 103) u120 120) u127 127),Z456⟩,⟨Z680,(R u128 (R u96 Z1642 96) 128),Z3339,Z680⟩,⟨Z899,Z2205,Z3775,Z899⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1167 71),Z2616,(R (R Z4106 u36 36) u100 100)⟩,⟨Z485,(R Z1390 u92 92),(R (R (R u57 Z2929 57) u58 58) u61 61),Z485⟩,⟨(R u71 Z742 71),(R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103),Z3486,(R u71 Z742 71)⟩,⟨Z924,(R Z2299 u61 61),Z3832,Z924⟩⟩,⟨⟨Z290,(R u96 Z1219 96),Z2677,Z290⟩,⟨(R Z545 u67 67),(R u62 Z1507 62),(R u57 Z3015 57),(R Z545 u67 67)⟩,⟨(R u96 Z798 96),(R u101 Z1939 101),Z3570,(R u96 Z798 96)⟩,⟨(R Z969 u67 67),(R u62 Z2348 62),Z3883,(R Z969 u67 67)⟩⟩,⟨⟨(R u71 Z368 71),(R u121 Z1271 121),(R u56 Z2765 56),(R u71 Z368 71)⟩,⟨Z599,Z1543,(R u63 Z3231 63),Z599⟩,⟨Z873,Z2124,Z3663,Z873⟩,⟨Z1025,(R u48 Z2450 48),Z3972,Z1025⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1127,(R Z2566 u58 58),Z4026⟩,⟨Z470,Z1341,(R u56 Z2869 56),Z470⟩,⟨Z701,Z1712,Z3384,Z701⟩,⟨Z904,Z2221,Z3783,Z904⟩⟩,⟨⟨(R (R Z164 u3 3) u36 36),(R u71 Z1174 71),Z2641,Z4141⟩,⟨Z493,Z1397,(R u121 Z2938 121),Z493⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),Z3515,(R u71 Z749 71)⟩,⟨(R Z938 u3 3),(R u101 Z2316 101),Z3866,(R Z938 u3 3)⟩⟩,⟨⟨(R u71 Z320 71),Z1235,(R u37 Z2716 37),(R u71 Z320 71)⟩,⟨Z564,(R u62 Z1518 62),(R u121 Z3040 121),Z564⟩,⟨(R u65 Z840 65),(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),Z3579,(R u65 Z840 65)⟩,⟨Z995,(R (R Z2379 u112 112) u126 126),Z3940,Z995⟩⟩,⟨⟨(R u65 Z415 65),(R u121 Z1279 121),(R u56 Z2769 56),(R u65 Z415 65)⟩,⟨Z609,(R u63 Z1569 63),Z3317,Z609⟩,⟨Z878,(R Z2143 u58 58),Z3707,Z878⟩,⟨Z1032,Z2488,Z3982,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1139 7),Z2583,(R (R Z4038 u36 36) u100 100)⟩,⟨Z477,Z1359,(R (R u56 Z2884 56) u64 64),Z477⟩,⟨(R u7 Z713 7),(R (R Z1735 u33 33) u36 36),Z3401,(R u7 Z713 7)⟩,⟨Z908,Z2227,Z3792,Z908⟩⟩,⟨⟨Z184,(R u56 Z1189 56),Z2645,Z184⟩,⟨Z522,(R Z1470 u61 61),(R u121 Z2943 121),Z522⟩,⟨Z769,(R u37 Z1906 37),Z3534,Z769⟩,⟨Z947,(R u62 (R u48 Z2332 48) 62),Z3875,Z947⟩⟩,⟨⟨Z334,(R u57 Z1245 57),(R u101 Z2742 101),Z334⟩,⟨Z581,(R u96 Z1528 96),(R u124 (R (R Z3102 u92 92) u122 122) 124),Z581⟩,⟨(R u65 Z856 65),(R u57 Z2074 57),Z3610,(R u65 Z856 65)⟩,⟨Z1003,(R u63 (R u48 Z2392 48) 63),Z3952,Z1003⟩⟩,⟨⟨Z440,Z1302,Z2786,Z440⟩,⟨Z631,(R u96 Z1580 96),Z3324,Z631⟩,⟨Z882,(R Z2166 u122 122),Z3716,Z882⟩,⟨Z1054,(R u57 Z2499 57),Z3991,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u7 Z1149 7),(R Z2592 u122 122),Z4045⟩,⟨Z481,Z1379,(R u57 Z2922 57),Z481⟩,⟨(R u7 Z723 7),(R (R Z1761 u97 97) u100 100),Z3441,(R u7 Z723 7)⟩,⟨Z917,(R u124 Z2259 124),Z3827,Z917⟩⟩,⟨⟨Z261,(R Z1203 u32 32),Z2651,Z261⟩,⟨Z535,Z1497,(R u63 (R u57 Z3010 57) 63),Z535⟩,⟨(R Z779 u32 32),(R u101 Z1934 101),Z3564,(R Z779 u32 32)⟩,⟨Z958,(R u48 Z2342 48),Z3879,Z958⟩⟩,⟨⟨(R u7 Z343 7),(R u57 Z1253 57),(R u56 Z2757 56),(R u7 Z343 7)⟩,⟨(R Z595 u92 92),Z1534,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R Z595 u92 92)⟩,⟨Z866,(R u121 Z2102 121),Z3633,Z866⟩,⟨Z1019,(R u48 Z2439 48),Z3962,Z1019⟩⟩,⟨⟨Z450,(R Z1312 u58 58),(R u63 (R u56 Z2808 56) 63),Z450⟩,⟨Z654,(R u96 Z1585 96),Z3332,Z654⟩,⟨Z892,Z2170,Z3759,Z892⟩,⟨Z1076,(R u121 Z2523 121),Z4000,Z1076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1124,Z2557,Z4018⟩,⟨Z459,(R (R Z1338 u92 92) u122 122),(R (R (R Z2856 u103 103) u120 120) u127 127),Z459⟩,⟨Z685,(R u128 (R u96 Z1647 96) 128),Z3352,Z685⟩,⟨Z901,Z2217,Z3776,Z901⟩⟩,⟨⟨Z152,(R u71 Z1169 71),Z2618,(R (R Z4108 u36 36) u100 100)⟩,⟨Z486,(R Z1391 u92 92),(R u121 Z2935 121),Z486⟩,⟨(R u71 Z745 71),(R (R (R (R Z1814 u67 67) u97 97) u100 100) u103 103),Z3500,(R u71 Z745 71)⟩,⟨Z926,(R u101 Z2304 101),Z3833,Z926⟩⟩,⟨⟨Z293,Z1220,(R u124 Z2682 124),Z293⟩,⟨Z546,Z1508,(R u124 (R u121 Z3027 121) 124),Z546⟩,⟨(R u96 Z801 96),(R u101 Z1940 101),Z3572,(R u96 Z801 96)⟩,⟨Z970,Z2362,Z3884,Z970⟩⟩,⟨⟨Z386,(R u121 Z1274 121),(R u56 Z2766 56),Z386⟩,⟨Z602,Z1553,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z602⟩,⟨Z875,Z2132,Z3665,Z875⟩,⟨Z1027,(R (R u48 Z2456 48) u64 64),Z3975,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1128,(R Z2567 u58 58),Z4028⟩,⟨Z472,Z1346,(R u56 Z2875 56),Z472⟩,⟨Z702,Z1729,Z3385,Z702⟩,⟨Z905,Z2222,Z3784,Z905⟩⟩,⟨⟨Z178,(R u71 Z1175 71),Z2642,Z4142⟩,⟨Z496,Z1402,(R u121 Z2940 121),Z496⟩,⟨(R u71 Z751 71),(R u101 Z1901 101),Z3519,(R u71 Z751 71)⟩,⟨(R Z943 u3 3),(R u101 Z2317 101),Z3868,(R Z943 u3 3)⟩⟩,⟨⟨(R u71 Z321 71),(R u57 Z1239 57),(R Z2722 u61 61),(R u71 Z321 71)⟩,⟨Z569,(R u62 Z1519 62),(R u121 Z3041 121),Z569⟩,⟨(R u65 Z845 65),Z2064,Z3589,(R u65 Z845 65)⟩,⟨Z996,Z2382,Z3943,Z996⟩⟩,⟨⟨(R u65 Z424 65),(R u121 Z1280 121),(R u62 Z2771 62),(R u65 Z424 65)⟩,⟨(R Z621 u5 5),(R u63 Z1571 63),Z3319,(R Z621 u5 5)⟩,⟨Z879,Z2145,Z3708,Z879⟩,⟨(R Z1044 u5 5),(R u57 Z2490 57),Z3983,(R Z1044 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1145 7),(R Z2588 u122 122),Z4041⟩,⟨Z478,Z1363,(R (R u56 Z2885 56) u64 64),Z478⟩,⟨(R u7 Z714 7),Z1755,Z3432,(R u7 Z714 7)⟩,⟨Z909,(R u48 Z2230 48),Z3801,Z909⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),(R u56 Z1195 56),Z2646,(R (R Z189 u67 67) u100 100)⟩,⟨Z525,Z1494,(R u121 Z2944 121),Z525⟩,⟨(R u48 Z771 48),(R u37 Z1911 37),Z3545,(R u48 Z771 48)⟩,⟨Z948,(R u62 Z2339 62),Z3876,Z948⟩⟩,⟨⟨(R u7 Z338 7),(R u57 Z1248 57),Z2753,(R u7 Z338 7)⟩,⟨Z587,(R u96 Z1529 96),(R u121 Z3149 121),Z587⟩,⟨Z859,(R u121 Z2093 121),Z3613,Z859⟩,⟨Z1012,(R (R (R Z2432 u103 103) u112 112) u127 127),Z3954,Z1012⟩⟩,⟨⟨Z443,Z1305,Z2798,Z443⟩,⟨Z635,(R u96 Z1581 96),Z3325,Z635⟩,⟨Z883,(R Z2167 u122 122),Z3719,Z883⟩,⟨Z1058,(R u57 Z2503 57),Z3993,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u71 Z1161 71),(R Z2593 u122 122),(R (R Z4053 u36 36) u100 100)⟩,⟨Z482,Z1381,(R u57 Z2926 57),Z482⟩,⟨(R u7 Z725 7),Z1765,Z3443,(R u7 Z725 7)⟩,⟨Z919,(R u124 Z2265 124),Z3828,Z919⟩⟩,⟨⟨Z264,Z1209,(R u56 Z2654 56),Z264⟩,⟨Z538,Z1498,(R u63 (R u57 Z3011 57) 63),Z538⟩,⟨(R u96 Z787 96),(R u101 Z1936 101),Z3566,(R u96 Z787 96)⟩,⟨Z961,(R u62 (R u48 Z2343 48) 62),Z3880,Z961⟩⟩,⟨⟨(R u7 Z344 7),(R u121 Z1265 121),Z2760,(R u7 Z344 7)⟩,⟨(R Z596 u92 92),(R u96 Z1537 96),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R Z596 u92 92)⟩,⟨Z868,(R u121 Z2106 121),Z3644,Z868⟩,⟨(R Z1020 u92 92),(R u48 Z2440 48),Z3963,(R Z1020 u92 92)⟩⟩,⟨⟨Z452,(R Z1313 u58 58),(R u63 (R u56 Z2811 56) 63),Z452⟩,⟨Z675,Z1590,Z3333,Z675⟩,⟨Z894,Z2191,Z3760,Z894⟩,⟨Z1077,(R u121 Z2525 121),(R (R Z4005 u36 36) u100 100),Z1077⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1125,(R Z2562 u58 58),(R (R Z4022 u36 36) u100 100)⟩,⟨Z467,(R Z1339 u122 122),(R u56 Z2862 56),Z467⟩,⟨Z699,(R u128 (R u96 Z1648 96) 128),Z3372,Z699⟩,⟨Z902,Z2218,Z3778,Z902⟩⟩,⟨⟨Z155,(R u71 Z1171 71),Z2619,(R (R Z4109 u36 36) u100 100)⟩,⟨Z488,(R Z1392 u92 92),(R u121 Z2936 121),Z488⟩,⟨(R u71 Z746 71),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3509,(R u71 Z746 71)⟩,⟨Z932,(R u101 Z2307 101),Z3854,Z932⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1222 96),(R u124 Z2688 124),(R Z296 u69 69)⟩,⟨Z547,(R u62 Z1509 62),(R u124 (R u121 Z3028 121) 124),Z547⟩,⟨(R u1 Z814 1),(R u56 (R u48 Z2025 48) 56),Z3574,(R u1 Z814 1)⟩,⟨Z992,Z2373,Z3885,Z992⟩⟩,⟨⟨(R u1 Z389 1),(R u121 Z1276 121),(R u62 (R u56 Z2767 56) 62),(R u1 Z389 1)⟩,⟨Z605,(R u63 Z1566 63),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z605⟩,⟨Z876,(R Z2138 u58 58),Z3666,Z876⟩,⟨Z1028,(R (R u48 Z2458 48) u64 64),Z3980,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u7 Z1135 7),Z2570,Z4029⟩,⟨Z473,Z1347,(R (R u56 Z2880 56) u64 64),Z473⟩,⟨Z704,Z1732,Z3386,Z704⟩,⟨Z906,Z2223,Z3786,Z906⟩⟩,⟨⟨Z179,Z1177,Z2643,Z4153⟩,⟨Z499,Z1408,(R u121 Z2941 121),Z499⟩,⟨Z758,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3524,Z758⟩,⟨Z944,Z2329,Z3873,Z944⟩⟩,⟨⟨(R u71 Z330 71),(R u57 Z1242 57),(R u101 Z2729 101),(R u71 Z330 71)⟩,⟨Z572,(R u62 Z1520 62),(R u128 (R u124 Z3084 124) 128),Z572⟩,⟨(R u65 Z847 65),(R u57 Z2067 57),Z3593,(R u65 Z847 65)⟩,⟨Z999,(R u63 (R u48 Z2385 48) 63),(R (R Z3948 u36 36) u100 100),Z999⟩⟩,⟨⟨(R u65 Z428 65),Z1288,Z2772,(R u65 Z428 65)⟩,⟨(R Z625 u5 5),(R u63 Z1572 63),Z3321,(R Z625 u5 5)⟩,⟨Z880,Z2156,Z3710,Z880⟩,⟨(R Z1046 u5 5),(R u57 Z2493 57),(R (R Z3987 u36 36) u100 100),(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u7 Z1146 7),(R Z2589 u122 122),Z4042⟩,⟨Z479,Z1364,(R u57 Z2920 57),Z479⟩,⟨(R u7 Z720 7),Z1758,Z3434,(R u7 Z720 7)⟩,⟨Z910,(R u48 Z2236 48),Z3823,Z910⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),(R u56 Z1198 56),Z2647,(R (R Z190 u67 67) u100 100)⟩,⟨Z526,Z1495,(R (R u121 Z2945 121) u122 122),Z526⟩,⟨(R u48 Z773 48),(R u37 Z1912 37),Z3546,(R u48 Z773 48)⟩,⟨Z952,(R u48 Z2340 48),Z3877,Z952⟩⟩,⟨⟨(R u7 Z340 7),(R u57 Z1250 57),(R u56 Z2754 56),(R u7 Z340 7)⟩,⟨Z590,Z1531,(R u121 Z3150 121),Z590⟩,⟨Z864,(R u121 Z2096 121),Z3620,Z864⟩,⟨(R Z1017 u92 92),(R u48 Z2436 48),Z3955,(R Z1017 u92 92)⟩⟩,⟨⟨Z444,(R Z1310 u58 58),Z2806,Z444⟩,⟨(R Z647 u69 69),(R u96 Z1582 96),Z3327,(R Z647 u69 69)⟩,⟨Z884,(R Z2168 u122 122),Z3733,Z884⟩,⟨(R Z1072 u69 69),(R u121 Z2516 121),Z3994,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u71 Z1163 71),Z2594,Z4059⟩,⟨Z483,(R Z1388 u92 92),(R u57 Z2927 57),Z483⟩,⟨(R u71 Z736 71),(R (R (R (R Z1787 u3 3) u33 33) u36 36) u39 39),Z3458,(R u71 Z736 71)⟩,⟨Z921,(R (R Z2271 u100 100) u112 112),Z3829,Z921⟩⟩,⟨⟨(R Z269 u5 5),(R u96 Z1210 96),(R u56 Z2660 56),(R Z269 u5 5)⟩,⟨(R Z540 u67 67),Z1499,(R u63 (R u57 Z3012 57) 63),(R Z540 u67 67)⟩,⟨(R u96 Z790 96),(R u101 Z1937 101),Z3568,(R u96 Z790 96)⟩,⟨(R Z964 u67 67),(R u62 (R u48 Z2345 48) 62),Z3881,(R Z964 u67 67)⟩⟩,⟨⟨(R u71 Z361 71),(R u121 Z1268 121),(R u62 Z2762 62),(R u71 Z361 71)⟩,⟨(R Z597 u92 92),(R u96 Z1538 96),(R u62 (R (R Z3183 u58 58) u61 61) 62),(R Z597 u92 92)⟩,⟨Z869,(R u121 Z2109 121),Z3645,Z869⟩,⟨(R Z1021 u92 92),(R u48 Z2444 48),Z3964,(R Z1021 u92 92)⟩⟩,⟨⟨Z453,(R Z1314 u58 58),(R u56 Z2813 56),Z453⟩,⟨Z678,(R u128 (R u96 Z1636 96) 128),Z3336,Z678⟩,⟨Z895,Z2193,Z3762,Z895⟩,⟨Z1102,(R u121 Z2529 121),Z4009,Z1102⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2444212 ok2444212)
