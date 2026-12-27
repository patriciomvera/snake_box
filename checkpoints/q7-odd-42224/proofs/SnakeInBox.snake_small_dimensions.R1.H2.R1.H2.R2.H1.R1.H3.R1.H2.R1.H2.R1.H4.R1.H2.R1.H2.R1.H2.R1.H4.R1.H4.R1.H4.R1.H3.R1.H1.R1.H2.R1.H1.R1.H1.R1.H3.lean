import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2293708 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 105563317338136) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 99517413499043) (lf 46734143692805) (lf 8523800631)) (node (node (lf 9961593105864873607174) (lf 102266795671606) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 12819226795) (lf 5704933395) (lf 3383707)) (node (node (lf 7822230220957683957892) (lf 14362001480) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855784546461073558) (lf 68725718556701) (lf 3408193)) (node (lf 4228128799) (lf 139100905971869) (lf 13208400242012120989734) (lf 3408241))) (node (node (node (lf 78582687194285503361908741) (lf 100066027552796) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1450151) (lf 1477224663142137864) (lf 17114816699)) (node (node (lf 10805715085) (lf 13087752250) (lf 10805715085) (lf 10805715085)) (lf 11879686289) (lf 14832804051) (lf 3408153)) (node (node (lf 7895918115861830975622) (lf 1695846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 105015911211163) (lf 9298154428528259072156) (lf 3195211)) (node (lf 14966841503) (lf 106115691405495) (lf 68726792478821) (lf 3416479))) (node (node (node (lf 1237127) (lf 100067101294636) (lf 1237127) (lf 1237127)) (lf 1417261) (lf 5436448781) (lf 8523833439)) (node (node (lf 1220629) (lf 13893107776) (lf 1220629) (lf 1220629)) (lf 12282388643) (lf 15101255833) (lf 3391779)) (node (node (lf 10805780631) (lf 14362132566) (lf 10805780631) (lf 10805780631)) (lf 68723570860085) (lf 9371954918371161129118) (lf 3490135)) (node (lf 106113677893785) (lf 7084410014100092207262) (lf 62129856929895) (lf 12482723847))) (node (node (node (lf 24740957888517) (lf 100067638165556) (lf 24740957888517) (lf 24740957888517)) (lf 8707709976289488486540) (lf 909391) (lf 8389402689)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (lf 103366241173652) (lf 16846135515) (lf 3473717)) (node (node (lf 1286173) (lf 16912449648) (lf 1286173) (lf 1286173)) (lf 106115557187741) (lf 7181492323) (lf 3391845)) (node (lf 11208532131) (lf 106115624304800) (lf 974947) (lf 15033491552)))) (node (node (node (node (lf 1597573) (lf 10201194520) (lf 1597573) (lf 1597573)) (lf 99517413499013) (lf 97926681079912863791333380) (lf 2056315)) (node (node (lf 1302663) (lf 12214460470) (lf 1302663) (lf 1302663)) (lf 16040583343) (lf 14698586323) (lf 3244301)) (node (node (lf 47830433718291) (lf 917576) (lf 47830433718291) (lf 47830433718291)) (lf 104465886920854) (lf 139103053766869) (lf 3178821)) (node (lf 6375596055) (lf 1564735) (lf 109412288176133265261609002) (lf 3359091))) (node (node (node (lf 10000375941) (lf 10469572636) (lf 10000375941) (lf 10000375941)) (lf 96768164659336) (lf 12175328519692063703106) (lf 8389615725)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691421747) (lf 1761367) (lf 3522841)) (node (node (lf 31337759301653) (lf 16913129596) (lf 31337759301653) (lf 31337759301653)) (lf 9224227824150620029098) (lf 53332690001951) (lf 3440973)) (node (lf 18143888220177) (lf 106115691372719) (lf 62129722662957) (lf 3441023))) (node (node (node (lf 13745036271621) (lf 13087637548) (lf 13745036271621) (lf 13745036271621)) (lf 90673421238059478307651596) (lf 100344827939109294114897932) (lf 140204511707326)) (node (node (lf 29139004465171) (lf 12885721152) (lf 29139004465171) (lf 29139004465171)) (lf 6863008549520194945170) (lf 1843353) (lf 3309863)) (node (node (lf 32437673631771) (lf 15033204832) (lf 32437673631771) (lf 32437673631771)) (lf 35738221977645) (lf 53332690051105) (lf 3277149)) (node (lf 106113677861009) (lf 1581121) (lf 69826438324327) (lf 1597447))) (node (node (node (lf 86321394720901) (lf 13087703092) (lf 86321394720901) (lf 86321394720901)) (lf 3288719403) (lf 1958095) (lf 3252619)) (node (node (lf 117110136283283) (lf 1597540) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 9224371956933029675162) (lf 3408183)) (node (lf 85837127663780156267462668) (lf 139100906021045) (lf 59930162520101) (lf 3539301)) (node (lf 15235113123) (lf 565315) (lf 1007699) (lf 1106022)))) (node (node (node (node (lf 1597587) (lf 123155503644696) (lf 1597587) (lf 1597587)) (lf 10846928735012479320070) (lf 98531217785703672605851654) (lf 8255266875)) (node (node (lf 927837191354318982) (lf 123157516910646) (lf 927837191354318982) (lf 927837191354318982)) (lf 62126769446957) (lf 8043744303020015894674) (lf 3260687)) (node (node (lf 47832446984211) (lf 14228774996) (lf 47832446984211) (lf 47832446984211)) (lf 35737953558553) (lf 139103322218701) (lf 3227975)) (node (lf 10805829783) (lf 35738356211759) (lf 15906726059) (lf 3506547))) (node (node (node (lf 13221798021) (lf 117658213859356) (lf 13221798021) (lf 13221798021)) (lf 58827831877675) (lf 1794255) (lf 139105067180221)) (node (node (lf 10134659219) (lf 12483084346) (lf 10134659219) (lf 10134659219)) (lf 3959873587) (lf 12618104419007622332438) (lf 3375389)) (node (node (lf 31337759285257) (lf 123159530176596) (lf 31337759285257) (lf 31337759285257)) (lf 9224227823600260169882) (lf 105785658228184424664121374) (lf 3424597)) (node (lf 53328528744465) (lf 140200686117023) (lf 59930162339885) (lf 10201653272))) (node (node (node (lf 9739988966106397196292) (lf 116559775957036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 130304007577771) (lf 15906480325) (lf 8523849841)) (node (node (lf 46731190542357) (lf 139650862661696) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608782372) (lf 6241869907) (lf 3440941)) (node (node (lf 10404369013426501148690) (lf 139653010145376) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 68723839311917) (lf 123710025212065) (lf 3318163)) (node (lf 8265006124671624773784) (lf 35738356162593) (lf 7584211053) (lf 1105992))) (node (node (node (lf 112711552966797) (lf 116560312827956) (lf 112711552966797) (lf 112711552966797)) (lf 4228243499) (lf 53331750363153) (lf 3350935)) (node (node (lf 99516071190661) (lf 1597552) (lf 99516071190661) (lf 99516071190661)) (lf 34638307581975) (lf 68725718605909) (lf 3522871)) (node (lf 121506840682651) (lf 106115557138605) (lf 1603336999258325028) (lf 3457383)) (node (lf 55528357404707) (lf 1614019) (lf 679987) (lf 16912539772)))) (node (node (node (node (lf 1409359877) (lf 138548666662936) (lf 1409359877) (lf 1409359877)) (lf 819750800901554310) (lf 40136939708425) (lf 16980599003)) (node (node (lf 2214731785) (lf 138550679928886) (lf 2214731785) (lf 2214731785)) (lf 11879702701) (lf 1531274456545771588) (lf 3522835)) (node (node (lf 100615985504407) (lf 15034081376) (lf 100615985504407) (lf 100615985504407)) (lf 94902964506261946789871642) (lf 139103053717661) (lf 3424585)) (node (lf 12819095707) (lf 69823216705591) (lf 9224444023324234498218) (lf 3187075))) (node (node (node (lf 188423) (lf 10469900316) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 1925339) (lf 1139548160517701820)) (node (node (lf 10403111059) (lf 12885450816) (lf 10403111059) (lf 10403111059)) (lf 12550840499) (lf 14967038103) (lf 3522845)) (node (node (lf 10330428896601853558792) (lf 138552693194836) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 35738222026781) (lf 140202833862815) (lf 3359063)) (node (lf 106113677910173) (lf 140200551866543) (lf 138554371817644) (lf 12080021511))) (node (node (node (lf 10268844169) (lf 11543560236) (lf 10268844169) (lf 10268844169)) (lf 130303739076749) (lf 8707854109071898083468) (lf 8523751489)) (node (node (lf 29139004465157) (lf 1695939) (lf 29139004465157) (lf 29139004465157)) (lf 11363464596172608667668) (lf 6107586587) (lf 3244337)) (node (node (lf 120409073868947) (lf 17046683748) (lf 120409073868947) (lf 120409073868947)) (lf 68723570810909) (lf 1013431976714698912) (lf 3440993)) (node (lf 2885984291) (lf 106115691421873) (lf 7584194641) (lf 14228185172))) (node (node (node (lf 647185) (lf 12080431156) (lf 647185) (lf 647185)) (lf 11879702695) (lf 114912791199888) (lf 3490053)) (node (node (lf 117110136348821) (lf 17047249022) (lf 117110136348821) (lf 117110136348821)) (lf 93696104730989123407757334) (lf 53332555702301) (lf 3522875)) (node (lf 8117414157133615939724) (lf 139101174472877) (lf 61029808136231) (lf 3441003)) (node (lf 55528357404677) (lf 1613893) (lf 1728691) (lf 94568200896536))))) (node (node (node (node (node (lf 1106053) (lf 10201096216) (lf 1106053) (lf 1106053)) (lf 12148121765) (lf 55530236715013) (lf 7986798679)) (node (node (lf 1187975) (lf 105565330604086) (lf 1187975) (lf 1187975)) (lf 16040452267) (lf 6107619411) (lf 3178761)) (node (node (lf 7822230220957885309060) (lf 15033172040) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 104465887019174) (lf 68725718491165) (lf 3440961)) (node (lf 2080595991) (lf 139100905906333) (lf 1925227) (lf 3441009))) (node (node (node (lf 10000343173) (lf 102265050841116) (lf 10000343173) (lf 10000343173)) (lf 1368201) (lf 647245) (lf 16846250171)) (node (node (lf 11879456909) (lf 12482838586) (lf 11879456909) (lf 11879456909)) (lf 106114751766673) (lf 14832803989) (lf 3424537)) (node (node (lf 7896026205551489900678) (lf 917583) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 102816351084699) (lf 1826911) (lf 3244363)) (node (lf 1318945) (lf 106115691405487) (lf 59930565189677) (lf 3441021))) (node (node (node (lf 1368199) (lf 102266124582956) (lf 1368199) (lf 1368199)) (lf 26941055131685) (lf 6241755205) (lf 8523604031)) (node (node (lf 15944596496403) (lf 116561118134336) (lf 15944596496403) (lf 15944596496403)) (lf 12282388627) (lf 1761433) (lf 3457315)) (node (node (lf 88520954912905) (lf 14362214486) (lf 88520954912905) (lf 88520954912905)) (lf 33539064438813) (lf 1843297) (lf 3539287)) (node (lf 123705863938201) (lf 9371810785588751483038) (lf 69826572574827) (lf 12483354682))) (node (node (node (lf 42334217805837) (lf 102266661453876) (lf 42334217805837) (lf 42334217805837)) (lf 8707709974640019669132) (lf 1712335) (lf 7584096321)) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (lf 99517749035156) (lf 14832853147) (lf 3506485)) (node (node (lf 51129237069845) (lf 17046683760) (lf 51129237069845) (lf 51129237069845)) (lf 139101174472891) (lf 6913024035) (lf 3424613)) (node (lf 11476967587) (lf 106115624206496) (lf 974931) (lf 819207)))) (node (node (node (node (lf 1204359) (lf 13892780056) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 112163408068740) (lf 8523849851)) (node (node (lf 1433735) (lf 13893025846) (lf 1433735) (lf 1433735)) (lf 1450033) (lf 14295916691) (lf 3162383)) (node (node (lf 30238650343447) (lf 16912449608) (lf 30238650343447) (lf 30238650343447)) (lf 855784546461073558) (lf 121510733455517) (lf 3342661)) (node (lf 6375858207) (lf 35738356244535) (lf 16040960235) (lf 3391859))) (node (node (node (lf 11074117765) (lf 10469629980) (lf 11074117765) (lf 11074117765)) (lf 1400875) (lf 1695949) (lf 8389615709)) (node (node (lf 1812127763) (lf 117660227125306) (lf 1812127763) (lf 1812127763)) (lf 3959857203) (lf 65427317907479) (lf 3195163)) (node (node (lf 31338296188951) (lf 17046683727) (lf 31338296188951) (lf 31338296188951)) (lf 9224227824150620029082) (lf 69825364451415) (lf 3178833)) (node (lf 35736342732825) (lf 106115691372703) (lf 68727060930605) (lf 3473791))) (node (node (node (lf 40133315338245) (lf 11543314476) (lf 40133315338245) (lf 40133315338245)) (lf 90673421238059478307602444) (lf 14027432133) (lf 140204511576254)) (node (node (lf 46732801122323) (lf 12885737536) (lf 46732801122323) (lf 46732801122323)) (lf 1482805) (lf 123159665344664) (lf 3309867)) (node (node (lf 32437539397651) (lf 15033221216) (lf 32437539397651) (lf 32437539397651)) (lf 35738221977629) (lf 6510338129) (lf 3211615)) (node (lf 123708011454617) (lf 35738356260897) (lf 69826438291503) (lf 1105987))) (node (node (node (lf 95117487743109) (lf 12080185396) (lf 95117487743109) (lf 95117487743109)) (lf 3288719399) (lf 53331750395977) (lf 3285391)) (node (node (lf 86321931657349) (lf 835651) (lf 86321931657349) (lf 86321931657349)) (lf 34638441930791) (lf 1810525) (lf 3424567)) (node (lf 85837127663781805736230924) (lf 103916399599773) (lf 59930162274341) (lf 3359079)) (node (lf 8338730055520019054755) (lf 581699) (lf 1007667) (lf 917511)))) (node (node (node (node (lf 1597603) (lf 10201366552) (lf 1597603) (lf 1597603)) (lf 10847144907794593103878) (lf 98531217821735768159698950) (lf 8255135803)) (node (node (lf 1187857) (lf 12214632502) (lf 1187857) (lf 1187857)) (lf 62125695672337) (lf 1744981) (lf 3293455)) (node (node (lf 47832447049751) (lf 14362001487) (lf 47832447049751) (lf 47832447049751)) (lf 35737953542169) (lf 139103322218653) (lf 3260743)) (node (lf 12819112095) (lf 35738356211743) (lf 16040943843) (lf 3539315))) (node (node (node (lf 7231862348606289805445) (lf 123155772080156) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 58827831894059) (lf 1925327) (lf 139105000063196)) (node (node (lf 10403094675) (lf 12483166266) (lf 10403094675) (lf 10403094675)) (lf 3959840803) (lf 12618104422856248573974) (lf 3391773)) (node (node (lf 31338296188937) (lf 14227898452) (lf 31338296188937) (lf 31338296188937)) (lf 1548349) (lf 105785658223678075989245982) (lf 3473749)) (node (lf 53330676293657) (lf 105015911309487) (lf 139104127639725) (lf 10470088732))) (node (node (node (lf 9740205138888510980100) (lf 117659287601196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 103915460059301) (lf 15906611405) (lf 8523849825)) (node (node (lf 29138736029701) (lf 589891) (lf 29138736029701) (lf 29138736029701)) (lf 11363464596172608782356) (lf 6241869851) (lf 3457325)) (node (node (lf 102815008792731) (lf 835684) (lf 102815008792731) (lf 102815008792731)) (lf 68723839311901) (lf 15101321425) (lf 3342687)) (node (lf 8265006124671490523280) (lf 4362592305) (lf 62129856946257) (lf 1105999))) (node (node (node (lf 918820095555379332) (lf 117659824472116) (lf 918820095555379332) (lf 918820095555379332)) (lf 4228243495) (lf 62127843385361) (lf 3416479)) (node (node (lf 117110136316053) (lf 16912449603) (lf 117110136316053) (lf 117110136316053)) (lf 93696104730989123407855654) (lf 51133398294557) (lf 3359035)) (node (lf 121506572230805) (lf 106115557138589) (lf 13134568224772871192612) (lf 3506535)) (node (lf 55528894275619) (lf 1630403) (lf 13651140118577370775602) (lf 17046683655)))) (node (node (node (node (lf 2483101701) (lf 139648178307096) (lf 2483101701) (lf 2483101701)) (lf 11208532105) (lf 1477224663142154308) (lf 16980598971)) (node (node (lf 3288473609) (lf 139650191573046) (lf 3288473609) (lf 3288473609)) (lf 106114751783085) (lf 1531274456545771540) (lf 3211543)) (node (node (lf 118209782145171) (lf 819279) (lf 118209782145171) (lf 118209782145171)) (lf 94905178124558541550665770) (lf 139103053652125) (lf 3457353)) (node (lf 14966579355) (lf 69823216705583) (lf 1941613) (lf 3219847))) (node (node (node (lf 319495) (lf 138548935098396) (lf 319495) (lf 319495)) (lf 129205167038635) (lf 1053962173398220994) (lf 139104060407996)) (node (node (lf 14161207443) (lf 13087801408) (lf 14161207443) (lf 14161207443)) (lf 12148170915) (lf 999917328870719638) (lf 3440927)) (node (node (lf 10330428900450345598984) (lf 139652204838996) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 68723839311931) (lf 140202699612375) (lf 3408215)) (node (lf 106113677910169) (lf 140200551866527) (lf 130307833036972) (lf 12080701492))) (node (node (node (lf 684626317392527492) (lf 11543642156) (lf 684626317392527492) (lf 684626317392527492)) (lf 6936768500368374268044) (lf 663631) (lf 8523620417)) (node (node (lf 46732801187861) (lf 14227767363) (lf 46732801187861) (lf 46732801187861)) (lf 103915996995749) (lf 104576584825608357357961242) (lf 3375413)) (node (node (lf 981871590655615122) (lf 917606) (lf 981871590655615122) (lf 981871590655615122)) (lf 68723570745373) (lf 6913040483) (lf 3490145)) (node (lf 2886000675) (lf 106115691421857) (lf 7584194609) (lf 14362001415))) (node (node (node (lf 385055) (lf 12080513076) (lf 385055) (lf 385055)) (lf 12819243183) (lf 1728595) (lf 3514795)) (node (node (lf 117110136283269) (lf 647240) (lf 117110136283269) (lf 117110136283269)) (lf 93696104730988573316399126) (lf 68725987057693) (lf 3277119)) (node (lf 8117414155484147122316) (lf 139101174472861) (lf 13208400242012121219142) (lf 3457387)) (node (lf 55528894275589) (lf 46734412161093) (lf 137454121795762) (lf 98966247473176))))) (node (node (node (node (node (lf 1204357) (lf 13087473688) (lf 1204357) (lf 1204357)) (lf 11611185285) (lf 55531042086981) (lf 7986798647)) (node (node (lf 1302673) (lf 13087719478) (lf 1302673) (lf 1302673)) (lf 12819226791) (lf 5839151123) (lf 3211529)) (node (node (lf 1237015) (lf 819272) (lf 1237015) (lf 1237015)) (lf 104465887019158) (lf 105181121531399715726917660) (lf 3522881)) (node (lf 6375596059) (lf 7084401006900703232156) (lf 7449976939) (lf 3482023))) (node (node (node (lf 11074084997) (lf 105563585773596) (lf 11074084997) (lf 11074084997)) (lf 1450149) (lf 745551) (lf 16846119099)) (node (node (lf 10805715081) (lf 12482895930) (lf 10805715081) (lf 10805715081)) (lf 12953460881) (lf 14295802005) (lf 3473689)) (node (node (lf 1253401) (lf 1695856) (lf 1253401) (lf 1253401)) (lf 138001260044443) (lf 53332690034775) (lf 3260747)) (node (lf 53328528793629) (lf 106115691405471) (lf 68727060930661) (lf 3359103))) (node (node (node (lf 1630343) (lf 105564659515436) (lf 1630343) (lf 1630343)) (lf 24741897609229) (lf 7315497029) (lf 115457101795695841518534718)) (node (node (lf 29138736029715) (lf 117660629778496) (lf 29138736029715) (lf 29138736029715)) (lf 12550824099) (lf 1843413) (lf 3211559)) (node (node (lf 720660063086346376) (lf 138552827412566) (lf 720660063086346376) (lf 720660063086346376)) (lf 68723570860077) (lf 53332690051153) (lf 3359067)) (node (lf 106113677893777) (lf 9371810785588483047582) (lf 69826572574823) (lf 12885426183))) (node (node (node (lf 9887797112474236461060) (lf 105565196386356) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 8707709976289488437388) (lf 1695943) (lf 3195139)) (node (node (lf 99516339626131) (lf 15033983072) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 14967070875) (lf 3522869)) (node (node (lf 85835946946058649289785356) (lf 139654889193596) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 103916399665325) (lf 15772442787) (lf 3457381)) (node (lf 15235063971) (lf 106115489988768) (lf 974899) (lf 1106020)))) (node (node (node (node (lf 1335431) (lf 116558433779736) (lf 1335431) (lf 1335431)) (lf 56628540137507) (lf 56630687899719) (lf 8389615675)) (node (node (lf 1433759) (lf 116560447045686) (lf 1433759) (lf 1433759)) (lf 35737416622125) (lf 14698602707) (lf 3211535)) (node (node (lf 47830836387863) (lf 17046683720) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558581) (lf 139103053766813) (lf 3162439)) (node (lf 86441664369572614550798358) (lf 35738356244527) (lf 15906726115) (lf 3424627))) (node (node (node (lf 11074183301) (lf 13892812828) (lf 11074183301) (lf 11074183301)) (lf 32438747504683) (lf 1794253) (lf 14020088513050138345532)) (node (node (lf 5570256915) (lf 123157785346106) (lf 5570256915) (lf 5570256915)) (lf 3557187619) (lf 12618104422856248672326) (lf 3244315)) (node (node (lf 31337759301641) (lf 17047347326) (lf 31337759301641) (lf 31337759301641)) (lf 9224227824150619963546) (lf 69825364418591) (lf 3375445)) (node (lf 53328528777241) (lf 140200686117047) (lf 68726792429645) (lf 3506559))) (node (node (node (lf 40133852209157) (lf 11543371820) (lf 40133852209157) (lf 40133852209157)) (lf 97318390292645) (lf 14832771277) (lf 140203706269886)) (node (node (lf 15944596496389) (lf 12885819456) (lf 15944596496389) (lf 15944596496389)) (lf 31339638579221) (lf 1794139) (lf 3326251)) (node (node (lf 50031738724379) (lf 15033303136) (lf 50031738724379) (lf 50031738724379)) (lf 68723839311925) (lf 12986944728738600452128) (lf 3244383)) (node (lf 123708011454609) (lf 4362592317) (lf 140203773485231) (lf 1597575))) (node (node (node (lf 95118293082253) (lf 12080242740) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 62127843418185) (lf 3293443)) (node (node (lf 99516339658901) (lf 1597542) (lf 99516339658901) (lf 99516339658901)) (lf 31339772698647) (lf 53332555817045) (lf 3473719)) (node (lf 88521223397525) (lf 139100906021037) (lf 1603340847750594628) (lf 3408231)) (node (lf 1351717) (lf 680003) (lf 811091) (lf 1106032)))) (node (node (node (node (lf 873787397950718084) (lf 10201382936) (lf 873787397950718084) (lf 873787397950718084)) (lf 12282290339) (lf 113263053914246) (lf 17114833147)) (node (node (lf 1140957193) (lf 12214648886) (lf 1140957193) (lf 1140957193)) (lf 62126769446929) (lf 51132995625029) (lf 3326223)) (node (node (lf 84023517546408279781031942) (lf 14362992726) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1531963) (lf 139103053717709) (lf 3375433)) (node (lf 14966595743) (lf 34638576148527) (lf 16846282987) (lf 3252619))) (node (node (node (lf 1105927) (lf 10469802012) (lf 1105927) (lf 1105927)) (lf 10994736874783114616866) (lf 1794243) (lf 139105000063164)) (node (node (lf 12013707411) (lf 138550948364346) (lf 12013707411) (lf 12013707411)) (lf 3959840787) (lf 14967038163) (lf 3440925)) (node (node (lf 10330320810210796666888) (lf 14227914836) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35738222026805) (lf 140202833862875) (lf 3490133)) (node (lf 87046201075363972919820304) (lf 105015911309471) (lf 139104127393965) (lf 11543085063))) (node (node (node (lf 9731907717) (lf 123156845821996) (lf 9731907717) (lf 9731907717)) (lf 130303739125925) (lf 14832738445) (lf 8523849793)) (node (node (lf 46730922074117) (lf 1597512) (lf 46730922074117) (lf 46730922074117)) (lf 11363446580124630417428) (lf 8255168603) (lf 3522861)) (node (node (lf 102814874558611) (lf 917604) (lf 102814874558611) (lf 102814874558611)) (lf 33538661785629) (lf 15101321377) (lf 3375457)) (node (lf 1335331) (lf 4362592289) (lf 7584211025) (lf 1695879))) (node (node (node (lf 918828891648401540) (lf 123157382692916) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 101553901350691461298487312) (lf 3449251)) (node (node (lf 99516339626117) (lf 16913031292) (lf 99516339626117) (lf 99516339626117)) (lf 93696104730989123407855638) (lf 68725987057749) (lf 3391803)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 1603340847750348836) (lf 3539303)) (node (lf 29140078338053) (lf 1728707) (lf 2056403) (lf 17046757502)))) (node (node (node (node (lf 4630585349) (lf 94568469331996) (lf 4630585349) (lf 4630585349)) (lf 1368229) (lf 1477220814650114056) (lf 17114816747)) (node (node (lf 5435957257) (lf 105565599039546) (lf 5435957257) (lf 5435957257)) (lf 12953460911) (lf 1531270608053633044) (lf 3277079)) (node (node (lf 118209782210711) (lf 1695844) (lf 118209782210711) (lf 118209782210711)) (lf 94905178124558541550665754) (lf 9298167940976811344076) (lf 3490121)) (node (lf 12819095703) (lf 69823216705567) (lf 62129722712165) (lf 3375485))) (node (node (node (lf 581639) (lf 139648446742556) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 1679437) (lf 2089087)) (node (node (lf 14161240211) (lf 12885491776) (lf 14161240211) (lf 14161240211)) (lf 12148170899) (lf 1761493) (lf 3178785)) (node (node (lf 10330428900450345582600) (lf 123159664394326) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 33539064504365) (lf 140202699579551) (lf 3424599)) (node (lf 123708011454623) (lf 140200551833775) (lf 138554371571884) (lf 12214255623))) (node (node (node (lf 1155085) (lf 138550008840236) (lf 1155085) (lf 1155085)) (lf 8707709976289488486564) (lf 647239) (lf 8389533793)) (node (node (lf 46732801122309) (lf 14228676692) (lf 46732801122309) (lf 46732801122309)) (lf 103915996881045) (lf 14967087323) (lf 3391797)) (node (node (lf 981886983952629915) (lf 16912449638) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115557187765) (lf 7181475939) (lf 3514795)) (node (lf 6644129827) (lf 869299194305052832) (lf 7583965233) (lf 14362402902))) (node (node (node (lf 647199) (lf 138550545711156) (lf 647199) (lf 647199)) (lf 16040468655) (lf 5839167571) (lf 3522821)) (node (node (lf 7822122132367603810436) (lf 1695816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642841255) (lf 68725718556749) (lf 3309887)) (node (lf 8117414157133615890572) (lf 103915996946589) (lf 13208400242012121219110) (lf 3285391)) (node (lf 11611185315) (lf 55530505183301) (lf 8523800679) (lf 100065759117336))))) (node (node (node (node (node (lf 1335429) (lf 10201137176) (lf 1335429) (lf 1335429)) (lf 12148056197) (lf 55531042021381) (lf 7986667575)) (node (node (lf 1433745) (lf 12214403126) (lf 1433745) (lf 1433745)) (lf 16040452263) (lf 14430150867) (lf 3178765)) (node (node (lf 30238247673875) (lf 835656) (lf 30238247673875) (lf 30238247673875)) (lf 100617260679318) (lf 139103322218715) (lf 3547567)) (node (lf 4228112407) (lf 9298010295745849426076) (lf 7181459499) (lf 3539313))) (node (node (node (lf 13221568645) (lf 13087506460) (lf 13221568645) (lf 13221568645)) (lf 1351817) (lf 876623) (lf 2072701)) (node (node (lf 11879587985) (lf 13893058618) (lf 11879587985) (lf 11879587985)) (lf 1466419) (lf 990909030104334484) (lf 3490073)) (node (node (lf 13745439023113) (lf 16912449615) (lf 13745439023113) (lf 13745439023113)) (lf 7010609527555859234970) (lf 69825498701911) (lf 3342667)) (node (lf 35736342749209) (lf 140200686117051) (lf 62129722662989) (lf 3383707))) (node (node (node (lf 1122313) (lf 11543273516) (lf 1122313) (lf 1122313)) (lf 90673421238059478307651620) (lf 5167947789) (lf 140204511707358)) (node (node (lf 46730922074131) (lf 123158187999296) (lf 46730922074131) (lf 46730922074131)) (lf 12550824083) (lf 1745049) (lf 3227943)) (node (node (lf 1269787) (lf 139652339056726) (lf 1269787) (lf 1269787)) (lf 68723570860061) (lf 6510338141) (lf 3391835)) (node (lf 123708011454621) (lf 9371806279240076607646) (lf 62129856897071) (lf 12886007872))) (node (node (node (lf 9887797121270329483268) (lf 12080144436) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1433647) (lf 1827023) (lf 3227907)) (node (node (lf 117108525670547) (lf 819267) (lf 117108525670547) (lf 117108525670547)) (lf 103366241058964) (lf 14698569883) (lf 3359031)) (node (lf 85837127663781805736280084) (lf 103916399665309) (lf 128658095751330) (lf 3506533)) (node (lf 11476983971) (lf 1597507) (lf 1007715) (lf 835591)))) (node (node (node (node (lf 1335443) (lf 117657945423896) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 98530627489893313900199942) (lf 8523833403)) (node (node (lf 1695903) (lf 117659958689846) (lf 1695903) (lf 1695903)) (lf 62126769446959) (lf 14430134419) (lf 3244303)) (node (node (lf 47832447000599) (lf 14227767375) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 139103322218709) (lf 3211591)) (node (lf 10805829787) (lf 35738356244511) (lf 16846266603) (lf 3473779))) (node (node (node (lf 13221666949) (lf 116558702215196) (lf 13221666949) (lf 13221666949)) (lf 32438613270563) (lf 1925325) (lf 139105067180253)) (node (node (lf 82814444134824463330082835) (lf 12483067962) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187603) (lf 12618104422856248672278) (lf 3277083)) (node (node (lf 31338296188949) (lf 117661971955796) (lf 31338296188949) (lf 31338296188949)) (lf 9224218816401005428890) (lf 105784551419033653416149022) (lf 3391829)) (node (lf 35736342700049) (lf 140200686117039) (lf 68726792429613) (lf 10200743943))) (node (node (node (lf 40133852274697) (lf 13892943916) (lf 40133852274697) (lf 40133852274697)) (lf 97318390292621) (lf 15906513101) (lf 1148555359906676926)) (node (node (lf 29139004497941) (lf 138551351017536) (lf 29139004497941) (lf 29139004497941)) (lf 33538930286613) (lf 6376104027) (lf 3375405)) (node (node (lf 10404368998033204142098) (lf 138553498501216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 35738221912093) (lf 15101321437) (lf 3277151)) (node (lf 8264866511433774596240) (lf 4362592313) (lf 131407344681134) (lf 589831))) (node (node (node (lf 95118293049477) (lf 13893009460) (lf 95118293049477) (lf 95118293049477)) (lf 3154468903) (lf 62128917192777) (lf 3326211)) (node (node (lf 117108525703317) (lf 917571) (lf 117108525703317) (lf 117108525703317)) (lf 30239992635415) (lf 53332555816989) (lf 3506487)) (node (lf 88521223397517) (lf 139100906021021) (lf 1603340847750594596) (lf 3424615)) (node (lf 29140078338083) (lf 811075) (lf 811059) (lf 16912449543)))) (node (node (node (node (lf 872488965) (lf 10201464856) (lf 872488965) (lf 872488965)) (lf 12282355879) (lf 44535120453701) (lf 16980599019)) (node (node (lf 5435957261) (lf 12214730806) (lf 5435957261) (lf 5435957261)) (lf 11216124826914795126800) (lf 51132995624981) (lf 3522833)) (node (node (lf 100615582834835) (lf 15033172047) (lf 100615582834835) (lf 100615582834835)) (lf 34638576050203) (lf 121510330736797) (lf 3408201)) (node (lf 10671579287) (lf 34638576148511) (lf 16040943787) (lf 3449251))) (node (node (node (lf 73735) (lf 10469818396) (lf 73735) (lf 73735)) (lf 102816082665643) (lf 1925315) (lf 139104999932092)) (node (node (lf 14161191059) (lf 139650460008506) (lf 14161191059) (lf 14161191059)) (lf 12282405043) (lf 14430134423) (lf 3490077)) (node (node (lf 10330428900450345598996) (lf 14227996756) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 35738222026797) (lf 140202833862871) (lf 3539285)) (node (lf 88521357631641) (lf 140200551866551) (lf 138554371817676) (lf 11543830572))) (node (node (node (lf 10268778629) (lf 11543543852) (lf 10268778629) (lf 10268778629)) (lf 130304812916909) (lf 15906480269) (lf 8523751521)) (node (node (lf 46732801155093) (lf 1597519) (lf 46732801155093) (lf 46732801155093)) (lf 11363464594523139899412) (lf 6376087579) (lf 3178801)) (node (node (lf 120409073885339) (lf 16912449636) (lf 120409073885339) (lf 120409073885339)) (lf 68723570810925) (lf 15101304993) (lf 3408225)) (node (lf 2617548835) (lf 96716463925156082222497824) (lf 7584210993) (lf 14227767303))) (node (node (node (lf 918828892453707908) (lf 12080414772) (lf 918828892453707908) (lf 918828892453707908)) (lf 11879702699) (lf 123159329751244) (lf 3482023)) (node (node (lf 117108525670533) (lf 17046683715) (lf 117108525670533) (lf 117108525670533)) (lf 93696104703966975552176150) (lf 53332555767837) (lf 3440955)) (node (lf 8117414157133615939732) (lf 106115557073053) (lf 65428391780423) (lf 3391851)) (node (lf 55528894341157) (lf 1859779) (lf 2056371) (lf 85772107743256)))) (node (node (node (node (lf 4630814725) (lf 98966515908636) (lf 4630814725) (lf 4630814725)) (lf 11879637129) (lf 1477224663142154248) (lf 17114816731)) (node (node (lf 82209907429036952849055752) (lf 12482797626) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12953460909) (lf 1531274456545656852) (lf 3375385)) (node (node (lf 6715326495144419672198) (lf 835663) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 94905178115550791936065562) (lf 8265136760400524181660) (lf 3539273)) (node (lf 14966579351) (lf 96114251522628260181950494) (lf 62129722712109) (lf 3391869))) (node (node (node (lf 1122439) (lf 98967589650476) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 6241787981) (lf 8523833455)) (node (node (lf 7748434236364146507923) (lf 12885549120) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550856883) (lf 1843415) (lf 3359011)) (node (node (lf 88520954929289) (lf 14362116182) (lf 88520954929289) (lf 88520954929289)) (lf 33539064504349) (lf 8265145767599913156766) (lf 3473751)) (node (lf 88521223381137) (lf 140200551833759) (lf 1957999) (lf 12214919222))) (node (node (node (lf 24740957921293) (lf 139649520484396) (lf 24740957921293) (lf 24740957921293)) (lf 8707655931444491223180) (lf 778319) (lf 8389533761)) (node (node (lf 86321931657363) (lf 14362001475) (lf 86321931657363) (lf 86321931657363)) (lf 103366241173668) (lf 14832853203) (lf 3424565)) (node (node (lf 981886983952621714) (lf 17046683750) (lf 981886983952621714) (lf 981886983952621714)) (lf 106115557187757) (lf 6778806307) (lf 3375461)) (node (lf 87650737709102135901454371) (lf 106115624304816) (lf 13577312605488510795824) (lf 15033171975))) (node (node (node (lf 647215) (lf 139650057355316) (lf 647215) (lf 647215)) (lf 11745452199) (lf 6107603027) (lf 3547567)) (node (node (lf 7822230220957885309074) (lf 14227767368) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 105015642742935) (lf 51132995575837) (lf 3375425)) (node (lf 1302559) (lf 139100905971885) (lf 13208400238163494748198) (lf 3375473)) (node (lf 12148056227) (lf 55531042054213) (lf 8523800663) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p2293708 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e261ff87f511f2166c2ba87650cee1ccc24f8a8f12a213dc4b7883c8cf7185447c892d144e186c45b861710fe0aac53b867b121a1e2440d831301ae23444ac83ff0e6a1d9433b86e10e660b5c54381f709d6217c2da8a808e6b257c4ac855b0e6a15c42da8379053e07b4540845504c9269e2ad847d0c0612744d38a7f0e591e2630a895f0c2a21fc48684c3128e13244a8861b116e0aac30489590c06103423e83ff0ab6269c3c4878b0d0219cc38a872d0e76106c24c8545095929fe3d387888cf7185443f88f9125a289c33d859b0b6a29fc4ac885f0dc207dc33b8765153224322a4c549026d2a661ff857482f7217c0bd883c952f06cc09b4a8b81b625ae27b8a868cf7185430b861b116e23e44968a2710fe29dc4ac82ab0cf6036c41e896b0c760e0c42f81f705a21b8433b8765121a0ffc39ac85f14de16a44b1467b8c2a185c30d88b711f224b4513887f14ee2564545883d12d618ec1c1885f03ee0aac16986e30cf61cd437086770eca2a2454ac5710bda1272545c6150c2e186c45b88f9125a289c43f8a7705560b4c371867b0e6a2a2c4ac4a938a461532548c5a914dd2a2e5458951151f12fc4868947151b0ffc4f24a8b89ee127c544c3ff12192a1e1ff849e950b198c4b14a83826e04141824a8186f218ea53fc61b0c2a22dc15588f9125a289c30b85b514ee25644d5885e82f70e0c0bd4a7d81ae1272115c37910bd05ee038817b04c6051c115831e94f70dec0e0863b14f3115c0be413f827e08a253bc92d11f20ccc19f833d107a217c4b58a758b6a18ea392c215060519ae214866b0e4929ce105857e94e301c413246a78eba1a9a4c8c307060604141c4813707ae26443514a6f8ada15d42ad81f710b129b604382a3078e0f8a535c03900760bda244c509091129a606b82d88e731e9c39c4a67857e0e841954a6586ae0b42531c0b309c6056a530c1c9054a0f8a52fc35d13b11bee040839f0d221df437d4a5d832a296e0538090891312242534a5986ea270252bc3750c6d295630c863294630eb45184a53814e09f404841d385560cd416841d183a202140e94a5183ae0842527c47d095d293620e809d0835292e06b82d30be21272524c60f0635291e2b88a4593120b420e1c1c10386231a521c7a30e631e5c3984a3b853e28ea51fc60107320bd21daca3f0122054c1da832a947f08dc51f4a418b36092a390c721085128fe1d983288d6f19ec35b43bb866e22d21dcc3b90776024251ec5370c9528ee0fe8228947308e41974a378c3618844b246718ce21c9a4fcc3a313f128d614e83de9423063c195832f03262842519c299012128c630a864a945f198c4844a2d86de18da515c6150c6d28a607282e092df0b8416f80e512dd289e30b86190875289630a8a238a3228761bd8636938b0eac1ee404b907620f44e2881c80930d2419a88428033012c024801b0032007450e880694430f8450fc3af0762024250ec4c7098623fc480847d093a1ccc33b8765120a241c2ad8570939b27343b54a1b87420c1250cc2170121285e4d7849c942b0edc1824a13935e0b5a508c2810121283e1008a088d671e843594a0d8b3613ac3194a0b877e0c12504c37f05bd281e30a86328e271df43894a058c420cc2501c99b0afd271630a89c494030854160830693ff1da437282d493fb0eb432449fb931215c24fcc3a5012127de3b287850e6527d610b89f387520c224f8c21505820c024f7c7570a9909ee13d819301211ae633f86b88da71e1436949ed853a02424f5c7a10ec127a60ff82de93cf18d431d861712fd279623e849c8dbf0d64280862c8d371a6c355c79b0d551b4636886de93c70dd417049e1857a038417046d18f2e1b423abc7570e5d26764ce876093bf216c14f88cc93bb0a7c101822893b70a7c11449d985720b7a46ec8dd0029275e26388fe93ab1f644888090817f122c05f49d391aa1f444b749d1849615cc36887638f2e1d8a450c8a10f8600524e7c19b02b527363d3877e939704dc373c6e70f4e1a7a4e4c08108521a343cd8720938f0c0c183819d0241271631a86370b6625fa4e1c5190c6d270630a86348eb71d743ad47578f421d5a4dfc2bd01d20b823b7c7970edd1bc633f86f08f4b1e9c3d249bd85be0b84074896e93770adc18249b98c3617ea375c7970dd51ea63d4873d8f2e1cf24dbc4890bf51b9633f86e4936b04e44d9c6dd13631e8435049af93421b8a341c7890be5014e04080530d161e6434149ad80da099234ac0810ce21a524d5c1f705a1079e0f38218935306f40e68090934f11f42f949a5898624024d1c2ab0c5a0b4c33a87a2934319ec39a499f85560b4a4cec7a10e011e7e3d0879e93371d7c4ccc7a70ed5265e37f89958f4e1b9a4c9c0b1060d07960f2856693231e5c381498f82d6059c030814b0292263600080810cca1e6c34646698002199e3348666931715bc4c4c6e1130f1e143b24985891a12ea4c1c2a905a5260639b870587ae19fc382497f8a12145421d497d875a0edc1c2497b8f421cba4bcc085010e0f024bbc0010852199c3ca872292eb0dd431a46758cea1b7a337c0010ce219ba4b9c7a10db91b5e04082970d161e6436b497184060b7a190c36b064209824b7c1ff040e005221bc437002925b6303810f096125ae286851b087525a610785c70af9259e18683110ff5) (q (ReplayFast.packedGroup 6 0x1d763fa87708ea31edc3ae47458fa21d4221dc7d508751c863e9874488cb00d439043f3808a0fca1f3c7cb07cd079e02181e6882b119420a47478faa1d1a209c45d0825104622e8410881f1174207441387d6104a208c3eb0821103e1f5840e88771f3421d4013802610ea004c00908750046008843a802b23c400a479591ca00523c9c8f500291e4640280148f1f221400a478d917600523c5c86900291e1647080148ef723b400a4779904e00523bbc8e900291dc647c80148ebb212400a475191aa00523a3c8d900291d1646b80148e431f2400a4435886a00521f9c3f300290f9e1f3801487eb0fd400a43f787ee0052040c751010100063a880008d8f1e5436347118f2a1c42386c79b0e4119963cd86648cfb1e6433e47078f321c32057c707015d027e383809e80431c1c01046d58e0e1b5235fc7970d7d1c663cb87188d771e8435d46978f421a5a349c7a10d251a2e3d0868a8deb1e8437a466d8eba19b23a0c75d0e811c763ae871c8d331e1434c468f8f0a1a3a394c7850ee11c6e3c2871a89b71e9c26d41df8f4e077a2f9c78f0be51b0e3c885f28d831e4c2f946bf8f1a17ca35dc78b0be516263bc85888d331dec2c446978eee162226dc74509b51a4e3a384da88931ca422441df8d7e077a347c6c303bd1a2e36081de831b1aec0c640af8d3202ba04fc697013d020634980808cfb1a2c04046798d1e0202010c67d004119b633c8020800319b4000498f8686263a53dc04115b529b63018abc944f00e451343b5857e0ed2025c827009529761518a6c94230fbc53f408f811e2842029c03700a5282e1df8a0a94a7146c53d49698c0a25a2528c03714a128fe1588a3e842300ec10842138076084a204c3e9081114ce22f85328a5f117c297453188be14c2028c03700a1104e01e8412882300f4208440f807a103a23ac45b08e9045601c8114941f11a452945cf88ce297223cc2bb141d11de231847884ff118c23b41218082048208fc041023d048e020812283cf09fc0f3454188d2173a10cc04304311246233854088170fd424843f187e2102a0f2c3f703c9159e1fb85668a7f119c29f441587e61052531c2831589016e01f805a82e705cc5314b038b8a2c062ad857c95ff0eb41f14afd88fa043c257432d865a0202332c66500012bee02a82289477016451d46f98e0e1be2379c7a70de509ee053827a94670a845194af98bde15ba57bc11b06091a0e3d386828d9b053c18f46ad84720ca2338c6230651199e0a780010cce1ab2214c4290ce21b3208ec11d0609282e29c8a0b15eb17dc32544e189c21374325497f92fe0b4a579c45308aa0982578c5950c96085c577c5f706052bb65638091057e0c06020804306012b1e4538ac695d70afc574c62304760ca2573c62315cb162c3244ae380b205123bec1c707c914b6296852b13911af6040868b0f321af21e3c087010a0f1a348c20504b5148621584310a410cb63be8690864f0cb42fb832695c31384271832a95bf22b445b8527115529b604281cd14da0d7c1f24add88fa126a50cc3050606046450c4adb87c20f940ce89ec95b30eac1d4809095af036c3fb4ad5854a27b22cac64d0c9611a42ca85ce95a70ef41df809095a30a940484acf88fa12c2566c5af0b562552565c02704512b262f285e3156d2b1e3e18090859b17c4166849c958b165c11e4ac383fa08e412d4ac1890614942564abf820a12c255ec40d1577106c2568ab98e721c520a1c29f07bd016e05280230286016a55bc2d3135e126a55ac34d11a12ace0678aae8e4f1c9c2144ab181ae2abe09e8aad93660b4a555c2ab066a0b4a554c471083d2a9e180821b05c52a963118a66954711f41ff849d153727dc2b64a7f8ac2158c4bb499786220e2c15883d7132e1cd253bc5e90935290e1548a64944f042c083898c93cf0aa416a499f8682267a4e3c20b060d26f61ff8a7e92ff17c424d47618c5a290c24d46a98d52258a39ac10f0c0e0bd2354c5a512b11a8e206857e8d0308544e3467f85460a6c04846738f2e1a8a252c67f0d5105ee30a817b12a219ec262893a82f7185433d893b0fea23e42fb896302f621fc4de83750ec905ee30a895912be156c4b1890d08de2a6c40d892d0c2e23e433d893b12fe289c30d88b70c1229dc551868107f2129425e8947081a106c38b86730ec205ec39a876b86262342340c61511f224b433d893b12b2257c2ad86170c3622dc5138a771546279c1558963121a25fc2fa84a7097a03044a3868103ee217c1bc87658cc62342340c40d0c06156c33bc2d70db61b8434086770ed61d942bd85d10add1a3634680809547186c30a88b7055624b430b88f90cf624ec4bf8a270bea166c2da845110be129c0fb80c10dba15ba550c9b302792a7e2068a9d8ab615ea54dc6150cf62a3e263893a8dbb262416b417b85561b7437a82d305a2033c0f681f702f526c60cd815e8cf7185433d890c92df113c226863a8cf7185433d89588f1313ac24f47238e4610a2397c9b10e5d19ee33d86150bee25bc31882e105be03040f6878892df0ffc33d86150bee25bc3b286770e662a3c06082e1070220f4068881b0992130c4a8894709ee11f424c4a8f893e2a3c27589510c7613dc1c0883c92df0ffc33d86150bee25bc0f68a0910be258c4af85a914ff156c2b6496f8c2a0ffc2b8855b12bd) (ReplayFast.packedGroup 6 0x144c41180d117e722c42e988b297e306ac24d8bef8e5e04da5f6c6830db52cb65f6889d03da0ccc45784bf1156132423e87ff11460ffc5f788230702218c1898b2c97df12fc455847d17de034424e4bef91621ccc4c3855b0ae20ffc4514bed914e18d431d86190c2e144447a4b2d965a29a25f5c6190c6d2fa631a863b0c2e2f62257c4af162e04da5f3c2bb0d012f66453850917b12f9630a85fa97c706b409b4be18e821dca5efc50f0c6d2f762c5863497b7081c0ff88a0976b2ed43234bd98a2a23d25b0c33b16c12ac60d9831315612f5e4ca82f297ab0a141438648803b034c00e813d0d4225cc4bd82d5003e29f25dec1fb05a9007600d801d17792f4e5e887930d5b0b143564bd1858e05541954bcf8e6a2ebc3cb475781a21d5c5e6c961121625744ab85d3179712fc4a24bc981a206ac189834b026e292c3504bc7833a047a2e9c3ff0ab6180c2068aa313ca1cb439989990e3615ec2e9841a978b080c15c836505bd292e4b9897b14952f0e01680fc977f0adc1814a1b857e286a5deca1705a91d5e4a784f701a225843ab8899121625744ab846f0ab618145de83ff177e1cb4399830f0622266438d898710fa233c210856d008e16a42e8885d0afa082c4ee4bbf89ee03445df8bbc8eaf253c27b81ad01a22584485895708de2ef43ab89610a9a148c3318657119e25945e0c3ad15e12efe39b84a5035a04f409b8733130e1cb44cc892711e6242c1ff804f009a25844ae855b0c0a15b44b485710ba2289c0eb857c977b2a1c4854bbb8e521bb25dcc2b7060d2ede241848512ed2d8e086810913192d86199834d06a20d4c431884310462d84104820111422d8c15e82e0976b16fc2bd4bb386e60b825d8c56d0bda12625c9c37117252ebe3a086ee975b21541bb88329757207c1bb883e9753252c5d3c4bf12812e9640e8a290ea12e5e41b80f5172d2e8e41080f50f1d2e8615b82e2973f1c6c3994b9d875a0f825cdcad907c12e6639887630aea15b40f685ed05ce030424e4397872e0e5433c4b97906e03943bc49ad854626b25cac48109392e4e1f083e50546287a5a3c2b102162d1a5c8c7230abe19a2366c5f109021b325b0c2df05ce0af415d8b60971f0af43c84b8d86760d044324b8b88fe12625c4c7eb11de27225c3c3ad06092e161b9837110392e0e15e878e8f7b29ac3de4b8196562d444e44b7f9236239c3f189c896fb12342fd4b7b8b8215ea5a3c39705e92cee59d8b470b4e1c325bcc2b716ef0eb41814b758b4e16742b587270cde1204063849c96e724a4009800900221e4a5b8c6190f3724443cd4a058c32185c405800914092dbe08289c696db16d45b5c92500260024008801496d3082c2be4b678c2e186458347998f3221125b2c2ab15f92d8e0728b6181ea2282502c80b0c2e18645024b5f888619aa5aec375070220925adc2b705c12d661bf838110392d5e1fa83f70bf52d5638684438936110c24e466b8cd61d242824b538cca1b1226dc47f029a13cc5a684da96a30fb41f4849c969f069c0c48136969b11fc267849a9697035c55546bd8cfa1a3438486650902126c24e8443081106d635e81b496930fb41f78682968f2cec2ba84050e192d163d587290af52d0e10482e69683169c3914b3f86f22cd259ec0fd05c52cee2ce855d0add13b623f84ed09351e6e004879a967316fc3244b37870218da59ac3e507c20eac33f4b3192962cc44a04b0591822c12599c8c7097e2312598c47d162923c600488f0965f0e0c41c4b2d8dc6268453e4b2b807200dc09c4b2993d61c5a593c733130e15c2592c7690ae12c1e4378b069647162c2a04b2186060c1c0ce8b1f8162048258ec1b3035620ca58dc88b00260024008878e963311f454b84af162f1ce434f4b1581a213dc24d4b13856e0b7a588c0dd12ed1ea63d484ac961f09f42a04b0d87fe15c2388c6790e2210422a4c10f08fa1b6c37187390d4e26842a44b0b8ab615fa2a4c7970a92126a47ac00911e92c261bc88f883bf08bc2b181de91db24441bc8abd11d929fe0048a7e960f004c00880090f152c16009801100121e323ccc6370c3218ec2da85b311822af4009879891f3229c47c4afd81ae0b4a574c5a915312b6e15d820105bd1a9638d86a491f32af447c4ac58f2a28a615e8a28957b18dc31d86170c3216d40044a7f8022004c3a84a05802600443c848f98c6e18ec30b86190b6a23d60098011114123c600980110eed23b631b863b0c2e18642da879b80261e6a474c7350f2e0e24291864a91cb08b44c648e18802127a46ec8dd103a0cdc41148dd86720d3c42147538c020bca390c8e3122e1f7c4c646958d2a1d4a1f3c3e70e42263246cc2390ce2004a46bc2c715d2004246ac2a90f4e0b4c45dc9730dd113a631284e8910b0afc1db8a0490d30b1c162843488a3114c22884a690930afc1db88278c420ca2402c05501511f561af829b05461f364fc809102a60c9a0acc4e30c4a05643e4c2c5065d1ece2fc84a68f4f0aa417a47a185520bca0acc625086a0564163832e82b3056421a479b80221e123ccc0110f190ed61b583b4809720b4025408f8112023a3cbc60715f900563f680148f2b1f843ca47938fe21e4a3c8c7b10f211e3e3df878e8f1b1f1c3c6478b8f761e2a3c2c7d911b91dee3ee87848ef31fa43bd47778f661de23b8c7e50eed))) (q (q (ReplayFast.packedGroup 6 0x2082647c4eb0c6d3236329894c99172f9c3c94c89918a0a444294c8791860a444284c8591960a4442c4c8391920a4442b4c8186c230d41ee4c7f85820b0c3c64c7d90fe0c3c44d4c7b91a20c4444d4c79911a0c3c4384c7790ea0c3c4484c758626230a639c3a107bd31c632b889698df1694636c55b0add31ae4b387fc960717f45814c69919a0c4c43d476b8ed621fa633c313119d3196462831310e5318e447830f10e531861be82e698a33144629888298a30c4c628478b8f160c4c3c64c5f88d2119c3234c5d8122287c1f181950c95316e44b830f10f5316632b88c698af073c1f14c5585620e6417d4c5390ca0c3c4004c5192ce2182627c32d0d5e27240a78611063931360cb81209897034c026813c8a6b14d430f864a9893140456e4c4792a2253c622c6511299310e330866312c1310606d80cf10192df64ac890d12762a2c43f48f1905a23c252dc18f14b5261645b8347107907ae140828503d5130630f8b7c886b0d0c18e43f3886a1dec1f980411309047e21d801100260fd41f9877b0a6e12ec260811e8593004c008800908760b245ab4c3f893a17b42b64b918aba2e4261ec2a5053a2b640488c3b82320c22136c26d04d615f261cc2d10bde15c261bc1f30cd130d60e281b9012101d60bb817508aa01d2607c17b0c6d30360e083e4980727f45fac3ad07c20f7c0c88a0e914b137427088a50c8d22ae2068b288207040c45a88b3180622c445788a3181e197445488ad17ea30344554c33853e2e4c101837105be0b9c1ef82bb00b60ebc618c2190451303e08188b5181e22ca606c103116a12fc60688b2985f0a9414e8a1f07c2173c2ca49b5821e0aa406b89b515f930b620684b298570ebc4d44c29821e1294378813b03021cd2613c605021e103461384b10be217b417b8bbb977615fa613c6050e861cfc378872905ee17bc2bf4c258be212c2611c605021e10345674c2193d615b260fc0c701aa199260ec0c30cd1306e39c8ace965315b4594841a9807040c45a8c03116530664bd8498982f0ffc55d45258a5214944e44c158e521cca609c9991823148c5da4c0f898a303257ac61d0c3e14fc2a0864c832306440ca8af4939707140dc8ad91395303632e88ac9817192c604c4b9060929ce4cc8a73060d2da62df8b6897670adc5d94c07957210725cfcb9f08413016206841e953b17f42e28a9c953f17fc2e28a9e980716944574af595ea0c12504cbe10965272e33f83de8f4f272c3d3468784062822032c67d0d0e01924e3c2a7138d2ffe23e84ac97d3106c2bd8bd993321c525a0c59d16812b962568adf8bda15ea536c5ed0ae528864cc857a8207040c45949ed955a04da2c2c2a901ae152457e41038b0a22b408186631139264e29186468e171024337870a91f318642848636913f23e442141038206264c44f8be9116616144568657116e05ec31b850917b2162c3238649076214fa4e6c9cd0af5227e0818585113e132a4c9c8b3116216144f68615132527b64568657116d264e08188ab0c06227c3ff837b10460dd443180cf06f2210c19988af114607dc2d4855b081a15bc3af876913321b942bd82d90b7e0c3c4fe8880914b0ebc2a0489f820622ac26388a908fa228c2c288ad115e22cc458855b07fe11bc301840d083629b438a852315be266430a8bb48207040c26187fe8207227c25e88a90206166c4578993116622042d4830f1086218c1b882030f8718d42fb82de8207227c25e88a90f861614456899311662204187886306ea040a3e1c8a3097a22a445788b311621f0c3b189bc8f871d644518585115a11bc32b88b70cf61f0c41181ad09ee1534291864b0c8e0ebc59147c3914e1f0c1bd86370a1a146c60088f5143e2b9244fc585115a229c3e1889f114a22bc45988a3116212f4454899311022ffc60188231802195c45b8a21143e27b2601c60507fe156c06881ad09ee2a1c39687370e662664252898712d204f409b856d009e013451385d1041a15f25ffc37506f60de4431882310860aa406b84f703ee0b544d78a86932722bc45183ff1162156c2c288ad17fe264c4318c0306f60de4411884309ee07dc5938a8698072ffc45788a307fe22c42ad8585115a22cc45387c31736208c27b8a870e66261c2b6859b0207195c4e088b681ff03fc0028102973730045cd8ad913db06e44f683de980307145edc2a507c9264e1ba8b13056e2d6c10e899317b52ffe06080d710c60dd45ad4bfd89ee2fce23e849b161312b43e0c97b0e75161645784bf1156131445488a317fa22bc2c28bf30f82210c2d488b28f83229c58483790a22141c3e0863497f31d043714bf3914e186430b88f50a222fcc5fc863a97fb2fd44584bf3898a22a42c2837506f6218c41180db097e22ac4518bf3115d2fee06b88d497f3166c25f88ab098a22a445788b117ea228a5fbc9f7093116164588585098a22a425f88ab0b36228c4578bf5881a180c23e855b07fe2a8c2b6875f0ece1ce438e84b1083a049c26487fe965b07dc16c47c18b6623d22c2c585098a22a22c2cb2d115e229c25f88ab08fa13243ff88a307fe2fd431985f70c3219ec30b88f5087a161424e8a7d01820b8c431458587fe12fc455847d0f82227c45288b10e66261c38d872d13321ce42ff855b081a15b4256857b149a16142e5852c97eb228c25f88ab115e) (ReplayFast.packedGroup 6 0x89c1818307077e01040908ad3017617ec2b3842f0872164c03b86470aa614fa014c2b7195a185462f82dd077e2c7c1838043042a088c1108ad30e3e2d5c07d80290996154c32385410872164c20585fa8aa715542a980a88e3f185407480b7099617ec2b385930b1a191c17dc54f0c650b7615b8cad13760b6e2ca819f163d057605f82cf1216257463388cf196205744a284bf0cc6253a0aec2b705b60b8c10e8203060e2174082815c85b712a43f880c10ba624e407480fb1915057620686030b52198c4a784c5127204d64de8acf02471d043b340bf859e2b444e68389075e0ec41d3810318ae1fbc49388f30fe224a4485895d1132287c2ad830f0562024c152887d199a20ec3ab8939097a13144a2894f081a043c6688135008e0574091820b017e08a20aec60517760bea09ac1ad08de043c2068605180a1c5438f89950e72266425282fb12da12cc4b48135041a121429480cd131902fe0ff820705ba0b6c3c980bf02ba10e430f8567136d334615283e513d226fc05282190f26081c1144ccd86e6300262bc61518be315c2ec86370c6a00fc02180830fa21efc3f484eb0b36114c18787bb13ba16ec21c858b0c8e148c2a7853f0fc212f423789d507fe26f45cc87670eb21c742a681330841315e30a833306f60de41ba8c5718ee3334187886b10f2207c237855b0c0a3344094813101a221c425e8c63081a335660287150e7226646674cd1861e20fc2d48c77035a21e4302855b10da1ee4433861519a226f443884bd18c6103466987730af616fc323853f085a10e428485bb0c65334e087840d0b52181423786a70e3a1d0409a841b12da12cc02683fd0a4631b432381f10a82160c5db4cd18c0a156c187875f0ece1ce44cc89a112d621c425e8c63081a043c667c57b0966264e2df8992999b218444a882110820aac0678ccb8b5207dc36e8c6c98af131425f8c7918c6315c18780d71993221c2e9889498af21ac5eec879103e2dce06885d2939b2b4416789cd053a0f7c1f18b730c2a0dec325855518ad2dce14e83df059e2264187887d06e6315c41d84c50eae24e24e6cbdd0c7a2734304817b146e187430f87ef124e23cc494890b12ba2264081854116e6156c302830f0562193421e887d0a4630cc42e85a919922514206810f198e12cc2e085c70e861cec39f87390df227ac38d87290eaa26f42bf893905d613144a7853f08de05fc0ca841f07c2013c099833313921534269831c999324a466449cd97ba317c32586490a4616fc2a0842f0872162c4e6890b12ba22642ad8cc7128a332625e853d127202443ab82a5107630d41f14cc78c0a10340878a090af5273662f85d90c660dec1bc83750a9e147c63b84bd0a7e318c0428c5d0516331c1878887112a2104237855b0c062732663c86b10f2218441f846f0ab618144e6c40d0b5227342ef4bdd81161efc3f8830f0c2a1eec324837517ba1502568c3ad15a233060208af580860c22568c3ad198e16542338ad115ea30d466083e2998f0eb404689f5195a17dc161864b09720482568c4bf15a202344fa8cad198b0b0c0904ad1875a165423385550a722b4457f4af5875a315c2ca846715e9315e043808d053a315a57ac3ad0b2a2bd4660c2a504420244604c19f06112bd61d6859507c6064404880a1198217dc6048af499830eb41f1819107be16544fe8541085e10e42c585970a7e12f425c851f13760c141848633057e087412f8386985719744814bb18c5a1e8c398876317612ed61ab81f705ad2e3e32f88008ba330bc1ef8c2b07c90b3e409880710161ec440b88150ba20ccc1678b8f1022198c32e88010bb220625c7c55b098a12fc406880f15462ed42d28818859f0ccc06082cf171e1fea2e8c8071982174440c4bb5881a180c23e83ff0c2a156c551849d0b361cb431989990a9e2ed22ecc615185e270431b83e507be114c2ab8cc68ba3185440a88171026202c3d885d11022198c40085d9198a30bc4e0863707ca0f7c2298cc783260e9c50f83ad1802331c45285bb18660b22663c4530872162c28f8647097a14fa662c81108de18542ad837506f60de41b187fb0fee1fe408181f7055631b43af876913321b9416b80c1188212f44078603081a2ca42bd83f90b7e1224661c6490c8e068429f45d98b3616a431a83790ff117462ad84c5097e203440783ff0c06103465f85d10bb22fa265fc3ff0ab632fc4de4cc1902620542ad8817100e169432e8811098a12fc406880f07fe26f4301840d197f1d7c59489990baa15ea5f0cbe10af532f62458cbb0bf20b8a65dc1ff040e0fd2633cc6710f932e60058003001a1e2a65bc04100860c1a65ac347104932ce15e80e505c532c644c8311119d32be45e8311110d32b610b83bd060532ae45e831310d532a65f084b08d030b04340472585821c92653c8750626231a640c65d12c5313632e8898817302e46264c7598ea21c2552c8790626232a3e6c2bf07420d841828303042e0854640829f054a02443e68197154a08f2652c877062623225c7c2e705c207fc1038b8e994707fc103875c93d30aec4f44ca181ea325a64fc4390a3d327627584f716ba18da64dc77101ca20d264cc61b05720da41954c9590420e045d1ca29192a0aec3c78ba3192f081c1734c95904228a416f82e103fe2e8a649c65b1035324627584f7166e)) (q (ReplayFast.packedGroup 6 0x27940948ace859f3144635880083432324188889280ab015440c40bf92f625aa02ac30f113100a605f8055059e1fb4492896100521764568837518b500a602a80bf12c20b3c4668c69062200a444b40bf80aa02fc0d088cd03a319844a641a185ba02fc02a82cf15a225343f68925121225540d08c330206216c30685af068a07444a184bd126e13d4175c3ff176107463f689250342040c619885b068a25542d78897056218344ad86050ab6248c3f588ef081a043c38f868b0a8e15b42b783fd080607b45db81d104620dcc41c84fb0c5a1e74379899906360bac2bf45478ebe1d8c39c87a30966151c31640bf80aa0b3c05f85d1097e2b443f6892512122554262895b1286225c61989370ab6308c42d83ff0e7616bc61045d1817e0b7602a82cf15a2316a05fc055059e31a4167805512aa12fc4668909098a256c4a18311126e156c301840d112e0ffc15b80bf1742030416e89e5077e1cb458f8a72817f07b410e8571060e1d7c0828c1a80ab015405f85d112fb197c4644969906a03d464d45d1817e01542e884bf0bb9174602a80bf0ba21f6626285dc8eb318841db86488bbb197432f88c68ba3015405f85d10cbe22f22e8c2cf017e01542e8865f118517462e8865f118917462d287590cbe232a2a9c8cb0622225205fc055059e2b4405f85a50bba131425f89690aa625f43ec85d1124224443ac89148fb31fa43ec87590fb925f647e87d10ba125a663c8c6312d21d64443830f10d525a643c830f11291d664de86030ba610343af81291835154e19985a506e20dcc1ae81030c1a1d642508831104220dc417810f081a11f430182b10ab61c7a250c60d0b4a154c3168501111a24bc428893511b61f5c48784a08aa716943d18969111a24bc428893511b61f5c487855292d31d8c39883ff01a230fa3acc8ff1202057441445dd817e177461541d193d230bc0e883e5010e029461845dd8cba246463b889112961f8461988550342040c2ee883306e630040e841a186ba0e9c0d045dd86b61f7c48b88e30b4a1834250893d097a24c4281c3ff0a022ec2250c2b10c1a0d6c2ad86050b4a043c20685530c5a140c38f868b0bba12842c48bb68bbb100c0fc8061165217744e8468b8562156c302820d045e07c42bf868b0ed91c7e25886c38e821b0a2c4c5c104621622250c76f09421afa2a9c40d056218342ad86050b4a1e743d189990d061d8c2bf857b18de15b410685c103f20ff45db44a196f62eda0e8ca1f034330bc1ef412f87ca0f7c1d78c34817f1f9448e8893061e21dc61988570b5604bc61783e507be0ebc4d480be825f0ccc1b9835d106a040c306812f127e19744a484c51266057623e850101a21d82097c4bf017f19744a44055859e01543f2891d12ae02fc56885d911260dd41878876817f01544ab82cf194a23241888893005300a425f84bd03a201da02ac2cf017e057402a8c51195e04bc099871f1196220c301840d021e068446384c504ae0ffc2e98acf0262301a0d0c8cb081a180c2ad86150a8611bc26584a10aa6068432586470b7e0a242bd85410eda1dcc2c589eb0c6a232c45f87c5117218541bf8b5d108a06b466941a18a4614fc66381a116711c7e09781330622225464a8b73111a131433184888aa710b421c85090c6e18cc1bf85ba89431034301812902623352099c8c50622223a097c615097e12f403b852304ae12240978c9106223272097c46f025e04c409989ef150d04be23783ff08f6108409787190eb21532244c8910622231a23dc3ff08de2e7c5434257911a0c4446140778c2a192c323828904ad015630a82cf00aa01dc15b8029195a12fc25e81d10c8e095e2a0842f0872162c31986350702147a0e8c4bd097e0adc30a84b90a7612d418385fb042a08742b38b13085e16341c0851f0c6501de30a8cab154a31942ad84bf097a329c63a846f07fe01dc2108131026607442cd89bd0ed21d9c37289a112d6127454385f109d618dc33182238666219441282d703ee0e0c42241d187fe11bc30a86330c6a13ac54387330e62261c3ac856d0a9a16a429186630c96191c42283bd0a820e0c05dc42f193d01de1ff871712f627ac2b6859b0c6613ac54380d70cc6219202ac615059e12a40148cab154a156c301840d00aa148c1118077194e132c060846f094618dc31983330b3602ec25984ad007211ec1f687150e2e2ca44cc89eb07fa100c2bd857f18da11842e081d7176d02ee653846f081a180c2ad84a905d21d0c39f86e50e361ca4602841b0af615fc1f483fd0b7e11842e085c70416192405d8663076e14fc4328103099a0aac16b870d0d8a294202ac2cf095200a46558aa5081a180c2ad8cb90c2a317c3258647077a2b4c2df85410af610bc2c9858b0eda1dcc319863512f61c743a082570bf60b04161843700aa11ec5678c75098a146413f897d03a20a8403580a888f704b40948c050ba611bc63a84c5194d095e275847b094212c463a8129093501de16784a9005232ac552840d0c06156c30a85230446329c2378077041615fc3b9871d0e82301409684b280ef185405d80768447148c2068603098a153c63a863308fa166c2568123137901de26580770a7d02ee1df8c0880ef10b421c8509091218dc31983f10b76095c1028aca8053185462f82b70d0e00a417082e30702087411281ff040e) (ReplayFast.packedGroup 6 0x209419f81028d5b0cd408182bf0c4e28dc19983010d5a189c199834906960cd40818a3706522444570891511ae298c324885e91af0f6c57588d700122d5a48acc770a3620f2488c627146e18da47ec88b15f9230619e82d6914f035c1898a96911726bc56843b986de0ee2437c59b1535213e4c3856c905b17f42ff8941097e252c405c65712b513a656883ff1535123624684e88d3726bc57e41158156053c34d81148efb13ac2f185e5098a12fc289892f1062035c1a58ab68c9f2f2c4a745c3926a20dc06b834b159116f64a084bd1269119e28c85090a2a23c2231c2bf060d0f6e2de89250c9e0f6c2e1891487b716f449283db099232ba1edc3db125224842de892508c6119c405891d11fa195c48c8cb1105a2dcc26289108e8f27ac16e45c3924a170c2de469986c618d2327c6591181170e25f8cae8b7b0f6c494892d0c2a2b0a290c40d16f511a62e1869888670d544c1442b840e335a1edc9250ca20f6c19984331182119c234892d08560d041a2864710de213c2fb897087b724841ed886f0866230449285bd125a193c66883891116181432e8919097e1324262891510162444250c10f17cd0f6e29081ff040e1d1c101891d086623044928651125a10ac668822511fa19741ed89190efa27844df84bf105a12844054521924a291416f88a707b710cc46089250c9e0f6c1ec865d123213142904a45924a119c23485f70ca22912453c6511259193e23384690c9916f63288924885710ac49644338cbe2492218c40d095910ae21984310856229c23384690b7a0e9c3274b0d961a0caa66dc1c107b9336615882f299af03c4173452188c6119c2ac83e506ea0dcc2904ab3835a2aca66ac36905c1334e10182e68ea70ac43a94bb381f22eca5e1c37516262f0c5ad4cd188ce11a46684a038ab6103450189bc99a30eb43264ccd83ae1762368c6d1048d074e4c481d29973146c28680129963071c2898558995f195c48c4a2d8c3628b2655c5130c6d2b0e2348467148b191c4964a398cc6252a46cc2dd03ee29123e4c663112116661b08c0113f206821e2c2a9061a0b4213dc187026d098e51989630caa233211cc93301ae204a0f5c7c906d6003411c81eb0b322b0c13d81fd078a098c0a988d88b330dac11c81eb0b320c9a3e4c36b001a001c51c823903d6004c2cc87c8994f153c3234ca587fe221a645cc8b194a258a4d9c9b3026d3296313865d188d327e2ff88729467197c32888d091b3114c0bc41eb801a001c51c836b00e207ac46c459982a60f160068a3315850ee630d89c284b30aa439a41eb847200340038a3906d60b14038806d002627e41dc85650f92188c0cc83b5078a07ac14482590b31327646388cd1937195c4684c918b6a16cc0094c8b8ca6311a63dc98905b131de30a8c758c6a114c31b475387321d4a635c2b905c1319e2848515163528e61b581570c4a21a451c449b81ae126a5d1c1611745209e1d3882687470e8c1934c658a2619ec31b4beb97d62c6a62fc28504512e0e15d8b8285d716bc17547c98c461f2262ec23704b5315e3128157065519c62c8867080d30714034817c98ab143431b469d865a1a7408a46e78dce0bd2629ca2913d232843c94c5187120e2c325862102050be609d86e705f130c627b80db08fa2ada274c15709d1306e0bd85090c652fee3018c1a97e303445f846cd88fe1b320d8c04f036113ee30184fa914b187c4524be7861e2fea2c2c30f0b092d460068be696970c4c5a545bd8c42187430f88a68b7316e421785bc8d7b2d4435e4b6398be3172111cb5d04451b362f486cc8bb30fa42ec48a5887222924e5c37713951e9e18787a68a4b117c292452d80722d8a26dc45f0a59119630984da87cf11941f34c07861a301a56fc60315bd2f9e0078be697a70dac5e94bb787da2eda5c4c9231711236616288d88d03003434049b5861e26d20c8c3bf0321077e15981de94a30a845284bab8c023152099c125026526b61bb89ac970b29fc42d408f810a023a4b3c96718a52db65c28baa94ff16cc5b648f5909e29fa453c8a711e91056022841498570dac0be817700de05543ae4459925a002422c4c2186e6094a360c7350de21b025f8c50117e130662758498982b156c23e840d07fe15fc238cc150939107e60c8716836311c40d8841f0d4b1a9409d4c1b881a1d7c3b3873915f61c7425885c1083611b45db4c0984760cba603c335071623525ddc5b30c692e7e0878be296f711bc20d4b39880607ec2b84459925a004c008875c84a728a44f48ca10eb900c6035800500620094129824d04aa0cac054845902e2056a586c3a3065e078c11e4afb881a2b7e39c899915be12c2568c0d715970ffc24e4a7387420afc1814a51840a2bea2a9c3a10c36154a08ecad9023a02421d9c2bf042e0ecc18149b7973e12622a9c363057e299c05c830489130dec28d863a85bb07dc2d48c6c84af0dec5cd414386f2050a0d0c3df07c20a7461a4133805232bc63d89b70aa606840998657091104ce2fe84bf02662a7c20682dd098a095a16ec3ff05b927be068896a93a327dc54c49cd86d227a24dbc89706222332340c00f0d012636247811b09751e762ad8b0c8d47156c35145d987fa100c4bb45d18ab60ffc6118547824615c227dc40d07fe156c16e857e833b0c1c0ce830285bb1db43b9897b0e82)))) (q (q (q (ReplayFast.packedGroup 6 0x1454522c50908b1123e24785fa946f002400880130ef52856008800900261e5247ec011002600243bc484980121e52416c2bf14291df631082bf0bf5170e32f81d089d3197c4b144ab92aa2b4448443b58cbe24da115cc43129d012e4168125009608ac2e1877d18660ed425f88c71296181444880a7066600a451b43b5905a0494255882d0456170c66f804b19de30d41da83330efa33ec61985e30bca23f21dac3ad173a1554325864d0bee2baa115c125076a00a4092882d076a12ac25e84e9045625943548848895700a468243b584560ed42f185e50956291425e8ab501ae2b2457e84f50dc6255c4d08ad0956b24dc559c65d1271291611585339922197467144ab948a242c47f80d709ea2b22115c3b50a8620b409285e302f608ac0148ce719ee12ac25e8ab50dc62684299837b0ade33d45688cf08adf0eb44fe864b097214ec4fa8541085e162c28f8a068a6720b40bd85e30c6e2bd4275849b19e912ae2a181250bc217942658ce319a211bc2558379187a16a40fb8ac2895720b40bd85e10bca18d431b89c30b3613ac67680cf035a2acc1698037009a1b8c37086a70d6e1d6c4c3813702ce15342b6856f0156060c25584d707d207cc332874b0a6533de673822b024a00a41da804b0bc633bc46484bd1186222c55a4ce78456049401483b5009622f45228ce719d52ace2f28ab299cf241c47f860501ae2b2444384f7014e0dec4144bf586f633b2522c4bd19d508ae416817b009623444af8603128e12f4486884912c625642cd85a9045618d21dac04b105a0ed467385431a060ccc13c80a719ee0d041ac83570206291431083a717a216641ef8003001a0a7c3a84279919a047632e88ce814f0eb45ce83df014e2bd42fb8cb7060609e408e4af5875a27f43258bf509722bd2681c33319de32441a08359020633b431083a70c9619241ef83e104fa06e42a084390a7d339e19987f511a225944af892106b2181441e889b1397272c59a4849905a178c68144e9805224321dac82d00962124673817b066618d42cd863718ea150c2f185e1076a340c452851f1a0e33d42748cf09a0f27f412b858b0875340e4af895912762a5e4de89f715a121264248a9699cf0ccc025882d024a12f43568cef19da0cfc081855318690ed6199882d02f618dc63a854300960ed445e890d120e2294302851f110e1f445cd4aeb996e2fd21dac82d121a012c45e8333024a12f467383ad173a0f7c0c880a7039e1ab4485834106ae040c575884b0c42022c1da46ad82f6270a025c5e30bca0c4c356804b0efa30cc51b84bf19f623f647e8cd0946f178c2f289310d3628da619c903097e33aa51bc93115a225223bec4bd098a337a2e1c95112be12fc681404b8d5a0d340258c330c9d012e41686ad06660d341a4834b066a040c51b804b0626178c31a86370b3613ac6838d0b09361ccc4c38d0d0efa144c30185c29a1b25244de894a9a1724c4289882e9a0f0ccc416834d066a040c51b863706961ab448185131051302e4a885131079012e262804b1386253a356cc431a161ab45178d070626178c55a86e30cc626844aa8ad1126d2ad630a85e515fa0b4c1688933019e07dc4178851070618d463b89298c6e16cc286879a8d5b150c0928d0b0996341c1e4834d066a2ad408186ad19ee0afc1db8c0a8d5b24a41e48d07156a0ccc685882d0bc618d431b859b09d61ab424d8733130e198c4ad89bd12a91ab619a8103069233d4356885092530cd408183c91a0e2ad41a4834d105a242c42589290d5b0edc3564d0b897a34263318ce29a0f20b45424cff89d633fa682c95f1a07180c4a34d018cbe253267fc59b140d33f630a864699f724d467cc603125d33de4ae8605113133d64468605126933ce302889699e3254c3028892997314545824c35986a32e2677c8c50c06232a676c8310c0620da675c90719d3180c4804ce7910e181c4804ce5802210ec0048b5699c7256c670c6031285337e4a58cdd8c0624f2668c93f0c06254a61ac605186932e644a8607128132c644b8607128532be44b860512b532466198944987b214c3018858986b180c4474c338c0625721edc3db197116661ed859883d70f6c0f54ad587b62b52617c3db192104be1ed812e94b70f6c52d4bcb87b630f20d0c3db0341095e1ed8256823f0f6c08f42c987b60b223e6c3db0f9904761ed811c97370f6c5cd4b9387b630ca4e5c3db13952e361ed8c2e967f0f6c61a4b3587b62cd2579c3db17252bb61ed8b3e80130f6c004401187b6004255ec3db157919fe1ed867e8fab0f6c3ea401387b6004a56cc3db15b12b4e1ed8ad2943f0f6c50f4a7b87b629ea50cc3db14312bae1ed8aec93530f6c4d443b587b60ed24fcc3db13f102461ed80909587262c1684ab5859618543108103066a2e344674a9b92ba0d34465492987b60ccc1658c770c6e18d42d98a9b0a1a24a41644a9b948a0d2c54bc8830c0a232a522c8210c0a20da496c663106524a61ed86350b6618dc0f58cab0a1a2c14004801114fe198c3ca49258a1a16cc22c492190be0d5c4b2415f82ea05f4271815e923b01c412d8af3005a05f248ccab512c924561ed8ae10022002421d8b56922318dc63a86351956141c47885b31039212619988d10c2a31dc31b863512222c142d98591108a212419e81029223138428683b711af) (ReplayFast.packedGroup 6 0x3445f78a8c995319644ad463f8caa18fc6c14c95870232aa31fcae1097e18fc5f04bd99a96361a378c58d0acd18fe31f85471a5a2f6464a810f184617443a181ed0de231ac51f8102992b225c64a80d108e118fe31f8be18cb2242231fc55b1a5a10345ec8d530c8218fc5f08d7c97b3103423e83ff10f62f6454f8471024e32a26a9c47d07fe156c55f89c701821d7c6a98ba0957f11f4546872d138f103439c8abf138d36461548afc8d8f1b1c1084d8f8666237453a8d671b1b18dc6c686349acf185c30c88f094eb144453a4d05866636246828d8697b321ec4398a9f081a2f62488c3351ace0ccc1a58349122136362d9850711e1361e41f83150c36324c44f8c750b66361a6c5c81f1b13144c5164d878a0e2c1a6a2c83b01ca3512634c31b03b6084a604c62517a12c9660486230021008603081f9009a008459245478792151c6c1865918d1151e1e48d8302662b8425f8659056e04944ad89091286255420683ff0ab613ec1058307164204145d08acf03da151a32ac6550cb225826c2c5d312ad360e32c881709922b826c0c46512ed271e4cc855b1616271c3414d7f930e2ba2630c20318c135f623e84309af700b405880fc937326e46358cd5016e00b41fa4d798b4a26f226cc2070eed054626c848102a135de1588102996720ec65982e713d235166bb883a98d70ae46a24c5386ce314a34ec37d05be0b84514802d04021e4a01cc0390d392d86199835106a631ac5b082df005a2f144f48ba48d671acc3504d7781ea1e4a1e1c2b70c360da464c83c306512b164f48ca115892d7e5af8a769aeb081c0ff80149ae72f1411e43c396b602cc1e14d7193d235c400a43c396260f0c01681e316ad35c607288389adf27a417382e1040e080c15e875085f300e401b803b05f135b600b8064913f18dc30d889e9ad70adc3434d698cc621ea246c50d0919359e30d81029acb16d45824d3d90020b2c32b8c688d571aac346414f88fe12040a74ae18cb634f236bc63718ea1b5a282c44309a6141236bcae10a3d09ae13586d69ac7146c6b0c5b50c71032e15780ca87db0fb41f488db14fa200a630c0ed18c1335e4f489e11946335c3ae4c9d993a23446afca8512a135764f4842b13c21e5264ecc9d1a7a231a635c33318d62d82248c195092129b63d187630e6229b424c4bbd878a07dc4aa4a1783ae084a06ec0dd080e285c5de4d5781ba101c5de89af093d032e0658d56977b03745de4b9581962e526acc3291ab20cba6adc85d0676210a20fc3ff083e106a6acc19902b530261638155181200426abc481156d0b9610482e495eb142457a4d5581b6260a66ac2b919a9354e0f6857093730ae44dc484f8e66179c4274d5190ae0ffc4254d4f840a1d72231ca4f08c53536161879488c712cc20688fe8787010402180890116330423183c2958717ac2f38ac294131a8c2068a089a970db441f4d498cae20e26a3c65710b532e62848cb889cf139c2054d1982a634626a2c36905bd350e233882e9a832a144684bd997b2107269fc1fd04520a64150809088e311f41ff8471153d34f632c894c9a77252454f894c9a732a7c39485f2993b196c64e4bfd81b62ff269bc657126d34d633189429a67195c43d4d3186720cd440f4d2f8cae0052696c659128534ae0ff82070f29349e0758d269a53199436282109a4f037c3ca4d2583fe081c3c64d2383fe081c3c24d2183fe081c3bd4d1f80ae03ac68f41bf80b206fc0a24d1f828a34260db8d0895933304564830897ef156c1ff8bf70ae1324e30d8c929a3b131c417497f92e625ec4bf4d1b898e24ba68cc1b702e9344628d84589a1f20dc20688289a0b0d3c40f4cf5869620720afc15f033205d266fc4f701b62b7264fc3830d591c4622e8710987b00e401e8acf0fb52fd606f80eb0ef51c1e07480fb16ad15be0258c9f10fd14ce0fb8854882300240098d0e814f07240dd80908097104405384c90822029c2618cdf0a66029c2618cdf009633d42638cfb19d6178430a856f19a20ffc6828733130e15b42b8859b03ee27041bc8c3c8adf13ac27b8bf50c6d029e0258707097e012c3838d11097a33d440880a7102e197440c861506f615ba67accf5098633da68bc5b5140934564b185ff1285344e30f853b0c8d1046208804b186a130c688c7fd0c0a2052687c0110f2134260df809099cb002400880130ee1324e1b68634823f002408f4a4790aa16cc50a45e58c2a19222f1c46f165110466498a470986291c25e804b0bca20040148813101a201c25f83ff1022198440c861519ca178c20882d303ee31043fc87f7070618dc63b86350a1a16cc617801100121e42523c04b0e0e13246778d0919bd178e2f185e10dc61b844d08987093233fc2b64a19996e2b4c50c4709871216fc291864c8e0f203c3018814882317842f28a468813102420887070e11341e32f88969a0b178c1ff84989927324c46885fd1195324e64984c9009633d2649ccf70986012c64988109a070d2c1a489258c6e31d431a883d124a217a672c33306960d2419a87f70ff21ffc0f5861b057e18dc63a86350a1a16cc6724cf79a0a17f42ff894099eb206c2fe881491af235c1a58335104533c630a8c0299cf143428d8b1a822b060c08a47cd8f9a010c5394c33931215ca57ac51514292bae1db82bf06152b2610b8090956b)) (q (ReplayFast.packedGroup 6 0xadc6d842e580022264000838b116a0ae420c810f09520e24249864b0a461e5c3a184a516be20ec1b381e905ca2f4a48ac4bf129d0f6e1ed838b071219642498125122a19ec5418873111e2c5e15b89bb09960c0c5ea8dae9507196448a867b07b60e2451e8a83161335a443a4a8387120e2c5414b078c96192431a853b0b1629fc2dd401180222ff2541c6590cf62a0c6ad86590cf628f43e44a838cb219ec6ad8896922b00044a28001097e08aa035c06b04bd12764a28a3d129d0f6e1ed800108320e2424e8873147a1df63318874891b14ec24646fd98ee18d45738b06893b040c1ed849d0dfa1c86331893c8dfb0ae4000841907121bf41b484e88dfb1274000822a893b000420c8389147a0ae44a2836918ea18d431b83290b2212721edc389000210641ed896110f6250c459836905722d5a37dc4f702cd13a6194864b0c9231d431b853b0b2e1bea1edc389000213a420c849312c221ec44b894311660da415c83290bca31dc62886370b2e245429d83da8df7004c48a43db87b6147a274c419167912762838a368833185431088b48813082c60a40018cb200042744007824a00a2000c65f03a21c841c480070626035c1ea80010bee1884081830196961b8c3538a82803f197c25f894280031c841c483d50cbe001c06b83130096192c2918b3d08fa12bc08286fd07121c84003834d0cbe2cf4189864b0a46012c06b83d508fa12bc08481250926007c0c584e7147a0ba432c83011b5a1d0c39d86e512f629a457e8b4b00021272180c3890e42001c1a6865f167a0c4c32585230096035c1ea847d095e0424082818b09ce14e432c83010c1a2d2c1558bed0db61b8c5578ab7003a1ce44d084f109fa2e445ff849d14221064204430185d20e2408186fb057e2bac049830117aa024237ec38d105a040a1cfc45f1b59007e02583eb16120fb2000c2ad073e007c00086fc89cf12a461e8b171655062e0c5818684f7165c2c9888509ce1df2043c087195a33145644181830209ea3e0ca8d0f82334a003c0071b6b197c43d4db3820a20b2390c7210716341a390c65f1b6607422becd910dc61a9c36d89990552035c025813705e2041c2be85ed0ac600743904db38cbe36ca0c3c181030e12ba62bc91318ad36ce0818db50c4236ca6dcc0d71b2236de08789b28da307dc3688a689b6b001c1a6887a9b67001c1e48125059e0e2443d8897147a035c62889431306148c36d87390f2d001e00383318792098a003c331000e0e24081838b0cc2197c4a685f7024a36ca397c72f15b936ce44b89bb097e0c0c6d8ccad1b5f165410e8539163e2e826d6c45d17fe244a198c3c904c6001c081838b0712049432f864b112e0adc4dd8d5b033e0cc26b9c2071741356e4dd84b90c950cc658f8303043a2e82003c6590cbe36b41e4826307aa0f3432f866105720e2424981251ab635cc1b2864b0c92001c0078a630662051c6d780d10a02059c35a873115ba253459eca3d1285001e15c89cf0662298c00381e31679273e27289ce9ae70ae419583290c961924272819b0506165c0ad800f1ae5356e1c481611b6209046ad4db185720d9c194864913d2298a172c0f505c9315e46f87db139107a63108c5717a21924194840b14c607a42fd4daf86ce20e26d6c62112c536ae014885e9b43215451e88529ab736845e289e9174a328440e42b3856608bc5244b718c3200421ddc62316e10d466ad835107752fb61558bed133d36a60f58778971713c45c54da78016000c3c84da585e60bd4107820d144d15ce2f785729b470ab43324da186ce0d9440e452d809e14b2445c47d11162d2a6cfc36919aa2b8625186368cb319642628ae08cb319645704d9d8702366e6508a2913d21e1232cc63d097e33dc2a38659126d348e30d8369057231ac66a863718ea18d46918507016600445b8c591065d2a8630b8b708e57033c33ecaa105b111d633e872b08e9366607d80e90f29365e2b0857a984b043c4ca8739184936561e481329b271ce42184c25984a1cd26c3c2b916c1360e07d80e9002910fe1fe85ad087e2ca2267c4cf090612b26bec20b0d4535b62e2857a9ac7132464e4cc18cae205a634c5170a162c9201ec03d007615fa0c1c5ad0ad902ae0c180ab00712d5e18282df05c227a4660811b005a2d5a373c3110dce2d7a273c0bd09cd2ff6004801316ad0336158860f18d21d4a018c42d006100860668020806f00dc6b14a0380962ff232dc65b150916263018a02810b167c2c44031810a00c2360c6070d81008620180209ac702546b644638c06118a5c8c3ef172128263018a0895f7180c57d4c2b83d630aa2c4c6110b111e9e02587a691ab012c46a4d1f8006347a69fc00d1a7d128630384a0980f012c6034c158c0630525f3c04b17cd34b61c18d6299a7180c6be4711807a1c42351c6030d452c961b58b2497470dcc5d14ae383922b8a3d0c04b0f412bd62878af499530dd44f44c8b86e2334a34cc61b0d312f863138c8a97070adc5c14baf80b208a25afc1ab01a204da32ac5e916bd190639a8baf1845151e2a3865912a918fe4c189af1519151e6548be115c2195431f89110a8e0ffc6c18a4b0e7619046c38c23097e34b26c3c659112d190631f83ff0a8e2b8432a89111b06292c39d80d7097e34b46be8641157d352e6c488308c7f18fc6544bef8356) (ReplayFast.packedGroup 6 0x47c23e84a90002259433d88f712561fcc1c4849300ca21fc2b780d703160bec1b78383116e217c1c68b4b05561b8c37086a713421b4c53e844307aa0f4c557801d026e00dc084824902a208bc296430192b2222c48642fb8cf618dc63a84eb0a1a2adc22c82a7055619c445b406587120e0464a8b3718ea019428688b708b20e2c2c6889b056e17ec514840a84e3047c23e8659000200e44b2867b0c6a18cc1c0836f09d621fc45b80d703d30aac55b419f856e2d6c0728ca305bd061e1a78bc510bd047e01c8659150a196401c8947097e2542055c333066e0ce4492409581a2129409e80d10356129435c8b5f02ce05ac04a80aa80cb0ae464c83690b2e055c63a80650c69037615c83690c6e31d431a850700cb19c422c40398926049401c84a900ca02762a184ca80cb00e423e84a90cb20e24180867b0c96148c2f281e901ae0c4c0258493024a02741e580650172040c5a582ab0db62adc39c84eb149e281c082858b0996282c58c40b98c96179415f882d0dae02e40cf836d110a04840078a6280cb19640f48313060219ec01c809d07960f3c1e881af0356035c23e83890c96148c025818709ce0b2c4488889104214d408f8cab1b12144c1c182c90206281c420843d071a2d2c155859b11261b8406e81f70da6019204ec125092607a401c865907120c0433d864b0a4611f418980d7009612a42578105013a20b4081833505562adc2758a07099617942c581250a722c620a8c33505960f24120838502c200dc5418249049608bc0fb870a813b00e40f4831301ae11f4025865907120c0433d864b0a4612bc0878187112214d44888897023e2c6c28884e9140e224c420859b03ee0a44534867d013a1b6c37186e104e21ce44d086d3130e12b4546824b05ba0254388411f85f6179204ec511140e224c2cd86d080730f5401c406580ca092a01cc1e902a2040c5a586e10da61b8c3ad86a705560e3c1c68335023e0ba432c8389060219ec32585230626124c09283db0a862ac4453803909d613dc31b8a070cc62cbc26583890bca162c081853b0b7610645c240398196153422d809d007110661c7838d066a0b2c1e48241070a248c4aa81f707a612321edc10316961b844c386e30d4e0cd417485e50cb219ec325831307b624f459e85350a721f7448980d7026e127451b841910a613a628885b5140d0f6e32c867b0bca28f4325853b07b61f8448b853d02062d2c37086d30dc61adc353833505d2035c1898137027a253424e8a1509d236841c185b5106618cc27580cb02d6025401c44e9922e040c19a82cb0792090413d8291091a0e1224ec58b0b9a18cc04884eb0126032c01c448d82c210f428d80371482281a1edcc770c6a162c50a43938cc6216a0a8c1510cc60e240f48301023e054432c867b057e1b5c1b7833301ae0c4c41c84f712fe1a846d988a682a319641c483010cf6124c08f8151057e1b5c1b68da107120c0432c867b057e1b5c19981e9062609ec53486e30d4e0dbc4198db316bd09ee0fb894882a3192c2f28125147a14e413d8b18823f0f341808659071219ec08f81030716223c51e839107b5047e1808659071219ec0a8811f111e28f444883918cc6225a0a8c1ab0366054458e893d091a0dbc63b863515ce28520a8ca3d1a95047e0f483131b220c0432c867b0712047c0a88d35127905460f483130602196433d83910726035c1548aaf0096364436d899514d61b8c3ad89a10d6e0c541c4864b0a4613a41b7849d0cc6248c0a88838893b0e242f285bf093913a6325853b18ee13a431a8b07058e0b1457386631091054627b8b150df615340a8809d0d55127606b82a9155e252c481804f0af9047e37089870c9628f429a85391286047c1b6841910a50bee2c582fa883324fc16e8940823f31dc31a8ae7023d102660a8908860307a406b800106021bf44a24301800224540d9800103d2102420c838b113217dc1804409800210244b081e901ae000424e46fd92c212764ae8d8512151026000838918861272180c0d706260e2418043cf9b221b6c39c8995055223a20f4c3cf03d10f6e456838b11210b9641d834f178a21720f4c3db0952124c09284cb07b60b940f486fd10c20e2432c867b0c96148c23e84a916ae207c0d580d1081212bc301887888130f6c17281e9071212a437e886116ae207c068810510f20c24435840910ed2d5e32c867b0c9614e42f281250a2618cc2c58b19810e1502541c09b00a51bf61ed82e503d20e241c58863150621d408786070cb219ec32585231632034440f836f145a143437e4a83821e196433d864b0a461e5c3a184a516be362a36bc6490c6e1384008cc750c6a162c008459786d21b5a141c597050615020f4c1e9024a124c1c484a90cb219ec58b46b3836603445af86b30df507a60f486590cf60e24325864916ae040c1c58a8296af0ae464c83690652139463a8597002310ec0084a839506224c41080d119912a0e1c08b370c6a162c67341e98cb219ec25483890926049458b8a83071212a461a86590cf62d5c0f4894d1072192c0688523163107a633d838909260e0444b838b166e18d4081850d14fe0ae40f44b57871212a461a86590cf611f43258b2b0a4620e40d580d1095d2cae1c08c649507043c44b42e5800221f41ed82e5188600041c484a9056e0c0c092894f1376))) (q (q (ReplayFast.packedGroup 6 0x24244ad895517de2dbc60a418588fa001c32f8bf1020a20b4081860d0309069e0a784bf000e06ac00089431202250432f8757079235ac49f88531912067e2d483d7133a26f20a7c14f000e12fc06880010356067c124828d07a9019632c867b01a2043c3038b5f034e1a840328102829f053c25f8c35000e03441e683d3112a0f5644b88870ba6224a1e9c6590cf6043c0d38b5f02061a7c1e187390fd2308c3e843cd8cb230d433d800701a206ac000888f12261f7446f89431202250449f855b07fe0f0c08182b1079a13ac24f872d003e1cda1e6c3c9140e18dc2cd837f0ada3224382876887870da44e689b90de218d2146c001021e12844358bef10ed067e61a80d1111e244c46f8873120225040cf8d54834f0004158810f0dcd03761548aaf12fe1ba406e414f800e1d5c25f865f112e25544848943021e2fba08ac415097501964bd8369191e2b7200fc995094a037409e4007800e069c1c681a7051a019432c801f0cf6189c1cf81150206198c0a78855070634b431a8637035f1434523414f80022d2c33a87030cc61f7c48b88e30dc6268436d86f301ae0a440a74115803e196433d828d073e069c0328493024a040c2658b4b0dc6268435386db0de60aac17480d7000212a40d784eb156e29dc23f831d022a229c4a6439f86de0cb61db82bf0dad06be516810316961b8c4d086a70db61bcc15584a905d2035c000894d114e13b408a831d0bd212aa0d3c28d00ca007c0d380d70cb219ec09284bf106202e44118b4b0dc620d44d08a8d105102e61db80b8834f150c03280d70096196400f86270002124c0928c651b120e0c1e1810316960aac36d86e30de61ce44d084bf034e11f456e844307da0e7a0d3c065169619d438186e313421b6c379854301ae007c313800107921f6c48988df10a632240a7c3d7034e06bc15583cd06360c74116832d0d5e1d240a78505156d0f0e00f8d890a86019406b804b0c4e00041e186db0dc61bcc4d08103055612fc4778923128611f41ea8adc873f0e7c1e943d588860f4e1e6868306360c742c384d30cd50f3630886130ca90f0e5a588b2851b019400f8001051a0f0c41084a11062198c25f883287870f3427583c301ae198c44889031b221b8c4d0849f07fe25221e6c659078619ec516838f15fa1b844c3866307990f46250893c879b281c2cd863707060f2e42a8903078225221e1c6590cf600041e48c650a2636241c18a07071e166c0a88afd0dc61b844d0898701ae0f0c25089e5194a224a1e1c853120224fc1e0c1f715310a3641c8065003e0a3427583c90002196433d83c101ae012c4bf86e9112e2534477892312120aa455880dd12b50a36032801f145a0e3c025810316961b6c4ca87bd0cea1c0c37189a10d4e1bcc32c867b0c6e0e0c1e480010782035c4848897129a23bc491885b17ce042c08387a103662ac427683d71896026c1468a27189e0cb40ed84430d5e1b321e0c5131b12281c0a888970942250a0a8ca3d0a6e05440c98cfd05120f021c7c2a9055622020a8ca3d0a6e0542032c065071e21d4331806510f50e3e032881f003e21ec2898a070b3612fc439886b10f221dc301840d197d05462ac8979089e11da032c06502a20e36419866310710e1626e807682a301940a843678c0e30920a8c01f07022b144f48ca11452198c00a40658cb2007c33d8b2b1072019425f8829106220d441b8ced1a1e0542032cb59103a31dc6c6401f803e0194115c22b10fa035c5e6406580ca170a180c60d17d9019600f806505f736d406b804b097e197c4ad89551212250c2ad8abf0c522a8a0e8c52319a5019600f83c900ca17740e84065897e341c0008db509420192138c40d08fa035c36d86e30e72266435389a119a62b3c625813d08862d34084804f142214c41368694849321e4250889483bb36440cfc2a90db62abc4ca80dd809e01346d2401f803e08ac00f883b01ba0adc34e885d12c2150c25f864f192225744858957031710340a8c5a9197d037600f883b0456000444c8c53097e22d44a2890b01ba257200ec6070039047e352841c803f007c32f8838803b183400e401f823e007c0a883670206183432f818589522554484895b19c6354a0a8cb131452197c6ba411f803e047c1b381030002183433084a90cb230d4683801d88fa12a408782b105ea2f3c36086e90dde117c1f786f512f61d0418d831d187a007208fc00102a2040c306847d13d2328408f8a290ef21e3c3b882a70ab61b020a8c2b9023f27a46508a2905be1de43c787710e8a07b42e840dd8562190200fc661003e3402032c65f128500e615b8970806f0adc65b401d89ae06142c381dd0a621d2c60f8b5480030f3408f865900720e241e480010ed6365415b830312be243410584fb12b1000608f86590072000443f83010cb200e408f801d0356000443f8db9113622dc15f8659023e00e41c480650609000600e8659023e000401c8965071200dc1b488b70716226c4dd8065820a24345f78958806f00740b08659000200e44b2867b0712124c092803712a203740324037803a058401c83890cb2124c092803700cb22dc1c5889b13762c4c6bd8b5a806f007408f8659000200e44b28389079232641e181471136043c359401d8cb2000401c8965079220f400e876b1b2a0e040cf401d8072196441e82710b36) (ReplayFast.packedGroup 6 0x33c1548aad173d094e25e822b800224da06ec6150002225c49b87ed195e256c25e89550786156c484894302060374087840d05621cd437686ef0e521d0466741dd905e131441941d392c219840d9c001029d054649884bd1279031632480ab0c9501260008049030a18540ee8615073e040c00080c510a2216c26281a6818b185400080d30a321314319859b02a2198c4a48875018a252a0a8c95510f6256c0fb81d318d9034e499893710e224d4062c1f703a60b7204dc3eb07d22dec469407b800224e400083b48093058400081850c2a07740a8885110821ed4423883f0a320ee402482a90c66040c1c58857097a214c0878259180e1ba437780d3018a25cc37a86a7078a07cc33486d9098a21540d98663132e2e1409d809b052e133403d82690cce0c620d3c66310a9054600081850c2a077431e81a702a20e4444684c51121069e19983490d5a21c20a8c18502a20ee4081822b071612f40d381b31a6a09644cb86e9052225cc5de41a7897a092412c86e912e6069c26289488493131449e422b800218540ee84c510ea06cc25e8873132e0a4443d41518002061430a81dd02a2198c49b4151800221c430a81610792342c4988633145a0544081892f071609643748973034e24ca0eecb370a3236720d3c1f70789061662181850002069c2628938834f000432f814e830f07dc63640ad8b5e183415886050ab60bd437486f513d61e7c35d831b063a15b431680ad09a208c411785d8830b34044a7414f926e04f6262894c81bb0e2462886490157148c2df8cc6802f36dc4c1400783f630da000c659000e00041e4801710fe2464199867b1a05005e32c80070002005c45b833b12ca19ec0554017800e196400b883d030e000204ac0f501ca1d7200bc659000e005c0038659057200045b0896480cb019467a883e80cb0d3c1a4881e800f001c0008065069624441c6800112220d2432c867b066618d431b8c770a1a291c32c867b00020ccc31b850d069218d41c9866314fd0196003800109260494032809501ba040c19c8d8f0995037632c867b0002124c09280dd04822f145ec8b0881bb0ccc31a863718ee16ec265858b194d025632c867b00020ccc31a8c770926025408188dd1a620ce42d98d8f11e214ec03b40958cb219ec00083330c6a18dc63b8493012a3414584409593d20ae425f86f10982147a032c0070cb219ec00083330c6e1434655863518ee01941208a7f0cc6291a032c00700020ccc32c867b1956058404a8ca113d201945d28337020502566558b0880cb05846508ac505720b843318d70803f043c3d34007800e08ac0038001069a36d2003c00700020ccc00f835102060ce41018cb2803f000462982e4800f000419d81031b0e000632c8001000e357a00bc38104a5001e32c8001097e251c003887f01ae258c4af890d0ba62562003c0010cb212fc4a38963000e2594595883d12b224345b9895e800f0cc4000c125005204f40008493024a132a000c017000e007c03284f709520ba406880010e0225fc6b4400189ee03440d5800107ae198c43d892312b624244aa804b12fe156c4b5876d0129019600f813d10ea252c09e894d002e001c0d58001120606144a4401f800e04f42e180170cb20adc0b084930eae19ec03b853b097212d45008be50de2159c319842f0a3d005e09e80070002007c61a80650216053c06e80170721053e0ee889080cb001c09e801f0b86053c6218663112e01944a1414f912224f4032894e803f04f40cf801f027a001c06881ab0002053c51780dd89ee03440d580010cc621ec44b88ef124632bc06e414f90ea053c481401f827a007c0cfca3912b5007e09e8659000e06ac00084930b861d5c33d80770a76067c33188971212181432c867b01a206ac000866311de248c3f68955078625ac081872d0e6e0ac400f419f920625244a681a70522067a0d3c85506fe18d463a8a46821709244a0401781a200040ee84f7002e042c06881ab0002244c46f81a710e5005e068800103ba005c085c72f173d005e00081ab05f20344489887312fe36441548be70e021ba43718aaf05e6042c1eb86b713420834107809b02d6005c35e41dd87a221d20d3c2a912fe2abc6ab87010dd20f5c04d8da4812b09b404a8736829f012c471891703ba224209ec1a708fa12a409e814f0a86196400380d10356000409282fb0eae19ec05c810304e2234c3e7890711f62424482886b19d6156c0f48b4b055613cc27f86db0dc619d434186a70e0618445af83d70e1a043414a828f0d1909c606881ab000219641e6804b1696222c27386db0dc619d44a9891b0e721a9c3818cd307ae2d3c13843cd90f621e42e9887685f704f417d814e851b034462441a7827a053c00381ab000212fc49f8873120225044a1818587fe292c5e48701020a0f5c41685db020626f44c48b4a827b053c32c82b7196e12fc0038493024a069c0c287570cf62c5c05c8ad30206024c23e82b701a206ac0008d6b051a04f448388fb109633ac482829107ae264437f87010e06082c4cc897b0ce62c04221846516be17042e3810d170104f606881ab00020f2409e85d3151a32144c0413d88fa03440d5800107921f8c4738c8319a2254c48d83d71322103437f87010e06082c39c899912f619cc2bf8acf027a158c2b08109009a110c6c0428d81a2)) (q (ReplayFast.packedGroup 6 0xb9a205ca291942102a13bc65d129508f61268277047912761d489a8888f0f941f083ab15a9106607d8778852b0adc24e82df094e24d414a88cb0002106440a4295894e0adc24e82df05c200b422384af02c203f40588294895f12743f48b9b106d129e15b849d05be0b8401689bf0815127624e894b094e12ae2628934894f12744a584c9102a129c000883706e6232a253c49d12960ccc26484bf102a250400080d108fa232c1ae837506e222c44ae88590c1a14043b085ab12b51276228848d86ea257423bc65d12b511a61f488ca88a3232c331895a888f0adc16f841985c22784016840b93d21de2160c2c1042a2ebc50c43f1822e0b0c0df8a1884030824100877887df28a456d8b9716861de21f6c36b04da05e21f5c6250c4623f21f4c659006e257a1edc2f510290f5e2d2856c85ef06b439542738c1e08c4234418189ca26c2029c10f01ae0aa4025872d0e6e265439c86e5094a096417b8acf05aa04e409b818104e6006c04c8053010210343648a1687ab012c155860f0d050f4e1d68117060907261f283df039227e21e1c3c30c8a17b43d443d18c1e0c745248149029623920c1c48509062edc2ec8182879b1a8c4cd8c6c878b131c49b43c3968a19121d1c3790c690e7e16e839393120b3a1c8c33910890c4e1898036871b16c412584470ae90e2e1bd8519138618ec004c5f50c32185c253845100120fc21b3c33305a20b6415580cf113a0dbc412435188fa169402583ff15321d7c3b4876717621a0c37289a109fa13c42ae855f05ae2e54588434f8c1a1a0a1a6c0cf173d0636294814909661cf40c643398b66359219bc0d511c10cc65938a8c865b043c39c836715be1c24259431997f2308a17dc9fb05ad06ae0d584c7118506ae46484c9117a231c0d588cf11960bec26188c485f713d41ff847d081a126439687330e721c6c669854b083506ae64e88bd118e0ffc30a84c3118a11f417d849903561cb217dc4eb09ee2cdc41241ab892606aa17cc12505eb00a401b42f38a4e12ca172c5c11b2d0b3e15581f7067a0b4214bc9f90ce10a4611d87d504c109b61b58b3f046e0e8a0d5c7391186232c669852300ed038e32c893b0002206a05ac4c5118e131c05a81fd108a232413683330356219406081ed0522234469e80e2852300a40d58865016a23240fe884504da0ccc06081ed01c70b64370898711960b7446640b5835600b43c680b101c602d414882cf052b08741834291805a1e34060826d066606ac43281ed05b21b8c35380e7104a038c40080b5043a12f426288c51642231c5cf8882851f05ec31a426d84da2332138c63b0c6e1864617426d84da1f64467426d95c205ec2628c5884d71324124c615193908ae21684390b75074e30d86368367188c6ac41ab81d2349206ec9f71519034e10a8d3e806f061431e8037079206cc64f80dd0356034c26284bd03a6040c46b87210cc62c7402588331292252c48180cf04d9074e30a836d0659034e01b818501ba06ac0d9863d193e0f2425e81d311ae131433180d31121074e31e8c9f0c2a0db46498bdf18ee18dc2d98b1d0a12319c2338a3706960b920d5c1b3029e13143be414f8c2a080c1bf8ae105cd03760c280370c7a06cc64f861504820f2406e81d30206235c0d582ab098a12f44aa87eb124620e44a1895b163a24240678aab029e2abc4f686db0cea0e24027810d13321c0c351826b07ad06ae31e81b3193e0f2430a81d311ae12f444b8839128606ac17241d386da324c31b850914fd03760c2803701ba35ac43d40dd830a037443d41b38c2a00040d9822b03a6040c124828f000221c4092882f1882012c19c81ab097e24bc47f8017111a24cc49a826d9556053c2ad840d0db619d41c489990e0615ec2eb83d6849318541bf8c770c6a18dc2d9879b0a0e0e120e9c0010c2a0db46498c770c6e16cc3cd8507051d06ce1c18d2d125218d2033c44700cd069e3a1877515c9053e1558aab13da047e36d8105133235f418440d3898a0b2c000883304da054205cc2c315ed01ee4d9898280d7081403540658806013408f40498ab6031201bc0b900f606cc0248125098a1a04069814f006e01940d3892d0cc6252c4a48875019e09ec63d82dc806f1854262863d056e00dc38381d2829f131458e81250d0200040a7894312b6338c41c885b12aa24241a7855b081a092443d80cf03ee0b6433e86db0dc61b84027873913321a9c4c38ac10d4615ec09b8c6d04ea04342d185b1171109263f68615098a18f415b8d8303a72e8465e821d0bf6067437881e51836164c29f864681a701ec0e984c51886197c4a740b9897a01ee00080490366092467d892f126a20bc0d58851069e0494499855b00f6185405c893702060a4447f80d3081a0adc58b838907ae1bfc39c89990d4615ec10585bf060e33f408285230965094e1da89388493000425f828f126d06ce0248185036609c40d5829704a6019412484c50f91092614a82490cc609b60d584c505ca21d2124c6630491094e262826d0f92069c000829104a6198c0a84297852a06ac00083c9024a21444468c87125e0d3c129829710e20b960678016852f348c2654295800212f433184bf12610a3e331893084e306cc02480010cc60772136c6151b3d094e08188dd132d06ce0c280491072216c06e8897069e094c0d9887b1286) (ReplayFast.packedGroup 6 0xe6408540bb80362ea44a584bf102a027c43c80d700a21fa412b8553106e254c4588a8d05560cfc34d4051902a006c4a5809f10f21fa4552830f112a13140148907126a254c4ad895f01ae0ffc328895d17522a34399898702822bb424e81428037006c246895b0816241c2638935013e21e400d80bb112a0c3446580e712b60804405895f0cf6229402889530e660ffc4c3814106f20e2c63b88fc8283027c43c8a9110b102ee073895b0a861fa426384c308ee257432b895f07d605ec4fe8c03075a22941bd864b017614fc046854080a311f407384eb093200961ff89528037050449a809f10f2254c23b895d004a09dc40a80e709d6256c47587e90fce080423e8907019611bc1ff8499136e1cdc39986e5130e30e41438657003607cc42c895f0cca1a1402880930cc6232c50f8142850f26ac0fb85a915f1050613b84c71029009613b881501ce027c43c87e906660d2c4ae8a9b06b20d041ab8287106e22c442c81c103d605040ba8d1909c6055433f8779004a114c47e823b0d2100963f4867f0282039c2a1829104c2099428e8237004a11340548090869709dc40a80e708a20ccc04f88790c6a31d42098421119623f41a5850d106d114604f88790c36135c458851b067e20da209c20109520ccc31a8c750826202c4af441381ce150c4528cc30b1623f213bc0e712b6027c43c86630cba195c465895d12be05ec45282770666270463b88fd0716162c42c85e5067a0e9c458427781ce13ac04f887912b619744ae827708a224d44bf8717019604942a188eb0fce132c4a9890709520ffc2378a8708f6013420d873708261b943878da315f911464ad86631196195c073895f114a19744ae817b04ee027c43c851511fa0e2c42c845105b207dc4a9445192b6195c32e895d02f6198c46580e712be146441b81ad04ee13ac04f88790dc61d6c483846f0a9a148c25e864b12820eb400b88948843027c43c88cb15360d242d9885887df0e8415f832884ef027c43c80cf01ae09da1c5c379177509de49a8519106d039e4ad80e7081505060f587e904ed039e0a0848d102a039c4ad809f10f213341f789350b7a12f41f488cb071620dc06781ad0cae257c0bd8a07102a027c43c895f002e22544fe83ad1646021e046808687df027c43c8141102a035c24684cd0002232c21488b116ca1b8c4d084ed0dc2261c38e895b120e11bc04f887901ae247c47587e712a60ffc54a8c3f0842006c0f98b748283050426389348283027c43c847712ba114410080e707de20dc66f8733130e256c483865712be05ec4a98a2b07fe05041bc8a6e87df294c1bd84d70c6d05062cd85a90c720de442c40ff814e05044fa40e7813e039c49a895b07de205407f8001119611dc4ae837b098105b60b6826c85470f941f082a313f1133604f8879066618dc0e9863b09ae22c42da833d10b1130631b84af8cae05ea1f7c201120e039c49a80c112b6027c43c847712ba254c1ff8a8d0e66261c33186571196303c4af8379140e166c5374287813e21e41a0835706b222c442c883701be03ac6d440e787de22c4073895b0cc6197432b88cb12ba257c0bd84c7144a281c40a848d106e06b425e88150182027c43c8941002e22544fe8b23011a0a1c58f89f281cf027c43c8333067e0d0419e883712ba216407b80e704e21de2246c48d12b50fbe4ad83ef0815123632b802912bd0fbe2638815013e0fbc214c61b06c618da205c65d12b90fbe4658aa507d10fae33188ca852307ac1bb87e918d2145c285877911fa01bc14843db8b3222c21d2c36318e50c7e0e083e2852b0d841d08cda84ef01b4037807113f21de41f58bd084df2cfc136823702de0982122c2ab063d067e1b481d2813f027c4658245033e24d2122c09f119619644af84c707b5067e00088150992067a121c2b9104d027e12184c912b6027c1ba827712b9090e40a809f06660dd44ae835d116218344ad837110b216ac1218373106e09144a584c502ba24d2122c48d013d090e4ad809f06ea257432e8ba88403130c4a0409f92a6134409284cd07120a5444a891f11d61f9c100885904de252c5d4895b0b52131449a890707fe102c5cc88370dee03445468aa30e5a1cdc39985ef0abe26544c3873515d200a40f681f912be297c458834314920f4412182450352013c239809e81bb0374574426f92b6080442c85a908ee25742a184d1024a133414a84af126a102c41b826f05be07b448389d113dd09be65485f709ce132a100c201126a0fbc260895d0a021334269824109a20e2414a8895123e23ac3f484e50a8612fc1d28ba9186a257c52e810f08fa0a344fc872d0e6222c44ca86f30e721e8c158834717561e5c341831b0c5a14ac2af855d04de08d42d6842889cb11dc4a544c189a2080449a83ef02c22b6c09284cd052a139426084e70bee1a1a273ca570c6a31d428f86f109ba137c27344c192960a5444a87e912822cc43968739172613043cb44e78bf6045415e8bc689cb29d426b8a570c6a141c2d988fc89af186430b88fc874b0ebc4d48af282e70ae466a8c6b074a05cc1dd8b0c883306a40b54201937e080456d841905cd134e306860b11620e9c4af44d1902a27844f4842b0ef113361f087e907be2b544ad81bd12962e3432b895e87df0fbc41b44c18a4e257a257c9bf13d21de410384a781f6))))) (q (q (q (ReplayFast.packedGroup 6 0xbc01383b9087220e40d9815b054e0ae40c7819710f607dc1aa85750ed21b94168830f028a205a034c7b300d20a5a1fac45309c62daa1f9c3c5102d0fb62c883eb8106074e0e983e98a2a14245b5408392c213145f040439166010c04140038006111a012c003004903fe00180fe82db000c0b642a380060a8a1f3c003139509be001826e87b7000c1f6429780060a5a136c00304d90f460018d088393000c0e443cf800633c2053c003014d0ece0018c028747000c383436b80061662097c003025d0d2e0018a5a8653000c5e541a18006068212bc00304ad0c960018cba8647000c5b1432180062e6a188c00317250c2e0018b8c850f000c59f427780062cd2128c00315e508fe00188688403000c33f419b800610da0c2c00307e90566001815882e3000c3ea40e780062b62062c00315a502ee0018a1e8167000c507409f8006173a048c00313f1022e00180908113000c56a4083919a0e9c57380830112209c04585b88113000c46683a70c42192432582c50112003c5318327033604bc50783e08113000c31083a70c96027c193819b0111027e1d3808b84a20f7a044c67f07bd020e5158c7709c22daa021c8b3119a0d7c1b185b8807f0d0c1e8403180060dac226845300de054c0b8867f123a09941908237064a0c8c0188090806b033c5f140118022196401b875c8023000c008879307920fd41fb83110f162e0c32c8be50eb900463138184801b0dd41f2400b94ee18b2001c00d0016000c14387950fda195c006800b000600fc3c880430f1a0a1c3ca87450fda11bc00d87710ab6027c302875d005200d400884bd0ef6043c613840d0cba03140d8820f041a0cb43c98389074e1a7c38a8a25020630143bb804d035a2e7c0c680c307cd00d601a861d0c3e10ea008c00d0016000c01f879100861e343b887ed0022166c2d285a90f260e8c3a84011801a000c005875d01660a1c01f84cb0952020c045808913aa1e44021878d0f2a1d143f6846f0ee2006c4de865d0ece1d8c3c989a10eb61e0c4f785df0eee0a2c1bd83e50c6e00440d184eb152502ce006800300161d143b88083011602244ea83ff050e00fc26580290f22010c3c687950fda11bc00d855b013e181401a85bf1a26050421d81030c3a0ac43248389016626f4594875f0af22f5a059c00d0016000c01f879100861e343b887ed0b4a16a43c9838b0ea100fe006800300160a1c3ca87ed0e8a11bc00d87710ab6027c302808b0112020c26184c70ef6275432b840d07fe08fc23e80bb0eb900d63e8803f013e1f4c01a800d0006002c3f684c9098a12fc6d3878504ee1f7201fc7d1001a000c0058795085e10b40458089010600fc4ea84bd0a7e02cc073854119f902ce006800300161e5410087ec807f1fb405980010f8e0034001800b0f2a00fc229859b013e1f9432e87f10b6a10a43db88a10cae042c3dd830f059e26241e040b381661ec2148c84f093102ce0458089010602cc26389d481671fb405987ed001a000c0058795085e10b4045863d0986150411f8cc2807f0034001800b0fda0a1c3ca803f0cc61e32021c00d0006002c32c875d013e0ba46ca8036807f0a1c2168089007e14fc006800300161e543f6842f0116039c2a086470c2a080201fc7d1007e130c3d8403f8fda1f94006800b000612f43c283ff008600fc00d855b052226f42b885a903da276c3a84291801a000c00587ed0fca12f43c282870f2a1d9c4d089ef0eee12241004287897e1fb43ee84c5013e1f4c01a800d0006002c3c284c90fa2369c13bc2770f760c3c06b8053151a1f9213bc0010f8e027c08787d1008600fc3e587d3006a277400d87e50f6e17441ff85a903f207c45fd89bc847f19ec100c65d0fe105061d386210c9102ce3fa800d0006002c26480b2808b0e241ef4041867e3552008c7dd008a0034001804100161d7433d83f30976191c2fc8010821719ec52b40bb9576264c5f4409f801a000c005809f02161e5204fc00d0016000c0a08785013e1efc100860f017613243dd84bf1b4e012c3ee80d70fa2006c55f87e484030034001800b0eba05043c287bf0086003402084c91b4e00043e383ad061105060a084c50fc1050600680030016042e085878d0cc61fb2085c7bf0086010418483ad01cf1fd432b87ec81771efc0018b83196d02ce32b8794813f1efc04580890106010c00680030082002c56382bf15d61fd418583a10cb21e32009c013047d01460598180804b0d8c0e483e1054a27e2007c6210c92192c0078a6306520c9c16389ce801f003c16289cf0655006e00d894b0992014440a801b1296027c43c87e9017625741f488cb120e039c0a08837040224d408585011162009439b87310dca1e8c57e8d9114d217ac44a862d07420ecc4a989a90b4a07dc4ef83e28403006c262894a8283205402883e91196006c4a587e90b3222c4255810b8176257440a805107d2232c073801b1296241c04f887901ae2d9437189a112a62a345d34025813e21e406b8025093d039e04f88790fd20d641a083db106d02ee028881508d2006c4a584ab013e21e400d894b00a2205448f87e701ce257c33d80bb112a12fc4a0847d00a60f3c085849a817702ec48340e781ce241a085c4eb0999039e40a809f10f2035c00d894b00a2247c3f384bf175202ec44a805315ba13ac21484cd1162) (q (ReplayFast.packedGroup 6 0x31b400d41d580260d5c4d58948827305c4100824f02a60f6a03bc077102235744a680130bba01dc4088949098e24c4481833300260d741b98371020620cc09c88548353004c316865f0a02070c41940ad93b20e9c1218621015904ee304860d02060d744ec83a7048602b61ef864903c6093453140779292075403b89310002231c0928013129a240c26585a507fe34343b389a1015a0c4442a813b158a20cc28080d1093d04ee03b89310002231c009833306ba0dcc08188330273183407ec50105d502b615b83ad060a12e45784077824a004c31384931292006c25e815119ba240c03b80fd118e0ccc1ae837306e2040c41988550b5e04e413880ad11220adc5d081ed079a311c1058b76815b004c2ad80210c1a10343ef88e3122e043c158868b0e3e121433480ad07320e5c4a8804f03520cb434f813a84e300a40eac94d04e2254209cc0131292240c03b88c701fa0dcc419801b0ab60dc442a802106ba040c30683330926054420684bd19ba04943ef88e3018236640ea8b511122043c158871f090a19a409c8271129904e6087840d024a004c3ef891712a200a419680ad0d3e0e5c027813884e3194400940fd93d20b1a03bc1250cb20bd44a8401381fa231c32c89510026131c17a8810802725244a6827110aa16a407e88c70cb225444a7801310ea24c40008811098624f423e89030036337403b8d0d0a46364c3af427181fa231c32c894f02f62544009887504820dfc5158c770c6a291c284838481fb253c009887506ea35741918833102209c449880d101fa13ac0098875129e0dd4481801b1292156c1ff849f0e66261c4de857105a3166c0f687c284e303f425182d081fb0c8c0098875129e0dd451586370bee17d430c89e305be09c407e89bf1a5503f601680fd01620894265800d09220452138c94f002621d41ba86370bee0b7c4a48617129a09c442a81ed13c6030426384c3126224f406e89028647004c43a894f06ea2b12168c01310ea253c1ba82e105ce0af469542c7937e1e5469584a6852f186c1b183a50742299c1f0829d06950926159803e842702241f141078ea628fc109810716a50726048832a83670d8c0e441af81ce0f8a0c5c3551659056e4a488550b520f2a009c15b1262253c02580130792151c000824912a220440c581af1066036c261801b1206252449e855b081a2a343e08c130e5906be42a83831a5a28ac0d786348317056c49880130002204402589490986006c4a68903031624f2009c15b1262253c463829712a205ec00982c71292215448183ff03ee06cc27584291456281c081833306f6166c155883314de036c36e42c786f20e2c5158c77114a2852009c94f02b6004c49842c587aa1d7c16e42979262231c14b80139022240c06b8949118e0ffc00d855b058a13ac24f8733130e34342b8859b03da07dc34c885506f20a7c0a1863504ca097430c861708aa0a0400942c58ab60ffc214810305560b1431d86370b36185c4de82710ed2215437281f711810b1619983790a660bea14bc949098624f414b842902060aac48182c506660de41bd8855106607dc06d8a1315190b1648184c3127a18dc30c8617142a09c442a894d03ee037406080db14a620ca14bc903129213ac0d9885506f2020c08184c3127a11f41ff84990e5a0f542ad801a83a70cfc16b41b3898624f423e81f712060ffc24c87331afe25320adc94f02b61964463801b03a62bd41388855092606cc481427186f209c455e8a810c6e1e542da8b7083a7240c32c88c70c2e0e2c42a8493003606ce4a481511a7625343a3876c82b7253c4a8817b098e2044014815b036600dc46341b386f20e2c57a8a2a82b725444a784c702b6040c42a8029067a0aac4a489ab034f1b844c3801b05ba25320adc9510772069c0ad83a706c6003a0adc15b118d069e1b68c93145616cc57a415b92a2131c1898810826b10343018134827b0f2442d89df06ee04ba049c105097a131c2628943102e24244a6810d021e042444b801b143627d44aa8ce1081a04f4459883902b625840498963075a165401485e51376050c29185bf10f6216c0d386e5059d024e2ad8a1b1166103449187eb11de00bc0dd81b30e72266456084310afe15ec2f8820b0b920c2418380e7056e024c43d86791712033c19f800707fa0bea0d9c40d0376183c0d689230fd623bc36d87150eaa065c33c81b30b920f0c1c4830513760a9c43d80cf067e001c16b41bb8c1e0e6c2e583c2836706cc2a6846b1712120c560814d0d261cea0d9c4ef09f22e220cbc04f1551056e3138be113ea280450d83ad060a26ec18485f7058608841d989fd002a0c8c1c38283164601aa09ec955097a250c12b8321176625841bb887b10b62b340fb83cd04160c241d68068805f149c0174083854607240dd8200808703c44f08014804f010c0138082817b25842628c8c804f22cc4668043004e074c09e83bb0b1e16340ad80bd0bf5056e2c8858f027a10e414b8c011ab104f616282c70029009e013808281ef04f4034c65312c5009e1f5858f07da009c19782b910f62334193838907de225c21c8493170a0fcc62d83b910720d5406788d5021e00be25e8942804f23341f683eb087200140418027005e056c0c7819907c22332017c51901ee01a2013c43901062e144aa858f07de225c002859b07f2) (ReplayFast.packedGroup 6 0x24ea21dc3b511860dc415e8970886f194449d443185f22032213c42d087216da212c1bd039a022a1f3c37707cd108e30689a288430a040454413850e192a205c359002d0fe61af82a307be073404840ed859a09fc07643f78e261d3a196c37505cd06d630a8a56809b1034237871d0e82301425884b3009a121429486690735026602582ab05a61b6c4ca8b470a921cd419689b5072a02640da43f1881a17dc4cc8afb16de16021f6c27f038e28120d3c2ab067e036c16b86e31342337c32b8942806f00dc0d34249806e09220c1c0370305014e01b805287d700dc5a0403f806e00fa1e8c03712ed0f3601b8474879700dc5c843c3806e17621e0c037176d0e5e01b8396836b00dc0da43bb806e27221dcc03716750ece01b870c875300dc39343a5806e1a32040c03701010e6e01b8678870b00dc5084351806e289a1a6c037131d06a60e680e682e30dd458940ed8cb22c12069c5ef05de15fa04fc9e90f1901fe07680d300fe039407a809f0f19034e076807f01da000407a80e50f22027e1be89e880ff1fe4000884480fb0dd452c83df07c20a7404f8b230c9901e60de808a806f00dc4938427084a108c03f807d00f2246c47d80d318ae06a40e140d3806e249c069890f08ba116c0b883ff0bc22ca42d2892281a700dc49381a9037d00de01b81c301a5057e13f863a806f006c1a680d3097a248c47d891b121e195c0af892b02f6181401b8888869b034c32c892b05f2130c4044037803600dc4368385117d034e489801b0c060d3448d855b01a61dcc3a08351121e248c01b886d08be118447d86571256185426388090cc6331c45f8889070b0dd41d9435188be11745ff434d9226006c3018427084a108c03f807d00f206fc47d890f02be2dfa0b8c45f08ba116c0b84249868609220d2c603138d03361cc80cc80a70c3c029418d834a06320ddc6030375005e187801680f70c3c03d403b807634a21a5c60308610d1e187834c85e717fc179432f8b520f02196c30f1b71021e1de8086865717f46b64259861e0962191c30f1b21073e2a181ce8603150c28f42f58a8614fa002c559000907360e68004837b06f400242cd8a0e0012163c5570009072e0e580048583155400242998aa2001214ac53900090a1e29b800484ff1444002427b8a260012138c54f000909362878004838f132400241c3897e00120dfc4c5000906de0e3800482e311f460b4037806e246c02584c7121e057c47d4037923600dc0258029124624ac47d8657000a13140af890e806f246c0b880370096156c49185a501a61db44f588fb098e26f448741af8992170a0b8c171006e00140d4c65d124505c6404803708be117402584bf098a244c48788fb0002035c66988bf17e61d0c28086e51056267c1b58102806f00dc487804b11f6246c0afc46108ba116c2ad83ff17d100de493815f1256117c230804b098e202425e8037122622fc48d892311f6156c0698cc70eda22244f583ad05ba050c426415f898a001432b892282a30d544d540d388ba11842bd40c598ea18dc2d98a4480af0d7c0b8825a80670d7c0dc828704023172009c24d02e1001613880131066057c0a8824118c221d40d4800511220c3446381c3175a0f92002c1a9002620cc0a881af036e001439287951a4e081402b806f006608a410b83d101162014225827e800b004c4198151000a32740d781b7077a031402c80d30f2a347c17f8a50800b004c4198151035e06dc0d48241175a070414a83dd000a039c3ca8215147506de08b80df037e0fc40458ac9075232720d7c1a9002620cc0a88241011a06dc08c8d1f035e1e5469383f1193a2eb44e241af823207f44f882c1075632720d4c01310660544630887502be0a8414f82990352231c64e830d1122031408c8a190e4a347c6a641a985420a640454013929a25241388013035104fe02c81ae80ef029c10b813f13e9004e03b887501b6004c28083590b4a240c1ff849f17621ccc2f3898707ad09c6138815e8353131c49841a78ab60b94585857b0e4609d4363415f9206252403b8875035222b40af88330026069c49e84bd1262140406d83ff093e26bc4cf41a7920606a4456807710ea0aac02580131292057c4198347122e1f7c0d38931098e204400d80cf129a156c206899f06021b6c3708483090a26644c386a305ca31bc66683d684870a7c1b883de83ab0e9c1ef41a9802606a4463815106be0a7c31383df074e311a041c35f0105057e0d488c702a20ddc14f8013025e31144a84005800a03ac037815e8353170c00941a788fa0b1a005c501001505460a8807710e9056e15b89f515c6029c0738aa7028905464a6894910aa05440d3890303ee004c1ab891711c61f7c263893102b60ffc3b389a1098624f4166847d06a218ac24c41a790aa07dc00985ab02a2075444883570c4e2b0c62385dd098e24c40ad87690ec61b943d182cf03521b7c4568b9d06c220ca0a8c85503aa22444818949002625342d581a7048609ec00985ab10220d5c025875f0ca225440148a6914ca2b0c0a885f1138e006a163c0db0a022ada0eac85503aa0c341878811129207dc009894d0b56231c15483570096006c2ad8c6f0ed21d8c4c386e50f46131c5da893101b620cc1b588ad0c1a17cc24b862c83ab215415481d50dc2261c0098949049f16bc121c1f703c7))) (q (q (ReplayFast.packedGroup 6 0x40669b893a81d70c1c5dc82c3020102fe1128afe80ef030450d81031402006c03b8947182a256203bc01b000600b405280a109ee33dc0608077081a149c5f940a581d6037c69740a19a9220f203bc003005a07b43bd894701c2069c43940038036055403b80030416085405280a1028a030409c89a509862fd468d8831038e054c49f80bf0ed904e609c81c6807f0acc01f416f8d7e02120b6c909126e30544aa413982da0294001820b003604e40738ae301820f1420489548273029409c8304814b000c10b816e800701dc00180a501120f6461d416f82320bfc530808a82db055400d84c70cae24ec486895908de197402b896509ee055e12b883c80ef01c403b4155827228641d68a6082a7250c4a38b03127d04fe26e82f48273028409c822900ee0bf41f1413984420ca2078c96310fe22dc4ac885f01530cf466540a18142087c19440a58452028603b813e812b30b44a1409186ea2784654877709b203c41964071853a029a037c36906ea2272036c8611746208202bc47d081a107a009c62706820d6449088b7002620f2019c2bd091d00c61af82a3053e0a5c0a180910142029412d81e70451004e0f58013085e10e411d8b250eba01bc102805680270d7c0098139006205b401984590c4a055c1ed806d00de08fc0e4403383d601c40bc815502a61d74016891d0046099411b844f0152022a018c01303d630ac136816f02aa353c01940138026114c22c80b7084d004e1af8013135a024414f8170802700c4136818f127613ac0f5835f03da004c04883a100da226c0ba80c1012a00b443f875d01be206c63e89e70dc626844868a8712b100c60ab803108b1004e1af801304de0f72018c1eb02aa00c43ae418f8a2e142c22c417183d629c4132825d00de08ec3ae8c0908b103160bd80c50c69042e468817b07162ad431b40b78a1a3442058c18f103602c4000893b0cb606fa058c10b11a202c41b983208163234408580b712ca06d41ae8a5f16b6286c0588ca2816f234408582b7031e07c40b88375195224ec5e18b5b0cf602dc12385fb0de2079431c842f04a5091e1ba81f988aa11320dac8b7107a23440c7881b130a183464081c3036a025c4a386a902b9042e085893b037e258c3b281b5836a25940f8c17b06ea295c4df84a319460cb20dac9630cba06fa085c9591512063c40d800111a206d44b283750cf6042c39989870c6a166c00d89bd121906d664081b50e76063c40d889b0386006c4868c23128d06d64bd810b831e206c08581b51079042e00088d101a2127c2758501021625920dac18f1036000461088d08313062413a83cc831f335c0c7885f06fe25940ad8962831f2564263893b121a0ffc261801b128e071c4b1855b081a16a42f1415b8cba071a070c0e1022e056a075c0eb01be1d720c1c24d0c6504ee3ac8b6914e502b6166827f0f35025e19388c3015a24e41ba80971152063c047409783060c9c46180ad12720dd449b89330276025a0c1c327118602b449c83751b3624ec22381b506160b1c1f240978cae025c14583df0712094442882931b3620bc00d85a90fae236c0e18455125e223415881830ebe15d447f8403153e092437c87748307266454f88fe812f183c00d85c504a221446cd882f068616a404b85df0efe1e1c3c087a50daa27ac123824b071a08c4116805f03e1025e00d825110a216a404b87690eea15d454e841711fd025e307801b0b8a09444288d9b105e0d0c2d486d5048e092c118822d0882025c0c187a503e3195c00d85fd0fae236c0e1844d125e0e2426d8644830716a43af8c6c82ff0e24226413b864e230c056893906ea366c41789371266006c12888510b521f5c46d81ed03f20b7c15385f714ae18d463a85bb11fe10e42c58301038611341638271125e0e240068647081a0a2c49d8a9d0b8a1dd44cc86f90efe092423985de815b24dc21b8327118604ec454835d015904ee49b865d11fe09444288327118624cc49b85a9038624bc0c1801b0ab633e4206813b18da1d7c2eb8a208277070c00d8cf9038e00a4497880d027618f449b825102fe21420c1c3271186070c49781c7101a23fc09d863d126e24cc12888510fae236c00d802919f20e940bfc1ed03f207c40bf888d056e32b45c383ad05b62e820bfc8ff081a156c3eb88db0562309c087820f04161c7c24184850cd21d340bf8183073614c42398463157230120c1c2b10ab62d1c61486eb0ed202140c1417f808e013c114839b02fe02221d2c40d0ab60d142d48c6d0ebe1da43b38763132a1ce44cc86d50e3a1e8c042857b048e18b42ea85c7045e10fc2678c05006e0ecc0278b4707490c9e32c893b086224dc11ec663038d063e12889390c361a640b98a56811f0ae41ef83e10112023c0c78623064e297c4f4823c88ab039c0e6800288a3052c0a683d0889b0f7c1f081bd0111111e49d8251088e24e2225c3b10111111e0bd81b514b231d41dac5bb04a710e41804251876a094c4618371126e111c49d843b04a224e432e81bd039a080405d83de888f194432b893902be2a8431a4253876a196449d843b04a50c4621083e480730dc401c831088770dfc4e0442184ca0974050819308410ed61da89390b6a16cc3cd837f0c3218dc16689370cae198c49d88a511850ed649b83b511860dc456d843b0f0a082458986510622) (ReplayFast.packedGroup 6 0x3665483c916ba0854229862f060208ac1e48b5d18ea295c048829f1ad6050c1c58039001a064c1e388f1039e0b3205dc835103e0aac05d883b003620a40ee883d02f6087c0fe84c3097a00a411e89c10c6e31d40c785b3114a23c20fec8350036087c237883102a620bc68e8029047a270431b81fd0456350c2c58070847b0ccc1bc88d9006d08ee2cd85a90c6a08de1bc803682a710342ad83ff02a6015a10fc1bf038e070c41787f71062035c2e941dd903e20a400d82ab0c1e35240ee821b838620c20eec55b00962a7c3b686bb08fa077205dc81f062a189c05d8387053e194410d882100360d042ad821f0cba06fc4178323044f071c3fb421f868218342d282ab00961b6c37086750d06261c3d1856d0c5a197424a81dc843720f40018aff178219742128287010d02ee32e8651107a0c2c10883df039a02ea10ac9bf09b2129c3bb421187c2112c1f241fd8c6e0e2c2334157879e02c412b883d02ae07e44ac855b121a12f40bd893b16fa18d41ff886e82af0f3c0ab8003079e206c0fc8963016221fc14b88b70792033c04e8959021602a401b41f186be0de445a41eb8e72120c34184d506950796206834b0966120c08683ba836b120423f83d081f30d0c307843505661142077c47f09e61262073c2bd0335002601b800901ce230c12b809706d6006c49b888d10e222a4154833d11b224ca073c8c306f6039c04b81f918f2071c40640e791860dec0d08c01126e02ec32b893a8013039c0da837b037e03e400486ad01de095c638830f198103e61bd80f9037d06d607381b51199078632b81be836b131c0148c9b037d039e01b80e706f60e041b7889d0666219446488cd0556061e46c801a81cf06fc0da80e701f31ab400480f91a65002628c863b0012288a073c1b5144a06fc28c8037181e10a4081863b0b36006c0c386e1059e039a0c3c987030e02fa0e4c61b115d06d60df851909822332038c6470c920ec417a402580e20092047c35d011d069e20083d082ab06dc1f2413b84162c0400d41398af615fc13a821081e717d4243848b056e0c9417180f30d020e8a01bc85b034e00dc32e885c806f055409c81a702aa215c01b883f06ea06d440e801b195235bc09d8851109605c61ba89ef0e66261c3ce82d1137904ee4df80fb0ea100de0b8884110ae069c0aa81250036095c14b885b103a210c425846f035a033c155833f0276217c6d5817b14620f3c1698523006e1b8c319875b09d615320b8c1a702e220741bd81a1180202ec6a3885e836b0dec0d08c010176217c6a381a682e3058442b81a702aa06d442984bd109621440b889ef10861cdc19f86e5064506d60aa80cf034e06b41e4801f002e0e2419983df13be0c2c32b885e834f006c0e4885d034e055409281c3037e214c428847d036a1a6442181e10c6a18cc199837506f613ac41f881d01ae0aac55b8dab0276215a0f0c1c910ba069c0da81bf10a2055433d86170c32215c47a815f09120dd440e813b107d06d62cd81c310a606fc428847d1096069c0aa81e11082215c2ad81b5154507862cd81bf10a2212c0e1885302aa043c09a88568393070c42981bf10a2212c42d815510ae16940e48841021e04d400d41d380a62b420e4c1c310a606fc428847d1096069c0aa801b0ba606d654b80c101a220fc5b68b5a834f055409cc1391089063e5158c77076a27020b8c4290d32114c1da41558ff205c40aa885e82e3006c42b884b10b619644228d470396131c42881710ca221720b8c003108217f42ad80250986210c42982b10c1e11f469c41558036215c425855b098e21446a884c310b6214c0e3865d081a11f4237885d083e054e67f8b28806f006c42b804b0b360ccc42387f9027221141b1837b1086207415580cf027636ac169885b0db61b8c370884b0e7226643538987137a31b4537885103e60ff425e81bf10a610341a38ac1006d04ee067885b0276051632b81c28277212c42d88531a8e11c40df88508273196417c885e807f018402f82b1007d048e17a84390c3e15044fe4117832a0f8a03cc11700f20f8a08cc33d03ee0bea08bc1cd07c5040620685c50c8a1eb43d587410e5212b42f6832a81ff16bc0ae40eb8dc61b844d08987187d03860a681490775037e2618943000608f446240a9855602a202cc3fd0b622ca2016c61309061c7a001c059000600b44eb4003844e000a016c4c300b2241402c890108fa038443580030036156c01680df0e8a07840fe872514e6212c1d6890d11460b1448440df8036156c23e805901c221ac161811707a6286c075890d1146037c1ea8829038e1cb466f402d80360164674890101c221ac001802d040a03ac42581190112242416e80ff0ece095c4d0882919be071a07fc05901c221ac425890b0036156c16e86510ebe24344cc83ad063e0f7c09d838681c3016400180e113a503ae4fa80a70289029615581d280b3130c02c811901fe006c0448aff19ee071c2638105000607b405280e70202103456781230f39029607f80590232022457f81c7022e000c0f6801b1a36251c49f8d2107fe156c43985710ece2684545883104ae0292073c959017f195c4aa407792aa19444ab405980b2131c03b81c680b3000c10d805901ce0c2203bc9f5014e01dc0a240a58ca6251203bc003005a27d405380bf14020294075820b00ee)) (q (ReplayFast.packedGroup 6 0x2de403440c389660bcc2918250815f0ad40a580c3090a02bc3a184b080cb24dc25e8943012623bc3f582e90562094c65888390342258c0df84c7003600a44aa8909102e103461381ad0362083c106806504b619a40a580c3090a02bc3a1896c84b70e5c0c6839a8343094c41c893707320fcc0d0825a84df033c18788d484b70ba4049896104da21ec62d825a84db32a41ba89bf1b0609966ba832c84b7033c19f88d484a724dc1e4824700ea21ec1878199034225840048a23043e186453f41a18ca606fa0ccc24710f6258c00d8a25027a25542ad896103ee16bc4c582ce80eb0fcc03a836102060dec4b0860d048e21ec1bb80370666205c48481c709ea255456681f707fe29b43164075902e07041f98c010342303453d8075053a347a03ac09112c607046008c0d053e0224484819900ea03040e3801b0986250c29387c112a9091e1b98a2913d2328400a4083919a091c44b81c70106096c66f825312a9096e39687390986250c29384c31286006c66989088107096c39887a30105096e4aa81c719be094e54589a4810725544b182a901b623bc3f587370dca028419982d703ee00dc1bc808312c2040c30681b5836a15a436f42519782258a123c0031199075614f835f07f2194c0ea8962848b07dc01b81b502060d7c63941b58e621e8c39681f303f6012c30682ab0dbe1a0c2d085ad036908fe39b86e50002233406782cb047e0ccc1aa833f113e00dc081861b19260e2c1fa8a67112e316c4f381ed006108fe00088cd12aa1ccc4c387370dca033c1918897052e006c0818909014a26f40f681f70b3600dc4ef83790286108413b423d93de24220d9c63d02a607dc2cd85af12c21a64081821f107206cc37280a501b6033c1f94235898e205a10fc37b091218d430b861916d506ce31e815303ee012c04ac7690e86006c484879d126e06fc25e802f01260252012c0250365085612d80368423020c01b40df81be220a009c627002624620fec37f087618dc166833883d3025c438405988d601620f2c6c30959064e1bf803680fb037440b81e5103600a400d881303260a5c1e783ad00fa1ffc3fd82ab0479079640b865701b906ae158868281bb03740f487fa81bb079401b80dd1002196440d843b06fe06aa0f4c813037e20340e1880f08fa201c1ff81fd0ffe079401b80dd100219640bd881b00520cd40f486331456166c1c187f7188203ac55541e989d609ec56b81e883fb079401b80dd1002196440d836d192606ae51585b3035507960f281bf10190796403881701ba200432c817b1036204c2d481c3101e006c0e7c55b039d07661c9832e81bb204c0ec80dd006e0de45408d170c6d03760ec81bf101a070c4078807102e07942fb8a0503fa1fec1ba89e305be03040f680dc83fb205c0fb80dd0182036c3fb8489036e0dec53c41e5901a295c31b87fb06f607dc3fb8c4101b907660df880d100e0ffc0e1880f08fa205c27583ed093208ec399898703a326f400d41cf937a021c3af41ab859a06aa08cc2ab023106ae13f84108327198c400416788f200da040c33f01020eec36584ef029a184c0b386b10d6a1bcc33a824505b2076411a40b585be02d41704191859a33920a9c9630cb22332097c3551861048e000881281ab0aac19f8c30817706ac4004011898e26fc3c880110f1902162b0808480f301e405d864a818f0ac41cc8a4880e321ec00d80d510d601c443f87b902461fec43b812f038606fc4398871153e031c3b64123838e0356038865710fd021e301840d0e7226646088cd280e301c43fd84c710e221ec43b81c7098621ac439865d08de21f40a9801a80e3064c0438861075a01c40e1887310d606fc438887b0f7221dc09780c70e76006c0e88af0810f01c4435887b10ee021c09740c787fe11f44bd89eb151a12645c583d701aa031c27e83ca810f01c40e1887310d606fc438887b0036308c39d89eb1af221da038c86b10ee006c43d80710516156c0e78871097a21cc2068603010e1dcc2eb857a810f21cc0c9812510f6219c3dc802903ba21840438bc115fe064409141dd881a1c740cb8603184e043c106820f0099073e0c9887b0cba077443e8767134227bc40f837b012101c60c9887b08de049400d802910ee156c0f2865d10fa1854038823b10e202742ef83ff137a16fc594875f039e19240a085790aee2654430838919b2218a0f2c19310ee006c2ad887b08de219c3dc877f0f021e0c39c899913d61c640ee8871097a21cc602840d0c061a8c0278b7b05ca15ec13a83fd0a4a07920eec65d137a21f430a823a80e312f431e86150476177c2df8071085a10e42848c1b0b760de451541cf93fa2f042fb84b9170d064e17c8864825f04bc432865910fe071c17c87fa825f21f40e381c3037e1fec4398871025e09ec5ee412f837e21c40e18873038e1fec43e812f031f174c00d412f8182034440f837b036e05f431b863b08ae2d9a05dc2950111029e2cd85a9192600da007c3a70286003a050c211014e0ebc51a4091861604ba006c315106a02ec006883b0b4a02440e1801b105220c4676840d037e32fc4174091862a02ec006865d107500361e48ca916ba085404b800d14b218ec31a883d1ace195c13f400d81221fdc00d83c916ba20d42cd800d038607e441488311042043c09a400d87922d740068a2b0141) (ReplayFast.packedGroup 6 0x17c454b40fd86b603f207fc35b01fd048e40c894511320344546872d0e72308c00d411d86820d14085c03700e103b63ce87670e3a1d7c39c83ff081a11f466981c7083615145fb409f88fa074a043c0db007501fe067840a80cb24fc2c2881280b7124c004818c806f004401b80438cae009a01cc65d004d004600880390161004601b8065119a047401b8065119a12bc0328037119a195c0328037119a004404b80430f32016c03f8c750602137431a813d11a21384014864680b7062c02d4075824624ca02dc05b00cb00dc331802680b700dc4668d6f0087064c08e40118086004401788cd0326233c32e8036802b04f465c40119ade03a407d8043013e00e400a805b0326059c00880fb00ea0b9a00ac05b0086064c08580370332059c4df8657002a0fa40b6405b80ca00dc02d8087005e26fc17380fb0eba194c3c94087808607f4466405b808600dc15d8279005e0b7a021c6590162010c33080368087131c0a782f9103100de0df805b01da02ec04b80370086021c0818193119e183446683330386080c2d288c881db071c01b819301d90686206847d07fe156c24c872d0e7226640d28683159e1a8c17787fc81db025c00088190cbe009a01bc05b037e068404b81c3038e07540f68075024600dc076879110320af451482e1018207c2076c001119a231445e88cf0f1a169454c8a290ece20944d0828c806f03b40e381bf012e016c31e867b006d075607681c7037e025c02d82df0bee075401bc0dd000200da0eac2df05ce071c0df805b012e01fc15c810303860684100860d03aa025c01382090b4a048a104c203171d07c6400880f100e1fdc1a9847d03e214042f38761040b1694013412382462322101c001118a0574412420190321d5c6a240ed81da016e02d818a81db075c46688d101da07f651988ce80b700bc032844d01a60f94212805b18bd066630b819883e30ffc19841d7837e071c07140ed83261e640768617027a18d20eac33b196900de0fe8036837709041154009848200220dac1f1006d042e085803681e309040784039807200da0d9cd61006d06c61fc8036818b031401b4031806200da0d7c3e7006d068656d803682e709040b94199871600da035c06b006d053e0a78036831b327c01b418b991600da0c4ca51006d050e0a1803682e309dc01b416d957a00da0aac201006d054e476803682970a6c01b413d8b6600da09bc255006d046612085ba81ef0e0c01b40d3853e00da061c25f006d02f61308036812b16d401b409384ba00da048c36d006d021e1b280368107081401b4075841200da034c2a1006d0196101803680930ddc01b404386fa00da017c371006d00a61448540804f00a401388cd02a60be40d788168053009c466815305f2205c4b08615098e006c26189371212250c4aa847d039e0ffc2ad859b010e281c3968c18804f0f240138029102e01d441c808310f600bc4b08375195227840218264805f009c01480751072140440b83c9010621ec00188970036130c67989091286255423e840d0ab60ffc5fb849903da1cb452f87391332040c25880d3069d00a64aa802910f6009c12388390036034424987eb0ab600bc4b085010092070c4a18ce1121211f456e816d0f8210341ff872d0e662a8c39c89990e3616b4258857b149a062420d4049805e2584014887b004e091c41c801b079224244f78733130e1e744de81ed0b362b3401b89df04860dc4188402f805221ec01382471072006c024872d0e7200bc014887b06ea009c00d81c303f2250c4848c23112d0126014887b004e091c41c801b01a200bc0e18943151a2422017c171121100a6013802f12aa01240148961047e08f2014c9550092009c01780d7005225ac4844029805e0d644aa8049004e035c09283c911de1fac39b86e50646194c44b8963003600a42ad818b14d2277c12240498092040c013802f1212035c1ff806512c2140424f8733130e0754127803680cb035c11f878908510126013802f1212035c47787eb12aa0ffc01d8961047e2a34032403b8c1a140424f87370e621b943d181b5014900be01380d705960f243f58839005e0dac081803b112e316c024833d013201960e1894280930f2401b89df06ee055201dc36b02062424013801b07ce255401b855b07fe0462017c2cb024a00bc62d802904ae258c3298960805f0dac081804b005e25841bd821f0122258c01d8955170a0b3c0fb86e5012900ee30c8c54805f0dac081802701ae13d41a084230ca6258c566813c804f24dc11a8937003600ec44b802f020612f44a1802712c60e9c310895500922422013c02f02060dac41c893700ca21ec067803b18b6225c1548093079201a4013869912c20d64137838907c2068c4f64069805e040c49b83630179019652f835d137e35d201dc02f020624dc00182970f9a258441c8137005203da017c93700ca12f444b8003029600a468a8963102e250c4848093003606fc2068955018600bc2ad8a0903761cec39f820b13d61c6c39481970af6172401d887b04da01a44b0403b8ab61034307889711de1fac1558b390e3e00b4242803b03ae31b42b881b3088a00dc1dd83e7073a063441c414b826e20e412b80bd033104de25e89431212006c2068ce10006205c04981bf035a030c3a184a5006a04dc43d80c104da2e844b0821d00d3)))) (q (q (q (ReplayFast.packedGroup 6 0x197446780b900d2195c0bd80df0c6a0e4409e82190051037e19980f7064626bc54540c5838602e603488bd119202ec43288cd0f8a231404f88010172056c467407981da103409a8589018a0444089820f08e601e205cc8bd017621943e280691192027c40080b9119901a645e88c9119a220c034880101be056c46780b984d6071c00d846f081a015c50680c480d3232445e80bb10ca233406b8069031e2312034c0bb10ca035c0348145119901a646480bb10ca23340e1865d119e05ec00d8175041212e4500811b060a0c2405c823515920afc10b878d05062c8c44e80a900d1046e05d8865119223340e1865d119e006c0ba84b9140208240fe821f113a022c08d80a905fa0b0c0c4878c82eb124c05d886502f6233411d800b005207f410f8b23085e10e444e86330c6a058405480f68237232405d8865092623340bd81c30036105405481750436087c045811b1402061410c84b5072217ec31986350ace03dc2178160830b002c25d898d05062c8c0348184823705d410d821f0116046c17f84b7097206242fd80290aca1e320bac305097208ea05dc0bb003500a60058029047502ee12580bb117a00dc46688c90b520ffc4de81270ed21d9c46286e5134205d40e18acb093e25ac32e85f109d6233c1118c0e82eb02ec06880c1119a070c32e88cf16ba0b9c17082bd1a49049e2d489bd0ece1c741ff840d0ba605d4093841c849722f401b88c9119a16a44de875f13322a7c32b8b3282eb16a409a416182c20c02039c16100e500360ba800c82f305e400640f781ee0032123c27b001906e60dc800c81eb03d400641c5838a00320e0c1c10019091628c800c84870d84006424186f6003211fc37300190396072800c847b146c006400b8c8e002a11dc64b001508d6324800a845f1934005422d852a002a115c3b10015089e1d7800a843f0ef4005421b877e002a10cc53b0015082629e800a84070e9c0054201875a002a0fec3b7001507c630e800a83d7188400541a18c06068206ac34301a9075e30183f0807f0d0c01f417386c605ca04cc0010131075630181ea820317f4080410983660d9a057c109015d074e1a08422836f13dc0db41538b3e09ca035c15303a101a6034806a839f0b340e740fb81f635ca0e8c327118506ce32c83130015059628a81b28163059412581490161073e30c8a56836f03440d6816a801f003c11441af850e002a021c043014302840054009819e035c00441a5856200fc20c8248832317a42f8834302d60c6c02f822f045a0d420bec17d001905de30382b10d7d01063a988bb00810126006804902ed06361ae867082a31434006414f90e222340788982825f03440678870824b0b3452a40e3845e08c41e840e181a21192056c24d0159035618d8435045a0382062c55b07fe2ca2021c63d008502c614983ba80b70ffc16b82fb0dc617b44d08aca8087071c021800a807708dc0cc818d032218da009c0d3046e0f92005c0b110fe00ec005830f10362a3c01d80b110fe002c187881b061a23444b1801312ca071c486867b0986006c2378959128e156c11d83ff1155004e01c80b110fe00ec005830f038e206a005c0b110fe002c49d8013098e12f440d89471902259402d833301e2031202dc03b021e02c443f805b001a06b4067807a80b7258c331805a8027002c0df893a8017002c40d8013038d02de024800c802700e4005881b12ca358c4b180b110fe00ec15484c3121a251c2378013001a04bc06a80e2802719ec1bd863709d6256402b801a801702c443f803b0552000406b88d1001600340098c8112ca19ec1bd8635121a18dc2cd80b7027a25641ff81f701d60b52009c00b001a0004468801312ca19ec6058a1c802702c443f80d712c600ec009832312b224342d283ff01d5002e4ac800111a202c443f80d7024a1b8c3708675130e1e8c4d08001016221fc06b800b029e2592005c963016221fc00985a50015053e46889630cf6243411d81d0824b02c443f803b0552260c0a889e700260cfc0f68965006222da078c34906aa0026004800c81c7084445b403b81c62594640803a81c7226c071881b0006358a071c89b0162006c43f8125029e003406780f1034a038c468823702ad03c64ac889b0162006c013803b10fe198c05480f0834b00ec06282371a81053e44d80270076095c3b240f191a20a5c45b403b913602c443f88f70fe6069445b80f112ca004c0df826312b224ec486801b00060ffc40d814f01ae06bc01d800c81e3226c0eb88d10006206c058887f04ae003406781f9046e069445b82ab01e2006a0d2c89b034a0a5c0eb88d0834b25941318965113602c443f8003103605040df89591276059c486405180a200120c9c1b70019063613f81b2801f0a1410c400d907200344128663001d01e6003839a801f00344128659107a0be4113400d803620d441c800d1046003c0a08079105220e42d481bf105e26f43af8999153e086a0a0c0d3036101e641a8839001e20a40068823107a18841d380790036104c0df814104fa20c441781b10b52073a007c839001a208c01c883b06c63524007883c8317035c2808359093e26bc191416d86320c8a0b3c5af07fe035c0fb816715a217c42f68c331769059e0fb85af0e6e1ccc37289870ae62ed204cc0d7061e02620a7c0d70ab60ffc0fb85af05f6) (ReplayFast.packedGroup 6 0x137401888af067e018444980bf02ad0186409800510ee0c3c46a8065020a0452018c237006204dc04181588017006c0138019000a21dc26381c7000600942618933112622bc49f89050cae10340bd80610142090427b8a030052148c2c5800a80c308dc050405380a62b7202fc24700dd006600c8617087210bc31a86330482017c2638161038d017e00288770d3222bc15580190c2e18cc27586350482066419e8439085e012c47387e31026033c030893302c2241400d81c3127e11f40b68add081a2fcc55b88930e5a1cdc29186f30e721b9435c80b5159e0b5c09581f50c8605ac02f824880c3204c00288770d3222bc15580190c2e18cc27586350482066419e8183007f24140d6800510ee033c4aa8617087211bc00d84bd127e195c01f89ed061e224c07680b50b7e148c57d87550a9900fe49f8105021e224c10080b506120bd41108116803303cc672801912661454319817b03c2255200cc0f319ca006401f8699115e183c449800510ee020419f82ab01b610f402588e70fc6255405f815f04fe071c0e182370c66204c49f890508fa006c2e2840d03ae02bc36d872d05ae2b740f781f509e60f441c2816e807f006444980f319ca05ec07680b50c6609fc24980030a8200d604e84b913e900660798ce501021a64457801902f631d4319823709d609fc014c00510ee0cfc15580db11ce1f8c0148c311aaa24fc36d86e30dc2130c37986a70d6e268440981ad006a06dc58a86fb00c2017c2f6819105e203ac18b81ef0d1d00a60028877061e204c00d84c30052241449f8523081a280a00cc019017e057a00cc2370d3222bc1cc860f000a21dc040833f0556036c21e88e70fc602fc0808d550db61b8c3798a49086a00fc159823108a203540fa80190cda10044824101800a21dc18780f7838e204a079c125017e186431980f189ba00a205dc61b033e05cc34c40b182e206a404940a3838a0f92049c3df07c2052c212400f839a2f6a002c00f000a008e01c8956801f00144ab89550ca202f446481bf0046003c2268043854a022a011c00512ae02f4464835d115e183411f8333006e2b3449985010c5a1e8c3988039000a255c0e181c7127e0a34409400f817a23244f4804301261dc41738023001e0f7a021c0bd1192010c4098037000a255c56682bd137e0b8449980e506b600e40e1893f02ba182c226860d0406040a007cb13001d00ce0dd8160801b0dd42264005817a23241ba800d039e00cc31b819f0c7617dc30b89e319ca113c22b800502fe028a002c19301ca00140c081788147003405e88c906ea00cc31b8905039e185c672843d0bee0b7c0f689e3018218ec2cd81c902f618240e1893f01e2025c0e3881312aa00dc47387e30686006c0fc82250b8a040444983e50a56043c61181a3084a2bec3a1873d04ce1ac436786f9010a00fc0584033817a232400681cf04fe339430b83750c6a162c01981c7102603c404b824701a213ac0e1893f006e239c3f182c7120a0f841f2838902e622bc1a180890756006c4498c230e861cec37c86b912f60cdc0d2403384e2002a006c0f1017a23241ba8955006e195c0bd8a570c6a31d40dd8ce502c202ec2c6858b001608d4045822b038a04fc1f28033096a028c0c085fb001a0aec4b440f1817a23241ba895511f212f40df865702f6295c31a8c7519ca162c0058235045604fa05ec3c912aa198c03ac1c7037e01d2049c20703fe1dc2039c6350c6e31d409e815119c900ae05e8093005601ca076c201046903ae1ca8397183a0d3206fc4c71271031610083e281770ae4101818c810f0ffc04340b9832608fc1f2408b8456089c04540b5840208ea055c103067a01c2053c1f701b625ac1aa8a12812307041f24081848208f431d406f848218ea00ac429002901a62df85c503d607f411a404f80d207440df8279002b005403481d103c2233200ac06903a206fc26384bd02f6006c464804f05d21a0400a807101e60adc1d185fb05c61bc42b3821d1836164c0ce82f50015013e00d88c90ab601a40e881bf098e200425e88c5117a05ec46688b90f8a220c099804f03ba0e2437782590e6a01c415382b100de02d2027c23b015608d200ac04f00d2074426388010096156c4668133117a06fc32b817b097a231420680150e722664351857b041616fc00582350a4607f410f821b096622740458105025202a40c48c7f060d0056040806903a2131c40088cd037e195c25e88c5117a11bc36d87150ebe301416e8c6d0262005405380f7014a2272040c06903a2131c45e8801119a06fc32b84bd118a1034237830f0096156c45c87c503ee07ec0f9801501ee024444e80af0cca1b1409c876d0ee6266438e87410efe14846028197158215ac1e1812d0c22170434b804d04d2177a027c06903a222f425e88c5081a23340df865719de131c400855b11721f1402781f703f607cc00a833301ee0244067889d055602bc16986650db61b144cc8138809f01a40e888bd097a231420688cd037e195c677855b11721f1405c8015066603dc0488109019e06b417b889d0db6013c155899905f627b42bd82e507fa04342e38080802b05ec03481d10f32005431a40b985ba03c40048c7a80d302e42618069119222f41ff80bb10ca2334400896701ae03142d481f701d6279a062c0bb10ca22f446488cd018a)) (q (ReplayFast.packedGroup 6 0xf42d4865d121623cc03c84c312890146019801c8093131c446403b803a00040bd897514ae0dd465484530856002c4df819b023100ce0e0824107c2010c048402d805a0f4200ec027009e198c000400f8b3a169c2b483eb0782184c35d400b98ea18d40198636800306fc000800b003a00140078375048204bc1b18103046e009c03880a90035007601d800a801f003c045817b07c2007411782990c6d00fe123817d00a205e201ac63518ea162c08c402f8d3231d408c402983320b22011cc750591002e00280010016009c0df89390386242c4a2802300c6000c00d8b731031008e01181c3121606fc49c88990052071c0914029838625140df89390fde064c01a83e102060ccc11f81c700e2026440c40238386251448581bf12721fbc100822b1132071c04488190246027c05c8070801700040028023001500761f083df037a02ca005c01d0402002c05a822f007e0f8a00ec1c3004e16940df801d045e08ec30481eb03e2006c0e38103161e150408e83e3011a068c0c98029005e0574446807f03d100be4978503120100a6037880d100e14040d0401d8386080c115808b02060224007860d023a0074014802f00da00da017c1c3004e16940df8c6318f201d40ae80b68053070c0e380270b4a00a200ec203020618340e181bf005e0184024801d00ca24ba024c02f0116070c0244061805e022c007822b0112070c0df80b701720074038892f02ce2402017c20302060474306808b001e08ac04481c3037e00bc030807103d200dc0e3850105d6201a030c1c71882203c40688070c7e1ff2017c027016e02e4038839f0035008e000822d0112008c00580c48047008c0308000804701cc11681af0002022400282030116040c306802f0046003c036c06d00eb06fc03a809718f101d607f823f00e20c3c0b3888680db318c0df80b9012e019607e8900804700041018103005e00140398023003b080c0818389004e06fc00e888d03d201940fb88bb148500761a2860d01fe007403681d9110d008e1168089035e009c0df892f00462402017c0010406040c306808b00e606bc0028075001e0ccc01780b700e2318c1878027037e22342d2815c80eb00040458073035e0014024c0750406040c306808b039a0e2401381bf006e04742d2800f00e202dc1c7804902ba1ba439a888c80eb223c0df8037125e003c480807107fe062c05b4073845a000403a8005000208b403b80730b5e06bc03d81c70053203c3fe81bf101a201c014801a80f700041168203020601cc0448005038e205c0df880d100e008e0ec8071004602e203bc2010016084a039c005000208b403980758582084a039c03700e208b404481b10206022c00780b7038e200c3d781bf101a021c403406f901e072c1094049868218344b986f50f3e267c18e862d0182051c0b184eb009101961c482031aee1cd2000c1bf000100ee0e380dc806308341e84001809e071c0e880010032197c40b40238a020d6c07e85e9004500a609a82ed0b11008e2d783ff05220baa00cc0dd1031001601180310009002e1008003037a109410b89f506062bbc16180b5035e0482002c0290032001443b800b12ae012c01381bf1266241400d850101b600ec10081c3127e2b74206872d17e6148c05a822f0b7e075a01dc00b12fa255a014c8930032001443b800b12ae1f8c0df89330a02070c49f803b01ed00660188023003200a4031c19304020f8c044822d047608bc01fc1f1161d006600c8031801601da00cc8930062008c0df8813000a21dc005895700320d5c49981b311921f8c01a88af0132070c49f40358326080c12183e08063071c011c00b00450066005895700720064014c0bd1191006605b80930016255c4aa8651016e064c115815507c9002e00c89550016198c4644019801601d200ac1570035002e00c8027006206ec0318029126612f401a86310016224c32b80b501da0bd40468b228017001443b803506c622bc15580630016204c12081ad019e00a449984bd127e0054187810f13d900d6031801b004e01bc0318027095e001443b82a900c6002c40980291266005400c8031037618dc63a84eb048a00fc672402980c60054018800b0032124c032824106c618c44578029112602fc05a80ed006a2c8a014c00510ee0aac27b8813035a035c473830f064602fc03d8029156e25fc36d86e30b161a8448286f30d6e08d4625838903210196031801b004e0194037c8930cae055a032c0630016204c002887701ae005400c80310376006c01388e70fc60c3c19186db0dc624144d084ed0cae05ec31b8c7509d63394065849f066e160c2c583fb00a60f4445781ef041a077a031c0150062002c409801b004e00642cd83c9000a21dc02588e70fc6070c482893f001210340df893302da11f4449829703f222bc1208631055602bc032860f00de0b5c0fa81ef0cde01cc295806307520e140a985f280c713fc03183fb088611b4398844880e711f45f981e509e613fc1c2406f881a012c057847d0db61b8c33a83d5134202142b180e113ca110c0d34065816a0804030c2c1045a084a00ac019006206ec01383c9000a21dc0558355002a186c11e824719ca162c32b8053840608d201dc0d700a500c6005801b0032001443b8237027a02540a18ce50712186447c803b00e618dc499823909be) (ReplayFast.packedGroup 5 0x1dcc37289eb0e3a029459c8c05032e07cc003800f025a0f4402686110b8208cc34b4025840210342ad86a30af6082c2df8aef01d9008e155840d0ab6033c0d6804b004607ec0f980070cca1a2436281390eea1db43b986b913d6003c38e816b0ada065c03340238ab6012c33b401f93da047c1694017802e007c1998044802b002400e817b046e23e40b2823702f600540a182030051000e004801d0002001401280231272000c49c87571031000e43e89610422040c19f82ab09ee036c47987ef01a6000c4858a8b08f6016c39b8733008e07b40fd81f30d72261c114801b03ce26f42cd85a70b3a030c228805d02d1008e004801d003608dc0ab823702f6034c1ef828f040604f431b80f10045009600e8009001702dc06980328013006c0058009004a00740008005004e00ec01a803d008600b401c88990eae24e410080fb0e4a2efc3c9821d01d22e82021c65d11e500b60218097097a00e415886050ab61fbc4858945021e10343458049015e008402c802c809302143b782e4808700e43ab403d8072206201ac23f006a0a94044808b03720f8201dc1030406023a01ac23f00670f7c1f281c50115002e0bd801d00120dd463a8a5712ea00046548033001604644df819b0946325a019c37518ea25d408c8375195200cc4f18c9701cd00ce07280f503350026002807103ee012c012801d000200240198355004e0b743af876913321b9432e8819019e02a416c810300aa29cc034813a806701c401382dd0ece1c740198103073e00e40548819121604c406b846f180a24e425e8944806707ac101824300a608ec1f083df032a02ca004c071004a00741e48001000a00cc013800900fa0a5c06780318152040a004c2dd0ece1c7404d804b0ab61d7c4cc803d0ed21b9439c835503ee00d4024803b097a00c43fe888f0012008420682d705ca016456082ad055e0f42018c04b0ab60b743af8999007a1da4372835503ee0aa44d582d7061e0364064880f081a075435182e500b200c201dcc41101a31e40a74035900e221c067830f086500ce00e817b048200d411a822b011602240514025800a000400e80250066009c01d80430cba11bc26384c3012e251427b80568087070411f83e100860f9201dc65d121500ce012801d007600ca024c1f709ee029c2f88bf6804b01c40008005004e0b743b389a100a21974012890b1516037a012c01d00e2009c028800505ba1d8c3b3871d0ebe012c001802502060e3c054808501b6032402480050ab6266401e8001098e23fc2618d1b081a14840ea868b07850146002801d000201440018c4d00c2131c55940618096156c16e875f1332))) (q (q (ReplayFast.packedGroup 4 0x1d9c4a287db11be1bcc4d0800b06ea03bc00680d1004207e405d8acb093e223c081848109fe000a008c015012e00140008659009e002400d855b038e00640e1802712161f3c469890100160dd423e800d01a207e41c480bb110e040c30782b102ee269c37b80850021005600080270ca2005400481be802b009c0388005002a002400b8939003a242a00bc0010cb2013c01380050016070c0e380171882006c00281f70002196402780270b5231b4054875f0206266430d869906c600bc54f859107de223a00bc8ff110e006c06d829700610056002807103ee009c2d48009002a005c49c801d865e1d7c4cc801b000200140138a9f0c9d005e00280270552002c1aa8187061e071c00c400b800219640278193048e090402f84290c6e185c0058118802b0aa448588ff038e006c06e8c6d061e035c4ff400b92de002a008c407080a03e2003c0050ab600042e282b10c1e180437989990f4a001c18e8a9d0c8a11fc0a4840f07ee14ba007c6510001002e22b803e8013009c32b8000800f183c0d540038686038c0634001800600e40004003801200440028003002a21f4004801d0002131c40c8961009623cc3f7800b035a033c069801b097a156c4a2890b081a11bc00b889904020f7c19981b5055602bc00f802309de13e401287750eda) (ReplayFast.packedGroup 3 0x196402780030032001c0098756800f000c0008659009e042c19f8b650dc2261c37186b701a200140d181bd084a07340aa8757046e001c275827f02d60174005802b042a166c0f681e28017000432c804f000608dc1408092800f000432c804f0006042c3ab8027046e099c31d859b000e08dc31d813d012a02c45f54007867e2d94370898700960aac000860f000a1b6c5a486f3132a0e6402080c7094229ac18e81db029a001c06681070d8a07ec1dc400780020e6400289bd000d00260078026800700040138651001206fc0028027002a000432c804f0012006c2ad81c70032070c2d4809700220ffc4de81270ebe)) (q (ReplayFast.packedGroup 2 0x43288936800b000432c804f000600140038037038e002400c800b001a02c411b8756801b01c400c802701ae0c3c44381c30036174c6314007838e000c0008659009e001c005c193016e034c1f24007800e000432c804f00060502003c103000a001c280800b00e2036c10281d28017000c01b40078002) (ReplayFast.packedGroup 1 0x4e000432b8003000206fc32c804f000a001c49c806b033202b2003c005037e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2293708 : (runProg 6 (evenMask 217) (s2293708,get4 s2293708 0) p2293708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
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
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h58 h60 h64 h84 h92 h122 h123 h124
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R (R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124) u128 128)
  have u108 := (R (R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124) u128 128)
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u84 Z2682 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2688 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2691 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2693 84) 116) 124)
  have good : Claims4 f s2293708 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3945,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z895,Z1727,(R u57 Z3012 57)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4034,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u71 Z1169 71),(R u57 Z2074 57),Z3341⟩,⟨⟨Z491,(R Z4106 u100 100),Z491,Z491⟩,(R Z1388 u92 92),Z2348,Z3615⟩,⟨(R u7 Z713 7),Z1545,(R Z2619 u52 52),Z3827⟩⟩,⟨⟨⟨Z61,Z3963,Z61,Z61⟩,(R u116 (R u84 Z1003 84) 116),(R (R Z1844 u44 44) u52 52),(R u121 Z3144 121)⟩,⟨⟨(R u71 Z362 71),Z4052,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u84 Z1220 84),(R u108 Z2144 108),Z3433⟩,⟨⟨Z541,(R Z4123 u115 115),Z541,Z541⟩,Z1487,Z2380,Z3663⟩,⟨(R u71 Z751 71),Z1580,Z2758,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4000,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1076,(R u37 Z1909 37),(R u64 Z3214 64)⟩,⟨⟨Z440,Z4069,Z440,Z440⟩,(R u121 Z1276 121),(R u108 Z2256 108),Z3479⟩,⟨⟨(R u108 Z579 108),(R Z4142 u115 115),(R u108 Z579 108),(R u108 Z579 108)⟩,Z1507,Z2432,Z3722⟩,⟨Z796,Z1600,Z2807,Z3907⟩⟩,⟨⟨⟨Z264,Z4017,Z264,Z264⟩,Z1126,(R u37 (R u7 Z1974 7) 37),(R u64 Z3280 64)⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2310 101),Z3568⟩,⟨⟨Z652,(R Z4163 u120 120),Z652,Z652⟩,Z1529,(R u57 Z2499 57),Z3776⟩,⟨(R u65 Z840 65),(R (R Z1655 u92 92) u128 128),(R u57 Z2920 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3949,(R u65 Z23 65),(R u65 Z23 65)⟩,Z907,Z1735,Z3105⟩,⟨⟨(R u71 Z327 71),Z4039,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u71 Z1175 71),(R u121 Z2096 121),Z3375⟩,⟨⟨Z497,(R (R Z4110 u100 100) u120 120),Z497,Z497⟩,(R (R Z1392 u92 92) u123 123),Z2361,Z3632⟩,⟨(R u7 Z723 7),Z1553,Z2722,Z3833⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3968 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R u84 Z1017 84) u92 92),(R u37 (R Z1888 u5 5) 37),(R u64 Z3160 64)⟩,⟨⟨Z386,Z4056,Z386,Z386⟩,(R u57 Z1239 57),Z2170,Z3439⟩,⟨⟨Z549,Z4129,Z549,Z549⟩,Z1495,Z2389,Z3674⟩,⟨Z769,Z1584,Z2766,Z3883⟩⟩,⟨⟨⟨Z152,Z4004,Z152,Z152⟩,Z1100,Z1931,(R (R Z3259 u123 123) u128 128)⟩,⟨⟨Z446,(R Z4073 u114 114),Z446,Z446⟩,Z1282,(R u124 (R u108 Z2268 108) 124),Z3505⟩,⟨⟨Z602,(R Z4147 u114 114),Z602,Z602⟩,Z1511,Z2439,Z3746⟩,⟨Z801,Z1606,Z2817,Z3912⟩⟩,⟨⟨⟨Z284,Z4021,Z284,Z284⟩,(R u7 Z1132 7),(R u101 (R u71 Z2000 71) 101),Z3322⟩,⟨⟨Z476,(R Z4092 u114 114),Z476,Z476⟩,Z1341,Z2325,Z3574⟩,⟨Z677,Z1533,Z2548,Z3783⟩,⟨(R u65 Z856 65),(R u37 (R u1 Z1666 1) 37),(R u57 Z2924 57),(R Z3930 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3953,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z938 u20 20),Z1788,(R u57 Z3123 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4043,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1197,Z2112,Z3386⟩,⟨⟨Z509,Z4115,Z509,Z509⟩,Z1400,Z2369,Z3645⟩,⟨(R u71 Z736 71),Z1558,(R u101 Z2736 101),Z3840⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3972,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1032,(R u101 Z1895 101),Z3193⟩,⟨⟨(R u65 Z415 65),(R Z4060 u115 115),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u57 Z1248 57),(R Z2194 u44 44),Z3451⟩,⟨⟨Z560,Z4133,Z560,Z560⟩,Z1499,Z2406,Z3710⟩,⟨Z776,Z1589,Z2772,Z3896⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4008,(R Z162 u20 20),(R Z162 u20 20)⟩,Z1106,(R u101 Z1937 101),(R u64 Z3266 64)⟩,⟨⟨Z453,Z4078,Z453,Z453⟩,(R Z1310 u58 58),(R u37 Z2281 37),Z3530⟩,⟨⟨(R Z625 u5 5),Z4152,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1515,Z2465,Z3756⟩,⟨Z807,Z1614,(R u64 Z2861 64),(R Z3916 u100 100)⟩⟩,⟨⟨⟨Z293,Z4025,Z293,Z293⟩,(R u7 Z1143 7),Z2029,Z3328⟩,⟨⟨Z480,(R Z4096 u120 120),Z480,Z480⟩,Z1358,Z2335,Z3579⟩,⟨Z682,Z1537,(R (R Z2565 u52 52) u58 58),Z3789⟩,⟨Z871,(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3958,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z969 u115 115),Z1822,(R u121 Z3137 121)⟩,⟨⟨(R u7 Z339 7),Z4048,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1209 84),(R (R Z2138 u44 44) u58 58),Z3410⟩,⟨⟨Z525,Z4119,Z525,Z525⟩,Z1468,Z2374,Z3654⟩,⟨(R u71 Z745 71),Z1566,Z2748,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3976 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1054,(R u101 Z1901 101),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z424 65),Z4065,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 Z1268 121),(R u108 Z2203 108),Z3458⟩,⟨⟨(R Z570 u44 44),Z4138,(R Z570 u44 44),(R Z570 u44 44)⟩,Z1503,Z2418,Z3716⟩,⟨Z787,Z1594,(R (R Z2801 u114 114) u120 120),Z3903⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4012 u115 115),(R u84 Z184 84),(R u84 Z184 84)⟩,Z1121,Z1957,(R u64 Z3273 64)⟩,⟨⟨Z457,Z4084,Z457,Z457⟩,(R Z1314 u58 58),(R u37 Z2294 37),Z3547⟩,⟨⟨Z644,(R Z4157 u114 114),Z644,Z644⟩,Z1519,(R Z2485 u128 128),Z3760⟩,⟨(R u1 Z817 1),Z1634,(R u64 Z2873 64),Z3922⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4029 u115 115),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1161 71),(R (R Z2060 u100 100) u120 120),Z3336⟩,⟨⟨Z485,Z4102,Z485,Z485⟩,Z1366,Z2344,Z3596⟩,⟨Z702,Z1541,Z2613,Z3805⟩,⟨Z883,Z1712,(R u121 Z2944 121),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3946,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z901 84),Z1728,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z319 71),Z4035,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u71 Z1171 71),(R u57 Z2076 57),Z3351⟩,⟨⟨Z492,(R Z4107 u100 100),Z492,Z492⟩,(R (R Z1389 u92 92) u123 123),Z2349,Z3616⟩,⟨(R u7 Z716 7),Z1546,Z2700,Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3964,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u116 (R u84 Z1006 84) 116),(R u37 Z1873 37),(R u121 Z3149 121)⟩,⟨⟨(R u71 Z363 71),(R Z4053 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1222,(R u108 Z2156 108),Z3434⟩,⟨⟨Z544,(R Z4124 u120 120),Z544,Z544⟩,Z1490,Z2382,Z3665⟩,⟨Z758,Z1581,Z2760,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4001,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1077,(R u37 Z1910 37),(R u64 Z3221 64)⟩,⟨⟨Z441,Z4070,Z441,Z441⟩,(R u121 Z1277 121),(R u124 (R u108 Z2259 108) 124),Z3483⟩,⟨⟨Z583,(R Z4143 u120 120),Z583,Z583⟩,Z1508,Z2435,Z3724⟩,⟨Z797,Z1603,Z2808,Z3908⟩⟩,⟨⟨⟨Z267,Z4018,Z267,Z267⟩,Z1127,(R u101 (R u71 Z1988 71) 101),(R u64 Z3284 64)⟩,⟨⟨Z470,Z4089,Z470,Z470⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2311 101),Z3569⟩,⟨⟨Z659,(R Z4164 u120 120),Z659,Z659⟩,Z1530,(R u57 Z2503 57),Z3778⟩,⟨(R u65 Z843 65),(R (R Z1657 u92 92) u128 128),(R u57 Z2921 57),(R Z3927 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R (R Z1761 u100 100) u114 114),(R u57 Z3106 57)⟩,⟨⟨(R u71 Z328 71),Z4040,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1182,(R u121 Z2100 121),Z3382⟩,⟨⟨Z499,(R Z4112 u100 100),Z499,Z499⟩,(R Z1393 u123 123),Z2362,Z3641⟩,⟨(R u7 Z725 7),Z1554,(R u101 Z2729 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3969,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1023,(R u101 Z1889 101),(R u64 Z3161 64)⟩,⟨⟨(R u1 Z398 1),Z4057,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1242 57),Z2189,Z3443⟩,⟨⟨Z552,Z4130,Z552,Z552⟩,Z1496,Z2394,Z3689⟩,⟨Z770,Z1585,Z2768,Z3884⟩⟩,⟨⟨⟨Z154,(R Z4005 u100 100),Z154,Z154⟩,Z1102,(R u101 Z1932 101),(R (R Z3260 u123 123) u128 128)⟩,⟨⟨Z450,(R Z4074 u115 115),Z450,Z450⟩,Z1288,(R u108 (R Z2271 u100 100) 108),Z3524⟩,⟨⟨Z605,(R Z4148 u115 115),Z605,Z605⟩,Z1512,(R u64 Z2443 64),Z3752⟩,⟨Z803,Z1609,Z2824,Z3913⟩⟩,⟨⟨⟨Z285,(R Z4022 u100 100),Z285,Z285⟩,(R u7 Z1135 7),Z2022,Z3324⟩,⟨⟨Z477,(R Z4093 u115 115),Z477,Z477⟩,Z1346,Z2329,Z3575⟩,⟨Z678,Z1534,Z2560,Z3784⟩,⟨Z859,(R u37 (R u1 Z1672 1) 37),(R u57 Z2925 57),(R Z3931 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3954 u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z940 u20 20),Z1791,(R u57 Z3124 57)⟩,⟨⟨Z334,(R Z4044 u114 114),Z334,Z334⟩,Z1198,Z2117,Z3388⟩,⟨⟨Z512,Z4116,Z512,Z512⟩,Z1406,Z2371,Z3647⟩,⟨(R u71 Z739 71),Z1559,(R u101 Z2738 101),Z3841⟩⟩,⟨⟨⟨Z87,Z3973,Z87,Z87⟩,Z1038,(R u101 Z1896 101),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u65 Z418 65),(R Z4061 u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u57 Z1253 57),(R Z2195 u44 44),Z3452⟩,⟨⟨Z563,(R Z4134 u114 114),Z563,Z563⟩,Z1500,Z2408,Z3712⟩,⟨Z777,Z1590,Z2788,Z3898⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4009,(R Z164 u20 20),(R Z164 u20 20)⟩,Z1107,(R u101 Z1939 101),(R u64 Z3267 64)⟩,⟨⟨Z454,(R Z4079 u100 100),Z454,Z454⟩,(R Z1311 u58 58),(R u37 Z2285 37),Z3531⟩,⟨⟨Z628,(R (R Z4153 u114 114) u115 115),Z628,Z628⟩,Z1516,(R u108 Z2466 108),Z3757⟩,⟨Z810,(R u64 Z1615 64),Z2862,Z3919⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4026,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u7 Z1146 7),Z2030,Z3331⟩,⟨⟨Z482,Z4099,Z482,Z482⟩,Z1363,Z2336,Z3589⟩,⟨Z685,Z1538,(R Z2566 u58 58),Z3791⟩,⟨Z873,(R u101 (R u65 Z1698 65) 101),(R (R u57 Z2929 57) u58 58),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3959,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z999 84),(R (R Z1839 u44 44) u52 52),(R u121 Z3138 121)⟩,⟨⟨(R u7 Z340 7),Z4049,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1210,(R (R Z2140 u44 44) u58 58),Z3424⟩,⟨⟨Z535,(R Z4120 u114 114),Z535,Z535⟩,Z1469,Z2375,Z3656⟩,⟨(R u71 Z746 71),Z1568,Z2753,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1058,(R u101 (R Z1904 u69 69) 101),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u65 Z428 65),Z4066,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u121 Z1270 121),(R Z2222 u123 123),Z3463⟩,⟨⟨(R Z571 u44 44),Z4139,(R Z571 u44 44),(R Z571 u44 44)⟩,Z1504,Z2420,Z3718⟩,⟨Z790,Z1595,(R (R Z2802 u114 114) u120 120),Z3904⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4013 u120 120),(R Z189 u100 100),(R Z189 u100 100)⟩,Z1123,(R u37 (R u7 Z1962 7) 37),(R u64 Z3274 64)⟩,⟨⟨Z459,Z4085,Z459,Z459⟩,Z1319,Z2299,Z3563⟩,⟨⟨(R Z647 u69 69),(R (R Z4158 u115 115) u120 120),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1520,(R u57 Z2490 57),Z3762⟩,⟨(R u1 Z823 1),Z1635,(R u64 Z2874 64),Z3923⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4030 u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1163 71),Z2064,Z3337⟩,⟨⟨Z486,(R Z4103 u100 100),Z486,Z486⟩,Z1367,Z2345,Z3610⟩,⟨Z703,Z1542,(R Z2615 u52 52),Z3806⟩,⟨Z884,Z1723,(R (R (R u121 Z2945 121) u122 122) u123 123),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3947,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z902 84),Z1729,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z320 71),Z4037,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u71 Z1172 71),(R u57 Z2080 57),Z3352⟩,⟨⟨Z493,(R (R Z4108 u100 100) u114 114),Z493,Z493⟩,(R (R Z1390 u92 92) u123 123),Z2353,Z3619⟩,⟨(R u7 Z720 7),Z1547,(R u37 Z2703 37),Z3830⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3965,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u116 (R u84 Z1009 84) 116),(R u37 Z1879 37),(R u121 Z3150 121)⟩,⟨⟨(R u71 Z365 71),Z4054,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u84 Z1225 84),(R u108 Z2158 108),Z3436⟩,⟨⟨Z546,(R Z4125 u120 120),Z546,Z546⟩,Z1493,Z2383,Z3666⟩,⟨Z762,Z1582,Z2764,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4002,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1082,(R u37 Z1911 37),Z3237⟩,⟨⟨Z443,Z4071,Z443,Z443⟩,(R u121 Z1279 121),(R u124 (R u108 Z2261 108) 124),Z3500⟩,⟨⟨(R Z593 u92 92),Z4145,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1509,Z2437,Z3733⟩,⟨Z798,Z1604,Z2811,Z3909⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4019,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1128,(R u101 (R u71 Z1997 71) 101),Z3319⟩,⟨⟨Z472,Z4090,Z472,Z472⟩,(R Z1339 u122 122),(R u101 Z2317 101),Z3570⟩,⟨⟨Z673,Z4167,Z673,Z673⟩,Z1531,(R u121 Z2532 121),Z3780⟩,⟨(R u65 Z847 65),(R (R Z1658 u92 92) u128 128),(R u57 Z2922 57),(R Z3928 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3951,(R u65 Z26 65),(R u65 Z26 65)⟩,Z932,Z1773,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z330 71),Z4041,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1184,(R u121 Z2102 121),Z3384⟩,⟨⟨Z500,(R Z4113 u100 100),Z500,Z500⟩,Z1395,Z2365,Z3642⟩,⟨Z728,Z1555,(R u101 Z2732 101),Z3837⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3970,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1025,(R u101 Z1891 101),(R Z3183 u58 58)⟩,⟨⟨(R u1 Z405 1),Z4058,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u57 Z1244 57),(R Z2191 u44 44),Z3445⟩,⟨⟨Z554,Z4131,Z554,Z554⟩,Z1497,Z2401,Z3707⟩,⟨Z771,Z1586,Z2770,Z3885⟩⟩,⟨⟨⟨Z156,Z4006,Z156,Z156⟩,Z1103,(R u101 Z1933 101),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z451,(R Z4075 u120 120),Z451,Z451⟩,Z1291,Z2276,Z3525⟩,⟨⟨Z609,(R Z4149 u120 120),Z609,Z609⟩,Z1513,(R Z2457 u44 44),Z3753⟩,⟨Z804,(R u64 Z1610 64),Z2847,Z3914⟩⟩,⟨⟨⟨Z287,Z4023,Z287,Z287⟩,(R u7 Z1139 7),Z2023,Z3325⟩,⟨⟨Z478,(R Z4094 u115 115),Z478,Z478⟩,Z1349,Z2330,Z3577⟩,⟨Z679,Z1535,(R (R Z2562 u52 52) u58 58),Z3786⟩,⟨Z864,(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),(R Z3932 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3955 u115 115),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z945 84),(R (R Z1814 u100 100) u115 115),(R u121 Z3132 121)⟩,⟨⟨(R u7 Z335 7),(R Z4045 u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1202,Z2122,Z3390⟩,⟨⟨Z519,Z4117,Z519,Z519⟩,Z1447,Z2372,Z3652⟩,⟨(R u71 Z740 71),Z1564,(R u101 Z2740 101),Z3854⟩⟩,⟨⟨⟨Z88,(R Z3974 u114 114),Z88,Z88⟩,(R Z1046 u5 5),(R u101 Z1898 101),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u65 Z421 65),Z4063,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u57 Z1254 57),(R u108 Z2197 108),Z3454⟩,⟨⟨(R Z568 u44 44),(R Z4135 u115 115),(R Z568 u44 44),(R Z568 u44 44)⟩,Z1501,Z2411,Z3713⟩,⟨Z782,Z1591,Z2799,Z3901⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4010,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1109,(R u101 Z1940 101),(R u64 Z3268 64)⟩,⟨⟨Z455,(R Z4080 u100 100),Z455,Z455⟩,(R Z1312 u58 58),(R u37 Z2290 37),Z3534⟩,⟨⟨Z631,(R (R Z4154 u114 114) u120 120),Z631,Z631⟩,Z1517,(R u108 Z2468 108),Z3758⟩,⟨Z811,(R u64 Z1616 64),(R u64 Z2867 64),Z3920⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4027,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u7 Z1148 7),Z2035,Z3333⟩,⟨⟨Z483,Z4100,Z483,Z483⟩,Z1364,Z2341,Z3591⟩,⟨Z699,Z1539,(R (R Z2567 u52 52) u58 58),Z3792⟩,⟨Z881,(R u101 (R u65 Z1703 65) 101),(R u121 Z2940 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3961,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u116 (R u84 Z1000 84) 116),(R (R Z1842 u44 44) u52 52),(R u121 Z3142 121)⟩,⟨⟨(R u7 Z341 7),Z4050,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u84 Z1213 84),(R (R Z2141 u44 44) u58 58),Z3427⟩,⟨⟨Z538,(R Z4121 u114 114),Z538,Z538⟩,Z1470,Z2376,Z3658⟩,⟨(R u71 Z748 71),Z1569,Z2754,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3979,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1072 u69 69),Z1905,Z3211⟩,⟨⟨(R u65 Z431 65),(R Z4067 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 Z1271 121),(R u124 (R u108 Z2252 108) 124),Z3469⟩,⟨⟨(R Z572 u44 44),Z4140,(R Z572 u44 44),(R Z572 u44 44)⟩,Z1505,Z2427,Z3719⟩,⟨Z794,Z1597,(R (R Z2805 u114 114) u120 120),Z3905⟩⟩,⟨⟨⟨Z247,Z4015,Z247,Z247⟩,Z1124,(R u37 (R u7 Z1971 7) 37),(R u64 Z3278 64)⟩,⟨⟨Z460,Z4086,Z460,Z460⟩,Z1331,(R u101 Z2304 101),Z3564⟩,⟨⟨(R Z649 u69 69),(R Z4160 u115 115),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1527,(R u57 Z2493 57),Z3763⟩,⟨(R u1 Z830 1),(R Z1653 u92 92),(R u64 Z2879 64),Z3924⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4032,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u71 Z1165 71),(R u57 Z2067 57),Z3338⟩,⟨⟨Z488,(R Z4104 u100 100),Z488,Z488⟩,Z1378,Z2346,Z3611⟩,⟨Z704,Z1543,(R Z2616 u52 52),Z3823⟩,⟨(R u84 Z891 84),Z1724,(R u57 Z3010 57),Z3943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z3948 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z904 84),Z1732,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z321 71),(R Z4038 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,(R u71 Z1174 71),(R u121 Z2093 121),Z3372⟩,⟨⟨Z496,(R (R Z4109 u100 100) u115 115),Z496,Z496⟩,(R (R Z1391 u92 92) u123 123),Z2358,Z3620⟩,⟨(R u7 Z722 7),Z1551,(R u37 Z2719 37),Z3832⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3967,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u116 (R u84 Z1012 84) 116),(R u37 Z1880 37),Z3158⟩,⟨⟨(R u71 Z368 71),Z4055,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1235,(R Z2168 u122 122),Z3437⟩,⟨⟨Z548,Z4128,Z548,Z548⟩,Z1494,Z2388,Z3670⟩,⟨Z764,Z1583,Z2765,Z3881⟩⟩,⟨⟨⟨Z141,Z4003,Z141,Z141⟩,Z1098,(R u37 Z1912 37),(R (R Z3258 u123 123) u128 128)⟩,⟨⟨Z444,Z4072,Z444,Z444⟩,(R u121 Z1280 121),(R u124 (R u108 Z2265 108) 124),Z3501⟩,⟨⟨Z599,Z4146,Z599,Z599⟩,Z1510,(R u64 Z2438 64),Z3735⟩,⟨Z800,Z1605,Z2813,Z3910⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4020,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1129,(R u101 (R u71 Z1999 71) 101),Z3321⟩,⟨⟨Z473,(R Z4091 u114 114),Z473,Z473⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2320 101),Z3572⟩,⟨Z675,Z1532,(R (R Z2537 u114 114) u115 115),Z3782⟩,⟨(R u65 Z849 65),Z1659,(R u57 Z2923 57),(R Z3929 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,Z1787,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z331 71),Z4042,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1191,(R u121 Z2106 121),Z3385⟩,⟨⟨Z503,Z4114,Z503,Z503⟩,Z1397,Z2367,Z3644⟩,⟨(R u71 Z733 71),Z1556,(R u101 Z2734 101),Z3839⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3971,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,(R u101 Z1892 101),Z3192⟩,⟨⟨Z410,(R Z4059 u114 114),Z410,Z410⟩,(R u57 Z1245 57),(R Z2193 u44 44),Z3446⟩,⟨⟨Z558,Z4132,Z558,Z558⟩,Z1498,Z2404,Z3708⟩,⟨Z775,Z1588,Z2771,Z3895⟩⟩,⟨⟨⟨Z159,Z4007,Z159,Z159⟩,Z1105,(R u101 Z1934 101),(R Z3263 u123 123)⟩,⟨⟨Z452,Z4077,Z452,Z452⟩,Z1300,(R u37 Z2278 37),Z3527⟩,⟨⟨(R Z621 u5 5),Z4151,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1514,(R u108 Z2462 108),Z3754⟩,⟨Z806,(R u64 Z1613 64),(R (R Z2855 u115 115) u120 120),(R Z3915 u100 100)⟩⟩,⟨⟨⟨Z290,Z4024,Z290,Z290⟩,(R u7 Z1141 7),Z2028,Z3327⟩,⟨⟨Z479,(R Z4095 u120 120),Z479,Z479⟩,Z1355,Z2333,Z3578⟩,⟨Z680,Z1536,(R (R Z2563 u52 52) u58 58),Z3787⟩,⟨Z869,(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z3935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3956 u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u84 Z948 84),Z1819,(R u121 Z3136 121)⟩,⟨⟨(R u7 Z338 7),(R Z4046 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1205 u20 20),Z2124,Z3399⟩,⟨⟨Z522,Z4118,Z522,Z522⟩,Z1461,Z2373,Z3653⟩,⟨(R u71 Z742 71),Z1565,(R u101 Z2742 101),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3975 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1051,(R u101 Z1899 101),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u65 Z422 65),Z4064,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u121 Z1265 121),(R u108 Z2200 108),Z3456⟩,⟨⟨(R Z569 u44 44),(R Z4136 u120 120),(R Z569 u44 44),(R Z569 u44 44)⟩,Z1502,Z2414,Z3715⟩,⟨Z785,Z1592,(R (R Z2800 u114 114) u120 120),Z3902⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4011 u114 114),(R u84 Z181 84),(R u84 Z181 84)⟩,Z1117,(R u101 Z1941 101),(R u64 Z3272 64)⟩,⟨⟨Z456,Z4083,Z456,Z456⟩,(R Z1313 u58 58),(R u37 Z2291 37),Z3545⟩,⟨⟨Z635,(R Z4156 u114 114),Z635,Z635⟩,Z1518,(R u108 Z2474 108),Z3759⟩,⟨(R u1 Z814 1),Z1627,(R u64 Z2868 64),Z3921⟩⟩,⟨⟨⟨(R Z298 u69 69),(R Z4028 u114 114),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u71 Z1158 71),(R (R Z2058 u100 100) u120 120),Z3335⟩,⟨⟨Z484,Z4101,Z484,Z484⟩,Z1365,Z2342,Z3593⟩,⟨Z701,Z1540,Z2611,Z3803⟩,⟨Z882,(R u101 (R u65 Z1704 65) 101),(R u121 Z2941 121),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3962,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1002 84),(R (R Z1843 u44 44) u52 52),(R u121 Z3143 121)⟩,⟨⟨Z360,Z4051,Z360,Z360⟩,(R u84 Z1219 84),(R (R Z2143 u44 44) u58 58),Z3432⟩,⟨⟨Z540,(R Z4122 u115 115),Z540,Z540⟩,Z1472,Z2377,Z3660⟩,⟨(R u71 Z749 71),Z1579,Z2757,Z3874⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3999,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1075 u69 69),(R u37 Z1907 37),(R u64 Z3213 64)⟩,⟨⟨Z436,Z4068,Z436,Z436⟩,(R u121 Z1274 121),(R u124 (R u108 Z2255 108) 124),Z3477⟩,⟨⟨Z577,(R Z4141 u114 114),Z577,Z577⟩,Z1506,Z2430,Z3721⟩,⟨Z795,Z1598,Z2806,Z3906⟩⟩,⟨⟨⟨Z261,Z4016,Z261,Z261⟩,Z1125,(R u37 (R u7 Z1973 7) 37),(R u64 Z3279 64)⟩,⟨⟨Z467,Z4087,Z467,Z467⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2307 101),Z3566⟩,⟨⟨(R Z651 u69 69),(R Z4161 u115 115),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1528,(R u57 Z2497 57),Z3775⟩,⟨Z833,(R (R Z1654 u92 92) u128 128),(R Z2882 u52 52),Z3925⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4033,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u71 Z1167 71),(R u57 Z2070 57),Z3339⟩,⟨⟨Z489,(R Z4105 u100 100),Z489,Z489⟩,Z1384,Z2347,Z3614⟩,⟨Z705,Z1544,(R Z2618 u52 52),Z3826⟩,⟨(R u84 Z892 84),Z1726,(R u57 Z3011 57),Z3944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2293708 ok2293708)
