import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2305422 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 126454307012636) (lf 155653) (lf 155653)) (lf 129204227498147) (lf 15906480269) (lf 13577312605488242360368)) (node (node (lf 11879587985) (lf 138550679928886) (lf 11879587985) (lf 11879587985)) (lf 132504104607913) (lf 14832853147) (lf 3162371)) (node (node (lf 990879889489084556) (lf 126458065109076) (lf 990879889489084556) (lf 990879889489084556)) (lf 4362559517) (lf 1892581) (lf 3326269)) (node (lf 55528894275589) (lf 106115624206496) (lf 68727060930667) (lf 3408249))) (node (node (node (lf 1122439) (lf 125355600674856) (lf 1122439) (lf 1122439)) (lf 130303739076749) (lf 123709085556937) (lf 974899)) (node (node (lf 12147990677) (lf 109964048269376) (lf 12147990677) (lf 12147990677)) (lf 3557072917) (lf 121510733455517) (lf 3211535)) (node (node (lf 12819095707) (lf 131956697071716) (lf 12819095707) (lf 12819095707)) (lf 8389042205) (lf 13208400242012188368966) (lf 3244363)) (node (lf 1368103) (lf 125358554316997) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 112160656195725) (lf 125355869110316) (lf 112160656195725) (lf 112160656195725)) (lf 11745452199) (lf 46734814781461) (lf 8523849851)) (node (node (lf 12416376981) (lf 15435874371) (lf 12416376981) (lf 12416376981)) (lf 11437512784544503480342) (lf 9298154428528259072156) (lf 3277089)) (node (lf 123708011454623) (lf 69823216705567) (lf 7047274537) (lf 3490145)) (node (lf 100617059360931) (lf 1044945627757707400) (lf 8855504637150434525356) (lf 13422878792))) (node (node (node (lf 1695903) (lf 126455917625396) (lf 1695903) (lf 1695903)) (lf 62125695639569) (lf 122609976533143) (lf 16980476124)) (node (node (lf 120409073885339) (lf 14362992726) (lf 120409073885339) (lf 120409073885339)) (lf 106115288703145) (lf 140202699612375) (lf 3178801)) (node (lf 11476967587) (lf 140200551866551) (lf 132506789388457) (lf 3309933)) (node (lf 128105521160359) (lf 1925339) (lf 132507192090855) (lf 16912539772)))) (node (node (node (node (lf 1335431) (lf 94569274638376) (lf 1335431) (lf 1335431)) (lf 129205167022243) (lf 778319) (lf 132507192107185)) (node (node (lf 1543675923) (lf 109963645616186) (lf 1543675923) (lf 1543675923)) (lf 8855234388183685070992) (lf 68725718605909) (lf 3285391)) (node (node (lf 4228128799) (lf 123159664394326) (lf 4228128799) (lf 4228128799)) (lf 8389091381) (lf 1892515) (lf 3375425)) (node (lf 99517145063587) (lf 581699) (lf 68727060930661) (lf 3506553))) (node (node (node (lf 1122313) (lf 139649252048936) (lf 1122313) (lf 1122313)) (lf 1062946280693907596) (lf 132506252353737) (lf 1666398940255895602)) (node (node (lf 116560313417877) (lf 117660629778496) (lf 116560313417877) (lf 116560313417877)) (lf 12349513892) (lf 123709890928797) (lf 3326223)) (node (node (lf 14966841503) (lf 138553901154406) (lf 14966841503) (lf 14966841503)) (lf 11658900736126495326236) (lf 15638257863) (lf 3244369)) (node (lf 56628003282983) (lf 127008023060679) (lf 139104396091621) (lf 11275395112))) (node (node (node (lf 647185) (lf 139649520484396) (lf 647185) (lf 647185)) (lf 16040452263) (lf 12544200348022960848916) (lf 8523833451)) (node (node (lf 10805747849) (lf 13893173320) (lf 10805747849) (lf 10805747849)) (lf 855785096552431766) (lf 69825498701911) (lf 3211559)) (node (lf 106113677893777) (lf 96114251527134608856825886) (lf 7047258185) (lf 3424613)) (node (lf 8486285992611741450374) (lf 630851) (lf 1957999) (lf 14227767303))) (node (node (node (lf 2214731785) (lf 102266795671606) (lf 2214731785) (lf 2214731785)) (lf 106114751783085) (lf 14430027926) (lf 69827243663423)) (node (node (lf 1286173) (lf 15302516836) (lf 1286173) (lf 1286173)) (lf 864792845495992488) (lf 9371950412022486253726) (lf 3473717)) (node (lf 1400995) (lf 140200551833759) (lf 1080992019110461608) (lf 3285391)) (node (lf 8560118009301034123428) (lf 7315529805) (lf 140203907735727) (lf 98966515908636)))) (node (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 3288703013) (lf 1827023) (lf 1085498367919587536)) (node (node (lf 82814444134824463330082835) (lf 117660227125306) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3557187619) (lf 68725718556749) (lf 3416479)) (node (node (lf 4228112407) (lf 138552827412566) (lf 4228112407) (lf 4228112407)) (lf 4362510381) (lf 59930162274341) (lf 3227973)) (node (lf 125906229436579) (lf 55531042086981) (lf 68727060930605) (lf 3375485))) (node (node (node (lf 13490069641) (lf 105564659515436) (lf 13490069641) (lf 13490069641)) (lf 7449485359) (lf 8855378520966094717072) (lf 974903)) (node (node (lf 47832447049751) (lf 131954281152576) (lf 47832447049751) (lf 47832447049751)) (lf 101167217803412) (lf 139103053717709) (lf 3227927)) (node (node (lf 53328528777233) (lf 139654889193596) (lf 53328528777233) (lf 53328528777233)) (lf 69823350956091) (lf 1908841) (lf 3391829)) (node (lf 88858040197222780681601030) (lf 40136939708425) (lf 139104396091565) (lf 12080701492))) (node (node (node (lf 9961593105864873607174) (lf 12080144436) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695688745) (lf 14295793812) (lf 8389615725)) (node (node (lf 101165808402580) (lf 125357748158536) (lf 101165808402580) (lf 101165808402580)) (lf 855785096552431766) (lf 69825364418591) (lf 3375401)) (node (lf 15101075617) (lf 140200686117051) (lf 7584161833) (lf 3408231)) (node (lf 10920940892388331929636) (lf 745539) (lf 69826572574823) (lf 15033171975))) (node (node (node (lf 5436219409) (lf 12214460470) (lf 5436219409) (lf 5436219409)) (lf 132504104607919) (lf 712777) (lf 14093884496544902398014)) (node (node (lf 88521223397517) (lf 16107823216) (lf 88521223397517) (lf 88521223397517)) (lf 104466155389082) (lf 123710025212113) (lf 3424567)) (node (lf 55528088969251) (lf 9371806279240076607646) (lf 13355992209000642732074) (lf 3408241)) (node (lf 8560118009301034107016) (lf 14027432133) (lf 9372026984762366017742) (lf 10469531676)))) (node (node (node (node (lf 73735) (lf 13892911144) (lf 73735) (lf 73735)) (lf 130303739125901) (lf 62128917192781) (lf 1085498367650955440)) (node (node (lf 29139004465157) (lf 131953878499386) (lf 29139004465157) (lf 29139004465157)) (lf 3691405331) (lf 123709890978005) (lf 3211529)) (node (node (lf 10805829783) (lf 131956428636256) (lf 10805829783) (lf 10805829783)) (lf 8389140525) (lf 1603338648727093284) (lf 3227975)) (node (lf 125906229502117) (lf 117111747322053) (lf 110016824881924623630434348) (lf 3359103))) (node (node (node (lf 95118293082253) (lf 13892943916) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 102157552558725185994768402) (lf 7986798679)) (node (node (lf 14429905047) (lf 14227767363) (lf 14429905047) (lf 14429905047)) (lf 11437260579116744491030) (lf 9298167940976811344076) (lf 3244315)) (node (lf 106113677910173) (lf 34638576148527) (lf 57731273498665) (lf 3277151)) (node (lf 127004935774371) (lf 114912455614601) (lf 130307497500845) (lf 12483354682))) (node (node (node (lf 1695889) (lf 116560312827956) (lf 1695889) (lf 1695889)) (lf 62125695672361) (lf 6376054855) (lf 16980476124)) (node (node (lf 1269787) (lf 139651399532616) (lf 1269787) (lf 1269787)) (lf 12416639157) (lf 123710025195679) (lf 3195179)) (node (lf 2885984291) (lf 140200686117039) (lf 132506789404873) (lf 3359083)) (node (lf 97318121824421) (lf 1794253) (lf 69826438324271) (lf 15436144742))) (node (node (node (lf 14026940557) (lf 123157516910646) (lf 14026940557) (lf 14026940557)) (lf 106114751766673) (lf 1794139) (lf 17114710206)) (node (node (lf 88521223348365) (lf 17047347326) (lf 88521223348365) (lf 88521223348365)) (lf 12550750362) (lf 123709958095008) (lf 3178813)) (node (lf 29139809902597) (lf 106115691389105) (lf 16040943787) (lf 3359091)) (node (lf 10994736881380318601250) (lf 15906480325) (lf 1974385) (lf 116558702215196))))) (node (node (node (node (node (lf 286739) (lf 131951865233436) (lf 286739) (lf 286739)) (lf 129205167038635) (lf 1695823) (lf 13577312604388730732592)) (node (node (lf 14027071633) (lf 139650191573046) (lf 14027071633) (lf 14027071633)) (lf 132503030800529) (lf 14967070875) (lf 3195139)) (node (node (lf 990879889489035404) (lf 131955623329876) (lf 990879889489035404) (lf 990879889489035404)) (lf 8389140539) (lf 1925349) (lf 3244351)) (node (lf 88253503491431971867082756) (lf 869299194036617376) (lf 62129722712109) (lf 3424633))) (node (node (node (lf 1237127) (lf 126455112319016) (lf 1237127) (lf 1237127)) (lf 792728653582860428) (lf 132506252353741) (lf 1007699)) (node (node (lf 14295474325) (lf 12885549120) (lf 14295474325) (lf 14295474325)) (lf 1387137825643986964) (lf 139103053766813) (lf 3244303)) (node (node (lf 14966579355) (lf 138553766936676) (lf 14966579355) (lf 14966579355)) (lf 8388976669) (lf 13208400242012188368934) (lf 3260747)) (node (lf 25841275035683) (lf 1630279) (lf 139104127639781) (lf 10469212167))) (node (node (node (lf 112161729937549) (lf 126455380754476) (lf 112161729937549) (lf 112161729937549)) (lf 12819226795) (lf 6241820741) (lf 8389615723)) (node (node (lf 10805764233) (lf 16107044931) (lf 10805764233) (lf 10805764233)) (lf 105015777091751) (lf 9298167940976408625308) (lf 3326241)) (node (lf 10805813393) (lf 69823216672815) (lf 57731273269289) (lf 3514795)) (node (lf 127005875298467) (lf 1044949476249747592) (lf 9298240007368015970476) (lf 1695751))) (node (node (node (lf 1695919) (lf 131953475846196) (lf 1695919) (lf 1695919)) (lf 62126769446929) (lf 14899929286) (lf 16980476124)) (node (node (lf 120409073901723) (lf 15033172047) (lf 120409073901723) (lf 120409073901723)) (lf 12953526453) (lf 140202699579551) (lf 3326257)) (node (lf 1351843) (lf 140200551866543) (lf 128108474212521) (lf 3211631)) (node (lf 97318121808009) (lf 128657491869900) (lf 140203907735787) (lf 17046757502)))) (node (node (node (node (lf 1327238) (lf 98967321215016) (lf 1327238) (lf 1327238)) (lf 1053937981860438178) (lf 909391) (lf 132507191877809)) (node (node (lf 5570207763) (lf 12482895930) (lf 5570207763) (lf 5570207763)) (lf 8855301943827497287824) (lf 51133398294557) (lf 3293443)) (node (node (lf 6375612447) (lf 125358687682646) (lf 6375612447) (lf 6375612447)) (lf 3959791645) (lf 1925283) (lf 3440961)) (node (lf 125905424130211) (lf 680003) (lf 62129722662989) (lf 3539321))) (node (node (node (lf 40134926016521) (lf 98967589650476) (lf 40134926016521) (lf 40134926016521)) (lf 1062944631225090188) (lf 123709085524113) (lf 1040503)) (node (node (lf 1237015) (lf 123158187999296) (lf 1237015) (lf 1237015)) (lf 12349513876) (lf 139103322218701) (lf 3391763)) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (lf 11658900732827557789724) (lf 16040911047) (lf 3260753)) (node (lf 56628540153895) (lf 1035941177416278150) (lf 132507057823949) (lf 11543085063))) (node (node (node (lf 385055) (lf 100067638165556) (lf 385055) (lf 385055)) (lf 16040583343) (lf 14765695172) (lf 8523833435)) (node (node (lf 12416360585) (lf 116561655005256) (lf 12416360585) (lf 12416360585)) (lf 104465954168998) (lf 69825498701855) (lf 3227943)) (node (lf 123708011454621) (lf 106115691405495) (lf 7047258153) (lf 3457381)) (node (lf 8486322024707295297670) (lf 745549) (lf 62129856929895) (lf 14228185172))) (node (node (node (lf 3288473609) (lf 105565330604086) (lf 3288473609) (lf 3288473609)) (lf 132503030849709) (lf 122060220711062) (lf 69826438225983)) (node (node (lf 6241361947) (lf 15435874383) (lf 6241361947) (lf 6241361947)) (lf 1531963) (lf 1843297) (lf 3522869)) (node (lf 1351717) (lf 7084410014100092207262) (lf 1049465172316979368) (lf 3309935)) (node (lf 8560081976655523119240) (lf 6241755205) (lf 140203773485287) (lf 100066027552796)))) (node (node (node (node (lf 2483200005) (lf 11274838056) (lf 2483200005) (lf 2483200005)) (lf 7315267629) (lf 1958095) (lf 1085498367919587504)) (node (node (lf 1220629) (lf 123157785346106) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 51132995575837) (lf 3449251)) (node (node (lf 6375596055) (lf 139652339056726) (lf 6375596055) (lf 6375596055)) (lf 4362510365) (lf 1603340847951945796) (lf 3293509)) (node (lf 99517413531813) (lf 55531042021381) (lf 62129722466349) (lf 3391869))) (node (node (node (lf 110512261177481) (lf 11543273516) (lf 110512261177481) (lf 110512261177481)) (lf 4228243495) (lf 5839167571) (lf 8523800679)) (node (node (lf 10256777031044682629126) (lf 138551351017536) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1499191) (lf 121510330736797) (lf 3277079)) (node (lf 53330676293661) (lf 69823350956087) (lf 62129454243941) (lf 3277149)) (node (lf 88859811084653856798556166) (lf 44535120437257) (lf 132507057627309) (lf 12214255623))) (node (node (node (lf 1187975) (lf 109963242962996) (lf 1187975) (lf 1187975)) (lf 62126769446959) (lf 120960574849172) (lf 8389615709)) (node (node (lf 101165137297544) (lf 126457259802696) (lf 101165137297544) (lf 101165137297544)) (lf 104465886920854) (lf 105784551419033653416149022) (lf 3408169)) (node (lf 123708011454609) (lf 106115691372719) (lf 62129453998121) (lf 3424615)) (node (lf 10920940888539839889416) (lf 876635) (lf 62129856897071) (lf 15033491552))) (node (node (node (lf 9731940489) (lf 13893025846) (lf 9731940489) (lf 9731940489)) (lf 106114751766697) (lf 794709) (lf 14093884496544365527102)) (node (node (lf 86322065875085) (lf 16912449615) (lf 86322065875085) (lf 86322065875085)) (lf 12752216234) (lf 123710025212065) (lf 3473719)) (node (lf 55528894275619) (lf 1581121) (lf 16040960235) (lf 3441009)) (node (lf 10994520702001000833058) (lf 14832771277) (lf 8855513644349823500462) (lf 109961632350236)))) (node (node (node (node (lf 188423) (lf 116559507521576) (lf 188423) (lf 188423)) (lf 97318390243469) (lf 62128917192777) (lf 1085497268139327664)) (node (node (lf 46732801187861) (lf 138550948364346) (lf 46732801187861) (lf 46732801187861)) (lf 3959840787) (lf 139103322218715) (lf 3227913)) (node (node (lf 12819112095) (lf 138553498501216) (lf 12819112095) (lf 12819112095)) (lf 8389140509) (lf 13134568226422339960868) (lf 3293511)) (node (lf 1026915284316102818) (lf 125908377215173) (lf 110016824868412175078228012) (lf 3383707))) (node (node (node (lf 112710479126669) (lf 116559775957036) (lf 112710479126669) (lf 112710479126669)) (lf 11879702695) (lf 1744981) (lf 7986798647)) (node (node (lf 963870386419851398) (lf 14362001475) (lf 963870386419851398) (lf 963870386419851398)) (lf 11437512784544503578662) (lf 8265136760400524181660) (lf 3178785)) (node (lf 123705863954589) (lf 34638576148511) (lf 7584161895) (lf 3318163)) (node (lf 100617059377319) (lf 114912455598217) (lf 139104127393965) (lf 12885426183))) (node (node (node (lf 1302663) (lf 117659824472116) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 52232641470487) (lf 2072812)) (node (node (lf 10404368998033204142098) (lf 14227767375) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115288719529) (lf 140202833862871) (lf 3244331)) (node (lf 2886000675) (lf 140200686117023) (lf 132506789404841) (lf 3391851)) (node (lf 128104447402149) (lf 1925325) (lf 69826438291503) (lf 16107044871))) (node (node (node (lf 10805715081) (lf 125356540198966) (lf 10805715081) (lf 10805715081)) (lf 132504104607917) (lf 6376104027) (lf 17114579134)) (node (node (lf 121506572181645) (lf 117661971955796) (lf 121506572181645) (lf 121506572181645)) (lf 104466155389082) (lf 1013431976714698912) (lf 3195197)) (node (lf 55528894308389) (lf 869299194036617376) (lf 1925291) (lf 3391859)) (node (lf 96218878664867) (lf 13758931085) (lf 62129856946225) (lf 117658213859356))))) (node (node (node (node (node (lf 548883) (lf 138548935098396) (lf 548883) (lf 548883)) (lf 102816082649251) (lf 663631) (lf 132507192107241)) (node (node (lf 14027202705) (lf 105565599039546) (lf 14027202705) (lf 14027202705)) (lf 132504104607889) (lf 122060556427418) (lf 3227907)) (node (node (lf 1302559) (lf 138552693194836) (lf 1302559) (lf 1302559)) (lf 3959857197) (lf 1876131) (lf 3277119)) (node (lf 88255274414894044026257412) (lf 106115221553312) (lf 68726792478821) (lf 3449251))) (node (node (node (lf 1368199) (lf 131952670539816) (lf 1368199) (lf 1368199)) (lf 1062946280693907620) (lf 123709085556881) (lf 1007667)) (node (node (lf 14295670933) (lf 13893107776) (lf 14295670933) (lf 14295670933)) (lf 101716973625493) (lf 123709890928845) (lf 3260687)) (node (node (lf 12819095703) (lf 139653278580836) (lf 12819095703) (lf 12819095703)) (lf 11658630516849915559964) (lf 13208400238713586106406) (lf 3293515)) (node (lf 30239321546787) (lf 56630687899719) (lf 130307900350637) (lf 10470088732))) (node (node (node (lf 112161730035853) (lf 131952938975276) (lf 112161730035853) (lf 112161730035853)) (lf 16040452267) (lf 6241820693) (lf 8389615707)) (node (node (lf 12416458903) (lf 16912449603) (lf 12416458903) (lf 12416458903)) (lf 105015777091735) (lf 1826911) (lf 3522851)) (node (lf 12953329821) (lf 69823216672799) (lf 7584161893) (lf 3375461)) (node (lf 127005875364007) (lf 1044949476249731208) (lf 9298226494919463764140) (lf 1105999))) (node (node (node (lf 927837191354318982) (lf 138550545711156) (lf 927837191354318982) (lf 927837191354318982)) (lf 91880723694654925561987088) (lf 122060220711062) (lf 2089087)) (node (node (lf 119857371906203) (lf 15034081376) (lf 119857371906203) (lf 119857371906203)) (lf 12416622761) (lf 8265145767599913156766) (lf 3375413)) (node (lf 11476983971) (lf 140200551866527) (lf 132506789159081) (lf 3244399)) (node (lf 128105521160357) (lf 1679437) (lf 140203907735783) (lf 92369446043676)))) (node (node (node (node (lf 1409359877) (lf 100066832859176) (lf 1409359877) (lf 1409359877)) (lf 1053944579064422562) (lf 1712335) (lf 132507057856721)) (node (node (lf 1812127763) (lf 13893058618) (lf 1812127763) (lf 1812127763)) (lf 3691421747) (lf 68725987057749) (lf 3326211)) (node (node (lf 2080595991) (lf 126458199326806) (lf 2080595991) (lf 2080595991)) (lf 8389091373) (lf 128658297356450) (lf 3522881)) (node (lf 99517413499043) (lf 1613893) (lf 62129722662957) (lf 3187075))) (node (node (node (lf 9740205138888510980100) (lf 100067101294636) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1062946280693858444) (lf 132505178546321) (lf 974951)) (node (node (lf 30238650327059) (lf 125357211287616) (lf 30238650327059) (lf 30238650327059)) (lf 101167217803412) (lf 123709890863261) (lf 3178773)) (node (node (lf 35736342749213) (lf 138554572243056) (lf 35736342749213) (lf 35736342749213)) (lf 1564735) (lf 15503777959) (lf 3342673)) (node (lf 56628540137507) (lf 1035945575865442438) (lf 132507057823917) (lf 11543830572))) (node (node (node (lf 647199) (lf 102266661453876) (lf 647199) (lf 647199)) (lf 8781505959783715651750) (lf 120960574849172) (lf 8523833403)) (node (node (lf 828750302433935496) (lf 117661166649416) (lf 828750302433935496) (lf 828750302433935496)) (lf 104465954168982) (lf 69825364451415) (lf 3309863)) (node (lf 12953329809) (lf 106115691405487) (lf 57731139051561) (lf 3539301)) (node (lf 1384489) (lf 745551) (lf 69826572574827) (lf 14362001415))) (node (node (node (lf 5435957257) (lf 12214362166) (lf 5435957257) (lf 5435957257)) (lf 106114751783081) (lf 712789) (lf 14093884496544902529118)) (node (node (lf 2214830101) (lf 15436734566) (lf 2214830101) (lf 2214830101)) (lf 94905178124557991190806554) (lf 6510223393) (lf 3359031)) (node (lf 24741763391523) (lf 9371810785588751483038) (lf 7449976939) (lf 3342703)) (node (lf 8560118005452542083208) (lf 7315497029) (lf 140203773485231) (lf 102265050841116)))) (node (node (node (node (lf 4630683653) (lf 109962437656616) (lf 4630683653) (lf 4630683653)) (lf 7315234853) (lf 1712209) (lf 8892402629997261095088)) (node (node (lf 29139004465171) (lf 125356808634426) (lf 29139004465171) (lf 29139004465171)) (lf 3959873587) (lf 68725718556701) (lf 3482023)) (node (node (lf 6375858207) (lf 125359358771296) (lf 6375858207) (lf 6375858207)) (lf 8389140533) (lf 1603340847951945764) (lf 3342661)) (node (lf 125905692598437) (lf 97926090784102505085681668) (lf 68726792429645) (lf 3416479))) (node (node (node (lf 13490266249) (lf 109962706092076) (lf 13490266249) (lf 13490266249)) (lf 7449468967) (lf 6107603027) (lf 8523800663)) (node (node (lf 12282224791) (lf 139650862661696) (lf 12282224791) (lf 12282224791)) (lf 30239992635415) (lf 139103053717661) (lf 3326231)) (node (lf 10625756950164884652048) (lf 69823350956079) (lf 7047274597) (lf 3162463)) (node (lf 88859811120685952352403462) (lf 114912455614661) (lf 139104127590605) (lf 12214919222))) (node (node (node (lf 1302673) (lf 12080242740) (lf 1302673) (lf 1302673)) (lf 35737416605737) (lf 120960574849172) (lf 8389501021)) (node (node (lf 101165808402568) (lf 131954818023496) (lf 101165808402568) (lf 101165808402568)) (lf 106115288719541) (lf 123710025195735) (lf 3457321)) (node (lf 1335331) (lf 106115691372703) (lf 7047028777) (lf 3457383)) (node (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 69826572574767) (lf 15301640199))) (node (node (node (lf 10805715085) (lf 116560447045686) (lf 10805715085) (lf 10805715085)) (lf 97318390276241) (lf 696393) (lf 14093884494345342271550)) (node (node (lf 121506572230805) (lf 16913129596) (lf 121506572230805) (lf 121506572230805)) (lf 12752216218) (lf 123709958095056) (lf 3522871)) (node (lf 29140078370853) (lf 4362592305) (lf 1941739) (lf 3457393)) (node (lf 10994736874783114616866) (lf 15906513101) (lf 9372026984762365821102) (lf 10469629980)))) (node (node (node (node (lf 319495) (lf 117659019165736) (lf 319495) (lf 319495)) (lf 130304007577765) (lf 62128917192721) (lf 1007735)) (node (node (lf 46732801122309) (lf 139650460008506) (lf 46732801122309) (lf 46732801122309)) (lf 1482805) (lf 123709890977949) (lf 3326217)) (node (node (lf 14966595743) (lf 139653010145376) (lf 14966595743) (lf 14966595743)) (lf 3557138461) (lf 15906709733) (lf 3342663)) (node (lf 1026919682362613922) (lf 125908377247941) (lf 132507057873125) (lf 3408255))) (node (node (node (lf 112711552868493) (lf 117659287601196) (lf 112711552868493) (lf 112711552868493)) (lf 12819243183) (lf 5704933397) (lf 7986667575)) (node (node (lf 10805764245) (lf 15033172035) (lf 10805764245) (lf 10805764245)) (lf 11437512784544503578646) (lf 9298167940976811344028) (lf 3211553)) (node (lf 12953329823) (lf 69823216705591) (lf 62129454243913) (lf 3342687)) (node (lf 127005338443943) (lf 1044949476249747652) (lf 9298240007368016167116) (lf 12886007872))) (node (node (node (lf 1433735) (lf 123157382692916) (lf 1433735) (lf 1433735)) (lf 35737416572945) (lf 47834326425623) (lf 2072796)) (node (node (lf 102815008792731) (lf 14228774996) (lf 102815008792731) (lf 102815008792731)) (lf 12953526455) (lf 123710025162911) (lf 3260715)) (node (lf 10699336765825203077155) (lf 105015911309487) (lf 128108608430249) (lf 3441003)) (node (lf 101716705222823) (lf 1794255) (lf 110620845065368920025317422) (lf 16107233392))) (node (node (node (lf 11879456905) (lf 126456051843126) (lf 11879456905) (lf 11879456905)) (lf 132503030833297) (lf 6376087579) (lf 140203706269886)) (node (node (lf 720662262378037388) (lf 123159530176596) (lf 720662262378037388) (lf 720662262378037388)) (lf 4362559541) (lf 123709957996704) (lf 3244349)) (node (lf 55528088969221) (lf 106115624272048) (lf 1941613) (lf 3252619)) (node (lf 102816082665643) (lf 15906611405) (lf 13577312605488510992464) (lf 123155772080156))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 139648446742556) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167055019) (lf 647239) (lf 132507192107217)) (node (node (lf 7674638256168252833928) (lf 12482797626) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7084346957107568115856) (lf 1810525) (lf 3252619)) (node (node (lf 2214846487) (lf 139652204838996) (lf 2214846487) (lf 2214846487)) (lf 3959857181) (lf 1925351) (lf 3350935)) (node (lf 95119098552483) (lf 565315) (lf 59930565189677) (lf 3473785))) (node (node (node (lf 1630343) (lf 138549740404776) (lf 1630343) (lf 1630343)) (lf 8707655931444491223180) (lf 132505178579089) (lf 679987)) (node (node (lf 117110136348821) (lf 116561118134336) (lf 117110136348821) (lf 117110136348821)) (lf 101167217803412) (lf 139103322218709) (lf 3293455)) (node (node (lf 14966579351) (lf 131956831289446) (lf 14966579351) (lf 14966579351)) (lf 11658900736126495391788) (lf 108203214782563847118569510) (lf 3342667)) (node (lf 30239724216359) (lf 98530627489893313900199942) (lf 139104127639725) (lf 11274616839))) (node (node (node (lf 385041) (lf 138550008840236) (lf 385041) (lf 385041)) (lf 12819226791) (lf 5704818709) (lf 8389615675)) (node (node (lf 12416376969) (lf 13422420040) (lf 12416376969) (lf 12416376969)) (lf 105015642742935) (lf 69825498701915) (lf 3227941)) (node (lf 15100813469) (lf 96111964126363120197550110) (lf 62129454227497) (lf 3391845)) (node (lf 6715398561535624495238) (lf 647245) (lf 9298240007367613317292) (lf 1695879))) (node (node (node (lf 1187857) (lf 139650057355316) (lf 1187857) (lf 1187857)) (lf 97318524526761) (lf 14899929238) (lf 69827243663455)) (node (node (lf 119859250970779) (lf 15301640271) (lf 119859250970779) (lf 119859250970779)) (lf 12953526441) (lf 9371954918371161129118) (lf 3391797)) (node (lf 1368227) (lf 140200551833775) (lf 1080992019110461640) (lf 3260783)) (node (lf 6789194545579406164104) (lf 5436448837) (lf 132507192058031) (lf 94568469331996)))) (node (node (node (node (lf 2483101701) (lf 102265856147496) (lf 2483101701) (lf 2483101701)) (lf 1417261) (lf 1695943) (lf 132507057660081)) (node (node (lf 5570224147) (lf 116560715481146) (lf 5570224147) (lf 5570224147)) (lf 3959857203) (lf 68725987057693) (lf 3350935)) (node (node (lf 6375596059) (lf 131955757547606) (lf 6375596059) (lf 6375596059)) (lf 8389091357) (lf 1876069) (lf 3547567)) (node (lf 125905692565667) (lf 55531042054213) (lf 68727060930637) (lf 3219847))) (node (node (node (lf 11342585993) (lf 102266124582956) (lf 11342585993) (lf 11342585993)) (lf 4228259887) (lf 132506252353681) (lf 974935)) (node (node (lf 47832446984211) (lf 126456722931776) (lf 47832446984211) (lf 47832446984211)) (lf 12148048020) (lf 139103322218653) (lf 3211543)) (node (node (lf 35736342732817) (lf 139654083887216) (lf 35736342732817) (lf 35736342732817)) (lf 35738356244535) (lf 1071984270166769830) (lf 3227987)) (node (lf 56628540203047) (lf 1646665) (lf 139104396091597) (lf 12080021511))) (node (node (node (lf 647215) (lf 105565196386356) (lf 647215) (lf 647215)) (lf 1450033) (lf 14765695124) (lf 2072701)) (node (node (lf 87970997764232) (lf 123158724870216) (lf 87970997764232) (lf 87970997764232)) (lf 101167352037526) (lf 69825364451359) (lf 3326247)) (node (lf 15100813457) (lf 106115691405471) (lf 7584161865) (lf 3359079)) (node (lf 26940786663461) (lf 876623) (lf 62129856929839) (lf 14362402902))) (node (node (node (lf 5436088337) (lf 109963377180726) (lf 5436088337) (lf 5436088337)) (lf 132503030849705) (lf 794711) (lf 14093884496544902529086)) (node (node (lf 6241394717) (lf 16107044943) (lf 6241394717) (lf 6241394717)) (lf 105015911211163) (lf 12986944728738600452128) (lf 3408183)) (node (lf 29139809902627) (lf 9371810785588483047582) (lf 7449960491) (lf 3375473)) (node (lf 8560118009301034123400) (lf 7315628109) (lf 140203773452463) (lf 105563585773596)))) (node (node (node (node (lf 4630814725) (lf 11274936360) (lf 4630814725) (lf 4630814725)) (lf 97318390292621) (lf 62127843418185) (lf 1085498367919390896)) (node (node (lf 46732801122323) (lf 126456320278586) (lf 46732801122323) (lf 46732801122323)) (lf 3691405347) (lf 105180088500219139439820828) (lf 3547567)) (node (node (lf 10805829787) (lf 126458870415456) (lf 10805829787) (lf 10805829787)) (lf 4362444829) (lf 13134568226422339960868) (lf 3211591)) (node (lf 125906229469349) (lf 97926681079912863791333380) (lf 68726792429613) (lf 3441021))) (node (node (node (lf 900812294115631238) (lf 11543371820) (lf 900812294115631238) (lf 900812294115631238)) (lf 7449600047) (lf 5704933395) (lf 8523800631)) (node (node (lf 14429708439) (lf 1695811) (lf 14429708439) (lf 14429708439)) (lf 34638307581975) (lf 139103053652125) (lf 3195163)) (node (lf 10805829789) (lf 69823350956063) (lf 57731273498697) (lf 3211615)) (node (lf 100616656707747) (lf 110514274869385) (lf 139104127590573) (lf 12482723847))) (node (node (node (lf 1433745) (lf 13893009460) (lf 1433745) (lf 1433745)) (lf 26941055115281) (lf 1761367) (lf 1711436586065690716)) (node (node (lf 101165808386184) (lf 138551887888456) (lf 101165808386184) (lf 101165808386184)) (lf 101717107974313) (lf 140202833862875) (lf 3522857)) (node (lf 2617548835) (lf 140200686117047) (lf 132506789404901) (lf 3539303)) (node (lf 10920940892388331913224) (lf 1695949) (lf 69826438324327) (lf 15301927012))) (node (node (node (lf 11879456909) (lf 117659958689846) (lf 11879456909) (lf 11879456909)) (lf 132503030833321) (lf 794697) (lf 17114710238)) (node (node (lf 121506572230797) (lf 17046683727) (lf 121506572230797) (lf 121506572230797)) (lf 104466155389082) (lf 1013431976714698912) (lf 3359035)) (node (lf 55528357437477) (lf 1441187619047604256) (lf 15906726059) (lf 3482023)) (node (lf 10994736881380318609451) (lf 14832738501) (lf 9372022478413690945710) (lf 13892812828)))) (node (node (node (node (lf 581639) (lf 123156577386536) (lf 581639) (lf 581639)) (lf 130304007577741) (lf 101553310987325458780586000) (lf 974931)) (node (node (lf 10182981046450943836164) (lf 12885450816) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3557187621) (lf 139103053766869) (lf 3162383)) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (lf 8389042221) (lf 1892455) (lf 3195211)) (node (lf 1026919682631049378) (lf 125358017413317) (lf 139104396091627) (lf 3441023))) (node (node (node (lf 112711552966797) (lf 123156845821996) (lf 112711552966797) (lf 112711552966797)) (lf 16040468655) (lf 51132995624981) (lf 25233899624)) (node (node (lf 10134659209) (lf 15301640259) (lf 10134659209) (lf 10134659209)) (lf 11437512780695877238806) (lf 9298167940976811278492) (lf 3244321)) (node (lf 15100813471) (lf 69823216705583) (lf 62129454243881) (lf 3440993)) (node (lf 127005875314855) (lf 936859236700815496) (lf 9298240007368016167084) (lf 1105987))) (node (node (node (lf 1433759) (lf 125356405981236) (lf 1433759) (lf 1433759)) (lf 62126769446953) (lf 52232641372183) (lf 16980476124)) (node (node (lf 120407194837147) (lf 14362001487) (lf 120407194837147) (lf 120407194837147)) (lf 12416639145) (lf 140202833862815) (lf 3309867)) (node (lf 11208532131) (lf 105015911309471) (lf 132506789388489) (lf 3195245)) (node (lf 97318121824393) (lf 1925327) (lf 110621361574202983892762670) (lf 16912449543))) (node (node (node (lf 14026940553) (lf 131953610063926) (lf 14026940553) (lf 14026940553)) (lf 106114751733905) (lf 14967087323) (lf 140203706269886)) (node (node (lf 990879889489084564) (lf 125358553464916) (lf 990879889489084564) (lf 990879889489084564)) (lf 4362559533) (lf 123709823778976) (lf 3277117)) (node (lf 55528894341157) (lf 106115624272032) (lf 62129722712165) (lf 3375481)) (node (lf 102815948431523) (lf 14832738445) (lf 13577312605488510992432) (lf 125354795368476))))))
set_option maxRecDepth 524288 in
private def p2305422 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaba58bc63111051c8639083d4962b286c3694b13817211a2588c58d0a292c3e05c82cc961b05140814b0b8c5a24aa584c0b905be0b32583c1450cbe100408140c38186079a399c1b705951c8e399868987aa1a243914b0581562902581c1a10a490ce60d3833905752c0608f80e6933b04fc4ce4aff81720b3a57ec63b03560aea57dc01b003a0afa57cc7470a292bde29c81ab03a12bd60d5854303a52bce1a582f48e0b120407246ad85c60aa2340c6a50ed21c1204fc007013e1a043c686ac95e3063c0054aef8a0e0f8a576c4d508c52bae05a806495d309bc0324ae38a8a14ec5714acd959a2b663d28ad915cf1e94572c50900152b8e3ff8ae18a02200256cc8010a6a25bc3ff4a3f806a28fa566cad9159a1ff256ccad90c7d118623083be95bf0a14138806495bb0d6433c4adb8b5e0f8a56ccad1100e18bc31887fb0fd62b5e26d8ad58172119a569c3a908c52b46315863e959f020411f8064959b18fc316862f0c6211dc40087fb0fd61fcc565c0b914812b2631b85d10a7e24f2563c06b00d20dda33ac1230906139a339c6750c3a19ca562c6210c4a19c2561c145028e22aa54dc27315352b0631b833d05792afe0a8838492f325e41574abd927e0bca55dc2f3065a1c3255cc1ff05e52ade5568065156b03741af82f4955b07f45564a9d83fa2a72559c5d10bf92ac61d4846a955f1c7c1ea4a65814e2992556c35d05e52aae2be86589553246c18c883e954f0b941554aa586c60d940324aa388e622aa550c4db0cf52a7e19e88b4953b03740324a9b830e079a54cc47310b12a5e0ff82f8952b051c0674a9388d21f3a347c68f0e4d2a4610282f2945f0d345174a8f88e62392546c4c90ce126464c882f29517045c530c2f505f2046c5304a8984ce0192543c2e5150b02841554a8393320192540c36305e529fe05180ce94fb07fc17b4a7b895e197253cc42109fd29de257814713b929d618882fd105d29ce1ac835b00c929c60f7815f03e126fe4df874e94df0d2c1664a6d83fe0892535c361059929a613781ee94cf0c4418a884694cb12d42274a638a160f8a530c24300c9297e0c581ec94bb11cc40d4a5b8a8a14ec52cc8210a02208a52bc18d055d29560c682a88cc716c43314a5384ee16c430d4a51832609dc0f84a4f86d20b32526c3f907ee1962525c1bf03d929262f28678948f14142848566948b1a543c34a4392820ab2520c3a908d128265048a38947f07bc4e081f0947b11b445446e78c620a3437382a294770a341514a398a6a146251bc3570cf128d60db800a946711cc3e94a31844608942008040945f0d3c0324a2d804a002a512c1bb144928ae11e8a2982360192513c1b7059d28961a982c8944702a40664a21881a103c1e1494f929e1d1a50fc26d00c928763b88a1b8f2a1d1a50cc7b112dd067e0f881ef02be067a50bc189055128561a882f494270c8c185889a94230f0c1e083f10741283e05480ce941b16c432d4a0b82c2066a504c7470d221e044f2498589b6119a386c5450e191a4e34987830c7d1c361bb870d130a18fa503c50110c128162a2863e9407151428c46b78d5e1e3c35b4a018fba002a4ffc7bd128127f60c982ac93f727ec1398277116127ee4188281108927e60c389f78f62002a4c7c98f0e8d27d60fa86d90d9127ce2db865a93e306542b181ea93df1eb400546d98f1e1b624f6c39b13d7029422849e98b6e19824f3c2e505ce213a4f2c5350c7d278e21483c293c314ec31f49df8f96237403249dd885213fa4edc7bd00151d263c2874893b31ee400549d7832e0aa236ec7690db927561cf8455814a11524e9c15101a9274617182e51021273e05280d2939b158c172819703d9272e4b886d09393048c07249c787ee0e7a4e2c00b1387058c15449c182be002a4dfc79b0edd26f619e8670937701441ea86a113731e3c38f49b787c212fa4dac38d08a11d0e25a865c8e831d0c3a049b3935e1dba4d8c19905511d4e3c287528deb029415546978d2e1bd24d7c79b0f3126b63a987850f3d26ae3c28782935325cc3bf448581c212124d3c4b50cc126963cf86f18f0a1bc24d1c57d0cb52686256849d07c5267e34b86ea933b053c032404587fe01124cdc7790c51266606e82f4932f029c15749958c76148a4c9c1a10a4526460ff800a8563029417282b08d53014434786a88dcf1b9c4c7c6910f0218fa4c6c039010d262e0b281ca931309ec1c049878282054c03249858d2e1e2a4c1c30311112606219862892ff08b41148161041925f624c84a507c525ee3ca879292f30634005497792e21dfa4bac63b02ee06ac28a85230e8a25ce3cd874e92e31e6c376496f8a0a002a4b6c00700a21a0c3c786a092d7001c343c6870d0925a628a86e90e971ddc3a549678d2e1c324b2c49f09620f8a4b1c46b12c302ac15e495f8b52196a398c7950e6125761c8895b800e0f5434289598efa1c824abc3e109812556003868f0d19254e05882bc92a31e4c4a7c7950f01253637682bc92971e5437346e18d3e1e34370494983260aa24a3c2ef0451251621784fe928717a433c49418312002a49fc161001524f60d585228ba7128c25b83e2835f06bc2e98522927724ec2378477119924ee4848471119d24e647d846f11f924de43e853b10fd24d61cd844a926724cc48f853b124124ce2a28535124d) (ReplayFast.packedGroup 6 0x2234539889d0c82195c2c4889517da203c5b0850117a12fb61738563147d2fae184889897d3193c2af8b9917c628ba5f3c3d707ba13025f2ca9b112d2f8e208840d09f92f4e05580d08abf2e6421580310abe11fc27e498b863e262c5e94be1815600a40674bdf97be033a5eec1ab17b92f7e07a82f497bb14044214b1790862a76280884093170ba418f843d13162c5c54e826917b929f653e806497bb193c21d8bb9097a11cc3e9806517aa29f606e8a7c953b28cc54e4bdb84a209845ecc3490d031a0402846a58ed21a925ebc47310f12a76327843b05d20c7c21e898b162e2e6454e4bd58612224a5afc45f0a492c5e4c5864f087612f45cc8279006200e4043837b07e612e4240847f01fa03042338bc893170cb44c58a330c9e10ec5dc8a2f17452a6e28088949317193c21d84bd1732014c02b8279006200e404383f30972120423f80fd0016262c54d86310c5a2e74569887c9537024c2398879103e24641468b610aa21dfc373879b02f61bb45af891493170b9c0c38a711536088c2ae898a930f18ac58b443d887a261c5e94b9382f621024c3c43d130e008401880351726193c21d8b991311261e21e898717a711cc41f498d81fa0ffc0214987887a261c519864f08762e6413d84bd131a2e4c54eca9d17470c245cfc47311252a7625e8a9d01ea29f653e800a953b2f1c54e83fd09712e4e327843b17720cb45398a2f17462f245cf855917252e7e5e8863f08e62e7a5e8c77f0f361bb41848869101e225c5e7c28d15f92f2623984c2953b2ee425e8bc709720ffc07e8a9d04512f1e24082f497730f5c1ee84b8973b18bc3188876931b10b44c64987850215941738b9c887b10ec3278429130e10f413d8bb917322f245d184fd0062131423f8bc6979b09ec1c24bcb8b66185a5e4c27b0852193c5cc8ba309fa131423f855f178f2e6c298863f0efe1e6c3cc830907022eee1968b430fc628bc44e455f810e0ffc01c84c0887b261c214843b0c9e21243d68839105a1904315828d08da20f45cc84fd08fe137456f8b9b0a6215942af863f101221043bf817b0f361b9c3bc843c930f2eec3d68839130e2db45dec46d10792eee214843b0c9e2ee42368bbd17752f161a88380978726843f64a958046008454a87a4978315642f2861897730f5c1ee8bb9177f03a42604bbd8876014c02e8b9916e12eee13d842916a626844c38b6d06421fea5dcc42908221fdc0a584fc96a7178c2d08616930f13cc0a9898714e617a433e4aed85ce0e124b4ca7300ca09a41c042e995da2044435829d05d22d4c4b4809b0fde024c18f8831114a2a8c256849d028e0f8c06880ab051a18c431f877f0f361bb415e8309065a2ede4428bb184060bca4b4caa3051a0c7c4188bb10afa2edc456817b12d20a8a5dbc3fd114a16941f1849d176b0c843f74bb1863e2edc4184aed90d62bb4318863f061222143bf879b0dda2ec418f883115462edc04d87ef095a00d45da4bb78612221445286e7064205ac3f784ad093a0f8c101822b01ef03dc17c4bb5851a2294049809b0fde127454a83e30156080c15e832d05e511062208518976318c45d84bb389b619da5d8c3fd0afa2294243863f0f061e143cb8657064219043f788b508e611b445588a9093a136c1f18baf8ae619da576c531063e20c4452847308da22ac4548aed115e14ec29a88b113f622b421485ad0c3510f621e8628975b204431f8b538a9615045a94bab95aa22a25d4c413081e14ba5d3c7d900152e9623a88d8808b01145b74ba38c5618bc58588f9122615645d0caed17252e7e48b8541173e0b9c40f4b9f8fa6207c2b28281147d2e760f78025147d2e6e30c861b07fa15cc1f14b99828a054425e4b978a76153c4694b95824a01925c9c3a9171a12e45c8c47f08c52c2e3158b0a971f00d406a4aed87522bb45c6c3f707e60ef250fc37f070a049450f4b8b84120be25c4c35506a601925b6c4db16da13f25c3c4f10cf52e16236890e970711b443b4b8188da242a5bfc413082221cc40c88ed0cfa0cb457e4b7d82fe05d44104b7b86a20bd41c080dd15bd2de623a881496ef09fc50f4b7586ce0da40324b73817203525a9cb5311592db62158b6c96e311b427e841109b6137c3e7806496df00bc0434b6d94e619ea5b5c4751141255e1ed895696d30da45ac4b678826103430c4b65859a2d8e011800a93830b34165802313812d862a8863e96bf2bf42808916898711b448444bd89860f6425e4b5d859606ec5adc06516b302d41664b57922e140448a4b558f7201925a9c501115d2d460558b4f898a119a5a6c57904152d2e01c8b4980162d1e0c381ff04452d1601981ee968719043384b418072050c08147118efa1c4259fc1bf006a07ba59ec7830f0a1dca34dc77d0d35289616d8a24967709cc1be4b398e4e0f5259bc17b0a8e075a59ac53915ee2c5428a4b33851a0afa495c8290a9615044928501125528a616782cd048e28a2596c03507812bbe0148b2c95db0ea45768aee966305ec51d4b2f871e144a596c1a103a90bc606e82f096570e942924b2984f209a403246e184ca1b840284b278b92185a350c6a100a12c961d285209647029c1554b2185120e0258fc12301cd291601f822a8dab291436a46958d2a1b5257cc1bf05951a463488af8963b253c28a4b1b832e0b841544b198332)) (q (ReplayFast.packedGroup 6 0x1bda2afc351145e261c01c8b410abe040404989470afa2d242398991128a00e42af8a2b0e8e2d8431f854b15e224823a3c0390abe05ac3c587810e1e1e543758747169621fc57885510a2a21ea515c16b101a20943738af10a8a20824c8c16b10f2207c3738af10a9624522dcc08114550dae5dc85b906d62ed43de88a502862ada2dcc7bd132211cc455836b0f7a229407b835d06be2f74032436b976a0dac2dc426b84fa09ac03245b98b722ee25eec47509fe10ac450499b8f36266a2dcc7bd132112f63de816300150dae25e823d10d603dc2dc836b025204942368467115116e611e87bd114a2f740328039010209f413a8b41020222c4408809301c20bbc2a886e702d605ec11588ad0b4b16e42d283e297bb046c0908101042e0be235cc79b086a266a343c0db000e1a1c35c44bd897a21aa5ccc42b09ed1c7e1ea85dd0e3e1e3c3b14aa3885213da25ec4bd08e62b0a25ec4bd10220cb431880f7154611d423684f909fe228445484c50852136c45888b516c22d0c5adc9af0efd2d2e01c8b410abe27c6049816b147512f631880f7154613ac25e455f82020bbc11144bd9586157c18484bd1109157e3de88a50c7e11d427c84ff114204a401a8429085622c40328545048e27c445644bd958622ac19686310f7a22943bf879b0f3213e42628129168622d41b18b4b00c903de18f80f7097a157c4184a33898a118a511c0b91779157e2af843b0c9e2e644abc2dd06fd157e1a58309105d12f607b895714660a7421d864f097a157c1348b9904f22f745f382dd14462d6a5ffc2dd05992ff623f867a97f70ff41ff822896bb008c01282d28abf193c21d8b9905ba0dec14e843b0c9e2e6416e8a2317ce12f41a58b890abe2d72511c0230042288a5aec30912992c0616f8b5c9467255c5da474f8f361d3c290495781ee28cc580895697e302e42324b0185ba052c580827917ba0dfa5f7c06517bf008c01282c897bb0de45ee8be317112f76011802101a92d564468b549603052c58082dd06f52ede2a88ad096030c241a5888d0f722e2421d864f0abe25324d0cb0101a1255e51988a513422edc4528a3312ae08f44d080f7090e2f7413e803904ea22c4408855117721ef41018361116a25442be858904562bc44564bdd8f7a229407b806506be2ee25e1c03501ad255e51988a51342255c5dbc309176d255e51980f7178622c445289a1090e255c2be85a5115a15144a888b506c22ee24a8c64115a2254432b4bc3914a26842d08957914a255c5dcc309110928ce07b8aa3178628cc13c82690c9e10ec5dc806517122f4616e8b58978728cc07b8aa30c9e10ec5dc847317921a7c05c8ac305ba0dec06a803117112e861f983fd0c2d0ba60bd892081ef0c7c17480f70e4f11d441a468d800e1a34383872707aa10d43144b878ae619e25b8c32106121fb2541c3510cf9253623a888881ef0ba407b87ad88ea21ba07bc94d0f5a0ba423a80f70612222207bc47501ee0c843f940f788ea1f044648a8308ea23244d0820301ee18c44ab82230afa16842d2816b11aa23442a2863f0dce1e0422387950e8e146a541c26904f228bc5414a3f86a20bca4c5c4d1099a26ea4abc9a1040603dc114494d85d22daa3d6c2e90d3d1e4e1d184688d87172433f468f87aa1a3c36146bb834207ba1dcc3b900a11a7e23a8473119d0ee634f878d0d750ba618f82e90772262a21ec05700aa0dc21dcc43d0876193c5cc8793077220b442287ad06421f9a3d6c28d1072193c21d8b99090e26844a6824f0f5a20245b085510efe1e2c3cd870f0dda1b5c184882f12ae06ac4218a3f0c8221241a88b6d8bd619e251fcb610f061e143cb86570b122f744204957857e0aec0ea80ab065a00a45ef47ad90721eb4136827f05ce00d403289d3016e2ef24a6c64f08762e64184882f129a19045e28848929b121c327843b17321eb4146894d10122d843c187850f2e195c2c488411072140c4d0494d85ce00d451f89d30a6202ac31f837b0efe0cb43cd894c8773193c21d8b9907721e4e3188b9d130e1ed44398b6c87731e4c13c83b912ae193c21d843d173209cc5f1826916e22e845fa4b71970e2dc25d0c46d17e22fcc1908a950f4a019254ac7fb09ba2b343f28ad90ff61dfc05b879b08ca1d3c5f7495786f22fdc4ab43b9887a193c21d8b990f2609cc5f1827904d20ee45d0846d152a0c245fc4a9588da2fac184880f0f72224444e8b610aa2019405b84dd0efe11943cd83a307521d3c5f6889694fb140447643b9887a1e4c139826904f203a41dc8a7d01d22a521dcc64f08762e64196837917ee2f8c51780650252049427e89d307722f0c232863f08da2fac2a8881c97870c245e1850717a12fde011802113a51e4e3c98bf697f31ee45b6889097ef193c21d8b9907012fd619087ea97e70c844034bf18642200a5f7c3a3075220045f6c1ab0ba2149a54aca95134203d410182f697d30c244464a0f8ba2148a3c9c64f08762e6414e855f0f26255c0118021141d255e327843b17ce255c517830906422f0a3c9c43d01d212b424e879300461f1c01087dd0f6a2a541f189d3012603ec17387a90aa21b9c0b5822d0aee088a3c9c64f0876157c5f4879297430c24434479388da10f4243843b0c9e2fac5f687930f2a1e0431f85310a760c2444688911742225a5f6c32d0612) (ReplayFast.packedGroup 6 0xd063268113068131de084810b0ce131d620584090cd931ce1c5899a98e319342658340867f193419f85d50cdd31b66288c6d0a3131be21b899a98db0e443974c6b90320f8a634ca570eb9319e2c5872098cb0e3c555851298c70cc46124c6186aa2b7a62fc84718bb06343be4c5b83221df262cc1a10595315e196837a98ab10cc3144c538ba218cc3364c518afe1452627c5cd0afe17fa1a0c3410ce131362a38bdc9897017c02a828a989326cc2ff4c478b461982622c88f05fa2162621c5c90cf131061c2837f06aa2ca261fc8a507c52e4e0ba8b92987b27a444a4c3b8d561ba261cc335066e1a2a61bc5390a2930d661486d2986716d42d18c3190ae0f8a617c5730be530b643983e2943b28742ff4c2b8322276a614ca1b0a31309e12381c8984b193460e4c23871a1462610caab0a29307e20a84fa951b18d45464c1d8c6617443374c1b8c7606ac29c8524983305ec60bc54d071e146260ac4c7099626ea609c5470a29304641c8adb1089303e17e889a981b24a4284877c981714044914c0994aa2802603ca550f19301652a8776980702ac3764c01898a2fe61d184648d6f001c36f81f481b705ac154408d811a036c35b80b297eb10042e04bf3935e19ba5f7ca5513b12f9e52a87688d0f11f43434bdd82ee14525edc2590c052eee0bb8b1097732ee43f382ff0fd92ee61808317105d2ed618587f8974718dc15d4b9b922a152c40f4b59823e02ea5a6c27504ce2fba5a5c187036e0b3c16580b506ba0194017827503cd2cb61a582dd06f62d645944b0784e60b9c1bd4acf959e2392578c8c908ee239256cc91d08de244a567c46f11c10bee1b082fa958300c4216808681c7038c5794aaf8c562c2c0e1875e952b03741af82f6951f0d841794a8b84d209e41784a1f9042162441242f1945e0bc403249e589020be24e6c7e502f61ffa4acc28d05791f2e14682ba8f8b07fc3bb47bf83fa07fc38380648f4b08a42d083e28f3707fc4ed4795911a2fe23c7c05b12b11e363e9800a8efb1f84005477b8f6a002a3bbc7cb00151dd63e7800a8ed31e9400547678fae002a3afc7e300151d763d4800a8eb71f0400547598f8a002a3aac02700151cee3df800a875b103c1d643ab881e0eaa383c7c700150e9e2038389074d1c0638387008dc71c1c37146cf8e0e1b3a35ac7070d691a76383869c87ab1cec1ea40518e760142003c73b000d1c4e39d87128e371cec38d47358ed21d9a395c7690e5510e63be84388d971df436546c78efa1b1a358c77d0d611c663be87188e5f1e3c55746838f1e1a0a392c78f0ebd1bee3c786fa8e1f1e3439a415d8e1e057236bc70f0dad18a63ca86288d471e5435140918f2a0242362c7770ee91aae3bb87548d4f1e6c35346298ef618a22b8c75d0ae11a9e3ac85708d471d6c2b844398e5e10e21eac72507a90576362815c81231aac04840518d4e0142345c6a300a1001e34580069323008c50f498184be2f6a4bacb6717351c7e205871e92b3018454549398a7225d23ccc4b7160d1e1631689e08f0718b44f241af8c7606ba3bcc15113b91d1e29a85148ddb0a5456046eb806a27320dac01d036906c600e81b0836700740d94439871610e21cbc387072d177620585dc8bbf102c2ef44d38812134a1cac387072900b600c802c874f007c1d3441f880a107a059c01b01651a361b0867e8d0b104c5674037804200da218c40d086102ee01180ba839300940e445f3882617ca0e3c025038d072e01281ca8d032f2449c44e78822139a2f8c4130be117d620985f489d3104427444e5882213922fbc4130bed19d61228b4c8b0303d4382455f882219d2222c411081a2bc201ec55f007a2dc21b5c357070505e626d84f8807b03dc547836b007a0b741a5837a807b157c1b580f70d1a1a1401e8bf482df0ea4596403d88da11cc23a8641051a0c843d187f10fea2b343f987fd0ff61dfc3c1878b15b227743cd87850e1e200c376877913221e5c36b89810fca2a5401e809d012e111432b858f0b02162415086810ffe0d0c5a581ab15c100f6320828d06422b343c5870f0dd61e0c3c287730f2e1dfc3cd89910f321de451d816b02de195c2be822d044a07f41018065085600f427b84d507c505be14687f50fe21e8c3208489092219540bc83430e8e10540b7866d098a13da0bcc28d0c8219bc0b7c5cd02de25640bc4981851a0b9c1bd832d145e0aec15e802f034202ac0f781e7019a14c44c04b4b857e07440e980b300d628ae35986a58d4a0142346c63117e91a161b5855f178a2fca340c2bb034a1a321a3c66f0bfe09441a34179891228aa0b7c685054605e40b78007086e18a21a3c66d0bfe04541308681068d26e61ea89b90e6d2d2629d854517c91a0e34180068abf03dc547855e95e313dc4724a8f881a104427b8a8e945712441ea455f86d6157c16e83848abf0dac2af838093231e643768345057a044c5a14981812605ac37349458a96154449047478bfa180c2e682611375157e1b580f7128a0c242af874714e62bb44c88987065a21a444e88870f6e203c44c828d0c8215445b0877f0f361bb43bc879905760af457e8bbb034a225c0898a2b0dce027404b80070d061e3c3578981016528ae0bd8a9a93230c244ee894c928b03dc1b5855f17451d1e2af805500720404073848308e613e45ea46f78f36))) (q (q (ReplayFast.packedGroup 6 0xf6c6e74a35946a0b3a4dfc9bf0bf9271e4e384509bb7008c01282ce9bb325cc5814dd79bae219418288469baf0c24186882a946b009451a4dbb86960b3416581bb1b7609fc032811f15e5375631983350bb619ba6bec6410b1235f26e9c9ff0551374650b878c9b9f0f8425d4dcd8552372e0c487749b930aa46e3c18913dd371615481890ef5370e1fc83a09b8322a412d883c9b7f229c12d883a9b7b22b412d88409b7736441bd49f993f220aa6dcc37b049a36426dbc34b06f936d60c4877c92870d644a14db38b1236c629985148f23162432087909b5f18cc50747918cae18cc2e8879112e614cc2914dad87ae10342078dab87420ef26d4c03503e1369e01b80d49b4b1d2428a4d1b8642346a6d1c7f707c5363e2538d109b0b15741d4852e88d7103c208846a973f104c208867692cb06840f347958f2a223c190896511351e563ca8b9e957f35742254a799aca1462168c2e704fe09b45c48065016a0b423dcc58d02fe14523cac313110a1e543dc831d105d1ee61738273157d1e5640787b90f2a222423a8a789b07360c5248adf1b1d342e611844a8f2b1e544498321113611cc53cc88f12cb0c744b2882e93bb26d428c47b98642226a3cac313110a05440bd854b111a1ee44ee83211136129c447809b08da1b9c448879510d2342c05c889d05ba093c4e9862b005218fc36a81d693bb0c4c442815102f6152c27f89dd14f210ac44c8da31136162458e8d849b470c4c442815109f205ec2a5888d0f720c7432f882f0b4e25941f1888f09b2026c5948b550dce0e041a9886895bb17bc56e4a4b85be292a6d0c2df016a03526cfc0d70232034a6cec1bf05be0b2a6cdc2df15fd36660b9896a9b2f05ec28d4d95896e16bc3304bb38bca2eca6c8c1491b21364e44685d29b2304e4032498d931a03fa6c7cbc1085a29ca6c6c59f0cb5362e035806d0c0536260a28aec9b0f0d5c1bf837d1ad61a1269cc47f17fa34e433b4d859352225c31f862b113a18c4434862f1122361456b88929b0b11dc56588889b07179433b81290cf126a631685410c7d149e4d485269b031e046bfca1b19f535f62998c489af72cbc444496d834e06944b6479392e225cc15f852501561e4a6bccc1d135b26b45644d778f3a35d650d8512989330742e88c489ae7028c2264d71935e30726b7c505039535b631d81ab15ea0ec42924c8b8b12322a6b5c119059935660a48139171235626b4c54702f607426b3c335066e26ea6b2c38d08a5358e2ea85cd1375358620d853d1565355629986331aa9283e2998a0e964b18d42e88b249abf02941564d5d871a144a6adc53912793566594837c9aaf16ec3304d558ba214826a9c0a5089d352e3248d4a9aa30cd4129837698cf15fc6334d4f82e207ca6a6c5d1183a19cc3248c149a97192c4dd4d49815611926a3c49f089d3516325866c986f05ec61b4d43937e18026a0c58d0bfd34fe24f865c9a7b286c5ee4d3b87fa19724dfc9bf0a4134e61ac85f29a6f052469ac27f070934ce0bd85189a63169c1f149658cb619742d389649a5f06441544965911a2592696c5730cb534ae0c489d8938f271c2274d29894e1972693c31506062132692c0d501a6050c0544d1f8482347a691c1810545348655c877c9a3f05941054ae985062ba268ec31310c9346e18988b29a330e9c38c87209a2f162c2bf895a9a2b10a41e24d138146113a688c39f0895342e16e80b91a16274a687c6250cdd2bae16e8b8905960b340e28aea8b0f161c5ee4d0d85b20b3a685c2dd02a200c45c483829a1305dc12c858d16692f2e14b82990d05109e13e84271795341e05282ae9a0b0e6c2284d03936617f2680c1ab03a933fe32083330c6e19c267ecbef105d33ee2cb8bdc99f30e3c2a6851299ef06343c64cf5831a276a4d2c295067a2bf44d28c2499e7010c0814cf1919e0ea44844cef8a0214145d34ced86fe0e1413c8a729433286442f4ceb8db21d8c2ee4ce990f614143bd4231846a08c40e845cf84621c7a19cc2950671094612885ce99cf178c33b4caf98b20742475c40b080e140465788ea99cb1e8c3f889ba99c7320c28c4ce18a0a1d6266fc0ab17f1337613d803c99b71c8438c89bb09a20e9a66cc39302fa1462666c2951999335e1818cd58612213a669c29515f9334618188a6999f0cf43374ccd867a0bb2665ccc512293326282875e998f14145004cc58a0a1e32661c24f0bfd330652b87768e47173433744978e46125a65fc4910b1e195a65ec199032227ba65dc405081617f265cc16b0a2932de47388bf0faa26ea65ac5cb0a41318616a838518c20dfa0b6c16d034a07420abc1d702ae075262dcc5b055132ce0da81d48b9f173c2ff4cb182d6075a657c62d0a4132b62c5872e995706d40e84ca986ae0b2a653c50b0ef9329647a83e2994713143384ca191fe14044804c9f91ba0f8a64ec4c5183d326e503885e95b716a456d4c99987e16bc4584c978b6216ec64a45a98b5216d464ac8f107c52b6e49088e915b5324e41585bb0b4e30c2648c6311095323e12c825f106132361a283430d41322e0bd851482e305c428a4c8985aa0aa214dc29b086e18a2007c1d1001e0752643cc73052a21b2640cc81109132160eb8c8382d60aba640ca570ebd31fe16a82aa98fb1014205860098f7107c3014c79849e074239bc73709a5) (ReplayFast.packedGroup 6 0x2f3c73388829d0302841534e7f9cc60c5442f8d7d10cd398e48f817b10c133e61b98e6d062a2182310c8590b12097c2a3862110ba106c3018771143633e2310c0091c46040c1fe83e30ae619dc26d8e628583151c0be83931ca10ae61608621057139ee07b88a69cf3206c2a588fe9cef151c4a38c369ceb0ff40804e61865a2ae22facb510ce108fe11f85f499732bdc4e58bce82ab2a5c0aa8cb91a62387c4964cb983fe39647304155948a002454b81ff1cb2063c65c8a3f151e0bcc1968365154a2a2403381551246208447388bf115a23fc43d8d310aa2097c3188e1904561dfc3c5816b031a25c44b3885f12b21f2c1bb8e790dcd05560048cb903fe0bcc5528e5906ca2a241968a8f147e291454b80e902aa34c473041558a8a019c0ff890511e6231445988271102097c3188e190e1a1dfc3c5878112e21b5c50d8155045605ac0c681d11cf621920aac8c50fbe083c17581550afa14540bd817d06561bf44b5829915fa39d265cca9703fe39640c78cb9049e058c73b4e7d943628e273dc6e712b239e604e8097020e25b273bca9703fe39640c7822b0afa34c449189310c56151431f87870d8a17fc2e88e758a1224a265ccb47045234c44918931104e152c65c4e738b122542738c31510d532e65688781143632e2544c009168e09d45444cb98452088c2be8cb89cdf0c5445642e9904a0ba4431494f8c7e253c3a34e6d9cda22d418a88669cdb190460e8c490f3a097c50d8db3115939ae4058827062a204234bc8af109e22b44358697191539a618a88628b4b208441288291afa208a0c7c18f0b4a08aa733c64118393996431825f1015398e09085b9047a019403e80cf01ae0b145ac47a583fe0bcc17c81211cb2002454b826b0f4939860b1822a9cbf19045464e5d9236217418a88aa9cb7058c1114e59952e3962698c5bb1a61396601f8a628f4b08a42d987a49c9b06344cb4a45952e29147268a629caf218c60e88609ca7394c72a891f0a7e248272ac5390a8e249a729c821104a14cc4114697851a1a5c57e4a458a0a07fc4e38a45089603d417c4a4583fe0e7c1fc8163148939462c4851a9c9b0e64259844a9a7734ec32d4e3b867a2e8a4dbc3db136d38c624f84b118592a5e0708a969c57311c33085b5185936962a88da4952338ec1544a1d869a0bda4a3c5d1143908b60a28a91131238ac548827b045a1ed44398a2f007204044a380e10b6616846164e2b90d208b45488663110238f4548827b0f6a21cc72882e31c9a0dec21e81211c6201940798e2b0486088a728c22d1c9f028407f4e319c560a9a548ca91045a38c4081807909fe38c443c822d08e6113c43a4e458a922cba71cc9870c7d2a465488e31905a38c471c88809c8303840804e31845a38c432f4e39863e38e2548c22d01fe1ed44398e41145e03740328a910ef53906720822d020610046f68881105a390e18688689c8308b46794d958b3e197a116cd951096390c0a5822d095a393c43987b515be09ec1428e411c89393e721814b1b2a389c4254e4d9bba391c09c8ade9c8721e47218e4b88e621d2724c2e30555390e0a28e429c8f0e141bf828514e5390e6ca884b1c863916171837e9c8712cc6ca884b045a1ed44398e2715be09ec1428e418242010c07e4e2785c60e126cace271b2a0dcc07b88749c6f11dc4374e27828a365471b87b510e60c2418f8869105a09ec4c485a10406389c5174e3f85020e12116c0a1045936566ca8880845b212c116882d1b2a0c7c4404e3b82c61dea71bc4b3094230b2116ce3710d238ec1164e3d8612212a71dc5b111020c2471cc0a1109508b613d80fb045208b40b0877a9c6f09ec07d8e391c6e08a271cc3fd0b4230b44f28e3783fe1dea71ac0e105e938ce2bb82f29c6316bc2cf8c2d1c5f128c32e4d958cb636542518e2d8b3e30b25cac021070a0dfc11e807d172938ae0c6877a9c532494199887a9c4f00e411445ab9bb62b920e3c52f0a1228dc56e81c68b3b16ac2ce8ca49c4b00b434e871c87730ee409a4e238b0213fa710cac515f935b60bd828d0c7606ac15f86ef0de6286c34a86ab1ada146261dc53918751a5e34b874c987718ec0d58b311876149270fc5b30b42329270ec49f0cb1336e173802f01992d2e1c48cda89930e2426445c780122d2a2dfc5bf07b6171a1a3cc75068d336e2048cda9adb150c6b64d3987c234e26b1c40b1ac525b600e896c927b18ec49e498b8812262a60ac4091829386e31c874e899310242644dbb85b636ea645c53f191533963fa8ce496970b7c5a54a299bb628a2592c53316493866318863e9823325c6084aaf955e261a3c7c0550f1d385e0538776992f169c64b45a98b4616a270ac83907c5384e44683e2875b009c1d643ab804e0eaa65ac435086e255465a4e1182ca072265ac71d16720e9c65a4e0f84be0742706c47f09d1382e36b81d09c13367c05d4e0784060be2702c5a70cb5380e0c6875e9c0323e41f14dff942e1d7a6fec3f1086137ee1a682f902c2082a681cd030ce5132626484c71a3137e62d1865a9bef008c6fac02708d137ce3a9879f184937c61a582ca9bdf06ec1ae82ca9bdb12dc32f4deb82fe16346d84de986fa0dfc1368d909bcf0e7c2294de59bb6002a29bc5371655378e167812505953786320866c9bbf0d8433c4ddd870a0df41ac8d909b9f)) (q (ReplayFast.packedGroup 6 0x2d9c54b88ed0ab2232423a88dd0b522bc254bca9711f218ac0bb894e96cf23a44398a838c6214c43a3c63f0b3b34f43c0428791d223c40e3853103ba15f447a859d10e618c431f88f10afa07740e388e911ea16746dc88e90f02286c4bd877f12e207344768c370e8e215c0b58a8311f219041ee83df07ae0a1c32b88e5091e12346be4a8390e62a0c5bf829511190a1e20684110c820a1a2cec59d11da26a43c08a1b186e1d1c42b816b19111676298855915e22a5c47c862b0b392a5e20884131cc1167631f8e59081a10443c0897b050f2a5c32b41c783ba23c42ce828711d215f420684130c32093c13d883902ee071c5b388ec838f23a441c81770a9607342078413038e2ea447c81a10c56074436a863e96cf23a453ec62d129d16a625384f4850f1d5c47883dd03ba16741438c971c3e2294474854b0afa0f7c1eb862b0c7e0c5418d878110ae368c50d8de90e8e05ac4cb8cb8850f07340318059050e2d9a2cec1dd0afa23c41ee85ad0b5220e447a8e691072167447c8a83061a22322cec8390b3a10342098619049e36b453e4e6b97c62b3a6d6cdad1cd621ca736cbf1159d2f8e0a88be29cd70c7c42b82d51a5e1c1a6d6c541035618fc3c587810dae25ec0e8816b1b5939a618c88a49ccf05ec0e94e63862a215a72cc3dd07be10441eb84130c8e1904709868d11f1077647881dd1cb22062730c3570cf9396613b8413081a18642b28cf99192103c208847119f137a64768db98a121c1a56dc315114907760ee88188b3b18b453e41e1806a28820eecde91072083447883df081a0f5c20981dd03c222941408db90c3223a42e2855b03b623b472c888d05520c1442b41e191e237a441c820d07ba0f7c0f088e915b60c642ce41e183ba20e41ef83d70a1e1714730831110ad07760f081dd16cd39867308b6703b20aa2730c3730ab623b472c8e6297470a341998ba29bd320e46f48e609cbf0cb472f4e6187be0f5c2e28e5d8a0a1c1a6f4c8f11bd223b410683dd07be2b6c72c888d1cba3982731c88d1cc30bfc4524e5d911a0c1442b8e5b95121c1a72cc57d1b86215c17c8e5903121c1a6e1c5351b85253e29a894e9cb3018415785810cb9263e4c785149c4719941b74deb8d1a21ca6f4c55b1751370e316817f129d083603183df041a36c60b4820a9b5b36b46d888e49b7315841408b669b6319041ee83df081a10441eb86570646121c6d1814b09f536b632083dd07be0f5c32b831f0646123442b8d7d9b46265c46e420d9a6e0832541c41108262a0a6b8c6330c8214c4474863f0f02312450d897b11ba144c22186569a6f07fc3834cf988c6238265cc8dd08ea36b44644c4b88c62b3a624c3dd07be0f5c18a831b10ae265c6d1420d80c60f7c0b4820c97e70a5471d89770c7d2a5e24384f4952b06846f84a8985c2285a4a3c53b0c5a263c6f547578826104433b88f88d2f34dc5178de88be3378c6f780648b4b13b4004806501ba2632276c509031d10fe4a2882487eb217c2a5880a85e32cf42ff424d928e36c20c7c00903fe396453182f1152a0934730818e849b09ac2d98228831f39640ff82f1152a2a245478a6307b605545228009152e063c72985f1049a10fc0c682230456093c2be83fd07ea1a5c2768903124e24bc319863f08e61e2c48c896709fe04ac1bb44ed89da2494585870d0256028408144ed8c82312448f890116161c34239812b09fe245a21fc4ed087e15f4114824f0b4a1a5e45688af116a35f445845a59cd2162474244ed82d60ba4111824f0b4a39fc741443f9ca6193c735843f19f239a2126c34b049910fe4578e6d11610bc653183db02aa29140048a9703fe39640c784ed151628fc5a3822904462fec2be85b307ea05ac0c685f1049a0cb45178149010e040c049803105e221fc6b8887a85e310fc72982f110be248448f828d0546399c37242f185e2218c43088670ba236c431d864117e61d12178cb310dca1ba44b8874b179e146c480838f11a509360ff8e5900122a2c111815f14c608a41fa8bfb1b7209341788d91010e032c081443f9052208440d8823101a209440586410c6636c414687450e9a1d244cd899f0f2e195c21f8a3a89db298c00481ff1cb22ae434b85b909da061c544822b01ba39d2276c009157239640aa8a6309da1a5c2dc87568f4b0c544054757902207fc0b1822b07fa040c18a80a110151a5e0ff8e5a8b4b093c13585a489db13b434b8ab889db13b4531815503fe396411482230b66063473488b08d2f13b40e68a6300122a5c0ff8e59031e093c2dc8697045615f41fe85b302062484493887f01420ba459a4697849e0cb42768a9703fe39640c7816b031a1e9465c44ed89da0634310c0a1055d13b60aa8009152e07fc72c818f0d2e3a0c731825f1d0a05ec42584ed10ce0ccc6be44ed80122a5c0ff8e59031e1a5c73181551d063a140bd884b0c7606ac5228a6302d608ac1fa83fd1b8615f40e685f90446312c12f8e530c9e0bcc17c832d0b722a94081807d1c4639743108853077e0e8c292875712e6259c3b7837709da180a742c31510bd1a5e54b81ff1cb2063c0aa869704be0c5474246979cc21a5a531ca9714c532e6493887f124232e443149cb93962bda742c85f10c2212c2c48b349d0705ac1118a8b115a05ec4274d7190fa220c6d986411ae21d12733c9af12e2) (ReplayFast.packedGroup 6 0xa7c23588e8853f0f7445283130fee23743c08a1b0e621e2c4cf80f9116e1f0c2018545081a0a7c2078627086a10dc1518d230a2605cc68b440f889211cc2438445028e239214fc8dd0eae103407c854511c20f7c446877f12e625c445b84030822104c1c7839107262324207829f02e62a5c4cd8acf11da258c439868d11f219243258d191aa9258e3bf897112c52b3e10584131b0a06840df87cb10e52a5e46488e112e625c410580f9116e1f0c2018411082632d44768d85156206840df80ab057221ca207c8dd071e232407c850f0f16267c3bf89af041610442098a3b054621cc312868d11f23074476855d19711036105840f081a0a8454b838d071e232401a83be952f03e42a2881998521e023abc46d11b911ae07989f311e90f7e1ee82fd11490f763ab83dd065a1dfc4d780f907be22346128de887bf0f741ef88e11032215c196877f12e20d2c439846b12b10f7e5f18457159d0f7654b888d04160f74031806107be0bd40728145160e36c41794a979032215c1058307060a1fdc41c8145160d23c616d82ca88d702ac23548199cb6082a3dfc2730079170e243895087af00d44e340f391e2115c0798e6b114903ce72e80f90bf20f7c1eb864f0b7a0c0c18a83190636223442b88390fee082c0c987c700c2016415787bf05f203cc115420b8416206222dc5451c310bbe29d8ad0841b18fc29d8de88417116c41c82ef114a082c10683dd07be0f5c18185c31c25116e17788a506320832177c3df05de018c6d8845a85df0bbc3e3806100b21efc22dc2ef04160be2177c45b10ae083407c8adb10e618c45b0878112f6082c1ee83df07ae2234323830d061e20e46d18a971cba23a42c48657090e265c46e847305de239222dc20d17d22b6c439828d041a03e43188b610efe26bc4b88b7f065a0d444b1895911f2116c4704b7f84160bd256dc20b041a0f741ef83d715b6229418183191c26170c41c4adb84160834579888d06120c3442b8839152e32222e1cd3705f10bbe0a58e4e85170e44289420b87ba018407283df07ba0f5c6b88e13051603e4106820b10ae2d843bf8971135e0bbc439828d0b860cb44ac831512c62294470835111f2116e320867108b6266a2e1c20b10ae33e441c83df07ba0f5c6b88db885df082c42b83df07ba0f5c6b88e130b860d2c17745c395b60832177c14512ad0a2e20884130c5618c46f588f88417082c10680f901420f7c1ee83d71ae2384c32785f905de0abc6258a970b8603e410681cd0bf2018c02c88a505160c645bf420b81420f7c1ee83d71ae2384c157820b05e535c61ee806105d6039a67cc31f0419082e03183df02c22a5c1054b7f90722a5c112420d841a2dfc4524c4b87ba01841ef82e3150a0aa40728a97173f37ec17a4b7f96fe13ac6254b6785c61bd2578c1ab141d27b62e086608a3b05141bd420d8a3a0f7c1ee83d7065a2d9c47c83311c2608341794747895e2aaa383c0e901c9147647a870710e627b420984110d1a23e4315851d01f2097c207840d08221d1c470847108da232446e84a709ee04ac38688e90736113406483be93db23d438388730a3a0f741ef840d08220f5c446874711c211b446e84a709ee051c1808da28e0f23d43838857173e23e467c88e5066635c4472863101f2097c1ee83df07ae1d0c6d181330e1a2bc44f688e899f30ccc67c80f904be1e2c4b383770256103420884f7094e237423688f099f318c45b080f897531dfc31f47078eae0acc1b983dd00c601841ef83d70cca0bf41b783111c261c1c41c4b678822104c33f4a2182e206d20f0c69b0059071e18882f30f7e20e207cc0f90f8e071c4b78cb8838f071c40c81e119f123c65b388e0838f104c20681c711e216a430a824f081e104423188e108e2232451083bd073600a4474854b0c7e1e2c36b81d503ae06840b5817b1752215c47680a5035621cc71dc2d90559312e207841118953526257865e81f303e46a44db99c261c1e55c87069a9323d40e3865a931f00b434d868a81f3263c7318d4911ca263c0e387c707ba018402c83df081a10441eb831906060c6c41c8e131b4636e471d82a50f7e08ac07d80f909f538ee54b82ae9b7329543834dad814a35f616c82aa9ae311cc46e4d498eae13ac4c7853111e2103c208862b0c7e1dfc4b88af1159e11942ac85650a3a02ac476881910e60ccc69ec1ab0571312616c8a84931f071c478840d082622944c788190502185a4c7c8a5131e2dfe5f188e4931f071c4c7865b11e92a0e14a8e3a931f2dfc47888a5131e21cc2988a830c6218fc3bf897108de2384624885705c611ac05582b9065a0dec05e82aa989318c42078411051a352415f445d88ba14925bfc98f10e606ac6f44b67881e10442314a838a6218c431f878b0dae09ec41c8b67035623b42ab88e90b2e2a0a5b3c27b1072093c29881d102d605d4356885692c7103c2088962931f263c4524a97831a1c1a4c7cbe30a391d1e207841117e1147620784111cd90a1e0508c7e83bb0d2c1bf41c7838e14740e381dd050e1d1c41c4287850e229447488f1038e16a42be83dd192e387c4c7816b152e23b45cf8d7111f12a5e29885a90c7e1e0450d898f02d615644648c49165e23724c7c531131d1d1e47485310afa1d1c2d4c62b0ead0a1e47488f1038e07742be83dd07be103420882871822)))) (q (q (q (ReplayFast.packedGroup 6 0x215c1058d1712fa2e7440684db09c22ecc1ef82e702a205e427e83f31a6a10c21efc63112fa215c5ce820b101a138443783df08ea21d21efc97d0c62140442b8b9d041620342708d1707be22324bec97d1a2e082c42b862f15ae207268bc6310b52345c4bec1bf1b3625f268bc97d0416345c40f4bff86ae2ffa68bc20b19532b2c5f4c477102925f610588570c5e207416f81bf195225f25ebcea70cf513861d480350aba05bc28383c307e230b4270846292fb215c31788a912fa0d8417e889092fb18bc1058d9d1039082e5f48d170416215c5eb83730c622e7444084db02a205e407b897d10e9345e105885717ae18c45f48b9d09b6054433b84fd09f217ac1f9849b18592fa6105844510ad2f5e5eb86310b512f5e42b820b06ae0b745ef8bd70c5e3a944888e8506420c7c3fd883d028a29825ebc857041618c42228879130b392c3a18e310fd517be25b803b8076040a222c35705ba2f7c68b420b90ae18c4317820b088a22a456b886a888b082c31885ef088a215c56b8984949329244464b5d893a12b41f149858c5e36ea2f7c20b10ae18c46f484db0cee17ac2f78985004602e44748179093612ac616420b9d1a18c4105888d0416215c524c31517d1082e1058b5d0a0218c45eb80b910ae193c18882fd149211cc41f889302aa1e32524c313039a3a2456687ff139a0d84731878b0a9629240d086d71c1e200a105c8570c62082c6f64eb188ee232a6f6c315062639fc4468757181e1f0c3f080a306c22ec40e38dec9d5f12c4755c50707c5082e3278b5d10ae18c4189831105fa3abc755820a9d5f23f4756c7430ff93aae1898acb08ee232c3a187f296bb1a043178b5d062a24425aecb9d10ae18bc189831105fa1fec41e8891014612d41b08b5d1bd92fa66078be90f853aa60a180ce955f02e455782ce90af18ac42b42d1837e0b42753c4e300c93a9605c8bfe8a5b02e4234852d059d3a8e0a6813d00c929be05c8a6e9d43138433b4e9f82860192625c7e51896202274ecd3b182f2f8c32e4b15962a305a74ac2df1d293a6e25a8d729d33184404286128d1f1a3c09a4e978b4e0f8a74acddb145e23e252fc1b714bd3a4e01880649d23139433f4e8f915e3a3628489da9d170eac589487386260c4432e8d3b0cb6201c43988489bdb2d044704cd78b7637b2607c29d181e335c18a8884981f303c4594e719ce23a261898e8785fa1fb2742c91106122242741c9050612223a1eec3dd122d39fe45383151209276617e89d89ceb229c17e888e9ce3221418387ee980302ac6004b2985b62ca40128df09cdb18b4317890c9cd719dc27083e29c630c7432e865b105a169c7184e6989620f8a730ce611242152446a448581c20f8a105c88110d21fac105882d0cc216ec2d384851859398e1b082d29cc3153c2a288d09cbb10ec0ae81c69cb70ef472cc39907c5121627084849c9f12c424f8e0092fb25f42f586769c8f0c1c4024e1b8aaa152c468439d873a0f8a6fdc5b50cb137ae4d185149bd318bc3168ddd921a36ee28487749b7321ec4f4882c9b23129c49a4d8f8bca15643084d87988222126c1c4ed1bc935c641185090eb93566522877c9a6f0bf44074c999162167c64c4d3186261ff268cc3ab08c5345e6c38a3699f323f425787f899db24742578806997319742d384a3193d318650688349897128c2d38c6a988322dc4184be986c234825f1c4a307c52e4e2588c3e96fb2df45c98808972b0ea45194b8989da1dea5bfc4ed0eb92dee2818e008ba713b43af405980b2174a34bc0590d2d17c602c85f08b4b01642d244ed80b213b20c7c059031d298e02c8a6296ef01645ca4b7580b22dda5b1c0591a612d3602c8ddc965b0164723497d80b225f20aac05902a9291602c8a4485a301641684b2980b236ea580c0591ab12bae02c8d9095d301646c14adf80b233b256dc05915d52b3e02c8ae8956f01646304aa580b2310254bc05916512a2e02c8b4c8b8f01642e34a7380b22a2a1f1c05907c5298602c8b2c949b01645c445b980b216e2517c05916e925a602c896894530164552499d80b229ca4c8c0591321258e02c8b7a91f30164580426b80b209aa47ac059145123b602c8ade91d301644ce48e580b22982470c059156d237602c8a2e80cb016403248c980b213b400548b780b213b44ed48a580b213b43be488d9ce22202439c4a30b4e380242bc5090ebd20e6424831f12611fde07e81030902039a3e3c5890a291f0e53388b3063e20c23abcd1b100a0c543f7468d80b2201c276875e8c4f12d40ae82030fcd16a6284877a8a7b0c4c3f5446b86261f92222c3151101104e18a8826882322cc45583df894e0f7c225440f8b1a3132206c5091401100e280890a87bf29346c743dd8a121e3214fc3e1093e071a106c5071251082e4408875096a1faa0fbc3a91421071e482880509661284652415d896a127c2588da281f307dc0ae40f38a122d8c52040598b5203e402c820c80c314f41d28e1a80b303cc02c885707ba2294030888d038e0bfc41c41c780b2215c105806385ca2522030c8a50416018c03084110826071c41c894903260b5c157858105ea19dc1b741c784160c5c54387f681e703cc32e88f480b303cc47a83dd114a016418987430fed01661ee88a50f8e018402c83df111a0a7c19681c6853f0f7445283111072) (ReplayFast.packedGroup 6 0x28d60b28a350d010a0e16f8acf050602d447a8da097272ffc42e88ab17262ffc42e88ab1d5a34c2765c65b0b76169c32e849f07c52ffe5ff8ed49d5326ac3c14bff97fe3b2c7544bff97fe3b560b28a351d113b4e56781ee9da300840694ecf923e158c52f8ba697ff3ab47658bfe9d9b15940e04ecb946a0592756c165146a3b2a745c0b9162632a651387549793301c41f4b4f814a271a2d5c0b916260e8c6aa87530f3e2d3c629452d893e12c42838c30838310b41e1416582ca070448b85ab038222ac42e852d17270c5448d452d8382217429688ab06263ab2296c1c102ca245c47e869f15962f221efc49f172507060e081651d1d07060e0816507be0b64052820b0a5a1a021efc3df038232a474d80a31d1532a634083df8382059405c8ca9014611a43aa850907be218275cc78b0c7d32a60b2847312022b2c75841c183823af40e081651952208a743cacb102907066be81c11d0e3abe0748eae9d0f07047438eb912f93b2e3a186809d731d0c75c4e879d0e1fa275cc1c108e639d442c41c19afa0702585c2d9150a1fea0e0c165161607026eec86108ee214c5658e9a961711bc5854d258626309e18d886496170c4c2aac86110b602e423483a9080711dc42941c188de05940e08b0b0c7e152c20185550a122b2c3ad4b0b921a11cc49d8900838311bc0e0455f9086063e0c78ba683831e040b281c110021fa43fd875712122b2c2af49098876141c313844e8abf1fcc2aa85011615071672f8860838305946ee8ab501723b2c23481c5004e01940a180cf00e603f42af846682cb059445581c111260bf442e82d90f1a0bfc52a883e838305944558d25184e217416c80a511fa11b428f81c11211349675c889305fa349275ccc271a4b35f442e4c278a3e0c4c3fe83111d7105966928e8902ca309a762c07b1d113a9617f883c9a4b3a9469280a5014605946138bfe9d6b14e467d4ea582ca3a94155807b1d5311bc488831510b53a960b282ab00f63494237885b0e863ad2692c1650d02309e05c846901721d540b382ce838302e42348ddb184e0b3c16683ab0382057c1af80651d260aa46924df582aa1dda03dc0b901a6034403d88f482cb0b642398165109e229c75280c10146276c7388df51d113a960b28473114e147c49d8e8988de22a20b2c47305b205947528e8910b2028c75787e89d1339d40518e889d4b11cc16c851f1d4a2164237885b127702e449d4ea582ca3aa405c8ea49d7b11bc40e4ea982ca11cc28f8e7512763a9617e846f112124ee23483ab08ce113c228847f076e139c08e80ce82cb0b640b2893b018227dc74d8df588ce05a46fa493b85b2059449d80b91d3524ee16c81651016150449d886513521dfc4b989af1d3611a41d18467098a2c0c5a1493b85b20594239885912763a6e237885a927711a40138467089e11fc258800b0a1630c20b2c47302ca206c49d80a308d524ee23981651036147c237881d017211a401383ab089e119c228839908fe002c2858c6a82cb11cc16c81650182147c49d8e9b0a3e24ec5ff4e9b86220c4c3f3876908ce07fc6fac55f05f124ee0518777031e0b16188883a82cb11cc16c816501720b1449d8bff88de3ada49dc9a90efe26bc16c893b15ae2ec45ff493b85ea0bcc070868112763a6c25a83990cc215dc1f141659bea05943ab4b03865a2c0a0b2cdf50a8226a4188877f08e60594745c46f1d69189e0ae87f882cb147c7528aad02ca0d7c23483a3004e0eac3a780651d26033c2dc807506261fe440185b1089e189c1144df58a8226a4188877f12e611bc6fa86811d7a20f26fac51f1d1637d41698ec508d12ffe07483151cfe071c5ff4df59bea3aa2765ce8b08d205940138ea986be0d740328e931d513b2648585050ee93b1e28183e296072c0c1694ec583420e8c29246b98c961ae23a7c5d10e9d3b0e0c381e704ce09d40324ec1862220fa0c4c1890eed372e6e582ac9d7f0b7c6e64a2d8dd6297c51646bb8a621aea74fc1371d3d199e3338522946b02e416f8a349c230aac05287770ff2295418b883a984f0b3c61382cc84830b2c1208e109d7b29143ba4ebb8c9a0a3c4cd4eb99d7220fa034c06907713ae60c7878c96f712dc70041c9894612dc5bd416582ca07221d2c801074a1fca75bc85b1d6b0c4c3fd4e9380423a4a759c5af18610596169816505e53abe1808e7110992c2e3f487f90fe62c2c3ff4ea79d4e20ac18b87e89d4f0c44752c3130fcd3a3625180fe9d0b1fdc09080fc83930b4c17982410391290e16c8ddb148539b616c8de48b570b642d54e5f8a1227da718c2df037e376c6f18acf0a02218c2a2885e8113022404f468b825a04bc3454e0f9b76224a38dc71b0d9937b61888de9907e36ee276878c9b3b1f8c44e88c91091366e4478d37976620ea68bc65d093e3aba5ffc0a3148a2d044708023004a1f843ba8e5f05a52ece2768776973b028c3bb4b0b871e286c6994ad794ce219418c882a8827104c4054a4994ea213417f882a93b327644fb497d9a4e303c432487d9a6e202a42bc055023600dc066423f8a5e141c11f44e1914a211a0e2c1c506ba0b4a0bcc1790c5a138448b8b0b1cda18c456b887c89c305e4736862d0c6221f405c8b0b17fe18b40bc820b02f218b44578631161629240bc862d0e860f7e1898800841711cc48041798c62)) (q (ReplayFast.packedGroup 6 0x282c1ce81651a2e245a4d6c3170ff905961ce88ab103e059443c87d1117a238c49e46f186661bc44d64a0b873a238c45e87d102ca21e440f88ab11fa24f448b85011736282c3404a6394ae1e32505c8ab0c7e1dfc4d7897106662c1434f493d866615044d4877f0f162d7c36b893c92ef25dc4d449098a862caa2fac971135e17d44ac439d873a392c4848a0b0fde22cc190884f014a1ef4227845107ee12fc1878481110a341c49f82f894170e747448e4b073a20440b2886b14c6213c052844f093e12c461f8ad9065a0cf444282af05e62af41018a0a95b30294228838d02ca21ac157816b157a22b44e3854b0c7e1dfc3c08971135e286c5828a39115d2af60528c2a94c7392c484839d140d291623b88a0940f276c3f7831d1ce220c432e81ff093e14b24dbc8190c7d25de4bb8bce921305941ce8e4b0e863a2445980a310221ef44358bad0efe242442789b7065a0cf44428abd055d26de4d7897312e2028c5a184c517f230ac4578a33138d24264598909067a221448f87c292130a34484491f948a276a43bc0a514ae1da2296c2f31af20be2265ce15188e2102235cae710010e76725846b073a132c74d846f12220c6441e8edf1a0d132e1ce8ebd0a5a0e742358e4b09963a6c052844f093e12c42378eab121914b643b839d88d6392c1ce852d104e202c18d87e5132e058c3ae452d873a392c23581650a5924264b889af057a2d445a1452d8a5a132c48480e90636219449480a5089e11444db83f7194a11fc23183a915c12426265833312120294227845107ee247c40284bf159a200423f877f063228cc3f38b19138d247e052844f08a20fdc26584a11df2281c31f854b07c6141c48f4a0789961dfc4d78971014a0ccc4e38b0512522e9c18c8e4d108525e64238303105d24263f4886515ae349c52289f68a5b220442580a5089e11441fb852c8a7b152c349452d8f6a0c6c18183190fd621a44168a6300150e76725846b073a202c052844f093e12c4635852d0a0e208a296c0a508a20e3429688210f061e0450d8a3902d6341a296c0a515b10dbe02b836e873b0594725846b0a7a132c484839d0a5a18fc70d854b07ea247c0528a410752113c05b8463093e139a296c78114360c5c29680a508a20e346fb8a07014a25e2503c8410a96338a296c8610a5a19721cec53d099611dc50380a5089e114424f839b073a141c46949098e861fa440080a5121114f642580a508a20e3429e887b0a9618fc3c08a1b19c514f6052853c88d711ac6ac83151e3b11bc4884d5988d63af4725846b10ee132c6ac831310021974283815c9ab31d0c725487782ca21da265c333099626a45af877e90ef11bc43b446b9c9611ac14e83151a4a356271bc54b0c7d35664028311053a211c6ac897c95c311dc46b453d88a20e6c71b446b9c961d0c235831302ca392c3a1853d15c2115c4e687ff0996152c40086e701262422570ce4b02ca1d0c29e845706262b8278dc8b306421fbc45bc7c3116e303a78ccd631a9619ba78bc6730ce2192c6b14f15886610dc0594f13980a20ea788cc09108935e609080e48de31bc46bc862515f93c3e5f387e69e0b219418c8f049e1b197469d865b09463c2e2cf8c9e8113069404446f18de21e7c37986ab035614fc3338c1c9a33147c68c4f09908a3c1e2768a009e0b20ac781c4ed13ed26b619985d1135a19ca780c59f18213bfe27687669dfb2e24188882c932b06ac2a0899497f306ac2a08d3d01562fe42924e4b9c9628b277dc4410c51392e7258a5c9a1f343c15d4eb18b6e1d74536c18d14d9392e72584731d621a02570c4cb15c13ac622b8efb0a0239e431f877f06663bf42628eb1146726bc4b88a329dfb18fc3bf89af12e22b1415e80ab14823ac277dc4cb12013be60508b19055e06443be831913dd28ce1d48ab1015628ca77bc12b04ba0dda77ac8a5181d252e29c8bcf0dde252c50d8b311de7111c28c44cb899626a2582c3a9160a28ce15e8a331589392e0b28e4a9de320b4777cab90ef53b8677088689cd3127c7344537835614da776ca5500153bae12e812f06ed33d667a88309dd328344814b7f8036007415c451b96fe20221f7c3ef0a353a360708e8c972701bc1dc4b5f92e625c40d585411c422d7c69e493d92e625c419981ab15fa388469e893d052e0a6408985db01661abc3598b930d053b7676e88349dcf169c4164ee5906233d415744018206198420080429dc70aec15e80af12d93b865c4882c9dbf06343ba4edd89da1d6a76dc841071e20d2614c38f185119a631486690a453b661c9802c9c4325c44d78e208997150419984ca9daf0ccc1988868985730ac1574ed5871e28e2265c78b0dae1dfc4d7897312e206ac57e8d3d127a149414c8ac50036102c2ed8389099602cc35786b317962e4e352825d001d2b66157893b83221d720b2cb9302ca24ec16c80a500f62b6249dc16510ce059449d891d15b22b2c23b88d89277059445a8b9312762b62682c0a31a0924ee49d8313100d24ee051893a972705945c989069d5b1a640164bff85fa22725c9c16508e6247251ac5d31139250616f8bff128128b623988a682cb2e4c0b282df145a00845ff8ae514692ffe01a80a5055a065c4e34a3582ca28b401a83ab16261a02516cb9302ca0b7c51a8941814a034c15680231281284650882df1459) (ReplayFast.packedGroup 6 0x154431f878b12ce097c1bb86d70efe26bc4798b8b09d619bc3388c770baa131460f880500d202840eb816b054e0b644408ca3195f11d446b4ca394663cfa60fc4c5025623cc3ef84eb087603a4775846d0d521cf426984f909fa11e41f984c093670cb4199888105b20b3405c8f3e836b06d418d83191dea200a36cc3031ca506d60da831906060c6c72941b585e206d418d8319060614042afc55f112d1b3e3b8884c8d273be44164069803201a20dac25f0c820bc45c5894516c226cc3bf878b0f021e1c4d786d7143625ec362831b063232fc349885f0fd216246278147036a328c36c4693860619045b0878112f632fc18c831b0f0e1b1450d878b0dae259c3bf89af04be25144d98b8b0d9e19c41bb84c502561b642c486928db325443018487183d1b3e12f86650d9e313c0da46cf9c520b64154816b195d06d619a833304be19042c489511a9e05c4301848916721b3c0da81d5003201b436c4ef586062c2c4224e539dea203a178c2f11ca6209c49688650de2220416c89b1150a211c18b88049ca70bc472988250fb623bc4618863127a21fc18d8c491005394e3208e531e0e2034795c53b066638645ad8c1c9e0f1bc429f83190c7e20b43bf89af18c60c6c77ccef910d1394e729880b05b20c644d888089ca717443208b8b0a7e097c18c863f0efe1e1c4d786c518c63074629831b0c020cb426284151ede213441587e91762051c71a84fb095a30c2585cf0711311f5624885950cad1a4e795889485e30bc434988271e9a24b2349c51f1ca61f5434988250fb623bc461893d10fd1a4e32085d116160dd433786930f3d2c2e2c485d10bfe283e34987728fab20843ea88bf11ce24f443d42f18a3e394c1788923125a219431f82d90efe25cc50781a108da2bfc48842f197160c6c58582f110c6200c16c80b9028e3dc605080d085e3147c72985d11ede217c73282f096170c6c2368b0a9edf0b647b642f18c7e16241784f6d86360c646248f0e96172c2c42d4f6b8aea14327b4c9710e9e337c15e4f678e5e1b240d94b2f965e214a34ec02d0d3a107a7b2c20f1ec717042bb852c9ea727cc7a945b58b6a38527a9ca7b1ea53d865b188349eaf2ee47af865d1eae196a7afc4ab1aad3d762dd8c2c9dcf29ec32e865b1a761fac24d8c2d062e3b9a7adc32d1dae0bd4179865d0cb634ec240857718593d6632d865d1a76167c24d83e2986b09540bb8c3515ed3d5e2d38f558936368a7a9c65b0cba34ec2d1849b1b460c5c70a4f519ea20c5c53d87e89ea320ac32d85bb0b4e19746e2c49b1861157e2af88009967055c6594a678fc20dcc5338dc50ead0a6e14d8682960b2c144884f4f853a299c3ab88a512f911f623e871e9acf056c0d94d4f870e144a3b8cf2510551b6619a83370d421b64198825f1ace358c627876f0ee21a9c50d8d4e936731d44d98c7c9e9b1bc44404f399e5a0aa22fbc53f1e710a0e452875683b306ec0ec86190c36167c2fb419f806a15942148a530506067a7a5c1470142035a7a4c0b708cd07de01a855d03ed3d1e2b2803503da07c411d8acf11d202dc06a4f45805e035a6a0c25b1a813d0e02381349e830c6c400493b92760aa279fc46d1221278e2b289e29e7b0e242904cbd997a0aa26bacd750f013cee3ae816105e53ce60bb858d0499345601a85651a2924ee0cb893a9e6f14e45ee4f35855a3cb67968dc78326371a796cf2d10112e2e332837302b903d607a8b8a9e6720ac55c89f6840303ec251805916c608041154f3181c231aa797cc5f05513cb60c6875c9b9325246e44f2b8ffe3bfc4204f099e12200a794c8411e4f14144f74f259e061fa2791c8a510093c862c6891487ff2fec1ff8ba1048a25fa6fdc4b71bf53c7e6f18acf03cd3c164168ef997121faa77ac51b0fc93b7e32686490c960cac3808b38846708cc2914ebd8b7630fa34ec69d0e593a2618d87fc9c83169c10182249c0736ec3fe4dff894639026fbcab90ed10fbe32584c70ce10fae1f583ee995f0cb41ba8cae90e7380c154415d82ba22d4439893106360c641818d9d100d32066fb88488ba7174c4244a0785ca37fa439c15d10e6219c6408a069c97152c70c4c81814a22d43a18807062e32026fbcab90ebd21ce0ae88731169272e4e58afc9bdb1d0c4834a0782ba2474239890693fb0b9448d831b13fa02843fe49fd93fa2aa20b2c187037207aa0aec15d02ca281c6b7cd6f10b9374618087fc9adf0b946e84a0782ba22ac5038d3185fa224a503c15d115634c40ae8ded1155247e02c8d8d123105760b28d6f1c3635bc0ae884f140e1f0c3ab891f181d281e0ae8d6f0e86281a0aecd6f02ca386c0ae8df71a4f219418d87e91e0a349a6fbc15d062a1d5c77a87c282bb05946b7815d1bee386e0528aa69bef1d0c3f483171056197424f84b11c0a30c20aecd6f06260c443a187e70cba38140ae4d6f88e6229c6b78165120a0c6c3fc83150632216441d8df585ca064c7404dc582aa002a6b7c16508e62fe423988a710b20c4c23988590ff239d42398859114e35bc1624d798a06327a6b7c64f1be9356628f8d6e9a2f14d42904ce3915e29044504c2b813a348a5fcc2e5175b285c3bb4b2b8c9e05544fb49d785ca275a56cc40b081219ca1cec2e51b8905961ce88ab02ca246c55ec319063620fc3fe83031c1d282e17f883e82cb))) (q (q (ReplayFast.packedGroup 6 0x145476a858b169506c631282a302e6116423a81b10e360e9a0edc4330c3d07660ed81d8942300d450845f784b217da6b6c5891b491bc631986f09ab718ec6ad416f8aba05ba65ac3731d5d187e30f8cb499b718cc7b44b5f95b23c622fac1790be918f631e8ee2946718dc51941d9837e076231ac63516bd28464a08a10849b14cc12649099bb63c7a31cc63912112fce31b8bf29697007c5a54b93880a2e4a65fc2d91d151d3e319874e90af049442b45f19bb617c264ec2d9055131f61728dd298db1d0c78646678c3a199a29bc63d0a6d312e0048ec298730ff46254af18c662bc22a1c5431ad930360198ecc94df0b745374c0b894627a25fac14d19b525660bc89588f9705e43e54be7814227da5efc37312f90a7e21d829e972f0b8c7404b3f8b62387a50cc3fb073d27b62e88601193a19ca0aac4f7036a08143278b8b0c7e1dfc3c587810f0e26bc4b3899f0dae286c362801913da0c4450c8b3703461f940aa875c966f193c59b84af02aa39da59bccab0ffe12ac24d85031b45068e0bd81a3164b0e1c28c4a19971606d410284f70c7e1e2c4b3877f135e1e0450d87870d8a1b5c00c89ed0622267c40488331e52068e12f837715b22e2c275817b1ad22cdc5638a19054630ac04b81a318ee192c28c8c6d071e3ab250cc625052631dc66c81a293db28644f68f2514b7312416c8be693db27b44154a1989d6083c4f687e9095e202c12d837715b22864428825b0c9e32fc6a08c770baa3c1a4f6cc4905b22e64154835f0ed2058469782f90a5a1c141ec83e113d913de27b8313062e296c0e688f9161314ec0e24a5b8aa223e440548e985be14c44998b3f1cc10bc616f8b8b08da0bc41af835d1bb60194474802f01aa02e475f885a9443154452d44f7840a13dc0e68313062e23e472f863f10c21dfc2e8874f135e19cc1d184c517e2253a49dc85f13d20654255849b1c8230c227bc1b517160c4c31f87870d8a24ec5568a211cca1ec4474846d10b602e427b84ab093630c42d3820317620be41af858100ca033c03e8073045113de27b86609517162c14544f78afa16ec2d3860309ee30c2510c2d914aa39b249dc3170626243641582d9138627ba47cc2d91e711dc6101852c89ef105426a84f6840b06d45c5832d06620ccc606820510d20e963f583a510960c4477843a59c6a051c2578eef0142198471581031c662fd2102c205074a0cc416f832d1c510e961028c0d065a06d41d2853b0a8a0b7c57c8b97006a3b3a1d2c32d066e2e2c31f877f12e60c447a782df16122f7c57c83a5156a1dc454588f88ee30cb42368c0a874b0b7c57c8bdf16123d3c3f388010ff632ac6aa8771074923e60a385c713d223840178039010e1dd42158ba70ece2c943ad488b88da37021bac46d0ff50cde5c582df161224ec57c87e910c2243425785d10a761e1c47c8e350d8a3504619885e840b303419881b51716081477a87ed0f161e043c384af18921b5c50d86c5109a0c44417833118922134407855104be27a444a8b3718fa0cc4624884d04be35a43db888b066a0ccc61c86cb066d0816606832d036a2e2c798863f0f161e043c386d714361b1400c820506223d2c5c5832d1e6218fc3c586d70f02286c3c386c5003208141888f4f14423d341ba8b3718fb01b477c4a2197160cb41888f4f0c7e1e1c362837518fa30e43658a209e9f12bc255849b0fce2ec46d14a2186220cb45108f4d995638d42658ab91cef27a43b344cb899637ec4204cab8ffe27a43f34a218c7e0dd43c08a1b0f161b5c19a83331ad20cde5558e77144108161ba8c7d065a0bcc3278b990f621fa440584af1c6a2ad4619885f066e019c032820513ed0cde1ba8337066a0ccc1988c390d4a1b2c37f8cab065530ce6198660995717dc2c6817102ee32aa798c5510a8a1f9441084af05ea37ec6238f309e97202455c875c9e0f21545c98ef99556180a606cc0d06660cc4434832d1dde0c5c4164ef5969218fa606c3131819243631f846d0a76243200cc019003a1e9c12f855103a93a1e40e8e871045253e236885a92770b7c57c81cd12760aa450b8f390ece05ac5d3858d129d30361988c0d109a0cc41968edf85b238a65878ca388da2242606c32d17320c5c7994b9985b20bcc5ef893f05511dc601a8aad05ea23a46d080e500ca1c142418b98836b1dc41b981b51e9e21920dac1b50ee224b46518e29110230342e8853b0c7e1dfc4b889af0e9e19bc3398625098a0af422f8f69122138a60da877105ca3a2c79f4d778ce61d3c312864b057a117c2694ca3865a0ccc4408b091e7d307e23a88d48ee30c543b845a98b5218fa605cb09107925e623684d2926f35dc60e45a98b5224da3b8c1b506360c643b88373060625f44bc8df50fd91dc618c831b0ee2299e1728a8512921f9a4d9c0351e9523e60e682df1e721dc235fc2df17be23e2178c46d05be2c2416581bf121906d60da82f105fa299c44d41a380d204d40d1896b0d7d148e2e885230ce618040d4810b17250bc618a81b5836a209c496886505e224a44d98c0b0aa218fc12f87870d8a1e0450d886511e623143ef8c1f0c46192c6518cbf997e162c2c68ede997f2f74301851307ce3b7a651c5510c7e1e1c362825f189e1e2c4b383770f021cc43bf89af171613ac07680ef1dd604b4224846d07221cbc39b8f16983f) (ReplayFast.packedGroup 6 0x21c408788690aa21dfc3c5864d135e259c36b8671067e0bf41bb810b109601a40508c8481db097c0008b8b09d617e410281b501da1544568877f0f161e1c4b889af021a259c3628b7f06ee03bc5c986030afa06120d8c4ed1ced068e3f48b2b1055061633084af0956126c6d1852d04121da2077c10718ee189415e40ed8bf206d40008155040a2e2c33283730fd61ecc0878147095e15441d2877f0f161e044d78967133e1b5c50d800510960c440d18db8800b02843308103055e03fc11080dd06de1002000c001000a0c0418b8cb5101e018c4174005830a00040aa85f9171613ac102825f0aa21bc4568877f0f1625c44d7810d12ce2dfc56c8eeb06ee0c0407680ef025a1a2c44b869b0d621b2c0028a9a830b00040aa830110d10006000870b135611b431f853b0a8a04bc1898c9a825f151429d85510bf211d421d812f0a02208448581f711a104be41189d71265043e0aa85f90b5104364d789710baa069c6874019935e25c4087810d158a0af2000c313062e00043cf89ab0c7e154419b400182aa17e4102801906ee04bc0004019971617e40da8317049e097c0c281b101d200620c2c28b05e224ec415401984be0cdc2368ad10f02286c3bf897104a62a2c0c2884b1016214475b8019158a19cc15d85c90ba2068423a88611b0a214a0c2c2f1101a204c00c86730ba235c200ccad9099e044c15e82b90c4a0a5c3378c1d0b9a3d9a000c31702aa2e2c27585f9040a0ddc07680ef025a000419b8ad108da06143c087870baa1cc43628018866f14ec19b8b08830b2b4423687810f0e1cc436280190ba2061464d833785e235c20c2cad10f02286c3bf897108da2b64545833705360bc45bf885103090cde50d8a8b15b220343d38813030b1a843548f170e7a0f42000c12d0bf208145c584eb0aa22b4423687810f0e1cc436280190baa000200ccad90ce619bc2ff86010c46192432583e90892134c1c389b8800307342a88ad10f161b5c00c87870d8a1dfc4b8846d025a17e41028ad901d205540da864f171613ac34580510d521a6c35886c70d961d8439e872d066e00141ce83cb158a0aec15e81a5016611d4000802d030a075a1e5c4d307960f4c23a859b18f50e7643d89e90956126c296877b041230b2002cad90d521cf4350855115a21e0450d877f12e211b4545839d07a22b1478b82bd000a02ca1e8c73109a60f4421a864b08920e4c5e58628873b1544568878114361cc45458ad90f161b5c4368d4b16be307421a847519663b642244337839a1544568878b0dae00643c08a1b0efe11b42fc820515b20554419882d127a210c19b8f1715162a7219bc83d098a28cc393428b9016202475888208363096c1298263171606c414d82f11612214456c84eb15a21dfc3c0897114362dfc354873d02ae2184280885f066e19cc78b85fb05150cde26284eb15a21dfc56c897116fe1aa439e815710c20cdc266885b14660d7623a8852866f2b64354873d12f10bc61728dc885370e7442541b195b217e40da825b04be094c131824f171613ac406880b0f4e20243548eb10e7a208422d85450efe35c40abc9710ba235dc60e41558bf2081422c815702aa1c2438589af135606c417e8ef483632b3477a846d1892193463184750ce2131427b415582ae06c417e829d02aa328c16f80b9144e27620d8c15702aa0b7c22c8b8b09d617e410281b50e3621343f4864d095e2c2431f877f0f0226bc50d833f0ce219bc72b85cd037e06c413185fb15fe140442f88510f5e216c145898a83630ddc32687af0c7e1dfc3c389af0d8a0cfc63b8b931df1055e0aa84590bf206d45c581570e1626ac568853b06ba0c441784157971617e40da820508b2055416f81cd06e6055c188835d066e098c12981b10536171c6f2429b85be0a6a0d8c63f0efe26bc15985d10e9e19cc1d181b1098a2fc459b888a866f2e2c2fc81b508b20554102815706220d7419b837686bb14ec2a28b37162d0cde16f84eb0c7e1dfc3c38973135e1b14037846b1b060b7c42181bf14460b3a037cad90ba2307430085ff1e7a19cc324864b07d201bc085868e8537210c0df82cf0172222a0abcb8b0bf206d4102845902aa0b7c0e6833706be0d740ab825b06ee0a6c3d88065005e0f94298853b10c206fc71881ee87cb05542fc81b51716081422c829b025607340ab82df0c7e1dfc3c389af0d8a0f9443081bf059e02e44a743e58fd212bc12d89ec85370b7c624817d942e1da20abc8f910561fa43d884ed11c212bc5f38b4082ab17e4102815502ae1c2438589af13563bd42368ad10c9a318c23a85510ce2208c40a8b951039055e0aa8459171617e410281b506e6055c14e8e7114ea0bf443e84af0f6e3bd42a8877f0f161e044d7899f0dae286c0d18c3c82af055422c85f9040a187c1bb871b10fa213452482ff0aa217e40da8b8b08b21fa42578155109a1934428861f0566193c27582050c7e1dfc3c587810f0e25cc4d786d70d8a2b6400c8523067e19bc63b85cd172601a430181d702ae32cc364872502fa217c2cd8c4718160f94618417d82fa0a6a38dcc4914b62ee230fc5f904be399462487e482ab17e4510815489ef216c430885301722ac222cc5f909ee03a41808bb9196a0b645f741b195a21e0450d878b133e1dfc4d789730ba230743a78daf0ce6192432581b10542)) (q (ReplayFast.packedGroup 6 0xb163c08a1b0a960b1421f87e9095e29dc331885310560e3c0bb87470a2d10fe624865b1a7619742cf8f54858b0c5c32e84ab0936196c506859f1c2908fe7808616837300040dc886303b30bf418983111e1222620dcc00105b2312440183171e2106ce31f85350a961524236823f1d0e14c416f82c51bb610a401a81b303720764769423f8a6210fc4998e61121e23a40df83a9047d10362b28618825f04bc206445985fa0c5444d42c585be152446680b9144e1d6a097c2c5025e10d6188831509c22012097c12f1a4d0cc6187884c858b0c4c0978c2685071004275832d06620ccc1418435111e21d45cc885908b233e43fc82c5156a2ab455c89df173a2d0222cc435065a0ccc43a8331111e2e641898858886b0a0c21a83331eb510d6315800105060cc41968401086a116444a8899109a1e543f684af0cc629dc417888902fe15241c789b688b30cb41988283086a0004196840108b2117c1888f4f1e12365432f85b1182238d43f3445f90c61fa42578d491c6a3654759445980020cb42008313062e0bcc431882b04063d7c6e28663105510d65cc8ede881b04bc5ef44018c562e2a141c3730506100418c831b1ede0ccc206428397be2b5c6938315050510367828ed688030ccc440812f85b204ba1f2c2d9161d0f4e734865c87a3058c5d343cb896a342a1d2c50b00150e7618d87e686df14cc49b43418aee0be219bc8cb0002235215cc5a3193d0a6e69d865b0cba167c24f8c3080c317440304297862a2172145c07f0861098e697878c84a713b470b8b18840b06846d7409f8aca294a045c09f011618a20fbc565159e29c20dcc13f1b4106ce01a89e305be292c7a383ac836316c46a44195881a249a0c5c0c108d106165d987f882fb2d8c3304169860622520aac0a115cd04d62b28a10825f04bc7b68134825f0c6c18b812f108d04d65428804803f007c00e8524825f317464e410f81722442076c8870c9a321a058c387140622fa037c57b02d21432025c2d7142e2d92023c193055d0006315800080073a4c1df4001800203b403780030e1626ac566863f021e116c29d8a59150e326c17e8be4800701bc0768001025e05f4543800316120bf45a440038bf206d40768205171613ac000806f025e05f454384af15a21dfc3c389af0d8a2b6452489e90006011c0258253067e35442ea8135110e225433785ff0d7a313c1454003971617e4102806f02aa06d4275800101da2b443bf818b051a25c44ac8195025e05f45438a49095e27a45d181a1135e2b645bf878114360bf444b8895030a098c0018113016219cc44885c90bf636146bd4185971617e4102806f02aa06d4275800101da2b443bf8971135e2dfc09784af0309068e07783b8832b26bc2e88c250e9e19cc22f84c519b622420c5c5f9040a01bc0da80ed171613ac000812f02aa05f45438ad10efe26bc56c897116fe12bc4268a830dda0cfc1a0818b000505560be815500de21a417e829a82fb0004076806f025e05f4404887d014231a20c5c263030b06141bb417d841e0bfc524880f01420b9469582a6825f0dcc3f2810b82ae0882037c0ed000217e40da8b8b021601bc38589ab159a11b431f845b028e12bc23a812f0a6214ec64d8311031501be3328b8b0bf206d40aa80ed00de051c257817d0a6214ec2a2854f032a062e28d81b11086210441a84cb1bf600d46ff818b13dd0656257814706e6083c1888005150e218442f8853186637ec01a8e8d1bfe2f9c0c5c18b0372010c03b81ea82fb17e40da806f171612bc0858665040a055400080ed09d60dcc568877f0f0225c44d78a1b16fe2b640be819504c6094c0d189591746068428d81b309da27a43b38003022602c433987750b9217442fd8513174e0e3c6c2875a83670684568877f12e225643c08a1b135e06cc08980b10ce620f42e485d10bf6210c6c285011db6144c6de41b395a21dfc4b88959135e2b645bf80028347068c5438004832b17e41028b8b09d60004085806f15a21dfc4d787870d8a25c41bb80ef032a011c2ea81350bfe180436083e90e5611d420f41958bf208145c584eb000206d4568877f135e042c4b88b7f095e061655581f682fb2b443bf897116fe1e1c36289af04b60ddc55581f70baa17fa002c4af028e202c05080051e760aba037c00115c6042c5c585f9036a081400080ed159a1dfc4b887e502fa0bc43f48ba312b21f9c275806f049e098c129818519561ffc255849b032a39046d1418583422b343c08a1b0efe26bc3f287a30fea000c08980b10ce61fec2e485d10bf620042898d85071e1fca001c9af000501be0858b8b0bf206d41028001159a1dfc4b887870d8a26bc4b987f10fea13ac1bb80ef00de200428087ff189e0a5c2758acd0f0e1b143bf8973135e01bc40087a303ee15f40c2417d86221fa40abc2e502f9000e02886a90d4a1b3439e86b302ae06cc001846d01650a5e02385d5026a19bc2ff86bd0517192c65641f795a21dfc3c389710d8a03bc5c986028217055400080ed0fd6203477e829a81db00045c584eb0bf208140da837304be03b408586f10aa22b443bf878b0f0e25c44d7810d12ce1b5c3628b7f15b20ddc0778b9300d2180c0eb857d02d607dc3a382219ce21fa20fbc6211002061633084ab0936141c6d1410b81da097c0008155171613ac2fc82050fd6) (q (ReplayFast.packedGroup 6 0x23fa311cd5d08a106060c08d988c3f0c4c40383110bf7212417e8a348be72ee47af8f570cba196c180849b0b4e384a2eecea90e7d176618b83110fd117564b889608b9f2664032424586c60bcc122867e8b53325c608859f1089166e50d8c12813f349404f4577851a0a3c434452387c6167c48c451b8aea0f8a19bc82b0fd2191c19b450d8a7e2eea27bc3610595139650b8a0089c301dc74244d3824a119a268c1b10cf1117e22f865c899f1dcc6a044cd865e2202265cd3b0cb615cc1f1446b8af209142f944699a7638b432d445f954234ec5fe84ba88b32014256891a8803348442343c98246120c27243379e0621320d9c8df03650cae29c8eb502ee382c3a642c585ea0a0e33d823f89062722106cab90f1906e66fb87e6836722ec3e689ba836315e468f419f8a8e1f1a0aac5890a8a144a09acc750c8223ca097ce150a1627ba096cf2d055d027e56b8f2317bd01a623a88c680a311b423a88cc800f11b446f400586e6001400387f900a2206c5fc8859062234dc73a4051800a001c3fc837300a220ec0348859176639d2034c00500a220ec00387f901423302028c00511fe18ac2a5863f0f161b5c4b3877f135e25c400387f905061004275831100a221646248874800f0014003881b06260c5c1788858800f03a400288ff0f92236c141840109d618ac2a583130c7e21643bf878b0f021e1c4b38a1b0d8a0c5c775883b06362414774825f06ee0c04096888f1c220b6443a810d0d521cb4034857d000e180c20f83e70a2501a6330849b0f8a14b2003c8b90f9215f42dd85a70bfe180c64f841708f2358a002c005000224842008f59000a001c3ff89230632210418180639dfe2252003c005062e210400089210636283449140058802018c53d840100c601a43328001025e0a0c0038005026a027c3f38f5f08ea05541d08d14826b001404f8803108a2a1c43182fd1615027e04f8824800b0dcc18882ff000a3d44095c2e5142e2a1c3b440058fca0014407409f901206c43f2406980c60a0c097800700021004189831700d204ac178882b08ea214c214809e825728344044069904a0bc44314063850604bc003840100c601a441388050256211c6fa88a517bd04ae402820f150e2b5a034c31506060c6431581b508ea10fc7298d27006a159417289b314a21f9a031c31b104e0c5c42380631a39001e3158001080213ac2a5863f0efe1e2c3c08971135e259c4cf86d714362b6409a864f000e3b9c5bf8051025601a433786730c4a1924325864d057a0aec66c81a5033e0cac0bd8b310a32025c4ae419f82261bf437c896b0e1e02bc26940698c561004000854b0c7e1dfc09a800709d625c44d7878b12ce1b5c7738051025625cc56c8b7f0372193c3c08a1b00d21894324864b0c9a0aec0d3871f0bba0e443b185190df605ec195412b91861fc40d8883280d318ac2a5863f0efe26bc33884c50b92100427589710f16259c36b8007026a3b9c028897315b22dfc0dc800108ea04aa028cad90a9618ac0bb825503a20ddc0eb81a701de01a2003c401026a193c315854b0c7e1dfc4d78ad90f02286c3c5896712e625c400084eb062e3bac0cf8b7f0372001c33786730c4a192432582bd0576336408981a70d4a014439c876109a618f41e485991a9d001e0d9862b0a9618fc3bf897116fe1e2c4b38eeb135e2b643c08a1b0002189432482bd057633640d381a50bba1db43b586a9025a02b41bb8007039e2c920d9c5c90c56152c31f877f08ea1e2c4b38317135e000433884c5025704ac23681b28257318421484fd09ea04ac24d8377049e08fa0d9c927066e28cc487419f800221fc506882c826b18ac2a5863f0efe26bc56c897312e206d40cf81b316fe06e41628805028e11d446b81350ce61314551849d095a068e1068ca4826b18ac0da82c508ea235c21a854b0c7e1dfc4b989af15b225c45bf81b909d61e2c4b386d70002068c09a8671158a192432682bb0656069c37f87350bb904d6494877f098a04d20d1cb7f15b2152c315817704aa08c40eb8377158e068a21ac43508b10b16315854b0c7e1dfc4b989af15b225c45bf81b906322d0c18184c508ea10fc16288c1146611b445d42c58c56152c31f877f12e226bc4b98ad916fe06e418c830308ea10fc5a184c50abe28cc16287fb028e141c5ae8aa2858b13ac315854b0c7e1dfc4b889af0f16259c4b98ad916fe06e418c830308ea10fc5a184c50c8219bc3c0897b0faa286c21984d1058a16142ec865719b218a42438bcb15463bdc350443f8fe63b7444442c58efe26bc56c878b12ce000426684d10d12173c38f86c11e860dda0dcc62b127a0e2460d41b3833e22043f58319105a0c0c5c48868833f18ac2a5863f0efe26bc56c8971063623143ef8881127a24a423a88d708da2c1209aca331e7d04be200812f026a0004490819f0ffe3124257885f0cc60c44420419f86260c5c42f884105b229543b34135825e18ac00084010cca06cc3c08a1b037204d40cf831308ea0c440aa842914ee1f9404f87e6833f0dcc18883131832055453b8e710fce16c47af865f09361dc46d141558fe606c441a41358f02286c162819f026a1fa42578a7710a61524632413598921f9465f8155075a11d409a87f282ab31243f281551485067e162843f10161ec416f8475033e214a21fc31711f1) (ReplayFast.packedGroup 6 0x2a025c51f009501be28f806e8417222c10547c19d56082a079c0f3041511ae28f846a8f7b221c10547b58a3e30ba3d8cad304151ea628f8f6a82cb0594105477995ca082a168c2d104151cae57c820a8de32db410546c99b1e082a0b7c16f0415180628f8e548bd72ac410545e78a3e395a2f2cacb041517866c2820a8ad72b7410545698a3e34e22b3cae90415157e56d820a8abb33c4105455b9782082a2acca41041506f60de820a8387070c10543a98752082a2abc5e7041514be2f5820a8a57178410545298a56082a284c509041506fe0df820a8a0f156c10545018aba082a232c51f0ad50f062ac820a8397147c0e543ad8a5e082a1d5c51f12650e962f2820a86db14a410542d38a0e082a0c7c51f075905d628f85688153147c2b3405d8a3e0eaa02dc5570415014e1fc83fd0895009e1a88678804b0d441418a1480471bfc19240218a8a1802004c0270012008c364836d0fc200240108023004a014c05280cf028e1da437882e30636276a029c36d0f621f34012843b06da1f840108009004605440678b9d06421da2012c36d0fc20094318805d00b6014c01380210012008c3bb846d08e611d416987cf0fa61f0431f84650efe1e2c26284db135e267c3f18b43126e0ccc5aa87bd17ee054417182e7019e1ec43d48093015228ec1d28b3102ea1de43eb89ef0fba140437d818e86db009c010800900460db43bb846d08e61f3c3e9846509b61f8c2af87bd13a6054417180cf14f602a21b6c02700460db43e0847115250db63da8d910fae0f041b6854b0f510f061e087b5094e1e0450d8661094e1caa3dac0270012008c364c78d08de2a4a1e0c0250c62017402d8053004e008400480230c7e14c416989df0f6a1e3423784770f9e1f0452083c107361b223dac05300ba016c01286310c7e0b4c69489de86db14c4013802107820e6c4f187d70a8a1f72169c531004e0084011846d08e611d43e787d30f820f0c5208429041614ec3ee402586da200417587b500ba016c012802310861994169484380121d7c3da8027127a1f4c48b877708da210c3e74917922e24f469487d2927b1ed40138b1308de1f3a48bc9170f7a0db63da82dd1bb50b4e1b682d2922f1f8418188009087136c5f848018f6a017402d805316aa200442187e090c314d410885149087008c0128e630fc60024169834b13b618ac010815d1a1a157c3d883130ed2051c53f480180460094169834b0c9e34343e6455f9ea600121d2c0f70952277a105c3a510c2157c32e820b122e0e9443084af10020c74421490b85ce20cc1bf827f11b9077616e81dc914b1e0450d87b89087210c105890b122d225e16e837b049e2a5c05a80cd15de0b22285ca61155a3a8a105c3a510c2157c452850b0962082a285c8a5074a218428580e9063a0c1c4218897127a0f8c24f820a927b080c1f0852c8a17229440084a30a1524ee1a88b870cb524a63c08a1b0f8d24060a282e7178522de1c2837f04f22372452c8a5112e0e944308309116d22961d28861114a210c32e831f125122be1a582f2914b063c40083a510c2197445242418fb2052457588dd04811f661bf87d90709173e46e85ce8fb30a1446e477185ce20ca2f9c99d17ad12162d985a109090f46575872703fa03c411443a5874a1f6449483d1115e17cc480849f096212d41f18801062e1dc442149019aa617ce49d85f3120124ee3ec892907a222bc49d8801062e210c485c65d1a76242a49dc7d914f624a2469cb1d08b522fe32e8d3b0cb6127c28d47d987a222bc3ec80a11e811f661e888af063222fc15745f388e6245a1d2c3d1115e225c1818929074a245c53d85f2874b0f444578897060624a43ec847708e6234c48080a51a8e0e9422843d185c60f421a1c59117b504361a1810c926f19344de49278b1a2edc3c08a1b1899242e32d849b1d2d160615582a9069e16041a08b9e8b37166c3c048e9892a39ca120c27106f9012e179804b048123461c2837f06aa2dd2460c2d513850f461e882a8917f210c0c68ba69177069467581f48a170f8c2858ba68abf24a418f83210612157a45bc65d1251229619089288ecb1c9c08047358e6a28b20f0c1e10ec9222e2ac85e10c2518e60d5863891130b6403d4735916e213c05381cd08ee222445088ad089e1144250838d1cb2141c457862d0e6a1b34504488988ee34144504887806a15740f643a5874a3962241c483163d0fee1fd83a090fb05e475d4833870a0df40a688dc904705341c242bb857e0aec08880b2902b3c6c42747f581ca0bda3e6c7bd0f620c543f047b78f6e2dc472347b790ca0c3c3f447a783421f2a3b6c1790c5e216a3b1c02b04c207523b0c64d199d1d6e0ba81d08e8f169c75e473f962a2bd239ecc410fdd1ce609182f48a9b2cc4374874b0d2a15340bd8c3b15ea0ec428c47359c9a276a321c6430b0a195a394c7110e5111ae179846b0cf11cb621686188e5715f455f472795d607f450e471f8a8a394238dc58d14f91c3e0bc8a048e170f641f085c0881f1d2420747098b1a093237dc97315911be60db8c4a81a7382406946f180463b42366c8ad106205dc40846cb865e334a364cba70a6a1d9a360c0a71af90cee19d811312b11af60a78ea302b91ace16a82ca8d4b05ec0eb46a18a76328234dc65b0cba127c64b468f99ae32e432d468b8b12)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc48c85b7123a173c32d895f1a7615f448a8523088224e434085c91d4117ce063885d07da22ac1718bc907da22ac131891b018e217417185cf0bf216dc107865b1a7617045428dce84c7031c42e82e304c5173e32e891a8b6f22fc48d45438f1a150c3bf456791821e322a1c6fb0a110fb62b388930a86031c42e83ed107e298c063885d014e37422b3c54312360fb441f878d1a7e26f22a1c0c710ba0fb441f8a6307da20fc063885d01421ff43c68a5501820c0444981ff05f208fc233868087db0fb4665450382c6002a1f6c3ed10f2140c4d6453793521de2281c0c7189221721f6c3ed135911066e784bb0b8211fc1fdc3a50ced0fb648d83d3103e05dc12a89a3166a246c1698e9c87a7031c6b7416d8a6a1de2063c16d107e031c220891a86d705fc2a28b108677140c68f416d818e246c2a6816d07a50816395820505950bbe50d8abe82db22ac50682ef103e09cc0b685a7134e1ff4183889285df246432d855102f215f42db891502f6166c31f42d19c1e1ff20b6ce41030e1e32063c0c70a9a22aa089c7d705e9031e063881f05ce05b448c811312f20cec43c82d106aa02d41648a4f123a1cfc177433b822625e409e890b112609b413f816d06e60cec2f9868082270b9c089433b92322474392860083831adc1be8353131505b61738281022736243fe83071066224a063c91b02262464063868102da250c4c585f3050a0dac43c833b11fa143c34f8567158210b401883fb077e0e8c0e0436b85ba0daa0e0cc1b18761d442238e7c818f0cec0e6837311fa1f44471891d12be24545cd869f075e11b4340868715861adc43c85370b9e0e04196894b05a61574063889307da0c142a1883f0126198c3cc8be2818f0f042ac87d7018e07022e7c27b050a09c441f83050b9e224a29bc373158609041c2889304f614da35bc2dd06fe0e1414288e087db1b944b883af0dda0fb405585588d0f0cec0e6895f17361a0447e87fd0136150c374874b1bd62452325cb8d0975150e51d82a310f20a3c5378892867705ec0b6c95f1229044e19d891b022624742a888fd02da05e475c416d86e6267c36b816d11260a3c18282a3107e024c04d85430ffa111448a8ac30f3221e432583e3094603fc5a080df1115192e325884300723a12325c3810de2093c57b416d86e6111443c8a3b0126026c3fe8ac30f323a3449d83e2822723f40b688930eb6027404d80970ffa1a045378879022637a20b6cbb70f16267c47e828f060a05b4151883f10f2026c16e87fd082f258c499433b82f6332a0b6cbb70f16267c182877f135e05e419f864d0dee25c43e888bd134a2a0c3b0833d126e06942e6833b02da2cc45ab416d851e027404d80970d6e1a1c1764113976e1e1c362878b0dae1dfc4d789710aa205e43e888bd11c6096410a81d702da06ac34186990f7225b4646802d12b2044c33886490c96256c2c984170c051ee612c806d0c0633bc790475b976e1e2c36b899f0aa228ec43c82dd0696142c41f8c59042b09643ad4211842a08442ff473f82f21dfc4b985d10a76264a392c5d102f21d84369cb5b13c1180630088ab02f218fc3bf878112e2286c67789150da606840df81bd10f2262c3e5832d160e1ee441f46d38c0222ac17388fd0da621e439287bd0d3d1c960bc863f0f16267c3bf897111560b9c0b58a3b0126026c3fe8ac317a61bb44ac8893065a0dec17a80dd12f11b4e17382cf01721a02300c54516ad166616f81bf0f7915b605a80648a9b3b0418987fd1b7634c22a1c30513e620fa29bc305107d11063a1831d0ff90d0e20a834285d30ba4500411986fe08ec08c808100c90ba618489bb113101ae4128601053a143c17488ef0fb601ac51d854d07db1b9437489710d2a1d2c66c898e80d72094300829d0a1e0ba447787db012e01ac0d5828d02f2150c1c7873f0a3200ac3a2874d12e225cc36b8bcf0a6e2bdc088822f14560aea035c09d104a06ac300828d053a143c174817911de1f6c36986950e961aac57b8e67131e30dc28c84411ab6084c03586ef0ada0fb4314802d0ca21a6439285988da702744128601053a143c17488ef0fb61bcc4c786d314363bca4c7c1ab051a05e415f8bcf02222bdc733822f00d6263a4e2c8b7106604f448b49c384e62d1a4dec1ff09da14b24ddc321063e200c27688448b7f083c2df49b9998e24824dbcab9001500260048cdc91a30024468490b8012242a44bc009112d142e004850a916f002445b4241801209023ecc0090fb1173e00485ce8ee300243b845f3801217ca1e8c00907a11d9600487648d7b002435e472780121c9a4d9c0091d3d20ce00488328f7f00243df41f7801207da464c009119126760048eec933300244e2477980121de2168c00905a1262e0048ea28d2f002434b497980122dd24b7c009169925a60048b2c92c70024580496180122baa2b3c0090acd25760048ade8abf00242af493f80122b3a49ec009156d24ce0048aa4922f002454b48ed801229ca472c00914c100f6004803c91c3002452645b9801216e246ec009145d222e0048968910f0024514484380122672400c00912c509ae004826a8d0b002434247e3801223b23f0c00911c91f7600488e08faf002446e47d3801225ba032c00900c91f3e004893e8d171a2c48147cd90d61fac116887e8a3f09642ff400b8012) (ReplayFast.packedGroup 6 0x14ec2a783a9118d049623385dd11e60f3c1e683c7009e0134024867b0cee04941258065010612a418d8ce4810713e404184f48bbb17743c688ee8bbb1de42ee87610bf21af447b84db0cf619dc12587b50cb51af63bc853b0d7a228c31685dd07ba2154204840b080a000446d84a700161c9c12f8817142e0b5c43883331556340a393c40b080e10146a146bd8ef20f7442a87650f1a18cc47787270d7a18fa3dbc4ab0cbd1e362ee86fb9b1a1bea3b2c5dd0ec223dc32d84db175e1bea360c0b9144e1d622eec77907ba21541e783cd078e013c026804908121014360847708e6231c46d8743014a339422784510266121c1cd84ef0bba239a360c77907ba215436088a28ec711bc46f47278ef214ec39388ee8ec3237c23787608e4f1de41e783cd078e013c02680490e4d1d863b088de8e4f14d439347618ef20f7442a846d0e56236a3adc4290c351d2e26d81b28d7b268c35e473f99de0012395c0a50e53129c227472792be32da37dc65d0de334ec24d83e28dd3136c33b46e5894e1972360c47316ce236a35ec3cf079a0f1c027804d00921e1c3628cbb0aa2151440b8b1b196d1a7e03287e30aae1862343c15109fd00261b9800882130dcc3df40ef821203ba086c6370219006631b801881870b9c06142c586a20b120e0c2dd0381154e2a987628d03046c6b543c985ce0f22325c6370ec1180631b89368b370b6c468456780ae1af227ec2eb0f6d06d631581b489d7129c67c44bf89d612fa25dc4eb097512e627584b889cf13ac27340c789fa031a27dc4fb018d13e627c80c689eb13d406344ff89fe031a0a7c14f018d054e0a980c6827704ec063413f827e031a0a0c141018d135626a80c6893b1274063449b8936031a24cc499018d05460a880c6884b1094063442f885e031a215c42b018d10a621480c689e713cc06344f189e2031a26ec4dd018d137e26f80c689b3136406344d789ae031a26dc4db018d108e21180c6894b129406344ad895a031a255c4ab018d108621080c6895312a40634147828e031a257c4af018d129e25380c68297052c063402184be00822aec2810ee115361ee85438a121d62290c8f7135e04d21f6c589137d0f760bc87d311ce0ec629a82d105f725cc5d442d1880e102c29042979b7e240a133ca570015031e06383dc841b18b40ae8a08818f3314063415d95ea0ec460d40c7841a057406389c682bb083417d83ec818f031c0ae826711560a5c063820d014e3a22133c15d122a0834133887905a20fb6052885c85a30b4440f80930a720f460bd86e684cf159c17d885c82bb099c48c815d018e150c1f6827b18fe217419083090ffa224c1e8834b13110fb606388ab062a217406383ed0419150e48a820d10f2150c42e89b50c5a320c504454385a2207c1d788e30fa215344558543123a0574133891904f6031c4a1898b178a2f522a1c17b0c5a14e45688a090dce1dfc3c5801512e21b5c4c7426782ba0bec42e8a63018e099c44982fb10ba0834053830f0ff9148e2cd8b6084cf099c45582fb10ba0b4440f815d0f1a06340ff8c89147e21e448e8543176d0bee0ae80c70612224c1908e0284cf2af4063420d82ba0bec4498e03041a22ac18d80c6841b0bec4498267123a05741a8820c84cf057417d88931c06148c0638267123223f400088ab06420b8c42e452391fa099c48c82fb1126057400089c511550bee0638681018e057417d88ab061e1ff41718cf71d010bee18180c684cf0bec3fe855d10ba148c17182668a47031c45585230606224a2aec2fb0aba1ff2242c54103562fca17dc0c702ba121442e831b11560bec13a891c85f70574063831b115609ec242885d061e224c47e849505a2207c320860105f626a2300c15d018e0c6c455827b090a2174187889311fa125432082d119de2e6c56882fb8f0225ec32b857d14da1e3213ac27b05c60bea133cc0702b906ee13a826700c9030e4c581bb01862892168c2d10ffa031c300830f1125180616887fd02ba18044558273018e1e344e1818703fe28c403a832110ba0b841c244858642031a168c15d01d2192c16843d182ba0f4424287268d030c2442e464b82ba1804455864b10ba0b84603464b8612031a235c36108d51806300854d10b91806063864f13f917ce0178e948b9f15946d4455d818e2f54291cdbb02b90b164a1855d0589107e1f383950e52107a1e4c14d1e890bee4b4837d03630534421415d82ba148c42e883f018e193c18683231552224c3fe88ab172e1f3c51f415d818e20fc2e7852310ba06c443c863102ba0a1e1718a8483630a1c0d8891d0c5605720d8c52310ba0b640d882cf01721bd434041b18362224c1438a0b115506c6291885d05b229ac1b083e5016a06c417d83c90cf506c668f81b107c23a42143c83f018e0a1c2e7c3230ff916de0a6855e850f148c143885c8abb25844004523818e0c7c41f44c391da245c10b80dd0ec9110605a8da687db1b0474442638aea196a063c91b0be6173c48f83ed1156246c2f98919018e2174506883f04c621e416a893d038307041e9c13d0fc5098e22082630b9e17cc48c85b711fa1a7c1d784c308ae1574467426387a6207c1f688ab04c62454063885d05c6246c4d185228abb15741e08b910c95148e0bb8f3703562cd43a2824f12e220cc54188928883083c1e9881f1236)) (q (ReplayFast.packedGroup 6 0x1a2c40d8303090a229c13a890684a701dc4478303114e086c2a18077111e0b8c3648bcc843701dc44785af120a334410d890304f6389c0a285af120a01dc360888e843701dc44785af120a191c129878112f60c3c3fc8657090e086c0a28e2684372e5c10d861484a716f42d7890500ee223c70c887504a61b0230ac0a1161917be08d869e8b7b151435045af8cb614a603b888f0a52241434787f90602229c1718c048a5314a44538077111e0c3c3fc82e3172e051410e83848a5301dc181888e8a470f641f085bc882f0c3c03b888f0ff23344129c2d5082d01e61d48b9080ef01dc03c88a6830b0cb41a787d70cde10bc2e4834080f30b8c4e2407780ee241c0c2890513e60012026ccdf009901de03c867b00ee094c1a88185114d094e506890480ef01e433d888706a2229c03b803380661fe203bc90300f219ec1b0887506a2229c12988ff0c620cb41078523120a01dc32e849b02661c3412f82f11035094e03c867b13e6094c48287f90a470d4429444b78c562d0a03cc0790f8a0be21a0c26b0c2d07960a0815300c903d62c48d6d0f2e195c30e852280f32ecc11f4077920a196c69d85a7193d01d62d78f0a806734dc02b803313660284070829d06322414157816b0bde327c03c8c4700ee23fa019c075006501e61f083db1af223fc42c80f5055e05ac03b4033806620ec18c8311120a216403c80fd096e03d4080407980ae26ca03bc90518da1c8203ac03310760bfc447807700ea1f8203bc03310760bfc447831110b20be437583db07c208241a085791c2e0aac1578d7902d623fc4c6819b00ee01e40f286150e430b4c38d89028dd700cc41d82ff111e0be41218db0896f37fc08084b7193d00ce5d98373111e39d41818859120a330470b818d00651b862cb8a7c8da710a41e146c9828a1b0618787f88d6f052c1c046a98936197234fc24300c91a262b2875a8c7b136c33d45dd8cb624122adc8a71cfe0c44189854f90761a3c3fc454d916e0df40a987d68a8733bc34545298636229a293c6410a4b1b4c60e45218a0a1dda0c2c31b030911061c18bd10fc5015602a844089b302e416e815101aa00c44708b0e892f029417180d0881718bc489817910ce261c16c8aae81e710a41e083a9080e03cc27f8b8d0741101e0a981410d3d10164838e7915a10f761d48463078210121eac4a9089d0f3e0c8800a879b029452b43c78b4e3d7207ac0f51c2d001e003898e877b001c63343b9800e256a1dbc0070c790ec600383b883b7001c0ed43ad800e1b8217dc0071a990b460038bd8856b001c646428b800e125a137c00707a90806003868883e3001c39741df800e2ce20e0c0070d5106ce0038720823b001c4c040c5884613fa034c15311c1013e0e086b6809b0ad4292404988560efa019c2010cb9001e01988db000e00cc46d80690a8618b41e783cd078e013c02680490816101c062887103be32dc0d985410356149c08e41df8a8618b41d841b38a860f7442a881705ca00d406281970ac61bac0f8823b1ab104961c180b712f103160628125102d04d62158153018d04962a183dd10aa0b5c36040c5818a150c1ee8c9d10a904764d48542818b150c1ee88550c5a1774479852111ce04743a88a1b1d6a20dc0c68758817b031405e82ac81e70ea41de403380660f3c1e683c7009e013402480f30c5a18bc31881b310e211dc2f288c681e700cc0798477118d03ce019876301e615344f5885481e7049442a83dd01e504963e988e7014a386c22788170a96049417d811c824b0ea41698b911cb1047629a82d08067338447385dd11e604d4298828b0a96152429a88ef102e231c21480330a561864140827711460c6441b403383be10a4092811d0c3224fc13784d9006639641e2411d8a52077a019c12500660edc0328753023a0f8c25284fe83bf10a40928c0d077a0f0c1cc81df0aae14ac03284d907c5077e30c81df0759101621484d507520b4c72d4135824a1c9c20284db026a23da202c8df080a11c44634405880a23bc092872719c2239c214863f026a1dfc3c088f712e6286c26f82d10ab61b2449f826b0afa205c5ee8836880b049439385dd11e63384473840b080a16242a7475388fe112a09ac5dd026a1d2e5ad8ad08e4f0f3c1e683c7009e0134024862b0c5e1d2c47b41258fa60492290c1910eb1102624c83e2824b10241e783cd078e013c0268049024a231c238805d08c606ca092c5dd081218b4473853505a21d4c3cf813511ee1d4450d81250d7a23cc21484f5018e12641f185e30cfa16e45a98619106e159475a88168813049435e85210852102427a4521824a1af41e783cd078e013c02680490a4218ac31788f70366339c1d28e6a8a43231c47381250a92177435e8d1109321c9c1f1877f19ce1482393c1250d7a12641f18ce715a223da35ec423094a13d2092c8ef024a1af446f862f051618fc3bf897311d51af647385dd11e623bc2c4828b024a237c20584050c5e153e50785fc85170a2c2a288e6851714ec677412591de0f3c1e683c7009e013402484630a9e049402e862d051632dc1f6c935094a1264763428b8bba23cc2058407080a0fb2092c8ef024a228c2a6885507520b8c145440989321f02145c151014a13e406380d7094a0a2a092c5dd11e61024205812511ee1904315866d0f3e26ac56884630a9f) (ReplayFast.packedGroup 6 0x127c1f88e150b3e3d8c5dc43f18b4616d21e7c44b1a220fc427f41cf839e17fa163c32110550ab616d835511c225e45a242418aca1b4a0a7c3cf055903ee07d8dad120d03ee08d840b08ea23640a780fa83330b1c12380651d261c4a0a7c2d907ca2bfc12082471d25046e05a82d9059a0d7c0a782d902360aa40528005014206645dc411b823602d416c80d0829f0b645b480b5029e241c05282cd023603420a7c2d9016a0b3416c8b69025202d423380fb88da244a022c14f005e021c06b804501f613fa390c5f30e4211b442c47218e7e0b7c39789f70e4202d437c80a31d4d1c8639f872705be1c8447a80d48e5f1cbc39fc5f3006a1cd623888528e5f1c9c16f8d9f01ae051c4fb86f91d4d1b4e01a86d28e4f11bc2f9c5f3162617cc16f80b919511c860178713829e03522f9c7750e42030c45482df036e13dc2f98ea5112117ce39082df0be6378c38947219d921c9c42d87210ff6244c06188a90a1e00140518311062a0bf441e8911112212d45a087dc8e4f030c454891313ae25040024721818622a448982df0e42216c4eb8005014a372a390c0c3062622a2389c6f90ee91c160a780d68187002c0b180c2808b011427f459b82a2035a061c59b0cd2030a375c02f12c91b562548d12827f053c09f80648d930d8471a46c18cba1aec236890f09b634b433b46bb8956126c64a463589b6177446e863c8bbb053c21580c68acf12bc32e42ff885e13fa045c54b19f5005600a87e901161f940b0c2e50bb9022e04587ef159a1dfc19980150fd2159c31a86bb055e099c3f382ff0fda002c0b081910a5a351c00246bb814a1cfa34dc7e515121da22b3c805002a1fa4566877f01161fbc19983190fce159c17287e50c6a21dc39f45678dea26c4002408b802a1fa417186f5011511766978768802b11bc00a87e508ba20143ab8acd0efe2dc44b8815105ce0c7c3f38273160e0cb43eb87cb0ace00bc35d43c987921f5a22ec0150fca11bc22e88030d361a860a882e71c7d1a6e14e87ef1d4e27cc00283110d361f9a22ec0150fca2b343c08a1b0efe26bc237845d0ff213ac35087ef06221f9c4f986610ffe15f422585451ab91a860a884f91216131430087ec88bb00543f28acd0efe11bc21980010fde0544485887d0fd906163bf897313290056566877f12e625c43c0828d0c6200542a081ab08ba2bf200ac46f19de0054045c46d0ff10056566878b133e1ffc59880930d4205442a581cd139a1e0450d86d70efe26bc4b8828d0f461fc4318843b083e069437288050c820c7c5b887e7030a005404541858c82365c728857d100606144c446a18fde1d5c39480048d3f10a430846979006211426188988d1b0b9c346468f8e6a1fba346c28106f51a063f28b2310351476171851c8cd309b44c5465993a20aa222ec2bf08ba19a230ec80b109e157443146159512002a2eeca17001516f60a8838284bb0974680421b85b60a0410d837c8b5f2a44425459d85b606fc6f845818c9e0c2419088390d1a22722b3c63105ce00bc31f877f0f1625c44cf89590f9602ac0d08bf513e2079a2a1c98b01ad148617982f9069e1c1216bce0505ad1386439884889bb05e4599441f851a399c5f082be883719746c683b2882f11cc25743f388520fca202c42909fd0fce0a384fe87ab19741d9c4a316f50b5e727865c8413082429642c5814e0f520aaca1b02a901de0508076852f159421483c484832dcc05c856711e906f60de8a688477129c32c40cd988a00ce290803280ef051c06b407589ae0fea019c077107601d40198319114d00ce03b883b006601d406688ff04760b8440d8e791b021012066c075006601dc41d82c5019908ee191830d0ff209044474075920a23fc03b883b00ea241c3158bf9103639e432d863f0afa167203ac905047600cc32e83fb0cb611fc03a427582821374063423b97f208ec40d425b82ee09543c186d515ed08ee03b883b11fe05dc11d824d82ee1b8211dc905134629f2091c565050225d2066c30d111d02061f980c6806723fc48180cd111e020443a823b103600cc4838123000a229a091c07710760b8434b87f902460c8c03b89050cb6160432e412385c20df41bf878f12f100ce48188750476206c2a280771076163401988a7142a0d44170867b06fa048c4bc4033920621d403b883b04b638643c386c50bfe310c4438317006508ee03b883b0463249c684825902ee18c42a2858d1c32103c0c9878b0f021dcc36b8a1b0c0617fc0eb82310b0e145c20d84190022177c1ca87130ed50206066888f00ee09341a582d51b6e0dfc340808112f20a2411d82ca849b0334447890311fe151403b883b0b1a229c14b824d1036103c3b985ff0b92377c0028906849b0b5c5d6421b91c2054c2cd41938a8a064c31f41e38a8a2b440c9c40f0f161e043b986d7143616340bb825903ae145c3018d8b00220ecc20f40cd80ee20ec06682ff114d033648182eb11fe01dc41d858d05c6064c332821b0ff205140508b97070a0dfc0b5824f047a093413a843d051226440f180cc84eb0b8c0a2837f070a0284270855e843701dc185883a83270bac03b883b120e2ed41718145014225bc1bf84e1108501de10d857d0bba01dc44784170325094e1fb84c0832721d40c98077111e0c0c453830f172e1fe20c9c25300ee223c10d81990326))) (q (q (ReplayFast.packedGroup 6 0x1314173815109f20dfc06384ab087a10c44c885ea811b030c3f5833d002a193414a8631039a1a6c3f48725159a1dfc4b886f7135e1bb43e5860118e20cfc3258305098e173404682ed02b627d46b3406f85b60d2c45782cb00de039419d406f915e01bc2ce40e593d209cc16d834b15e62ca45e3837b022e039215cc61d109908fe2638d448467084c430418b904e1f943a1881a82c708dc119412f94360162021c743114e010c48189a312be00ec0978e7905023622097c03310b205e431f895f11fe00cc42c817f1639010e453803b0066010c42c88ff02fe1634097854502c62c745684163808623fc2a2803b0b1a00cc42c8179120e15ac4b08a050f0e1b14182888f06a219e43338380825f00cc42c8043128e23fa089c5d1074e1c7438c8113156617fc038841903820d1417d41138b06164c2648d45036501663c08ad0808719746fd865b09460ae201dc03b106a0e7423a883a8077010c41d8059108e00ec418812f0fce2d9c163404380862ef202cc043107a102c021883d08de1b92021c03b10620e7441d8043108e11cc0b1884900b20ea42ac8463016e13541938113064203dc3f3854303161342089c847107611cc1f8882f007620c40a8882b0a020b8c11f84c11066044c1f9c08509fd0fc601d8831061e0c2428087e6864f0e7441d8043108e058c42480590752118c2ac803b106211cc0a8842109fe03dc1fb882b08c20b8c5bb4163807620c41ce883b08e604d202cc03b106211cc0a88059105a18c432081630fce0c84187882b105e0b8c3ec837f108a0cb429241638c8200ec418847302a2140407b84f907e61314422853b0af5010e02187e7064e20bc183816310550c9e20b803b1062111422f88450086193c22b83af007620c402c882d101213dc32e865b07e201e41938569109113de32d8d3b0e163d8a222c0430fce0e7401d883112be15744208809088a20ac1718998888b20ec04d84f6882f105c021839d0889117e3b88669121511161968059105a196c69d845f1c2a212419e8e33105d105e1ce883b0cba0816239849a808738bc1ce883b007620c40a2863d088a00ec4188145040a1e6406780310086105c081463d807620c405b854301821e641318e148a8700ec4188145070a2ddc4bc820501ad0e7609787e7073a150c415439d8642211c32e839d0cb5189629d89af12e2174431885250c4a1d3c15e8c010ce514fe30086ed098a02ac2f54327934a25dc19386fd0e320e9c29f45a58efe2b4229fc631176e1dfc4b9853e8af71d2c629413589b618f409a884282c7058c01d86ad1061150e01d8b6710610fee17180a50062150a1cecd3b093e1b22122c5f913f61594309415582aa281201dcf2707f615ec41783730f861aa441d847508da11cc41a8005107a212426d803b0bba221a01dc57b105e0dcc1fd87c30d523c9c41d8005109211b441e8ad708e6136c122839d028e028471a867f05e615e433a8e150b4a12b401d46a98ea20e72205c46d10750e761fd839d108d0fee20584730cb60fec2fc86a90e1634ec364c5751c291aa635483f08ccf172466143fb908a102c21d8f27000a21242bd882f0cba196c2d4848108fe0be403783fa8be3196c69f85a88b4702941728bc28af70c0c42382eb14ea2ee43a8883b0ac711cc2b3456188a20e3450445019056028428044d189a2051427f8421085633ca268c4d1025f028c22784a1096604ba280ce4910550816050882b13de024c404820509ef0164416854b07a113d64218b2089a311cc41d444585ce2e3a1e5c5a90cbd004e006801303a505560aa8780875b17fc1d685fc868f10a406342ad853231ba117c37f045e0df2030c15109b20dfc1c2835706aa238404285dd1c1a13fa02cc06100b211cc369411982320df2117c1410fc50816282884080c3243441d806100b20d2c4178445060e168a0dfc1bf0a020ab2030c061108a013c02c406180c2212402c817907961dfc3c08787135e286c3628205108e3c9c42085450b120c24417822f0b3a20245be8c12845f190402c837305661eac29385d118a604541a385ff0bfa08bc1d6c07107590f2e02c8bb713c220240df88f0840b3c9c41d8061109221042a28ad10f02286c1028b7d07961514568878114361f9c183882f18420bcc258849f0af63852102c05905b621042a28ad10efe25cc1024445853a375a030c44500b33ca403084f5106205e42a5863f0f161b5c02c8c8f1ad2068417e882f053a2b5c3c08a1b0a1e3a9c268883b000a21245118e6289a3152c4d384b50afa365c1c68d7280b313d4418884509a213d441882fd105e143c21d8313000a1f9c424884509ea1f0c36485a91bbe197c2f1805889a30a743e18c6d1d4d0186404872f1012199c268884119de17cc16f84f502f213dc42485f10a62158c2b0863f106a2114030877e8be3134442088090cce0b7c2f8802f14be27ba397c1b713dd1346287880905be199c27a872f151e0d8426884f68e5f0a744188ea70f8621243a180048ccf13d414e8a49106113d6397873f10750cd621484f48353176c0d483351baa199c339416382c627ba3a8c82b0a06265a39fcdad10551cbe415847305b220c42368475107a20d4393cb0f15fe1c4e08d81988da711b423a883d09b220d229fc53f17d916d60d584dc8b471d0c3f3440b90761d0c32e8d3b0cb6) (ReplayFast.packedGroup 6 0x381401d450b8a1600ea004c009007519c644b803a8cd3267401d46678df200ea0bec17d0075198e10786cc8c7b381c01d463b989600ea31ac20f0f8513b6276803a8c3b2cfc01d45eb957200ea2e3cb3b007517164ae803a8b831e6c01d45bb960e00ea2d9c917007516c62e3803a8b5b2fec01d45a791ca00ea2d0c20f177100f601e803a8b3b2d1c01d426b84d600ea2c9cbb10075139652b803a807300e401d4219843200ea0fdc1fb0075087e10f803a842f085c01d427d84fa00ea134c2690075080e101803a843b087401d443d8b4e00ea144c20f0b8909e610785c083ff07fc01d427384e600ea0cdc20f033509de4bf803a845708ac01d4227844e00ea114c229007500fe01f803a84a716ec01d4225844a00ea0edc5a1007506d62d9803a831b16c401d4187830e00ea0adc18d007504d613b803a80ef09e401d4049920613044128195125a11cc23a846d11aa243c21e887f0c620a240da88b105c605440ad813519de24bc4a2864115a201dc024889880ef2b443bf8971061e1bb440180ab1ee101263bf89af02a20b8c1bf815105c60cb41a687d7069e19c4749842b098a01dc02484fa82b7054417184c1104a15040d581850b92056c4978ad10efe1e2c4b886d703a2074c127802906f6076c06a415b804e056c44c41b592060654239847511aa11b4487843d10fe18c42608825036a24bc26d8253065a13942a089a90efe25c44b9804d95fa013469e44e592060654239847511aa11b448781b5125e136c3d8425389b61ec426088250d860612024c3a900f2094c024443d85b20f9426c8aff0e2622c2144c16b05121ab445842898512200c18d892c851305ac31041f9861a07e20d8c03b05c630220cac195120626e4272859311620b8c36081b102a20e1411e865b0a1e130432e85671a761aec24d85a71ec60a2421e8061183d164e27289b90a1e240c002892f08ea23545c284c1104a18d4374887f0b920612272c4731205130626084e510c513060ec84c108be22c22c1ca6d00751306260858310c5130644c84c1060e200a2c1c58305c22264260880306160c1c01d894910c5160e45884c110060c0444c44e585ca1392260c4c105ca0b9c290c86303b222c2260c4c10146240c23985208af725e462b452189820284431856705d224b2084c10900751306290814701a2035c01784c103b226444584521898207644588145178611dc46a44c189ca218a1e6cdf31b5d082625a849f0962002c10483e283fb07f401d439b83ce07a401a80a8846f0c1c3ca4235846a08dc3e54007851a05e43bf897115f61e2c36b899f0356001c598422d88ee21bc2398875045a20344c28881063e0c843f583cd10d60bf4770422d8ef211cc43a847710de08b41cd844a845b11cc43a822d11021d0c3f58307063a1dec1898869007621ac0ff8520845b1de44d48ce90f02286c3278c8b064221fc3f5822d11190e6e0bc838d073621ec0bd8a088447088c01d441d90d617cc40843cd81462402197c5d10309099e3248722829f0294171814e8027150431880130c7d01fe0528266802701fc00942bf879a1df2009c1ab0efe25c4541841d100e0afc18381ab12e22a0c483829515fa004c19742bf88e60afa20ec1ab0efe25c4541841d12620afc2398dec857f00dc0d5877f12e22a0c15f807f12620eee676865c857f0c1c14a877f12e22bf419681ab150601fc19781b110cd01fe3bf8971052a2bf41968c43030900de318877f12e206ac36584c1061e0a543bf8971057e02ac0e6830900fe229c3f78147006d01fe2808151006e125c3f440378952028c27f844d019e0eec03f803689831dfc14a897115fa0cb436581850b9210742bd815b0c62061414a877f12e21b2c57e832d0c8e10743c085c909823154454457b99aa054433e84db09be15ec01d8305129d15ee48b8380883b0c3c3bf829512e22bf419681ab15061e2c36b8541065e201c20e830910cd056e0a882e312ba056a197c32f153d15a632d865d09361d1a2a4c1510a870b8c29dcbcd007514966418a388a3b2d9c280c03310b1004e5b38866800f05ec0098006883b2e5c28e816b18f10b2e2528ca4830b150431881850c7d09962a08d5b12e60b2a089c5d10c6e1dfc3c38973135e1b146aa81af047e0e9c089871d0e321b8c1de85fd0bfe1074132404b86c2012a27ec58d17b513de4db803a89a323841be42638cba098c37844cf89aa13e2263c03b0cb619742d386f0884f109c01d44c189b619f2230c40f099d116652a803a888b198c01d443193d200ea20cc5ad0075105e24c8c30881718b468b42fb88520bea203c7211095018e19087ff063e00ec18480628677127419d43f78852101c1c783f188fe031a1cec8c900750e3e2148686867f18ec3c941cb94e2072a19dc33b0956116219dcca5095e368a193c319109d0bee09f80c685db217c2a4885285971dfc70c42338f3a1e8450d86c5046617fa163c933007509ee13d803a8307167c759415982b2060a136ca0d0075076e055832d1a79039617380e513160d64136837c83630b8c0a8837e822f0e3c1c881da811b0234402811709f9056e186803a822f0b841868f0e81cb0dfc1c2835b12f10236566877f135e023440381cd05ce1a6c3f48305007609cc59d81b10709023604680c30fd600543fd833d0cca17e41758601184a)) (q (ReplayFast.packedGroup 6 0x55e07d88b48257052c00740fb85c61382059c0fb110602cc095800f02ae24c41818d9c82af197401683b282572494083890708e602cc4928107140e20a40ab892f02560c6c12f83011262138444e87870d8a152c0dc83a103be19842be8603082a1b4c06583c5077e05d41b641df89361b8a0dcc4ab0d59055e0ab8931060622742e9819f8636003a0c8c39d001d055e20d818d0cc2003c180889d001614b40ff89e48257281c07d88831c9620a2059c925140e20a412a8177020e241c07d8883075e152c71c878b0f021e1c36b8a1b1afe1b140e88af703ae24c40d3812b016624ba095c54b0b0e05dc2c684610a2e362c2ef839303c1041e50388290a9603ec4418e190f02286c05280e59a0e0aac0b58c230e5d02ce20d8317001d02365b388b4805b196c2cf892f087a37e44928a0710523424169401586e60b9c4e8880a801f003c3f4810702561f4c3ff802d1006163400787e90a8a2b343c08a1b02ae2f743f2400f8fa61ffc0168803159a1e0450d836b01662b3400787e50fa61ffc01688030f02286c4e6819f1009003e0168803020e02343f682e7001e201418f86a8801f041c06187eb005a200c04687ed039a003c3fc80e50dca201c1048661001615f4284802d10061f4c3ff8545159a1e1c362810706e61fc43d180151ac2044a045c1e509e900b60dc808b0322193c787802d0fd106e60c8810705c606e43f4408b959a1e0450d87d30ffe064418f87e902ae022c3f24191900a003c3fc865b0cba167c72e412b85c63c3a092c713045d047602b83fa8217131427c41078fde041c18c88051346003c3fc87d30ffe041c566878114361de429a8dc31e6e14543f487e502d60ac2083c107001e1fe43e987ff0ef218b4052810b02d61582085c107001e341c3fc41078fde1fa418a88050167003c32d86270cb90186275844e809b0d440f2867b178a137c2d9404b82a2169a016c1b90ead009e16a8060801f1de4013800f0216003c01387ef009a201409585d904da200c0008807005a015c32d87b508da11cc37487fa805b00b401387ef009a2014007812b0bb209b44018001100e221c33d402d804e1fbc0268805001e04ac2ec826d1006000440388870e7201940fe82f2801f009c3f7804d100a10ec00787eb005a02cc13685d905b2012c15488070ed2064400240b3801e1fac01387ef005a200c000846b100d00b63f785a104420b64787400f804e1fbc3f28acd0f161b5c4b3877f12e625c402688050fe21e8c08e800f04be09541368802801f06ac2a0800f03aa2bf45e586af0d320a6469e8377158e041c0168639016504760c285c9004e1fbc19683330cf2201a088c42109fd013601387ef062a11cc1ba851f004e1fbc3f481110fd60c6408e804d14ce1f9208ecacd0efe26bc26284db19fe201a026c1850b921504566877f12e625c4316804d065a0ccc33f880682230b64393402782221fa41718026806f0c9438081de804f04443f4802708ba1ffa013c50d100a009c01b8473023a11b423a87fb0fe6054411a88030bee08cc3f2832d024a2e3a11ac429070a09d43f142338a6a19042e882331839047601b850d100a009c32081110fd211743ff847302a214ec401846d08ea1fec3f984d90fd60cbc3f285bb04e6371c1cd832d03420dbc2218790806f04443f4850d100a04744018591006d04762be850d100a04443f4845d0ffe165c13d876902b608940fd898b0a75009e4038473004d00de2c48cbd0ffd009e08887e90a1a201408e82e105aa2b343f287eb006e06143f685c9004d0476286880502a2171418687ed06a20dfa088c50d100a0c7c088850d100a047408441118b021fb408885a7023b11cc0a841118a1a201408887e50fd60cbc0dc8802822316043f687e50bea150456687870d8a1e0450d87310f161b5c3bf89710a1a20141b987a3100e0a0c3f58185035616d45e7823502220b441a487030e221ac40dc8f1510060474645855303aa07440078d8b054219542c7839708910a0e1418af28b03143418488048a1b143432e8df91a7616022facacd0efe25c4196834b179e1faa286c50d1006197432d8d3b0b3e1602286c50d0fca02343f2845f0fd914363ff850d0fd6342432d865d04a610f42c0c2051b45147e23a87f28a1b1ffc29a835304b205dc2c6850d0e121d244038773146e172428f435385ba0b1c4c5835304d20df21a6c24b027d06e61908b71063e06e419083730bf22dc418f834d0b4e1f34566877f065a0d442c08641002a17d43fd434d96e20c7c4c5834d09ed16de2db85a68e5f0a94228472388b2276a390c58110cd1c661b9828d0f991c4e3eb81530fb1156e2ad8833050a1f5a2adc37f07a620ca21cc55b0a0106ce21c81b28e171af41f141cb839607ba37cc4c1104913962728e4913b51bc62728766822f0e4c08b43df8cb610f41ef46e38d361d7a369c4e50015189e21e86268d9b12941f146cb8cea1bc2364c1ff001514b60ff852c8d87056c005407f8876012201dc07f00750afe15f803a8ad315a401d46c19d9600ea27ac9890075083e10784f48d77083c3854045841e0112021c20f00850ffe1ff803a808f011c01d43c7878e00ea1a0c34100751ab66ab803a8a9b153401d45298a5200ea16bc2d70075130e261803a8d53271401d469b937a00ea0ddc1bb007505960b2803a8ceb) (q (ReplayFast.packedGroup 6 0x79c2b2824f116212ec39940bf875e276c0db82df097a289c05f8909148e07b225dc0a5109e276c25e85050b3222b4182817f0e1212ea05ac0b5017e199a164c1b7006a18ec0f380b51b4216e41644467841e119a2a9c039020115461d4813a8a8f0f0434f42178202085c17b4539886a072429bc0c5080a0e7a297c46d09f2083c45442f384060f8431e82f302421c1a296c3b3089d10d6016843480a7014c68843df88720f7c32e44e7824e139a28fc5c909c5143632d88b2810f00e4043446381c21a6c4ed413b841e118a041c4f9010604ec032440d927e103227ec1db068112fe26b84ea897707e444240e981d212ea07ec0e9097d01060748040801f03f400741018202003a07fc0ff001d04ee09d800e895f12bc00744ad895a003a24ec49d001d04de09b800e827304e400740398072003a0a4c149001d050e0a1800e828b051400744b5896a003a050c0a1001d00fe01f800e896712cc00740e181c2003a06fc0df001d037606e800e81e303c400743718cca0dc2273c66509cd13a633284e8804f19dc01344ed8cf6009a275c679004d138e33e802689bf137c01344e18a5e009a26ec5ed004d0d8e1b1802686cb0d94013435b86b6009a1acc359004d0d9e1b3802686d30da401344db89c6009a1a8c351004d0d5e1ab802689af17a401343a58bc6009a1b0c3a5004d07e61b0802683eb07e40fa43ff87b60ffa0efc63503bd13562a58d3287bb14e461a40ef8c6e03ba079c3dd01e5041e16f81068587151c27e419985860662261c27b0d2d128e320866e80d7130403544a18c5a282200cc3450031065637d819488c30a0434441bd8a0e06f2229c6fb032a218a12ec02b04b910d6229800e87e7135c01343e989621ab21cec00f0cb610f41298c1685fb0fa4189800f05fa0c441ce83f31b2619721f9c43d134e0334251439d8626003c188839c87d30c4c21a42cd813202541dc411985aa1acc08c82cc8037006c00e84dd0f650f9e1f38026819b11cc06683110a010f9e0fe8a80819b033400783130a010eae6cd800e86931514452870e819b03346cd42ef87ce0fa428b40cd86e60bac066420f89b6009a0a5c3ab0ef1028e44a830504e501365448766804b0094456846106260642012c0a312461bec0e6814b06a215ac01286b7009a079410784af07e5052e051892308761bec4908349098d028e1848e6f112a11cc25080a302960bba230c4c3062e0c44007885f0ac61182261c319124512a623988fe87771b9447f86fb098e196c69d82790ae60eec01386e917010eee37d84c70cb634ec13c8921065e0b4a1a4c4a1124617e41a4800f0616225432e865b1a76126c7b24349804e23fc12c83bb176e1e1c36284a112460d242be8473094712bc32f4349804e0d2447f8603082a11cc257814b09fd128618c88ad063e217c235c323050f0a1c00744538952114a230ca6511fd11760ff89e50cb91136310800e8207040c007403180621c1221fc2e30ab510c626a80c688370b5449e8069045d0fee171845887ab0c84184869687a3128c00743bf80921482158c2b1001d0eee2a087788767128400743a188e61bea1cbc853063e214c1908309087d067e254819e858b12643664207858a003a0a0c32308b1022e13d84f501161adc10381410fe90e4e24c844e86eb2cbc42f436d800a2daa1b5c88911510d2600288ac867714d42a088208557054457640cd819a229a0ecc04910c6076415542ef86e603dc261803c85af213c73d88b2856303a419d42ab90c624b407b890285430c9c432429982f23242141c68f102100064358875000221fa137c97b0a1e287c32b84870df215141774235871a05ac38f40a7814e003a119c997001d053e40d814f169d08863f185bc80eb01d4013421584de1b7a104c567001d05960b2800a828f051c007420596ee03420f0cd87001d058e1398384822b058c08a83ac83bf303c1ce875681470c84007408d9a26003a037c38d090e123c226802d8146003a013c08d1262081466489250cea077c483802710ce0824007809b03c201bc41483d10059082604683d5126108160138867063a023449881df120e11cc1dd41e180de24aa0efc08d1262009c433843b0086023416b893080870c44021406f804e219c30f806f116903ee276800e81671d0c007406f804e219c22f889d060a09cc6c48307001d010e18e8043001d00b60138867005a20a444180c3116a2ffc07d80b3005a20a4441802710ce0c1444e806f062222d20e4c4a9001d041e09f80d701a200bc2b640fb805a20a444185b10ebd00b607d802d020e009c43385fb001d055e36a800e820f009c433831101f700b40078883004e219c0bc88b5011a24c420d892f0aa218fc3c5899f0dae0b7407d8305042a2a5444e40fb916a051420d892f0aa2009c43385d3113a0a3c07d892502f60a8c049867111c20d5401c87f681f7072421840b3926202360138720805b220c013886706260c1c18e88b5113a0d2c64040279992009c46c8475005a009c46c8907014a11dc394402d924a00b445a808d020e241a046c027174900b65038829126214dc3c089250a9635fc07d4027804e241c059808c804f24940598157004e220c0f0893103be196c69d802d04f10786503882902ee152c2cb8b1d0a6d077e32e865b1a76167c1028e00804f02cc45a8473004d) (ReplayFast.packedGroup 6 0xdec092804d1042251405082a702d62484014807310f638643c586d703ae0964378407382a223841a58073001e040c24e89a084eb04940b488ad009a20844a280a1049e09d401485670d2a1e1c70c8d7d10f5159e0b488ad05c632c4153427581420b8c2cd420582a208142cd412582d222b417184a9024a13a4140822e824b05a445682e30952049413a44a982d222b417186f50951158e171814506fe0e141ad87e28ab713ec09386168aaf13ac2a6c5c9030a0d822a0c4b3007e040a13ac30f112903ce21480f304ea06143f18b268a7b083c35e8d1082330d5c08c44d1858e04e40a485b309a114ae1be837f04d20792281c1531a6903a632e865b1a761aec074445d814a38ec16c89c0806300c4032416982d20c5c0508503055d05a622e852b02d114b61b2851a8a571d9c22e831b01f51176491852b0ece0c0444a845d0d3514ae05086d285770aec1d3451b81ba0bd2216c03900c90fb621d85c90df62194320862b10b6146c262866d07da155c29581e507e2101439a43ed90b6063c238885307da217c120842d1015146e0a884f9018e0724305851a8a47137c276451b8df6219421783810fae0cc2287c0410451042e315832d02162d0a283c151018d10b6316853d0f3d0aee38b871d17961ad415d43db885a185a07ec3e107b6363407e4431892e10c2273c31709a7028415340bd85ca00d42d187d3139e02944918451071a12840b580bc899b390c44044bd824e16fa25dc20f09d90b2e24c82ca88c3133444d4285850a0e0a218c36109d5105e1ab84ea87630d5c1c1437785ce0ddc0a2837f02f218fc3bf89710f16267c06188811476024c14682e7065a2f4c15e437782f218fc3c5899f0186220451d87811436026c482809313b9064e01c87d7080103be077809f000a064c059433b882e10d20c9c005062e1b020bec4a7005a351c0be416185fa217a069c2e5014a00d406940ef81de058400283170165058601d800481df18ac002892306760584413863f0efe1e2c4b386d70762235c0c980ee844336b44404193857e029418b852d1afa2204237825b09762442077c9af12e21f7c21d862b057e09540bb819303ae0744496822105b2220419981a7062e0ddc56380ee88370c5c15f441998be0aba1d8c3af083103be07783b088332d3c00244179432040a1a3c5230d350cee0b6892284431bec37a800505fa316c4324045824e118419d815105ce0a041c180450252134a022c0c302a20b9c1408383024e118402284f1085e019412586131a32141a02dc7e302a20e12022c2210fc6054437d8127018e186c30b820f0b92092c03283710a9a01142b0824900b6248a19dc6fb0512235a124c1970492013c16bc50f08ca1bec46b81270ac211c42e489110c22184c2788f490fc509261d786fb11ae08f448284a50932329437d8ca6847b1bec21d824907b60f845df8429032e143c093823d05ae063c1a3846106750d1e37d88b3000a051c10780c6847b1bec2b28429047a22cc19dc6fb08760cec30b87e304ea3cfa11ec43b0a1e001411e433b8df6143c2e48579074a158400288b30836219418288af11350926093824904790b5e5c68daa847b10a437d846d1222083c17d84d70c2e08f42714249887610a40cb850f0df6049c00288b308c211b448881510862136413a8ca50ac21f8c2e48ba0832f1bec2878197120a09241b08005116611d446b80f31e7d092637d8197120a049c2a38cae832f1bec25284990345049e273849d0932049c0cb83210a01049e1248499093a0cec23f86fb120a22cc0938151068d065e093847f0852031c0a882fb00be127424c82490afa121c37d86410cae11b43cb89ab15a20c6c45482d700f2065c2a0840d1021049e24e841708ea0c8442981270636228220bc4990df610621fec6fb195d092612483fd09ae105c23f82fa882f0ff43048605049210a44ba43fd8a36139a1f8c4170a01092612484bd07fa232c23688cd090215cc30383f0897b0924238847511f610e40a8820f018e181c217849709c5106620c88d68903083c013441988ea2412093c2e30d42049a144c471122109262ba8248832f065c17181970ae617241fe86fb05b20b942048289116632942b0849d06c20cee002831708310a260cb82e505b215cc2e483fd06760a2424e8c2d030a31aa144c3fd0df62efc23f848105110cee303857307fa155c19d42898c0e0c3c18d888505ea0d34063424987fa10220cbc3fd0ae61bec144819708361bd412484190c0e15cc1fe800507e3135c19dc13f07e109260cb857307fa30fc23f8499097a00ca0cbc4190c1215cc30285c907fa15f424386fb0ab609242ab84d7032e0cec4a88560832f065c0f44561904e0614440455b827e181c2b983fd07e30fc41f142898fa60a220cbc1970512371a28dc47f004d13a60958384892f0d6c1ac8064824f05441fe86fb045e0e143f1860f02a2031c23f8127092e2efa1aac15111c210bc063847f02a20d5c4708355085e031c27484d916262bfc02e81c30ea912f62368baa84e3152c28a422f82a208bc1c28271097a1f8a282c35709d9139e1fe851a897b04a417d80a110ad12ee2ac84e70f610b3e14081ed85ce05141c241b781ce003a05fc3c10e5902d616f89db036e02fc05a82ce83cf22c437d88b2817f276c0db82df097a02fc450803503da))))) (q (q (q (ReplayFast.packedGroup 6 0xa64278321005106e60018025089a10d421384c0832f18bc318841c832b31f4427407580ea213c63e800280eb0c8421c800308ea01d4450411b814227441534075805200c60e68147014227445e14029909e0c240f040038062000c4088317005100c60018075104e196c0dc80310cb901d60018363102100c624d8021887a31aa001c021038600941b28195014a0bec00182210df6129c11d887f08aa0fe416c811b00621172001c021032a1cac01281c300420d940ca82fb014a0e4c496826b0006083c195870a80070954012817705f624b415980031136118414a89cb0ef1000e0128003032e0b6c09f8074800724441ee818f08e20e3446b842900be0b6c001426b8a9a02941c9861d09022444180826b00be11c41cf43018c2e184c214842308ca068a17dc2fb0e56088217dc0a508b61e0450d844f08a20b141c6852505a506560e1802100521b94692410f8d8638ea02ec321109500861a68439038600a41b28021032a0efc79f8481041e172426b83610ac22fc417d805c804300941d2820f062e0c04010810f004e126c2654021841e226c1f384ed027e07e401088810ee626ac22d43a5862e131c79f439f91ae196c32e849b1ec10d960e18363863600a21a6c025038600a41a6820f06360c4c4328453021e120427684ab0936092c618813f09c2008459e8784869b070c21c80290626253a018c36700620e7a0e1c1c306990cae1d28480838700a41b181c3014a113c012802906c6070c1b280a5090e129420483fd1162049c6be83a510d61054214805f0a8e185c27e81ab049e0caa20ac8a908e222821fec025190603d21b4c30f11090d9605283930a46354c43584a507c6109424041c38872070c51e405f80be159a0e1c02906c6083c1b2886b05b22bfc1f28bf113b60da40e1819900b90d96107843906ca153424043658052125401288b101ea11d41878663114222142ee83e706ca13b21b1c087069b098c459410f841e120427c834d09d9021e190884e80eb13fc27c842f09be0d8a014c075010e043c03a8147004a00a41fe853908710ff61fe8429047a13fa014c10f005210543728438882b12bc012814708760efc20784be84e3051c257852e805300940878075028e22cc496834910ca02840148207087100a6012858d02ee00a4138410f8a4201d4104810f10c9008610780c7090210542e48020821f028420c402984be152c3a68a1b0dae1e040eb845b08da00a4440810f019d148603a82fd04cb15a445940878412209a03ac2650632009403a8439086a081c1c68087089a0554290444d886a07240a38536884f0e340aa40878eda148c14c407584ca051c012843b00ea109c04383bf143e1e9422680a10ada203416c8f348adb1514469442796f201d613281470af201d4043c42909fe031c09384df04d60d0426b8e93010e019203ac56d0142109c0b582a705b21eb42a68303129a01d42ba8465085e09f430c44278ada028401284270afa160423a8d7d10dd1606012854d0b02260c2a58e1918521e022c0c0750aea119474c442794fa01d423a898280eb0d84169857500ea109c1f14579804a10ec1328147077e15e40508581089b05ac22645818b12097c2a58a7d01ea35b4243877302060c0c3018039007e105427d84df07e601941f382d31c2515e613282fd0c9e27dc07d8bde8aeb0f9c29680648adb0bf41ae4265828e009440882650cc615b421c81c9005a15cc2ba8405116115d618f8231109e35f44354573828e07722b6c1470ada11d44508429018e083c51e456d804a051c45880f51ada121c25fc7730586105427f42659022051c218884f0142081c21c826511622dac21484bf09fe031c435812709be15341a04265909e081c21c802508ea09922a8c103085b0f9c296842c84cb152c2c4884f014212fc4358e190f02286c0b882c10efe18c444f87bb006e122424886530aa2099415685cb077115464508551147912fe16c8cf5054d00de4bd8a1b0a26195c32183910c8a191c01b44318c9e3c6a1b2c36500c90d8e03282db86c612fa05fc0bf0861018e16d834b043237bc0f2404d865a128a012c02512460134031885e8a0b137c282456b85ba16f22b3c4df05f5148e05c846688830b74220451b8a4625e21dac3b509f5133e7a284968973125c27544a99e561de2212c5c9030a138219dc143026e0cea1ddc1f90b250cee1f38064801f00e4081800f01c212e436485ac833705140cd837a858f0e1413ac37f06b616ca10cc27305b60dea0eec1c9005a0cea0dfc1c9084a10ac688419b8a3616ca0b0c4ed0702137c2d94025804a22b4026816082d30cb461281be80e703842a981010fae086417b4025804a117c44a804d10be0c1c039414186a213aa012c04d10be05041828895063a010c410814503ba21ec0b48473009a217c37d84af004a248427c832f041d05a6026885f02822e0402141418282196c21e825307c634fc47f847302bf126c0a884ce8283196c21e825307c634fc0a040a3892e0e02039c04d10be117c05181ec809b01cc026882080e7057c43d8073124612a41dd415f839a12a40b488ad05aa3224034819b02be2d9c57f8141970223fa034c2c700d214aa092c7e3104501360b4804d115901ce25480730ece05a445682e3028101ce0b488ad02a20b8c05080d702d222b40a882e304ea) (ReplayFast.packedGroup 6 0x2042010c2530041028e32d8c390cb9023625a8d528053286c014403b814600ec18b80a300f6000c06684b5011a033201dc12d087200ec03d812d0872028c05981330be103f625880fd186104ce012800302660c4c12f81b9196a0fa4330849f18620eec1018299157506e6012831304a610f4618849f037218b43b682990bca34420dcc25f02661c3419684f7196904b621d80c70147000c09681b90182028c21c80a5037e071e16c8ec4837f10e403d802510d608c40528d471932196a0dcc15500f5063e0528451071a320c012854b103238620b0c2d90e450556001847307bd04ee53e8e8e825b01ec087c10f000504460508ee4821f11cc070c0b30871027e19d855080f7009405d807b104e027c05282af02d60384370877881c3029409640cf86321b6204fc0cf082601ee06780bb0006038404f80a5021e0b6403d8f1c821f106c012854b110238643c08a1b014a00ec0bb825b08760b4c0e38a7881f7029408740e181c2033c05d83190075038606780bb004a03ec001802505fa044418d80e117bd04460bb86e11bb9038601681f906760eec17a854101c230c207dcbdf0636152c14c863f0f0235fc07d82fd13ed033e05d8003050622cc067808701ab0b640528ec4819f2044012854b10d638641908781109e35fc05284e4818f0334001406d80da075205dc439014711cc00140798356306c15682ba80c311cc21c40379a5a196c69d82788007098c030803700060b9c28d85bc80c3000c24b80370a06000c1738037800600dc030813b11010186030832300f201840018151006e0c7c4ab80cf109501e6030803700060d441ab84cc80c300dc001807911020b740a8806080f300dc03c408389ae105a03ec12b070101e6001807d00f10206425886304f615aa03ec18f0642212c034c2dd00d101e6001818f02a20dcc02f852b07020b742d982691096028c26f887501ee020a02fc35106ae38f443440378006009401b805f104e031c06a80c7006e017c0018151004a209c68481e10222000c063805f104e009401b8d0903c201f40a88905195e11b405d891100f22efc1078080818f017c0018351006e284c03ec003104e0094067807d018e035649682490a9a0e3c27188d7041e0a22063c0250006209c067807d02a234240f082b1017632bc08889048177054434384f908420fcc652407d90ca0d44182889a80bf00dc159800300be054409f82e306fe0e141ad8497010a01f406380bb01a904fe18f880a8177083c05d405f80be0c8c01b405f806e0584001812b004a18c4067805f086a0e340aa831f027d017e0128003063e140423a88530372218c2a6805f08521f8c20284bd0c2d06e60bb854b01ea35b4243877306861a1a0b0c00306a20c7c067830d109900de0018025006e209c0a88161037206fc48283810b66137c27184f90b92129424c818503c23292088c111059613e2088c20f07e6244423888d7194a129408841e189c213aa0dfc46d097624420dcc18f10ca0d4411b416180060544051890502c2125c0dc85dd195d06e61078f3e806f000c01b818f82a20b8c16340c5894a031209fc55710c5034e11b884c806f00dc001802501a6019e11b8330806f000c01b806705c614aa033c35b0b660b8c27440378006028c012812b06e600dc40d880b01ee05840958351092e0d640334037825600dc09f83810b6609ec26f81d909f104fe095835106b6125c1ac8067093a12b40ec854d085e13f41f140678aa6120c04140378a9604ac3188b610b121e1c36280370702093c2d985ff09be147a01bc5890a9618c45b087811436353c0958373065a0d441ad849706b216cc033818f007a00dc09f8487041e020a0c7ce8310b104fe2c4854b0c622d843c08a1b1a9e1dfc4b8803d0582213442d829512a60eda09dc151020f0b741ab837e80c301841d840d386a20f9c0f28160819f028417182048147000c09581c909f213fc26f85b3037e028a030c5050b6500be16e84d0800700bc37280028053359428b40278636081a001c0290006009c0678061080d009e017800305ca02941eb844f01ae0b1409f84f309ba009a067c0cf00c22192067c029063618c40dc802e80c30bf4014402f84c600ba028c85b05ca3732017c02f087200a4001802500a2083c030847511ae033c260834905420b946da84e6819f08f419a40b5828e02845e140519e7e00a40018025019e130405a8050819f0d2415082e50636051c0508bc300a102d6214805f048210340c7836080c30c64014402f800600a401780310626219417880028063299c04f402f887211d418d8a6705fa0c0c429884d028e14b41f381bb00ca00e42158b6e8053000c0188029016a041c02b83670d7d00a60188003005200bc0308457019e0c74069884e819f00d40e48147005a033c5ac80fe80c300bc0188003005222a4107813b00c207840e689d1018101860e48147076a10d2017c8a108e200a44548061005e07860608031000627fc6af40c1863a213a017c0610062083c00181c9028e00b421a853d09f6035c0178dfc80c3000c01489e7063a00c423380c10876000c0e68197004a072421a80610a7a0e344598155098100c621c8003005200c44598271063a0652018c00300520c8c23a88a100620c7c427407588da1072014c265000600a46e38075000607340e1c9d11abd)) (q (ReplayFast.packedGroup 6 0x15f4077850c801b1de437c800d00621bec16788268063009429a817f08e6062c0218376801b000c07788b307420382001c031006e003401280bd0006020c04482e300f606c4171848f01b603d2044c037001a00c41b989d10cd1020e04180c7000611cc0188037001a009405e82e309a605ac0ad80f5090e354c3bb4083806e003401885630361019e796806a805703c417b400d817a00dc0188003004a041c006808300560c3c42683511e65017e3548066805700ac0a28487091a022442c8039005a125c07f837b0b66047c068402b8056218c2a580bf0c621db414c805f161d020e19080e8805709ec041400d804a02f401b8031001a0c3c06983510bd60c844fb400d804a02f4083854b000600c416e82990c7e00dc006802b10c6162405f848d10b201be0378d74817f18fc3c0897b0b120cdc32b4089890e1234081802d10b100ae0068031028a00dc13d8381092e00e4560885308ee000a006c025017a041c2a5803105ba0a6431f8781143605ec3e38025020e02f42a5803105ba0a6431f803706e61f34003817b0e321dfc4b8801b028a1e0405f8691004a02f4083817b0a9618fc3c5899f0546024c184803700621b5c3bf897106e615f43288c7301820e0412785b304f6130c0e886a5020a235407b81a7001a00ac1688088818300dc0188351092e0d641bc80c100720f8413b40bf817e0ba2003c17b0f161b5c3bf89730a9608340034107818e02f401b8031004a0c844058107061e02f208cc3210029031e01b803101d202f401b803105ce00541848e52817b00dc05e80c70062043e1718f2e81d3020c0a28274818f00dc00180e90cb611cc29440bd806e00c401280bd01d2031c432823706a21002083c0d306a216ec1f3898a81131f2c0448958818f009405e80e910ca00c401b802d020e209c0a2810f023200b40a2854103c20e0472e8ca5018e16ca08cc4970072040c14f80c0821f00bc440817b0a9605e4087892d140a1dfc3c5800712e61b5c106410f805e22040bd814504f60e041968497179e00e437786f31582286c34a86ab11ae057451c4107828a0b9c26785ba81d300dc36040bd817a000c54c80e9006200dc1a98779000611cc43a81850b9200c401283070282034a074c031006e03a452e800281d30b9c0b185c7029a125a05ec003017a11cc48240bf86c209ec05f40cd84e607b2060c03700620d441ad8497007206da05ec037073902ee239847710b200ec4294037806e1de2041c37d070a052424b407f8cba196c1e8818280d70dcc08d4037806201ac171829d004a046403d8037010600cc03f8d090b5d020e5b38030806f01ac05d803717d2000a03dc10706fa0f4c1bf406b806e000c035840308ee0c7c46b406b806e000c05e8402806f0094041858d019a01ec01b8827064601ec035800300620b8c2398680806f01ac03d8003010617e4018865d006e030425a8a5c818303a408e84b8810701ac0188003004a03040928177025a020c191892c810710fc0878083061621a2087c54d021e0332096c2e30cba0464096887f08d211fc083837f06fa138c09e8684825b196c2be82e3166a11cc127803306fa047424b412580f601ac06080310df210fc185880e820f0d6c0928496818300c42b18b67009101ae03d8025020e01ac001831d10c6030404f410f8afa13ac1ad84970fc60f6a041c08305ba0d5c4c5828517a20192035c07b004a01ac083c58d128e202c066c17714f901ae018814500f6000c01280cd10c6041c43f810f00d602cc48140cd806201ec0a280cd06ae1102066c03100060094066810f10160934432410f8a6a05fc38c846f045a0c7c413891103560cfc368874515ee084c5ee40cd800602f4060c29b08e6140205ec00308e6010a03dc07b01771854018409f8646219203dc0250006073403d86f9128e027c0b58e9b00620b9c05d839b02ce27da05dc27f12f2125c05e409f804a073403d871b0df101ee018803505ce030c1408565039629c426b87a90c2500ee0168bc28063000c05d8a45017600c401d8003004a01ec3bc8947013e213a03dc003007602ec03d84c1039a274401a8473019901ee05d807b018200c2066c439014a367c0fb800a817b136c27640bb80f60c5c018407b821e000c096803b019a13040188133026e02ec57082e5006a02f42d181bd00f504de0188319025904ce18882a0825b00ec63e80310c6a213a06fc46f083903360018031004a00ec1a482a1013f386c0304031813e000c01886c10199031e06f80fe813f0554018407b828604dc0324031818e00ec03d809f00620c4c43280e59b8e341a04fc003019a031a03dc0c70076000c01280e502da0334260831b00f615f453382fd013d01ee17e807a813f04d4181884d013e12cc1d98c31040604b204fc02d013e2132072c0c7000600ec01282fd0a8a1624066807b8636299c2038e190f02286c03d40c7804a000c01d81cd08e610e40638dc70385031e459884f0642031c42784730872303c4fd84c101ca12cc1d98c3f0b82076c096c42d04510396016809e818f11cc21c88b3010e16240e68197140a1e0450d854500f700b4311403b8076204403d864f0006031c072843b062e062a072c0cd1021031e01d807b018e09b437c40c7807620440128545018e0bf440588f9014a203470c878114360392063c03b018e) (ReplayFast.packedGroup 6 0x286c4fb81ff004a112c11a8052809b2d9c02640bf804e00942a5800d02f60c8411b804b0dca22043738093136a02f60018025176e1e0450d84d481770034005844b02b607fc1cc80b50b0608ac05bc077008102d6006834680af015c4964089801a002c0ad81ff00a50166012854b0006174453e81cf1b5d014e006844b00a628641154057894e34fc1e54027804e000c02b800d0112209c32080250bf2151413780588113129c69f80210cbd015e01380890106015c05a80030c820034072884f0952101a05ac08300ae027e32781de80af000c041800d01de065445984a713b605f40c38057110a027c16f82c8813f21ac392877880af0034001866103fe17ac2d8825305f204840dd8e230b3a015c020408b86360da2044c083169e022c04480b5109d022e044829d062a027a044c00301de1042041c00d00f709cc155404d90ca129c69f8c930cbd011601280030c5628143c386c50efe26bc4b985450b12190400685d10a4e0454629403586aa16f2013c045006a013440882fd004e202a026c6f9011210a40228003006a003413d808300f6202c05b81270932129430d861718d61724026853115a10136001862b001a1dfc4d7830f101e013404540b7810609ec202800b03ca054c0ad81fb044608940da8040811300d40228089033e02dc6a9880a816f02241b986f90df6346c2b94089806a011437c800d10221524044880a810b23841aa82fe806b1be40068003004a04d431580850aca00d4120829707460e340b28535094218fc0b5877f1bb207aa042c045010a02d618d8572813f213c044c3210ae5021604286f90df6386c40a40858d421be203fc00d000604a4278837104960d0203dc3210105011637c86fb001a000c07781e7104e09ec0a882e7008a033406284f9070613fc094842f00ca091c12180410efa061c0f4860d044d004637c800d08e6241421c881b04f60b9c0c684450aba0ffc06685c702c605342f7850e801b00940068003124e0042035c36b10d5004603f807b011200441d78475029d0046044806b00f6004423b808480d70044044807b00fe11d4191818900d5022603d847701120ebc03f8011064605440ee408980f6004423a808880f701fc008846b00fe004405a807b013e04fa03dc01100f604fa05ac31f10a5027e008832300770b9c01d407b8022022403f8011072e027c0a8846d05ce2e3c3bc82e700060044320800d0bf20c7c03d885b135e02dc2bd85e6813f11cc044c31f10b10216191820680ff01fc0088319102101fe008831f064e0c6463e4011804a003400189270021007663e88108023004400180ef0ef202240b58658802300440428865000603bc427847708ea216425383af02a20f3a008c00301de0034012807f010a213c00e81e30022212c429808d89b2253a008c00d04b200940bb85f902961634725840f0f161e043b986d714360b0c0eb851705de004200ec08500fe007442c86e510c90076042880b000603bc427809f010a000c077880b109e214422f884d003a1de2008cd8b00221a7203fc00d00060094493808d00fe0214405809f8186212a046c00308de03bc00685f90296009404287af10a21de40898ad08113003438d8024810b00341a4802480ff000c077800d004a1634427817f02750076012800d00060cf41e6801d004a003429982950006193431b858d184a0f341b7879d0f4206b431486ab022d01ee012800d0a66000c2e887450ede08446d9403b828a00ea014c5c90cd61e9c2f0400d80f60c8c014800d00fe081c024408382560724202407f80f600a4006808300fe0b8c191822e810701ec03f8029001a0b84140832309d101fe3bc807b004a165c03f83190cc629f203fc00d00fe020c5a784388107000c21d836c80ff0034172807b00520c8c05a407b8052003403d80490dca24b203dc029000603bc0f3800d004a0544171807b0066029406280d700fe09241c789d480ff02941eb407b800600a437d80ef03ce009403d824900c101ee37d804500c30e3c657402980520c8c030800d08e60a7428e406180c20034239800301de10e440880a5031e071c4354061801a185400180ef18fa0032014c00d050e11cc014800d0872029c3278aa706320a0a018c9af12e214fa014c00d050e000c077800d11660234030400d801a00c401488630df6027a018c00d06460094014800301de213c43188650ef214d4315863f0f02286c00680311096030c40581771e6e12842be838d08e6216470e80fd089500c6012802900061de429a862b0c7e1e2c36b877f12e611bc018880b02ee06ac60d8af7094208340e983a704ae004471240318052000c237885b004a03bc3bc85350c5618fc3bf89af12e2073415c86ed16a21802014c31d001b00a4018800d10c600942cb864f0006051c03d89510632121c427838f10a6077423a885880f70094298853505da0fd421482a1071e0fdc091404f8bae1a8a021c16d004900a60068031064e000c01285970c5611cc42c802d008605dc2a58e3712a21e042438028808705144058015017500de1e4868c80630034431807f10c9003618f800d0ef200940bf800309420e343158e37060a07340778007006205143e682dd009e05d444c8a6f069622bc579890f06f60374238823900ca23547498085078900c601280030c5638dc3c08a1b186e))) (q (q (ReplayFast.packedGroup 6 0x226c326828f1df60a8a00ec001041200340878864802f0074001800b000a005c4278431001a000400b80030016001401281e70a8a0074427881115a21dfc013886b0be61cf4219887d1109009e001800b000a005c0f380250a8a2b443bf89af12e2000400e884f1022003439e88850e4a1804325847508da228401488a8802f009c000812b001a007400b80330df2002410d880a8067005c0018027000204ac006801d004a002c002854515a216243bf878112a226bc50d84870066202c01e830900ee16cc40788e101ba038c2c98101007e31aa019c025004e162400180010256003400e821900c6042442681691c8a214a00bc027000204ac00680170df209ec00480150709005e0018027000204ac006801d0016001401285450b1225442438017101600f418480770b66203c06e87d7042d005e01280270b1215140018ad10f02286c4a8849109121dfc4b88641000204ac00e800b000a0034084884b002e3914173832510a6300c5c740278002003404180a3104d0066095800d0031008644084af0256220432f8073078d007600680010006002c0028f2d0235005e0128d4f001a000c37e86ff0d8e080462885130b9a1a9c00b81588003000c012800b003a00042a5802110b20c840bd89050df6240c5db8781143637aa010c01d001600ca000c001001a002c00e807b10350076000800b001a00742a4804902960104000800d003a043c17181510d96197c1c2821d055100760008151004a00742a58021092a000c000862b001a010456889510efe15f44d78321061e218c42684f500960cb41a7842f094617241a0402180020084432846d001a216c0af8c930cb50086012801d0a96000c315863f0f02286c3c5899f00020544006809b02f608dc59885a71706220428a857d02be1edc1798c2c803b00740008025001a046402f401d8002000c0058005001a0094013816d001a0004034801d01360544001862b004a18fc373846d0efe0c1c0b589710f2a00d4413881d02be008432d403585ce09cc2dd832d0fae1bac3e5402782a2202c4f38162803b0544406801985ce058a000c003001600143dd889f087218ac012800110220074427809b0642079c2a28ad10efe1e2c3c0878712e626bc4cf873114361b1401a828d14760c1c691805508da2a2c454805b00a610dc02b8449009e144400c802680b7000c31586b880af10dc2248475071a05bc45040558006002c00280250872000400e884f0642079c2a28ad10f16267c04d8035060e0a346918a3b0f0e1b143c08a1b0efe26bc45987bb113e18ac243848b092603ac0278053086e024405580af11522aac7228ce280a700940b9800303021a0c1dc83bd0b9a099c62785fd00e20ad2027c28d135e25cc01285450006002c00287bb113e10e431585d11b5e06bc0278437055a024432480ad056e02bc0f887370ce5013e0128173001a000c0c083b90db60ef432481f3009d00d6001800b000a01d421c40018006002c00287bb113e10e4012854b0002213c04d832102f611d40f388a1176e1b9c3bf878b0f0221ac4b9899f14360a8c148829319b2255438e846d11520e9c05c8d550ab100060058003000a003401a85f902c20004001832f1d1d0136001802507721a0c1338c4f04c20ad2020c00311d2009201ac0250a96000c00580050f76227c21c862b001a01240f3863f0c821dfc3c08a1b19b20c3c442847508da22844548429006a21ac02083c1075213941e186c301960aa2020c97312e201e201ac2d907ca2bfc1af8198804f003400185d1035e0eb2005c035001a002c0e48d53009a009c327819112f9009e01a804d004e027c4274027840e002e0268035001a002c24c84a5033e0c3c61f82f31109002e026831b004e00d402680030c56009471b878114360154029854b1162022c006844f0cd20a940058025013207fc225838d0a2615f42c1822b04fa010202ac31b010d014e0128027009a16240018bb70efe1e1c4b986c500b21de2026c035000603bc45984a703ce009c4ed8bb70efe1e1c4b986c50cc214242be8058806b00d40ab404b8fae13d201ac00d16ce05440138003009600d4029804d00ba0c84431827b018a0e3c21481270c2e03cc1f64053809600345b38151004a0acc16e85a7046e218c0428080809b000c01a804b004e00942a5800d16ce054421d8ad10efe1e2c02e8973135e1b5c190886310a609ec062804d024e0fc4187884d04060b4c112816b0419013600681510006042c27a40358096054401381cd001a015c37d827b018a01341c784290932049c6528617041617242b082dd00690136006804b00ae054401381cd009a0b7402a805a809b012c006804d004a08dc006805702a2031437d8027039a009427a87d7085e13fc24c82d70345012e5b3804b06420cc402986e50096009c01285890a96000c2e183210bf202ec05a816b13ee003404c8094816b00942a5800312522b4204cc3d90d35025600681ff016a08ac05b82248097003402986e5075e000c01380250a9618ac0a8843b009a1f7c462817b046e2edc025877f0f161e0444089710dae286c37380930132025420f81a512aa1c5405e83950b161452044c0a518fd014e029800d017e013419883fb0015014e012800d017e01342c480270a96000c2e180bf004e00942a58003001a01340448ad10f02) (ReplayFast.packedGroup 6 0x24000848f00422d9c431827b10a6005440589f90b9d007615f8864802f0fec072875c802700344328c5f191100260048017113e004c17e8850802700640048439005a000c00b889f01de19040068d7d14ce004c40940178032002421c80b30012003c00e83150012005c15980010d1e037a00ec009001e005c00080030c56006421c8025003e14d431f877f12e626bc0168d7d08de216c05c8b13003a0e8c581401f8012005c00080190872003407d855508de000200ec0030c82000454684b710b6131456a40178032002421c80b3002e00943bc85350012003c00080030c56006421c863f00de254200bc0250ef214d4004800f0002000c315800d0b0a165400b868f1c6e1dfc3c589730dae007c00e83030d2500764b98003135e06a400080250666306c7108c1504ba132200bc009001e00942c487790a6a000c000862b0df2005c31f877f12e626bc17e828308ee00942ca85850afa000c3158001001a228412285c9081613246f040178006002400780250b121be42be8779000218ac0068017003a299c09a878310961dfc19989af094617243098565080500760048019087200040068283109e029c02340178012033c408400f800603bc45940098032002445c80b3001223140178003004a00243bc8535001e04bc6a7400f804a0024001864100261de429a862b0afa162437c800f01da1692007c0090026204c00c88b9001a003c0168036802721b4001862b004a006445c83870716152c725877f0f02266c50d828d0a3221440b58232801f04e40a485b30fae01940fe802b0451002601780290ef2003c0018633001a00940a2802d0a6a002403380170046004c14688270c7e0b9c2dd877f065a17540684017801a009a009c0030c82009429a800d028a00b42a0863306e60a3431f877f12e2266c00d8309008a1be40098de70076394a009c00d04f6009400080030c7e1e044bd877f135e25c42378145005a150400c848707662544321857d0b2a004c2dd832d057a0fbc04781b280270034407801d18d500263bc800f001a00940048881057e392c003886480131de4016800d06e600c4004801309ca005a018c0030c660dcc012817b1c6e29f400385890f990076101869b033a0892007c00d00320004001802510ea051400e8e4b065e001c009890310b2223c13d80a105c6066c00787d6805f0034017402981660064006854e804f03344064023805a202c01d89c68043000c01285451ce5007600c800d019a206a00cc4730001005e00686ce801700340128cfd01a5002642582e30b5d001642d8a6f01a50006000800b000a00341d58025002e152c000800b000a10e409588b9001a000c004890515a21dfc3c08787061225cc4d78a1b0d8a216417185490062134c345816b12a20164628848707d6008c145887508f6180200bc00b000a206c0008019087100260008208800b000c0108001028e002401280170a9618ac0058005001a38dc00e8951090e009c42780a101fe03642318885004a000c3158e370a962544013884f09121e0450d81710c8225ec3ea877f135e1bdc4b885150006190444f816b09a60b6443583390c9633342b7821503e9007601080030c9e002c00280091e360024001800b000a00a4000801c8053000400480030016001442780a1004a00842c285890c8218ac00b8e370f0225ec3ea877f135e1bdc4b8889f110a11b40358339090a000c325860108fa00340018a830c9622ec66640218002002400b8003001600140f388b3095e003439e88850222213c147802502f6000c2a58bb70f161e044cf8a1b1556365c22382a2803b003439e4009800204ac01280170a96000c0058005001a00743278ad10efe26bc01080090066076401483d5007900ce00180010256003431584f500960cb42178b43098a141a014c04910c50026010801d000204ac006802900122faa014c00d0016000409580210062000c01280170a962b443bf89af000a00a4431827b005e1f3432586010b9213142ad842906b900c6171853b009100a642685431131008601280170a96000c00e8ad10b12254401384870f02286c3c386c50efe25cc02c8001025600340108023011a0dd2011c0a1020600e42af40218006002c0028001002e00942a5801d0c822b444d587870d8a1e044bd87d50b1218ac50d8d4f02e22544244802700421dfc4b98059058226bc4b880230f5e212c02686ed015e216c01883748047000c0008017004a152c00e8ad10f02162450d895105c6134c0b584430e3d008600680210045009e3c08a1b0a96110c6cb4021801a000c36e82010b9a15c412881f2803b0004095800d003a009c496802104f6064c0258ac1195d009e00e8001001a1bec257865f0b52057c5c24021803a0004006892d04f601f40178021024e01fc2838429195d008600e806112590076000812b004a005c2a58003001600140068bb70efe1e2c3c08971143600740bd80b118a2009c17585a700360084012817b133e00340018b31021a0a3404b809d06521bf437f896b0dba069407c40278006000400b8025176e1e043c5801d143605ec058854b18a2267c3bf89710256003401384af0cbe00bc2be801b0aee05c46cb8c2b05460e4404980970772040c07f8479043e039c090807c804f000c00b8025176e1e043c5801d143605ec2a5899f0c56)) (q (ReplayFast.packedGroup 4 0x3272000c019000a1f2421c8001000618ac0128009001a11bc007801b0ef214d431f877f0f0e001c4b989af0d8a004440d8daf0bf21744089827305ce06840d6823f1ac20e6c2bf858b02d60b34373400f803210e4006885905c63c4a002c015000a004c427801d00120c84007401381aa0002002c015004a002400680050017142c11b4005801a022416e80010006002400280130a160a6c00588630c9a005c74d80030b560092002c08900023a6c04480250012115c1878004802f00040448ddc802b005400b801b1166007600686c080370c840044017802a00041168015002e000c31580251c6e001c3bc4017802a00041168015002e0004001862b004a003423787790a6a18fc3bf8971003609b437c84770225005e004800d0642209c13983070ee2226a00ac015109e029400684e4802b000c3158025003a005471b877f12e61de45b38003004a212c14d8af110c50056006801d0002000c3158025002a005c3d7884b0536202c021846f10c609cc31f80510efe25cc0e281131b5e18941d781a1065a02a40f785bb0192271a00ec001000618ac004800d004a0074247847708de2d9c3d7884b003e152c71b89510efe1e2c3c485850b2a25cc36b87410ef2306c6ad81ab09920e9c2ed8e210e3a0d140e0813109de01c4036401f801a) (q (ReplayFast.packedGroup 2 0xe1c44f8003000e2144061881302f608dc25085b6800f0b5422c873a8007006400280011172227c1c38389000618ac012886d16ce214400388130ef214d431f877f12e603b46aa855d1185001e2a58e4b02f62062002c00300120c6c0774001801200640068025000a10e400088750016006400688590d86) (ReplayFast.packedGroup 0 0x7d30012003401280050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2305422 : (runProg 6 (evenMask 217) (s2305422,get4 s2305422 0) p2305422).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  intro h28 h30 h44 h58 h60 h64 h66 h73 h76 h113 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u49 := (R u113 Z2488 113)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2305422 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3975,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1056,(R u101 Z1941 101),(R Z2884 u64 64)⟩,⟨⟨(R u71 Z368 71),Z4048,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1226,(R u101 Z2311 101),Z3317⟩,⟨⟨(R Z702 u94 94),Z4135,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u30 Z1503 30),(R u121 (R u113 Z2516 113) 121),Z3604⟩,⟨Z884,(R (R Z1656 u94 94) u128 128),Z2755,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3993,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1121,Z2048,(R u57 Z2922 57)⟩,⟨⟨(R u76 Z478 76),Z4067,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u30 Z1305 30),Z2362,Z3384⟩,⟨⟨(R u71 Z745 71),Z4154,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u30 Z1519 30),(R Z2615 u49 49),Z3665⟩,⟨Z917,(R (R Z1763 u66 66) u97 97),Z2783,Z3884⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4011,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R u71 Z1167 71),Z2126,(R u57 Z3106 57)⟩,⟨⟨(R u76 Z575 76),Z4093,(R u76 Z575 76),(R u76 Z575 76)⟩,(R Z1366 u28 28),Z2380,Z3472⟩,⟨Z794,Z1569,(R u60 Z2656 60),Z3762⟩,⟨Z954,(R Z1868 u108 108),Z2802,Z3916⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4029,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1201,Z2214,(R (R (R Z3209 u94 94) u122 122) u125 125)⟩,⟨⟨Z635,Z4117,Z635,Z635⟩,Z1431,Z2420,Z3545⟩,⟨(R u65 Z843 65),Z1592,Z2686,Z3816⟩,⟨Z1005,(R u101 Z1901 101),Z2833,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3980,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1067,(R u37 (R u7 Z1973 7) 37),Z2889⟩,⟨⟨(R u1 Z389 1),Z4053,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1231,Z2335,Z3324⟩,⟨⟨(R u7 Z713 7),Z4140,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u30 Z1507 30),(R u121 (R u113 Z2529 113) 121),Z3614⟩,⟨Z892,(R u37 (R u1 Z1672 1) 37),Z2764,Z3863⟩⟩,⟨⟨⟨Z141,Z3998,Z141,Z141⟩,(R Z1126 u94 94),Z2054,(R (R u57 (R Z2929 u49 49) 57) u58 58)⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4071,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R (R Z1336 u89 89) u94 94) u122 122),Z2368,Z3390⟩,⟨⟨(R u71 Z751 71),Z4160,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u30 Z1524 30),(R u113 Z2623 113),Z3691⟩,⟨Z924,Z1799,Z2790,Z3900⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4016,(R u7 Z306 7),(R u7 Z306 7)⟩,(R u71 Z1174 71),(R Z2142 u58 58),(R u57 Z3116 57)⟩,⟨⟨(R u76 Z583 76),Z4104,(R u76 Z583 76),(R u76 Z583 76)⟩,(R Z1388 u89 89),Z2388,Z3500⟩,⟨Z798,Z1577,(R u60 Z2661 60),Z3778⟩,⟨Z966,(R u37 Z1874 37),Z2806,Z3921⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4034,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1210,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3226⟩,⟨⟨Z652,Z4121,Z652,Z652⟩,(R Z1442 u124 124),Z2434,Z3568⟩,⟨(R u113 (R u65 Z856 65) 113),Z1598,(R Z2695 u124 124),Z3823⟩,⟨Z1018,(R u37 Z1908 37),Z2841,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u30 Z1087 30),(R u101 (R u71 Z1999 71) 101),(R Z2906 u128 128)⟩,⟨⟨Z410,Z4057,Z410,Z410⟩,(R u57 Z1244 57),Z2346,Z3331⟩,⟨⟨(R u7 Z722 7),Z4145,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u30 Z1511 30),Z2560,Z3635⟩,⟨Z899,Z1729,Z2768,Z3873⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4002,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u7 Z1139 7),Z2060,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨Z512,Z4075,Z512,Z512⟩,(R (R Z1340 u94 94) u122 122),Z2372,Z3425⟩,⟨⟨Z773,Z4167,Z773,Z773⟩,Z1557,Z2647,Z3708⟩,⟨Z938,Z1822,Z2794,Z3904⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4020,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1189,(R (R (R Z2167 u105 105) u108 108) u122 122),(R u30 Z3167 30)⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z4108,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,(R Z1392 u123 123),Z2401,Z3508⟩,⟨(R u76 Z803 76),Z1583,(R u60 Z2665 60),Z3786⟩,⟨(R Z992 u28 28),(R u37 Z1882 37),Z2811,Z3925⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4039,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1217,(R u60 (R u44 Z2231 44) 60),(R Z3234 u64 64)⟩,⟨⟨Z680,Z4125,Z680,Z680⟩,(R (R Z1494 u89 89) u94 94),Z2463,Z3575⟩,⟨Z868,Z1605,(R Z2722 u49 49),Z3827⟩,⟨Z1022,(R u101 Z1932 101),Z2853,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3989,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1112,Z2025,(R Z2910 u128 128)⟩,⟨⟨Z457,Z4061,Z457,Z457⟩,(R u57 Z1251 57),Z2356,Z3352⟩,⟨⟨(R u71 Z736 71),Z4149,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u30 Z1515 30),(R (R Z2565 u49 49) u58 58),Z3645⟩,⟨Z908,Z1749,Z2777,Z3880⟩⟩,⟨⟨⟨Z287,Z4007,Z287,Z287⟩,(R u71 Z1158 71),Z2086,(R u57 Z3013 57)⟩,⟨⟨(R u76 Z529 76),Z4085,(R u76 Z529 76),(R u76 Z529 76)⟩,(R Z1362 u28 28),Z2376,Z3445⟩,⟨Z787,Z1564,Z2651,Z3754⟩,⟨Z947,Z1851,Z2798,Z3908⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4025,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1195,(R u44 Z2175 44),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩,⟨⟨Z599,Z4113,Z599,Z599⟩,(R u76 Z1423 76),Z2412,Z3519⟩,⟨(R u1 Z817 1),Z1588,Z2679,Z3801⟩,⟨Z997,(R u101 Z1891 101),Z2821,Z3930⟩⟩,⟨⟨⟨(R u71 Z364 71),Z4043,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1222,Z2276,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z689,Z4131,Z689,Z689⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z2484 u108 108) u128 128),Z3598⟩,⟨Z878,Z1637,(R u101 Z2742 101),Z3833⟩,⟨(R Z1049 u5 5),(R u101 Z1937 101),Z2859,Z3971⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3976,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1058,Z1958,(R Z2885 u64 64)⟩,⟨⟨(R u71 Z369 71),Z4049,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1227,(R u101 Z2317 101),Z3319⟩,⟨⟨(R Z704 u94 94),Z4136,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u30 Z1504 30),(R u121 (R u113 Z2519 113) 121),Z3609⟩,⟨Z885,(R Z1657 u128 128),Z2757,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3994,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1123 u94 94),Z2051,(R u57 Z2924 57)⟩,⟨⟨(R u76 Z479 76),Z4068,(R u76 Z479 76),(R u76 Z479 76)⟩,(R (R Z1312 u28 28) u58 58),Z2365,Z3385⟩,⟨⟨(R u71 Z746 71),Z4156,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u30 Z1520 30),(R Z2616 u49 49),Z3666⟩,⟨Z918,Z1765,Z2784,Z3897⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z4012,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,(R u71 Z1169 71),(R u44 Z2128 44),(R u57 Z3110 57)⟩,⟨⟨(R u76 Z577 76),Z4095,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1372,Z2381,Z3475⟩,⟨(R u76 Z795 76),Z1571,Z2657,Z3763⟩,⟨Z958,(R Z1869 u108 108),Z2803,Z3918⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4030,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1202,(R (R (R Z2217 u105 105) u108 108) u123 123),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨Z641,Z4118,Z641,Z641⟩,(R u76 Z1432 76),Z2427,Z3551⟩,⟨(R u113 (R u65 Z847 65) 113),Z1594,Z2689,Z3820⟩,⟨Z1008,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2834,Z3938⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z3981,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1974 7) 37),Z2895⟩,⟨⟨(R u1 Z396 1),Z4054,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1233,Z2336,Z3325⟩,⟨⟨(R u7 Z714 7),Z4141,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u30 Z1508 30),(R u121 (R u113 Z2532 113) 121),Z3616⟩,⟨Z894,(R u37 (R u1 Z1677 1) 37),Z2765,Z3864⟩⟩,⟨⟨⟨Z160,Z3999,Z160,Z160⟩,(R Z1127 u94 94),Z2055,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z493,Z4072,Z493,Z493⟩,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2369,Z3403⟩,⟨⟨Z758,Z4161,Z758,Z758⟩,(R u30 Z1525 30),(R u113 Z2632 113),Z3692⟩,⟨Z926,(R Z1814 u97 97),Z2791,Z3901⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4017,(R u7 Z314 7),(R u7 Z314 7)⟩,(R u71 Z1175 71),(R (R (R Z2164 u105 105) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u76 Z586 76),Z4105,(R u76 Z586 76),(R u76 Z586 76)⟩,(R (R Z1389 u89 89) u123 123),Z2392,Z3501⟩,⟨Z800,Z1580,(R u60 Z2662 60),Z3780⟩,⟨Z969,(R u37 Z1875 37),Z2807,Z3922⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4035,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1212,(R (R Z2222 u105 105) u123 123),Z3231⟩,⟨⟨(R u30 Z662 30),Z4122,(R u30 Z662 30),(R u30 Z662 30)⟩,Z1447,Z2435,Z3570⟩,⟨Z864,Z1600,(R Z2697 u124 124),Z3824⟩,⟨Z1019,(R u37 Z1910 37),Z2843,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3985,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u30 Z1091 30),(R u101 (R u71 Z2000 71) 101),(R Z2907 u128 128)⟩,⟨⟨Z440,Z4058,Z440,Z440⟩,(R u57 Z1245 57),Z2347,Z3333⟩,⟨⟨(R u7 Z723 7),Z4146,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u30 Z1512 30),(R (R Z2562 u49 49) u58 58),Z3639⟩,⟨Z901,Z1732,Z2769,Z3874⟩⟩,⟨⟨⟨Z186,Z4003,Z186,Z186⟩,(R u7 Z1146 7),(R u57 Z2067 57),(R u57 Z3010 57)⟩,⟨⟨(R Z515 u12 12),Z4077,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1341,Z2373,Z3427⟩,⟨Z774,Z1560,Z2648,Z3746⟩,⟨Z940,Z1831,Z2795,Z3905⟩⟩,⟨⟨⟨(R u71 Z319 71),Z4022,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1191,(R (R Z2168 u105 105) u122 122),(R u30 Z3168 30)⟩,⟨⟨(R (R u76 Z596 76) u108 108),Z4109,(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,(R (R Z1393 u89 89) u123 123),Z2404,Z3509⟩,⟨Z804,Z1584,Z2666,Z3787⟩,⟨(R Z994 u28 28),(R u37 Z1885 37),Z2813,Z3926⟩⟩,⟨⟨⟨(R u71 Z361 71),Z4040,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1219,(R u60 (R u44 Z2235 44) 60),(R Z3235 u64 64)⟩,⟨⟨Z683,Z4128,Z683,Z683⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2465,Z3577⟩,⟨Z873,Z1606,(R u101 Z2729 101),Z3828⟩,⟨(R Z1044 u5 5),(R u101 Z1933 101),Z2855,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3990,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1114,Z2028,(R Z2911 u128 128)⟩,⟨⟨Z459,Z4063,Z459,Z459⟩,(R u57 Z1254 57),Z2358,Z3353⟩,⟨⟨(R u71 Z739 71),Z4151,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u30 Z1516 30),(R Z2567 u58 58),Z3649⟩,⟨(R Z913 u66 66),Z1752,Z2778,Z3881⟩⟩,⟨⟨⟨Z288,Z4008,Z288,Z288⟩,(R u71 Z1161 71),Z2117,(R u57 Z3014 57)⟩,⟨⟨(R Z545 u73 73),Z4087,(R Z545 u73 73),(R Z545 u73 73)⟩,(R Z1363 u28 28),Z2377,Z3469⟩,⟨Z788,Z1565,(R u60 Z2652 60),Z3756⟩,⟨Z948,Z1857,Z2799,Z3909⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4026,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1197,Z2183,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨(R Z621 u5 5),Z4114,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1425,Z2414,Z3521⟩,⟨(R u1 Z823 1),Z1589,Z2680,Z3803⟩,⟨Z1000,(R u101 Z1892 101),Z2824,Z3931⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4044,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1223,(R u37 Z2278 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z696,Z4132,Z696,Z696⟩,(R (R Z1499 u89 89) u125 125),(R Z2485 u128 128),Z3599⟩,⟨Z879,(R Z1653 u94 94),(R u113 (R u101 Z2745 101) 113),Z3835⟩,⟨Z1050,(R u101 Z1938 101),Z2863,Z3972⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3978,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1060,(R u37 (R u7 Z1962 7) 37),Z2886⟩,⟨⟨(R u71 Z370 71),Z4050,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1228,(R (R Z2325 u105 105) u125 125),Z3321⟩,⟨⟨Z705,Z4138,Z705,Z705⟩,(R u30 Z1505 30),(R u121 (R u113 Z2523 113) 121),Z3610⟩,⟨Z889,(R (R Z1658 u94 94) u128 128),Z2758,Z3861⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3995,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1124 u94 94),Z2052,(R u57 Z2925 57)⟩,⟨⟨(R u76 Z482 76),Z4069,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1328,Z2366,Z3386⟩,⟨⟨(R u71 Z748 71),Z4157,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u30 Z1521 30),(R Z2618 u49 49),Z3668⟩,⟨Z919,Z1773,Z2786,Z3898⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4013,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u71 Z1171 71),(R u44 Z2130 44),(R u57 Z3111 57)⟩,⟨⟨(R u76 Z578 76),Z4099,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1373,Z2382,Z3486⟩,⟨(R u76 Z796 76),Z1572,(R u60 Z2658 60),Z3775⟩,⟨Z961,(R Z1870 u108 108),Z2804,Z3919⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4032,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1203,(R (R Z2218 u105 105) u108 108),Z3211⟩,⟨⟨(R (R Z647 u69 69) u73 73),Z4119,(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R u76 Z1434 76),Z2430,Z3563⟩,⟨(R u65 Z849 65),Z1595,Z2692,Z3821⟩,⟨Z1011,Z1905,Z2837,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1075 u69 69),(R u101 (R u71 Z1988 71) 101),Z2897⟩,⟨⟨(R u1 Z398 1),Z4055,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1239 57),Z2341,Z3327⟩,⟨⟨(R u7 Z716 7),Z4142,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u30 Z1509 30),(R u113 (R Z2537 u97 97) 113),Z3619⟩,⟨Z895,Z1712,Z2766,Z3866⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4000,(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1128 u94 94),Z2056,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z505,Z4073,Z505,Z505⟩,(R (R Z1338 u89 89) u122 122),Z2370,Z3412⟩,⟨⟨Z761,Z4163,Z761,Z761⟩,Z1553,(R u113 Z2636 113),Z3696⟩,⟨Z932,(R Z1817 u97 97),Z2792,Z3902⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4018,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1177,(R (R Z2165 u105 105) u108 108),(R u57 Z3118 57)⟩,⟨⟨(R u76 Z593 76),Z4106,(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z1390 u89 89) u123 123),Z2394,Z3505⟩,⟨(R u76 Z801 76),Z1581,Z2663,Z3783⟩,⟨Z970,(R u37 Z1879 37),Z2808,Z3923⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4036,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1213,(R u60 (R u44 Z2226 44) 60),(R Z3232 u64 64)⟩,⟨⟨(R u30 Z664 30),Z4123,(R u30 Z664 30),(R u30 Z664 30)⟩,Z1473,(R u44 Z2453 44),Z3572⟩,⟨Z865,Z1603,(R u37 Z2703 37),Z3825⟩,⟨Z1020,(R u37 Z1911 37),Z2847,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3987,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u30 Z1094 30),Z2011,Z2908⟩,⟨⟨Z446,Z4059,Z446,Z446⟩,(R u57 Z1248 57),Z2348,Z3335⟩,⟨⟨(R u7 Z725 7),Z4147,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u30 Z1513 30),(R (R Z2563 u49 49) u58 58),Z3641⟩,⟨Z903,Z1734,Z2770,Z3875⟩⟩,⟨⟨⟨(R u76 Z187 76),Z4005,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u7 Z1148 7),(R u57 Z2070 57),(R u57 Z3011 57)⟩,⟨⟨(R u76 Z525 76),Z4078,(R u76 Z525 76),(R u76 Z525 76)⟩,Z1355,Z2374,Z3430⟩,⟨(R Z780 u12 12),Z1562,(R u60 Z2649 60),Z3750⟩,⟨Z943,Z1845,Z2796,Z3906⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4023,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1193,(R (R Z2169 u108 108) u122 122),(R u30 Z3178 30)⟩,⟨⟨(R (R u76 Z597 76) u108 108),Z4110,(R (R u76 Z597 76) u108 108),(R (R u76 Z597 76) u108 108)⟩,Z1421,Z2409,Z3512⟩,⟨Z811,Z1585,(R u60 Z2667 60),Z3789⟩,⟨(R Z995 u28 28),(R u37 (R Z1888 u5 5) 37),Z2815,Z3927⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4041,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1220,(R u60 (R u44 Z2237 44) 60),(R Z3236 u64 64)⟩,⟨⟨Z685,Z4129,Z685,Z685⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R Z2482 u108 108) u128 128),Z3579⟩,⟨Z875,(R u30 Z1608 30),(R u113 (R u101 Z2732 101) 113),Z3829⟩,⟨(R Z1046 u5 5),(R u101 Z1934 101),Z2856,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3991,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1115,Z2031,(R u57 Z2919 57)⟩,⟨⟨Z460,Z4064,Z460,Z460⟩,Z1288,Z2359,Z3359⟩,⟨⟨(R u71 Z740 71),Z4152,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u30 Z1517 30),(R u113 Z2568 113),Z3651⟩,⟨(R Z914 u66 66),Z1755,Z2780,Z3882⟩⟩,⟨⟨⟨Z289,Z4009,Z289,Z289⟩,(R u71 Z1163 71),(R u44 Z2121 44),(R u57 Z3015 57)⟩,⟨⟨(R u76 Z573 76),Z4089,(R u76 Z573 76),(R u76 Z573 76)⟩,(R Z1364 u28 28),Z2378,Z3470⟩,⟨(R u76 Z790 76),Z1566,Z2653,Z3757⟩,⟨Z950,(R Z1865 u108 108),Z2800,Z3910⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4027,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1199,Z2185,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128)⟩,⟨⟨Z628,Z4115,Z628,Z628⟩,(R u76 Z1426 76),Z2415,Z3522⟩,⟨(R Z833 u49 49),Z1590,Z2683,Z3805⟩,⟨Z1001,(R u101 Z1895 101),Z2829,Z3932⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4045,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1224,(R u37 Z2291 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R Z699 u94 94),Z4133,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u30 Z1501 30),(R (R Z2486 u108 108) u128 128),Z3601⟩,⟨Z880,(R (R Z1654 u94 94) u128 128),Z2753,Z3854⟩,⟨Z1051,(R u101 Z1939 101),(R Z2880 u64 64),Z3973⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3979,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1064,(R u37 (R u7 Z1971 7) 37),Z2888⟩,⟨⟨Z386,Z4051,Z386,Z386⟩,Z1229,Z2329,Z3322⟩,⟨⟨(R u7 Z710 7),Z4139,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u30 Z1506 30),(R u121 (R u113 Z2525 113) 121),Z3613⟩,⟨Z891,(R u37 (R u1 Z1666 1) 37),Z2760,Z3862⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3997,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1125,Z2053,(R u57 Z2928 57)⟩,⟨⟨Z485,Z4070,Z485,Z485⟩,(R (R Z1335 u89 89) u94 94),Z2367,Z3388⟩,⟨⟨(R u71 Z749 71),Z4158,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u30 Z1522 30),Z2619,Z3670⟩,⟨Z922,Z1787,Z2788,Z3899⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4015,(R u7 Z305 7),(R u7 Z305 7)⟩,(R u71 Z1172 71),(R u44 Z2132 44),(R u57 Z3112 57)⟩,⟨⟨(R u76 Z580 76),Z4103,(R u76 Z580 76),(R u76 Z580 76)⟩,Z1384,Z2385,Z3491⟩,⟨(R u76 Z797 76),Z1574,Z2660,Z3776⟩,⟨Z964,(R u37 Z1873 37),Z2805,Z3920⟩⟩,⟨⟨⟨Z334,Z4033,Z334,Z334⟩,Z1209,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3225⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4120,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R u76 Z1437 76),Z2432,Z3564⟩,⟨(R u113 (R u65 Z853 65) 113),Z1597,(R Z2694 u124 124),Z3822⟩,⟨Z1017,(R u37 Z1906 37),Z2839,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3983,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1076,(R u101 (R u71 Z1997 71) 101),Z2901⟩,⟨⟨(R u1 Z402 1),Z4056,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1242 57),Z2345,Z3328⟩,⟨⟨(R u7 Z720 7),Z4143,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u30 Z1510 30),Z2541,Z3620⟩,⟨Z897,Z1726,Z2767,Z3868⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4001,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u7 Z1137 7),Z2057,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨Z509,Z4074,Z509,Z509⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2371,Z3424⟩,⟨⟨Z772,Z4164,Z772,Z772⟩,Z1554,(R Z2645 u123 123),Z3701⟩,⟨Z935,Z1818,Z2793,Z3903⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4019,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1182,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3158⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4107,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,(R (R Z1391 u89 89) u123 123),Z2398,Z3506⟩,⟨(R u76 Z802 76),Z1582,(R u60 Z2664 60),Z3784⟩,⟨Z971,(R u37 Z1880 37),Z2810,Z3924⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4038,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1215,(R u60 (R u44 Z2229 44) 60),(R Z3233 u64 64)⟩,⟨⟨(R u30 Z668 30),Z4124,(R u30 Z668 30),(R u30 Z668 30)⟩,Z1487,(R Z2459 u64 64),Z3574⟩,⟨Z866,Z1604,(R u37 Z2716 37),Z3826⟩,⟨Z1021,(R u37 Z1913 37),Z2850,Z3965⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3988,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1105,Z2023,(R Z2909 u128 128)⟩,⟨⟨Z450,Z4060,Z450,Z450⟩,(R u57 Z1250 57),Z2351,Z3339⟩,⟨⟨(R u71 Z733 71),Z4148,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u30 Z1514 30),(R Z2564 u49 49),Z3644⟩,⟨Z905,Z1735,Z2771,Z3876⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4006,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u7 Z1149 7),(R u57 Z2074 57),(R u57 Z3012 57)⟩,⟨⟨(R u76 Z526 76),Z4082,(R u76 Z526 76),(R u76 Z526 76)⟩,Z1358,Z2375,Z3443⟩,⟨(R u76 Z785 76),Z1563,Z2650,Z3752⟩,⟨Z945,Z1848,Z2797,Z3907⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4024,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1194,Z2170,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R (R u76 Z598 76) u108 108),Z4112,(R (R u76 Z598 76) u108 108),(R (R u76 Z598 76) u108 108)⟩,Z1422,Z2411,Z3515⟩,⟨(R u1 Z814 1),Z1586,Z2674,Z3792⟩,⟨(R Z996 u28 28),(R u101 Z1889 101),Z2817,Z3928⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4042,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1221,(R u60 (R u44 Z2240 44) 60),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z687,Z4130,Z687,Z687⟩,(R (R Z1497 u94 94) u125 125),(R Z2483 u108 108),Z3589⟩,⟨Z877,(R (R Z1631 u28 28) u64 64),(R u101 Z2736 101),Z3830⟩,⟨(R Z1047 u5 5),(R u101 Z1936 101),Z2858,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3992,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1118,Z2033,(R u57 Z2921 57)⟩,⟨⟨(R Z462 u12 12),Z4065,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u30 Z1293 30),Z2361,Z3382⟩,⟨⟨(R u71 Z742 71),Z4153,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u30 Z1518 30),Z2594,Z3663⟩,⟨(R Z915 u66 66),(R (R Z1761 u66 66) u97 97),Z2781,Z3883⟩⟩,⟨⟨⟨Z293,Z4010,Z293,Z293⟩,(R u71 Z1165 71),Z2124,(R (R u60 (R (R Z3074 u28 28) u58 58) 60) u64 64)⟩,⟨⟨(R u76 Z574 76),Z4091,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1365 u28 28),Z2379,Z3471⟩,⟨(R u76 Z791 76),Z1568,Z2654,Z3760⟩,⟨Z952,(R Z1866 u108 108),Z2801,Z3913⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4028,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1200,Z2188,(R (R (R Z3208 u94 94) u125 125) u128 128)⟩,⟨⟨Z629,Z4116,Z629,Z629⟩,(R u76 Z1428 76),Z2418,Z3524⟩,⟨(R u65 Z840 65),Z1591,Z2685,Z3811⟩,⟨Z1002,(R u101 Z1896 101),Z2832,Z3935⟩⟩,⟨⟨⟨(R u71 Z367 71),Z4046,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1225,(R u101 Z2304 101),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R Z701 u94 94),Z4134,(R Z701 u94 94),(R Z701 u94 94)⟩,(R u30 Z1502 30),(R (R Z2487 u108 108) u128 128),Z3602⟩,⟨Z882,(R (R Z1655 u94 94) u128 128),Z2754,Z3858⟩,⟨Z1054,(R u101 Z1940 101),(R Z2881 u64 64),Z3974⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2305422 ok2305422)
