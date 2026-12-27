import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2478501 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375385) (lf 57349) (lf 57349)) (node (lf 12013854883) (lf 125355869110316) (lf 12013854883) (lf 12013854883)) (lf 4362592305) (lf 1013431976714698912)) (node (node (lf 1433759) (lf 3260747) (lf 1433759) (lf 1433759)) (node (lf 59927477723173) (lf 15436636262) (lf 59927477723173) (lf 59927477723173)) (lf 5436448837) (lf 62129722662989)) (node (node (lf 118208171548823) (lf 3359091) (lf 118208171548823) (lf 118208171548823)) (node (lf 8855301943827497320592) (lf 16644882534) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 119311307415701) (lf 1085498367919390896)) (node (node (lf 8117414157133615939724) (lf 102264782405656) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 35738221912093) (lf 68725718556701) (lf 1711436586065690716))) (node (node (node (lf 4630683653) (lf 3391779) (lf 4630683653) (lf 4630683653)) (node (lf 56628540137507) (lf 125356540198966) (lf 56628540137507) (lf 56628540137507)) (lf 680003) (lf 1933541)) (node (node (lf 11879456905) (lf 3359063) (lf 11879456905) (lf 11879456905)) (node (lf 7449468971) (lf 16107044936) (lf 7449468971) (lf 7449468971)) (lf 909391) (lf 132507057823949)) (node (node (lf 2214797333) (lf 3383707) (lf 2214797333) (lf 2214797333)) (lf 1540274) (lf 8191327264458147414166) (lf 2023603)) (node (node (lf 14966595743) (lf 92369446043676) (lf 14966595743) (lf 14966595743)) (lf 139101174472861) (lf 139103053717661) (lf 14093884496544902398014))) (node (node (node (lf 40133852209157) (lf 3424567) (lf 40133852209157) (lf 40133852209157)) (node (lf 1384489) (lf 126456320278586) (lf 1384489) (lf 1384489)) (lf 97926681115943859833552900) (lf 62129454243941)) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (node (lf 26941189365801) (lf 2031823) (lf 26941189365801) (lf 26941189365801)) (lf 101553901350691461298487312) (lf 62129856897071)) (node (node (lf 972865490711117960) (lf 12483354682) (lf 972865490711117960) (lf 972865490711117960)) (lf 1107989974220161174) (lf 1008925627905638552) (lf 17114783975)) (node (node (lf 35736342732817) (lf 16644276252) (lf 35736342732817) (lf 35736342732817)) (lf 34638576148527) (lf 105784551419033653416149022) (lf 3219847))) (node (node (node (lf 9887797112474236461060) (lf 3408193) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 32438747488291) (lf 16644571200) (lf 32438747488291) (lf 32438747488291)) (lf 12101532530700077006856) (lf 109412288176133265261609002)) (node (node (lf 10537345173) (lf 3457387) (lf 10537345173) (lf 10537345173)) (node (lf 132503030849709) (lf 131955757547606) (lf 132503030849709) (lf 132503030849709)) (lf 14295916691) (lf 1974385)) (node (node (lf 981886983952621714) (lf 15301640199) (lf 981886983952621714) (lf 981886983952621714)) (lf 94905178115550791936065562) (lf 9224371956933029675162) (lf 8523833451)) (node (node (lf 123705863938193) (lf 126455112319016) (lf 123705863938193) (lf 123705863938193)) (lf 140200686117039) (lf 1585320401457348640) (lf 3326217)))) (node (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 55528357404707) (lf 138550008840236) (lf 55528357404707) (lf 55528357404707)) (lf 11806208975238779502624) (lf 7181475939)) (node (node (lf 1187857) (lf 3457357) (lf 1187857) (lf 1187857)) (node (lf 90673421238057828838834188) (lf 2031811) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 100344827939109294114897932) (lf 62129722466349)) (node (node (lf 118209782210711) (lf 3252619) (lf 118209782210711) (lf 118209782210711)) (node (lf 3959840787) (lf 138554572243056) (lf 3959840787) (lf 3959840787)) (lf 972894631594852500) (lf 974947)) (node (node (lf 4228128799) (lf 10201137176) (lf 4228128799) (lf 4228128799)) (lf 12953559227) (lf 123709890977949) (lf 1711436585126035516))) (node (node (node (lf 73735) (lf 3260711) (lf 73735) (lf 73735)) (node (lf 96218610196643) (lf 138550679928886) (lf 96218610196643) (lf 96218610196643)) (lf 1728707) (lf 1892455)) (node (node (lf 14027202705) (lf 3490135) (lf 14027202705) (lf 14027202705)) (node (lf 91277957943850287122169894) (lf 14227767375) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 1958095) (lf 132507057627309)) (node (node (lf 84122774184073) (lf 3506559) (lf 84122774184073) (lf 84122774184073)) (lf 1540244) (lf 9076798001593970114710) (lf 137455463973042)) (node (node (lf 12819095703) (lf 105563585773596) (lf 12819095703) (lf 12819095703)) (lf 139100905906333) (lf 9298167940976811278492) (lf 140204578693311))) (node (node (node (lf 40134926082057) (lf 3227961) (lf 40134926082057) (lf 40134926082057)) (node (lf 89464347790445215167578120) (lf 139650460008506) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1630279) (lf 62129454243881)) (node (node (lf 15944596496403) (lf 3424613) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737416605737) (lf 17047347326) (lf 35737416605737) (lf 35737416605737)) (lf 132506252353681) (lf 110620845065368920025317422)) (node (node (lf 50029725442067) (lf 1597575) (lf 50029725442067) (lf 50029725442067)) (lf 4362526761) (lf 1794139) (lf 16577781943)) (node (node (lf 53330676293657) (lf 100066832859176) (lf 53330676293657) (lf 53330676293657)) (lf 69823216705567) (lf 140202833862871) (lf 3285391))) (node (node (node (lf 112161730035853) (lf 3547567) (lf 112161730035853) (lf 112161730035853)) (node (lf 96218878664867) (lf 1597512) (lf 96218878664867) (lf 96218878664867)) (lf 12175328519692063703106) (lf 16846282987)) (node (node (lf 954848893111279762) (lf 3244399) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 106114751766697) (lf 125359358771296) (lf 106114751766697) (lf 106114751766697)) (lf 1744981) (lf 62129454063665)) (node (node (lf 51129505521677) (lf 16107044871) (lf 51129505521677) (lf 51129505521677)) (lf 9224227824150620029098) (lf 53332555816989) (lf 8255135803)) (node (node (lf 123708011454617) (lf 139649252048936) (lf 123708011454617) (lf 123708011454617)) (lf 140200551866543) (lf 123710025212121) (lf 3162383)))) (node (node (node (node (lf 106663500726406) (lf 3391773) (lf 106663500726406) (lf 106663500726406)) (node (lf 55528357404677) (lf 12214362166) (lf 55528357404677) (lf 55528357404677)) (lf 869299194305052832) (lf 106993846205060452603936802)) (node (node (lf 3288473609) (lf 3342673) (lf 3288473609) (lf 3288473609)) (node (lf 846773498580123788) (lf 17047249022) (lf 846773498580123788) (lf 846773498580123788)) (lf 14832738501) (lf 68726792233005)) (node (node (lf 7896026205551489900678) (lf 3375485) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 1466515) (lf 139654889193596) (lf 1466515) (lf 1466515)) (lf 12618104422856248672326) (lf 1007699)) (node (node (lf 6375596059) (lf 117657945423896) (lf 6375596059) (lf 6375596059)) (lf 12685107373) (lf 123709890928845) (lf 139105000063196))) (node (node (node (lf 1122439) (lf 3195179) (lf 1122439) (lf 1122439)) (node (lf 127005338443943) (lf 13087752250) (lf 127005338443943) (lf 127005338443943)) (lf 55531042054213) (lf 108203214755541699262988326)) (node (node (lf 5570207763) (lf 3211615) (lf 5570207763) (lf 5570207763)) (node (lf 16040468655) (lf 15033172047) (lf 16040468655) (lf 16040468655)) (lf 62128917192781) (lf 8855504637150434525356)) (node (node (lf 88520954912905) (lf 10470088732) (lf 88520954912905) (lf 88520954912905)) (lf 4228309031) (lf 136904298930391) (lf 8523800631)) (node (node (lf 1318945) (lf 10469629980) (lf 1318945) (lf 1318945)) (lf 35738356244527) (lf 53332690034775) (lf 1148555360443678942))) (node (node (node (lf 92919001391241) (lf 3391803) (lf 92919001391241) (lf 92919001391241)) (node (lf 11342758024) (lf 12885549120) (lf 11342758024) (lf 11342758024)) (lf 963883583311200390) (lf 57731139051561)) (node (node (lf 46731190542357) (lf 3359079) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446957) (lf 126458065109076) (lf 62126769446957) (lf 62126769446957)) (lf 5839167571) (lf 140203907735783)) (node (node (lf 10404369013426501148690) (lf 1105999) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 171528109342744) (lf 104576584825608357357961242) (lf 16712122584)) (node (node (lf 123705863954589) (lf 13087604776) (lf 123705863954589) (lf 123705863954589)) (lf 96114251522628260181950494) (lf 9371954918371161194702) (lf 3416479))) (node (node (node (lf 647215) (lf 3375433) (lf 647215) (lf 647215)) (node (lf 1053937981860438178) (lf 14228676692) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 1925325) (lf 1941613)) (node (node (lf 47832447000599) (lf 3342703) (lf 47832447000599) (lf 47832447000599)) (node (lf 132504104607917) (lf 138553498501216) (lf 132504104607917) (lf 132504104607917)) (lf 1531270608053633044) (lf 13577312605488510795824)) (node (node (lf 85837127663781805736280076) (lf 16912449543) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 9224227823600260169882) (lf 53332555767885) (lf 16980598971)) (node (node (lf 8265006124671624773776) (lf 11543273516) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7084410014100092207262) (lf 123710025179297) (lf 3293455)))) (node (node (node (node (lf 4630585349) (lf 3522845) (lf 4630585349) (lf 4630585349)) (node (lf 56627600613411) (lf 13893025846) (lf 56627600613411) (lf 56627600613411)) (lf 106115624206496) (lf 13134550210374361710628)) (node (node (lf 82209907429036952849055752) (lf 3424597) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3288719399) (lf 14362001480) (lf 3288719399) (lf 3288719399)) (lf 15906480269) (lf 139104127639781)) (node (node (lf 13745439023113) (lf 3473789) (lf 13745439023113) (lf 13745439023113)) (lf 12550824099) (lf 122610110882003) (lf 679987)) (node (node (lf 86441664369572614550798358) (lf 131951596797976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 12953559197) (lf 123709890863261) (lf 2089087))) (node (node (node (lf 1122313) (lf 3457327) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 116560715481146) (lf 127005875364007) (lf 127005875364007)) (lf 46734412128261) (lf 130857387475110)) (node (node (lf 82814444134824463330082835) (lf 3375457) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819226791) (lf 15435874383) (lf 12819226791) (lf 12819226791)) (lf 62127843385361) (lf 62129856929895)) (node (node (lf 720660063086346376) (lf 11543830572) (lf 720660063086346376) (lf 720660063086346376)) (lf 93696104730988573316399126) (lf 123709622493337) (lf 17114800375)) (node (node (lf 53330676293663) (lf 123155772080156) (lf 53330676293663) (lf 53330676293663)) (lf 35738356211743) (lf 53332690001951) (lf 1148553160883421374))) (node (node (node (lf 1155085) (lf 3277119) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 123158187999296) (lf 32438747504683) (lf 32438747504683)) (lf 57729796874309) (lf 7315742763)) (node (node (lf 10268876947) (lf 3506535) (lf 10268876947) (lf 10268876947)) (node (lf 62126769446929) (lf 139652204838996) (lf 62126769446929) (lf 62126769446929)) (lf 5839151123) (lf 140203773452463)) (node (node (lf 120409073885339) (lf 14362001415) (lf 120409073885339) (lf 120409073885339)) (lf 94902964506261946789871642) (lf 14832853147) (lf 8523849851)) (node (node (lf 88521223381137) (lf 116559507521576) (lf 88521223381137) (lf 88521223381137)) (lf 140200686117051) (lf 9371950412022486253726) (lf 3522821))) (node (node (node (lf 1433745) (lf 3490121) (lf 1433745) (lf 1433745)) (node (lf 26941055131685) (lf 15033983072) (lf 26941055131685) (lf 26941055131685)) (lf 1925315) (lf 68726792478821)) (node (node (lf 87421443301523) (lf 3457393) (lf 87421443301523) (lf 87421443301523)) (node (lf 132503030800529) (lf 16644866148) (lf 132503030800529) (lf 132503030800529)) (lf 119311307530389) (lf 132507192107185)) (node (node (lf 121508719730843) (lf 85772107743256) (lf 121508719730843) (lf 121508719730843)) (lf 68723839311931) (lf 53332555702301) (lf 16846250171)) (node (node (lf 2886000675) (lf 13892943916) (lf 2886000675) (lf 2886000675)) (lf 9371806279240076607646) (lf 123709890896033) (lf 3522835))))) (node (node (node (node (node (lf 155653) (lf 3408153) (lf 155653) (lf 155653)) (node (lf 97867944738979) (lf 126455380754476) (lf 97867944738979) (lf 97867944738979)) (lf 4362592289) (lf 1013431976446263456)) (node (node (lf 1695903) (lf 3293515) (lf 1695903) (lf 1695903)) (node (lf 59926403915789) (lf 16107044931) (lf 59926403915789) (lf 59926403915789)) (lf 6241787981) (lf 62129722662957)) (node (node (lf 118209782161559) (lf 3391859) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466419) (lf 138553901154406) (lf 1466419) (lf 1466419)) (lf 121510330671253) (lf 132507124760752)) (node (node (lf 8117414157133615890572) (lf 105563317338136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723839311917) (lf 68725718491165) (lf 1711436586065690684))) (node (node (node (lf 4630814725) (lf 3457315) (lf 4630814725) (lf 4630814725)) (node (lf 56628540203047) (lf 126456051843126) (lf 56628540203047) (lf 56628540203047)) (lf 811075) (lf 15839568068)) (node (node (lf 14026940553) (lf 3408215) (lf 14026940553) (lf 14026940553)) (node (lf 4228243495) (lf 2031688) (lf 4228243495) (lf 4228243495)) (lf 1712335) (lf 132507057823917)) (node (node (lf 1677893641) (lf 3408255) (lf 1677893641) (lf 1677893641)) (lf 12617924756) (lf 9076798002144061571222) (lf 2056403)) (node (node (lf 10671579287) (lf 94568469331996) (lf 10671579287) (lf 10671579287)) (lf 12684992669) (lf 139103053652125) (lf 14093884496544365527102))) (node (node (node (lf 40134925950981) (lf 3473719) (lf 40134925950981) (lf 40134925950981)) (node (lf 22542605918217) (lf 131953878499386) (lf 22542605918217) (lf 22542605918217)) (lf 125908377247941) (lf 57731273498697)) (node (node (lf 14161207443) (lf 3309923) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622125) (lf 16912449615) (lf 35737416622125) (lf 35737416622125)) (lf 132506252353741) (lf 69826572574767)) (node (node (lf 1269787) (lf 12885426183) (lf 1269787) (lf 1269787)) (lf 1107986125593821334) (lf 1117012018962530456) (lf 17114783959)) (node (node (lf 53328528777233) (lf 138548935098396) (lf 53328528777233) (lf 53328528777233)) (lf 34638576148511) (lf 105785658228184424664121374) (lf 3227907))) (node (node (node (lf 9887797121270329483268) (lf 3473729) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 58827831894059) (lf 138551351017536) (lf 58827831894059) (lf 58827831894059)) (lf 647245) (lf 16040960235)) (node (node (lf 117108525703317) (lf 3539307) (lf 117108525703317) (lf 117108525703317)) (node (lf 106114751783081) (lf 16644751446) (lf 106114751783081) (lf 106114751783081)) (lf 14698602707) (lf 62129856946257)) (node (node (lf 1286173) (lf 15301927012) (lf 1286173) (lf 1286173)) (lf 105016045559979) (lf 1810525) (lf 8523833435)) (node (node (lf 123708011454621) (lf 131952670539816) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117023) (lf 12986944728738600452128) (lf 3178765)))) (node (node (node (node (lf 1335443) (lf 3277083) (lf 1335443) (lf 1335443)) (node (lf 24741763391493) (lf 139649520484396) (lf 24741763391493) (lf 24741763391493)) (lf 106115691421873) (lf 6778806307)) (node (node (lf 3288473613) (lf 3490125) (lf 3288473613) (lf 3288473613)) (node (lf 90673421238059478307602444) (lf 16912449603) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 14027432133) (lf 68726792429645)) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499315) (lf 139654083887216) (lf 1499315) (lf 1499315)) (lf 990909030104334484) (lf 974931)) (node (node (lf 6375612447) (lf 10201194520) (lf 6375612447) (lf 6375612447)) (lf 106115557187757) (lf 139103053766869) (lf 139105067180253))) (node (node (node (lf 188423) (lf 3309863) (lf 188423) (lf 188423)) (node (lf 100616656707747) (lf 139650191573046) (lf 100616656707747) (lf 100616656707747)) (lf 1613893) (lf 108203214782563847118798918)) (node (node (lf 7674638256168252833928) (lf 3539287) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702699) (lf 14228774996) (lf 11879702699) (lf 11879702699)) (lf 1712209) (lf 139104127590605)) (node (node (lf 119307280507029) (lf 3539327) (lf 119307280507029) (lf 119307280507029)) (lf 1499191) (lf 123709622509781) (lf 2023543)) (node (node (lf 14966579351) (lf 10469531676) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 9298154428528259072156) (lf 140204310388927))) (node (node (node (lf 79790579942186610048679940) (lf 3277113) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121824393) (lf 12885450816) (lf 97318121824393) (lf 97318121824393)) (lf 56630687899719) (lf 57731273269289)) (node (node (lf 46730922074131) (lf 3457381) (lf 46730922074131) (lf 46730922074131)) (node (lf 26941055115281) (lf 117661971955796) (lf 26941055115281) (lf 26941055115281)) (lf 1008921229322190992) (lf 110621361574202983892762670)) (node (node (lf 50031738724379) (lf 589831) (lf 50031738724379) (lf 50031738724379)) (lf 4362526745) (lf 6376104027) (lf 16577650871)) (node (node (lf 53330676293649) (lf 102265856147496) (lf 53330676293649) (lf 53330676293649)) (lf 69823216672815) (lf 123710025162911) (lf 3293443))) (node (node (node (lf 253969) (lf 3227973) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 1695811) (lf 102816082665643) (lf 102816082665643)) (lf 1695949) (lf 16040943787)) (node (node (lf 1237015) (lf 3260783) (lf 1237015) (lf 1237015)) (node (lf 97318390276241) (lf 126458870415456) (lf 97318390276241) (lf 97318390276241)) (lf 46734814781461) (lf 13577312605488510992464)) (node (node (lf 51129237020685) (lf 16107233392) (lf 51129237020685) (lf 51129237020685)) (lf 9224227824150620029082) (lf 68725718605909) (lf 17114833147)) (node (node (lf 123708011454609) (lf 100067101294636) (lf 123708011454609) (lf 123708011454609)) (lf 140200551866527) (lf 123710025212113) (lf 3211535)))) (node (node (node (node (lf 872488965) (lf 3440925) (lf 872488965) (lf 872488965)) (node (lf 10773096719422698307588) (lf 13087719478) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 106115624304816) (lf 1876069)) (node (node (lf 5435957257) (lf 3277139) (lf 5435957257) (lf 5435957257)) (node (lf 1062952877965025450) (lf 647240) (lf 1062952877965025450) (lf 1062952877965025450)) (lf 15906480325) (lf 132507057873125)) (node (node (lf 7896026205551422750854) (lf 3391869) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12550856883) (lf 12618104422856248672278) (lf 1007667)) (node (node (lf 4228112407) (lf 123155503644696) (lf 4228112407) (lf 4228112407)) (lf 12685107357) (lf 139103322218709) (lf 139105000063164))) (node (node (node (lf 1237127) (lf 3440941) (lf 1237127) (lf 1237127)) (node (lf 127005875314855) (lf 12482838586) (lf 127005875314855) (lf 127005875314855)) (lf 46734143692805) (lf 108203214782563847118569510)) (node (node (lf 1812127763) (lf 3277151) (lf 1812127763) (lf 1812127763)) (node (lf 11745452199) (lf 15034081376) (lf 11745452199) (lf 11745452199)) (lf 53331750395921) (lf 9298240007368015970476)) (node (node (lf 119307817394325) (lf 11274616839) (lf 119307817394325) (lf 119307817394325)) (lf 4228309015) (lf 123709622509721) (lf 7986798679)) (node (node (lf 18144022470681) (lf 13892812828) (lf 18144022470681) (lf 18144022470681)) (lf 35738356244511) (lf 69825498701915) (lf 1148555360443678910))) (node (node (node (lf 83572548509830) (lf 3440955) (lf 83572548509830) (lf 83572548509830)) (node (lf 96768366002312) (lf 13893107776) (lf 96768366002312) (lf 96768366002312)) (lf 1035941177349128326) (lf 62129453998121)) (node (node (lf 46730922074117) (lf 3408231) (lf 46730922074117) (lf 46730922074117)) (node (lf 62125695672337) (lf 131955623329876) (lf 62125695672337) (lf 62125695672337)) (lf 6107603027) (lf 132507192058031)) (node (node (lf 87421711769747) (lf 1695879) (lf 87421711769747) (lf 87421711769747)) (lf 171527438139416) (lf 14967087323) (lf 16712122584)) (node (node (lf 106113677910169) (lf 11274879016) (lf 106113677910169) (lf 106113677910169)) (lf 106115691405495) (lf 8265145767599913156766) (lf 3424517))) (node (node (node (lf 9961593105864873607174) (lf 3408201) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1053944579064430763) (lf 14362001475) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 1794255) (lf 62129722712165)) (node (node (lf 47832446984211) (lf 3375473) (lf 47832446984211) (lf 47832446984211)) (node (lf 132503030833297) (lf 139653010145376) (lf 132503030833297) (lf 132503030833297)) (lf 12544200348022960848916) (lf 13577312605488242360368)) (node (node (lf 85837127663780156267462668) (lf 16912539772) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 1548349) (lf 68725987057749) (lf 17114816747)) (node (node (lf 1335331) (lf 13087637548) (lf 1335331) (lf 1335331)) (lf 9371810785588751548590) (lf 123710025113761) (lf 3326223)))) (node (node (node (node (lf 1409392645) (lf 3522847) (lf 1409392645) (lf 1409392645)) (node (lf 56628540153895) (lf 116560447045686) (lf 56628540153895) (lf 56628540153895)) (lf 106115489988768) (lf 13134568224772871192612)) (node (node (lf 10805715085) (lf 3473749) (lf 10805715085) (lf 10805715085)) (node (lf 7449485359) (lf 15033172040) (lf 7449485359) (lf 7449485359)) (lf 663631) (lf 130307900350637)) (node (node (lf 1677910037) (lf 3506557) (lf 1677910037) (lf 1677910037)) (lf 12550824083) (lf 122610110881943) (lf 13651140118577370775602)) (node (node (lf 10805829787) (lf 16644243480) (lf 10805829787) (lf 10805829787)) (lf 16980123837) (lf 139103322218653) (lf 69826438225983))) (node (node (node (lf 13745036271621) (lf 3309873) (lf 13745036271621) (lf 13745036271621)) (node (lf 6715398561535624495238) (lf 117660227125306) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 55530505150469) (lf 135255433986214)) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 16040452263) (lf 15436734566) (lf 16040452263) (lf 16040452263)) (lf 62128917192721) (lf 69826572574827)) (node (node (lf 972865490711134356) (lf 12214255623) (lf 972865490711134356) (lf 972865490711134356)) (lf 105015642742935) (lf 136903762026649) (lf 16712130791)) (node (node (lf 18143888220177) (lf 125354795368476) (lf 18143888220177) (lf 18143888220177)) (lf 69823350956087) (lf 69825498701855) (lf 9408965512754617893054))) (node (node (node (lf 24740957921293) (lf 3326271) (lf 24740957921293) (lf 24740957921293)) (node (lf 32438613270563) (lf 125357211287616) (lf 32438613270563) (lf 32438613270563)) (lf 12101532530700077023300) (lf 7449960547)) (node (node (lf 117108257235091) (lf 3539303) (lf 117108257235091) (lf 117108257235091)) (node (lf 91882494582086001678942224) (lf 123159664394326) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 102157552558725185994768402) (lf 8855513644349823500462)) (node (node (lf 837756402579759250) (lf 14362402902) (lf 837756402579759250) (lf 837756402579759250)) (lf 94905178124558541550665770) (lf 14967070931) (lf 8389615723)) (node (node (lf 106113677893785) (lf 117659019165736) (lf 106113677893785) (lf 106113677893785)) (lf 106115691372719) (lf 1843297) (lf 3547567))) (node (node (node (lf 1695889) (lf 3162443) (lf 1695889) (lf 1695889)) (node (lf 24741897609229) (lf 15301640259) (lf 24741897609229) (lf 24741897609229)) (lf 1925339) (lf 59930565189677)) (node (node (lf 100615582834835) (lf 3482023) (lf 100615582834835) (lf 100615582834835)) (node (lf 132504104607889) (lf 138553766936676) (lf 132504104607889) (lf 132504104607889)) (lf 117112149942421) (lf 132507057660081)) (node (node (lf 121508719763613) (lf 92369177608216) (lf 121508719763613) (lf 121508719763613)) (lf 33539064438813) (lf 68725987057693) (lf 16846119099)) (node (node (lf 3422871587) (lf 116559775957036) (lf 3422871587) (lf 3422871587)) (lf 1581121) (lf 123709622460577) (lf 3211543))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3490073) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 24741763391523) (lf 131952938975276) (lf 24741763391523) (lf 24741763391523)) (lf 4362575921) (lf 1013430876934635680)) (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (node (lf 90673421238059478307651620) (lf 16107724912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 5167947789) (lf 68727060930637)) (node (node (lf 100615985488019) (lf 3424627) (lf 100615985488019) (lf 100615985488019)) (node (lf 3959873587) (lf 139653412798566) (lf 3959873587) (lf 3959873587)) (lf 990910679573217476) (lf 132506990543024)) (node (node (lf 1302559) (lf 10201096216) (lf 1302559) (lf 1302559)) (lf 68723839311901) (lf 123709890978005) (lf 1711436586065559612))) (node (node (node (lf 78582687194285503361908741) (lf 3309861) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 88858040197222780681601030) (lf 131953610063926) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1614019) (lf 1876164)) (node (node (lf 11879587985) (lf 3424599) (lf 11879587985) (lf 11879587985)) (node (lf 7449468967) (lf 16912449608) (lf 7449468967) (lf 7449468967)) (lf 1695943) (lf 139104396091597)) (node (node (lf 10330320810210796666888) (lf 3441023) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1458324) (lf 9076770979996205891734) (lf 2056371)) (node (node (lf 12819095707) (lf 100066027552796) (lf 12819095707) (lf 12819095707)) (lf 16980091053) (lf 8265136760400524181660) (lf 14093884494345342271550))) (node (node (node (lf 40133852274697) (lf 3506487) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727649128487) (lf 16644522042) (lf 57727649128487) (lf 57727649128487)) (lf 116561924366530) (lf 57731273498665)) (node (node (lf 7748434236364146507923) (lf 3375461) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 62125695688749) (lf 16913129596) (lf 62125695688749) (lf 62125695688749)) (lf 123709085556881) (lf 69826438324327)) (node (node (lf 32437673631771) (lf 12886007872) (lf 32437673631771) (lf 32437673631771)) (lf 1107989974220062870) (lf 1117015867454570648) (lf 17114783927)) (node (node (lf 53330676293661) (lf 139648446742556) (lf 53330676293661) (lf 53330676293661)) (lf 69823216705591) (lf 105785658223678075989245982) (lf 3252619))) (node (node (node (lf 95118293082253) (lf 3506497) (lf 95118293082253) (lf 95118293082253)) (node (lf 58827831861283) (lf 139650862661696) (lf 58827831861283) (lf 58827831861283)) (lf 745551) (lf 16846266603)) (node (node (lf 14295441557) (lf 3162479) (lf 14295441557) (lf 14295441557)) (node (lf 132503030849705) (lf 138552827412566) (lf 132503030849705) (lf 132503030849705)) (lf 14430134419) (lf 62129856716849)) (node (node (lf 51129505521691) (lf 15435874311) (lf 51129505521691) (lf 51129505521691)) (lf 105016045559963) (lf 53332555817045) (lf 8523833403)) (node (node (lf 106113677861009) (lf 16644374568) (lf 106113677861009) (lf 106113677861009)) (lf 105015911309487) (lf 1585320401457250336) (lf 3195149)))) (node (node (node (node (lf 1597587) (lf 3326235) (lf 1597587) (lf 1597587)) (node (lf 55528357437477) (lf 102266795671606) (lf 55528357437477) (lf 55528357437477)) (lf 106115691421857) (lf 7181492323)) (node (node (lf 5435957261) (lf 3178833) (lf 5435957261) (lf 5435957261)) (node (lf 103915728511147) (lf 16913031292) (lf 103915728511147) (lf 103915728511147)) (lf 14832771277) (lf 68726792429613)) (node (node (lf 7895918115861830975622) (lf 3187075) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1532083) (lf 16913465468) (lf 1532083) (lf 1532083)) (lf 990910679573102740) (lf 974899)) (node (node (lf 2080595991) (lf 13892780056) (lf 2080595991) (lf 2080595991)) (lf 106115557187741) (lf 121510733455517) (lf 139105067180221))) (node (node (node (lf 319495) (lf 3408169) (lf 319495) (lf 319495)) (node (lf 127004935774371) (lf 105565599039546) (lf 127004935774371) (lf 127004935774371)) (lf 46734412161093) (lf 108203214782563847118798886)) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 11879702695) (lf 14362001487) (lf 11879702695) (lf 11879702695)) (lf 53331750395977) (lf 130307497500845)) (node (node (lf 88520954929289) (lf 10200743943) (lf 88520954929289) (lf 88520954929289)) (lf 4228309043) (lf 136903762043093) (lf 8523800679)) (node (node (lf 14966841503) (lf 13087506460) (lf 14966841503) (lf 14966841503)) (lf 1564735) (lf 9298167940976408625308) (lf 140204310257855))) (node (node (node (lf 79791760533807327459983364) (lf 3309881) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 96768366002312) (lf 13087801408) (lf 96768366002312) (lf 96768366002312)) (lf 98530627489893313900199942) (lf 62129454227529)) (node (node (lf 46731190509587) (lf 3506533) (lf 46731190509587) (lf 46731190509587)) (node (lf 62125695672361) (lf 123159530176596) (lf 62125695672361) (lf 62125695672361)) (lf 1080978823360118928) (lf 132507192090855)) (node (node (lf 50031738707987) (lf 1105992) (lf 50031738707987) (lf 50031738707987)) (lf 3691323417) (lf 6241869851) (lf 16712122584)) (node (node (lf 87045020344130017658339344) (lf 105564391079976) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 69823216672799) (lf 140202833862815) (lf 3326211))) (node (node (node (lf 647185) (lf 3227975) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 1695939) (lf 102815948431523) (lf 102815948431523)) (lf 1679555) (lf 16846250155)) (node (node (lf 47830433718291) (lf 3285391) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833321) (lf 131956428636256) (lf 132503030833321) (lf 132503030833321)) (lf 1531274456545771588) (lf 13577312605488510992432)) (node (node (lf 85835946946058649289785356) (lf 2031623) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 9224227824150619963546) (lf 51133398294557) (lf 16980599019)) (node (node (lf 7084274890716363292816) (lf 102266124582956) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 140200551833775) (lf 123710025212065) (lf 3244303)))) (node (node (node (node (lf 1409359877) (lf 3473693) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 12214403126) (lf 1368103) (lf 1368103)) (lf 106115624304800) (lf 13134568226422340206660)) (node (node (lf 5436088337) (lf 3375445) (lf 5436088337) (lf 5436088337)) (node (lf 1062952877965025420) (lf 1695816) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 13758931085) (lf 139104396091627)) (node (node (lf 1253401) (lf 3416479) (lf 1253401) (lf 1253401)) (lf 12282388643) (lf 12618104419007622332438) (lf 811091)) (node (node (lf 6375596055) (lf 125354526933016) (lf 6375596055) (lf 6375596055)) (lf 16980091067) (lf 123709890928797) (lf 139104999932092))) (node (node (node (lf 1368199) (lf 3457325) (lf 1368199) (lf 1368199)) (node (lf 100617059360931) (lf 12482895930) (lf 100617059360931) (lf 100617059360931)) (lf 55530236715013) (lf 135255904018630)) (node (node (lf 3422773267) (lf 3318163) (lf 3422773267) (lf 3422773267)) (node (lf 12819226795) (lf 15301640271) (lf 12819226795) (lf 12819226795)) (lf 62128917192777) (lf 9298226494919463764140)) (node (node (lf 119307280490633) (lf 11275395112) (lf 119307280490633) (lf 119307280490633)) (lf 3691307031) (lf 136903762043033) (lf 7986798647)) (node (node (lf 35736342749213) (lf 116558702215196) (lf 35736342749213) (lf 35736342749213)) (lf 69823350956091) (lf 53332690034719) (lf 1148555360443547838))) (node (node (node (lf 92368641532038) (lf 3473723) (lf 92368641532038) (lf 92368641532038)) (node (lf 11812544648) (lf 116561118134336) (lf 11812544648) (lf 11812544648)) (lf 44535120453701) (lf 1925227)) (node (node (lf 46731190509573) (lf 3424615) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737416572945) (lf 16644735060) (lf 35737416572945) (lf 35737416572945)) (lf 5704933395) (lf 140203907735727)) (node (node (lf 102815008792731) (lf 14227767303) (lf 102815008792731) (lf 102815008792731)) (lf 171528109228056) (lf 14832853203) (lf 2040024)) (node (node (lf 123705863954585) (lf 11274936360) (lf 123705863954585) (lf 123705863954585)) (lf 106115691405487) (lf 9371954918371161129118) (lf 3449251))) (node (node (node (lf 1187975) (lf 3424585) (lf 1187975) (lf 1187975)) (node (lf 1053944579064422562) (lf 14362894422) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1925327) (lf 68727060930667)) (node (node (lf 47832447049751) (lf 3408241) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751733905) (lf 126459138850916) (lf 106114751733905) (lf 106114751733905)) (lf 1531274456545656852) (lf 13577312604388730732592)) (node (node (lf 85837127663781805736230924) (lf 17046683655) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 35738222026797) (lf 53332555767837) (lf 17114816731)) (node (node (lf 2617548835) (lf 11543314476) (lf 2617548835) (lf 2617548835)) (lf 9371810785588751548574) (lf 123709890961617) (lf 3408145)))) (node (node (node (node (lf 4630618117) (lf 3178785) (lf 4630618117) (lf 4630618117)) (node (lf 30239724199971) (lf 117659958689846) (lf 30239724199971) (lf 30239724199971)) (lf 565315) (lf 13134568226422339960868)) (node (node (lf 11879456909) (lf 3490133) (lf 11879456909) (lf 11879456909)) (node (lf 3154468903) (lf 15301640264) (lf 3154468903) (lf 3154468903)) (lf 647239) (lf 139104127639725)) (node (node (lf 2214797335) (lf 3539325) (lf 2214797335) (lf 2214797335)) (lf 12685041813) (lf 119311441649815) (lf 2056439)) (node (node (lf 10805829783) (lf 138548666662936) (lf 10805829783) (lf 10805829783)) (lf 106115557073053) (lf 139103053717709) (lf 14093884496544902529118))) (node (node (node (lf 22541129293829) (lf 3359031) (lf 22541129293829) (lf 22541129293829)) (node (lf 8486285992611741450374) (lf 123157785346106) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 55531042021381) (lf 1108016365720617126)) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (node (lf 16040583343) (lf 16107823216) (lf 16040583343) (lf 16040583343)) (lf 101553310987325458780586000) (lf 62129856929839)) (node (node (lf 972861642219094152) (lf 12214919222) (lf 972861642219094152) (lf 972861642219094152)) (lf 855784546461073558) (lf 136904298930329) (lf 16712130775)) (node (node (lf 35736342732825) (lf 126454307012636) (lf 35736342732825) (lf 35736342732825)) (lf 69823350956079) (lf 69825364451415) (lf 3187075))) (node (node (node (lf 24740957888517) (lf 3350935) (lf 24740957888517) (lf 24740957888517)) (node (lf 58826892337187) (lf 126456722931776) (lf 58826892337187) (lf 58826892337187)) (lf 12101532526851584983048) (lf 7449960491)) (node (node (lf 10537312403) (lf 3359083) (lf 10537312403) (lf 10537312403)) (node (lf 97318524526761) (lf 125358687682646) (lf 97318524526761) (lf 97318524526761)) (lf 14430150867) (lf 9372026984762365821102)) (node (node (lf 981871590655615122) (lf 15033171975) (lf 981871590655615122) (lf 981871590655615122)) (lf 94905178124558541550665754) (lf 16846151899) (lf 8389615707)) (node (node (lf 123705863938201) (lf 123156577386536) (lf 123705863938201) (lf 123705863938201)) (lf 106115691372703) (lf 53332690051153) (lf 3227913))) (node (node (node (lf 1302663) (lf 3195211) (lf 1302663) (lf 1302663)) (node (lf 59926403964965) (lf 15302418532) (lf 59926403964965) (lf 59926403964965)) (lf 1053962173398220994) (lf 68726792478765)) (node (node (lf 118207768879251) (lf 3506545) (lf 118207768879251) (lf 118207768879251)) (node (lf 7084346957107568115856) (lf 139653278580836) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 121510599237829) (lf 132507124990160)) (node (node (lf 6936696433977169445004) (lf 94568200896536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 68723570860077) (lf 68725718556749) (lf 9372081034554964132026)) (node (node (lf 87650737709102135901454371) (lf 117659287601196) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4362592317) (lf 1013431976714764496) (lf 3277079))))) (node (node (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 55528088969251) (lf 16644407340) (lf 55528088969251) (lf 55528088969251)) (lf 4362575905) (lf 6913040483)) (node (node (lf 927837191354318982) (lf 3440973) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 90673421238059478307651596) (lf 2031683) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 7315628109) (lf 68727060930605)) (node (node (lf 118209782145171) (lf 3506547) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959840803) (lf 16644964464) (lf 3959840803) (lf 3959840803)) (lf 990910679573217428) (lf 1007735)) (node (node (lf 2214846487) (lf 13087473688) (lf 2214846487) (lf 2214846487)) (lf 68723570745373) (lf 139103322218715) (lf 14020088513050138345532))) (node (node (node (lf 1105927) (lf 3227943) (lf 1105927) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 16644489270) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1630403) (lf 15839568068)) (node (node (lf 14027071633) (lf 3473751) (lf 14027071633) (lf 14027071633)) (node (lf 7449600047) (lf 17046683720) (lf 7449600047) (lf 7449600047)) (lf 1827023) (lf 139104396091565)) (node (node (lf 88520954929301) (lf 3473791) (lf 88520954929301) (lf 88520954929301)) (lf 12617924756) (lf 9076798002144061472918) (lf 1728691)) (node (node (lf 14966579355) (lf 102265050841116) (lf 14966579355) (lf 14966579355)) (lf 16980091037) (lf 9298167940976811344028) (lf 115457101795695841518534718))) (node (node (node (lf 40134926016521) (lf 3522871) (lf 40134926016521) (lf 40134926016521)) (node (lf 2751782921) (lf 138550948364346) (lf 2751782921) (lf 2751782921)) (lf 125358017388738) (lf 62129454243913)) (node (node (lf 1220629) (lf 3391845) (lf 1220629) (lf 1220629)) (node (lf 62126769446959) (lf 17046683727) (lf 62126769446959) (lf 62126769446959)) (lf 132505178579089) (lf 69826438291503)) (node (node (lf 32437539397651) (lf 1105987) (lf 32437539397651) (lf 32437539397651)) (lf 9076653868811560468630) (lf 1117015867454554264) (lf 16577781975)) (node (node (lf 53328528744465) (lf 94569274638376) (lf 53328528744465) (lf 53328528744465)) (lf 69823216705583) (lf 140202833862875) (lf 3260675))) (node (node (node (lf 112160656195725) (lf 3522881) (lf 112160656195725) (lf 112160656195725)) (node (lf 10994736881380318601250) (lf 589891) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 876623) (lf 15906726059)) (node (node (lf 14295474325) (lf 3211631) (lf 14295474325) (lf 14295474325)) (node (lf 132504104607919) (lf 139652339056726) (lf 132504104607919) (lf 132504104607919)) (lf 8043744303020015894674) (lf 62129722499121)) (node (node (lf 15944730714125) (lf 15436144742) (lf 15944730714125) (lf 15944730714125)) (lf 7010609527555859234970) (lf 68725987057755) (lf 8255266875)) (node (node (lf 123705863905425) (lf 138549740404776) (lf 123705863905425) (lf 123705863905425)) (lf 140200551866551) (lf 1585320401323032608) (lf 3326221)))) (node (node (node (node (lf 1597603) (lf 3375389) (lf 1597603) (lf 1597603)) (node (lf 55528088969221) (lf 105565330604086) (lf 55528088969221) (lf 55528088969221)) (lf 106115557105825) (lf 6913024035)) (node (node (lf 2214731785) (lf 3244369) (lf 2214731785) (lf 2214731785)) (node (lf 130304812916909) (lf 17046683715) (lf 130304812916909) (lf 130304812916909)) (lf 15906513101) (lf 59930162339885)) (node (node (lf 7896026202252887867526) (lf 3219847) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466531) (lf 17047683198) (lf 1466531) (lf 1466531)) (lf 1761367) (lf 1007715)) (node (node (lf 4228112411) (lf 116558433779736) (lf 4228112411) (lf 4228112411)) (lf 139101174472891) (lf 139103053766813) (lf 139104127525053))) (node (node (node (lf 581639) (lf 3522857) (lf 581639) (lf 581639)) (node (lf 100617059377319) (lf 12482797626) (lf 100617059377319) (lf 100617059377319)) (lf 55530505183301) (lf 108202919607636519910162470)) (node (node (lf 1812111379) (lf 3490139) (lf 1812111379) (lf 1812111379)) (node (lf 12819243183) (lf 14362992726) (lf 12819243183) (lf 12819243183)) (lf 62127843418185) (lf 139104127393965)) (node (node (lf 119307280507017) (lf 10201653272) (lf 119307280507017) (lf 119307280507017)) (lf 3691405335) (lf 119311441764505) (lf 8523800663)) (node (node (lf 8191210140627843104918) (lf 10469572636) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 35738356244535) (lf 1826911) (lf 140203773386943))) (node (node (node (lf 79791760605864921497911300) (lf 3359035) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11812544678) (lf 12885491776) (lf 11812544678) (lf 11812544678)) (lf 98531217785703672605851654) (lf 62129454227497)) (node (node (lf 15944596496389) (lf 3539301) (lf 15944596496389) (lf 15944596496389)) (node (lf 35737416605713) (lf 125358553464916) (lf 35737416605713) (lf 35737416605713)) (lf 1728595) (lf 140203907735787)) (node (node (lf 10404368998033204142098) (lf 1695751) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4362412057) (lf 6107586587) (lf 2040054)) (node (node (lf 106113677910173) (lf 11274838056) (lf 106113677910173) (lf 106113677910173)) (lf 96114251527134608588390430) (lf 140202699612375) (lf 3350935))) (node (node (node (lf 647199) (lf 3342663) (lf 647199) (lf 647199)) (node (lf 129204361715875) (lf 14227767363) (lf 129204361715875) (lf 129204361715875)) (lf 1794253) (lf 1126030764565946538)) (node (node (lf 47830836387863) (lf 3309935) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751766673) (lf 16644833376) (lf 106114751766673) (lf 106114751766673)) (lf 1531274456545771540) (lf 111225344864161882050265136)) (node (node (lf 85837127663781805736280084) (lf 2031751) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 9224218816401005428890) (lf 68725718605853) (lf 16980599003)) (node (node (lf 8264866511433774596240) (lf 105564659515436) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 140200551833759) (lf 123710025179345) (lf 3260687)))) (node (node (node (node (lf 2483101701) (lf 3490077) (lf 2483101701) (lf 2483101701)) (node (lf 30239321546787) (lf 12214460470) (lf 30239321546787) (lf 30239321546787)) (lf 869299194305052832) (lf 13134568226422340206628)) (node (node (lf 5436219409) (lf 3391829) (lf 5436219409) (lf 5436219409)) (node (lf 3288719403) (lf 14227767368) (lf 3288719403) (lf 3288719403)) (lf 15906611405) (lf 132507057873069)) (node (node (lf 18143619768341) (lf 3441021) (lf 18143619768341) (lf 18143619768341)) (lf 12282388627) (lf 12618104422856248573974) (lf 811059)) (node (node (lf 6375858207) (lf 126454038577176) (lf 6375858207) (lf 6375858207)) (lf 12953559213) (lf 139103322218701) (lf 139104060407996))) (node (node (node (lf 1630343) (lf 3522861) (lf 1630343) (lf 1630343)) (node (lf 127005875298467) (lf 13893058618) (lf 127005875298467) (lf 127005875298467)) (lf 55531042086981) (lf 135255904018598)) (node (node (lf 5570256915) (lf 3342687) (lf 5570256915) (lf 5570256915)) (node (lf 16040452267) (lf 15302516836) (lf 16040452267) (lf 16040452267)) (lf 53331750363153) (lf 1957999)) (node (node (lf 119307817394313) (lf 11543085063) (lf 119307817394313) (lf 119307817394313)) (lf 30239992635415) (lf 136904298930389) (lf 7986667575)) (node (node (lf 53328528793629) (lf 117658213859356) (lf 53328528793629) (lf 53328528793629)) (lf 35738356211759) (lf 69825498701911) (lf 1148555359906676926))) (node (node (node (lf 92369178402950) (lf 3522875) (lf 92369178402950) (lf 92369178402950)) (node (lf 1400875) (lf 117660629778496) (lf 1400875) (lf 1400875)) (lf 44535120453641) (lf 7449976939)) (node (node (lf 86321931657363) (lf 3457383) (lf 86321931657363) (lf 86321931657363)) (node (lf 62126769446953) (lf 138552693194836) (lf 62126769446953) (lf 62126769446953)) (lf 6107619411) (lf 140203773485287)) (node (node (lf 102814874558611) (lf 14228185172) (lf 102814874558611) (lf 102814874558611)) (lf 1531963) (lf 16846135515) (lf 2056315)) (node (node (lf 123708011454623) (lf 13892911144) (lf 123708011454623) (lf 123708011454623)) (lf 106115691405471) (lf 9371954918370892693662) (lf 3514795))) (node (node (node (lf 1302673) (lf 3457353) (lf 1302673) (lf 1302673)) (node (lf 1417261) (lf 15033172035) (lf 1417261) (lf 1417261)) (lf 1794243) (lf 62129722712109)) (node (node (lf 84023517438318590189256710) (lf 3441009) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607913) (lf 131956697071716) (lf 132504104607913) (lf 132504104607913)) (lf 119311307530437) (lf 132507192107217)) (node (node (lf 103914386186389) (lf 17046757502) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026781) (lf 68725987057741) (lf 17114816699)) (node (node (lf 2885984291) (lf 11543371820) (lf 2885984291) (lf 2885984291)) (lf 9371810785588751483038) (lf 123709890961569) (lf 3440913)))) (node (node (node (node (lf 2483200005) (lf 3359011) (lf 2483200005) (lf 2483200005)) (node (lf 56628003266595) (lf 123157516910646) (lf 56628003266595) (lf 56628003266595)) (lf 581699) (lf 15839568068)) (node (node (lf 10805715081) (lf 3539285) (lf 10805715081) (lf 10805715081)) (node (lf 4228243499) (lf 15435874376) (lf 4228243499) (lf 4228243499)) (lf 778319) (lf 139104396091621)) (node (node (lf 1677910025) (lf 3359103) (lf 1677910025) (lf 1677910025)) (lf 12617924756) (lf 9076798002144061571270) (lf 2023635)) (node (node (lf 12819112095) (lf 139648178307096) (lf 12819112095) (lf 12819112095)) (lf 139101174472877) (lf 121510330736797) (lf 14093884496544902529086))) (node (node (node (lf 40133315338245) (lf 3408183) (lf 40133315338245) (lf 40133315338245)) (node (lf 8486322024707295297670) (lf 125356808634426) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 97926090784102505085681668) (lf 1108016365720617126)) (node (node (lf 10403111059) (lf 3490145) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 2031695) (lf 1450033) (lf 1450033)) (lf 101553901283135817486237712) (lf 69826572574823)) (node (node (lf 972865490711134344) (lf 12482723847) (lf 972865490711134344) (lf 972865490711134344)) (lf 1107989974220161190) (lf 1117015867454570708) (lf 16712130743)) (node (node (lf 53328528777241) (lf 131951865233436) (lf 53328528777241) (lf 53328528777241)) (lf 69823350956063) (lf 69825364418591) (lf 3195139))) (node (node (node (lf 42334217805837) (lf 3375425) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 131954281152576) (lf 58827831877675) (lf 58827831877675)) (lf 12101532530700077023240) (lf 7181459499)) (node (node (lf 14295408787) (lf 3441003) (lf 14295408787) (lf 14295408787)) (node (lf 106114751783085) (lf 126458199326806) (lf 106114751783085) (lf 106114751783085)) (lf 14698586323) (lf 9372022478413690945710)) (node (node (lf 981886983952629915) (lf 15033491552) (lf 981886983952629915) (lf 981886983952629915)) (lf 94905178124558541550600218) (lf 14967070875) (lf 8389615675)) (node (node (lf 106113677893777) (lf 125355600674856) (lf 106113677893777) (lf 106113677893777)) (lf 140200686117047) (lf 1585320401457348688) (lf 3293449))) (node (node (node (lf 1433735) (lf 3244363) (lf 1433735) (lf 1433735)) (node (lf 33538393350181) (lf 15435874371) (lf 33538393350181) (lf 33538393350181)) (lf 1679437) (lf 68727060930661)) (node (node (lf 100615985504407) (lf 3539313) (lf 100615985504407) (lf 100615985504407)) (node (lf 8855234388183685070992) (lf 131956831289446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 121510599237781) (lf 132507124990128)) (node (node (lf 8117288054694580748428) (lf 100065759117336) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723570860061) (lf 51132995575837) (lf 2072701)) (node (node (lf 11476983971) (lf 123156845821996) (lf 11476983971) (lf 11476983971)) (lf 35738356260897) (lf 1013431976714764448) (lf 3326231))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1782589c7210641 0x179a58ac5690b62 0x18b258bc4b10af2 0x13b258cc2230d82) (w 0x28cc51f8a390862 0x7840e880869637 0x2c7e1cb8320963b 0x1f3600287cf0f99)) (q (w 0x2c8626482f90e05 0x1882591c75f0f05 0x28c12a4b258ce2 0x2ca61cd8b12964f) (w 0x21fa595c39b0f25 0x1423487c31212 0x2cbe0638326965b 0x2cc603b807907e1))) (q (q (w 0x225a599c69f0c41 0x1f6c4334b35922a 0x2cde39c874e90cf 0x23ec4654b399546) (w 0x1f0e3e287c29677 0x243c3f547c5800a 0x2cf600280730f7e 0x5bc02e8147028a)) (q (w 0x31c1924b3f82ea 0x95405187049683 0x248441e4b4385f2 0x234649088d0907b) (w 0x185c3168b45918a 0x1cd4303820d0436 0x2d261858728968f 0x9525a5c09f04a9)))) (q (q (q (w 0x3941924b4d80a2 0x18025a8c30b169f 0x3841924b538992 0x2d5e29d875096ab) (w 0x21845acc9151225 0x1f5e3eb889c96b7 0x18825aec5351531 0x2d340434b5f8d46)) (q (w 0x8fa5b0c3e305ee 0x15ec2f04b6383fe 0x1cc3e787f296cb 0x1fce07283288f9f) (w 0xc9a032c0650529 0x39c1934b678726 0x13442c084ee96d3 0x2db6480871a96d7))) (q (q (w 0x1e125b7c4930889 0x2dbc3104b718b02 0x2dbe53480e50c4a 0x24045b9c9211221) (w 0x147a5bac71b0f0a 0x248442f4b7789ba 0x2dee10d862c96f3 0x22925becb250dd9)) (q (w 0x2e064928b7f9216 0x21025c1c2330c75 0x2e1649288419216 0xc445c3c30f0021) (w 0x2e2e2db85e09713 0x2e360d180bf0215 0xc9a5c7c0df064d 0xc2c1a04b9181ca))))) (q (q (q (q (w 0x2e5618583209727 0x2e5e46a890b1249 0x17825ccc921123d 0x211a5cdc575038a) (w 0x1cf43a948478fb6 0xc925cfc535173b 0x242c46a4ba18e4e 0x247e5bc891e91ab)) (q (w 0x2de618583950641 0xc825c7c311171d 0x2e644794b87970e 0x2e965ac88f49747) (w 0x22ea5d3c4dd0a49 0x2eae4898ba9922a 0x230445f4bad8bc2 0x1d3a5d7c865117f))) (q (q (w 0x1dac3c94bb18e76 0x2ed62ca85069767 0x1d3227bc4f70c49 0x1ce43a64bb78e76) (w 0x2eee39083249773 0xcfc1a181a90219 0x2efe1858324977b 0xc945e0c7210e9d)) (q (w 0x2f16487887c9787 0x2f1e03984690fd6 0x1e825e4c6c10d72 0xc3c1904bcb878a) (w 0x25345348b86979b 0x2f3e2968750970f 0x69c0ae4bd18e7a 0x2f56187832697a7)))) (q (q (q (w 0x425ebcb991171 0x247c2044bd981b2 0x2f6e39f8750923f 0x4f2414c8ed1051) (w 0x14ec5514bdd81ca 0x1c941904bdf97ba 0x28c44a0801097c3 0x232648588c89283)) (q (w 0xa2c30d8a319066 0x2f9627080c497c7 0x2f9e4ab8aab010d 0x1c6a5efcbdf152d) (w 0x29c40084be989a2 0x2fae186832094e3 0x2812418c90f1061 0x297a5f6c9ef05ee))) (q (q (w 0x2fb65f682e905da 0x225a5f7c2e90499 0x2fc62f38ba99752 0x2fce18880d90645) (w 0x2f925fac39b0645 0x243c4034bf781be 0x2fee2ba84f497f3 0x5d441a88fb1029)) (q (w 0x2ff626884f0902b 0x2fc25ffc7d51179 0x141a5fdcbfb0aea 0xe6c1904c0189be) (w 0x160440a828a9807 0x187240ac3870d1a 0x28c6346828b1462 0x30161c3837b148d)))))) (q (q (q (q (q (w 0x231a603c3d906d5 0x302e47a8c09922a 0x21a606c6f50c3a 0x2dbc1924c0f85c6) (w 0x8c40434b6f953a 0x181c09c8a9f03a6 0x1a3454b8be301ca 0xe1c4a68a95102a)) (q (w 0x300c552825116de 0x253452789f51712 0x64009803914d2 0xfc0448017002a) (w 0x30460758091011e 0x246441ac8fb1069 0x1f6e3ed88189827 0x21a40cc3db0679))) (q (q (w 0x305e1578c15833e 0x205c60cc8c11235 0xc5419e48178f12 0x1c841a24c1b8456) (w 0x8bc40c83db183b 0x232c47d889a9033 0xf5e1eb8086983f 0xa44149849900cd)) (q (w 0x308e45d85e69843 0x308418f81ff17b1 0xba45f783971712 0x7a429e813e97b3) (w 0x29a44a68bd89843 0x58c01f80890072 0xc541a14bd99822 0x2f645274c118456)))) (q (q (q (w 0xba412a4bd9807e 0x309e47d8918984b 0x304e1458c130f05 0x30a61a0871d06d5) (w 0xfc01d8bd91311 0x17442a9879097b3 0xfcc5f181af0ce2 0x1cf429e81330c0e)) (q (w 0x1d5454f871d0e72 0x44115822d0e9e 0xc9415680d9010e 0xe544fa8a9504a2) (w 0x2a945348b890642 0x2e241c08b6f102a 0x29a44fa8aa317be 0x9541fd8091002e))) (q (q (w 0x23c075814317b2 0x6400a8089007e 0x1e1200bc0390026 0x205c0ba40918e22) (w 0x2a9455085810cfe 0x9541b983a505da 0x2f7c5c48b6f0642 0xe44a6801714d2)) (q (w 0x23c01f80150026 0x1d7c3c2401781d6 0x20565a286308ba3 0x1e0a40bc1d5010d) (w 0x2a6a5b7c7590d1a 0x9445fd8229102e 0x3640728011152e 0x2a54534813f027a))))) (q (q (q (q (w 0x2f663b58790902f 0xc825efc53d0ea9 0x8cc1284be3874a 0x124c24887909857) (w 0x1d141f78340985b 0x19c42b18790985f 0xec00b89889863 0x24544084017807e)) (q (w 0xfc00b89d29023 0xad40434017807a 0x30d617282529867 0x21a61bc26d0525) (w 0xf4c1a04c39845e 0x30f62b985e69877 0x21a61fc2f704a9 0x2442620c3e107c6))) (q (q (w 0x31163d08c439732 0x53c2a7854d09e5 0x3dc3fd87c1100e 0x64001800117fa) (w 0x5c01d806b002a 0x16841d087948003 0x1ae3b7847c8007 0x5c4d7454d8eda)) (q (w 0x1f446114017807e 0x2a9444b85730f83 0xc7c54b83a70002 0x253454d8b89169e) (w 0x38409c81dd14d2 0x23c01f8039002e 0xc92000c0eb0126 0x44c4401781ce)))) (q (q (q (w 0xd02000c03f0076 0x67c61947d187ce 0x201e0cd836b06de 0xf5a44bc5b70f41) (w 0x2fc427a43d587aa 0x1d0c3da43d78ae6 0xfac0434c238b92 0x1d141a04c3387d2)) (q (w 0x31261ba8a46988f 0x2a6c54c8533102d 0x205e4a68bfb17fa 0x226440b8b4f152d) (w 0x26bc0b688130faa 0x1f564a68a691712 0xf5c55283a7063d 0x5c54b431f81c2))) (q (q (w 0x4e40ee8a9b063e 0x29a45c487d501c2 0xdcc190431f929a 0x25345c4831f07af) (w 0x64009803914d2 0x23c01f8089002a 0x600080eb0126 0x4e18283af06b9)) (q (w 0x1bd200ac87d08d1 0x1d2c1a040199816 0xc7e35f86ea811f 0xfc01d80011311) (w 0x601e803f13a6 0x245c01ec90b1131 0x1e145ad8408807f 0x94a3eac75f075e))))))) (q (q (q (q (q (q (w 0x1e82409c2bb0562 0xd6a386c70d0e26 0x1c1c3d148178eca 0x1cb431647a38f4a) (w 0x8541198b010c0e 0x1174049845a8f4b 0x2e2626885129133 0x1e5434a86a500d5)) (q (w 0x1d643c1406b8f2e 0x312e25d86f497f7 0x16dc3d14c4d85b2 0x21ec2344c4f8d7e) (w 0xac404347bd8f7a 0xb9c043487b814a 0xb940434c5185f6 0x2dce5b9884e98a7))) (q (q (w 0x18d262ac0ff010d 0x1a5437e4c578d9a 0xe6c3ca4c598d9e 0x31761cd8bb298b7) (w 0x21a62fc4430a09 0x2162630c1a1014a 0x1cc1e887ef11da 0x21661c48bea87a3)) (q (w 0x318e0f282f50831 0x1532450c9211141 0x1ae03587930922 0x153630b870f0f05) (w 0x1112463c8c71226 0x31143c144fb89f6 0x31163af83c50e62 0xd0a632c1030685)))) (q (q (q (w 0x1c3c30b4c678616 0x68c0b04c698f0e 0xacc0ff827498d7 0x11a43e4888084eb) (w 0x2206115833e8f93 0x932636c6ab0c41 0xbdc382412d825a 0x31c6081834098df)) (q (w 0x13d2639c53d0ea1 0x14d43a84c758856 0x31e61d6833e98ef 0x2ff263dc43109e9) (w 0x1c542784c7d8862 0x1a0c30b4c7f8c32 0x15d463d4c818c0e 0x31ae05f8c6a9907))) (q (q (w 0x3216218864d0c39 0x2402643c1030a49 0x13c45f488951242 0x240630384d10e66) (w 0x13b25f4c6070c29 0x30244164c8989a2 0x21fe43f84689917 0x1d3a646c1070685)) (q (w 0x1dac5878c8f8e3a 0x324e25a85e69923 0xc9a64ac4950c4d 0x12343cb4c9781c2) (w 0x8cc19f4c99891e 0xaae15582729937 0x18aa0b0c1a702c1 0x327e2258c9d8c0e))))) (q (q (q (q (w 0x1d423f5c7eb00e5 0x19fc3c14ca18a6e 0x201660c88049947 0x1e04465cc271195) (w 0x32962808624984f 0x1852653c1bf0bcd 0xb7c0434ca99196 0x112c3184cab85de)) (q (w 0x32be1158bbc995b 0x1e0c658cba50de9 0x32d629887509967 0x1e1c65bc03f09dd) (w 0x10ac33886269973 0x2fa62188be89977 0x13ba65ec2150685 0x15cc2774cbf8e22))) (q (q (w 0x18343078b2c9983 0x13c460f86149987 0x185a662c4d10862 0x1c4c38b87871196) (w 0x332638e833e998f 0x1422665c3990651 0x2c8a666c3250e4e 0xfc3c24ccf86f2)) (q (w 0xae460a4cd19982 0x117a60ac3430682 0x162c2b04cd3896e 0x335e2d0850699ab) (w 0xc9a463c915118d 0x11a266cc30d0722 0x15ec3c24885910a 0x244266ec75f19b7)))) (q (q (q (w 0x4c40294cdf91a2 0xba42094131813e 0x12d43e0891299c3 0x2b9c39b8a2a8f83) (w 0x2c1439a8a2a9227 0x149c27185d499c7 0x1a943c84ce58a4a 0x2292674c71d19cf)) (q (w 0x2ffe2f088a597fe 0x116c28888a110e1 0x1d04368863499d7 0x1f7648487dc99db) (w 0x21aa677c0eb0a29 0x1d643d0486b9212 0x135c2d8851099e3 0x33d6136829099e7))) (q (q (w 0x1ca267bc66b04e1 0x11bc2d34cf98e96 0x1b4431b45a78b5a 0x12d437a45ad8e82) (w 0x1a343438af699f7 0x33fe268851499fb 0x227644e8c190f11 0x306625484a30e05)) (q (w 0x1ede3dc871d0f6d 0x1ee61f683ef010d 0x19a419f82330db5 0x1edc3da84a90e4a) (w 0xbd460746698e8a 0xf741ed8086981f 0x340e117833e9a03 0xd0419f80ff1871)))))) (q (q (q (q (q (w 0x341626884ee9873 0x148a683c25f06b5 0x13ac30c4d0981fa 0x58c2d544eb8e2a) (w 0x29242db8a3a8b57 0x15641b54d0b947a 0x19c43c04d0d8aae 0xdb439283669a1f)) (q (w 0xdb647687ee86cf 0x149a3f7c7590f09 0x180a290c5210e3e 0xfe2293c4a70946) (w 0x1bfa688c07900ee 0x1d1c31b4d138d6e 0x1fa4486881c9a2b 0x14420e6c073039a))) (q (q (w 0x94a40ec5df08aa 0x16f45e34d17842a 0xf643db45bf8b7e 0x123424b87009a33) (w 0x347636787b29a37 0x1e1268fc1030a41 0x1d141a34d21996e 0xd1e019803512ee)) (q (w 0x348e2ab85530f69 0x34963a581090681 0x1b2443e890f11cd 0x2041f9487d88d2) (w 0x1f0c40443f387ea 0xda21fac14f000a 0x9b41b447c38ef2 0xbcc17080869013)))) (q (q (q (w 0xbce4908b6c85c3 0x305a5b6c1070681 0x24844274c17814a 0x215e4348856909f) (w 0x12693c43108b9 0x2f1445847bf8f7e 0x1ddc3dd4bc588d2 0xdb40394d298e8a)) (q (w 0x34ae65f878486db 0x34b635f86070c59 0x4c25c6c0331719 0xadc67b41318062) (w 0x15e018805699ef 0x114a087c033021d 0x12a436f4453884e 0x114621384508dbf))) (q (q (w 0x174a2ebc4a70bad 0x129c2ec45d3894e 0x1b7625486dc8bb3 0x139a223c425088d) (w 0x129c2ea44e78852 0x8fe01a823e8bab 0x1b6a11dc0350475 0xd411e46db8952)) (q (w 0x2d8e1598b62847b 0x42a088c0330221 0xcc089410b8066 0x436019810c8227) (w 0x1332265c4a30995 0xc402944cd8946 0x156018805480a7 0x2f8a222c4250889))))) (q (q (q (q (w 0x129c6304d2f861e 0x21ee254887a98c3 0x34a25c9c73f1725 0xac07b4d2987ce) (w 0x130624d84c081ef 0x113225ec49b0979 0xbc227444d805e 0x12e014804a889f)) (q (w 0x13a026c0290099 0x107421f404f8052 0x110620e8440887f 0x17022e1c49f0b85) (w 0x127c2e245c1893e 0x1b2e25086ca8b8b 0x12fa364c4a10d91 0x108c30844bf8936))) (q (q (w 0x136e21084da8c23 0x892113c02d044d 0x109427d4225805a 0x335626f8cd489f7) (w 0x30a258cc7351631 0x19145a34c298626 0x201e0418806968f 0x330a035c42500d5)) (q (w 0x128443e4cc38846 0x1f561bc87d490fb 0x1259fc37b167d 0x1f2c00247c78f8e) (w 0x1f2e3e98024800b 0x1ca012c7d90049 0x1fa403947d38fda 0x1ce3f880728fb3)))) (q (q (q (w 0x2623f4c7f50131 0x1fe405c40998fee 0x66640d81988173 0x7f23f6c82103f9) (w 0x207c0fe47f19046 0xaa641c82a883fb 0x1222234c88308d1 0x222424447f59116)) (q (w 0x122644384888fef 0x154226dc89309b5 0x22b42a847f9915e 0x184646186108aa3) (w 0x198240dc8e10cc1 0x2374330481f91c6 0x198646f86609043 0x1c6a411c9030e35))) (q (q (w 0x241c38d4839920a 0x7f649081fc8e37 0x20822a8c9210aa1 0x23ec43b48219242) (w 0x220e47d88d690ef 0x1fc2443c8fb11f1 0x23ec15447f191f6 0x1fde47d87f68553)) (q (w 0x21e240dc8fb1035 0x230445448799182 0x1fd646087f49113 0x21423fcc8c10ff1) (w 0x24543f64851922a 0x208e48a88228fdb 0x1f2a43ac90b10e9 0x242c41c47cb9216)))))))) (q (q (q (q (q (q (q (w 0x20de43488369073 0x92417c869105d 0x21a405c402590d2 0x66643481988173) (w 0x1f62434c90d11c9 0x243c3f247d9921a 0x1efe48787be8fcb 0x21b200ac90f0029)) (q (w 0x2424413486d9212 0x21264848848904f 0x1f1a445c8ed11d5 0x22d43ef47c791da) (w 0x1645a80048fbf 0x11a2039c8b500e5 0x21743f04469916a 0x1f9e42e87e68fc3))) (q (q (w 0x20323ffc85d0ffd 0x217442d480d90ba 0x1096212801090b7 0x42236c46d0021) (w 0x11e400844298852 0x109e213801088f3 0x4223bc4770021 0x29a4008485d94da)) (q (w 0x22a64f980109127 0x42456c9d10021 0x29f400848af9522 0x23064d68010916b) (w 0x42461ca810021 0x293400848d794ea 0x237e509801091bb 0x42470ca890021)))) (q (q (q (w 0x2a3400848e3930e 0x23ae53c801091cb 0x11f2008ca850021 0x3c23e400d801a) (w 0x11f64a4847c801f 0x113a226c41f0899 0x1274226444f883e 0x113e24e844e889b)) (q (w 0x114a42ec95310b9 0x12942284453894a 0x23b601a8b6288a3 0x11f2213c037084d) (w 0x1dbc66a447d92a6 0x224e4a6889291f3 0x22b2454c9391151 0x25dc45748ad926a))) (q (q (w 0x22d64b188b4915f 0x230a460c9311181 0x256c46b48c392ce 0x23ee4ab8a7091af) (w 0x237a46ec94511b9 0x25bc47048df927a 0x238e49788e291c3 0x23aa472c97311c9)) (q (w 0x25ac00848eb92be 0x201e03e88068023 0x2d82481c7491705 0x3446e490587c2) (w 0x2426212850a920f 0x1422485c7270a15 0x1ddc603490d8e46 0x148c3a38452921f))))) (q (q (q (q (w 0x1f3c45b49158a42 0x24c626487049243 0x5ba4a4c7230a0d 0x263a4abc57b038a) (w 0x1c743a8495f869a 0x1dc17f49878f2a 0x27466478794935b 0x124c22249f38736)) (q (w 0x293631286211427 0x29a639d873d15bd 0x29b61a4834b12f5 0x3202538c2d10de9) (w 0xd3c4bf4a75841a 0x1bd253cca6d1392 0xe6c4c34a7d859a 0x2cf24c3ca2d148e))) (q (q (w 0x344704a8184b2 0x16bc3da4a85801e 0x29b44f989829513 0x2a361a6899d1336) (w 0xd3c548c9f3141d 0x2a345138a2912fe 0x29b44f989cc96c3 0x2d844e489e713ca)) (q (w 0x3c00688c096c3 0x3c006894096c7 0x3c00688e29707 0x1dbc3578a84980f) (w 0x32063ca87970eda 0x1ca266acb990f3d 0x3c4544d31861e 0x19446934d33801a)))) (q (q (q (w 0x34d62588bc69a4f 0x34de18880dd0645 0x23bc3644d3991d6 0x1a0c64248ef80e6) (w 0x34f606e88e09a77 0x31c1944d3f8652 0x294c00789069a83 0x350e26a84ee920f)) (q (w 0xa2a6a2c00d1169 0x2d1a165c2cb00b6 0x183c0fe4d478d6e 0x138c3944d4984b6) (w 0x16cc2dd8bc69a97 0x353e1a6899a9a9b 0x1e5a640cac11901 0x1dbc3ca4d518d4e))) (q (q (w 0x1e5c34a86a5150a 0x1cf43a74d539582 0x355e30386309aab 0x113a6acc87511ed) (w 0x1e7a6adc7d310da 0x225a6aec72d0d7e 0xe9c07448978e5e 0x12dc2568d4c9abf)) (q (w 0x358e39f874e9ac3 0x15c44424d6592fe 0x10c430c4d678aca 0x35ae15886da9ad3) (w 0xb3434184b51819 0x35b65c08510981b 0x91c22e4d6f8f3a 0x18ec15d86dc848f)))))) (q (q (q (q (q (w 0xdcc5ca4d718c6a 0x35d63b28d5c9ae7 0x8f26bbc765112d 0xd3c6b24d798572) (w 0x30e06187289af7 0x35f6068857509dd 0x23f26bfc3a71729 0x175428f48fd917e)) (q (w 0x302c3764d818212 0x361659a84f49b07 0x2864007800d11bd 0x362605d810c9b0f) (w 0x362e19f83430352 0x185a6c6c6630db5 0xed444b4d8f841a 0x358c5484d918eca))) (q (q (w 0x1862548ca8d1af6 0x30244394d7b919e 0x365622e86191b27 0x22326cbc25f178d) (w 0x1f4a3dec4bf0f7a 0x18d26ccc3bd077e 0x14926cdc4490d6e 0x130c3824d819b02)) (q (w 0x1ce439f8a2a9b3b 0x3400780109b3f 0x368e6b18a149b43 0x32aa6d2cd6313d5) (w 0x369e20d841507ba 0x1e526d4c14706c1 0x358c50d4dab874e 0x221407787ce9b5b)))) (q (q (q (w 0x36c65d186ec9b5f 0x36ce0a185af0ac1 0x266a6dac72f15c5 0x300c5304db7869e) (w 0x36e6513830b1b6e 0x13ba6ddcb95144d 0x185a6dec4d30aca 0x1e72339c6730c12)) (q (w 0x36e26dfc6bf0e5a 0x33ea548ca8d1522 0xe5c5ca4cfb8ca6 0x37061d6879e9b73) (w 0xc92645cc8b0491 0xf746284dc381d2 0x371e6b18b0c9b8b 0x2a365468a911452))) (q (q (w 0x2a46007800d1159 0x24926e4c3111159 0x220c3154dcb9072 0x1cf465a4dcd924e) (w 0x2a464eb8a909b9f 0x2a344f28d6316c1 0x187421b8014951b 0x1b0c3cf4b618ce6)) (q (w 0xbca6e8c765078e 0x374e103860b09d6 0x3756250849f0f39 0x62e0c4818b0f41) (w 0x134c2b285b30aa1 0x108420e84f09baf 0x376e1858c029bb3 0x1ca232dc65b0f39))))) (q (q (q (q (w 0x120427a4ddd8852 0x12843794ddf8906 0xc2c1914de18936 0xe6c1d389a89bc7) (w 0x379e2b285e09bcb 0x1f143f586bd10fd 0x37447146bd8f7e 0x37ae0e185e69bd3)) (q (w 0x26343b6876f180d 0x37b61038616980f 0xf361e683cb0fd5 0x35126f7c2150c59) (w 0x2bdc55b86a5001e 0x368655e8da09a8b 0x36826f8c69f0d56 0x18026d0c6a70d5e))) (q (q (w 0x37c46a24df38986 0x37d634f87909a8b 0x1e826fbcb9512fd 0x344724df98b5e) (w 0x1b2a6fdcac5001e 0x1a0400a4dfd91ce 0x10525b0c67316c2 0x18aa6e2c41b1b8a)) (q (w 0x1dbc5484dff8d72 0x1e5c35286951c03 0x2f1a701c39b18b6 0x2ad655a8a7b12c2) (w 0x27dc49b89f1178d 0x189e63a862693ef 0x13b263ac60b1bd9 0x23aa6f6c421083a)))) (q (q (q (w 0xd72702c9b901ba 0xe5c4d1418d831a 0xf7c6234e078732 0x382635d879e988f) (w 0x382e4dc83a313fd 0x38364df83a31409 0x53a707c4d309d9 0xf143cf4e1197f2)) (q (w 0x385618788e29c27 0x31fa70bc0c709e9 0x302459a843d041e 0xc44187894098ff) (w 0x1f1270dc3211c33 0x1ec270ec87f0c16 0x18c270fc6cf0ee6 0x182430a4e218e2a))) (q (q (w 0x1d7c1bf8b709c47 0x389e06e88fa9c4b 0x1782714c8e70d91 0x363a0c3c187032a) (w 0xbbc0324e2b8c12 0x38b6215862480cb 0x38be48b803d09d9 0x38c65ac8b250f05)) (q (w 0x38ce48b803d09e9 0x1e126ebc14b1bad 0xf043e94e3596b2 0x31c27843c38786) (w 0x185438a83291c6f 0x245a71cc03d1192 0x38ee3c0846110ea 0x178271ec573096a))))))) (q (q (q (q (q (q (w 0x16dc6608513022e 0x45e2b984d10e5e 0x1bb425d84b11791 0x6fc61e4bc98dea) (w 0x6cc0b74e3f896a 0x71c61e4e41828a 0xc3c47041c78976 0x2eac71f4c3d8622)) (q (w 0xd3c5074e3f9c4a 0xe8c5ca4e43869a 0x391e43b889a9c8b 0x39262b98e330f01) (w 0x2b7a725ce071729 0x32ca726caeb196a 0x1e12727c687059a 0x3946269856b1c5e))) (q (q (w 0x19640a7880d1109 0xd74059835b06ba 0x185438a84ec8cb3 0x395621886511ca7) (w 0x363a72bc3990645 0xe5c20d4e598d1a 0x1cf42a04e5b85e2 0x397e3aa8e5d8e9e)) (q (w 0x3442c08e331c49 0x374c10787cc9cc3 0x1c2c26a84eb110a 0x13b434586790e32) (w 0x194463d8e551ca2 0x232401e89110862 0x374e2b98785122e 0x13d46de842d178d)))) (q (q (q (w 0x39960638bbe9cc7 0x2e642888d9b0f39 0x1baa6cdc72f1142 0x1e72733c783174a) (w 0x1e0a734c72f0b6e 0x1a34735cb3b1232 0x1adc3154e6d9cb2 0x386e1b98e1a9cdf)) (q (w 0x2fec738cba50dd9 0x39d61cc89a69ce7 0x347273bce19163d 0x34763bc83e70e8a) (w 0x3be07780ed1679 0x39e626b84d91659 0x3152715c67b1c55 0x340419f83410472))) (q (q (w 0x30606081128473 0x42a62ac8831085 0x21b443f4e7b833a 0x16bc3014e7d889a) (w 0x31e610a8c789cff 0xcfa61dc3131875 0xe441904e818616 0x1852742c30d1d07)) (q (w 0x1b8c22d4e879b06 0x226c46888770c56 0x112c6628bfd112a 0x3a2621886070e66) (w 0x9c2629c2f918a5 0x55c1b5427183fe 0xc6440441578636 0x9c615982709013))))) (q (q (q (q (w 0x31ec745cc1f0c39 0x2dda746c4310ca2 0x1e0a747c73d0a5a 0xb44343840916b6) (w 0x160465b8e2496b7 0x221c4314cb781a2 0x3a4620486f510c7 0x245a749c3791c35)) (q (w 0x1d7c5144e959072 0x342c2f04e97941a 0x18c274cca3d0a5a 0xc3c2124e9b91a2) (w 0xc9466683111d3b 0x1a643558b82999b 0x39bc3d84e9f946e 0x30b661684469d43))) (q (q (w 0x3a8e2838491088d 0x23f62f388fd0de9 0x1e52752c39b0651 0x161c74f4ea78b26) (w 0x1e5a754c7950f26 0x1db474f8b830b2e 0x3a7e51b8ea90ede 0x187a754c88911b1)) (q (w 0x32ba035c69f00d6 0x71447e4caf861e 0x28fa47ec575096a 0x165c5c14eab9666) (w 0x1e4c3cb876f0eda 0x1b1c2df4ead946e 0x144431588990cae 0x1cbc303844b0c2a)))) (q (q (q (w 0x21dc44a88d11142 0x2602757c89b1676 0x12ac08c85fd0a7a 0x144422d845d0b5e) (w 0x233445088790a2a 0x10c46628615118a 0x112c39984d10c0e 0x3ace60f84ec9d63)) (q (w 0x10c42b18eb58c2a 0x190c30384d11d62 0x1cfc1a58a0c9d63 0x14f475bc9810e9e) (w 0x293275cca2d0eaa 0x2ec45204ebb89d2 0xfec2c989869d7b 0x261e75c85370efe))) (q (q (w 0x3a7e75c839b1d3d 0x27b458d868f1d5d 0x3ab43c8839f0ac6 0x28cc75884310ce2) (w 0x3ae449f8a2f146a 0x373c51d84d1191e 0x3a7c51f89871472 0x1cec52087391492)) (q (w 0x261c3218a40930f 0x28fc3a7873b1466 0x2cd445149879d3e 0x14442258a329d3f) (w 0x134427788951142 0x342c06384ff1472 0x158c1918a411476 0x1c84395873b0e7a)))))) (q (q (q (q (q (w 0x323c59b874f0f2a 0x3ab64c3839b0eaa 0x13442778e9f0a21 0x3ae63b687929d63) (w 0x39a275fc2f50835 0x222449285110e22 0x3b0631588d911aa 0x186422e82430c61)) (q (w 0x229c60488771106 0xe944f642439146 0x3b1659a84ee9d87 0x18aa763c6830dd9) (w 0x2e8c6274ec98896 0x28ec35f83bb0de6 0x1cfc39e8a49141a 0x2904323874f0e72))) (q (q (w 0x28b451984b51762 0x1bce4c38a3d1d5a 0x158c4d381c50bc5 0x19c43c987910752) (w 0x1bcc16889ed063e 0x24a445f8d0b0e3a 0xeec6278927110e 0x3ab4516873f141a)) (q (w 0x1cec52087391492 0x261c51e873d1476 0x261c51e84b50c8e 0x1d3c519873b1482) (w 0x2c6c6188be88753 0x12b44518eaf1812 0x112c2688ceb0a22 0x1cf45248d0b1476)))) (q (q (q (w 0x28d438e872b0e72 0x28f4274893f145e 0x10c43218613130e 0x190c30382428bc7) (w 0x3aac2f1874e8487 0x1d521d4c3a91486 0xea451c85e38a76 0x1b7a1d4ca331d7a)) (q (w 0x1bce38286fd0562 0x186a4c3c61f0916 0xea475b4a2f8e2a 0x28ca1d4cead145a) (w 0x12ec69a4b1b8c8e 0x30c63b1879c9747 0x18aa627c58b0a0d 0x10bc30a4ceb8e2a))) (q (q (w 0x3aae3b18bc69a6b 0x21c2756c4dd0a09 0x3abe22d862b11a2 0x95275bc2bf049d) (w 0x13442884ebd857e 0x3aae3b08eaa9d97 0x13b2181c3031979 0x147431d4ba99752)) (q (w 0x50405d8112997b 0x1f8c0304ecd827e 0x1a643104ecf8fb2 0x3b4e1198c669da3) (w 0x34926b8ced11ae1 0x14946728727035a 0x1d843cf4ce58a42 0x18aa768c6e51746))))) (q (q (q (q (w 0x42a76acd5d0e1e 0x147c0d58ed78176 0x12d42f24ed98a4a 0x188435584449db7) (w 0x3aa428b4edd8c4a 0x1852770c6311dbf 0x1afc64f4ee38856 0x3946664c9f8e5e)) (q (w 0x3b9e15c83f69dcb 0x3272696c6411a59 0x3276320872d0d7e 0x3ba63c08bab0bbd) (w 0x3bae45f881d09d9 0x245c48d88a1007a 0x1d6439787851222 0x28f42b98a491a16))) (q (q (w 0x2fea776ca3b09a2 0x337e33f8c9f19be 0x2e5e6ae8b970c65 0x1412777cb5917f5) (w 0x14c45ed4ef18ac6 0x2eae5d587889de7 0x3bd633f864d1965 0xba412a806500a5)) (q (w 0x1a1c73b89ec80cb 0x3b1676288ba9cef 0x38f25e7c73f179d 0x10c43268e490246) (w 0x391c23041238cfe 0x391e73281249c7b 0x291a77bc0bb177d 0x2d9273bc3a91cee)))) (q (q (q (w 0x191c18f4ef9837e 0x2eb43c24efb896a 0x13442b98cd0975b 0x1b0c35d8bc699a3) (w 0x3bfe29b8bda9dfb 0x1e22780c70f0f01 0x1cfc5ab4cb19962 0x3c162bd8cb09e07)) (q (w 0x226a750c5af1d41 0x16c45e34f079106 0x1ce45ab4f098b72 0x2e5e35f8b969e17) (w 0x1d643c08ba5063d 0x3c3659a84ec863f 0x159c43f4f0f91a6 0x121e3c28783090e))) (q (q (w 0x342c51c85730bbd 0xea452385350a76 0x14f46854f11947a 0x35042774f138a6a) (w 0x291c29e8a3d0ae6 0x14ec51c84d10752 0x23ba78ac5351476 0xf2c3718657096e)) (q (w 0x1e0478881870896 0x2e242888cf10f3a 0x22845cc8917117a 0x24fc51a8895007a) (w 0x358c50687310eb2 0x28f42b98a491e26 0x13441d48a470a7a 0x14d451d853b1472))))))))) (q (q (q (q (q (q (q (q (w 0x28e477683731e2a 0x291c29a853d0a76 0x85412743cb8752 0x18546c9845a8caf) (w 0x2cdc1e587548dc7 0x23be39d8c768797 0x260249fcc431ab9 0x36c21e5ca330796)) (q (w 0x1f1251acd5d0d7e 0x35642304d938192 0x19fc7434d598dea 0x248c60486149d0f) (w 0x3c4639d863a9ddb 0x2ed26d8cdb10f3d 0x112c67f4bb581ce 0x2cb2789c73501e2))) (q (q (w 0x1782103c679040e 0x283278ac7a117ae 0x3c5e1e58d63069a 0x1e8278cc5730bc1) (w 0x3c6e5bf8759124a 0x141262acc550c61 0x6ac0854f1d8856 0x3c861cc841a9e3f)) (q (w 0x269a791c07900a5 0xf2c06380d11996 0x269c0f18f209e4b 0x34146608581147a) (w 0x3c9426883a9148e 0x15cc0488cc09e43 0x2fea048cb59166a 0x14dc3aa4f259196)))) (q (q (q (w 0x3ca63208a349e4f 0x28e2795cb371491 0x3cb629b8a3b1e42 0x1f263e488b30b89) (w 0x22ce3ad867d0f05 0x3cbe26e852d0a0d 0x39dc35f8b1b1ce5 0x291c15f82f71486)) (q (w 0x272c5d88a410752 0x30fc5214b1b9e2e 0x28b478b89cb1cee 0x358c50683cb0696) (w 0x1d645ac87831e63 0x28b2799c3a9148e 0x28341e5834b1636 0x3c5c4e582551ac6))) (q (q (w 0x176c6aa8d0a9e2f 0x373c7964d0b8f32 0x33c43aa8d0b147a 0x244448b8b99007a) (w 0x291c1e5834b145a 0x358c50687310752 0x1c1405180529a17 0x2fec3388e771486)) (q (w 0x4541d48a471a16 0x28341e5834b145a 0x28b478b8b1b1ac6 0x358c50683cb0696) (w 0x1c8409883249487 0x3ccc685c74f0832 0x28341e5834b145a 0x39de52183ad1ac6))))) (q (q (q (q (w 0xd2c5168d0b1e61 0x342e6b18a0d0796 0x14dc74c857b1479 0x28ec4d38f211472) (w 0x106439e83990362 0x291c3aa874f0826 0xf2c1a58a2d0752 0x245c01e8d63141a)) (q (w 0x1d643cc8d0b0f06 0x290c1d683a9148e 0x28b458d8e771176 0x358c50683cb0696) (w 0x1e1a1d4ce1b1e56 0x12ac38143cb8e22 0x13242e680869477 0x1442521c7010f6e))) (q (q (w 0x17243d84b1b9c42 0x39de0e780869a17 0x93a74cc6cd0c6d 0x77c73b4f1785ee) (w 0xa6c14c862c9cef 0x3c8641387d28533 0x3cae0a0819d0279 0x1eca796c0ff027d)) (q (w 0x8e2798c6d907c2 0x1d0479842398e92 0x1d2c2978ba69e63 0x3fc1a24ba78206) (w 0xbd41718d01010e 0x38763048e1c868b 0x3cce2b485b30bc1 0x13c479ac7150c29)))) (q (q (q (w 0x3ce61bd835c9e6f 0x352a64ac4991929 0x80a6a5c7750e86 0x2a1279dc2b50572) (w 0x3cf656086a50d2a 0x2b0434c86ab1509 0x1c3c38a8d6e9e7f 0x112c39785b71d82)) (q (w 0x1444388879c9adf 0x249446c88890e5e 0x307419e4ec191aa 0x2e642df87a0867b) (w 0x3bd448884af0972 0x36c435d86c30f06 0x1d64397867f0c9a 0x2d8e4d98b62983b))) (q (q (w 0x2b740df85b716c9 0x27fa7a0c99515d2 0x3d045b787850af6 0x248c4948b59117e) (w 0x3bdc1a14f418eb2 0x30aa77bc2330616 0x1d4c5de812f825e 0x8cc18583430066)) (q (w 0xc2c1a18ef7197a 0x3232615c7530466 0x1d6466d4c8d862e 0x3bde2bd8bac99b7) (w 0x28612780a104a1 0x33527a1c315084d 0x2fec73989110802 0x10063ac872d0d7e)))))) (q (q (q (q (q (w 0xd0a66ac055027d 0x1ed27a2c315046e 0x1f4a7a3c5c70eea 0x432131c87f04c6) (w 0x16dc5714f498346 0x3d2e3a2874b161e 0xe6c52283b514c1 0x1d9c1ae4f4d872a)) (q (w 0xdb44058bc7029e 0x2e8c37288209017 0xa5c04587d29e9f 0x17141da835b0812) (w 0x127c3df87c51162 0x108420e84f28117 0x181c320862c852f 0xc141e283389ea3))) (q (q (w 0x3d565ac8b6e9ea7 0x1c0c15d86630dbd 0x20140924f578e0a 0x12a425387b0900b) (w 0x3d4c5c288969eb3 0x2e1639780f1078a 0x34b27adc5751e29 0xccc44b4f5d8e5a)) (q (w 0x16dc4508b991712 0x3b142f04f5f8e5e 0x181c32086169d8b 0x1fac2dd87a09ec3) (w 0x3d821e6c731079a 0x1b543d94f638cfe 0xf4c2094f6587c2 0x3da64508b889ecf)))) (q (q (q (w 0x3dae018803504a5 0x3db6532834b1455 0x141c28280df0849 0x3dc61e28d749edf) (w 0x3d8a7b9ce9f1711 0x3412792c67f1e4a 0x228459a8b890236 0x15cc2f088b91176)) (q (w 0x3dde1c18b6e9eeb 0x33027bcc4031759 0x3dd4090811d1ee6 0xc146e5411d89a2) (w 0x237a6e5c7651b22 0x34dc1908f75861e 0x3df64d283a71ef7 0x1dc4186839506d5))) (q (q (w 0x36441da891e9eff 0x3e061b983950752 0x3447c1c5811a41 0x160444e84ee9f0b) (w 0x1adc378489d81a2 0x3e2633f8e729f0f 0x4727c5c3c51aed 0x3a4a08ec72f0b6e)) (q (w 0x3ca27c6c37317d6 0x25e2794c7590cfe 0x260c1d38f81038a 0x15d47624f8f8736) (w 0x124c3824ec5838a 0xef4363879e9f23 0x2e943c04f938e5a 0x234410a8f509f2b))))) (q (q (q (q (w 0x1bb41d688f3067e 0x1afc33f86411e52 0x2fc7a44f298e5a 0x3d4611983429e93) (w 0x14527cbc75f1971 0xc544404e219c42 0x19fc7358f629103 0x18c475485149f33)) (q (w 0x3aa6399870f0e22 0x3e6e01e8b4118f5 0xcfa7cec0df0649 0xc027cfc22f07da) (w 0x2852180c24f0142 0x298a7d0ca4f0696 0x179a7d1ca290696 0x6fc2bd8bab9756))) (q (q (w 0xc4406e83249f4b 0x3dd61888f749f4f 0x3ea601980350685 0x1e22751cea30a11) (w 0x7145d54fab9196 0x3a144be4bab8af6 0x2fa27d6ce930706 0x174a7d7c5731f56)) (q (w 0x3ec63d987b1035a 0x245c01e88c91ca5 0x12d47d24fb38f0e 0x3c476f862a9f6b) (w 0x3a227dbc7350896 0x315419c4fb981a2 0x12d47484c558e6a 0x22244664e918392)))) (q (q (q (w 0x3ef627387289f77 0x1e443c983a70b49 0x1b6c238847b0cc6 0x1dac3da87b1057a) (w 0x286c1a58a549f7f 0x287c1a58a589f83 0x295c1a58a1c9f87 0x16040688cb89f8b)) (q (w 0x97c3304fc789a2 0x222438d46618d72 0x234a7e5c5151f93 0x96c10486310fda) (w 0xc1430387350442 0x29741a58a228fdb 0x1c3c3888eb49f9b 0x3f0c2b981230862))) (q (q (w 0x48e33f8fa11f82 0x3d5c264805304a9 0x3f3e17b824f05ee 0x1c0c24780a70995) (w 0x3d5c1274fd18dfe 0x132a7e9c6f71eaf 0x1b7c2388fd5964e 0x3f6615d824e9faf)) (q (w 0x3f4e7e987051fae 0x1bfc381848f1fa9 0x2ec47e78fd39fa6 0x3f4a7e7cb3705ee) (w 0x181c7574fd3966e 0x10c4397844b0c86 0x263c4ca8991132e 0x1b8a7eac989133e))))))) (q (q (q (q (q (q (w 0x1bfa7ebc6430c0e 0x181c35b86e30ce2 0x3f54218844b0c86 0x263c4ca8991132e) (w 0x19c46894fd59312 0x190c30386e31d5e 0x2882689c4310896 0x344c7edca5b0696)) (q (w 0x3e847e28fc11f9a 0x1d3c6b1872b1faa 0x14c429b8fcf166e 0x1892689c7551fa6) (w 0x12ac2618d13088a 0x2cdc7e985371eae 0x33fa689cbb10eaa 0x2cd44448bfd0236))) (q (q (w 0xcfa08dc8d311b2 0x18c27abc3430352 0x3c6c2884fd38236 0x26741f981af0b5e) (w 0xe4c0e8817709a2 0x397c074898f074e 0x260c4cf897f0776 0x26747a08cf09e37)) (q (w 0x18944bc85b71f1e 0x14dc28080e71326 0x25fc22583bb1e36 0x267c4c889971306) (w 0xdcc08787551312 0x3d063ac8ef69e37 0x7244d28f811f46 0x3e3e2db83730696)))) (q (q (q (w 0x190c30380f11dc1 0x16dc7c78a5b141e 0x14040738fc30c4a 0x3f6a770c44b0a6e) (w 0x2ff421584310c4a 0x16bc28888a3166a 0x5dc26883f3035e 0x3a47e0839303a2)) (q (w 0x3f342258ee11cbe 0x3c6c7d08fc51eda 0x2f34192810f018e 0x1d5459b823f0016) (w 0x344c17282ed057e 0x1cf439587211762 0x43e7e78d630e9e 0x3f4a0bbc05304a1))) (q (q (w 0x112c21886430c0e 0xbe4087817687e7 0xd2c50c410f9a26 0x24ba5feca53131a) (w 0x3b864a2893d0696 0x10c47898fbb0c31 0x2cb278dc6070c86 0x5da7c7c42f086a)) (q (w 0x3b84629810f042a 0x344c17c8d6317fa 0xcd4318410f9f9e 0x222444185171a27) (w 0x225c2258929124e 0x190c39883bb0b6e 0x2c945fd4ee18c0e 0x190c3038cac964b))))) (q (q (q (q (w 0x22964528516995b 0x179a7e7c4b70bc9 0x14a27e9c4b70396 0x5da7eac4e5020e) (w 0x3f7611581778142 0x3bda7efc5af1e29 0x111c2854fe1870a 0x208612f88209fc7)) (q (w 0x355a657c00b195d 0xd2c4d44d578c86 0x3d544914fe5934a 0x3f9e18883209eab) (w 0x3fa6512834b14bd 0x35d27f5c22d0c6d 0x3446414fed9886 0x6fc2ba8bf11fdf))) (q (q (w 0x18842808a1297e3 0x284e3aa8bc30c4a 0x2f0e32386bf1add 0x3e8a08dc4310235) (w 0x17f430a85930cfe 0x12ac08f85170b5e 0x181c3238eaf08ba 0x19fc3c04eaf8896)) (q (w 0x158c2c98fa30eb2 0x3abc38f8f1c9fe3 0x3f047f885370ea2 0x2d6443c88890236) (w 0x112c46988d91812 0x1cb46e78fc5193e 0x237208dc6470d7e 0xd2c1d38bcd1a6e)))) (q (q (q (w 0x2fc47d18f7d1fca 0x3f145e88fc10246 0x46c7e184b51786 0x3f343238a131fb6) (w 0x3e847b68fe91762 0x338208dc10f166e 0x1c9c28f4123873e 0x38f671e84ec99c3)) (q (w 0xc4c11783e5067d 0x3404692808687cb 0x114601b84509d5f 0x35d25decfa91779) (w 0x1e4a46ac8d5124a 0x16cc73e4f1d8d32 0x2e047344e7d8b6e 0x3d263a58f489edb))) (q (q (w 0x3e861e98313067d 0x23827e2c43109e1 0x3f364b784531faa 0x14527edc31711c1) (w 0x33ae45088d119d6 0x185a7f2c6470896 0x13327f4c6070c86 0x2f34457448b8916)) (q (w 0x1b9c7a74ff19a6e 0x2a745e18adc9e9f 0x3c00688ae9fe7 0x45408d4ff59592) (w 0x4f404f80548237 0x44c09f4ff78276 0x2cf27fcc07700a2 0x3947514b3d8086)))))) (q (q (q (q (q (w 0x3ff61b98b129ff7 0xc94072834b133d 0x1c841cb8fff94ca 0x3ed2800c7391b3e) (w 0x2c2c55390038d0e 0x267c1a689e9021e 0x232c3c3500581ca 0x282c8028324a00f)) (q (w 0x2bcc6cf87212002 0x1ce44e28ffd1e4e 0xe6c7ff4ffd9626 0x367c3908ffd1622) (w 0x116a7fecb130e72 0x1e4a7ffc4b50c8e 0x1a4c31050018d3a 0x2eec0738ffca00b))) (q (q (w 0x40264688d569ffb 0x39e2805cf2b0225 0x145435c845b095e 0x23344508fe510f2) (w 0x21ca806c44b118a 0x231430c4f0d9e1a 0x404606c88aea01f 0x86c01c825113d1)) (q (w 0x21dc6ab845d042a 0x13c444a889b11a2 0x293457e86430862 0x1cac3908325018e) (w 0x2c1422584d11b3e 0x3ff456c8aa70e76 0x367e39c873d15ce 0x3ac01c80c70279)))) (q (q (q (w 0x1f5c28a845d09e2 0x231446688a110f2 0x181c32184310c32 0x13c27fec44b09a2) (w 0x112c21886311e0e 0x2fa2783c60709a2 0x1e5433885631d66 0x404e218871d0f26)) (q (w 0x37fa80ac39b00d5 0x11364378885089a 0x1132437c1ff0479 0x113626984d50f9a) (w 0x1c7415a82bd0cdd 0x29161d48a449bff 0x19a229c03708a5 0xc3470c5017892a))) (q (q (w 0x2a165608a849c33 0x34ca5c1ca371705 0x1a646f84d3393f2 0x368634e8da09be3) (w 0x389a6f4c0e11bd1 0x1a7c30f4e2781ce 0x3f563a58fd4a033 0x3d2a646c74b1919)) (q (w 0x1dc4034f4b8e7e 0x18f639d863c900f 0x342a643c74b190d 0x1d147cf4d0b8e86) (w 0x3d4e3988f529f3f 0x255a5f4c64317d1 0xc1c6a44957870a 0x375e3b48dd69a93))))) (q (q (q (q (w 0x386a728c75d1ca1 0x190464f4e1b86fa 0x33761bf8cdc993f 0x3052657c009195d) (w 0x1d2c6c04c159f52 0x2a361208a8c9b03 0x3932744c6471d11 0x108473c4e4d94d2)) (q (w 0x2eae1c28baa9cf3 0x3ee25c2c7651709 0x127c73e4fb98c82 0x33ae3998cea9cfb) (w 0x16fa6a6c49f1a99 0xac07745bf893e 0x3c2624f8f0881df 0x3bf25d1c49b1745))) (q (q (w 0x190c7d74efd8942 0x358624f8d609f5f 0x372a7c7c41d1f1d 0x1ccc7fe4dcb8e5e) (w 0x30363298c0c9ffb 0x1af27e6c74b1f99 0x37845e446bd8942 0xa5e14b8e629793)) (q (w 0x40326f0c49b1e9d 0x1afc25f4e638c8e 0x113c24087d9111a 0x177c04a87d310da) (w 0x64c250802b0bc2 0x207444b82a71712 0xf4276891b117e 0x1cbc2db8511122e)))) (q (q (q (w 0x2e6473488a109a2 0x15cc3ac87851222 0x21b63a48c2a889f 0x2d6a615c41f1cf9) (w 0x1ccc1f94b5b8706 0x30361068c0c87e7 0x1924c3c6a1130d 0x126c7684065873a)) (q (w 0x39f61858f74873b 0x325a731c7331cc5 0x14409c4c978e42 0x32442c587909da3) (w 0x3dd66cf874c9e9f 0x403635486971bf5 0x3b6626e8ed91d45 0x406e35086931bf5))) (q (q (w 0x2d9a80ec7410c69 0x11dc3be4b6781c2 0xfda3becddd08f2 0x3d5c19f8203056a) (w 0x408639f8c72a03f 0x408e2c084d11a41 0x714812c5b71e29 0x191473650278af6)) (q (w 0x34262728d08a053 0x1f0a815c6950f25 0x5641b547c38cce 0xbdc4e4502d8ef6) (w 0x40c617b841aa05f 0x1a34819c4311f65 0x105417d8c40a06b 0xc3419350378836)))))))) (q (q (q (q (q (q (q (w 0x1e84153879ca073 0x40ee48583268f3b 0x304e346820d1825 0x1c0281ec57309e9) (w 0x123c37f503f8d9e 0x39c66550418e06 0x411615e8fd0a087 0x13ba606c4311819)) (q (w 0x1afc6c15047899e 0x32e0658d429b07 0x361a069c0d318fd 0x27a263fc58b0b3a) (w 0x334a6a1c9e31786 0x125c3ca4047808e 0x14d42284cd38f26 0x412e33f861ca093))) (q (q (w 0x413657b86511541 0x413432786531539 0x276c6a189e0a09b 0x3a6a1c9dd13a6) (w 0x2f0c58146ad8d5a 0x1a6e34d86aca09f 0x2c32356c759112d 0x414657c8b070cfe)) (q (w 0x3192829c6bf1f11 0x8dc19f50558e7e 0x10f482550578e92 0xca282cc64f041e) (w 0x360c7b0505b81c2 0x3d5c1f280869b07 0x129c3d88ac89ec3 0x2ba282ecd9f0952)))) (q (q (q (w 0x6257acaf51fe6 0x18d200cc64d096a 0x36442e4ff38e76 0x129c2548d18a0bf) (w 0x418617b8c189a33 0x3e02831c39517d5 0x26345ef8ab3038a 0x1cf415f8aaf0696)) (q (w 0x358c3a78c191432 0x11d41d38b6320ba 0x1e34560846b08e6 0x2b023c6d06114a6) (w 0x2af43c68b130e9e 0x1ad45098ac08f1b 0x1e363c6847508d6 0x2c4e25284a91fe5))) (q (q (w 0x2b223c6c78d13ad 0x1d7c3ac8b831a52 0x11d4253846b0952 0x80c42e506188e6) (w 0x1e341768c18a0cb 0x10223c6cabd13ae 0xa3c38142d585aa 0x3d62147c4a30952)) (q (w 0x30665648d9f17c2 0x15cc613cc2717d1 0x12a41788702a0cf 0x112c55750698946) (w 0x1242fe845d0a62 0x31cc3c0898d0ac6 0x23245598879122e 0x2fa42189067119a))))) (q (q (q (q (w 0x41ae32284a3094e 0x17f4293859503d9 0x128c2538c730a6e 0x28620f6c08300f6) (w 0x7b45598b951dc2 0x41ac5558e8f155e 0x294c3ac84a5094e 0x7b654a8c1920d2)) (q (w 0x181c225881517d1 0x19c45558a95102b 0x2632770c73d155e 0x86c770834d1722) (w 0x7b4390873f1432 0x19c460c86450e5a 0x3b867f98aba83db 0x3684806828f03da))) (q (q (w 0x2af425284730952 0x2ca43a741ed8f1a 0x12a438182fd051f 0x904042807b0946) (w 0x184c23a846b0d6a 0x7b63c68abd03da 0x14ec17ec34d1319 0x2acc5ef82fc9b43)) (q (w 0x368455583d7089e 0x1d3c390873d155e 0x286459b8ac90eaa 0x2adc6a2901b1ac6) (w 0x2af4239847503da 0x7a429341ed8f1a 0x7b60f68ac085fb 0x1e5a293c0e11995)))) (q (q (q (w 0xe54191478d8736 0x40363a58c709b43 0xeaa834c6351575 0xc2c5aa506b96aa) (w 0x101c1fe8f14a0db 0x128c0f686fca0df 0x2e520f6cabd0952 0x3ac28b44a38722)) (q (w 0x3d643bb83f0957b 0x20c25384a90f6e 0x14f417e4083810a 0x2b246cf808285fb) (w 0x41c65898aba8107 0x1e02839c1ed1786 0x19fc276803f807e 0xdf472750758862))) (q (q (w 0x1dac5628b1f13f2 0x3d6451b87250eae 0x41cc5648d9f1a32 0x12d45cf8aaf0ca6) (w 0x294c4c68a9503da 0x358c50c8349069a 0x1cfc1a48a189a33 0x2acc17e8c7314a6)) (q (w 0x358c50c4d199a32 0x346668c898d069a 0x2a527acc8591489 0x1a1c73950739786) (w 0x41de35f8649059a 0x41e6187831110b9 0xcf283dc91f1ae9 0x2b027a4c33f1e92)))))) (q (q (q (q (q (w 0x1a1c3c14d199a32 0x1a142c18788a0fb 0x41fe35986208d0b 0xe8c82d5081963e) (w 0x42163108ab6a107 0x1442843c5350a41 0x4a412650898896 0x8ac1018343051a)) (q (w 0x38406c83ab10ba 0x34644eb83250642 0x14c126508b8616 0x2174101828d211b) (w 0x34644eb832100f6 0xc841fd83ab0616 0x9cc832428d8616 0xd0c05d828d0746))) (q (q (w 0xc94190808508ea 0x2161fd908b0616 0x2aba146cfa710b9 0x37c7ea8aab2046) (w 0x31c83084a5094e 0x8ac1468b6310ba 0x11cc23a846b010a 0xc2c68c89d7064a)) (q (w 0x2b02042c77f06ae 0x216042828d8e7e 0x2b241858f292109 0xa3425484a71a52) (w 0xb443bf86e10d66 0x2145c18e8513f2 0x7b423a847308d6 0x2aec119863e810b)))) (q (q (q (w 0xa3425284a9010a 0xc92042cd1913ae 0x34644eb428da0f2 0xe0c74289f888e7) (w 0x11ac83f46b39d26 0x21760f686e108ea 0x11ac31285010889 0x1406560828d0ea6)) (q (w 0x389455580e517f9 0xe8c5ac8a371366 0x217419089231d0a 0x2aec3ac83bb1aba) (w 0x1dfc5898bbb1b3e 0x140439081ed07f6 0x1acc56080851432 0x367c6ae8aba8a03))) (q (q (w 0x84a42ec1ed0e76 0x2dc109c005104a 0x1854179802303ee 0x181c3208f630e6a) (w 0x9dc68c8a6b129e 0xd6c1ae89171192 0x19fc3c18911109e 0xc142808ab703da)) (q (w 0x3a1451b83af0ebe 0x41a435980851432 0x1e0c4888b9910ba 0x3a1451b83af0ebe) (w 0x7b433f84a50952 0x21450c8501156e 0x2ff205bc6b31582 0x18f4116828d20be))))) (q (q (q (q (w 0xfec23984a50952 0x18f63598ac1010a 0x2aec32090530105 0x2142808ab70c7a) (w 0xb441fd8ac10d66 0x20e0f680b713f2 0x220418580bb0ef9 0xeb41e28a191726)) (q (w 0x28dc3cc877f12a6 0x11cc0418a5310b2 0x35747188922810b 0x4202042c28d010a) (w 0x1b8423a846b0e42 0x20c529877f03da 0x2aec5648759010a 0x2160f68b13166e))) (q (q (w 0x19fc5fd83c5127d 0x216451b40b78ebe 0x1cfc55d8a19016e 0x2adc3a7873b1b3e) (w 0x20c52981ed010a 0x2de33f9066810b 0x12d43238573063d 0x188c80b8294851b)) (q (w 0x1a1c4fc82e900ca 0x2dc55b828d0ce2 0x7b403d8535152a 0xdcc0418a5308e6) (w 0x2aac3ac9071010a 0x1d4c25284a71d1e 0x41cc55740658e7a 0x1960f6907100ca)))) (q (q (q (w 0x1ee04283731831 0x220c64f8a13156d 0x1cfc50c8f13114e 0x2abc83881ed0e9e) (w 0x2a5417e898d1b9e 0x294c03d80651566 0x3c9c55540838106 0x1ec0328ab30106)) (q (w 0x1ee2978ee480cb 0x2d22032c0651581 0x14e477240838e96 0x2de0858528810b) (w 0x206a085c4bb1bd5 0xc4c63842fd8d76 0x112c7ff431f8e96 0x11ce4138d9888d7))) (q (q (w 0x417223ac3a720b5 0x1945628ac90ed6 0x140621684ec894f 0x196032828f1589) (w 0x1baa31ecd55155d 0x7b2359cbe91816 0x3b8431e84a720e6 0x2ff20f6c4a50952)) (q (w 0x2f7c032874f0e7e 0x19656081ed1566 0x22320f6c3130685 0x120c2f244a590d2) (w 0x193c6c744838bc2 0x193c30b44a78d06 0x129e38484a68953 0x1ca231eccbd0685))))))) (q (q (q (q (q (q (w 0x2a412946bb8aba 0xfc66042538146 0x8cc189863c807f 0x209659d86148efb) (w 0x2a1242ecc2d0a09 0x238249fc58b0b3a 0x19458e494f8406 0x21e032808692a7)) (q (w 0xf52482c0651209 0x19462843d580ca 0x26ce0328c14931b 0x30e2170c06505c1) (w 0x19462049d780ca 0x28660328c3293f3 0x305a3dcc0650f71 0x1946804a3780ca))) (q (q (w 0x3e032800e94a7 0x32535c0651955 0x1946e2400d80ca 0x2aae0328c52952b) (w 0x1aa11cc0650471 0x1946d3406b80ca 0x2ace0328e76955f 0x3392521c0651485)) (q (w 0x1947574ab780ca 0xd1603283449577 0x1a6a560c065206d 0x19480a469b80ca) (w 0x2b260328c0e958b 0x80a032c0651ec1 0x3c7c28f466d8cda 0x2c763998a1c9627)))) (q (q (q (w 0x2e0e4fe87331405 0x2b6a58ec7351639 0x1ccc5704bfd8e66 0x303e27e86229817) (w 0x30563288645153d 0x30544e9864313c1 0x285439b8a98982b 0x26dc39989bc982f)) (q (w 0x30b639a8a249833 0x287a619c14b178d 0x1ccc5734c398e6a 0x8541d6833c9883) (w 0x2c12629c0eb18a3 0xd419e4c419882 0x1b540434c718066 0xcc01b85249957))) (q (q (w 0xfe2b9803e997b 0x224a672c3151fb5 0x8dc5de4d01801e 0x1f4618987d0977b) (w 0x2a12685c6d11a15 0x34663ca8cd30b16 0x11f4006800f0849 0x3c46b4d298886)) (q (w 0xc5c7a14da7801a 0x37ae27287289b8b 0x21a718cd290c49 0x371431d4e77845e) (w 0x1ccc5804e8f8466 0x168c5424eaf95c6 0x2c843dc45a38b1e 0x3b867a38a849643))))) (q (q (q (q (w 0x2382772c23302ed 0x265a5b6cce516da 0x2b7a78fc99f0e5a 0x3106620872d0e5e) (w 0x295a794ce2f0fdd 0x26427a1ca650e5e 0x1fba7b0c99f0e5e 0x38c4e04fdb96b2)) (q (w 0x3ffe2b1857b0a0e 0x287280ac84f102d 0x244e48987310e5e 0x405e5328731141d) (w 0x338c39687311445 0x39c6738878299c7 0x40de7d487b913ad 0x414e04387b91a49))) (q (q (w 0x2f1a054c0a90dfd 0x98c3e2826104ca 0x22d2130c485003a 0x21a131c00d001e) (w 0x4ec0a0810100a2 0x1bfe00688e284cb 0x1ec22d1c5a31381 0x2a1282ec7750b9e)) (q (w 0x2a1282fc6a10d26 0x418650386a90d2e 0x4196588872f15c9 0x41a6588872d1605) (w 0x41c658887311451 0x41ce0f281d3010d 0xd1283cd0411509 0x3fc61743458466)))) (q (q (q (w 0x1bfe00786fe985f 0x2264025507f8b3a 0x36d4587508188ba 0x42161a789da9b6b) (w 0x37c6ee508b94ae 0x2ef60058bbca11f 0x424656c872f1595 0x424e119830b203d)) (q (w 0x3baa0c6c18d0cb1 0x248c4948b351112 0x113c4ec465989a2 0x412431d4eeb93b6) (w 0x2e2284ac2330e92 0x2e062db8d771702 0x3f82813c759204d 0x3f862db81c50eb2))) (q (q (w 0x38484bc3730651 0x426e06c88e0a133 0x319c11b909d864a 0x1d24274853f0206) (w 0x247c6c8509f8616 0xe545038a450592 0x247e1b98f4d074a 0x16dc48f8f411619)) (q (w 0x3941918ae306e6 0xc2c84f8ad50a5e 0x27040e28b0f13ca 0x358c5778a6120da) (w 0x8cc0978c669e83 0x4062097c7491e82 0x6e42f04f41888a 0x3d163a48f44a13f)))))) (q (q (q (q (q (w 0x364224ac495088d 0x364452350a19732 0x12447a050a395ca 0x26dc6c889a69e83) (w 0xbc67f8958a14b 0x12746ad402b8056 0x429e2db8eca9ab7 0x42a60da81c10fa5)) (q (w 0x2b927e7c1c31f9d 0x1e7c3d187590b6e 0x42b677589e6a157 0x28ea857c3930651) (w 0x10242f386b7057e 0x2e6443388bf0f3e 0x42c615e86369477 0x42ce4de844b135d))) (q (q (w 0x177c0c580950399 0x21ba85ac79d0bc2 0x14ec56542b38566 0x14ec4da486f95c6) (w 0x12b42ef50b79382 0x90e2188242a173 0x22fc7c98fd3167d 0x21844328b991022)) (q (w 0x281c164840910be 0xc940f98d2f018e 0xae41d68765047a 0x2de46338341148a) (w 0x35cc3a581031546 0x2a1c55f830b15c6 0x27040e28b0112da 0x247c190481188ea)))) (q (q (q (w 0x27040e285751022 0x2046185812f08ea 0x16ec36280c7052d 0x33c43cf8fd3064a) (w 0x2e6401e88bf1f26 0x1fbc48889171236 0x2e541a08373075a 0x15cc3a581031546)) (q (w 0x2c045868ae30eb2 0xc2c0978abf12da 0x42644e050bb9022 0x2c3485ec44f070a) (w 0x2b52408c8112176 0xca285dcae30a5e 0x42dc07281c5123e 0x42fe23a90bb15aa))) (q (q (w 0x1fba85dc8112175 0x33cc0dc8bc70aee 0x21e44448409008e 0x248c494886716b2) (w 0xed46c882c91256 0xe8c5228a072183 0x25b45438abf0726 0x71477b50c386e6)) (q (w 0xdcc86190b7218b 0x112c19486c50d8e 0x2a8c072864b1ade 0x2c045868ad50eb2) (w 0x204485f90bb0b6e 0x1b146b04811825e 0x22fc7c9879f0bce 0x102442f88651732))))) (q (q (q (q (w 0x2e541d289fd0592 0x26dc0e285751e2a 0x25645398adf1532 0x1d9423a85351ae6) (w 0x42ee5bc8a45076a 0x429c85981c51eb5 0x16dc6c889291112 0x29143b283b52176)) (q (w 0x18b27adc47516f2 0x183436290ab18f2 0x7145b285e71ac2 0x22fc7c9906d136e) (w 0x244448d88d11732 0x15cc32583730fde 0x2b7c54c8b950eb2 0xc2c572895914e6))) (q (q (w 0x31e67ad873f0a6a 0x2a94444844b214d 0x364422789291606 0x2d9c82d8a4506e6) (w 0x2ffc853506d8616 0x270c22581c50aea 0x35cc2278b03154a 0x3d6c63c85b720da)) (q (w 0x7141648f8097ff 0x11d41d289b513f6 0x291486089fa98f3 0x2aa41858b671c8a) (w 0x26d25b3ca6f12aa 0x2b5c3ac8b67218a 0x112c36286c718f2 0x16dc1b9864b1ade)))) (q (q (q (w 0x21bc5ca8a9715a2 0x204429a853b17fe 0x35cc8564811825e 0x24946c88a4516f2) (w 0x1344225851116fe 0x276c4e989d90b6e 0x27844f285350a76 0x2bbc408c12f1022)) (q (w 0x10c4759861896cf 0x3b745744b7f8c0e 0x4ac63382151e0e 0x14ec5668bbf018e) (w 0x14d456d8a9b0c96 0x2d9c39f812f15d6 0x319a5ffc81113ba 0x408c4dc4c799af2))) (q (q (w 0x1d645df80c701c2 0x2e545ff837315e2 0x14d429d8adb159a 0x2982408c81116ce) (w 0x2c3c408c8111ac6 0x282c164840896cf 0x227c69783ad10ce 0x4ac2778ddd1726)) (q (w 0xc2c5df80c701b2 0x2b9c26889e912ee 0x14ec56c8c910a6a 0x1cfc5bc8a4506ee) (w 0x15d423a89c514ca 0x299423a89c5038a 0x3a6a5ffc53b15b2 0x319c3878895042a)))))))))) (q (q (q (q (q (q (w 0x31c0958d211982 0x35cc5888573177e 0x1344325844b17fe 0x14ec5738aa715b2) (w 0x2c145b385350e7e 0x4bc4088af313d2 0x3e4c3628d4c825f 0x37e429448118f3e)) (q (w 0xcf25b3c4cf0e22 0x113a5ffcc711cee 0x76409c4d4d870a 0x10a448441d980a2) (w 0x35e6225845c9213 0x1c543d08c510c61 0x228446885110e22 0x39de5a7853e98a3))) (q (q (w 0x3a6e67883fd089d 0x3ace4e18b411d89 0xca45e680d911ad 0x1d2c608909c9eb7) (w 0x39de1858e770616 0x11d484c844f1619 0x42667a68b0ca0db 0x2efa097ce77025d)) (q (w 0x3142097c12f0256 0x2bd457b4c519732 0x42b65e180109cef 0x112c4948889214d) (w 0x358c09750bb9b22 0xb741758086825f 0x2b428a50bf849a 0x371464350c189b2)))) (q (q (q (w 0x16cc6f34dc58e4e 0x4ec04f89b29bcf 0x430e3a58103027a 0x270457181c5123d) (w 0xc2c23a90c30646 0x2b8a48fc12f13ca 0x430c56a8b0d217a 0x113c57150bd8626)) (q (w 0x2c3418583792186 0x247c85e8ad5148a 0x114c55b491f825e 0x42f6314874b0206) (w 0x13440708ec51381 0x2b5485e8ae30b6e 0x247e48f80c7025e 0x42f630386451cb1))) (q (q (w 0x2f1a48fcb51123d 0x298258ac483162a 0x282248fcaef123e 0x15cc83750c58722) (w 0x276c2db89d91dd6 0x1adc3d1506f8eb2 0x41b48618ae2a18f 0x426a836c30b01c2)) (q (w 0xc2c08190c31e8a 0xeb43568b0ca193 0x3ac522834116f2 0x22845cc85131b22) (w 0x15d426885e11172 0x2b5483689c1038a 0x2b8c2db830b0e92 0x2c041858b4f2192))))) (q (q (q (q (w 0x144a48fc91f025e 0x95c10141938326 0x3d1406c8426a197 0x1d2408190c3156e) (w 0x247c53050cd8616 0x2f0c502491f95de 0x2ada867c9fd13ea 0x1d946fc4ab78206)) (q (w 0x26fc5e189ae9bf3 0x112c76f50d1937a 0x2af46284edf995a 0x31464888abd9142) (w 0x42ce4da90b3214d 0x247c869c12f17b5 0x43568678a02923f 0x2a8c56a90bb1489))) (q (q (w 0x31c40f683f6a177 0xcc01a807d00fe 0x31c60718cd683db 0x230a66bc0310279) (w 0x42b646b8893215a 0x3b7a86bc215217d 0x4f455580eb1a2e 0x26cc7964d179e56)) (q (w 0x3cae55582f901fe 0x436606c80fb0279 0x3cae1858f2b04a9 0x220480f83630405) (w 0xc2c19090ad0456 0x436e5e18b06a15b 0x7b486c8f2b2159 0x4bc48f8453156e)))) (q (q (q (w 0x1d2c57141ed95de 0x225463e8ad49e57 0x112c68b8abd018e 0x7c409f4d178b6e) (w 0xcc03a807d01c2 0xc2c5518d17064a 0x7c43218aa283e3 0x3cac5268b0115f2)) (q (w 0x38476289ae83e3 0x2a5c2688325018e 0x2c042db830b21b6 0x2bbc3a581f115c6) (w 0x7b6097891f03da 0xc9426880c71d89 0xc2c56a906d1382 0x114448141f18b6e))) (q (q (w 0x31c63e4d17a19a 0x2d3c68b81ec9e57 0x7b6185891f025e 0x235c60881290649) (w 0x8ac0324d178616 0x345c58090bb11c2 0x2bbc02880310616 0x247c0f68453156e)) (q (w 0x26cc09d4ab7825e 0x4bc55b80d901f6 0x247c0f680510616 0x2bbc0f88ae2956f) (w 0x7c60978ab70e96 0x275c7ab90b1010d 0x2d3c0f887490466 0x247c0f6803100a2)))))) (q (q (q (q (w 0x4bc5ed8a610616 0x2832097d0d3161e 0x27d20f6c3bb076a 0x18620f8ca010862) (w 0x209c113491f887a 0x226c3878824844f 0x15cc32c86ac904b 0x192c55149d78b6e)) (q (w 0x2ade1d38328941b 0x368268bc0e1215d 0xd24513506d861a 0x2794857ca61215b) (w 0x279a85dc12f2163 0x196474d50d388ea 0x16dc55b8a290ae6 0x38450d8a1d142a))) (q (q (w 0x41bc8694e9b8692 0x4bc85d85351d36 0x196445c90b49d37 0x298c3ac85731ebe) (w 0x293c2db80e1156e 0x250c5078a5514ae 0x42ec29a8e9b14a2 0x3a6e0b1812f022a)) (q (w 0x29627afca4d15d1 0x3a6c50f89dd0692 0x38c55b4e9b825e 0x3a6c29d90ba81c7) (w 0x3a6e09790ae956f 0x29341918f2b1441 0x36441d48395061a 0x22e445d8b99166a)))) (w 0x287450a85b71736 0x14d41a48a1b134a 0x1e57 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(1,1139548158973976733),(2,14942159955973048942596),(6,128657491853459),(7,128657491853475),(8,131952268165232),(9,94905178138069340432818202),(10,14499618272979467206722),(11,14295646365),(12,107900798851210603804565552),(18,130868728892618215167950853),(21,1540348728224423943),(30,3449173),(31,37783433354953238615048212),(35,99135754568056224639950865),(37,9740061028098951421956),(38,9740205143287027277828),(39,9740205152083120300036),(41,10201727113),(42,11275468937),(43,11275534473),(50,609123023362784143795528269958),(53,139104396026044),(57,14942214005766452543494),(61,118211795427462),(65,137453383598263),(66,123709353566342),(67,95668115996806),(69,1078527044920809015857770987353257639209030387759575197287236914692100),(71,968378385771675798),(72,15385147560759206051860),(76,126940162754778232313184264),(80,11342758033),(84,1085498367919399057),(91,4990022472863264961743147561582738),(92,130869245464505973024653331),(96,963870387829194903),(97,1126035158719455379),(101,1531274456545304595),(105,126034354072502717410123781),(113,139102516387993),(119,1764762774112797123438590556241924),(123,10256777031044749778962),(133,12987016787981905403921),(134,963857191877664914),(135,136905372278936),(136,963870386419859607),(137,963870386419851410),(139,7140255034235639892578951104208921),(141,1121501872546717721),(142,4686035998007800537113),(145,1139516821348917417),(150,6494015113553058668695),(151,9371954901326381654134),(152,10805747849),(171,9224227824150619857043),(176,1004422576154566802),(187,11342758040),(195,1585320401322631191),(197,14093884496544901898271),(198,28683330126454147512456834814838543505086860197911),(201,103367511432038389123637279),(204,130869688240410236721250326),(227,106390084321065884673318929),(230,1582186419313723367543556622385158),(236,6235706646178032681105),(246,837769594772398143),(248,1026915278745280556),(254,124825206662251983023669283),(259,1393944954803470532306562123364968728857985028),(265,163421384845592134983488684036),(274,10846928735012546469922),(275,14647174186978827886626),(284,69822587350213885338714246),(285,819750800968704162),(286,1035923583082487970),(287,1035927981531652258),(289,849262534061933689622128803881),(291,99135754459968184181399591),(297,114910307860625),(304,122514613464146438346968994666926160584710),(305,1053967671761666148),(306,534855083154316699033710788742),(312,128654404575399),(314,128655344099495),(326,314474553079800153035560886345),(327,16980582593),(331,3791270979592536053018604915250385118984011782),(332,108203214755541699262816303),(340,128452426897000134244384806),(341,1053944579265757355),(345,126455314186407),(357,742796666782169733297973993489),(362,96716463925156081215733777),(368,1085464828586475654),(377,15237560108916392214578),(382,1052287421288860518264385323050),(384,8855301942178095636646),(385,1107986123713830951),(399,968378386040152217),(414,104465886920854),(418,609136321915757308587025834118),(419,855784546460819582),(435,855787295844155546),(438,14794640053176776130566),(462,34894767849227468366422464835095647484215759716358),(468,16711630906),(481,119686534117683002794442758),(485,14020088505352483135548),(486,65139919988403118505392991128179048454),(488,2555776747748960717202868393869318),(490,869299743993495686),(491,1458237),(498,1107988324952694953),(505,31133566489239492302782489),(506,1825580282690812405835944039596036),(512,314474553079800153585719189564),(530,108312768168070),(531,13355991186),(532,116009349562502),(543,11953868503918762827780),(544,11953940565911115702276),(546,14228750533),(547,15302492357),(550,17978342792608882045847998855509549887244278937122912692387844),(551,4686035998007800537148),(552,1753287),(553,1884359),(564,14942340130748496445506),(565,99136086636484344456749124),(566,112710814679174),(569,89162965020890133151481862),(570,16979828889),(571,120407396073606),(572,129203489095814),(574,128657491853447),(577,1585320401457225760),(579,8032775075259351722838073734086716),(580,126941195970631135958433804),(581,131955422699664),(586,15302434957),(593,12550856877),(594,3006801),(595,13134617770966043172905),(596,107598567396306946577735716),(606,12396644407632368042000),(607,12396716465226405969936),(608,12396716473473078755344),(613,123159329734800),(614,131955422757008),(621,14757800630218742456338),(627,981902380739747986),(629,107598235323379625314517013),(635,125908645748947),(637,116012168552597),(640,12544200348022960922697),(656,999917878962077846),(659,12953297049),(678,940942028867007175288410308644),(680,124826092304153396034289690),(721,1139547060871864348),(723,1135030266232471708),(725,9298154428528259072029),(726,140203907670182),(735,2576128491667288936085706539925510),(736,12913153249393756520478),(737,12913288357932669026334),(738,12913288357382577635358),(744,1711436584052031547),(745,1008928926708973726),(746,1144037465621479582),(747,1144037465621446814),(748,1144036915530088606),(753,16711852185),(776,14905446649199623692322),(787,12544848945534810628116),(798,74357461279461076979040422),(811,11812544551),(812,948297736983371661381382873161),(813,115457101795695841317249118),(816,8518914125059426593619907929661485),(820,77077876437491573635530921),(822,1130532711032996003),(825,13134590746069945851940),(834,14020088508100255383581),(845,1067479020399337635),(854,14093884498192760496190),(857,2292184664666116057855129167724617),(861,1108008118578200754),(862,153826074712310752356334116195437035700228),(868,13503521126143666995246),(869,13503584176538450182190),(877,1080995317913796782),(878,1144046262788374702),(879,1144045712696983726),(881,267426484283635819374929559620),(889,9372031486712725946576),(895,1053962173263577112),(902,1720444882952634419),(909,15790962431127678763058),(958,74357461279461077247516841),(966,139104060408001),(974,14093884496544902397999),(977,1720444884026638398),(978,7261716711681375559426628639326309),(987,140203706269886),(988,1148522920622030982),(990,2271892346101135253292025345753104),(991,14499438098204019703812),(992,14056927944257059758112),(993,8744815141316982169778),(994,14647012050793696116740),(995,14794586003383372529668),(996,2555846082063747991168796903096350),(997,127241951433774327643832325),(998,15089733908562725355524),(999,15089787958356128956422),(1000,1148553157460549782),(1001,14610172612439680614406),(1002,37782326356633139330547744),(1003,3514709),(1004,14351918195407746891782),(1005,3547421),(1006,3252489),(1007,3318025),(1008,3350793),(1010,3219725),(1011,3350797),(1012,125731236935163603138478088),(1013,14462598659850004201478),(1014,257522661737771761182796259363),(1015,1711437685778513980),(1016,128451984121095870547787811),(1017,14295728281),(1018,129661279064764051601522700),(1019,128452353245149422426816524),(1020,129661795582611912733114394),(1023,3350807),(1026,14056563113100126093320),(1027,9224218816401005355167),(1028,9224227824150619988131),(1029,1924881752448672614255098183005977527084704378400391954438),(1030,3350811),(1032,34894767854672817126366638836999545505940800405510),(1033,131403384955016),(1034,2393591759715254546336093397655590),(1035,94905362591999278646181930),(1036,869295345141883030),(1037,128452869835063674763231274),(1038,58492968690803916469930165103328043077),(1039,130568490019389275818967082),(1040,1022575348745992497062811754541),(1041,15385134061506068627506),(1042,12581233460404688822340),(1043,3252519),(1044,3285287),(1047,3547433),(1048,3219755),(1050,3481901),(1051,3547437),(1052,15532708014095745040434),(1054,3383607),(1056,3449143),(1059,3547447),(1060,3252537),(1063,3383611),(1064,3416379),(1067,3547451),(1068,1581243),(1069,3350847),(1070,76473782489603825892761810),(1073,3023169),(1075,3547457),(1076,3187055),(1077,3252549),(1078,136904701305001),(1079,977398777151930452),(1082,3449161),(1083,3481929),(1084,3514697),(1085,1076457628526428294),(1086,277332120402588647808542720046),(1087,14610298737421724516418),(1088,1107989974220087459),(1089,3481959),(1090,15053020595190753755202),(1091,3481969),(1092,3514711),(1093,3285359),(1097,10872832072),(1099,14093884496543493054526),(1100,12101532526851584983057),(1102,37782916742528135302717465),(1104,3383639),(1106,13023932792477858709526),(1108,94568872820780),(1110,92369849565224),(1111,139648849559678),(1113,1711436585058664493),(1114,125355198398564),(1119,3514721),(1120,89070912028700),(1121,126454710026342),(1123,126035128867289459990167588),(1124,3449189),(1125,3121509),(1128,3383655),(1130,13245334264205453803579),(1131,117658617004118),(1134,105563989098560),(1135,100066430959670),(1136,16644325522),(1137,89070643593240),(1138,138549337931900),(1141,123156175143008),(1142,126456052408487),(1143,136904701567129),(1148,1139532766214004890),(1149,116559105376340),(1150,2292179711696774761222180664901661),(1152,302088503152122026567353647124),(1153,127006882062505),(1154,77077913200375880677007494),(1155,1053962173263904832),(1156,8117526748223207784582),(1157,990909029164671124),(1158,1130522268021588116),(1159,9408708775686597656730),(1161,139652339515511),(1162,8191327264458147020934),(1167,107598235323386772274315269),(1168,12949965645805820968966),(1176,1085497267669303441),(1183,1139547060871864533),(1184,102265454215226),(1188,1130524467246309524),(1191,1116990575532621970),(1193,1013405584475791494),(1195,85838345315541998721253396),(1199,954846689523851305),(1219,9372031485612945875149),(1222,1085473624947933318),(1238,8855234388183685071007),(1241,9076622340864248823952),(1256,139104932823228),(1259,314474553264218045379856900158),(1273,139104932823233),(1275,425883413369146834369548369936),(1276,1148524020670529670),(1286,136346489118761),(1289,2040037),(1292,1148522920890466438),(1303,13134568224771864559652),(1304,2535558722512516134796365530431500),(1306,314473646385435442613838135344),(1307,105015240040582),(1309,39556672132299160765482555129358508935094351659040),(1313,5172611207969905655086658834776198),(1314,1523770),(1318,1876180),(1321,869299743725060230),(1332,136905774383190),(1333,869292046472691846),(1334,92369177813047),(1336,111225344855152482161532973),(1338,107598567378293647781240873),(1340,100066833662017),(1342,111225344855152482161369129),(1344,106179065807071620372715647736749119029252),(1346,136355147104460),(1348,1148555360443285599),(1350,120956480618537),(1352,1053962173263708200),(1354,8892199941622461628550),(1365,1085464828318040198),(1367,7121289989798757662854),(1369,869290396399935622),(1370,564532698138107373520033136656),(1371,5152286702056434158554753159651446),(1373,64986884071755370049175686),(1374,8377088290750267007067692016001094),(1376,9408924951217557471366),(1378,139104396026049),(1380,869292046204256390),(1402,69521647352062761900056676),(1417,4990007617582793537179848369430674),(1418,32154218092820564882544938410919758646215176224774),(1419,12987016787980898795549),(1420,108203030288100962167349295),(1421,7261949424761318277202483706642470),(1422,117659958960231),(1423,12953469101),(1424,631422266597839315623877091462),(1425,1711436585125773371),(1426,1711493761006018620),(1427,114910777647249),(1428,16980566209),(1429,139105000063169),(1430,2150158270771006118228631549427716),(1431,12617924629),(1432,864796144299327633),(1433,16980517093),(1434,3416405),(1435,2089209),(1436,2089032),(1437,3481957),(1438,106180229023547274675281792488792834252806),(1439,25942680003081725013854013281011702741382419578886),(1440,1458197),(1441,132506990223505),(1442,2941285),(1443,33249445000048514215288873),(1444,137455463973047),(1445,96768365961361),(1446,96768365895825),(1447,14295646361),(1448,14295687321),(1449,8892344075504718184593),(1450,11946664089),(1451,136905708183705),(1452,3416445),(1453,37783433377453643022049312),(1454,1121515614495227976),(1455,16175112365),(1456,65305546110558776927524043133746167844),(1457,1053962173263609884),(1458,12987070831177568092189),(1459,7748489600081334899592378496737342),(1460,117110606282909),(1461,12544348967910376710164),(1462,9150693064278522912930),(1463,14020097521898190503981),(1464,14020088513048594579485),(1465,3121467),(1466,309521886412716319656584380466),(1467,9076798002144061595846),(1468,16980074679),(1469,886400735498763035597200613417),(1470,13577835024694687629360),(1471,257522661737870854670061740068),(1472,314472436869225431585671045142),(1473,1035945573583085612),(1474,38386973832960382815485977),(1475,12617662536),(1476,12618104422856248696854),(1477,12987079838376689066016),(1478,100065961246871),(1479,14295728275),(1480,117110606282905),(1481,136901949841558),(1482,1540279),(1483,2576168112700828887851586105622566),(1484,3383679),(1485,12986944728738130567197),(1486,16711876823),(1487,16711868569),(1488,1728660),(1489,2292174757820739162940200003551238),(1490,3121521),(1491,968391031162069145),(1492,1589821251701588036),(1493,4612172460518827106333),(1494,37783433305411993916112928),(1495,2892097),(1496,2040039),(1497,140204713017532),(1498,1013428677710069917),(1499,16711999704),(1500,17114800344),(1501,2023572),(1502,74357461265932685575217304),(1503,1499284),(1504,2039987),(1505,4685981958111478079561),(1506,12950091770787864870978),(1507,2150158270771006118235229424582662),(1508,500914421643819640010762882085025894088710),(1509,115457101795695840444506167),(1510,1540259),(1511,136903627808951),(1512,16711868629),(1513,1004422574141300882),(1514,12617801876),(1515,3137889),(1516,140204713017564),(1517,16711876791),(1518,972894627769270408),(1519,16711950489),(1520,2056380),(1521,16980000941),(1522,7859114700806403817619),(1523,954858789118541908),(1524,13134568225872584286281),(1525,1540283),(1526,797230050293841964),(1527,869289847181066376),(1528,30528955996469640005132313),(1529,12617719955),(1530,139101174382740),(1531,959364587500781715),(1532,3219739),(1533,1711437685778645052),(1534,1008923972261961824),(1535,7010586999660775391376),(1536,990912329042010260),(1537,16980123826),(1538,1135009364772757533),(1539,1139548708125474840),(1540,3416421),(1541,1080981566299963495),(1542,34155881083312061513310249),(1543,1062975420973654229),(1544,1107986124989816982),(1545,309521885785355860172880551948),(1546,126455112343653),(1547,117659958960200),(1548,1035945572509343772),(1549,855784545857069206),(1550,1416267480067549217976298903756539765817999366),(1551,2924885),(1552,9187491964736656031880),(1553,1148555359034204350),(1554,106114483298440),(1555,309521886043803961129003819081),(1556,7010609527556194648214),(1557,38387305919409498479984711),(1558,1080963974113919079),(1559,1148518522240098457),(1560,14093884494345342271579),(1561,144292685089063367234297342980680394604550),(1562,1085463728806477960),(1563,8707709982337003790499),(1564,1008906380075917408),(1565,1107991623756079254),(1566,2031795),(1567,132504104542344),(1568,139653413519479),(1569,3137917),(1570,38388006945223344514359351),(1571,1148524020133937302),(1572,9297996750854388424749),(1573,111225344855152483302244369),(1574,111225344855152483302383633),(1575,9335038908376978964628),(1576,7728051183433413553501379974848582),(1577,100609542119447),(1578,2109625644049131916409294293352470),(1579,1108018015256764614),(1580,1148557009375551696),(1581,139104999932097),(1582,140204713017537),(1583,8449599696438547857613),(1584,1004400035360940166),(1585,869299193029795985),(1586,9076766458802244731033),(1587,135252212498582),(1588,7708197100478522779962659396091940),(1589,119859250946199),(1590,16980418765),(1591,1085497266528592041),(1592,9335025395928627650713),(1593,136905708282009),(1594,13134568226422339739683),(1595,136905708200089),(1596,74357424268861746055495830),(1597,12544240884268099248148),(1598,12544240881519320178708),(1599,9335106465120168362038),(1600,1139547059932070061),(1601,102762421346442267177754644),(1602,107598567396306945705582628),(1603,7969961829224420925593),(1604,1531274456680013892),(1605,107900466539568310081847304),(1606,118209782268051),(1607,2056441),(1608,16980598910),(1609,12987016787981905764384),(1610,15369609357),(1611,135802303783065),(1612,139102248345788),(1613,9076838520244908998825),(1614,13208440776058035019846),(1615,108203546837467422882717769),(1616,136905708282069),(1617,14020088513050473963580),(1618,125908645748885),(1619,12986944727638283100185),(1620,14056905430107817787460),(1621,9408924976504311513222),(1622,108203214751036999385817126),(1623,9076761955202013356184),(1624,309519165960714326864380264496),(1625,309521886228293921512698118192),(1626,136905708282071),(1627,4612068869479650795545),(1628,309521886043754412736338427924),(1629,15368822853),(1630,1108004270019068039),(1631,1531291499445788692),(1632,12544348973407935283220),(1633,255045572327589054522597621764),(1634,267426484283635823224025587732),(1635,309517654655852345188011106340),(1636,1130507972357013670),(1637,12953297044),(1638,118761551200390),(1639,1711436585125814331),(1640,37783433305408145155653652),(1641,139104999809212),(1642,7969750132551123648656),(1643,972861642219094151),(1644,12550774932),(1645,14020097521897922068509),(1646,1711436584387567645),(1647,2576175538829575279716924261998652),(1648,9076798002144061472947),(1649,139653413257335),(1650,16644497587),(1651,1139548160853246157),(1652,1139546511585804493),(1653,124825649627337670324174870),(1654,140203907670214),(1655,12618253054838091432006),(1656,14093884498194169839678),(1657,12618104424505784590406),(1658,6936818041613744103564),(1659,131403183644834),(1660,1126018118436970674),(1661,111225344855148633400934441),(1662,1080989263283986477),(1663,12618104419007823659030),(1664,1053962173263528008),(1665,9076653868811560542377),(1666,1531274456680013844),(1667,777463220856599546766528233517),(1668,9076798002144061104275),(1669,9408965510005369086167),(1670,8154447273364238590130),(1671,1711498158918287452),(1672,1144019321196298385),(1673,886400735277397600362400505879),(1674,130857387614374),(1675,12550643865),(1676,9335178537559022805180),(1677,1085498366912733360),(1678,1148550411902738615),(1679,8191327264457341984921),(1680,37783433282889047305846804),(1681,1148553159742546110),(1682,968378385771675807),(1683,99135643833548586854195208),(1684,1053968221517553861),(1685,114860497212360430753120276),(1686,108203546859990918712041510),(1687,16979959971),(1688,137455463973027),(1689,1053962173263740972),(1690,107598382910851810973032521),(1691,12617752723),(1692,1008909681496924256),(1693,107598567364772951415431204),(1694,136350314766485),(1695,136352059637917),(1696,1540117),(1697,76775645018635407138816040),(1698,9335119983066211024996),(1699,72237302682620305099563049),(1700,124825391170226766032961571),(1701,140202431144114),(1702,38388006895679902000357405),(1703,136349642842153),(1704,1139543211641372845),(1705,1139547061341618364),(1706,2040023),(1707,108203214751036998446268454),(1708,279807093712908632553433726984),(1709,30830265051100522454581254),(1710,14093884496544566927422),(1711,9335007368332086255762),(1712,2576128492272047016320048250077190),(1713,2039991),(1714,136899398647832),(1715,123314344747336099095494722),(1716,107598235323386772274618404),(1717,1080995317913796785),(1718,14130737436900431904838),(1719,38387453524891685003911241),(1720,76776124706047714859458758),(1721,1499197),(1722,14093884491596093177915),(1723,14093884482798926413883),(1724,99135754595085519187116040),(1725,15938455309578213556260),(1726,12544222866021097381913),(1727,16980041885),(1728,628941247846624910751009652919),(1729,314470926117855854012699901988),(1730,1878051627853185044),(1731,1053962173263822902),(1732,963857191877664917),(1733,74356833937019841417511061),(1734,1080995318115123374),(1735,107598382910851810972770345),(1736,14093884482798926438459),(1737,982944339723124794798035222532),(1738,257522057164195006273020002312),(1739,122514613606123305572641435666738422349830),(1740,119688341966159519812812806),(1741,1022612829910598193043928178770),(1742,1085497267669541040),(1743,16712130686),(1744,139100771729556),(1745,16710697014),(1746,136900740825132),(1747,1053962173935091798),(1748,777463219122592087540249108499),(1749,139104999932061),(1750,136903425425462),(1751,144294679154193265947890597661805279051782),(1752,2576168112700828914875934930616368),(1753,9224362949183414198299),(1754,139654621479031),(1755,136349642924073),(1756,12953510061),(1757,16644538422),(1758,1531277205727518740),(1759,14093884496544566927454),(1760,14094172729670101811310),(1761,954860988007645330),(1762,972895729294401689),(1763,16912932988),(1764,98417566302248),(1765,314466392240127356790731399223),(1766,115759001155155279460712518),(1767,16711950551),(1768,14093884494345543311407),(1769,170161456236168507727740851050985552158726),(1770,1720444884832141391),(1771,124826276785104381853261853),(1772,186922681524244),(1773,16980123831),(1774,9224480020230516654214),(1775,1531270607986597908),(1776,37726371512884956802973384372658518878577282498566),(1777,12617965716),(1778,139100905013276),(1779,12987079838376621940768),(1780,89070979162136),(1781,1126035161202704531),(1782,186923151433795),(1783,108205022599515166275854434),(1784,1139541013222342768),(1785,8892344075504718553248),(1786,1139548160853319900),(1787,103364294000664),(1788,14094316844857908772923),(1789,1135035763589218428),(1790,14462814868371346866222),(1791,1112518866104737967),(1792,9335183033460055146536),(1793,9335137989766461849640),(1794,1008895386972848156),(1795,106115556016156),(1796,115457101795695841719967806),(1797,1008910226822627356),(1798,1080967821934297116),(1799,1531274456948449348),(1800,14499546182396724600850),(1801,115457101795695841518247991),(1802,98416492429336),(1803,1531305793096949828),(1804,1466426),(1805,102262970490925),(1806,2048768509300306193827614299308036),(1807,1148553161084854494),(1808,7261949424761318277198634274832406),(1809,13134568228071808999492),(1810,1711436583582261277),(1811,89070979162196),(1812,14462751817976563679278),(1813,13134563722822712401961),(1814,1876037),(1815,1715922041267961924),(1816,128658230165717),(1817,1715922041267847188),(1818,1878069772278267964),(1819,1531305792627163204),(1820,127246378976657376568582212),(1821,2535603290470878902517952183566344),(1822,257519336601526065335468851208),(1823,309519165554800378403080085529),(1824,703177749821822150881258446868),(1825,105565330415641),(1826,12282339485),(1827,10331000857603021651976),(1828,37783433354953238614933524),(1829,106115153362972),(1830,1121522757898338390),(1831,309521886228275893918706802729),(1832,562999986905186364),(1833,881516070650823149022048067652),(1834,881516070650809633274893770793),(1835,106114818744468),(1836,107599010100150317097525289),(1837,132504104575136),(1838,1121519467081924760),(1839,136904231780504),(1840,4612068861783069401113),(1841,3980836842683139703456632249735431159801757700),(1842,1499157),(1843,309521886228302930912586891324),(1844,14093884496544365551703),(1845,1607853794636169276),(1846,309521885896220999688657412137),(1847,108207678930658481849253958),(1848,309521886228302930912586727472),(1849,314474553079809162984064254000),(1850,869298644414054428),(1851,72544035706095531581235300),(1852,262469585527588075253608267780),(1853,819743653069250706),(1854,1466422),(1855,1013428677374115935),(1856,135252682399910),(1857,12550815917),(1858,1532077),(1859,309519166034501308108228821040),(1860,34155954888303855178162196),(1861,12581165904211053412388),(1862,267425577257171164430682325012),(1863,1108012514208538793),(1864,18777536198219978401174215792364224537),(1865,102262970523709),(1866,14056968488198980911154),(1867,1135009372893569078),(1868,1108018015256764582),(1869,76775940139501392447324201),(1870,108313909018758),(1871,2810197),(1872,59488125444868289422899942028556886086),(1873,1026939476592181396),(1874,16980123796),(1875,1139548159779446972),(1876,37178306339835773781852182),(1877,2576170576490284032236265043787782),(1878,990910679707459780),(1879,136354878636151),(1880,35666780080896418228256788),(1881,5111607973926888736614235801010241),(1882,267426484283635825972804730948),(1883,11342757937),(1884,139104060530876),(1885,1876053),(1886,11342512177),(1887,869298093518225553),(1888,13245334262555582586950),(1889,1139514622056284204),(1890,29319919496391667547873300),(1891,111225344864159682825420845),(1892,886400735498763035597200875593),(1893,12618104422856248696902),(1894,65289890285396626838331528),(1895,1582216129874555527191914881269764),(1896,6235720156976914792593),(1897,1108012514208456854),(1898,63477898215840277688793395428265082942),(1899,819742003801809045),(1900,609135416070086959987015729304),(1901,12987016787982039982112),(1902,16980418772),(1903,292184982837870510665399320598),(1904,77078171693507336119877822),(1905,13134969048988400787554),(1906,127005875314840),(1907,9371810785588751425694),(1908,37783433354953239219109968),(1909,529902416081260367648156778536),(1910,14130692406402655993924),(1911,1878070871991353404),(1912,972894631594852445),(1913,136904298913975),(1914,309521886228262383120697229360),(1915,37783433305411991768399901),(1916,12987070831177568067609),(1917,111225861386506744732852297),(1918,2576145827663652890332513010057222),(1919,136904298897591),(1920,1711436585126092892),(1921,136903493345433),(1922,2535581007550171788191001263603741),(1923,2393581855892634958362446972370964),(1924,2150175607069896720337866078683142),(1925,140204444393625),(1926,1481734860644696132),(1927,1616842849465811012),(1928,136904701427878),(1929,103366957998189880329822233),(1930,314473646569853338256736239648),(1931,132504104542374),(1932,12987070831177568526368),(1933,255046176679849920945535090713),(1934,1139548160450666684),(1935,1144040759390822424),(1936,10883930309550351187974),(1937,11745296521),(1938,38388006967746293205008420),(1939,16711950549),(1940,38388006873160804150575164),(1941,344407131947166356112429582686004728832041),(1942,7969817686545936883848),(1943,1121517267924459668),(1944,1148555359436677295),(1945,12987079838376621506589),(1946,13134568226422340083780),(1947,881516070650823149021578166292),(1948,777463219196379063835288641562),(1949,105015307264163),(1950,1139547061341757658),(1951,1139547061073256666),(1952,9335137994716143583429),(1953,1144031965982154816),(1954,127005875265686),(1955,1148553160010981566),(1956,7010587004609114628248),(1957,135801967747167),(1958,1139547057851195455),(1959,1139540462795399294),(1960,9076838516396282683542),(1961,11437553315291882373142),(1962,14130777986340447813677),(1963,1107986125593821343),(1964,1581114),(1965,117660361891926),(1966,13208440776058035019814),(1967,123159530209376),(1968,1144031963297800216),(1969,13134644792563942072356),(1970,9408965512754818982063),(1971,869298094726373552),(1972,15237542081323005026326),(1973,11812544647),(1974,12655038458795020525655),(1975,8117540287063797284998),(1976,14093884491596093153335),(1977,12581210934708829593622),(1978,16711876734),(1979,14020097521898190544941),(1980,309521885637935054161132904508),(1981,103366308110390),(1982,139100435169308),(1983,139100973129882),(1984,5132066180989867623318502043418656),(1985,37783433251362199170162708),(1986,37783433251362199170162713),(1987,13577880060690826919984),(1988,314474553079809160784839671856),(1989,14093884482798926389303),(1990,8389140541),(1991,2150185509078721673959301611405318),(1992,1085481873164509360),(1993,14093884496543895527471),(1994,1661896990164615260),(1995,309517654213058424327385866260),(1996,37783433377474536360345636),(1997,15532960206328626323529),(1998,14295646355),(1999,1148518522240229545),(2000,1107991623756079270),(2001,1135012671428460569),(2002,37782916796570231319535641),(2003,1286291),(2004,135252212596871),(2005,1607853793696514108),(2006,684615867199627288),(2007,309517654618958859791048974396),(2008,77078245480485829914345686),(2009,2535603290470878943056946704973884),(2010,309519165960682791220285775897),(2011,2231322579063310946032723608133657),(2012,279805582444985181619504783385),(2013,2924887),(2014,75566940505900969258008722),(2015,631425893670513640128393232596),(2016,954868686333313049),(2017,1008911881861857305),(2018,12544240880419607224340),(2019,309521886043731894736724926489),(2020,12655015938597054988338),(2021,302093036513265115335368261654),(2022,9150621010534453403810),(2023,12986944728737324965905),(2024,1085498367113822369),(2025,12986944727637813633041),(2026,999917328065290387),(2027,32644797613781719613751364),(2028,131403452113065),(2029,1878070871991222332),(2030,100616656674968),(2031,552159645417589399154955108384),(2032,4686035998007800373277),(2033,8412706206641659936916),(2034,1022574139930862351875387760662),(2035,1540243),(2036,13134568225872584187940),(2037,1108016365720379555),(2038,14056991003448674074683),(2039,102762421346442267177754649),(2040,139650594480254),(2041,136905171460294),(2042,1144042962843959422),(2043,972869888757645460),(2044,534854781218009700555769921681),(2045,1026939476592181401),(2046,534836342184368728903346888740),(2047,614083549339066621768445468765),(2048,1139548160450330797),(2049,309519165554746328059786534937),(2050,16175161573),(2051,13171538285659498971196),(2052,124825944770738149598478374),(2053,534854781217937638013594124424),(2054,968378385771675801),(2055,15200585546629831491620),(2056,1144003376062832766),(2057,5132061228926630503695650201944137),(2058,124826276627461350720159786),(2059,1144019870683160640),(2060,139104396026052),(2061,9298244510967307911292),(2062,140203706343622),(2063,628947895979266973795418947747),(2064,136904298651801),(2065,37783433260371047692345364),(2066,314473646569853337156889067552),(2067,314474553264218045378514632733),(2068,309521885859327511541238308905),(2069,1139548160853369020),(2070,8080529691580627828893),(2071,8892199938323523223592),(2072,1085473625686220960),(2073,2535603290470878943056946705014844),(2074,2535603289261842402441629530554413),(2075,77078097622773474673238160),(2076,12617998484),(2077,990909029164744852),(2078,12544348973407935168532),(2079,9408924974860211978416),(2080,132507124736176),(2081,14295769245),(2082,8892339554859707916449),(2083,1531339877957410836),(2084,136903761911961),(2085,107599010140684363212816420),(2086,131956697014313),(2087,623991297720491002931641507913),(2088,1135043461647204461),(2089,77076953924640905016508550),(2090,9187446923244502040729),(2091,1040435979809603747),(2092,107599010140682712871411717),(2093,12617752729),(2094,1148553160883396823),(2095,1117025214645706970),(2096,1117025214645616684),(2097,2072763),(2098,1144052858179518583),(2099,309521886043803961129339363401),(2100,1144052859253260407),(2101,76169411036728538575503513),(2102,16980074644),(2104,1144052856032034935),(2105,869290396399902854),(2106,309521886228262389718572482633),(2107,38388006967746290453422121),(2108,9150670558927722856624),(2109,2576145825244878850845877811413024),(2110,14020088513050473627693),(2111,76473192162267170082062360),(2112,6653284013773255429744325292130308),(2113,11611119769),(2114,963862685005914137),(2115,9187478466035421749398),(2116,103367511472574634396368969),(2117,963875884648546329),(2118,792726454291071120),(2119,75566940483363176556175494),(2120,1144031967324332116),(2121,628947897418140034792131207331),(2122,9187518999530573209753),(2123,1212477),(2124,1116996619960549439),(2125,136350314733717),(2126,136351388549273),(2127,12986944728738600329247),(2128,15237582615368918638651),(2129,945862360236710454566627057729),(2130,945850874408271339471099142172),(2131,103367843581523604846321734),(2132,119686534126683053747314694),(2133,945862360236444737239870349374),(2134,136351656189993),(2135,136352328237097),(2136,136352328237224),(2137,6937153600945766955664787548856348),(2139,977366891314708508),(2140,12986944728738600427593),(2141,76775940139501393454243958),(2142,13134644787066249257001),(2143,6383334649110599893126),(2144,12618104419006816624659),(2145,7969961814379671527572),(2146,1135011022496563244),(2147,1720506457818644542),(2148,9150625510835545890969),(2149,97867676278827),(2150,76775312950216084623384729),(2151,72543445158030259979558956),(2152,72544035381783024244547612),(2154,72544035643016543657009196),(2155,6383334644711076970535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478501,get4 s2478501 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478501 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26dc4d783bb13ad 0x41be4d290b71386 0x286c5148d4d1439 0x14d4795906f0692) (w 0x3cae55b812f1d36 0x3b141d480c720d9 0x3c544f38ec58eca 0x274c2db84d113ae)) (q (w 0x7144f2853513b6 0x27644d083bb0aea 0x2adc0978f2b1392 0x298c1eb844e9e57) (w 0xf14516830d20c6 0x35dc8318a2ca16b 0x15d44eb865914c6 0x295c52790b50b6e))) (q (q (w 0x29544d48e9b0a6a 0x4bc7958a0f139a 0xd2450f4ab7956e 0x2adc52c89dd025e) (w 0x2adc29d90ae956f 0x2adc29d89e5025e 0x3a6e10d8cac956f 0x247a670c72119c1)) (q (w 0x374c551420f841e 0x36446f491f957e 0xe7441d82da9e57 0x2452039c09700e6) (w 0x38d204bc4e501fa 0x33c478a8923080e 0xff47bc42db8eb2 0x148216dc75905b6)))) (q (q (q (w 0x2adc3aa439d8202 0x1c445d44407a176 0x226241dcf150bc2 0x3aac3cf487590ea) (w 0x3c3422d4ab79dfa 0x3b125d4c64d0862 0x15d40e28f150e22 0x35c639d8d709c6b)) (q (w 0x3aae188830f1169 0x36aa762c30f1159 0x168663885a10e46 0x21f447884b30f9d) (w 0x2c6a5d1cba30d92 0x220c58dc64b0896 0x31c649489271112 0xe147498d171371))) (q (q (w 0x2f347958da09e1b 0x289a6d0c395061a 0x6469d4f2b825e 0x287200cc68305a2) (w 0x1d5429a8e350b6e 0x3cac6d08f7d03da 0x36860978a0f1436 0x1e8e250849f0f45)) (q (w 0x324c5d7cbaf0811 0xca27bcc2d11e57 0xc927becbcd2136 0x434e09a90bb987a) (w 0x96486cc25f1ac1 0x213c45f88170bce 0x3af4204885f10ca 0x2be4218883b21a6))))) (q (q (q (q (w 0x2a8c7bc8b071666 0x7144b68a870776 0x11d44e083810aea 0x3df41ca8a45060a) (w 0x20ee6d08407140e 0x20ee41d83a51ef9 0x3af65e68bf311b9 0x23ea41dc83b14c1)) (q (w 0x2b52869cbcd17e6 0xa6c039483b9076 0x16ec84f50db8bce 0x179c6b08aa2a13f) (w 0x3adc2048865117e 0x1fa275bc96d150e 0x416784b31b0a 0xdb402f843901aa))) (q (q (w 0x1fec3fe80150f7e 0x3adc10a8f5301ee 0x51c12c825b04be 0x4544278f39102e) (w 0xc144b68a87157e 0x3c542db85bb0b66 0x15d43b283bb038a 0x7cc0638b3e8003)) (q (w 0xb0c61e88e1064a 0x203c42f8409059e 0xdcc4b68a87157e 0x20f400044399efa) (w 0x16dc57180970872 0xdcc1dd8f150b5e 0x1d942ba81c51efa 0xe541d28a45140e)))) (q (q (q (w 0x25bc23a8f7d1382 0x298441d8da1080e 0x3384190400195aa 0x16bc2db88d70a6a) (w 0x109c82d88c11c6a 0xeec0008bcd17e6 0x12d453844399b42 0x42ca259c64d0d06)) (q (w 0x429449488891762 0x14d41d38395136e 0x203e86889b68fd3 0x10e400087e90ea9) (w 0x179c7c990d88fd3 0x214c45e8925102e 0x29a45098add1f36 0x1d94182874f0e42))) (q (q (w 0x27f44ac8a731532 0xe541d285b70752 0x15d41b985351c6a 0x28d241dc3bb038a) (w 0x20ec3aa4a718d06 0x10e46d080010fd2 0x35da3f4cebd0873 0x28b42ba90b50cb2)) (q (w 0x293c2db83951bca 0x46d0853514ae 0x43aa87e90872 0x2c523f4d0d30873) (w 0xd7441dc25f028a 0xb0c42b88bf102e 0x3e044958929059e 0x7143b283051b22)))))) (q (q (q (q (q (w 0xe944da83a913f6 0x2b2c2db83a7072a 0x2aa453789550a6a 0x1fa43aa83730776) (w 0x368421c8a550002 0x3845e688c08003 0x3a4a21cc32901b2 0x361622787e99a2e)) (q (w 0x23926d0ca29143a 0x27d275bcbcd17e6 0x3d6c22789d70706 0x3a4a7c0c3bb0a6a) (w 0x3e047ad844f1d0a 0x14d48378da11d6e 0x3adc6a68f5a9b43 0x13b26a6c5351b42))) (q (q (w 0x28be464803d145e 0x4bc5e68bf311bd 0x3a4e2138ce09b43 0x34245e680e10646) (w 0x24445cc8cf10b5e 0x3adc2b987e90fde 0x2fcc46047e98e7a 0xeec3f44f81979a)) (q (w 0x38423f4cf811b42 0x368614b83cd015e 0x4bc0008d4d0fd1 0x36147ad47e99efa) (w 0x475b8f810fd2 0x113c5ce8f5a8fd3 0x353475b87e9070a 0x1fa60008f7d025e)))) (q (q (q (w 0x3af2517ca2f122d 0x97c6d047e98fd2 0xc1440b835d04b2 0x27047e98393148a) (w 0x213c4b68aa3140e 0x1d646ea8917007a 0x16cc48d88bf213e 0x24445cc83bb19e2)) (q (w 0x35361b985730fde 0xb442558703160d 0x10242f38a07057e 0x24744338d4d038a) (w 0x1e7c35b891b117e 0x24445cc87590776 0x35361b985730fde 0x1ca6c2c3a31381))) (q (q (w 0x10242f3829b12da 0x353413b8d85038a 0xeec678879f0b66 0x375448e8867144e) (w 0x37b43ac89111732 0x22fc84f8917007a 0x15cc1b987ef1236 0x4bc5308241161a)) (q (w 0x1ce3f48001080e 0x28a42278b9f1439 0xc347594d4d825e 0x361626885b71a2e) (w 0x197c0a7880d1acd 0x15d42b2881706ba 0x196407980f510ae 0xc145c08dcb1256))))) (q (q (q (q (w 0x36141d490a30eca 0x2a945618a8b0776 0x2e7c57284d10b6e 0x19746d045659a9a) (w 0xc1440b835d0542 0xdcc83783930752 0x18d232cc3bb0f3e 0x35843628adf14d2)) (q (w 0x71420485e70536 0x219c2278a7312b2 0x1adc48d88bf123a 0x1fbc4888b990f3e) (w 0x197e3ac83730ae6 0x96c057801b0f7d 0xa5c348842d0fee 0x204440b83cd1ac2))) (q (q (w 0xc141ae8f930d8a 0x2edc4fe83a915be 0x26dc32c83a30726 0x22fc3cf8fd30cbe) (w 0x16ec4278b99007a 0x245c48c891b0b66 0x2ab454c82db1222 0x113c3f7895914e6)) (q (w 0x11442b287590ae6 0x4bc6a683bb173e 0x1cc3f483730002 0x113c5cf8a56852f) (w 0xdcc039829714c6 0x2b3a039c0010fd2 0xe8c4fd8f77149a 0x2d648699027136a)))) (q (q (q (w 0x2e7c56586ad1246 0xeec0008ad715aa 0x1cc52a812f1436 0x1ce2238eac8003) (w 0x13a485b80e30001 0xdcc3f940e38002 0x365a1e6c001052f 0x205c7e782c3028a)) (q (w 0x215c45f84091e72 0x24a42bc856910ce 0xc146c88f151256 0xe545038a450eca) (w 0x25b45518f7d074a 0x7141e68abf150e 0xeec43785b701c6 0x13a4097852f144e))) (q (q (w 0x3f474e40e38002 0x50409d8031169e 0x6842ea43cd81ca 0x15960038096888f) (w 0x1c841878cbd0849 0xf342238565169e 0x137428485070b16 0xb0c41d444781ca)) (q (w 0x102440b835d059e 0x24a44338857117e 0xc146c88a071256 0x16dc0e283a50eca) (w 0x2b8c4e08f7d148a 0x2afc543896d0b42 0x289c1dd844720da 0x4bc071829701ca))))))) (q (q (q (q (q (q (w 0x38e00085e30002 0x15945a7830f1d25 0xca40bd85a90aa6 0x142428383cd0922) (w 0x5ee072852f09ba 0xa740fc844b044d 0x205c19c8517090e 0x2fec182818d1166)) (q (w 0x2d644448a45140e 0x345c1d1884710ae 0x248c49485770ace 0x1ab416d89c11256) (w 0x3df455185b7204e 0x90455f8a8710de 0x13a458687590776 0x248a0c6c0e5212e))) (q (q (w 0x2e843568fff1fb6 0x2c341dd80e515c6 0x39484b8a27031a 0x6345dd8b56831b) (w 0x4bc07180e502f6 0x313a071c001080e 0x59485c418d89be 0x96412f8b15178e)) (q (w 0x205c7e781450296 0x24a442b88bf1e72 0x293c2db8d771256 0x292c528852f14ae) (w 0x293a0b2c7651286 0x52c12c8bc7095a 0x70c79c88170bbe 0x3c5442b88bf036e)))) (q (q (q (w 0x29446bb892b1252 0x16dc3b289431496 0x158c2ce89070caa 0x111c0c6850714ae) (w 0x27bc1e2830502ca 0x379483683a5145a 0x3945d0812f141e 0x40718ebd06e6)) (q (w 0x63629d8a6082cb 0x1ab45a783c51c31 0x158c3f789111732 0x5ec52b818d0a0e) (w 0x3af41b9816514c6 0x38c50780e51742 0x23aa000c12f0002 0x5965e680e397e6))) (q (q (w 0x4577417b872a 0xc4406c8324831b 0x344a0fcc8eb036f 0x181c4118fcb11a6) (w 0x2baa113c44b0c86 0x1d9418282271762 0x2ba454d8acd09a2 0x2b6c0bd8a3d1dba)) (q (w 0x4bc50f818d0a6a 0x1d540c6417b8002 0x2e6476a417b82f6 0x23aa0c6c6bf11a2) (w 0x2d3c14bc311061e 0x5ee000817b053b 0x33fc19782271ebd 0x2b342688a1f1142))))) (q (q (q (q (w 0x2ba216dca9b0896 0x19c47058f770c42 0x3c343f78bfb0b02 0x3fcc575416582ca) (w 0x1e7c35b904905b6 0x2b340b289111732 0xcbe50f83bb0eb2 0xcbc5db82db15d5)) (q (w 0x2e7c56d81651222 0x29640978acd15de 0x40bd8af10eb2 0x2c3c000c001053a) (w 0x5966cf874e825f 0x1e82000c001025e 0x13d2097c7630b66 0x34342d2417b886e))) (q (q (w 0x1ca42b19046853b 0x1e54669829c85b7 0x37d47a09018853b 0xa8e151862c865f) (w 0xf361d38bcd1bd1 0x25fc223cb790751 0xca2243c3bb076a 0x265a1e6c3a7079a)) (q (w 0x3f4c25688111762 0x2e6445f85e71312 0x102442f88651c6a 0x25f40e285750592) (w 0xdcc1d383a512f2 0x26141a4897f1bc6 0x1d942438993125a 0x25f2248d06d0752)))) (q (q (q (w 0xe940e285751ef2 0x26644bc898906e6 0x25ec08783cd0652 0x124624389930922) (w 0x15a600083491bed 0x320c4ca85750c4d 0x10244308b351312 0x2a340e282c90f1e)) (q (w 0xe9c1d2897912fa 0x264c3bf856906e6 0x266c24880c7090e 0x18944ca44878002) (w 0x2cd427a8c830856 0x7142ba8c931176 0xf344cc89791312 0x31c243897b021e))) (q (q (w 0x44c9899b0922 0x107430d8a7a890f 0xd2c6dd44918846 0xc2c5f14569890e) (w 0x186e18683688b43 0x2722313c0dd0021 0x12d45f846598236 0xd3c5ca86588cbf)) (q (w 0x15a624385690696 0x3f543b1c23308a5 0x2b8c5df80e9191a 0x1d9478a85af0b6e) (w 0x289c7a68a4513ca 0x27042ba834b069e 0xe9c24381c90002 0x19622b4c569072a)))))) (q (q (q (q (q (w 0x1fa61a5834f1ac6 0x2bbc2b4c4870ad2 0x20ee5ca8a1e9023 0x2772459cbcd1a71) (w 0x418c1d44907869e 0x20446b18fc29287 0x1e02243c4870ad2 0x20462188569945e)) (q (w 0x22fc3cf90db0811 0x247448d8b9910ce 0x28be1bc87ef1222 0x281a51ec0011335) (w 0x28bc5224a4b9d0a 0x3c542d985bb1496 0x25b458687590ae6 0x7241a78abf150e))) (q (q (w 0x28ec48d4a2f947a 0x1fbc5838911123a 0x1d642b9838316b6 0x28bc51e81c9161a) (w 0x28ee4408b6c945f 0x4745d68ae31e96 0x289c4f287590ae6 0xff44cd834f161a)) (q (w 0x28bc1d683bb0806 0x2a82517c4870002 0xfec3f44a3d821e 0xfec2748a2f0fd3) (w 0x35544c84a4b8f32 0x292c7d6844f149f 0xfec2748a2f0002 0x358c7d14a4b8f32)))) (q (q (q (w 0x28bc525899d07f6 0xfec00084e9090e 0x34f44e044878f32 0x292e8318a44945f) (w 0x2f5c76d4a51961a 0x2b0e12b9014951b 0xfec7e18d6315dd 0xfec3cc80011326)) (q (w 0x3a144f54487890e 0x2c561dd8b9503da 0x2e064c0839112f9 0x27f42688b411a41) (w 0xe4c4d18581063e 0x1d641fe83ad0722 0xc7e1da8a450616 0xc7c0f6839113d5))) (q (q (w 0xeec1da8b151702 0x7b48318a28863f 0x43125c0c3bb162b 0x3b0c5234bbb872a) (w 0xc7c5c08b951776 0x2fac4c0431f876a 0x13540a84a47876a 0x2fe427781518a9e)) (q (w 0x5d40b7805b0fd6 0x100c1df83bd076a 0x2d044c5892d07fa 0xf448e87db061a) (w 0x25e42c08785122e 0x260418f8a470726 0x153e1fe8759076a 0x121a4c5c7491935))))) (q (q (q (q (w 0x2e062a78a47a042 0x2d4442860d16e9 0x1f3c3e284d50292 0x17c02d8b011b32) (w 0x5bc0f9905700ba 0xeb4063909b02ea 0x2a1c18583bf077a 0x24743ed8abf12da)) (q (w 0x2eee3ac85810f0a 0xc925f5c6511545 0xff420189c11776 0xc7c1c98b810616) (w 0x9dc1fd906b0a9e 0xc2c2a7877f063e 0x181c3228d8e9703 0x272c1c989a09777))) (q (q (w 0x2e065c08b949397 0x2f1c2e0865b16e9 0x22dc26a8149016a 0x16c6cc87cf0f8a) (w 0x5bc682805d00be 0x2e643ed803d02ea 0x1e14488891d122e 0x269446f858103e6)) (q (w 0x176c06380e101b2 0x1d641df83bd090e 0xeec5088a171276 0xc341fe8403064a) (w 0xc7c2a78b8103da 0x2604831899c816b 0x408484c83208293 0x2d41da84870292)))) (q (q (q (w 0xeec05a8b150616 0x7b635f8e72816b 0x19047c4431f8d0e 0x190c78343bd8d7e) (w 0x134428085be877f 0x153e2b587848a03 0x16fe7ab8aab049d 0x42222e0cd631335)) (q (w 0x291c2e0465b89a2 0x10042028a3491bf 0xe145b8493b8eb2 0x285e2998d1e9423) (w 0x28d64e09083140d 0x160428081c105a9 0x2d544e042d5870a 0x285c57182d50a03))) (q (q (w 0x1b14543896d13ca 0x33c43cf8f930b5e 0x245c5cc8867007a 0xc2c2438911123a) (w 0x2d42e088df0eb2 0x140216ac62908a6 0x1d6416a8a110616 0x237c55185c111be)) (q (w 0x140632589e485ab 0x285c23485bd15c5 0x2fa42d786c50d16 0x2e644648cf10f3e) (w 0x114c3ac8911122e 0x11a655f8a870c52 0x11a45088f771469 0x121c57c8353109a)))))))) (q (q (q (q (q (q (q (w 0x237c2e0832b016a 0x293416a82410eb2 0xb5646f8aa309d2 0xe94697909b0645) (w 0x112c1238cac88d3 0x2912123c53315c6 0x2b8c8318d1f1bf2 0x2e6443c82471ffa)) (q (w 0x186446288cd11a2 0x2be43038431041a 0x14043148453090e 0xc2c2348a0713ca) (w 0x6344798b7c848f 0x14cc571818d8896 0x63250bc6bf0592 0x3b9a0c6c6bf0592))) (q (q (w 0x347c63383410b96 0x2b8c3a5810320c6 0x1e641fd8a17031a 0x14043148453090e) (w 0xc2c2348a0713ca 0x6345998b06831b 0x170405a8b0d048e 0x3e4a0c6c2d511be)) (q (w 0x7cc44a82251732 0x31c84d8c7d077e 0x426a123caf9064a 0x1d2c08190c31822) (w 0x91a280c30b0a66 0x1d942808ae3149a 0x3df44148395148a 0x13a458683531096)))) (q (q (q (w 0xc2c2e0832b090e 0x63412082d511be 0x91e1678408831b 0x354c3c985871e79) (w 0x1d5c3b28a45072a 0xe040e0824685ab 0x15fc21b84ec8383 0x237c0c68aa2848f)) (q (w 0xd4e1c29022831b 0x10c433f8e6b2095 0x16047178a108a03 0x3841a989c09053) (w 0x14cc86448df818e 0x3841a989bc942f 0x2edc3ac8bbf018e 0x28421a9c4870a7a))) (q (q (w 0x16bc4de8cf11886 0x2b7c8618d1f01c2 0x14f45db845306a6 0xd4e3ac830b090e) (w 0xc2c57188df0649 0xd4c5808a170eb2 0x418c80f4353890e 0x1d24185909b046e)) (q (w 0x40845808b0d064a 0x121c3cc83fb06a6 0x2d42e0818d0616 0x355c18182f2831b) (w 0x1bca181c8d10c0e 0x406422284710986 0x191c57c8b070d3e 0x3b1a1a9cb010c86))))) (q (q (q (q (w 0x29b44bf444585a2 0x291e1a48a28942f 0x42c4536cbdf090d 0x2c560c683fb142e) (w 0x24a419a888919fd 0x5225aacd5d172e 0x112c5aa87590eca 0x266432385311322)) (q (w 0x26520a4c989021e 0x26041ca8a132026 0x2d543ac8765133a 0x1cf44c884d10896) (w 0x262432381490ea6 0x265c4cd810f1332 0x63405a848712fe 0x23245f44149962a))) (q (q (w 0x2d567bb868d122e 0x28d2536ca6d0291 0x1a1c4918b591422 0x191c3ac893b1aba) (w 0x6d412c8c329277 0x205c1ae86770d12 0x221c37684090382 0x249c168886710ae)) (q (w 0x35d41828a071256 0x27041b983a50eca 0x2afc23a8f7d148a 0x418c5138a8712da) (w 0x1afc323893b161a 0x134457141b59546 0x20a20e0c5331052 0x435c7a9468989a2)))) (q (q (q (w 0x3a141928a450252 0x148467080eb0202 0x16bc0e0868915c6 0x244441e8b990f42) (w 0x281c84189c11422 0x289c57c843116aa 0x20a64b784870eb2 0x2b8c49dc4d1044d)) (q (w 0x9f430c4a358a66 0x302440b827d97d2 0x181c495892310ae 0x8a40434b718862) (w 0x4a4301824d0992 0x23845558325024e 0x148467080970202 0x2b8c5b887a10b5e))) (q (q (w 0x281c1828a351276 0xdcc1ca83a5148a 0x2c1c1a98f7d05aa 0x20a45868a2715f2) (w 0x121c3cc84e908a6 0x3aec55181b512de 0x2c540a48a6d1602 0x266a04bc18d016a)) (q (w 0x1cec63981299762 0x3bba0a4c487012e 0x1e7c6d88923080a 0x3cd427941b58eb2) (w 0x20a61fd90b0880b 0x281c1b982d11839 0x25b454390830652 0x2b8c4e088df157e)))))) (q (q (q (q (q (w 0x1d6421885330382 0x1f148548b5a91bf 0x13cc06a80cd0426 0x232430a87150c16) (w 0xe1448b8501007a 0x19fc2188a110b02 0x12ac73f493b8c9a 0xb445228ef5188a)) (q (w 0xca450383730726 0x27040ee80e12106 0x6d436188df1276 0x42bc243867f0c9a) (w 0x2afc4b68a8707f6 0x23820dac75915f2 0x16bc35b8d091fd6 0x1d1c5cc8cf10f3e))) (q (q (w 0x7045088ae31222 0x20a43ac84870d12 0xa842be887c8383 0x205c3cf84ed0c12) (w 0x213c5cc803d05e6 0x29144888917060a 0xdcc1c98f771ca2 0x2a1c8418329140e)) (q (w 0x1344070875915f2 0x121c299868995c6 0x270431486888d87 0x2be421881b50382) (w 0xb941274689944e 0x1b0c34482650462 0x7044e081dd01c2 0x121c21881b5160e)))) (q (q (q (w 0x2be4414896f0c52 0x22520dacaa3144e 0x31f411682031586 0xdcc063909b063a) (w 0x20a47be8ae32176 0x1c540b484f28383 0x217c30a82870812 0x213c01e88c9106a)) (q (w 0x95c40b885310aa 0x426c18e822d0406 0x3df485d8373018e 0xb4434184311052) (w 0x11d44e08af90c9a 0x291418283a5140e 0x6d45868f7d072a 0x3a641554169944e))) (q (q (w 0xc741168203049e 0x3df41d283952136 0x29140e087472176 0x2c1c4148f7d072a) (w 0x29141828af902d2 0x6d45868f7d072a 0x13a45268aa3144e 0x63404b81290292)) (q (w 0x43c4cc4097816a 0x3cf475c40b5942e 0x354c2cb8587150a 0x5a60b584ec8293) (w 0x2a140b5c5970f21 0x9f41ad418d9e7a 0x10c430388511812 0x28441da8fec836b))))) (q (q (q (q (w 0xf44648f368383 0x19fc2188783122e 0xa1e3f4809684fb 0x2702155c64d0a01) (w 0x3a0c1d18a450382 0xc842008687140e 0x289c185864707ae 0xa1c58687590696)) (q (w 0x31c13e41c1812e 0xb9632683d7064a 0x4540e08ee51601 0xa1c513834f13ca) (w 0xa1c55180970696 0x291473089c08383 0x281c1908e850746 0xc2c57c843116aa))) (q (q (w 0x25c143834b144e 0x10061438b01161a 0x31223ac74b1475 0x2a8a082c10502a6) (w 0x16fa0a9c2870802 0x25bc0a987490466 0x289c185834f13ca 0x25c0e08b070696)) (q (w 0x38b427a4153850e 0x28442c08917007a 0x5dc1158d3d1382 0xc2c19280c7022a) (w 0x2c343ac81530383 0xa1c513834f13ca 0xc820a9c0970696 0xc2c1a180bb1abe)))) (q (q (q (w 0xed41bb907a8803 0x27040de8a510a03 0x8ac1198d3d1602 0x168450382d10efe) (w 0xd3c4f2834b144e 0x27040de85008b7f 0x2c045288321074e 0x13a42df84010e92)) (q (w 0xb443bf830b022a 0xd2c51385a1140e 0xd2c513830b064a 0x8246a4900e8a03) (w 0x1b143d245bf8c0e 0x6d43e688d3110a 0x15fc2b6871909aa 0x25b454384f509e2))) (q (q (w 0x10c410a85bf157e 0x15b40a38b2c836b 0x1a3c141817502da 0x1e945f486190d8a) (w 0x226c46887db1676 0x2a1c0da8895113e 0x16fc3038abf12da 0x35ea0b6c431042a)) (q (w 0x1741088041004a 0x33fc08f845c804b 0x225444d88a110ee 0x1d2c571844b18fa) (w 0x181c012816d0802 0x1e642748b0106a6 0x10c42d08a07022a 0x8cc200411f81a2))))))) (q (q (q (q (q (q (w 0x454274811f0e92 0x270452281bd064a 0xdcc84c83a7072a 0xb54599814915f2) (w 0xc2c2438501160e 0xd2c51381530efe 0x25c143834f13ca 0x1c1434a86de812f)) (q (w 0x25c551411f8e06 0x11cc1124097850e 0x34dc76283208293 0x18520a9c9c70746) (w 0x28820b6c41d0846 0x11c44c341b5869a 0xa1e0068d008507 0x272216ac6ab1a65))) (q (q (w 0x189c19443539ac6 0x26fc7068473979a 0x13c64138224890f 0xb40fa83bb0291) (w 0x23445cc8d2d0f3e 0x244416c82c70936 0x2fec79283bd1cce 0x190435f867f0eb2)) (q (w 0x228467783028293 0x31f444a81f58896 0xb5c0a442d989a2 0x3192181c6bf1f12) (w 0x181c776449b8e96 0x3a3c4c545019aba 0x42404345bf8e92 0x7403146278066)))) (q (q (q (w 0x1aae3a48b008d13 0x13ca234c469140d 0xe6464b46c38e2a 0x1f3634f901a8f4b) (w 0x2f3241ac3970651 0x1d143e848558736 0x217e3a1905c8fa3 0x3dea43ec1e51da1)) (q (w 0xc5482b48df8732 0x261e3b587949277 0x32b250bc391186d 0xbc6ad4a358e66) (w 0x196e399865a9477 0x41232cce430cb1 0x1ccc1df4105862e 0x294618a8bbc877f))) (q (q (w 0x42fa1a2c7490689 0x1cdc74d4a6d8012 0x2c5639790a69587 0x3f92330c7670cc1) (w 0x190c40a4b558e66 0x1967d48064902b 0x424a5b6c74b16d9 0x1ccc76f4b718e92)) (q (w 0x108e2118e1c96fb 0x409a5c0c73318e1 0x1d2c31e4b978e5e 0x1ace32386b28c7b) (w 0x2c6a5b3c70b16cd 0x19046c14b1b8e66 0x2fc63238cde977b 0x925d1c4a11745))))) (q (q (q (q (w 0x1ccc1134025886a 0x1e8e3d18ab6844f 0x2942226c70b0899 0x1d1481b4a518e92) (w 0x198633b8660956f 0x19240ac7331029 0x1d2476940658626 0x2dfe3218b7e9867)) (q (w 0x404a012c0cf0049 0x13442264c378c86 0x313e2d08a06889b 0x1012632cf7d1335) (w 0x1fe2202c4370d02 0x23bc489468189a6 0x1e640948f1e8ff3 0x14d45ed4129812e))) (q (q (w 0x244e5d88c4111df 0x2c040818f452139 0x244e18589131b6a 0x244c6718bb12159) (w 0x4a404b872d0f32 0x31c65cf8c409227 0x31c443688ef13b5 0x31c43fc8ce298e3)) (q (w 0x27940818ed28ff3 0x1fe46da8b01144e 0x31c684a8bda8ff3 0x1e6409489130ff1) (w 0x1cc4397872d0e56 0x7147954129812e 0x244e1bb87f98aea 0x19264bc34f0251)))) (q (q (q (w 0x2382032c2330142 0x8cc646806516e2 0x36d45808c9713ca 0x1cac3cc83fb1ac6) (w 0x289a032c0970e5a 0x19404b87310cb2 0x3772032c3fb0252 0xed42234b71801e)) (q (w 0x8cc2008bbe888f 0x325e5e68d3e8803 0x3d4264dc34b144d 0x128c50347498e92) (w 0x32b634586148947 0x18c265ec4311545 0x2efa66fc02f005a 0x2d3c56a4ce181ce))) (q (q (w 0x1aae39f86aa9a03 0x238a689cb5115a9 0x40840004d2d81be 0x1e641fd8d398e5a) (w 0x424429a90cc9a7b 0x31cc2038f0315a2 0x1e641fd873f1a7a 0x34042e082410252)) (q (w 0x101e18581290b82 0x14b46578d2d0649 0x522639c73f0616 0x31cc5ed41498e5a) (w 0x4a44c7899b12f6 0x34e45684c73880e 0x1e641fd89d918e2 0x4a4639840716ae)))))) (q (q (q (q (q (w 0x4a46398d130e7e 0xc947d38e14880f 0x26445cb897901ce 0x31ce29b89930a5a) (w 0x26046c88a8d0169 0xf344bc81c520c6 0x26242db8c73133a 0x14dc29689931322)) (q (w 0x266c3aa897f0776 0x2d62038129131e 0x286c3988bdf0001 0x2d4203879907f6) (w 0x1c9c75143bb8252 0x260629d83cd864a 0xeea639c0e50799 0x33321ddc0b50bc6))) (q (q (w 0x1cc4000853912de 0x1e641fd8407144e 0x4a41dd8ad501ca 0x39485d40b5816a) (w 0xeee3528c068253 0x101e38f871d10b9 0x1d42680c4f110fd 0x37d2203c593080e)) (q (w 0x344e2c9874d0e3a 0x4242696c79b0c55 0x276269cc79900ca 0x34fe04b8d3d869e) (w 0x34f605a80651a79 0x2ec41eb830315a1 0x25c56b8ad30616 0x2b3c569864d1f82)))) (q (q (q (w 0x2d41fd8097152e 0x1cac65a8d388607 0x8540bb43d78606 0xf5c08a810e996b) (w 0x389a1ebc0b51a7a 0xc0a6a6c321061e 0x34f405a8115021e 0x8cc185863c8607)) (q (w 0x15040328ad11436 0x1cac39687310ea6 0xf5c05a81150606 0x1cf476c43039a7a) (w 0xd3c05a43d78a5a 0x34f606f80108c7b 0x356e5768fe115c1 0x2d408a810f13b9))) (q (q (w 0x3f8408789da9abf 0x2d46ad81151abe 0x31447bb4d5b8292 0x121c22585b718a3) (w 0x190c3968aed15c2 0x357e67089b8890f 0x112c2db8c5102a5 0xfec087908b1342)) (q (w 0x357c321872d022a 0x3bfc6ad8149090e 0x33844d04487816a 0x2b7c7f08aea98a3) (w 0x27747f089da9ab7 0x3dda6adcd5b10da 0x29145018d911886 0xc2c5b483930746))))) (q (q (q (q (w 0x357e56f89bd15d6 0x3ddc4e590a11221 0x276c4d0815316d2 0x357c185886d13ba) (w 0xc0c2438eff1ab6 0x52451e41538c7a 0x5264e980b5022a 0x274c0a4886d153d)) (q (w 0x18f41818bcf02a6 0x54e1a589c88293 0x2d2243c39316d1 0x2d40a983fb0236) (w 0x23020a4c1490c7a 0x3e340a44153971e 0x43c5d88e768293 0x18f44ef8f27022a))) (q (q (w 0x5245e880b50606 0x328418141498606 0x2e3c47249cb8e7e 0x2c245d8904e947b) (w 0x4544e58af1021e 0x279c5728aa5016a 0xfec7d181490c7a 0x3e8a4e5c149016a)) (q (w 0x272c0a48bcf07f6 0x3d720a4c0b50606 0x29340a44303842a 0x19625e7ceff1397) (w 0x2f3c32cc3fb0696 0x19244e94bcf816a 0x194c54f4d5b8c8e 0x3be2329cd5b13c2)))) (q (q (q (w 0x16dc22580eb114a 0xd044e989dd13c2 0x31041fd834f2116 0xeb4189873f0f32) (w 0x357e1a789a0914b 0x121a452c52d114a 0x229645284878626 0xd3c8458b9713b9)) (q (w 0x22942968d5f07f6 0x2f5c77c48a5890e 0x42143ac85b71cd2 0x121c6af4907920e) (w 0x18d435b852d120e 0x1cfc2968451114a 0x2296306862a890f 0x1962483c34d143d))) (q (q (w 0x1dec3944487890e 0x276c5cb8c5097af 0x19641da834f13ba 0x2d42968487148a) (w 0x3602243cbcf1396 0x1374189845317ae 0x2f6c32c4b978e7e 0x2efa243c0b5090e)) (q (w 0xc925ebcbdb194a 0x2f5c08d4c51994a 0x272c24383fb194b 0x279a243c149016a) (w 0x272e24380b5069e 0x25c56b852d172d 0x2b5a5cbc79920d2 0x1e64832809717ae))))))))) (q (q (q (q (q (q (q (q (w 0x2e5a5ebc3fb1f46 0x1df639e8bdb0efa 0x41c404b8bd115ad 0x1e645eb877d172f) (w 0x3b6c0878b088efb 0x428c2db8929117e 0x2f5e0e4811515ca 0x1df45eb8d63172d)) (q (w 0x2a945e78af11396 0x2d43cc8149090e 0x1f6444684c08293 0x52431e89e4890f) (w 0x23446968abc8983 0x3a145038f771222 0x190c303872d0896 0xc4c1d6898b1602))) (q (q (w 0x1df423a8ae28efb 0x5245868aa3075a 0x8242178d008efb 0x28d47f486c50c2a) (w 0x272e30386431f26 0x272c58082330c71 0x33c43cf85bd0d6e 0x245c4688b991192)) (q (w 0x281c3468f771222 0x2b8c6da84511d0a 0x2a8c55f8a870f32 0x9040a48b0d0eb2) (w 0x28431349cb8656 0x25a313c7490466 0xc4c3138b010e5a 0x23821f2c74b07ca)))) (q (q (q (w 0x189e19280df1fba 0x1df44e583e515aa 0xc4c0a480b5022a 0xf96260814915f2) (w 0xf943a4cc9b0169 0xd3c4f2477d8292 0xfdc6c48c1a9397 0x80c029826900ee)) (q (w 0x37c470822b049a 0x2c1a134c30b064a 0x9a415f82ed183a 0x2afc4b68a870f32) (w 0x29b2134cae31546 0x8ac7ab83f71e46 0xeac23a88e107ef 0x14ac5df8bb501be))) (q (q (w 0xc2c190874b09ba 0xc8400b83aa94db 0x1e6453682690616 0x19456a834b144e) (w 0x29141da83790982 0xfec05a81150efa 0x5e0a48b0d15f2 0x275c4e08ce115a9)) (q (w 0x1e645718db51fc2 0xed4551801715de 0x52458683e5148a 0x23841fb83aa802f) (w 0x11d45df80df01ce 0x1e641fd830b0642 0x1d2c0a480b5022a 0xf9400b806515aa))))) (q (q (q (q (w 0x2d464d84c10292 0x134c69040178292 0x1de439440658ad6 0x1a4433e888484d3) (w 0x1d640e08b0c876b 0x189a0e0c0b5161a 0x2d408a83e58616 0x52426081c115aa)) (q (w 0x37c4704017802e 0x14a45c685608383 0x52400b874887ef 0x5262238658802f) (w 0x1d52223d0d513fd 0x52400b44c1981e 0x2de432c4149816a 0x1d2669c8d3e8c4f))) (q (q (w 0x19623bec34d1349 0x1d263a489d79dfe 0x2a32536c3a51aa1 0x27742db8d910392) (w 0x1d241a789db13c6 0x145c3628dae951b 0x30542258d6f19e6 0x10241618bb113c2)) (q (w 0x120c4e384b706ea 0x222445f8a6d0bca 0x24ac494856310ce 0x7242db8d911e2a) (w 0x273c4ed89dd0e5e 0xd3c4ef89d51266 0x120e3b28749151a 0x2914241834f13a5)))) (q (q (q (w 0x52400b80b50c4e 0x12de5cc90c68907 0x1ac7538d711a85 0x1ae3b88451072a) (w 0x3b6c31a84b71171 0x11443cc89e31a86 0x276c4ee85b713a6 0x25c03589d8896f)) (q (w 0x1e641a789db0e5e 0x189e29b8d1280d7 0x1cbc04b89d713b1 0x1cec25b474993b6) (w 0x1e644ee8d430392 0x37d225bc34f0e92 0x16dc78a8563191e 0x12dc31389dd0392))) (q (q (w 0x276c397809713b2 0x1ac5228765069e 0x52400b80b50906 0x25c398835280d7) (w 0xd4c5e889d886a7 0x36b2035c63d00d6 0x2ec462080970696 0xd4e05a87991b9e)) (q (w 0x2d408a85410ea9 0x101a1a9c3531aaa 0x2baa203ca130a6e 0x1a0c1688a711d22) (w 0x2bd4223864d06ea 0x11442d089030eca 0x111e20383fb0236 0x27d41ba82d10811)))))) (q (q (q (q (q (w 0x24ac433811b0b42 0x2a6454d8d910392 0xfec8318a45088e 0xd4c2038149016a) (w 0x2efa0a4c01700d6 0x196439f8caf1a7a 0x1ac1a981150292 0x1ac08a810f016a)) (q (w 0x2d41fd8ca5016a 0xd4c5e8806b06a6 0x5266ce8a8480d7 0x1cc45808401144d) (w 0xd3c4f2872b0e5a 0x2d408a8ad5012e 0x279200bc06b002e 0xd2c1a78a2707ca))) (q (q (w 0x5c03580b5022a 0x16ec3868f38802f 0x268a035c765028a 0x140204bc3930722) (w 0x1d6465140b58c82 0xae46c48b9286a7 0x1cfc1858d8b0102 0xf963f2868886eb)) (q (w 0x206a200c2d1189d 0x4032203c25f0d8a 0x1c47144478616 0xeee1dd87968907) (w 0x4225bc56b1c1d 0xe0c624450197e6 0x186410386148c4f 0x205a103c4b70846)))) (q (q (q (w 0x153a25bc30704b6 0x15ac340454f8eba 0x22ec78c46198eba 0x2cdc503463d8122) (w 0x5c74286819416 0x27141c98de28d13 0x2c3a386c7771456 0x1c743bb87498e9e)) (q (w 0x2bcc6e78b0e8fcb 0x308c571490395ce 0x22c420f80149253 0x2e2220fc5c319fe) (w 0x11b22e1c7b50b5e 0x27147fa80dd1102 0x1c344f489771456 0x1c743bb87790ef6))) (q (q (w 0xd2c32c8a2688db 0x271459b89c08cb3 0x11e4138470d8726 0xca47a480bd03fe) (w 0x11b4386836b06d2 0x9c205ec30d068e 0x157c3da41ff8cd6 0xdc40d180bf02ba)) (q (w 0x1f4419f87b303fe 0xeb418689030e8a 0x1eca05fc16304ee 0x27943a28caf19ee) (w 0x107c5c4415d961e 0xdc40ae8b9301d6 0x1f6c0b78143031e 0x1d6c3ae86911142))))) (q (q (q (q (w 0x227444a889f0e0e 0x143c2688d051f0a 0xc341d68115017e 0x1f942c080d104ee) (w 0xd2c1a78659017a 0x5c1d6868904ee 0x377c5e240bf822a 0x134c01e881b0b8a)) (q (w 0x246438884210e2a 0x3443c4889d122e 0x20341da415d8b02 0x33046de8dd902a2) (w 0x245c3ed803d12ae 0x153c3e44151923a 0x574348867d02a2 0x13a0a8c0d1002e))) (q (q (w 0x1f840ba845700ba 0x1c1c1da87db19fe 0x33442d8889d113e 0x18f40a884d11a0a) (w 0x200c09280931146 0x34404888bb0bce 0x2cdc547404f8b02 0xa9c14f804f150e)) (q (w 0x494014809307a2 0x3d2c2f3834101d6 0x18f440188bb032e 0x3442c080bf0122) (w 0xd2c1a78659017a 0x5c08a868904ee 0x13e1868357075a 0x3ef2049c8811bb9)))) (q (q (q (w 0xe4c3bb902d02ae 0xff4201804e817b 0x2fe2af8bd2809f 0x3ac205ec30d0179) (w 0x3442c08f830e0e 0x134405e89b1070a 0x12742748c23155a 0x367c5638777093e)) (q (w 0x2cbc31e40bd802e 0x4960e4849f0706 0x4944fb88091bb9 0x1b4186839302ae) (w 0x1194231807100de 0x2b1c3bb895108ce 0x2f455880171b3e 0x34431e4125957e))) (q (q (w 0x72409289b1070a 0x127c55f80bd1562 0x23a027c3ad009e 0x28bc194408f820e) (w 0x41e4f28caf017b 0x262c58086471545 0x143c49441258616 0x16642a1860482a3)) (q (w 0x1b3c4a98a850986 0x2c1c3d98f470daa 0x494376415792de 0x2e242d787bb0d6e) (w 0x2794075898b1d5e 0x2284443834f0682 0xb443c189111232 0x54457181570d0e))))))) (q (q (q (q (q (q (w 0xde42748115140e 0x4963a2830b0ebe 0xd3c1d18163020d 0x291408a81251846) (w 0x2eb2083ca270e8a 0x2bbc0e485731512 0x29143af8379020e 0x2482083ca270e8a)) (q (w 0x18f42f385c5011a 0x34140a5892915de 0xf445f817502de 0x247448b891b0fb6) (w 0x6f40688e250b02 0x25b455f81071382 0x41e5228379002e 0x2e4c3da851b17b5))) (q (q (w 0xd1c6cf8092824b 0x3342049cfa70616 0x1fa408341519cca 0x55e0688cd0820f) (w 0xecc1d883ad020d 0x41e0278a45075e 0x24e5158093161d 0x2714049834f13d1)) (q (w 0x373c57384d1196e 0x24e00b8b0f148a 0x22dc2e28e651b79 0x143c5538fd30f9e) (w 0x2bcc2b98ac712ea 0x5740a88ae682bb 0x245c48d803d117e 0x7242b98785175a)))) (q (q (q (w 0x1d7c1bc809315e6 0x41c00b8a2b148a 0x29141d883b3075e 0x32aa049c04f075a) (w 0x41e3da87b30b9a 0x22042e48dcf1f99 0x546392898b0e3a 0x32dc0aeca2f0649)) (q (w 0x19640a88092831f 0x13440c741ff875a 0x29140ff8d6315c6 0x1c9438e8881009e) (w 0x63e1d686590126 0x33420ffcb3708e9 0x2cdc5718aef1682 0xde43ab818f03fe))) (q (q (w 0xeb432c804f148a 0x2d4a049c0930e4a 0x272a0c7c9530b32 0x24e32c80931ac6) (w 0x2c3a0ffc5430bf9 0x29241d78a2b1ac6 0x13e00b804f0126 0x24e63e8e9f0cb5)) (q (w 0x3522092c7430249 0x2702102c2050432 0x17845cd85631b56 0x2dc210cc7b50b5e) (w 0x4945774271801a 0x139a092cc23143e 0xa7e00587290ab6 0x1ca2138c47d04e1))))) (q (q (q (q (w 0x1bdc0ff43478ab6 0x19ac15b86da83ff 0xa761ca829c856f 0x2c321d8cc0d1549) (w 0x362419243d1966e 0x49457787b50b9a 0x8ac5b68ae2824b 0xc2c4f28745067e)) (q (w 0x22e42d78f6887fb 0xff439982190f6a 0x27944c58b01024a 0x3ac00b8c91022a) (w 0x358c3a2830b0682 0x1964201834b075a 0x866027834f07a2 0x161c1fec7c31fe9))) (q (q (w 0xe543ca8cd30f26 0x2c4464883ad061a 0x28ac1d78a49009e 0x1e4a201c0170432) (w 0xa740ac8cd307fa 0x100c1868f7f072a 0x2c4464883ad09d2 0x28ac1d78a49009e)) (q (w 0x1d22027c0170432 0x5c573804f0e96 0x3440b7404f8432 0x5c5874159837a) (w 0x284c57e429d8432 0x2a9c10a83f307fb 0xc2c436833f160a 0x367c1a7865913d2)))) (q (q (q (w 0x5c10c83ad053a 0xf943f5404f809e 0x2c340488aee8433 0x9c42cc8df28123) (w 0x2a143b987b10d9e 0x254c5a9818f0b12 0x32bc0ae418f92de 0x9c61ba823c82bb)) (q (w 0xfc214ec64914e9 0x1a5457b4375833e 0xfda1f2cdf11a8a 0x5ea1f9c4e30b9e) (w 0x63c82943f78ae2 0x5744b787450b92 0x27041858f9f0e8a 0x13d422c8aa2831f))) (q (q (w 0x1bc425586010ac6 0x221c48b803d1ce2 0x1802201c7831232 0x1dcc5428599098a) (w 0x100c35b885f0f62 0x254c3a285c920a6 0xb44090815d12de 0x63c5838b5b0d0e)) (q (w 0x3e7c52286810ebe 0x325c18583930746 0x5c08a89e51382 0x19643a2834f009e) (w 0x202a090c6591ac6 0x377c38c835d0322 0x244442780651a42 0x1d7c3c28917007a)))))) (q (q (q (q (q (w 0x179c16782c31682 0xf445f84090196 0x247448b891b10ce 0x1a043af8bad0f0a) (w 0x15cc1c983a3148a 0x2bbc64b830b0392 0x27044b68abf150e 0x48432c804f002e)) (q (w 0x35fc4e04121966e 0x196409083d1166e 0x576352816a8243 0x15842298fd502b5) (w 0x5ae2718d0b0b92 0x1d1468e83e71dc1 0x7263388cb8831f 0xfbc0c6858702d5))) (q (q (w 0x1d142e48c231c3e 0x1ec20aec15d031e 0x161c2e38bd903fe 0x5743a284e9022a) (w 0x1d143dc810682bb 0x96410f82a8820f 0x63e5f48aa282d7 0x5220a8c1511251)) (q (w 0x25bc7a38a430d9e 0x5261858f9f0e8a 0x41c19087770755 0x25bc0a482f905da) (w 0x2aac49841498616 0xfec0a483ef0f72 0x25bc4f2865902c6 0x2b8a0a4c121069e)))) (q (q (q (w 0x22842e1415182a2 0x341465c88950eae 0x3ac0a884d10e66 0x54618587450682) (w 0x5d4720826109e9 0x213c3ed803d06b6 0x245c38c84d309aa 0x1e1c65c8911123a)) (q (w 0x1ee452280890ebe 0x524338815107ce 0x6f402783d10b02 0x279432c812101a2) (w 0x2afc4b7896d069e 0x40fc0c64149950e 0x57426482f91e7a 0x2c040a48c91020e))) (q (q (w 0x19640908163002e 0x41e4b7834f13ca 0x41c3688b211315 0xc2c4b7834f13ca) (w 0x3dcc68241078cb2 0x16bc2e48ae31d5e 0x1d141a0866901d6 0x121410c41499f3e)) (q (w 0x10240ba8e41058e 0x2d6c48e88670fb6 0x2243af8e251cc2 0x5241f387b9148a) (w 0x3440de804f0b02 0x2c1c55f896f12da 0x1d1409283408293 0x1b040b541258616))))) (q (q (q (q (w 0x17402f8bc7165a 0x5d472081470296 0x227c44d87db02b2 0xb6c06881bd009e) (w 0x165c2c38a850caa 0x25b406887910ac6 0x2c043a28a87157e 0x16843408b070802)) (q (w 0x1ee404483e7148a 0xf4400b8c91024a 0x48418581070292 0xd2c1a789e50bb6) (w 0x49632c896f022a 0x3cfc57c8e891545 0x1ec42e485c715c6 0xf4464881251b1a))) (q (q (w 0x34400b8b010292 0xc2c7cf87450242 0x2c1c1a789e50cb2 0x32346e14125820e) (w 0x45465b84d115c6 0x1964185816309d2 0x5467cf83008293 0x279418582330b42)) (q (w 0xf9c522814907a2 0x41c09282331316 0xd3c4f2812107f6 0x3f32083c6590616) (w 0x74522808b03e6 0x255c0ba83e70322 0x2b8c42787db08ea 0x1344488891d1c92)))) (q (q (q (w 0x1c6438884d309aa 0x1c14338889d0f12 0x279432c8a8712da 0x102415f863d0b5e) (w 0x179c255804f10c2 0x6f406880911176 0x2bbc2ba834f07a2 0x522045c121020e)) (q (w 0x291438587151bde 0x1b9437383e7113a 0x22c58386690dd2 0x22ec2d784090bce) (w 0x24431e886111a6 0x3440de804f07a2 0x279432c830b1f3e 0x41c5778575069e))) (q (q (w 0x174a045cb010242 0xd043da81ab08ea 0x24618587451a46 0x148419d82031f99) (w 0x496185854708a6 0x1e440488b430f71 0x1ed2048c9e512de 0xd1a0acc745068e)) (q (w 0x190c662415d8e8a 0x5740928ae31546 0x181c0ac83e704e6 0x1a7c34a8f3d15f2) (w 0x13a408a80910ce2 0x2c041858f9f01a2 0x1782048c9e50b42 0x3efc16885af175e)))))))) (q (q (q (q (q (q (w 0x16843408091160e 0x5c274808b1922 0x1d141a781bd009e 0x41c57785750cb2) (w 0x94c381408b8242 0x2a8a048c6d11556 0x5241e884011226 0x1ee45228091160e)) (q (w 0x8cc4c58f5707ce 0x13c0838aef0116 0xc2c3a2896f0242 0x13e1a789e50cb2) (w 0x2daa045c1f706b5 0x2cdc027409181a2 0x3314387827c809f 0x1762083c67f0c9a))) (q (q (w 0xe9c7f841218aba 0x29243868b94824b 0x19fc388875f113a 0x2c2c32c830b05ca) (w 0xd3c4f4810f154e 0x13c00b8b0f022a 0x13c5878b1107fa 0x3bcc5794149802e)) (q (w 0x1a0c74488fd15ce 0x2c143238a1315fa 0x271443682d101a2 0x5242d081251416) (w 0x2c3c0878b0b154e 0x13c1a7865913d2 0x12a2027c017022a 0x942092c7810e1e)))) (q (q (q (w 0x19620a4c031006a 0x13e0278373172a 0x566566852d15b5 0x3dd20aed02b1a31) (w 0x1d145a4416b8a5a 0x7de5ac8cdc831b 0x2a420ffd00910e1 0x12e43d142198b16)) (q (w 0xffc0e6421f895e 0x9463ba8560839b 0x335a129c19d0219 0x402c09e42618066) (w 0x9f6346854c827b 0x3962047c30b011d 0x307c63e42a98ca2 0x11bc23d86b4858f))) (q (q (w 0x964160828485b7 0x20dc1658b3f0583 0x1d7c3c3891d0fb6 0x6fc2bd837b0d1a) (w 0xbe63b8879485cb 0xc06237847b0d61 0xf1c1ad82a10f3d 0x1cfc1388d8a868f)) (q (w 0x1ae445242718616 0xff6346881087a3 0x1e821ffc58b20fd 0x6461e4835d0322) (w 0x10061cc80e70305 0x34aa201c5b70a2d 0x223a20fcb3516b2 0x19e43c0445790d6))))) (q (q (q (q (w 0xe1c3c444598eb6 0x2cdc532446d8d0e 0x297411b905489cf 0x43968f43202e) (w 0xc3c5ef84e70f32 0x430a273c0d911ba 0x3d0c80b85350616 0x139c5ef8b370002)) (q (w 0x146e25a8e4e89cf 0x27322a6cca90f01 0x46e507834d0236 0x26a22a7c8cb2179) (w 0x46c4c1455d8726 0x15c63a7873f09ce 0xbca2ccc8bd1715 0x133c29245b18ebe))) (q (q (w 0x1d9470945c381d6 0x133c67783428b8b 0x121430e43438e4e 0x1412242c68f0516) (w 0x3c00684250852 0x2ec73d447d88fa 0xc447ce463d824e 0x106c82290728cd3)) (q (w 0x37343d3466b8826 0x106468884ca8d13 0x1b968208fd10e06 0x2f7c7b5839b0cd5) (w 0x1b9e2f18ad305ee 0x35bc3218b25159d 0x2b6454b8bb115a2 0x2b64855892316b2)))) (q (q (q (w 0x1ba61b98acb15ae 0x3d9483989050831 0xbdc7b58c8f0e72 0x1bc484886e88de3) (w 0x19ac5668b9f0d6e 0x19ae17b8bdf1ed6 0x1ba651a8b451fd1 0x41043818b4d0995)) (q (w 0x2b4c17b8bdf0cd6 0x39e47c78cac8cd7 0x19aa26bc4d909ae 0x4ea335c6e70bc6) (w 0x222458d46e781ca 0x16dc42188451106 0x1c1e2f18ad28de3 0xaa4386c68d200d))) (q (q (w 0x1d267aa86ac8553 0x2b5a3bcc1e50835 0x396c1cd89fb217a 0x11c59e477b8836) (w 0x1b1c41788790492 0x1fb446d88d901e6 0x112c5618f530d12 0x2b3456586f10b6e)) (q (w 0x29bc554853d0a6a 0x1cb4106865112aa 0x33543b2821b0c0e 0x286c1ea81a91472) (w 0x2b6454b8a95082a 0x27ec15f89d9166e 0x74c0c2807d05e2 0x1e7e17d82e717ce)))))) (q (q (q (w 0xe6c56b87591cd9 0x1944303879f06e6 0x276459b8ad9152e 0x2fd23cfc2f113f6) (w 0x1ab43bd8ad70266 0x16dc4698b811812 0x1c84565821b1586 0x1d3c56685351436)) (q (w 0x2a5c5ef87551ac6 0x2ec45688b3715b2 0x27645d88ad10f3e 0x1a7c3568ad68267) (w 0x86c2db86211702 0x1cf450d8acd1596 0x358c5688bdf1b3e 0x4cc5678bb10e9e))) (w 0x1c1c2f189d9152e 0x1338cd6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1144037463540572278),(1,1139548158973976733),(2,14942159955973048942596),(6,128657491853459),(7,128657491853475),(8,131952268165232),(9,94905178138069340432818202),(10,14499618272979467206722),(11,1040449),(12,279804977834492407918379769892),(18,257522057164194992526507319301),(21,1540348728224423943),(30,3449173),(31,37783433354953238615048212),(35,99135754568056224639950865),(37,9740061028098951421956),(38,9740205143287027277828),(39,5704785945),(41,10201727113),(42,11275468937),(43,11275534473),(50,4612235507615410913300),(53,7748657933326583041130878101348381),(57,8412706208291262996684),(61,118211795427462),(65,137453383598263),(66,123709353566342),(67,95668115996806),(69,777463219196383572383053946915),(71,118210252169363),(72,12544348967910376710169),(73,31133566520765790011596820),(75,103916398542876),(76,126940162754778232313184264),(80,11342758033),(84,1085498367919399057),(90,314473646385435442063948152894),(91,4990022472863264961743147561582738),(92,130869245464505973024653331),(94,136352059637788),(95,122606016749714),(96,963870387829194903),(97,1126035158719455379),(101,1531274456545304595),(105,126034354072502717410123781),(113,1008909681496891488),(119,1764762774112797123438590556241924),(123,10256777031044749778962),(130,7748456757111532191891),(131,309519165702383344790020784148),(133,12987016787981905403921),(134,963857191877664914),(135,136905372278936),(136,963870386419859607),(137,963870386419851410),(139,7140255034235639892578951104208921),(141,1121501872545857561),(142,4686035998007800537113),(143,76776124683524217620529326),(144,1144052309028421790),(145,1139516821348917417),(146,7708197100478707265417795000934436),(148,16644743321),(150,6494015113553058668695),(151,14093884494344469831742),(152,10805747849),(153,9187347827555595616318),(158,65289890285392777876488328),(164,1384583),(168,631421962669094798853391327398),(169,959370085595840540),(171,309521885637903525115114790937),(172,9187487474327342465108),(174,9335178537559492567228),(176,1004422576154566802),(178,2039934),(180,102761830983068565259853837),(181,136903627808894),(182,1603340847951945795),(187,11342758040),(189,12544240884268099280916),(195,1585320401322631191),(197,14093884496544901898271),(198,140204511477943),(199,13135198732569329573973),(200,7748657933327505630536693407170591),(201,103367511432038389123637279),(204,130869688240410236721250326),(218,1026920777309823001),(219,1253523),(224,136353737359509),(227,106390084321065884673318929),(228,586821362054553139349490728980),(230,12961250901750548473411021536191709190),(236,6235706646178032681105),(246,314474553079800153585719148592),(248,1026915278745280556),(250,68626385208281711219426285001946841161),(251,1878069770600275997),(252,123156175200352),(254,124825206662251983023669283),(255,99438502558830936929648678),(258,15237474508084322050083),(259,266421884743309767549864571620832230993162666822909956),(263,107598235323386772274356229),(265,163421384845592134983488684036),(268,76473192162264420699144232),(271,4259615215970149929739173861203024712002945030),(274,10846928735012546469922),(275,302088503152122024918421790770),(284,69822587350213885338714246),(285,819750800968704162),(286,1035923583082487970),(287,1035927981531652258),(289,849262534061933689622128803881),(291,12544240880419607257117),(296,9408839397670125191322),(297,963858841145106578),(304,118757524668551),(305,1053967671761666148),(306,534855083154316699033710788742),(308,1108014715043799218),(312,616563660694777932726655975573),(314,128655344099495),(318,940942028866989159237881798692),(321,1144046811940167885),(323,128657491853384),(326,314474553079800153035560886345),(327,16980582593),(331,15033852000),(332,108203214755541699262816303),(334,13134590743870720811049),(335,75566940528418967394861219),(337,886400735498763035597200678959),(340,2535603288355037357259617449910313),(341,309521886228262385869476298788),(345,126455314186407),(347,131957436235947),(352,742796666782232786991896141860),(355,13171430180025444933652),(357,742796666782169733297973993489),(362,76473302901284455144849452),(364,40877472853436668045275258667638792212),(365,1135037413527871660),(368,1085464828586475654),(370,93545331599955759284249284038599297560912969662103558),(377,15237560108916392214578),(380,139102986404027),(382,1052287421288860518264385323050),(384,1080994217999425708),(385,13208620927740382339173),(399,314474553079782138634568073261),(407,1139548160853319892),(414,104465886920854),(417,846825343594456656829869645894),(418,69822587350213336656715910),(419,7748657933327505630536693407170607),(425,14020097521898996146236),(435,855787295844155546),(438,14794640053176776130566),(442,7084410014100092207265),(462,8191327264457341788313),(468,16711630906),(472,623959260669658789606316154921),(474,123315045777652445849600045),(477,76473819441638766588133400),(478,38388006967746293205008432),(479,31133566489239492302782484),(481,119686534117683002794442758),(485,14020088505352483135548),(486,125358822826132),(488,108203214796076295335501894),(490,869299743993495686),(491,75264044954699308843057304),(498,1139541012483276900),(505,5172633493307874108342654270357656),(506,1825580282690812405835944039596036),(507,12544240887016878350356),(510,309521885785499995703800602660),(511,9335106465120168116248),(512,8117526765266443411596),(513,103367843581523604846198806),(514,7221379652282700511306904238661652),(515,8620338555198160893675308820422701),(527,15385147558010426982420),(529,250093812170447533423001124868),(530,108312768168070),(531,13355991186),(532,116009349562502),(540,12617719836),(543,11953868503918762827780),(544,11953940565911115702276),(546,111225344864159682825560109),(547,118210252169369),(550,267897727131297793740453417331652345778334388377927684),(551,4686035998007800537148),(552,1753287),(553,1884359),(555,2761029),(556,1711436585059000412),(564,1139547057113210924),(565,99136086636484344456749124),(566,14020088508101261893661),(569,131954013085808),(570,1117010917840052393),(571,120407396073606),(572,129203489095814),(574,8634067138275356352716),(577,89070643503128),(578,7221280614359363798183568682098724),(579,2271867584580155762065474714730502),(580,126941195970631135958433804),(581,131955422699664),(584,1603406818917769252),(586,15302434957),(589,968374537145335961),(593,136351992700972),(594,3006801),(595,13134617770966043172905),(596,107598567396306946577735716),(601,111225344823623436009480237),(603,94905362591999278646140963),(606,12396644407632368042000),(607,12396716465226405969936),(608,1121526064957071573),(613,123159329734800),(614,131955422757008),(619,32519805371484503681167478438865655560670323720196),(621,14757800630218742456338),(627,136902083813440),(629,107598235323379625314517013),(632,14646958014196714102818),(635,125908645748947),(637,116012168552597),(640,1080967275534819440),(653,2535603291982036199550387625500713),(656,999917878962077846),(659,12953297049),(678,309521886043808464729033900100),(679,14056981990751726837801),(680,124826092304153396034289690),(686,864795044853841948),(690,999917878961709203),(692,309521886043794948981476851748),(696,16711680064),(716,15495837032401188085792),(720,16980041901),(721,1139547060871864348),(723,1135030266232471708),(725,9298154428528259072029),(726,140203907670182),(728,124826203092707527279206450),(735,127006345191593),(736,12282167320),(737,9076770979995399643159),(738,14093884494345341984823),(744,1711436584052031547),(745,1008928926708973726),(746,1144037465621479582),(747,1144037465621446814),(748,1144036915530088606),(753,16711852185),(776,14905446649199623692322),(780,15827869416879370706970),(781,1126004373065261226),(787,1135009365041324077),(798,100066363891861),(809,126455112409193),(811,11812544551),(812,12214345753),(813,12618036868861838139465),(815,34155881083312061513179161),(816,126941380505638513257439277),(820,1745043),(822,1130532711032996003),(825,13134590746069945851940),(832,11543756844),(834,14020088508100255383581),(836,21103969179244283554915497800689565758),(845,1067479020399337635),(853,16577388646),(854,14093884498192760496190),(857,279807698323495990643430916169),(861,1108008118578200754),(862,153826074712310752356334116195437035700228),(865,12544231877068844466196),(868,13503521126143666995246),(869,13503584176538450182190),(877,1080995317913796782),(878,1144046262788374702),(879,1144045712696983726),(881,267426484283635819374929559620),(882,628946386519264052574164533424),(883,972894628239057046),(884,32644797613785567904186404),(888,770037091630745471645229850662),(889,9372031486712725946576),(895,1053962173263577112),(902,107901241636118767281340461),(909,15790962431127678763058),(932,314474552637028746872188534829),(945,109413689270439),(956,869298093987930257),(958,819740896840089625),(966,139104060408001),(974,14093884496544902397999),(978,135802639327385),(987,140203706269886),(988,1148522920622030982),(990,2271892346101135253292025345753104),(991,14499438098204019703812),(992,14056927944257059758112),(993,8744815141316982169778),(994,14647012050793696116740),(995,14794586003383372529668),(997,127241951433774327643832325),(998,1085497817693896828),(999,15089787958356128956422),(1000,140200283398294),(1001,14610172612439680614406),(1002,37782326356633139330547744),(1003,3514709),(1004,14351918195407746891782),(1005,3547421),(1006,3252489),(1007,3318025),(1008,3350793),(1010,16845856894),(1011,3350797),(1013,14462598659850004201478),(1014,257522661737771761182796259363),(1015,1711437685778513980),(1016,128451984121095870547787811),(1017,14295728281),(1018,129661279064764051601522700),(1019,128452353245149422426816524),(1020,2292152471272627305893066048929821),(1023,3350807),(1026,14056563113100126093320),(1027,9224218816401005355167),(1028,9224227824150619988131),(1031,72544035643007747563986972),(1033,131403384955016),(1034,32644797613785568709779494),(1035,94905362591999278646181930),(1036,869295345141883030),(1038,58492968690803916469930165103328043077),(1039,130568490019389275818967082),(1040,1022575348745992497062811754541),(1041,15385134061506068627506),(1042,12581233460404688822340),(1043,3252519),(1044,136351657033793),(1048,3219755),(1050,12953428116),(1051,3547437),(1052,15532708014095745040434),(1053,123157919563830),(1054,3383607),(1056,3449143),(1059,3547447),(1060,3252537),(1063,3383611),(1064,3416379),(1066,16980123811),(1067,3547451),(1068,1581243),(1069,3350847),(1070,76473782489603825892761810),(1073,3023169),(1075,3547457),(1076,3187055),(1077,3252549),(1079,977398777151930452),(1082,15532626924561561583633),(1083,3481929),(1084,3514697),(1085,1076457628526428294),(1086,7121204404911619604625),(1087,14610298737421724516418),(1088,1107989974220087459),(1089,3481959),(1090,15053020595190753755202),(1091,3481969),(1092,3514711),(1093,3285359),(1097,10872832072),(1099,14093884496543493054526),(1100,12101532526851584983057),(1102,37782916742528135302717465),(1104,3383639),(1108,94568872820780),(1110,92369849565224),(1111,139648849559678),(1113,123157920063584),(1114,125355198398564),(1119,3514721),(1120,89070912028700),(1121,126454710026342),(1123,126035128867289459990167588),(1124,3449189),(1125,3121509),(1128,3383655),(1130,13245334264205453803579),(1131,117658617004118),(1134,105563989098560),(1135,106115087179830),(1136,16644325522),(1137,89070643593240),(1138,138549337931900),(1141,123156175143008),(1142,126456052408487),(1143,136903627563161),(1148,1139532766214004890),(1149,116559105376340),(1150,2292179711696774761222180664901661),(1152,302088503152122026567353647124),(1155,1008906378531905561),(1156,8117526748223207784582),(1157,990909029164671124),(1158,1130522268021588116),(1159,9408708775686597656730),(1162,8191327264458147020934),(1167,41208603472620747060450261293039165446),(1181,127006345191587),(1183,1139547060871864533),(1184,102265454215226),(1185,16980582458),(1188,1130524467246309524),(1191,1116990575532621970),(1199,954846689523851305),(1216,1121521665836261524),(1219,140204712886460),(1221,1040435979809603753),(1222,1085473624947933318),(1238,8855234388183685071007),(1241,9076622340864248823952),(1256,139104932823228),(1273,139104932823233),(1276,1148524020670529670),(1286,136346489118761),(1288,14020088513048594620445),(1289,2040037),(1291,1062952328209211555),(1292,1148522920890466438),(1303,136350314700828),(1304,2535558722512516134796365530431500),(1306,13208332683068834390054),(1307,105015240040582),(1309,3763460089245669244944),(1310,1135024216703516796),(1314,1523770),(1315,1135007169977524265),(1317,2072634),(1318,1876180),(1319,136899398909976),(1320,1040449173949014168),(1321,869299743725060230),(1332,136905774383190),(1333,869292046472691846),(1340,100066833662017),(1342,111225344855152482161369129),(1344,106179065807071620372715647736749119029252),(1346,136355147104460),(1354,8892199941622461628550),(1365,1085464828318040198),(1367,7121289989798757662854),(1369,869290396399935622),(1370,564532698138107373520033136656),(1371,9408663734191557648528),(1373,64986884071755370049175686),(1376,9408924951217557471366),(1377,108202661339699891323461673),(1378,139104396026049),(1380,869292046204256390),(1417,4990007617582793537179848369430674),(1418,12618144956902162473030),(1419,12987016787980898795549),(1420,108203030288100962167349295),(1421,886468435086361993005005873190),(1422,117659958960231),(1423,12953469101),(1425,1711436585125773371),(1427,114910777647249),(1428,16980566209),(1429,139105000063169),(1430,2150158270771006118228631549427716),(1432,864796144299327633),(1433,16980517093),(1434,3416405),(1435,2089209),(1436,2089032),(1437,3481957),(1439,25942680003081725013854013281011702741382419578886),(1443,33249445000048514215288873),(1445,96768365961361),(1446,96768365895825),(1447,14295646361),(1448,14295687321),(1450,124825760334823710345732118),(1451,136905708183705),(1452,3416445),(1454,1121515614495227976),(1455,16175112365),(1456,65305546110558776927524043133746167844),(1457,1053962173263609884),(1458,12987070831177568092189),(1459,945860546884928576610397478974),(1460,117110606282909),(1462,1117010917840052386),(1463,14020097521898190503981),(1465,3121467),(1466,309521886412716319656584380466),(1467,9076798002144061595846),(1468,16980074679),(1469,886400735498763035597200613417),(1470,31133566520765789206003734),(1471,31133566511757491043901476),(1472,115758447680766126273667110),(1473,1035945573583085612),(1474,38386973832960382815485977),(1475,12617662536),(1476,12618104422856248696854),(1477,12987079838376689066016),(1479,14295728275),(1480,117110606282905),(1481,136901949841558),(1482,1540279),(1484,3383679),(1485,12986944728738130567197),(1486,16711876823),(1487,16711868569),(1488,1728660),(1489,18445188629502782599727253331441336326),(1490,3121521),(1491,968391031162069145),(1492,279804977650024972130093441094),(1493,4612172460518827106333),(1496,2040039),(1497,140204713017532),(1499,16711999704),(1500,17114800344),(1501,13134568225872583958569),(1502,38387564223370526038818852),(1503,1499284),(1504,2039987),(1505,4685981958111478079561),(1507,2150158270771006118235229424582662),(1508,500914421643819640010762882085025894088710),(1509,115457101795695840444506167),(1510,1540259),(1512,16711868629),(1514,12617801876),(1516,140204713017564),(1517,16711876791),(1518,972894627769270408),(1519,16711950489),(1520,2056380),(1521,16980000941),(1522,7859114700806403817619),(1523,954858789118541908),(1524,13134568225872584286281),(1525,136346489102377),(1526,797230050293841964),(1527,869289847181066376),(1528,314474553079777633937241219132),(1529,12617719955),(1530,139101174382740),(1531,959364587500781715),(1532,3219739),(1533,1711437685778645052),(1534,1008923972261961824),(1535,7010586999660775391376),(1536,990912329042010260),(1537,16980123826),(1538,1135009364772757533),(1539,1139548708125474840),(1540,3416421),(1541,1080981566299963495),(1542,34155881083312061513310249),(1544,1107986124989816982),(1545,309521885785355860172880551948),(1546,126455112343653),(1547,117659958960200),(1548,1035945572509343772),(1552,9187491964736656031880),(1554,106114483298440),(1555,309521886043803961129003819081),(1556,7010609527556194648214),(1557,38387305919409498479984711),(1558,1080963974113919079),(1559,1148518522240098457),(1560,14093884494345342271579),(1561,127005875314838),(1562,1085463728806477960),(1563,626472317984203320457947660361),(1564,1008906380075917408),(1565,1107991623756079254),(1566,2031795),(1567,132504104542344),(1568,139653413519479),(1569,3137917),(1570,38388006945223344514359351),(1571,1148524020133937302),(1573,111225344855152483302244369),(1574,111225344855152483302383633),(1576,125908645748914),(1577,100609542119447),(1578,2109625644049131916409294293352470),(1579,1108018015256764614),(1580,1148557009375551696),(1581,139104999932097),(1582,140204713017537),(1583,8449599696438547857613),(1584,1004400035360940166),(1585,869299193029795985),(1586,16644538392),(1587,135252212498582),(1588,7708197100478522779962659396091940),(1589,119859250946199),(1590,16980418765),(1591,1085497266528592041),(1592,1121523313090568345),(1593,125358822826137),(1594,13134568226422339739683),(1595,136905708200089),(1596,74357424268861746055495830),(1597,12544240884268099248148),(1598,12544240881519320178708),(1599,9335106465120168362038),(1600,1139547059932070061),(1601,102762421346442267177754644),(1602,107598567396306945705582628),(1603,7969961829224420925593),(1604,1531274456680013892),(1605,107900466539568310081847304),(1606,118209782268051),(1607,2056441),(1608,16980598910),(1609,12987016787981905764384),(1610,15369609357),(1612,139102248345788),(1614,13208440776058035019846),(1615,108203546837467422882717769),(1616,136905708282069),(1617,14020088513050473963580),(1619,12986944727638283100185),(1622,107599010100150317097787460),(1623,9076761955202013356184),(1624,309519165960714326864380264496),(1625,309521886228293921512698118192),(1626,11342643239),(1628,309521886043754412736338427924),(1629,15368822853),(1630,136346220535877),(1631,1531291499445788692),(1633,255045572327589054522597621764),(1634,267426484283635823224025587732),(1635,309517654655852345188011106340),(1636,1130507972357013670),(1637,12953297044),(1638,118761551200390),(1639,1711436585125814331),(1640,37783433305408145155653652),(1641,139104999809212),(1642,7969750132551123648656),(1644,12550774932),(1645,14020097521897922068509),(1646,1711436584387567645),(1647,13208400238713586335751),(1649,139653413257335),(1650,16644497587),(1651,1139548160853246157),(1652,1139546511585804493),(1653,124825649627337670324174870),(1654,140203907670214),(1657,12618104424505784590406),(1658,6936818041613744103564),(1659,131403183644834),(1660,1126018118436970674),(1661,111225344855148633400934441),(1662,1080989263283986477),(1663,12618104419007823659030),(1665,9076653868811560542377),(1666,1531274456680013844),(1667,777463220856599546766528233517),(1668,9076798002144061104275),(1670,8154447273364238590130),(1671,1711498158918287452),(1672,1144019321196298385),(1674,130857387614374),(1675,12550643865),(1677,1085498366912733360),(1679,8191327264457341984921),(1680,37783433282889047305846804),(1682,968378385771675807),(1683,99135643833548586854195208),(1684,1053968221517553861),(1687,16979959971),(1688,137455463973027),(1689,1053962173263740972),(1690,107598382910851810973032521),(1691,12617752723),(1693,107598567364772951415431204),(1694,1080981019430133872),(1696,1540117),(1699,72237302682620305099563049),(1700,124825391170226766032961571),(1701,140202431144114),(1702,103364630323284),(1703,136349642842153),(1705,1139547061341618364),(1706,2040023),(1707,108203214751036998446268454),(1708,279807093712908632553433726984),(1709,92366560895079),(1710,14093884496544566927422),(1713,2039991),(1714,136899398647832),(1715,123314344747336099095494722),(1716,107598235323386772274618404),(1717,1080995317913796785),(1718,14130737436900431904838),(1719,38387453524891685003911241),(1721,1499197),(1722,14093884491596093177915),(1724,99135754595085519187116040),(1726,12544222866021097381913),(1731,1053962173263822902),(1732,963857191877664917),(1733,74356833937019841417511061),(1734,1080995318115123374),(1735,107598382910851810972770345),(1737,982944339723124794798035222532),(1738,257522057164195006273020002312),(1741,1022612829910598193043928178770),(1743,16712130686),(1745,16710697014),(1746,136900740825132),(1747,1053962173935091798),(1748,777463219122592087540249108499),(1749,139104999932061),(1752,2576168112700828914875934930616368),(1753,9224362949183414198299),(1755,136349642924073),(1756,12953510061),(1757,16644538422),(1759,14093884496544566927454),(1760,14094172729670101811310),(1762,972895729294401689),(1763,16912932988),(1764,98417566302248),(1768,14093884494345543311407),(1769,170161456236168507727740851050985552158726),(1771,124826276785104381853261853),(1773,16980123831),(1776,37726371512884956802973384372658518878577282498566),(1777,12617965716),(1778,139100905013276),(1779,12987079838376621940768),(1781,1126035161202704531),(1786,1139548160853319900),(1789,1135035763589218428),(1790,14462814868371346866222),(1791,1112518866104737967),(1792,9335183033460055146536),(1793,9335137989766461849640),(1794,1008895386972848156),(1795,106115556016156),(1796,115457101795695841719967806),(1803,1531305793096949828),(1805,102262970490925),(1808,7261949424761318277198634274832406),(1809,13134568228071808999492),(1810,1711436583582261277),(1812,14462751817976563679278),(1813,13134563722822712401961),(1814,1876037),(1815,1715922041267961924),(1816,128658230165717),(1817,1715922041267847188),(1819,1531305792627163204),(1820,127246378976657376568582212),(1821,2535603290470878902517952183566344),(1822,257519336601526065335468851208),(1823,309519165554800378403080085529),(1824,703177749821822150881258446868),(1826,12282339485),(1827,10331000857603021651976),(1828,37783433354953238614933524),(1829,106115153362972),(1830,1121522757898338390),(1831,309521886228275893918706802729),(1832,562999986905186364),(1833,881516070650823149022048067652),(1834,881516070650809633274893770793),(1835,106114818744468),(1836,107599010100150317097525289),(1837,132504104575136),(1838,1121519467081924760),(1839,136904231780504),(1840,4612068861783069401113),(1841,3980836842683139703456632249735431159801757700),(1843,309521886228302930912586891324),(1846,309521885896220999688657412137),(1847,108207678930658481849253958),(1848,309521886228302930912586727472),(1849,314474553079809162984064254000),(1850,869298644414054428),(1854,1466422),(1856,135252682399910),(1858,1532077),(1859,309519166034501308108228821040),(1860,34155954888303855178162196),(1861,12581165904211053412388),(1862,267425577257171164430682325012),(1864,18777536198219978401174215792364224537),(1866,14056968488198980911154),(1867,1135009372893569078),(1868,1108018015256764582),(1872,59488125444868289422899942028556886086),(1873,1026939476592181396),(1874,16980123796),(1876,37178306339835773781852182),(1877,15302287460),(1878,990910679707459780),(1880,35666780080896418228256788),(1882,267426484283635825972804730948),(1887,869298093518225553),(1888,13245334262555582586950),(1891,111225344864159682825420845),(1892,886400735498763035597200875593),(1893,12618104422856248696902),(1894,65289890285396626838331528),(1895,1582216129874555527191914881269764),(1899,819742003801809045),(1905,13134969048988400787554),(1906,127005875314840),(1908,37783433354953239219109968),(1909,529902416081260367648156778536),(1912,972894631594852445),(1914,309521886228262383120697229360),(1915,37783433305411991768399901),(1917,111225861386506744732852297),(1918,2576145827663652890332513010057222),(1920,1711436585126092892),(1921,136903493345433),(1922,2535581007550171788191001263603741),(1924,2150175607069896720337866078683142),(1925,140204444393625),(1927,1616842849465811012),(1928,136904701427878),(1929,103366957998189880329822233),(1930,314473646569853338256736239648),(1931,132504104542374),(1933,255046176679849920945535090713),(1934,1139548160450666684),(1936,10883930309550351187974),(1937,11745296521),(1938,38388006967746293205008420),(1939,16711950549),(1940,38388006873160804150575164),(1942,7969817686545936883848),(1943,1121517267924459668),(1944,1148555359436677295),(1945,12987079838376621506589),(1948,777463219196379063835288641562),(1949,105015307264163),(1950,1139547061341757658),(1951,1139547061073256666),(1954,127005875265686),(1959,1139540462795399294),(1961,11437553315291882373142),(1963,1107986125593821343),(1964,1581114),(1965,117660361891926),(1966,13208440776058035019814),(1967,123159530209376),(1968,1144031963297800216),(1969,13134644792563942072356),(1971,869298094726373552),(1974,12655038458795020525655),(1975,8117540287063797284998),(1976,14093884491596093153335),(1978,16711876734),(1981,103366308110390),(1982,16644538521),(1986,37783433251362199170162713),(1987,13577880060690826919984),(1989,14093884482798926389303),(1991,2150185509078721673959301611405318),(1992,1085481873164509360),(1994,1661896990164615260),(1995,309517654213058424327385866260),(1996,37783433377474536360345636),(2000,1107991623756079270),(2002,37782916796570231319535641),(2004,135252212596871),(2005,1607853793696514108),(2007,309517654618958859791048974396),(2008,77078245480485829914345686),(2009,2535603290470878943056946704973884),(2010,309519165960682791220285775897),(2011,2231322579063310946032723608133657),(2012,279805582444985181619504783385),(2013,2924887),(2018,12544240880419607224340),(2019,309521886043731894736724926489),(2020,12655015938597054988338),(2025,12986944727637813633041),(2026,999917328065290387),(2027,32644797613781719613751364),(2028,131403452113065),(2031,552159645417589399154955108384),(2033,8412706206641659936916),(2035,1540243),(2036,13134568225872584187940),(2037,1108016365720379555),(2038,14056991003448674074683),(2039,102762421346442267177754649),(2043,972869888757645460),(2044,534854781218009700555769921681),(2045,1026939476592181401),(2046,534836342184368728903346888740),(2048,1139548160450330797),(2049,309519165554746328059786534937),(2050,16175161573),(2054,968378385771675801),(2056,1144003376062832766),(2062,140203706343622),(2065,37783433260371047692345364),(2066,314473646569853337156889067552),(2068,309521885859327511541238308905),(2071,8892199938323523223592),(2072,1085473625686220960),(2073,2535603290470878943056946705014844),(2074,2535603289261842402441629530554413),(2076,12617998484),(2077,990909029164744852),(2078,12544348973407935168532),(2080,132507124736176),(2081,14295769245),(2084,136903761911961),(2085,107599010140684363212816420),(2086,131956697014313),(2088,1135043461647204461),(2089,77076953924640905016508550),(2092,107599010140682712871411717),(2095,1117025214645706970),(2096,1117025214645616684),(2097,2072763),(2099,309521886043803961129339363401),(2102,16980074644),(2104,1144052856032034935),(2105,869290396399902854),(2106,309521886228262389718572482633),(2107,38388006967746290453422121),(2108,9150670558927722856624),(2110,14020088513050473627693),(2112,6653284013773255429744325292130308),(2113,11611119769),(2115,9187478466035421749398),(2118,792726454291071120),(2119,75566940483363176556175494),(2125,136350314733717),(2134,136351656189993),(2135,136352328237097),(2136,136352328237224),(2141,2031764),(2142,13134644787066249257001),(2144,12618104419006816624659),(2145,7969961814379671527572),(2148,9150625510835545890969),(2149,97867676278827),(2151,72543445158030259979558956),(2156,172879561212315112242957625037848582643718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478501 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c0a281471501 0x35b2335c76506ba 0x1a2634487a70e2a 0x106c20981e507a9) (w 0x5743b6893e8e0f 0x1c3485e415d9aa6 0x1dee2bd846c8e1b 0x1e7e27280fd0a49)) (q (w 0xbf20b0c55f02c1 0x298217ec76504be 0x2efc85747a18ae2 0x30245ac8c688f47) (w 0x19fc32686148f93 0x3024106827c8fd3 0x38472b427d96b2 0x2dcc3c148038e4a))) (q (q (w 0xc44461480b86ba 0x20467da8a9e901b 0xd02035c3c900d5 0xc2c00580fb18f2) (w 0x206e6b18b008793 0xc82172c20d05c9 0xf42cc482f8732 0x10541ee8ac88b33)) (q (w 0x15d465348438836 0x85c12d81fc90bf 0x5141ae42178c16 0x2296173841290db) (w 0x2c12458c1bb02e9 0x2f0419048b7966e 0xb1e1638d3a917b 0x20365e6880d0641)))) (q (q (q (w 0x4541a6810f13c1 0x230e580881b1446 0x240e56f8a6918ed 0x14ec568844f116d) (w 0xdcc58089030eaa 0x265c406839b1606 0x2f7c58049059186 0x241457588c3132e)) (q (w 0x2b4471f8a9e9187 0x39344818bd1132e 0xe245208adf1602 0xe6c5818399137a) (w 0x240e4618aff101a 0xe644de83731021 0x2c0c4618aff0d0e 0x20341cb8a030736))) (q (q (w 0x32847e38ad09023 0x1e644088aeb1b3e 0x240c5808399137a 0x2bfc1cb8a030d0e) (w 0xe24520875f1186 0x20341b9839b1606 0x2b447938b009023 0x1a1c48189971f8e)) (q (w 0xe5c50188c315fe 0x2c0c1c48a410ebe 0xdcc1cc89bd0736 0x6fc78a4905901a) (w 0x2414575857b0b6e 0x1cdc3af8399137a 0xe2452083c51206 0x2044582881b1446))))) (q (q (q (q (w 0x20341cd8b03132e 0x2cb421b86109023 0x205c25b825f000a 0x16f40a380d5109e) (w 0x31144058cb91222 0x13447128b751e52 0x1a1c3af83050b02 0x2b42308c3c50e6e)) (q (w 0x259c4b28611010a 0x26f41b98ab914fe 0x2c0c4618aff0732 0x240c1cb8a030736) (w 0x20341c48a411022 0x1ab2042c81b1446 0x214575877b1886 0x290440d8a23078a))) (q (q (w 0x2c0c1cc89bd0712 0x20341cb8a030736 0x21648188c315fe 0x2145828b371601) (w 0x18461be907c810b 0x29f2406c7651795 0x159c3c048118d0e 0xc445fb45678eba)) (q (w 0x297400b88b69037 0x1b92042cb01010a 0x27e41ea8087057a 0x40c42098b4b033e) (w 0xbec1ea46e585ee 0x229245bc4150836 0x22dc0ef8ab307aa 0xe3c3ca48a5871a)))) (q (q (q (w 0x1d7403248c38ee2 0x105417783d480cb 0x15cc2e849038836 0x24161cf90008ba3) (w 0x49648d88cd0249 0x1842489c2bd0dbd 0x2fc1b546118ebe 0x2fa18cc00b0632)) (q (w 0x33dc1b483670636 0x1ddc3d987b50632 0x105417a83d4817f 0x328a18cc38f0e0e) (w 0xd34512431b9196 0x24864cc89e306cf 0x3ea2494c73f12dd 0x24f4494893d1cfa))) (q (q (w 0xfce3a183f29253 0xc401980e10271 0x52449a493183b6 0x24f634a8b2a9267) (w 0x243a49fc0351e2d 0x25ba487c30d0712 0xd342414953966e 0x255e1a6892892ab)) (q (w 0x90c4b2c28312c5 0x14d44ad844b162a 0xcc610826111d6 0x25bc00487310062) (w 0x24d44948629000e 0x25dc00b8945127e 0x34466588c084c3 0x1c00482610906)))))) (q (q (q (q (q (w 0x31c4bb8017128a 0x18a423886f284c3 0x421c49746f392a6 0xcc1df895712b6) (w 0x24a410d896f006e 0x17544b2893f126a 0x1f413086f30986 0x18a44a6894508de)) (q (w 0x9864a98977002e 0x984379cf1112cd 0x9864b78037006a 0x25bc01b80351e21) (w 0x14ec072813c92cb 0x2f9c5e8834d125e 0x251449f893504c2 0x1c4a98977002e))) (q (q (w 0x1fc03e80750062 0x4f64b789290656 0xdc01a864b0de5 0x5c4bb426192de) (w 0x1c49f895311ba 0x421c4ad46f38012 0x308447585d51786 0xc40048033000e)) (q (w 0x25dc4b7807d006e 0x2144a68955127f 0xdc01a80090c72 0x11c436e846f1252) (w 0xde09e896b00fe 0x25ba36ec75112dd 0xdfc72749539772 0x24c458f88c11272)))) (q (q (q (w 0x1ddc25a89731282 0x253439287571922 0x194c36d85351f62 0x11bc03f8bb10ea2) (w 0x1e64120896b08e2 0xc461088eb0e72 0x24003896f0066 0x4f401b8957125e)) (q (w 0x23741a48928806f 0x194e0048007027b 0x4f2498ca4d12c5 0xde0048007006e) (w 0x8441048e6317d1 0x24e478d84310d06 0x284c5f7808512c6 0x251c4a880271762))) (q (q (w 0x25344b780350062 0x13c4a2892901e2 0xd601b8932804f 0x14ec01bc0e50a19) (w 0xd4249849712de 0x259c39d86dc827b 0x254c4a6896f127e 0x2143ac90668a1b)) (q (w 0x1a845db897312c6 0x25dc286896b0d4a 0xd4338846f12a6 0x4f447d894d0ca6) (w 0x1c4758149126a 0x1436497896f0012 0x10c41068e8b09d9 0x25cc4b189390ae6))))) (q (q (q (q (w 0x19c435286a10d52 0x13b2329c261006a 0x15cc83a86a9904a 0x303449c46dd8862) (w 0x19c436e89730d5e 0x194c4b58261006a 0x256c498894d09a2 0x4f447d850d0a6a)) (q (w 0x25bc4978149126a 0x4f6004800711d6 0x4f4494834d1265 0x254c5ce85d8827b) (w 0x123c24b896f0bfa 0x1f4237813d006a 0x14f44ab8482806b 0x11be004813d12de))) (q (q (w 0x256c23780271269 0x14dc298848311f6 0x1c4b580350a7a 0x4f609e896f0012) (w 0x1bcc49a846f0069 0x2ec40424035827a 0x114e3148452827b 0x212237c6290dbd)) (q (w 0x18d404244838da2 0x143631d8084891f 0x21231ac6370109 0x18fc04246378c72) (w 0x8fe314823e8c73 0x8f231dc6290db5 0x18a4476423d8c52 0x194e39d80848c7f)))) (q (q (q (w 0x212357c7470109 0x8cc04246d18e82 0x1b3636680848467 0x21236bc6d70109) (w 0x1b4c04246d98db2 0x8de11b80848da7 0x212116c22d0109 0x33b404242318462)) (q (w 0x8e611c80848db7 0xa0a36fcd9b0109 0x2edc04242838c52 0x1d0674c80848e77) (w 0x2123a3cf310109 0x18a41594825a03a 0x23b649d80848567 0x3102497cc330109))) (q (q (w 0x18a467149318c52 0x24d63148c189267 0x305249cc6291705 0x3b94042493b8c52) (w 0x25165288084927f 0x2121a2c3450109 0x3d140424947a192 0x203e314880e929b)) (q (w 0x2124a8c98b0109 0x3fac042495398e2 0x47e314811e92ab 0x2124abcc570109) (w 0x18a46c6495b9a2a 0x16b62d6808492c7 0x9c22dfc5bf0109 0x18a415b42718c52))))))) (q (q (q (q (q (q (w 0xf2631483c8856f 0x244a4b3c6291ad5 0x259404246298c52 0x1bce379896a810b) (w 0x1bca489c75512dd 0x2f9c29888d7004e 0x1d403f807d0a6e 0x1c489853d11c6)) (q (w 0x22b2013c96f0012 0x14f44718027069a 0x24a400480071226 0x397c4b7402792de) (w 0x592379c115004e 0x235c1cd88e5089e 0xc4019813f0a6a 0x1f45f3837312de))) (q (q (w 0x9c475807500fe 0x11ba489c009000e 0x1c1438187390d26 0x22d44b7807f0e9e) (w 0x2160428009000e 0x40d4042851b0021 0x291447288a90ebe 0xdcc1c4839b072e)) (q (w 0x2400388eb04c2 0x9c03a80350996 0x76c20788c10aea 0x1c01388eb1226) (w 0x1fc03e8be70012 0xe24522401180ea 0x238c00888ac804f 0x4600480070de6)))) (q (q (q (w 0x224c00888bd12dd 0x592008c009000e 0x1c46e8035802e 0x46008896f0012) (w 0x2f7203ac34d11c5 0x25bc01880330a76 0x44456892900ea 0x1e0a480070012)) (q (w 0x1b7438887150a99 0x15cc32684310cfe 0x1c4c38c8cb88013 0xc665f87868023) (w 0x1492019c39b0835 0xe5417c40759626 0x5c59b88ae80fb 0x62c2f0407f91c2))) (q (q (w 0x3dec4d240858b76 0x62e11686368293 0x21a130c37b0cd5 0x1c1ea4087800e) (w 0xf560038c6085f3 0x21ea207c0071319 0x1c170451b800e 0x149600389f885c3)) (q (w 0x1ee22a6c0071431 0x1c51b466b800e 0x1bce0038a528dbb 0x10a239cc0071229) (w 0x1c23c4429800e 0x11de003847688f3 0x29aa212c0070849 0x1c54a47b9800e))))) (q (q (q (q (w 0x22be0038ccc90f7 0x8e246ec0071555 0x1c5574239800e 0x244e0038aba91c7) (w 0x2b0248ac0071edd 0x1c5644929800e 0x1ee003807a92cb 0x9924b5c007211d)) (q (w 0x1c8394265800e 0x25ce003905292df 0x24221a2c0070689 0x1c3834909800e) (w 0x1b9600386e48e0f 0x229245bc007116d 0x1c48148a5800e 0xc6600383189207))) (q (q (w 0x1ca2003c0071085 0x21a421c4dd0d5e 0x1054156819d014a 0x22844688e20814b) (w 0x25d629d86e6855b 0x289407885e31331 0x2f4457087530e7e 0x358c512497795a6)) (q (w 0x2f4457080f11317 0xf1c3638688931b 0x26344cc43c78eca 0x1a2627489770a76) (w 0x1ccc67f8fbb17d1 0x3fc19e49778896 0xa0413f86ec931b 0xa06379841884ff)))) (q (q (q (w 0x265e2df80510de5 0x25ba4d8c38f0e0d 0x26f643d841307b6 0x23aa4e5c4b704c1) (w 0x3a9457848eb971e 0x58c47580e8939f 0x21544e780e31c0a 0xe6c7f38af10736)) (q (w 0x28455b40e395e2 0x120c3d840a18456 0x74e0e9840e939f 0x6b420a49bd937a) (w 0x275e1068d3a93ab 0x5c4f0cb3715e5 0x38e57780e314b2 0x23aa4fbc34f14b1))) (q (q (w 0x65c79048eb979a 0x35742e28dbf044a 0x8244688b991eba 0x27fc16982c51222) (w 0xef45fd8f990752 0x23ac1b98389072e 0x1cb43ac895d1562 0x38c33f801714b2)) (q (w 0x362c28548eb8d7e 0x85421588a10686 0x1ba46ca88c50ac6 0x1a3410690bd0e1a) (w 0xe5c1d489ff0ebe 0x2ff430380e30712 0xdcc185844b0c86 0x1244fb873f172a)))))) (q (q (q (q (q (w 0x2ba42968115120e 0x56409e8a9b1426 0x32ba0acc4e90eaa 0x43c57643438e7e) (w 0x4f408a89e111d6 0x284c574815913ba 0x1ba62c0903482b3 0x22ca475c1151cb9)) (q (w 0x56447548b38732 0x23245f48a9a91d7 0x27fc3468787122e 0x38c2c08373072e) (w 0x13c52c88b31372 0x1b92483c159159a 0x2cec3f48aed17b6 0x2a6c21884f51136))) (q (q (w 0x2bcc3ac88eb120e 0x38c2c08607166e 0x277445989b901a2 0x564566804f14b2) (w 0xa5e14b83208dcb 0x22ce57481591499 0x3d62372c13d0dca 0xd3441d48eb8ebe)) (q (w 0x1604386483b8dca 0xe641cb89b913fe 0x38c475883b06e6 0x564566804f14b2) (w 0x566459813d0dca 0x1a1c16686bf1b61 0x264a372c7590c92 0x81a0fcc15903f2)))) (q (q (q (w 0x430459a8c09041e 0xefc21888d30d16 0x181c5618243102a 0x3d7c10d844b0c96) (w 0x257453b8ab109d2 0x2ff456d8a9b01c6 0x20ee0ac8993173e 0x287a459c30f169d)) (q (w 0x22cc566883b1ac6 0x20ee0fc81591326 0x19fc54d8fab17d1 0x293456680e315d2) (w 0x3844dc858106e6 0xc940728acd01c6 0x5644c981f9061e 0x4d461f800081c7))) (q (q (w 0x2cdc6b187551872 0x277419280e315da 0xc3c0ac89931076 0x13ca000c13d03f2) (w 0x23243eb89170796 0x10c4328861d119a 0x6000829681c7 0x3aa20acc0ff19a9)) (q (w 0x2d3a0fcc6470896 0xe241914297861a 0xe2438343cb861a 0x104c0f285249077) (w 0xc142d848eb9252 0x10fc22b84bc920f 0xe645b444578902 0x257618783249253))))) (q (q (q (q (w 0x3c5a4c9c22d0b59 0x8f419f49b9845a 0xe1c2c0803093bb 0x8f2018cb59166a) (w 0x3e821edcc8d07b6 0x66c61449e18d56 0xe5c20949f7833a 0x457749f985d2)) (q (w 0x13cc38a87e88003 0xa9427844f38862 0xf446ab862b10fe 0x1fa21e8c6070c8e) (w 0x13c644d870f1676 0x25bc117812d1031 0xbac16e8086825b 0xbae17888ea85bb))) (q (q (w 0x18aa3f4c4ab0e09 0x181c321849d0942 0xe3c17b870691d7 0x78e0f1800093ff) (w 0x229bc5370001 0x14f400045318a62 0x164e2c980008a7b 0x229cc5390001)) (q (w 0x166c00045e98bd2 0x7860f080008b37 0x20eec1dd0001 0x165c00045958b2a) (w 0x16462c880008b2f 0x2261c4c30001 0x171c00045c98b92 0x17362e680008b8f)))) (q (q (q (w 0x22e5c5cb0001 0x17b400045eb8bd6 0x17ce2f980008bdb 0x2264c4c90001) (w 0x17ec00044c5898a 0x17d62fa80008bf7 0x22fcc5f90001 0x14cc00045ef8bde)) (q (w 0x14ae29580008a67 0x22f8c5f10001 0x17dc00041e983d2 0x16162c280008bef) (w 0x22c3c5870001 0x75c00045898b12 0x7560ea800083af 0x20e8c1d10001))) (q (q (w 0x79c00041eb83d6 0x1816302800083cf 0x22fec5fd0001 0x180400045ff8bfe) (w 0x630180008c03 0x175a2d3c5db0b4d 0x176c2e945d78bb6 0x17562ed85d48ba7)) (q (w 0x1502265c5db0995 0x176c2a245418bb6 0x16962ed85a48a8b 0x7ba2d4c5db0b51) (w 0x176c2a341ef8bb6 0x14fe2ed853e8a8f 0x20322edc72d161d 0x1cc42e246038e62)))))))) (q (q (q (q (q (q (q (w 0x20360cf89f68b8b 0x1b92201c72f0805 0x82410b46e58e5a 0x6463b28190842f) (w 0xd1a0c4c1890399 0x1d7c40541cd8eca 0x49633f8124868f 0xb621e3c733078d)) (q (w 0x1ccc0fa42d98e66 0x202e1bd89ca83eb 0x1ec24e5c5930f29 0x172468f49f78b92) (w 0x17b44ea85d89407 0x6844ea4a0f8b0e 0x48650787950242 0x1bdc42e871f0f61))) (q (q (w 0x27562c985fd0d3e 0x1d52507ca131569 0x14ec7fd4a198a7a 0x288e2cb8796943f) (w 0x1cf451bc5310ea1 0x17fc05385fc9483 0x292629b87549487 0x2afa528c52d0e75)) (q (w 0x23ac5074a538e9e 0x194c39e8aad1d82 0x2a4c529872b1b3e 0x1b424f84a1093a) (w 0x1194231807100de 0x1eda036cabf08ce 0xbdc17183d512c6 0xe6c62e8413082a)))) (q (q (q (w 0xc465d84f480df 0x147a018c581166a 0x1c63a185c90a66 0xf564be804f13dd) (w 0x18c2231c55b0d75 0x21ea232c717066e 0x1dbc7184467937a 0x1094312449d8eda)) (q (w 0x1db4006800f093f 0x26b2250cc6d0ede 0x7ac379451f8102 0x181626186048ab7) (w 0x330a35dc06d167d 0x1b43e948eb80da 0x21fe036887e8fa7 0x1faa3ecc06d0fb1))) (q (q (w 0x1b41b647eb80da 0x1f3e03687ce86db 0x52442c06d1109 0x1b45b0401580da) (w 0x26f60368bc6935b 0x374a1e1c06d0785 0x1b40774a0f80da 0x294e0368ece81df)) (q (w 0x3e3a52cc06d1acd 0x1b42264a5d80da 0x108e0368422889b 0x2cb2243c06d090d) (w 0x1b41da4a6580da 0x81e0368206876b 0x9823dec06d0f79 0x1b4172426180da))))) (q (q (q (q (w 0x626036818885cb 0x202a26bc06d09ad 0x1b41e8480b80da 0xf4629e875080db) (w 0x29a638e8597180e 0x3dd2535c6b7091d 0x367c1e84a6d8a6e 0x29c6435887e94df)) (q (w 0x1ca24e7c6d1139d 0x34da53ac30b0d56 0x2d5c5264a778732 0x38b42764a7f9b3e) (w 0x51c064816e9503 0x2a368028e309513 0x2a3e1cc81e310f5 0x1c32548c55f0ba9))) (q (q (w 0x1dc0ac4a938ebe 0x2a5629c8a4c82b3 0x240c20981eb05f1 0x237438149038716) (w 0x1d0c2e487b49537 0xad615a8086953f 0x263c1a6810f13b1 0x286c37083ad0266)) (q (w 0x4cc0874aa99ac6 0x104c1c48a39078a 0x2cdc56c86e105ee 0x103a555cd631436) (w 0xe2445b8413100e 0x257a403c71d0e42 0x201c51c83c50266 0x1b845548aab13b2)))) (q (q (q (w 0x358c50d8b3715b2 0x1324000495f8e9e 0x75c0f580869553 0x2ab6098841a9557) (w 0x2954557c01715b1 0x2b52558c95f166e 0x2abe5578ab3966e 0x2abc52a83971fcd)) (q (w 0x29541cb8bcd11f6 0x67c15a48fb955e 0xa5614a809b0526 0x106a15ac3a51765) (w 0x2f843c94ab5852a 0x11442474ab98ce2 0x10540eb89649577 0x52c5324abd8826))) (q (q (w 0x12342664abf828e 0x1bcc0f580069583 0x2b264b28418958f 0x218e25988630811) (w 0x2b36557885914a9 0x2afc2b7879b0aa1 0x64477e8a5304c2 0x1c540468dd1003a)) (q (w 0x121430e8e730e2e 0x304c2538e2b18ea 0xb343278e4f1cda 0xdf43ac8683041a) (w 0x115a00ecb99109e 0xb4c22a84811856 0x185417e8e670422 0x3c940f68c9d1b7e)))))) (q (q (q (q (q (w 0x4f430386410d7e 0x24644688b991192 0xdf43088911122e 0x2b643ac8acd1472) (w 0x27ec56986831566 0x7b656a8acf11f6 0x2b5c1cd88bd15a9 0x2ac45578a5503da)) (q (w 0x17fc246800083db 0x115e1be8b2285fb 0x2240c30b185d 0x288a253c1d70b96) (w 0x2d3404348bd8736 0x7b456a48fb91ba 0x128419741ed949a 0x288e2e389ce865f))) (q (q (w 0x21ec7b3880d081d 0x3534665480d8712 0x163c6d54a398732 0x7860f0808694a7) (w 0x21a52ac5930f21 0x3ec06b81d9020a 0x41629c8ea281af 0x185406a80cd0845)) (q (w 0x654152848683b3 0x2cd46048e52832b 0x13ac1048a64890f 0x13d426984d501aa) (w 0x13ae59a8c0909da 0x30d2557c165161d 0x1a343c44ab18462 0x1bcc68189129567)))) (q (q (q (w 0x37c7f14acd8e96 0x1c9c188807495a3 0x83c21b8a6480eb 0x31d43c0870f0c2a) (w 0x1b0c107445988b2 0x37aa361c0d5087a 0x112c5d447278622 0x237c4d24adb89a2)) (q (w 0x75c4b2841291bf 0x54a563c007158e 0x7a420c4adf979a 0x25604a85de95d3) (w 0x8621ffc69507fd 0x2542f042198d2a 0xb8e171896e812b 0x1572516ce751459))) (q (q (w 0x144a2aeca2d0712 0x22da516c4d901e6 0x2bae4d489a70aba 0xe6c5f988551181) (w 0x39c4858b689183 0x150e2a185fe9217 0x2bb616782c30fa5 0x19ac2a682bd06e9)) (q (w 0x10a22a6c7b10f6a 0x7540434aef89c2 0x198c31a4af183ce 0x4b4028828095e7) (w 0x265c1264af5849a 0x107a1a2c233068a 0x154c2e9441f8b02 0x34844918b66932f))))) (q (q (q (q (w 0x2adc1ef8c6295ff 0x2f0c5514ab78616 0x2ade1a28ab7161e 0x2ada096c2e30259) (w 0x21f41404ab79ac6 0x2c1c47080fb05ee 0x21a07dcab7025a 0x21f607f833b18c6)) (q (w 0x3c0c11580e501f5 0x2594205898c81f7 0x2ade096800715ea 0x21f655b822f10f9) (w 0x3cb207dc0fb156d 0x2ffc125873f0a7e 0xc2c63184190682 0x14fe43e8ab7025a))) (q (q (w 0x14fc379840b1699 0x143c096800701f6 0x1441258280800f 0x2bda07dcab7025a) (w 0xa065508ad3077e 0x2be40f683bf1545 0x14fe0638215149a 0x14fa57ac4b704c1)) (q (w 0xd14003853d0a72 0x3ec09c813f156e 0x2a8a003c12d10fa 0x14d484d434596ba) (w 0x4fc09c8ab70456 0x3ee43e812d01f6 0x1c07d8d6315c5 0x3ee40789c4800f)))) (q (q (q (w 0x4b657e8bc315ed 0x14fe30386431ad1 0x21f6217868f0dc5 0x270a4c6c3dd1319) (w 0x2ade4db89c5089e 0x295a501c5331405 0x295e5738007002e 0x282580c1b711ad)) (q (w 0x295c58080a1862a 0x1d7c18d861494af 0xc6e32086070cfe 0x2aa06dc0db17c9) (w 0x1f440af40ab8992 0x3f540d2855f1522 0x40c27280d7018a 0x295a06bd0c30a66))) (q (q (w 0x371452b47d1888e 0x2a443b1849a9523 0x1e7c214476394ae 0x40c6088763190e) (w 0x23823b1ca570e96 0x1d2c3b185351822 0x35a3b1ca570206 0xc5c646822f01b2)) (q (w 0x35e52b87d10ec6 0x35c229823318cd 0x35e52b81030e96 0xd661ac871306bd) (w 0xd7e38b870f06b9 0x1c4e0a581451379 0x1d8e3e280d50d75 0x191414e820d1915))))))) (q (q (q (q (q (q (w 0x2b9c1df894c8f3f 0xc9429a80c72022 0x3fc4d98aa702b2 0x1cfc7ab821500ee) (w 0x2c3c53f8afd0616 0x2b620acc481002e 0x1cfc4d9815912ea 0x3fc2408017161e)) (q (w 0x2e6a0acc30b00ee 0x114431c47d19e12 0x171c2c3860092eb 0x295e35b8e709367) (w 0x2c3a53fc1b711c1 0x1c53080170142 0x24fc050c9e514fe 0x1b840a8493f93ca))) (q (q (w 0x5c587830b13ca 0x1d147ab82dd14c2 0x27941858017161e 0x7045df415194c2) (w 0x2c1a548c22b05bb 0x2a447ab815111ba 0x2c3c56a87450616 0x27945308017009e)) (q (w 0x2c320a8c0a11336 0x2c3c6ed8373063e 0xc2c7ab87450642 0x1d7c7e34ad9927e) (w 0x2efc1b98a45145e 0x2c34343832110b2 0x8ac5488ddb15aa 0xc2c6928ae315b2)))) (q (q (q (w 0x281c15f80a11336 0x191c4b283dd05d2 0x27940a882f7160e 0xc920a8caa3127e) (w 0x13c56a822b0382 0x2844cd8a610616 0x5444f2824f13ca 0x6fc4028cda9523)) (q (w 0x19b63368728900b 0x2b664f28151049d 0x18a2580c68d1f8d 0x2c0e38187050cc6) (w 0x1062582cfed0c21 0x36245df4b139556 0x2a441858c470142 0x2a444f283df08ea))) (q (q (w 0x1d7c0ab447580ee 0xe645228ad51382 0x104448782dd06e6 0x25cc0ce81a315c6) (w 0x8ac050899b010e 0x8bc589830b188e 0x1bc586815115b2 0x2a4449f89e507be)) (q (w 0xdfc05e406f88ea 0xe24190415186e6 0x2c320abc30b1522 0x3e144e041a39bb6) (w 0x13445ca83730732 0x2c343ac82dd15aa 0x63a23acb0f1bb6 0xed4203418f8d1a))))) (q (q (q (q (w 0x10b40e687cf137a 0x398403287190e2a 0x1f6c7208aa31f0a 0x247448c884f1732) (w 0x3442c08e251222 0xe5c1cc8a071382 0x2b542ed896d150e 0x224587875905ba)) (q (w 0xc2c23a8ae3159a 0xc846ed8b0d02a2 0x2844cd8157148a 0x1bc185822b127e) (w 0x19654889e515b2 0x97c40f8857102d 0x9c208406f8d8a 0xca20a8c3ad078a))) (q (q (w 0x2bd20abcbcd0382 0x17402d822b860a 0x20dc464801c880f 0xd4c488891d122e) (w 0x2cdc505401d86fa 0x4f45034475802e 0x207e23a8a068bb7 0x27ea487ca19140d)) (q (w 0xdfc4ae844f01ca 0x282c4f689a31152 0x27f459b88590a4e 0x27ba454c1b7173e) (w 0x243c454847588ea 0x1c6a454ca09140e 0xc143b288890c0e 0x2ccc4f68b151402)))) (q (q (q (w 0x27fc22589fb09a2 0x27d429d89fd219e 0x1d545cf8da513de 0x2cdc50580170e5a) (w 0x176c503890f1152 0x21762c9885c8e37 0x22264be85e3140d 0x2252454c755140d)) (q (w 0x13b43ac85b70dbe 0x293436d81f11416 0x13442b98a070ca6 0x1b7e44489fb13fa) (w 0x28040f88f0f1585 0x29920f8c4d113ea 0x183c30684ad0086 0x18c4079845b08ba))) (q (q (w 0x2344156887719e6 0x13b444a889b1142 0x112c10d873709a2 0x3cc475493f8c96) (w 0x23441568cf30c62 0x187a475c7371142 0x282c3ac89739a1e 0x10b44758911166e)) (q (w 0x7c449f842b0866 0x1b7c10d844b0c96 0x1c6c4e389f1126e 0x14f42b99049140a) (w 0x27f4504888913f6 0x25f445489f50a6a 0x1b7e5038da5140e 0x1d3c5cf90cf1b3d)))))) (q (q (q (q (q (w 0x1b7c370897d027a 0x25f45038a19140e 0x22a6487897c8dbf 0x2742475cd63140d) (w 0x158c2ba89a30742 0x271c0f8813c921f 0x243c5cf89fd13d6 0x2ccc86741f193f6)) (q (w 0x27bc5cf81f1027a 0x22244be871b002e 0x23ac4548a070dbe 0x6b44cb41f18d02) (w 0x1d6c35c8e708d03 0x5c53689fa8dbf 0x45450389ef07aa 0x14dc5ed43d583e2))) (q (q (w 0x7c41a68da48e37 0x14dc5264889940e 0x78c70390309153 0x228c59a80911346) (w 0x1d5429b89fb03e2 0x3692475ca0707aa 0x14dc4fd81f11e26 0x23ac09e8a070eaa)) (q (w 0x281c44489c713ea 0x29044fe4889940a 0xca2444ca071112 0x381c6f148eb9c0e) (w 0x4f474480c701a2 0x27ec4fa83d503e2 0x281c29889fd0a6e 0x3c44bb813c921f)))) (q (q (q (w 0x280433f890f13d6 0x27ec4fa888903e2 0x281c29889fd0a6e 0x281c3aa8a071426) (w 0xb5634c82d49113 0xf5234cc74d140d 0x1d364448a091656 0xb54487c58718b5)) (q (w 0x282434c871d0e9a 0x316a16ac3d51112 0x222450483d50b26 0x27ec4bb89f48b27) (w 0x19c416a8a010b26 0x1cf44fe80f10e9a 0x2f6c4f586990e3a 0x280216aca0703e2))) (q (q (w 0x7c407889771426 0x27ec4fa853113fa 0x19c450382d50a6e 0x34ca16aca071b4a) (w 0xb543b6876f117a 0x2cac4448a0907aa 0x222450483d505aa 0xa3c50342d58bb6)) (q (w 0x2cec55c8be887ab 0x164e1cd8fef1136 0xf561ea881f13dd 0x5943a7873d219d) (w 0x281c37082d5027a 0x1d3c08e8d9e8bb7 0x282416a81f1140e 0x2f44503469987aa))))) (q (q (q (q (w 0xf7c8128a0a8e9b 0x1e1240fc2d5075a 0x3ac10a82ad1222 0x1d7c40f8b931d02) (w 0x27b42bd81bf06fe 0x27ac39f880d1c96 0x2824225864b069a 0xb540f889fd07aa)) (q (w 0x2814503813d1272 0x11d44fa874d0bb6 0x271a16ac9fb140e 0x45450382d5021e) (w 0x7c62ed8a0503e2 0x281a16ac69913f9 0x7c60f882d51aaa 0xc940728caf12d5))) (q (q (w 0xb5626e871f0616 0x18ac31882a50449 0xf562958eac854b 0xc0e4a88303067d) (w 0x104a23ac1d7081d 0x11d420940a5814a 0xe6c6f14475882a 0x1a6625087948bb7)) (q (w 0x81a3a6c1e30835 0x207e38a84d5195a 0x1f4a444c539115d 0x14ac2834827904e) (w 0x1c5426b493789ba 0x157c0d385d289af 0x138426e8112834f 0x157e072888889c3)))) (q (q (q (w 0x180a444c57b194d 0xf143b2835d1b66 0xb8c18c4939860a 0xc6625c86f485c7) (w 0x3c724b5c065144d 0xb4c625497d8eda 0x8dc35589749347 0x271e188847892eb)) (q (w 0x782054c0a90995 0x15b427641d183a2 0x12dc55f41e189a6 0x15b61bd87651e72) (w 0x20aa4e8c73b1619 0xa9615290810fbe 0x1792151c2a70545 0x16cc61842a78a96))) (q (q (w 0xa9e15385e68a97 0x41626e80e50209 0x2dda2f2c723153d 0x220c15247df8a56) (w 0x29c422042a590ee 0x14dc3a8441d883a 0x10c421b844c8883 0xe7c0f8444d8c0e)) (q (w 0xe7e33886830f26 0x34445b181ef0b0d 0x241459b8033033e 0x230417485a10246) (w 0xfec6f28cd318b6 0x125c3c585a50602 0x21541fd8de502a6 0x25da2d0c6e113e6))))))))) (q (q (q (q (q (q (q (q (w 0x26bc4db89a501e2 0x19c42d08a41158e 0x4f41fd8de51376 0x1e4a2d0c8c112f2) (w 0x54c0f685a1191e 0x27041fd88551bca 0x26d400489ae82a7 0x2f444db45a19376)) (q (w 0x1cfc181478b8d5a 0xeb41e289a50616 0x24445cc88d10f16 0x1d7c56f83731946) (w 0x20ae59b89c48f17 0x26ec4e085a10f16 0x16861ab81531386 0x2b7c6cf837317e1))) (q (q (w 0x1e2e4d7813d0882 0x15ac19b81fb00d9 0x41d417988d1095e 0x134446286e312ee) (w 0x26d440a843117d2 0x190449a844b0f16 0x4f44d789b70c0e 0x19fc3af85a11482)) (q (w 0x26ec4e081531386 0x1b61ab82411356 0x10520a9c8270449 0x2fa0fdc39b03d2) (w 0xff205fc3d90246 0x48e3ac8573041a 0x2d64065856708b1 0x8962b98b351812)))) (q (q (q (w 0x22121abc66b067d 0x13c483a44598fce 0x13c6268843109da 0x339a2b3c5cd12c9) (w 0x19ac3da456b8b3a 0x19ae17881f08b43 0x1eca077c43501dd 0x3a523c5c77707b2)) (q (w 0x1802413c75f060a 0x3a8432d48c18956 0x1ccc22588a111a2 0x3024069881e926b) (w 0x38f42308873166a 0x34e02486510862 0x2c52230c5730f01 0x349a40fc44b0486))) (q (q (w 0xf1440b41ff83fe 0x16e40c949eb860a 0x2c4c2b387b48327 0x198630686608acf) (w 0x28a24f6c3871139 0x279a4f7c99d069a 0xd344f149f1869a 0x139e273898293eb)) (q (w 0x1e224fdc017155d 0x27f63438811174a 0x132a4ffc73d0a81 0x1c0c8208a01964e) (w 0xc7a503c6b7140b 0x15cc552431f859a 0x195c51a4a09952e 0x282e5098afa8caf))))) (q (q (q (q (w 0x196c45388830cae 0x195e17b8aa50b6e 0x29c64c8804f1595 0x2652548cb5f03e1) (w 0xe6c7be4ab9809e 0x3c0068426959b 0x1abc2288636884f 0x2a123a0c7410d9a)) (q (w 0x2bd62c38ad98b2e 0x2c3e3ac868d0f0d 0x1d640df85b71ded 0xf141be8748962b) (w 0x2c8e50b88e09643 0x1d4a592cbeb15f1 0x5c2b84b2da092 0x257c5694b2f9616))) (q (q (w 0x29142ae9038967b 0x14065e68500967f 0xe2c20b4b418736 0x1abc57942f185e2) (w 0x2bce44a84ee8717 0x1baa5a1c59d17b1 0x9f214dc6f50536 0x1a8c0f84b45870e)) (q (w 0x2d261d281f08d47 0x7c25a9cd2f03e1 0x165c37f4b5b99b2 0x367c4cd4b5d8b0e) (w 0x1dac3cc86f70f62 0x1a9434a86ff0b8e 0x2fa449a88c496bf 0x26444c78643126b)))) (q (q (q (w 0x367c52085371312 0x1e645af85fd1336 0x171c4e786070ce2 0x2f6435286950dfe) (w 0x2d7e3b58df5132a 0x31642fa8bb91335 0x24f25afcb5f16ba 0x260c2cb8b5d180e)) (q (w 0x24f65af899f002e 0xeee62d839b0775 0x267c00b8983127a 0x25f45ae493d96be) (w 0x2fa409e46998d32 0x13b41cf889b1676 0x24f44cc856314d2 0x10c4298899109a2))) (q (q (w 0x1d5429b898f1312 0xe6c34c49f393e6 0x24d234cc9f3132a 0x264409e89358c0e) (w 0x265432686831482 0x5c6cf8c91133e 0x24f44cc86991306 0x24f64c484e9149a)) (q (w 0x5c49e8a6d131d 0x2d7249ec6991306 0xad41d289870d3a 0x1a644c18017133e) (w 0xc6215ac93d03e2 0x5c4c1431985a6 0xad615a899a874b 0x1a6603c808103dd)))))) (q (q (q (q (q (w 0x3b1a34ec68314f9 0x3f24288493d859a 0x267e3a7899a9307 0xe6c1dd83ff0f25) (w 0x316c66985a48777 0x27ce38e899e87ff 0x98a534c96f0831 0x334c3c98d0d0f86)) (q (w 0x98e1ca830d00fa 0x7c253ec39b0fe5 0x2d860f48b5d9cb6 0x5025b1c39703e1) (w 0xd825b3c13f0176 0x1d847044b69957e 0x2dae21285088ec3 0x26c2148c29103e1))) (q (q (w 0x9ac0f842e385c6 0x8a4137820284d7 0x235646a8f5c84df 0x11ca4d8ce8503e1) (w 0x2b042ff44738732 0x2dc629e80011583 0x2c2442a8d3d1d49 0x24943568a4896e7)) (q (w 0xf145e88ae11082 0x2ddc65a8f5296ef 0x1a241e2813316e6 0x1452344c165167a) (w 0x32426c80b91156 0x262a05cc309028e 0x2a82064cf590d12 0x31f455046898b26)))) (q (q (q (w 0x3443448a4115c2 0x32423989bf027a 0x2a847898a2496e7 0x4f45208ac715c2) (w 0x2284344839b0192 0x26fc09e8b73112a 0x2ad2344c0c908e6 0x7c45f689f9072e)) (q (w 0x2cec5f4867119fa 0xfec5508fef1136 0x32423989bf027a 0x2ad63448b090c26) (w 0x18ac44c819508b5 0x234443b868b0a2a 0x225444d8cc51142 0x24c22584310c86))) (q (q (w 0x2a842688d050502 0x2ad45208ae11816 0x181c3448b090b02 0x34427489690c26) (w 0x32423989bf027a 0x6545098af6832b 0x145423285b0832b 0x216445088d1148a)) (q (w 0x10c432184ed112a 0x2bdc268844b0c0e 0x30b45508a1315c2 0x1c512813d173e) (w 0x11cc4df85811332 0x2c22064c0c9032a 0x6544cc80c91682 0x32459b8b2e8193))))) (q (q (q (q (w 0x65614981f08193 0x2140c0c9160d 0xaf431d4293899a 0x179c0e187ce88cb) (w 0x19743648ba311e2 0x27ac0e681910b8a 0x213c5cc8dd7117e 0x15d418289111236)) (q (w 0x16c671987868387 0x159a315ca1703e1 0x7c232ec6d10e8e 0x2c7c0f846899b72) (w 0x1d1e3a189f68d93 0x2c1a1cbc3970a01 0xa044fa48999432 0x226644c899913eb))) (q (q (w 0x3e8461d83890149 0x22644c549f787a6 0x2cdc5834899960e 0x7c40918aa09317) (w 0x278c4fa8999072e 0x26fa1cbcaf70502 0x48c1bf81f11c8a 0x278c5418969141e)) (q (w 0x291455087590502 0x2bdc1cb8a2510b2 0x31c716903c872f 0x15cc3f78917007a) (w 0xc2c58f81f106fa 0xe5c42c8a45177e 0x3ac8438998872f 0x86c2298339069a)))) (q (q (q (w 0x278c54189690386 0xf1418287310502 0x2e6430185af107a 0x113c57041c39222) (w 0x70e1bf8cdd0386 0xe24280834d1331 0x11cc4df81c3148a 0x2c2c5978397144a)) (q (w 0x278c58488991316 0x70e5838ad30502 0x7c21cbc3a303e1 0xbb40f842ef85de) (w 0xe461c881f085db 0x7c21d1c6a703e1 0x9dc1d544738d2e 0x9ce13b82728757))) (q (q (w 0x7c217fc27705fd 0x9b40f842e985d2 0x140613b86b084db 0x1a2301c2770d69) (w 0xb7c0f8406984ee 0x1a5e5f781f085bf 0x7c2353cc2503e1 0xb840f846b197c6)) (q (w 0x1ad667a81f085c3 0x7c250bcc8103e1 0x20240f847b98f72 0x1a6e34d81f09013) (w 0x7c241ac83503e1 0x9dc16d4ab5a106 0x241648281f085b7 0x7c24fcc9f903e1))))))) (q (q (q (q (q (q (w 0x238c0f842eb85d6 0x147e13b851e91c7 0x7c214ac29503e1 0x9dc18049039206) (w 0xc0659181f084ef 0xd9a0f8c2f103e1 0x266414089e31ac6 0x2c1c3cc8b2f1682)) (q (w 0x262c58542f19612 0x1412178c2f106cf 0x1882249c493092e 0x2f04364469b8d36) (w 0x24163b689049317 0x81a55ccab914b5 0x430459a8c090086 0x234c0ff82430d16))) (q (q (w 0x2b0c2258815077e 0xefe32884310436 0x208c3c384cf1de1 0x2b0e182875f06fe) (w 0x33fc51a833712fd 0x228446881f505e6 0x10c430384ed112a 0x2b0a19bc44b09a2)) (q (w 0x3024303867f1dc6 0xd2c4ce4ac396b2 0x1df63be897895a7 0x1fa570c00d00fd) (w 0x1ac2585c30f0622 0x10f42264b1f8e4a 0x28540048a28889b 0x1f0454e4b23977e)))) (q (q (q (w 0x2cbe55c8ace8f83 0x1a6a2ccc5991a09 0xd42b8469b9a96 0x13ba4c5c98b16e7) (w 0x21325bbc4d5019a 0x3c5704005800a 0x278e14089e2909b 0x136a570cb030831)) (q (w 0xc5c4ee40b18162 0x17745bf49dd8016 0x134432d853d08b6 0x2284218844b1ffa) (w 0x14fc4668879118a 0x2652581c20d0bbb 0x13c54b41b5836a 0x192c7644b839312))) (q (q (w 0x26740278ad6971b 0x3d3c5a1884c972f 0x2e7c5724b438f32 0xb40ff894a9737) (w 0xeaa014c02f0052 0x257a017c32501c2 0x287c50d41ff96ae 0x288450a8a1d103e)) (q (w 0x1cac6cf873f0e7a 0x22da395c74f0e3e 0xe2441d88070dba 0x1c1a41dc3a90e9e) (w 0x1c1a50fc41503a6 0x1cac1c48467205e 0x2e744fd8570973b 0xe6c4f349fb966e))))) (q (q (q (q (w 0x2e7c4f483731dd6 0x2cdc00384671e06 0x229c18382a4973b 0x196c0498983003e) (w 0x13442db844b0bba 0x14d459e8a1d0862 0x181c32187550a76 0x24cc5108a150eca)) (q (w 0x29145b98b9d1456 0x2cdc370872b13f6 0x335200fc13d022a 0x2862152c0770352) (w 0x1545b3401f803e 0x14ee1a4857080ab 0x27a22eecd9f16ad 0x2cdc2b880170a76))) (q (q (w 0xb2c130453b803e 0x35410b837b078a 0x294c83689b7148a 0x31ec6d38719018e) (w 0x158c338869516fe 0xe6c62d879319a6 0x20dc462884f14e6 0x14fc46687d7119e)) (q (w 0x31c6414217841a 0x1c944018bf5136e 0x233457387d7042e 0x4f459b853f1606) (w 0x85e4c5820d173e 0xc142ba82f315e5 0x2fd452289af018e 0x1c943ab87711006)))) (q (q (q (w 0x352483683a884c3 0x28b42778a65018e 0x10f421b88a10fae 0x152446288cd0d8a) (w 0xa1c30b8b471d6a 0x334c2b186710d2a 0x13441308c5b0f26 0x2a9c5338a990b6e)) (q (w 0xa410d820d042e 0x181c5cf8735166e 0x262c3708b3d027a 0x350404940298736) (w 0x276c4f489d30b6e 0x2e7c59b839b0052 0x4f449d86e1167a 0xa629d8a19003e))) (q (q (w 0x1efc52c8433127d 0x3d407987eb0f9e 0x183436389431ea6 0x11c31886330c1e) (w 0x196c45388771106 0x86c2db844b0de2 0x29ec4ef8add0c96 0xa457e8a9d12c2)) (q (w 0x286459b86e1167a 0x14ec09e8735173e 0xbe2014c5e3003e 0xe2450f870705f6) (w 0x3eca079c53b0127 0x7fc21886510ae6 0x2cdc6cf8aa713d2 0x4cc7d78a9883ff)))))) (q (q (q (q (q (w 0x1a340ff83c51642 0x2b720ffc6e10ebe 0x262a10bc44f173e 0x4cc10b826186fa) (w 0x85e57e8afb078a 0x262c5cf81ff0279 0x207c09e41ff84c2 0x279c58883c50266)) (q (w 0x7fc8388aa51736 0xa40798a45042e 0x2cdc3708a190a76 0x281200fc01f0656) (w 0x1d5429e82f7057a 0x204c5024029803e 0xbdc0148419026e 0xa600f87550a7a))) (q (q (w 0x132c23886292081 0xbdc12a8ae100a2 0x4f429e8a6912de 0x15c43aa82f70052) (w 0x2cdc00f8aaf002e 0x25bc09b8812803f 0xbdc5008ae10e06 0x16dc5c087a68053)) (q (w 0x2e6c552821b078a 0x3ce3b289e71452 0x28744888b990b89 0x2914079844f19b6) (w 0x104c1b98ab7100e 0x1c0c0ed86b70c52 0x2ccc3708b3d15c2 0x1a4c6cf8b9f1262)))) (q (q (q (w 0xa0c01485e30c42 0x358c3aa853d0e9e 0x3ce59b801f027a 0x15843e6844f1b4d) (w 0x22941b283730b4e 0x29a42eb83f9116e 0x132c03c807703ca 0x2e7c3708b3d01e6)) (q (w 0x1d5429e8b331ac6 0x1a4c6cf871d0e3e 0x2cdc09e82830c42 0x3ce00f874f0bc6) (w 0x2543ce83870311 0x16dc22788970bc2 0x20ea04ac5730eb2 0x169c4db83871272))) (q (q (w 0x25450e8da70f4a 0x22845cc88bf0056 0x1e04488891b109e 0x2cf408a87590ae6) (w 0x2e7c4988b330dc2 0x2a446cf871d0e3e 0x178c31086930ce2 0x1d5429e874f0506)) (q (w 0x2cdc00f813d1ac6 0x2964216893e8057 0x1b1c36287cf137a 0x21dc44180470c66) (w 0x112c2a4865b114e 0x37ec325821b0b6e 0x2e6c55289711516 0x61401589e71452))))) (q (q (q (q (w 0x1a4c01480f3081e 0x14f46cf82830c42 0x1d543a78b331262 0x2cf45cf813d1ac6) (w 0x7c59b86e10bc6 0xd3463f401f96e6 0x2f843c987950d2a 0x27bc1cd859312be)) (q (w 0xd42b8813d003e 0x117402380ee8053 0x28d45be88d910f2 0x9c46c581f3042a) (w 0x1cfc32880490482 0x2efc015c44b0616 0x2b942db844b078e 0x29140148ddb1516))) (q (q (w 0x19440b2801f10b2 0x355401a8571027a 0xd346b188de8053 0xa601480350ae2) (w 0x2852023c34d11bd 0xa60148d63069a 0x3be396881f149d 0x3ce4c789f30775)) (q (w 0x267409e898901de 0xd42b8801f0052 0x7c079402982ca 0x3bc274854081df) (w 0x26743aa874f0e7a 0x3be01a8571003e 0x7c3aa89ff0e9d 0x281c7db40f389d2)))) (q (q (q (w 0x16dc5148aa50c86 0x279c57282f71ac6 0x2f44077802902ca 0x3cc4af813d0c0e) (w 0x47a077c0350ae2 0x15ac5008ae10d32 0x2cdc17b8c8f0006 0xd42b8813d003e)) (q (w 0x316c10c87928007 0x1db4700411f8736 0x1674701411f823e 0x15c44af8003023e) (w 0xa407980ef006a 0x37d434f84c08053 0x6d2077c9df093a 0xf943a7873f0c3e))) (q (q (w 0x1b8400f858b09fa 0xe014800301de 0x316a077c78d0ae1 0xc07783e50ede) (w 0xa437080350ae2 0xe0148a0b0eaa 0x28a4572865713e1 0x7c4ce8d631aaa)) (q (w 0xc59e8165027a 0xe37080350ae2 0x26541a68d631441 0xc59980ef803e) (w 0x43c4ef40f38052 0xc59980f3023f 0x47a001c01f0052 0x284c0778029803e)))))))) (q (q (q (q (q (q (q (w 0x78c1cc903081df 0x47e4e189e701e7 0x4ce268839b186d 0x4cc4db83a10e99) (w 0x14c407782f70e9e 0xd42b88537167a 0x380a099c0030dc2 0x47c09989a10b36)) (q (w 0x4f401a85710006 0x376c54789c2823f 0x7c02382b48267 0xd42b880030266) (w 0x7c08f813313de 0x11e01a85710006 0x22544508f130279 0x2b9451480d118fa))) (q (q (w 0xa3c2b8411f933a 0x11c6b1811f006a 0x7c29b8531167a 0xc37080350ae2) (w 0x274a023c75501de 0x316a077c989069a 0x323c01981338bee 0xd42b880ef05ee)) (q (w 0x358c50a801f154a 0xe3aa80470006 0x262c023c3871601 0xe1c0e440ef8006) (w 0x3bc54e8a910c42 0x2cf426880d10b02 0xd42b887550a6e 0x1d6400f89890dc2)))) (q (q (q (w 0x2a6459b8003154e 0x29dc5c340ef935e 0xd42b880ef0732 0xe1c58a40ef9482) (w 0x262c49489af026f 0x1d5439085411532 0x2a9c077874f1aaa 0x15c400f8b371312)) (q (w 0x1ba2077c003006a 0x7ac45b4185870e 0x11d41d4818985f2 0xd42b8837304c2) (w 0xd3450e41c98006 0x6d431086711f8e 0x358c0b28759003e 0x284c01441e58006))) (q (q (w 0x1d5429881c903ca 0x26ec07989de8053 0x79601a85711426 0x7c0f2882f0ef9) (w 0x15c43a787211ac6 0x26da014c029006a 0xd3478989db01e6 0x61446288df1142)) (q (w 0x358c09e864317d2 0x14c4014898b0d1a 0x3bc01a85710eaa 0xa600181650eb2) (w 0x15c40148a4912bd 0x1c846284029806a 0x7c3aa85410e9e 0x355400f81b50052))))) (q (q (q (q (w 0x100c35b8f6c81e7 0x112c07882f7140a 0x6d64db89a51342 0xe1c5098b1515b9) (w 0x1c844c58929036a 0x1d546aa85410e9e 0xd42b8801f01e6 0xc01480ef0eb2)) (q (w 0x3ce09e8d6302ca 0x15cc4c5868d184d 0x594014875901de 0x6d609e800301e6) (w 0x115417b8e6f1409 0xa45c585e713b6 0x3bc32181650e5a 0x2f44079813d0c0e))) (q (q (w 0xd42b881b512be 0xeb43a489b683cb 0x7fe20d84190732 0x7fc17b90431341) (w 0x9840f281b1037e 0x42f430a8859148a 0x246c46888c9117e 0x1d643c08911122e)) (q (w 0x3bc32181650052 0x257c5e8813d0c0e 0x1a3401a8571036a 0x79600180f31316) (w 0xe6420084951215 0x7fc17b89a0842f 0x85c57582611cda 0x190c30981650eb2)))) (q (q (q (w 0x3cc09e860701de 0x15c40da895f17a2 0x15ec2b1898b006a 0x7fe001802903ca) (w 0x6744d08b930ef9 0x7c20782f70dba 0x7942bd80350ae2 0x7fe0ff80030052)) (q (w 0x1df41b9802b1bc5 0x262c30386431cda 0x2682015c9ab136e 0x1b1c0ff802b140a) (w 0x26dc2db8d6f0d6e 0x190c0b28759003e 0x2f4407780f3027a 0xd42b881b512be))) (q (q (w 0xc01481e50af6 0xd42b881b51472 0x10c43468fd68053 0x3ce00f810e8057) (w 0x23142be820f040d 0x7d419b80ad112a 0x25fc67f873f05b2 0x10c430383bf0486)) (q (w 0x112c2688985125a 0xe644bc40ad8c96 0x225427685810646 0x245c43a89bc821f) (w 0x3d430686c70afa 0x18c43198f2917f6 0x112c26888d1055a 0x225471b810e81eb)))))) (q (q (q (q (q (w 0x13444c2892d01ea 0x1524716821b0c96 0x188433886930dfe 0x358c390897f0506) (w 0x4f405689950e9e 0x1d6407780350ae2 0x3d844c8800302ca 0x7c079897b166e)) (q (w 0x263a056c1c90052 0xa400f80ad1492 0xea4403874e815b 0x2e043568f8b075a) (w 0x16dc01a85710436 0x2b407780f312f6 0x7c01489910006 0xa409e8d6502ca))) (q (q (w 0xed2001cd55003e 0x2fe43f5401f8f9e 0x8743f84029829e 0x1a341c387c8815b) (w 0x2c7c3c940ef841a 0x274a079c3a31692 0x232c25440f58c9a 0x28ea087c67f1946)) (q (w 0x3c247658513030e 0x221c7c38824829f 0x1e2465889190c8e 0x6d61c182d10d0e) (w 0x7264d480171055 0x194a0f2c8a90ea9 0x1d3c07dc73d01f6 0x7d60018b3703ca)))) (q (q (q (w 0x7fe4da855d15bd 0x1b44d789bb0012 0xfec0fa8003137e 0xf5c35989b4840f) (w 0x12d44dd880f0d7e 0x114c00189bf135e 0x27146cf80be841f 0x2de409e839f041e)) (q (w 0x270c1718771071e 0x1b44d389bb040e 0x2fe0fa8003137e 0x26d448186831269) (w 0x11043c582b1136e 0xf642b3865d153e 0x269c4e28d9f0eee 0x2fc4d7864d00da))) (q (q (w 0x7d44dd8003137e 0x83e1748902840f 0x234464f8a37136d 0x11044da8be9118a) (w 0x85e00189bf0d06 0x234c6048be903fd 0x85c39e89b7193e 0x1a0c10389af07f6)) (q (w 0x1b44d380bf041e 0x7d44dd8003137e 0x9f2036c1c9027a 0xaf457840bf8706) (w 0x26846b1877c8393 0x2cdc07d8a1900da 0x3c02036c74f0006 0x2d646048e590d1a))))) (q (q (q (q (w 0x7d606f807e81f7 0x2aca0ffc2370b59 0x1b44e042078706 0x6260c4847480db) (w 0x7c2107c1eb1551 0x149c03641f19556 0x1a1c1c38fb4842f 0x78e0f1806c8433)) (q (w 0x11aa10ecbcd03e9 0x12d44fe42438856 0xb343438cfa84e3 0xa0e2ca806c84fb) (w 0x2b92143cb9f1531 0x7b2158caa51786 0x345c03642d98bc6 0x1dc0518ecc85c7))) (q (q (w 0x1cfc0018b710002 0x3fe2179c1e90e7a 0x70a1c7c05116ce 0x4b409e439f9682) (w 0x14d45098a9d15ba 0x4b63aa853d0006 0x1d642b986871dd1 0x2b7457d84b50b6e)) (q (w 0xb8c52243a3953a 0x262c227837d070e 0x143c158813c85c7 0x1afc35942e385c6) (w 0x2a9425a89d10777 0x262c3418ae50a6a 0x2414343bf85c6 0x3782143c3bf05c6)))) (q (q (q (w 0x2862171c2790b76 0x7740364287850e 0xb641438aae83bb 0x11dc1ff412d825a) (w 0x300c2938725061e 0x454273839b17e6 0x4b416c84e9002e 0x4841794287955e)) (q (w 0x139c1cd83d11482 0x5c08a82870a7a 0xbc2090c12d155e 0xb6427481c30efe) (w 0x4860018121025b 0x2aba143c57307f9 0x8d41ab42d99446 0x1b2179c745010e))) (q (q (w 0xd5e06380e11906 0x27321dfc5730f11 0x27941cd8035806a 0x25ec59681b4878f) (w 0x5c0278aaf1b3e 0x278c25a85731316 0x4820dac9e50006 0x1b47d2897b166e)) (q (w 0x12d40da89cd0732 0x279c4c589e30d0e 0xdcc4f28003078e 0xf444bd41b593a6) (w 0x279400b804f1b3e 0x24450c897a87af 0x1d7c3c38917007a 0x1b452289db0b02))))))) (q (q (q (q (q (w 0x27341cc83891482 0x279c34381b507ae 0xc4c589e3078e 0x7a0dac37313ca) (w 0x1e1c12c814b028a 0x214c48b835b06ba 0x103c574401f8ebe 0xf5e36d8aae878f)) (q (w 0x25ea156c44b0559 0x4844bd43e59f6a 0x29042968fb51772 0x1b40da89d906e6) (w 0xe6c4f386870732 0x27944c5800313c6 0x2c14329844087fb 0x1a1c62283c50b6e))) (q (q (w 0x3c2c1f2844087ff 0xc4f18aaf1b3e 0x2f6c1ff89c887cb 0x4844bd8fb50a6e) (w 0xff44ed83e50f32 0x1b40da89d906e6 0x1a1c1c48a450732 0xc4f1839b13ce)) (q (w 0xd44e989e51316 0x3724190403593ca 0x48601a8bcd006a 0x1b20dac37d0ba1) (w 0xc4f140e781ce 0x29821fec9e507cb 0x8c431a4401802e 0x10b636987210807)))) (q (q (q (w 0xc3b5874715c5 0x1a542f586fc88ab 0x1276367869517b2 0x21ca260c04f14c1) (w 0x190c43e845b09d6 0x188457c84310c0e 0x1954543896d01e6 0x2f642cd806d0ac6)) (q (w 0x459c844b0956 0x11546ff874506ea 0x1ec4337836303da 0x1a5452a87b70f26) (w 0x12744e786cf0006 0x83c29243638ed6 0x1b3c24e87b706c6 0x83c2fa8c58841f))) (q (q (w 0x2052107c69517b2 0x1c0a1b1c977066a 0x18042a686dd0f56 0x83c0018af50ed6) (w 0x7b426f818c88b7 0x23e20c6c76b1662 0x6340f689cb06ca 0x1dac10786a5109a)) (q (w 0x2d0c0f6418d88b6 0x2b620c6c20f031a 0x79c1b2c6011366 0xc0c6804f056a) (w 0x29820c6c45b041e 0x6360c6845b8006 0x56e1ca8ad102b5 0x2134027825103da))))) (q (q (q (w 0x37d4674898716be 0x83c2fb81d115e2 0x1edc22d86d50e3e 0x1dc3b5818d0f6a) (w 0x746107800306ca 0x946001820f06c9 0x66c67485611099 0x74404382510bee)) (q (w 0x1edc38f86d508b6 0x83c3b5818d0f6a 0x272c6d5815a831b 0x137c37b87b7034a) (w 0xc2a18a5511f2 0x1dac2fa8df50bf6 0x634261820f109a 0x130c107884d07e6))) (w 0x273c0c684530bea 0x56e0018a610ed6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,999917878492004448),(1,2040049),(2,11547959046410491445252),(3,106115154387097),(4,4612194980717128228937),(6,128657491853459),(7,128657491853475),(8,37782916774054981961932820),(9,94905178138069340432818202),(10,1769972933713297474),(11,1040449),(12,279804977834492407918379769892),(14,2576175538829464432596203228962822),(15,4683326648162352073037307008824012457335980038),(18,257522057164194992526507319301),(19,12953559098),(20,222843110825224777774106017798),(21,309516143387825298269050290221),(23,76169411036728538575347757),(24,126038965866607536123387924),(25,139101174366368),(26,12684951592),(27,990910679573102745),(30,3449173),(31,37783433354953238615048212),(35,309521885785477477703784570905),(37,9740061028098951421956),(38,9740205143287027277828),(39,5704785945),(41,10201727113),(42,7969750132551123624080),(43,11275534473),(50,16644497448),(52,112160656171053),(53,945881095376780154737839562781),(54,1277980),(55,172883715313537646902699256969453604585517),(56,9408807866973765705824),(57,8412706208291262996684),(58,74356907868122320521814168),(61,14430150809),(62,16980345019),(63,10872832065),(65,137453383598263),(66,945892580172179116144766713887),(67,11678236816),(69,777463219196383572383053946915),(71,118210252169363),(72,12544348967910376710169),(73,132504104689817),(74,520009945263184048810918395418180009000966),(75,103916398542876),(76,126940162754778232313184264),(80,136351724019752),(82,869299194304979095),(84,8892402629995717558369),(85,72844274606351017906864224),(86,1052278654104520846009797214243),(88,14757800630218742456341),(90,314473646385435442063948152894),(91,4990022472863264961743147561582738),(92,292180145990736261702691766291),(94,136352059637788),(95,126035128849273409797201961),(96,963870387829194903),(97,1126035158719455379),(100,136905305170032),(101,1531274456545304595),(105,20771236185315939186819436293623324678),(107,100616656592982),(109,7859114700806605160595),(113,20771378184468201260301011912183021588),(115,14295408668),(119,1032479775533247787902085439517),(121,16980516908),(122,756666866852470824),(123,10256777031044749778962),(125,126035128849273411609141289),(130,1026938926835900512),(131,309519165702383344790020784148),(133,12987016787981905403921),(134,963857191877664914),(135,309521886228262393015429308452),(136,963870386419859607),(137,963870386419851410),(139,7140255034235639892578951104208921),(141,1121501872545857561),(142,4686035998007800537113),(143,41875732717109507809709408841215057949),(144,1376296),(145,314474552637028745773414981673),(146,129359674893746038485884964),(148,16644743321),(150,136905305038960),(151,14093884494344469831742),(152,10805747849),(153,9335178520513840685152),(155,38388006895679899315707929),(158,2039910),(164,103366307266588),(167,17678415029056564073721015143826688494899240676823771308490758),(168,7121235933955757695031),(169,133711428365661822900557185030),(171,16644743356),(172,824251101457096769),(173,5172640919437026324062467322478688),(174,1139547061341561020),(176,122608030015634),(178,2039934),(180,102761830983068565259853837),(181,136903627808894),(182,1603340847951945795),(187,11342758040),(189,12544240884268099280916),(194,309521885896220992542704246813),(195,1585320401322631191),(196,1085473625686368352),(197,1071965574308061286),(198,631425893485965127450105479264),(199,107603548093769141535285293),(200,945881095376874730880709836831),(201,103367511445549188005748767),(202,1062952877965000748),(204,130869688240410236721250326),(209,136352395354236),(211,122609909063777),(218,14020088499304699224109),(219,1253523),(224,136353737359509),(225,138554572963952),(227,106390084321065884673318929),(228,1076465325107781728),(230,945881095376874730880709836847),(233,1085473624947957913),(234,88521357598816),(235,106113677910112),(236,484580037182980158207806243416839551098886),(238,88520954478620),(240,1531273906789842973),(241,106113677393948),(242,16711983200),(243,88520954880096),(244,106113677860960),(245,106113677795424),(246,1736788),(247,5940563246247708852321),(248,72844901930780604878290988),(250,117108861214785),(251,1878069770600275997),(252,37178638381229100755107862),(253,1139516821348753504),(254,124825206662251983023669283),(255,1148550408412880998),(258,15237474508084322050083),(259,14020088501504192290861),(263,1148557009375551584),(265,163421384845592134983488684036),(267,12953264156),(268,37783101264007119117721625),(270,117110606045249),(271,4259615215970149929739173861203024712002945030),(274,567611759402317255618930728526929690042374),(275,302088503152122024918421790770),(277,3501389870579092293152167917558535875079487492),(278,92919941062758),(280,96218610196582),(281,100616656707686),(283,100616522457190),(284,7121267469050499432550),(285,819750800968704162),(286,783718705347706983),(287,819750800901554279),(289,99139185734528023141212233),(291,12544240880419607257117),(297,963858841145106578),(304,136897586765883),(305,9335178526560953524324),(306,65289927142860925175013524),(308,1108014715043799218),(309,102816082649132),(310,102815814148140),(311,1058443780712374435),(312,2535581006340987691637493727600681),(313,1053944579064422445),(314,128655344099495),(315,1080994217999425581),(318,111225787599524400567001129),(319,111225344864159680141041701),(320,16107511920),(321,121510329843740),(323,309521885785522513701937455140),(326,314474553079800153035560886345),(327,16980582593),(328,846773498378551340),(329,72543740504136157959946336),(330,8707723493685641617452),(331,14295720089),(332,108203214755541699262816303),(333,13577312604388730732591),(334,13134590743870720811049),(335,75566940528418967394861219),(337,108203214755541699262930991),(338,7969853719741069516953),(339,1585320401255923744),(340,2535603288355037357259617449910313),(341,309521886228262385869476298788),(342,1022574139598789424554191405078),(344,76170222414210515675701345),(345,94019519832167),(346,139098422247448),(347,131957435752551),(352,742796666782232786991896141860),(355,279804977465557526442846486548),(357,742796666782169733297973993489),(362,1126017018992451753),(364,9224457524769951891552),(365,1135037413527871533),(366,136353737531554),(367,106114751782956),(368,132503030710316),(369,2531777677338124308798000946274002752234191408480288808966),(370,1393934065102628239501694128520255545387679750),(372,106114751733804),(373,9408924951217557413932),(374,132503030800428),(375,106114751537196),(376,16107143280),(377,9408663734191155036304),(380,106115691405456),(382,999917878290677856),(383,8855234388183416438829),(384,9150648012888146591788),(385,7261711762037355160627880752193637),(396,111225344855152481691607057),(397,37783101291044111588491323),(399,314474553079782138634568048681),(407,139104396026068),(411,334863106856869518077887439272036853686296),(414,104465886920854),(417,9187442419644270665880),(418,119307279974472),(419,37782916638933249178353690),(425,14020097521898996146236),(427,102764340042021911298482249),(428,11584834534455803985946),(431,11585001168741595570202),(433,32644797613785568709779511),(435,16107159664),(438,1805968741356404742),(442,7084410014100092207265),(453,1067482318732836966),(455,65289890285401574774874257),(456,12685107244),(459,12684861484),(462,8191327264457341788313),(463,1080980471754727536),(465,5111731785460352411579184382124077),(466,105563317854232),(468,16711630906),(469,9298023808194401501229),(472,623959260669658789606316154921),(474,15053106174029839482925),(477,314470926117851349312487424073),(478,38388006967746293205008432),(479,14020088505352818696252),(481,14610105065593773359110),(483,8892199942720295477344),(484,9076622335366153789543),(485,12953542804),(486,125358822826132),(488,136905707692128),(490,990910129817288800),(491,132504439734374),(493,532372554610990411323010080871),(498,16711024680),(506,1825580282690812405835944039596036),(507,12544240887016878350356),(510,11275206696),(511,41376541836525637429636849317085372461),(512,16644571263),(513,1108016361962283110),(514,7221379652282700511306904238661652),(515,427415755685924352191426747748844711288838),(519,132504104607902),(526,32040223973972566092587012),(527,15385147554160458309652),(529,30529029805961730265759748),(530,13221773458),(531,128657491853511),(532,14161297554),(534,1085465928232411238),(540,12617719836),(543,11953868503918762827780),(544,136905708183648),(546,111225344864159682825560109),(547,118210252169369),(550,487303126885849986572636982142785829486598),(551,4686035998007800537148),(552,1753287),(553,1630311),(554,9408979020804719902806),(555,1711436585125765165),(556,1211526579919355970),(560,14020088513050138386517),(561,135254897287346),(562,1080995317913477223),(563,1085473625686335641),(564,1139547057113210924),(565,99136086636484344456749124),(566,14020088508101261893661),(567,1144045712696524903),(569,132507057872940),(570,1085473625820594272),(571,14698168466),(572,15771910290),(574,8634067138275356352716),(576,140200014766233),(577,140203907735654),(578,7221280614359363798183568682098724),(579,126034501659974905484714052),(580,126941195970631135958433804),(581,131955422699664),(583,135255903748198),(584,1603406818917769252),(585,1067471873238515917),(586,15302434957),(589,968374537145335961),(591,15369257106),(592,16980599013),(593,136351992700972),(594,3006801),(595,7969961828124573556832),(596,107598567396306946577735716),(601,111225344823623436009480237),(603,94905362591999278646140963),(606,12396644407632368042000),(607,12396716465226405969936),(608,136352327442457),(609,132505178579040),(610,114912723607648),(612,132505178087520),(613,114912656490593),(614,131955422757008),(619,484582861833043451326195039580858118881284),(621,14757800630218742456338),(624,959382731321753751),(632,37783101282031965806698569),(633,7221379655909810011544118534676500),(635,125908645748947),(637,116012168552597),(640,8855504637150434525229),(646,135253219131494),(653,131403519107230),(655,1080961228623568941),(656,999917878962077846),(661,119311441764448),(664,136903762042976),(665,119311441272928),(667,136903762026592),(668,119311307055200),(670,136903761535072),(674,1117012018962038881),(675,1117012018827821153),(677,14093884494345342296155),(678,77078245480477031673372816),(679,14056981990751726837801),(680,124826092304153396034289690),(685,869299743725199456),(687,14295441504),(690,999917878961709203),(692,309521886043794948981476851748),(694,3501389877225516240667385718849260093448437764),(706,121510733455456),(707,139103053766752),(708,121510732996704),(712,121510330736736),(715,139103053652064),(716,38386973855493776128344084),(717,139103053258848),(720,9408965512753543831696),(721,1139547060871864348),(722,8154442781860312612961),(724,9298154428527721807969),(725,9298154428528259072029),(728,309521886043754412735398903828),(735,104465886945382),(736,12282167320),(737,9076770979995399643159),(738,1720444884026351671),(739,140202699612256),(740,140202699579488),(741,122609976205408),(742,140202699120736),(744,14020088499304699232315),(745,1004422578033639521),(746,1144036915529629793),(748,1144036915530088606),(749,139101174423700),(750,136903493099646),(753,16711852185),(754,1148536116640989280),(756,122610379333728),(757,122610379268192),(758,122610378874976),(759,122610110832736),(760,122610110439520),(761,122609573568608),(762,121510599204960),(764,121510061940832),(766,999920078052524128),(767,999920078052130912),(768,999920077515260000),(769,9298226494919463764013),(770,8892321554207039815776),(776,1711436585461309485),(780,15827869416879370706970),(781,1126004373065261226),(787,1135009365041324077),(789,1062952328209129516),(794,135255903486054),(795,130855172620390),(796,1108016363505762406),(797,1080995317913337959),(798,100066363891861),(799,100067035111527),(809,16712130662),(812,12214345753),(815,34155881083312061513179161),(816,15495773987504701005869),(820,1745043),(821,132504104607788),(822,9076856545638199115939),(825,13134590746069945851940),(832,1004424227301351521),(834,14020088508100255383581),(836,12953509932),(843,869287647956238380),(845,9408870920115985866796),(846,111225344837136434384445481),(849,132507057823788),(851,106114214592556),(852,304565894498710824090092585028),(853,16577388646),(854,14093884498192760496190),(855,16577650790),(856,16980000812),(858,6936818041613072826412),(861,3166831053069703132748883200831401373210902534),(862,153826074712310752356334116195437035700228),(865,7221379649562506696173298448048133),(868,12953468972),(869,13503584176538450182190),(870,132507192090726),(872,17114783846),(875,140203773485158),(876,140203772993638),(878,12819243169),(879,309519165960727844261875646512),(881,267426484283635819374929559620),(882,38388006967746290587639849),(883,972894628239057046),(889,106115691372688),(902,309521885859327508242703425577),(905,2150123604822501389363800002658310),(909,136903493345376),(915,137455464013971),(924,999917878962176150),(925,16711876710),(928,132506923090022),(944,14093884494345543704638),(945,297096611490441260397041434127500537899092944210755590),(956,869298093987930257),(957,14020088508101597437981),(975,279805582444809519241657368584),(976,1572928),(977,136352327958569),(987,140203706269886),(988,106114751643692),(990,277330608654923735874344075280),(991,14499438098204019703812),(992,115158596542552780430868512),(993,8744815141316982169778),(994,14647012050793696116740),(995,14794586003383372529668),(997,127241951433774327643832325),(999,1841997538375368710),(1000,3925075450783618379819196245455508394859429894),(1001,1783450743219552262),(1002,37782326356633139330547744),(1003,3514709),(1004,1751925545827958790),(1005,3547421),(1006,3252489),(1007,9076798001594171441248),(1008,3350793),(1010,16845856894),(1011,3350797),(1012,132506990280785),(1013,1765436344710070278),(1014,257522661737771761182796259363),(1015,1711437685778513980),(1017,14295728281),(1018,129661279064764051601522700),(1019,128452353245149422426816524),(1020,2292152471272627305893066048929821),(1023,3350807),(1026,2576175533992248354471762892849160),(1028,9224227824150619906092),(1029,427415755685924351888863206407067406483460),(1030,132504104689847),(1032,111225787599528249327460393),(1034,32644797613785568709779494),(1035,94905362591999278646181930),(1036,869295345141883030),(1037,117108324352147),(1038,58492968690803916469930165103328043077),(1040,1022575348745992497062811754541),(1041,15385134061506068627506),(1043,115154796535790493881557047),(1044,136351657033793),(1048,3219755),(1050,12953223212),(1051,3547437),(1052,15532708014095745040434),(1054,3383607),(1056,3449143),(1057,1126018118638256230),(1059,3547447),(1060,3252537),(1063,3383611),(1064,3416379),(1066,16980123811),(1067,3547451),(1068,1581243),(1069,3350847),(1070,76473782489601626668154976),(1071,12986944723789992402969),(1073,18777394204014338439406819459417350176),(1075,3547457),(1076,3187055),(1077,3252549),(1078,777463219196383572383053897757),(1079,977398777151930452),(1083,3481929),(1084,3514697),(1085,1085473625686335648),(1087,1783483732595408962),(1088,1107989974220087459),(1089,3481959),(1090,1837526928123854914),(1091,3481969),(1092,12987070831176628543513),(1093,3285359),(1097,10872832072),(1099,14093884496543493054526),(1100,16107044960),(1102,37782916742528135302717465),(1104,3383639),(1110,92369849565224),(1111,14497259668),(1112,703177749821687039593298403340),(1113,14295523481),(1114,125355198398564),(1118,1139540461855711328),(1119,3514721),(1120,999920074293510225),(1121,139102986444987),(1123,126035128867289459990167588),(1124,3449189),(1128,3383655),(1130,38387564200851425773183014),(1131,117658617004118),(1134,132503030800542),(1135,106115086336028),(1136,16644325522),(1137,869298094457749548),(1138,138549337931900),(1141,106112804552732),(1142,104465886896230),(1143,136903627563161),(1149,1085463179050598553),(1150,2292179711696774761222180664901661),(1152,302088503152122026567353647124),(1154,139103993077804),(1155,124826203092707527279206455),(1156,990909026882715794),(1158,1130522268021588116),(1159,1139548159376629856),(1161,7932969247040450445456),(1162,990910679573217442),(1167,41208603472620747060450261293039165446),(1168,1080963977402581104),(1175,100616656568422),(1179,990910129816895584),(1182,111225344864159682825396265),(1184,102265454215226),(1186,963870936511217766),(1187,9150557956289231790182),(1188,1130524467246309524),(1190,100616253915238),(1191,1116990575532621970),(1192,855784546461098086),(1193,1121496923871846502),(1194,1108016361559580774),(1195,1108018015256494182),(1197,130856313471078),(1198,1335444),(1201,1080995318114664551),(1202,106114751733918),(1203,1080995317913362535),(1205,16643440680),(1207,106114550341785),(1209,14020556928094456201308),(1210,1071974371340607590),(1211,32644797613785568709779478),(1214,139103993372860),(1216,1121521665836261524),(1217,302093036513296643282344394802),(1221,2039852),(1222,869295344537821337),(1225,1148550407473356902),(1227,1004424227301081185),(1231,16510025752),(1233,111225344855152483302219793),(1238,7971868421699069449160649796501540),(1240,1531948),(1244,1085473624411103334),(1246,262470491963644309505084358662),(1251,15772049570),(1253,1139548158973935712),(1255,1148555360108003430),(1258,5172640922157810484558671432556640),(1259,107598567364772951415431209),(1262,74355948493302104469954663),(1264,869297544701984870),(1265,16107044904),(1269,11585127268431583174698),(1270,37782916742528134296084505),(1274,131948911976473),(1275,135252883759287),(1276,106115624149036),(1278,309519165813086324480763338793),(1281,9408807860375689306208),(1282,1085498363892539489),(1284,1135023660840230984),(1286,136346489118761),(1287,20771662138204163540961468759979401222),(1288,14020088513048594620445),(1289,2040037),(1291,1139547059932069932),(1292,16711360608),(1303,136350314700828),(1304,2535558722512516134796365530431500),(1307,136905708200032),(1309,3763460089245669244944),(1310,1135024216703516796),(1312,16711868512),(1313,999920078052008032),(1314,1523770),(1315,1135007169977524265),(1317,2072634),(1318,1876180),(1320,136903627808870),(1323,591773122211789248687122120752),(1324,15053020599040051159106),(1326,262473817026188621641226010630),(1330,262470491963644302907209203716),(1333,135253218680934),(1334,136903492878432),(1335,136899466346592),(1336,963886878691082305),(1338,137453047832678),(1340,100066833662017),(1342,139102516682905),(1343,16644325529),(1344,1531349773562060882),(1346,136355147104460),(1348,703177749821822151431014260755),(1350,132506520862933),(1352,16175112236),(1353,309516143387856812470385877033),(1354,125908645257312),(1357,1085498366040023198),(1364,8892330561403274535008),(1365,106114550341728),(1366,869298093987897481),(1367,2080894),(1368,1085463728806232166),(1370,10537345068),(1372,1026926278358106197),(1373,135255903879270),(1374,869299194304995424),(1375,2150123604822501335320604474130436),(1376,72543740504138906739015776),(1377,4649999413251885597004476453515412580988280861),(1378,139104396026049),(1379,869298094457823328),(1380,869299193029853342),(1382,139104865493145),(1385,1134990677303107639),(1389,279805582445007700717958987849),(1396,869299193499557984),(1398,14610114067294798987270),(1399,14295916706),(1400,95668317397088),(1402,1139547060871864416),(1407,38001785854938632127520884891489758946540116213780),(1410,38388006967746290587754541),(1413,1466433),(1415,114852638899389978756218925),(1417,869299193499730016),(1419,12987016787980898795549),(1420,108203030288100962167349295),(1421,886468435086361993005005873190),(1422,117659958960231),(1425,76167787380929745774092342),(1426,136354743525417),(1427,114910777647249),(1428,16980566209),(1429,139105000063169),(1431,1026937276159164516),(1432,864796144299327633),(1434,3416405),(1435,2089209),(1436,2089032),(1437,3481957),(1439,81368155897884),(1442,126035128849273408454991901),(1445,96768365961361),(1446,96768365895825),(1447,14295646361),(1448,14295687321),(1449,16979877932),(1450,124825760334823710345732118),(1452,3416445),(1453,12550570028),(1454,132504104468524),(1456,1085473623336812588),(1457,12953559084),(1458,12987070831177568092189),(1460,28683330122368432716984418209360302035477681192964),(1461,7969952822022749978770),(1462,1117010917840052386),(1463,14020097521898190503981),(1466,309521886412716319656584380466),(1467,1531274456545337363),(1469,886400735498763035597200613417),(1471,31133566511757491043901476),(1472,115758447680766126273667110),(1473,116558433681473),(1474,38386973832960382815485977),(1476,12618104422856248696854),(1477,12987079838376689066016),(1478,886400735498758529248056123433),(1479,14295728275),(1480,117110606282905),(1481,136901949841558),(1482,1540279),(1483,1135023664531472449),(1484,3383679),(1487,16711868569),(1488,1728660),(1491,968391031162069145),(1493,4612172460518827106333),(1501,13134568225872583958569),(1502,38387564223370526038818852),(1503,1499284),(1505,4685981958111478079561),(1508,500914421643819640010762882085025894088710),(1510,1540259),(1512,16711868629),(1514,12617801876),(1516,140204713017564),(1517,16711876791),(1520,2056380),(1524,13134568225872584286281),(1529,12617719955),(1530,139101174382740),(1533,1711437685778645052),(1536,990912329042010260),(1537,16980123826),(1538,1135009364772757533),(1540,3416421),(1542,34155881083312061513310249),(1545,309521885785355860172880551948),(1547,117659958960200),(1566,2031795),(1570,38388006945223344514359351),(1571,1148524020133937302),(1574,111225344855152483302383633),(1576,125908645748914),(1577,100609542119447),(1578,2109625644049131916409294293352470),(1581,139104999932097),(1582,140204713017537),(1583,8449599696438547857613),(1585,869299193029795985),(1586,16644538392),(1589,119859250946199),(1591,1085497266528592041),(1593,125358822826137),(1594,13134568226422339739683),(1597,12544240884268099248148),(1598,12544240881519320178708),(1602,107598567396306945705582628),(1604,1531274456680013892),(1608,16980598910),(1609,12987016787981905764384),(1610,15369609357),(1612,139102248345788),(1615,108203546837467422882717769),(1617,14020088513050473963580),(1624,309519165960714326864380264496),(1625,309521886228293921512698118192),(1628,309521886043754412736338427924),(1630,136346220535877),(1635,309517654655852345188011106340),(1636,1130507972357013670),(1639,1711436585125814331),(1640,37783433305408145155653652),(1641,139104999809212),(1642,7969750132551123648656),(1645,14020097521897922068509),(1646,1711436584387567645),(1647,13208400238713586335751),(1650,16644497587),(1653,124825649627337670324174870),(1660,1126018118436970674),(1662,1080989263283986477),(1666,1531274456680013844),(1667,777463220856599546766528233517),(1668,9076798002144061104275),(1677,1085498366912733360),(1679,8191327264457341984921),(1680,37783433282889047305846804),(1682,968378385771675807),(1684,1053968221517553861),(1688,137455463973027),(1690,107598382910851810973032521),(1699,72237302682620305099563049),(1703,136349642842153),(1705,1139547061341618364),(1708,279807093712908632553433726984),(1709,92366560895079),(1710,14093884496544566927422),(1713,2039991),(1721,1499197),(1722,14093884491596093177915),(1724,99135754595085519187116040),(1726,12544222866021097381913),(1731,1053962173263822902),(1732,963857191877664917),(1735,107598382910851810972770345),(1737,982944339723124794798035222532),(1743,16712130686),(1745,16710697014),(1748,777463219122592087540249108499),(1755,136349642924073),(1757,16644538422),(1759,14093884496544566927454),(1760,14094172729670101811310),(1763,16912932988),(1771,124826276785104381853261853),(1773,16980123831),(1777,12617965716),(1779,12987079838376621940768),(1786,1139548160853319900),(1790,14462814868371346866222),(1795,106115556016156),(1803,1531305793096949828),(1805,102262970490925),(1809,13134568228071808999492),(1810,1711436583582261277),(1812,14462751817976563679278),(1813,13134563722822712401961),(1815,1715922041267961924),(1820,127246378976657376568582212),(1821,2535603290470878902517952183566344),(1827,10331000857603021651976),(1828,37783433354953238614933524),(1832,562999986905186364),(1834,881516070650809633274893770793),(1843,309521886228302930912586891324),(1846,309521885896220999688657412137),(1848,309521886228302930912586727472),(1856,135252682399910),(1859,309519166034501308108228821040),(1860,34155954888303855178162196),(1862,267425577257171164430682325012),(1864,18777536198219978401174215792364224537),(1866,14056968488198980911154),(1867,1135009372893569078),(1873,1026939476592181396),(1877,15302287460),(1880,35666780080896418228256788),(1882,267426484283635825972804730948),(1887,869298093518225553),(1899,819742003801809045),(1914,309521886228262383120697229360),(1917,111225861386506744732852297),(1918,2576145827663652890332513010057222),(1922,2535581007550171788191001263603741),(1924,2150175607069896720337866078683142),(1930,314473646569853338256736239648),(1931,132504104542374),(1937,11745296521),(1943,1121517267924459668),(1945,12987079838376621506589),(1948,777463219196379063835288641562),(1949,105015307264163),(1950,1139547061341757658),(1951,1139547061073256666),(1961,11437553315291882373142),(1964,1581114),(1965,117660361891926),(1966,13208440776058035019814),(1969,13134644792563942072356),(1976,14093884491596093153335),(1978,16711876734),(1982,16644538521),(1989,14093884482798926389303),(1992,1085481873164509360),(1994,1661896990164615260),(1995,309517654213058424327385866260),(1996,37783433377474536360345636),(2007,309517654618958859791048974396),(2010,309519165960682791220285775897),(2012,279805582444985181619504783385),(2018,12544240880419607224340),(2019,309521886043731894736724926489),(2025,12986944727637813633041),(2028,131403452113065),(2031,552159645417589399154955108384),(2036,13134568225872584187940),(2043,972869888757645460),(2049,309519165554746328059786534937),(2050,16175161573),(2054,968378385771675801),(2065,37783433260371047692345364),(2068,309521885859327511541238308905),(2073,2535603290470878943056946705014844),(2074,2535603289261842402441629530554413),(2076,12617998484),(2077,990909029164744852),(2080,132507124736176),(2081,14295769245),(2085,107599010140684363212816420),(2086,131956697014313),(2088,1135043461647204461),(2092,107599010140682712871411717),(2095,1117025214645706970),(2096,1117025214645616684),(2097,2072763),(2102,16980074644),(2107,38388006967746290453422121),(2108,9150670558927722856624),(2118,792726454291071120),(2125,136350314733717),(2134,136351656189993),(2135,136352328237097),(2136,136352328237224),(2141,2031764),(2142,13134644787066249257001),(2149,97867676278827),(2156,172879561212315112242957625037848582643718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478501 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f620cdc7450b41 0x9463db81d18dee 0x181c32184310dc5 0x19c42258af906cb) (w 0xc3d58bd908aa 0xfce3b58df5139e 0x7b41f981d10f61 0x56c29c8b3904a2)) (q (w 0x12ac26485f50336 0x2f620adc76b031a 0x2a120c6c15b0bd2 0x56c2e3818d0d4a) (w 0x15320adc20f0006 0x2b5455184ab07e6 0x17f42ff8a4304a2 0x3cf42e3858713aa))) (q (q (w 0x56e0ad876b0006 0x2a140ad858717b1 0x2f620c6c20f0006 0x56e0ad818d0b2e) (w 0x161c79e418d98ba 0x56c62d818d0006 0x97c2b6415b8ed6 0x3ce412c8712831b)) (q (w 0x19ec30b419b86b6 0x22f454241d18c12 0x106a107c0031e7a 0x1db4595425183d2) (w 0x992107c20f0d2a 0x10021f9caf10a66 0x56c55784558006 0x1142107c20f02b7)))) (q (q (q (w 0x62e4aa818b0d5e 0x67431e89370221 0x116e1168202833b 0x96c24ec25f14c9) (w 0x13ae3b7890e89cf 0xd920adc15b041e 0x2be45718aa30896 0xd961c48414841f)) (q (w 0x235a27ecb9714c5 0x164462f451381be 0xba413a82908a4b 0xe240c442758d2e) (w 0x149e2c6806c8313 0x2a82296c58f00d9 0x14ee120864b1ab6 0x14fe82680031649))) (q (q (w 0x1f0a2a0c1eb0155 0x410c03645438712 0x8e667282388a9b 0x11d643d855b08e9) (w 0x26622aecc3d129d 0x20822b0c9950c9e 0x158c58745678cf6 0x1cdc18288388ad7)) (q (w 0x60e0c1806c8ae3 0x19c43158cdd1489 0xb840ff858797d2 0x426c66d8aaf0902) (w 0x2458380e100da 0x2cec1858469161a 0xd5c01e89171136 0x2efc0728ad51546))))) (q (q (q (q (w 0x1ee4093841085c3 0xc2c2408c4707be 0x35cc170412796c6 0x52c0a286bc85c3) (w 0xd6436184050612 0x213c01e88c906b6 0x328c7388911122e 0x414412b864f05ae)) (q (w 0x7fc10183ad160e 0x25b4543823711da 0x16040f980c70142 0x7fe3098b0d0ebe) (w 0x114c6828a0315c5 0x31c48b803d05af 0x7fc71280e515aa 0x2abc0ac82f30112))) (q (q (w 0x284120840114c2 0x1b40728ad50b02 0x2efc070909b1ae6 0x11a458684a3148a) (w 0x2a8a050c2e10616 0x245c01e88c909e6 0x2abc583835303ff 0xb84050812716c2)) (q (w 0x39456a8581018e 0x2efc0708d7300da 0x2861858469161a 0x2534081902315c5) (w 0x1b40728ad5018e 0x29143af80e11ae6 0x426c2348b0d0946 0xb5a093c30b177e)))) (q (q (q (w 0xf434d8ae319a2 0x16040638a11122e 0x35cc03680e515aa 0x128c522875f01c2) (w 0x10045578469161a 0x28457c86c914c2 0x49c1858bbf2136 0x3f4c0a287ce8143)) (q (w 0x22fc44280130532 0x19e4345884f11a2 0x39443ea89111236 0xe140e285d11f5e) (w 0x1cd43af84310b02 0x29fa093c6430c0e 0x284856429992ba 0xe443bb880885af))) (q (q (w 0x2abc1d683af148a 0x1f6c46742e1802e 0x1640a18be902e6 0x18ac35a836f0ce2) (w 0xc3c1c8826d0eee 0x9b6218890082e7 0x4042f28f3b07e1 0x14cc2e480710a42)) (q (w 0x1d7c093826d15c6 0x114c0b98a45060a 0x279417689931546 0x5c1c28aaf05ae) (w 0x289c4b68a8707f6 0xc3c5488af90142 0x39456a8581018e 0x2c3455a806d0532)))))) (q (q (q (q (q (w 0x161a038ca7f16a6 0x226c01e8b3b122e 0x19ac551858118f6 0xdfc48f410196c2) (w 0x49e3ac896d150e 0x245c01e83571545 0x2914315867108c2 0x4044dc89e5024e)) (q (w 0xbac3358aaf0eb2 0x1c45308b6316c2 0xa6406380e515aa 0x2d4c5868ab500da) (w 0x1c65488af914fe 0xd6c4f2825708b5 0x2844488884f0692 0x3945308ad505c2))) (q (q (w 0xdfc190832516c6 0x26c452283050ebe 0x2d4c5868ab500da 0x29fc0508a27061e) (w 0x49e2788aa28203 0xc820b9cc3d08d1 0x22c109426d987a 0x8c4888147109e)) (q (w 0xc6c7cc8ca3068e 0x2be2011c75f0cfe 0xc141a480230c4a 0x29140508a27075e) (w 0x1b45b18a610722 0x4041368373072e 0x1c45838173161a 0xc92011ca8712da)))) (q (q (q (w 0x16042158c3d1c2e 0x1b4011812915aa 0x9b448b803d072e 0x2b547128173161a) (w 0xe440368a450252 0x5cc586826d072e 0x1c672a8aa28047 0x2a8a045c0091545)) (q (w 0x2a437e40a191fa 0x2a8c29f90348153 0x15cc3af837d0c26 0x97c1848da88203) (w 0x5ce3e989bd0f8a 0x31d40fe82450509 0x834305825b060e 0x84e22b802283fb))) (q (q (w 0x9165b182e90521 0xc1420388b11015 0x734014835c84db 0xa463928cc88053) (w 0xa665578b3715f1 0x22d216bc2f704a1 0xb8619480d9179a 0x1e0a175c5c9155d)) (q (w 0x262c56a42f39d2a 0x193446388f4860f 0xc261c186830966 0x1b21a9c3a700d9) (w 0x6fc0ba43598726 0x1e4c586436f81a2 0x6321c8c6710d1a 0x2c3c4f5806d0b06))))) (q (q (q (q (w 0x214c1b98b630732 0x63618283c5122e 0xd021c9c4c31f21 0x2961858e81014a) (w 0x5bc0ba805d157d 0x2a1c0018a82874f 0x266c0018998880b 0x4242e5852288b7)) (q (w 0x171c55741098e96 0x25b4001896888d3 0xece1d9886c8903 0x128e55180031541) (w 0x30608980c10185 0x8a01bc539006d 0x2a8c4cd844b0056 0x2982015c00315f2))) (q (q (w 0xc06440c38236 0x46e4c580228193 0x3cf2061c6590185 0x1c8c16a45238006) (w 0x161e001905e85ab 0x5722c5c00320c1 0x1b7414a415d8006 0x16360018d52852b)) (q (w 0x1d22c7c2811241 0x1cd45bd40758e42 0xc6e1bc831a8b27 0x1a721bcc64f1279) (w 0x67c15245958c9e 0x16763998b8c854b 0xdba2b3c7670acd 0xddc1d9436f8aea)))) (q (q (q (w 0x806100829e86ef 0x2e214fc2cd0f3d 0x1ccc15640b981da 0xab633a86de81db) (w 0x1ba1d9c0030345 0xdec203406f8ece 0xc064c58300880f 0x252115c37b0455)) (q (w 0x190456140958e5e 0x7e1be801e8b43 0x66a1ffc37d07fd 0x1ccc19b419b86f6) (w 0x169e3a28aae866f 0x2aba2d6c743155d 0x1dd455745bb8ee6 0x17263688aae8b8f))) (q (q (w 0x2aba1f3c3e7155d 0x1eac55745cb8f5e 0x120e2418aae8ba3 0x2aba2ebc6cf155d) (w 0x1ea455745e18daa 0x179e3d68aae8bcb 0x2aba1efc3df155d 0x1b6455743d987b2)) (q (w 0x173e2e78aae8bef 0x2aba1f7c3ef155d 0xf8455743ed87da 0xf8e1f18aae87c3) (w 0x2aba1f5c3eb155d 0x1b5c55743e987d2 0x17362e68aae8bf7 0x2aba2fec7b7155d))))))) (q (q (q (q (q (q (w 0x1ed4557460b8f66 0x183e3d88aae8c1b 0x1762309c7bb155d 0x1e6423745d98f32) (w 0x17563cc85d488df 0x1b21fcc79907f1 0x5e4036415582aa 0x167e2cf806c82f3)) (q (w 0x1b2070c0e100d9 0xe6403640dd81ba 0xe861d0806c8733 0x1b21c6c38d00d9) (w 0x77c03641db83b6 0x73e0e7806c83bf 0x1b22c4c58900d9 0xe5c036459b8b36))) (q (q (w 0x5fe0bf806c872f 0x1b20c0c18100d9 0x58c0af406d82fa 0x19e0b1806682bf) (w 0x3a2034c16300d1 0x58c2d440e982c6 0x16960b185a482fb 0xeaa0f7c16303dd)) (q (w 0x1a0c4bb416382c6 0xeac08c845c8757 0x10c4323844b1d12 0x1a0c5f488cd10f2) (w 0xeae6cf8a368233 0x119630784650c19 0x14522d4c3c51609 0x114230bc4d11476)))) (q (q (q (w 0x17ec307863905d6 0x99c4188dfc8c3f 0x137424980728c53 0x1f941f386128927) (w 0x18e60738b3e8c57 0xa0a31ec6110ef6 0x1192328c56301de 0x1614600465788d2)) (q (w 0x14ac17587388cb7 0x56c531465d89ba 0xe843cb466f94be 0xe6c5f08cd28ceb) (w 0x1a5e1a6845a8cf3 0x19e600186791509 0x11c436686950151 0xfe2054c15b0cf2))) (q (q (w 0x2fd4209842d033e 0xe6c2ed906d0066 0x76c20d442d85ee 0x19e637084a28bb7) (w 0x3cc10683911d19 0x15d40018af90736 0x316a34cc15b03da 0x8aa34dc76f0a5a)) (q (w 0x20cc1bd83c50596 0x83471c8a4510a6 0x10c451380930722 0xecc4cd839b01e6) (w 0x344543896d15f2 0x7b434d869901aa 0xcbc3bf80030a7e 0x2a633c80a90ede))))) (q (q (q (q (w 0xfe206ac39b18c9 0x104c0cf8ab120c6 0xbdc21680330262 0xc4f280650736) (w 0x1efc71440a98152 0x27ac25b85c504be 0xf144278b99039a 0x14bc0818ff681e7)) (q (w 0x148c3c8432f95c6 0x5761cd815c8723 0x15e402f842f0fed 0x57405443b38d1e) (w 0x1a9426387008153 0x10b6213848e82bb 0x316c59585530d2a 0xf84207808702ba))) (q (q (w 0x120c305860f07c6 0x2a605485c91922 0x10b20aece1b1619 0x131e2e485c70b76) (w 0x2a8c4f280d308b5 0x34e543896d15f2 0x29145718b8508b5 0x116c3ac8fc68af3)) (q (w 0xdfc2e2cb0d15c6 0xc3708b0d148a 0x210c4ba8aee8cf3 0x29143af870d14ea) (w 0x298451381890616 0x116c1c3834f069a 0xa0c5868af913ca 0xc2b1815b0dc2)))) (q (q (q (w 0x11cc33186650d26 0x289c1cc847488e7 0xc1a7834d14c2 0x266c347c00313ca) (w 0x56c54284730b56 0x1832239c003092e 0x266a34ac5a707be 0x33e433c46998006)) (q (w 0x289c0c4830b0d2a 0x2b541a7834d14c2 0x16142c4869913ca 0x11cc2a985570aaa) (w 0x11ce338815b0006 0x14e40bc85590b55 0x8e20bcc001035e 0x161c3ac8af90e1a))) (q (q (w 0x3fc0bc85530b9a 0xf1c33582fb0df6 0x2c3424b856315d2 0xdcc0f4815b0006) (w 0x1c344a3417988ce 0x162c2c385d915f2 0xdcc2b185530bd2 0xf7c3ac83dd08ce)) (q (w 0x56c0018b0d02f2 0x3340028350835f 0x1a8c2c384b70b12 0x39542768af90042) (w 0x245c427803d1192 0x13443c38cb91222 0x14e42998ad515c6 0x29140d780011546)))))) (q (q (q (q (q (w 0x1bcc1e987590992 0xdcc0bc83ad07be 0x19c42b18a2708ce 0x2a1c0ad8b0d022a) (w 0x7a41fd800312da 0x2b8c2688a80800b 0x256a010c0030a66 0xf8415c8f530436)) (q (w 0xa9407580870226 0x132420c8cd500aa 0x8400086f70df6 0x244448b883d007a) (w 0x161416d8ad50f0e 0x7a44f286710ac6 0x1d7c08d815d0656 0xc5868093148a))) (q (q (w 0xa94270402182b6 0x1b9c37d8ea30832 0x16ac29c80e50002 0x125c0ad80210b0e) (w 0x44a010c32b03d2 0x6dc0d58055820a 0x17a42c385ab0dce 0xcac10b80210aa6)) (q (w 0x11cc24b81e9000a 0x1600189e502b6 0x2e4430583e702c5 0x2a142d586650cc6) (w 0x46c20085a7092e 0xf2423b40218616 0x155c2aa82d91a62 0x1c3430f40cd8b4e)))) (q (q (q (w 0x291409d875f0676 0x182c30783e70bd2 0x198c57c81dd01c2 0x2a142c380210cca) (w 0x169c08d8383019a 0x1453084012162 0x56c0018b0d13ca 0x1623984970ac6)) (q (w 0x14120800300c9 0x33612080648043 0x1c0c12a84c900a5 0x416263860e80a7) (w 0x237422a85cd0b92 0x5e6002849705ee 0x131c16c85c90859 0x11442aa8738835f))) (q (q (w 0x36c2124239884e 0x1c843128053149a 0x6a40d28239091e 0x13242fa8419010e) (w 0x1c0c22a85eb0bf2 0x93c1168231035e 0x125c002869302f2 0x5e65558b5c81b7)) (q (w 0xc12782310802 0x56c24b860305da 0x125c0d7800501b6 0x17ac0d68a9a81b7) (w 0x6be2e4860f0c16 0xc38182f70801 0x114411886368473 0x4ec07c80fd010e))))) (q (q (q (q (w 0x30c1d2847901b2 0x19a42d540f98316 0x3e420d84790732 0x17e426485f50316) (w 0x56c0d782390df6 0x11ec0028021092e 0x2a6a06dc0db0cca 0x266a07cc1d50bf2)) (q (w 0xc3c10140c38186 0x4fc06c824b08f2 0x36600081ab0276 0x4d410180c508f1) (w 0x38409c40c58496 0x694390871f018a 0x16ac2fe860f0352 0x3642f485390802))) (q (q (w 0x56c001870311ba 0x199c332847b092e 0x382062c00501f2 0xc3c1928b4f0b56) (w 0x2c340158ae281b3 0x11e4334856503da 0x12ac2f585f501b2 0x36c0ad8003018a)) (q (w 0x1a4c08a849708f6 0xe6463985aa8057 0xb5c38185f5018b 0x125c0ad802b05ee) (w 0xae002869308f6 0x3661f183e1010d 0x4d606182f700a5 0x1400180210056)))) (q (q (q (w 0x78c1cc841a8057 0x62e2c28a84827f 0x8400280030269 0x4d407c8004826b) (w 0x2934301811a81f3 0xae411f800f0b0a 0x125c0158021049e 0x36c09a800502b6)) (q (w 0x6b454a800081b7 0xbb446e86fb0c06 0x14015813501b6 0x36e07c815b092e) (w 0x10042fe85531509 0x125c015800301b6 0x180c2af8a4c81b7 0xac09a80db16c2))) (q (q (w 0x30a015c15b092e 0x36e001811b02f2 0x161406d8a4d0c05 0xaec0108003150a) (w 0x56c24b8663049e 0x1601586f9000a 0xc37084c108b5 0x342148b6a8043)) (q (w 0x161429c80e5001e 0xc37080d28057 0xc341ec854281a7 0xbac2d687de81b7) (w 0xbac2d6860e81f3 0x5e602781ec826b 0x66a0d2c3c50335 0x6a61e2822b0876)))))))) (q (q (q (q (q (q (q (w 0x6ae1868359064d 0x3a8a0d7c4950305 0x2f3451e41d58a5e 0xda211cc3890457) (w 0xf7c20c424b84d6 0x9ae241860a849f 0x182c20c85f705fd 0xbec20c42a584d6)) (q (w 0x2be43268aa285b3 0xbac30642db960e 0xf0c6c986ba85db 0x1da479c42fb8782) (w 0xeca17fca65157e 0x120c3074327895a 0x14cc2e6839c8677 0x364263826a86a3))) (q (q (w 0x182a1cec5c90906 0xdaa1d2c3df0b4e 0x60a04bc09702aa 0x6bc81d41558ac6) (w 0x3840738b2e835f 0x1f941f4824a8767 0x1f941f580968497 0xf064c58af8812f)) (q (w 0x3aac1fd83b30649 0xf1e32c89948767 0xf262d383e70681 0xf7657d8c910e51) (w 0x2f6a200c1f5177d 0x2be45c98bbf0256 0x28640e28409075a 0x2bdc16883b30702)))) (q (q (q (w 0x4ae57c83c10006 0x2c5c33b80410839 0x1bd4153845f08d6 0x12d443888b911e6) (w 0x854225853701da 0x7d43238ea301d6 0xb545c9833f153a 0x277c1d683430b7e)) (q (w 0x2ae40de834f0812 0xfec0958995165e 0x5c6cf83b30702 0xf040018af705a2) (w 0x1062878af90616 0x3a8c29b877b07b9 0x277c1a182d503ea 0xfec4ca8b2f069e))) (q (q (w 0x5c6cf83b30782 0xc2c57c800315ee 0x324c54e412b8a1e 0x7142f181ed0aea) (w 0x2d6445f812b1432 0xecc020886110ca 0x10657c800315ee 0x2cba095cfb51539)) (q (w 0x2e7c57c83fb17a2 0x10657c804115ba 0x2bec2bd87c10ef5 0x6f60e2800315ee) (w 0xeb41d782631489 0x32440f68a9d0ff2 0xe0450c81bd0bc6 0x2bdc16880170766))))) (q (q (q (q (w 0x28841e08af90006 0x10602083c70082 0x367c30785e90ea1 0x18040b08180837b) (w 0x4cc3a8416181ba 0x105419087210e4a 0xa3c52d41338736 0x9dc2d241818082)) (q (w 0x4ae0958af683eb 0x134444e42638006 0xe1c1318a4115ba 0x2e3c1918acf01ba) (w 0x60457d8cfd0622 0xc17089951316 0x265213bcbcd116a 0x290450c8add0122))) (q (q (w 0xa62153c18115f6 0x98c4ca8b9f0746 0x1e1c48b803d054e 0x33f457b8acf0b02) (w 0xe641b980031316 0x296c1c48a3f0ebe 0x98e0c08afb0082 0x4ae0018cfd0255)) (q (w 0x2f6c6cf83ff1441 0x2904220853715ba 0x98c2f189950256 0xdcc1c48399147e) (w 0x2bdc0208a5b04ee 0xc4c5818115f6 0x4ae17a80d88083 0x3afa0c0c0e70651)))) (q (q (q (w 0xb7c555426383d6 0x29213bc413082a 0xe7214cc3df0b4e 0x120c38190410992) (w 0x182c2d681a6854f 0x105a16ac7e50bfa 0x25c3dc808703be 0x25e1cc830d0496)) (q (w 0x1722125c30d0495 0x17f41b4860d056e 0x172c30042df8fca 0x106c1f1840e85c3) (w 0xd0e1cc81db082a 0xda607285390799 0x1de2020c04115f1 0xe8e1f180d9081e))) (q (q (w 0x4e4036852d18d5 0x9da036c1db0306 0x1a5213bc8e30ab6 0x166c33a43b388d2) (w 0xf1e1ec860a8783 0x18021e6c5cd0f71 0xe3420a43dd898a 0xa9a20ec1e307b2)) (q (w 0x259c4a842a785ee 0x18342fe87250b76 0x106417b89650b9a 0x109e2d381e307be) (w 0xcfc075821501d9 0x169c18983e70792 0xf262fb8af08627 0xc5c34a82eb0219)))))) (q (q (q (q (q (w 0x8bc40c833f0522 0x1c2d381d71556 0xfac043422f87be 0x3d44f14291857a) (w 0x187a07ac0410a7e 0x1e5218bc5c90b76 0x2c34648859b06a6 0x262c4cd44299432)) (q (w 0x10ee3d0842d809e 0x267219dc5c90675 0x262c6db445f856a 0x11ae3d0811b08cf) (w 0x6c3ad845900c1 0xb1c25c82ab1462 0x2efc858401b8862 0x11ce0708a1908b3))) (q (q (w 0x1654728857d0035 0x29c447a843109e2 0x263c29880bf1312 0x367c2208bdb0c9e) (w 0x36dc53c845b130a 0x104106838308e6 0x1e8423582c9069e 0x6c214845e8037)) (q (w 0x6e09087a1069e 0x4d42ff81c90c19 0x40d205fcc9105d6 0x72634684310d52) (w 0x11de551847389a2 0x10c42688169058d 0x2bc4255800082d3 0x183435b82bd0dde)))) (q (q (q (w 0x16b41758533026a 0x23dc145816915c6 0x233446488370fae 0x1a0c10689d7119e) (w 0x129436541699546 0x275c14e82a1097a 0xb2c14284851c56 0x247448b88371192)) (q (w 0x27f447a8445040e 0xb24106858101de 0xa76341864f0702 0xa745868c9102d1) (w 0xb240f680410c9e 0x6c50c80230702 0x11dc571448f8f42 0x56c58685810046))) (q (q (w 0x114c4a344779432 0x11dc17585331a3e 0xe042478b070a7e 0x10450c90af0046) (w 0x8e0f687a10036 0x13c22f829d08cd 0x8c020801b08b6 0x6e3d081ed009e)) (q (w 0x1e8a011c5910055 0xae00d8a1901ca 0x36da14ecb51144d 0x1e8400d802b14da) (w 0xd43f9401b8242 0x61438881c88057 0x18320e4c581070e 0x16b43f281350522))))) (q (q (q (q (w 0x2cc4149429185d6 0x18342cb82bd06ea 0xbac29980bf026a 0x2fe0ad8c910b5a) (w 0x182c31a82b907e1 0xfbc69242938b92 0xaf621681ec8573 0xc6c46283131489)) (q (w 0x4f4326843117d2 0x19422d867f1706 0xc6e027845f0482 0x266a15ec11b0579) (w 0x79c55443758236 0xd46229835083cf 0x108a15ec2bd0f41 0xaac17980af0422))) (q (q (w 0xc143af83af068e 0x39442be81ab148a 0xb6c2188473020e 0x10434680e11546) (w 0x28644b686e10706 0x49a083c73709a2 0x2b8c51381070b02 0x41e3d080411432)) (q (w 0x4ec075897707ad 0xaae7178786824f 0x260a1ebc4830e05 0x1d7c1eb86070896) (w 0x23740d58a45060a 0x1cdc2d785cd0bde 0x190c3ab833a8357 0x134434684730556)))) (q (q (q (w 0x120c082433b8862 0x12ac261820f0b92 0x6ac19d85630c02 0x3845518451024e) (w 0x1344020868d03ba 0x237483c410595c6 0x11a42e4848312ae 0xcec22886430b9a)) (q (w 0x16042518ae308e6 0xa040648a27020a 0x6c0208383020e 0x286458641058f42) (w 0x28640324105820a 0x41600d8241020a 0x1c943f2802f1ef9 0x39c43878e86805f))) (q (q (w 0x30f479d88e0820f 0x6ae070812787e6 0x232427980c7024d 0x16042368917007a) (w 0x1adc30941278356 0xb443268127020e 0xe0c3468d0914de 0x16b417585330862)) (q (w 0x120c1a883f0820f 0x4d430682910bc2 0x16b4083828103ce 0x143c06b853305d6) (w 0x104586802f1546 0x41400d8a6f0f42 0x25fa017c1ed057a 0xc6c40a8977066a))))))) (q (q (q (q (q (q (w 0x1d445c1853114e2 0x1a344cd8d9f027a 0xaf4017804f08be 0x1e840f6801b0082) (w 0x13c08d82b4805f 0x4163d081ed005e 0x426c18e82010405 0x9cc04380510272)) (q (w 0xa4c2fb85fb0182 0x172412080650b9a 0x78412381d880a3 0x134459a8c0918fa) (w 0xf2414940c18862 0x1734120806500a2 0x2bc457a88c080a3 0x1adc2fb85fb0dde))) (q (q (w 0x30447a80510c1e 0x2a8c16d83630b92 0xb4402086831922 0xe543bf842912da) (w 0xa040828ae318ca 0x9040328a2702b6 0x7b402782b51432 0x14600d802f0f42)) (q (w 0x1446328395017d 0xad450c824100ca 0xbc3d081ed009e 0x1461b4802f8036) (w 0xbc1958a6d0185 0x29b44b5405180a2 0xbc00d824100a2 0xbe10e8de28037)))) (q (q (q (w 0x25a028c98b06e9 0xd344f2409787b2 0x3064c58051017f 0x289a082c5bb1509) (w 0x381c060898b0532 0x31c0aa40c18036 0x26444c482c708e6 0x193c106837d069a)) (q (w 0x41c1a6845e820f 0x105452280d9013a 0x29040e1813f083a 0x78c00181211432) (w 0x353a083c1ed0732 0x10408389e5042e 0x237a060c0c10036 0x6c06083990532))) (q (q (w 0xe6407381ae8183 0x6c0f180c10506 0x41e1ec83648183 0x245c4648cbd0c39) (w 0x29143af8787024f 0xe1c0f4853f020e 0x1444cd820d0d1a 0x4e62c0801b0082)) (q (w 0x7c420b83cd05bd 0xf64186824b1556 0x1c456a415596c6 0x1e1c48b803d1192) (w 0x1d7c1bf8ad50b02 0x19ac3f480d28357 0x6ac33890510036 0x6c0208155148a))))) (q (q (q (q (w 0x2b5409c81150b02 0x3040b289e5161a 0xe1c0718aa281a7 0x344069820d0d1a) (w 0x2c3456a85810272 0x304020816513ca 0x19740ce85fe81a7 0x29b406940e385d6)) (q (w 0x16ec2fd81348273 0x38c2c88585150a 0x4e405f41558a56 0x2d8c14c419d80a2) (w 0x4e400d819d144e 0x18742158036833b 0x1a341068c090ca2 0x44c17581e6806f))) (q (q (w 0x106458383e301b2 0x44e0f482bf059a 0x14e42dd80231291 0x364152402381ca) (w 0x1dc02a41ab8b92 0x1560f485390dce 0x8c02a821b0355 0xdc41681130492)) (q (w 0x6dc29f81410072 0x83419586e701ca 0x6c0f4804113ca 0x266c14e899b0a72) (w 0x67409c8b0d01a6 0xe243f2861a8047 0x3a0411b82dc806f 0x15600d83df0b4e)))) (q (q (q (w 0x1d7c02a86072051 0x289c2d389f7148a 0x6741c38023017e 0x34c09c89e5161a) (w 0x8e00d80410182 0x17242dd85fb0c15 0x2fe12f819a80ab 0x263411e83150681)) (q (w 0xe6420a40c181fe 0x26440f48ac881a7 0xf7c1178ac88227 0xaac2c083988273) (w 0x2b8c55184d10862 0xe3c29c853d15aa 0x104346896504a2 0x72409f414183d6))) (q (q (w 0x29b44c789890c9a 0x1040a0899b08b6 0x1d7c028837d12ca 0x4e406c83d9148a) (w 0x6c01182eb0b9a 0x17c47ba899a8273 0x6c09c8ac903d2 0x55a09cc5cd0046)) (q (w 0x2d8c131414196c6 0x67600d80d90046 0x7b454c86410309 0x324536813d027e) (w 0x11c1cc41ab95c6 0x7a0d7ca6d03da 0x21045d085070ac6 0x85411683390382)))))) (q (q (q (q (q (w 0x25b454380890c6a 0x726120896b060a 0x168422588a30a2d 0x9044b587370392) (w 0x257427c87288393 0x1040e488e1061e 0x6620e4caa30b5e 0x88c3f581b3028a)) (q (w 0x145c62a87bf1156 0x112c01284d90fda 0xa9c3038643044e 0x16bc55181c90502) (w 0x3c44b68a870112 0x9044b583050e6e 0x259409f804715aa 0x1d7c020801b0b9a))) (q (q (w 0x57c0238ad51036 0x98c0d581af027e 0x1794522875f033a 0xf6406c85e70b96) (w 0x25942348041075a 0xbac08880230036 0x66609c81150b9a 0x6762e485f70805)) (q (w 0x133c48a82292119 0x25ac08a8aa3044e 0x3f1c56a819d0482 0x1a34522875f060a) (w 0x25ac57189f90712 0x7ac2f685f10eaa 0x10641b981e31556 0x10412081990826)))) (q (q (q (w 0x6c2e6896505d6 0x93a09cc1390046 0x17344b28139045e 0xe3a09cc0230036) (w 0x4f20ccc1eb0a7a 0x263c4c4897f06c6 0x32433f8a6d1322 0x6aa0cec3ab0332)) (q (w 0x1d7c0ce898b035e 0x364522896504c6 0x6761d583d907c6 0x263c4c48581066d) (w 0x160481941138226 0x7b20d5cacb1532 0x78c08981ab1f8e 0x18ec13084190102))) (q (q (w 0x286452289670c82 0x1d5c3f285bb027a 0xc0ce85fd0c1a 0x32433f8a6d1b3e) (w 0x16ec4b341138756 0x1a5409e85fd0832 0xc08983df045e 0xf8c4b28b4c8227)) (q (w 0x266c00d802301b2 0x8c02081390226 0x5ec0cd419d8036 0x2444427835b04be) (w 0x160400f8787007a 0x1a34182875f01a2 0x3e4229815482f7 0x4fc5b1817b15aa))))) (q (q (q (q (w 0x25b4543826306e6 0x904089806512d6 0x55608a8089148a 0x7c1ad8583017d) (w 0x1d7c41f884110a2 0x6ae051824c817f 0x6ac30040018002 0x181c3218d348357)) (q (w 0x213c0cd8aa3062e 0x62c46489110caa 0x158c2c8801f0f0e 0x2fc19c82150356) (w 0x2d8c346804715aa 0x1cdc1318373027e 0x6740aa8ae301e2 0x2240f5875f060a))) (q (q (w 0xf8c06c8a4512ca 0x25b454383ad07b2 0x6c09c811312d6 0x7e01182410082) (w 0x318c2998ac1094d 0x5560f4841905ee 0x13442c08cbd0555 0x196c062418b8ebe)) (q (w 0x14e407282fd0bfe 0x41c522818b15aa 0x1a340aa8ae30732 0x1064564837305d2) (w 0x44c4cd81e9082a 0x8c020801b0272 0x78c06940c5803e 0x41e00f801b01a7)))) (q (q (q (w 0x105420981d70a35 0x160421885b082ab 0x1644071418b81a2 0x62c55140e38a56) (w 0x27e434680e315aa 0x16ec5228a8506fe 0x18343ab87e50b8e 0x4e408980650b5a)) (q (w 0x8c12080410036 0x41c0628115003e 0x24445aa805481c7 0x158c2c28787150a) (w 0x17f435b84cd0c02 0x8b40e040559546 0x1c8c285850d033b 0x18042e4848b0c1a))) (q (q (w 0x154238859112ce 0x106417b82f50502 0xe24522875f06e6 0x3f6202ac5fd02aa) (w 0x1540eb8aab0a36 0x2b8c07885fd08a2 0x27e4346824112d6 0x11c56a80410036)) (q (w 0x27e41c48a450ebe 0x41c0aa80e315c6 0x44c00f85fd018a 0x8c00d80410272) (w 0x259408f813e803f 0xf7c1f180d90332 0xeac5528a6d15ae 0xf4408f4047961a))))))))) (q (q (q (q (q (q (q (q (w 0x29b456b8d9f01a6 0x11c58683ab154a 0x4f47dc899c808f 0x2b940238427000e) (w 0x29b456b83ab154a 0xbb2023cb0d0192 0x7c02340558b5a 0x7e020801b0046)) (q (w 0x1e4c66986630a01 0x32443ca81bd0047 0x60a023c01f02b6 0x1e52062c59b02c2) (w 0x10540aa85fd0bda 0x5a415a40d39922 0x289c1bd853f069a 0x10452289e5160e))) (q (q (w 0x272c0f683df07b2 0x11c15f8c5b0b36 0x3640f5841b05de 0x7c648815b01a6) (w 0x7c00d839b0036 0x98c06c80d2808f 0x6c00f80470736 0xd2400c8a148037)) (q (w 0xc090820d0386 0x1043d0882900a2 0x70a00fc1ed0036 0x11e58680030762) (w 0x1adc24183790385 0xdc422381a681a7 0x169c3f283e70c56 0x16d430c40e38616)))) (q (q (q (w 0x1f144d687cf029a 0x1b2c47488e711e2 0x41e82c8c4d06f2 0xc0e180f51296) (w 0x2eec48c88871236 0x232448881fd0922 0xa1412c825f122e 0x15cc103891d106e)) (q (w 0xa1c1c1868d0592 0x104106801b0ebe 0x246c32781068227 0x7f45dd8919110e) (w 0x97c48b88c91222 0x247441b828504b2 0x1a341648573040e 0x402083c20d0706))) (q (q (w 0x95c0718a450226 0xb2448e8837050a 0x2eec069820d0706 0x221c34689171192) (w 0x6c2b982071232 0xa8431440e38082 0xde40838c7503a2 0x116c49680210ac2)) (q (w 0xa145dd849101c6 0x246441b88c9110e 0xe0c103891d122e 0x7b400d85730d1a) (w 0x1e84235820d0592 0x11ac0238041003e 0x48402081ed0036 0x289c0018a24803f))))) (q (q (q (q (w 0x28941848a148043 0xd242358003041a 0x1e8400d8041215e 0x11c5a8801e808f) (w 0x8341848988808f 0x104023805108b6 0x291a023c7a10036 0x7c3d080e5177e)) (q (w 0x25ea023c047133a 0x7e00f80470056 0x7c015c34f0f41 0x37403f401f8242) (w 0x1fe2e4826a808f 0x182c3078b9f0d01 0x170453c40e39b3e 0xd4c3d08439020f))) (q (q (w 0x7d43ca4113803e 0x2a8a08fccd30f26 0x1040f68c0d02ca 0x116209cc01b00a2) (w 0x41c09c85e301ca 0x1a0430741078f42 0x238209cc48300fe 0x556001848312ea)) (q (w 0x20dc59d8485074d 0x227c44d85670fb6 0x291427781f3112a 0x418c35b80c72136) (w 0x181c322860f177e 0x8346488139132e 0x6c2d385750082 0x4e60018ae309a2)))) (q (q (q (w 0x1f5c1428b770939 0x10dc21e8205106e 0x3ad446288cf119a 0x55430386451776) (w 0x291433885230a92 0x134409c807d0f22 0x1041068c9115c6 0x1f6001801b0aea)) (q (w 0x251c30785190105 0x169c0018c910906 0x4e62e586fc8107 0x1f6c6048e2b074d) (w 0x112431788db11a6 0x4e430786b70a42 0x15542d2847f091a 0x181c648801b0f1e))) (q (q (w 0x4e606380410c8a 0xd1409c84e30721 0x7cc39484cf16fe 0x20c11e8bbf0642) (w 0xfb41f38215148a 0x143c223849b0206 0x169c185815900fa 0xbc42ba80032162)) (q (w 0xb24648877f03da 0x6c0e28041041a 0x10143d081130702 0x14400f81b70902) (w 0x116200fc10708b6 0x116c00f80e50bba 0x7e090802b020e 0xae2bd83850f11)))))) (q (q (q (q (q (w 0x9044c5834b12d5 0x1f63d08051003e 0x20e0c385b91711 0x41e1b990390c4d) (w 0x305c2688437029d 0xd1412c825f0ad2 0x22fc39d835b0a6a 0x3e640e5884f1142)) (q (w 0x1d7c3ea89111236 0x28244a58a67077e 0xb443418019154a 0x6618283af0656) (w 0x44e0db80091125 0x29640e587e10095 0x302424384091c46 0x356447f88f510ce))) (q (q (w 0x193421884b3096a 0xc3c0898a8b154a 0x1a0c00c8211064a 0x41c027804105a2) (w 0x2c3200cc3af0482 0xd6452280190116 0x6c00f80e10872 0x1040f687a100fa)) (q (w 0x12e0048b828033 0x7b40278019133a 0x663d080410036 0x2a8a027c0e71301) (w 0x84c48c88870966 0xd64522804f161a 0x1a0c3d0801b0fe6 0x41e00c807d0082)))) (q (q (q (w 0x196444384b31311 0xcac3418ccf1232 0xca41ac8a4515a6 0x16bc16f411381ce) (w 0x6408381128273 0x1e8403e80410036 0x13c59181ec8033 0x25ac00d804101c2)) (q (w 0x6600f82410032 0x12e0f6804b09f9 0x12c0738b0b0649 0x1e8400d80410032) (w 0xfd40dc87d48033 0x3944057821104f2 0xf42188c7b050e 0x96c3468347122e))) (q (q (w 0xc143af83af06b6 0x15cc1038911109e 0xd6452284a30706 0x9044b581ed0872) (w 0x3242028481161a 0x14bc132404b8f42 0x255c3a084510462 0x5fc2cf8527150a)) (q (w 0x3fa414585c900b2 0x12b421787f4809f 0x1f140a689bd0aee 0x1f4c027821104f6) (w 0x10240d881cb0372 0xd1c0a1891b01c2 0x232448e883710ce 0x96c12f8259122e))))) (q (q (q (q (w 0x333c488884f06b6 0xebc182875f0d1a 0x1fcc1ac8a450706 0x752027c24112d6) (w 0x17242418abb01c2 0x128c02782791fd2 0x23240708ba10502 0x2444427835b122e)) (q (w 0xc143af868d199e 0x1fcc1ac8a45075e 0x10400d84050902 0x7c12080c912d6) (w 0x12c03e87a10706 0x7c00c80c9161a 0x30c020801b00fa 0x90400c80c900ca))) (q (q (w 0x2f340234019803e 0x643d083530652 0xf5c82084ca8033 0x183c59881ad11ba) (w 0x11e2e4848300fe 0xc9c5f4867b074d 0x227c44d87db1676 0x31c84d835703e6)) (q (w 0x71402090bb0aea 0x101400c807d0702 0xe540238a450902 0x90406480651efa) (w 0x6c00f8c910502 0x4a40f640478946 0x7c06480470097 0x1b8416d80a0808f)))) (q (q (q (w 0x1a0c00c801b02ca 0x1f402382d10082 0x29141d78862809f 0x178c836896b1546) (w 0xb4402781ed01ca 0x7c1208041008e 0x1f41c0801b038a 0x193447e40478032)) (q (w 0x1fe2748b83009f 0x5944b5834b1335 0x11e00f8241008e 0x96c0a3876315d9) (w 0x4c1bb82c3059e 0x1f5418283af06b6 0xbca009c3810ebe 0x2f24104844d0eba))) (q (q (w 0x181c3208f630c2a 0xfa447d40a18d06 0x16bc3f2861307d6 0x2d942e48483148a) (w 0x15ec0e28be90026 0x24743ed8911109e 0x246c45f89171192 0x58a009c68d0056)) (q (w 0x2be0f687f3052e 0x120420282810026 0x2c34120896b0946 0x32403280c30192) (w 0x12d478240138482 0x1b8416d8aa3161a 0xcb41dc80a08193 0x35a050c2d10e6a))))))) (q (q (q (q (q (q (w 0x1b040508a150fa2 0x221c45f8409088a 0x12c446888671192 0x245c48c891b0976) (w 0xab46588911123a 0x2a944a58a670056 0xe040e2864111fa 0x2862ba82d10d06)) (q (w 0x20c19983b70c2d 0x228443388bf0812 0x244448e891b0976 0x285460b802b1756) (w 0x14d40278aa5068a 0x15d4050873b12a6 0xb443418381038a 0xc4c572404f815e))) (q (q (w 0xbc2df8bd102c6 0x3a4447983ad0cb2 0x2674552864d0966 0x1a0c03f81ed0702) (w 0x2204200402f85a2 0x12cc1d689890cb2 0x246443388870812 0x7b4017802b123a)) (q (w 0x3246cf804f00fe 0x11c009868305a2 0x6c0e2801f0082 0x4e00c807d0702) (w 0x66144816706c1 0x176a009c0130f41 0x76c1d084150256 0x2e3c23c8500803f)))) (q (q (q (w 0x215424b802b823e 0x32445958c5b0736 0x21a017c0130036 0x169c4b782d90182) (w 0x13e2f0804787be 0x1f61bd857b1525 0x1b203fc5c70ba5 0xa7c06c809d0072)) (q (w 0x76c07084150836 0xe6c14c8a270436 0x1b601a84388073 0x28a42f180091435) (w 0x38a041c96b142a 0x316c00d80030046 0x21e009839b1922 0xe8c20981d30829))) (q (q (w 0x274017801e813b 0x47a00fc0130736 0x324400d806d14fa 0x7c009839b013a) (w 0xbe53e8012803f 0xbc08f803905e1 0x27428080db003e 0x316c1cd8497010e)) (q (w 0x1043bf8c911656 0x12a00fc0130036 0x1e1c48b88c917d2 0x15ec522868d0ebe) (w 0x24c2518b0d070e 0xe637080030686 0xea40da84d1104d 0x1d4442c81ed068a))))) (q (q (q (q (w 0x2a8c5528d9f0bc6 0x1054095841a80db 0x2b6a04ec1db0732 0x2e7c0f68ae50aea) (w 0x28625a8b0d0bc6 0x213c193896d16d1 0x84413c86b90842 0x244448c85dd0412)) (q (w 0x3e646598e6716ea 0x1d7c3bd857b03da 0x27460280a10012 0x181c42c8a45060a) (w 0x12d439a86410d06 0x1c041873500da 0x7c01c89e30c0e 0x484020801b0026))) (q (q (w 0x24c03e8a448073 0x23dc13e8b070686 0x2a8c58690bd1192 0x6c00f803902ca) (w 0x148a00fc0410026 0xe63c9858d0a5a 0x105420981a10a35 0xf641c683c70c1a)) (q (w 0x367c4cf406d8fca 0x37423c40839336 0x2744e38bf4813b 0xe4280809d90aa) (w 0x2861cd8cd31656 0xcc2098b4b01b1 0xac009839b05ee 0x6c09088550142)))) (q (q (q (w 0x4c1cd8cd31656 0xd34010402b9922 0x2be1a68a268143 0x7c041802b02ca) (w 0xae009839b0532 0x104c20d81df01b1 0x52c26d40838732 0x1514063850f02de)) (q (w 0x30626785050a16 0x1d7c370818b0945 0xbfa06bc3870d1a 0x181c2b3862d0662) (w 0x234442783050e6a 0x1c04255888881b7 0x1adc48d88bf0c06 0x23247f4820901b6))) (q (q (w 0x9448c8327122e 0x1f6c54486430c0e 0x1e1c48881bf123a 0xe1c2bd868d0ebe) (w 0x10142408003161a 0x5f2071c0410dc2 0x1adc68d80e308f6 0x10ac3e380c101b6)) (q (w 0x3fa419386150412 0x10145518643004a 0x245c46489190902 0x2a2439a8911120e) (w 0x1d7c3c3891d0fb6 0xe1c2bd81bf0d1a 0xbdc04180d715aa 0xac586812112d6)))))) (q (q (q (q (q (w 0x181c00f86e108b6 0xc020801b0026 0x282060c0131eb2 0x35e37083990532) (w 0xdac0108d4705a9 0xf644068389061a 0x35c03e8a450fca 0x116c586868d0182)) (q (w 0x6c02086e10006 0x1f6015801f0026 0x259406c81cf0829 0x4841cc808305ea) (w 0x3c240b589908107 0xa6c2ef81ed0d72 0x2419389a30dd6 0x262444388bf096a))) (q (q (w 0x1dec2bd89191236 0x266c4c2892d133a 0x1faa060c6410d06 0xbec3df8347028a) (w 0x84458c8a891346 0x23443ed88870412 0x244448e89191f32 0x1dec2bd875f060a)) (q (w 0x2a1c4b68b0d12d6 0x6fc32086830c0e 0x20c060837b02ca 0x115a060c9e31eb2) (w 0x1b44648a45122e 0x26746cf8683217a 0x237c1a6899b08b6 0x1f406083990532)))) (q (q (q (w 0x6c009801f0056 0x153c3bd406d8082 0x35c0b28b0c81af 0x1f4060836700da) (w 0x6c009801f0056 0x40342e9401f8082 0xf1a015c7250b8e 0xc3c23c406d8fca)) (q (w 0x1c9c04e811f1086 0x182c30783e3132e 0x2a424b80230a02 0x32445958c5b0736) (w 0x7c2e480130036 0x1c0c593839c80fb 0x7c24182f72082 0x4a04ec0130242))) (q (q (w 0x341c36540838106 0x268c73382c50786 0x2a8c16d80c9096a 0x244448c884f110e) (w 0x29143bd875f060a 0x25b44b58b0d180a 0x104341813d10b2 0x212c44588490106)) (q (w 0x1f404e89e306aa 0x4c1fd801b003e 0x3ed455140c1822a 0x4f4586899b070e) (w 0x278c04180c10d06 0x7c00d8041013a 0x21c583407d80fa 0x20e00f80130152))))) (q (q (q (q (w 0x21e58680031611 0x5ca04ec0030201 0x14bc2a88ae30326 0x17f412c890d0b5e) (w 0x2afc1d6836104d6 0x2a8c19384350336 0x10ac04e8ad501ca 0x363c30e87090e2a)) (q (w 0x23241658e2b18ea 0x245c48c884f106e 0x228c3c38911123a 0x29140778cc70ebe) (w 0x24c1c3857b0a7e 0x6c00184830686 0x83400f85c90026 0x306020868d00fa))) (q (q (w 0x2c1c064c5e30385 0x101404180870182 0x2a417840838902 0x2a600f8013010e) (w 0x120c036809d1489 0x14fc03e409d8b92 0x2742a68ad48183 0xc020801b00fa)) (q (w 0x2760548013003e 0x65c02f85510845 0x1f4c0a2835d02e2 0x33c00c87c504b2) (w 0x7f46c782e50e2a 0x20dc4648a890596 0x247448b884f0fb6 0x6fc3c38cc71222)))) (q (q (q (w 0x1d7c060809d0af6 0x120c0368a4502ba 0x1724009801b0006 0x101403e820d003e) (w 0x1dfc041845b0902 0x6602080a90d1a 0x172400c874f160d 0x1f5c6444019803e)) (q (w 0x32142ba8431119a 0x2e7c2f18ae503da 0x47a02fcb0d154a 0x17c648839b005e) (w 0x834009801b042e 0x6434186e100fa 0xd344cf402f8082 0xbc03e801f0b92))) (q (q (w 0x4c1cc829911be 0x32441cd811e805f 0x6437080130036 0x20e3a78b0c80bf) (w 0xbc00f85c900be 0xc3c11d838a805f 0xf8c1f089971086 0xa64280860b0c1e)) (q (w 0xe6c669802318b6 0x4c00d8c911656 0x1f4120801f0b92 0xbc04180190dc2) (w 0x1f8a011c01f0b92 0x96403086cb10d2 0x20dc464828520b2 0x304c48e89170c12)))))))) (q (q (q (q (q (w 0xdf43af8611021e 0x34c258806d148a 0x23d440889a306f2 0x4c0f6857301f6) (w 0x1a0c106801f0b92 0x1dfc03e82cd0c9e 0x6400d80230082 0xbe00983990302)) (q (w 0x16d41248331079d 0x35f41ae8551009a 0x216c21f82670296 0x21ac3ee8831002a) (w 0x1b2c47488e711e2 0xa8402e870f0e2a 0x12a4339861d18ea 0xde4142828b02da))) (q (q (w 0x1f5c42788371192 0x23d425a84bb0962 0x244448e8917105a 0x2d146638cb1024a) (w 0xbc1c3857b0ef6 0x4c1fd801b0046 0x193c341820d003e 0x1f400c82cd0082)) (q (w 0x662a98464802b 0x6e4c58c3d0d61 0x14200fcbf31159 0x9d2011c98b015e) (w 0x26c04f82450cce 0x106c1ec80d9052a 0xbe1748b6313f2 0x2041d2802b0bf9)))) (q (q (q (w 0x142015c047009e 0xbc0904047802a 0x1832026c013002a 0x13e2d685c70b9e) (w 0x13202fc5c70209 0x289a023c047069a 0x544c580470d12 0x85c3d040138026)) (q (w 0x1e8200ac013002e 0x454009801701aa 0x3ebc55140478006 0xc02580030082) (w 0x9a025c0410d1a 0x84438c832901e6 0xa1c21882ab16ee 0x1a3424084050946))) (q (q (w 0x426c3988917007a 0x1e14488804b1372 0xe1c020857b0eb2 0xff40238087002a) (w 0xc00980170f42 0x21bc7c58a44804f 0x2e84751838903aa 0x426c0138ad502ae)) (q (w 0x1e841fe804b1372 0x24445cc8003002e 0x4c2bd87590f0a 0x540238087070e) (w 0x12e0918aa2804f 0x4c026c0410006 0x4c0d4804080c3 0x1b41e58a4480db))))) (q (q (q (q (w 0x7440308ad501ca 0x14fc165861d198e 0x12042028027041a 0x1a3400180170f42) (w 0x247441b8911109e 0x1d643c289171192 0xe1c00980410af6 0x9e00a8047010e)) (q (w 0x12e009804b0081 0x128c19785b71039 0x1c540258ad501ca 0x14fc736861d0e12) (w 0x25ac0108241041a 0x228446488bf004e 0x1e1448889171236 0x1a343ac83870af6))) (q (q (w 0xc00a8047010e 0x2c1a00ac0130082 0x168a00ac015025a 0x163400180390eda) (w 0xfe403c81ee804f 0xcc2099063033e 0xc1fe806505ee 0x5c3d0839b004e)) (q (w 0x2e540104027810e 0x9c01cc34d0067 0x5c3d080870736 0x9e00a845b0026) (w 0x55c56a818f0081 0x2f2023c0030732 0x245c46480471372 0xff40ab8ad508c2)))) (q (w 0x1d64020868d0006 0x5c3d08399004e 0xc1407940478026 0x12042028a4502ba) (w 0x134013404b8e62 0x26c0470026 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,549710665930983145583636783200),(1,2040049),(2,132507057758304),(3,106115154387097),(4,4612194980717128228937),(6,128657491853459),(7,128657491853475),(8,37782916774054981961932820),(9,1867902),(10,1026904835196985389),(11,1040449),(12,619044377436087556347928756327),(13,2072620),(14,2576175538829464432596203228962822),(15,846769099795275816),(16,12214730806),(17,12214173737),(18,257522057164194992526507319301),(19,8892357532420282261549),(20,2341888160740338342571292568035741725359508743705141051398),(21,4888538616765945425672120610644065),(23,106114214510636),(24,126038965866607536123387924),(25,12617383990),(26,12684951592),(27,869299194237894782),(28,103361609539609),(30,3449173),(31,37783433354953238615048212),(32,1867876),(35,72846192851535506931253276),(37,562188345865755700279247050835249527406596),(38,72846192851535509615648796),(39,120410953203838),(40,360472),(41,8892402597007683944544),(42,1126018117094326368),(43,11275534473),(47,138005353955454),(50,16644497448),(51,112159850864669),(52,112159648751645),(53,945881095376780154737839562781),(55,21103685198273035725521273528028381229),(56,881516075815929504059232002089),(57,8412706208291262996684),(58,7969961822626277384344),(61,14430150809),(63,9261269945377446936673),(66,945892580172179116144766713887),(67,16912449648),(69,9150148072642544672853),(71,118210252169363),(72,12544348967910376710169),(73,132504104689817),(74,63477776521384770808555773746424774662),(75,869297540875780124),(76,126940162754778232313184264),(80,100063074656281),(82,1107991623957446839),(85,72844274606351017906864224),(86,1052278654104520846009797214243),(87,136351655993369),(88,14757800630218742456341),(90,314473646385435442063948152894),(91,4990022472863264961743147561582738),(92,35666521727384797571129363),(94,136352059637788),(95,423332034975874144400898003989900285837318),(97,136352328237208),(98,626460530957835909031850147868),(100,1135044011402403952),(101,1531274456545304595),(102,16644497577),(106,139104865493016),(108,106115691053182),(110,10000424988),(112,10268876828),(115,14295408668),(116,954846693886672925),(118,124825428261896389149376534),(122,131956697530473),(123,10256777031044749778962),(124,968391031161602144),(132,7969961829223414095968),(133,12987016787981905403921),(134,963857191877664914),(136,963870386419859607),(139,7140255034235639892578951104208921),(140,279805582444985181619504914457),(141,1253420),(142,4686035998007800537113),(144,1376296),(147,115159334389799929967714340),(151,14093884494344469831742),(152,10805747849),(153,1139547607875960928),(154,1126030763155767392),(155,38388006895679899315707929),(156,72542559786405306341245023),(158,2039910),(159,106114684026908),(160,136353737613356),(164,103366307266588),(168,7121235933955757695031),(169,133711428365661822900557185030),(171,16644743356),(173,16980516960),(174,1135043458021957677),(175,981886983952621597),(178,2039934),(187,11342758040),(188,14227611673),(189,11419107844987176986677204507670548527900210102278),(194,309521885896220992542704246813),(196,132504104689760),(197,2535603290470768190524463371231257),(198,571706447886264819356705744076620458672132),(200,945881095376874730880709836831),(202,1062952877965000748),(206,9150544420200508465254),(209,136352395354236),(210,28683385896014485334305478462007980086843393835014),(219,1253523),(224,136353737359509),(225,138554572963952),(227,106390084321065884673318929),(230,945881095376874730880709836847),(232,13134563722822712401956),(235,106113677910112),(240,1531273906789842973),(241,106113677393948),(242,16711983200),(244,106113677860960),(246,1736788),(247,5940563244048148340765),(251,1878069770600275997),(252,37178638381229100755107862),(253,1139516821348753504),(254,68628616563011850228200275941207121955),(255,943385267948470857198757126164),(258,15237474508084322050083),(267,12953264156),(268,37783101264007119117721625),(271,4259615215970149929739173861203024712002945030),(274,567611759402317255618930728526929690042374),(277,138552760828028),(281,100616656707686),(283,100616522457190),(284,1135024217039265916),(286,783718705347706983),(287,819750800901554279),(289,99139185734528023141212233),(290,869288197913411628),(295,869295345208918142),(297,963858841145106578),(305,869298093518102624),(308,1108014715043799218),(310,1925026924959332588467635950596960167104655222346650533892),(311,1058443780712374435),(312,2535581006340987691637493727600681),(313,1053944579064422445),(315,869298094457225260),(318,111225787599524400567001129),(319,111225344864159680141041701),(320,16107511920),(326,314474553079800153035560886345),(327,16980582593),(330,1062954528037675052),(332,106115490046078),(337,108203214755541699262930991),(340,2535603288355037357259617449910313),(341,309521886043754412736338493500),(344,76170222414210515675701345),(345,94019519832167),(347,131957435752551),(348,968374537145278590),(352,742796666782232786991896141860),(357,742796666782169733297973993489),(362,8781505965829687066721),(363,8892199941621522047072),(365,136355549839465),(366,136353737531554),(368,72241435226220261983371360),(369,2531777677338124308798000946274002752234191408480288808966),(370,1393934065102628239501694128520255545387679750),(372,106114751733804),(373,122609975935072),(376,16107143280),(380,106115691405456),(384,1062952328208990252),(385,7261711762037355160627880752193637),(387,14227767340),(396,111225344855152481691607057),(399,314474553079782138634568048681),(414,104465886920854),(418,119307279974472),(419,37782916638933249178353690),(431,11585001168741595570202),(436,125358621007968),(438,1805968741356404742),(439,85837312243827926678839308),(457,1085480223360024672),(459,12683935772),(460,12953559068),(463,1080980471754727536),(464,139101174472732),(466,1126030761679839358),(468,16711630906),(469,136903627096160),(473,9224358431288323981408),(474,15053106174029839482925),(477,314470926117851349312487424073),(478,38388006967746293205008432),(480,1139540461049610268),(490,990910129817288800),(492,106115691405438),(493,532372554610990411323010080871),(494,8191345273355742879840),(495,106115691372670),(496,106115691307134),(497,106115691176062),(498,16711024680),(507,12544240887016878350356),(508,7047494005754975993983),(510,11275206696),(511,5050847392154008475297466890510381),(514,917571),(515,52174774864004437486456014873999548422),(519,132504104607902),(527,15385147554160458309652),(530,13221773458),(541,105563317510188),(544,136905708183648),(547,118210252169369),(550,487303126885849986572636982142785829486598),(551,4686035998007800537148),(552,1753287),(553,1630311),(554,16174809215),(557,10201464856),(559,83571205996568),(560,14020088513050138386517),(561,135254897287346),(562,75566940604991156847100007),(564,122610244370528),(566,14020088508101261893661),(567,1076488965479981159),(570,1085473625686335584),(574,8634067138275356352716),(576,917511),(580,126941195970631135958433804),(585,8744783632614144270549),(591,15369257106),(592,16980599013),(593,917576),(603,94905362591999278646140963),(607,12396716465226405969936),(609,132505178579040),(612,132505178087520),(619,484582861833043451326195039580858118881284),(627,1825605051164074658084740332044292),(629,139102919336032),(635,125908645748947),(637,116012168552597),(640,8855504637150434525229),(646,135253219131494),(649,963887429118500950),(655,1080961228623568941),(656,999917878962077846),(658,8449581680390569566304),(661,119311441764448),(665,119311441272928),(667,136903762026592),(669,131948442607657),(671,15301681193),(672,72844901867707118069547104),(674,1117012018962038881),(675,1117012018827821153),(677,14093884494345342296155),(678,14295769116),(686,136350851711122),(687,14295441504),(693,114856106896296230150176813),(694,3501389877225516240667385718849260093448437764),(696,127243943961394303509946423),(700,5030567476263087402193971308847142),(706,121510733455456),(707,132507057823962),(711,131953610391664),(712,121510330736736),(713,108202919607636519910039593),(716,38386973855493776128344084),(717,139103052759068),(718,108202919603130170765549609),(723,16577388670),(724,38388006967746290386395181),(726,16577650814),(733,16846250110),(737,9076770979995399643159),(738,41875712434690836292000632142438039581),(739,16846119038),(742,122606217838688),(744,135805726613630),(746,1004422574275289185),(747,132507192090750),(752,132507191599230),(753,16711852185),(754,138003676127358),(755,135804652871806),(758,122610378874976),(760,122610110439520),(761,122609573568608),(766,130856783429758),(767,999920078052130912),(768,999920077515260000),(770,8892321554207039815776),(773,1126035162746306686),(774,1126035161672564862),(775,1126035162746568830),(796,117102283800604),(797,1080995317913337959),(798,114855811739377254204440621),(799,100067035111527),(809,16712130662),(811,619044377436087555242175815776),(815,34155881083312061513179161),(816,15495773987504701005869),(820,1745043),(821,132504104607788),(822,9076856545638199115939),(823,864759305693036608),(834,14020088508100255383581),(839,1085459875615703065),(843,83570400354345),(849,132507057823788),(851,106114214592556),(853,16577388646),(854,14093884498192760496190),(855,16577650790),(868,12953468972),(882,38388006967746290587639849),(889,106115691372688),(902,309521885859327508242703425577),(909,136903493345376),(915,137455464013971),(924,999917878962176150),(925,16711876710),(944,14093884494345543704638),(976,1572928),(990,277330608654923735874344075280),(991,14499438098204019703812),(994,14647012050793696116740),(995,14794586003383372529668),(997,127241951433774327643832325),(1003,3514709),(1004,1751925545827958790),(1005,3547421),(1011,3350797),(1013,1765436344710070278),(1015,1711437685778513980),(1023,3350807),(1026,2576175533992248354471762892849160),(1030,132504104689847),(1035,94905362591999278646181930),(1037,117108324352147),(1041,15385134061506068627506),(1050,12953223212),(1051,3547437),(1052,15532708014095745040434),(1054,3383607),(1056,3449143),(1059,3547447),(1063,3383611),(1064,3416379),(1066,16980123811),(1067,3547451),(1068,1581243),(1070,76473782489601626668154976),(1071,12986944723789992402969),(1083,3481929),(1084,3514697),(1087,1783483732595408962),(1089,3481959),(1091,3481969),(1092,12987070831176628543513),(1097,10872832072),(1099,14093884496543493054526),(1100,16107044960),(1104,3383639),(1110,92369849565224),(1111,14497259668),(1113,14295523481),(1119,3514721),(1121,139102986444987),(1124,3449189),(1128,3383655),(1130,38387564200851425773183014),(1135,106115086336028),(1136,16644325522),(1138,138549337931900),(1141,106112804552732),(1143,136903627563161),(1152,302088503152122026567353647124),(1154,139103993077804),(1155,124826203092707527279206455),(1156,990909026882715794),(1161,7932969247040450445456),(1175,100616656568422),(1184,102265454215226),(1186,963870936511217766),(1198,1335444),(1201,1080995318114664551),(1202,106114751733918),(1205,16643440680),(1209,14020556928094456201308),(1214,139103993372860),(1221,2039852),(1244,1085473624411103334),(1262,74355948493302104469954663),(1264,869297544701984870),(1265,16107044904),(1269,11585127268431583174698),(1270,37782916742528134296084505),(1274,131948911976473),(1276,106115624149036),(1278,309519165813086324480763338793),(1282,1085498363892539489),(1284,1135023660840230984),(1286,136346489118761),(1287,20771662138204163540961468759979401222),(1289,2040037),(1291,1139547059932069932),(1292,16711360608),(1303,136350314700828),(1312,16711868512),(1314,1523770),(1317,2072634),(1318,1876180),(1320,136903627808870),(1323,591773122211789248687122120752),(1326,262473817026188621641226010630),(1333,135253218680934),(1334,136903492878432),(1346,136355147104460),(1348,703177749821822151431014260755),(1350,132506520862933),(1365,106114550341728),(1366,869298093987897481),(1374,869299194304995424),(1378,139104396026049),(1379,869298094457823328),(1382,139104865493145),(1402,1139547060871864416),(1407,38001785854938632127520884891489758946540116213780),(1413,1466433),(1415,114852638899389978756218925),(1417,869299193499730016),(1420,108203030288100962167349295),(1421,886468435086361993005005873190),(1422,117659958960231),(1428,16980566209),(1429,139105000063169),(1448,14295687321),(1452,3416445),(1453,12550570028),(1457,12953559084),(1462,1117010917840052386),(1463,14020097521898190503981),(1472,115758447680766126273667110),(1477,12987079838376689066016),(1479,14295728275),(1480,117110606282905),(1484,3383679),(1491,968391031162069145),(1502,38387564223370526038818852),(1503,1499284),(1505,4685981958111478079561),(1510,1540259),(1512,16711868629),(1514,12617801876),(1524,13134568225872584286281),(1529,12617719955),(1533,1711437685778645052),(1537,16980123826),(1542,34155881083312061513310249),(1566,2031795),(1570,38388006945223344514359351),(1576,125908645748914),(1577,100609542119447),(1578,2109625644049131916409294293352470),(1581,139104999932097),(1591,1085497266528592041),(1594,13134568226422339739683),(1610,15369609357),(1612,139102248345788),(1615,108203546837467422882717769),(1617,14020088513050473963580),(1630,136346220535877),(1635,309517654655852345188011106340),(1641,139104999809212),(1645,14020097521897922068509),(1647,13208400238713586335751),(1653,124825649627337670324174870),(1680,37783433282889047305846804),(1684,1053968221517553861),(1688,137455463973027),(1703,136349642842153),(1710,14093884496544566927422),(1713,2039991),(1722,14093884491596093177915),(1724,99135754595085519187116040),(1731,1053962173263822902),(1732,963857191877664917),(1743,16712130686),(1745,16710697014),(1755,136349642924073),(1757,16644538422),(1759,14093884496544566927454),(1760,14094172729670101811310),(1763,16912932988),(1771,124826276785104381853261853),(1773,16980123831),(1777,12617965716),(1779,12987079838376621940768),(1795,106115556016156),(1805,102262970490925),(1810,1711436583582261277),(1820,127246378976657376568582212),(1821,2535603290470878902517952183566344),(1827,10331000857603021651976),(1828,37783433354953238614933524),(1856,135252682399910),(1867,1135009372893569078),(1880,35666780080896418228256788),(1899,819742003801809045),(1914,309521886228262383120697229360),(1917,111225861386506744732852297),(1918,2576145827663652890332513010057222),(1930,314473646569853338256736239648),(1931,132504104542374),(1937,11745296521),(1943,1121517267924459668),(1945,12987079838376621506589),(1951,1139547061073256666),(1961,11437553315291882373142),(1964,1581114),(1965,117660361891926),(1966,13208440776058035019814),(1969,13134644792563942072356),(1976,14093884491596093153335),(1989,14093884482798926389303),(1994,1661896990164615260),(1995,309517654213058424327385866260),(1996,37783433377474536360345636),(2018,12544240880419607224340),(2019,309521886043731894736724926489),(2031,552159645417589399154955108384),(2036,13134568225872584187940),(2049,309519165554746328059786534937),(2050,16175161573),(2076,12617998484),(2085,107599010140684363212816420),(2088,1135043461647204461),(2097,2072763),(2107,38388006967746290453422121),(2125,136350314733717),(2141,2031764),(2142,13134644787066249257001),(2149,97867676278827),(2156,172879561212315112242957625037848582643718)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478501 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1860738de30141 0xe64023804d15aa 0x5422d80170f42 0x2b2023c0130006) (w 0x1f143ec820904ba 0x12fc3de888f111a 0xfdc38a805d00b6 0x379c06580850022)) (q (w 0x27b40c5836f10be 0x1a34240840501a2 0x5422d81bf0eb2 0x24445cc89190af6) (w 0x245c01e891d0fb6 0xe1c5b7891b117e 0x1cc40208027008e 0x2c448340118026))) (q (q (w 0x33c02587c70c0e 0x4bc20384b702ea 0xe2452283c51512 0x1cc40088ad502ae) (w 0x101400b87a112d6 0x6fc3bf80030902 0x5422d81370af6 0x1f6c4888b99109e)) (q (w 0x11c1c38b6f123a 0x460208013004e 0xf4001868d00e1 0xe1c5b789171192) (w 0x12e2bd80410026 0x5422d834d0021 0x1efc16087ea809b 0x1ac54482e5019e)))) (q (q (q (w 0x213c2bd81bf03fa 0x23243ed89111732 0x1a3410682cb122e 0xe1c5b7891d106e) (w 0x70202dc0410026 0xe244f09039046e 0x134010805b148a 0x44386804b15aa)) (q (w 0x1d6402383870af6 0x1e840208003004e 0x12042028013002e 0x70a008c01508b6) (w 0xe64178877f00c2 0x1e844f1801508b6 0x9e0088013002e 0x21c1cd89f50065))) (q (q (w 0x4400980170f42 0x2972019c01508b6 0x5bc4028f330166 0x1240e88c750c3a) (w 0x22fc25180f5018e 0xe2481c87db1192 0x291448e89171236 0xe1c2bd805b19b6)) (q (w 0x9c0df80330d1a 0x444f18281041a 0x1014240801508b6 0x4c02080170f42) (w 0x384073898e8023 0xdec27389ea802b 0x286401c845a804f 0xe6c0ad8b0713c6))))) (q (q (q (q (w 0x4c00b866f010e 0x134415540338022 0x11e22a80128073 0x14cc09d80fd11c1) (w 0xe4571404ba136 0x23245f489b90096 0x10c42c08b0f122e 0x4c3ac80410d1a)) (q (w 0x1dfc049815d03d2 0xb5c1cc80030066 0x2b5201cc0110946 0xc01c804b86d2) (w 0x49c58740398022 0x574009868d0b02 0x104106877f0126 0xc01981210a7e))) (q (q (w 0x266c0258039042e 0xe600880470006 0x482025c2f7027d 0x12c347404d869a) (w 0x12e0088039008e 0x1a3402583870315 0x4c01987590082 0x15aa02dc4a30072)) (q (w 0x2b8c42783d51222 0x10ac21784d70ada 0x20e47f486150412 0xf140c6806f1192) (w 0x55c0c48a45060a 0x1a34008824112d6 0x120420280470eb2 0xe1c001805b15aa)))) (q (q (q (w 0x190c01280130e5a 0xcc25186070072 0xe4a02ec04b0082 0xf540398109081e) (w 0x2972030c52b09ba 0x35e42ce80b90d8a 0x8140308ae30896 0x20344688879148a)) (q (w 0x231446685630ade 0x12485e870d0042 0x190c02e8121069a 0x1d6402086070e5a) (w 0x4402380390026 0x16c56a84a30902 0xcc02583870006 0x26e40e090ba80bb))) (q (q (w 0x103c38240618006 0x1cc30284c303ae 0x3a02036c52b0926 0x15b401083ad046e) (w 0xc3c1348a45069a 0x10bc21a85090382 0x213c464861d0856 0x2a143048911122e)) (q (w 0x16441548787198e 0x1abc03685630b0a 0x1d64346852b09ba 0x120420280390026) (w 0xcc02583870946 0x48429f8041041a 0x16c56a805d00c2 0xce00880470006)))))) (q (q (q (q (q (w 0x454025c94505b9 0xe4019834d0042 0x2b5402e80610242 0xce023800300b6) (w 0x4601980111131 0x2f2019c0d51619 0x31201cc399179a 0x152c17140478932)) (q (w 0x36fc58c86ed0dd6 0x1afc30386411ec6 0x443ac80410d06 0x23244888b9911a2) (w 0x1cc448c8887122e 0x9fc5fd405b8026 0x16cc014405d9ec6 0x23cc488805c8053))) (q (q (w 0x4c35f8683118a 0x17602080110c82 0x88441188830899 0x235405a8923124e) (w 0x1d9439886831aea 0x190430383050026 0x15b2030c0410022 0x55a036c43d086e)) (q (w 0xabc1fc406f8736 0x7a40fd841b0a3e 0xec3e540718736 0x5ec2038211087a) (w 0x213c48b83c504da 0x328c48e87db1222 0x1d640088041070e 0xee06885810026)))) (q (q (q (w 0xf1446a802d00c1 0xb602080110026 0x10401c865f0065 0x4c00b87a10022) (w 0x1222030cad51546 0x262039c57f095e 0x6ec16980450972 0xd6c12f8073034a)) (q (w 0x1d94182837b080e 0xeb471c8a4510a6 0xcc1318abd05f2 0x25ac03080390736) (w 0x5c3d0868313ca 0xb6c4b68a870026 0x2b5421880110dc2 0xce58680411546))) (q (q (w 0xcac6a7906300e1 0x90400b87a10dc2 0x1045518013181a 0xcc1cd8dbb0022) (w 0x4c00b87a1161a 0xe43d0403395aa 0xb6c0c28013002e 0xcc00987590dc2)) (q (w 0x1040088aa315aa 0x11664c80468067 0x4c00b806f0f41 0x412a023c033161a) (w 0x87c52e8ef504f2 0x6440e681470296 0xd1c1ad84b70ec2 0xc144278b991192))))) (q (q (q (q (w 0x29144888917078a 0xe41b9838917f6 0x1a0c4b5873102ae 0x25b454380170f42) (w 0xcc55186e105b6 0x4c02387590082 0x2e446a740618022 0x5c3d08389061a)) (q (w 0x2a1c00e8a450066 0x104023806112da 0xe246dd80130022 0x11c030801d148a) (w 0x440208a8712da 0x7600980170f42 0x1e543b680450a01 0x166c1d083c11186))) (q (q (w 0x1e8400886e103c6 0x292a019c013002e 0x299c54b813d005a 0x4a016c01d154a) (w 0x10400886830776 0x4400e84b5027a 0x1140168da2808b 0x224a016c01d03da)) (q (w 0x2a941cd8855171e 0x21542898328808b 0x1145e182b10736 0x74016801117a2) (w 0x4f400980170f42 0x1984036402d803a 0xc142b8890110a6 0x418c50a8a450eca)))) (q (q (q (w 0x4cc0688ac7075a 0x2a64019839b09a2 0x44552894b14ce 0x181c50c845f1482) (w 0x5c3d0802d027a 0x7b402081210026 0x15fc0134047803a 0x13d450e8a4509aa)) (q (w 0x9456390631f8a 0xcc1cd81e101a2 0x2564539884f0fae 0x46446288cd15ca) (w 0x7b4023843117d2 0x286422f8a410d06 0xb409e86410c0e 0x48400980170f42))) (q (q (w 0x960208011003a 0x215c10a90cb13d5 0xc141e288db18aa 0x291464f844b01e2) (w 0x2b94514837311ca 0x1c7442e822b0472 0x1c6c33487210e3e 0x9429b8441008a)) (q (w 0x4f422f86070c82 0x1040168a411432 0x5c3d0801d0022 0x2541a240258026) (w 0xf140144027822a 0xdf462283050076 0x1cc44888b99109e 0x118448d88bf038e))))))) (q (q (q (q (q (q (w 0x10434180130eb2 0x26240658f590022 0x16c39d8085004e 0x7400b87a10e62) (w 0x24445cc8a671296 0x246c45f8917007a 0x4c012875908c2 0x9e02080110d06)) (q (w 0x24bc119851d0a19 0xeb454c8d5d0e76 0xc2c4c48303022e 0x9c50a873f000e) (w 0x23445cc803d117e 0x244448b891b1142 0x1a0c54b8a0908c2 0x7400b87a10082))) (q (q (w 0x943ac877f0242 0x7b2013c0110026 0x4402080270012 0x4dc31c4009804a) (w 0x178c4c48a9907fe 0x194c5354027802e 0x193425a8efb0dd6 0x1a0c5e88451004e)) (q (w 0x2431e8919110e 0x44009801d002e 0x2a62013c041004a 0xeb43568d5d14a2) (w 0x285439f830b0606 0xa600987590082 0x9c0148efb0279 0x24644688b99110e)))) (q (q (q (w 0x1a0c004863d1222 0x104090801d002e 0x260088013004a 0x16a410482d302a5) (w 0xdcc5228f99077a 0xa8c0cb8abd10b2 0x3d746ae8dbf075a 0x1744688b9919be)) (q (w 0x4f430386410e5a 0x48401287590012 0x5c3d080110082 0x4f2004c01d0026) (w 0x1041068683177a 0x4c0088009059a 0xd344c44009803a 0x2fcc42a88928023))) (q (q (w 0x2408d401d8736 0x2c34004801a804b 0xc8200dc0091316 0x114c2a38b6300ea) (w 0x19400b87a10012 0x266c00d811d15c6 0x9e0098ad5004a 0x4c439c81511fbd)) (q (w 0x3a427280bb0a8e 0x26e43538a2f037e 0x1d644f18027106a 0x5c3d0800905d2) (w 0x47457187310ae6 0x944cd801b12d6 0x2b54045801315aa 0x244c5801b0082))))) (q (q (q (q (w 0x262c0a040278242 0x5c00487a10053 0x5c3d0402d8026 0x27e414a841a8067) (w 0x2433882e916c6 0xee00980170f42 0x2c344828af5142d 0x1e02022c98b16c6)) (q (w 0x62401d89e303fe 0x1044f2899b01a2 0x4c3ac80170f42 0x2d8c13b40478b02) (w 0x1e84004834d144e 0x4c012899b002e 0x1e84174813e80b7 0x27940048013002e))) (q (q (w 0xfe4208405d80b6 0x19c0d8807900ee 0x65402c849902ea 0x1f6c4f58257048a) (w 0x1e1c488891d109e 0x11c2c08a4506fe 0xec41a80c700ba 0x279403282e916c6)) (q (w 0x243ac805b12d6 0x9400980170f42 0x5c3d08009008a 0xc1c004898b0026) (w 0x9c00bc009005a 0x266c057802789d2 0x24475403b804a 0x1a2c21b8e48808b)))) (q (q (q (w 0x5c00987590082 0x1145e68a2e808f 0x3a02022c0091c0e 0xc2c3798913046a) (w 0x32f472440598e96 0x3bf46e0405b8ce2 0x2d8c042810b014a 0x1c2c26988bb1246)) (q (w 0x4144327803f044a 0x1d643bf8009160e 0x11c4b68a87004e 0x1664571803b0e96) (w 0x3442b98041037e 0x266c00b8013008a 0x16c180403f804a 0xdfc52283d3011e))) (q (q (w 0x6fc2cc8ae30eb2 0x11406885730082 0x944cd80170026 0x2401f866b0076) (w 0x1f9c21e80628077 0x13d404684bf1122 0x1f6c01e885f06de 0x107c48e89171176)) (q (w 0x1b8401d8a0f0f0a 0x1140688047007e 0x24543896d1336 0x15cc00987590082) (w 0x10ec0128027002e 0x244c58009004a 0x10c22e40138036 0x240168306802f)))))) (q (q (q (q (q (w 0x6740bb40098026 0x4544f28c3d064a 0x2e3c5ea89408027 0x25ca00dc0e716b6) (w 0x1d7c48484250ac6 0x39c5ea8b8f0036 0x1884004401b8012 0x4e0578012804b)) (q (w 0x2200dc3970035 0x257424f4027a00a 0xb600480e5036e 0x6a009c0131336) (w 0x171c1d9401b96b2 0xf635180088077 0x2201fc6230011 0x1a8400440418886))) (q (q (w 0x11631280088087 0x22023ca130011 0x3254004405b9e7e 0x186694800880bb) (w 0x22031c4f70011 0xc40044067949a 0x1b654680088063 0x22037cac50011)) (q (w 0x25f400440718942 0x1d62c3800880e7 0x2203ecc510011 0x1494004408383ca) (w 0x216403c82728013 0x8dc101866d00b2 0x1b2435584dd05ba 0x4c5a8804b0616)))) (q (q (q (w 0x29846db896a8097 0x4c0258b510656 0x2f3400f4013827a 0x4c033401f806a) (w 0x9f43438f948027 0x10ac3388e3a806b 0x2c1a025c045004a 0x10cc00b408584e2)) (q (w 0x13ac02d8b2a802f 0xe64190408b80e2 0x10ac022408d8616 0xc4406e83228127) (w 0x2667b88012812b 0xdb41da820b0595 0x1fec3fe87ff0f7e 0xd740e6814701ee))) (q (q (w 0x375c41b8f5300d6 0x20f44278b99040a 0x1fbc1e28911123a 0x86c39a875f0af6) (w 0x11ba035c013060a 0x1a1c7cb409b8576 0x21640178a45070e 0xf6c5b6409d8b02)) (q (w 0x11ec00c409f8026 0x1c01540198026 0xfa015c01307be 0xb82050c07500c2) (w 0x13246378703000a 0x1c02054c2f701b2 0x221c77d40438086 0x314c44b40ad9232))))) (q (q (q (q (w 0x23445cc8b1b0a2e 0x4c22585b71142 0x1fe03f85fc815f 0xe645e680951125) (w 0x2640fb8922812b 0x128c04a88591466 0x41dc2514095942a 0xca407380668163)) (q (w 0x3c5c45640b38732 0x1b240ca83110c7e 0x2d8c01e866b179a 0x4364444403d8026) (w 0x22fc49289eb039a 0x20fc422884110a2 0xf1478a8305070e 0x6fc39687590af6))) (q (q (w 0x1c8403e40b58026 0x14842a380630a52 0x16bc05a8f5301d6 0x29142bc83c51e2a) (w 0x114c42c8f17042a 0x6fc2bd87590e5a 0x116c0098a8712da 0x278c01e81210042)) (q (w 0xf6059809507ca 0x20d4188802901d1 0x2b2031c0b30d92 0xf4031846d0d0e) (w 0x4c04a80b30af6 0x19c4598424807b 0xf4031c1b7008a 0xf434b8148807b)))) (q (q (q (w 0x6c0f640ad8732 0x19c477d828d11ea 0x3cba00dc013004a 0x266c4c8898f002a) (w 0x237c01a834d0ac6 0x2f0c00d8687051a 0x25401e8759015a 0xd3402840158026)) (q (w 0x2b634b80208037 0x8c01e40b5807a 0x2ee1c389fc8047 0x15ec05a84b50046) (w 0x25401e864b002a 0x8e10b80158026 0x86c2db8b811f15 0x1ec57140b58026))) (q (q (w 0x1ec0358ad480f7 0x45442c8a45016a 0x322035c11b070e 0x1204010806b0006) (w 0x8c00a877f080a 0xe1c1388095007a 0x54011857b0236 0x4c04a803d0c96)) (q (w 0x8e0418038802b 0x26c0094039802a 0x9c78b82f700a6 0xf600a89e30242) (w 0x1a1c12f83190349 0x38943428ad50052 0x215c5ac888713d6 0x191c4958923124e)))))))) (q (q (q (q (q (q (q (w 0x2a1c182837f0132 0x29145518a2712da 0x1d6401e88590106 0x18c0098039002a) (w 0x19a01cc0ad0053 0x5601c80150abe 0x4c37283c51eb1 0xe601480150036)) (q (w 0x237c4c58387063d 0x543248039144e 0x163a00ac0130052 0x18c00a808700de) (w 0xe60238aa28053 0xf600a80471619 0x19c401e80711655 0x26449388871df6))) (q (q (w 0xe442c8a450052 0x22c58640298026 0xa600a80290106 0xa4513828f1451) (w 0x2ab41944015802a 0xa420680a88053 0x2c4a014c2f704aa 0xbdc12a80291e46)) (q (w 0xe616a836a8053 0x36201ec0931af1 0x14a2029cabd04c6 0x1c8c1f183251dae) (w 0x114c09a85fd0e4a 0x4c00a85ad05d6 0x18ec0408ed680d7 0x1c8c2dd83250a52)))) (q (q (q (w 0x542d684530e4a 0x2ca400c407b8026 0x316c0398cd31b0e 0x1ce038839b00de) (w 0x171c2f08d31047d 0x3c5c17b80a1140a 0x137400a85ad004e 0x174420c40838026)) (q (w 0x137c45781311a62 0x20c05085450b8e 0x8fc12a8027008e 0x5417b8a050bc2) (w 0x278c03380131e2e 0xbc4cd8aa32006 0x2914059837f008e 0x9e00a812110b2))) (q (q (w 0x9a041c45b069a 0x6c01340118022 0x192400884b50176 0x15342bd801b8106) (w 0x12a043c013004e 0x25c0248a450ebe 0x4c325801500a2 0xc341ec80388097)) (q (w 0x23442c98a450d6e 0x23cc3ab870f0ebe 0x12d4025827d006a 0xe64008864b0106) (w 0x7b42b98027002a 0x15cc00d8013010e 0x4c013808703da 0x16c39080188023))))) (q (q (q (q (w 0x1bc5958c5b1806 0x540238b0d00e2 0x8c008c0110033 0xa41a683fc8037) (w 0x266c00a80110dc2 0x133c39380b68047 0x34402a809d07c6 0x16b403581ed00f6)) (q (w 0x5422980f905d6 0xaec2ae40278026 0x57c20c881b1556 0x173415b89650222) (w 0x54306860b08d2 0x11201ac01310b2 0xd42dd85c700c2 0x11ec32b4035802a))) (q (q (w 0x13ec19240398026 0x11c401f8c3d0e52 0x54307846512c6 0x95c2ae40458026) (w 0x215c19c835b042a 0x16bc28b88ab108e 0xe40af881b008a 0x291418280150e6a)) (q (w 0x4c551844b10b2 0x17942c883dc8073 0x1034088803900be 0xeb41f180d907c2) (w 0x540088053006a 0xd64cd8ae301e2 0x157411489630049 0x11f2012c013056e)))) (q (q (q (w 0x17b42f8826f0012 0x17344b284191556 0x5401285fd08d2 0xc940e080df0e3e) (w 0x2fc19c40258e42 0xe600983050e6a 0x93427f80a30c01 0x22401c82150002)) (q (w 0x364205840d0bce 0x1c841928025075a 0x3c47e38ad5006a 0x1a1c3af802715c6) (w 0xbc0298a451c36 0x6c00a801110b2 0x2c1c543896d1336 0x5944cd804d0046))) (q (q (w 0x1ca000c019002a 0xf6409c4011802a 0x3a5c758830d0712 0x112c7e3858101a2) (w 0x29b458e8a1d03da 0x1a1c1c382190756 0xc4c580111452 0x237c0108a1512fe)) (q (w 0x4c00a8001144e 0x2b34586400180c6 0x2b941cd8f5a8023 0x6603f860a802b) (w 0x201200dc05d00d1 0x22e2010cd210b86 0x8e5718b8b015e 0x1752012c3871009)))))) (q (q (q (q (q (w 0x94075852908c6 0x31c0e0805900ee 0x23418586c908a6 0x2a8c195896b0092) (w 0x4c26e80010e96 0x7b42a38020804b 0x1d2c5df80c7004a 0xcac4b5804908a6)) (q (w 0x2a8c1c3857b0eb2 0x266c046830b0d92 0x15ec01180130002 0xcac4b5872d0eb2) (w 0x2344cd81bf1546 0x40d180130002 0xc2c05886c88043 0x82011c0130002))) (q (q (w 0x7b2010c0011ac6 0x2bfa012c44f16a2 0x2efc0f680c70062 0x1d2c0818ba7075a) (w 0xe1c3ac8453088e 0x418586c9042e 0x9457140278026 0xc2c3648387004e)) (q (w 0x8410b857b0002 0x14ec13881c2804b 0x9400185e30046 0x1b243bf83870af6) (w 0x4003801f0616 0x8e0098021042e 0x8200ec01d1549 0x52008c0230022)))) (q (q (q (w 0x178c477839f1786 0x8c00e80110006 0xe00980010042 0x3c01f804101d1) (w 0x1e4380823d0bae 0x1d420c81ef014e 0x23c0278bbf081e 0x169c1ef8e810572)) (q (w 0x2c1c195896b0482 0xc2c364899b0432 0xc000808d1546 0x2004723400f8026) (w 0x1240078ae301da 0x266c5518a0d037e 0x854195808d12d6 0xf7c1a080eb1d02))) (q (q (w 0x400185a70616 0xe6c14c400f8026 0xc000800f161a 0x2a8a007c00302ca) (w 0x1c00f853b010a 0xe1c2bd80030056 0xc2c364800f042e 0x295a008c0130002)) (q (w 0x643af8687059a 0x442f183a90386 0x85c364877f070e 0xc2c1a080ff088e) (w 0xdc015801f0a76 0x3a0400780070566 0xc00083df0b4e 0x90c01f40118026))))) (q (q (q (q (w 0xe6c15d8b0912c6 0x3b443882990032 0x14ec008801d002a 0xac22380ff003e) (w 0x854075800f000e 0xf7c2d38e810682 0x4c000830b0006 0x103c03485408007)) (q (w 0x424004805900ae 0x1b2426e852b0382 0x25ac12080030616 0x1e0008bbf0656) (w 0x904074800b013d 0x45df832b12d6 0x102c20680aa8013 0xc00084750de6))) (q (q (w 0x2cc00380088017 0xc2c03e85fe800f 0xfa004c0030002 0x2aac00480050a06) (w 0x15744708235177e 0x205c0a182571036 0x14442d7879b06be 0x18cc07587170e2a)) (q (w 0x228446880ed0c62 0x25ac325872d109e 0x40c48a450656 0x16009844b0006) (w 0xf2004cbbf0001 0x192c002800f90e2 0x25ac571899b0092 0x1600980010656)))) (q (q (q (w 0x4185801b0d91 0x1e6c38c88168023 0x3ac67585170a2a 0x95c008800b067a) (w 0x228400481c10406 0x2914396830b109e 0x4c00180010312 0x15c0028215001e)) (q (w 0x266c024864b0482 0x112c000832b12d6 0x1f12002c01315c6 0x21fc1028877002e) (w 0x19f444a889b0b7a 0x16040488eb10d22 0x1456a85c501a2 0x1c571844b0172))) (q (q (w 0xc3708189148a 0x2cc1c3872d0efe 0x25b44cd830b0d92 0xcac4b5864b150e) (w 0x160098aa30002 0xc2c364831f160d 0x4195896b0c96 0x2cc1c380050026)) (q (w 0x418586c91546 0x1b2002c0011ac6 0x1e00180010076 0x17f420785e11625) (w 0xf7c18582eb0572 0x32005c0030002 0x17f42dd85f30086 0x1784086824f074a))))))) (q (q (q (q (w 0xc01d808105ce 0x169c18583df0682 0x2efa005c00b0002 0x1c00589dd01d2) (w 0xf7c05283990052 0x4c00180010b4e 0x94c28f824e800f 0x1b2400480df1b12)) (q (w 0x169c18583df0682 0x114c07c80070002 0x406680130006 0xaec31d4009800a) (w 0xbac02a85fd0b76 0x7e47e3400b8026 0x1a1c4cd8aa315c6 0x1b24004889903da))) (q (q (w 0x3ac052839906e6 0x1c00582150682 0xf7c18585a7067e 0x4c00180050002) (w 0x157a002c00502ca 0xe00280670006 0x376c0018dc70001 0xe01980018002)) (q (w 0x30a002c0010f41 0x4002834f00ca 0x367c03e87528003 0x1458580010006) (w 0xe023899a8003 0x5e400140018002 0x19c01680050002 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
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
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h44 h58 h60 h64 h66 h82 h90 h100 h113 h116 h122 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478501 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3432,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z851 65),Z4011,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u28 Z1611 28),(R Z2485 u128 128)⟩,⟨⟨(R u71 Z330 71),Z3666,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1094,Z4094,Z1094,Z1094⟩,(R u37 Z1906 37),Z2765⟩,⟨⟨Z526,Z3833,Z526,Z526⟩,⟨Z1232,(R Z4159 u60 60),Z1232,Z1232⟩,Z2158,(R Z2909 u128 128)⟩,⟨⟨Z702,Z3944,Z702,Z702⟩,Z1514,Z2348,(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3479,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z932,Z4044,Z932,Z932⟩,(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z2589 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z366 71),Z3716,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1145 7),(R Z4110 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u37 (R u7 Z1974 7) 37),Z2791⟩,⟨⟨(R u28 Z558 28),Z3881,(R u28 Z558 28),(R u28 Z558 28)⟩,(R (R (R u90 (R Z1336 u82 82) 90) u92 92) u122 122),Z2218,(R u121 Z2938 121)⟩,⟨⟨(R u71 Z740 71),Z3960,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1542,Z2374,(R Z3234 u64 64)⟩⟩,⟨⟨⟨Z156,Z3575,Z156,Z156⟩,⟨Z970,Z4060,Z970,Z970⟩,Z1737,Z2648⟩,⟨⟨(R u65 Z427 65),Z3763,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1183,(R Z4127 u60 60),Z1183,Z1183⟩,Z2035,Z2813⟩,⟨⟨(R Z598 u92 92),Z3908,(R Z598 u92 92),(R Z598 u92 92)⟩,(R Z1390 u92 92),(R Z2271 u100 100),(R u121 Z3036 121)⟩,⟨⟨Z772,(R Z3977 u60 60),Z772,Z772⟩,Z1564,Z2404,Z3320⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3615,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1034,(R Z4076 u60 60),Z1034,Z1034⟩,(R Z1844 u44 44),Z2722⟩,⟨⟨(R u90 Z478 90),Z3806,(R u90 Z478 90),(R u90 Z478 90)⟩,⟨Z1212,Z4143,Z1212,Z1212⟩,(R u121 Z2100 121),Z2859⟩,⟨⟨(R Z651 u69 69),Z3927,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1472,Z2325,(R u57 Z3116 57)⟩,⟨⟨Z799,Z3994,Z799,Z799⟩,Z1588,(R (R Z2458 u44 44) u64 64),Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z871,Z4015,Z871,Z871⟩,(R Z1630 u64 64),(R u57 Z2493 57)⟩,⟨⟨Z334,Z3675,Z334,Z334⟩,⟨Z1101,(R Z4098 u60 60),Z1101,Z1101⟩,Z1931,Z2769⟩,⟨⟨Z538,Z3854,Z538,Z538⟩,⟨(R u57 Z1254 57),Z4163,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2167 u122 122),(R u57 Z2920 57)⟩,⟨⟨(R u7 Z713 7),(R Z3948 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u90 Z1527 90),Z2359,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3503,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z944,Z4048,Z944,Z944⟩,(R u101 (R u65 Z1703 65) 101),Z2594⟩,⟨⟨(R u71 Z370 71),Z3722,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1151,Z4114,Z1151,Z1151⟩,(R u101 (R u71 Z2000 71) 101),Z2795⟩,⟨⟨Z574,Z3885,Z574,Z574⟩,(R (R (R u90 (R Z1340 u82 82) 90) u92 92) u122 122),Z2222,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R u71 Z748 71),Z3965,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1546,Z2379,Z3253⟩⟩,⟨⟨⟨Z161,Z3583,Z161,Z161⟩,⟨Z993,Z4064,Z993,Z993⟩,Z1765,Z2654⟩,⟨⟨Z441,Z3778,Z441,Z441⟩,⟨Z1193,Z4131,Z1193,Z1193⟩,Z2057,Z2829⟩,⟨⟨Z606,Z3914,Z606,Z606⟩,(R u28 Z1399 28),Z2276,(R u121 Z3040 121)⟩,⟨⟨Z777,Z3982,Z777,Z777⟩,Z1569,Z2414,Z3324⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3620,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z1050,(R Z4080 u100 100),Z1050,Z1050⟩,(R u37 (R Z1888 u5 5) 37),(R u101 Z2740 101)⟩,⟨⟨(R Z488 u66 66),Z3821,(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1219,Z4147,Z1219,Z1219⟩,Z2117,Z2878⟩,⟨⟨Z667,Z3931,Z667,Z667⟩,Z1495,Z2333,(R u57 Z3124 57)⟩,⟨⟨Z803,Z3998,Z803,Z803⟩,Z1594,Z2462,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3452,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z883,Z4036,Z883,Z883⟩,(R Z1653 u92 92),Z2511⟩,⟨⟨(R u7 Z340 7),Z3696,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1123 u82 82),Z4102,(R Z1123 u82 82),(R Z1123 u82 82)⟩,(R u101 Z1936 101),Z2773⟩,⟨⟨Z544,Z3873,Z544,Z544⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4167,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2191 u44 44),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z720 7),Z3952,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u90 Z1531 90),Z2366,(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3519,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z950,Z4052,Z950,Z950⟩,Z1726,Z2618⟩,⟨⟨(R u1 Z396 1),Z3752,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u71 Z1165 71),Z4118,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2025,Z2802⟩,⟨⟨Z583,Z3898,Z583,Z583⟩,(R u28 Z1346 28),Z2255,(R u57 Z3012 57)⟩,⟨⟨Z758,Z3969,Z758,Z758⟩,Z1555,Z2383,(R Z3258 u128 128)⟩⟩,⟨⟨⟨Z184,Z3591,Z184,Z184⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),Z4068,(R (R (R Z1020 u82 82) u92 92) u116 116),(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,(R Z1813 u100 100),Z2663⟩,⟨⟨Z453,Z3784,Z453,Z453⟩,⟨Z1197,Z4135,Z1197,Z1197⟩,(R u57 Z2067 57),Z2837⟩,⟨⟨(R Z625 u5 5),Z3919,(R Z625 u5 5),(R Z625 u5 5)⟩,(R (R u28 (R Z1417 u26 26) 28) u60 60),Z2299,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨Z788,Z3986,Z788,Z788⟩,Z1579,Z2429,Z3331⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3652,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1072 u69 69),Z4086,(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u101 Z1892 101),Z2753⟩,⟨⟨Z503,Z3825,Z503,Z503⟩,⟨Z1223,Z4151,Z1223,Z1223⟩,(R (R Z2141 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨Z676,Z3935,Z676,Z676⟩,Z1499,Z2340,(R u121 Z3138 121)⟩,⟨⟨Z808,Z4003,Z808,Z808⟩,Z1600,Z2468,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3458,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,Z4040,Z921,Z921⟩,(R (R Z1657 u92 92) u128 128),(R Z2565 u58 58)⟩,⟨⟨Z360,Z3710,Z360,Z360⟩,⟨(R u7 Z1135 7),(R Z4106 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u101 Z1941 101),Z2784⟩,⟨⟨Z548,Z3877,Z548,Z548⟩,(R u121 Z1279 121),Z2197,(R u57 Z2928 57)⟩,⟨⟨Z728,Z3956,Z728,Z728⟩,(R u90 Z1538 90),Z2370,Z3211⟩⟩,⟨⟨⟨Z141,Z3540,Z141,Z141⟩,⟨Z961,Z4056,Z961,Z961⟩,Z1730,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨Z410,Z3758,Z410,Z410⟩,⟨(R u71 Z1172 71),Z4122,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2030,Z2807⟩,⟨⟨(R Z593 u92 92),Z3902,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1367,Z2262,(R u121 Z3026 121)⟩,⟨⟨Z768,Z3973,Z768,Z768⟩,Z1559,Z2389,(R Z3262 u128 128)⟩⟩,⟨⟨⟨Z247,Z3610,Z247,Z247⟩,⟨Z1025,Z4072,Z1025,Z1025⟩,Z1830,(R u37 Z2710 37)⟩,⟨⟨(R u90 Z469 90),Z3791,(R u90 Z469 90),(R u90 Z469 90)⟩,⟨Z1202,Z4139,Z1202,Z1202⟩,(R u57 Z2080 57),Z2850⟩,⟨⟨Z635,Z3923,Z635,Z635⟩,Z1468,(R u101 Z2311 101),(R u57 Z3106 57)⟩,⟨⟨Z795,Z3990,Z795,Z795⟩,Z1583,Z2434,Z3338⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3658,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1077,Z4090,Z1077,Z1077⟩,(R u101 Z1899 101),Z2758⟩,⟨⟨Z520,Z3829,Z520,Z520⟩,⟨Z1227,(R Z4155 u60 60),Z1227,Z1227⟩,Z2147,Z2889⟩,⟨⟨Z688,Z3939,Z688,Z688⟩,Z1504,Z2344,(R u121 Z3149 121)⟩,⟨⟨(R u1 Z823 1),Z4007,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1605,Z2476,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3433,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z859 u82 82) u113 113),Z4012,(R (R Z859 u82 82) u113 113),(R (R Z859 u82 82) u113 113)⟩,(R u28 Z1612 28),(R Z2486 u128 128)⟩,⟨⟨(R u71 Z331 71),Z3668,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1095,Z4095,Z1095,Z1095⟩,(R u37 Z1907 37),Z2766⟩,⟨⟨Z529,Z3835,Z529,Z529⟩,⟨Z1235,Z4160,Z1235,Z1235⟩,Z2161,(R (R Z2910 u116 116) u128 128)⟩,⟨⟨Z704,Z3945,Z704,Z704⟩,Z1515,Z2349,(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3483,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z935,Z4045,Z935,Z935⟩,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2590 u82 82) u113 113) u116 116)⟩,⟨⟨(R u71 Z367 71),Z3718,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1146 7),(R (R Z4111 u60 60) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u101 (R u71 Z1988 71) 101),Z2792⟩,⟨⟨(R u28 Z560 28),Z3882,(R u28 Z560 28),(R u28 Z560 28)⟩,(R (R (R u90 Z1337 90) u92 92) u122 122),Z2219,(R u121 Z2940 121)⟩,⟨⟨(R u71 Z742 71),Z3961,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u90 Z1543 90),Z2375,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z157,Z3577,Z157,Z157⟩,⟨Z973,Z4061,Z973,Z973⟩,Z1755,Z2650⟩,⟨⟨(R u65 Z428 65),Z3773,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1184,Z4128,Z1184,Z1184⟩,Z2051,Z2815⟩,⟨⟨Z599,Z3909,Z599,Z599⟩,(R Z1391 u92 92),(R Z2273 u100 100),(R u121 Z3037 121)⟩,⟨⟨Z773,Z3978,Z773,Z773⟩,Z1565,Z2406,Z3321⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3617,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1038,Z4077,Z1038,Z1038⟩,(R u37 Z1873 37),(R u101 Z2729 101)⟩,⟨⟨Z479,Z3809,Z479,Z479⟩,⟨Z1213,(R Z4144 u60 60),Z1213,Z1213⟩,(R u121 Z2102 121),Z2862⟩,⟨⟨Z652,Z3928,Z652,Z652⟩,Z1475,Z2329,(R u57 Z3117 57)⟩,⟨⟨Z800,Z3995,Z800,Z800⟩,Z1589,(R Z2459 u64 64),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3446,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z876,Z4016,Z876,Z876⟩,Z1634,(R u57 Z2497 57)⟩,⟨⟨(R u7 Z337 7),Z3677,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1102,Z4099,Z1102,Z1102⟩,(R u101 Z1932 101),Z2770⟩,⟨⟨Z540,Z3861,Z540,Z540⟩,⟨(R u121 (R u90 Z1265 90) 121),Z4164,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,(R Z2168 u122 122),(R u57 Z2921 57)⟩,⟨⟨(R u7 Z714 7),Z3949,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1528,Z2361,Z3192⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3505,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z945,Z4049,Z945,Z945⟩,Z1712,Z2615⟩,⟨⟨Z386,Z3724,Z386,Z386⟩,⟨(R u71 Z1158 71),Z4115,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2011,Z2796⟩,⟨⟨Z576,Z3886,Z576,Z576⟩,Z1341,Z2250,Z2999⟩,⟨⟨(R u71 Z749 71),Z3966,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1550,Z2380,Z3255⟩⟩,⟨⟨⟨Z162,Z3585,Z162,Z162⟩,⟨Z1002,Z4065,Z1002,Z1002⟩,Z1773,Z2657⟩,⟨⟨Z444,Z3780,Z444,Z444⟩,⟨Z1194,Z4132,Z1194,Z1194⟩,(R Z2059 u100 100),Z2832⟩,⟨⟨Z609,(R Z3915 u100 100),Z609,Z609⟩,(R u28 Z1400 28),(R u37 Z2278 37),(R u121 Z3041 121)⟩,⟨⟨Z778,Z3983,Z778,Z778⟩,Z1571,Z2415,Z3325⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3635,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,Z4082,Z1051,Z1051⟩,(R u101 Z1889 101),(R u101 Z2742 101)⟩,⟨⟨Z493,Z3822,Z493,Z493⟩,⟨Z1220,Z4148,Z1220,Z1220⟩,Z2126,(R Z2880 u64 64)⟩,⟨⟨Z670,Z3932,Z670,Z670⟩,Z1496,Z2335,(R u121 Z3132 121)⟩,⟨⟨Z804,Z4000,Z804,Z804⟩,Z1595,Z2463,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3454,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z885 u26 26),Z4037,(R Z885 u26 26),(R Z885 u26 26)⟩,(R (R Z1654 u92 92) u128 128),Z2541⟩,⟨⟨(R u7 Z341 7),Z3703,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1124 u82 82),(R Z4103 u100 100),(R Z1124 u82 82),(R Z1124 u82 82)⟩,(R u101 Z1937 101),Z2780⟩,⟨⟨Z545,Z3874,Z545,Z545⟩,(R u121 Z1274 121),(R Z2193 u44 44),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z722 7),Z3953,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u90 Z1532 90),Z2367,(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3530,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z952,(R Z4053 u100 100),Z952,Z952⟩,Z1727,Z2619⟩,⟨⟨(R u1 Z398 1),Z3754,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1167 71),Z4119,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2026,Z2803⟩,⟨⟨Z585,Z3899,Z585,Z585⟩,(R u28 Z1347 28),Z2256,(R u57 Z3013 57)⟩,⟨⟨Z759,Z3970,Z759,Z759⟩,Z1556,Z2385,(R Z3259 u128 128)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3593,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R (R Z1021 u92 92) u116 116),Z4069,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,(R Z1814 u100 100),Z2666⟩,⟨⟨Z455,Z3786,Z455,Z455⟩,⟨Z1198,Z4136,Z1198,Z1198⟩,(R u57 Z2070 57),Z2839⟩,⟨⟨Z626,Z3920,Z626,Z626⟩,(R (R u28 (R Z1418 u26 26) 28) u60 60),(R u101 Z2304 101),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨Z790,(R Z3987 u100 100),Z790,Z790⟩,Z1580,Z2430,Z3332⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3653,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1073 u69 69),Z4087,(R Z1073 u69 69),(R Z1073 u69 69)⟩,(R u101 Z1895 101),Z2754⟩,⟨⟨Z509,Z3826,Z509,Z509⟩,⟨Z1224,Z4152,Z1224,Z1224⟩,(R Z2142 u58 58),(R Z2884 u64 64)⟩,⟨⟨Z677,Z3936,Z677,Z677⟩,Z1500,Z2341,(R u121 Z3142 121)⟩,⟨⟨Z811,Z4004,Z811,Z811⟩,Z1601,Z2470,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3467,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z4041,Z926,Z926⟩,(R (R Z1658 u92 92) u128 128),(R Z2566 u58 58)⟩,⟨⟨(R u71 Z362 71),Z3712,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1139 7),(R Z4107 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u37 (R u7 Z1962 7) 37),Z2786⟩,⟨⟨(R u28 Z549 28),Z3878,(R u28 Z549 28),(R u28 Z549 28)⟩,(R u121 Z1280 121),Z2203,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z733 71),(R Z3957 u60 60),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u90 Z1539 90),Z2371,Z3231⟩⟩,⟨⟨⟨Z152,Z3550,Z152,Z152⟩,⟨Z964,Z4057,Z964,Z964⟩,Z1731,(R (R Z2644 u113 113) u116 116)⟩,⟨⟨(R u65 Z415 65),Z3759,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1174 71),Z4123,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2031,Z2808⟩,⟨⟨(R Z595 u92 92),Z3905,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1384,Z2265,(R u121 Z3027 121)⟩,⟨⟨Z769,Z3974,Z769,Z769⟩,Z1560,Z2392,Z3263⟩⟩,⟨⟨⟨Z261,Z3612,Z261,Z261⟩,⟨Z1028,Z4073,Z1028,Z1028⟩,(R Z1839 u44 44),(R u37 Z2712 37)⟩,⟨⟨Z470,Z3792,Z470,Z470⟩,⟨Z1205,Z4140,Z1205,Z1205⟩,Z2086,Z2855⟩,⟨⟨(R Z646 u69 69),Z3924,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1469,(R u101 Z2313 101),(R u57 Z3110 57)⟩,⟨⟨Z796,Z3991,Z796,Z796⟩,Z1584,Z2435,Z3339⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3661,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1082,Z4091,Z1082,Z1082⟩,(R u101 Z1901 101),Z2760⟩,⟨⟨Z522,Z3830,Z522,Z522⟩,⟨Z1228,Z4156,Z1228,Z1228⟩,Z2152,Z2901⟩,⟨⟨Z694,Z3940,Z694,Z694⟩,Z1508,Z2345,(R u121 Z3150 121)⟩,⟨⟨(R u1 Z825 1),Z4008,(R u1 Z825 1),(R u1 Z825 1)⟩,Z1606,Z2479,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3437,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z865,Z4013,Z865,Z865⟩,(R u28 Z1617 28),(R Z2487 u128 128)⟩,⟨⟨(R u71 Z332 71),Z3670,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1098,Z4096,Z1098,Z1098⟩,(R u37 Z1912 37),Z2767⟩,⟨⟨Z531,Z3837,Z531,Z531⟩,⟨(R u57 Z1248 57),Z4161,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2164 u122 122),(R (R Z2911 u116 116) u128 128)⟩,⟨⟨Z705,Z3946,Z705,Z705⟩,Z1516,Z2356,(R (R Z3181 u58 58) u64 64)⟩⟩,⟨⟨⟨Z61,Z3495,Z61,Z61⟩,⟨Z938,Z4046,Z938,Z938⟩,(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z2591 u82 82) u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z368 71),Z3719,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1148 7),(R Z4112 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u101 (R u71 Z1997 71) 101),Z2793⟩,⟨⟨(R Z568 u44 44),Z3883,(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R (R u90 (R Z1338 u82 82) 90) u92 92) u122 122),Z2220,(R u121 Z2941 121)⟩,⟨⟨(R u71 Z745 71),Z3963,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u90 Z1544 90),Z2377,(R Z3236 u64 64)⟩⟩,⟨⟨⟨Z159,Z3578,Z159,Z159⟩,⟨Z977,(R Z4062 u60 60),Z977,Z977⟩,(R (R Z1760 u66 66) u100 100),Z2651⟩,⟨⟨Z436,Z3775,Z436,Z436⟩,⟨Z1186,Z4129,Z1186,Z1186⟩,Z2052,Z2817⟩,⟨⟨Z602,Z3910,Z602,Z602⟩,(R Z1392 u92 92),(R Z2274 u100 100),(R u121 Z3038 121)⟩,⟨⟨Z774,Z3979,Z774,Z774⟩,Z1566,Z2408,Z3322⟩⟩,⟨⟨⟨Z287,Z3618,Z287,Z287⟩,⟨Z1041,Z4078,Z1041,Z1041⟩,(R u37 Z1879 37),(R u101 Z2734 101)⟩,⟨⟨(R u90 Z482 90),Z3818,(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1215,Z4145,Z1215,Z1215⟩,(R u121 Z2106 121),Z2869⟩,⟨⟨Z656,Z3929,Z656,Z656⟩,Z1476,Z2330,(R u57 Z3118 57)⟩,⟨⟨Z801,(R Z3996 u60 60),Z801,Z801⟩,Z1590,(R (R Z2460 u44 44) u64 64),Z3373⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3449,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z877,Z4034,Z877,Z877⟩,Z1635,(R u57 Z2499 57)⟩,⟨⟨(R u7 Z338 7),Z3689,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1104,Z4100,Z1104,Z1104⟩,(R u101 Z1933 101),Z2771⟩,⟨⟨Z541,Z3866,Z541,Z541⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z4165 u60 60),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,(R Z2169 u122 122),(R u57 Z2922 57)⟩,⟨⟨(R u7 Z716 7),Z3950,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1529,Z2362,Z3193⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3509,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z947,Z4050,Z947,Z947⟩,Z1723,Z2616⟩,⟨⟨(R u1 Z389 1),Z3733,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1161 71),Z4116,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2022,Z2798⟩,⟨⟨Z577,Z3895,Z577,Z577⟩,(R u28 Z1342 28),Z2252,(R u57 Z3010 57)⟩,⟨⟨(R u71 Z751 71),Z3967,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1553,Z2381,Z3256⟩⟩,⟨⟨⟨Z163,Z3586,Z163,Z163⟩,⟨(R (R Z1017 u82 82) u92 92),Z4066,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,Z1787,Z2659⟩,⟨⟨Z447,Z3782,Z447,Z447⟩,⟨Z1195,Z4133,Z1195,Z1195⟩,(R Z2060 u100 100),Z2833⟩,⟨⟨Z618,(R Z3916 u100 100),Z618,Z618⟩,(R u28 Z1402 28),(R u37 Z2285 37),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z779,Z3984,Z779,Z779⟩,Z1572,Z2418,Z3327⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3645,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,Z4084,Z1054,Z1054⟩,(R u101 Z1890 101),(R u101 Z2746 101)⟩,⟨⟨Z497,Z3823,Z497,Z497⟩,⟨Z1221,Z4149,Z1221,Z1221⟩,(R (R Z2138 u44 44) u58 58),(R Z2881 u64 64)⟩,⟨⟨Z673,(R Z3933 u60 60),Z673,Z673⟩,Z1497,Z2336,(R u121 Z3136 121)⟩,⟨⟨Z805,Z4001,Z805,Z805⟩,Z1597,Z2465,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3455,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z4038 u100 100),Z917,Z917⟩,(R (R Z1655 u92 92) u128 128),(R Z2562 u58 58)⟩,⟨⟨(R u7 Z343 7),Z3707,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1128 u82 82),(R Z4104 u100 100),(R Z1128 u82 82),(R Z1128 u82 82)⟩,(R u101 Z1938 101),Z2781⟩,⟨⟨Z546,Z3875,Z546,Z546⟩,(R u121 Z1276 121),(R Z2194 u44 44),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z723 7),Z3954,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u90 Z1533 90),Z2368,(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3531,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z954,Z4054,Z954,Z954⟩,Z1728,(R (R Z2641 u113 113) u116 116)⟩,⟨⟨(R u1 Z404 1),Z3756,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u71 Z1169 71),Z4120,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2028,Z2804⟩,⟨⟨Z587,Z3900,Z587,Z587⟩,(R u28 Z1349 28),Z2259,(R u57 Z3014 57)⟩,⟨⟨Z761,Z3971,Z761,Z761⟩,Z1557,Z2386,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3594,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),Z4070,(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,Z1819,Z2700⟩,⟨⟨Z458,Z3787,Z458,Z458⟩,⟨Z1199,(R Z4137 u60 60),Z1199,Z1199⟩,(R u57 Z2074 57),Z2841⟩,⟨⟨Z628,Z3921,Z628,Z628⟩,(R (R u28 (R Z1420 u26 26) 28) u60 60),(R u101 Z2307 101),(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z791,Z3988,Z791,Z791⟩,Z1581,Z2432,Z3333⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3654,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1075 u69 69),Z4088,(R Z1075 u69 69),(R Z1075 u69 69)⟩,(R u101 Z1896 101),Z2755⟩,⟨⟨Z512,Z3827,Z512,Z512⟩,⟨Z1225,Z4153,Z1225,Z1225⟩,(R (R Z2143 u44 44) u58 58),(R Z2885 u64 64)⟩,⟨⟨Z678,Z3937,Z678,Z678⟩,Z1502,Z2342,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z814 1),(R Z4005 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1602,Z2472,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3469,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z928,Z4042,Z928,Z928⟩,(R u37 (R u1 Z1666 1) 37),(R Z2567 u58 58)⟩,⟨⟨(R u71 Z363 71),Z3713,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1141 7),(R Z4108 u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u37 (R u7 Z1971 7) 37),Z2788⟩,⟨⟨(R u28 Z552 28),Z3879,(R u28 Z552 28),(R u28 Z552 28)⟩,(R u90 Z1320 90),Z2205,(R u121 Z2935 121)⟩,⟨⟨(R u71 Z736 71),Z3958,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1540,Z2372,(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z153,Z3572,Z153,Z153⟩,⟨Z966,Z4058,Z966,Z966⟩,Z1732,(R Z2645 u116 116)⟩,⟨⟨(R u65 Z418 65),Z3760,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1175 71),Z4125,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2033,Z2810⟩,⟨⟨(R Z596 u92 92),Z3906,(R Z596 u92 92),(R Z596 u92 92)⟩,(R Z1388 u92 92),Z2268,(R u121 Z3028 121)⟩,⟨⟨Z770,Z3975,Z770,Z770⟩,Z1562,Z2394,Z3318⟩⟩,⟨⟨⟨Z264,Z3613,Z264,Z264⟩,⟨Z1030,Z4074,Z1030,Z1030⟩,(R Z1842 u44 44),(R u37 Z2716 37)⟩,⟨⟨(R u90 Z472 90),Z3801,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1209,Z4141,Z1209,Z1209⟩,(R u121 Z2093 121),Z2856⟩,⟨⟨(R Z647 u69 69),Z3925,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1470,(R u101 Z2316 101),(R u57 Z3111 57)⟩,⟨⟨Z797,Z3992,Z797,Z797⟩,Z1585,Z2437,Z3353⟩⟩,⟨⟨⟨(R u71 Z327 71),Z3663,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1083,Z4092,Z1083,Z1083⟩,(R u101 (R Z1904 u69 69) 101),Z2762⟩,⟨⟨Z523,Z3831,Z523,Z523⟩,⟨Z1229,Z4157,Z1229,Z1229⟩,Z2154,(R (R Z2906 u116 116) u128 128)⟩,⟨⟨Z699,Z3941,Z699,Z699⟩,Z1509,Z2346,Z3155⟩,⟨⟨Z833,Z4009,Z833,Z833⟩,(R u28 Z1607 28),(R Z2482 u128 128),Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,(R Z4014 u60 60),Z868,Z868⟩,(R u28 Z1618 28),(R u57 Z2490 57)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3674,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1100,(R Z4097 u60 60),Z1100,Z1100⟩,(R u37 Z1913 37),Z2768⟩,⟨⟨Z535,Z3840,Z535,Z535⟩,⟨(R u57 Z1253 57),(R Z4162 u60 60),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R Z2166 u122 122),(R u57 Z2919 57)⟩,⟨⟨(R u7 Z710 7),Z3947,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1520,Z2358,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z88,Z3501,Z88,Z88⟩,⟨Z940,(R Z4047 u60 60),Z940,Z940⟩,(R u101 (R u65 Z1698 65) 101),(R (R (R Z2592 u82 82) u113 113) u122 122)⟩,⟨⟨(R u71 Z369 71),Z3721,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1149 7),(R Z4113 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u101 (R u71 Z1999 71) 101),Z2794⟩,⟨⟨Z573,Z3884,Z573,Z573⟩,(R (R u90 (R Z1339 u82 82) 90) u122 122),Z2221,(R u121 Z2944 121)⟩,⟨⟨(R u71 Z746 71),Z3964,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u90 Z1545 90),Z2378,Z3237⟩⟩,⟨⟨⟨Z160,Z3579,Z160,Z160⟩,⟨(R u28 Z978 28),Z4063,(R u28 Z978 28),(R u28 Z978 28)⟩,(R (R Z1761 u66 66) u100 100),Z2653⟩,⟨⟨Z440,Z3776,Z440,Z440⟩,⟨Z1191,Z4130,Z1191,Z1191⟩,Z2053,Z2824⟩,⟨⟨Z605,Z3913,Z605,Z605⟩,Z1393,(R Z2275 u100 100),(R u121 Z3039 121)⟩,⟨⟨Z776,Z3980,Z776,Z776⟩,Z1568,Z2411,Z3323⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3619,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R Z1049 u5 5),(R Z4079 u100 100),(R Z1049 u5 5),(R Z1049 u5 5)⟩,(R u37 Z1880 37),(R u101 Z2736 101)⟩,⟨⟨(R u90 Z485 90),Z3820,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1217,Z4146,Z1217,Z1217⟩,Z2112,Z2875⟩,⟨⟨Z657,Z3930,Z657,Z657⟩,Z1494,Z2332,(R u57 Z3123 57)⟩,⟨⟨Z802,Z3997,Z802,Z802⟩,Z1592,(R (R Z2461 u44 44) u64 64),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3451,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z880,Z4035,Z880,Z880⟩,Z1646,(R u57 Z2503 57)⟩,⟨⟨(R u7 Z339 7),Z3691,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1117,Z4101,Z1117,Z1117⟩,(R u101 Z1934 101),Z2772⟩,⟨⟨Z543,Z3868,Z543,Z543⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4166 u60 60),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,Z2170,(R u57 Z2923 57)⟩,⟨⟨(R u7 Z719 7),Z3951,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1530,Z2365,Z3204⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3515,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z948,Z4051,Z948,Z948⟩,Z1724,Z2617⟩,⟨⟨(R u1 Z392 1),Z3739,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1163 71),Z4117,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2023,Z2799⟩,⟨⟨Z581,Z3896,Z581,Z581⟩,(R u28 Z1344 28),Z2253,(R u57 Z3011 57)⟩,⟨⟨Z754,(R Z3968 u100 100),Z754,Z754⟩,Z1554,Z2382,Z3257⟩⟩,⟨⟨⟨Z164,Z3589,Z164,Z164⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R Z4067 u100 100),(R (R (R Z1018 u82 82) u92 92) u116 116),(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,Z1788,Z2660⟩,⟨⟨Z451,Z3783,Z451,Z451⟩,⟨Z1196,Z4134,Z1196,Z1196⟩,Z2064,Z2834⟩,⟨⟨(R Z621 u5 5),Z3918,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u28 Z1411 28),(R u37 Z2294 37),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z787,Z3985,Z787,Z787⟩,Z1578,Z2420,Z3328⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3651,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1062,Z4085,Z1062,Z1062⟩,(R u101 Z1891 101),(R Z2748 u113 113)⟩,⟨⟨Z500,Z3824,Z500,Z500⟩,⟨Z1222,(R Z4150 u60 60),Z1222,Z1222⟩,(R (R Z2140 u44 44) u58 58),Z2882⟩,⟨⟨Z675,(R Z3934 u60 60),Z675,Z675⟩,Z1498,Z2339,(R u121 Z3137 121)⟩,⟨⟨Z806,Z4002,Z806,Z806⟩,Z1598,Z2466,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3456,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z919,Z4039,Z919,Z919⟩,(R Z1656 u128 128),(R Z2563 u58 58)⟩,⟨⟨(R u7 Z344 7),Z3708,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1132 7),(R Z4105 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u101 Z1939 101),Z2783⟩,⟨⟨Z547,Z3876,Z547,Z547⟩,(R u121 Z1277 121),(R Z2195 u44 44),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z725 7),Z3955,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u90 Z1537 90),Z2369,(R (R Z3210 u122 122) u128 128)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3534,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z958,Z4055,Z958,Z958⟩,Z1729,(R (R Z2642 u113 113) u116 116)⟩,⟨⟨(R u1 Z405 1),Z3757,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1171 71),Z4121,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2029,Z2806⟩,⟨⟨Z590,Z3901,Z590,Z590⟩,Z1355,Z2261,(R u57 Z3015 57)⟩,⟨⟨Z762,Z3972,Z762,Z762⟩,Z1558,Z2388,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3596,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨Z1023,Z4071,Z1023,Z1023⟩,Z1825,(R u37 Z2703 37)⟩,⟨⟨Z467,Z3789,Z467,Z467⟩,⟨Z1200,Z4138,Z1200,Z1200⟩,(R u57 Z2076 57),Z2843⟩,⟨⟨Z631,Z3922,Z631,Z631⟩,Z1447,(R u101 Z2310 101),Z3105⟩,⟨⟨Z794,Z3989,Z794,Z794⟩,Z1582,Z2433,Z3337⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3656,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1076,Z4089,Z1076,Z1076⟩,(R u101 Z1898 101),Z2757⟩,⟨⟨Z515,Z3828,Z515,Z515⟩,⟨Z1226,Z4154,Z1226,Z1226⟩,Z2145,Z2888⟩,⟨⟨Z684,Z3938,Z684,Z684⟩,Z1503,Z2343,(R u121 Z3144 121)⟩,⟨⟨(R u1 Z817 1),Z4006,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1603,Z2474,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3477,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z930,Z4043,Z930,Z930⟩,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2588 u113 113) u116 116) u122 122)⟩,⟨⟨(R u71 Z365 71),Z3715,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1143 7),(R Z4109 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u37 (R u7 Z1973 7) 37),Z2790⟩,⟨⟨(R u28 Z554 28),Z3880,(R u28 Z554 28),(R u28 Z554 28)⟩,(R (R u90 (R Z1335 u82 82) 90) u92 92),Z2217,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z739 71),Z3959,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1541,Z2373,(R Z3233 u64 64)⟩⟩,⟨⟨⟨Z154,Z3574,Z154,Z154⟩,⟨Z969,Z4059,Z969,Z969⟩,Z1734,(R Z2646 u113 113)⟩,⟨⟨(R u65 Z424 65),Z3762,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,(R Z4126 u60 60),Z1182,Z1182⟩,Z2034,Z2811⟩,⟨⟨(R Z597 u92 92),Z3907,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1389 u92 92),(R Z2270 u100 100),(R u121 Z3029 121)⟩,⟨⟨Z771,Z3976,Z771,Z771⟩,Z1563,Z2401,Z3319⟩⟩,⟨⟨⟨Z267,Z3614,Z267,Z267⟩,⟨Z1032,Z4075,Z1032,Z1032⟩,(R Z1843 u44 44),(R u37 Z2719 37)⟩,⟨⟨(R u90 Z476 90),Z3805,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1210,Z4142,Z1210,Z1210⟩,(R u121 Z2096 121),Z2858⟩,⟨⟨(R Z649 u69 69),Z3926,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1471,(R u101 Z2317 101),(R u57 Z3112 57)⟩,⟨⟨Z798,Z3993,Z798,Z798⟩,Z1586,(R (R Z2456 u44 44) u64 64),Z3357⟩⟩,⟨⟨⟨(R u71 Z328 71),Z3665,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1087,Z4093,Z1087,Z1087⟩,Z1905,Z2764⟩,⟨⟨Z525,Z3832,Z525,Z525⟩,⟨Z1231,Z4158,Z1231,Z1231⟩,Z2156,(R (R Z2907 u116 116) u128 128)⟩,⟨⟨Z700,Z3943,Z700,Z700⟩,Z1510,Z2347,Z3158⟩,⟨⟨(R u65 Z849 65),Z4010,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1609,(R Z2484 u128 128),Z3430⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
