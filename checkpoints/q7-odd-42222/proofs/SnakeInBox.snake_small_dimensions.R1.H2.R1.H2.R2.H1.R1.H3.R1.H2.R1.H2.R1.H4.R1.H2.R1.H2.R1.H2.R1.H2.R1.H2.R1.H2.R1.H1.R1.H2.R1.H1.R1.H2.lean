import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2478455 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211559) (lf 155653) (lf 155653)) (node (lf 55528357404707) (lf 13893058618) (lf 55528357404707) (lf 55528357404707)) (lf 139100905971885) (lf 123709890977949)) (node (node (lf 139271) (lf 3539285) (lf 139271) (lf 139271)) (node (lf 97318121808009) (lf 2080847) (lf 97318121808009) (lf 97318121808009)) (lf 97926681079912863791333380) (lf 1062975421309026468)) (node (node (lf 10537312389) (lf 3506557) (lf 10537312389) (lf 10537312389)) (lf 62125695688745) (lf 13758931085) (lf 68726792429613)) (node (node (lf 85837127663780156267462668) (lf 109962437656616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 104465887019174) (lf 103367511432038939215052822) (lf 114852675792889672121417788))) (node (node (node (lf 4630814725) (lf 3522869) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499043) (lf 117660629778496) (lf 99517413499043) (lf 99517413499043)) (lf 106115691405495) (lf 9298154428528259072156)) (node (node (lf 3288473609) (lf 3473761) (lf 3288473609) (lf 3288473609)) (node (lf 58827831894059) (lf 125359358771296) (lf 58827831894059) (lf 58827831894059)) (lf 1630279) (lf 1071984270166999206)) (node (node (lf 12282159251) (lf 1597575) (lf 12282159251) (lf 12282159251)) (lf 106114751766673) (lf 62128917192777) (lf 139654017630414)) (node (node (lf 4228112411) (lf 13087637548) (lf 4228112411) (lf 4228112411)) (lf 105016045559987) (lf 136904298930391) (lf 70926889394241))) (node (node (node (lf 1237127) (lf 3473729) (lf 1237127) (lf 1237127)) (node (lf 1368103) (lf 15033983072) (lf 1368103) (lf 1368103)) (lf 7084410014100092207262) (lf 123709823844560)) (node (node (lf 1204243) (lf 3539303) (lf 1204243) (lf 1204243)) (node (lf 103915460059301) (lf 2080880) (lf 103915460059301) (lf 103915460059301)) (lf 128107668906183) (lf 128108608659657)) (node (node (lf 14563942549) (lf 2031623) (lf 14563942549) (lf 14563942549)) (lf 12148170899) (lf 5839151123) (lf 974899)) (node (node (lf 53330676293661) (lf 109963242962996) (lf 53330676293661) (lf 53330676293661)) (lf 33539064504349) (lf 1794139) (lf 3547567))) (node (node (node (lf 13490266249) (lf 3490121) (lf 13490266249) (lf 13490266249)) (node (lf 127005875364007) (lf 125357748158536) (lf 127005875364007) (lf 127005875364007)) (lf 581699) (lf 1876069)) (node (node (lf 1220629) (lf 3539313) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 12175328519692063703106) (lf 7181459499)) (node (node (lf 87421711769747) (lf 13892812828) (lf 87421711769747) (lf 87421711769747)) (lf 103915996881045) (lf 12544200348022960848916) (lf 16712007896)) (node (node (lf 123708011454609) (lf 12214460470) (lf 123708011454609) (lf 123708011454609)) (lf 106115557187757) (lf 53332555816989) (lf 3211543)))) (node (node (node (node (lf 1335429) (lf 3506473) (lf 1335429) (lf 1335429)) (node (lf 29139809902597) (lf 125356808634426) (lf 29139809902597) (lf 29139809902597)) (lf 9298023808194401697964) (lf 123709890928845)) (node (node (lf 9961593105864873607174) (lf 3473751) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 792726454291169416) (lf 125358553464916) (lf 792726454291169416) (lf 792726454291169416)) (lf 125908377215173) (lf 108203214782563847118798886)) (node (node (lf 14295408773) (lf 10470088732) (lf 14295408773) (lf 14295408773)) (lf 62125695672361) (lf 8707854109071898083468) (lf 139104127590573)) (node (node (lf 121506840682651) (lf 117659019165736) (lf 121506840682651) (lf 121506840682651)) (lf 855784546461073558) (lf 118761685926038) (lf 16980476124))) (node (node (node (lf 10000375941) (lf 3277113) (lf 10000375941) (lf 10000375941)) (node (lf 95119098552453) (lf 12885819456) (lf 95119098552453) (lf 95119098552453)) (lf 106115691372719) (lf 12913153249393756454942)) (node (node (lf 5436219409) (lf 3309923) (lf 5436219409) (lf 5436219409)) (node (lf 102816082665643) (lf 138553498501216) (lf 102816082665643) (lf 102816082665643)) (lf 98531217821735768159698950) (lf 62129454243941)) (node (node (lf 14429905047) (lf 1695879) (lf 14429905047) (lf 14429905047)) (lf 864788446912544912) (lf 101553310987325458780586000) (lf 62129856946225)) (node (node (lf 10805829783) (lf 123156845821996) (lf 10805829783) (lf 10805829783)) (lf 102816351084699) (lf 16711885015) (lf 3195139))) (node (node (node (lf 40134925950981) (lf 3178821) (lf 40134925950981) (lf 40134925950981)) (node (lf 56628540137507) (lf 917571) (lf 56628540137507) (lf 56628540137507)) (lf 4362477601) (lf 1013430876934635680)) (node (node (lf 5570256915) (lf 3211631) (lf 5570256915) (lf 5570256915)) (lf 130304812916909) (lf 128107668971721) (lf 128108608430249)) (node (node (lf 118757323341960) (lf 2080775) (lf 118757323341960) (lf 118757323341960)) (lf 12550824099) (lf 14295916691) (lf 811091)) (node (node (lf 106113677910173) (lf 117659824472116) (lf 106113677910173) (lf 106113677910173)) (lf 68723570860061) (lf 6241869851) (lf 3178765))) (node (node (node (lf 24740957888517) (lf 3260747) (lf 24740957888517) (lf 24740957888517)) (node (lf 8486322024707295297670) (lf 17047289928) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1630403) (lf 13134568226422340206660)) (node (node (lf 29139004465157) (lf 3473779) (lf 29139004465157) (lf 29139004465157)) (lf 12819243183) (lf 119860593524930) (lf 68727060930667)) (node (node (lf 120409073885339) (lf 125354795368476) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 121510330671253) (lf 16712007896)) (node (node (lf 87650737709102135901454371) (lf 123157516910646) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 103916399665309) (lf 53332555767885) (lf 3326235)))) (node (node (node (node (lf 1335443) (lf 3440941) (lf 1335443) (lf 1335443)) (node (lf 55528894341157) (lf 138550948364346) (lf 55528894341157) (lf 55528894341157)) (lf 35738356244535) (lf 123709890863261)) (node (node (lf 1302663) (lf 3391835) (lf 1302663) (lf 1302663)) (node (lf 1044931881915941000) (lf 17047388244) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 117111747289221) (lf 131407277777123)) (node (node (lf 117110136348821) (lf 12080021511) (lf 117110136348821) (lf 117110136348821)) (lf 62126769446953) (lf 909391) (lf 130307430383788)) (node (node (lf 8117288054694580748428) (lf 11275206696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 4362510377) (lf 1777753) (lf 139104060407996))) (node (node (node (lf 13221666949) (lf 3522875) (lf 13221666949) (lf 13221666949)) (node (lf 125905424130181) (lf 13422362691) (lf 125905424130181) (lf 125905424130181)) (lf 140200686117023) (lf 70925010329681)) (node (node (lf 14026940557) (lf 3424613) (lf 14026940557) (lf 14026940557)) (node (lf 102266259726498) (lf 16644866148) (lf 102266259726498) (lf 102266259726498)) (lf 8486466157489704943750) (lf 62129454243881)) (node (node (lf 7896026205551422750854) (lf 14362402902) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3691421747) (lf 1008921229322191048) (lf 111225898279995991999184944)) (node (node (lf 12819095703) (lf 16644407340) (lf 12819095703) (lf 12819095703)) (lf 846779546229620890) (lf 136903762026697) (lf 3285391))) (node (node (node (lf 9731907717) (lf 3211591) (lf 9731907717) (lf 9731907717)) (node (lf 100616656707747) (lf 16912449603) (lf 100616656707747) (lf 100616656707747)) (lf 106115691323553) (lf 6778806307)) (node (node (lf 12013707411) (lf 3309935) (lf 12013707411) (lf 12013707411)) (lf 8707655931444491223180) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 32437673631771) (lf 98966515908636) (lf 32437673631771) (lf 32437673631771)) (lf 3557187605) (lf 8043744303020015894674) (lf 1859795)) (node (node (lf 10805813393) (lf 16644472884) (lf 10805813393) (lf 10805813393)) (lf 35738221912093) (lf 104576584825608357357961242) (lf 3211535))) (node (node (node (lf 86321394720901) (lf 3178833) (lf 86321394720901) (lf 86321394720901)) (node (lf 2751766537) (lf 15033172047) (lf 2751766537) (lf 2751766537)) (lf 46734412161093) (lf 13134568226422339960868)) (node (node (lf 10182836931262867980292) (lf 3449251) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 16040452267) (lf 6241755149) (lf 68726792478765)) (node (node (lf 981886983952629915) (lf 17046929436) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228309031) (lf 990909030104334484) (lf 8389615675)) (node (node (lf 15235063971) (lf 16644489270) (lf 15235063971) (lf 15235063971)) (lf 139100906021021) (lf 53332555702301) (lf 3490077)))) (node (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 109964048269376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 34638576148527) (lf 139103053717661)) (node (node (lf 927837191354318982) (lf 3318163) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 32438613270563) (lf 14362214486) (lf 32438613270563) (lf 32438613270563)) (lf 7822338331541218279556) (lf 128108608413863)) (node (node (lf 47832446984211) (lf 12482723847) (lf 47832446984211) (lf 47832446984211)) (lf 106114751783085) (lf 1712209) (lf 62129856929839)) (node (node (lf 2214846491) (lf 98967589650476) (lf 2214846491) (lf 2214846491)) (lf 94905178124558541550665770) (lf 53332287332425) (lf 17114710206))) (node (node (node (lf 188423) (lf 3350935) (lf 188423) (lf 188423)) (node (lf 125906229436549) (lf 14228676692) (lf 125906229436549) (lf 125906229436549)) (lf 140200551866543) (lf 106390194929471084095537232)) (node (node (lf 11879587985) (lf 3359079) (lf 11879587985) (lf 11879587985)) (node (lf 90673421238057828838834188) (lf 16644882534) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 99135754527527676485877828) (lf 57731139051561)) (node (node (lf 10805764233) (lf 15301927012) (lf 10805764233) (lf 10805764233)) (lf 3959840787) (lf 5839167571) (lf 111225898279994892218925104)) (node (node (lf 53328528793629) (lf 102266661453876) (lf 53328528793629) (lf 53328528793629)) (lf 35738222026797) (lf 15101272265) (lf 3416479))) (node (node (node (lf 110512261111941) (lf 3375433) (lf 110512261111941) (lf 110512261111941)) (node (lf 127005875314855) (lf 13422420040) (lf 127005875314855) (lf 127005875314855)) (lf 869299194305052832) (lf 15504023779)) (node (node (lf 14161207443) (lf 3441009) (lf 14161207443) (lf 14161207443)) (lf 3288719403) (lf 745551) (lf 1117020816129196200)) (node (node (lf 50031738740763) (lf 10469531676) (lf 50031738740763) (lf 50031738740763)) (lf 11363464594523139899412) (lf 51133264076821) (lf 7986798679)) (node (node (lf 123708011454621) (lf 105565330604086) (lf 123708011454621) (lf 123708011454621)) (lf 68723570810925) (lf 120960977617050) (lf 3326223))) (node (node (node (lf 95118293049477) (lf 3391829) (lf 95118293049477) (lf 95118293049477)) (node (lf 128104447402149) (lf 2031695) (lf 128104447402149) (lf 128104447402149)) (lf 55530236715013) (lf 130307497435301)) (node (node (lf 14295408787) (lf 3391869) (lf 14295408787) (lf 14295408787)) (lf 8781505959783715651750) (lf 15906513101) (lf 68727060930637)) (node (node (lf 15944730714125) (lf 102265856147496) (lf 15944730714125) (lf 15944730714125)) (lf 105015642841239) (lf 103367511432038939215151174) (lf 70926889607261)) (node (node (lf 1351717) (lf 12482797626) (lf 1351717) (lf 1351717)) (lf 106115557073053) (lf 68725718556701) (lf 3359011))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3227943) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528894275619) (lf 116560715481146) (lf 55528894275619) (lf 55528894275619)) (lf 139100905971869) (lf 139103053766869)) (node (node (lf 647185) (lf 3359063) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 2080975) (lf 128104984289445) (lf 128104984289445)) (lf 117111747322053) (lf 1062977070777794724)) (node (node (lf 12147990677) (lf 3539325) (lf 12147990677) (lf 12147990677)) (lf 62126769446959) (lf 15906611405) (lf 59930162339885)) (node (node (lf 85837127663781805736230924) (lf 11274936360) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 104465887019158) (lf 119311441748119) (lf 14020088513050138345532))) (node (node (node (lf 10000343173) (lf 3359031) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565667) (lf 123158187999296) (lf 125905692565667) (lf 125905692565667)) (lf 106115691405487) (lf 53332690034775)) (node (node (lf 5435957257) (lf 3490145) (lf 5435957257) (lf 5435957257)) (node (lf 58827831861283) (lf 126458870415456) (lf 58827831861283) (lf 58827831861283)) (lf 56630687899719) (lf 1044962122311188646)) (node (node (lf 14429642899) (lf 13422362631) (lf 14429642899) (lf 14429642899)) (lf 106114751733905) (lf 53331750363153) (lf 131407076245678)) (node (node (lf 6375596055) (lf 109962706092076) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 15101272279) (lf 70926084087873))) (node (node (node (lf 1368199) (lf 3506497) (lf 1368199) (lf 1368199)) (node (lf 30239321546787) (lf 15301640259) (lf 30239321546787) (lf 30239321546787)) (lf 9371810785588751483038) (lf 123709823844512)) (node (node (lf 1543675923) (lf 3178857) (lf 1543675923) (lf 1543675923)) (node (lf 130303739125925) (lf 16913465468) (lf 130303739125925) (lf 130303739125925)) (lf 128107132035269) (lf 128108608659625)) (node (node (lf 14563942537) (lf 2031751) (lf 14563942537) (lf 14563942537)) (lf 12550856883) (lf 102157552558725185994768402) (lf 1007715)) (node (node (lf 53330676293649) (lf 12080242740) (lf 53330676293649) (lf 53330676293649)) (lf 68723570860085) (lf 6376104027) (lf 3178761))) (node (node (node (lf 7379454313395251101828) (lf 3162443) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6715398561535624495238) (lf 13422690376) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 680003) (lf 59930162520101)) (node (node (lf 29139004465171) (lf 3359091) (lf 29139004465171) (lf 29139004465171)) (lf 7449600047) (lf 1679555) (lf 109412288176133265261609002)) (node (node (lf 102815008792731) (lf 116558702215196) (lf 102815008792731) (lf 102815008792731)) (lf 103366241173668) (lf 12544200349672429617172) (lf 2040040)) (node (node (lf 8265006124671624773776) (lf 13893025846) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 106115557187741) (lf 68725718605909) (lf 3277079)))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 126456320278586) (lf 55528894308389) (lf 55528894308389)) (lf 9298023808194401632412) (lf 139103322218709)) (node (node (lf 1187975) (lf 3490135) (lf 1187975) (lf 1187975)) (node (lf 1044931881915957412) (lf 14227996756) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 117111478853765) (lf 108202919607636519910162470)) (node (node (lf 14295670933) (lf 11274616839) (lf 14295670933) (lf 14295670933)) (lf 35737416605713) (lf 663631) (lf 130307497500845)) (node (node (lf 121508719763613) (lf 123156577386536) (lf 121508719763613) (lf 121508719763613)) (lf 4362526773) (lf 972895731106496662) (lf 16980476092))) (node (node (node (lf 11074117765) (lf 3359035) (lf 11074117765) (lf 11074117765)) (node (lf 125905692598437) (lf 16644571200) (lf 125905692598437) (lf 125905692598437)) (lf 106115691372703) (lf 12913148743045081579550)) (node (node (lf 9731940489) (lf 3342691) (lf 9731940489) (lf 9731940489)) (node (lf 102815948431523) (lf 17047486560) (lf 102815948431523) (lf 102815948431523)) (lf 127008023060679) (lf 57731273498697)) (node (node (lf 100615985488019) (lf 14227767303) (lf 100615985488019) (lf 100615985488019)) (lf 864788446912512144) (lf 101553901283135817486237712) (lf 62129856913489)) (node (node (lf 12819112095) (lf 125355869110316) (lf 12819112095) (lf 12819112095)) (lf 855787295844221098) (lf 123709622493385) (lf 3227907))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 40134926016521) (lf 40134926016521)) (node (lf 56628540203047) (lf 1597552) (lf 56628540203047) (lf 56628540203047)) (lf 96718788228421268288176160) (lf 1859683)) (node (node (lf 82814444134824463330082835) (lf 3244399) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 130304812884109) (lf 8560262142083443769540) (lf 136904835899593)) (node (node (lf 118757994446984) (lf 2080903) (lf 118757994446984) (lf 118757994446984)) (lf 12550824083) (lf 14698602707) (lf 811059)) (node (node (lf 12953329823) (lf 123157382692916) (lf 12953329823) (lf 12953329823)) (lf 35738221977645) (lf 8255168603) (lf 3244301))) (node (node (node (lf 42334217805837) (lf 3293515) (lf 42334217805837) (lf 42334217805837)) (node (lf 1384489) (lf 14227767375) (lf 1384489) (lf 1384489)) (lf 1728707) (lf 13134568226422340206628)) (node (node (lf 46731190509573) (lf 3539315) (lf 46731190509573) (lf 46731190509573)) (lf 16040468655) (lf 5436448837) (lf 62129722712109)) (node (node (lf 120409073901723) (lf 10469900316) (lf 120409073901723) (lf 120409073901723)) (lf 103366241058964) (lf 990910679573217476) (lf 16712007896)) (node (node (lf 11208532131) (lf 125356540198966) (lf 11208532131) (lf 11208532131)) (lf 139100906021045) (lf 68725987057749) (lf 3375389)))) (node (node (node (node (lf 1597587) (lf 3457325) (lf 1597587) (lf 1597587)) (node (lf 55528357404677) (lf 17047175226) (lf 55528357404677) (lf 55528357404677)) (lf 35738356244527) (lf 139103322218653)) (node (node (lf 1433735) (lf 3490139) (lf 1433735) (lf 1433735)) (node (lf 1400875) (lf 123159664394326) (lf 1400875) (lf 1400875)) (lf 125907840311429) (lf 128108608643239)) (node (node (lf 117110136283269) (lf 12080701492) (lf 117110136283269) (lf 117110136283269)) (lf 62126769446929) (lf 1712335) (lf 138554371571884)) (node (node (lf 8117414157133615939732) (lf 16644374568) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 171528109326376) (lf 53332287348821) (lf 2089198))) (node (node (node (lf 13221798021) (lf 3277119) (lf 13221798021) (lf 13221798021)) (node (lf 99517413499013) (lf 13423370312) (lf 99517413499013) (lf 99517413499013)) (lf 105015911309487) (lf 53332689952801)) (node (node (lf 10805715081) (lf 3457381) (lf 10805715081) (lf 10805715081)) (node (lf 1417261) (lf 138553766936676) (lf 1417261) (lf 1417261)) (lf 1646665) (lf 57731273269289)) (node (node (lf 10805764245) (lf 15033171975) (lf 10805764245) (lf 10805764245)) (lf 3959857203) (lf 941365585509941392) (lf 111225344864161882050265136)) (node (node (lf 855771900802187414) (lf 138550008840236) (lf 855771900802187414) (lf 855771900802187414)) (lf 855786745484361882) (lf 14564368585) (lf 3293443))) (node (node (node (lf 92918464454789) (lf 3227975) (lf 92918464454789) (lf 92918464454789)) (node (lf 127004935774371) (lf 16913031292) (lf 127004935774371) (lf 127004935774371)) (lf 869299194305052832) (lf 7181492323)) (node (node (lf 14161191059) (lf 3342703) (lf 14161191059) (lf 14161191059)) (lf 8707709976289488486540) (lf 8560262142083443769480) (lf 1117020816129425608)) (node (node (lf 32437539397651) (lf 100066027552796) (lf 32437539397651) (lf 32437539397651)) (lf 4094074917) (lf 1744981) (lf 1859763)) (node (node (lf 12953329821) (lf 138550545711156) (lf 12953329821) (lf 12953329821)) (lf 68723839311917) (lf 14832853203) (lf 3244303))) (node (node (node (lf 95117487743109) (lf 3211601) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288670217) (lf 15301640271) (lf 3288670217) (lf 3288670217)) (lf 55530505183301) (lf 130307766132963)) (node (node (lf 10182981046450943836164) (lf 3187075) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12819226791) (lf 100344827939109294114897932) (lf 68727060930661)) (node (node (lf 981886983952621714) (lf 94569274638376) (lf 981886983952621714) (lf 981886983952621714)) (lf 3691307031) (lf 990910679573102740) (lf 8255266875)) (node (node (lf 11476983971) (lf 138550679928886) (lf 11476983971) (lf 11476983971)) (lf 106115557138605) (lf 68725987057693) (lf 3522845)))) (node (node (node (node (lf 1409392645) (lf 3424565) (lf 1409392645) (lf 1409392645)) (node (lf 95119098552483) (lf 12885549120) (lf 95119098552483) (lf 95119098552483)) (lf 34638576148511) (lf 139103053652125)) (node (node (lf 1187857) (lf 3375457) (lf 1187857) (lf 1187857)) (node (lf 58826892337187) (lf 16644751446) (lf 58826892337187) (lf 58826892337187)) (lf 8412634141899923931268) (lf 131407143526567)) (node (node (lf 47832447049751) (lf 12483354682) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 53331750395977) (lf 62129856897071)) (node (node (lf 2214846487) (lf 100067101294636) (lf 2214846487) (lf 2214846487)) (lf 94905178124558541550665754) (lf 123709622509781) (lf 17114710206))) (node (node (node (lf 319495) (lf 3375425) (lf 319495) (lf 319495)) (node (lf 6641602578041397330052) (lf 14362001475) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 140200551866527) (lf 106390194929471084095537184)) (node (node (lf 14027071633) (lf 3408231) (lf 14027071633) (lf 14027071633)) (node (lf 90673421238059478307602444) (lf 17047535718) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 99135754527523827993837576) (lf 62129453998121)) (node (node (lf 14563942551) (lf 15436144742) (lf 14563942551) (lf 14563942551)) (lf 12282405043) (lf 6107603027) (lf 1007735)) (node (node (lf 53330676293663) (lf 105565196386356) (lf 53330676293663) (lf 53330676293663)) (lf 35738222026781) (lf 16711950553) (lf 3449251))) (node (node (node (lf 11342585993) (lf 3408201) (lf 11342585993) (lf 11342585993)) (node (lf 100617059360931) (lf 116561655005256) (lf 100617059360931) (lf 100617059360931)) (lf 106115624206496) (lf 15369789603)) (node (node (lf 12013756563) (lf 3457393) (lf 12013756563) (lf 12013756563)) (lf 7449485359) (lf 876623) (lf 7315742763)) (node (node (lf 50031738707987) (lf 13087506460) (lf 50031738707987) (lf 50031738707987)) (lf 103915996995749) (lf 12544200349672429731908) (lf 7986798647)) (node (node (lf 12953329809) (lf 12214362166) (lf 12953329809) (lf 12953329809)) (lf 68723570810909) (lf 1810525) (lf 3522835))) (node (node (node (lf 112710479093893) (lf 3424597) (lf 112710479093893) (lf 112710479093893)) (node (lf 97318121824393) (lf 2031823) (lf 97318121824393) (lf 97318121824393)) (lf 55531042086981) (lf 1062977070778040516)) (node (node (lf 99516339626131) (lf 3416479) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 14027432077) (lf 68727060930605)) (node (node (lf 51129237020685) (lf 105564391079976) (lf 51129237020685) (lf 51129237020685)) (lf 100617327796375) (lf 103366625961301253300994070) (lf 14020102025499227553884)) (node (node (lf 29139809902627) (lf 13087752250) (lf 29139809902627) (lf 29139809902627)) (lf 139101174472877) (lf 105181121531399715726917660) (lf 3391779))))) (node (node (node (node (node (lf 1106053) (lf 3375401) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 117660227125306) (lf 29140078370853) (lf 29140078370853)) (lf 139100905906333) (lf 121510733455517)) (node (node (lf 647199) (lf 3408215) (lf 647199) (lf 647199)) (node (lf 128104447385737) (lf 117661971955796) (lf 128104447385737) (lf 128104447385737)) (lf 125907840344261) (lf 1892455)) (node (node (lf 14295474325) (lf 3383707) (lf 14295474325) (lf 14295474325)) (lf 35737416605737) (lf 14832738445) (lf 68726792233005)) (node (node (lf 88521223397525) (lf 13892911144) (lf 88521223397525) (lf 88521223397525)) (lf 100617260679318) (lf 119311441649815) (lf 14020102025498287898684))) (node (node (node (lf 11074084997) (lf 3473719) (lf 11074084997) (lf 11074084997)) (node (lf 125906229436579) (lf 125357211287616) (lf 125906229436579) (lf 125906229436579)) (lf 106115691405471) (lf 53332690034719)) (node (node (lf 3288604689) (lf 3514795) (lf 3288604689) (lf 3288604689)) (node (lf 10994736881380318601250) (lf 15033303136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 98530627489893313900199942) (lf 1071983720075411622)) (node (node (lf 12282224791) (lf 13422878792) (lf 12282224791) (lf 12282224791)) (lf 864788446912544936) (lf 62127843385361) (lf 139654017433774)) (node (node (lf 86441664369572614550798358) (lf 116559775957036) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911276699) (lf 136903762043081) (lf 3162371))) (node (node (node (lf 1630343) (lf 3522881) (lf 1630343) (lf 1630343)) (node (lf 56627600613411) (lf 15302418532) (lf 56627600613411) (lf 56627600613411)) (lf 9371810785588483047582) (lf 123709823778976)) (node (node (lf 1812111379) (lf 3441003) (lf 1812111379) (lf 1812111379)) (node (lf 130304812884139) (lf 2081016) (lf 130304812884139) (lf 130304812884139)) (lf 114912455598217) (lf 136904835915977)) (node (node (lf 87970997764232) (lf 16912449543) (lf 87970997764232) (lf 87970997764232)) (lf 12282388643) (lf 14430150867) (lf 1007699)) (node (node (lf 10625756967207516225552) (lf 13893009460) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 33539064438813) (lf 6241869907) (lf 3227913))) (node (node (node (lf 1155085) (lf 3195211) (lf 1155085) (lf 1155085)) (node (lf 8486285992611741450374) (lf 16644636744) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 811075) (lf 55531981545509)) (node (node (lf 46731190509587) (lf 3391859) (lf 46731190509587) (lf 46731190509587)) (lf 11879702699) (lf 1794253) (lf 1941613)) (node (node (lf 102814874558611) (lf 117658213859356) (lf 102814874558611) (lf 102814874558611)) (lf 103366241173652) (lf 119311307530389) (lf 2040024)) (node (node (lf 1335331) (lf 116560447045686) (lf 1335331) (lf 1335331)) (lf 139101174472891) (lf 51133398294557) (lf 3244315)))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 1204359) (lf 1204359)) (node (lf 55528088969221) (lf 12483166266) (lf 55528088969221) (lf 55528088969221)) (lf 9298010295745849426076) (lf 123709890928797)) (node (node (lf 1302673) (lf 3539287) (lf 1302673) (lf 1302673)) (node (lf 1044928033423917192) (lf 16644735060) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 125907571875973) (lf 108203214755541699262988326)) (node (node (lf 99516339626117) (lf 11275395112) (lf 99516339626117) (lf 99516339626117)) (lf 62126769446957) (lf 647239) (lf 139104127393965)) (node (node (lf 121508719730837) (lf 125355600674856) (lf 121508719730837) (lf 121508719730837)) (lf 3691421737) (lf 118761685827734) (lf 16980345020))) (node (node (node (lf 13221601413) (lf 3440955) (lf 13221601413) (lf 13221601413)) (node (lf 99517145063557) (lf 138551351017536) (lf 99517145063557) (lf 99517145063557)) (lf 140200686117047) (lf 1843297)) (node (node (lf 10805715085) (lf 3375461) (lf 10805715085) (lf 10805715085)) (node (lf 95669055742114) (lf 126459138850916) (lf 95669055742114) (lf 95669055742114)) (lf 7896134315035445444742) (lf 57731273498665)) (node (node (lf 118209782145171) (lf 14228185172) (lf 118209782145171) (lf 118209782145171)) (lf 864788446778294416) (lf 123709085556881) (lf 70926084202577)) (node (node (lf 10671579287) (lf 126455380754476) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 136904298930389) (lf 3252619))) (node (node (node (lf 9740061023700435124228) (lf 3342661) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 88858040197222780681601030) (lf 2031683) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 106115691421873) (lf 6913040483)) (node (node (lf 10134659219) (lf 3260783) (lf 10134659219) (lf 10134659219)) (lf 6936768500368374268044) (lf 7969930299079227113608) (lf 136904835899561)) (node (node (lf 118757994430600) (lf 92369446043676) (lf 118757994430600) (lf 118757994430600)) (lf 6863008549520194945170) (lf 14430134419) (lf 679987)) (node (node (lf 15100813471) (lf 125356405981236) (lf 15100813471) (lf 15100813471)) (lf 35738221977629) (lf 6376087579) (lf 3326221))) (node (node (node (lf 9887797112474236461060) (lf 3342667) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 57727649128487) (lf 14228774996) (lf 57727649128487) (lf 57727649128487)) (lf 1859779) (lf 13134550210374361710628)) (node (node (lf 46732801187861) (lf 3252619) (lf 46732801187861) (lf 46732801187861)) (lf 11745452199) (lf 6241755205) (lf 68726792478821)) (node (node (lf 837756402579759250) (lf 16644276252) (lf 837756402579759250) (lf 837756402579759250)) (lf 1499191) (lf 990910679573217428) (lf 8389615723)) (node (node (lf 11476967587) (lf 126456051843126) (lf 11476967587) (lf 11476967587)) (lf 103916399599773) (lf 53332555767837) (lf 3391773)))) (node (node (node (node (lf 1597603) (lf 3522861) (lf 1597603) (lf 1597603)) (node (lf 55528894275589) (lf 12885450816) (lf 55528894275589) (lf 55528894275589)) (lf 35738356244511) (lf 139103053717709)) (node (node (lf 1433759) (lf 3277149) (lf 1433759) (lf 1433759)) (node (lf 25841543503907) (lf 125358687682646) (lf 25841543503907) (lf 25841543503907)) (lf 125908377182341) (lf 131407277777095)) (node (node (lf 7822230220957683957892) (lf 12214255623) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 91880723694654925561987088) (lf 1695943) (lf 1957999)) (node (node (lf 8117414157133615939724) (lf 138549740404776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1531963) (lf 48934106603593) (lf 17114710206))) (node (node (node (lf 7231862348606289805445) (lf 3309887) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 1597519) (lf 125906229502117) (lf 125906229502117)) (lf 105015911309471) (lf 70925010313305)) (node (node (lf 11879456905) (lf 3506533) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131685) (lf 17047519332) (lf 26941055131685) (lf 26941055131685)) (lf 44535120453701) (lf 62129454227529)) (node (node (lf 10134659209) (lf 15033491552) (lf 10134659209) (lf 10134659209)) (lf 3959873587) (lf 1008921229322190992) (lf 111225898279995991998988336)) (node (node (lf 1318945) (lf 17047060524) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 16711885013) (lf 3326211))) (node (node (node (lf 11342520453) (lf 3260743) (lf 11342520453) (lf 11342520453)) (node (lf 100617059377319) (lf 2080835) (lf 100617059377319) (lf 100617059377319)) (lf 106115624304816) (lf 6913024035)) (node (node (lf 10403111059) (lf 3375473) (lf 10403111059) (lf 10403111059)) (lf 8707709974640019669132) (lf 8560262142083443753096) (lf 1117020816129425576)) (node (node (lf 50031738724379) (lf 102265050841116) (lf 50031738724379) (lf 50031738724379)) (lf 4094074901) (lf 51132995624981) (lf 1728691)) (node (node (lf 15100813469) (lf 17047126068) (lf 15100813469) (lf 15100813469)) (lf 68723839311901) (lf 14832853147) (lf 3260687))) (node (node (node (lf 95118293082253) (lf 3277139) (lf 95118293082253) (lf 95118293082253)) (node (lf 89464347790445215167578120) (lf 917583) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 55531042054213) (lf 130307766132933)) (node (node (lf 10537312403) (lf 3219847) (lf 10537312403) (lf 10537312403)) (lf 16040452263) (lf 14027432133) (lf 62129722662989)) (node (node (lf 1286173) (lf 98967321215016) (lf 1286173) (lf 1286173)) (lf 93696104730988573316399126) (lf 1761367) (lf 8255135803)) (node (node (lf 12013854883) (lf 17047142454) (lf 12013854883) (lf 12013854883)) (lf 106115557138589) (lf 68725718556749) (lf 3522847)))) (node (node (node (node (lf 4630618117) (lf 3473717) (lf 4630618117) (lf 4630618117)) (node (lf 99517145063587) (lf 13893107776) (lf 99517145063587) (lf 99517145063587)) (lf 11732417495893667069982) (lf 9298167940976811344076)) (node (node (lf 2214731789) (lf 3408225) (lf 2214731789) (lf 2214731789)) (node (lf 58827831877675) (lf 138552827412566) (lf 58827831877675) (lf 58827831877675)) (lf 8412670170696942895236) (lf 131407143297191)) (node (node (lf 10256632915856606773254) (lf 12885426183) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 106114751766697) (lf 62127843418185) (lf 13503516619794991923246)) (node (node (lf 4228128799) (lf 102266124582956) (lf 4228128799) (lf 4228128799)) (lf 94905178124558541550600218) (lf 14564384981) (lf 70926889525345))) (node (node (node (lf 581639) (lf 3408193) (lf 581639) (lf 581639)) (node (lf 8412490009117514285188) (lf 14362894422) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 140200551833775) (lf 106390194929471083827036192)) (node (node (lf 14027202705) (lf 3457383) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292645) (lf 2031728) (lf 97318390292645) (lf 97318390292645)) (lf 99135754527527676485877768) (lf 13282128667113555558440)) (node (node (lf 14563860617) (lf 917511) (lf 14563860617) (lf 14563860617)) (lf 12550840499) (lf 5704933395) (lf 974947)) (node (node (lf 35736342732817) (lf 12080144436) (lf 35736342732817) (lf 35736342732817)) (lf 68723839311931) (lf 16711885001) (lf 3482023))) (node (node (node (lf 13490069641) (lf 3424585) (lf 13490069641) (lf 13490069641)) (node (lf 127005338427555) (lf 117661166649416) (lf 127005338427555) (lf 127005338427555)) (lf 106115489988768) (lf 15504007331)) (node (node (lf 14161240211) (lf 3482023) (lf 14161240211) (lf 14161240211)) (lf 4228243499) (lf 876611) (lf 7449960547)) (node (node (lf 10404368998033204142098) (lf 109961632350236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 103915996995733) (lf 12544200349672429731860) (lf 7986667575)) (node (node (lf 15100813457) (lf 13087719478) (lf 15100813457) (lf 15100813457)) (lf 68723570745373) (lf 53332555817045) (lf 3178773))) (node (node (node (lf 112711552966797) (lf 3473749) (lf 112711552966797) (lf 112711552966797)) (node (lf 128104984289447) (lf 16912449615) (lf 128104984289447) (lf 128104984289447)) (lf 55531042021381) (lf 1062977070778040484)) (node (node (lf 117108525670547) (lf 3441021) (lf 117108525670547) (lf 117108525670547)) (lf 35737416622125) (lf 14832738501) (lf 62129722466349)) (node (node (lf 85837127663781805736280084) (lf 11274838056) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 105015642742935) (lf 103367511432038939215151126) (lf 14020102025499227553852)) (node (node (lf 55528088969251) (lf 109963645616186) (lf 55528088969251) (lf 55528088969251)) (lf 139101174472861) (lf 123709890978005) (lf 3227941))))) (node (node (node (node (node (lf 1204357) (lf 3408169) (lf 1204357) (lf 1204357)) (node (lf 55528357437477) (lf 123157785346106) (lf 55528357437477) (lf 55528357437477)) (lf 7084401006900703232156) (lf 139103053766813)) (node (node (lf 647215) (lf 3424599) (lf 647215) (lf 647215)) (node (lf 128104984289417) (lf 123159530176596) (lf 128104984289417) (lf 128104984289417)) (lf 112713432342661) (lf 108203214782563847118798918)) (node (node (lf 12147925125) (lf 10469212167) (lf 12147925125) (lf 12147925125)) (lf 26941055115281) (lf 15906480269) (lf 139104127590605)) (node (node (lf 88521223397517) (lf 116559507521576) (lf 88521223397517) (lf 88521223397517)) (lf 104465886920854) (lf 118761685926086) (lf 139104127525053))) (node (node (node (lf 13221568645) (lf 3227961) (lf 13221568645) (lf 13221568645)) (node (lf 99517413531813) (lf 126456722931776) (lf 99517413531813) (lf 99517413531813)) (lf 140200686117051) (lf 53332690001951)) (node (node (lf 5436088337) (lf 3539297) (lf 5436088337) (lf 5436088337)) (node (lf 96218878664867) (lf 16644833376) (lf 96218878664867) (lf 96218878664867)) (lf 98531217785703672605851654) (lf 1908841)) (node (node (lf 14429708439) (lf 1105999) (lf 14429708439) (lf 14429708439)) (lf 797232803100295312) (lf 62128917192721) (lf 62129856946257)) (node (node (lf 10805829787) (lf 117659287601196) (lf 10805829787) (lf 10805829787)) (lf 105015911211163) (lf 14564384969) (lf 3187075))) (node (node (node (lf 1122313) (lf 3547567) (lf 1122313) (lf 1122313)) (node (lf 56628540153895) (lf 15435874371) (lf 56628540153895) (lf 56628540153895)) (lf 1581121) (lf 123709555343520)) (node (node (lf 5570207763) (lf 3162479) (lf 5570207763) (lf 5570207763)) (node (lf 130304007577765) (lf 17047715964) (lf 130304007577765) (lf 130304007577765)) (lf 128107668906181) (lf 136904835915945)) (node (node (lf 118757994446996) (lf 16912539772) (lf 118757994446996) (lf 118757994446996)) (lf 12282388627) (lf 14698586323) (lf 1007667)) (node (node (lf 10805829789) (lf 116560312827956) (lf 10805829789) (lf 10805829789)) (lf 68723570860077) (lf 8255152219) (lf 3326217))) (node (node (node (lf 24740957921293) (lf 3244363) (lf 24740957921293) (lf 24740957921293)) (node (lf 8486322024707362447494) (lf 138551887888456) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 1614019) (lf 59930162274341)) (node (node (lf 46732801122323) (lf 3424627) (lf 46732801122323) (lf 46732801122323)) (lf 11879702695) (lf 1794243) (lf 62129722712165)) (node (node (lf 120407060603027) (lf 123155772080156) (lf 120407060603027) (lf 120407060603027)) (lf 99517749035156) (lf 117112149942421) (lf 16712007896)) (node (node (lf 2885984291) (lf 117659958689846) (lf 2885984291) (lf 2885984291)) (lf 103916399665325) (lf 68725718605853) (lf 3277083)))) (node (node (node (node (lf 1335431) (lf 3391789) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 16644522042) (lf 29140078338053) (lf 29140078338053)) (lf 1564735) (lf 139103322218701)) (node (node (lf 1433745) (lf 3359067) (lf 1433745) (lf 1433745)) (node (lf 1044931881915957384) (lf 138552693194836) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 125908377247941) (lf 108203214782563847118569510)) (node (node (lf 117108525670533) (lf 11543830572) (lf 117108525670533) (lf 117108525670533)) (lf 62125695672337) (lf 778319) (lf 138554371768524)) (node (node (lf 6936696433977169445004) (lf 126455112319016) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 4362526761) (lf 118211594469526) (lf 139104060407996))) (node (node (node (lf 11074183301) (lf 3473723) (lf 11074183301) (lf 11074183301)) (node (lf 125906229469349) (lf 17047224384) (lf 125906229469349) (lf 125906229469349)) (lf 140200686117039) (lf 53332690051153)) (node (node (lf 11879456909) (lf 3391845) (lf 11879456909) (lf 11879456909)) (node (lf 102266259734699) (lf 15301738596) (lf 102266259734699) (lf 102266259734699)) (lf 8486430125394151096454) (lf 62129454243913)) (node (node (lf 118209782210711) (lf 14362001415) (lf 118209782210711) (lf 118209782210711)) (lf 1466419) (lf 123709085524113) (lf 111225898279995991999184976)) (node (node (lf 12819095707) (lf 11543642156) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 15101272277) (lf 3260675))) (node (node (node (lf 9740205138888510980100) (lf 3162439) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 88859811084653856798556166) (lf 2031811) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691421857) (lf 7181475939)) (node (node (lf 10403094675) (lf 3285391) (lf 10403094675) (lf 10403094675)) (lf 8707709976289488486564) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (lf 1482805) (lf 14698569875) (lf 13651140118577370775602)) (node (node (lf 123708011454623) (lf 12080513076) (lf 123708011454623) (lf 123708011454623)) (lf 68723839311925) (lf 6107586587) (lf 3162383))) (node (node (node (lf 9887797121270329483268) (lf 3457357) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3288670245) (lf 14362001487) (lf 3288670245) (lf 3288670245)) (lf 1613893) (lf 13134568224772871192612)) (node (node (lf 46732801122309) (lf 3277175) (lf 46732801122309) (lf 46732801122309)) (lf 12819226795) (lf 5167947789) (lf 59930565189677)) (node (node (lf 981871590655615122) (lf 138548935098396) (lf 981871590655615122) (lf 981871590655615122)) (lf 4228309043) (lf 972894631594852500) (lf 8389615707)) (node (node (lf 12013838499) (lf 12214730806) (lf 12013838499) (lf 12013838499)) (lf 139100906021037) (lf 68725987057741) (lf 3440925)))) (node (node (node (node (lf 873787397950718084) (lf 3178801) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88253503491431971867082756) (lf 13087801408) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738356211743) (lf 121510330736797)) (node (node (lf 1695903) (lf 3211615) (lf 1695903) (lf 1695903)) (node (lf 32438747504683) (lf 126458199326806) (lf 32438747504683) (lf 32438747504683)) (lf 8412670172896167502018) (lf 131407277777063)) (node (node (lf 1237015) (lf 12214919222) (lf 1237015) (lf 1237015)) (lf 97318524526761) (lf 1958095) (lf 62129856929895)) (node (node (lf 8117414157133615890572) (lf 17047027752) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 94902964506261946789871642) (lf 53332287348809) (lf 2089150))) (node (node (node (lf 73735) (lf 3326271) (lf 73735) (lf 73735)) (node (lf 125905692565637) (lf 14227767363) (lf 125905692565637) (lf 125905692565637)) (lf 140200551866551) (lf 53332287299617)) (node (node (lf 14026940553) (lf 3539301) (lf 14026940553) (lf 14026940553)) (node (lf 90673421238059478307651620) (lf 15435956326) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 48933703852101) (lf 62129454227497)) (node (node (lf 14563860629) (lf 15301640199) (lf 14563860629) (lf 14563860629)) (lf 3959840803) (lf 1728595) (lf 111225898279995991730552880)) (node (node (lf 35736342749213) (lf 100067638165556) (lf 35736342749213) (lf 35736342749213)) (lf 35738222026805) (lf 136904298930377) (lf 3350935))) (node (node (node (lf 13490004101) (lf 3342663) (lf 13490004101) (lf 13490004101)) (node (lf 127005338443943) (lf 2080963) (lf 127005338443943) (lf 127005338443943)) (lf 106115624304800) (lf 106993846205060452603936802)) (node (node (lf 12013723795) (lf 3408241) (lf 12013723795) (lf 12013723795)) (lf 8707709976289488437388) (lf 647245) (lf 1049465172316979368)) (node (node (lf 32437673615379) (lf 105563585773596) (lf 32437673615379) (lf 32437673615379)) (lf 3557072917) (lf 46734814781461) (lf 15168323762)) (node (node (lf 106113677893777) (lf 102266795671606) (lf 106113677893777) (lf 106113677893777)) (lf 33538661785629) (lf 14698569883) (lf 3293455))) (node (node (node (lf 112711552868493) (lf 3375445) (lf 112711552868493) (lf 112711552868493)) (node (lf 92919941079177) (lf 1695856) (lf 92919941079177) (lf 92919941079177)) (lf 46734143692805) (lf 130307766132901)) (node (node (lf 12147925139) (lf 3375485) (lf 12147925139) (lf 12147925139)) (lf 16040583343) (lf 14832771277) (lf 62129722662957)) (node (node (lf 18143888236565) (lf 100066832859176) (lf 18143888236565) (lf 18143888236565)) (lf 105015642841255) (lf 65427317907527) (lf 2072701)) (node (node (lf 8338730055520019054755) (lf 105565599039546) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139101174472885) (lf 51132995575837) (lf 3277089)))) (node (node (node (node (lf 4630683653) (lf 3506485) (lf 4630683653) (lf 4630683653)) (node (lf 125905424130211) (lf 116561118134336) (lf 125905424130211) (lf 125905424130211)) (lf 11732412989545260630046) (lf 8265136760400524181660)) (node (node (lf 5435957261) (lf 3440993) (lf 5435957261) (lf 5435957261)) (node (lf 32438747488291) (lf 17047404630) (lf 32438747488291) (lf 32438747488291)) (lf 8412670172895966150788) (lf 1071984270166999238)) (node (node (lf 10671546515) (lf 12886007872) (lf 10671546515) (lf 10671546515)) (lf 97318390276241) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 6375612447) (lf 105564659515436) (lf 6375612447) (lf 6375612447)) (lf 94905178115550791936065562) (lf 123709622509769) (lf 70926889525313))) (node (node (node (lf 1122439) (lf 3440961) (lf 1122439) (lf 1122439)) (node (lf 8412526040113556504708) (lf 15033172035) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551833759) (lf 106390194929469984315408416)) (node (node (lf 7674638256168252833928) (lf 3506535) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 16912449648) (lf 97318390292621) (lf 97318390292621)) (lf 99135754527527676485861384) (lf 136904835916005)) (node (node (lf 10805747849) (lf 1106032) (lf 10805747849) (lf 10805747849)) (lf 12148170915) (lf 6107619411) (lf 974931)) (node (node (lf 53328528777233) (lf 13087703092) (lf 53328528777233) (lf 53328528777233)) (lf 33539064504365) (lf 9150593986187843240136) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 3457353) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005875298467) (lf 123158724870216) (lf 127005875298467) (lf 127005875298467)) (lf 565315) (lf 1035953273856082082)) (node (node (lf 7748434236364146507923) (lf 3506545) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 876635) (lf 8255299691)) (node (node (lf 10404369013426501148690) (lf 10469629980) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 99517816152213) (lf 12544182333624451366932) (lf 1684411688424226870)) (node (node (lf 15101075617) (lf 109963377180726) (lf 15101075617) (lf 15101075617)) (lf 106115557187765) (lf 68725987057755) (lf 3277077))) (node (node (node (lf 918828892453707908) (lf 3490133) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128104447402121) (lf 16913129596) (lf 128104447402121) (lf 128104447402121)) (lf 97926090784102505085681668) (lf 1044961022799544484)) (node (node (lf 117110136283283) (lf 3473789) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688749) (lf 15906480325) (lf 68726792429645)) (node (node (lf 85837127663781805736280076) (lf 13087604776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 855784546461073558) (lf 103367511405016791359471638) (lf 14020102025499227422780)) (node (node (lf 29140078338083) (lf 12482895930) (lf 29140078338083) (lf 29140078338083)) (lf 103915996946589) (lf 139103322218715) (lf 3309861))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x18ea564c38b13a1 0x1a222f0c5e10c46 0x156a565c24b0e36 0x27f45048a0308ea) (w 0x8741168016959b 0xfb41d382d2959f 0x1f3c4798816874f 0x2b463b8877c902f)) (q (w 0x1e2a569c7bb1035 0x182c3c44ad587ee 0x1eac476886695af 0x110256cc00309c2) (w 0x21e256dc08d011e 0x10dc2034add91f6 0x1f044224adf885a 0x2b8646e88b2908b))) (q (q (w 0x1eb43d54ae3903a 0x1f2c3d6c0030f57 0x5f4037815315cb 0x23d43e8406f8306) (w 0x2b9e00180890f52 0x5f4034815302a2 0x7c432f4ae98306 0x1c008823c95d7)) (q (w 0x208e482882295db 0x22b4577c9051171 0x2bce2a7875695e3 0x23e257ac5b50ec9) (w 0x2be641e8af791f6 0x23f243fc7bf10fd 0x16a452e4afb95a6 0x2bfe0f9826895fb)))) (q (q (q (w 0x1f62580c5f30c75 0xb5a3dbc0890f6e 0x4441b447d980ea 0x2c16471874e9607) (w 0x1dfa583c1dd0131 0x15242b64b098bf2 0x21fc40f4b0b81f2 0x2c3e48288f6961b)) (q (w 0x238e3a7877f11c6 0x161a588c42d0f2d 0x1f044104b138a8a 0x196436186a09043) (w 0x2c5e19d8382962b 0x2c662f681c10c75 0xe0a58dc6cd0cf9 0x3fc1b24b1d8242))) (q (q (w 0x2bdc46b4b1f8682 0x2c8e2a2858a9643 0x23e4592c8fb1139 0x1d9a594c63b164f) (w 0x22944514b2b8b6a 0x1d8a596c8431147 0x103c3cb4b2f8d7e 0x2cce32d87569663)) (q (w 0x219259ac5030e25 0x22427087d111ea 0x2ce638d8717166f 0x1d5a59dc90511a9) (w 0x19cc3ab4b3d83e2 0x2d06366876a967f 0xa325a1c6bf0ec1 0x2a6a5a2c6cf045e))))) (q (q (q (q (w 0x1e325a3c5bd0b4e 0x1b2c3b54b4987ee 0x27ec48d80169697 0x22c647888b093f7) (w 0xaec33788119022 0x28cc4928ace969b 0x2d3e2a480de959f 0x2625a8c0f9002d)) (q (w 0x2a325a9c92d14da 0x5a5aac5bd0b66 0x16f43b54a399472 0x2d6611389aa96af) (w 0x522406c8f51019 0x1e2a5adc5b301f2 0x89c1444b5d8e12 0x2c9443c4b5f863a))) (q (q (w 0xd92592c63f10f3 0x2d5a5b0c34101ee 0x23ec4074b638da2 0xf6c2fc8782901f) (w 0x2d9e1ea878496cb 0x157a5a5c5bd1695 0x2d442b74b698a72 0x1e2a5a8c7510cb6)) (q (w 0x2db63848b6b87f6 0x127a5b7c7bb113d 0x2dc626984d109ea 0x1e5a5b9c5470ad9) (w 0xcfc1b14b75884e 0xaec408867096ef 0xf1450848118e02 0x8741b14b7987ba)))) (q (q (q (w 0xa3c0f5823e96f7 0x23ec4574b7d8522 0x19c45c0c8d716ff 0x2625c2c7391707) (w 0x23744094b878636 0x1fca5c4c8ff1027 0xd141c247c18f82 0x6ac04c47f384a2)) (q (w 0xdfa5c6c2e91717 0xe1a5c7c251068a 0x21f25c8c2550852 0x2625c9c8b311ba) (w 0x227431f4425884a 0x2e5e571866c972b 0x2e66233846909a1 0x10b43ca4b9b802e))) (q (q (w 0x77c2dd814a973b 0x2e86244867e973f 0x23fa5d1c5b10ed5 0x2e243be4ba591ba) (w 0xd1c1c14b898576 0x21ec47887ee974f 0x2ea63b8877e8fdf 0x15ba5d5caf10d19)) (q (w 0x21fc2af4bad8a92 0x21564678854975f 0xd8a5d8c7971555 0x9641464bb38802) (w 0x13fc27e8788976b 0x2ee621f8382976f 0x2eee37285db0f11 0x2eca3f6c8fb0fd9)))))) (q (q (q (q (q (w 0x1c2433e4bbd8442 0x2f061108368977f 0x196433d4bc38802 0x2f1e10f828c978b) (w 0x5a5e4c2ef0131 0xd625e5c34b0692 0xf3c4d94bcd961a 0xaac1674bcf8796)) (q (w 0x2f4612a8098859f 0x22e25e9c4210705 0x17ac31f48b99676 0x7ac1484b3b8f3a) (w 0x10c404c4bd5851e 0x2f6622b8bd7885e 0x2f6e1e583b71339 0x1e325eec42b08a5))) (q (q (w 0x103c1c14bdf87fa 0x1ee63dc8b9497c3 0x1e125cac4030f19 0xe0a5f1c3d30e02) (w 0xc5c04c4be5886e 0xec40d58bc897cf 0x11520d3c1a7075a 0x108c2124bc98636)) (q (w 0xd0c21a8382884b 0x2fae15583b097d3 0x2625f6c21b0511 0x6ca5f7c4390876) (w 0xbac3cd4bf182c6 0x7340d58bb097e7 0x2fd61dc8a109763 0xeaa3dfc7bf0fe1)))) (q (q (q (w 0x10441cd47f18866 0x21942704bf7866a 0x2fe65c0873890cb 0x19ea5fdc65b0cf9) (w 0xaa43f84bfd8912 0x58c21a83ac8fe3 0xeaa3f8c7f10132 0xc745f64bff8556)) (q (w 0x21ee478887a9803 0x2be42254c0391fa 0x1dc4208877f180b 0xbd4175828e980f) (w 0x74c0ea8a229813 0x27441058ab09817 0x12ec05184b8981b 0x304629c857c981f))) (q (q (w 0x1c9417b82f10755 0xd6457d877c9827 0x12b260ac3330786 0x1ce260bc4b10d92) (w 0x306e1898c198a4e 0x19aa60ec8f50f51 0x218c2704c1f8c9a 0xbac04c47a78f4e)) (q (w 0x12ac58942eb8172 0x308e084856e9843 0x15aa612c21f0cf9 0x2c3c4154c278a8e) (w 0x30a60928098961f 0x19fa615c54b0b0d 0x19fa616c231092a 0x30be32c84890d82))))) (q (q (q (q (w 0x1f72618c5470ae1 0xc07987a511e6 0x30ce118828c81e7 0x233c4194c358d9a) (w 0x107e044841f0faa 0xf7c419c33d06c5 0x76c191845a986f 0x220e48288829873)) (q (w 0x1f22618c6031861 0x1384036886311e6 0x1df2431c51f0a4e 0x23e461dc66b0e86) (w 0x1b0c14548af915e 0x26b43638972987b 0x19c432682110416 0x1a8a4d6c6a70cd2))) (q (q (w 0x30fe32c84ab0d82 0x12f2620c1290709 0x2c1a621c6bb0a42 0x9c24c41cd839a) (w 0xa3433e867f09fe 0x3092583cc2d0462 0x19aa612c6590d86 0x22cc622c7830e86)) (q (w 0x20743dd87bd11fa 0x123433f47bb9036 0x206e0d681728f7b 0x311e17681f30561) (w 0x1ec627087b110d1 0xe02434c48f0d01 0x4e41444c4984a2 0x1e3c28381969897)))) (q (q (q (w 0x114a283c3fd03a6 0xe6c15d840f05f6 0x313e361867c989b 0x1d92628c1290705) (w 0x16a43b24c538b76 0x315e23a856298ab 0x315a5b4c47516d1 0x1d242af4c578b32)) (q (w 0x1bdc3354c598cda 0x17b462b4c5b8c9a 0x206a62fc0ed18bb 0x1ad4338481b81aa) (w 0x4a42c54c6188ea 0x3196326866898c7 0xe12433c86709c1 0x148431f4c67825a))) (q (q (w 0x31ae11a836898d3 0xe02636c22f06c5 0xb941574c6f84b2 0x2204422844a98e3) (w 0x21c447987ce98e7 0x16f43b24c758112 0x31e603e82d498ef 0xd6263dc6c50ec1)) (q (w 0x42c1b24ae395c6 0x1f463e8808898fb 0xd8a63fc6f30ef9 0x2e944594c8187e6) (w 0x2225d2c6691167 0x26218ac315102e 0x1a3240bc3210632 0x75c2124c838946))))))) (q (q (q (q (q (q (w 0x321e366867e990b 0x1df4644cb210e71 0x323645886689917 0x1e0c647cc030ab9) (w 0x319623a8c649923 0x1572649c2410709 0x17ac2ae4c958e8a 0x194c32a8ad8992f)) (q (w 0x326e38b8ad89933 0x326434686870492 0x134264ec6af08ee 0x16f43688c9f80c2) (w 0x157c5c986689943 0x328e29c859508ea 0x1d2c3c188b30cd5 0xfd41b54ca58e8e))) (q (q (w 0xd9c3aa856e994f 0x32ae1e18ba89953 0x32b664b8c030efd 0xe141c182f31715) (w 0x22be47d88ae9717 0xda2657c39113a9 0x1382658c33d07ce 0x9641c3486d90da)) (q (w 0x32d61e78a2e9967 0x32de3b885f30efd 0x157265cc4751569 0xe444cb4cbb961a) (w 0x32fe1e689d4997b 0x27d23dcc7b911f1 0x27d247cca9f0eba 0x221a660cabb0eb6)))) (q (q (q (w 0x220c42c488796de 0x128c5b7c4b90af2 0x19743ab4cc38d5e 0x1b4403084d4998b) (w 0x23b43e24cc78b7a 0x332608b857e8f8b 0x212a665c061051d 0x1e94001484b91da)) (q (w 0x7440cb47a591e6 0x188c2bc4ccd80ea 0x1841484ccf8a7e 0xccc1e1835899a3) (w 0x335615581f699a7 0x335e10d82ab0599 0x1a82619c0591865 0x1ce266cc2570e3e))) (q (q (w 0x1bec5574cdb8a42 0x14e42bf4cdd8e02 0x338602d80be99bf 0x52a671cbd70f2d) (w 0x10fc04c4ce58252 0xdf41444ce7887a 0x33ae1918b8699d3 0x33b610882051319)) (q (w 0x33be21584290131 0x262678c5370ac1 0xbc08a4cf38362 0x33de090814499eb) (w 0xe0c1c0812517a1 0x33e629c855c97a3 0x162267dc29d0731 0x155c3364cfd8246))))) (q (q (q (q (w 0x5d43104cff8e92 0x127e233849e9a03 0xeb2681c075031d 0x1e45e54d058baa) (w 0x2f2e2ea8d05031e 0x1f52683c20b1355 0x2a0c21247d5919e 0x24a42744d09884e)) (q (w 0x12d42bc49219242 0x17540c744b58c72 0x342e38a879a9253 0x33fc2ad4d0d8e6e) (w 0x344621387989a1f 0x1fc61f683430fe1 0x532689c1d708b9 0x2a0c6774d1580c2))) (q (q (w 0xdfa68bc42d1296 0x16321bfc0410086 0x323c3bf4d198252 0xfc08a8144991f) (w 0x346e0068041000a 0x1416281850505a5 0x1f92097c12f0705 0x1eae0ae80030f56)) (q (w 0x195c3da88391155 0x241458247e58006 0x2c160b283ac9157 0xe0a68ec31f0131) (w 0x196c0fb4d1f825a 0x2e3605c8b8c9a43 0x20c2415c9051055 0x16c6004831908e)))) (q (q (q (w 0x349602982889a47 0xa693c2b10599 0x30743f047a98f52 0x1f5404447e18006) (w 0x30762558c9e8fab 0x116a64fc4ab0d3d 0x32543bf4d29885a 0x34b617882ac9a57)) (q (w 0x12b2257c469095d 0x11a425844ad88d2 0x197e236865e8963 0x1c92575c46d15d5) (w 0x145c39047258a2e 0x1276233849c8e43 0x125a24dc4670935 0x11ac2a8449788ce))) (q (q (w 0x9a602182688aa3 0x1c8a131c04304c5 0x10c13247238a2e 0x99e021826684cb) (w 0x4c257fc2ed15fd 0x144c29841318082 0x14d628985348a63 0x18a289c5130a65)) (q (w 0x119c24c4063807e 0x14ce19f8bbc8933 0x1e6a175c51705d5 0x142c2944bbd886e) (w 0x129601e84a48a53 0x12a2253c03d094d 0xdc02644a9807a 0xde01b804e809b)))))) (q (q (q (q (q (w 0x18a2027c45f08fd 0x143c315447f8a1e 0x18ae288871c8c53 0x14aa240c45f0901) (w 0x119432b452b8a16 0x150e23185428caf 0x472127c03b049d 0xec12640398072)) (q (w 0x9360308b44823b 0x305a38ec33f1785 0x1d6c5654b4588d2 0x2f0e1a183829597) (w 0x306a283c61b0a0d 0x10fc3cb4c178f46 0x2dc65cc8b709837 0x69a5a8c46d16a1))) (q (q (w 0x145c6094097812e 0x2e662328c98834f 0x2c1a603c3bd180d 0x142c4314b078016) (w 0x304e3ac8cc290c7 0x12d25e5c4e71795 0xf1457444b58b2e 0x32662388c9c95d3)) (q (w 0xa3dac7b50005 0x1ecc00147af8f5e 0x1ece3e980888007 0x2223e7c7cf0111) (w 0x1f6c06540898fae 0x6963fa81a48197 0x7a23e9c7fb03d1 0x21ac27041e98ff2)))) (q (q (q (w 0x13ce43784f289c3 0x17422a1c8750a85 0x224c2e847d79122 0x174644785d08fb7) (w 0x1b8a32bc8a90cad 0x23943a746e3918a 0x1fe6473874e8feb 0x1d3a3fdc8eb0e9d)) (q (w 0x23bc3af474f91d2 0x7a648281e88ebf 0x217a2e8c9050ba1 0x237445e485f91ba) (w 0x21be46e88da90d7 0x2182279c8dd09e5 0x22944454861914a 0x1f6e45287da90eb))) (q (q (w 0x1f5a3e9c8fb0fa5 0x23ec3fa47d791f6 0x2176478885c8feb 0x20523fcc8f10ff1) (w 0x211c4054815908e 0x32e42380ca9017 0x213a0d2c8470349 0x23cc463484791e6)) (q (w 0x1f3e47987ce909f 0x21923d4c8f50f51 0x23b4429486591ea 0x1ff647687fc90a7) (w 0x209a401c8ed1005 0x233c466482791da 0x1ebe46787ae9117 0x222001c8990005))))) (q (q (q (q (w 0x226427040899132 0x1f1e41c87c689c3 0x1fa23e6c8390f99 0x20e441b47e99072) (w 0x1ed641c87b4906f 0x5a236c46d002d 0x138c00b446788ce 0x11ae235801689c7)) (q (w 0x5a234c469002d 0x28d400b44e789ce 0x223e51980169073 0x5a448c9a1002d) (w 0x295c00b489392fe 0x229652280169133 0x5a454c95b002d 0x26fc00b48bd947a))) (q (q (w 0x231e50b8016918b 0x5a466c9dd002d 0x294c00b48cf949e 0x2376520801691b7) (w 0x13a200bca4b002d 0x2c27440138026 0x5600a84e88017 0x129a252c4610949)) (q (w 0x118425444a788c2 0x129628684a48953 0x12a2253c50d094d 0x145425744a98a1a) (w 0x12b628a84ac895f 0x2bfa258c5150961 0x11423444e98086 0x20e6493883888d3)))) (q (q (q (w 0x223a28ac5151689 0x243c448488f924a 0x224e48688929123 0x229244cc94b1131) (w 0x242445448a59272 0x22f649888bc9153 0x2312472c92d1471 0x247c46348c59226)) (q (w 0x233648b88cc918f 0x236a467c943119d 0x24d446e48db928e 0x5e49f801691bb) (w 0x305204bc091012d 0xfb45e548e78ee2 0x23ae3ad8c9891d3 0x15c2476c01311c9))) (q (q (w 0x167409848ef8eaa 0xeba478c14d028a 0x23ce212809902c6 0x23d64c686f31321) (w 0x22aa47dc6511155 0xc8447949058c9e 0x2fa479c3e10632 0x10dc1d5490980a6)) (q (w 0x10d41d749278686 0x13fc2b8492d82c6 0xd24273495b8a06 0x10dc1d9497f8696) (w 0x1c3c16b49a18686 0x2f0a4dfc4950066 0xf842298817024a 0xc7c14449dd8842)))))))) (q (q (q (q (q (q (q (w 0x494219809900b6 0x86c12883850702 0x3540984a178686 0x7040be40d5835a) (w 0x2341934a338be6 0xeec1e8899c946b 0x19f427f84989473 0x1afc32c8a3d8cfe)) (q (w 0x253c1dc89549483 0x190c5534a399472 0x292e1868738948b 0x1ce2527c20718b5) (w 0x4c4674a538612 0x1e5c4ea4a57802a 0x23b600a88ec95ff 0x2d1600a80131151))) (q (q (w 0x2f2e00a801313f5 0xd9260ac6e50e71 0xd8a62dc34101f6 0x327619f8c998442) (w 0x233a661c6f718c1 0x2af2697c10d01f6 0x2c4634d318622 0x2312699c0150026)) (q (w 0x34d600a80130016 0xaea69bc53d0ab9 0x7a2033c30700ce 0x295a183c2990caa) (w 0xc845ec4a578016 0x2c5e54d3988ba 0x1ae423a8c589797 0x34ee326868c98b3)))) (q (q (q (w 0x129a69ec85d11b1 0x21b2429c7b310a6 0x19b269fc5dd0bd2 0x14845c24d4188ea) (w 0x2b625c2c3090dee 0x35160738d4381de 0x1a7c35182f50e49 0x352611a8bb29a8f)) (q (w 0x19f26a5c33b06c5 0x9926a6c6590d7e 0x3643ab4d4f85e6 0x354607d88c681b3) (w 0x1cc26a9c8a311bd 0x7ac1324d559702 0x1e4a6abc38505e6 0x81c3354d598e2a))) (q (q (w 0x27164e28d349ab7 0x216a69ac40512a1 0x1c243c44d5d96fe 0x341e1028d069abf) (w 0x34ca5a2c00b1689 0x19345054a1d943a 0x10ac40b4d338d8a 0x1f226b0c45d08ae)) (q (w 0xadc036829d0f4e 0x103c6854d638576 0x23b600588ec9a17 0x359604a808d0655) (w 0x359e24286c10cf5 0x35a6373864f0cd5 0x35ae4f88b111589 0x8cc11080fb11b5))))) (q (q (q (q (w 0x352c1b289b312de 0xcec1da83b90776 0x35be1fd8d609adb 0x2c00a80131125) (w 0x35ce119836a9ae3 0x21924c2c9851ae1 0x35c66b4867108f6 0x7f43288cff1155)) (q (w 0x22aa6bbc3371aeb 0x18fa6bcc46308ca 0x22542fd4d7b89d6 0x13b42af45fb8f62) (w 0x23ec24044ed8aba 0x1e9c3da8849066e 0x11b43ab489590da 0x100c4a748fb88d6))) (q (q (w 0x144439b4d7d8802 0xcec1b24d7f8a16 0xfdc20189569b03 0x36162ee863a9b07) (w 0x361e4d482351541 0x1eb43e8871910cd 0x6fc31f47198f52 0x362608689fa837f)) (q (w 0x7f43354d8b81f6 0xc24188899e83fb 0x363e20787949b1b 0x1a226c8c0af08b9) (w 0x4c00b4d938482 0x29de53b80150016 0x236a476ca6d11d9 0x29fc00a800b0026)))) (q (q (q (w 0xb8463a852894db 0xe0a53fc7310e72 0x10b41c04c75885a 0x1bd44324d958676) (w 0x1a026b8cd691ae2 0x2fcc1934d978cb6 0x366638b868697e7 0x2cda6cdc54b0ead)) (q (w 0x36765398a43126e 0x367e32c86c10cf9 0x22aa0fec65103f9 0x117c2ad4da18fca) (w 0xd044664da388c6 0x142c28786389b4b 0x259c1ff89a89b4f 0x25ac1ff89ae9b53))) (q (q (w 0x24cc51f8b369b57 0xef41e189ba9b5b 0x320611a8c809b5f 0xdac1a0833f1b11) (w 0x256459b4d8986c6 0x19443d64db1920e 0x1d243464db390ce 0x36de32786689b6b)) (q (w 0x36e63b883c91611 0x36ee08680fb11c9 0x66e0cd81a30c75 0x157a6dec64f1ab5) (w 0x1bcc5064dbf8a7a 0x1f626e1ca091b83 0x29c46d647d98642 0x23f443d855a9b5b)))))) (q (q (q (q (q (w 0x153c1a087569b8b 0x106c20c87b29b8f 0xdac070855e9b93 0x19c433481f90e92) (w 0x115a6e5c87b1162 0xc8422e4dcd99de 0xbc1108d509b9f 0x354619d8d4b06ca)) (q (w 0x1cc4293851f1671 0x1b744554b398e72 0xd0419f88ce9ba3 0x35461ff8d509ba7) (w 0xd9a6eac85f10f9 0x4344664dd78676 0x8e44484dd992a6 0xdac1a0833f046a))) (q (q (w 0xfe44b34ddb86ca 0xfcc69c4ddd9352 0x1bec1848c8a9a73 0x178c6e2877e9bbf) (w 0x1fa44364de18a76 0xe641cd86db02ba 0x19a43a4855a8db7 0x379623a86b91bc7)) (q (w 0x1a7c6f3c2f504c5 0x1c046ad4de98d46 0x35d410687b49bd7 0x1cfc29e8cff10da) (w 0x156c37f86ed0e9a 0x1ae462b8de51bc2 0x22c443d88f708ea 0x16642f5877f11fa)))) (q (q (q (w 0x1df4590872e99ff 0x2b8447f877c9aeb 0x37b66f587011bcb 0xd946a582211b75) (w 0x1a1a6ddc33b07fe 0xd041b24def8e2a 0x8cc11089fb1b16 0x26e44ce89551b12)) (q (w 0xed41e783d307aa 0x362e59087309b13 0x15ba6f8c3f512a9 0x37ce244867f0ea2) (w 0x37d61a2834708cd 0x2b62591c1291645 0xe126fbc53f0a82 0x1bbc6de4df98676))) (q (q (w 0xe0c1308c289b7b 0x190a614ccef0702 0x35c0984dfb8bfa 0x37fe018849a9bfb) (w 0x2c5a412c86b1049 0x91464d4d579aae 0x9165cc868d0d0e 0x13325e9c34317a5)) (q (w 0xf9c1b14c9b88de 0x19a2700c227067a 0x7cc1564e039aaa 0x2c161a58b049c0b) (w 0x38125ffc34917fd 0x2e4c3384e0585da 0x381e23a86b918ae 0x27164e283911309))))) (q (q (q (q (w 0x1a343d488510949 0x382639f85390a7a 0xf1c4ab8d51133d 0x35464fb83c91b5e) (w 0x35b66b683b713a5 0x1bec2258af90ef9 0x21bc4204af9861a 0x36261de8d889c17)) (q (w 0x38361e783bd1371 0x27ca707c7f911f9 0x1cd2708c9d70ee2 0x119a3c0c7811642) (w 0x16cc2b74e13892a 0x15c433c87909c2b 0x3866117836a9c2f 0x1a8a70dc7550ad9))) (q (q (w 0x2bbc3464e1d8cb2 0xd0419f8e129c3f 0x1762709c3671952 0x37bc3c94e2181b6) (w 0x284c42c8def95de 0x354c39c4e238972 0x8744fd4d538c7e 0x1b343b14e25845a)) (q (w 0x38a643a88be9c4f 0x31b2715c4fd0d05 0x7046a94c6d87ee 0x17b429085990f46) (w 0x41c07b89fa9aa7 0x27f42ca8acc9c5b 0x27f2717c5390aa6 0x1a9c630866b1a66)))) (q (q (q (w 0x38c65c9855a9a67 0xbdc3914e338cd2 0x221271ac7970f26 0x15742bc8e3795ba) (w 0x18cc2c04e398a72 0x38ee5ef89548c67 0x2804303861b1795 0x2f2e5888a129403)) (q (w 0x1172500ca010f19 0x38fe0eb8e3d8646 0x33bc0e48b8708a9 0x1c8a5c3ce3f1b9a) (w 0x37363cb8793085e 0x128c7114e419426 0x193423a85210eb2 0x1b1c5048a0d1416))) (q (q (w 0x1a9c6298a070d9a 0x16f44fe87630b22 0x28143b285b51406 0x1a1436b4e2398aa) (w 0x176c2f68e3a9c87 0x28146298a071c5e 0x280c2de866118aa 0xdaa71dc7650b6a)) (q (w 0x26741fb85331c5a 0x7e410582071372 0x1bdc5b5899c9c8b 0x2b847228d330dca) (w 0x1d8c5068e3b10fa 0x25e43b285b51406 0x2cbc7204b6b9c46 0x1a1a5b5cb6b1412))))))) (q (q (q (q (q (q (w 0x2bd450148b99172 0x38ee1038c611a67 0x1e4c3cb843d0e45 0x38ec50486bf1426) (w 0x148439c88d716fe 0xc446298a070f46 0x31dc4fe8b6b13ee 0x25542028a009c77)) (q (w 0x16f450189fd1aa6 0x38ec4ce876515ea 0x27dc1888c53140e 0x1572500c76316d6) (w 0x68c59b4e3b95ba 0x333c2bc82e30096 0x112c39b8c430afe 0x217443787590946))) (q (q (w 0x22845058883108a 0x1afc44d88a7113e 0x17b40e08a090c7e 0x255437b86eb0dfa) (w 0xed42008403133a 0x14e41c889b90f16 0x280c4fe8a050a42 0x2bd42c885bd0b52)) (q (w 0x280437287630eca 0x1e8c48c89f913fe 0x27dc1888c53140e 0x1a9c3b142e396d6) (w 0x140c3c642e385c6 0x1e2c453c7110dfb 0x39062d88c7a9403 0x1cda722c6f70e61)))) (q (q (q (w 0x275a723c5210d76 0x2dac4fb82e3071e 0x1cde45c873685c7 0x25e25b5c6c70ec5) (w 0x3512171c2e31c46 0x19ba6a2c5dd0bd2 0xb8c5064e238e92 0x39262458c2285c7)) (q (w 0x2162725c10306c9 0x12e43438e4d95de 0x394629c85789c9f 0x156a649c32f1925) (w 0x3340984e5390f2 0x1f240364e55829a 0x16942574e578f9e 0x89c5d94e598962))) (q (q (w 0x18f6290863c9cb7 0x19fc33e87070931 0x205c22a4e5d8cb6 0x158433387829cbf) (w 0x208443b88f706b2 0x25e23fdc7fb1156 0x30c238801f048a 0x2b3464b855b0d9a)) (q (w 0x2bbc56e8cdf199e 0x27fc42c885b1106 0x1d64353891913f2 0x17ac29c89fd0946) (w 0x9161718a111406 0x3986266846f0cd1 0x375a731c10b1951 0x189c20f4e2d9c5a))))) (q (q (q (q (w 0x399611989fa883f 0xed433588b30f09 0xcec6eb836503f2 0x39a62538cce9ccf) (w 0x18e2443c8870af1 0x12f2593c77b164e 0xe2735c6af0946 0x1c6c39b4e6d8186)) (q (w 0x322a737c6af0946 0x2272738c6f30d6a 0x375425f4e3b9c76 0x9c019828c9bab) (w 0x8c017828c9ce7 0x2ca6594877e9ceb 0x32b629c85eb1959 0x364a5d1c6d11745))) (q (q (w 0x2ec2664d938e2a 0x39e63a1877a9cef 0x21ec57088fd0cd2 0x17ac3ce8acd10fa) (w 0x12cc37986610aa6 0x281a566c4750d6a 0x281429c8acd0b76 0xb8c50887650b22)) (q (w 0x39ee3b285a9141a 0x1d9473d85bd13f9 0x322664487849cf7 0x25e45e5839113ed) (w 0x39ec50487630d9a 0x7246778e5e9cf7 0x39ec6994e5f83ae 0x1bcc1058c1e9cf7)))) (q (q (q (w 0x281c2f58e2e983f 0x21fc2d485bb140a 0x2bd45018c65116a 0x27f45058a090de6) (w 0x28443688b6b1c4e 0x1d8c353876505c6 0x39f61848c889c5f 0xd9411a83b5133a)) (q (w 0x1d8c353833b1bae 0x1e742f58e2f12f2 0x14e45668a090a42 0x2bd450185a9140a) (w 0x281c2c885bd13fa 0x39ec4dc87650b76 0x354a73fc2e31422 0x2f2c4aa89f70622))) (q (q (w 0x1d8c3538e7f0206 0x2bd45018e2f12f2 0x16ec50385bd13fa 0x2f2e73d89b90eca) (w 0x267411a8d971c59 0x11bc5e586e50df6 0x282c25182450972 0x14845668a09165e)) (q (w 0x27f45028a070a72 0x16f42d485bb1406 0x1a9c1718a1115ea 0x26e43b285910ec6) (w 0x17cc6444bcb9cf6 0x2f2c5064e2d8a42 0x38be435887c9797 0x283429088eb0971)))))) (q (q (q (q (q (w 0x217c2bf8ccf0232 0x21dc43e888315de 0x1d7448c89f913fe 0x281c2518bcb13ae) (w 0x188c59b48eb8a72 0x221c31c4e7b8c4e 0x1c6c0258e7b110f 0x128c3ce85211886)) (q (w 0x3a0657b88849cff 0x1a3c3298e7f1419 0x27fc42f886b0d1a 0xb8c508891913f2) (w 0x2f2c4eb82470eba 0x246650384a30d66 0x2cec02381b50289 0x283412285211886))) (q (q (w 0x22842bf81170ec6 0x156c23889191112 0x17ac4758c9701c2 0x2f2c4eb875d0946) (w 0xb8c50886b30966 0x281c2da8a030a72 0x9163b285910b76 0x28f2475c47516dd)) (q (w 0x37a42da800903d6 0x1afc32c8b430d46 0x14e45668a0c9233 0x16ec2da8a071406) (w 0x28241718a110b22 0x282c48c876513f3 0x246c2ba84ad048a 0x91613584b31796)))) (q (q (q (w 0x9161228c551409 0x1dfa48ccadd0ab5 0x1b1c3b4491b8ede 0x28443668dc293ff) (w 0x3a043bf4acd85c6 0x12e25b7c76f199e 0x34ca5e5c6691aba 0x165c2518bcb08ea)) (q (w 0x28342908c55140a 0x2b36355864d159a 0x2f2c23a8b2b1405 0x1aac32685970946) (w 0x16a43b44d338a42 0x28346998a051abb 0x28245668dc11412 0xb8e71382e31422))) (q (q (w 0xb8c50586c71ab9 0x2cbc4fc8766941b 0x282c3638a0d140a 0x314c50342e385c6) (w 0x916122897905c6 0x9161228c7713f9 0x12fa171c1050ae5 0x380a4fcc7391a7a)) (q (w 0xd044fd49fd8de6 0x225c23f4a0b867e 0x1bc43be447f90ca 0x9041464a0d8eda) (w 0x1ee63dc8784959b 0x2f2a699c7450f05 0x28c39c4d3d8946 0x379c64f40a18142))))) (q (q (q (q (w 0x262051c659187e 0x19c20ebc1d70392 0x80c3d64d5d8416 0x283e1228a0e9b83) (w 0x5226e1c7550b11 0x52a701c14d0352 0x10bc3ca4e7f824a 0x12d2742c71f1d07)) (q (w 0x179c48d44b58c46 0x4a42ce858c8bcf 0x3a1e0908b5a9237 0x264744c125070d) (w 0x33be191831b19de 0x19a26d9c64f1b65 0x3a362af8e8b8e92 0x1dea581c3ff1605))) (q (q (w 0x145c3c94e8f992a 0x24841a688fa9d23 0x1762749c0130016 0x3a4a067c54f019e) (w 0xf141cd4e93802a 0x2dde1128b769d2b 0x3a5e17782f303ed 0x3a6653d870714ad)) (q (w 0x2d1274dce530c71 0x317c4ea496192c2 0x2d1655a8a691522 0x8c410f84690d45) (w 0xd1c6334e9d8cb2 0xf6c1e68a2c98cf 0x2ca62f98b289d3f 0xa3268ec2e91a39)))) (q (q (q (w 0x2afa750c28b016a 0x28bc751c7a10f46 0x3a9e1a284689d4b 0x2b4c43f88fd1a55) (w 0xe4450c4ea9903e 0x164c4c44eab9302 0x127a756c9871316 0xe344ec4eaf804e)) (q (w 0xe2c4bb4eb18722 0x12ba759ceb112f6 0x8c0a546998d32 0x18c0a54eb5828e) (w 0xd1412f83849d6f 0x219c15087b29d73 0x40403d81908543 0x5743b9839a80f7))) (q (q (w 0x5763ea87e7166e 0x18a23f3c05f0521 0x3342314c7a9112e 0x1aa434448978da2) (w 0x3af65778ebb8c9a 0x18ea75fc3ff06d5 0x1aa4335463b9c76 0x155c4714e3b8c9a)) (q (w 0x1dec47e88b10cde 0x3b063798e3a8aaf 0x15b42b580ff08cd 0x114c17c81d69d87) (w 0x3b1e75483589d8b 0x3aa666983c31d51 0x3b26510830d134d 0x3b2e47e88b10cdd))))))))) (q (q (q (q (q (q (q (q (w 0x1cd2766c3e906c9 0xcfc5bd4ecf8e2a 0x874116889896f7 0x3b4e3b882449da3) (w 0x3b561da88331b11 0x18ee0e085ed0c75 0xd5c3c28c03192d 0xa421a9c5eb06a6)) (q (w 0x3b6602c8ed78462 0x133a76dcb210ef5 0x15fa02cc059091a 0xd146244db59b6a) (w 0x3b7611482909893 0xa3a76fc31f00a6 0x3b02770c28b004a 0x15fa771c6f31bca))) (q (q (w 0x1d0c3a2868d1c52 0x7e41b34ee58eb2 0x95421e83809dcf 0x10402183849dd3) (w 0x15b427e849a9dd7 0x124401a4eed8ade 0x3b4e769877c9ddf 0x1ee62f981c10f71)) (q (w 0x3bc610e822d08d5 0x1524778875506cd 0x2bbc39686869de7 0x193463288ad1796) (w 0x37bc43b4ef588ea 0x22e645c872e9bdf 0x318277bcb6b1c69 0x1c40c74ef986ae)))) (q (q (q (w 0x22c477c8e8c9df7 0x3be635a847510f6 0x3bf61ec821106b1 0x23f443d88b11bc5) (w 0x10c1c34eff8f06 0x2b8c71d4f018082 0x1e4a781c6f70422 0x21d445a4f058e46)) (q (w 0x3c262a887569e0f 0x11d42908dd518ad 0x3c2e200878a9bab 0x117422a842f03ad) (w 0x1c5c14e86e29e1b 0x1a343e988ba8dc7 0x1d6c12482990402 0x3b4a124c3350c9a))) (q (q (w 0x288a3e9c3b507d2 0x3bfa769c79d0f3e 0xc424c4f0f88ea 0xe140d883809e23) (w 0x11cc23c8ad89e27 0x1aac3268c829e2b 0x148c0e1863e9907 0x1534096858e8a47)) (q (w 0x34ee3558d3a825b 0x3c5e32e82530d41 0x19fc173865904d1 0x8c73a80310522) (w 0xb243894f198012 0x27341c689ea9e37 0xc6c0eb4f1d931a 0xa4278fc45508ae))))) (q (q (q (q (w 0x2e1a790c32300a6 0x1bdc71d4b8787fa 0x186c3c74f238422 0x202c13a478f87fa) (w 0x95421983809017 0x11425644338686 0x351e32c8d46895b 0x3c963aa837b0b1d)) (q (w 0x3872793c6fb1565 0x1b3c6194f298d86 0x163c26085889867 0x34961148d248983) (w 0x3cae21083430701 0x26c2796c4750abd 0x4b44674f2f8422 0x1f9e19187e6825b))) (q (q (w 0x233a798c2591e51 0x29439a4f33868e 0x2c8c54640a5814e 0x16442cb85991536) (w 0x14240c4816e814f 0xaf416183ad017e 0x1c01980250582 0x1aac33542c180e6)) (q (w 0x151454d42c38c9a 0x4c44c4509951a 0x52a591ca83002a 0x3cd6046805b0262) (w 0x12e279bc8b30f05 0x1e1279cc5210d5e 0x2cc0314f3b8f3a 0x3cfe70181309e7b)))) (q (q (q (w 0xd9a48cc91910b5 0x22b27a0c107045a 0x11c4054f439156 0xa4417382689017) (w 0x3d1602a8c3504d3 0x3b42f68cbb06b1 0x3d1e07b88989977 0x45c02380e10291)) (q (w 0x21fc2bf84bb0abe 0x22b445a888310c2 0x193435584750cda 0x3d262ca84a30a72) (w 0x11d43468e2f0abd 0x193429c84a30b2a 0x32e665c8a689c5f 0x215c43684a51b31))) (q (q (w 0x9960f98264894b 0x14ec29e87b50949 0x2a0c0058b22894b 0x1e40b288989647) (w 0x36661f681970326 0x12c2257c045095d 0x11428a44b1808a 0x39660228e588a2b)) (q (w 0x1a62505c33d1415 0x29ec52b46998086 0x25e046809694af 0x1f6253dc3bd1ad9) (w 0x19646b347d987f2 0x35466c48d509acf 0x1626b6c6cf1db1 0x1aac63240598d9e)))))) (q (q (q (q (q (w 0x349618f8d2498cb 0xc1a519c3d51465 0x1dbc6f04307866e 0x28e36080a29bc3) (w 0x3a7265bc3c9196d 0x30cc5834e9d8d86 0x2e2e7758b8a960f 0x37da4afc95f1b61)) (q (w 0x2472e4c3388c6 0x307e3588c1e9b63 0x1ee2656c5931959 0x1e7c57c47b987aa) (w 0x37de3ac8e6e95f3 0x397a72ec50f1cf5 0x143c20f4e5f87f2 0x375635a8dd4883f))) (q (q (w 0x3d22737c45f1e29 0xb44df4e7b8eb2 0x2e1635d8b84937f 0x338a76cc6af1de9) (w 0x14fc25a4ce39d22 0x1c662888718896b 0x2ce2704c7491c11 0x35fc53f4b399afe)) (q (w 0x225622f889494ff 0xc96192808f0659 0x1ee2196c00f142d 0xf4c57c47b98f42) (w 0x2be62cc8dd4942f 0x2e12248c491137d 0x118c70449bf840e 0x29fe01d8a7e970b)))) (q (q (q (w 0x1e226bfc05b0289 0x5a42ec4dd58c06 0x3a461f683ac9c13 0xd2432e821b19a9) (w 0x88411988da9deb 0x3d260f588da9e2b 0x3b327a5c5a30c85 0xbbc2214f4d8206)) (q (w 0xbbe789838103ee 0x17e429c8595191d 0x33f62a68cfc9e9f 0xfc32380b717ad) (w 0xba405a8cf29ea3 0x33ce01f845d08ae 0x1dc46698afb0f05 0xf64380821115f7))) (q (q (w 0x2b7457b8e8e99a7 0x3c3e3808f0e9d1f 0x2e226d2c33f1b49 0x3bf27a9c701040e) (w 0x17ac2b14f558666 0x334e2f58cd29eaf 0x37627acc49511dd 0x37661b58363067e)) (q (w 0x63a4dfc475137d 0x3d6e228843102e6 0xbaa7aec77510c5 0x7263ca84570392) (w 0x11447ad8929032d 0x278c4fa8f0d0392 0xac19e835f122e 0x5d462d8dd91b4a))))) (q (q (q (q (w 0x108c1d741c99c96 0x24a621383aa88a3 0x2faa4f1c8630e71 0x2fae1f6816912fe) (w 0x1df26ecc33d06c9 0x1bf43c54f5b8e76 0x16a42de84ac8dfb 0x3d8637986709ebf)) (q (w 0x3d8e55786b914c5 0x3d8c35b86bb14c1 0x3d961f68bfe9ec7 0x126c27f8b3d18f1) (w 0xaac1f683490012 0x31e630b8014967b 0x2fac59e8f678ad6 0x5259ec00f0012))) (q (q (w 0x2fac59e8f67091e 0x111259ec00f0012 0x1aa44c7444591e6 0x2ada7b3c98d1322) (w 0x2aba55bc6ad0d6e 0x3d9c55b8aad0d62 0x11161748444955b 0x2c0a55bc70b0029)) (q (w 0x2fac00a4b038442 0x527b3c00f0012 0xfb466b8f6980fa 0x3dae007800917d6) (w 0x3c0048beb1ed1 0x1a942a284ac9ed3 0x288a7b6c757034e 0x31e40ca4f6f871e)))) (q (q (q (w 0x3c0048beb07da 0x262c1888aa49ee3 0x88c38588689ee7 0xc7c5f7844490d3) (w 0xfb40078cd7065a 0x532196cf690556 0x2e341748099016a 0x1b5c3b04f75835e)) (q (w 0x33323b0c5b51eda 0x7ac3b08bef18f2 0x3dd416982cd156e 0xec47b481af065a) (w 0x16d459e87510756 0x245f583ed020a 0xcb61a482ab001e 0xcb619685b10ec9))) (q (q (w 0x1d864cb8caf145d 0x32143b081d117dd 0xd245818b8d1ed6 0xfb422e4b3d801e) (w 0x32161c8899298f3 0x3db65158f6b93a2 0x31e67b6881718f1 0x2ac455e86f31585)) (q (w 0x3c1968c789eeb 0x3da459e8f71035e 0x335a196c3491606 0x3dc40d7832d1a3a) (w 0x3da41f6800f167a 0x335c18f8be6865b 0xcb45ff4b03801e 0x249c759432d87da))))))) (q (q (q (q (q (q (w 0x2f9e1298ef4967b 0x31e64db838f1375 0x3bc07387e11cd9 0x368c07387a88fc3) (w 0x368e28181949a3b 0x27ba63cceb118f1 0x1e745554e6d871e 0x108c5ff4eb19582)) (q (w 0x108e1f6800f03ae 0xaac1f688f308b9 0x27c2211c423001e 0x97c1c04ef5871a) (w 0x2fac0088f089ee3 0x1974196800f0012 0x69c352432d8692 0x249c19684ab034f))) (q (q (w 0xaac1a4865d04be 0xe4450f432d87da 0x97c49381a697d7 0xaac1f683490cba) (w 0xd2412f8c40834f 0x69e19681a7095a 0x2b4c57088fd1875 0x2f9c759432d903a)) (q (w 0x3d82784c1a70846 0x3dde35b820d08fa 0x3a5c1338927132d 0x99e155834903ee) (w 0x8844ba8b3d132d 0x99e22382ab04ce 0x111259ec10306d5 0x35941d582e91e0a)))) (q (q (q (w 0xd2463c8221059a 0xfb400782ab1ed2 0x7c4133444584d6 0xaac66b82cd12f6) (w 0x3acc1b1897499af 0xfb41a4826703e2 0x99e7b2844512f6 0x2c0c16a81631b45)) (q (w 0x335c5c682670436 0xaac7b484451eca 0x99e7b383ed001e 0x23cc16681eb1d89) (w 0xaac1f68f69001e 0x11146898424888b 0x99c47989290e42 0xfb400782ab0692))) (q (q (w 0x1116210844484cf 0x11143b082211a95 0x24b458189270e42 0xfb47b482ab04ce) (w 0x25d41108b3c84cf 0x111464c8c78888b 0x2f9c21181a71e12 0x99e1a483ed04ce)) (q (w 0x2c6a211c437158d 0x109478f4445843e 0x3552212c3e31c7e 0x1c8637b8f230d52) (w 0x145e28b87931505 0x249e35a852117f1 0x24b610f821b0e21 0x2dea222c65b0889))))) (q (q (q (q (w 0x2eac6324a8387d6 0xdaa581c64d0946 0x4a42c74b1b844e 0x2eae11a8cb0967b) (w 0xe125fcc3eb06c9 0xf4c6f64c998242 0x98e0f982629963 0x1dea66bc103194d)) (q (w 0x11d4379855b1806 0x344e193845c9807 0xdaa6aac1f91dc5 0x3846eb4da3820e) (w 0x3b162a4846a9c7f 0x114a784c1031b01 0x1bec3be4f1f83a6 0x3d9e1ff8f089ecb))) (q (q (w 0x15e27b4c6f90f09 0x1ffc10b4f798946 0x9ec22942178006 0x3dee1168da28fff) (w 0x156a0dfc527037d 0xd0c6284f7d8b22 0x3e062518f389eff 0x3c227c1c3eb0f15)) (q (w 0xfac3c64f858806 0x3e263638b2a9f0f 0x25827c5c3430709 0x3e3630c86030c2a) (w 0x15ca438c84f10e1 0x12342334f8f8912 0x233c00288169f23 0x295a7c9c51704ce)))) (q (q (q (w 0x356a7cac60f0bfe 0x19aa7cbc6f70d6e 0x1cf47cb4f998d6e 0x1b1c36289809f2f) (w 0x1b1c35f898c9f37 0x2dc05e828e9f3b 0x3e8657086689f3f 0x15ac2b68bb71bfd)) (q (w 0x180c30a8a569bff 0x15ac018856c9f47 0x3e9e1fe845c9f4b 0x30f27d4c0270935) (w 0x181c5914fab9d3a 0xf045074fad8dfa 0x181c21b8faf92ae 0x1bf43c68a1d0f2e))) (q (q (w 0x2b1a50ec3b5145e 0xf3c4ab4cb5996a 0x1a0a74fce9f12de 0x3ec638582370926) (w 0x283c6a883b71459 0x28b41ec899e9aa3 0x1d7454e4fb3979e 0x1d744b24fb593e6)) (q (w 0xbc0cb4fb792a6 0x141603e82cd0a0a 0x3ee610586f30cd5 0x63c0cb85d502e5) (w 0x26d41ec8ac69f77 0x3eb67d6878c9f7b 0x1cfc39d85eb1805 0x26628b80989f7f)))))) (q (q (q (q (q (w 0x2f623f8c5170fe1 0x145c0e64bd98a2e 0x2e2e28b8b8a839b 0x2f5a5e8c51717a1) (w 0x145c5f74bd78a2e 0x339e28b8ce697df 0x27725c6c5171719 0x145c00a49dd8a2e)) (q (w 0x23ce28b88f2802b 0x4a40bc517102d 0x145c00540138a2e 0x35be28b8d6e8017) (w 0x34e2614c5171851 0x145c6b04d398a2e 0x75e28b81d69ac3 0x3a4a72fc5171cbd))) (q (q (w 0x145c5c34e938a2e 0x33be28b8cee970f 0x2ada786c5171e19 0x145c6754ab78a2e) (w 0x3d4628b8f5099d7 0x69a679c51719e5 0x145c13341a78a2e 0x109628b842484cf)) (q (w 0x25ca28bc7a31581 0x27a2676cced1a0e 0x279a7e0ca930eba 0x1d7454c4fc38eb2) (w 0x1d7454b4fc593de 0x1d6c7e149ed93da 0x263c3ac8988952f 0x3f0e3ac8a98931f)))) (q (q (q (w 0x3f1e4f5875d1529 0x3f264ef875d14b9 0x289a7e5c75914b9 0x27b27e6ca210eb2) (w 0x1d6c4f449ed952e 0x3ed45ef8fb6952f 0x3f3e3ac8a9e9f6f 0x181c4c24fd19576)) (q (w 0x31a63d18c689fa7 0x265a7dacb111f69 0x35827eaca690da2 0x2c444f64d619cbe) (w 0x2a143ae89e49cbf 0x3ac47df8a689faf 0x2ad45488ac11556 0x180c52b4eb1958e))) (q (q (w 0x3cce1a28f329fb3 0x185e302861714ad 0x15ca7edc3430ead 0x1bcc5144fdd8916) (w 0x186c3038a569fbf 0x2af27f1c96d1fc3 0x2f927f2c66b0d6e 0x1bf47ec4be58686)) (q (w 0x180c5914fd98f1a 0x3ee27f3c78d0dfa 0x542334fb98e7a 0x123c4908fe98026) (w 0x5446e4feb892a 0x27c27f6c0130016 0x3a9a7f7c75d1622 0x15343ab4ea7868e))))) (q (q (q (q (w 0x3fce6348ac09fe3 0x2b0a7fac6070f19 0x95404c4ff79f46 0x9647538f289ff3) (w 0x185630a8fec9ff7 0x19646168ffb0ead 0x1c545de4ffb8d86 0x3fbe7f78a9a9ffb)) (q (w 0xaa40eb8617032d 0x43c1148079059a 0x2f9c582831d119e 0x25b450789b1084e) (w 0xed41ed83c307b2 0x3b84753410f9286 0x185e3a982590d46 0x2f9e54d87591571))) (q (q (w 0x28427ffc6b51579 0xedc4aa5001876e 0x3ebe7d79003879a 0x27da800d0011459) (w 0xd3c8008daf079e 0x40067948ab09b5f 0x1a82802c79f1579 0x1d5a352c6a50a2a)) (q (w 0x347c467500781ae 0x33343f84d1f9e66 0x11d437b8bca8fe3 0x32f451750098a42) (w 0x130626084ae997b 0x402e39e86b91a81 0x12ba806cb6b1fa1 0x1da4807c6c70da2)))) (q (q (q (w 0x40342d481290b1a 0x2e340178288a01b 0x404602a8eb50292 0x512809c6c3160d) (w 0xe1430b8e75171a 0x405602a8259070e 0x32f665e900d1589 0x1cfc23a85990ab5)) (q (w 0x16a44ff8eb2a01b 0x32f45628cc111f2 0x32f61888e4691f3 0x532660cd8b0ef9) (w 0x17404c4d8b83a2 0x406602e8d8aa02f 0xe0c13081250131 0x406e7758ce70702))) (q (q (w 0x296a80ec0510299 0x297280fca850b2e 0x407e80f85930b32 0x26344c38ead1f7d) (w 0xe444c589951322 0xe444c54eab9d56 0x3aae7558ea31d5b 0x18f43c484491829)) (q (w 0x12e480685770bb6 0x218443f88a311b2 0x14843d188b51162 0x15dc25c444988ea) (w 0x21f42ed885f1d36 0xd5c372855f0f12 0x11d4224866d0cd2 0x26044c387a30a42)))))))) (q (q (q (q (q (q (q (w 0xe444c48991131a 0x1644756873f0e7a 0x1afc3538af50eca 0x3aaa224c7630d8a) (w 0x1b1435f844915ea 0x358c12244498ec6 0x1b9420283f1133e 0x17742f487890f1a)) (q (w 0x9cc02589570bb6 0x12fc62f855b01de 0x2054430887f06b2 0x402c45b88b51042) (w 0x287457a8a1f08ea 0x285450d873f0e82 0x124423542738416 0x15b42b9837f160a))) (q (q (w 0x10dc1a181a7020a 0x3a7c7d985db05f6 0x1dec39c83b51aa2 0x16d447e88d91eb6) (w 0x3ee43798a1f1162 0x9cc516879d1f7e 0x28a450c85970a42 0x25ec5118a21144a)) (q (w 0x1a9c35f86c50892 0x315447c873b0ec6 0xdfe2cc8fbe84e7 0x31544c783911f99) (w 0xd2139cc5304e6 0x2f1a038c23100e2 0x339c5e8444984a2 0x3bdc13944919dd6)))) (q (q (q (w 0x1fc4507427391f2 0xed41e583b71362 0x69c46745779286 0x26c4507810101ea) (w 0x69e1e583b70aee 0x1c2c52b85fd184d 0x3f840d345778d02 0x28aa0d3c3cd12da)) (q (w 0x1fc6139863d990a 0x15ba171c61905c5 0x233c3aa8e750916 0x233a30ccc490702) (w 0xa244d8865d0452 0x1c5417d830d0d4a 0x22c446c872f0e72 0x263e5f3873d0cd6))) (q (q (w 0x349418f8bed119d 0x287638f86a49437 0x96424880990ea6 0x1ad437b898e978f) (w 0x12b42908f291562 0x395a4c7cbe714ca 0x104c20a84ef003a 0x2b841cd82bb0cde)) (q (w 0x206440e882b1026 0x2fb639e873b0e82 0x204c337847b1ac5 0x1cf4416882f1162) (w 0x105414c8ae69027 0x204c1cd839f0826 0x2fb41ac80ef01ce 0xfc4507881b0b82))))) (q (q (q (q (w 0x3f840c88197029e 0x29e439d874102ea 0x25b2209c941149a 0x2ac437b84131976) (w 0x40447994813815e 0x20be4a18385070e 0x122c2b38cc5119d 0x1b2412c861906f2)) (q (w 0x207c2c98bae8acf 0x3842b38359151a 0x2e426a814d08de 0x1b24030828f1f3e) (w 0x48454d873f0e82 0x9644178125178e 0xb8a2b3c94317ce 0xe0452b8adf176e))) (q (q (w 0x3e8c6ff87550a8e 0x362c4b642e39fb2 0x21fc1ac8c5f01c2 0x19b445b88b51042) (w 0x3ffc1718a8d08ea 0x29942568f291562 0x2f1c2b3805b1436 0x1d0441781250242)) (q (w 0x9644a1834f0e7a 0x1e8c4c7456797ce 0x26c44c7cabd0c33 0x15480a8d250d92) (w 0xe1c799834719ce 0x2f9c12c8943070a 0x3a7417d881295bf 0x2d545da828f157a)))) (q (q (q (w 0x69c39f87410d92 0x26c09d81370b22 0x48409e8a1b1362 0x286c4d8898f04b2) (w 0x494090813d178e 0x9644a1856715be 0x2ac22b3cbe7034e 0x3a844d886c30422)) (q (w 0x4845e3805b1436 0x7e412c8943024a 0x34947978ab09027 0x1d4c7998ce72026) (w 0x250c4098385070e 0x3b2c3be481384b2 0x135437d8ab108de 0x2ed47cf8abd1d3a))) (q (q (w 0x26c439e873b0d92 0x263e12c805b1436 0x1eb431382950f9d 0x12843e587c90af6) (w 0x11bc23d84cf00da 0x3b407382b70ab6 0x205443d8ab101de 0x3a742f58cad1106)) (q (w 0x2d5447b890311fa 0x1df45da8f9f0b22 0x1bec5c486c9131e 0x26c455e830d0c32) (w 0x1e8404d805b1436 0x4845618bc7079e 0x2b7c2b38117024a 0x293453c873f0e76)))))) (q (q (q (q (q (w 0x96454d89431282 0x328a14acbe71026 0x1a9c55e80e10dee 0x29940a289b11562) (w 0x286c8099015151a 0x16bc2dc805b03ba 0x2f1c3a98f33068e 0x1cf460d8385105e)) (q (w 0x2f9c12c8a9b1286 0x184c30581148acf 0x15ee36486431cea 0x2ac41718cc31519) (w 0x15ec53284ad1e52 0x3841ac881d15c2 0x204c1a78741029a 0x48450d89b103ba))) (q (q (w 0x2f1c02d8abd04b2 0x250c5f38567024a 0x194209896c85c7 0x11d46518b4d01da) (w 0x3ca455886b50dee 0x4dc5468a65095a 0xc3417185af0b72 0x77450d89b1157a)) (q (w 0x4845e3809b00b6 0x1cf40d38567024a 0x204c12c8a9b1286 0x69e14a8aa717ce) (w 0x29942568cc32001 0x5342d785b9151a 0x2084458835901c2 0x1bec3be890311fa)))) (q (q (q (w 0x286c4d88abd0f3e 0x4845e3805b03ba 0x2b0c1e78567024a 0x204c14a8aa7034e) (w 0x1cec3a08be704b2 0x14845e541a79286 0x26c48048abc852b 0x29945538ab10d4e)) (q (w 0x404c80a8d25151a 0x16742d385a30952 0x1d4c7998ce70b22 0xe141c3882f10aa) (w 0x1cf434282590ebe 0x4a42ba894306da 0x1c6c6b887d085c7 0x2af4345815502a2))) (q (q (w 0x17b435384a102fa 0x2a3414884cd1562 0x42401780311ada 0x1844a08a4d14f2) (w 0xa8c59b441381c2 0x7415087ad053e 0x5442b0818309de 0xe6c1cc85ed02aa)) (q (w 0x30407c840f151a 0x2b8420988cf1a3e 0x20ac57787bf10fe 0xd6440c881f103a) (w 0x1cfc39e873b0e82 0x9044a08a4d14f2 0x6d40a480e104a2 0x25b405c80bb0136))))) (q (q (q (q (w 0x4a4030814b03a2 0x19a45c98560853f 0xa82151c73f0e7a 0x54c0aa81510f5a) (w 0x1cec3a0839b0732 0x1a2c38a8d8f0543 0x1bc3f5882b15de 0x17b439e82a308f6)) (q (w 0x1bc3f785608547 0x128415186f50cce 0xc454684cd0bda 0x293453c873f0212) (w 0x85407083b71282 0x1faa209c2030422 0x1bd403782a11056 0x318c2f684a10546))) (q (q (w 0x3e42a6840f151a 0x80c20988cf1a3e 0x2ac455e82150422 0x7e414886a70d9e) (w 0x2e40e8896d053e 0x293453c809b0176 0x2f9450783b71282 0x94412082e31572)) (q (w 0x52c0da814901c2 0xa7e0d3812900c2 0xa860948dc30921 0xb8c14f84af0b19) (w 0xa7e0d382a10252 0x52c14f81dd154d 0x69c09482a100b6 0x40407a88ce853f)))) (q (q (q (w 0xa8e0e881450543 0x21ec44f8c691579 0x3b42f684138aba 0xa8c2b3c96d0382) (w 0x12422bdc73f00b6 0x12bc553857b1e4a 0x169c2d18a8d14ca 0xb8c09485910b3a)) (q (w 0xa7e14f8251034e 0x2a34532857b154d 0x16442ce85a70b46 0xe1c417834519ce) (w 0x69c094829f070a 0x9cc4a18a2b0fe2 0x1d744c441a791f2 0x375430a427392ee))) (q (q (w 0x3aca14fcad70f12 0x3f4c4a6457b834e 0x18ac00188d08b1b 0x186637e8e928007) (w 0x2292333c8e91c11 0x1a2e0058013002a 0x2623dfc1d10131 0x51c0a6812700b6)) (q (w 0x15ee5b5857a8f97 0x69c2bd8c5513d9 0x1f3e242867e8af7 0x2efa385c70b14ad) (w 0x87c46747eb8456 0x30846ff47ef8462 0x28aa3f8c5451f46 0x69c409c9f10716))))))) (q (q (q (q (q (q (w 0xe2c4f841a78af6 0x7347ca8f4a8af7 0x7364a187930e3e 0x3bb2417c12917a5) (w 0x176c5ef48d1804e 0x21fc5a2900d12e2 0x11d4105866d116a 0x2ad45348a91132e)) (q (w 0x16ec555834f0e7a 0x1d945b586a70d8a 0x23a657a8b2f0ec6 0x16ec2de8b2f1d61) (w 0x2bd447487650b22 0x3b42ed8fb691d3 0x22d443f855f0ab6 0x3f5c23a820b2016))) (q (q (w 0x2c447e38fc904e6 0x1d945b586c50b22 0x2cbc39f87770ec6 0x23a247cc8e915ea) (w 0x3f0247cc8f91f6a 0x22d443f855b0bd6 0x3f5c13984751f72 0x2c447e28fc71f92)) (q (w 0x1d942c885bb11f2 0x1d8c35386c70d8a 0x23a457a8b2f0e7e 0xe344c3427398aa) (w 0xdfe3ce837e91d3 0x16a472f8c551fa1 0x9ce0d3876504e6 0x23e60ed81cb0131)))) (q (q (q (w 0xe1c79982611d6a 0x5124c7c9430706 0x2b5e02389ed81c2 0x514018802f0d01) (w 0x15342358e9900a2 0x1a0256fc9430a96 0x233a11bc495046e 0x263a573cf331ee2)) (q (w 0x3bd44c7c42d0252 0x2d160d382730b3a 0x1f2a5a6c2731de9 0x2ebe2ce89431d0a) (w 0x94c60081350b11 0x3e477e88cf1362 0x20845d780e10212 0x264c087877d1206))) (q (q (w 0x2ac439d8741169a 0x69c2ce898f0a8a 0x3e4c4b6410f84e6 0xf6c2298a0f1362) (w 0x2ebe1da83c307b2 0x327c02e82f50131 0x2efe32c86c1187e 0x19643618cd90f95)) (q (w 0x2f4e77a8992978f 0x9cc4c78943178e 0x11c6214bc7834e 0x23f4070885d028a) (w 0xf0c65584a9191e 0x1d7c4c98a0f10aa 0xdb41718129105e 0x9cc0d3873f0e76))))) (q (q (q (q (w 0xb8e2ba85eb0d0a 0x109c5828bf1175d 0xf0c1ed8a0f12da 0x1b9405244a9876a) (w 0x2c543418dc90e2a 0x94c10f839b0f5a 0x58c4678a0f03ca 0x2640d9814f02c2)) (q (w 0x15466c805b17ae 0x1d045a689930d86 0x293453c81a70e76 0x27c432c89431282) (w 0x2cec23789ed04e6 0x21bc451896d0ab6 0x3b4073882b10f6 0x23f447f890101de))) (q (q (w 0x12a43bf8c8f11ee 0x9cc0d3873f0e76 0x29617185210bd6 0xb8e12c8cef051d) (w 0x5144b680b51f4d 0x2b12254c0e101da 0x69c588875f84e6 0x215602d8bd2905f)) (q (w 0x2f5434e8adf0b1d 0x16c6758793051e 0x2f5c1c689930d86 0x69c4a187970862) (w 0x27c43ae8a9b0cb2 0x27b641782730ebe 0x233a56fc27317a5 0x2f541488baf805e)))) (q (q (q (w 0x53456f86c319d6 0x48c0938943034e 0x27c43ae8a9b13da 0x2b7a5f6c273105e) (w 0x27b4093809900b6 0x20bc4f8875d1536 0x250c3af81a71d0a 0x3ca456f4bf184e6)) (q (w 0x1d5c213834d03ea 0x2fb42c185850f2e 0x2a6c4f6812317e2 0xd3c41789f10eba) (w 0x19643af8273034e 0x160e3cb875e83eb 0x2a6c546859d0fe1 0x9cc42a814a8b0b))) (q (q (w 0x9cc4178ef48fe3 0x21fc62f8a6490ab 0xd64790881f0d92 0x25b408a8211005e) (w 0xed41fd83fd1362 0x33ac3e5845d01c2 0x1fc409188551326 0x1d042c1843117ae)) (q (w 0x2a6c0e68aa71562 0x27c43ae85850aa6 0x3a1447c81f5105e 0x69c139875f1286) (w 0x3cbc1ac41cd869e 0x33ac22e83b507f6 0x2204410838d1326 0x69c39f87410abe)))))) (q (q (q (q (q (w 0x3eea3f8c2731286 0x25b409183fd1b22 0x1fc407080ed0952 0x160c218842717ae) (w 0x16445a38a6508ea 0x1d7454d8585039a 0x7d4558882f13e2 0x69c3af8e8511f2)) (q (w 0x32220e6c2731286 0x121426841f58df6 0x295a254c6c10956 0x12ac5df84a91856) (w 0x96467744a99286 0x1d7e0928bb88b0b 0x9cc0d38fef1589 0x16c5a289928fe3))) (q (q (w 0x2b142c18bd70fe2 0x20be1398943034e 0x2d141658c251325 0x2f5c3f88531017e) (w 0x9cc4a18ac50b06 0x196443481a708ba 0x190c2b4857690ab 0x233c206822310aa)) (q (w 0x5340918109020a 0x7341a7882f0296 0x10c425484270cb2 0x9cc56287f10b06) (w 0x2922bbc1a708ba 0x3d4455385990f3a 0x29940e68ac30296 0x69c2c184310952)))) (q (q (q (w 0x2961398ac50fe2 0x1e745e380e1191d 0x1cfc39d85eb0b32 0x2b0c2138a0f0786) (w 0x10c42548a65039a 0x2b143f881a70b06 0x3eac5e944a984e6 0x6343108c2b0d3a)) (q (w 0x191c0a687930a5a 0x12a455386431ea2 0x15dc54680a50246 0x2f5c21687f108ba) (w 0x69c56285831286 0x2912052c273039a 0x239c57d879d0bb6 0x53410286fb01c2))) (q (q (w 0x33ac05a89b11326 0x2f5c21880a5102e 0x109c50783c31286 0x2b0c0d38ac50b06) (w 0x1e02052c273039a 0x57436d82d905be 0x18e4238819f0b9a 0xe641cd855b1676)) (q (w 0x2404415887b1146 0x3b407388f711fa 0x1e742908c8f0efe 0x29945468aa70bd6) (w 0x16445a3859d0b46 0x26c1e18abd014a 0x103c2138bd7141e 0x1cfc39d87410b06))))) (q (q (q (q (w 0x25045268a79034e 0x2b140e68ac31286 0x2963f8857504e6 0xd6436481f90fcd) (w 0x1f2c4108a6501c2 0x2a344c9890306fe 0x1e740878b4d0efa 0x1fc44c7873b0e82)) (q (w 0x10bc0528ab10de6 0x283c1e1894317ae 0x69c5628583084e 0x43e13981cd1586) (w 0x1a5408a8e751325 0x37ec3008c0d0d3a 0x38452b8afb1856 0x176c0a687930a5a))) (q (q (w 0x33f43218f510c8e 0x283c1e1810f154e 0x1bcc2c1842717ae 0x2b0c4a181a7069e) (w 0x2ac43f88ac5039a 0x9cc55e8273014a 0x2a9c1bf8abc821f 0x16742d18a65151a)) (q (w 0x294558810f168e 0x73456187f10aea 0x3a1447c40a584e6 0x250c0d38ac5014a) (w 0x1d6c6b540a584e6 0x69c13980a51572 0x43e24a8c22814b 0x40547948ea70709)))) (q (q (q (w 0x146425c415d84b2 0x73630d800a834f 0x2752139c0310cfd 0xcc267437f814a) (w 0x2ebc1b144a9804a 0x3bb22bbcb7b06ca 0x233a2c1c367045a 0x2262310c21d045a)) (q (w 0x2e2a34ac2210466 0x16a4562469d83a2 0x3d408088e48db7 0x3d408088bc8e83) (w 0x3d408088da8fcf 0x20be09d869c8fe3 0x31a242ac6bf1a8d 0x2b12434c87b113e))) (q (q (w 0x2b024c7c76116d6 0x2a4455a89b5137e 0x2aac752899714d2 0x23403149ed90aa) (w 0x100c1ff89ec948b 0x16d47af85bd1e12 0x11d47298c6893db 0x2b0429c81c10bda)) (q (w 0x29a45488971156a 0x21542d48591153e 0x2aac2de8f5f0b6a 0x29124f6ca2f13da) (w 0x3d341b38443004a 0x41c4674a458206 0x940314ab981ee 0x2340d5814515bf)))))))))) (q (q (q (q (q (w 0x263c4f68ac4968b 0x4dc310836693db 0x9645b58df90242 0x263e4c7833b13da) (w 0x27b67068daf13a5 0x2dfc56e8d0f18ad 0x19446a24b4d88ea 0x19b45a68c590c9e)) (q (w 0x26e41dc8998975f 0xf3c4ca4bbf97b6 0xf4c4cc4bc792ea 0x2eba5e7cbcf13a6) (w 0x11d45bf8add0416 0x1d060828740975f 0x2312429c50d10a5 0x228c6344bdb8202))) (q (q (w 0x17b40768cf897db 0xe0c522814497e3 0x23ea522c1030676 0x3604606c0f7020e) (w 0x305619d8eeb07d6 0x110c610cb4506cd 0x308e19d8383182a 0x2ca60e083d51651)) (q (w 0x63a612c23311b9 0x253a613cfbb035e 0x3ebc4dc4c43879a 0x594681809898af) (w 0xfc80b4c59801a 0x73630381cc990b 0xeac1c082ed04c9 0x16d454242658686)))) (q (q (q (w 0x16d44b14c9f9536 0x11c438c4cbb92da 0x3e2c6a7838299b3 0x181c7f64d038686) (w 0x37e40f58c149a1f 0xfac1b28363026e 0x7ac6fc4c158676 0x37e41798a449a3f)) (q (w 0x347c6814a45962e 0xd941b18a0f026e 0x29ee19d83b514f6 0x193423a8e310cd9) (w 0x37e41798c229a3f 0x37e2611c121162e 0x308c47d4d459a9e 0x347c55a8239044a))) (q (q (w 0x252c19d8dd703f2 0x308e4cb8a690d66 0x21144da83050895 0x2c5c4408533081e) (w 0x41c09b855d11f6 0x164461180e101ee 0x16f44cb894b0676 0x2a442d48a9f0a72)) (q (w 0x305450783bb0b6a 0x145c7c28971145e 0x3e144b881c10bda 0x308e2da8a91145e) (w 0x45c3bf8e8119bd 0x20bc5078a450ee2 0x16f419d85911e9a 0x102c0908d02905f))))) (q (q (q (w 0x89411c82351132 0xd940fc8d1f156a 0x2aec359833b1bae 0x90470f4a45932e) (w 0x325c6fc874310ee 0x29140708137191e 0x2b1c3d085eb105e 0x1acc2518c2314f6)) (q (w 0x2a7c5348a910a72 0x2b142d485bd0b6a 0x2aac51789971576 0x1d864c785910ec2) (w 0xddc22182e9051d 0x3fe41c342e98686 0x7e414644439e02 0x1efe0e387be905f))) (q (w 0x291602d81d10289 0x51453dc1c70131 0x308e02a8101148a 0x2372681c10706cd) (w 0x200408e4d4781ea 0x11d8f52 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2251609940123707495251472887627780),(5,14631403653),(9,14631403667),(10,14631403683),(11,89070240825456),(27,1188989885118226436),(28,1252030385236402194),(38,1188972292932182020),(39,11953868503918762827780),(44,8449545644995675234437),(49,900812294115631236),(51,742796666782169733297973993489),(55,212522434562944746281378621978594027842483066687766532),(56,567035781593571926162277466245),(61,8117490718327281238149),(68,14942214005766452543494),(75,846779546229547167),(76,95668115996806),(80,111225898279994892218408969),(81,69823915659915026832359586),(82,974901),(83,9150476873897981190217),(101,130869245464505973024653331),(103,120960977117331),(106,117659959255191),(108,124256760553619),(121,207993875130472236912331505668),(135,1031443076219551877),(142,1338772745269375909803418336673796),(150,9150553443343755657348),(151,968378385771675807),(152,963870386419851410),(174,70126220964835477270216838),(205,106390194929469984315006999),(210,130869688240410236721250326),(211,99139628415845147576156228),(223,871548477452536442068228349969),(228,7121289989249538695222),(230,139103053258885),(235,869290396399935622),(244,124825206662251983023669283),(250,2596457948433226900589728927973421),(254,13134568226422339739683),(267,1338767792904755849467804898082820),(283,8707894651364685750405),(290,16711630906),(292,257522661737771761182796259363),(294,1031434827734524070),(295,10847144907794660253730),(305,819750801170038951),(306,8486358061202238005416),(307,102815948365981),(308,574473698178420331718269747336),(313,8560320698771720806533),(330,18777536198221188249475163589616123972),(335,139104060350560),(336,136350314766485),(337,9150314730021301919880),(352,2431064375634437656085536154981390103377748101),(353,13134568225872584187940),(359,71333560175304735051776163),(369,70126220802705890684764294),(372,5152306501541239526125661897080968),(373,1076457628526428294),(375,5152291646260583634121076054982819),(387,124825391170226766032961571),(394,1582186420220897410657437207363590),(402,105564995944616),(406,765085634516765142389776416804),(425,2596457946921811353642762271891493),(447,17047126135),(467,584365431650461100515561529484),(521,41208035490871513004906462011952726036),(527,1967628966458137380985054450286598),(529,1135012122008674428),(530,869297543762387078),(537,102816619552937),(545,7010586999660775391376),(546,1121526064956645539),(548,8560320675132556468360),(552,7121289991997915218074),(563,887298196832829572),(564,109412279795844),(565,950348591616016516),(566,1022406185653944452),(575,262472306053458110236139733022),(576,11953940561512800755716),(584,1148518522240180368),(587,1026937276964864197),(588,954875284611965060),(589,1026932878649892996),(590,1026937276696404100),(591,1026937276964839556),(594,17978342792608882045847998855509549887244278937122912692387844),(595,179227241021511),(596,8560226109437932511365),(598,14362935495),(599,15436677319),(600,15436792007),(602,58492968715569064226871214046093844549),(608,8597218684474540744854),(624,14942340130748496445506),(625,923326993851793540),(627,986377388634980484),(628,126456052408487),(630,12544182333624451440660),(633,128452353245149422426816524),(642,507612242114560930430376452229),(643,1139523418619879572),(644,136353602519124),(649,114912656949392),(650,128107467563177),(651,139646634565697),(657,871548476862218111511356252177),(660,12396644407632368042000),(661,12396716465226405969936),(664,123159329734856),(665,139100369035427),(666,123159329734800),(673,14757800630218742456338),(680,981902380739747986),(683,11693407061299534870681953027767661169450737238037),(691,5030423848317569439247470416109621),(699,9150431836807632330898),(701,136351656190005),(705,4624924244112600568748134502834324),(706,8523265057399088947334),(710,9335047908976142647324),(744,124826092304153396034289690),(752,871548476862213607912668135453),(755,14020102025497146785821),(765,2515281263158786803703400460992540),(778,9335061429124230455392),(779,8560329682332482404521),(780,9335034389382376636596),(784,1116992224732946578),(788,1927051767548320303795608844550148),(789,1648378493627318318),(793,6936876267617840779204269000892438),(797,2596388618048038948790389746933780),(798,136352328122421),(811,14905446649199623692322),(815,126459139874978),(819,4442367695447091975749065837281414),(837,125358956970084),(842,1144013822765605010),(844,128106528039079),(846,824256599149486230),(850,8781690634858845773990),(877,17047429335),(881,8518914125059426593619907929661485),(894,16980222140),(901,1117023015085490349),(908,153826074712310752356334116195437035700228),(910,1139510223138218132),(912,316946806270209086154976133165),(913,16040902830),(914,17047609518),(923,21270041536699583039492975144288698416),(928,89070979162196),(935,15643388478538002350130),(943,140200014921887),(944,76775054664260659010928758),(960,21270183535850636224070942279229472816),(967,1139540461855711389),(978,14351864145614343290884),(979,14352044320389790793794),(981,1825580282690812405835944039596036),(982,14647012050793696116740),(983,14794586003383372529668),(984,14794766178158820032578),(985,14610172612439680614406),(986,15089733908562725355524),(987,15089787958356128956422),(988,37782916796574630708518941),(989,765084727195193116863389728804),(990,8560320698774203957381),(991,95668317429894),(992,3547421),(994,3252489),(995,3350793),(997,65289927142860925174972550),(998,3350797),(999,8560320698774472695972),(1000,14462598659850004201478),(1001,940909692462844517304478179436),(1002,14794640053176776130566),(1003,126035018123768025208995866),(1004,8707732492637753811089),(1005,129661795582611912733114394),(1008,1724168240718031729039991663403014),(1010,2150187987981889525463080228667396),(1011,963859391236448342),(1012,3350811),(1013,9335097462319832473769),(1014,3416349),(1015,1117018613012013202),(1016,1134996177076527228),(1017,100616656674966),(1018,15385134061506068627506),(1020,15532708014095745040434),(1021,1393962652311383068177686592994413148746694676),(1022,3252517),(1023,58337681405923517195878537),(1025,3252519),(1029,130871274849560556856459300),(1030,3219755),(1031,3416365),(1032,2535558722512516134796365530431500),(1033,136352328237109),(1034,3547437),(1035,869292046472691846),(1037,119859250946199),(1040,3547445),(1041,3383607),(1042,2941239),(1043,3252537),(1045,3383611),(1047,1044928033423687717),(1048,3547451),(1049,103366643851428),(1051,3350847),(1052,89070240825423),(1058,3547457),(1059,3187015),(1061,3252549),(1063,3187055),(1065,30830265051100522454581254),(1066,1144051210053787846),(1070,3449161),(1071,3481929),(1072,3514697),(1073,2292174757820739162940198795452420),(1074,14499618272979467206722),(1075,14610298737421724516418),(1076,844309262526116190604170371104),(1077,3481959),(1078,15053020595190753755202),(1079,3481969),(1080,3006801),(1082,3514711),(1084,2892117),(1085,3449173),(1087,3514709),(1089,3383639),(1091,21270041497080665636292930020198449222),(1093,3285359),(1095,900808995714924616),(1096,774708206148550700),(1097,756693807639068712),(1098,309054435489316316998789229652241035658715513474826244),(1099,1121506819946389668),(1100,139648849559684),(1105,3514721),(1106,1026909785281298532),(1107,1139541013154988204),(1108,729668911339962396),(1109,15237560108916392214578),(1111,1032480683002407281767987249188),(1112,3449189),(1113,3121509),(1116,21270041536699583187071434083579592774),(1118,963859390498111574),(1122,810737003167514676),(1123,864780198695960640),(1126,819744202422255670),(1127,136350314676356),(1128,564565947767651436615836008585),(1133,1134996176338190460),(1134,1008895386771816544),(1137,2596457951153826530584904748990514),(1138,954852191243370580),(1139,38690238400107759884599316),(1140,954855485616873525),(1141,160630559199384287956843076351652633583686),(1142,119860996178004),(1143,990909029164671124),(1144,64382015229984645561073800),(1145,58337570675921678262050950),(1146,1026913082406707240),(1148,106114550341766),(1149,801729803912790148),(1154,124826092412248034099478578),(1156,62870636635070970534658181),(1164,12138371980050819596356),(1165,118211795796151),(1168,14631403655),(1171,883927877845439789361527332912),(1172,9408708775686597656746),(1174,1067465273215590563),(1197,1067470223769706644),(1199,386269332112014665571836854288),(1200,119860458913820),(1215,986391134744920196),(1218,119860459012136),(1223,9371986444118241312951),(1232,1148520721598988442),(1238,881488572200419183259267137589),(1247,316946805938140662435689111593),(1250,981896881033773121),(1262,7121285486199130292358),(1265,33615965060129049654966030123193743789274272210948),(1270,9298023806544730660925),(1276,21269940112270350409158223820442959880),(1277,837758600931737658),(1278,2596457948433448315573356393431088),(1279,136904701575337),(1280,139103523274924),(1285,99517815881786),(1286,14020102025498220527661),(1287,1523770),(1291,37783433377453643022049312),(1293,74959784150756118626443400),(1294,77077544414125838975705254),(1305,85838345315541998721253396),(1306,797232803100295327),(1308,837764099160416317),(1310,70126147164364328548991108),(1312,75264155698213596261810308),(1314,761194658755936401),(1317,911162558709718157057434591277),(1319,107598567378293647781240873),(1321,911162558709718157057434427433),(1323,16644784332),(1334,138553096503420),(1339,14631403632),(1341,783714856385773702),(1343,4103511359879034376755541690397597659153285136),(1345,1139513522210021539),(1355,1008906380075917408),(1366,126459139391593),(1371,1067479020399337635),(1372,136351589875861),(1380,136351521972279),(1381,108203030288100962167349295),(1382,1044928033289469991),(1383,7379512873936181411912),(1384,14020102025498287636539),(1385,3449141),(1386,139104060186805),(1387,87970996723721),(1388,2150158270771006118228631549427716),(1389,864796144299327633),(1390,3416405),(1391,900812295524974729),(1392,3481957),(1393,13171245513746675957780),(1394,9924645567924050903044),(1395,9150625496539746943108),(1396,25942680003081725013854013281011702741382419578886),(1397,126459139874981),(1398,1026915284316102803),(1399,3383655),(1400,2941285),(1401,124259512238227),(1402,2040021),(1403,3416445),(1404,279804977834523939713377796104),(1405,309517654212945821691847933972),(1406,1121515617649344584),(1407,12752158772),(1408,871548477895258300936769241117),(1409,2393591759715254546336093397655590),(1410,855787295844049043),(1411,8560320698772056490117),(1412,114852675792889670577651741),(1413,120960776315027),(1414,2793781),(1415,3121467),(1416,17114341559),(1417,118761685950662),(1418,1071983720276500646),(1419,104465887043734),(1420,871548476862227118711416299549),(1421,846776247359185044),(1422,104465887019155),(1423,117110606307475),(1424,3121521),(1425,17047437516),(1426,103065648925529754084966432),(1427,2596457951153457591200931113533520),(1428,316950433490362762367823519773),(1429,16712007893),(1430,2892097),(1431,16711999717),(1432,2089023),(1433,125908175700131),(1434,138554371711148),(1435,2150158270771006118235229424582662),(1436,4103511359879034376757658085426249045511487494),(1437,871547570758171728897123156000),(1438,118211594469559),(1439,1067481220161093810),(1440,136904567357609),(1441,136904701681880),(1442,60453338393663073563099284),(1443,14564270166),(1444,139102986444981),(1445,16711983305),(1446,8458022326779873953882419053010980),(1447,7859114700806403817619),(1448,69219378967641615043182724),(1449,954858789118541908),(1450,14564270164),(1451,16712007881),(1452,8412530542063915925548),(1453,959377231616041096),(1454,139103590383789),(1455,7121258459103539544200),(1456,12617949331),(1457,16711753897),(1458,114852565098906732856778781),(1459,114852675792881974466060317),(1460,102762421305910970848714772),(1461,16711999657),(1462,139103590424749),(1463,21270183525942279542350091517575086140),(1464,574473094970082794893887996036),(1465,990912329042010260),(1466,17114341563),(1467,125906699329699),(1468,1135009364772757533),(1469,103366241099939),(1470,574473093641755076055350182020),(1471,3416421),(1472,3023205),(1473,13614183572338788302884),(1474,59485062437015105915108400262820184068),(1475,9334921796641772249222),(1476,2596457951153457424542452978843660),(1477,824256599149428880),(1478,105015240040582),(1479,855784545857069206),(1480,869295345141883030),(1481,2924885),(1482,139102986346653),(1483,11400556267445663858724),(1484,255045572327589054522597621764),(1485,574469467638996418572978274436),(1486,140203706032311),(1487,1121520015226617992),(1488,8560320698775009566884),(1489,136903493492905),(1490,14056905430107817787460),(1491,104465886789779),(1492,14020102025497213894715),(1493,1031427131153162388),(1494,972894630654935187),(1495,4649846948141745093830254597040175820124266502),(1496,10805829728),(1497,1139510223473844388),(1498,8560329682331811217544),(1499,16980222149),(1500,1148518522240098454),(1501,16979435613),(1502,140203705983159),(1503,837768498280669245),(1504,6936791021115491508372),(1505,104466155495574),(1506,1062977070912282820),(1507,9297969753445880012840),(1508,869299194305044649),(1509,2190757759251544668352068463411268),(1510,12580949703387970306068),(1511,1135006073687121981),(1512,7010587004609315864710),(1513,136351657033781),(1514,1044931881915932808),(1515,1148524020670529670),(1516,9408708775684785438854),(1517,6641557535996735799348),(1518,7121289989798958989471),(1519,139102986444957),(1520,100617260548159),(1521,114852675792878126175363117),(1522,140200283398294),(1523,136354878636151),(1524,102816619421846),(1525,954868679756390441),(1526,1062186709440343118986416234528),(1527,1148522920890466438),(1528,102762273731958381172138013),(1529,9408695258839394877584),(1530,9297996750854388424749),(1531,94905178138069340432818202),(1532,1139513522210095252),(1533,1062977070777532579),(1534,8707908163813708046537),(1535,855787295844180131),(1536,7121222428107295973512),(1537,21270183535850635891957489159732084809),(1538,115154906977544363202445344),(1539,316950432383413983513506349088),(1540,1076487866035806344),(1541,88521222914112),(1542,815249399961788550),(1543,99135754527523827993837585),(1544,103367511432038939215175702),(1545,2292167329273735326001680028868676),(1546,1139530015287206069),(1547,111225344855152483302383633),(1548,911162558709718157058575302673),(1549,17114259615),(1550,70126220906306276448305321),(1551,107599010140683813456879657),(1552,495233748600561796288919814292),(1553,6420228132309679784069),(1554,67706524398987372758450272),(1555,472949921383446610264605212812),(1556,8523265057399155851398),(1557,120411020517574),(1558,8560320698775009304709),(1559,1040457422299799716),(1560,1139531116543770772),(1561,262469585527588075253608267780),(1562,9187509965941898281093),(1563,106115422920868),(1564,106115624149137),(1565,7708197101385844351988185782779940),(1566,8523427183136846692516),(1567,1040457422434017446),(1568,118209782366374),(1569,6346382558636177530924),(1570,7708197100478522779962659396091940),(1571,12483649703),(1572,104465886945443),(1573,6494015113553260060823),(1574,234990100538392385368650638242613601571246093445054476),(1575,8707903660214080315556),(1576,118210252169394),(1577,2040033),(1578,2040023),(1579,7084387492801674715194),(1580,3813556047655863219273580453986451),(1581,103366241001619),(1582,102762421346442267177754644),(1583,102762421346442267177951261),(1584,107598567396306945705582628),(1585,972895731106496695),(1586,13134568225872584286281),(1587,118209782268051),(1588,871543943390394556651951104032),(1589,8449455562006669402260),(1590,9335083931726721204393),(1591,1040435979809603753),(1592,102266461061291),(1593,103065648781398071455383584),(1594,1148524020133937302),(1595,2040009),(1596,105565331554345),(1597,136904701575369),(1598,117110606307506),(1599,114852675792889672457035836),(1600,1031430429688086701),(1601,108203214751036999385817126),(1602,110512596828297),(1603,9187509997279993208996),(1604,2596457948433374528592112544874544),(1605,2596457951153642108186760862728240),(1606,15532644956004581916740),(1607,2596457951152867254853227287904276),(1608,2535603290470436162648534027829268),(1609,100615380688935),(1610,12544339963460102823956),(1611,102763306790159455309414420),(1612,100617260679315),(1613,7969930299079226622021),(1614,103366241132707),(1615,119311373615188),(1616,1121506821423005865),(1617,267426484283635823224025587732),(1618,309517654655852345188011106340),(1619,869294244891959444),(1620,7969952814327443783828),(1621,14020102025497213886517),(1622,316950433490362758519331454996),(1623,139650056855593),(1624,2596457951153310035264937157566505),(1625,1040435979809530006),(1626,1144052856702607413),(1627,14020102025497549430813),(1628,1144039663100141637),(1629,119307481284636),(1630,911162558709727160407928873001),(1631,1144013265761181725),(1632,2596457951153642117196160751337520),(1633,107598567364772951415431204),(1634,127007687327907),(1635,1121510669915029673),(1636,103368729025234195102449734),(1637,1044945626281091238),(1638,8117414164280441471121),(1639,103367511445551387431854150),(1640,1044945626281091236),(1641,309515538777341526818572050452),(1642,68311208692245968312369315),(1643,106115020128413),(1644,10323093127523796929177697681911203218200195022852),(1645,911162558709718157058575507504),(1646,125352715067437),(1647,103367511405016791560798230),(1648,7674638261117061832844),(1649,140200685731974),(1650,972895729294246024),(1651,1148522920622030982),(1652,57732960187655974944956552),(1653,869292046204256390),(1654,1026915284315185189),(1655,7121267468501817540742),(1656,12544736280227109961748),(1657,869298092914172041),(1658,7822230225905956069522),(1659,824246702672339080),(1660,12544200349672563974164),(1661,777463220856599546766528233517),(1662,14497276051),(1663,1427417854162196049566013710300546121934905350),(1664,9298154428528259072029),(1665,99517749035141),(1666,8154447273364238590130),(1667,1026915276597567525),(1668,869299743993495686),(1669,17113669695),(1670,911200944945379585826962931760),(1671,9335061429123290472544),(1672,140203706032315),(1673,58337607555898476909035664),(1674,972888031773327508),(1675,106115691372688),(1676,118761685827767),(1677,954862087787741319),(1678,65305221540006800557070358328972984324),(1679,2109625644956638054969594528473124),(1680,8449410519962276364451),(1681,7121222428107295973521),(1682,779215655408902277),(1683,465521676315952699018382164108),(1684,1148524020133920928),(1685,7708157487304587147752997806112788),(1686,131403183644834),(1687,1116992224263118997),(1688,136343804321833),(1689,14020088505352483135548),(1690,9334903780594262900764),(1691,12544200349672429223955),(1692,9408708771837367287942),(1693,108203214751036998446268454),(1694,17946687568741321143617294892205154372),(1695,123314344747336099095494722),(1696,107598235323386772274618404),(1697,144294679113628446740587288344055836196870),(1698,69520282108335583481053334),(1699,8264871014483176226912),(1700,1139536611954278573),(1701,103366375415972),(1702,1121526065091354788),(1705,2292179711696774761222180664901661),(1706,408558903202638678561548705852),(1707,69519986951421555606069398),(1708,2089071),(1709,107598382910851810972770345),(1710,107598382910851808959569961),(1711,139103590645933),(1712,7121289989798757638278),(1713,224496517633718386492145986908729745885438107503951876),(1714,105564995911839),(1715,1062976521022054601),(1716,13134590746069945851940),(1717,16644579382),(1718,1031434827398979717),(1719,9334921796642040709254),(1720,65305546110558776927524043133746167844),(1721,846776247359012997),(1722,2596457951153642117196160751501372),(1723,562205623273948927328412147479558953918485),(1724,1860053724232704050),(1725,871548476862218111511624720416),(1726,1139514621720625180),(1727,761196308023378065),(1728,103366375415956),(1729,1139514621720789020),(1730,871548476862227120360885231648),(1731,8264956587270854148140),(1732,102262970523709),(1734,864785694038827049),(1737,108207679151342560238952546),(1738,1148524020133961894),(1739,1062975419295498403),(1740,628940037776913479627451900052),(1741,124259512541362),(1742,564532698138107373520033136656),(1743,1062976521022021796),(1744,37726371519691933470824745679074433960165406457860),(1745,103366241058949),(1746,819754649997312054),(1747,12987084341976316444751),(1748,8264992624863697272860),(1749,851279842891890716),(1750,554629177676250378731163729936),(1751,1135012671696379957),(1752,76473118411316372855619747),(1753,2048768509300306193827614299308036),(1754,59489889687644719326815724927050891286),(1755,13134568228071808999492),(1756,14020102025496744124445),(1757,7822243745502072119380),(1758,13134563722822712401961),(1759,12544182333623511449619),(1760,982954919004746136508650536964),(1762,14056833363716612964420),(1763,124259512262803),(1764,119686534117683002794442758),(1765,8539359963300002854176938770735172),(1766,17114644673),(1767,869298093786661009),(1768,124826092412250233525387314),(1769,136351590015108),(1771,100617461989524),(1772,103366643851412),(1773,1031427680908771372),(1774,8265010643660253265948),(1775,2596457951153642090159166871412777),(1776,38690238323562511285649468),(1777,7221379650771543236788617971671108),(1778,13171551798108588179516),(1779,1076460377775333538),(1780,70126220951332925597876386),(1781,107599010100150317097525289),(1782,2596457951153310035264936822022185),(1783,103070334493106666562404422),(1784,7121294495048188510236),(1785,70126147119328882098208916),(1786,887309743919513732),(1787,2596428234849748118979676633169967),(1788,100617462005910),(1790,963870387829194903),(1791,76472970796833586428920008),(1792,102816485318825),(1793,118757927321736),(1794,11544125607),(1795,2190750330402161762012256058769428),(1797,3023169),(1799,14056968488198980911154),(1800,1135009372893569078),(1801,69218973125743600217522310),(1802,959382182841319572),(1803,626466878999102131233380147348),(1804,1031427680908943508),(1805,990910679572963476),(1806,1044962122512515238),(1808,990912328639078547),(1809,13134568224771864559652),(1810,6863004039872313966650),(1811,16711983273),(1812,2941271),(1813,8707908163813372436644),(1814,21270183513566204138249100117458419741),(1815,2393581855892634958362446972370964),(1816,13171389648178554486852),(1817,2190757759251544686370865824809028),(1818,2089190),(1819,2810197),(1820,292182262422707962826025648148),(1821,13134590746619634556964),(1822,869298093518225553),(1823,100617461989397),(1824,136904701550793),(1825,1049464070926041191),(1826,911162558709727164258098479149),(1827,911162558709727160407928733737),(1828,972894631594893445),(1829,103366241173661),(1830,2941257),(1831,19608344260406572436250161416688418884),(1832,103367511432038939215175750),(1834,65289890285396626838315144),(1835,1582216129874555527191914881269764),(1836,136904634474695),(1837,1139510223473844393),(1838,2150175607069896720337866078683142),(1840,59155027327946957275708018381730652258),(1841,972894630655205540),(1842,56221729112648395598741562),(1843,30409761886187153411894014828654379100),(1844,6937391257021560604250989111468104),(1845,812122821726039217393512292360),(1846,100063074852905),(1847,2150185509078721673959301611405318),(1848,2596457951153642076648368861839408),(1849,1044943426788049029),(1850,1044928033423794309),(1851,65289410742128095838478472),(1852,14020102025498287956060),(1853,65285794743380556426846244),(1854,21270183513566204138226585967612239913),(1855,972878135564689544),(1857,140203706032303),(1858,140203236270255),(1859,959377233830633608),(1860,104465886920863),(1861,13134568226422340083780),(1862,7221379650771543236786418746949652),(1863,1032480683002407275170045272084),(1864,7010605019008093888666),(1865,981896881436541108),(1866,777463219196379063835288641562),(1867,8338788606713825362083),(1868,1139547061073256666),(1869,2596388618048186536255428714168388),(1870,8523427179288354660498),(1872,1044928033423917201),(1873,138547122937921),(1875,109413689352324),(1876,2596457942085776020265824321568788),(1878,1008898681950707765),(1879,1026937276964839561),(1881,105565331456053),(1882,118757994446981),(1883,65289373713512167650754692),(1884,127005875265686),(1885,108203214796077944535818278),(1886,124825944815779095688028198),(1887,815246651317002388),(1888,13134644792563942072356),(1889,544758907139085341769740632196),(1890,959382729979379844),(1891,21270183461566677158022136442858536980),(1892,7896071249241727221809),(1894,842272648067260564),(1895,111229993524735999197446192),(1896,1144013822497169554),(1897,1008911878305325169),(1898,815241700896677949),(1899,8560320671284265549957),(1900,21436195036172093023793642868339974214),(1901,13614273655877617418332),(1902,8560081978854747472005),(1903,1044930232648343685),(1904,1044931881915957381),(1905,316950433490434824910536146980),(1906,304564685535939171768556896278),(1907,99517748903973),(1908,1148518522240229545),(1909,12282380423),(1910,68916741670855888258367620),(1911,64382863798220936614838405),(1912,7785341243557791547526),(1913,7859263334438789087366),(1914,136351656091689),(1915,17114800297),(1916,1042379669217645936607092088885),(1917,56825417187140972093513861),(1918,93091900251237576618647572),(1919,20771662155537440301522509057554415676),(1920,12752183431),(1921,279805582444863566835836362772),(1922,17114644654),(1923,2924887),(1924,103366375415965),(1925,139104060088493),(1926,9408708775685859287174),(1927,20771662145633012960815346511126167597),(1928,954875284611965077),(1929,100617260679327),(1930,9297974259800998035580),(1931,1071984270166532259),(1932,70126146966182303028650117),(1933,1135037411917013169),(1934,1026920782679572580),(1935,869299194305052829),(1936,8560158537849054044293),(1937,13134590743870720876589),(1938,968382783818195111),(1939,9298185895994377142317),(1940,1040457421292904614),(1941,106115422937254),(1942,102762421305909871135760404),(1944,1040457421293019305),(1945,136351724232836),(1946,65289890285401574774816913),(1947,13171538285659498971196),(1948,812122821726079750339444654148),(1949,114852565058374337016070204),(1950,900812295256481924),(1951,65289890285391678364860552),(1952,99517749076101),(1953,13171524772660922433586),(1954,5050894465009178408385407205261445),(1955,1144013822027276420),(1956,9297911205006893154428),(1959,2596457951152682773895092763861012),(1961,2596457951153199170125421045161996),(1962,93091900251240875354857492),(1963,102763306790159455309299732),(1964,8449599694786998206597),(1966,20439172609950901952950022581132566532),(1967,16711884999),(1968,107599010140684363212816420),(1969,125357748199465),(1970,114852675792889672456699949),(1971,100617462063261),(1972,114852675792884723245228092),(1973,136351522816065),(1974,136352328220840),(1975,1008911876090159145),(1976,1040435979809603747),(1977,1008898681950707761),(1978,138555109965933),(1979,107599010140682712871411717),(1980,846786653983331405525146026057),(1981,103366241099909),(1982,12544763301824874299460),(1983,118210252202167),(1984,812122821726079750340384202820),(1985,139104060137653),(1986,139100503318685),(1987,139102986395829),(1988,136904701550761),(1990,139103053717532),(1991,8449599696438547783828),(1992,8449514117596844277894),(1995,13134617770966043172905),(1996,107598567396306946577735716),(1997,1121524415822626856),(1998,1121524415822856232),(1999,1044950023857815697),(2000,15680218908594258329668),(2001,139104865722581),(2002,990910679573217413),(2004,1026932878649893001),(2005,8523427183136846692498),(2006,139654956810397),(2007,864793393506000949),(2008,1044961021390069893),(2013,465521675725584822268471689356),(2014,1144052855360430133),(2017,117655731044455),(2019,1026938374999433316),(2020,963880283634851912),(2021,963880279406862408),(2022,1035945574925262912),(2023,139652338999399),(2026,1144051210186719272),(2028,139104865657020),(2029,124258908332215),(2030,8117540287063193190533),(2031,864759855247564864),(2032,139104865722525),(2033,139104865722396),(2034,107603548017206848156672036),(2035,139654957015228),(2036,981896882174345348),(2037,125908712857797),(2040,124259243802771),(2041,871586558025535972330359496736),(2042,139102919295133),(2043,136354274648188),(2045,8523427203480563409065),(2046,140200283398255),(2049,837755296960454709),(2050,136348099911745),(2051,124258908037267),(2054,102763085447249917576388681),(2055,136904835653801),(2056,65289041676625739040997509),(2060,972888030967922833),(2061,1148544910854865040),(2062,972865490375549061),(2063,963886881912397913)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2478455,get4 s2478455 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2478455 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x351a3d4ca4514f5 0x8b446e48018202 0x9541444a7b843a 0x308c18b82291a8f) (w 0x25426a7c00500aa 0x317a6a8c3bb076e 0x110a6c5c5ed10d2 0x291434e81c705d2)) (q (w 0xc7c04c42e9828a 0x363e10d8289062e 0x3d46c8c7f31131 0x375609b8dc38202) (w 0x30e2a080c30afd 0x2f2c11486f71369 0x193423a85210512 0x2ad45608899171a))) (q (q (w 0x1b341a382550886 0x1a743d481c70d4e 0x252c2c8814505d2 0x16d454885bd14d2) (w 0x12ea174ca450fe6 0x1aac23a8c831c9a 0x37c3a88a3d156a 0x9dc13f809902c2)) (q (w 0xd1c1c2824104aa 0xba402380551132 0x2a444a58591148a 0x16f453484a30b6a) (w 0x227c7f9427f8fe6 0x3b42f6855d10f6 0x3ce2174c5390382 0x1b3455a8ac108ea)))) (q (q (q (w 0x1c42378f388d3b 0xdf41bd8bd11582 0x252c2248899186a 0x90441740718242) (w 0x1aac23a8c830cda 0x1a740388ab50c9a 0x22245bf885f10d6 0x45c09e8cdf110a)) (q (w 0x16d4548859104fe 0x1c62de8a690946 0x164417489711baa 0x16f453485b51522) (w 0x17b44b8427f945e 0x2ad43558d1f00e2 0x16446eb81f9045e 0x2a4429c85bd14d2))) (q (q (w 0x1c613f89d50b6a 0x3dc08381371b21 0x2b1413f89d500e2 0x2aac55d86db153e) (w 0x318a038c98f0ec2 0x2e2a13fc7551d4e 0xba60a481470166 0xfac1b1469d8252)) (q (w 0x19343568dea8ec3 0x20be1dd8c568f53 0x2ae24c7c5d70aa1 0xcec094869d1d72) (w 0x315e2c98b18986b 0x4840a580bb1715 0x13442468b9b1bea 0x184367844909a6))))) (q (q (q (q (w 0x375608488ce9b23 0x1b3c26884491f21 0x5226fdc9431562 0x1b3c2684e09807e) (w 0x2ed2706c0610912 0x387e12c86c31d3a 0x39365ad810908d1 0x21da729c34711b9)) (q (w 0x7046c54e5f9d7a 0x3a060188b709b17 0x3a7e07b81210291 0x196c17783a303ed) (w 0x2a32177c2511892 0x119c2b743a38b26 0x3d04020821d1de2 0x3a96085814906ce))) (q (q (w 0x8741178ec51dd9 0x15401f810b06ce 0x3a7c7524eab80c2 0x28ba758c33b1d56) (w 0x1c43b24ebd8722 0x2bd45624071958a 0x3bb4019856e9d8b 0x8e411288929d97)) (q (w 0x26ac23a89a29de3 0x3d2e23e866c9e5f 0x1a8c00481eb1481 0x3e82520c6591bd2) (w 0x1d5a6f4c87d0e86 0x7ac6f34f4d867a 0x35726f3c6a30d3e 0x1e3437285db1c62)))) (q (q (q (w 0x1f7c0784d5d8f16 0xcf45fc47af8f5e 0x28ac1c789f08fbf 0x29027adc9931ea3) (w 0x8d41b14a418d7e 0x8844634f8b867a 0xcf46068bf89f23 0x1856301861497f3)) (q (w 0x30361128239119d 0x1342106c20d1e95 0xb3a7a5cb710066 0xcf476642cf8442) (w 0x10144cc4ecd8206 0x1b145ab4f938806 0x2ebe2cc8bae9f2b 0x22a2579c34b15e5))) (q (q (w 0x41c6b94fa18442 0x6be0d7816e9ae7 0x34da7d3c59918d1 0x246425c4d3781ce) (w 0x1a0a48cc6b508ea 0x41c7c84fb3891a 0x26cc1de899c9f23 0xeac0d783b09f6b)) (q (w 0x3ede3728c60835f 0x162a612cc2506d5 0x15340918767201e 0xc344938cc29f73) (w 0x39c6df49278dee 0x3efe596844a9b7f 0x18827e0c30d18d2 0x2ae41b583650682)))))) (q (q (q (q (q (w 0x374c1b34fc596f6 0x2d847bd88c69fa3 0x2c342b14fd396f6 0x3fb602a81489faf) (w 0x1ad437b85211495 0x21ec711855a9497 0x2d844664e239162 0x23f27f7cb7b1ef6)) (q (w 0x8bc2c14e239c46 0x3aac752854906ce 0x37646c445838216 0x1b0c33f4d89876a) (w 0x3aae3668f449d4b 0x3dec7a2cb6111b9 0x3dc1b34f7b96f6 0x247554ff38682))) (q (q (w 0x3fe62fc89669d57 0x3ffe03084870069 0x28ba800c10916a1 0x402603889f50716) (w 0x402e07b81071131 0x2d847688da31131 0x8e41b54da396f6 0x2aea809c1071da3)) (q (w 0x29a280aca691f2a 0x210c4518fa716c6 0x7042f684110896 0x25c44da8a13061a) (w 0x100c20083eb1582 0x265c6d18517076a 0x2bd45484517871e 0x27545628517202f)))) (q (q (q (w 0x27d45178aab2012 0x87c44c451780e2 0x36240818970a043 0x3d1c1b3502387aa) (w 0x1c0455a822f088a 0x265c7008f41136a 0x1b94509833d071e 0x1e843bf87850ee2)) (q (w 0x3afa222d0230bd6 0x2d8434a4ebf8206 0x2cda34ac3ff1d7e 0x13ac05482d90dc2) (w 0x301c31383990ff2 0x10443b883350c7e 0x284c0e08b010bc2 0x252434a8e0112e2))) (q (q (w 0x408c3d08a8114aa 0xa6406287ae8153 0x1dc419a83990736 0x5d47668a130822) (w 0x27548118a551292 0x8bc6638cb885b3 0xcf431f83670a32 0xb644b8840b0382)) (q (w 0x11bc00f80a9136a 0x14e464b855b01c2 0x265c6d18c55153e 0x20ac43d88a3071e) (w 0x111447b88fd1202 0x28bc3d0807113ea 0x2b1c5488aab0bd6 0x2b1480489d50a2e))))) (q (q (q (q (w 0x2a62c8876480e3 0x265a038cac500e2 0x2bd403842d9871e 0x1c343c84071958a) (w 0x1d1c1ac44458c36 0x17a428f863e8a2f 0x117c3378a428c37 0xcec72d469588ca)) (q (w 0x1ebe19e83aa8dc3 0x11d4580ce230ef5 0x331e08688da9973 0x1d92697c2671a5d) (w 0xbc7a445a58b4a 0x26c4697896c9c47 0x396e01684989a5f 0x25ba3b0c33d0ec1))) (q (q (w 0x8945fd4cc7998e 0x88458e88ce97f7 0x3d1e19d89b10466 0x5ba7a4c33b1639) (w 0xeac09281f309ce 0x41c1c18381075a 0x3c0419d836b0206 0x8844494f499e92)) (q (w 0x2242804c9730466 0x4024113821d045a 0x19343568d5aa013 0x3bc61178ef09ab7) (w 0x408e4a6822d1151 0x1a3a812c6211325 0x16542518cdf1c52 0x38be3558e2e9c53)))) (q (q (q (w 0x1f7c069802f08d5 0x1dfa7a6cf4d0ec2 0x16547bc50278bc6 0x8e400b50298a72) (w 0x3d9c4b6502b844a 0xf54584502d9362 0x40be1138ebe9613 0x14cc818cab906c9)) (q (w 0xc2c22550338802 0x156a0dec3d1037a 0x3d822fbc5f708f6 0x379623a86f31bca) (w 0x23ea81acae11985 0x233a81bc65d1e82 0x2f6a81cc2330442 0x324c4554bdb81ea))) (q (q (w 0x324e577864d1a76 0x53269dc30d1c89 0x31e44ba503b80b6 0x49c0a54c799d66) (w 0x9a61348e729d67 0x3d6a745ce8b0ac1 0x17540b8503d888e 0x41060bd855aa07f)) (q (w 0x23f443d88b11d19 0x3a3637984750efa 0x37a6f2c6b51bc9 0x127a06fc12b02c2) (w 0x1934658412b976e 0x27347668968a087 0x117c2328668a08b 0x25bc07d8cc6a08f))))))) (q (q (q (q (q (q (w 0x2da62ca8b68998f 0x128c4418cc91925 0x41c7d0894e9927 0x36047848b6106c6) (w 0xcec1ea83d3076a 0x283c6978baa9993 0x34be1ea89d11362 0x27b47da902f12a9)) (q (w 0x337a4f6c447077a 0xc5c04c4fa1822e 0x2ecc5b08e64a093 0x40cc4e84e658a66) (w 0x1d242b0504b9362 0x413e02d8288a09b 0x36923f5c6590fd5 0xbb41314da58676))) (q (q (w 0xbb61fb8b7a84c7 0x2f6a305c60b0c29 0x76c6bf46158206 0x7261fa81c897b7) (w 0xb3a6bfc3451ee1 0x5d441742cf87ce 0x320e3ac8c82905f 0x39227b8c3e71f15)) (q (w 0xf44294e498b66 0x3e2e3ac902890a7 0x3ee2752c6591d49 0x10142224fb98b52) (w 0x37e1a380de888b 0x38ba57dc3c315f5 0x169c60e4e2f8eb2 0x1636281858c983b)))) (q (q (q (w 0x363a65ec7a31979 0x146114d8f801e 0x3c661188f189847 0x3662371c7730dc5) (w 0x1aac5814d9984ce 0x576361815c9607 0x2d12808c0052021 0xfb462c4b458362)) (q (w 0x2ca63d08b2898b3 0x249a6d9c4651b65 0x1d6471449278f46 0x27b61ea89ec9c53) (w 0x30825b7c5df16dd 0xd141774c218362 0x3f063d18fc085df 0x2eba3fdc0a50ff5))) (q (q (w 0x2341604baf8d72 0x129639f84a48583 0x3072417c447105d 0x164c5f84c1d8d92) (w 0x1b8e37586e297e3 0x3aaa375c7591605 0xf4c4f64b038462 0x347e3558d1e93db)) (q (w 0x34725a6c5991699 0x87c1774d1d81de 0xb0627282c085df 0x3992252c5390949) (w 0xeec51c882f0676 0x1faa51cc175076a 0x3e144e847eb8d86 0x3f144e84e6592da))))) (q (q (q (q (w 0x1bd47454eab9326 0x14ec3ed4e8b88f6 0x19647f88c0ca053 0xfc419e8e4aa0a3) (w 0x3896712836aa0a7 0xd0482ad00906d5 0x3d8a82bce4b0206 0x3e9a82cc6a716ae)) (q (w 0x17b40e0844b165a 0xe1282dc3bb165b 0x9cc51e505d83d6 0x2c00a88fa84e7) (w 0x37606e898ea0bf 0x15da4c7c5ed1649 0x21a22bbc40318b6 0x4a454e48698bda))) (q (q (w 0xf9c7a38f48964b 0x1bfc3344f479362 0xf401d868c9e93 0x41c11c8366807b) (w 0x410e3569042a0c3 0x418e03080551dd9 0xdfe2dd837f00e1 0x119a80ec1092039)) (q (w 0x4247ee50658066 0x2e848008df29fbb 0x37526f9c4890d9e 0x3f42334dd581f2) (w 0x3b0a07ec56b1f4a 0x3c544d94ec39f4a 0xc4c2928e709f4b 0x262c6378aa2a003)))) (q (q (q (w 0x419e2a48eec9547 0x1a1a07ec0fd0ad9 0xd243ab50698ca6 0x178c29d8c8ea0d7) (w 0xf3c1e98d2ea0db 0x3fc4674d2f877a 0xffc4b941138226 0xc344c8506f929a)) (q (w 0x5c11089aea0e3 0x30347d988cea0e7 0x9444674fb397f6 0x41de19d8c50a0eb) (w 0x41ce1198b6120e5 0x1d82078c7dd01e1 0x38923b0c9552046 0x2dec3b090530206))) (q (q (w 0x140472d476196c2 0x1f761e98bf48a03 0x1dbc81349559f6a 0x38962fa8f6897eb) (w 0x396e3b785e32051 0x3da62fa87050f09 0x24be51d892f166d 0x26c251dc22d1bad)) (q (w 0x29bc497470b8e16 0x2da471b8f8a925f 0x3ed61208e2e9c6f 0x352a811c5ed02f9) (w 0x2aa2711cd811c46 0x417a813c96f0c22 0x14ec2ae50298026 0x40a64909028a0a7)))))) (q (q (q (q (q (w 0x1c8a82fc8d90e65 0x10444f442f185e2 0x1c1c5e25079940e 0x3744d0507b976e) (w 0x41f67138ab49343 0xe0283fc2af03ed 0x1ac45275081886e 0xcc419989d6949f)) (q (w 0x420e1088c6093af 0x42164d48a5f1542 0x264c4b6833b0aed 0x13042c7457793a2) (w 0x2e34059828e8983 0x421e0f383988b1f 0x197e541865f1e99 0x2a0e3c581f91f6d))) (q (q (w 0x1ad465187431d19 0x1a143914f4d8de6 0x14c11480349f6f 0x42265a6889c80a7) (w 0x422e3bd87431f31 0x2542846c1f9124d 0x2662847c3d10796 0x253a621d08f1886)) (q (w 0x25e2847c94d0dc2 0xe224bcc99d0dc2 0x22621c4c255087a 0x3702086c10d01f6) (w 0x3c9c398499d842a 0xb0a6e0c30d1a76 0x42463808f278422 0x117c5188f39148d)))) (q (q (q (w 0x3fac340445f88c2 0x291e220879688c3 0x3a8675090490515 0x375a79cc6f31511) (w 0x17cc6345049844e 0x42563b88a0ea127 0x96463787530d45 0x31e06388aaa12f)) (q (w 0x1c284cc33b0701 0xe0284dc1dd11f2 0x5ca84ec1eb03de 0x23ea84fc5490a8e) (w 0x27da775c33b1dd6 0x2554516899f078e 0x41c6182907092ab 0x428611c822508d5))) (q (q (w 0x25ea50ec2571439 0x428e512899f040e 0x522704c0411c11 0x1c0461d4f3f9e7e) (w 0x9a601382689877 0x42962da8ba31dd9 0x7042f690891f4d 0x9446c750898d6a)) (q (w 0x15e408d88529b1f 0x2e4c5b445798afa 0x2124427862aa14f 0x1c462728710a153) (w 0x1bcc771832d0a2d 0x42ae3b28a2a8a2f 0x428c23a8e311985 0x2dac5978a29144a))))) (q (q (q (q (w 0x2cbc71a4e31933e 0x75c1548450a147 0x1c5c834445187da 0x32e63808cb8a0d3) (w 0x42b61d582f10f29 0x34aa857c6851c69 0x1e12695cadd15ee 0x42ce37d90b187ba)) (q (w 0xd941b18b611f21 0x255a7c8c33d07ce 0xf744aa90b59d9a 0x27da4aac99f0eee) (w 0x1e143b885f3216a 0x16d476150b58efa 0x392c50f82210eaa 0x255c2ed85eb1d7e))) (q (q (w 0x27dc3b883c90ef6 0x42d41da89551f22 0x3b4c514491f923e 0x3f7c6298a23123e) (w 0x303c1708e5c923f 0x38dc37787030d0e 0x19347178c650946 0x14e47188a271f9a)) (q (w 0x1d9435385a91442 0x11d448e8a150ec6 0x28b4299899f0b32 0x217c57088fd123e) (w 0x21dc43e887b15de 0x314c5118c5d0bda 0x3dc0838957118e 0xb8651280e10206)))) (q (q (q (w 0x2d841b58233118d 0x255a343c5330802 0x25562ed85ed172a 0x1a1c4aa8e311c69) (w 0x1d942d48a210a72 0x28bc50c8a230b32 0x21ec47e891e8d0f 0x16a451085390ab6)) (q (w 0x1a1c51685eb0eca 0x286423a8a230b32 0x289450c82e118a6 0x3c6c14842e198ee) (w 0x8d475f44938926 0x28bc85182e08d0f 0x247e0138f3e85c3 0xb861708af5143d))) (q (q (w 0x1e0a4aacba50ef5 0xfa44ab4a279c1e 0x2f0619f8bc0974b 0x2e625cbcb9706b1) (w 0x2bdc3c187f50e0a 0x1fd619d8d568e0b 0x350a6abc7711155 0x193c32883591b7e)) (q (w 0x208443f85f50bc6 0x22dc45a8eff1156 0x11d46308595115a 0x350e29c86f3014a) (w 0x318a718c12917c9 0x38de2d48c410eaa 0x1c0c15d84ef0ce1 0x119c235856a89df)))))))) (q (q (q (q (q (q (q (w 0x248400a800b0026 0x15ee2bd89d08ad7 0x87c23449219456 0x37cc3678e0d185a) (w 0x122c2418fe89be7 0x320c57882c28907 0x30cc7378f488587 0xdaa578c5410a7e)) (q (w 0x38364d783f320e6 0x3bb42b78007123d 0x3b0e3808f36923f 0x342275bceb51d6d) (w 0x3bb622e845503b6 0x2c72761cec30f51 0x1e748594b1d885a 0x48c2c54f378be6))) (q (q (w 0x8c4790458b8a9a 0x3da45fa88669e43 0x39340a44867941a 0x1674094891b0fe6) (w 0x19646274bf580c2 0x184364828c989f 0x2dfc57b8c449c9b 0x1bcc35a8668988b)) (q (w 0x2dfc1038c3a9e93 0x2adc6cb4c3b95ee 0xfb422881949b2f 0xe6c587877c9f23) (w 0xd1c5228490961f 0x413c2484fcd8242 0x2aea7efc34504a2 0x16647874abb9c6a)))) (q (q (q (w 0x4846a283829c6b 0x33da6a2c33b0022 0x10ac6754cf781ee 0x7a27f4c45d08ae) (w 0x90e32882430532 0x1b5a827c31908a9 0x1b5e3b287630b7a 0x9ca839d0a71985)) (q (w 0x9ce1b583630ea6 0x3d92494c33d1251 0x1bec5294f65878e 0x2e8c779891ea14f) (w 0xe7a48fc5b50216 0x16742b650b58666 0x61c16950b78a8a 0x61e0eb84510552))) (q (q (w 0x3c7a0ebc0551dad 0x1e32169c3e30842 0x1bec73e4ed787ca 0x41b278fc3d91cfb) (w 0xc84684506d8ede 0x114285cc45d08ae 0x169c6724185830a 0x23e409d8b9099cb)) (q (w 0x424e0e09092a177 0x422a5d4c5eb1751 0x32f2845c901116a 0x2e4447c4cbd9ab2) (w 0x42f6030812919ca 0x3d327b2c7711ec9 0xc8c68450bf8b2a 0x43061f28eed08ae))))) (q (q (q (q (w 0x41ca861c8b318fd 0xe4448950c58422 0x3c0068eeb218f 0x393a864c917000a) (w 0x24c423a84a31ab2 0x148457a8e3711ca 0x2aec49c89250c9a 0x24345b58e270da2)) (q (w 0x114021893f2192 0x3bac48980a5118e 0x14007800d122e 0x1d942c887630d4e) (w 0x314c49a4e379286 0x3444c89431c6e 0x3c0249ac00f000a 0x3449a8899085a))) (q (q (w 0x245e48b800f000a 0x51249ac5350999 0xfc00780410c2a 0x13ec2894e3783a6) (w 0x393e2f1905289f7 0x231c48b838b1225 0x3c06007800d000a 0x1ae449d8e1d1271)) (q (w 0x1a9c02280430d66 0x24c5978f048087 0x1dc4601493b9286 0x14e42c9879d0bd6) (w 0x1e3c2278d1a9c3b 0x38744a38ad50dfa 0x24fc3cb842713f6 0x3446e8af511ca)))) (q (q (q (w 0x2e7c498800f000a 0x1064a18041007e 0x24923c7c7651285 0x1e3c2de85a90082) (w 0x250c4a5893b1272 0x1d5c19e8a468083 0x245c1b680930122 0x3c00680051132)) (q (w 0x24c0488a46973f 0x3444c891706da 0x4222523c00f000a 0x3b341b188a903f2) (w 0x231c3a98a4707ce 0x2e7c007800d000a 0x23944df88911e02 0x13942d485b50aa2))) (q (q (w 0x250c2dd88dd0f46 0x3c0068005118e 0x343c98898948f 0x2904391800f000a) (w 0x1142da8a471272 0x250c48b836d0126 0x1c8e49f892504d6 0x231a523c86f1a19)) (q (w 0x140068041071e 0x250a020c917001e 0x2dac4a14b9f98a6 0x314e049894b1e0a) (w 0x250a020c041121a 0xe344894d0d8ec6 0x245c2da85730216 0x10427f85031286)))))) (q (q (q (q (q (w 0x231a68dcc53121a 0x3c002800d218e 0x3c040818e089e03 0x1c8c1888d531152) (w 0x1b942598043127e 0x1400688c70082 0x16f42664723801e 0x13fc4a18045007e)) (q (w 0x156a704c04109f2 0x17ac6018de99bd2 0x3c0623a85990f3a 0x21fc4898c5f1151) (w 0x38445a8b490a0e 0x243c10390731986 0x3478089470e1a 0x140c372800f000a))) (q (q (w 0x14e449f80430082 0x252a283ce09124a 0x24c428389391276 0x2494391878f0b52) (w 0x243468d88e51c12 0x3446e894318a6 0x2262283c00f000a 0x140c32047239dee)) (q (w 0x16ec283804109f2 0x2aea020c5071286 0x1a1436c4507965e 0x12be34284ae8db3) (w 0x1b52369c6850da5 0x1a1425846d58d0a 0x196632c8aba8963 0x2aea486c68515d5)))) (q (q (q (w 0x1a6c55d46938d26 0x1a463488aba8d37 0x2aea34fc69f1575 0x1a8455d46a38d46) (w 0x13a634284e88d43 0x2aea360c6c11575 0x1b2455d46c58d8a 0x1b1e3638aba8d93)) (q (w 0x2aea361c6c31575 0x96455d46bf8d7e 0x197632e8aba84b3 0x2aea38fc71f1575) (w 0x12ac55d46978d2e 0x97e12f8aba8957 0x2aea129c2531575 0x98455d425784ae))) (q (q (w 0x97612e8aba84c3 0x2aea487cb431575 0x30f455d4913987e 0x24c66178aba924b) (w 0x2aea49cccc51575 0x367c55d493b9a9a 0x251e6b38aba927f 0x2aea4a5cc291575)) (q (w 0x2dac55d4aeb976a 0x2d0e7208aba965f 0x2aea051c0a31575 0x1a1472c4b6b978a) (w 0x2f163428dcc976b 0x2aea614ce851575 0x3ca455d4c2f9d3a 0x2ab63428aac987b))))) (q (q (q (q (w 0x2aea4ffc9ff1575 0x3e7455d4c3f9f56 0x33167c48aba98a7 0x2aea68dcd7f1575) (w 0x1a9455d4d4d9f36 0x5760ae8aba8d4b 0x2aea171c2e31575 0x3fec55d4c1d983a)) (q (w 0x2b9e5738aba9acf 0x2aea659ccb31575 0x2c5455d46178c2e 0x2f9e3428be6962b) (w 0x2aea6bfd01b1575 0x30d455d45858b0a 0x367e75c8aba986b 0x2aea520ca411575))) (q (q (w 0x379c55d485590aa 0x379e70f8aba9b9b 0x2c0a132c68504c9 0x3a9455d4b038d0a) (w 0x1fae3f58aba9c13 0x2aea70fcf311575 0x40dc55d4c6f98de 0x31ee63d8aba9c83)) (q (w 0x2aea72ccf171575 0x41ec55d4e85a0a2 0x3a9684b8aba9d3b 0x117a32fc6850cbd) (w 0x1a14260445f8d0a 0x9a634282688983 0x42b2726ce4d1575 0x313c55d4eb98d0a)))) (q (q (q (w 0x3c167ca8aba989f 0x2aea3fac6850fe9 0x1a141784a1d943a 0x2aee3428d4485e3) (w 0x245a342c6850dad 0x3400288c7071e 0x3c0068893001e 0xfc49a46d7800a)) (q (w 0x2e7c020808b008a 0x14843ce8dde807f 0x236c4488771002e 0xf7c1fb83f3141e) (w 0x3446e8043076a 0x23145cf800f000a 0x144498917071a 0x127a022c00f001a))) (q (q (w 0x16f45ab803f0d96 0xfe4a18041000a 0x2cec1b58a8311b5 0x14842cc81b50282) (w 0x140068b9f11ba 0x35643994891801e 0x387446d878b0dca 0x115c17d8427141e)) (q (w 0x148444c889108ba 0x2b84437889f002e 0x17b42ad887d10f6 0x10c1a78e371152) (w 0x11d45cf88dd0b32 0x142d488bd0a72 0x245a448c00f001a 0x22444624935871a))))))) (q (q (q (q (q (q (w 0x223c4a1878f126a 0x24c0488b53007e 0x3c002800d0116 0x32040a08d128f1f) (w 0x2246049808b06ca 0x236c3b883c91921 0x1a0419386e50e12 0x3840a0835f08ba)) (q (w 0x22a42f680930116 0x2e7c46e834f1c6e 0x282c3a9800f001a 0x7d21afc0051122) (w 0x19dc3c588db0f3a 0x376c1b58309078a 0x224c4488a0b06be 0xd3c71b88a90bda))) (q (q (w 0x1400b8b9f11ba 0x14843b2800d001e 0x250c29c8d0d002e 0x23742cc88930086) (w 0x3c002800d173e 0x10c1c688c48087 0x1e3c4528c55117a 0x224c4a18917008a)) (q (w 0xfc44780410932 0x22c049809116a6 0x1b5c0078005001a 0xfc57a8942807f) (w 0x3c00680050e46 0x1d244aa40059286 0x11d43798f010e8a 0x362f5879d0d6a)))) (q (q (q (w 0x3e3a3874d1921 0x21fc47e8c950f05 0x3c1ac881f15a6 0x3e2fc80ed07b6) (w 0xfe0028da511f5 0xaa41d482c10131 0x205c28282d7074e 0x140c03c81630312)) (q (w 0x10600283ed09ee 0x51a021cf391515 0x4a475a40458b6a 0x1404c408b84fe) (w 0x24e0028b508123 0x2f6204cc0051a11 0x141754189800a 0xb060028bd083eb))) (q (q (w 0x2fba175c00517ad 0x14673435f800a 0xea60028b8c874f 0x138a36bc00513b9) (w 0x1447944e3800a 0x11ae002846a8e47 0x139a3a6c0051735 0x1423644e7800a)) (q (w 0x119e002846688db 0x25fa3c7c005102d 0x146b74817800a 0x23ce00288fa9123) (w 0x252a47dc0051c25 0x1469c4917800a 0x250e0028df4926b 0x2e1a4a5c00519c5))))) (q (q (q (q (w 0x146774955800a 0x27760028f0c92ff 0x1092505c00519d5 0x140ae4425800a) (w 0xb8e00282e282bb 0x23e23e5c0050f95 0x1433348f9800a 0x161600285848ccf)) (q (w 0x3642541c00517f1 0x147794b51800a 0x2e1e0028e4096a7 0x197a07ec00501f9) (w 0x14750465f800a 0x163e002858e971b 0x37ca5cdc0051dd9 0x148324b9f800a))) (q (q (w 0x1efe00287be97a3 0x1142241c0050905 0x148504451800a 0x2f66002909a97af) (w 0x247a5f7c0051f21 0x140c3491f800a 0x2fe60028d60830f 0x612648c0052171)) (q (w 0x1485d4185800a 0x339e00290bc99c7 0x3fa2675c0052181 0x99c0d74005800a) (w 0x33820d7c0110556 0x2d8400b4cef8646 0x72c3c74d09820e 0x2642648cc911736)))) (q (q (q (w 0x2e40484d0d871a 0x344e22b82e70352 0x34e64418aef1b69 0x22126a2cb111581) (w 0x3c1c63247d78fae 0x3566251875919be 0x35866df80ef1b65 0x262a6b7c2570121)) (q (w 0x2cbc4c54d919dee 0x21f481a8aa49b4b 0x297c23a85950ab6 0x2a4c29c821118ee) (w 0xf041ac4db598aa 0x2f146ae8da49b7f 0xfec5b68aa108ea 0x26b40768ae29b4b))) (q (q (w 0xff4372833312ce 0x1e343c48245076a 0x8446da85db1dae 0x16f452f876308ea) (w 0x141a4d6c9a90eca 0x26b45508ae3978a 0x2a4c52f85391b4a 0x315435385910b7a)) (q (w 0x288c55587630eca 0x26b657a8a871552 0x17ea5e2ce271d59 0x1c8428e85c70dbe) (w 0x22b40768c931a3e 0x14e476c8bcb13d2 0xe2c791907308ea 0x193425186f7061a)))))) (q (q (q (q (q (w 0x297c35385911526 0x1d9462a8b2f154a 0xe444c58b630ec6 0x29c45e28aa10422) (w 0x2a1c4d680a5147e 0x343c3c6451d95ea 0x11164d48405088a 0x19342518def16d1)) (q (w 0x297c55086a71526 0x389c3b18c55165e 0x259c0768ead16c6 0x26b4555851d088a) (w 0x2bd45438aa9014a 0x14760928090888b 0x96472645c79846 0x26a437b9084935b))) (q (q (w 0x345c22d4bc59542 0x343e1f28b9a9927 0x2a9a6d2c0990759 0x12bc48d4445888a) (w 0xd143ab491b97ea 0x23e40a54bf58cba 0x2ac05b8ce09b6b 0x10a468b8bd511f2)) (q (w 0x37be1288c4912fe 0x2e7a6f9cb111555 0x10a41604b9f8b66 0x37d63aa88f903b6) (w 0x3d12709cd170581 0x387622289cb020e 0x339271bc59d0d39 0x4182720cc85036a)))) (q (q (q (w 0x19643ab4e4d8676 0x360464e8e1c9d43 0x11144e58aa90802 0x3bb6255858a9d5b) (w 0x2aa2779cdf313d1 0x3c0622289cb1692 0x3b42612ce1d1849 0x2d845bb88dd1c3a)) (q (w 0x2aa422289cb07ee 0x3c361598a009da3 0x14cc6124f1787ee 0x3dec3424c259352) (w 0x11144e58ed107ee 0x330a794caa71552 0x2b846128cc3840e 0x11d429c855b10fa))) (q (q (w 0x2a9452f8591150e 0x3ca4782876515ea 0x31544c58aa11526 0x176c7bd8b611da2) (w 0x11144e583f71e02 0x1102612caa71552 0x3874541836b168a 0x2cbc7568f050a66)) (q (w 0x1e5c857879305ee 0x2aac22289cb0802 0x2a0e5538c251552 0x2e5415d817b12cd) (w 0x156c12285db0772 0x38440a887f0fbe 0x330c83988b7116a 0x26a418686f7040e))))) (q (q (q (q (w 0x14e42c88aa51506 0x11d45548c551526 0x272c3b285bd14be 0x2a9c6128a23088a) (w 0x2a9c5558a871b22 0x5ee5538af51542 0x5ec55390a31555 0xcfc1a088dc82f7)) (q (w 0x2a0e2fc8f0e888b 0x389c5504aa98ee2 0x7b415e8d2c972b 0x109c49484550f2a) (w 0x20ce1ef81ed9066 0x1fd2494c771141e 0x1bec3c147f58242 0xfd44b38aa50bf2))) (q (q (w 0x221457b838f1446 0x1acc2518cdf1dca 0xed42c885bd14be 0x5ec57a8a87048e) (w 0x48c5498765184b 0x262c3308d87022e 0x141c3fa8a9713d2 0x1b2c79e4d2d845e)) (q (w 0x1dae3b581470292 0x1e7c2fc8c0b12cd 0x36460bd877d0f06 0x1c54511844f0f31) (w 0x23dc577868f071e 0x113e25186b3048e 0x1e660bd89291edd 0x113e1da844f1b21)))) (q (q (q (w 0x1a3c3be872d1cd5 0x20245778af710c2 0x11c13a8805100e 0xc243cc844f028a) (w 0xed45558aa50df6 0x91c3308d8703f2 0x16440bd8af5150e 0x297c251898b0d66)) (q (w 0x1dac2d48a930b7a 0x34b41b0822f0472 0x141c3fa8a9713d2 0x113e11c88dd045e) (w 0x35640d18e251b59 0x41a476c8de1181e 0x128c23a85951f16 0x247c5438b6314be))) (q (q (w 0x1a1453d8fb91526 0x1bcc1b6875b1596 0x2bbc44186a90c9a 0x23f445a8861115a) (w 0x2a840fc8ec11162 0x2f94205472d82f6 0x29ec0908b1d1f9a 0xd840bd8777044e)) (q (w 0x1cb44f4868506b6 0x113c55283b51556 0x7445de840a8e5b 0x429c38a8519017e) (w 0xc9461d88d71b82 0x5ec3bb8a231da6 0x262c4d48aa1076a 0x259c2c88a828ed7))))))))) (q (q (q (q (q (q (q (q (w 0xfd43b28929150e 0x26a43b5879995ea 0x5ec119802b004a 0x3c1452f86b5076a) (w 0x2cbc2278aa1154a 0xd6c3968aab1afe 0x16d42a48eca8ed7 0x9143b88de5150e)) (q (w 0x23741f983e71da6 0x7e41da817b047a 0x2a942278aa106c2 0x20163968f0514be) (w 0x1dae3968b2f0ed6 0x2aac1da879902f5 0x201411989a91ede 0x3c1452f86b51316))) (q (q (w 0x113c5508aa50e5a 0x3fe2227c76b13d2 0x2cbc227476b8fa6 0x31438c444f8e5a) (w 0x285c58782010332 0x40046f28cc11d1a 0x288c769830d20f2 0x17d44b38da907ea)) (q (w 0x11d477f85e30bf2 0x28fc2c885b5150e 0x375c00c83b51266 0x9143b8832f020e) (w 0x3fcc46e8d03067a 0x1ad40bd86f3089e 0x1cb60f382168333 0x313a0ccc1990ec9)))) (q (q (q (w 0x1b3402a8c870926 0x3d7c52044939606 0x1e4c5554799921e 0x26a41f98f6e8fa7) (w 0x51457b8d90900b 0x309434781171176 0x1f4c54987150946 0x1aec3b883b50b52)) (q (w 0x201437d8247152e 0x1d4c249898b0f32 0x2a8457a8a870eee 0x91463b8a5f0332) (w 0x375c4f48d03067a 0x113c7f988dd020e 0x2fcc22d479982f6 0x50c1c78a2305d6))) (q (q (w 0x2aac3b2879900a2 0x124c4c588050566 0x31dc52f81991542 0x27a43a9817b0eee) (w 0x237468181071bae 0x146552844f1fe6 0x1d8a0a1c76b0f09 0x113e13581999c86)) (q (w 0x50e0bd83b50285 0x2a4a227cc77089d 0x1dae62a859119f2 0x1e0c47e887b0eca) (w 0x9144d487710df6 0x2a941da83df07e6 0x40c4b385f901c2 0xcfc227822506ce))))) (q (q (q (q (w 0x2a4a3ccc17b00a2 0x297c7a787d398aa 0x21ec3b587670d96 0x3841da877f11fa) (w 0xd9c08189670bf2 0x3b4c19f844f044a 0x1e640288aa502f6 0x12dc3658a5e900b)) (q (w 0x1dac64a85610ece 0x42cc64488fd10f6 0x283c1f389a90df6 0x3dcc40287450ee2) (w 0x17e43cc8a231da6 0xd9c070810312ce 0xed40bd844f044a 0x2a94358826b067e))) (q (q (w 0x2bd4543444f80a2 0x1f4a227c44f096f 0x19343548a5f1946 0x5ec5508b630de6) (w 0x2d5c51e476b950e 0x243b5865b0d9a 0x29ec1b3810b01c2 0xcfc008844f1316)) (q (w 0x26a2227caa500a2 0xfcc12289671552 0xed40bd83df07ea 0x1d8c3538f0514be) (w 0x2bd454387650b22 0x1dae22785071542 0x22c41b381f918c1 0x50c7a688fd01c2)))) (q (q (q (w 0x2a84379876b1da6 0x141c5498591150e 0x5ec62a876515ea 0x297c028833f076a) (w 0x1462278aa51e0a 0x1d5419f8bd10add 0x42c2da836506d6 0x36440cb414396c2)) (q (w 0x176c2fc88fd12ce 0x11d47878aa51b96 0x1a9c2c885bd14be 0x1dc41e387630eca) (w 0x26a419e8701048a 0x8cc01583651542 0x2a1c0bd81070472 0x1582227c0510286))) (q (q (w 0x22c443f88fd1a66 0x11d435c8671116a 0x297c3428f048ed7 0x17e41ee87010ed6) (w 0x259c0708aa11352 0x392c1b28b77193a 0x7e4227844511ba 0x3dec4c58b6102f6)) (q (w 0x113e0288143150e 0xd8c1b581070889 0xd62028c051089e 0x1d0c34644458f76) (w 0x1dae1e18ad0889f 0x2fba3ccc1251d6d 0x1c8c3c782bf02c6 0x1f4e7af869e8f77)))))) (q (q (q (q (q (w 0x10946a18771140d 0x2a4c52f89670d6a 0x16442d485bd001e 0x5ec5388a3f1266) (w 0x1b1c6628a870ed2 0x1bec511833107b2 0x1e0a402c17b154a 0x281c3b8874f0aaa)) (q (w 0x2a1c0768967084a 0x208447e8af51dfa 0x3b0445b88b115c2 0xf6405288050c9a) (w 0x2a9437d8a230662 0x389c550821102f6 0xe2c1c6898b154e 0x3d7c42a44259352))) (q (q (w 0x74c22d474f921e 0x20265888ed2900b 0x10944f4817b1556 0x243e2128ef290ab) (w 0x90448fc3432101 0x2a4c3b882c3140e 0x5ec662891b1dc6 0x45c6ac8a929237)) (q (w 0x2f9471885591546 0x281c3c28343086e 0x1d1c3b888fd1dfa 0x2a1c5e28de51162) (w 0x288c1c8898b1236 0x21541968aab121e 0x84463b8a5f0d6a 0x10944f483d90cc2)))) (q (q (q (w 0x21560bd89a90df6 0x243e35784a31dc9 0x97c7ed82ad1341 0x904487865904c2) (w 0xd0c5f29081022e 0x2a4c0bd8771140e 0x393c276847e921f 0xccc45586550fc2)) (q (w 0x45c0d18be5140e 0x128c7c590690afe 0x2bbc43d85070d5e 0x1df447b88fd1106) (w 0x2a4c2ca8539121e 0x2945388a3f1266 0x1bec21289e907b2 0x2154550817b1352))) (q (q (w 0x315425b85531556 0x5ec21289e91012 0x2a845a58a5f1556 0x10965538aa510aa) (w 0xcec5ed8d170705 0x1f860ed891688ff 0x160a404c05b0521 0xf7c5cd4855867a)) (q (w 0x246e0ed903a921f 0x1ef2499c3351aad 0x14455349a98d9e 0x10962128a079396) (w 0xd9a51fc1630121 0x3262520c33f043a 0x311c1684a71868e 0x2a0e02d849094f7))))) (q (q (q (q (w 0x3ae2549c12117c9 0x309a54bc343086e 0x2a8e003810100f2 0x1152554c1a91785) (w 0x2d92555c31d07e6 0x19343798f491166 0x297c5508aa508ea 0x1da436386d10d9a)) (q (w 0x1d247a44b0382f6 0x3d225e1c4750ac2 0x2a9423a85611726 0x1d0c3a286d114be) (w 0x2d045508b030ed2 0x2a9c076817b0bf2 0x281c55384b70b22 0x2b847a48aa4896f))) (q (q (w 0x3b423a856310fa 0x2d8c5438a5f0bf2 0x12dc0bd864d15ea 0x5ee5ca80511396) (w 0x21f43a18ae11e91 0x2a9c0bd8b2e896f 0x9546258b9082f7 0x16c6494a0791f2)) (q (w 0xc7c18b809094bf 0x31246118e52950f 0x27a41d381250922 0x2a1c51180710716) (w 0x29418f831d062e 0x259c212902f1396 0x10ac0384aa182f6 0x49410d8b8f1fbe)))) (q (q (q (w 0x1c46ee8bdc954b 0x2a9446e88011f9a 0x2540e381251846 0x40bc4e580a50566) (w 0x2a840bd8967084a 0x110c2148070954b 0x3d45228fcd0122 0x9446914b038242)) (q (w 0x114c5518d1711ba 0xacc6ee81d305a6 0x2945528b031542 0x259c212902f1396) (w 0xdf469242d382f6 0x16c6c788dd1846 0x2a94581843d074e 0x272c05282d300e2))) (q (q (w 0x5ec4b38425205e 0x242427a853080e3 0xa2412a87bf0122 0x15403c8035112e) (w 0x312446e88010452 0x2a945818aa700e2 0x109481789cb014a 0x1c6550817b12ce)) (q (w 0x288c6058ddd08b9 0x2a8403889e90716 0x1094159902f1396 0x288a038c17b12ce) (w 0xe344f483911be6 0x1c44c580511396 0x32942224051954e 0x5ee15e872280e3))))))) (q (q (q (q (q (q (w 0x24e24485b30125 0x1d5a15ec3e11921 0x42bc54042d3865e 0x11163798a74884b) (w 0x29d2391c64d1171 0x17ac44388018f3a 0x16ec53780510a72 0x143428585910b52)) (q (w 0x14e447548878a1e 0x16445358a6f1173 0x29645398af518aa 0x1a9c36286bf0eca) (w 0x143428580a50ec6 0x14246ec4250a1e 0x237453c45b78b6e 0x259e25586a291d7))) (q (q (w 0x12ac60e8c2b0905 0x4c00588388907 0x1c1c4a34839802a 0x20e63018838928f) (w 0x1424c5c5031c55 0x76402845ab8b56 0x16b62d6805083b3 0x1422d0c5a100a1)) (q (w 0x16bc02845bb8b76 0x184e30980508b5f 0x1420eac1d500a1 0x183c028460d8c1a) (w 0x184630880508c1f 0x142304c60900a1 0x14b4028452f8a5e 0x16e62dc80508a5b)))) (q (q (q (w 0x1422cfc59f00a1 0x166c02845a38b46 0x77e0ef80508b37 0x1422fec5fd00a1) (w 0x180402845ff8bfe 0x73e0e780508c03 0x1420f0c1e100a1 0x192402841dd83ba)) (q (w 0x190632080508c93 0x142321c64300a1 0x191c02846458c8a 0x14c6316853080a3) (w 0x187229ac62d0a69 0x18b430f461d8c5a 0x78e31681e28c3f 0x3f722dfc62d0b7d))) (q (q (w 0x23c5ec462d8b66 0x272e3bb89ec8c8f 0x3bb24f4c1db19dd 0x6ac55449ed8b4e) (w 0x288e13590568357 0x292a3b0c26b0ec1 0x1bdc8414a4b8f46 0x2a863ac8f789503)) (q (w 0x90a01dc03b0239 0x23ac5d7411d8402 0x2a8e3d18b2c8487 0x2c3a552c7a320b5) (w 0x1bcc8454aa78ee2 0x197e32f8b2e9553 0x29e22bcc75d0af1 0x1d245e54b039e0a))))) (q (q (q (q (w 0x11d4286850b1232 0x2cb62838d9c961f 0x29d435d80a9161e 0x260c372883914d6) (w 0x1e342ed8b2f0f16 0x21c04280830dfa 0x296426d84d909ae 0x246241cca791606)) (q (w 0x29cc53785ed0a72 0x315453585910b76 0x29e457a87650a0e 0x100c4af850d0a16) (w 0x21c04284d709b2 0x270c41c84db0106 0x20e65818a5911d6 0x143c286850b1171))) (q (q (w 0x109441c8a749173 0x20e62dd8764884b 0x3eda475c5a10ec9 0x2ec320495f85ee) (w 0x1bcc39146418c86 0x29f4288850d0a16 0x19645fe4511884a 0x16b43b247238d82)) (q (w 0x260e57a8a788b5b 0x109453e88870ec9 0x1682443c98314d6 0x29f43b28b039002) (w 0x1d644434b0f884a 0x1d8c35f8b0f14de 0x1cf42228bca961f 0x143428588b908ea)))) (q (q (q (w 0x109453e898314d6 0x29f440085b6888b 0x24ba286c765084a 0x143452c84451606) (w 0x16443538b0f14e6 0x21404187650ec6 0x136c26c84d7010e 0x1442286c42514fa)) (q (w 0x1b1453a8a730eb2 0x29bc3b186a70d96 0x2782288c50d0b4a 0x3841da875b1b02) (w 0x367464b877f0d7e 0x227423a8add15ee 0x17ac2cc8da71d36 0x214041850f0a16))) (q (q (w 0x136c26c84d7010e 0x109453e898314d6 0x296428688dd1386 0x1cfc39d87630a22) (w 0x1d642228b2c884b 0x1d9405485a114de 0x21c0428083084a 0x296426d84d909ae)) (q (w 0x221c3b186a70a22 0x2161178ff28107 0x142041c08314f1 0x3462043c52f03c2) (w 0x8bc5ac40a98b46 0x11162d18586884b 0x26226bc5d70ead 0x14bc26644d980ea)))))) (q (q (q (q (q (w 0x142e04a8a3489b7 0x2b9a286c3f71a95 0x2ba2287c3830242 0x20c5cc45118106) (w 0x169604187b28b43 0x1f42044c0830111 0x20c3ea45d78106 0x1cfe04187b68e77)) (q (w 0x21923bfc08310d9 0x20c3d847b38106 0x1e9e04187a68f63 0x358a270c08309c1) (w 0x20c6b847b78106 0x1f5604188948fa3 0x3722400c083166d 0x20c67f48658106))) (q (q (w 0x221e0418c3290db 0x34fa44ac0831cad 0x20c73748b98106 0xc56041831491bb) (w 0x36ca252c0830949 0x20c56c492f8106 0x17ee04185fa9307 0x219a382c0830e09)) (q (w 0x20c57848678106 0x20e0418d609387 0x15724f0c1211bf1 0x169251ac5390b2a) (w 0x1e8c66d4a598f5a 0x29be41c8a8c94d7 0x29ce85b8b0b1e7d 0x4a53ac5190c89)))) (q (q (q (w 0x1d5a53cc4891862 0xfd462d4a7d8676 0x103c5518ac095b3 0x4dc1778b1720e2) (w 0x3fcc1b383631132 0x2bd45488a69088e 0x25c451c8e4d1072 0x35244da8c151f0a)) (q (w 0x1fd444c42ef8676 0x28e67268225045e 0x3d3c3538aef089d 0x1e8451e88770482) (w 0x196c64b8971070a 0x40c09b83b5158e 0xd8c177889901c2 0x128c51c8ff306ce))) (q (q (w 0x16a454f8fcf0a72 0x2a4441c85990eca 0x393419d8a6915ea 0x3e841c242ef8e9e) (w 0x5344688ca8889f 0x51a468c10b1d96 0x2343cc4a398216 0x2ba620189628f33)) (q (w 0x13844c18657018d 0x13862dd8768818f 0x28f232bc3f917f1 0x8bc361824d160e) (w 0xd7c3cb424d8cb2 0x73c0f0809095e3 0x2c1e1c789e49607 0x261c3cb8a1f086e))))) (q (q (q (q (w 0x2a441f38e0103da 0x1c3e272870e9617 0x296a587cfb70f25 0x29bc2c8909316aa) (w 0x2a346dd876512c6 0x258c2c89092965b 0x3afc3b28a5b14de 0x261c11387630da2)) (q (w 0x2a3459689e5071e 0x1e7c3be89011146 0x280c1de87711516 0x10bc8274b2d9616) (w 0xfcc548893511f2 0x2cb65968a1f166f 0x2d063c9843d1f6d 0x2a325acce27130d))) (q (q (w 0xea46934b958ec6 0xb325ccc935085e 0x2b6c1588ef70656 0x1e5c3c98b9905ee) (w 0x352c1b580291522 0x2a342008b0b0466 0x243434840298a66 0x2ecc54887930eae)) (q (w 0x14cc01488e50682 0x10043c685d30e12 0x2a3c5ca870d11da 0x3bdc5464029965a) (w 0x1484545432b9522 0x36ec52d89630f72 0xe3c4f28a6f16aa 0x2a3c2c8832b130e)))) (q (q (q (w 0x2cdc50f8f0b0eca 0x1152014ca8d0052 0x73c0f0878f05d6 0x24d40f0894a839f) (w 0x2a3c3cf879d143e 0x2a2c01486e51e16 0x11043ca432b9522 0xb546b282e505e2)) (q (w 0x2394366802d05ae 0xd0419f867d0d02 0x2cdc49d8b0b0ea6 0x2a3c02182351a96) (w 0xa43728a911e16 0x2a3c021823506c6 0xb9601486e51e16 0x29bc0e08fbf2125))) (q (q (w 0x2c5a220c311151e 0x296c220840f026e 0x1d946eb86cb0b22 0x261c1c789e50ec6) (w 0xb941ff89631c4e 0x8d459b8a1f077a 0xcac7858a8f0086 0x1b945858a031516)) (q (w 0x1e5a014ca8d0052 0x8d449f4043874e 0xa44538ad485cb 0x2bb4613432b951e) (w 0x10c41758a0b015e 0x40c66b89dd08ae 0x77c22b42eb83a6 0x54c0aa89828883)))))))) (q (q (q (q (q (q (q (w 0x1c3628c80508d23 0x115422b80971415 0x382c2254097867a 0x704453ca4b0f73) (w 0x296c1e8840f0f46 0x3c144b187970b76 0xc3476690af0eca 0x2a345488029134a)) (q (w 0x2cc422548ed9516 0xc3457487a30382 0x269450183b91522 0x3d945478a010052) (w 0x238446b884515ee 0x2d543d18a5b1496 0xa44d287650b76 0x23b45018a8d1516))) (q (q (w 0x3bdc4c348ed9512 0x270c72e8aa0921b 0x3154542493b8c9a 0x80433484731276) (w 0x3b0432687170426 0x261c44188b1165e 0x23dc47e82db061e 0x3d946ba8c8b1bbe)) (q (w 0x296c537879d0a42 0x2a2c37b892b146e 0x1d942c889291512 0x23b450f87630d4e) (w 0xa44d283c7151a 0x1e741038ee29277 0x1b442db86c5130e 0xa44d283c71276)))) (q (q (q (w 0x24a43b28a8b1512 0x2a344768a1f0ec6 0x16dc4198a028b6f 0x16de54888ed143e) (w 0x16dc54783f70655 0x1e22195c8ed143e 0x13dc02845b78c1e 0xf1c56848338c86)) (q (w 0x1d7e19d875e91db 0x2c5a404c8090121 0x8946eb81371682 0x389c7268abb11ca) (w 0xcac3b186bf0eca 0x429a49dca8d1522 0x14843ce8f371642 0x2a345aa85bb14b6))) (q (q (w 0x252e54686b10eca 0xfd4547896316b2 0xa44d28b7707ee 0xcac54685071516) (w 0x2a34713832a9387 0x2d8480988e493bb 0x2a3c4a58962946f 0x261c51b83f707ea)) (q (w 0x269428389c313ba 0x2a34545832b0052 0x389c1c789868053 0x24ec4f28029143e) (w 0x28da014c32b151a 0x4846f3432b96ee 0x364c795493b82ba 0xd1c44c494b977a))))) (q (q (q (q (w 0x3d444c49c3868a 0x2b5a51bc10113bb 0x337c7358a35022e 0x23f4441885d10f6) (w 0x384a537c4a311ee 0x37c04849c39386 0x37e09080f5148a 0x11fe07b812108fd)) (q (w 0x20e2568ce271589 0x2b565638ac1001a 0x193425186f70529 0x16442dd8ac10d52) (w 0x31543b28b2f153e 0x2a445b18a6908ea 0xa565688ab51d8a 0xa544da840115a9))) (q (q (w 0x2ad45b18a691b46 0xa567628a9115a2 0x19a407580e5125d 0x2b745bf8de295a3) (w 0x2b5e100898295ab 0x42c214ac2951589 0x14bc64d4ae98bda 0x14643938e609617)) (q (w 0x2cb67ea87628e4f 0x192259bc6cf1741 0x2c1444c4b418b72 0x2d6613382d700f2) (w 0x99c0b280411131 0x5ec0c384588083 0x104591417b87c2 0xbc4ee404182d2)))) (q (q (q (w 0x5ec04c8075031e 0x104228826707c2 0xafc51b818e82f7 0x1f6404c8b59075e) (w 0x114413383e102f6 0x99c51b417b8082 0x199c26c818e830f 0x140c59185d3030e)) (q (w 0xf84020845102f6 0x1040e98d988083 0x13e405f809082f7 0x141401182d70552) (w 0x5940b18899005e 0x8e133807d032a 0x1d403c88171b49 0x8c591816917de))) (q (q (w 0x1043dd817b030a 0x23e40a6402387c2 0x11f4826820c8083 0x8e4653407d81d6) (w 0x2ddc62d810d1132 0x5ee1a08ff0821b 0x3ef4509802312e1 0x8e3bb83c307b6)) (q (w 0x24620c2c79d19b5 0x249a0c3c5390946 0x16646c541958422 0xafe1818df6841b) (w 0x383216bc7a70f85 0xebe15989350282 0x254a228cc2911f1 0x273a0e4c9b70392)))))) (q (q (q (q (q (w 0x200222ccabf0806 0x53226cc29d052e 0x19f2282c0610b66 0x8c44d446678cb2) (w 0x1f0e12984e68f77 0x27da3ecc31b11f1 0xf7c5d248179be2 0x16e468a4817902e)) (q (w 0x197412989669353 0x10ec0e88c5892cf 0x3d4582835f0872 0x257c3cb49b787da) (w 0xc2c17e85a493bb 0xc2e297864885fb 0x2c160ee852f00a1 0x2425acc54908d5))) (q (q (w 0x2c4a5cac1dd1762 0x281c52f459b8b36 0x2b12589c28914bf 0x2a32171c2e30d8e) (w 0x28741714b998b5e 0x32cc09281290122 0x2e9648b8d170ea6 0x10b43924baf9872)) (q (w 0x23c12c86a5175e 0x2cf2392c753174a 0x4a40a2802f1d4e 0x2e940ed87550e4a) (w 0x25b407690728e4b 0x2ac454d8a8d1362 0xb8a5d2c9d114ca 0xb8e3928c6f085a)))) (q (q (q (w 0x283c5618f7511cd 0x185c48b472593a2 0x1614171805b050a 0xb8e12c85851626) (w 0x9ee52f827b12fd 0x3c0a2c2c3231385 0x2ad44da8617877e 0x19fc56089d51426)) (q (w 0x1d4c17185850062 0xc741a1833b065e 0x514070897f04fa 0x282c0e5827b024a) (w 0x250e01889428b0b 0x282c21587970b09 0x2b0c3b88cac8857 0x16165aa8a0f1536))) (q (q (w 0x2a324bfc5f91a55 0xddc22d49c39baa 0x9ec2158289140e 0x246c28e81468857) (w 0x39fc5054a5f91f2 0x12442168c38975f 0x2ece562842b8856 0x281a5d7cbaf08b5)) (q (w 0x25544b84a078fb2 0x340c38ac70bda 0x2a445348ab50a42 0x2bd47138b63203e) (w 0x15d421582e31766 0x2ecc2158ac09767 0xdf461c80909767 0x11347444bbd824a))))) (q (q (q (q (w 0x281c0028b131416 0x1412a8bbc800b 0x1842dc814a800b 0x2ecc2dd8ac49627) (w 0x281c21580050296 0x42445e4bb384f6 0x2bf45324bbd81f2 0x10ac36d4afd968e)) (q (w 0x14503827b0296 0x162158bb3153e 0xb8c54f8e2f20f9 0xa0c3b1427b81c2) (w 0xd1c08a442b9a52 0x2a4236dc3851bf2 0x28dc36d824104f6 0x2e4447c842b0fe6))) (q (q (w 0x23e40a28005005e 0x345c1c3427b9722 0x10ae002827700b6 0x9ee21585b504f5) (w 0x3ccc503cc751589 0x10ac0a2802f04f6 0x52c0028b9111f2 0x9ee5c888f90856)) (q (w 0x1d94467821f0da5 0x9ec09084b305c6 0xdf41478005005e 0x9ec0928a0b175e) (w 0x39ec5464a37829a 0x2f1679982c09767 0x16c1428d170ece 0x2ac25ecc005004a)))) (q (q (q (w 0x2f44118856f1766 0x2a6c1608c491e66 0x48400281f905c6 0x345c13d81331bea) (w 0x1d945ec8a3703b6 0x282c6948a9e8583 0xb04671827b024a 0x19343558d40946f)) (q (w 0x128c66f8f071767 0x7e451b8ab51522 0x16d42c88117000a 0xb8c5058d291f9e) (w 0x9ec09282c119c6 0x28dc1189020946f 0x282c09080051a52 0x9ec1608ce3024a))) (q (q (w 0x3b8412082c2946f 0x26c455e86d30dee 0x12cc0fc82e30452 0x2ac454d81251416) (w 0x9ec09080050fde 0x1b4c5ea4bd9946e 0x28dc3f78bd9119e 0x49450582c1027a)) (q (w 0x14171827b0242 0xbc096427b8966 0x23e40a581450b52 0x4a45c8842b0fe6) (w 0xb8c25984af04f6 0xccc6df412d800a 0xd1c0908a0684f7 0x7ac8408ac48583))))))) (q (q (q (q (q (w 0x2eba503c343000a 0x18451bc1df0b72 0x2f6647c8144975f 0x3c8c55e4bdd9722) (w 0x2ebc5f8887d15c2 0x339c54d82e3151a 0x40944e8812d14ca 0x25b43f78ab104d6)) (q (w 0x233c11489b10842 0x2ebe00282c1140e 0xbc2d9843314bd 0x1450388cf175e) (w 0x281e160812d14ca 0x37d42148e491789 0x16cc2828a5f1236 0x2af252fc12d14ca))) (q (q (w 0x270c10d89b10c2e 0xb8c2a98a5f01c2 0x274419987ef1562 0x9ac00282c1204a) (w 0x2fc42168a3694bf 0x9ec40f887f158a 0x283c52f8a8d01da 0x1840fc896d140e)) (q (w 0x4b45328ce71536 0x14160902513a2 0x10b456242c184d6 0x4945058805140f) (w 0x4b4532806117ba 0x31241504a378582 0xb0650382c1146e 0x2d2c2de84b11e95)))) (q (q (q (w 0x18467386d11746 0x2b3a503c00505c6 0x281c096800508fe 0x252c206447f8582) (w 0x2bbc216880508aa 0x1aa479188ad14d2 0x27044d182e30c9a 0xb04503812d08fe)) (q (w 0x25745f885ba900b 0x22d44aa876510fe 0x282c5318f23100a 0x8a45ee89a3024a) (w 0x11fc4e08005005e 0x281c0968fcb14ba 0x2fc2171c2e30582 0x2c74534447f90ee))) (q (q (w 0xb04503812d068e 0x37bc2168fd4900b 0xb8c402888f1892 0xb04503812d04d6) (w 0xb8c7138a6085c7 0xb8e1608a07025a 0x4a42d48b911b69 0x1d9a171c2c105c6)) (q (w 0x14142842b027a 0xb8c57a8a5a800b 0x4b41608a07000a 0x77c2d7814c800b) (w 0x11cc3818bca825b 0xb065888a90850b 0x3b4171c3330c2d 0x28144b28a95134e))))) (q (q (q (q (w 0x15476e442b9392 0x201660d80908c2f 0x351a4a5c3450921 0x41c51d4317862e) (w 0x28166388d2092ab 0x95406f4a078da6 0x37e1a38c410a9a 0x15402d894b1179)) (q (w 0x22f45de8fec9297 0x297e7138a9a946f 0x2b3e6b680bd00b1 0x3f325c8cce90f2d) (w 0x1d8c54d4ba38fce 0x2e8e5d18a9e975f 0x419a5e2c20d1071 0x22f45428c9f177a))) (q (q (w 0x2f147f989c897bb 0x9e45d1896517ba 0x1451088bd14e2 0x2a6c54c8a5d152a) (w 0x2a145e2896497bb 0x41c5de87e71392 0x2f741148073006a 0x2a540028a211b1e)) (q (w 0x2a6428a8ca114ba 0x1f9e02d808d1536 0x20e46a98af51509 0x1bdc76486a71442) (w 0x2ef654c8a95134e 0x27245428c9f1d61 0x20e25e2cf2718ca 0x2f1445888d91496)))) (q (q (q (w 0x28843f389a70dee 0x1b1c52f8a95000a 0x2a6428a8ca114ba 0x3c8a3f3cbaf1536) (w 0x28da5e2ca4b1702 0x25941068a85193e 0xc5c04885c7024a 0x22f45e289a70452)) (q (w 0xd1441c89c91296 0x1f9c248833b068e 0x1b1c6508a5d1532 0x2a7c0028a211536) (w 0x2ebc28a8a5f152a 0x41c03980528fcf 0x2d8c57a8496946f 0x297c3f38bdd9536))) (q (q (w 0x1dc4861866897df 0x1aa4326879f0de6 0xb4413e8bae97e7 0xb45f784ff188e) (w 0x3ff475d427d8fce 0x19a44568bef95de 0x272454e80a50de6 0x9f454b83e707de)) (q (w 0x193412087e708de 0x2a7c54c82590d52 0x9f652f8a95134e 0x349454383a71d11) (w 0x2f44233827d0512 0x269c3f38a9f1296 0x4fb 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2251609940123707495251472887627780),(2,12953510057),(5,14631403653),(6,4612194980717128228937),(7,37782916756040582982565917),(9,14631403667),(10,14631403683),(11,89070240825456),(17,1144020416613294133),(20,14228562004),(27,1188989885118226436),(28,1252030385236402194),(29,163424407381515613989675089924),(30,13208400238713586335751),(31,815240602794885174),(32,972883634062262408),(33,17114259600),(34,1121513415942258836),(38,1188972292932182020),(39,11953868503918762827780),(40,118761215754336),(41,59243748495756043683463301),(44,8449545644995675234437),(49,900812294115631236),(51,742796666782169733297973993489),(55,212522434562944746281378621978594027842483066687766532),(56,2535568626940742411780187117355028),(61,8117490718327281238149),(62,7221379649562506696173298448048133),(65,462800802524104501441175937416931626360838),(66,125906229469331),(67,972888033383817312),(68,1823983139865886726),(69,972895729294401696),(72,11678236816),(73,1031449123533430916),(75,7121298999747731169449),(76,106115691405456),(80,111225898279994892218408969),(81,69218936178212807294337126),(82,974901),(83,9150476873897981190217),(84,118210789040224),(97,103367511405016790553763859),(99,309054435489316318992996336413041296484672730868793348),(101,130869245464505973024653331),(103,120960977117331),(106,117659959255191),(108,124256760553619),(110,117661972979867),(111,968374536541282451),(120,14314907603773807542276),(121,207993875130472236912331505668),(126,8117540287063797285021),(134,9371977419874610094237),(135,1031443076219551877),(137,1117009817724272789),(142,1022569000003632902621381337123),(149,1139536064278995076),(150,959372833435222112),(151,968378385771675807),(152,963870386419851410),(161,136903493386421),(174,1031424931324412006),(189,124259243827347),(194,911161652015353446086694477872),(195,2292167331389503088786219503059017),(196,1148524020469334160),(202,279804977834492407918379835437),(204,1121521664963969127),(205,106390194929469984315006999),(210,130869688240410236721250326),(211,99139628415845147576156228),(213,102816619438239),(215,8043627195683594150051),(222,96718788228421267281387537),(223,871548477452536442068228349969),(228,869294787264938012),(230,139103053258885),(231,9408708775685657993312),(234,10805813344),(235,1044961019443880069),(236,106113677893728),(238,10805715040),(239,12953329760),(240,106113677795424),(241,7084274890716363227233),(244,124825206662251983023669283),(246,1148524020469555381),(250,131403519107230),(254,13134568226422339739683),(262,279804977834492407918379835421),(267,1338767792904755849467804898082820),(283,8707894651364685750405),(289,8458014897930269614547881758629894),(290,16711630906),(292,257522661737771761182796259363),(294,8449563648397122256998),(295,10847144907794660253730),(297,92919941062758),(299,96218610196582),(300,100616656707686),(302,96218475946086),(303,100616522457190),(304,100617059360870),(305,100067035119783),(306,7010609527556194762855),(307,102815948365981),(308,574463724540408509378176524391),(313,70126147101307335890870436),(317,11363460090922572947476),(318,64684283618911045808734252),(319,972895729294401668),(322,2109620692289638938751737705054253),(330,17047134377),(335,139104060350560),(336,136350314766485),(337,9150314730021301919880),(350,12953542829),(351,2596428234849748118979676633309231),(352,116561186054228),(353,32644797613785567904186404),(359,8707705475438841536675),(361,15168323635),(363,1193512181409873986),(364,139649251549239),(368,136902084042816),(369,34155954888288459867660308),(370,8707894637618642919526),(372,972878136772575380),(373,631418335928551965510073680029),(374,1139516820744904867),(375,76775977055511938063573057),(376,16040419431),(382,14610114067294798987270),(387,124825391170226766032961571),(389,8117540280463371935840),(394,158471136067117589551607054342),(395,6752296556031584272520),(402,105564995944616),(405,1031440875518337108),(406,765085634516765142389776416804),(425,2596457946921811353642762271891493),(431,140200551866512),(447,1144051209113960628),(452,9408663734191960432790),(465,1117009262330716247),(467,140200551833744),(468,12819243169),(471,9408816864826030923888),(521,41208035490871513004906462011952726036),(527,1967628966458137380985054450286598),(529,1135012122008674428),(530,815244452360388652),(533,37887338776093386457655931532376457301),(537,102816619552937),(544,106115624304736),(545,7010586999660775391376),(546,118211594469472),(548,8560320675132556468360),(551,6937037224306573557527183245353030),(552,140200685871206),(556,851266649558220852),(559,99139296414992465398530115),(560,8707894651365021622436),(563,108312768168068),(564,109412279795844),(565,116009349562500),(566,124805442584708),(575,15200554013734985965597),(576,11953940561512800755716),(577,7969961830873889579110),(584,1148518522240180368),(585,5111783783479127018750840531091589),(587,1026937276964864197),(588,954875284611965060),(589,1026932878649892996),(590,1026937276696404100),(591,1026937276964839556),(594,32702359268957250212457692545293912996525304233988),(595,179227241021511),(596,8560226109437932511365),(597,118210990497894),(598,14362935495),(599,13423403111),(600,14362927207),(602,58492968715569064226871214046093844549),(603,103065538362170447883739204),(608,1049456924771401831),(619,124259512238235),(620,1825605051164074658084741137432582),(621,65289410742128094764662880),(624,16712007776),(625,112710814679172),(627,120407396073604),(628,100067035111527),(630,12544182333624451440660),(631,7221280614359363798183568682098724),(633,128452353245149422426816524),(637,114912388055181),(640,116561655931021),(642,959377232891216020),(643,16711983206),(644,136353602519124),(645,97318323159199),(646,1139516820879220900),(647,9150440845106398396518),(648,3166831053069703132748883200831401373210902534),(649,114912656949392),(650,128107467563177),(651,21270183513564995175554004592078651412),(654,100616992120976),(657,871548476862218111511356252177),(660,12396644407632368042000),(661,12396716465226405969936),(662,114912723607648),(663,114912455172192),(664,114912656949345),(665,139100369035427),(666,114912656490593),(673,14757800630218742456338),(680,981902380739747986),(683,11693407061299534870681953027767661169450737238037),(691,5030423848317569439247470416109621),(693,990911779286196428),(699,9335169494613424930844),(700,56826565858344053000806811550511120400),(701,136351657132097),(705,7969952816526467154089),(706,41875712442137217608368340821401370644),(709,118761685827731),(710,9335119975916029411356),(711,8560149530649933652113),(717,118211795796064),(719,119311441666144),(720,31133492715769044853112836),(721,14564384864),(722,1783450743219552262),(725,119311307448416),(726,16711852128),(727,14564368480),(731,139104060285024),(732,14564270176),(733,16711884896),(735,9150562459341049888865),(739,6752292050232128176261),(744,124826092304153396034289690),(747,1765436344710070278),(752,871548476862213607912668135453),(755,14020102025497146785821),(763,102762421305909871135793181),(765,307041169819187842248815951900),(766,121510733455456),(767,139103053766752),(768,121510732996704),(772,121510330736736),(773,139103053717600),(774,121510330343520),(775,139103053652064),(776,121509793472608),(777,139103053258848),(778,89070979162164),(779,1044931882184417413),(780,9335034389382376636596),(781,871548477452536439869004161056),(782,9298154428528259072097),(783,8154442781860312612961),(784,1116992224732946578),(788,1927051767548320303795608844550148),(789,1648378493627318318),(790,120960574890117),(793,6936876267617840779204269000892438),(797,2596388618048038948790389746933780),(798,136352328122421),(800,120960775757920),(801,120960775880800),(802,120960239009888),(803,139648782442614),(804,990910679237263456),(811,106115154419869),(812,15369789542),(814,15235047526),(815,9335174022961124778153),(819,1062977070777532518),(834,136904499855463),(835,125906229502109),(837,125358956970084),(840,2150123604822501335320604474130436),(841,128108339716198),(842,1603406818917769252),(843,131407277252710),(844,128106528039079),(845,131406874599526),(846,972895729294393492),(847,1071984269831225446),(848,1071984269830963302),(849,1044959371652808806),(850,8781668110260619231334),(863,136904835899494),(864,128108474212454),(865,128108473950310),(866,136904835670118),(867,136904835407974),(868,128106594902118),(873,1117020815994978407),(874,1117020815994716263),(875,869297544702042272),(876,1117020814115668071),(877,64079820695589634073337988),(880,1139511323186798761),(881,126941380505638513257439277),(885,32644797613785568709779494),(894,16980222140),(898,312047864918744831830439337668766495056531124975091716),(901,1117023015085490220),(902,118757994004561),(903,138554371768539),(904,130307430506668),(908,153826074712310752356334116195437035700228),(910,1139510223138218132),(911,140203772993638),(912,316946806270209086154976133165),(913,1062975420436652134),(914,623996741613200831664873570324),(915,484597983728557160397603940590513384341585),(918,1338767792904866543444695304945668),(923,21270041536699583039492975144288698416),(925,1805968741356404742),(927,1841997538375368710),(928,89070979162196),(934,70125667436400930001584260),(935,139654688710758),(943,140200014946463),(944,9334899277544122957852),(949,14020102025498287628341),(959,1837526928123854914),(960,21270183535850636224070942279229472816),(967,106114751766686),(972,7969894260384589938847),(978,14351864145614343290884),(979,1751958535203815490),(980,13134644787066249257001),(981,1825580282690812405835944039596036),(982,14647012050793696116740),(983,855787295844245674),(984,1806001730732261442),(985,1769972933713297474),(986,15089733908562725355524),(987,27404360062709431466254141568975897514718521327620),(988,111528129518700475678326816),(989,1031448572972048517),(990,8560320698774203957381),(991,11678261405),(992,3547421),(993,8080435104440829116518),(994,3252489),(995,3350793),(997,7969961809431265280148),(998,3350797),(999,8560320698774472695972),(1000,7971868421699069449160649796501540),(1001,9187550532977188085862),(1002,37726371519691933227391262780672832271979590500356),(1003,103669890460897385476931610),(1004,106114751733921),(1005,129661795582611912733114394),(1006,1135009365041324077),(1007,139100771754132),(1008,869295345343144038),(1010,2150187987981889525463080228667396),(1011,963878084679114838),(1012,3350811),(1013,1139536611417333862),(1014,3416349),(1015,1117018613012013202),(1016,1134996177076527228),(1017,100616656674966),(1018,6752323574880300851303),(1020,15532708014095745040434),(1021,170161456236170985723697901083265981628436),(1022,3252517),(1023,58337681405923517195878537),(1024,262470491963644309505084358662),(1025,3252519),(1026,140200014889104),(1028,8560081979404503515294),(1029,130871274849560556856459300),(1030,3219755),(1031,3416365),(1032,2535558722512516134796365530431500),(1033,136352328237109),(1034,3547437),(1035,851279839670779932),(1037,119859250946199),(1040,3547445),(1041,3383607),(1042,2941239),(1043,3252537),(1045,3383611),(1047,837768491099987997),(1048,3547451),(1049,118761014427744),(1051,3350847),(1052,2039904),(1058,3547457),(1059,3187015),(1061,3252549),(1063,3187055),(1065,3763460089245669244944),(1066,7969952816526869831849),(1070,3449161),(1071,3481929),(1072,3514697),(1073,2292174757820739162940198795452420),(1074,14610105065593773359110),(1075,980563363789814047048443854893),(1076,6916581478613796245965975121559581),(1077,3481959),(1078,174245343525658697456788760473825303666694),(1079,3481969),(1080,3006801),(1082,3514711),(1084,2892117),(1085,3449173),(1087,3514709),(1089,3383639),(1091,32039744327097051387052036),(1093,3285359),(1095,900808995714924616),(1096,1139516820879155360),(1097,756693807639068712),(1098,188180789725234124029280960516),(1099,1121506819946389668),(1100,139648849559684),(1105,3514721),(1106,1026909785281298532),(1107,174243349257724507631687205824524741615648),(1108,729668911339962396),(1109,15237560108916392214578),(1111,1032480683002407281767987249188),(1112,3449189),(1113,3121509),(1116,15053020599040051159106),(1118,963859390498111574),(1122,810737003167514676),(1123,864780198695960640),(1126,819744202422255670),(1127,136350314676356),(1128,68916741670855888258637984),(1133,1134996176338190460),(1134,262473817026188621641226010630),(1137,2596457951153826530584904748990514),(1138,954852191243370580),(1139,38690238400107759884599316),(1140,954855485616873525),(1141,16711868512),(1142,14020102025498287628333),(1143,990909029164671124),(1144,64382015229984645561073800),(1145,97867407704196),(1146,1026913082406707240),(1148,12953436321),(1149,8449581680388623073428),(1154,124826092412248034099478578),(1156,62870636635070970534658181),(1158,1148554808404901928),(1159,106115422920880),(1161,1031442525658071142),(1163,869295345343004774),(1164,2292162376909115265666066590277702),(1165,972883633726718097),(1167,140200283398310),(1168,136352328237236),(1170,8449401512213265809510),(1171,279804977834492407918379769892),(1172,1148524019999285371),(1174,1067465273215590563),(1175,30529029805961730265759748),(1176,1031441426146426982),(1177,124826203092707527279206455),(1178,1148524019999678624),(1180,115460667629670),(1181,1031424931324297318),(1183,1062975419631042662),(1185,108314177724565),(1187,1139536613565079654),(1189,77076917031147807915974742),(1194,100617462030469),(1197,1067470223769706644),(1199,16040583271),(1200,119860458913820),(1203,8560257634633377931366),(1212,76471421103678956757155880),(1215,1032480683002317199327327658004),(1217,262470491963644302907209203716),(1218,119860459012136),(1221,1044961022464073892),(1223,844313795997921729416268087325),(1230,119989614136321549866778630),(1232,77076917161775289605742762),(1236,905316444572647520),(1238,905324141758152806),(1243,1148520720927793299),(1247,316946805938140662435689111593),(1249,136350314700884),(1250,981896881033773121),(1253,837762447812599869),(1259,102266795630643),(1262,17114718311),(1264,100617462005907),(1265,33615965060129049654966030123193743789274272210948),(1268,936854836707729548),(1270,118210990071910),(1276,21269940112270350409158223820442959880),(1277,837758600931737658),(1278,2596457948433448315573356393431088),(1279,136903694557286),(1280,139103523274924),(1282,567032759611154368104209088675),(1283,337598825807890679659144075168155297931367),(1285,106114751733918),(1286,14020102025498220527661),(1287,1523770),(1291,37783433377453643022049312),(1293,74959784150756118626443400),(1294,9408857408767146664038),(1297,846776247090651180),(1299,2535603293493341052535310234648626),(1305,85838345315541998721253396),(1306,12544200349122673844244),(1307,7231938923545796681861),(1308,972894629648400534),(1309,824258248953725061),(1310,70126147164364328548991108),(1311,842268798367260816),(1312,99517145047188),(1314,761194658755936401),(1315,1052326109423912937165463093296),(1317,111225344823623436009480237),(1319,13134590743870720811049),(1321,911162558709718157057434427433),(1323,16644784332),(1324,163421989087109479419942584324),(1327,125908444061782),(1333,911158025053409143213663985712),(1334,138553096503420),(1335,518616914141030055448651036185988690477129),(1336,12282282131),(1337,8117540287061918122120),(1338,120957017260113),(1339,14631403632),(1340,76473007658789938580848787),(1341,71333486338787194642399372),(1342,124258908299445),(1343,4103511359879034376755541690397597659153285136),(1344,107598567364772951415496749),(1345,1148518522240180361),(1347,97318390276254),(1353,140200283398291),(1360,103366958029716727928602697),(1361,2292152471272627305893066048929821),(1362,2292152471272627305893065981820957),(1363,316950432973696283623354155034),(1364,1059715363866708164164033257508),(1365,869299193835266217),(1366,125355600715879),(1371,1067479020399337635),(1372,136351589875861),(1373,824258248886607975),(1380,136351521972279),(1381,108203030288100962167349295),(1382,1044928033289469991),(1383,8449514118147069845637),(1384,484580037182980158207806243416839551098886),(1385,3449141),(1386,1032474637598514425730978979908),(1387,17614319690372283231802289712321839108),(1388,106115020071059),(1389,864796144299327633),(1390,3416405),(1391,900812295524974729),(1392,3481957),(1393,140204444524737),(1394,9924645567924050903044),(1395,9150440845104250912870),(1396,940873120095289137576087494685),(1397,8560113501852780265574),(1398,1026915284316102803),(1399,3383655),(1400,17114292368),(1401,124259512311955),(1402,2040021),(1403,3416445),(1404,279804977834523939713377796104),(1405,37782916774040687840886804),(1406,14563328072),(1407,12752158772),(1408,21270183535849124734682970873263587364),(1409,106114550341728),(1410,118760745869408),(1411,954863182198349865),(1412,114852675792889670577692701),(1413,65289410742100056613847109),(1414,2793781),(1415,17114185831),(1416,17114341559),(1417,905316444572663904),(1418,1071982616738316390),(1419,104465887043734),(1420,871548476862227118711416299549),(1421,846776247359185044),(1422,1148524020133937299),(1423,117110606307475),(1424,3121521),(1425,17047437516),(1426,1135007721545760854),(1427,2596457951153457591200931113533520),(1428,37783433305411993647718429),(1429,16712007893),(1430,139654687424552),(1431,16711491686),(1432,2089023),(1433,125908175700131),(1434,138554371711148),(1435,8449626716386238996644),(1436,4103511359879034376757658085426249045511487494),(1437,871547570758171728897123156000),(1438,118211594469559),(1439,1067481220161093810),(1440,990906280720990304),(1441,136903493492838),(1442,7379557909382699409556),(1443,14564270166),(1444,139102986444981),(1445,16711983305),(1446,1032473428561996332260836057124),(1447,7859114700806403817619),(1448,8449581673792694313129),(1449,959382731254734996),(1450,14564270164),(1451,16712007881),(1452,117112149655684),(1453,959377231616041096),(1454,139103590383789),(1455,7121258459103539544200),(1456,12617949331),(1457,16711753897),(1458,114852565098906732856778781),(1459,114852675792881974466060317),(1460,12544240881519320178708),(1461,1062977070777794662),(1462,139103590424749),(1463,2596457949944125916191783693893692),(1464,574473094970082794893887996036),(1465,990912329042010260),(1466,17114341563),(1467,125906699329699),(1468,1135009364772757533),(1469,103366241099939),(1470,574473093641755076055350182020),(1471,3416421),(1472,3023205),(1473,13614183572338788302884),(1474,59485062437015105915108400262820184068),(1475,8375637058864567959654),(1476,2596457951153457424542452978843660),(1477,824256599149428880),(1478,8560068465856641007774),(1479,855784545857069206),(1480,77075773301490041740255368),(1481,2924885),(1482,11678261344),(1483,2109620692288900978903601092263956),(1484,136354005254228),(1485,106115490078896),(1486,140203706032311),(1487,8449626716386238996626),(1488,8560320698775009566884),(1489,64684283618911046547431510),(1490,41210692788624441902965383830285721636),(1491,104465886789779),(1492,114852675792875926682304571),(1493,1031427131153162388),(1494,972894630654935187),(1495,15571009622),(1496,10805829728),(1497,13134545706773861965860),(1498,136903761911911),(1499,16980222149),(1500,1148518522240098454),(1501,16979435613),(1502,5050896940284240712054071435534365),(1503,837768498280669245),(1504,846776247359135892),(1505,7221379655909810011544118534676500),(1506,279805582445030211018172047405),(1507,9297969753445880012840),(1508,869299194305044649),(1509,2190757759251544668352068463411268),(1510,12580949703387970306068),(1511,1135006073687121981),(1512,108312969625746),(1513,136351657033781),(1514,1044931881915932808),(1515,1031440325292630162),(1516,869290395661664392),(1517,869287646882594961),(1518,8412679180095220686934),(1519,139102986444957),(1520,100617260548159),(1521,114852675792878126175363117),(1522,140200283398294),(1523,136353804116071),(1524,102816619421846),(1525,954868679756390441),(1526,1062186709440343118986416234528),(1527,8377266572252209535832190297612326),(1528,12544222867120810532893),(1529,309519165776233362133256470587),(1530,115461003173990),(1531,94905178138069340432818202),(1533,1062977070777671843),(1535,855787295844180131),(1536,7121222428107295973512),(1537,21270183535850635891957489159732084809),(1538,115154906977544363202445344),(1539,316950432383413983513506349088),(1540,1076487866035806344),(1542,1117018613817319570),(1544,103367511432038939215175702),(1545,2292167329273735326001680028868676),(1547,111225344855152483302383633),(1548,911162558709718157058575302673),(1549,17114259615),(1550,968384433957970022),(1551,107599010140683813456879657),(1552,60453338452217016148549780),(1553,783719254432333957),(1555,472949921383446610264605212812),(1558,8560320698775009304709),(1559,8449369985366539518054),(1560,1139531116543770772),(1562,9150557956289232019558),(1563,106115422920868),(1565,1032480683002389265717458739241),(1566,1031433177661751398),(1567,8449401512213265662054),(1568,118209782366374),(1569,810742501396193341),(1570,1032479775680835256241600561188),(1571,12483649703),(1572,104465886945443),(1574,234990100538392385368650638242613601571246093445054476),(1575,1062975417483559014),(1576,118210252169394),(1577,1121524407165812776),(1578,2040023),(1579,871548476862227118161660485661),(1582,102762421346442267177754644),(1583,102762421346442267177951261),(1584,107598567396306945705582628),(1585,972895731106496695),(1586,13134568225872584286281),(1587,118209782268051),(1588,871543943390394556651951104032),(1589,8449455562006669402260),(1590,9335083931726721204393),(1591,855784546461098086),(1593,103065648781398071455383584),(1594,1148524020133937302),(1595,2040009),(1596,105565331554472),(1597,136903694819430),(1598,117110606307506),(1599,114852675792889672457035836),(1600,1031430429688086701),(1601,13208332683068834390054),(1602,110512596828297),(1603,9187509997279993208996),(1604,2596457948433374528592112544874544),(1605,2596457951153642108186760862728240),(1606,15532644956004581916740),(1607,2596457951152867254853227287904276),(1611,102763306790159455309414420),(1614,103366241132707),(1615,119311373615188),(1616,1121506821423005865),(1617,267426484283635823224025587732),(1618,309517654655852345188011106340),(1620,7969952814327443783828),(1621,14020102025497213886517),(1622,316950433490362758519331454996),(1623,139650056855593),(1624,2596457951153310035264937157566505),(1625,855784545856962662),(1626,1144052856702607413),(1627,14020102025497549430813),(1628,21270183535847008782439235896853504036),(1629,119307481284636),(1630,111230583752983565050585129),(1631,1144013265761181725),(1632,2596457951153642117196160751337520),(1633,107598567364772951415431209),(1634,136903493230694),(1635,9297974253752610160668),(1636,824258246000255037),(1637,1044945626281091238),(1638,8117414164280441471121),(1639,103367511445551387431854150),(1640,1044945626281091236),(1641,309515538777341526818572050452),(1642,68311208692245968312369315),(1643,106115020128413),(1644,10323093127523796929177697681911203218200195022852),(1646,125352715067437),(1647,103367511405016791560798230),(1648,7674638261117061832844),(1650,968384433085481096),(1653,1139516821147558048),(1654,1026915284315185189),(1656,12544736280227109961748),(1657,869298092914172041),(1658,7822230225905956069522),(1659,824258248349737096),(1661,777463220856599546766528233517),(1662,14497276051),(1664,9298154428528259072029),(1665,99517749035141),(1666,8154447273364238590130),(1667,1026915276597567525),(1668,846776246620823664),(1669,17113669695),(1670,92366493376565),(1671,139101174456496),(1672,140203706032315),(1673,7121298999747059966103),(1676,118761685827767),(1677,104465886896230),(1678,7971828801270361396126752725704710),(1679,255046176864330879080394727460),(1680,8449410519962276364451),(1682,779215655408902277),(1685,1032480683002335215376782557204),(1687,1117018610058403901),(1688,136343804321833),(1690,9334903780594262900764),(1691,12544200349672429494291),(1692,8376927351593282970459234346778646),(1693,911162558709727164258098618413),(1694,17946687568741321143617294892205154372),(1698,12953510000),(1701,103366375415972),(1702,1121524407165583400),(1703,6752287546632500854917),(1704,810733699196231739),(1705,2292179711696774761222180664901661),(1706,408558903202638678561548705852),(1708,267426182052135883570458206230),(1709,13134568225872583958569),(1710,42040648717225507789936774956034990121),(1711,139103590645933),(1715,8449568167940607778918),(1716,13134590746069945851940),(1717,16644579382),(1718,1031434827398979717),(1719,761200156850913382),(1721,103366241132677),(1722,2596457951153642117196160751501372),(1723,562205623273948927328412147479558953918485),(1724,1860053724232704050),(1725,871548476862218111511624720416),(1726,1139514621720625180),(1727,1148518522239975526),(1728,103366375415956),(1729,1139514621720789020),(1730,871548476862227120360885231648),(1732,815232904803655741),(1734,864785694038827049),(1735,6752287546632903573640),(1738,1148524020133961894),(1739,8449590678241492107427),(1741,124259512541362),(1743,100616253915238),(1744,37726371519691933470824745679074433960165406457860),(1749,851279842891890716),(1751,1135012671696379957),(1752,76473118411316372855619747),(1755,13134568228071808999492),(1756,14020102025496744124445),(1758,13134563722822712401961),(1760,7464550724837109141155108247576621),(1761,9371770241095530889365),(1762,14056833363716612964420),(1763,124259512262803),(1766,70126036357782601903415398),(1767,869298093786661009),(1768,124826092412250233525387314),(1769,136351590015108),(1770,136353737359509),(1771,100617461989524),(1772,103366643851412),(1773,1031427680908771372),(1775,2596457951153642090159166871412777),(1776,38690238323562511285649468),(1778,2596457951153642076651117640908836),(1780,2495003807733439070947687925432388),(1781,107599010100150317097525289),(1782,2596457951153310035264936822022185),(1788,100617462005910),(1789,5030572432558413719957630092378212),(1790,963870387829194903),(1791,76472970796833586428920008),(1793,118757927321736),(1794,11544125607),(1795,2190750330402161762012256058769428),(1796,1031432078150107238),(1799,14056968488198980911154),(1800,1135009372893569078),(1802,959382182841319572),(1803,626466878999102131233380147348),(1804,1031427680908943508),(1805,990910679572963476),(1807,1031433178601300070),(1808,990912328639078547),(1809,76169263435751601617387644),(1811,16711983273),(1812,272378244514514779922241994774),(1814,21270183513566204138249100117458419741),(1815,31133566489239492302782484),(1816,140202162479287),(1817,2190757759251544686370865824809028),(1818,20771662145633013145300801646731165741),(1819,968391030155395220),(1820,292182262422707962826025648148),(1821,13134590746619634556964),(1822,869298093518225553),(1823,100617461989397),(1824,7933005275837200842785),(1825,1049464070926041191),(1826,911162558709727164258098479149),(1827,911162558709727160407928733737),(1828,117112082866309),(1829,103366241173661),(1830,125906363785349),(1832,103367511432038939215175750),(1834,65289890285396626838315144),(1836,1071984266005733478),(1837,15827869416879370706970),(1838,2150175607069896720337866078683142),(1839,103065280062715770543317030),(1841,972894630655205540),(1842,1139547057447927836),(1843,30409761886187153411894014828654379100),(1844,6937391257021560604250989111468104),(1845,812122821726039217393512292360),(1846,100063074852905),(1848,2596457951153642076648368861839408),(1849,1044943426788049029),(1850,1044928033423794309),(1851,65289410742128095838478472),(1852,14020102025498287956060),(1853,65285794743380556426846244),(1854,2596457948433226900589728927948841),(1855,972878135564689544),(1856,4706083593994918255770734557307016),(1857,140203706032303),(1858,74961850393266205440122982),(1859,959377233830633608),(1861,7221379652282700511306904238661652),(1863,1032480683002407275170045272084),(1864,7010605019008093888666),(1865,981896881436541108),(1866,777463219196379063835288641562),(1867,8338788606713825362083),(1868,1139547061073256666),(1870,1139538264443166822),(1871,972878136973877384),(1872,125908175700070),(1873,138547122937921),(1874,8560181067393338253414),(1876,2596457942085776020265824321568788),(1877,136352058736680),(1879,1026937276964839561),(1880,972894629782790313),(1881,972895727750733960),(1882,118757994446981),(1885,108203214796077944535818278),(1886,139650862063657),(1887,99517413490845),(1888,13134644792563942072356),(1889,309521885859327508242703425577),(1891,21270183461566677158022136442858536980),(1893,68916741670855888258506900),(1894,12550840477),(1895,111229993524735999197446192),(1898,815241700896677949),(1899,139102986444987),(1901,13614273655877617418332),(1903,1044930232648343685),(1905,316950433490434824910536146980),(1907,99517748903973),(1908,1148518522240229545),(1909,824258248483946628),(1911,64382863798220936614838405),(1912,1031423831544315944),(1914,136351656091689),(1915,17114800297),(1916,1042379669217645936607092088885),(1917,56825417187140972093513861),(1919,20771662155537440301522509057554415676),(1922,16711753830),(1924,103366375415965),(1926,139103523274797),(1927,20771662145633012960815346511126167597),(1928,954875284611965077),(1929,100617260679327),(1930,9297974259800998035580),(1931,1139536063003795501),(1932,8560320674582800539781),(1933,1135037411917013169),(1934,1026920782679572580),(1935,2596457948433226900589728458186793),(1936,8560320680630114459781),(1937,13134590743870720876589),(1938,968382783818195111),(1941,106115422937254),(1942,102762421305909871135760404),(1943,8412616112100734443564),(1945,136351724232836),(1946,65289890285401574774816913),(1947,14020088508101597437981),(1949,114852565058374337016070204),(1950,900812295256481924),(1952,99517749076101),(1953,13171524772660922433586),(1955,9150440847305757597740),(1957,574473094970082794893888233608),(1959,2596457951152682773895092763861012),(1960,136352328237097),(1961,2596457951153199170125421045161996),(1962,93091900251240875354857492),(1963,102763306790159455309299732),(1964,8449599694786998206597),(1965,136352328237224),(1966,20439172609950901952950022581132566532),(1967,16711884999),(1968,107599010140684363212816420),(1969,125357748199465),(1970,14020102025498623172653),(1971,100617462063261),(1972,114852675792869329075666989),(1973,136351522816065),(1974,136352328220840),(1976,125906632220845),(1978,138555109965933),(1979,107599010140682712871411717),(1982,12544763301824874299460),(1983,118210252202167),(1984,812122821726079750340384202820),(1985,139104060137653),(1986,139100503318685),(1987,139102986395829),(1989,12618036868861838139465),(1990,139103053717532),(1991,8449599696438547783828),(1993,1139514620110077996),(1995,13134617770966043172905),(1996,107598567396306946577735716),(1999,1044950023857815697),(2001,139104865722581),(2002,9297974255401676275756),(2003,871543943390394555002683662368),(2004,1026932878649893001),(2006,139654956810397),(2007,864793393506000949),(2008,1044961021390069893),(2009,74962108724270820861845650),(2010,50476453453101349036695572),(2012,136903627448467),(2013,465521675725584822268471689356),(2016,18777313062001057206856292859377983520),(2017,117655731044455),(2018,136352059793577),(2019,1026938374999433316),(2020,963880283634851912),(2022,9408663729242949976211),(2024,1116992224397262980),(2025,864794494696235072),(2027,11400502217102437416980),(2028,139104865657020),(2031,9408663733092046110883),(2032,139104865722525),(2033,139104865722396),(2034,107603548017206848156672036),(2035,139654957015228),(2037,125908712857797),(2039,846776797651869750),(2041,12148048019),(2042,139102919295133),(2043,136354274648188),(2047,61964864607565883355791493),(2049,837755296960454709),(2050,136348099911745),(2051,124258908037267),(2052,815242252061605928),(2053,139650124759189),(2054,102763085447249917576388681),(2055,136904835653801),(2056,7969853720291227910277),(2058,139654687670344),(2059,17047691348),(2060,972888030967922833),(2062,972894628238991493),(2063,963886881912397913),(2065,703179261901438377002587602964),(2066,1116992224464355368),(2067,9298154421375527026716),(2068,14631403698),(2069,1031423831544316016),(2070,1116993325048889372),(2072,1116996073829056674),(2073,1139547057314742445),(2076,1116992225001382034),(2078,136351657033793),(2079,995397782834741403),(2080,841825826218405933858657837069),(2081,316950433490389787812334772265),(2082,1026923526088982556),(2083,1603340847951945795),(2084,824258249222332564),(2085,1139547057112383532),(2090,6936791004621004177448),(2092,136904499339305),(2094,824256599417970838),(2095,126941380519152061321445424),(2097,68916741670855886177992841),(2101,124258908332195),(2102,38690238323562511285583892),(2103,6973684503756694421532),(2104,92363339210797),(2105,279804977465557526442846486548),(2106,9150409312211687325828),(2107,118210252169397),(2111,559605119375428575655932231843),(2112,1148520721599053990),(2115,777463219196383572383053946915),(2116,279804977834492407918379696157),(2118,408554368845258802778224468013),(2119,76471310414193570410201116),(2120,107599010095646715792498733),(2122,12483272827),(2124,104465887043750),(2126,104465886912675),(2127,959382731590189211),(2129,17114800357),(2130,75264044945690458374439044),(2131,911162559152462532824600518697),(2132,1463730908905127982),(2133,14497087552),(2135,2089063),(2137,114852675792884723244965917),(2138,94905178115550792137392154),(2143,2596457948433116197610038185394196),(2146,279804977465557526443383431188)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2478455 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1de27f807714f5 0x1c24d8e87093d 0x127e13c8bae87df 0x16c18f83ef00ee) (w 0xd1c5498a710922 0x297c54f89a704fa 0x3e45a7427d8fce 0x2a647f9842a94f7)) (q (w 0x5c424f8a7b150a 0x2ee402d83ef09ca 0x4845498ba30922 0x1f9c52f8a9f068e) (w 0x10ae12c827d0566 0x2f4452f8fff17b9 0x10ac233802d0062 0x16ec0a6449f8fce))) (q (q (w 0x27244b28bc50f7e 0x28843698dd7177a 0x2a6452e82b3152a 0x297c002849f175e) (w 0x252c12c825504fa 0x119c0188bd1153e 0x2a6a215c7e70856 0x252c5e8828d0da2)) (q (w 0x1f9c54f842b14e2 0x27245e28838893f 0x127c52e86d31bae 0x297c54a80051442) (w 0x119c018828d04fa 0x252c3f38bd11532 0x9f654f842b14e2 0xa3413e86c71535)))) (q (q (q (w 0x10ac538894b17a2 0x127213ec7e7153e 0x1d9457a8763098e 0x1f9c13e80091536) (w 0x108c508427d94be 0x4a419d87610706 0x185452280908857 0x2efc621843317d2)) (q (w 0xf2c1e883d30856 0xed409487f30566 0x254430a8a448857 0x25c40948dc2893b) (w 0x12740528647028a 0x24402d8be50fe6 0x4a47bf84350866 0x10ce0948be5197e))) (q (q (w 0x400c06f8d4f13f5 0x1fcc21989b9177e 0x272c50844338252 0x10cc14a8be512f2) (w 0x10ae094826b0856 0x10ce4d98cc71635 0x9ac2198a23211d 0x37c6a788c48867)) (q (w 0xee42198d51177e 0xe541db83bb077a 0xed409487f30856 0x37c6a788c68857) (w 0xe541df8faf133e 0x10ac09487f3000a 0x27dc5f28a2e81bf 0x4a400289bb01be))))) (q (q (q (q (w 0xed42158fd30856 0x16a451540df800a 0x10ce101806e8857 0x1421580052155) (w 0x12bc792442b84fa 0x3a2c21944358b4e 0x1f0456e8b7f06b2 0x10d42c444339042)) (q (w 0x32cc1c38c510eaa 0x2e2a21ac27d0252 0x3ad480881dd06ee 0x9f42d184350252) (w 0x16260ee814a893f 0x12bc68c476180b6 0x1d845c58b130fcf 0x127c13f8c4104b2))) (q (q (w 0x127e13e81290b46 0x9fc62087e704b1 0x4a40a58eb500c2 0x404413f47e784fa) (w 0x10d413e812906ee 0xccc17184329297 0x1a3450788c11176 0x19340528be50bda)) (q (w 0x2b144b68abd1562 0x14244e88a4d1282 0x1284257900f1ada 0xa443538d190982) (w 0x37c00c8107005e 0x10d41d481b5093e 0x1a7409f80e10482 0x4a45c581d10136)))) (q (q (q (w 0x252c62082590fce 0x33f423440df84fa 0x37c13e81290fe6 0x318c2c5846a8753) (w 0x4a43f980df0752 0x159c4e840df84fa 0x3d04611850914ca 0x153462088f304aa)) (q (w 0x4a43f987550a6e 0x16a42c8849f0856 0xea613e80df0b4e 0xea61d48b3d04f9) (w 0xe9c0ca8d251361 0x2b144e88ab1157a 0x37e42348a65151a 0x12bc12c815d18ce))) (q (q (w 0x16a42d3859d0752 0x10ac21a849f01be 0x37e13e81290fe6 0x271c4e0830d1549) (w 0x27442da85bd139e 0x26e4692849d1332 0x103c4ea8be5074e 0x23120aed0110012)) (q (w 0x5760ae8a710fe6 0x9f61cb87470739 0x275412c8255161d 0x1d0c1cd415d82ba) (w 0x3a040a443978e96 0x16f46508b4b0da2 0x1e846e28ba8873b 0x2edc71384968753)))))) (q (q (q (q (q (w 0x271c23783a913a6 0x61c4e6442b93a2 0x228c6bd89828867 0x240400f80e50c46) (w 0x2ea41d48cad1652 0x164c29c81c10f42 0x54440043a98bda 0x191c221443582aa)) (q (w 0x1d644178be50356 0xd20d5c0df1966 0x274224ec4950462 0x15408481490b6a) (w 0x16c3238144893f 0x159e5d388c48983 0x127e0ae8b8f093e 0x2e3c0a280550acd))) (q (q (w 0x110c60d89d48acf 0x321c4e6458b82ba 0xd1c4a18e2f19ea 0xe741c189c10ea6) (w 0xe1c12080e113a2 0x15d40ae8cb30962 0x127c4e3817501be 0x10ca323c58b00b6)) (q (w 0x273c01a85210462 0x27441ce842b1382 0xe0c4dc8347118a 0x13040d580ad17ca) (w 0x162c02d86470ace 0x271c29c85930bda 0x15d42588b8f093e 0x37c0ae8cb30eb2)))) (q (q (q (w 0x1efc30a85668357 0xe1c12a81ab12a2 0x39720aec15d171e 0x304c37386f5057e) (w 0x11d45978d590c9a 0x1e8c06f85930a72 0x2d8c4e041ab8a42 0x24444de89cd0356)) (q (w 0x12444e7809b022e 0x27444e389d5068a 0x8c60ae8121118a 0x16c11886cd0891) (w 0x48446283450922 0x8c64e889d502ba 0x53215fce2713a1 0x16f43688e750b1e))) (q (q (w 0x26c4e781ab1382 0x273457f837d074e 0x27541188055057e 0x24444de89c713a2) (w 0x57657a815d022e 0x27420d5c3a70f35 0x2e0469d415d82ba 0x1b4a118c6f71c76)) (q (w 0x20e44e842bf8a5e 0xafc05f415d82ba 0xafe18f8edf00e6 0x2346c78765119e) (w 0x295a1cec7610242 0xa3c27184e70d8e 0xc7c1ce82591a4a 0x1d84090808d1b1e))))) (q (q (q (q (w 0x1342f282d6873b 0x21dc25e8a3509da 0x2fc69c851910b2 0x25b425185950e2e) (w 0x14e4714801900e6 0x233c1508a65157a 0x1b345268dd5151a 0xa4412086a70d9e)) (q (w 0xe74115893b0512 0x53408b812101c2 0x29406f826b0ec2 0x363c18f809b02ba) (w 0x11bc0d342d7811a 0x233c0398053017e 0x363c18f8121026e 0x32a0d3c591011a))) (q (q (w 0x11dc2f285a10d22 0x25b42af8a3509da 0x2f9415180e1141e 0x1d2c32a81a7028a) (w 0x216443b886b0d1a 0x34e444688890e2e 0x2346c78cdf1c52 0x14e44a08a4d0b22)) (q (w 0x2af435780df0946 0xc7c11582890482 0x17e46af8ac28197 0x410c439d8bb6) (w 0x16943f187fd0072 0x9ec32a871b0e76 0x2bbc410868d0d1e 0x28d40d188771102)))) (q (q (q (w 0x283c4b6839d1c72 0x5145f282a301c2 0x1abc12080cb022e 0x19841158abd0512) (w 0xacc052836d04d6 0x2346c7831f0136 0x16bc54689410b22 0x299406f84a3158a)) (q (w 0x38ba000c5b90b76 0x29c40a2824101c2 0xafc55888cf0242 0x2346c780df0002) (w 0x16e453285af151a 0x29c450d40018b76 0xb5c2dd800104b2 0x287428e400182ba))) (q (q (w 0x12441d38753070e 0xe612c80df0aea 0xc5c1148839119d 0x48409280911b1e) (w 0x10e0218ac48197 0x4065814b0b76 0xe9c53888988003 0x9546c780cb0886)) (q (w 0x2ec404883170452 0xbba000c00103ba 0x38bc6cf40cb9696 0x16a4070900b153e) (w 0x31dc53487991842 0x2340928b8b162e 0x2ad419d8f130482 0x68e3af8ac50196))))))) (q (q (q (q (q (q (w 0x68c548810b0089 0x4943af8ac51716 0xba2022c33b011a 0x397462b41a38676) (w 0xe147da8d9e8433 0xd9c44c80e1026e 0x95619d8ff31a06 0xcec09b905d2015)) (q (w 0x346be8ac685af 0x360456089272112 0x2a7c12a81f905ae 0x29a43b28c550b76) (w 0x2ad457a8a9118ee 0x32142c440cb8196 0x9561be82f30122 0x29f216bc4a1089d))) (q (q (w 0x168c34e42e98cb2 0x2dc32442ef8676 0x35f44b742f3829a 0xe162008f1486fb) (w 0x183a1cec7070025 0x1e2400989470b7e 0x15242a78507073a 0x19640d18a7d02f6)) (q (w 0x89401f8abb0242 0xd9c1b6822f1c9a 0x286c248403f8676 0x5ee008834504a2) (w 0x270c1d1898f17e1 0x28dc029901d02ba 0x130c26487a30382 0x338415f8abd0a32)))) (q (q (q (w 0xc7c0398edf159e 0x12c402a80051456 0x37c2ba8229135a 0x408c0a781b2857f) (w 0x3b40e088810f82 0x44178b5517e2 0xd0c0928e7f02ba 0x12441d380910676)) (q (w 0x28ac56280df057e 0x1541148317000a 0x51408485be857f 0xcec0928e7f0002) (w 0x37c2ba84910122 0x10ae02a8229062e 0x45c0d38d3910b1 0x15480e8dd5028a))) (q (q (w 0x15d45f38edf0d4e 0x25b20d3c0df0946 0x45c1508d3908fe 0x2a342df814b029a) (w 0x57400080a7034e 0x3b7c35384ad00aa 0x145158ac50856 0x37c251857517ce)) (q (w 0x2ae451d41a794ca 0x286c1208259034e 0x145158ac50856 0x3b7a0d3c8cf00aa) (w 0x171c0a68053098e 0xafc4b682a100f2 0x1541148317034e 0x2a0c0bd4053919e))))) (q (q (q (q (w 0x338203ccac5068a 0x7e403282910992 0x20843e0827b0306 0x2fc40e085ed1102) (w 0xeec0ae80010b7e 0x38407b80f91386 0xa8c0a2814b12da 0x1244507805b063e)) (q (w 0x14c1a381211526 0x28ac56280df0aea 0x1da029c079000a 0x134c5a883ef04f2) (w 0x12c418f805b099a 0x37c2ba8a7104b2 0x186c38d880080ef 0x189c31186890ee6))) (q (q (w 0x18ec57788ab113e 0x2fc4076887710f6 0x5ee3d185390666 0x3b8c4718337042d) (w 0x2b0c2c2877101d6 0x1e8c326817b2096 0x1a9c3678abd1562 0xacc4a08a4d0522)) (q (w 0x26c12080c1036a 0x29c412c8be7063e 0xe8c50783bb0aea 0x2a342f680df0a72) (w 0x25b40ee805b16b6 0x1dc09083890f7e 0xd1c24880530176 0x145158ac51526)))) (q (q (q (w 0x2c3413d40779326 0x89c0ae8bf101da 0x2d6c546807703f2 0x16c5498a0f01be) (w 0x1efc4b6849103ba 0x28ac56283470712 0x264c0298121000a 0x524070841280ef)) (q (w 0x2a342df85390bda 0x1efc4b6805b036a 0x299405381210712 0x14c1a3849103ba) (w 0x2b1453882590962 0x37c2ba80051456 0xa4459f82d0834f 0x1e8465b42bf8456))) (q (q (w 0x30c445d8ac315ee 0xafc558849b1906 0x2d3c0b884e50562 0x29940d38dd50a92) (w 0x774056896d00ee 0x9643df805b063e 0x12445dc8a0f0482 0x4845498a710712)) (q (w 0x2b1406f8007068e 0x14c03c80051456 0x1b4c12c40779326 0x15411482890c2e) (w 0x128c3268736834f 0x1e8c35485210e2a 0xc7c55e81ab0072 0x405281a705f6)))))) (q (q (q (q (q (w 0x37c6ea8a3b02ba 0x1e40028a2b158a 0x69e3308a6500aa 0x1d7c5d8820d02b9) (w 0x28ac5628a87157a 0x2b0a158c053000a 0x27442ad86e10bf2 0x38bc45d80ed15ba)) (q (w 0xa2412082591906 0x14e42ca84750562 0x1efc4b680df151a 0x1540d38053062e) (w 0x20120d3ca650452 0x2b146ea849d00e6 0x154114831700f2 0x2a344348bf08563))) (q (q (w 0x455e80a70562 0x69c558895502ba 0x37c2ba8a65095a 0x25b40da80051456) (w 0x15411483170f7e 0x3ec429a400180a6 0x1b3c56780590b72 0x12c402a8ab11bf6)) (q (w 0x233c1148001135a 0x16606f857500f2 0x2fc412087151cbd 0x4940ae83870356) (w 0x12441d380910676 0x2fbc50740a781be 0x29345f8817b10ee 0x15d45f38ac51282)))) (q (q (q (w 0x283a0bdc6a90c9a 0xed41f3846f17e6 0x1b846b98a371586 0x286c120817b13a2) (w 0x2b141d180a70136 0x25b40da80051456 0x14c02a83170f7e 0x8a400089ad17ce)) (q (w 0x37c2ba8079119e 0x24202cca8d00b2 0x122c701803500e6 0x2af402c85b31baa) (w 0x8a418b8001172a 0x14c03b88cf00aa 0x4072000c99300f2 0x14e2d9848b1cee))) (q (q (w 0x9040bd895513a1 0x74405c896d0512 0x28ac02a80df036a 0x1ce202cc09b000a) (w 0x23642be855b0c5e 0x22c408b888310fe 0x19a40a288ad116a 0x1ce29c846f0062)) (q (w 0x51401a80af1721 0x1de02c8055158a 0x25b47918b9317e1 0x1dc08382a102ba) (w 0x2a341d1805900e6 0x1bdc32686a900a6 0x26c41868acf1562 0x12c45f380550012))))) (q (q (q (q (w 0x1e8c06f8575135a 0xaea02cc0051456 0x205446c877513c6 0x22c438b80ed1156) (w 0x1aa429c88ad116e 0x84417186f70c9a 0x2ac45468f230e42 0x39240ae8bbf141e)) (q (w 0x1d5419d83430f76 0x1642488753065e 0xc345628a4d0f46 0x644d880051456) (w 0x37c2ba89ad17ce 0x26a40ea896c80b3 0x2a3417180e101da 0xd0c724815d141e))) (q (q (w 0x1451587550676 0x12c402a85b91bf6 0x1ce00380df0aea 0x136c018c0310299) (w 0x16e4039849103ba 0x15d44d684b100b2 0x1544d88ac501be 0x1de2ed864280b3)) (q (w 0x1e60478b0f1589 0x346a985771585 0x14515830d032a 0x44d886f71326) (w 0x2e94308807a814f 0x29c4aa815d0422 0x2bac3538a650aa6 0x2ac402a82890172)))) (q (q (q (w 0x12b400589b11c3e 0x37c2ba800100b2 0x1e412c891f02e6 0x264c0028a2b158a) (w 0x3bba03dc007011a 0x2c03d8a8d1386 0x96414480af0012 0x1ee4c9805500f2)) (q (w 0x11bc1088b831495 0x407401a815d0b5e 0x28ac54689c31476 0x1bdc02a8009000a) (w 0x57407090c4814f 0x154c24b8955006a 0x2bc03d84e5014e 0xa2455886a70172))) (q (q (w 0x1e412c8e1f15d6 0x1544d880051456 0x402c84ad14ca 0x1664c980df0aea) (w 0x1b4c37b8acd0dd5 0x10a03cca651562 0x19cc3c8404380b2 0x17cc5588ac30eae)) (q (w 0x2e47e08bc50522 0x17542c885af036a 0x310c0ae840f02e2 0x514532896d080e) (w 0x375c1c18b4f0292 0x2a4c74385491f9a 0x96446789c30242 0x16c04689b104a2)))))))) (q (q (q (q (q (q (q (w 0x28ac5628f330922 0x41fa02cca8d000a 0x281c144407b8cba 0x124402d828d00f6) (w 0x29e5628ee9123e 0x3ac407082e302b9 0x29c5aa85051bf6 0x2e44678a0f00f6)) (q (w 0xa24538891f0a2a 0x15d45468059051a 0x16c77489b101be 0x28ac5628f330922) (w 0x3df480c4059800a 0x1edc4b6847b09e2 0x38407780ed0eea 0x293419982e31156))) (q (q (w 0x21fc456864d0136 0x22dc40a82bb116a 0x29e37b82111e46 0x2b1454990752101) (w 0x3fcc46740b99e66 0x2fcc0958ac282e3 0xd9c09b84cd08de 0x5c43f98fdf017a)) (q (w 0x198403c80a713a2 0x3ccc248805b061a 0x16429c8553158a 0x28ac05c8a0f0772) (w 0x12c45f389b1000a 0x3f7a03cc0df0aea 0x3ccc5628251140a 0x5ee03c8ab10172)))) (q (q (q (w 0x32b464785910ec1 0x14e480287710bf2 0x1e2c2ff8e98834f 0x31cc5f841ab8f1a) (w 0x2b0c0d587a30382 0x25b420380ed034e 0x5741c182a3081e 0x5ec46781710242)) (q (w 0xc3406f80791562 0x2b14799849100b6 0x2e450783b900b2 0x1664d880051456) (w 0x964538807b119d 0x3ccc77480b900b2 0x44c98ac50086 0x101c7ec8ba48087))) (q (q (w 0x1e24296892c80b3 0x7e402c86130c8a 0x40143b88cc080f3 0x1e60ee807880f7) (w 0xaec84f80650321 0x238408288151272 0x3f840ca8a4b151a 0x2b0c02c807903a2)) (q (w 0xc3453286b500f6 0x28ac50783b903f2 0x26c455886f7011a 0xd645868bf080b3) (w 0x2a3467a80ed1352 0x7e44b684071fb2 0xccc4d88a2b0772 0x18dc3194079941e))))) (q (q (q (q (w 0x21bc41f87350896 0x206440e8ad31106 0x11ec337407b8f46 0x20545bf83970f6e) (w 0x170444688851062 0x53c40d80ef05ae 0x14140c88a8d0746 0x191403d835901c2)) (q (w 0x293403c81751fc2 0x26c1dc81f9061a 0x1bdc5078333014a 0x45c20789b11562) (w 0x2bc2c78f9f0fe6 0x1a8c250805b051e 0x1c5462480590d92 0x12443f7815d0d4a))) (q (q (w 0x2b1412880df0aea 0x1e60f880051456 0x3840bc8fbb12d9 0x1dc44738aa71712) (w 0x1e45618409200a 0x1b24147858f015e 0x15d4352871500b2 0xee40fc830d01be)) (q (w 0xccc248805b011a 0x2ac437b8a0f02ba 0x7c412889b10fde 0x28ac5628c49081e) (w 0x2f145cc4059800a 0x1e62c886f71ab2 0x29945aa8539014d 0x2941dc830d00f2)))) (q (q (q (w 0x7743d1844a80f3 0x211403c814d036a 0x38ec17188b701c2 0x1fcc207811700b2) (w 0x7e418680df1892 0x124402d8a0f0772 0x14515815d158a 0x26c43f78ab10dee)) (q (w 0x29940298a8c80b3 0x12c41718bc501da 0x14e0e8896d03ba 0x2994420886f1495) (w 0x163c20786c90896 0x1e8c029825918de 0x37c2ba81b503ba 0x124402d83b9061a))) (q (q (w 0x1ee0028a2b158a 0x7040dd82971129 0x112c27782b70576 0x235c422881516fe) (w 0xc3435a8a4b11c2 0x5c63d186f70772 0x39c14b829914b1 0x112c1ac82b70376)) (q (w 0x22344228821102a 0x2d547cf84cf05ae 0x1e8c0b88a650d92 0xc3406f8941149a) (w 0x124402d809b0772 0x2940028a2b158a 0x9642c886f70666 0x17ea0bdcc6f081e)))))) (q (q (q (q (q (w 0x156c2e1829d09e2 0x1ddc60882b70576 0x1024441881510fe 0x309c45688b7116a) (w 0x14e4630847502ea 0x16bc5328a8d174a 0x1e4637817b1352 0x5140a681170b22)) (q (w 0x64015802f00f6 0x1bdc02c88cf17a2 0x1fbc0ae8ab1014a 0x37c2ba8a4d204a) (w 0xee402181f9061a 0x16c00089b1141e 0x145158ac50922 0x1a44c140599326))) (q (q (w 0xaec27785e10e2e 0x203c5bf88a31d76 0x20f44218aef060e 0x7743d1844b1076) (w 0x3a7c0a28591036a 0x1bdc354823f1572 0xc344a08a4d0cc2 0x1c4d883b903f2)) (q (w 0x25b453882410182 0x2f9c00881210546 0x40fc70b407b8aea 0x270c5618549169e) (w 0x2bdc5f88f37151a 0x704225883d15ba 0x283c1dc830d0f46 0x2b0a0bdc96d0022)))) (q (q (q (w 0x2a3407081a70356 0x7743b085af028a 0x8bc0ae840702f6 0x103c4b6807b1562) (w 0x29c41c182a304b2 0x16c02c80110242 0x2b1406f8491011a 0x28ac50783b90086)) (q (w 0x44d88993000a 0x1ee28c905e80b3 0x2a0438a89091162 0x3a9454686a50506) (w 0xde42d786b500f2 0x2994256811706f6 0x7744d48145029a 0x1d4c18680df0aea))) (q (q (w 0x14515833b02ba 0x3ccc017802b00aa 0xd1c3f78ab10dee 0x56420a81a480f3) (w 0x218c44a8e5d0376 0x1cd414b829d0a3e 0x21bc15b82bb17e2 0x2214444881515ba)) (q (w 0x3a942508cdf111a 0x29c35286c90e2a 0x14e40ca859314ca 0x37c2ba8941149a) (w 0x1bdc05283b9061a 0x1451587a30136 0x14846448ff6814f 0x23bc53285db0d6a))))) (q (q (q (q (w 0xdec0538a8d1c92 0x1d4c1dc830d022e 0x1bdc79980190eaa 0x28ac3d1833b02ba) (w 0x14c0a240a7800a 0x37c2ba80a71966 0x14515833b02ba 0x163a053cf3300aa)) (q (w 0x51453280530d92 0x103c1bb837902e2 0x250404d8079014e 0x5740fc80df0aea) (w 0x2f440028a2b0676 0xbc02a8019068a 0xd1c3f78ab11e66 0x2c647ae88aa80a7))) (q (q (w 0x39744438a8d0746 0x1ce4532851f1c92 0x29343d18bc5182e 0x29400c830d1282) (w 0x228c45686a90dee 0x22c437188d9116a 0x3f203cc64d1e46 0x25b454685910c1a)) (q (w 0xec07180e70186 0x1cc53282c30946 0xaec14b829900f2 0x22dc4418815056e) (w 0xe479182e3115a 0x29455886f700a6 0x3ccc0ae87ef0032 0x1d5419d8347068a)))) (q (q (q (w 0x283c1dc8059065e 0x2b1406f836d149a 0x264c0028a2b061a 0x10c0fc80011362) (w 0x14643d187388073 0x299426884a90b72 0x1bdc45882c311b2 0x2ac425886a91e46)) (q (w 0x9dc13c803302ba 0x40943f7824104b2 0xd0c54990810172 0xc3402181f90072) (w 0x28ac56280df0aea 0x44d88993000a 0x2fc40768bcc8003 0x60008abc8067))) (q (q (w 0xe62ff860f14ad 0x1fe447b85c50f05 0x289a01dc82d1056 0xec1cd85c90b9e) (w 0x10e1fa82ea8077 0x16d44d380331349 0x341c3b285a90b76 0xe444cf40538666)) (q (w 0x14c5078ed700b3 0xff402c40539362 0xed40298059929e 0x2eec5e540538f0e) (w 0x14844d9891900e7 0x16ec00684a30a72 0x1d944d789a70b22 0x2bd44d28f2f18aa))))))) (q (q (q (q (q (q (w 0x2d8c4d186ab0c9a 0x26c45978e271356 0x29e57a89b080f3 0x194c28d80491305) (w 0x46425c84bb0caa 0x34e442f8ccf0d1a 0x21dc43e888315de 0x91c3ae85390ab6)) (q (w 0x168205cc6b30946 0x34e4667868d0232 0x30e3ae888315de 0x26c207ec38d1331) (w 0x344d185bd0eca 0x26bc4d980a7134a 0x1d8c4d841599362 0x5c685789b482bb))) (q (q (w 0x5644d5815d0d7e 0x5664d888391362 0x3e4a0aec8391361 0x1e343c4894f00a6) (w 0x1e44b985db0bda 0x56405389a502ba 0x5ee0e08fa680a7 0x253c0bd8b11133d)) (q (w 0xcc02c41a59f0a 0x357433683b50e96 0x227c0d2899919da 0x156c43e887b15c2) (w 0x1a9c2c889b500a6 0x31544d385391346 0x16f47978763135e 0x5c428389ab0eca)))) (q (q (q (w 0x1e44b9815902ba 0x14e05389a51362 0x2b8c50083f701f9 0x14c4cd807912e6) (w 0x1664d88159136a 0x266c03c838f12e5 0x14e02c899f00a6 0x330202cd0af1e09)) (q (w 0x2c1203cc76d0e2e 0x16e412a40a78b72 0x56632d8b3681fb 0x2420aec6c912cd) (w 0x344c22a41718352 0x69e6428ce4834b 0xda20d4c425189d 0x1c4c34041ab97ae))) (q (q (w 0x196c83541f18cb2 0x94608585728453 0x374212ace5d0af1 0x17402042838dbe) (w 0x77c0a640418216 0x95c665428d8b72 0xa863ec8cea851f 0x27c2158c2110ce1)) (q (w 0x6843d542bf8002 0xa743b990b50732 0x27920d0c33309be 0xe344f242c18582) (w 0xb5e1878c188587 0x15242a38bd708c1 0x3cf40a442eb8ea2 0x17942ad4149828e))))) (q (q (q (q (w 0x14ec4c143078a76 0x17742ad43178a7a 0x22ac2e58aa0868b 0x282a1b4c8830a7e) (w 0xdde22b845d0862 0x12921bccef712e1 0xdee326847508f6 0x193423a8073030d)) (q (w 0x14a039c4a30d52 0x1bdc3c5838787f6 0x16b454843898dca 0x23e42178bc88777) (w 0x321426d437786ee 0x101e2c9855a87df 0xc2209c4390755 0x134c5b884d10176))) (q (q (w 0x2ee1d383808063 0x27544ee879313a9 0x10ae3e6877e884b 0x10964e0842518f5) (w 0x11d42ad84b71805 0x14a219c5950a72 0x2f7c4a843e187c2 0x196435f869e8873)) (q (w 0x112637981848887 0x113e3b883351c1d 0x10e62ed85ed0871 0x14c1fd8dcf0311) (w 0x156c43e8ae11986 0x114459789750872 0x148429c89d300e6 0x27044e4800d08ea)))) (q (q (q (w 0x20e42c885bd0b52 0x271c4e789cd0eca 0x1092039cae315ea 0x1e320c4c9c10b7a) (w 0x10962ed85ed1a6a 0x156c43e886f1979 0x25d44df8053084a 0x3423a89d3165e)) (q (w 0x1e8c29c8507139a 0x16d42dd89c9138e 0x42bc3b285910b52 0x62403989bb139e) (w 0x17ac3bd407393aa 0x109644880528313 0x190a21cc6530dc5 0x184c4b044518c16))) (q (q (w 0x183c813447f94da 0x2fb4480447f88fe 0x8ae11580528917 0x124652d85eb14cd) (w 0xdaa236c65d08d9 0x2d8455c8497981a 0x14a24dc3f716ee 0xb9402942238446)) (q (w 0x3e3c09f864885cb 0x11b466a413f89aa 0x3d7c3b3446d919e 0x283c40b8dd8893b) (w 0x40ac684836a893f 0xfdc254cb6116ee 0x77c2a288d0896f 0x367c47944bb8b46)))))) (q (q (q (q (q (w 0x4a404589ed00ae 0x299454d8afd19ca 0x1cec3fb81c48117 0x12f603989d0838b) (w 0xb6e39c82db0e5d 0x2652260c3dd1875 0x3222261cab30d9a 0x1e8418885210de6)) (q (w 0x30bc0ac44c78d72 0x15142a48b59095a 0x1326299805282b3 0x134611c86c10f79) (w 0x2ea226dc23500a5 0x8bc3e744df8f42 0x13b637b8a5289c7 0x14a278c3091c89))) (q (q (w 0x1004029451d96da 0xa1628d82848803 0x14ce5a486fd0c3d 0x23e40e581f51d05) (w 0x14d61fb845708aa 0x3e1c37e8d050d15 0x4aa2a2c3eb067a 0x402c1b5412b890e)) (q (w 0x32a45eb856e890f 0x365c029455f8216 0x15de01489c68acf 0x24e3a88e490125) (w 0x3360a580cd0299 0xe7a2bcc4f714d9 0x125423345858d22 0xcac5b08b770abe)))) (q (q (q (w 0x1ddc0118cb48657 0x162615e80528047 0x14a2c5c4670add 0x18436942cd859a) (w 0x343a2c7c2890516 0xaa402942a18542 0x284735862a8553 0x1cbc3d988011192)) (q (w 0x1bb437f83168143 0x1dc41998b651156 0x21dc1018215014a 0x2a6218bc87b11fa) (w 0x2d2c62a8a63146a 0x170e41c8abc8b83 0x34322e2cd451451 0x2d922e3cabd1c4e))) (q (q (w 0x1dc418bc3170cc6 0xfec15e8abf141e 0xed41ac821100a6 0x20841c6899106ee) (w 0x3b4524893d1102 0x171c5578ac10662 0x1da43688d0c857b 0x2fc462f8afd14c6)) (q (w 0x171c55785c3157a 0x21ec47e82bc87f7 0x2d7402942bd87f6 0x171415e89ee87f7) (w 0x13dc28942bd9452 0x2b0227bc0510c86 0xc5c13d45c59dee 0x220443d882111fa))))) (q (q (q (q (w 0xc5e3b885f90ac6 0x2af22b1c753170d 0xb3c02945c78b8a 0x25c1918098859f) (w 0x99204bc3df121e 0x6946ca40998842 0x327400b426598ea 0xfcc2e4cb611ae6)) (q (w 0x39b44c845cb80a6 0x103c60245cf8b8e 0x704838909d15d2 0x25ac029801719ba) (w 0x17245b081072056 0x171c6c08d4b1e12 0xb7420f45dd9992 0x315c2258067056e))) (q (q (w 0x2a6442288151146 0xe5471889031202 0x3374103840b15d2 0x264449e82b320e2) (w 0xdb47518abf0b8e 0x2abc514896b0382 0x26c1d39076883f 0x11ec656806f1532)) (q (w 0x399c0fe866901c2 0x1f432689030f82 0x21b45318f050d5a 0x21ec524893d0ee2) (w 0x23f445885c71322 0xea21d3c5eb196e 0x2a647e18cad1aee 0x23dc3b88a49127a)))) (q (q (q (w 0x1ab465b88fd1162 0x1a422f2c5c71322 0x41c519801703ca 0x1bfc2f2869d01c2) (w 0x2aec03e83a70dda 0x22c42de8f050d5a 0x23f453187c110f6 0x1dc465b886d1206)) (q (w 0x107c02983e7141e 0x2644524893d155e 0x332419d85eb0b8e 0x2af455f8ea30bba) (w 0xe9e514896b0382 0x102c7a782351c7d 0x268211ac3950ee2 0x2a4c775822903e6))) (q (q (w 0x2a6411a8a0f2102 0x39345a58a6318aa 0x332419d896b074e 0x28a475185cf0bba) (w 0x2a2c55e8abf0b86 0x40ac3fa850683e7 0x3c1453142358b8e 0x8d4557886d2086)) (q (w 0x36ac6eb8a0f0ee2 0x7cc0ba81031d9a 0x3a8c2e78cc90bba 0x2644524893d1452) (w 0x2afc2e18a8b0b8e 0x1b1453141f3957a 0x171c4c88ec31e1e 0x21d466742358d4e))))))))) (q (q (q (q (q (q (q (q (w 0xe9e45d88bf0e0a 0x1a4431187d7199d 0xe9c34686550b42 0x17043c180e50de2) (w 0x11c4061887711ee 0x14e425180b908ee 0x17ac524893d1532 0x91c3ad85911516)) (q (w 0xcd453185c71322 0x25ac50780530b52 0x24a41fa83df07e6 0x27bc28386a70eca) (w 0x1d8c36585c31622 0x2e625483b5157a 0x30e55e83af0ec9 0xed41e381ed141d))) (q (q (w 0x2abc0618053046a 0x1d8c49485910172 0x17ac55e81f30eca 0x2e65458abf0b86) (w 0xacc20440c39582 0x8d61f9805283e7 0x14a1d3c3ff00a5 0xfe402943af87da)) (q (w 0xc86190805287db 0x14a113c22700a5 0x8cc029431f863e 0x88611080528467) (w 0x14a10dc21b00a5 0x1c2402943e787ce 0xfe6159840c87e7 0x8fa1ffc2b30815)))) (q (q (q (w 0xb44029423f8566 0xb5616a805285a3 0xab2157c2b3055d 0xacc19442ad8566) (w 0xc9e15983268653 0x8f211dc2b30475 0xc74029423d8566 0x10162028052863b)) (q (w 0x14a155c2ab00a5 0xb2402942c7858e 0xb1616280528593 0x1c4a165c2cb00a5) (w 0xacc03f44098566 0xc6618c805280ff 0x14a153c2a700a5 0xacc5be407580ea))) (q (q (w 0x10365af80528817 0x14a20fc71d00a5 0x333402944779802 0x168636b80528953) (w 0x36322e0c78f00a5 0x320402945c38566 0x177649a80528b9f 0xc922f2c2b31c09)) (q (w 0x2ffc02943258566 0x183e55b80528bf7 0x14a309cc6b00a5 0x99c02946159756) (w 0x18ce7b3805284cf 0x14a31bc2b3179d 0x3afc029463ba066 0x194e7b880528c8f))))) (q (q (q (q (w 0x14a32ac7eb00a5 0x2e340294663a072 0x1a3e82480528cdf 0x14a351cbc100a5) (w 0xacc57646878d0e 0x1ace74880528d4b 0x14a35cc2b31669 0x2aac02946d1993a)) (q (w 0x1b7e54380528daf 0x14a0d7c1af00a5 0xacc28546e19ae6 0x195e32b80528a17) (w 0x14a11bc23700a5 0x73c02946e3936e 0x10e1598042839f 0x1c420f8c2b303e1))) (q (q (w 0xe1402942b38566 0x185e30b8052870b 0x14a236c46d00a5 0x12dc78640538b92) (w 0x12de51483f70b96 0x1e2c30f90a30565 0x2c3a2e4c78d0dfa 0x4dc77586db04b6)) (q (w 0x27bc01f8abb1c9a 0x171c4c88507071e 0x39b201fcabd0eca 0x171c4c885d314fa) (w 0x1b6e3528ff28b97 0xe3c4f78a7d0aa2 0x192c37287890b96 0x21f4570866d0ce2)))) (q (q (q (w 0x2abc10384750ab6 0x16444b585ed007e 0x16f453187630d4e 0x315454c85390eca) (w 0x26442a984b7157a 0x1bf453b403f8b8e 0x2afc1a784591fea 0xfc200805288b3)) (q (w 0xfe55f8ac108b2 0x1772029c60f0cf9 0x116611a81cf839e 0x2be16780af05a9) (w 0x27d2167c29505b1 0x2a8a065c2cf0196 0x3c1453380c30622 0x2d3446b8a6a859f))) (q (q (w 0x5c372888f0622 0x1e2c2de86a70bb6 0x7e43b287630f1a 0x2d84370836b11b6) (w 0x415216ac6a31072 0x3406142d996c2 0x1f4225bc7771302 0x185c35387ad03ce)) (q (w 0xcfc44745518032 0x15441138ff306ce 0xc4c18185a50bae 0x54c0aa8c0705f6) (w 0x344ae81c102a2 0xe9c57a84b70b8e 0x1e842f5838f05b2 0xe645fb88fd1162)))))) (q (q (q (q (q (w 0x20e426f88f71056 0x10441de8771066a 0x28c449182e1141e 0x20e425b85c7001a) (w 0xc0e170838f15ea 0x79c189c47d06f5 0x23d43fc866b0cd2 0x1a9c326875b0186)) (q (w 0x2d5c782897d1216 0x22c43bb866116c6 0x20ac57783990606 0x137c3b888f711fa) (w 0x283c19a8411077a 0xb841c78af51072 0x90439486888607 0xa24806864d18ca))) (q (q (w 0x2bbc56e8b7f0d8e 0x226c44e861700aa 0x1ad463482fb11b6 0x299c551833f0b32) (w 0x2d8c2e38ff306ce 0x26542f681c1044e 0x283c181841106fa 0xe9c1da83e70802)) (q (w 0xb8441c838f05b2 0x277c00689f28607 0x20e45b185c70d1e 0x375a1bdc4010606) (w 0x25dc7828abb2012 0x20e41bd8995096e 0xb64200830315ea 0x3c1477180c286f7)))) (q (q (q (w 0x48457e8148896f 0x248c4ae888f0752 0x1bcc6b481fd1462 0x12dc0618f63098e) (w 0x137c3b888fd1162 0x9ac33085eb0f42 0x375c0fc8d81076a 0x4845f082ce8753)) (q (w 0xea41be83851576 0x10041198221141e 0x375c31983b507ce 0x2bd441c833b1b02) (w 0x100416a42cf84d6 0x112a16ac2cf13e6 0xc443798cc11a16 0x21145ab86a70186))) (q (q (w 0x21b40e0890313be 0x283c708895309be 0x27d457a83e7074e 0x1ddc16789db122a) (w 0xb546c488390f42 0x2d8437088cc85ab 0xdec16782d50d46 0x2bd401482e10606)) (q (w 0xb562498a3c859f 0xb52181caf50051 0x122a16acb4b0d9a 0x7046dc837b8b32) (w 0x265483789810bd6 0x2bd441c8b4b05aa 0xb561f38a0f0802 0x7046dc837b14c1))))) (q (q (q (q (w 0x25a45598b630bda 0x100441c82d5131a 0xb561f38a0f074e 0x1d8c26187a10186) (w 0x20e46eb83670ea6 0xb6420082cf15ea 0x263216cc2e10606 0xb3c16c84db044e)) (q (w 0x17b40e0837a85b3 0x254c4f989df1612 0x3a8c583838f1c22 0x376c6eb84010186) (w 0x136c30a8b4b0d0e 0xb641708af51072 0x30c2c88c688607 0x484782814914c2))) (q (q (w 0x88445188a51576 0x7046eb89010466 0x283c4b489eb09be 0x9ac1f383a7071e) (w 0x2a2441c85eb05b2 0xc0c5598d8915ea 0x22920a4c2e1059e 0xb663518b610dc2)) (q (w 0xc0c16c84010291 0x22c471d4149859e 0x223c3bd8f0511fa 0x17ac00686f30f3a) (w 0x239446d87710186 0x74c163845c859f 0x20e416785330f16 0x7e46ec8a0f15ea)))) (q (q (q (w 0xd941a088a509ce 0x1a8c1b582331bb6 0xd8a0a4c149046a 0xb52119c33d07ce) (w 0xdb4559865b071e 0x3dc46d86d11f4a 0x21e462e42c78292 0x26545b18a671f4e)) (q (w 0x17b40e082c7071e 0x40c070883912de 0x5ec4b242c78292 0x34ac656889d14ba) (w 0x425464742cf8bd6 0x88429c8ed50466 0x1d9445489650b22 0x38408380f718aa))) (q (q (w 0xa441c85eb0292 0x8cc50742d595ea 0xb3c44787710442 0x41c07b8c550b7a) (w 0x16444bf889d02f6 0x52407083d50eca 0x20e42f587a305aa 0x5240818af50052)) (q (w 0x1e34273861e859f 0x20e420084c90dfa 0x52407b810715ea 0x103c1888aa485ab) (w 0x27cc3f98383132a 0x8cc507896f058e 0x236c7d28a67067e 0x1d9409b85bd05aa))))))) (q (q (q (q (q (q (w 0x1e8c167810701ee 0xa40a481031072 0xb5406142c795ea 0x52408182c715ea) (w 0x177480542c785c2 0x52416382350da2 0xb1c0a08764858f 0xfcc34041418292)) (q (w 0x3942ae414989b6 0x171c4c842c78a7a 0x2e41c689ce859f 0xb3c3bb8ac115ea) (w 0x2c4451440b98f3a 0x1e7456080b913de 0x3b418b40b98f42 0x12e43178d1e85ab))) (q (q (w 0x165429c8f8b0b76 0x220c23a84a31cf6 0x2ecc45a8861115a 0xc0e233867e85b3) (w 0x1e843b885eb11c5 0xc5e1db8333014a 0x1ca1bdc5991971 0xdf61e183c70282)) (q (w 0x184a1c2c5ff08fd 0x159a07fc34101fe 0xf7462242238446 0x1f821d4c2070e02) (w 0x26021e1c5a10686 0x22cc7cc447f8d6a 0x214a245c6f318fe 0x3974728857d0336)))) (q (q (q (w 0x21bc76784428927 0x1e1464488ff0d5e 0x110e1e9830d0df6 0x30ea25bc99d0b49) (w 0xe444a644b987a6 0x2e52261c95706f2 0xe444ab44c785ee 0x25c458884c28aa3)) (q (w 0x130c1c689528987 0x32ea261c379129a 0x1d944b58839001a 0x159e3b186c512ba) (w 0xde42b386610d09 0x15f6070849e8acf 0x17ac74788ed0886 0x148446b8af71976))) (q (q (w 0x16445da895d030a 0x20e43b187650d96 0x1cc0a086fb0612 0x1ac42b389690986) (w 0x130e4b58379129a 0x25ac261879d1071 0x130e2b389690a0e 0x20e42e489271b05)) (q (w 0x25344b58141040e 0x2574283896906f2 0x258c4b887630d8a 0x159e261896f15ea) (w 0xe3438a8b9d12a5 0xe241c383090e66 0x235c4b5852112e2 0x241c4ac85bb0486))))) (q (q (q (q (w 0x31544b285391aba 0x1cc362895d08ea 0x25a43b186a70ace 0x258c1bc894d0a0e) (w 0x25bc3b2859115ea 0x159c03985510986 0x25c48578379129a 0x10a418c845486f3)) (q (w 0xc661c3842511f2 0x115a1bcc37912d9 0x3f46204425884e 0xcec06f804520ee) (w 0x10a63118d8481fb 0x2f5a1c2c7770709 0x14346c08a7d01a6 0x1dcc48244558cb2))) (q (q (w 0x37ac3808e788987 0x532286caf716fe 0x1d322a8c10700aa 0x1b24030815d13da) (w 0x76c15685a08acf 0x245c130825f0756 0xf7c19e84211e56 0x168627f84088843)) (q (w 0x3ac22e5c33f1665 0x16cc73145d78b66 0x10604780408c1f 0x16cc0858bad0abd) (w 0x112480a455f8912 0x2b0418486b70f52 0x184e0a08295132e 0x29a40c2c6bb0309)))) (q (q (q (w 0x21bc3098ab51696 0x3cdc47e88ff1162 0x265c56083090df6 0x121a309c141052a) (w 0x14cc1598b770cee 0xfdc3b181430f16 0x5d40a08613158e 0x3eec0d68144890f)) (q (w 0x8f40158025031e 0x335c0868e4b03de 0x2b6476681d30206 0x20e4243837907ea) (w 0xb82086c141052a 0x32e562810d0196 0x51a086c1d906f1 0x6b62dc828d19e6))) (q (q (w 0xc6454f907314d1 0x82c5608c5518ee 0x1d920ecc0cb13aa 0x2b1406581d906fe) (w 0x3f9c54880ed1522 0x76606589d5156a 0xcc146cc55153d 0x174c3b1867305a6)) (q (w 0x8141eb8b230bfe 0x1e2c37e878d07f6 0x2b1406589d51522 0x33620eccfe703b2) (w 0x12fc723853d0372 0x7ec64781bf0c7e 0x235c138826f0412 0x41b43b8885b113a)))))) (q (q (q (q (q (w 0x16641228d2b1d52 0x29a404c86b10a42 0x29544a48b4b0e9e 0x17e41ed8ac104d6) (w 0x32c4ea8a9101da 0x9be2cb8f808373 0x1d942da81b90b75 0x7645638ac51d7a)) (q (w 0x1c20dcc0cb13aa 0x9c61ed85f901da 0x1adc10586f3202e 0x2b1c0dc8ab5052b) (w 0x2b0406589d503b2 0xa5456041b9958a 0x405a0ecc0cb13aa 0x2b1406589d501da))) (q (q (w 0x2a4451a828c852b 0xa545a58a6915ea 0x2ad43c288fd10f6 0x27d40dc83b503b2) (w 0x22441a41d9958a 0xb740ce809d083a 0x42d41cd817d0302 0x9ec10481fb0d22)) (q (w 0xa5441588210f82 0x1dc465588f71206 0x28bc1f082450666 0x6e41da8a551292) (w 0x1bec06589d513ea 0x2b1456086e90df2 0x32c4ea81d90722 0x2760658cae8113)))) (q (q (q (w 0x2242f985f90775 0xcc54f4089958a 0x16ec2da8c551522 0x1d9412282050666) (w 0x27451783e5070e 0x6e41da8089158e 0x27d406589d5158a 0x5f61fe8fac8113)) (q (w 0x148473e419d945e 0x2a4453485eb0373 0x2bd463b85bb0d4e 0x8c56087650ec6) (w 0x612011c0cb13aa 0x2b1a0c2c3090df6 0x28bc32b819d0046 0x2b1404489f506f2))) (q (q (w 0x96c1538d208047 0x27541c880228113 0x2e441c40238196 0x2b120cecac7158a) (w 0xf9404c41d99072 0x2ad419985071426 0x2a7c07690730066 0x31dc62a8a9114d2)) (q (w 0x6740ec8ac515ea 0x27541eb820504d6 0x2b0404e8a2f0196 0x1e740be8ac6833b) (w 0xde404e8a2f1582 0x28ba04ec1d9033a 0x2b0456387a30632 0x20e404e8ac50172))))) (q (q (q (q (w 0x8e4fa8023158a 0xde204ec6a90a2d 0x30b40ac417d8c1a 0x1b0c12c86591ace) (w 0x141bf41599c3e 0x27d406580010eca 0x159a011c023132e 0x152470a419d8b4e)) (q (w 0x3e62448b9f01f2 0xde20fdc48d1839 0x34534420587da 0x2b047138b63156a) (w 0x27541c68997158a 0x7660ec80230196 0x19341c484751a79 0x16442908ab5153e))) (q (q (w 0x389c62a8b2f0d4e 0x1d8c41c8765165a 0x2b1456081d9158e 0xe344cb838b145e) (w 0x8e01180cb13aa 0x405a065c10506f1 0x1172011cac50046 0x3cd2082c31d070e)) (q (w 0xde20ecc05b019a 0x17ac1bd41d583aa 0x1d2443f8f2c8413 0x11d41ac8b97103e) (w 0xa36778836684b3 0x2ee048825b0175 0x228214ac5eb1e75 0x1a9c7d3840f148e)))) (q (q (q (w 0x7042f685211546 0x8c41c87630f46 0x25ec1bc898120e2 0xed41fb840318ee) (w 0xa9e4c982cf0282 0x29ac353849d0885 0x17ac0a086fb20e2 0x344c685210172)) (q (w 0x29ba169c993059e 0x16a462989890eb2 0x2cec0da87650ec6 0x228c00685990a42) (w 0x1bec2f587851202 0x265405c8141059e 0xa9e1da8993054e 0x260416ecc771325))) (q (q (w 0x20e44c942a7854e 0x264c153883886f7 0x134c0958eae854f 0x2bd44c3412b8996) (w 0xa9e4c982a706ff 0x1b9437d878b1329 0xa9c0a143bb859e 0x37947718d4c87c3)) (q (w 0x7e41a08ef1131a 0xb3c153836b06ca 0x26221f6c3e1130e 0xfb40708cad18aa) (w 0xf844c387631072 0x283c3b88141078e 0x7b6153802303da 0xb3c0f6879d0b75)))))))) (q (q (q (q (q (w 0x17fc4c241ed8eca 0x17247fa898487db 0x1bf45a483ed07f7 0xa9c01181ed132a) (w 0xfea0f6c3e10282 0xdec0a082a70dfa 0x26021f6c3e10046 0x23fc43782d300b2)) (q (w 0x26541e985eb0f0a 0xdec3d1802307da 0xeec16781ed12f6 0xf844c382a70282) (w 0x7b61e38ba880b3 0x2652088c11106f1 0x344c042a7871a 0xb3c4ca898d130e))) (q (q (w 0x28a40068a1885a7 0x74457843bb879e 0x2654760898c87c3 0xf8401143ed859e) (w 0x2d8c0ca89de87c3 0xfee1c589f113d6 0x8a243c7950045 0xe9477d448d8f2e)) (q (w 0x28a21d0c35f0742 0x1e5a1d2c3050b86 0x4041f080230742 0x27641fd89e48743) (w 0xd0c1c688cc87c3 0xd241a5833d118a 0x16d42b743fb8742 0x127623388e50e82)))) (q (q (q (w 0x8c0e983e30849 0x321c221822a8997 0x11a42f5800d114a 0x5c29087a308ce) (w 0x22940c388bc8887 0x176c7138c55165e 0x110c46d83f10f1a 0x328444785990a42)) (q (w 0x132c46383fb1126 0x1d4c4678017093a 0xe8423384690eaa 0x233c41c834b0692) (w 0x5e1a4834b0742 0x193435584751795 0x182c2d7856a8693 0x3a5414b84348697))) (q (q (w 0x1bbc33543a18732 0x11f43ea43fb8c9e 0x117221ac47508f6 0x42745e8444383be) (w 0x2e542d187ca88d3 0xe0c1308170893b 0x94c0fb41718702 0xa6414e89828997)) (q (w 0x17d437f878289a7 0x14ce5648a2a8a2f 0x161a29ec3df08ad 0x984350456b895e) (w 0x170e59880228b0f 0xd2a2e4c71f0045 0xb3214fc29f0e0e 0xb36206831d188e))))) (q (q (q (w 0xde21a5c60506f1 0x3847ab440d8c0e 0x181633f836708de 0xaec15b806b09b1) (w 0x181e1e38a0e89b3 0x183653286bb1579 0x184e55e86b71561 0x185632d82251741)) (q (w 0x1352317cd21119d 0x2d8460644d58a5e 0x18ba319cc3707be 0x184a317cdd3181a) (w 0xf245158a0f0c66 0x2ddc818461387aa 0xa7414c8da08c97 0x1d7419a853900d2))) (q (w 0x27c454d82bb056e 0x30458e89ed03f2 0x293455c88cf06ce 0x13446e985cf1282) (w 0x2a343198a0f0cb2 0x32bcab10abe 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644497448),(1,2251609940123707495251472887627780),(2,12953510057),(5,14631403653),(6,4612194980717128228937),(7,37782916756040582982565917),(9,14631403667),(10,14631403683),(11,12550824093),(17,254),(20,14228562004),(24,574473094970082794893888069768),(25,240186664894157129163659837469),(27,1188989885118226436),(28,139104865722464),(29,20771662180297449902364746847497969714),(30,13208400238713586335751),(31,815219709791969365),(32,7969952817077028298897),(33,77077433585027216254935085),(34,824258248886706241),(38,1188972292932182020),(39,11953868503918762827780),(40,118761215754336),(41,70126147164367624667947052),(44,136901345738792),(49,900812294115631236),(51,742796666782169733297973993489),(55,212522434562944746281378621978594027842483066687766532),(56,2535568626940742411780187117355028),(57,16711581748),(58,86321394720812),(59,118757994004573),(60,2596457948433374542109510040256560),(61,126944922307526112217727024),(62,7221379649562506696173298448048133),(63,918820095353978925),(65,462800802524104501441175937416931626360838),(66,125906229469331),(67,972888033383817312),(68,69217755483005449894387756),(69,9150409307259522433096),(72,11678236816),(73,125909316837577),(75,106115422920873),(76,7121289991998452072551),(78,2596457948433190047622982569066516),(80,151402891173226893956964115156969073697553475242800198164611842054),(81,69218936178212807294337126),(82,974901),(83,13490069600),(84,118210789040224),(87,4787114188440526077075617695801388),(92,136897855725665),(93,9408663734191155036304),(97,138552693661808),(99,309054435489316318992996336413041296484672730868793348),(101,14295408668),(102,118757994422408),(103,120960977117331),(106,117659959255191),(108,124256760553619),(110,117661972979867),(111,12282306646),(120,14314907603773807542276),(121,207993875130472236912331505668),(124,1031448573777617065),(126,64987179219662193434476609),(127,8449568155845845475372),(130,1139516819939524652),(134,106113677393948),(135,1031443076219551877),(136,117110136283164),(137,1117009817724272789),(142,1022569000003632902621381337123),(149,626467785988628259284350214342),(150,959372833435222112),(151,968378385771675807),(152,963870386419851410),(159,4706086071084070274147196562079840),(160,16711589932),(161,136903493386421),(164,9335083949869669720108),(172,1031441424938508390),(174,968384432145981542),(184,7010587004608778993766),(189,871543943390394555002683662365),(190,121510329843740),(194,111225787599524400567001129),(195,2292167331389503088786219503059017),(196,114852675792889672121458773),(202,279804977834492407918379835437),(204,1121521664963969127),(205,106390194929469984315006999),(206,968384432145727590),(208,3501362647989698050778189707964489325845987332),(209,972878136973901972),(210,869299194304979095),(211,7933005275837200859294),(212,71335072781293328414834732),(213,69218788545712873377267858),(214,7416460415724153897056),(215,8043627195683594068012),(220,21270183513564994954152550458213113897),(222,96718788228421267281387537),(223,871548477452536442068228349969),(226,29016581061176261829853190),(228,869294787264938012),(230,139103053258885),(231,9408708775686194331692),(234,10805313564),(235,1044961019443880069),(236,7969957310229684420753),(238,10805715040),(239,12953329760),(240,106113677795424),(241,7084274890716363227233),(244,124825206662251983023669283),(246,114852675792875926682296365),(248,76170776163349484110921773),(249,9298023808194401697837),(250,131403519107230),(253,8449577170191120375910),(254,13134568226422339739683),(258,106115556016156),(260,2596457951153199336778950102065188),(262,279804977834492407918379835421),(267,1338767792904755849467804898082820),(268,32154463413268412389069033515557145324336705568774),(269,92919806844972),(272,99516876611628),(273,1031444174589943852),(275,99517145063468),(276,125908175773859),(277,125905424130092),(280,2596428236965589736303300576649252),(281,102816485244972),(282,106115557138476),(283,8707894651364685422636),(285,6641584561993418833965),(286,8412471993069535789101),(287,8412526036265064235053),(289,8458014897930269614547881758629894),(290,16711630906),(292,257522661737771761182796259363),(294,8449563648397122256998),(295,10847144907794660253730),(296,990910679573102773),(297,92919941062758),(298,255924466289007791127670959016845175773806136389664774),(299,96218610196582),(300,17282012686477014447850929587883376660),(302,96218475946086),(303,100616522457190),(304,100617059360870),(305,100067035119783),(306,77076142299432357350252722),(307,102815277228076),(308,574463724540408509378176524391),(311,99136086636484344456749124),(312,309517654655852341339250524189),(313,70126147101307335890870436),(317,11363460090922572947476),(318,11584834534455803985946),(319,972895729294401668),(321,15237542090670196015154),(322,2109620692289971016173861495947309),(326,8449424035157996879912),(327,8560194570495102099558),(330,114852565058374337016012860),(335,1139536614437593184),(336,139101174456489),(337,9150314730021301919880),(339,1134999473396047925),(340,102816082649132),(341,102815814148140),(342,95668988559405),(343,102266259726381),(344,107598382910851808959569965),(345,130307430506541),(350,504449891805077533),(351,16643440680),(352,116561185243190),(353,954863182198251561),(354,130304812867628),(355,12544200349672429297683),(356,130304812916780),(357,130304812621868),(358,3914970575181272789438627425878060),(359,917544),(360,8707655929794820931628),(361,76170739305892333002432552),(362,20771236175412418429783007280524140550),(363,911162558709718157058575278097),(364,616525575435913547839298936868),(365,111225898279994892218925103),(366,13490257960),(368,136902084042816),(369,34155954888288459867660308),(370,8707894637618642337836),(372,1031439775671165030),(373,1062975420436734133),(374,1139516820744904867),(375,968374537346515040),(376,16040419431),(377,8117540257922578260064),(382,14610114067294798987270),(385,70126147164337937719640196),(387,12544195846072802246685),(389,8117540280463371935840),(393,487303126885849986572636982142785829486598),(394,158471136067117589551607054342),(395,309514632082976828491880161333),(396,139101174423596),(398,106114751733804),(399,97318121644076),(400,106114751537196),(402,105564995911725),(403,797232802831663149),(404,864788446912315437),(405,1031443074541592660),(406,765085634516765142389776416804),(418,102762273745469729810300996),(420,267426182052135882470611034182),(421,121510733455388),(425,2596457946921811353642762271891493),(431,140200551866512),(436,8376927351290867061626189736648754),(443,140200686092457),(444,1277980),(445,11275075624),(446,136897586765883),(447,136900472635432),(450,139103052759068),(451,139101174472748),(452,1139516816181010533),(459,11585001168741595570202),(462,1139541013222342803),(464,28683330122368432716989370272080975888405676294150),(465,1117009262330716247),(466,105556404969513),(467,103915996815404),(468,1032479775533247787902085439517),(471,103916399468588),(477,495234048765634547481806610485),(481,869297544701460524),(496,37887298226130063977775326225634861101),(499,103916399665196),(502,107603696131628227092611108),(503,534850852799513368256513712224),(505,139104127590444),(508,9298010295745849294893),(509,13134563722822712401956),(511,9298023808194401501229),(512,139100905971756),(514,139100905775148),(515,102762273749972779681857604),(516,138554371571757),(517,574473093641755074403868114989),(518,139103053766684),(521,9408686257138100986026),(527,1139510222467006508),(528,869297544702107750),(529,1135012122008674428),(530,1148524020469555360),(532,871548476862213607912668569632),(533,1211526579919355970),(537,316950433158339382339982499913),(538,4605269960899894220033884055410376224876412934),(540,15495773987504701005869),(544,106115624304736),(545,106115489988704),(546,118211594469472),(548,911161652015335430038917554224),(551,115154796535790493881557047),(552,1139529467276034144),(554,76473007568709148732727398),(556,1148524019999047724),(559,99139296414992465398530115),(560,8707894651365021622436),(563,108312768168068),(564,887313592478900370),(565,116009349562500),(566,5030500625083631027915812533747756),(571,7121204412059317501996),(575,7379454296350673117224),(576,11953940561512800755716),(577,7969961830873889579110),(579,1949886),(581,2596457951153642076658263593918500),(582,190),(584,9298113886228289658952),(585,1186378350422754708341137731275094258158468929740072621143587314335750),(587,9150616488240846373010),(588,954875284611965060),(589,1139547060536090805),(590,968369588738883680),(591,815232900709957660),(594,32702359268957250212457692545293912996525304233988),(595,179227241021511),(596,8117414155483744444460),(597,118210990497894),(598,14362935495),(599,13423403111),(600,14362927207),(602,58492968715569064226871214046093844549),(603,2048686794073968760013257003106310),(604,1032480683002389265717794283561),(605,68916704777362242811633760),(606,1474612),(608,1032480683002389265716452073501),(609,124825944788752548711850034),(611,131404458631264),(612,139100368953388),(613,68310876614821645363994726),(616,8449626709787826757734),(617,1825605051164074658084740332044292),(618,70125667436419621632147552),(619,124259512238235),(620,27404360062707769809562473597489449511292263071750),(621,125906229436460),(623,114852564986304096446677051),(624,16712007776),(625,70126147164360480325542057),(627,120407396073604),(628,100067035111527),(630,911162558709700141009657503785),(631,7221280614359363798183568682098724),(632,911162558709727164258098454569),(633,128452353245149422426816524),(635,972887481413402720),(637,114912388055181),(640,116561655931021),(642,959377232891216020),(643,16711983206),(644,136353602519124),(645,97318054649901),(646,1032480683002389265719606222889),(647,9150440845106398396518),(648,3166831053069703132748883200831401373210902534),(649,114912656949392),(650,128107467563177),(651,114852565098902884566278204),(654,139103590424620),(657,871548476862218111511356252177),(660,12396644407632368042000),(661,12396716465226405969936),(662,114912723607648),(663,114912455172192),(664,114912656949345),(665,136352328220727),(666,1148557006153957557),(670,869299194237984928),(673,14757800630218742456338),(674,9335079426478229069924),(680,972877036657049733),(683,11693407061299534870681953027767661169450737238037),(687,125908377215157),(689,1022416632558010470),(691,7969961824274672025702),(693,972895731106512999),(699,14227767348),(700,1135028616763678844),(701,136351657132097),(702,815186720818692117),(705,7969952816526467154089),(706,28683330122368432716984418209360302035477681192964),(707,8781695138456392818790),(708,12953542700),(709,65289853518010367826083972),(710,9335119975916029411356),(711,74961813324131074678489191),(717,118211795796064),(719,119311441666144),(720,138554371514413),(721,14564384864),(722,1783450743219552262),(725,119311307448416),(726,16711852128),(727,14564368480),(731,139104060285024),(732,14564270176),(733,16711884896),(735,9150562459341049888865),(736,106114751643692),(737,63),(738,16711491696),(739,1384560),(740,16040452198),(741,125908175724707),(743,1031430429688086572),(744,124826092304153396034289690),(747,959377233830912169),(750,1148524019999572012),(752,871548476862213607912668135453),(754,11476983853),(755,14020102025497146785821),(763,102762421305909871135793181),(765,855787295844098092),(766,121510733455456),(767,139103053766752),(768,121510732996704),(770,462822571269585475714954312591403477827669),(771,102262970490925),(772,121510330736736),(773,139103053717600),(774,136352864477225),(775,959377234703327396),(776,121509793472608),(777,74960079100469373565214749),(778,8560320691627378516131),(779,1044931881915686956),(780,9335034389382376636596),(781,871548477452536439869004161056),(782,9298154428528259072097),(783,8154442781860312612961),(784,1116992224732946578),(788,1927051767548320303795608844550148),(789,1648378493627318318),(790,120960574890117),(791,74961850240137769990111364),(793,1117018614622806197),(795,1135006066506440749),(797,1139547057314742316),(798,136352328122421),(800,120960775757920),(801,120960775880800),(802,120960239009888),(803,99516809453612),(804,990910679237263456),(805,1117018614287212722),(809,125906632220716),(810,1139536611148349484),(811,2531907143457390331681202732333496872781798255922474516509),(812,15369789542),(814,15235047526),(815,9335174022961124778153),(817,1116992224464355372),(819,1062977070777532518),(823,8560050449808729817132),(834,136904499855463),(837,125358956970084),(840,2150123604822501335320604474130436),(841,128108339716198),(842,1603406818917769252),(843,131407277252710),(844,128106528039079),(845,131406874599526),(846,972895729294393492),(847,1071984269831225446),(848,1071984269830963302),(850,1026913085091373101),(857,7010605019007020122156),(860,138554371711021),(863,136904835899494),(864,128108474212454),(865,128108473950310),(867,136904835407974),(868,128106594902118),(873,1117020815994978407),(874,1117020815994716263),(875,869299193835233324),(876,1117020814115668071),(877,1026920232118280237),(879,97318121750572),(880,103366240804908),(881,1148520719853969452),(885,32644797613785568709779494),(894,16980222140),(901,1117023015085490220),(902,118757994004561),(903,138554371768539),(908,153826074712310752356334116195437035700228),(912,316946806270209086154976133165),(913,1062975420436652134),(914,623996741613200831664873570324),(915,484597983728557160397603940590513384341585),(918,1338767792904866543444695304945668),(927,1841997538375368710),(943,140200014946463),(949,14020102025498287628341),(959,1837526928123854914),(960,21270183535850636224070942279229472816),(978,14351864145614343290884),(979,1751958535203815490),(980,13134644787066249257001),(982,14647012050793696116740),(983,855787295844245674),(984,1806001730732261442),(985,1769972933713297474),(986,15089733908562725355524),(987,27404360062709431466254141568975897514718521327620),(988,111528129518700475678326816),(989,1031448572972048517),(992,3547421),(993,8080435104440829116518),(994,3252489),(995,3350793),(997,7969961809431265280148),(1000,7971868421699069449160649796501540),(1001,9187550532977188085862),(1005,129661795582611912733114394),(1006,1135009365041324077),(1007,139100771754132),(1010,2150187987981889525463080228667396),(1012,3350811),(1014,3416349),(1015,1117018613012013202),(1016,1134996177076527228),(1017,100616656674966),(1020,15532708014095745040434),(1021,170161456236170985723697901083265981628436),(1023,58337681405923517195878537),(1024,262470491963644309505084358662),(1025,3252519),(1028,8560081979404503515294),(1029,130871274849560556856459300),(1030,3219755),(1031,3416365),(1032,2535558722512516134796365530431500),(1033,136352328237109),(1034,3547437),(1037,119859250946199),(1040,3547445),(1041,3383607),(1042,2941239),(1043,3252537),(1045,3383611),(1049,118761014427744),(1051,3350847),(1052,2039904),(1058,3547457),(1059,3187015),(1061,3252549),(1063,3187055),(1066,7969952816526869831849),(1070,3449161),(1072,3514697),(1073,2292174757820739162940198795452420),(1074,14610105065593773359110),(1075,980563363789814047048443854893),(1079,3481969),(1080,3006801),(1085,3449173),(1087,3514709),(1089,3383639),(1093,3285359),(1095,900808995714924616),(1099,1121506819946389668),(1105,3514721),(1106,1026909785281298532),(1107,174243349257724507631687205824524741615648),(1109,15237560108916392214578),(1111,1032480683002407281767987249188),(1112,3449189),(1116,15053020599040051159106),(1127,136350314676356),(1133,1134996176338190460),(1134,262473817026188621641226010630),(1137,2596457951153826530584904748990514),(1139,38690238400107759884599316),(1140,954855485616873525),(1141,16711868512),(1142,14020102025498287628333),(1143,990909029164671124),(1144,64382015229984645561073800),(1145,97867407704196),(1146,1026913082406707240),(1148,12953436321),(1149,8449581680388623073428),(1158,1148554808404901928),(1161,1031442525658071142),(1163,869295345343004774),(1165,972883633726718097),(1167,140200283398310),(1168,136352328237236),(1170,8449401512213265809510),(1171,279804977834492407918379769892),(1175,30529029805961730265759748),(1176,1031441426146426982),(1177,124826203092707527279206455),(1180,115460667629670),(1183,1062975419631042662),(1187,1139536613565079654),(1197,1067470223769706644),(1199,16040583271),(1217,262470491963644302907209203716),(1221,1044961022464073892),(1236,905316444572647520),(1247,316946805938140662435689111593),(1249,136350314700884),(1250,981896881033773121),(1259,102266795630643),(1264,100617462005907),(1268,936854836707729548),(1270,118210990071910),(1276,21269940112270350409158223820442959880),(1278,2596457948433448315573356393431088),(1279,136903694557286),(1285,106114751733918),(1286,14020102025498220527661),(1287,1523770),(1291,37783433377453643022049312),(1306,12544200349122673844244),(1308,972894629648400534),(1310,70126147164364328548991108),(1311,842268798367260816),(1312,99517145047188),(1317,111225344823623436009480237),(1319,13134590743870720811049),(1323,16644784332),(1336,12282282131),(1337,8117540287061918122120),(1338,120957017260113),(1340,76473007658789938580848787),(1343,4103511359879034376755541690397597659153285136),(1344,107598567364772951415496749),(1353,140200283398291),(1361,2292152471272627305893066048929821),(1362,2292152471272627305893065981820957),(1363,316950432973696283623354155034),(1364,1059715363866708164164033257508),(1366,125355600715879),(1372,136351589875861),(1373,824258248886607975),(1380,136351521972279),(1381,108203030288100962167349295),(1384,484580037182980158207806243416839551098886),(1386,1032474637598514425730978979908),(1387,17614319690372283231802289712321839108),(1389,864796144299327633),(1390,3416405),(1391,900812295524974729),(1392,3481957),(1394,9924645567924050903044),(1395,9150440845104250912870),(1399,3383655),(1401,124259512311955),(1402,2040021),(1404,279804977834523939713377796104),(1405,37782916774040687840886804),(1406,14563328072),(1408,21270183535849124734682970873263587364),(1409,106114550341728),(1412,114852675792889670577692701),(1413,65289410742100056613847109),(1416,17114341559),(1417,905316444572663904),(1418,1071982616738316390),(1419,104465887043734),(1420,871548476862227118711416299549),(1422,1148524020133937299),(1423,117110606307475),(1424,3121521),(1426,1135007721545760854),(1427,2596457951153457591200931113533520),(1429,16712007893),(1431,16711491686),(1436,4103511359879034376757658085426249045511487494),(1437,871547570758171728897123156000),(1440,990906280720990304),(1441,136903493492838),(1442,7379557909382699409556),(1443,14564270166),(1444,139102986444981),(1449,959382731254734996),(1450,14564270164),(1452,117112149655684),(1456,12617949331),(1457,16711753897),(1459,114852675792881974466060317),(1460,12544240881519320178708),(1461,1062977070777794662),(1463,2596457949944125916191783693893692),(1465,990912329042010260),(1466,17114341563),(1467,125906699329699),(1468,1135009364772757533),(1469,103366241099939),(1471,3416421),(1474,59485062437015105915108400262820184068),(1476,2596457951153457424542452978843660),(1477,824256599149428880),(1482,11678261344),(1483,2109620692288900978903601092263956),(1485,106115490078896),(1486,140203706032311),(1496,10805829728),(1505,7221379655909810011544118534676500),(1506,279805582445030211018172047405),(1507,9297969753445880012840),(1509,2190757759251544668352068463411268),(1510,12580949703387970306068),(1512,108312969625746),(1513,136351657033781),(1514,1044931881915932808),(1515,1031440325292630162),(1516,869290395661664392),(1517,869287646882594961),(1521,114852675792878126175363117),(1525,954868679756390441),(1528,12544222867120810532893),(1529,309519165776233362133256470587),(1530,115461003173990),(1531,94905178138069340432818202),(1533,1062977070777671843),(1539,316950432383413983513506349088),(1540,1076487866035806344),(1542,1117018613817319570),(1544,103367511432038939215175702),(1547,111225344855152483302383633),(1550,968384433957970022),(1551,107599010140683813456879657),(1558,8560320698775009304709),(1560,1139531116543770772),(1562,9150557956289232019558),(1566,1031433177661751398),(1567,8449401512213265662054),(1568,118209782366374),(1570,1032479775680835256241600561188),(1572,104465886945443),(1574,234990100538392385368650638242613601571246093445054476),(1575,1062975417483559014),(1576,118210252169394),(1577,1121524407165812776),(1578,2040023),(1582,102762421346442267177754644),(1583,102762421346442267177951261),(1584,107598567396306945705582628),(1586,13134568225872584286281),(1588,871543943390394556651951104032),(1590,9335083931726721204393),(1591,855784546461098086),(1594,1148524020133937302),(1595,2040009),(1596,105565331554472),(1597,136903694819430),(1598,117110606307506),(1599,114852675792889672457035836),(1601,13208332683068834390054),(1602,110512596828297),(1604,2596457948433374528592112544874544),(1605,2596457951153642108186760862728240),(1606,15532644956004581916740),(1607,2596457951152867254853227287904276),(1611,102763306790159455309414420),(1615,119311373615188),(1617,267426484283635823224025587732),(1618,309517654655852345188011106340),(1622,316950433490362758519331454996),(1624,2596457951153310035264937157566505),(1627,14020102025497549430813),(1632,2596457951153642117196160751337520),(1633,107598567364772951415431209),(1634,136903493230694),(1640,1044945626281091236),(1641,309515538777341526818572050452),(1646,125352715067437),(1647,103367511405016791560798230),(1656,12544736280227109961748),(1659,824258248349737096),(1661,777463220856599546766528233517),(1662,14497276051),(1664,9298154428528259072029),(1665,99517749035141),(1672,140203706032315),(1677,104465886896230),(1678,7971828801270361396126752725704710),(1687,1117018610058403901),(1688,136343804321833),(1691,12544200349672429494291),(1693,911162558709727164258098618413),(1701,103366375415972),(1702,1121524407165583400),(1705,2292179711696774761222180664901661),(1706,408558903202638678561548705852),(1708,267426182052135883570458206230),(1709,13134568225872583958569),(1710,42040648717225507789936774956034990121),(1716,13134590746069945851940),(1717,16644579382),(1719,761200156850913382),(1722,2596457951153642117196160751501372),(1724,1860053724232704050),(1727,1148518522239975526),(1728,103366375415956),(1732,815232904803655741),(1738,1148524020133961894),(1741,124259512541362),(1743,100616253915238),(1751,1135012671696379957),(1752,76473118411316372855619747),(1755,13134568228071808999492),(1756,14020102025496744124445),(1758,13134563722822712401961),(1760,7464550724837109141155108247576621),(1762,14056833363716612964420),(1763,124259512262803),(1766,70126036357782601903415398),(1769,136351590015108),(1770,136353737359509),(1771,100617461989524),(1772,103366643851412),(1773,1031427680908771372),(1775,2596457951153642090159166871412777),(1776,38690238323562511285649468),(1778,2596457951153642076651117640908836),(1780,2495003807733439070947687925432388),(1782,2596457951153310035264936822022185),(1788,100617462005910),(1790,963870387829194903),(1791,76472970796833586428920008),(1793,118757927321736),(1795,2190750330402161762012256058769428),(1796,1031432078150107238),(1799,14056968488198980911154),(1800,1135009372893569078),(1802,959382182841319572),(1804,1031427680908943508),(1805,990910679572963476),(1808,990912328639078547),(1809,76169263435751601617387644),(1814,21270183513566204138249100117458419741),(1816,140202162479287),(1817,2190757759251544686370865824809028),(1818,20771662145633013145300801646731165741),(1819,968391030155395220),(1821,13134590746619634556964),(1822,869298093518225553),(1824,7933005275837200842785),(1825,1049464070926041191),(1828,117112082866309),(1830,125906363785349),(1834,65289890285396626838315144),(1836,1071984266005733478),(1837,15827869416879370706970),(1842,1139547057447927836),(1844,6937391257021560604250989111468104),(1848,2596457951153642076648368861839408),(1849,1044943426788049029),(1854,2596457948433226900589728927948841),(1858,74961850393266205440122982),(1861,7221379652282700511306904238661652),(1863,1032480683002407275170045272084),(1865,981896881436541108),(1866,777463219196379063835288641562),(1867,8338788606713825362083),(1868,1139547061073256666),(1870,1139538264443166822),(1872,125908175700070),(1873,138547122937921),(1877,136352058736680),(1881,972895727750733960),(1882,118757994446981),(1885,108203214796077944535818278),(1888,13134644792563942072356),(1889,309521885859327508242703425577),(1891,21270183461566677158022136442858536980),(1893,68916741670855888258506900),(1901,13614273655877617418332),(1905,316950433490434824910536146980),(1907,99517748903973),(1914,136351656091689),(1916,1042379669217645936607092088885),(1919,20771662155537440301522509057554415676),(1922,16711753830),(1926,139103523274797),(1927,20771662145633012960815346511126167597),(1928,954875284611965077),(1931,1139536063003795501),(1932,8560320674582800539781),(1933,1135037411917013169),(1934,1026920782679572580),(1935,2596457948433226900589728458186793),(1936,8560320680630114459781),(1937,13134590743870720876589),(1945,136351724232836),(1946,65289890285401574774816913),(1947,14020088508101597437981),(1949,114852565058374337016070204),(1952,99517749076101),(1953,13171524772660922433586),(1955,9150440847305757597740),(1957,574473094970082794893888233608),(1959,2596457951152682773895092763861012),(1960,136352328237097),(1961,2596457951153199170125421045161996),(1962,93091900251240875354857492),(1964,8449599694786998206597),(1965,136352328237224),(1968,107599010140684363212816420),(1969,125357748199465),(1970,14020102025498623172653),(1972,114852675792869329075666989),(1973,136351522816065),(1974,136352328220840),(1978,138555109965933),(1979,107599010140682712871411717),(1985,139104060137653),(1987,139102986395829),(1990,139103053717532),(1991,8449599696438547783828),(1995,13134617770966043172905),(1996,107598567396306946577735716),(2001,139104865722581),(2003,871543943390394555002683662368),(2004,1026932878649893001),(2009,74962108724270820861845650),(2012,136903627448467),(2018,136352059793577),(2019,1026938374999433316),(2020,963880283634851912),(2024,1116992224397262980),(2027,11400502217102437416980),(2028,139104865657020),(2033,139104865722396),(2034,107603548017206848156672036),(2037,125908712857797),(2039,846776797651869750),(2041,12148048019),(2050,136348099911745),(2051,124258908037267),(2062,972894628238991493),(2063,963886881912397913),(2065,703179261901438377002587602964),(2068,14631403698),(2070,1116993325048889372),(2078,136351657033793),(2080,841825826218405933858657837069),(2081,316950433490389787812334772265),(2082,1026923526088982556),(2083,1603340847951945795),(2085,1139547057112383532),(2092,136904499339305),(2097,68916741670855886177992841),(2102,38690238323562511285583892),(2105,279804977465557526442846486548),(2107,118210252169397),(2115,777463219196383572383053946915),(2118,408554368845258802778224468013),(2120,107599010095646715792498733),(2124,104465887043750),(2126,104465886912675),(2127,959382731590189211),(2130,75264044945690458374439044),(2131,911162559152462532824600518697),(2132,1463730908905127982),(2137,114852675792884723244965917),(2143,2596457948433116197610038185394196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2478455 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fec33f84850811 0x240c40a8657044a 0x1dc42fc878311ee 0x283c54683090df6) (w 0x1a9c319855f0b9e 0x374c30987770046 0x1adc558865909a2 0x21ec6784657957a)) (q (w 0x17e43c288fd0b96 0x2a34372846f01c2 0x18545fd867f06ce 0x2a4c7a84673844a) (w 0x233c1b384db07fe 0x1a9c32586731572 0x184c0ba87770046 0x2ac432c84d11ba6))) (q (q (w 0x195c51590050d6e 0x3ac2404613957a 0x57a32bc55b0aba 0x27c0c1817f01ca) (w 0x2c6431f86270a56 0x220443d87c1113e 0x1ecc3f488730cae 0x219c7b4884b0efe)) (q (w 0x14e42f38f37141a 0x7043d083dd0bd6 0xa6c77382b6813f 0x1e9c3d282fd0de2) (w 0xcf424088491096 0x384075862709d6 0x2c6431f85e1097a 0x2fc42ad855d058e)))) (q (q (q (w 0x240440a887b1146 0x70404f890311fa 0xe542f585390f42 0xcd43fc409f87ba) (w 0x81c7f240eb8eba 0x22c438085bd0002 0xffc02e82a282bf 0x2aec58e81211afe)) (q (w 0x192c6eb8225181a 0x1ddc0af8ab10046 0x16f4000826b0676 0x2ac426d8dd682bf) (w 0x1e842458abc82ff 0xf2411a81f91456 0x1dc48168d811bae 0x57c0bf8001141e))) (q (q (w 0x3ac64b89f101c2 0x16f45aa85b90a72 0x283c3b8887b0b22 0x375c55d866281d7) (w 0x5320afc00104d6 0xde20c1c05d03ba 0x16e40c14197832e 0x17e47ba8efe8307)) (q (w 0x3d8c5328a8d08ea 0x5fc33081830b5e 0x1dc400083b5205a 0x412c56183e7141e) (w 0x36040118d7f069e 0x4840d185910676 0x57e0af8dd70cc6 0x240c4228d310895))))) (q (q (q (q (w 0x57c3d081c1196e 0x283c0908383081e 0x8d41f386631456 0x40b46c08dd7076a) (w 0xcec8258ac30002 0x3455e415f869e 0xd3c19d904b1586 0x57c0858a8d14ca)) (q (w 0x283c04c842082ff 0xed41ea83c91456 0x2661bc800104d6 0x3d1c14dc4370045) (w 0x2e1423d85608547 0x310403e824100de 0x2bbc3e0887b1162 0x240c47e809b1536))) (q (q (w 0x137c05d8cad11ee 0x8c02287a10382 0x9ac4a08a4d1456 0x2a342fc81e501c2) (w 0x283c3b883790216 0x2640bf84b30546 0x2b0c0af81031572 0x1ab41a7833b2096)) (q (w 0x4cc229406f8002 0x1d7c63a842d0b82 0x5fe01182350676 0x28aa037c15f00de) (w 0x32b43d080230bba 0x367c09481331536 0x42c54680e100de 0x57c0818ab90132)))) (q (q (q (w 0x2b0c1518a0f0ee2 0x1be1a7833b2096 0xce40aa81510e31 0xe6413e807d1d16) (w 0x23f4415887b1162 0xc4463f8cc111ee 0x40147ba82930d6e 0x346c0fb840f157a)) (q (w 0x2504526865d04be 0x17e40f280e10002 0x4ce3308ac30ee2 0x2da42b08b0b14c9) (w 0x12c409a81370a72 0xcec6208df91536 0x4d60858a8d01c2 0x12bc51a80a91535))) (q (q (w 0x2c2c2b040a994ca 0x1740d38b850962 0x90405484b30b72 0x21ec458807d026a) (w 0x250447b88fd15de 0x7940858a8d01c2 0x774047810306f2 0x1ab419d8ab90176)) (q (w 0x40146dc41358002 0x2ec04d8133026a 0x9ac5158023008a 0x42c54685f90002) (w 0x2ae4110809906f2 0xa8c507815f0206 0xd3c19d904b1586 0x1be0af817f00de)))))) (q (q (q (q (q (w 0xb147a782e514c9 0x4014094862f1536 0x41c0708d9f04be 0xde40858a8d01ee) (w 0x283c3b881030132 0xd3c8258ac30546 0x28ac0af8ab916ee 0xcec0378ab10b9e)) (q (w 0x164423783ee8267 0x32b464785610152 0x2a654d84b10a72 0x14c2258e410db1) (w 0x2a483b8d9b081e 0x240c47e884510f6 0x2af480283111612 0x42c54685f901c2))) (q (q (w 0x1dc4081809906f2 0x412c56182a3141e 0x884044865b069e 0x28ac02280230176) (w 0x9ac0378ab10b9e 0xcec0af8ab90002 0x1b8c1bc40538266 0x283c1f385fa80df)) (q (w 0x242044c40f0822 0xec40b5870f015e 0xaac236825d035e 0x2400883e70ca6) (w 0x26611084c9067e 0x132a054c4590045 0xe3c1cc89930526 0x401458488f71056)))) (q (q (q (w 0x42c5158a8d0112 0xf241b18367046a 0x26450783350ee2 0x1974561864706f2) (w 0x27c419f84c90442 0x7042dc408980a6 0xbec36f844b1c06 0x26602a86c90c2e)) (q (w 0x1b0c0d482c903ad 0x1cb46f240af9562 0x264c04c8a65015e 0x2fdc1cc838f02a6) (w 0x23dc481882b108a 0x2504526834f1b72 0x40140448ab9157a 0x27c420887710032))) (q (q (w 0x35a446e409980a6 0x2ee35a82170ce2 0x2ec32881e70cd5 0x54c41588b10732) (w 0x2a9c47b88fd02aa 0x2bc3798c7f0d6a 0x2504526834f1326 0xe3c3b88019157a)) (q (w 0x2645468e4914ca 0xcbc3aa8a0f0822 0xd9c1198379119e 0x27c43238ff306d6) (w 0x40140448ab900a6 0x641138f5a8033 0x2b1200cca2b00a6 0x26611a879d039e))))) (q (q (q (q (w 0xd92057c589141d 0x6411a86e11ba6 0x1ba00cc0891572 0x1624515802307aa) (w 0x1be1da836b0cc6 0xe8c3d280f10ab9 0x2a6c7bb81fd0a72 0x23f44f6887f1162)) (q (w 0x17ac0c48a651552 0x3044a08a4d001a 0x2640548a8d0d6e 0x1dc41e483bd1456) (w 0x264c58f806f141e 0x3dd40fc82270cc6 0xed46ed836b1562 0x2af41a787770032))) (q (q (w 0x374a00cc0891572 0x1be200863b0dc2 0x1b846e9866306c5 0x264515408996c2) (w 0x85a04ccabd200a 0x23dc0a9882b210e 0x3b8c63f8aa70042 0x863b886f317e6)) (q (w 0x2a62b085370b95 0x1b3c54d8f4f14c9 0x196c111867f1b36 0x1dc4070835d1572) (w 0x845588993044e 0x27c42088335071e 0x28ac1f38a0f00a6 0xed41d38379046a)))) (q (q (q (w 0x2b0c00c80990112 0x29344a08abd00de 0xb2c01a40bb869e 0x1d4c6e9868100aa) (w 0x2ac44c9822706ce 0x104419a838f0042 0xf9c507805313e2 0xe9c1bc82351456)) (q (w 0x6404c8089076a 0x250455e806f1586 0x2a3201ac34f149a 0xd601a810b0176) (w 0x2ee08584951fa1 0x2a6c60381771e9d 0x5ec168844505f6 0xb453284af0cea))) (q (q (w 0xcfc6e987bb04d2 0x2a342fc87530eaa 0x8455880350176 0x89c1a78a4d1282) (w 0x6455e838f1326 0x240445183a706f2 0x20ac1cc82930736 0x8d4515841111ee)) (q (w 0x14c4f883350ee2 0x2241da83e7141e 0xb60378ac30132 0xa3446780e10151) (w 0x11bc042802d1a06 0xd405d8a8d0bf2 0x29344a080211562 0xe3c4c98227069e))))))) (q (q (q (q (q (q (w 0xe9c1bc8019157a 0x28ac20888fd10f6 0x14c4f88335046a 0x2241da83e7141e) (w 0x36e40378ac30132 0x2ac401a80bb151a 0xe3c4c982270042 0x28ac5078411066a)) (q (w 0xe9c11a83e706f2 0x6404c8089076a 0xd3c55e806f1586 0x14c4f88941149a) (w 0x1ab43098f628033 0x16bc2fe856c8043 0x3d8c71a402d8a8e 0x1dc41e3866114ca))) (q (q (w 0x188c3ed40358bd6 0xada029c53f02aa 0xcdc0fe81e904da 0x1be10386510532) (w 0xc42b38d6f1ce5 0x1845a38c1d1c06 0x57425586c91572 0x6425e40899536)) (q (w 0x2b1204cc8ed0ed6 0x6e453040a9884a 0x16c405c8aaf1ec6 0x8a05dcab31562) (w 0x2dd401140c19a22 0x10b419d826481e3 0x4d663b8a608267 0x1e743c08ab10a42)))) (q (q (q (w 0x116c17d8aaf19ba 0x2e7438a82f511f2 0x4cc1fa83790be6 0x14d45598771078e) (w 0x282099c42d1b2a 0x156c16d862708e2 0x14c31c8d750dba 0x217443d886f1146)) (q (w 0x240429085391156 0x1a9c47b88fd11fe 0x407c5448a951f8e 0x2abc66e90b314c2) (w 0x31dc57a8c550ec6 0x24dc5218ab10172 0x1dc409989eb066a 0x10c1bc85f3078e))) (q (q (w 0x8a021c023072a 0x16cc241405386ee 0x4ce707877c8143 0x2943b883331af1) (w 0x5763c9802282a7 0x235a0afc2a90825 0x1bdc52586b5115e 0x24320b5c3d30f3e)) (q (w 0x8c223857717d6 0x6c4314177951a 0x5fe1f4837882f7 0x3aca0c4c3af06f1) (w 0x2bf46688a0b0396 0x6a62ba84b300c2 0x44c4ad8a790811 0x1c8c60684db16b2))))) (q (q (q (q (w 0x24c430a865909a2 0x1a9c55e860d0d62 0x122435c85708227 0xeca0d7ce990e16) (w 0x76c80e41cf855a 0xe446bf8a2b16aa 0xbc0d787551dea 0x12f42a9826b0476)) (q (w 0x1c2c49880230226 0x183455e86b10e46 0x154c5aa8f8e805f 0x283c48f8ef4835f) (w 0x1e740d780e111ce 0x12f456181f90dca 0xbc0f586b90226 0x1c2c74c80231262))) (q (q (w 0x183455e86b10e46 0xbc2d5813e805f 0x1c2c20486b909f2 0x1c8c24486a71d32) (w 0xbe3068abd0d62 0x1d5c70a81ef1ba9 0x1964498802f0a8e 0x2af430686b10912)) (q (w 0x44e5888022805f 0x23e42ce8dd50f95 0xd9c0138dd2827f 0x6941c140278522) (w 0x2f1a0d2c33b2132 0x8a0d7c34f0722 0x15e20eec09102be 0xc7c0c780bf02d2)))) (q (q (q (w 0x1d402d84a903a2 0x1aca03ac2670fe2 0x8c1af815f147e 0x36bc0d78075002e) (w 0xf3c1e583b5088e 0x1e3203ac3cd06f2 0x23ca0afc075076a 0x5c133815f039a)) (q (w 0xde403a8a0f0dc6 0x8c1e583b7079a 0x1d62cb8c68802f 0x27ca0afc715090d) (w 0xe2c4ef41698716 0x24e04980f8835f 0x3660988dfd01b1 0x138a07cc5af04a1))) (q (q (w 0x5dc50f41cd8d9e 0x2c605884fa83cb 0x8a0f3c1410031 0x196426841e99c62) (w 0x47619b811c83d7 0x6aa10bc5951ab1 0xef45f941ab8eaa 0x88e29d83448443)) (q (w 0x13b2119c6b709e1 0x1ad4224423b8d6e 0x3f62ba80fc84a3 0x10a212ec3f708a9) (w 0x16540c342658b26 0x99e23287e4830f 0xda203cc6e900f1 0x1aa411842698eb2)))))) (q (q (q (q (q (w 0xc602e80308463 0xea02ec6ab05b1 0x1cac393403b8ede 0x68626e81a084db) (w 0xe8213ec7490949 0xf1426c428d878a 0xaa621680228547 0x8a155c4270045)) (q (w 0x10f401142ad887e 0xb2e2178022858b 0x8a16cc4310045 0x5941bc40238876) (w 0x59e0b3837882cb 0xde20b0c16106f1 0x40c1bc416382c6 0x3ee07d83788207))) (q (q (w 0xde207ac0f506f1 0xff41bc42e587ea 0xc46201837885fb 0xde218fc3e306f1) (w 0x74c1bc432f87e2 0x7460e8837883a7 0xde20c6c18d06f1 0x62c1bc41018202)) (q (w 0x71e0e383788317 0xde219bc60106f1 0x10141bc43398c22 0x64e0c98378868b) (w 0xde20c8c19106f1 0x5d40b6418f831e 0x5be0ba816e82db 0x45203fc17500fd)))) (q (q (q (w 0x5d41fc411582ea 0xd7e0ba861e86bb 0xffa0f1c17503c5 0x35e4063417582ea) (w 0xd8e38a815c818f 0x2421b4c1630365 0x3a3c46b4377858a 0x5744af848c86f3)) (q (w 0xe9e2838a248743 0x2cba1d7c52f017d 0x149425b43b18742 0xd2408c811b0496) (w 0x17425182170dd6 0x95c40441198b2a 0x7e4108866f0dbe 0x15c080814c8237))) (q (q (w 0x176c1aa8e0680af 0x28b43c5878d0dca 0x26ec1058a190776 0x20e41d8897b05c2) (w 0x1a12125cc77076a 0x28621a4c6610762 0x20e4514800d1e0a 0x3b41a243558692)) (q (w 0x1b943a5878b04b2 0x1adc6618c610cda 0x27da1dbc4750416 0x17a437b83a50f6e) (w 0x35742ad8345065e 0x1d942d48a210a72 0x205443f8c5f0446 0x12c1db88b7116a))))) (q (q (q (q (w 0x148442d84bf0092 0x286423a82430b32 0xd241aa8a2d1e0a 0x1adc10588390496) (w 0x26ec5148a15123a 0x1261d8897b05c2 0xe9a025c0dd0759 0x14e420340498092)) (q (w 0x12e025875681bb 0x792024c3a10091 0x126024822395ea 0x121a121c69702b9) (w 0xcbe38a824b8536 0xd262ed83a902f9 0xa6c12582f10755 0x32c0be857286ab))) (q (q (w 0xd2e1a58b72874b 0xe9e2f985211e3d 0x28aa1dbc5fd16e5 0x74c22e40498092) (w 0x12f41fb8eaa8777 0x31741eb8bcc877b 0x13ca1e2c21101da 0x1c0c2f8806b08e6)) (q (w 0x264c77a84bc80d7 0x26004834c8793 0xd3650783bf0979 0x4c21dfc6071585) (w 0xf2e0a681450b46 0xf3616c82cb0121 0xf3e08682e508b9 0xf562d7810b11f5)))) (q (q (q (w 0xb521f1c05b0799 0x11ac2c542d588ea 0x42c00580150026 0x3c42005c5fd0b5e) (w 0xa3c47c40138ad2 0x6760fd819c802b 0x116a0fdd0771539 0x1724193428f8552)) (q (w 0x2b0a193c48708b6 0x2bd454743e795ea 0xfbe204866687d3 0x2af455886b514c9) (w 0x1a443ba8e9487e3 0x146c03543f59306 0x4ec0e88b8a80d7 0xfe615484868277))) (q (q (w 0x8c0c481630759 0xff60a08ab08047 0xdac2a8818b1c35 0x16d455843ff845a) (w 0xcfc1a088a507fe 0x1f4c2a844038206 0x6d435386af0e2a 0x148450b8c890f02)) (q (w 0x33742f58a61061a 0x20e45b182cf0172 0x1dc420181771562 0x8b41b583111566) (w 0x22943a9810304d6 0x27ac208833f0682 0xcf450483b90676 0xe3c4c6440387fa)))))))) (q (q (q (q (q (q (q (w 0x100e19d89eb0806 0x10163d185211bbd 0x4272203c7a31bbd 0x53411e8c85058a) (w 0xb14234441380ae 0x74409c8091099a 0x12c420385190826 0x27ac022869d0346)) (q (w 0x298478285bd071e 0x1b6c1b3898d080a 0x20e455783fd0772 0xd941888ab30ee2) (w 0x411450784030206 0x4e64c69059069e 0x74404882c502e1 0x33dc1308c8482e3))) (q (q (w 0x17941c0426194e2 0x18b40c580568773 0x2ac20c5cc7d0b66 0xc441b241398272) (w 0x4ec67b44059566 0x48453881a304ee 0xd9c7a0821d114a 0x8b410e88a48277)) (q (w 0x7c23880c6880f 0x28d43578299053a 0x2a542e6839901ba 0x21ec6458b271f8e) (w 0x14847dc8aa71056 0x104447b88fd0b32 0x101c4f58771066a 0x28241868f6514c2)))) (q (q (q (w 0xd9c09d8cdd0bd6 0x41141678b630172 0x24dc0bb8ab11072 0x10141e9826b069e) (w 0xff408184030272 0x3d048528ab0803f 0x40c09c801f16a6 0xa6c1c1401f8806)) (q (w 0x375c23480f8818f 0x312445241398216 0x2c5c090833b1e82 0x121c34286968277) (w 0x4ec19d83810ec6 0x20e40e0844b081e 0x2abc186801f07a2 0x298209dcab107fa))) (q (q (w 0x1d942f68fa70b7a 0x20e40e08af502ee 0x7c09d88431146 0x263209dcab1155e) (w 0x1d41c78a6116c6 0x17cc79b89011146 0x1d60e08aaf1566 0x103c2088545141d)) (q (w 0x1d942de8a611546 0x2a5403a8af502ee 0x7c1e8883918aa 0xff45588aaf061a) (w 0x20e200fc13b13d6 0x2ac4557801f0f46 0x1bf4159868a803f 0x28941fb81410f16))))) (q (q (q (q (w 0xacc1af4075803e 0x7c0298a248277 0x504021883882ef 0x7c51283df1412) (w 0xf32021c0751566 0x10c0bb42b38646 0x21bc0c281348087 0x10c4c68f3711fe)) (q (w 0x1d45598aaf0282 0x3a3c1be857c82ef 0x61429088d71cfa 0x4d42f580b90282) (w 0x1d943b185910d4e 0x10c4c68cdd1512 0x1d45598aaf0282 0x2ea09ac01f02ee))) (q (q (w 0xf1c477856f0bb6 0x127c3aa833f17a2 0x2c7c088836506d6 0x5040bb82e5026a) (w 0x1d4559801f144a 0x7e41c8043131a 0xf32021c1e11c79 0xaa40d240758642)) (q (w 0x1062d980408177 0x2b7a09ac1df0359 0x7c55840b5816a 0xe845978f1c803f) (w 0x5de00f81131562 0x12320d2c0f1141d 0x170422e41ad879a 0xfe638a83f886fb)))) (q (q (q (w 0xe1c02943fd8e66 0x1d8c1d08c5280a7 0x7c4e68ab10722 0x115a00fc177144a) (w 0x8140e9845d00ea 0xaac18f83aa80eb 0xaac18f845682ef 0x190a201c10d0757)) (q (w 0x21c0d644058b76 0x101e2e48b94810f 0x7c7b1847f059d 0x1096188878c8843) (w 0x12f441c8ac3070a 0xe440f384bc884f 0xb1457344298092 0x51c04887a90242))) (q (q (w 0x16e402b81831162 0x10cc5f18a6511fa 0x10b68028abd03aa 0x6c3b6842b00d9) (w 0x41cc2928de51022 0x2d04532442b88ea 0x176c2f185f50856 0xf4c1828207085a)) (q (w 0x8ec28c8a4d03aa 0x2af435b84b911ae 0x16bc324442ba00a 0x146421581e502fa) (w 0x1adc25c88d70476 0x7540248abd200a 0x20e408182ef1536 0x7c41c8f5b008a)))))) (q (q (q (q (q (w 0x10a40248391097a 0xbbe0248391084e 0x16419b83391389 0x264a215c97b1326) (w 0xbbc0ea842b080a 0x190c263848c85df 0x1824005440582ba 0x11d46f48f0e8017)) (q (w 0xee41d9442b8e02 0xe4425e43b98536 0x10aa217c049085b 0x7a215c5390b2a) (w 0x165482040218042 0x10c623a853920e6 0xbdc3998b950e19 0x168c0ae848d0e2a))) (q (q (w 0x236415d84311536 0x22d4458881510fe 0x1bdc1038cc3116e 0x24401c830a8863) (w 0xc2e2dc85c9172a 0x12c4458807b0255 0x1c541858a4f0daa 0x1bdc182804502ba)) (q (w 0x79c00f8839157a 0xe4202407b8b72 0xbd617a84868257 0xb7c29488710c55) (w 0x13bc6de8cc3149e 0x20544588067056e 0x34ec5f1890311fa 0xea43cf8e7d11ae)))) (q (q (q (w 0xf4418282070bf2 0x1ea1d4c6f70d6e 0x2b0c2188a6501fa 0x79400f86b70752) (w 0x641e883051ea2 0x124177842f1072 0xee200cc839157a 0x68c090817502de)) (q (w 0x42c19d80451b02 0x20e40858f51005a 0xbbc1c884bd0852 0x1ddc00c85af0092) (w 0x2e541798090805b 0x182c0228139058a 0x1b6c1f389f10216 0xe3c25e84291072))) (q (q (w 0x642d780490722 0x26a200cc37b005a 0x3d0a016c1d50206 0x38cc33483510ef2) (w 0x11d429c80a51946 0x2d4c005856c80f7 0x6c4589400b8216 0x85c1b986ea81fb)) (q (w 0x4be156812e8273 0x79c25e838b13cd 0x1e7c21981ae842f 0x204c2dd8b6300ee) (w 0x7540f384bd042e 0x79c25e81690b8e 0xe2c63289de80ef 0x1e7c3c288fd1162))))) (q (q (q (q (w 0x5a400b85f90de6 0x2d8c27086c700ee 0x79c25e88130b8a 0x62401181dc802f) (w 0x1de41c80008047 0x79400b816984d6 0x31540f38920802f 0x12400b857501be)) (q (w 0x277a00bc01f0032 0x1b1c1c589e700ba 0x8444098b6309c2 0x64c0b2862080bb) (w 0x24ba0b2c17f06d6 0x379409980c50426 0xcd43b88411154e 0x176c2fa8165141e))) (q (q (w 0x165421590bf1bc2 0x26a453283f108ea 0x7c38081d50206 0x20e44a0879f07a6) (w 0x2c4a0b2c75d0a72 0x62603085b91caa 0x193475d826d1911 0x90412986a70a2a)) (q (w 0x25419482890522 0x62455c8f350c42 0x1d7438089a9019a 0x16e441c8a9b13e2) (w 0x57c6e0409580c2 0x7c5f188ff10de 0x302424340cd8f3e 0x112c20780cd0d4e)))) (q (q (q (w 0x18404a81b5172a 0x299457788451162 0x10cc47b890311fa 0x27c40b285f917c6) (w 0x17425e88391536 0x7c00c830d0f3e 0x1e0a02ec04907a6 0x1742e340959b8a)) (q (w 0x20e4561405d8032 0x9ac03b805d019b 0x1d0c4fe405d8032 0x3a5c46740779982) (w 0x5962a8849d1ba6 0x18842d181d50206 0x6d40708164835f 0x21ec458844b1786))) (q (q (w 0x42cc48188fd108a 0xf4c2d181af0bf2 0x103c3cf830d0c42 0x1d442b5856282cb) (w 0x57c03b41af99fa 0xc343cf86b502ca 0xf4c3808cfd18aa 0x168c25981af08ea)) (q (w 0x6dc53f40778b8e 0x103c346844b037a 0x1c5413684870942 0x21bc3348dc108f6) (w 0x23fc57788451162 0x322447b890311fa 0xc343cf86a92166 0x7c32683d30e02))))))) (q (q (q (q (q (q (w 0x1d6c01685c70bf2 0x1dc532808900c2 0x27c45618813097a 0x37c62a8049003e) (w 0x1742d180190aea 0x15ea00bc1e5002e 0xb60b481e71072 0x12202ec5a30255)) (q (w 0x2b42016c019005a 0x2dfc5b483070bee 0x165423a853915ba 0x2e5401c8a7480ef) (w 0x57438a85c90e66 0xfc409c807711ae 0xc3400f86f714ca 0xe2c3bb84271282))) (q (q (w 0x27c42e3802d1536 0x79441c826b0002 0x1de00c80170092 0x5741858bb101f9) (w 0x123207ec839091a 0x3aea095c15d05ee 0x90438a8375104a 0x45c0d8858f090e)) (q (w 0xca44d48b1306c2 0x171c00f8b950122 0x29c01680191072 0x104403b80fd0256) (w 0x3aac1f58a0f066a 0x2a6c3ae838b097a 0x20e4135800113e2 0x17400c80170092)))) (q (q (q (w 0x12f200bc0171072 0x20e400088130016 0x5c00c826b0b5e 0x5e1c689928017) (w 0x21a00cc0750015 0x24bc03d402d8b3e 0x39c2f185f500bb 0x16542158de501de)) (q (w 0xb3c4c48d4d20e6 0xf64108838d1216 0x390c47487710e02 0x315420184e1141e) (w 0x7c25e800b0842 0x1e0c2aa898680ef 0x208447e838d1eaa 0x22b445b88b11156))) (q (q (w 0x2ab4507866b0ee2 0x2c78284030c9a 0xf641988211014a 0x1dc00f8701097a) (w 0x5c25e8019054e 0x2d41e54077897a 0x4d422b86a5168a 0x434081836b079e)) (q (w 0xc2455e407b85ca 0xdb403d8076810f 0x20a03bc0190016 0x178c3db88ab0102) (w 0x1e0c07785550ab2 0x21fc47e8f550a2e 0x22c40a98821102a 0x330c45688b7116a))))) (q (q (q (q (w 0xf6410880a508ea 0x1dc419983090e02 0x283c00f8a65157a 0xc203dc00b0806) (w 0x2b9c04886d50962 0xe04092812105ce 0x16e402b8f330706 0x434147807b005a)) (q (w 0x2c1548a8d1326 0x12f441c8ac313e2 0x72200cc0770032 0x641a782e50176) (w 0x12f200cc00b00ee 0x13147d4402d802e 0xe94324812d09ea 0x5f408685af0196))) (q (q (w 0x12f200cc0190016 0xaf45454031871a 0x1adc379827080ef 0x20615e807b8416) (w 0x20e153811313e5 0x7c25e807b1579 0xaac29e40b59326 0x1eb407285108177)) (q (w 0x106c4328419038a 0x2ae40c1411d823a 0xcec84c891704be 0x2994207811d13e2) (w 0x19c423d8475051a 0x22c4033807d07f6 0x20ac3e0881510f6 0x3b0c47b890311fa)))) (q (q (q (w 0x2ec50787710f06 0xf740ef8021194a 0x7c0f382070e02 0x2504526800b088e) (w 0x2b0c54680b50bf2 0x19e00c88391326 0x79c016407d8b5a 0x1f40058d6b00fa)) (q (w 0x19c423780f8805b 0x1c041038b7f0692 0x2ee1e68326816b 0x23402084bb0261) (w 0x1060ef85af1472 0x9d402082470175 0x11c05a8807010e 0x42c36d8021029a))) (q (q (w 0x81c1b68017097a 0x2c0ef801f1326 0x640058d6b0b5e 0xb403e8ac300ce) (w 0x861ef87ae8033 0x29344a082d514c9 0x7642d785bb151a 0x16440ec402d8312)) (q (w 0x16ec0ec404183c2 0x12341e688eb03c2 0x1a6423b40678226 0x2f54085859b06ba) (w 0x22c45e189c3151a 0x6343c188fd10f6 0x3842e38f750bb6 0xb2c2d1849d0c82)))))) (q (q (q (q (q (w 0x16c1558a0f0ee2 0xb645058443076a 0x19c1e680a714ca 0x1f600f800b0032) (w 0x379407780e700b9 0x17d42e383f120e6 0x12f404a82110bc6 0x250410283cf0e02)) (q (w 0x283c3b882d91416 0x14e41da800b0556 0x17600f8a6508ea 0x12f404a87010469) (w 0x11d402e802d0bf2 0x7642d78a8d0a72 0x299403e8a9b0082 0x422180a7076a))) (q (q (w 0x282c135801f00ce 0xf340f0801905b2 0x2c1558a0f0ee2 0x5b42ec4019891a) (w 0x17f42a383b7019e 0x6600c80cc805b 0x6201cc0391691 0x78422e83211e1a)) (q (w 0x2c220800b079a 0x12f441c8bd28083 0xaa400c804107ee 0x1102020c48d0016) (w 0x2992021c043079a 0x20745708a8101fa 0x171c076827b05c6 0x114202ec2111072)))) (q (q (q (w 0xef402e8a8d0b5e 0x77c082883904d6 0xa8402182fd141e 0x6400f800b0082) (w 0x16f449389de8017 0x1d9410380c3071e 0x40f40f380590033 0x2c00f8c790092)) (q (w 0x8cc061404183ca 0x189472d40438e2a 0x1eb43e8873f02b6 0x18ac46588c911a6) (w 0x1767bb8c170466 0x3c1406184211246 0x356c47f886f1202 0x22c447b806f0d2a))) (q (q (w 0xadc14b829d11fa 0x17ac5f18903102a 0x8241e98701060a 0x81c00587a10ee2) (w 0x1adc02e4067803e 0x356c47f886f1202 0x23f445888f700de 0x205415b8297053a)) (q (w 0x1e842f58be31206 0x81c1e98701060a 0x283c03389410186 0x10c10386950496) (w 0x21bc38088fd1162 0x1e842f58be311fe 0x10b40f2801f0016 0x17602080490852))))) (q (q (q (q (w 0x19e0488c85017d 0x388c46d817500ad 0x19c16282f904b6 0xaec15b80650526) (w 0x8ec28c824b0fba 0x22dc458881511b2 0x3c141188a4f0e2a 0x1bdc4df8a670b7a)) (q (w 0x1b6c75180c3064a 0x81c02e8ac3008a 0x2c2168429060a 0x104024801f03ca) (w 0x1f61f68c7a80af 0x314409782c5034d 0x21e0948eb504fe 0x164c29c835300f9))) (q (q (w 0x23f445880871312 0x23d45e385bd052a 0x16403982cf05a6 0x15c4ca80010f42) (w 0x79400580410092 0xb8400c81408083 0x2c00f8c791ea2 0x744011401983ca)) (q (w 0x103c13281fa8047 0x147c22584151002 0x8ec60b87dd141e 0x211445188d90496) (w 0x22c438a87170e36 0x293c11888b7116a 0x1bdc4df8a671e0a 0x2b0c75180c30d6e)))) (q (q (q (w 0x81c02e894514a2 0x12421681e7060a 0x7c0f2800b0032 0x40f200cc041036a) (w 0x15e4bd8c7900b2 0x7a40118bf11311 0x80c18940238686 0x2ab47608221062e)) (q (w 0x283a02ec01f0c9a 0x3c14791805d0046 0x23f4577887b1162 0xb4c47a829511ee) (w 0x12f45e38001059e 0x242c4be800b003e 0x1640004023932a 0x644bd80570046))) (q (q (w 0x3cda00cc1e50082 0x3844458817f11fa 0x277c5a190431ab6 0x81c38089ef02d6) (w 0x3d441c784290286 0x2c3d0801f0032 0x5ba011c42f0092 0x92c1d9869b09ae)) (q (w 0x22c415b8d5b0526 0x2f8c48188fd102a 0xa6c0bf83810be6 0x1c04182833b0f42) (w 0x165c29187b68083 0x292c54c8057896a 0x13c8548cc080bb 0x427c0c8407d94c6))))))))) (q (q (q (q (q (q (q (q (w 0x16cc20940878ae2 0x1f42ed805c811b 0x1cf4237801d010e 0x3d8c65884ef0ce2) (w 0x1a5414e8297011a 0x22c443788a3056e 0x5c40328883102a 0x240c47e88ff1202)) (q (w 0x23b48218f5311ee 0x10450781750ee2 0x79c18287010db6 0x2c3d0801f0aa6) (w 0x1246c48d81008a 0x375c0fc833b1c6e 0x10bc01180190216 0x1061c789f28047))) (q (q (w 0x8f40e883772139 0x375c19d818b011a 0x176c02b405d8216 0x19c42778191003a) (w 0x18c05582bb1f2e 0x20545bf88a3004a 0x235c46f814d1106 0x292c0b888d511c2)) (q (w 0x5cc02e8a671c86 0x29441a5817f141e 0x3a8c2da8207060a 0x1a9c36d8143076a) (w 0x2b0c55f86f71656 0x1046eb80450676 0x76085801f0016 0x78c0b7808f039d)))) (q (q (q (w 0x942b7814d0a8e 0x108c84e823d17a2 0x68c592801d02ea 0x10419d80451bae) (w 0x2b0c0a185b50db6 0x10b4085800b03ce 0x7601180190092 0x7400c8af51325)) (q (w 0x10a41888f0c8033 0x79200ec019085e 0x10947c68023807e 0x4ec3c6403f8eee) (w 0x30d2020c6fd0f16 0x1ee411940578b4e 0x5742468715081e 0x741e881c1060a))) (q (q (w 0x10a400f80490f46 0x1ddc011401d8016 0x6400e800b085e 0x8c57a8abc8047) (w 0x16343c6401d803a 0x2602011c3450f16 0x164039820d18ee 0x7c1118023059e)) (q (w 0x264c4bd80190016 0x6541114019803a 0xb3c00c8c771302 0x7c4c9805900e6) (w 0x6600e897b0016 0x9ac15f889713bd 0x23f43a18c8c803b 0x2d9a011c7851dfe))))) (q (q (q (q (w 0x299a02ec7a10be6 0x71c048406396c6 0x189c608407383a2 0x3d4467407d8336) (w 0xe2c02440878202 0x79c047c4bd011b 0x30c447790288157 0x9ac1d882be816b)) (q (w 0x31ba055c0ab0032 0xf841a1829b06aa 0x2ee00c80ab0016 0x14e4326831700c5) (w 0x283c1f080df165e 0x79400f81950176 0x12f404682bf0092 0x64135800b0156))) (q (q (w 0x2ac1f0800a80c7 0xcbc11840bb8032 0x2ec1a1829b18de 0x1243d1806303e6) (w 0x12f4046801f0422 0x18e00c800b0156 0x1dbc15d817b0e71 0x3b8c04e881511b2)) (q (w 0x28c445b88b10e2e 0x1aa4791823114ce 0x1e8c6628b63178a 0x18c108830d0dee) (w 0x18dc25e808d057e 0x64135800b003e 0x1f72031c0490156 0x223a046c3b51bb2)))) (q (q (q (w 0x63a05dcb6316c2 0x2e240a781b500ca 0x17ac3b88aa7180e 0x104419a80bb1586) (w 0x8744938dd9141e 0x1e8c1b581f9045a 0x79418686f70016 0x64081808d003e)) (q (w 0x2fe055804900c6 0x3f2429c847b0925 0x2bf414b829d1602 0x27fc1cc85910b52) (w 0x70c41588831146 0x301c47b89011dc6 0x248c51882950ee2 0x1e8c4938a670922))) (q (q (w 0x10441b6830d0dee 0x199409940cd866a 0x2bf47e4853901ba 0x21ec0da85510b52) (w 0x1dc447e8c07111e 0x1e8c14a85eb001a 0x7e47f9833506da 0x70c3e3804c819f)) (q (w 0x2b542258db71172 0x238446b884516fe 0x11d4525852113f2 0x294453385990d6a) (w 0x84c1b3833f019e 0x1e8c5b180cd03f2 0x23400f830d0dee 0x93a026c41104d6)))))) (q (q (q (q (q (w 0x3ac1ba88030c9a 0x2bf408b85a50eba 0x5340a282970532 0x70c0dd80610732) (w 0x2994411882b036a 0x1dc447b88fd180e 0x250404c85eb001a 0x104419a804d1586)) (q (w 0x23405f817f141e 0x1e8c00c826b0206 0x2ac18686f70016 0x7c0f280630092) (w 0x2fe0a18fc4809b 0x2d8c85283ff0b05 0x640888b530b6a 0x292c2828a64819b))) (q (q (w 0x23fc50b886f036a 0x33456180990ee2 0x2fc0bf8a0f0822 0x12400587a30032) (w 0x444055801f0dee 0x3fba026c063009a 0x355459740cf9b02 0x343b889df1bae)) (q (w 0x299c8468dd681d7 0x5fc50780eb13e6 0x33404681e5019e 0x2ac00f810316c6) (w 0xafc024800b0f46 0x18c00c826b009a 0x18e1208374809b 0x13600c804d0b8d)))) (q (q (q (w 0xafc59783630e41 0x1e8c00f84bd011e 0x9ac167830d0016 0x124046c0ab0032) (w 0x8b449380ba811f 0x2dec1b581e503f2 0x7c08180bf1f8a 0x23c01f83110092)) (q (w 0x13405580190016 0x1362e38018807f 0x1c5c28880e507e9 0x84c69d82d708f6) (w 0x1aa456586690402 0x17b437b864d1c76 0x20ec577882b066a 0x21bc41e8b7f0fda))) (q (q (w 0xf44208844b1082 0x23e18681c10f46 0x130c23e8ad70545 0x9940df861b058e) (w 0xe8c29c807d01ba 0x228c04780890eba 0x210c441880f15ba 0x1044225883b107a)) (q (w 0x3f141f58a0f066a 0x2d8c15f8a4d1282 0x70413585530bda 0x1e8c00f86f707a2) (w 0x3e8c539407d861a 0x42c57a85d70177 0x18403e81e516aa 0x2c0468019007e))))) (q (q (q (q (w 0x299203ec0ab009a 0x23ca066c3f11aa6 0xcec07b81370fe6 0x9e453888f2819f) (w 0x3d040678dd7043a 0x28c404789df0676 0x1aa45078d531246 0x2cbc3b187650cbe)) (q (w 0x6401f800b019a 0xc3400f86f7011a 0x23e03e80ab009a 0x29945078411114d) (w 0x42c57a87df057e 0xc3403e808f03ca 0x9ac00f804d0f46 0xf4400581c10032))) (q (q (w 0x1f6046803f0156 0x804189876f0265 0x1aa476086691672 0x112a047c6f70c9a) (w 0x17448188450b86 0x70400c8b631586 0x1bdc03e803f07a2 0xc3400587a3003e)) (q (w 0x2b0a026c0ab009a 0x3361f88a651c5a 0x1d6c1b78417011d 0x37a047c30d0f46) (w 0x1c6c04789df0432 0x21bc451844b1a76 0x147c57788451162 0x23f447f89010a4e)))) (q (q (q (w 0x1e464488f71206 0x299c4918a3100ba 0xf440e086a91aa6 0x17b418687a30dee) (w 0x21540ba405d965e 0x1740f280bf0b6a 0x1bdc3d1830d019a 0x7c03e804d0b8e)) (q (w 0x2ac1e8800b0032 0x66024808d007e 0xfe15c8179073d 0xe645e5847909a5) (w 0x16043a285410c62 0x9a41b983710afe 0x19342518285066a 0x2bbc64188831056))) (q (q (w 0xb8c1d58a0e809b 0x5340708103097a 0xeea02ec1d30b22 0x74c17e84570566) (w 0x1f61ec829480f3 0x38403e85051519 0xf64458809d11fa 0x1e7437b82111e46)) (q (w 0x12f41728fc4811b 0xb3c5b18ac3011a 0x23603c826b03a6 0x2ea047c0cb0a09) (w 0x3b45618a8d16aa 0x23f41ac8f3701c2 0xcc445b88b11042 0x18410883d71e46))))))) (q (q (q (q (q (q (w 0x145b189f1011a 0x841788486813b 0xc4c4998a0f0556 0x804237860f151a) (w 0x22c471d866903f2 0x3cdc47b88fd15de 0x27425e83bd1586 0x27c452689410eb6)) (q (w 0x2345b180050c9a 0x1aa437b800b0032 0x8600f826b059e 0x762046c3230359) (w 0x6204ec00503b6 0x45c03140ab9e2e 0xc601882dc80c7 0xc60188c7713e1))) (q (q (w 0x265457a807d130d 0x2bd44f240bb9326 0x640898030817f 0x31dc55e40318042) (w 0x6478b8030819f 0x283c38a80c08063 0x23f446c88ed0466 0x2b0c3ce8ec11162)) (q (w 0x2c4c982070062 0x1bdc00c8c770042 0x150a010c01f019e 0x18d42f787b1009a) (w 0x1e0c14e80c90bd6 0x23f41cc839b0ed6 0x22c43b8882b1266 0x4244507803b115a)))) (q (q (q (w 0xed418f840f0e02 0x1e41dd845b1586 0x1aac052864d03a6 0x6644c940318662) (w 0x13600c80790077 0x2e5c50583b50775 0x5340a580e1024e 0x12fc54e80470b52)) (q (w 0x148423a85990232 0x1f45338ac314a2 0x22d443086f70422 0x2bbc01e88b111fa) (w 0x2943268f23115a 0x32619881d30d52 0x33e53282511585 0x116c17d82870ed2))) (q (q (w 0x164402e805b079a 0xbec128405d83a6 0xf45328ac30062 0x29432688ad15de) (w 0x236402e845f0d52 0x3c8c45a88611162 0x283c155845a8063 0x1e74128876b05f6)) (q (w 0xc457a8a5b151e 0x236447e86f70192 0xc60e98f231162 0x27cc57a800d13c9) (w 0xc402ec2bf13be 0x2c02680bb000a 0x23f437b80210032 0xc600f8f231162))))) (q (q (q (q (w 0x14248318ecb0521 0x2a3453285910b2e 0x6448d81ac809b 0x9a412488dc8177) (w 0x2a6c064c4a304de 0x2c02680bb0b3a 0x299400f86a90c9a 0x23454680210da6)) (q (w 0x1934577803d0032 0x327a026c01f0d52 0x296c2c885a90192 0x2c0268af50eca) (w 0x1934577803d0042 0xafa01ec01f0d52 0x3b4071803d017e 0x275c171843901c2))) (q (q (w 0x29400282a1141e 0x22c445a8861115a 0xb3c018801f1e46 0x8401d8019097a) (w 0x2b0c62f83e88077 0xc479b803b14ce 0x22d4458887f11fa 0x2c00f82cf1e46)) (q (w 0xff2018c4bd0042 0x148445889f111b2 0x1bdc7918309071a 0x2c0cc8abd14ca) (w 0x9ac25e80210032 0xc600f80310d5a 0x1c0405c83d90045 0x2afc2f584750b32)))) (q (q (q (w 0xc2011caf51516 0x113a01dc0191e2e 0x2bf412281ed0a72 0x1d943ce80970052) (w 0xf65328a6715ea 0xb9422b82b308b9 0x17b40c3404d83a6 0x2bd462a8029153a)) (q (w 0x1612046c5211586 0x118c415806b1282 0x80410982b50e2e 0x238c47b88ff15ea) (w 0xa47718c8b1aea 0x343b88f370be6 0x1345bc808d0f3a 0x193404b8a0f066a))) (q (q (w 0x14843ad86a90dee 0x1402e875b007a 0xc401d82cf0c9a 0x7c00580190042) (w 0x16602c8992807b 0x2af2018c031007a 0x1ea445888d9030a 0x9ac3428a651586)) (q (w 0x2c010803b0062 0xbf47864021803e 0x13402c40318032 0x12ac7a581a88077) (w 0x154c2c98a9b007b 0x1842c880190016 0x17604e81ac809b 0x3e8c6ff406b8142)))))) (q (q (q (q (q (w 0x1b2401e408d8a12 0x299454d8afd00c2 0x2c2a983c50066 0x7c10880210032) (w 0x2d54035403d87ae 0x2a342ba808c80d7 0x64546806b00ba 0x1c08488f080bb)) (q (w 0x23c42b2893880d7 0x8411f801103de 0x3645ed401180d6 0xa2412986931baa) (w 0x16c035840b0022 0xb641e68a0b03b6 0x12342ce80210032 0x2cbc01e8a8d00ba))) (q (q (w 0xdb425e83330042 0x26041e289868023 0x1764c982dd15ea 0x14597801113e1) (w 0x2c00f833300ba 0x640188021097a 0x115c28581f48023 0xa841f28b9b0182)) (q (w 0x640088a0f0556 0x2d1c2538b6e8023 0x1ed40a6843510ae 0x184364804d0ab6) (w 0x29943a4864f0ca2 0xb3c3ce800d0aae 0x3bc47b88fd10f6 0x334c3c180e101ce)))) (q (q (q (w 0x84405280210ee2 0x7c3808941149a 0x17ac15f833107b2 0x2a202ecac30016) (w 0x74c02e8a0f063e 0x106c1cb405d8032 0x234c079873f02ae 0x19ac23c862b0ca2)) (q (w 0x20ac45882b11ad2 0x23dc47e82ff061e 0x1dc404c8e711aea 0xcb41ac8941149a) (w 0xcc41ec82110e02 0x58c2ed819280d7 0x114c17d8a0b1912 0x1ac50782ab063e))) (q (q (w 0xfc416785210f3a 0x2a34065808f14ca 0x6400581d300ba 0x7c38082bf0042) (w 0x4425e8ac307b2 0xb4a02ec021165e 0x1ae0058af51e0a 0x8402e808d9326)) (q (w 0x282c00a405d8022 0x1b245aa85051c06 0x1944001408f80c2 0x19ac17f872f0007) (w 0xfc406685211ad2 0x3a4071808f14ca 0x22c4437835901c2 0x240c47e88ff1042))))) (q (q (q (q (w 0x2a341678f370f3a 0xafc3808331007a 0x2c52689411586 0x7c10880210032) (w 0x1740108b2f07ae 0x4404684bd0022 0x214473440118042 0x37468e81a1086a)) (q (w 0x22c03783a30a72 0x220c40a887b1162 0x240c47e89f11056 0x39c07784b311ee) (w 0x334c01a8783071a 0x74c05285530bd6 0x1dc41ec87011282 0x188c06285d0806b))) (q (q (w 0x218c04580f30bbe 0x193c328801b0a42 0x322c77a88f70e92 0x2643928ded1712) (w 0x2af418486b70f3a 0x2c1ca8771006a 0x74c00882110042 0x1c044a08a4d0032)) (q (w 0xc456183d9003e 0xd600c81a5097a 0x27ca011c02314c5 0xe3446c873307f2) (w 0x299c2cc8ef90a42 0xf618486f7151e 0x296c03680e715c9 0x1484293851f1246)))) (q (q (q (w 0x322c23286510036 0x1dc44738ded1712 0x1bdc184803d0172 0x1084507834d0046) (w 0xd457a8f0501e2 0x84401080190016 0x44135801f097a 0x44c77a401b8062)) (q (w 0x8e00c8011097a 0x8441e2803314b9 0xccc1c682c107ae 0x315402083e5141e) (w 0x2c00f8af51e0a 0x6c00884bd0042 0xe9a018c0230032 0xd65478a5b0172))) (q (q (w 0x17b40768e0714cd 0x108437b80350102 0x2c57a8f0500ee 0x8440108019088e) (w 0x8c018826b003e 0x4625e80110036 0xec00c401b8156 0x106414640238022)) (q (w 0x6fc2fb84c304aa 0x224026875d0a72 0x154c0068a650d92 0x250452680110042) (w 0xcd43b885f3003e 0x21ec47b88831056 0x3cdc48088a311fa 0x17245ec40318016)))))))) (q (q (q (q (w 0x35464b848701c2 0xeb402685750a72 0x18415583df067a 0x299450786c90112) (w 0x7c2a9800d0062 0x6400280110042 0x2c79b88fd10f6 0x1e745978ac28063)) (q (w 0x219467d862a806b 0x148416b8d7505fe 0x23c53283f1019a 0x2a34415886f0216) (w 0x1dc419a88f711fe 0x2de45078f370062 0x25c4a082bf1586 0x8c00f86f7165e))) (q (q (w 0xe4c414888b104e 0x6c02c82cf006a 0x64223800b0042 0x52011c011069e) (w 0x1b2428288f90636 0x2af457a80c28063 0x2b0a00dc0110036 0x640108f051e2e)) (q (w 0x175440d40358022 0xac0a28197031e 0xdac19f823d004a 0x74c08183651bb2) (w 0x21fc06e402585ca 0x31842f68475116a 0x315457a8a9d0052 0x9478b8ac314ce)))) (w 0x9ac00c800b006a 0x6c37b8023040e 0x12c011003e 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644497448),(1,18445188629503991857520696295981891588),(2,12953510057),(4,6863008549520194814085),(5,1867872),(6,4612194980717128228937),(7,37782916756040582982565917),(8,15302295597),(9,995407681258299541),(10,70125113998057619821174886),(11,136350716583989),(12,1867968),(13,15301738541),(14,6715407569284432986166),(15,1867876),(16,15301664813),(17,15301189672),(18,15301836845),(19,614088384451918678184581955732),(20,14228562004),(22,66196658576709775656747037),(23,1117018615964311593),(24,7859218305039585149030),(25,240186664894157129163659837469),(27,1188989885118226436),(28,1139547058120073312),(31,3501625355282530543905063475485596065275813909),(33,7464550728164754504354391747043369),(34,824258248886706241),(36,1572928),(37,68312204969557683284172978),(39,11953868503918762827780),(40,118761215754336),(41,139101174308908),(43,9150553444993023254630),(49,93697912912762799110152242),(51,62871559003807550992007308),(53,9298280534812429959208),(56,2535568626940742411780187117355028),(57,11678261276),(58,12952371228),(59,954824697949102109),(60,139101174308892),(61,37783101282028115233939485),(62,940872212958202568835177291821),(63,918811848412078109),(65,1135013220244750389),(66,125906229469331),(67,136350314700828),(72,11678236816),(73,125908377215145),(74,2535603290470436162648534027894844),(79,17082694319008901463343662335585348654123272347654),(81,69218936178212807294337126),(82,974901),(83,13490069600),(87,12952485932),(88,14027391117),(90,9335043410326734798996),(96,15973490875),(99,102816619577494),(102,343045836549059907901232309350906036879389),(103,911200040391161446578359377968),(108,1017931175745011863),(110,12544222869869724082244),(120,1581243),(122,10000424988),(125,99515802738716),(127,8449568155845845475372),(129,12147925020),(134,106113677393948),(135,1031443076219551877),(136,117110136283164),(137,1581239),(138,7822230217109191819293),(141,70123933248770228957388837),(159,74961333875431539119300770),(164,9335083949869669720108),(169,1860055370077528117),(172,1031441424938508390),(174,238),(175,1556591),(176,87421577486364),(179,120406926319644),(186,9298023808194400591901),(187,869297544366473244),(191,103916399665180),(194,111225787599524400567001129),(199,6936696432327499284508),(200,8117288053044910587932),(201,8117414157133414563868),(203,8117414157133011845148),(204,1121521664963969127),(206,1031442525658095718),(209,972878136973901972),(213,8449559148646590742674),(214,1581200),(220,21270183513564994954152550458213113897),(223,871548477452536442068228349969),(230,8449626711988192583849),(233,12953329692),(234,10805313564),(235,1044961019443880069),(236,7969957310229684420753),(239,12953329760),(243,1482796),(245,1031434827734229094),(248,76170776163349484110921773),(254,13134568226422339739683),(269,92919806844972),(275,99517145063468),(276,125908175773859),(277,125905424130092),(281,111225898279995991528939561),(282,106115557138476),(283,8707894651364685422636),(289,15637733478),(294,8449563648397122256998),(297,92919941062758),(299,96218610196582),(300,17282012686477014447850929587883376660),(302,9335083931726855446630),(303,100616522457190),(304,60755274759205597813563494),(305,100067035119783),(307,262474119626695481120495026180),(313,70126147101307335890870436),(318,3991987215448883050388356179430819170743271428),(321,15237542090670196015154),(330,114852565058374337016012860),(333,12819325111),(335,1139536614437593184),(336,139101174456489),(340,12953575607),(341,12953575611),(343,102266259726381),(350,504449891805077533),(351,16643440680),(353,954863182198251561),(354,12819292335),(355,12544200349672429297683),(356,130304812916780),(358,3914970575181272789438627425878060),(359,917544),(360,8707655929794820931628),(363,911162558709718157058575278097),(364,12953575583),(365,111225898279994892218925103),(366,13490257960),(370,106115557138460),(372,1031439775671165030),(373,1062975420436734133),(374,1139516820744904867),(378,12752117927),(382,139101174472732),(385,70126147164337937719640196),(392,139100905971740),(393,487303126885849986572636982142785829486598),(394,158471136067117589551607054342),(396,139101174423596),(398,106114751733804),(402,105564995911725),(405,1031443074541592660),(411,121510732496924),(412,121509792972828),(430,9298010295745848385565),(431,8154442781860312129565),(433,111),(436,7010605009111549657116),(444,913638439231010768779729346580),(446,869298092914229292),(447,136900472635432),(450,139103052759068),(451,139101174472748),(452,1139516816181010533),(462,1139541013222342803),(464,103),(471,60755016410204726159802464),(479,1135043458021957677),(481,869297544701460524),(484,136351657132200),(486,12953575568),(490,1031441424804249696),(497,106115691257993),(499,16913178748),(503,76170886956408315099004973),(504,136354744303721),(505,139104127590444),(512,139100905971756),(515,131402444882016),(516,138554371571757),(518,139103053766684),(527,1139510222467006508),(545,106115489988704),(560,8707894651365021622436),(563,108312768168068),(579,1949886),(581,2596457951153642076658263593918500),(582,190),(585,1186378350422754708341137731275094258158468929740072621143587314335750),(587,9150616488240846373010),(588,954875284611965060),(589,1139547060536090805),(591,815232900709957660),(595,179227241021511),(597,118210990497894),(598,14362935495),(606,1474612),(608,1032480683002389265716452073501),(609,124825944788752548711850034),(618,70125667436419621632147552),(627,120407396073604),(628,100067035111527),(635,972887481413402720),(640,116561655931021),(642,959377232891216020),(643,16711983206),(646,1032480683002389265719606222889),(647,9150440845106398396518),(649,114912656949392),(654,139103590424620),(662,114912723607648),(663,114912455172192),(664,114912656949345),(665,136352328220727),(680,972877036657049733),(687,125908377215157),(707,8781695138456392818790),(708,12953542700),(720,138554371514413),(721,14564384864),(727,14564368480),(731,139104060285024),(732,14564270176),(735,9150562459341049888865),(740,16040452198),(741,125908175724707),(743,1031430429688086572),(744,124826092304153396034289690),(766,121510733455456),(767,139103053766752),(770,462822571269585475714954312591403477827669),(777,614079014686268613833479495709),(780,9335034389382376636596),(782,9298154428528259072097),(788,1927051767548320303795608844550148),(789,1648378493627318318),(793,1117018614622806197),(798,136352328122421),(801,120960775880800),(802,120960239009888),(805,1117018614287212722),(810,1139536611148349484),(812,15369789542),(840,2150123604822501335320604474130436),(847,1071984269831225446),(848,1071984269830963302),(863,136904835899494),(864,128108474212454),(865,128108473950310),(867,136904835407974),(868,128106594902118),(875,869299193835233324),(985,1769972933713297474),(986,15089733908562725355524),(989,1031448572972048517),(992,3547421),(993,8080435104440829116518),(994,3252489),(997,7969961809431265280148),(1015,1117018613012013202),(1021,170161456236170985723697901083265981628436),(1023,58337681405923517195878537),(1029,130871274849560556856459300),(1030,3219755),(1034,3547437),(1041,3383607),(1045,3383611),(1049,118761014427744),(1051,3350847),(1059,3187015),(1063,3187055),(1079,3481969),(1085,3449173),(1089,3383639),(1105,3514721),(1112,3449189),(1127,136350314676356),(1139,38690238400107759884599316),(1148,12953436321),(1161,1031442525658071142),(1168,136352328237236),(1170,8449401512213265809510),(1177,124826203092707527279206455),(1183,1062975419631042662),(1187,1139536613565079654),(1221,1044961022464073892),(1264,100617462005907),(1268,936854836707729548),(1285,106114751733918),(1287,1523770),(1306,12544200349122673844244),(1310,70126147164364328548991108),(1312,99517145047188),(1323,16644784332),(1361,2292152471272627305893066048929821),(1362,2292152471272627305893065981820957),(1372,136351589875861),(1380,136351521972279),(1389,864796144299327633),(1392,3481957),(1395,9150440845104250912870),(1399,3383655),(1401,124259512311955),(1402,2040021),(1404,279804977834523939713377796104),(1405,37782916774040687840886804),(1406,14563328072),(1409,106114550341728),(1418,1071982616738316390),(1424,3121521),(1429,16712007893),(1437,871547570758171728897123156000),(1444,139102986444981),(1450,14564270164),(1452,117112149655684),(1456,12617949331),(1457,16711753897),(1461,1062977070777794662),(1482,11678261344),(1496,10805829728),(1513,136351657033781),(1514,1044931881915932808),(1515,1031440325292630162),(1517,869287646882594961),(1528,12544222867120810532893),(1530,115461003173990),(1542,1117018613817319570),(1551,107599010140683813456879657),(1558,8560320698775009304709),(1566,1031433177661751398),(1567,8449401512213265662054),(1570,1032479775680835256241600561188),(1574,234990100538392385368650638242613601571246093445054476),(1575,1062975417483559014),(1583,102762421346442267177951261),(1586,13134568225872584286281),(1590,9335083931726721204393),(1595,2040009),(1602,110512596828297),(1604,2596457948433374528592112544874544),(1611,102763306790159455309414420),(1618,309517654655852345188011106340),(1622,316950433490362758519331454996),(1632,2596457951153642117196160751337520),(1640,1044945626281091236),(1647,103367511405016791560798230),(1659,824258248349737096),(1664,9298154428528259072029),(1687,1117018610058403901),(1691,12544200349672429494291),(1701,103366375415972),(1702,1121524407165583400),(1716,13134590746069945851940),(1722,2596457951153642117196160751501372),(1728,103366375415956),(1752,76473118411316372855619747),(1763,124259512262803),(1766,70126036357782601903415398),(1769,136351590015108),(1770,136353737359509),(1771,100617461989524),(1773,1031427680908771372),(1795,2190750330402161762012256058769428),(1796,1031432078150107238),(1804,1031427680908943508),(1808,990912328639078547),(1830,125906363785349),(1836,1071984266005733478),(1842,1139547057447927836),(1848,2596457951153642076648368861839408),(1854,2596457948433226900589728927948841),(1858,74961850393266205440122982),(1861,7221379652282700511306904238661652),(1865,981896881436541108),(1868,1139547061073256666),(1870,1139538264443166822),(1872,125908175700070),(1882,118757994446981),(1888,13134644792563942072356),(1891,21270183461566677158022136442858536980),(1901,13614273655877617418332),(1914,136351656091689),(1922,16711753830),(1932,8560320674582800539781),(1933,1135037411917013169),(1936,8560320680630114459781),(1945,136351724232836),(1947,14020088508101597437981),(1949,114852565058374337016070204),(1952,99517749076101),(1961,2596457951153199170125421045161996),(1964,8449599694786998206597),(1965,136352328237224),(1968,107599010140684363212816420),(1970,14020102025498623172653),(1973,136351522816065),(1974,136352328220840),(1979,107599010140682712871411717),(1985,139104060137653),(1987,139102986395829),(1996,107598567396306946577735716),(2001,139104865722581),(2009,74962108724270820861845650),(2018,136352059793577),(2027,11400502217102437416980),(2028,139104865657020),(2033,139104865722396),(2037,125908712857797),(2050,136348099911745),(2051,124258908037267),(2065,703179261901438377002587602964),(2068,14631403698),(2083,1603340847951945795),(2102,38690238323562511285583892),(2131,911162559152462532824600518697),(2137,114852675792884723244965917)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2478455 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1b4315884f0f91 0x22c415b8f77052e 0x240c47e864f102a 0x1dc47b2848b1ea6) (w 0x147c0608a0f078e 0x429c16b82330086 0xa42f5850d11ae 0x81c00880210032)) (q (w 0x8c18486b70dee 0x943ce801f0eee 0x3302014c01b0016 0x127c1e3877106c6) (w 0x6422380290222 0xc2435b86f70022 0x2c3ce801f0046 0x1072008c01b004a))) (q (q (w 0xdc312827506e2 0xa940aa839b0ba2 0x1f1440687b3106e 0x18ac46588c911a6) (w 0xb7c03487430e92 0x411c7cc8d6903fa 0x22c411982b70576 0x149c28f882b102a)) (q (w 0x23f440388d70a42 0x329464488f71206 0xf742f98f370982 0x2c012879d0022) (w 0x81c0108019088e 0xc2400f86b70dee 0x62008c0230036 0xdf200dc01100ea)))) (q (q (q (w 0x12342e482d911f2 0x264c16e819902ba 0x4400c838700a6 0xe2470389de8043) (w 0xaf41c689f118ee 0xc6422380ed0bda 0x12f401082c30416 0xc6400d800b003e)) (q (w 0x602010c0190022 0x1b9c168869100ca 0x13a463286e50dea 0x2b8414882890d8e) (w 0x7e410a82030f82 0x964440887d008e 0x1ad462f859915f2 0xc740028b6314ce))) (q (q (w 0x17b40768a51128a 0x283c04183c10666 0x274c5618abf0b12 0x7c00d8021151e) (w 0x8600880190016 0x641c38af51fb1 0x8601083e70022 0x79a011c6c919a1)) (q (w 0x2cc16640258022 0x117415583cd015a 0x89c18e82350dae 0x8601280208053) (w 0x16c14480630295 0x9622d840f079a 0xae35386a90235 0x2504326827d0ff5))))) (q (q (q (q (w 0x130a01acb630046 0x1da46a6869104fa 0x3a2c01a8a651246 0x6d40e590230056) (w 0xccc05285f3004a 0x32b457e8203042a 0x54c57788230ee2 0x21ec48187c111ee)) (q (w 0xf6c14a88fd1162 0x7e4002800d003a 0x3b43ce86f311ce 0x19a2002c2cf063a) (w 0x193435487fb0626 0x144c9890b00d6 0x80c57781531162 0xa5447388f711fa))) (q (q (w 0xccc16786f30f3a 0x1ddc00880190ee2 0xf6c00585f3003e 0x6405780ed0042) (w 0x86c6ea40058022 0xfc40118031001b 0x4418e801f0d52 0x34012401d8032)) (q (w 0xa22006c31d0a0a 0x8e76081f905ea 0xf3401186c90029 0x2d5400681db11f2) (w 0x36546831d00c2 0xe6c04d81510629 0x121c223840f079a 0x5616d872f0e2a)))) (q (q (q (w 0x3453280cf0a42 0x250415f8a8d003a 0x20ac411879d0eee 0x21bc47e88b111ee) (w 0x7c3798f3b11fe 0x64008800b0be6 0x39c2006c0210ee2 0x296c35a8521002a)) (q (w 0x3457a8b631256 0x21bc47b882b0f3a 0x7c3798f3b11fe 0x64008800b0be6) (w 0xa006c0210ee2 0x2bec6b4866b01d2 0x1bcc57d80e30de6 0x294199800c8007))) (q (q (w 0x64057802107b6 0xdfc4c9400d8022 0x12f400282cf001a 0x2bd403b40058036) (w 0x6c00c8447157a 0xc6ba400d897a 0x299406685210602 0x1d0c60f90470eee)) (q (w 0x1e1447e88b10cd6 0x2c3ce85f307b6 0x1adc01086f30416 0xa00ac941003e) (w 0x147c001cd7505b6 0x283c00a84b3009e 0x3bd43da83c3109a 0x1ec00880191282)))))) (q (q (q (q (q (w 0x38c0748c4511ae 0x3d8460f904700e2 0x22c4335874303fa 0x17cc1ed878511fa) (w 0x1bcc105800b0f3a 0x5600f86b70042 0x280c52d85210005 0x2bd478285891256)) (q (w 0x307c3358743002a 0x23f446b88b1208e 0x1e7403d8785188a 0xf6c00686b70de6) (w 0x64005801b0be6 0x12f410580210022 0x440f38005003e 0x165429c80948007))) (q (q (w 0x1e342068618800b 0x3633080028017 0xc7414883e308b5 0x4600186c30456) (w 0x56001865908c1 0x8bc0428a410605 0x42c32c86c3185a 0x2d8424b40198006)) (q (w 0x8d46ed401b8006 0x17cc73e401d8006 0xefc29082e50f3a 0x264c00d802f157a) (w 0x742af863314ca 0x1d5a00ec0030216 0x8941958b5906b6 0x741ea85af0472)))) (q (q (q (w 0x12f432c85530032 0x647ad401d8006 0x6656184bd003a 0xa00ec4850005) (w 0x3435e401f845e 0x8e34180028043 0xa012c6810005 0x19e4001402b8cf6)) (q (w 0xc62478002805f 0xa01ac7070005 0x87c0014037844a 0xf633f80028077) (w 0xa020cc2d0005 0x3864001404398da 0x1366d88002808f 0xa027cf190005))) (q (q (w 0x30fc00140539d32 0x1767f5800280b3 0xa031c10f0005 0x3034001406b947a) (w 0x1be742800280db 0xa038cd2f0005 0x3c8400140759f66 0x1ee5eb800280ef)) (q (w 0xa040ce090005 0x249400140838d7e 0x22e48980028113 0xa046c0a30005) (w 0x30f4001408f8d82 0x25e49f8002812b 0xa04cce9d0005 0x2dac001409b84e6))))) (q (q (q (q (w 0x28632c8002813b 0xa051cc4f0005 0x1b0c00140a9962a 0x2b64a380028157) (w 0xa057c98b0005 0x75c00140b39c9a 0x2ee3dd80028173 0xa05fc5070005)) (q (w 0x21400140c1849a 0x30e1758002810b 0xa062cea10005 0x6ac00140c983e2) (w 0x33611480028197 0xa067c7ef0005 0x7ac00140d5873a 0x38e2e7800281bf))) (q (q (w 0xa072c1cd0005 0x126c00140e7846e 0x3ae28e800281d3 0xa077c6550005) (w 0x8ac00140f387e6 0x3e60a4800281ef 0x99a07ec5cb0005 0x9740014101801a)) (q (w 0x24e0498002820b 0xa087c1590005 0x3404f40ff81fe 0x27e3028002801b) (w 0xa088cf590005 0xa7c00141198c66 0x47632580028237 0xa092c3ef0005)))) (q (q (q (w 0x674001412985d2 0xdc5ac81288007 0x12f408580b31bae 0xc420440198032) (w 0x6605f80188063 0xf2095c1670321 0xc401e412d80ba 0xc605580a10146)) (q (w 0x1e442338569083d 0x3e4079840101fe 0x4a2073c0f301ce 0xd481440c38186) (w 0x36c06b81b281e7 0xf3404888f909ce 0x16c12b82530eae 0x4b4148828b0a8e))) (q (q (w 0x2ac02080f7063a 0x17f432140d78142 0x33403184e681b7 0x2f4a031c54715e6) (w 0x641a7853301ae 0x95c09f40cd93e2 0x1a7c3508e59095a 0x35e05580930142)) (q (w 0x25413b90070289 0x4fc6ea8b59095a 0x172401d80cf11f2 0x10404980d70062) (w 0x641c689930156 0x641a785330142 0x2a2018c0cd13e2 0x3ccc28740a984ae))))))) (q (q (q (q (q (q (w 0x35e0898030819b 0x43c06b863d0031 0xc607580198062 0x3bc05080e71ed5) (w 0xc600c80310092 0x1fc29889e90359 0x2ac02080790132 0x6401880a10126)) (q (w 0x10608481108063 0x31407e811109cd 0x2842a386031b8e 0xd400a40498216) (w 0x15c405a854900f6 0x56024805d0216 0x18c5d8802d03a9 0xb62d7811b01b6))) (q (q (w 0x3141a3804109cd 0x1062a3860317ea 0x10419d80f30185 0xc429940418032) (w 0x12f44f8801713e2 0x647d180148063 0x54018802c802b 0x3db200ac0190142)) (q (w 0x5408780410226 0x540418b2a802b 0x12ac6e68096802b 0x2200cc0a1011e) (w 0x1f0c02c4007800e 0x162004c0ab0172 0x7c051402d84a6 0x282c09381448063)))) (q (q (q (w 0x41c05c80550b7e 0x23e4233855101be 0x7c12b8253007a 0x5405080c1010a) (w 0x13c23380808083 0xbb4023801f0682 0x10e1fb80ab0086 0xda2023c6fb00f9)) (q (w 0xaac2298a0b024e 0x1724054404983a6 0x13c47c8010809f 0x36416c848c80ab) (w 0x34406980c480b3 0x18402c8145022a 0x5405080bb0006 0x2a02ec04f11f2))) (q (q (w 0x174005c2fd01e2 0x18e2d0803c80bb 0x13fc0818f1b06d5 0xb2203cc0a1007a) (w 0x3d0404d833d02ea 0x119c06f80b900f2 0x54060808504a6 0x28400f803d0062)) (q (w 0x8439740798156 0x211c38a85191186 0x1284253869f099e 0x3840a2811719be) (w 0x164c06e8c9708de 0xc0308a9b0a72 0x2a342f580a10966 0x1e74055826b002a))))) (q (q (q (q (w 0x63c2ea81968007 0x139420480230a02 0x8e057861c8043 0x65c0a780651899) (w 0x8401140618326 0xf3414084528043 0x33c0918bdb028a 0x3841ab80610042)) (q (w 0x23dc41586fb07b2 0x2a340238903102a 0x1245078771157a 0x7fc31440219586) (w 0x3b1c011d06d041e 0x29344a085750042 0x23f443d8d3707b2 0x148431c8b3b033e))) (q (q (w 0x29942cc879d0bd6 0x2a3402389011146 0x532010cac3157a 0x76407083cd0ffe) (w 0x12b42df8a35012a 0x2ac2f580211536 0xc53289f10662 0x23f443d88ff10de)) (q (w 0x2a3402388f71106 0x23e402a86fb002a 0x12f40528abd009e 0x5840d940219586) (w 0x233c024c3cd0122 0x2e402d813d04a6 0x23e405582910112 0x57c39a405b809e)))) (q (q (q (w 0x122030c2fb089a 0x16c067812317b6 0x12602788f90f96 0x94c048811f119d) (w 0x16fc04a81d9028e 0x23e400a8049095a 0x12605580b9009e 0x12407a802d010d)) (q (w 0x1e74290802100c2 0x23fc437800314ca 0x23dc44188fd10f6 0x29402788f90df6) (w 0x545468055008e 0x8625e8ac3157a 0x3b40078bf10045 0x2cec31c819f0042))) (q (q (w 0x29942cc85211a6e 0x21ec43788a30006 0x23f447f89011106 0xf6402386fb11ee) (w 0x2af43ce88f900aa 0x250425e80a5009e 0x2a3456185eb149a 0xe0558041002a)) (q (w 0x1bec76d400f8792 0x98c0454021830a 0x28415581770096 0xdc0314023802a) (w 0x23c050808d0032 0x32b407083648033 0x8c50783bf0ee2 0x1e7406f8dd305ca)))))) (q (q (q (q (q (w 0x79c00c8a9b157a 0x2a34001800f1586 0xb7c2494023802a 0x7e428f8283007e) (w 0x322439883350ee2 0x325c0df8a0f013e 0x21bc45181190c26 0x20ac441881510f6)) (q (w 0x240c47e88ff1202 0x8c1ee90b311ee 0x2a6c29c85930eba 0xc243ce86fb0032) (w 0x23c06f8dd3157a 0x29344a080a10966 0x5454685eb13e2 0xc00781e71326))) (q (q (w 0x3841bc40199586 0x32c3ce81850df6 0x1d5c025854d157a 0x17ac050833d0556) (w 0xed400a8a8d0b32 0x14843b88e7d141e 0x2af43ce80210d76 0x3c0f3801914ca)) (q (w 0x2b0c2f580031326 0x2484001c015151a 0x1a9c0dc8abc801f 0x6600a8a8d0bd6) (w 0xc00780791eb5 0x3e2a580c48007 0x7e42378fd706b1 0x8605580a3013a)))) (q (q (q (w 0x27c41c5805d1455 0x12f400b84bd0006 0x2c299402393e2 0x28aa005c00313e2) (w 0x12f44f8838b0542 0x1fc4f4402d8006 0x3c2468007079a 0x7e4035400781de)) (q (w 0x16fc02c80331d6a 0x28447c80071536 0x14c4029804f0156 0xf5c0768021006a) (w 0x17b4532859901de 0x2a344f883310016 0x8c00184bd002a 0x5c4f88533005a))) (q (q (w 0x3f14003c9f1097a 0x3d6c7f18b488017 0x1c00183110016 0x299406f88ce801f) (w 0x10440608aa504a6 0xfac1868dc7141e 0x2c55e8a2b00a6 0x28407780430062)) (q (w 0xc4f88015151a 0xd7a005c00f000e 0x3a47ad400f8ba6 0xe00180070016) (w 0xa2003c10d0c85 0x7c01e84ff024a 0x2e01880ab0142 0x2dc0a680130191))))) (q (q (q (q (w 0x13dc41980510c86 0xbf43c640138b46 0xec0264021870a 0x1fc02f83ae8047) (w 0x388406240298176 0x17fc03b84e70a9e 0x282c01480231d26 0x3c424682d9079a)) (q (w 0x2ac02780991606 0x8407580150142 0x8e01a85b68043 0xcf47c385ff01e5) (w 0xb66e380d48053 0x572014c0291f05 0xce2ff8643080e 0x6a01ac33914ad))) (q (q (w 0x295a00dc2e50206 0xc24683cd0a5a 0xcdc32140378c8a 0xec01a80068077) (w 0x1e00181df0b72 0x2f5400480870255 0xf3405b80bd0156 0x77c19b8645091a)) (q (w 0x191405880170006 0x77c25e89f1066e 0xda003c0070006 0xc0ef80098006) (w 0xc0038035000e 0xd605381ac800f 0x44505835d0885 0x5c16c82ab03be)))) (q (q (q (w 0x1c00189f1091a 0x11bc0024007897a 0x299400980251536 0x371c01a840900da) (w 0xefc0ef80a109ca 0xc55e81e70df6 0x54546801b0bf2 0x1c08c8a0f0ee2)) (q (w 0x40449940059586 0x1d740348299053a 0x2a6c15d82b70a72 0x16442d181f9058e) (w 0x140c27e8833004a 0x21ec00280091a02 0x23dc48188fd102a 0xc242fc87710f06))) (q (q (w 0x6c50783bf0df6 0x264c08c81e703be 0x250405080070016 0x2b0c0018abd13e2) (w 0x1d2002c015151a 0x1449040078812 0x10240188f5a8013 0x2e002800903ce)) (q (w 0x3c6a008c0051eb5 0x3f1401e802709fe 0x44055801f0062 0x2605080090206) (w 0x2ac00f8f4100d5 0x3d6a008c0150142 0x27c456480a101ca 0x2e00580051456)))))))) (q (q (q (q (q (w 0x2b2419e80111eb5 0x2c0028a2b13e2 0x5d47e28f5a8017 0x2456481e70016) (w 0x164f880051456 0x8c2dc803314ad 0x5a004c003000a 0x1425e89f10042)) (q (w 0x2e4f885330006 0x17242898b950c89 0x17fc246815d15b6 0xa40048a570046) (w 0x14011800b0072 0x1608980038006 0x2605085c90b0d 0x2e12f82af03ed))) (q (q (w 0x4845b080c702e9 0xb403d40118676 0x2782009c02b007a 0x5e094807b0486) (w 0x16e464284d50121 0x9ac0028f6c8037 0x1b200fc0030002 0xb946a58d8101f6)) (q (w 0xc15480cc8043 0x1b2012c01f01be 0x40c0398dd704c2 0x5d2013c01f0006) (w 0x2a6c2c98027001a 0x79c02b811d008a 0x23c0128a2b0012 0x2a3452689410966)))) (q (q (q (w 0xcec000826b002a 0x365618003003e 0x2af479b8b210309 0xcec000802101c6) (w 0x865328003003e 0x4840d1806f0b7d 0x474035836100da 0x1e840f380190166)) (q (w 0x29940108a2b00e2 0xcec00080a1001a 0x545618003003e 0x98400e8006801b) (w 0x79c0228b950036 0x23c0128a2b0012 0xc00f800104d6 0x9044054007801a))) (q (q (w 0x3d944f08cf71206 0x375c50781f900da 0x401408181d502fe 0x1aec0f383091586) (w 0x1c532800d157a 0x28ac19d811d0002 0x1e001801f000a 0x440ba829b15cd)) (q (w 0x79c059811d000e 0xc00f833b000a 0xbc00584e6800b 0x3c3c48053005a) (w 0x23c05680090026 0x2cc0f380c50142 0x4741f5834f1cca 0x1400180150676))))) (q (q (q (w 0xcec2874007803e 0x26001801f0166 0x1c5328aa31579 0x39941e88001060a) (w 0x41451581e7069e 0x545468003000a 0x1e004840f003e 0x2e54048852f00cd)) (q (w 0x375c0058ab8801b 0x3424c8013002e 0x1c192802300fe 0x1141f58009058a) (w 0x79c0598e65023a 0x1408280c51456 0x9ac00f834f0676 0x5405080030002))) (w 0x3a1017e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h60 h63 h76 h111 h117 h120 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478455 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z871,Z4055,Z871,Z871⟩,Z1544,Z2359⟩,⟨⟨(R u7 Z303 7),Z3715,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1008,(R Z4130 u63 63),Z1008,Z1008⟩,Z1735,(R Z2592 u122 122)⟩,⟨⟨(R u76 Z477 76),Z3878,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1189,(R u101 Z1938 101),Z2771⟩,⟨⟨Z677,Z3987,Z677,Z677⟩,(R (R Z1389 u92 92) u123 123),Z2195,Z3182⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3570,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z895,Z4071,Z895,Z895⟩,Z1580,Z2380⟩,⟨⟨(R u7 Z340 7),Z3761,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1038,Z4147,Z1038,Z1038⟩,Z1765,(R Z2642 u123 123)⟩,⟨⟨(R u76 Z522 76),Z3914,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1222,Z2028,(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R u7 Z719 7),Z4004,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1474,Z2255,Z3280⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3617,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z917,Z4090,Z917,Z917⟩,Z1600,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z387,Z3792,Z387,Z387⟩,⟨Z1107,(R (R Z4164 u63 63) u120 120),Z1107,Z1107⟩,Z1852,Z2676⟩,⟨⟨(R u76 Z585 76),(R Z3933 u60 60),(R u76 Z585 76),(R u76 Z585 76)⟩,(R u121 Z1271 121),(R u57 Z2080 57),(R u57 Z2922 57)⟩,⟨⟨Z774,Z4022,Z774,Z774⟩,Z1506,Z2276,Z3339⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3658,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z961,Z4108,Z961,Z961⟩,(R u37 (R u1 Z1672 1) 37),Z2541⟩,⟨⟨Z440,Z3832,Z440,Z440⟩,(R u7 Z1148 7),(R u37 (R Z1888 u5 5) 37),(R u37 Z2719 37)⟩,⟨⟨Z626,Z3970,Z626,Z626⟩,Z1331,(R Z2142 u58 58),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z804,Z4039,Z804,Z804⟩,Z1528,Z2333,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3514,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z4059,Z878,Z878⟩,Z1548,Z2366⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3721,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z1017 u92 92),Z4134,(R Z1017 u92 92),(R Z1017 u92 92)⟩,Z1752,Z2616⟩,⟨⟨(R u76 Z481 76),Z3898,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1195,Z1957,Z2797⟩,⟨⟨Z682,Z3991,Z682,Z682⟩,(R Z1393 u123 123),(R (R Z2219 u111 111) u123 123),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z902,(R Z4075 u120 120),Z902,Z902⟩,Z1584,(R Z2406 u63 63)⟩,⟨⟨(R u7 Z344 7),Z3773,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1051,Z4151,Z1051,Z1051⟩,Z1791,Z2648⟩,⟨⟨(R u76 Z529 76),Z3920,(R u76 Z529 76),(R u76 Z529 76)⟩,(R Z1232 u120 120),Z2033,Z2863⟩,⟨⟨(R u71 Z736 71),Z4010,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1490,(R u76 Z2259 76),Z3319⟩⟩,⟨⟨⟨Z157,Z3632,Z157,Z157⟩,⟨Z932,(R Z4095 u120 120),Z932,Z932⟩,(R u28 Z1623 28),(R Z2487 u128 128)⟩,⟨⟨(R u1 Z405 1),Z3820,(R u1 Z405 1),(R u1 Z405 1)⟩,Z1117,Z1861,Z2683⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z3937 u63 63),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R u121 Z1279 121),(R u121 Z2100 121),(R u57 Z2926 57)⟩,⟨⟨Z787,Z4026,Z787,Z787⟩,Z1510,(R u37 Z2285 37),Z3372⟩⟩,⟨⟨⟨Z264,Z3666,Z264,Z264⟩,⟨Z969,(R Z4113 u63 63),Z969,Z969⟩,(R u101 (R u65 Z1698 65) 101),(R Z2562 u58 58)⟩,⟨⟨Z457,Z3839,Z457,Z457⟩,(R u71 Z1163 71),(R (R u101 (R Z1904 u69 69) 101) u117 117),Z2755⟩,⟨⟨Z635,Z3974,Z635,Z635⟩,(R Z1339 u122 122),Z2161,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z833,Z4043,Z833,Z833⟩,Z1532,Z2340,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3530,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z882,Z4063,Z882,Z882⟩,Z1554,Z2370⟩,⟨⟨(R u71 Z327 71),Z3735,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1022 u92 92),(R Z4139 u63 63),(R Z1022 u92 92),(R Z1022 u92 92)⟩,Z1756,Z2621⟩,⟨⟨Z485,Z3903,Z485,Z485⟩,Z1200,(R u37 (R u7 Z1974 7) 37),(R (R Z2802 u117 117) u120 120)⟩,⟨⟨Z700,(R Z3995 u120 120),Z700,Z700⟩,(R u28 Z1405 28),Z2223,(R (R Z3209 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3596,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z906,Z4079,Z906,Z906⟩,Z1589,Z2443⟩,⟨⟨(R u71 Z364 71),Z3778,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z4155 u60 60),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,Z1817,Z2654⟩,⟨⟨Z545,Z3924,Z545,Z545⟩,(R u57 Z1239 57),(R Z2058 u120 120),Z2881⟩,⟨⟨(R u71 Z748 71),(R Z4014 u60 60),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1498 u125 125),Z2263,Z3324⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3644,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z945,Z4099,Z945,Z945⟩,Z1640,(R u57 Z2497 57)⟩,⟨⟨(R u65 Z421 65),Z3824,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1125,Z1868,Z2693⟩,⟨⟨Z602,Z3962,Z602,Z602⟩,(R u28 Z1291 28),Z2112,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z795 76),(R Z4031 u60 60),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1514,Z2299,Z3384⟩⟩,⟨⟨⟨Z284,Z3689,Z284,Z284⟩,⟨(R u28 Z984 28),Z4118,(R u28 Z984 28),(R u28 Z984 28)⟩,Z1723,(R Z2567 u58 58)⟩,⟨⟨(R Z461 u12 12),Z3861,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u71 Z1171 71),(R u37 Z1914 37),Z2762⟩,⟨⟨(R Z649 u69 69),(R Z3979 u63 63),(R Z649 u69 69),(R Z649 u69 69)⟩,(R u28 Z1346 28),(R Z2168 u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u65 Z847 65),(R Z4047 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1536,Z2344,Z3456⟩⟩⟩,⟨⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨Z887,Z4067,Z887,Z887⟩,Z1564,Z2374⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3756,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1028,(R Z4143 u120 120),Z1028,Z1028⟩,Z1760,Z2630⟩,⟨⟨Z509,Z3907,Z509,Z509⟩,Z1210,Z2011,Z2810⟩,⟨⟨(R u7 Z707 7),Z3999,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1469,Z2234,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z910,Z4086,Z910,Z910⟩,Z1594,Z2456⟩,⟨⟨(R u71 Z368 71),Z3784,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1101,(R Z4159 u60 60),Z1101,Z1101⟩,Z1839,Z2663⟩,⟨⟨(R u76 Z577 76),Z3928,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u57 Z1254 57),(R u57 Z2067 57),Z2885⟩,⟨⟨Z762,Z4018,Z762,Z762⟩,Z1502,(R u76 Z2267 76),Z3331⟩⟩,⟨⟨⟨Z183,Z3652,Z183,Z183⟩,⟨Z952,Z4103,Z952,Z952⟩,(R Z1656 u128 128),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z428 65),Z3828,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1132 7),(R u37 Z1879 37),(R Z2698 u120 120)⟩,⟨⟨Z615,Z3966,Z615,Z615⟩,(R Z1313 u58 58),Z2130,(R u57 Z3013 57)⟩,⟨⟨Z800,Z4035,Z800,Z800⟩,Z1518,(R (R Z2325 u111 111) u125 125),Z3390⟩⟩,⟨⟨⟨Z290,Z3708,Z290,Z290⟩,⟨Z1000,(R Z4126 u60 60),Z1000,Z1000⟩,Z1728,Z2586⟩,⟨⟨(R u76 Z470 76),Z3874,(R u76 Z470 76),(R u76 Z470 76)⟩,Z1177,(R u101 Z1934 101),Z2767⟩,⟨⟨Z657,Z3983,Z657,Z657⟩,Z1379,Z2191,Z3161⟩,⟨⟨Z864,Z4051,Z864,Z864⟩,Z1540,Z2348,Z3477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3501,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z873,Z4056,Z873,Z873⟩,Z1545,Z2361⟩,⟨⟨(R u7 Z306 7),Z3716,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1009,(R Z4131 u63 63),Z1009,Z1009⟩,Z1749,(R Z2593 u122 122)⟩,⟨⟨(R u76 Z478 76),Z3879,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1191,(R u101 Z1939 101),Z2772⟩,⟨⟨Z678,Z3988,Z678,Z678⟩,(R (R Z1390 u92 92) u123 123),Z2200,(R Z3183 u58 58)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z897,Z4072,Z897,Z897⟩,Z1581,Z2383⟩,⟨⟨(R u7 Z341 7),Z3762,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1041,Z4148,Z1041,Z1041⟩,Z1773,(R Z2644 u123 123)⟩,⟨⟨(R u76 Z523 76),Z3915,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1225,Z2029,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u7 Z723 7),Z4005,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1475,(R u76 Z2256 76),Z3284⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3618,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z919,Z4091,Z919,Z919⟩,Z1603,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨(R u1 Z389 1),Z3793,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1109,(R Z4165 u60 60),Z1109,Z1109⟩,Z1856,Z2677⟩,⟨⟨(R u76 Z590 76),(R Z3934 u60 60),(R u76 Z590 76),(R u76 Z590 76)⟩,(R u121 Z1274 121),Z2086,(R u57 Z2923 57)⟩,⟨⟨Z778,Z4023,Z778,Z778⟩,Z1507,(R u37 Z2278 37),Z3351⟩⟩,⟨⟨⟨Z190,Z3661,Z190,Z190⟩,⟨Z964,(R Z4110 u120 120),Z964,Z964⟩,(R u37 (R u1 Z1677 1) 37),Z2548⟩,⟨⟨Z446,Z3833,Z446,Z446⟩,(R u7 Z1149 7),(R u101 Z1890 101),Z2722⟩,⟨⟨Z628,Z3971,Z628,Z628⟩,(R (R Z1336 u92 92) u122 122),(R Z2143 u58 58),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z808,Z4040,Z808,Z808⟩,Z1529,Z2335,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,Z4060,Z879,Z879⟩,Z1550,Z2367⟩,⟨⟨(R u71 Z319 71),Z3722,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1018 u92 92),(R Z4136 u120 120),(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z1753,Z2617⟩,⟨⟨(R u76 Z482 76),Z3899,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1196,(R u37 (R u7 Z1962 7) 37),Z2798⟩,⟨⟨Z694,Z3992,Z694,Z694⟩,(R u28 Z1395 28),(R Z2220 u123 123),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3589,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z903,(R Z4076 u60 60),Z903,Z903⟩,Z1585,(R Z2408 u63 63)⟩,⟨⟨(R u71 Z361 71),Z3774,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1054,(R Z4152 u63 63),Z1054,Z1054⟩,Z1799,Z2650⟩,⟨⟨Z531,Z3921,Z531,Z531⟩,(R Z1233 u120 120),Z2034,Z2865⟩,⟨⟨(R u71 Z739 71),Z4011,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1495 u125 125),Z2260,Z3321⟩⟩,⟨⟨⟨Z160,Z3635,Z160,Z160⟩,⟨Z935,(R Z4096 u120 120),Z935,Z935⟩,Z1630,Z2488⟩,⟨⟨Z410,Z3821,Z410,Z410⟩,Z1122,Z1865,Z2687⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z3938 u63 63),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R u121 Z1280 121),(R u121 Z2102 121),(R u57 Z2927 57)⟩,⟨⟨(R u76 Z790 76),Z4027,(R u76 Z790 76),(R u76 Z790 76)⟩,Z1511,(R u37 Z2290 37),Z3375⟩⟩,⟨⟨⟨Z267,Z3668,Z267,Z267⟩,⟨Z970,Z4114,Z970,Z970⟩,(R u101 (R u65 Z1703 65) 101),(R Z2563 u58 58)⟩,⟨⟨Z458,Z3841,Z458,Z458⟩,(R u71 Z1165 71),(R u37 Z1906 37),Z2757⟩,⟨⟨Z641,(R Z3976 u120 120),Z641,Z641⟩,(R (R Z1340 u92 92) u122 122),(R Z2164 u122 122),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z840 65),Z4044,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1533,Z2341,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3531,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z883,(R Z4064 u63 63),Z883,Z883⟩,Z1555,Z2371⟩,⟨⟨(R u71 Z328 71),Z3739,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1023,Z4140,Z1023,Z1023⟩,Z1757,Z2624⟩,⟨⟨Z486,Z3904,Z486,Z486⟩,Z1202,(R u101 (R u71 Z1988 71) 101),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z701,(R Z3996 u60 60),Z701,Z701⟩,(R (R u28 (R Z1420 u12 12) 28) u60 60),Z2224,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3610,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z907,Z4080,Z907,Z907⟩,Z1590,Z2444⟩,⟨⟨(R u71 Z365 71),Z3780,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1076,Z4156,Z1076,Z1076⟩,Z1818,Z2657⟩,⟨⟨(R u76 Z573 76),Z3925,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u57 Z1242 57),(R Z2060 u120 120),Z2882⟩,⟨⟨(R Z754 u111 111),Z4015,(R Z754 u111 111),(R Z754 u111 111)⟩,(R Z1499 u125 125),(R u76 Z2264 76),Z3325⟩⟩,⟨⟨⟨Z179,Z3645,Z179,Z179⟩,⟨Z947,Z4100,Z947,Z947⟩,(R Z1653 u92 92),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z422 65),Z3825,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1126,Z1869,(R Z2694 u120 120)⟩,⟨⟨Z605,Z3963,Z605,Z605⟩,(R u28 Z1299 28),Z2117,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z796 76),Z4032,(R u76 Z796 76),(R u76 Z796 76)⟩,Z1515,(R u101 Z2307 101),Z3385⟩⟩,⟨⟨⟨Z285,Z3690,Z285,Z285⟩,⟨(R u28 Z987 28),Z4120,(R u28 Z987 28),(R u28 Z987 28)⟩,Z1724,Z2568⟩,⟨⟨(R Z462 u12 12),Z3866,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u71 Z1172 71),Z1931,Z2764⟩,⟨⟨(R Z651 u69 69),Z3980,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u28 Z1349 28),(R Z2169 u122 122),(R u57 Z3123 57)⟩,⟨⟨(R u65 Z849 65),Z4048,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1537,Z2345,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3566,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z891,Z4068,Z891,Z891⟩,Z1565,Z2375⟩,⟨⟨Z334,Z3758,Z334,Z334⟩,⟨Z1030,(R Z4144 u60 60),Z1030,Z1030⟩,Z1761,Z2633⟩,⟨⟨Z512,Z3908,Z512,Z512⟩,Z1213,Z2022,Z2813⟩,⟨⟨(R u7 Z710 7),Z4000,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1470,Z2250,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3614,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z4087,Z911,Z911⟩,Z1595,Z2458⟩,⟨⟨(R u71 Z369 71),Z3786,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1102,(R Z4161 u63 63),Z1102,Z1102⟩,Z1842,Z2666⟩,⟨⟨(R u76 Z579 76),Z3930,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u121 Z1265 121),(R u57 Z2070 57),(R u57 Z2919 57)⟩,⟨⟨Z768,Z4019,Z768,Z768⟩,Z1503,(R u76 Z2268 76),Z3333⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3653,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z954,Z4105,Z954,Z954⟩,(R (R Z1657 u92 92) u128 128),(R u121 Z2523 121)⟩,⟨⟨(R u65 Z430 65),Z3829,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u7 Z1139 7),(R u37 Z1880 37),(R u37 Z2710 37)⟩,⟨⟨Z618,Z3967,Z618,Z618⟩,Z1319,(R Z2138 u58 58),(R u57 Z3014 57)⟩,⟨⟨(R u76 Z801 76),Z4036,(R u76 Z801 76),(R u76 Z801 76)⟩,Z1519,Z2329,Z3410⟩⟩,⟨⟨⟨Z291,Z3710,Z291,Z291⟩,⟨Z1002,(R Z4127 u60 60),Z1002,Z1002⟩,Z1729,(R Z2588 u122 122)⟩,⟨⟨Z472,Z3875,Z472,Z472⟩,Z1182,(R u101 Z1935 101),Z2768⟩,⟨⟨Z670,Z3984,Z670,Z670⟩,Z1381,Z2192,(R Z3179 u58 58)⟩,⟨⟨Z866,Z4052,Z866,Z866⟩,Z1541,Z2353,Z3479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3508,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z875,Z4057,Z875,Z875⟩,Z1546,Z2362⟩,⟨⟨(R u7 Z315 7),Z3718,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1012,Z4132,Z1012,Z1012⟩,Z1750,Z2594⟩,⟨⟨(R u76 Z479 76),Z3881,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1193,(R u101 Z1940 101),Z2773⟩,⟨⟨Z679,Z3989,Z679,Z679⟩,(R (R Z1391 u92 92) u123 123),Z2205,(R Z3184 u58 58)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3577,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z899,Z4073,Z899,Z899⟩,Z1582,Z2386⟩,⟨⟨(R u7 Z342 7),Z3763,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1049 u5 5),(R Z4149 u120 120),(R Z1049 u5 5),(R Z1049 u5 5)⟩,Z1787,(R Z2646 u123 123)⟩,⟨⟨(R u76 Z525 76),Z3916,(R u76 Z525 76),(R u76 Z525 76)⟩,(R Z1230 u120 120),Z2030,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z728,Z4008,Z728,Z728⟩,Z1485,Z2257,Z3317⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z921,Z4092,Z921,Z921⟩,Z1604,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨(R u1 Z392 1),Z3805,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1111,(R (R Z4166 u60 60) u63 63),Z1111,Z1111⟩,Z1857,Z2681⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z3935,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R u121 Z1276 121),(R u121 Z2093 121),(R u57 Z2924 57)⟩,⟨⟨(R Z783 u12 12),Z4024,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1508,(R u37 Z2281 37),Z3353⟩⟩,⟨⟨⟨Z247,Z3663,Z247,Z247⟩,⟨Z966,(R Z4111 u60 60),Z966,Z966⟩,(R u37 (R u1 Z1678 1) 37),Z2551⟩,⟨⟨Z447,Z3835,Z447,Z447⟩,(R u71 Z1158 71),(R u101 Z1891 101),Z2753⟩,⟨⟨Z631,Z3972,Z631,Z631⟩,(R (R Z1337 u92 92) u122 122),Z2147,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z811,Z4041,Z811,Z811⟩,Z1530,Z2336,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,(R Z4061 u120 120),Z880,Z880⟩,Z1551,Z2368⟩,⟨⟨(R u71 Z320 71),Z3724,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1020 u92 92),(R Z4137 u60 60),(R Z1020 u92 92),(R Z1020 u92 92)⟩,Z1754,Z2618⟩,⟨⟨Z483,Z3900,Z483,Z483⟩,Z1197,(R u37 (R u7 Z1971 7) 37),Z2799⟩,⟨⟨Z697,Z3993,Z697,Z697⟩,(R u28 Z1396 28),(R (R Z2221 u111 111) u123 123),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3593,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z904,Z4077,Z904,Z904⟩,Z1586,Z2435⟩,⟨⟨(R u71 Z362 71),Z3775,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1072 u69 69) u117 117),Z4153,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z1813,Z2651⟩,⟨⟨Z535,Z3922,Z535,Z535⟩,(R Z1234 u120 120),Z2052,Z2867⟩,⟨⟨(R u71 Z742 71),Z4012,(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1496 u125 125),Z2261,Z3322⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3641,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z938,(R Z4097 u60 60),Z938,Z938⟩,Z1634,(R u57 Z2490 57)⟩,⟨⟨(R u65 Z415 65),Z3822,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1123,Z1866,Z2688⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z3960,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,Z1282,(R u121 Z2106 121),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z791 76),Z4028,(R u76 Z791 76),(R u76 Z791 76)⟩,Z1512,(R u37 Z2291 37),Z3380⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3670,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z977,Z4115,Z977,Z977⟩,(R u101 (R u65 Z1704 65) 101),(R Z2565 u58 58)⟩,⟨⟨Z459,Z3854,Z459,Z459⟩,(R u71 Z1167 71),(R u37 Z1910 37),Z2758⟩,⟨⟨(R Z646 u69 69),(R Z3977 u60 60),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1341,(R Z2166 u122 122),(R u57 Z3110 57)⟩,⟨⟨(R u65 Z843 65),Z4045,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1534,Z2342,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3534,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z884,Z4065,Z884,Z884⟩,Z1556,Z2372⟩,⟨⟨(R u71 Z330 71),Z3746,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1024,Z4141,Z1024,Z1024⟩,Z1758,Z2626⟩,⟨⟨Z491,Z3905,Z491,Z491⟩,Z1203,(R u101 (R u71 Z1997 71) 101),Z2806⟩,⟨⟨Z702,Z3997,Z702,Z702⟩,Z1447,Z2225,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨Z87,Z3611,Z87,Z87⟩,⟨Z908,Z4083,Z908,Z908⟩,Z1591,Z2447⟩,⟨⟨(R u71 Z366 71),Z3782,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1077,(R Z4157 u63 63),Z1077,Z1077⟩,Z1819,Z2659⟩,⟨⟨(R u76 Z574 76),Z3926,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u57 Z1248 57),(R Z2061 u120 120),Z2883⟩,⟨⟨Z758,(R Z4016 u63 63),Z758,Z758⟩,Z1500,(R u76 Z2265 76),Z3327⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3647,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z948,(R Z4101 u63 63),Z948,Z948⟩,(R (R Z1654 u92 92) u128 128),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z424 65),Z3826,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1127,Z1870,(R Z2695 u120 120)⟩,⟨⟨Z609,Z3964,Z609,Z609⟩,(R u28 Z1300 28),Z2124,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z797 76),(R Z4033 u63 63),(R u76 Z797 76),(R u76 Z797 76)⟩,Z1516,(R u101 Z2311 101),Z3386⟩⟩,⟨⟨⟨Z287,Z3703,Z287,Z287⟩,⟨Z993,(R Z4124 u120 120),Z993,Z993⟩,Z1726,Z2579⟩,⟨⟨(R u76 Z467 76),Z3868,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u71 Z1174 71),(R u101 Z1932 101),Z2765⟩,⟨⟨Z652,Z3981,Z652,Z652⟩,Z1367,Z2170,(R u57 Z3124 57)⟩,⟨⟨(R u65 Z851 65),(R Z4049 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,Z1538,Z2346,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3568,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z892,Z4069,Z892,Z892⟩,(R Z1578 u63 63),Z2376⟩,⟨⟨(R u7 Z336 7),Z3759,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1032,Z4145,Z1032,Z1032⟩,Z1762,Z2639⟩,⟨⟨(R Z514 u12 12),Z3909,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1219,Z2023,(R Z2832 u63 63)⟩,⟨⟨(R u7 Z713 7),Z4001,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1471,(R u76 Z2253 76),Z3278⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3615,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z4088,Z913,Z913⟩,Z1597,Z2460⟩,⟨⟨(R u71 Z370 71),Z3789,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1103,(R (R Z4162 u60 60) u120 120),Z1103,Z1103⟩,Z1843,(R Z2671 u60 60)⟩,⟨⟨(R u76 Z581 76),(R Z3931 u120 120),(R u76 Z581 76),(R u76 Z581 76)⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R u57 Z2920 57)⟩,⟨⟨Z772,Z4020,Z772,Z772⟩,Z1504,(R u76 Z2269 76),Z3335⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3654,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z956,Z4106,Z956,Z956⟩,(R (R Z1658 u92 92) u128 128),(R u121 Z2529 121)⟩,⟨⟨(R u65 Z431 65),Z3830,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u7 Z1143 7),(R u37 Z1883 37),(R u37 Z2712 37)⟩,⟨⟨(R Z621 u5 5),Z3968,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1320,(R Z2140 u58 58),(R u57 Z3015 57)⟩,⟨⟨(R u76 Z802 76),Z4037,(R u76 Z802 76),(R u76 Z802 76)⟩,Z1520,Z2330,Z3412⟩⟩,⟨⟨⟨Z293,Z3712,Z293,Z293⟩,⟨Z1003,Z4128,Z1003,Z1003⟩,Z1732,(R Z2589 u122 122)⟩,⟨⟨Z473,Z3876,Z473,Z473⟩,Z1184,(R u101 Z1936 101),Z2769⟩,⟨⟨Z675,Z3985,Z675,Z675⟩,Z1384,Z2193,(R Z3180 u58 58)⟩,⟨⟨Z868,Z4053,Z868,Z868⟩,Z1542,Z2356,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3509,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z877,Z4058,Z877,Z877⟩,Z1547,Z2365⟩,⟨⟨(R u7 Z316 7),Z3719,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1015,Z4133,Z1015,Z1015⟩,Z1751,Z2615⟩,⟨⟨(R u76 Z480 76),Z3897,(R u76 Z480 76),(R u76 Z480 76)⟩,Z1194,(R u101 Z1941 101),Z2796⟩,⟨⟨Z680,Z3990,Z680,Z680⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2217 u111 111) u123 123),Z3204⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3583,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z901,Z4074,Z901,Z901⟩,Z1583,Z2389⟩,⟨⟨(R u7 Z343 7),Z3764,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1050,(R Z4150 u60 60),Z1050,Z1050⟩,Z1788,Z2647⟩,⟨⟨(R u76 Z526 76),Z3919,(R u76 Z526 76),(R u76 Z526 76)⟩,(R Z1231 u120 120),Z2031,Z2862⟩,⟨⟨(R u71 Z733 71),Z4009,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1487,(R u76 Z2258 76),Z3318⟩⟩,⟨⟨⟨Z141,Z3620,Z141,Z141⟩,⟨Z926,Z4093,Z926,Z926⟩,Z1606,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨(R u1 Z396 1),Z3818,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1115,(R Z4167 u63 63),Z1115,Z1115⟩,Z1858,Z2682⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z3936,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u121 Z1277 121),(R u121 Z2096 121),(R u57 Z2925 57)⟩,⟨⟨(R u76 Z785 76),Z4025,(R u76 Z785 76),(R u76 Z785 76)⟩,Z1509,(R u37 Z2284 37),Z3359⟩⟩,⟨⟨⟨Z261,Z3665,Z261,Z261⟩,⟨Z968,Z4112,Z968,Z968⟩,(R u101 (R u65 Z1692 65) 101),Z2560⟩,⟨⟨Z450,Z3837,Z450,Z450⟩,(R u71 Z1161 71),(R u101 Z1898 101),Z2754⟩,⟨⟨Z632,Z3973,Z632,Z632⟩,(R (R Z1338 u92 92) u122 122),Z2152,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u1 Z817 1),Z4042,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1531,Z2339,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3528,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z881,(R Z4062 u60 60),Z881,Z881⟩,Z1553,Z2369⟩,⟨⟨(R u71 Z321 71),Z3733,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1021 u92 92),Z4138,(R Z1021 u92 92),(R Z1021 u92 92)⟩,Z1755,Z2619⟩,⟨⟨Z484,Z3902,Z484,Z484⟩,Z1198,(R u37 (R u7 Z1973 7) 37),(R (R Z2800 u117 117) u120 120)⟩,⟨⟨Z699,Z3994,Z699,Z699⟩,(R u28 Z1399 28),(R (R Z2222 u111 111) u123 123),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3594,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z905,(R Z4078 u63 63),Z905,Z905⟩,Z1588,Z2437⟩,⟨⟨(R u71 Z363 71),Z3776,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z4154 u120 120),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z1814,Z2653⟩,⟨⟨Z538,Z3923,Z538,Z538⟩,Z1235,Z2055,Z2880⟩,⟨⟨(R u71 Z745 71),(R Z4013 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1497 u125 125),(R u76 Z2262 76),Z3323⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3642,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z940,(R Z4098 u60 60),Z940,Z940⟩,Z1635,(R u57 Z2493 57)⟩,⟨⟨(R u65 Z418 65),Z3823,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1124,Z1867,Z2689⟩,⟨⟨Z599,Z3961,Z599,Z599⟩,Z1288,(R u121 Z2109 121),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨Z794,(R Z4030 u120 120),Z794,Z794⟩,Z1513,(R u37 Z2294 37),Z3382⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3675,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u28 Z981 28),Z4116,(R u28 Z981 28),(R u28 Z981 28)⟩,Z1712,(R Z2566 u58 58)⟩,⟨⟨Z460,Z3855,Z460,Z460⟩,(R u71 Z1169 71),(R u37 Z1912 37),Z2760⟩,⟨⟨(R Z647 u69 69),Z3978,(R Z647 u69 69),(R Z647 u69 69)⟩,(R u28 Z1342 28),(R Z2167 u122 122),(R u57 Z3111 57)⟩,⟨⟨(R u65 Z845 65),(R Z4046 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1535,Z2343,Z3454⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3545,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z885,Z4066,Z885,Z885⟩,Z1559,Z2373⟩,⟨⟨(R u71 Z331 71),Z3752,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1025,Z4142,Z1025,Z1025⟩,Z1759,Z2627⟩,⟨⟨Z493,Z3906,Z493,Z493⟩,Z1209,(R u101 (R u71 Z2000 71) 101),Z2807⟩,⟨⟨Z704,(R Z3998 u63 63),Z704,Z704⟩,Z1468,Z2228,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3612,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z909,Z4085,Z909,Z909⟩,Z1592,Z2453⟩,⟨⟨(R u71 Z367 71),Z3783,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1098,(R Z4158 u120 120),Z1098,Z1098⟩,Z1829,Z2660⟩,⟨⟨(R u76 Z576 76),Z3927,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u57 Z1253 57),Z2064,Z2884⟩,⟨⟨Z761,Z4017,Z761,Z761⟩,Z1501,Z2266,Z3328⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3651,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z950,(R Z4102 u63 63),Z950,Z950⟩,(R (R Z1655 u92 92) u128 128),Z2511⟩,⟨⟨(R u65 Z427 65),Z3827,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1128,(R u37 Z1873 37),(R Z2696 u120 120)⟩,⟨⟨Z611,Z3965,Z611,Z611⟩,(R u28 Z1302 28),Z2126,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z798,Z4034,Z798,Z798⟩,Z1517,(R u101 Z2320 101),Z3388⟩⟩,⟨⟨⟨Z289,Z3707,Z289,Z289⟩,⟨Z999,(R Z4125 u120 120),Z999,Z999⟩,Z1727,Z2580⟩,⟨⟨(R u76 Z469 76),Z3873,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u71 Z1175 71),(R u101 Z1933 101),Z2766⟩,⟨⟨Z653,Z3982,Z653,Z653⟩,Z1378,Z2187,Z3158⟩,⟨⟨Z859,Z4050,Z859,Z859⟩,Z1539,Z2347,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3569,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z894,Z4070,Z894,Z894⟩,(R Z1579 u63 63),Z2377⟩,⟨⟨(R u7 Z338 7),Z3760,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1034,(R Z4146 u63 63),Z1034,Z1034⟩,Z1763,(R Z2641 u123 123)⟩,⟨⟨(R u76 Z520 76),Z3910,(R u76 Z520 76),(R u76 Z520 76)⟩,Z1220,Z2025,Z2850⟩,⟨⟨(R u7 Z714 7),Z4002,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1472,Z2254,Z3279⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3616,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z915,Z4089,Z915,Z915⟩,Z1598,Z2461⟩,⟨⟨Z386,Z3791,Z386,Z386⟩,⟨Z1105,(R Z4163 u120 120),Z1105,Z1105⟩,Z1844,Z2675⟩,⟨⟨(R u76 Z583 76),(R Z3932 u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,(R u121 Z1270 121),(R u57 Z2076 57),(R u57 Z2921 57)⟩,⟨⟨Z773,Z4021,Z773,Z773⟩,Z1505,Z2270,Z3337⟩⟩,⟨⟨⟨Z186,Z3656,Z186,Z186⟩,⟨Z958,Z4107,Z958,Z958⟩,(R u37 (R u1 Z1666 1) 37),(R Z2537 u117 117)⟩,⟨⟨Z436,Z3831,Z436,Z436⟩,(R u7 Z1145 7),(R u37 Z1885 37),(R u37 Z2714 37)⟩,⟨⟨(R Z625 u5 5),Z3969,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1322,(R Z2141 u58 58),(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u76 Z803 76),Z4038,(R u76 Z803 76),(R u76 Z803 76)⟩,Z1527,Z2332,Z3417⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3713,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1006,Z4129,Z1006,Z1006⟩,Z1734,(R Z2591 u122 122)⟩,⟨⟨Z476,Z3877,Z476,Z476⟩,Z1186,(R u101 Z1937 101),Z2770⟩,⟨⟨Z676,Z3986,Z676,Z676⟩,(R Z1388 u92 92),Z2194,(R Z3181 u58 58)⟩,⟨⟨Z869,Z4054,Z869,Z869⟩,Z1543,Z2358,Z3495⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
