import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2462740 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 103366039732372) (lf 1013431976714764496) (lf 3342673)) (node (lf 12013723795) (lf 55531042054213) (lf 15638241481) (lf 16912539772)) (node (lf 6375858207) (lf 909391) (lf 2056371) (lf 116560715481146)) (node (lf 89464347790445215167578120) (lf 123709622509769) (lf 3326211) (lf 139654889193596))) (node (node (lf 13221601413) (lf 1548349) (lf 15504007331) (lf 3514795)) (node (lf 47830433718291) (lf 1630279) (lf 7315693613) (lf 16912449560)) (node (lf 35736342732825) (lf 5704933395) (lf 2023639) (lf 15435874368)) (node (lf 130304007577771) (lf 14698569883) (lf 3375385) (lf 130304007577771))) (node (node (lf 109960357789828) (lf 16980091053) (lf 1062977070778040484) (lf 3539313)) (node (lf 32437539397651) (lf 8560262142083443769540) (lf 1135037413527748780) (lf 138548935098396)) (node (lf 11208532131) (lf 119311307415701) (lf 17114816699) (lf 117661166649416)) (node (lf 12819226791) (lf 123709890978005) (lf 3522857) (lf 12819226791))) (node (node (lf 1695919) (lf 105015844126878) (lf 9076843046387410583718) (lf 1105960)) (node (lf 85837127663780156267462668) (lf 1053962173398220994) (lf 958547) (lf 13087637548)) (node (lf 15369347237) (lf 9076770979996205891734) (lf 1148555359906676926) (lf 126458065109076)) (node (lf 483379) (lf 9298167940976811278492) (lf 3547567) (lf 483379)))) (node (node (node (lf 1597573) (lf 1396180759832051734) (lf 1013431976446263456) (lf 3473749)) (node (lf 15944596496403) (lf 55531042021381) (lf 16846266603) (lf 327704)) (node (lf 14966595743) (lf 1958095) (lf 1126035161941164210) (lf 126456320278586)) (node (lf 1400875) (lf 15101272277) (lf 3482023) (lf 1400875))) (node (node (lf 188423) (lf 68723570860061) (lf 64328745918501) (lf 3457381)) (node (lf 86871553228934) (lf 7896134315035445444742) (lf 59930162339885) (lf 102265050841116)) (node (lf 53328528744465) (lf 14698602707) (lf 2023657) (lf 14227767363)) (node (lf 130304007577741) (lf 53332555817045) (lf 3490073) (lf 130304007577741))) (node (node (lf 112711552966797) (lf 1564735) (lf 1892455) (lf 3449251)) (node (lf 120409073885339) (lf 8560262142083443769480) (lf 8523735143) (lf 524328)) (node (lf 8338730055520019054755) (lf 990909030104334484) (lf 114852565098911132447113276) (lf 139651399532616)) (node (lf 26941189365801) (lf 139103053766813) (lf 3408183) (lf 26941189365801))) (node (node (lf 10805715085) (lf 11806208975238779502624) (lf 57731273498697) (lf 524295)) (node (lf 121508719730843) (lf 5167947789) (lf 974899) (lf 116559775957036)) (node (lf 2751782947) (lf 53332287348821) (lf 1040481) (lf 125358687682646)) (node (lf 1532083) (lf 52232909938719) (lf 3375433) (lf 1532083)))) (node (node (node (lf 1597587) (lf 1531963) (lf 7181475939) (lf 3408215)) (node (lf 46730922074117) (lf 117111478853765) (lf 15772442795) (lf 1597464)) (node (lf 12819095703) (lf 101553310987325458780586000) (lf 2023543) (lf 1597504)) (node (lf 96218878664867) (lf 6376104027) (lf 3178765) (lf 96218878664867))) (node (node (lf 1237127) (lf 68723570745373) (lf 107598382910851810972958756) (lf 3408231)) (node (lf 48929945346057) (lf 99135754527523827993837576) (lf 139104127590605) (lf 109961632350236)) (node (lf 123705863938193) (lf 1744981) (lf 2056315) (lf 15033983072)) (node (lf 8707709974640019669132) (lf 53332555767885) (lf 3178785) (lf 8707709974640019669132))) (node (node (lf 9961593105864873607174) (lf 8523358271) (lf 108203214782563847118569510) (lf 3391869)) (node (lf 981886983952621714) (lf 876623) (lf 1076488969238724782) (lf 14227767336)) (node (lf 24741763391493) (lf 103367511432038939215151126) (lf 139104999932092) (lf 15301640271)) (node (lf 26941055115281) (lf 139103322218701) (lf 3522871) (lf 26941055115281))) (node (node (lf 11879587985) (lf 811075) (lf 57731273269289) (lf 1695879)) (node (lf 6936696433977169445004) (lf 14832738501) (lf 679987) (lf 138550008840236)) (node (lf 6912598055) (lf 48934106505241) (lf 8389402689) (lf 125359358771296)) (node (lf 12550824083) (lf 140202833862871) (lf 3490121) (lf 12550824083)))) (node (node (node (lf 2483101701) (lf 9224227824150620029098) (lf 15504023779) (lf 3277149)) (node (lf 14295474325) (lf 125908377182341) (lf 68726792478821) (lf 14362001432)) (node (lf 1318945) (lf 941365585509941392) (lf 974951) (lf 14227767360)) (node (lf 1053937981860438178) (lf 14832853147) (lf 3260687) (lf 1053937981860438178))) (node (node (lf 22541666164741) (lf 103916399599773) (lf 130307766132933) (lf 3285391)) (node (lf 10330573011789929414664) (lf 128106595147973) (lf 1135037413930598604) (lf 117658213859356)) (node (lf 123156108116112) (lf 102762974708232082422267924) (lf 16980599003) (lf 17046683715)) (node (lf 12819243183) (lf 51132995575837) (lf 3408169) (lf 12819243183))) (node (node (lf 1302663) (lf 8523341871) (lf 131407277777095) (lf 3383707)) (node (lf 33537319477269) (lf 1925325) (lf 893009) (lf 16912449576)) (node (lf 11611185315) (lf 122609976631495) (lf 69826438225983) (lf 17047347326)) (node (lf 4362477609) (lf 139103053717661) (lf 3350935) (lf 4362477609))) (node (node (lf 10134659219) (lf 1859779) (lf 7047028777) (lf 14362402902)) (node (lf 8117414157133615890572) (lf 15906480269) (lf 2023635) (lf 13087752250)) (node (lf 26940786663461) (lf 53332287234073) (lf 3195139) (lf 138553766936676)) (node (lf 12685041813) (lf 8265145767599913156766) (lf 3244363) (lf 12685041813))))) (node (node (node (node (lf 1106053) (lf 4228177943) (lf 8302034753247350751392) (lf 3375445)) (node (lf 14161207443) (lf 46734143692805) (lf 128108541542600) (lf 17046683655)) (node (lf 10805829787) (lf 1712335) (lf 1859795) (lf 117660227125306)) (node (lf 10920940888539839889416) (lf 15101272279) (lf 3350935) (lf 10920940888539839889416))) (node (node (lf 13221666949) (lf 35738222026797) (lf 15772442787) (lf 3375461)) (node (lf 2080579607) (lf 56630687899719) (lf 8389500973) (lf 17046683672)) (node (lf 53328528777241) (lf 14430150867) (lf 17114783975) (lf 16912449600)) (node (lf 95119232770189) (lf 16846119067) (lf 3408153) (lf 95119232770189))) (node (node (lf 1155085) (lf 16980091037) (lf 1044961022799544484) (lf 3391859)) (node (lf 50031738707987) (lf 7969930299079227113608) (lf 1957999) (lf 139648446742556)) (node (lf 12013854883) (lf 990910679573217476) (lf 16846250171) (lf 123158724870216)) (node (lf 16040452263) (lf 139103322218715) (lf 3391789) (lf 16040452263))) (node (node (lf 927837191354318982) (lf 139650796044462) (lf 9076870067985174806694) (lf 11543830572)) (node (lf 88521223397525) (lf 1679437) (lf 958515) (lf 109962706092076)) (node (lf 15369281669) (lf 9076798002144061472918) (lf 1148553160883421374) (lf 138552693194836)) (node (lf 417827) (lf 9298154428528259072156) (lf 3211591) (lf 417827)))) (node (node (node (lf 1204359) (lf 1396180759026647062) (lf 1013430876934635680) (lf 3490133)) (node (lf 46730922074131) (lf 117111747322053) (lf 15906726059) (lf 11543085080)) (node (lf 10671579287) (lf 1712209) (lf 8389566565) (lf 138550948364346)) (node (lf 32438747504683) (lf 14564368585) (lf 3514795) (lf 32438747504683))) (node (node (lf 319495) (lf 35738221912093) (lf 59930162274341) (lf 3506533)) (node (lf 117657878806662) (lf 8486430125394151096454) (lf 139104127639781) (lf 10469507100)) (node (lf 53330676293657) (lf 14430134419) (lf 2023641) (lf 14228676692)) (node (lf 130303739076749) (lf 68725718605909) (lf 3522841) (lf 130303739076749))) (node (node (lf 647185) (lf 4362592315) (lf 108203214782563847118798918) (lf 3187075)) (node (lf 120409073868947) (lf 8560262142083443753096) (lf 7449927727) (lf 1597480)) (node (lf 1351717) (lf 990910679573102740) (lf 139104127525053) (lf 14227767375)) (node (lf 35737416622121) (lf 123709890928845) (lf 3424567) (lf 35737416622121))) (node (node (lf 10805715081) (lf 565315) (lf 57731273498665) (lf 1105984)) (node (lf 88521223348365) (lf 14027432133) (lf 1007715) (lf 117659287601196)) (node (lf 56627600613411) (lf 48934106603593) (lf 1040449) (lf 126458199326806)) (node (lf 1466531) (lf 105785658228184424664121374) (lf 3408201) (lf 1466531)))) (node (node (node (lf 1597603) (lf 94905178124558541550665754) (lf 6778806307) (lf 3473751)) (node (lf 10537312403) (lf 125907571875973) (lf 9224444023324234498218) (lf 13422362648)) (node (lf 14966579351) (lf 123709085556937) (lf 8523800679) (lf 13422362688)) (node (lf 102815948431523) (lf 14967087323) (lf 3162383) (lf 102815948431523))) (node (node (lf 1368199) (lf 12685107373) (lf 107598678058756990325784612) (lf 3457383)) (node (lf 18143619751945) (lf 99135754527527676485877768) (lf 139104127590573) (lf 10469629980)) (node (lf 88521290514576) (lf 102762974726248130400632900) (lf 8389615675) (lf 15436636262)) (node (lf 8707709976289488437388) (lf 68725987057749) (lf 3359011) (lf 8707709976289488437388))) (node (node (lf 1187975) (lf 4228341807) (lf 108203214782563297027211302) (lf 3416479)) (node (lf 1286173) (lf 12175328519692063703106) (lf 1144045712696787118) (lf 14362001448)) (node (lf 55528357437477) (lf 103367511405016791359471638) (lf 1139548160517701820) (lf 16912449615)) (node (lf 3288703017) (lf 123709890863261) (lf 3359035) (lf 3288703017))) (node (node (lf 14027071633) (lf 1614019) (lf 7047258185) (lf 14227767303)) (node (lf 8117414157133615939732) (lf 15906480325) (lf 111830139851395718072385586) (lf 139649520484396)) (node (lf 127005338427555) (lf 53332287332425) (lf 794689) (lf 126458870415456)) (node (lf 1548467) (lf 123710025162911) (lf 3539273) (lf 1548467)))) (node (node (node (lf 4630618117) (lf 9224227824150620029082) (lf 15772459235) (lf 3162463)) (node (lf 14295408773) (lf 7822338331541218279556) (lf 59930565189677) (lf 15033171992)) (node (lf 18144022470681) (lf 1728595) (lf 974935) (lf 14362001472)) (node (lf 1417261) (lf 14967070931) (lf 3326223) (lf 1417261))) (node (node (lf 22541666230281) (lf 139100906021037) (lf 128108474179749) (lf 3375473)) (node (lf 10330573015638421454856) (lf 128107132035271) (lf 1135037413930598572) (lf 123155772080156)) (node (lf 1335331) (lf 102762974726248130400518164) (lf 16980598971) (lf 17047249022)) (node (lf 16040468655) (lf 68725718556701) (lf 3424553) (lf 16040468655))) (node (node (lf 1433735) (lf 96114251527134608856825886) (lf 131407143526599) (lf 1105944)) (node (lf 51129505521685) (lf 1794243) (lf 13577299093589848621104) (lf 17046683688)) (node (lf 125905692565667) (lf 9076798002144061571270) (lf 1148555360443678942) (lf 117661971955796)) (node (lf 3288670225) (lf 139103053652125) (lf 3375425) (lf 3288670225))) (node (node (lf 10403094675) (lf 1613893) (lf 15638257893) (lf 15033491552)) (node (lf 4228128799) (lf 663631) (lf 2023603) (lf 109963645616186)) (node (lf 22542605918217) (lf 123709622509781) (lf 3227907) (lf 139653278580836)) (node (lf 1548453) (lf 9371950412022486253726) (lf 3260747) (lf 1548453))))) (node (node (node (node (lf 1204357) (lf 1396149972701069334) (lf 1013431976714764448) (lf 3391829)) (node (lf 7748434236364146507923) (lf 55530236715013) (lf 16040960235) (lf 17046757502)) (node (lf 10805829783) (lf 1695943) (lf 1859763) (lf 123157785346106)) (node (lf 10920940892388331929608) (lf 14564384969) (lf 3416479) (lf 10920940892388331929608))) (node (node (lf 13221798021) (lf 35738222026781) (lf 8634112179769926238370) (lf 3391845)) (node (lf 47830836387863) (lf 98530627489893313900199942) (lf 68726792429645) (lf 10469310492)) (node (lf 53330676293661) (lf 14698586323) (lf 17114783959) (lf 17046683712)) (node (lf 130303739125925) (lf 9224371956933029675162) (lf 3424537) (lf 130303739125925))) (node (node (lf 9887797112474236461060) (lf 139100905906333) (lf 1062975421309026468) (lf 3539315)) (node (lf 102815008792731) (lf 8560226109437932765320) (lf 7449960551) (lf 11543085096)) (node (lf 15235080355) (lf 990910679573217428) (lf 16846119099) (lf 125357748158536)) (node (lf 16040583343) (lf 123709890977949) (lf 3522861) (lf 16040583343))) (node (node (lf 1187857) (lf 139650796044446) (lf 1908841) (lf 12482723847)) (node (lf 86322065875085) (lf 5436448837) (lf 974947) (lf 11543371820)) (node (lf 1026915284114751620) (lf 9076798001593970114710) (lf 9408965512754617893054) (lf 139652204838996)) (node (lf 417811) (lf 1826911) (lf 3227975) (lf 417811)))) (node (node (node (lf 1335431) (lf 1396180759831953430) (lf 1859683) (lf 3539285)) (node (lf 15944596496389) (lf 125907840344261) (lf 16040943843) (lf 12482723864)) (node (lf 12819095707) (lf 6510223433) (lf 8389566549) (lf 139650460008506)) (node (lf 32438613270563) (lf 15101272265) (lf 3547567) (lf 32438613270563))) (node (node (lf 581639) (lf 68723839311917) (lf 107598678076773038304280644) (lf 3539301)) (node (lf 117658348609670) (lf 8486466157489704943750) (lf 130307900350637) (lf 10469531676)) (node (lf 87046201075363972919820304) (lf 14698569875) (lf 1908953) (lf 14362001475)) (node (lf 6936768500368374268044) (lf 51133398294557) (lf 3375389) (lf 6936768500368374268044))) (node (node (lf 647199) (lf 4362592303) (lf 108203214782563847118798886) (lf 3219847)) (node (lf 981871590655615122) (lf 647245) (lf 140203773485287) (lf 647208)) (node (lf 24741763391523) (lf 1761367) (lf 139105000063196) (lf 14228774996)) (node (lf 3288719401) (lf 139103322218709) (lf 3473719) (lf 3288719401))) (node (node (lf 11879456905) (lf 581699) (lf 7047274569) (lf 1597575)) (node (lf 121506840682645) (lf 14832771277) (lf 811091) (lf 123156845821996)) (node (lf 3154452519) (lf 48934106603545) (lf 1024097) (lf 138552827412566)) (node (lf 1466515) (lf 123710025195735) (lf 3424585) (lf 1466515)))) (node (node (node (lf 873787397950718084) (lf 94905178115550791936065562) (lf 7181492323) (lf 3490135)) (node (lf 14295408787) (lf 125908377247941) (lf 1941613) (lf 647192)) (node (lf 14966841503) (lf 123709085524113) (lf 1040503) (lf 647232)) (node (lf 129204227498147) (lf 14832853203) (lf 3211535) (lf 129204227498147))) (node (node (lf 1630343) (lf 12685107357) (lf 107598678076773038304034852) (lf 3506535)) (node (lf 10330320810210796666888) (lf 99135754527527676485861384) (lf 130307497500845) (lf 13892812828)) (node (lf 123156108132508) (lf 102762089264516544363790356) (lf 17114833147) (lf 16912449603)) (node (lf 7449600047) (lf 53332555767837) (lf 3178789) (lf 7449600047))) (node (node (lf 1302673) (lf 4228341791) (lf 131407277777123) (lf 3441021)) (node (lf 18143888236565) (lf 1679555) (lf 909421) (lf 15033172008)) (node (lf 55528088969221) (lf 103367511432038389123694614) (lf 139104060407996) (lf 16913129596)) (node (lf 4362477613) (lf 139103322218653) (lf 3211583) (lf 4362477613))) (node (node (lf 7674638256168252833928) (lf 1630403) (lf 7047258153) (lf 14228185172)) (node (lf 8117414157133615939724) (lf 13758931085) (lf 2056439) (lf 12482773050)) (node (lf 95668720124038) (lf 53332287332377) (lf 3162371) (lf 138553498501216)) (node (lf 1466533) (lf 140202833862815) (lf 3162443) (lf 1466533)))) (node (node (node (lf 10000343173) (lf 9224227824150619963546) (lf 15369789603) (lf 3211615)) (node (lf 1237015) (lf 8412634141899923931268) (lf 8389501029) (lf 15301640216)) (node (lf 35736342749209) (lf 5839167571) (lf 2089207) (lf 15033172032)) (node (lf 90673421238059478307651620) (lf 16846151899) (lf 3358995) (lf 90673421238059478307651620))) (node (node (lf 40134926082057) (lf 139100906021021) (lf 130307497435301) (lf 3441009)) (node (lf 10330573015638421438472) (lf 128107668906183) (lf 1067481769849749676) (lf 125354795368476)) (node (lf 2617548835) (lf 119311307530437) (lf 17114816747) (lf 13422420040)) (node (lf 12819226795) (lf 68725718491165) (lf 3457321) (lf 12819226795))) (node (node (lf 1433759) (lf 140200551866543) (lf 9076870068535266394310) (lf 10469212167)) (node (lf 51129237020685) (lf 1925315) (lf 974965) (lf 102266124582956)) (node (lf 15369281699) (lf 8191327264458147414166) (lf 1148555360443678910) (lf 123159530176596)) (node (lf 11879694480) (lf 9298167940976811344076) (lf 3408193) (lf 11879694480))) (node (node (lf 14161191059) (lf 46734412161093) (lf 128108608659657) (lf 15436144742)) (node (lf 6375612447) (lf 647239) (lf 2056419) (lf 12482895930)) (node (lf 10920688686960707141640) (lf 119311441764553) (lf 3252619) (lf 138553901154406)) (node (lf 1548437) (lf 1843297) (lf 3342667) (lf 1548437))))) (node (node (node (node (lf 1335429) (lf 1396180759832051750) (lf 1013431976714698912) (lf 3424597)) (node (lf 1220629) (lf 55531042086981) (lf 15906726115) (lf 10469212184)) (node (lf 12819112095) (lf 1827023) (lf 1728691) (lf 125356808634426)) (node (lf 10920940892388331913224) (lf 123709622493385) (lf 3449251) (lf 10920940892388331913224))) (node (node (lf 73735) (lf 68723839311931) (lf 1876069) (lf 3424613)) (node (lf 5838675991) (lf 127008023060679) (lf 68726792429613) (lf 94568469331996)) (node (lf 35736342700049) (lf 14295916691) (lf 16577781975) (lf 13423370312)) (node (lf 130303739125901) (lf 1810525) (lf 3473689) (lf 130303739125901))) (node (node (lf 95118293082253) (lf 1135011022429847708) (lf 1062977070777794724) (lf 3252619)) (node (lf 102814874558611) (lf 8560262138234951729288) (lf 7449960495) (lf 12482723880)) (node (lf 15235113123) (lf 972894631594852500) (lf 2072701) (lf 138551887888456)) (node (lf 1450033) (lf 139103053766869) (lf 3359031) (lf 1450033))) (node (node (lf 1140957193) (lf 139650795946142) (lf 7047274597) (lf 12483354682)) (node (lf 121506572230805) (lf 6241755205) (lf 974931) (lf 13892943916)) (node (lf 1368103) (lf 1777753) (lf 1040509) (lf 123159664394326)) (node (lf 3959840803) (lf 69825498701911) (lf 3342663) (lf 3959840803)))) (node (node (node (lf 1335443) (lf 11437512784544167936022) (lf 6913040483) (lf 3359063)) (node (lf 46731190542357) (lf 125908377215173) (lf 16040943787) (lf 524312)) (node (lf 14966579355) (lf 5436416017) (lf 7852564565) (lf 548928)) (node (lf 58827831877675) (lf 1008925627905638600) (lf 3383707) (lf 58827831877675))) (node (node (lf 1122439) (lf 68723839311901) (lf 107598678076773038304280612) (lf 3359079)) (node (lf 13745439023113) (lf 1646665) (lf 139104127639725) (lf 13087506460)) (node (lf 123705863954589) (lf 8043744303020015894674) (lf 16510681304) (lf 14362894422)) (node (lf 8707709976289488486564) (lf 68725718605853) (lf 3522845) (lf 8707709976289488486564))) (node (node (lf 647215) (lf 4362592287) (lf 108203214755541699262988326) (lf 3375485)) (node (lf 981886983952629915) (lf 745551) (lf 140203773452463) (lf 1695784)) (node (lf 55528088969251) (lf 103367511432038939215151174) (lf 139105000063164) (lf 14362001487)) (node (lf 35737416605737) (lf 123709890928797) (lf 3506487) (lf 35737416605737))) (node (node (lf 14026940553) (lf 680003) (lf 7047274537) (lf 13422878792)) (node (lf 121506572181645) (lf 15906513101) (lf 811059) (lf 126455380754476)) (node (lf 6912548903) (lf 53332287348761) (lf 1024065) (lf 139652339056726)) (node (lf 12550824099) (lf 140202833862875) (lf 3457353) (lf 12550824099)))) (node (node (node (lf 1089541) (lf 7010609527555859234970) (lf 6913024035) (lf 3539287)) (node (lf 10537312389) (lf 125907840311429) (lf 7315742821) (lf 14227767320)) (node (lf 8191210140627843104918) (lf 1008921229322191048) (lf 7986798679) (lf 1695808)) (node (lf 129205167038635) (lf 16846135515) (lf 3244303) (lf 129205167038635))) (node (node (lf 1122313) (lf 16980091067) (lf 130307766132963) (lf 3539303)) (node (lf 10330573015638421454868) (lf 119310502125765) (lf 139104127393965) (lf 116558702215196)) (node (lf 123156108132496) (lf 102762974726248130400632852) (lf 16980599019) (lf 16913031292)) (node (lf 11879702695) (lf 68725718556749) (lf 3375401) (lf 11879702695))) (node (node (lf 1433745) (lf 8523341883) (lf 128108608643271) (lf 3539325)) (node (lf 18143888187405) (lf 1794253) (lf 909393) (lf 15435874344)) (node (lf 10773348923200854310916) (lf 119311441748167) (lf 2089087) (lf 17046683727)) (node (lf 35737416572945) (lf 139103053717709) (lf 3277119) (lf 35737416572945))) (node (node (lf 82814444134824463330082835) (lf 1728707) (lf 57731139051561) (lf 14362001415)) (node (lf 8117414155484147122316) (lf 15906611405) (lf 2023651) (lf 12482797626)) (node (lf 126455515504774) (lf 48933972287513) (lf 3187075) (lf 139653010145376)) (node (lf 1466517) (lf 140202699612375) (lf 3195211) (lf 1466517)))) (node (node (node (lf 11074084997) (lf 9224218816401005428890) (lf 15772475619) (lf 3440993)) (node (lf 1677910035) (lf 8412670172895966150788) (lf 7315693645) (lf 15435874328)) (node (lf 18143888220177) (lf 6107603027) (lf 2023655) (lf 15301640256)) (node (lf 90673421238059478307602444) (lf 14967070875) (lf 3391763) (lf 90673421238059478307602444))) (node (node (lf 79174032212100) (lf 12684992669) (lf 1062977070778040516) (lf 3482023)) (node (lf 1269787) (lf 128107668971721) (lf 1135037413930401964) (lf 126454307012636)) (node (lf 87650737709102135901454371) (lf 121510330785989) (lf 17114816731) (lf 116561655005256)) (node (lf 16040452267) (lf 105181121531399715726917660) (lf 3506473) (lf 16040452267))) (node (node (lf 1695903) (lf 140200551866527) (lf 9076870068535266394278) (lf 10470088732)) (node (lf 85837127663781805736280076) (lf 1925339) (lf 958563) (lf 11543248940)) (node (lf 11611185285) (lf 9076798002144061571222) (lf 1148555360443547838) (lf 125358553464916)) (node (lf 1466419) (lf 8265136760400524181660) (lf 3440961) (lf 1466419))) (node (node (lf 10403111059) (lf 55530505183301) (lf 15638257865) (lf 16912449543)) (node (lf 4228112407) (lf 778319) (lf 2056403) (lf 13893058618)) (node (lf 10920940892388331929636) (lf 14564384981) (lf 3285391) (lf 139653412798566)) (node (lf 1351829) (lf 106389051217826615441096736) (lf 3178833) (lf 1351829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11323c1c28f0685 0xb820b8c1710996 0xcea3c2c3c907b6 0xd4a19ac33509c2) (w 0xcee28d80a706de 0x5bc22684ef040d 0x4c409780628f0f 0x14f429f82e08f13)) (q (w 0xf8e16f83e28f17 0x17e23c6c3cd0a99 0x4169857b0c8e 0x15402b82608f1f) (w 0xf0c1e882e08f23 0x1e5632986048f27 0x1e5e1e383d705c1 0x18a23ccc32906c9))) (q (q (w 0x15f42bd479b8c7e 0x19342ca457b8002 0x15f600080510af2 0x5923cec6490bbd) (w 0x171a3cfc005001e 0x1e8e2ed87a18cb2 0x73c0b78269040e 0x196431747a58a32)) (q (w 0x10bc22686230c5f 0x1464207815302de 0x194632986508f4f 0x166a2c5c58b0c15) (w 0x179c2c1c0510b06 0x1134277820a8b37 0x264100460b8a32 0x1eae32985a28f53)))) (q (q (q (w 0x11323d6c32306b5 0xc2c26d47af82de 0x13743d747b1892a 0x15cc3a147b389be) (w 0x1ede19285088f6b 0xd7a3dcc295087d 0x1fc05447bb8646 0x14ec284407f8216)) (q (w 0x1ef605f82128217 0x11722e8c58d0ba1 0xc8c1b047bf890a 0x1f0e1e683448f83) (w 0x1f0a3e2c3d90aa1 0xf3c1a247c38712 0x1f2628e852e8f8f 0x9a23e5c56f0e8d))) (q (q (w 0x172e0ec85cb0f3a 0x1f36281833d0885 0xb4c2ca864d0bed 0x19642d047cf80a2) (w 0x82405b85c78b8e 0x1f4e08780cc8fa3 0x110a3eac4230a11 0x1e842db47d7883a)) (q (w 0x1f6e17885548fb3 0x14ba3eec24b0f49 0x523efc51f08f6 0x189a3f0c6f90cce) (w 0xc9c04246278c92 0x19d43a680628fc7 0x1cae39580148fcb 0x170a3f3c4b30a9d))))) (q (q (q (q (w 0x14941af47e98ca6 0x1fb618e83388fd7 0x153c2aa85370f2d 0xb1c175829e8fdf) (w 0x194c31247f18592 0x16be2c685ae8fe7 0x1fd60dc810700c5 0x1fde314863f0c11)) (q (w 0x1fe61398275058d 0xab23fdc28f0885 0x9a23fec51f0a42 0x14d42a647ff8496) (w 0xbcc178854c9003 0x58425984409007 0x201e0ac8200900b 0xb82404c1bd00c5))) (q (q (w 0xd12405c5370a72 0x8f42a8480d8a06 0x87c0838808847b 0x15043c048098436) (w 0x94410d880f8a76 0x64c10f48118492 0xfc4292855e9027 0x97412f8062902b)) (q (w 0x17de2fb82d2902f 0x82240cc28f087d 0x181a40dc51504ae 0x207632a86078c92) (w 0x4d609a80550271 0x944264846f0f0d 0x6ec03141398a2a 0xa2c1a141bb80e2)))) (q (q (q (w 0xc941a1481f8f2e 0xfb4194835a9043 0xa3c23e84429047 0xc941a448258832) (w 0x4240388062904f 0x166431c85d69053 0x1ec1cc80cc8b33 0x183e32c860e8baf)) (q (w 0x18e61e683890695 0x5fa413c3c7104d 0x1b6a415c46b02de 0x1f7c3bf820702de) (w 0x14640b78206905b 0xa9c23e8460905f 0x1e4a418c4190a4e 0x20ce2aa854f0a6e))) (q (q (w 0x20d623c830d0565 0x13ae2a484eb085d 0x9a441bc79d0b49 0x20ee14984429073) (w 0x13f420d87930a99 0x16a631085a8907b 0x17ea41fc0490365 0x61a2bfc2d30afe)) (q (w 0xa5422245fb82a2 0x14dc27f881e9083 0x14d439d87591016 0x210e09086a2903f) (w 0xddc422c03d0179 0x2126240852e908f 0x213627a884b871a 0xcd2422c1231089)))))) (q (q (q (q (q (w 0xa043f6484f8502 0xe0c3a4876f10a3 0xdcc4274853871a 0x214e1b38852909f) (w 0x215621984ed0671 0x215e20784a1085d 0x21661ba812b016d 0x46442180f50d85)) (q (w 0xa04239843490b7 0x1a8c01e86da90bb 0x214c3bb830d056a 0x16142c485eb0c12) (w 0x125421a86250c52 0x18a61b382810a1e 0x16e2429c40f0859 0x61c21a885f8fe6))) (q (q (w 0x12dc37981d502a6 0x1eac3024861892a 0x4ac42780bd0f57 0x20cc2aa8777074e) (w 0x218e1bb87590e76 0x4840e788390179 0x90c12086c30de6 0xf41bb88630442)) (q (w 0x1e14121855490cb 0x219404788678d86 0x1b6c125803d10c2 0x14ec38685370d46) (w 0x143c39d87591016 0x14d439284650502 0x16f431f85a690d3 0xf40c380bd10d7)))) (q (q (q (w 0x21be095886d83b2 0x143c302862510a9 0x17e62fc82d28c0b 0x1a8c392803d10c5) (w 0x13d436d852f0c52 0x61a314c53510d2 0x1b6c0e786a3007a 0x18a412087250de6)) (q (w 0xa0430285850b72 0x92c43246058a6a 0x1bcc25b86a30e4a 0x202c29d870d02a6) (w 0x181429a873b0eb2 0x16ea302c5350db6 0x218443346298f3a 0x1a8c392803d011e))) (q (q (w 0x1d6440585370db6 0x14d4140850f0e76 0x18141b3852e8f3b 0x181643484f50f3a) (w 0x14d430284770db5 0x10fc0fd87da8c0b 0x1e7625884fd0882 0x20b43edc7d90309)) (q (w 0x5bc28c803d03b2 0x1a8c39281e10496 0x1dfc36d84650a5a 0x1f6c417482d88f6) (w 0x1f6e0f0824b02de 0x14ec386882d0f39 0x1dec39d87591016 0x2112302c5350c0a))))) (q (q (q (q (w 0xbd4222479d811e 0x21160b08200905b 0x1552430c6490b75 0x1f42431c2ef05da) (w 0x29c090808f06da 0x1a8c0f0824b0a36 0x1c34361876f0fa3 0x219629a87250a76)) (q (w 0x1dfc433c1e10fb9 0x12dc23f86f310d3 0x1e4c42185550a5e 0x1d64405853709ea) (w 0x1b6c30287490e76 0x1c9429d870d044a 0x16242de47938a6a 0x16f62b987768b13))) (q (q (w 0x21943c9c3850f26 0x1c9436186050e92 0x1da432c1fb0a6a 0x4169809f0186) (w 0x16442bb85750bea 0x6c27684ef008a 0x10d40c3818f00ce 0x16ec0ce819f085e)) (q (w 0x161c2ce85c30c4a 0x17742ef858f0b0a 0x6e25084750bb6 0x14d4033c5730e49) (w 0x202c25888328187 0x90c29a873b0eb2 0x1ef407b418f90ca 0x67c217804309de)))) (q (q (q (w 0x1dec28784750942 0x14c40618777031e 0x52c36d853b0e1a 0x1cec29b87590f0a) (w 0x7fc43282430a6a 0x170c2ed858f0ba6 0x10e2ee85850c4a 0x3dc05f81e10425)) (q (w 0x14c402186f30092 0x1e14405853b0e1a 0x90c39d85370eb2 0x163c2e981ff10ca) (w 0x1c3412585350bb6 0x10e29a87250a76 0x202c07c82f90aa9 0x1cec29b87590f0a))) (q (q (w 0x7fc43282430a6a 0x2fc08c87fe817f 0x1c9429d870d0086 0x12dc2aa40438a6a) (w 0x10c11186f3017f 0x1c94405853b0e1a 0x1cec29b87590f0a 0x76443282430a6a)) (q (w 0x10e29a86db0e4a 0x21a2061c0490361 0x210c1c6852f08fe 0x11fc29740f989ea) (w 0x219c1c2877f031f 0x49427a87d10ede 0x1b0c37980f90eee 0x1c3411082430482))))))) (q (q (q (q (q (q (w 0x1c9430287490a76 0x1dba07cc5350db6 0x18143a487d10f26 0x14d4386872501f2) (w 0x43c06842138a76 0x216c3bb84070aef 0x6c13485730232 0x764287822302a6)) (q (w 0xbe425b877b0de6 0x4ec43185550962 0x1e140498097002a 0x1a8c12582130d86) (w 0x10c07c8201010e 0x14dc28087250db6 0x1ce434187570a72 0xb8c29d870d0d0a))) (q (q (w 0x14d439d87591016 0x10e09087248037 0xd2402180990d85 0x202c27f87ef05e6) (w 0x1cec00d87650f2e 0x3e629a87590a6e 0x3e412180430d85 0x10e29a86a30a6a)) (q (w 0x11dc3bd84b10f71 0x14bc1c587490db6 0x202c27e84f508ca 0x6c3b2873b0eb2) (w 0x7f41a440f98a6a 0x1fbc29b879709fe 0x1cec3ac801b0eca 0x177c3ff42138a6a)))) (q (q (q (w 0x54c0c385bb0b0e 0x90439286f3039e 0xa543a4877b007a 0x1fbc11082130516) (w 0x1d64405853b0e1a 0x10c00d87650e76 0x84e07c85350d46 0x21c3a4886d0e49)) (q (w 0xd240a983670716 0xbcc3bd86f30686 0x13fc10984b1096e 0x6c3b287971016) (w 0x10c3ac85370e76 0x10e07c85350d46 0x1b6a07cc59500a1 0x1f0a021c5350086))) (q (q (w 0x16342d5421383fa 0x161632485a485c7 0x161e053851b0411 0x14342a4881d066d) (w 0x163e14088528b1b 0x1656051809f0af9 0x78413487a30b0d 0xecc19b459d8496)) (q (w 0x105c3c743b38a1a 0x1fdc21645a5882a 0xc741b582810672 0x16ee28382008b57) (w 0x217c21745c3868e 0x17d6207846b1056 0x18160f482330401 0x16da169c5fd05a5))))) (q (q (q (q (w 0xe0c1af45fd8c5e 0x148c21085088c4b 0x1e4e04f80b88f0b 0x23cbc0a70171) (w 0x6622bac64b0aea 0x1be43c547a3891e 0xc741a946f98a82 0xf8e16c83e28f17)) (q (w 0x15862b184f50ac1 0xfc41ad84ff0ab5 0x1ee613d82c08ac7 0x1ef61ca839306b5) (w 0xa7a3e8c31d066d 0xf9c381429f84e6 0x86a1f3c7050e1a 0x85a3f7c3970732))) (q (q (w 0x14210bc21d0a02 0x7340ed825b0b32 0xd7427c8362843b 0xd8e266855c86bb) (w 0x1442c9864b0b61 0xe5c1c9855e8b33 0x99402e82629017 0x9960ca814884c7)) (q (w 0x86240ec5430431 0x1c43fa48338326 0x174e32c85d28feb 0x60a421c195035d) (w 0xa04158485382de 0x15e62bc800090b7 0xc74431c0a706a1 0x149c153845c90cb)))) (q (q (q (w 0x21a61f8840490cf 0x1324438c40f0899 0x1fe018807e90e7 0x1e8a2ebc0e70bad) (w 0xbc02047a3837e 0x2ae01880aa8083 0xaa2155c2750555 0x9d415642a984ea)) (q (w 0xfe618383f8855b 0x10921fdc30707f5 0xc24269442584f2 0xa76139829c89a7) (w 0x5d2197c277065d 0xc2426841758066 0x5de019817689a3 0x2a2056c0310159))) (q (q (w 0xc0c18b40a98062 0xc0e1818318862f 0xa6a01fc02f007d 0x9d43fe429b84e6) (w 0x1ff618388288633 0xc420ddc3090375 0xb415242fb85f6 0xc4617f83ea854b)) (q (w 0x18921f5c1e11035 0x14640b846258a42 0x206e13c883c82e3 0x2192414c50f10b9) (w 0x11ac3d3483d86da 0x1fc63fc87f08f4f 0x16aa3eec2230fb9 0xdcc3ce45ab8a1e)))))) (q (q (q (q (q (w 0x169613885a486e7 0x21b23cec50f10a9 0xa42ca47f988f2 0x215623c886e8b2b) (w 0x210ec1d90439 0x165c02840018b02 0x1462c980508b03 0x4fa03bc59f00ed)) (q (w 0x190c279413f8b66 0x13ce32284f28b27 0x17ba09fc659027d 0x18fc31945978c7e) (w 0x16ce31085f08b3f 0x1da2f7c6210c29 0x194c2c940778ca6 0x17b632485ec8b27))) (q (q (w 0x17022e2c5e10b89 0x192c30d45c18bc2 0x14632580508bc3 0x17da2bcc64d0af1) (w 0x191c2f245f18c9a 0x62ec80008bcb 0x5213cc2790029 0xb5400a427384e6)) (q (w 0x9de13b801485ab 0x5216ec2dd0029 0xb6c00a427584ea 0x1766393801485b7) (w 0x522fbc6e10029 0x1cec00a46158d96 0x188635780148c37 0x52319c7330029)))) (q (q (q (w 0x1c4400a463f8e5e 0x191634880148c87 0x52323c7370029 0x4417040158e62) (w 0x2600482e08023 0xb82009c01305c1 0x9b415242e18cda 0xc1415542a585fa)) (q (w 0xaa618282a88557 0xc62156c3050559 0xd413a4305860a 0xb8633882e084eb) (w 0x17da18cc66f0bb1 0x198430a45d98cc6 0x1856342861a8bef 0x18ca30dc65f0c41))) (q (q (w 0x19e431f46218cfa 0x18fe33a872a8c67 0x1912321c66b0c85 0x1a0432346458cb6) (w 0x5633d80148c8f 0x1f72324c51b1079 0xde442a464b83c2 0x194e00886428c9b)) (q (w 0x18fa32cc2730691 0x32c16d465f8022 0x32c0f8821e8197 0xd1a065c54505b6) (w 0x7bc10f466189fe 0xe642a280cb0cc7 0x7c40f782da8197 0x19c620d85088cdb))))) (q (q (q (q (w 0xd741af85270555 0x64c40e80128a4f 0x19f627f83448ceb 0x1a4629184cd08b9) (w 0x61a28ac515040d 0x8ac36e46af82a6 0xbcc14d46cb844a 0x106422184410dc3)) (q (w 0x88c354471188f6 0x215a393c6cb0d4e 0x60a395c1530a1e 0xd4a397c169029a) (w 0x1e9a398c5cf0bde 0x1652399c50f0942 0x14742af473782d2 0x1cde0b687368e77))) (q (q (w 0x20d232fc0130cbd 0x1d1a3d3c03d06f2 0x186a3eec77d08fe 0x1f8230dc0130022) (w 0x12dc41ac0130022 0x15442aa85370a72 0x215615382c2907b 0x215e41787d902fd)) (q (w 0x61a42ec7a1105d 0x11e40ec882910be 0x4c2ec4865807a 0x147c0c745d98022) (w 0x14e425b800890db 0x21be2a885550a6e 0x20f242dc47710b5 0x165c2d3483d90de)))) (q (q (q (w 0x21de1c2852e90eb 0x1284414487988fe 0x20f637f883c90f7 0x1c5c43780130ca5) (w 0x14e42aa84b7095e 0x17042f946538aa2 0x44004864290df 0xc8419b487d8026)) (q (w 0x176600485d890ff 0x4fa440c0390305 0x165209fc18d082e 0x63605e80b70076) (w 0x220e01e8479030d 0xddc297847f0df5 0x2441a488586ce 0x11dc140879c906b))) (q (q (w 0x22261c28848910f 0x5bc235840f089d 0x17842d8488b8a32 0xec07e812d0622) (w 0x2e405b86490722 0x1e542d485ef066e 0xc741b685c90b9e 0x3740cf45b1814e)) (q (w 0xec416940dd8d0e 0x70c26943a98752 0x11021d8c45d08c2 0xcda2f0c41908f6) (w 0x22361ba808f076a 0x21e2447c60f0b41 0x48435d48798a42 0x121426848918256)))))))) (q (q (q (q (q (q (q (w 0x22560a9842e9127 0xdcc2d18795109d 0x2e2427c08f076a 0x186a44bc029004e) (w 0xddc443461b8012 0x1c4c23f8720910f 0x10bc414840f1133 0x1c5c43e489b88ca)) (q (w 0x2276121855090fb 0x227e12484c30ab9 0x154a32fc0090cbd 0x772450c5370956) (w 0x117a02ec05d00aa 0x10bc0bf840d02ce 0x125c208842e881b 0x229642f81809147))) (q (q (w 0x2400980110bed 0x166409646cf8d9e 0xc7c1c88336825b 0x9bc13583388723) (w 0x15fc30c83be84d7 0xcdc1738338877f 0x9dc13c850885cf 0x90412186a68aff)) (q (w 0x186612186aa8b33 0x17e220bc417089d 0x15e42bd80f9098e 0x5fc00c8184898f) (w 0xcdc17383be8033 0x20fc00943918722 0x49c05e43bf82b2 0x53c217483f8076)))) (q (q (q (w 0x74c0ec86de914f 0x22ae124855c9153 0x2f2329c6530dbd 0x21f205ec03b023e) (w 0xbea456c5370a72 0x1d3432f42e585ca 0x2400886468cbf 0xce23a6c7550026)) (q (w 0xb4c00083210116 0xb4e24f84970856 0x61224bc2550411 0x61a09ec187027a) (w 0x111224fc03902aa 0x107413c48af883a 0x22ce09385809163 0x1cde10387370411))) (q (q (w 0x14222fdc0390bf5 0xe0420248b58652 0x225c13587ce8703 0x229e20988a6912f) (w 0x1b0a2b2c48f0ac9 0xc7c19948b7847e 0x22ee0f0882e9173 0x1e5414481550f39)) (q (w 0xfc41c048bd8fe6 0x197435687ce8703 0x17e4209857a8cbb 0x1ab629e855a8827) (w 0x125a3e7c4ed089d 0x10b224bc1e10146 0xe405c48bf8822 0x101c15f84049183))))) (q (q (q (q (w 0x230e1ba83b2857f 0x18223e8c36d0fa1 0x24c10048c58b2e 0x147442548c7847e) (w 0x1fb61b687ec9193 0x5042f086e10885 0x11742678175000e 0x133e28f841908c2)) (q (w 0x82a370c5ef0b9d 0xe0c43448cb8e62 0x233e23d84ce919b 0x23460478121108d) (w 0x234e21684ed0665 0x235619c87ab0171 0x235e29083830a5d 0x117446cc1c302e9))) (q (q (w 0x1c2246dc51f08c2 0x61246ec6fb08fe 0x93407c48df82de 0x5ac26348e1849e) (w 0x9f418780a1014a 0x1e2c227844b0506 0x185c31b82b10566 0xa8c1bb803d0be6)) (q (w 0x130c455820684fb 0x81e28c816f089a 0x1eb2225c503068d 0x112c22144c787e2) (w 0x13c41a748e3851e 0x18d42e885ef105e 0x14640b7844f0c6e 0x20bc370834e8c6b)))) (q (q (q (w 0x11c431a84ef09da 0x138c42e46358a32 0x54c41585f50b6e 0x78c0f2857890bb) (w 0x74c25085f491cb 0x2842be48e782a6 0xfa42c040a5814a 0xbc433e43e98bf2)) (q (w 0x8c14e48e98cc2 0x23b62cf85cc91d7 0x23be0b7882f08a2 0xa92478c1050151) (w 0x2f405380a30b36 0xb8c0b8844f016e 0x1464301860d0c5e 0x15cc391459b82de))) (q (q (w 0x234439148f38eea 0x10b40a782d291eb 0x1fcc45e817f11ef 0x143c31b86310b82) (w 0xa942f285f891f3 0x23e4226844f098a 0xcd43f683b9075a 0x23c28c816f0b36)) (q (w 0x4840ec840f0a1e 0x1d4c39a867f0e46 0x130c15085628773 0x4e4226844f0f02) (w 0x5bc28c87a10c5e 0x83447288e08273 0x166e31b85d10416 0x2c401d84d5089a)))))) (q (q (q (q (q (w 0x188c0c2849f085a 0x14640b781390b6e 0x1d4c39a867f03b2 0x1db4290840f0a1e) (w 0xee61dc872306da 0x16dc31784d50899 0x103c28785f51056 0x17e60ec816f0a32)) (q (w 0x18ec30082fb09b5 0x132c04f862f0002 0x63405e80b702e2 0x239412780f8831b) (w 0xec2ca820b041a 0x18bc2c48171030a 0x14642d085a70f42 0x1ab217dc1d902de))) (q (q (w 0x1e04189874d07e2 0x130c26482c31046 0x166c227844d0542 0x61401b803b0162) (w 0x1db429081390b6e 0x10ac17d818d06da 0x4840ec85f9029e 0x23c3a987350cfe)) (q (w 0xa2413d840f07fa 0xe3415783b9050e 0x120c391816f0a32 0x109c47984650892) (w 0x4e62d488f48163 0xeb4276815511ed 0x23c19a8339110e 0x63614083770a1e)))) (q (q (q (w 0x63430682e311e9 0x11fc3a381390c56 0x1cd433f80b10efa 0x237a058c4650ea6) (w 0x1df4232872303b2 0x12043a3803d08f6 0x6362df80b10ef2 0xa0c05085a504f9)) (q (w 0x1fb4173878b075a 0x145c18e82a30fa2 0x183c1718377011e 0x2862d187950b42) (w 0x12043a381390319 0x1e02058c0b10ef2 0x4e626184c90ac6 0x1b620c6c1110151))) (q (q (w 0x1b8432440b18162 0x31c10d427d8b0e 0x7bc419428983e2 0xa9219ac2890c8e) (w 0xc8422785790bc6 0x154a1dcc4e7063a 0x218a215c349087a 0x138426e870307ce)) (q (w 0x10f61eb883487cf 0xd2429c82951069 0xd12215c8a10856 0x106c41a44e78a0e) (w 0x1bfc2a583d7088a 0x10ae37f842a8ac7 0x166e29b84ab0a9d 0x10ac1e383d7106a))))) (q (q (q (q (w 0x5743f083270dfe 0x1c32215c1fb02c6 0x177c13482510f92 0x1bec090888310c2) (w 0x1f1c147843b0d52 0x16960a58389068e 0x73c2d285710e09 0x1c2c37a868d045a)) (q (w 0x1b743f083270856 0x58c0b0815d0d8e 0x1c2420c84608857 0x1e84105816702de) (w 0x1b1c01e80bb0b42 0x138c26e852b0a5a 0xaa437d812b06ce 0x1c0c053838b0cce))) (q (q (w 0x169637a868d06fe 0x7ac1a382990fc1 0x1c2a2fcc50703da 0xd1c1ca85630ae2) (w 0x17e410086f50696 0x5222b1c42b0b4a 0x9240b383e50aca 0x161c10583e706a2)) (q (w 0x2ec2d087a10c1e 0xc943818013014e 0x1bfc27c84ff0646 0x159627184e109ba) (w 0x1c3438486f90f09 0x824105825102de 0x1bfc05d85a10f42 0xaaa300c4e309ba)))) (q (q (q (w 0x1c0c29083610fbe 0x1594300809d014e 0x17e437a812b083a 0x1bec01e8379052a) (w 0x1a343638563051e 0x199c21587050b4a 0x149c08780ce8acb 0x1f8c38180e90732)) (q (w 0xc9c333809d014e 0x1be420c8508819f 0x5bc38687090a3a 0x1e84104820b04a2) (w 0xd1406780bb0b42 0xf42b287e1064e 0xa6414a86fb06f2 0x17e41008563051e))) (q (q (w 0x1bd4363868d0256 0x137437f87050b4a 0x612067c42b09c6 0x15bc38540e98c52) (w 0x158e37a87c3021f 0x13740b782a31195 0x17822b2c4e309c2 0x1594384847b0f7e)) (q (w 0xaa441a80a706e2 0x13e419183250e06 0xa5437d85630a06 0x1a3436386ff051e) (w 0x158e333842b019e 0x111412384ad1069 0x112c1e783c10796 0x8042b186390696))))))) (q (q (q (q (q (q (w 0x10ac06783890bf2 0x12c441a40cf8dfe 0x2a2123c6ff0956 0x15cc37a442b800a) (w 0x1f0c2b2c7050ac7 0x33c383850b0e16 0x17e60ec88828b4b 0x2ea300c5730e09)) (q (w 0x61c2df85a9014e 0x1a3437d8477007a 0x1c141b3838b024a 0x2ea092c6390696) (w 0xf4314c18710d6 0x220c46e46ad88ee 0x10c431685c11056 0x1534297849508ca))) (q (q (w 0x137c092827b067a 0xc8c38184ff09f2 0x54c12186a90d1a 0x1bd412086dd039e) (w 0x1b1c285870b0b4a 0x1802092c0cf0e0e 0x1c2c37a8125079a 0x49606787070a16)) (q (w 0x1c14370c3cd0aa1 0x169427f81250ac6 0x33c383850b0e16 0x153c1e18246819f) (w 0xf442aa41258aa2 0x14e429b8247106a 0x9a2092c6ff024a 0x48441c45638bbe)))) (q (q (q (w 0x1b1c0e7825111a2 0x6c42686fb0d1a 0x90436e86f50442 0x169609282430d52) (w 0x9441f2873b0e19 0x183c2c386490492 0x29c05b85a10f42 0x138c46b870306da)) (q (w 0x1aa437a8121011e 0x143c38381250486 0xbea37cc50d0e16 0x23443fc8151029a) (w 0x120438486fb06ee 0x48437c846508f6 0x199437b86fd011e 0x90436e86f509be))) (q (q (w 0x169409282430d52 0x1c1c286870b0d8e 0x1a3406787010a1e 0x18d2067c6f50c02) (w 0x48c05b45a58546 0x147429a85088c6b 0x1bfc1e3843c8df3 0x91c4208834887b)) (q (w 0x1cee37f85390a6e 0x14bc28e856b0e19 0x5743fd478b8dea 0xd9c3c547bf883a) (w 0x10740ae84428fc7 0x142c38087070682 0x11321a0c0cf0a1a 0x5bc264820b11da))))) (q (q (q (q (w 0x1c2438180a708de 0x147428f85210e1a 0x1b1c27184df09ba 0x20e61c6852e9067) (w 0x2e41f3803d0df6 0x33c04385a90bde 0xf9e38180a70d8e 0x173c10482510de9)) (q (w 0x138c26e870d07ce 0x1c0c05388330fc6 0x1c1442c86f487cf 0xe34171884d8e02) (w 0xd4415486170716 0x1c241f2842108c2 0x9240b3816f0abe 0x137433382090416))) (q (q (w 0x33c04384e309c2 0x1c0c05387e30d8e 0x2132270c8330a5e 0xf437d838b071a) (w 0x13842e785a90172 0x29c1f385350a5e 0x1f8c36380cf010e 0x2da1f3c7031066)) (q (w 0x1802270c351111e 0xf9e1f386f511ae 0xf9c38583410a5d 0x10f21a0c68d1066) (w 0xf9e2a785550a6e 0x1bea3f1c1fd019d 0xd9c1c5884d8ff2 0x218e36380cf010e)))) (q (q (q (w 0xf342a8856b0085 0x33c043864d0e0a 0x18bc103464d8d8e 0x1c3440f88878f42) (w 0x1e9441582510b6e 0x193437d847f0e12 0x137c09086cb10c6 0x264354846509c6)) (q (w 0x74c067868d1066 0x1bd436386dd02a6 0x20f4257843c84a3 0x1edc123443d87ce) (w 0x1c1c20e815d0e76 0x1f8c1f3843d04a2 0xd040f5868d1066 0x1f8c092856484a3))) (q (q (w 0x944380850f0e0e 0x1c2c2b786f484a3 0x26c3f0425184a2 0x94612880cf012a) (w 0x33c30081fd0249 0x1434385850f0e0e 0x33e37a82510e02 0x1c22128c481087d)) (q (w 0x16242f0818502de 0x23443fc85a70296 0x11e40ec808f0242 0x1aa21a0c377007a) (w 0xd0609283410486 0x1bec24081fb0881 0x206c09286f50682 0x14ba1a0c68d0dfe)))))) (q (q (q (q (q (w 0x13d439d83430876 0xe241e6854d09fe 0x1b1a1f3c6ff1036 0xd061f387010682) (w 0x14e429b83d11069 0xf9e37f854f0aaa 0x183417188d10d8d 0x90c354808f0fda)) (q (w 0x1a3421dc281019e 0x2da21ec8d70e06 0x159609083370f56 0x1a341b680a7011e) (w 0x15341d383d50d52 0x1bec1c6852f09ea 0xc741f380cf087a 0x10f638388d70e06))) (q (q (w 0x2132326c10907f5 0x1c22365c47f110a 0x484365873b91ce 0x1aa43468153011e) (w 0x90412186c70dba 0x1bd4067843d0a52 0xd061f383410e0e 0xf342a681fd0cf9)) (q (w 0xf9c1a087010712 0xf9e2e088828683 0xbcc41a443d8c5a 0x13fc29c85370686) (w 0x220c37d47a58dfe 0x1c24316847f0b82 0x73c13d85f5086a 0x7f436e863902a6)))) (q (q (q (w 0x125437a80cf0482 0x1e942a8870708ca 0x1b1c1e683410a5a 0x1cec36346398d1a) (w 0x1a3239dc0cf08fe 0x1f8e36382e311a2 0x18b421a81530d8d 0x1cec37d82810fc6)) (q (w 0x1aa441a84af0dba 0x1bfc1e883d50786 0xd0424a86f5019e 0x18e4380870708ca) (w 0x15442b5801a8dff 0x1bfc31c87010dea 0x17d436587088dff 0x54c0e7808f0242))) (q (q (w 0x90c36386a90d1a 0x125437a80cf0dba 0x1c0438385290682 0x1bfc12086ff0c72) (w 0x1a3405088d08c73 0x1bdc37e82430d52 0x1c02050c0cf0cca 0x208c38180a11042)) (q (w 0x1c2415586fb0d8e 0x11ec24084390a96 0x14a431c8125048e 0xd0437a86670a5a) (w 0x2bc346424788ca 0x183c2d983530562 0x16ac21686230c56 0xc74067840f0502))))) (q (q (q (q (w 0x16ae1b582a30a2e 0x1e2a31cc1cf10b9 0x7142684665848e 0x16ae23485aa8d97) (w 0x49437a80a10d8d 0x1c0c2d5870708da 0xd0424a824711ae 0x286332838d0df6)) (q (w 0x11840e184cf09a5 0xd04255841908ba 0x199c1c682a90662 0x284384851f0a5e) (w 0x802092c24711ae 0x140423088db0282 0x1aa41ea855109fa 0xf446a8087011e))) (q (q (w 0x1c0c18e80cf0d8e 0xaa437d868d06ce 0x199c28f852f071a 0x162c2e740cf91ae) (w 0x10ec14080ce8387 0x1bd405381250e0e 0x1bec34688d70e06 0x1c2428f852f071a)) (q (w 0x1542050c2470142 0x14bc3d284f90426 0x2843808389079a 0x1842050c341048e) (w 0x171c05c40cf8f2a 0x148443b41258416 0x91e261855a8427 0x28637a80a10c01)))) (q (q (q (w 0x63e28f838b031d 0x1b2a1a0c3e50ab5 0x9414d443b890a 0x134e1e38344899f) (w 0xd0a2d5c41f0a11 0x164402246018646 0x133c21f404580a2 0x1142267c5e100a3)) (q (w 0x1e405444518546 0x16461b0835b0226 0x21ca332c27b0859 0xa8c159466788ce) (w 0xe9c1a142b388da 0x1b1e46282b48d53 0xd72365c4f9068d 0x1f1a37bc3f10706))) (q (q (w 0x16ee11f80990b76 0x1bee04580910af1 0x1bfe0c287d90419 0x1e3a381c0990f8d) (w 0x5d224cc499029e 0x239407c473b8382 0x1e3e28e88388f17 0x1f823d2c31d0675)) (q (w 0x157a3f0c1eb03da 0xcac3f1c0a90222 0xfc41ad835d09fe 0x286050810e8fdb) (w 0x167c10584ef089d 0x146430b86130ba2 0x1fe6476844e821f 0xd4c27884ed0416))))))))) (q (q (q (q (q (q (q (q (w 0x29c1b882a3021e 0xa841b0410f8a32 0x18bc105844f013a 0x70c105481b8f42) (w 0x207e08980a88387 0x15f20bdc17b0171 0xc422bec16d02d2 0x28437a43118c3a)) (q (w 0xc8c1bf83448143 0x208e1d385488c3b 0x106441888d910cd 0x104e20884129063) (w 0x20ce19c84ed0859 0x82a41ac23f0f51 0x5ee04f81e502f6 0x9d401885250f31))) (q (q (w 0x20b216dc2db0c66 0x149445a479985f2 0x7040a4482d8a7e 0x1ad430d4839837a) (w 0x1e543f9879c8c37 0x1e761dd87d08d6b 0x1a5c34d83690d31 0xdd41b6876686d3)) (q (w 0x1d741b7875a907b 0x1c6a1b4c369107a 0xc1c2ad484d86da 0x144c33348638612) (w 0x103c233842e90e7 0x9ca233c50b093a 0x21de1a28343012a 0x221638c81d50dd1)))) (q (q (q (w 0x154214fc2f3053d 0x8dc10d488f874e 0x282450c53b03d2 0x1f3c1a948b58a66) (w 0xd14178829c8f9f 0x143c2c748c5868e 0x181c31388d28b1f 0xd02303c5490caa)) (q (w 0x1fe410743418986 0xcbc284420f8a32 0x153c12183de8c4f 0xb6416f84850a9a) (w 0x157c2ad81c509a2 0x187c1ff46558a6a 0xeec047858c87ff 0x15bc38e458d863a))) (q (q (w 0x3da3fcc56d0c3f 0xcca465c239018e 0xd415446c78d8e 0xb6424284ce8553) (w 0x133e20c845d0762 0xaf61b282bd06bd 0xf8a469c4f70881 0xc5420484010262)) (q (w 0x18521f1c4d10556 0x23763ac80130022 0x1e0246fc471021d 0xf2c00948f38dc2) (w 0x5bc46f48f58782 0xf3411b855091bf 0x1674050856f0f02 0x1b6c351812103b2))))) (q (q (q (q (w 0x14843b784f50e4a 0x8bc47948f78a3a 0x88428e84f50e4a 0x23ce28e86c311ee) (w 0x1dda0b2c1650401 0x23ce28e88f300ce 0x1a8a2b8c5710e49 0xe2c47bc74911be)) (q (w 0x1bcc325870c91f3 0x1e0247dc241046e 0xdbc31a48fd8ade 0xa3c1a3436f814e) (w 0x17d40e787248c6b 0xf643c0850b094e 0x1dfc27c88f9068a 0x1b6c290876f0a3e))) (q (q (w 0x23fe47980990a3a 0x1474379814b0ef6 0xb1c037803e9203 0x1d24240828f0582) (w 0x240435188df11f2 0x14843b7851f0efe 0x147436d8685060a 0x65e0cb821e9203)) (q (w 0xf643bb85710f01 0x2640ac88770f8e 0x1a1427c890111f2 0x1b6c47985210ede) (w 0x15c628e851f0efe 0x20d4379815311fd 0x147436d88f309f6 0x237c3a447c78ae2)))) (q (q (q (w 0x14a43fd88f690ef 0x1dbc28f877f09ee 0x1dec2b886db0a42 0x21da2b8c51d0f8e) (w 0x1b6c1a386a30522 0x1dfc27c809b0a56 0x1474290876f0a3e 0x21d405d45718ae2)) (q (w 0x21d628e86a28f8f 0x1ee22b2c3bb0ac9 0xdc01f88d500de 0x1ee628784270fe2) (w 0x25c3f8c23f0401 0xbec05b48f389f6 0x1ee447986c30242 0x1d5c34187390e4a))) (q (q (w 0x29c18e8685060a 0x1d24294814b06da 0x14843b7887511be 0x11ac20785710eca) (w 0x5540a7851f0efe 0x14ac28e81530de6 0x23c45b82008a57 0x54c379852b010e)) (q (w 0x21d42b8876509f6 0x1c92295c51d0296 0x1b0c12187b991fa 0x13ec043808f0402) (w 0x147443a85710eca 0x70c19c48b78296 0x1e04386850d03c2 0x23820e1c243046a)))))) (q (q (q (q (q (w 0xb8c0bd820d0af2 0xec301860d0f42 0x5340a888d50672 0x22741e488dc91c3) (w 0x5ec2ba48f38956 0x55c3d082e30b6a 0x238401c86030c1a 0x1e0428688d50672)) (q (w 0x185439288f30276 0x13ec0e182010126 0x1a0c39c851109ea 0xdb4053831d0eae) (w 0x11040b785710eca 0x110c149828d04f6 0x1dec27b814b0a52 0x21d446f87490a56))) (q (q (w 0x147c3bf85210ede 0x1c9209dc8b70a3a 0x29c18e850d0aca 0x1d94290876f06da) (w 0x1b0c45b88750ae2 0xbea0abc51d0276 0x48447080b709be 0x5440a6846f0e4a)) (q (w 0x55c3c088050de6 0x9ec45b813b0d86 0x5bc295877b0886 0x1a0c39c851109ee) (w 0xc7428f877f0eae 0x1dbc43a836d014e 0x52c2b887650a42 0x147436d85290a3a)))) (q (q (q (w 0x55e2e884f28277 0x10120bdc51d0db5 0x4643bb83e5071a 0x2dc42c8649074e) (w 0x1e542d485ef0fa2 0xdb405385c90b9e 0x237c3a485710eca 0x14843b7887502f6)) (q (w 0x70e28e851f0efe 0x20fc17dc0390f15 0xec17d45298172 0xbec237818285f7) (w 0x93c29485a70b12 0x70c105820d049a 0xdb43ab86830e72 0x147c3bf817b02de))) (q (q (w 0x14843b780a70276 0x14442b8876510ea 0x21ac0be41c38a3a 0xbec0eb81270176) (w 0x2394126824f01f2 0x5fa0bec20b041a 0x16240ebc46f03b2 0x2440be824d8b9a)) (q (w 0x1a0c39c85110386 0x1d941b680a70eae 0x5ec0b7813b0ae2 0x1dfc290876f10ea) (w 0x82a0bec51d0a3e 0x5bc0be84e3049a 0x147c3bf851102f6 0x14843b78875014e))))) (q (q (q (q (w 0x1474392813b0a3a 0x5ee28788e68277 0x5f63ac800911b9 0xaaa0e1c15b1085) (w 0xd4156424d806a 0xab601a83048557 0x1762182c1e90fc1 0x107c34845118dce)) (q (w 0x14ae29088888a53 0x163a2b2c1ed118d 0x12b40e1446988d2 0x4fe0f3813e8387) (w 0x19d20f3c47d1061 0x1acc32e447d83de 0xcd611c83348ae3 0xfa21dfc23f077d))) (q (q (w 0x146447743e985fe 0x29601480a48b1f 0x15f22dac5190f0d 0x143c419457d8056) (w 0x9e01382fa8bb3 0xee217dc50d0c0d 0xbfc1c843b989da 0xf8e01a83e28723)) (q (w 0x1302169c42905a5 0x133a214c4bb05b2 0x9bc1dc44bb8a3e 0x9ae135839084df) (w 0x15321c8c05707c5 0x14ba1dcc043078e 0x10ac46243e38276 0xc8c3d685910226)))) (q (q (q (w 0x10ae23b86ae8227 0x6140b8824f004d 0x17042cf820d0416 0x76430b86130ba2) (w 0x150405044c182de 0x924125855f099f 0x22c2bd83e88c0f 0x1314216826b050e)) (q (w 0x5c4226814f09aa 0x1fcc2c4859f03ae 0xe42e485cd0f2a 0x181c37f820d0076) (w 0x2c4287864907ca 0x76433f831d06da 0x119420784c102de 0x1cd43a9851b014e))) (q (q (w 0x178c057820f054a 0x1bec0ef87db0496 0x18143b182010e16 0x53c37885bb047e) (w 0x19fc39a814b02a6 0xabc23283fd0a3a 0x1de420781d9071a 0x11fc3be816f1192)) (q (w 0x133c2ae4039810e 0x834124824b015f 0xa8409c876d014e 0x18bc226844f0986) (w 0x1ffa107c5190f42 0x1b04302870b044a 0x176c04380390166 0x1bc40a581d9030a))))))) (q (q (q (q (q (q (w 0x83c2db81d702a6 0x1474232838d081e 0x1de423f877d02de 0x89413440399192) (w 0xdb413542878242 0x1d8c287864904de 0x1db414386c10b76 0x113c26282a10272)) (q (w 0x173c2cf85ef089a 0x19fc0f0882f0b9a 0x146420781d907fa 0x175c205413982de) (w 0x205c10f8789062a 0xcd40c9825f04ba 0x1d542b280970c8e 0x18140f485410d02))) (q (q (w 0xfbc200426b8466 0x175c40b80cd062a 0x64c10f8219021a 0x1d8c04d80950c8e) (w 0x8cc13586c10162 0x1d542a081e90c0a 0x4e2135c38d0d02 0x1bc4135870b0496)) (q (w 0x127c0a58153029e 0x16dc2ed860303ae 0x103c0b78039041e 0x1de43be86d903b2) (w 0xabc1c688c908fe 0x15f201cc4650a3a 0x2e405d808b023a 0xad40b6830f0b2a)))) (q (q (q (w 0x16842db85e9030a 0xd6a09cc377007a 0x1404283855b08b2 0x18c088835c841f) (w 0x156c3c8883908b2 0x10841f8820f102a 0x1164088856084d7 0x13fc293835b0152)) (q (w 0x1fc404b864704d6 0x161c3b683f1041e 0x1d8c14081390f42 0x1d5439a85bb0aca) (w 0x1a843a386810ea6 0x1de436c872308ca 0x9ae28e852f08f6 0x21c29e88e90e99))) (q (q (w 0x115c05a855b105a 0xd6c107809d08b2 0x161419183f10a4e 0x1d8c2ce85df0eda) (w 0x4840588225050e 0x5540a7826b0d82 0x1f6c3be847b0ef2 0x11940a586810422)) (q (w 0x1d1c36c803d0a5e 0x147412581e10d42 0x1c8c36c81d90e46 0x127c1408138841f) (w 0x1bfc2c4877902d2 0x11e42e687a1119e 0x237c2c3877d03b2 0x1d1c3a98735007a))))) (q (q (q (q (w 0x29c28d87630552 0x1a8412586d90eda 0xe24391813983c2 0x20a20b4c20f0706) (w 0x54c21584a110be 0x73c3be88cf0ef2 0x1db436c803d11be 0x1c8c19882a90e8e)) (q (w 0x9242be86fe841f 0x18a419a811d024e 0x1814360814b02be 0x21c045808f0122) (w 0x1de4287828111aa 0x1df40ec8479119e 0x1cd436c803d11be 0x1d1c1b6831d0ea6))) (q (q (w 0x1db4053851b0552 0xcc409c80a10a82 0x4e410786f08273 0xe3401c852e8273) (w 0x27437f40398a3a 0x93428c816f06ba 0x5a4378420f8efa 0x170438588830856)) (q (w 0xac42ad85f30a82 0xa043f682a108b2 0x181c107847b0ef2 0x119436c803d03b2) (w 0xddc46b83f10706 0x147401c87470272 0x21842b140398e46 0x5a62e382088273)))) (q (q (q (w 0x1dd401c856b0f01 0x17e43a340398ae6 0x122c40e420f90c2 0x1514064821a8423) (w 0x9be2a1866284d7 0x4a4143c03b0175 0xc560ae82008253 0x1542020c01d0081)) (q (w 0x21fa226c3d50036 0x24445e449f8116 0x151433688128983 0x154a262c2390192) (w 0x133e12284b30a72 0x6226ac2570a29 0xc0407c857903b2 0x153c17b85508033))) (q (q (w 0x10d22a9c5350a2b 0x11e43a24563893a 0x20e4133458588ea 0x6e413345bb83de) (w 0x171e25a80128373 0x4a2f4c1591069 0x124a2f7c4b7095e 0x99c41c81c50356)) (q (w 0x108c1378543021a 0x1240238013102e 0x1c262823903de 0x171a0d5c193001a) (w 0x76436a4493895a 0x56c25a88408b8f 0x56c24981b08c1b 0x1240d5847c82b7)))))) (q (q (q (q (q (w 0x3400384c50472 0x124e0f785e88357 0x215232ec1590361 0x15cc3b84663870a) (w 0x64c0d5865c8cdb 0x29c1a9465d8472 0xe43504353863a 0x17bc39180398ec6)) (q (w 0x3426284930cba 0x159c3924675800e 0xe3420546838ade 0xe3423f82ca8d23) (w 0x1abe2b786748597 0x16e43ca87f30bb1 0xf41bb8281030a 0x5240db81dc8d67))) (q (q (w 0x13a410246e7835a 0x15b438e4205841a 0x1e142eb832f119a 0x5640f7800f0c0a) (w 0x124c33a85bb02ee 0x9bc06286af0a86 0x6ac0d687f51072 0x5640a4823908fa)) (q (w 0x1c26280130846 0x3160f78193001a 0x20aa106c49d0be9 0x6dc0bb426f8fb2) (w 0x1c6c46f871282ef 0x1c843fc88cd0d22 0x38c0dc856f0d1e 0x13f43028219043e)))) (q (q (q (w 0xbdc17781770292 0x5640d681b100ba 0x8e40c981ab03de 0x1b220dcc0c50cea) (w 0x19d40dc847d8ade 0x56c357871e8373 0x1c26281930356 0xcea274c239001a)) (q (w 0xa8418e83b3019e 0xb141b4871b0e3a 0x1c4c23f86630596 0x1c6434784750d66) (w 0x59c03680870d5e 0x5243738605038e 0x108433a8159035a 0x124c14f849503de))) (q (q (w 0x13140c981ab02b6 0xbbc0038239001a 0x3140dc84e90cba 0x219a036c67508fa) (w 0xf542a840c588fe 0xf6c1e48012819f 0x79404f820a8357 0xa7e090859c8373)) (q (w 0x1584030805f04c1 0x218c2a083070612 0x14943f6405f8276 0xd7404e820480c3) (w 0xb2e0f084d4858b 0x1812183c16f0409 0xcac054430982c2 0x15ac02f87588153))))) (q (q (q (q (w 0xc9c13b405f8e2e 0x199a1b4c15d02c6 0x15f410543b382de 0xd3e151834e88fb) (w 0x6c2249c38b11c5 0x18743b140e581ca 0xf5c30d44c58eda 0x1db226ac3d9078e)) (q (w 0x2252274c7750706 0x10ba2ddc4a108ea 0x13742dd465d88ea 0xdf43c144dd89ca) (w 0xe761ce850889cb 0xd0c1a2880311d5 0xd0c01183448b77 0x24170857e8ccf))) (q (q (w 0x19d602f87ef0022 0x5f2348c51b0ed9 0x1c5e1e486af895e 0x1c8239cc51b0e35) (w 0x17c03147458a32 0x1d5602f880880c7 0x1fd23acc05f102d 0x17c009478580be)) (q (w 0x4602f80108027 0xefa004c05f0011 0x17c0ad43bf80be 0x1e1e02f88f482b7) (w 0x1b22f7c05f0bdd 0x17c0d5406d80be 0x6ae19184e480bf 0x1532272c81f06b5)))) (q (q (q (w 0x11123c4c34b0872 0xd8219fc503067e 0x1daa089c3230226 0x48c1ff45038a36) (w 0xc341bc87a70bda 0x1c6c28b872086f3 0x140e28c850287ff 0x5d23c5c3d710f9)) (q (w 0x3fc05d41758282 0x1d741ea86b681ff 0x1f1602187c48fb3 0xd821c8c39100c5) (w 0x14223f0c031006a 0x12c440047ed883a 0x2431047f187ae 0x9ca310c0110026))) (q (q (w 0x1fd617080110026 0x523fcc299052a 0x1ffe00880090026 0x2400880130c65) (w 0x4413a87ac9007 0xf2c1bd87870012 0x201619585088f0f 0x3dc0828069026d)) (q (w 0x1fe4221406981e6 0xf5c3ff40f78a7e 0x204e29e86709013 0x16441a348178ff2) (w 0x133420f8462903b 0x1e1e1e08786899b 0x1bca40fc5350ab5 0x14542a786c30e2e)))))))) (q (q (q (q (q (q (q (w 0x19c43fc47178aa2 0x20c629a855c8ce3 0x20ce37684af0ffd 0x191211dc23b0a9d) (w 0xfdc2ad48358022 0x150414448398a7e 0xd8e29e8362907f 0x210629e853f0025)) (q (w 0x20d600480131069 0x210e04a809b0afd 0x15ea25dc47b0975 0x58c3214855829e) (w 0x14ec11d485982ba 0x196613b86588477 0x1e223c5c3c70f15 0x143c428467d8cfa))) (q (q (w 0x231401283468f13 0x216642c820090a3 0x1c42259c4b30475 0x236c23080070282) (w 0x2418c47118832 0x42a42fc4af0022 0x50446c410b83d2 0x99a0a0c46108ba)) (q (w 0x11ec3884267820e 0x8414e47118a3e 0x20261e388088043 0xb2a431c15f0401) (w 0x5bc43842cb82de 0x6f60de826690d7 0x7c406381970021 0x21d6154871090e3)))) (q (q (q (w 0x282066c10d0199 0x120440c410d846e 0x21fe17984bc9033 0x33610c80cd043d) (w 0x10c621884df0869 0x1240d180cb07b9 0x134a065c0f101e6 0x9bc41740f1864a)) (q (w 0x75e0b781d68347 0x170c137c369068d 0x9bc4124369851e 0xa4c458426f851e) (w 0xa4e24084470882 0x154428a87ef07bd 0x8f629d823c87bb 0xf6e1ed83c910f9))) (q (q (w 0x1cda21ac4b710f9 0x25c2fb444791ca 0x1a94362806d0126 0x1e84260844689a7) (w 0x6c2223c5b70b72 0xf2402f85ef032a 0xcb4438405f81de 0x232c042804909fe)) (q (w 0x3e2034c0c700d2 0x5642fb432d824e 0xd3a26fc6c502be 0x421a7c31d06d6) (w 0xf4c438c8710a86 0x15144384889878a 0x1d5602480470eaa 0x3ca438c03d0309))))) (q (q (q (q (w 0x1812079c0c71112 0x1cda269c6c509a6 0x1ad42dc48b189de 0x11d41bb82810bf2) (w 0x22ce08e88b28d6b 0x60a45bc15f0c09 0x3e62be80f9088e 0x72c07c88551165)) (q (w 0x474093857d0dfe 0x72e1ea823c81f3 0x8f643a83830fbd 0xf0c30d822b0a21) (w 0x153c2a885150956 0x12bc1e1861a888f 0x784086854e8a23 0x54c42e81a3092a))) (q (q (w 0xf4405f410d839e 0x1544288854e817f 0x1b8c2f7885e8347 0x145435883c30456) (w 0x14ec0e585510a9e 0x72c22345118442 0x5920e5c2210a76 0x334002800f00f6)) (q (w 0x12f424581e9043e 0x1ee090864a800b 0xcb20b2c36b0f11 0x90c067432d823a) (w 0x186e1c6886c888f 0x1b8e090808f016d 0x17a2010c2f50041 0x148c26642f583d6)))) (q (q (q (w 0xd8e2918362899b 0x20e2291c51d1061 0xf3440445e98a4a 0x183620e860c8f13) (w 0xd3a267c3c9099d 0x8e4444434f8a2e 0x158e28585629013 0xa7a1d9c5130765)) (q (w 0x11ac435429f844a 0x17e122805e8a27 0x104a079c23901e5 0x12cc0e5423984e2) (w 0x91623b86b28397 0x332138c5190a25 0x4c2bf44138326 0xc7c16944b38012))) (q (q (w 0x1e543f983390bb2 0x1ad42d1814f02aa 0x11d41bb828111a2 0x54c43242d3811e) (w 0xce60c88148863f 0x1b8a289c6fb0659 0x51c212416982d2 0x129421644258922)) (q (w 0xb4015844e8923 0x26c04a86448057 0x103c0ab882e805b 0x12963fc834282af) (w 0x2da012c02504e5 0x15143fc40b78b42 0x1d9c46f87728aff 0x237c3a345d98e86)))))) (q (q (q (q (q (w 0x8d43d446b38eda 0x1fc1d246b583d2 0x76414f436586ca 0x73c09c842a8f53) (w 0x111c27f87028273 0x1e841f548318712 0x1ae446f86be87d7 0x14dc29c84a48d73)) (q (w 0x88c09c44a589fe 0x20e6245821e8273 0x1a9a09cc03d0271 0x238a42ac2350466) (w 0x1bc01f801f003a 0x7614782c70582 0x199c1a1828b0fe9 0x13fc29b8539003f))) (q (q (w 0xfe1c683cd0dc2 0x761c584810039 0x1912037c41d1085 0x22e2163c00b0006) (w 0x14422043ab8756 0x199e08c884680a3 0x24c465875501e5 0x65a079c1e90016)) (q (w 0x126421641978a86 0x10ce1d582390866 0x134a24cc5431071 0x1a9436d883f09be) (w 0x51c28444d390aa 0x86419787a309bf 0x150413582890aba 0xcbe04b886284d7)))) (q (q (q (w 0x1d24331820d0efd 0x150426980ad0d5a 0xe7c3e9420d813a 0x198e12580a089a7) (w 0x1f42030c38300c1 0x150438547558f56 0xf0c40147ab8a6a 0x123c00986748fa7)) (q (w 0x157428a855107ee 0x1f4a33ac2190abe 0x153c2a882190916 0x7a43b682370a2a) (w 0x15bc3d58249102a 0x1fd62b987748fa7 0x1f4e3e988398ade 0x14943e982370ce9))) (q (q (w 0x7a42b787ab0492 0x123c3f788028ceb 0x86429185530aa2 0x92433a876d046e) (w 0x2840f4856f0f56 0x5340b5813e8ceb 0x11d40a9817e827f 0x5ae00884b2829b)) (q (w 0xcd2259c24b0ce9 0x1b0411a826b065e 0x192430b82e30dc6 0x924198855f07ca) (w 0x1eac053836d069a 0x15bc125870b03d2 0x9ae259856b0276 0x5160a2800f0c4d))))) (q (q (q (q (w 0x5aa19ac2430899 0x1454247816b85c2 0x228411b8219073e 0x157c2ae866303d2) (w 0x14742b5801b0492 0x123c0df84d0889b 0xf7611b83dc837f 0x14542a7848502d5)) (q (w 0x15742a8880b091f 0x9ae226826a8967 0x5f2226c24b0e09 0x153c1e182118422) (w 0x7a411b85510a2a 0x15bc3c0801b0492 0x15ac135824b0e1a 0x1454108854e8c4f))) (q (q (w 0x228411b83dd0192 0x924198862703d2 0x1c342b787810036 0x3262b5826b0496) (w 0x88411182250e2d 0xd422c83908423 0x18412f825d0ab6 0x205446b838307e2)) (q (w 0x8f4126426b8a82 0x1f1c15843919192 0x20bc476888a87bb 0x3e40a586ac8c4f) (w 0x21c04580910402 0x1de4287828111aa 0xf423c877d047a 0x324198874711be)))) (q (q (q (w 0x76439a87530cfe 0x29c1b6831d0db2 0x31c40480f281f3 0x1b4197864701e7) (w 0x1df428788e70de2 0x1e3c464847f0ef2 0x9ac3b6869101f2 0x4ec19881e9046a)) (q (w 0x2332331c6d90ad6 0x2741e983dd0232 0x13fc29e86250e9a 0x156c1bb803d0502) (w 0x21e422c87470bd2 0xe443bc86270efa 0xfc403084650542 0xf7636c833111ae))) (q (q (w 0x4f405c816d0a25 0x32401e84790dfe 0x2cc3e8413d83b2 0x1df41d3850f0fb6) (w 0x21b415f84650ef2 0x1d1c3c7838d1192 0x1e542c485a9027a 0xf942e485cd0b9e)) (q (w 0x167413e85870232 0x1db4348836d014e 0x198c38581e107ba 0x4ec06486d903b2) (w 0x1cd43a9867f0ad6 0xafe2b786d882db 0x62074c0e904d1 0x78c05184cb0076))))))) (q (q (q (q (q (w 0xc1c2da80e903ca 0x3240b7846f105e 0x5b43fa401983b2 0xc7a074c56f0d82) (w 0x11bc395416d8942 0x1ac403086b883cb 0x1a944648391047a 0x1a9c2a981a2863f)) (q (w 0x186c35f41a38b32 0x143c0b688e70d62 0xcc4352831f0d7a 0x15ac00d83350346) (w 0x1ffa1c8c0e9063f 0x14542a784ab0ae6 0x6c44e83c90486 0x1b52289c66d0ad6))) (q (q (w 0x5b441945e98ae6 0x1dca0b6c5e90ae6 0x21e42b9810d821a 0x156c08a83f90f6a) (w 0x66c25e84850a46 0x15ac09d801b0192 0x15cc4194523884e 0x5b42f485230c4b)) (q (w 0x153c28a83c90a26 0x15ac00d8243113a 0x41c13040e981d2 0x1374458889482db) (w 0xe44074451388ea 0x148e2b986ba81d3 0xc0a074c39101d2 0xfdc1b2439185de)))) (q (q (q (w 0xe4420343658652 0x20541f883810f22 0x207c0e282608703 0x20541f88381020e) (w 0xb6c17041078a4a 0xb6e0058003001a 0x13b441788ed08a5 0xe060b7851909e2)) (q (w 0xe46134883711a1 0x1f42083c1071001 0x189e3ca8237111e 0x1d1a278c4f11119) (w 0x2c43c781d90722 0x48406482bf0ade 0x29c0b4466d81d2 0x5b233ac0c903c2))) (q (q (w 0xaec2a78409046e 0x207c12681c51126 0xe0c03088d7102a 0x10ec2a7416d87e2) (w 0xf9411b881f0abe 0x29c33a84e10142 0x6c09d808f0242 0xe4221dc31d0ad6)) (q (w 0x218400c439183b2 0x176c2ef87a10c5e 0x1dac36981d904d2 0x6606486770e5a) (w 0x4840b685030876 0x19b400d813b01d2 0x116440f443b8ad6 0x1861f8806111ae))))) (q (q (q (q (w 0x1b4c3b4850f05a5 0x19dc3a7872d0e82 0x168c31380a085a7 0x5a4371867509c6) (w 0x23c06480a70a36 0xb4c0b4c56b0036 0x186c11e806105a7 0x4ec07483310876)) (q (w 0xe4211ec66d0ad6 0x1e721c8c1210192 0x5b221dc08f0a1a 0x48400c866d0036) (w 0x4ec11e836d01d2 0x1843e540198ad6 0xdb400c861b0e82 0x15ac09d823d06ee))) (q (q (w 0x8f63aa836e8033 0x9042a785151065 0xe4436a45038dda 0x3a42b986278e86) (w 0x4343b8466d8032 0x4362b986d50a06 0x6c32a852b07ee 0x4ec06483311072)) (q (w 0xfde33680190ad6 0x1dd2281c5730ee5 0x5a641e876702d2 0xfdc336c56f0ae6) (w 0x189a1fbc0e90032 0xfdc00c80e910f2 0x19b407443f78ae6 0xfea00cc01907ee)))) (q (q (q (w 0xcd43dc40e98736 0x642b583910d86 0xfee00c868287ef 0x2fc25783c302f9) (w 0x9042a780bf8aa2 0x1bcc1fd87810036 0x186c3bd877f11ce 0x4ec1fb87491096)) (q (w 0x1d221fbc56b0032 0xcd442586c30722 0x143428787810ef6 0x15ac09d86db07ee) (w 0x15ac00c85bd0032 0xcd626182708033 0x1a44058878f01f1 0x198c13586c10eda))) (q (q (w 0x4ec00c82210662 0x2c63fa81e90ad6 0x4ec06483dd0fe9 0x4f405d40f98ad6) (w 0x14c4123413d807a 0x1df4287815704e2 0x1fd4464861b0ef2 0x167c2d4813d0e8e)) (q (w 0x17342e783e50b12 0xdb4053858704fa 0x3e43b68691063a 0x8940f086c10db2) (w 0x6406480b10142 0x4ec33f87350ea6 0x58c56b0ade 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725355524),(2,5071189253408354293524805956501660),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(12,46733606748185),(13,139105066270805),(14,125908377215174),(15,70730277996751719241498825),(16,125357748953229),(18,887299847174111366),(19,193138595286318047908881178633),(21,13208400238713586335751),(22,117108861214744),(28,138552693194817),(31,1139534415078695100),(32,13422993545),(33,16980598910),(34,1582216129874555527191914881269764),(40,71335183677961896250147016),(46,1450143),(47,76472712330718781350584469),(48,9408979023553030267095),(49,95668115996806),(51,17046683745),(52,4543804501661673148192130451275923),(54,102815948365981),(55,619044377030227657128129241222),(59,126033542186047456325828627),(61,31132238197543403268579353),(63,1269911),(80,1523770),(82,1764762774112797123438590556241924),(84,118211661250711),(85,14362534034),(86,14362591383),(87,1148553160883159098),(88,1148556449149362201),(91,15200513451097743081492),(94,84628054184644544429195281),(95,628950013739503318618193895550),(97,71334187369105191335133341),(98,1071983720075550921),(100,46733606772761),(101,23021148760014644191595623666231735954231065100420),(102,619035913036677177452637946002),(103,1139548159779242141),(110,49849214165255673119252566406924009493),(114,584364524439560528934246506645),(116,1144036915261628574),(120,1139531116745236628),(121,8301881612715192197267),(123,631425288764845945698136006820),(127,84628054283725385901481992),(131,77078356178957523587096762),(133,1139545960823275707),(134,626473226228657551203742785598),(135,3837386685926860963865),(137,74357350594493037107806406),(146,292180447484226824620203999240),(148,84628386437713650757320721),(150,1947304459941199242945950717706246),(154,15033704604),(156,2048704128861886609078791503609881),(157,2023550),(159,15237474508084322050083),(160,9076843046387410583717),(162,619044376624340740161607622819),(166,10920927381589718278182),(171,2474746160557424394478517586640937),(173,69219046800125506727731340),(178,12544240881519320178708),(180,554661819706424668393457295385),(181,9224480051020600803506),(182,77078356178969069130358999),(184,1612345848116297775),(186,11678310565),(187,15436488871),(189,463926292660985897),(190,1144042962843959422),(198,12819030162),(199,15503892681),(203,8670816494189718904986),(209,77078356178957519290728476),(213,1031445275377049801),(220,1396180758221234195),(221,1076457628526428294),(222,139650795921569),(223,16040902827),(225,8671001142324062691491),(229,9335083949319308976189),(235,1333122118912909348),(242,13134545706773861736489),(243,1040457422434017442),(258,170428463366166),(259,59489240989777104305813159375188410409),(262,6930054371430337609020948047049627691387301485208716256481973382456508441),(263,1042421682784182024677563334681),(264,76776124723999430064709691),(265,15571017929),(267,855787295844155546),(270,311984466277949303550063656966),(284,250093812170447533423001124868),(285,139104060137645),(286,287231408959926647995412717588),(290,2190750326774683160242788971520020),(294,15436677319),(296,1062975421309067460),(305,17047216314),(306,71032730632416633300484259),(307,139650795946145),(311,69823915664425224804401286),(312,1612349146651205673),(313,887298196832829572),(314,109412279795844),(315,950348591616016516),(316,1022406185653944452),(323,84628054184646193696653329),(324,9224227824150619857043),(329,8707894637617501847686),(333,954875284611965060),(334,1026932878649892996),(335,3210026235240055545881),(338,179226167279687),(340,14362935495),(341,15436792007),(342,2023623),(345,99135717634043377827258376),(350,74357535088955371766227094),(351,16911966248),(354,93699942347398218380722214),(355,10872741912),(357,1396185710385913897),(361,5132014195066697194039654058532889),(362,923326993851793540),(365,9408893441964158017622),(366,1058434982672908420),(368,128657491853447),(369,3547417),(370,12396644407632099581968),(371,102762974708232082422341652),(378,117109599527069),(381,20771662155537440301522509057554415676),(385,114912656949392),(386,12013568058),(387,1396172513494769686),(388,125906632155284),(392,14462814860124271362078),(394,1031427680707567764),(395,123159329734856),(396,900808995714924616),(399,77078356066290556685484057),(406,118477608307068424572575750),(407,846774598091645061),(410,1612420065151197225),(412,68310876637341842658328739),(413,12618009843415447552025),(415,8707894648615906992292),(416,1148555360442638431),(423,12618036868861838139465),(425,103367511405016791560798233),(430,999917878962077846),(433,140203505017022),(434,77078245480475933974126790),(436,69218973125754596944412806),(439,10330613578271906013204),(441,84628386424220445135052825),(444,240188780772654427937049911321),(448,4058747612612151197737),(462,9076816020391130185906),(468,123314344747336099095494722),(469,102763306875729497698246724),(472,76775866397583089350754502),(473,1612358492500041769),(476,1139540462795399294),(479,71335257415371104779002013),(493,1139539363417530432),(497,15571026046),(499,15975209156996300570649),(500,8032096675049588280127517135863814),(501,227057674444822),(508,1008928926708973726),(511,126458199466048),(518,32521712275779370751425975517592269134573473177636),(521,5071142199596459437693659790934162),(523,108203214755541697383677987),(530,126459139874987),(532,138554371768492),(533,89464237222574612355031048),(536,13134568226422339960868),(537,17879270029863546260076370463505778473528311694397320049246212),(538,9335119983066211524672),(541,12544348967910376710169),(542,13171304057792448725017),(547,139104999973021),(549,1022435876964696212),(550,1008908577555357759),(552,886400735498763035596462563366),(563,1603350193733672996),(564,13134568225872584286281),(574,421969742677092894486811320950697526165508),(583,76473782570679064679907506),(584,881451091183166767883663024196),(585,8560320691627378376852),(587,1396180759630569497),(588,8744815140217403359386),(591,102762974726248130400165907),(594,9335183030712350212309),(601,77078356178969066445701298),(605,9371986446866684903622),(608,1032473428561955796012945842181),(610,9298149886439818182740),(611,77078097811945552831226054),(614,1148547113099509926),(615,1139536614504374429),(616,131407344877742),(617,122606016749714),(618,1139539363417989148),(622,1603346895064113193),(623,9224480037823776645283),(624,2393557092557860895820887300947988),(626,74356907868128918665093266),(627,990910679572963476),(628,1135026411431264342),(629,63145550647122476612680803369643114532),(632,102762974748764476987908121),(633,130568490055422470280331314),(641,126458870415425),(648,76472860026281199242059837),(649,32521868204027327054593977540070431659635069026308),(650,139104999809212),(657,123155771826204),(659,67103352950441143751065734),(660,1148547113166889158),(661,15369691337),(681,140204712763580),(688,140203706269886),(689,13134644787616005259300),(690,95118762942611),(696,386269332112014665571836854288),(698,14351864145614343290884),(699,1004422576154566802),(700,14499438098204019703812),(701,14647012050793696116740),(702,193138594917351635189179219972),(703,9261319493223376789691),(704,14610172612439680614406),(705,15089787958356128956422),(706,125357748199465),(707,1396163717401821209),(708,3481897),(709,3514709),(710,2535603290470288584192343247396889),(711,33249297426078882578448425),(712,9076770979996205891733),(713,126035018231867610875183154),(714,193138595101796555179694358532),(715,3481929),(716,139100904849436),(717,139103993372860),(718,26296534923596183248306201),(719,3481959),(722,31133308239327159508254761),(724,3514649),(725,9224480051571229081778),(727,3547421),(728,423332202143578285781845620160614044475412),(729,3514697),(730,108210298332288151586324521),(733,626473226154834541713504747720),(734,139653010145345),(736,3547433),(737,7969952814327913545876),(738,3547437),(739,123151745294385),(741,11474167581912007516192),(744,3547447),(745,3383611),(747,121506639339669),(748,69521499733066477287579673),(752,129757876101284),(754,3252551),(756,15032918056),(758,3449161),(759,1139541012483776675),(760,14499618272979467206722),(762,35062833729470457507553316),(763,89070240825384),(764,10920801290145732263961),(765,89464347790447414392070149),(766,2941225),(768,990910679707459780),(770,102815948374164),(771,1148553159808393279),(773,108210298332288151586127894),(774,1031441426414936227),(775,3383639),(778,1144003375592931454),(780,139100905013276),(781,15503990985),(782,120960709206164),(783,15033409632),(784,1053968771273293926),(786,76473302856242410616791084),(788,2109588490735310581555671108599816),(791,3383655),(793,963859390498111574),(794,8449581680390569533588),(796,32644797613773472538140713),(799,954852191243370580),(801,89070240825408),(802,89070240825368),(803,1134996176338190460),(804,1540282755446382617),(805,3800322045598559969312),(806,1144036915530088609),(808,3416445),(809,1139531664620781612),(810,77078356160945874125177044),(812,66498779121444518171295876),(814,107598678076771388835045412),(815,1053962173800874068),(816,1130522268021588116),(818,107601666485343975495213154),(819,84630747607461879957626900),(824,619044377030187124733630783666),(830,76473155304808919395377300),(833,2080893),(852,972894631594852445),(854,2048741269480400219812491260272662),(855,76776124665503221772820606),(857,76170222742973287802150937),(858,117110539059357),(860,69521130536906402029600793),(867,19275915537287626663686616996913905672),(869,1112507869512106132),(871,128657491853352),(880,1139548159779446972),(883,4584290089683631130798050187018380),(891,1148541614467629206),(892,1148557008368713906),(893,118780098020886115820675078),(895,292185283630272185699372548104),(897,1013428677710069917),(904,1040457422232682694),(915,837764099160416317),(919,10920940890739064463368),(920,93998336303003415255498774),(921,4058747622508762341417),(923,51509978354137316664296981290180280324),(924,14362271808),(925,12819161250),(930,15436013632),(934,1135035763589218428),(940,1148522920890466438),(961,8449599696438547857609),(962,105015240040582),(963,74357571995958167096451285),(964,1139539363417989216),(965,1139539363417989184),(966,1139548160517742805),(968,12819316881),(969,10330573011789795188744),(970,3416405),(971,10330573045874991202312),(972,1031448573240443021),(973,3481957),(975,125355869642899),(976,3383607),(977,131403183644834),(978,12618009843415648878617),(979,12101501001654193168409),(980,3210026235239585783833),(981,140204577882170),(982,9076798002144061595846),(983,108203214782563847118798889),(984,13577871106268264726576),(985,13208395738412560998441),(987,9224480046622621474994),(988,17047715966),(989,9076798002144061595798),(990,9076793500193768792262),(991,1044961021927170211),(992,9076770979996407218326),(993,1139534415078768788),(994,1139527816330846334),(996,17114661080),(998,8560320693827207323812),(999,59489889687644719326815724927050891286),(1002,9224480051569819533475),(1003,1044961020786016419),(1004,9335047913369357680668),(1005,31435871632025957303656456),(1006,1135035207524335688),(1007,15504023768),(1008,1108004270019068039),(1009,9408965512753543569554),(1010,954858789118541908),(1011,1139548160047677613),(1012,3416365),(1013,9408839395470833500310),(1014,9224480048271284650147),(1016,1148557008570065101),(1017,3416421),(1019,2924885),(1020,1053968221517553861),(1021,8560320698775009566884),(1022,1004400035360940166),(1024,140204713017564),(1026,9224480046622352752787),(1027,846774598091694228),(1029,1148553159742546110),(1030,1022438076189417620),(1031,138001259675772),(1032,56826413405896542972813375),(1033,9408947492308190380210),(1034,1148555359034204350),(1035,631423777423040927482622025906),(1036,1062975421309165769),(1037,562187348295793579883199598435617405812774),(1038,74356907868130568738226372),(1040,990912329042010308),(1041,114856106887287382635020348),(1042,1040457422299799716),(1043,1139531116543770772),(1044,13134568224771998818340),(1045,10920936417926232481828),(1046,1148542164492017842),(1047,1396172513494843433),(1048,139103322153117),(1049,76473302856242410617045036),(1050,128657491853336),(1053,8560320698774203957381),(1056,140204578537635),(1057,75566940483363176556175494),(1058,1031427680707649684),(1060,135255299915977),(1062,963819254229499929),(1063,30528955996465789566951449),(1064,68916741670855888258506900),(1065,10920940922624901677064),(1067,257522660298835645392650289188),(1068,8449455560355388473408),(1069,812119194395164532798566768648),(1070,32644797613771822331174953),(1072,3449129),(1075,8781695141208057897161),(1076,9408852908468806017184),(1078,15503917257),(1079,2695465),(1080,89464347903039054343880729),(1081,1612358492500041766),(1082,1040457422366998728),(1083,76774168810668620150808601),(1084,15503909065),(1085,13134536690777708666916),(1086,128657491853376),(1087,1067481769849692332),(1088,89464347758918368374235141),(1089,10920801280799883427865),(1090,116559775957041),(1091,8377266591295115421459994525450281),(1093,1612345298226036777),(1094,102762974748764479068282905),(1096,1008892082800304153),(1098,881448370804924729788666847273),(1099,254443782598804386995916655380211666936254822057410576),(1100,128099950329920),(1101,881483732180314377269017051172),(1102,139104999932061),(1103,1148555360442638399),(1105,13134604256868827963428),(1106,107900466539568310081847304),(1107,107598678076773038303813667),(1108,11543126057),(1109,1148555360443678783),(1110,139105066909760),(1111,1062975419295498403),(1114,12483272827),(1115,102815948243077),(1117,1396172513494917161),(1119,107598678076774687773073476),(1120,84628054184642345204613125),(1121,102763306790157805840179220),(1122,68916741670855888258367620),(1124,140203102314697),(1129,1112518865903722660),(1130,2352977417163207235203741757112328),(1133,1044962122311188642),(1135,463918595274252313),(1138,1769950940862922756),(1139,522474188402171945),(1140,1130522268021661844),(1144,10805764242),(1149,628950011488500574988525707296)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2462740,get4 s2462740 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2462740 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43207cc1e90965 0xd64100817508c6 0x1264255810b01ce 0x123c0b5855b090e) (w 0x154c09d80c903d2 0x15441e480cf0a9e 0x15ac00d80190442 0x4ec07c825d0162)) (q (w 0x884058856b0036 0x7a424740c98032 0x97c06483f90ab6 0xf24067813b01f2) (w 0x6c00c82210aa2 0x1892064c0b10ad6 0x154c06480a10446 0x15441e480cf0a9e))) (q (q (w 0x15ac00d80190442 0x1840b640c98162 0x1814020807480c3 0x69c0d281a1062e) (w 0xb6c0a387590332 0xe4c1cc882d043e 0x18409a83df05be 0x153c2a88553069a)) (q (w 0xb4a020c25d03d2 0x72c288831f06ee 0x3240f484b30082 0x2c42b5801b0276) (w 0x1d619880190442 0x42c21b84550905 0xe4c1ca87c90ab6 0x10403a83df071e)))) (q (q (q (w 0x153c2a885530662 0x4ec0f484b30192 0x8842b580b10036 0xe4c32a40418032) (w 0x1d643c806107be 0xf0c00284af02d5 0x153c2a885531192 0x5a435d40cf83d2)) (q (w 0x10403a80cf0ae6 0x154c09d85470662 0x6c00c82210aa2 0x106064856b0162) (w 0x88c11281a30a45 0x2c400d80190142 0x10602080c90ad6 0x31c14481bd043d))) (q (q (w 0x99c0ec820c80eb 0xbb409b806b00ae 0x2140be810505e2 0xdd403a84ff0a8a) (w 0x1ddc065877b0256 0x1a4184814b032e 0x24c2b280c701e6 0x1b6c036832f0c2a)) (q (w 0x1e04286822d0de6 0x1a1400c82210662 0x1042b580d303d2 0x15ac02085bc80af) (w 0x15ac02b801b088e 0x88405f823a80af 0x1e0411586f3101e 0x6402b86c3045e))))) (q (q (q (q (w 0x15ac2de856b0082 0x6c10840578082 0x15c38682270f02 0x662b580410032) (w 0x1b4200dc37b098d 0xafc29a889d07b2 0x13bc22940418032 0x184c2e8859f0416)) (q (w 0x3da02bc5190c2e 0xdfc3b3406989fa 0x1c9c2ce406b8eba 0x4ec03040758142) (w 0x1862f485350aae 0x97c1fc848f0ab5 0x1b842a884b3078e 0x155c09d823703d2))) (q (q (w 0x75403a80858a6a 0x15bc36c80610da6 0x1b4435286c50242 0x4ca020c0410032) (w 0xdec434406180e6 0x7a4037830880eb 0x210c3db841280df 0xc2403786b5012a)) (q (w 0x1be0f4823302c2 0x154425783c70d9d 0x90429a85530a9e 0x6402082bf0da2) (w 0x123422d84d08083 0x20542ad850904ba 0xfc4292854103d2 0x100408280608163)))) (q (q (q (w 0xfc419187eb00ea 0x714031406186f6 0x20542ad87910222 0x2c403087870a7a) (w 0x14943f0801b0e06 0xdec1f883230fd6 0x18607d80fe8037 0x9d203ac53d0b55)) (q (w 0x2c6412815d02c6 0x9da05fc7d502d5 0x22ea063c16302ba 0x54c36440c98496) (w 0x182a065c71f0dbe 0x1e84264846f02de 0x74c0a640cf8c5e 0x3ce3fb816481cf))) (q (q (w 0x3de16b82df0979 0x1c8438d80a7019d 0x3e609d851f0a42 0x14ba07dc37f0551) (w 0x3fe370838909ea 0x15542a885390bdd 0xf1c255887c8217 0x4362a8854f0a2a)) (q (w 0xe2c00e82ad1091 0x4d646f871a8257 0x4f629a82410a9d 0x1c9429a81fb0a9d) (w 0x1d9400c86a2829b 0x23c1b741698ad6 0xd240ff844482db 0x14dc456878b0962)))))) (q (q (q (q (q (w 0x1d6a0bac4fd09fe 0x6fc2ae417d91be 0xc1a0cbc5410432 0x1cec1b141999156) (w 0x181406541a1899a 0x19f429741a38296 0x6963e183cd09f2 0x1aaa0d3c5430afd)) (q (w 0x7ac40341bd846a 0x72e11e871a837f 0x9a106c03d0d91 0xc1c138820b036a) (w 0xfac37a402782de 0x13cc2e8820a8423 0x89e2388870843f 0x1e5410584e31119))) (q (q (w 0x5b42d085a30f42 0x11f2116c31d014e 0x1422117c1e1092e 0x8d620c87df067a) (w 0x87a11dc4af0869 0x111210fc40f02de 0x19841a181ff05ee 0x14f429f87f910fa)) (q (w 0x21f211ec4ff09fa 0x1c92123c4b5095a 0x97e38e825d8ad2 0x97c0d281fd01fd) (w 0x208443e40ff8f92 0x69625584390a96 0x21f419f81f31025 0x6940a683b91002)))) (q (q (q (w 0x147411e87f1021a 0x53607f825f0aae 0x153408684b10349 0x3fc0a683cd094a) (w 0x4360ed818481ff 0x12a40cf82e90861 0xd1427c816a829b 0x4ec28440f181e2)) (q (w 0x6960fe803e82d7 0x23ea11ec23b0dbd 0x1b6c35186c30242 0x186c3bf803f1062) (w 0x7ec0a4403f8e4a 0x98402d81c10cb2 0xd141938507101a 0xe1c1e6834b0522))) (q (q (w 0x15742458551046e 0x1e34242855b07ea 0xd2c145850701e2 0xf341c3834509f2) (w 0xfe02181a5007e 0x154203cc07911e1 0xe7c2bb40f18a6a 0x1fcc32884ea834b)) (q (w 0x1274239842c8383 0x1204249425f8a16 0x1d8400c869e84c3 0x9ae24e82fa84cf) (w 0x144a13ec4af0c41 0x21ea144c1d30bf6 0x47c14340f381e6 0xa1e0e68184823f))))) (q (q (q (q (w 0x1c82148c2670e41 0xf1c13e42bf8ae6 0x9042a8854f0aa6 0x15ac3bf85350522) (w 0xa7c3b5427d8e42 0xf3441881070d7e 0x1b5c0e782bf0ee6 0x14d413e86ef0d3e)) (q (w 0x1c842b5877f0e12 0x15bc39041078522 0x41e083827d8efa 0x15ac3bf801b0a05) (w 0x21413e401b8e42 0x15ac3bf81070036 0x6e39082670e42 0x3c0f784d30435))) (q (q (w 0x85c0f884d2820f 0x157c08387a30432 0x214a083c5410aba 0xf4417041ef807a) (w 0xc437b41f18786 0x643354031806a 0x85e1c4863f058e 0x196a133c8df0cb5)) (q (w 0x1a0213ec63f0032 0x19ec1e588010ade 0x1f942b586150ae6 0xc321865b0032) (w 0x16c02c800d0016 0x15cc00a429180a6 0xa2c1c582c30626 0xd401780190fca)))) (q (q (q (w 0x2c02d805900a6 0x190c32d800d0006 0xbe006800b0006 0xc00585730c85) (w 0x2c00ac015001a 0x1382145c00d0006 0xc6c16380a706e2 0x341a58343010e)) (q (w 0x19bc14882f305ee 0x9f428d8119005e 0x102c200867907ca 0x190c2b586150062) (w 0xbdc00680030016 0x85c145829105de 0xa2c00680030016 0x466224824c805f))) (q (q (w 0x6a126c4490555 0x107c00d427d8832 0xa4622a801a8517 0x6a155c4570035) (w 0x118400d42bf88ba 0xb1e22f801a8587 0x1342169c4630035 0x11fc00d42db8892)) (q (w 0xbb628f801a85d3 0x6a17dc47b0035 0x1124241430988b2 0xc7e210801a862f) (w 0x6a153c2a70035 0x1f7c00d417382e6 0xcfe43c801a867b 0x6a1a4c5290035))))))) (q (q (q (q (q (q (w 0x178400d4359881a 0xe4646d801a86c7 0x6a0c7c18f0035 0xec400d41e783ce) (w 0xe7e433801a8733 0x5da062c0c50035 0x11243a241778892 0xee6266801a8763)) (q (w 0x6a1eec44907fd 0x12ec00d43eb8e22 0xfde43a801a87eb 0x6a0a0c1410035) (w 0x21b400d426f84de 0xffe22486b887f7 0x6a206c4490bb1 0x2c400d407580ea))) (q (q (w 0x65e22481968163 0x6a11ac2350035 0x1124212401b8342 0x7c42b786468343) (w 0xee417083ef0802 0x18cc01a803304ce 0xc0c2b586150062 0x190c157802f00a6)) (q (w 0xbe006800b0006 0xfc3f280190c89 0x164029856f0c8e 0x17dc017831900b6) (w 0x3400586430ad6 0xc00582170006 0x2c0018015001a 0x15ac3214003801a)))) (q (q (q (w 0x3627283608017 0x196437c81f901e1 0x9e432180190c7e 0x3200ac00304ee) (w 0x1ea4319402f86fe 0xc1400a802f09aa 0x6431f82dd04ea 0x15bc32386f90276)) (q (w 0x1854020827904ee 0x191400ac0030ad6 0xc61528416805f 0xce13e82fb0885) (w 0x1ff201ac00300c5 0xc0dd403f8006 0x166001875880a7 0x149a02dc0030f09))) (q (q (w 0xc16a40638006 0x7c600182768377 0x9ca0fcc00304f1 0xc42142178006) (w 0x9ce001836884cf 0x9ba13ac0030525 0xc037426f8006 0x96001802480df)) (q (w 0x10a2001c003018d 0x1b406640c78336 0x1f3a066c00f0326 0x9420c9c60f0c5e) (w 0x12ac4004251851a 0x65e124819684ef 0x86200fc789003d 0x10f441442198342))))) (q (q (q (q (w 0xa4e0a9887a84f3 0xb563ae80190d35 0x154c2a78833078e 0x1ddc0cd824101e2) (w 0x1c742b587750086 0xb5616a871c85bb 0x63a170c2430f89 0x4e43a183058c96)) (q (w 0x157405082490633 0x1e241e38485000a 0x10c07885530a9e 0x1b5416e86ed0ee2) (w 0x1dd417088910eee 0x15ac09d82d50d36 0x113418c40058e3a 0x1dd417088910daa))) (q (q (w 0x28438e856b0d36 0x1bb416a8005046e 0x163b8877505ba 0x1ac042859d0141) (w 0x8ac2e3889106fe 0x1aec3bb82dd0dda 0x1a6c00c875d05c2 0x1ae38e87750ad6)) (q (w 0x7a411b88110dfd 0x1f04050809d00fe 0x1464206864b02de 0x11e4035833d0232) (w 0x171c3a186ed007a 0xb84095889105ba 0x1a6c00c875d0daa 0x1c742b5813b000a)))) (q (q (q (w 0x25413740058eea 0xc3e6406b8162 0x187c002407f864e 0xc7c3db80cc800b) (w 0x17040eb40b185da 0x9f4284426f8c6e 0xb760b382c285ab 0xa9c1c8800f0019)) (q (w 0xdc415943198a42 0xda604d88b68567 0x5d21dcc3230b21 0x5d629c85370ff2) (w 0x3ee0c780fb0a5d 0x19c2206c0190e95 0x9bc13840818102 0x104e2b5871484df))) (q (q (w 0xe3400244178eae 0x10662068694871b 0x13fc29b8539003d 0xe1e1c38004803f) (w 0x121c4c3890009 0xf3400243838706 0xf561ea8004879b 0x12098c1310009)) (q (w 0xc4c00243cf879e 0xf461e880048627 0x121e9c3d30009 0xfc400243cb8796) (w 0xfbe1f7800487e3 0x121f9c3f30009 0xf04002437b86f6 0xf0e1e180048783)))))) (q (q (q (q (q (w 0x121e2c3c50009 0x4bc00243ed87da 0x102e2058004825f 0x12200c4010009) (w 0x101c0024405880a 0x100e2018004880f 0xfe2002c4090009 0xff41c743f987fa)) (q (w 0xf7e1fe83de871f 0x4da1f0c3fd07c1 0xf343ec413787fa 0x7e1c3801e87fb) (w 0x702116c51b0459 0x11c40f741c18a16 0x55e28c815683df 0xc6210fc519043d))) (q (q (w 0x1464013431985d2 0x10262858432804f 0x7c20fc3cd0aa1 0x10861f8855a803f) (w 0x1f2434a838b0819 0x1c542b582e90eae 0x1a541bc8570881b 0xbfc17e83cd07b2)) (q (w 0xb34027804d0096 0xde61d382d1059e 0x1d2c38a80190d29 0x1cf407886cd06f2) (w 0xde62098757081a 0xcf43a8824b0271 0x1b9436685730712 0x48411b86fd0482)))) (q (q (q (w 0xb3416782430ae2 0xb44025804f009a 0xde438a80190e96 0x12e34a840d0e7a) (w 0xd5437e824b0701 0x5bc3a58057010a 0x1a5405380410032 0xbfc18082fd0e2a)) (q (w 0x105c025874f0a2e 0x13e2b98714809b 0x13c026837b0831 0x77c37c40578e2a) (w 0x71416d848d0646 0x157c2ad874b0b1e 0xfc423280190c0e 0x10c1f186cd0d2a))) (q (q (w 0x15c2b585210eae 0x12c026804f0e2a 0x1002025c30105fa 0x1c52026c40500e6) (w 0x12e02587530ade 0xe9404c81030265 0xf042028345009a 0x1b7a027c53f064a)) (q (w 0x1a8202bc68b0032 0x17c44e40738ade 0x1a8c2b786a10a6a 0x6432281590ad6) (w 0xd2042c0970126 0x21402b41038322 0x1740388102810b 0x17e02f810a8207))))) (q (q (q (q (w 0x25c3218159047e 0x11c0ee42cd8126 0x9940ca81b70362 0x30c08180f4836f) (w 0xefa0eec0130f32 0x7720e1c23f0386 0x70c02e81b701a2 0x1b40f58159047e)) (q (w 0x9d414d41c3883a 0x22bc0e182d703bb 0xbc40ee41c382b2 0x127438f88af0386) (w 0x190c0ac82cd0e46 0x70e24a8093012e 0x68421180c30025 0x1422061c41d063e))) (q (q (w 0x230c0a3860301f2 0xe5c1ca87230362 0x21c1e480ef078a 0x70e19881c2828f) (w 0x3ac0d981030361 0xe841d185088207 0x16c43ca88c283bb 0x98c2c385570b92)) (q (w 0x1bd40f0831d0492 0x9961cd839c84c7 0x45c01a81730671 0x3d4023826304ca) (w 0xbb418f810303ba 0x29c25c821f028e 0x34c04380ab03c2 0x7ac0ac868f047e)))) (q (q (q (w 0xd3416f82d70d92 0x1c8c299850f063a 0x1b437a871f059a 0x2ae04980970c86) (w 0x4c401a81910dcd 0x1a0a08bc0eb025e 0xe3418141478a3a 0x3d40238407080a)) (q (w 0x45c0a381dd04ca 0x133c391856d078a 0x56411f80ab083a 0x24c04b864303d6) (w 0x13a420240ab85ae 0x8fc41686830216 0x24c04b864303d6 0x77638d83ed078a))) (q (q (w 0x6841d284b901c9 0x77427e841d063e 0x25c3218159047e 0xca416f82d70126) (w 0x42c38d83ed078a 0x25c321823f078a 0x15b439140e58126 0x8fc072805f0217)) (q (w 0x24c04b864302b2 0x137c0d640e58156 0x42409b80710a42 0xca40858539074a) (w 0x1c607180eb01da 0xfb41d284fd022d 0x39407680e300e2 0x8fc055871b0652)))))))) (q (q (q (q (q (q (q (w 0x25c32181eb02b2 0x157434140718126 0x1c8c08b84f709fa 0x6b411d805b00a6) (w 0x4c401a81910362 0x7ac0ac823f025e 0x1c404980970c86 0x8ec085405381d6)) (q (w 0x56411f80530206 0x1c404980970c86 0x1c4c062814480a7 0x59c0bb824505da) (w 0x1c7c2448485038e 0x56c0d881ad0292 0xf4c43e81950846 0x1b24043833101de))) (q (q (w 0x17406880f480b7 0x1c92055c1a900bb 0x95c2e88631040e 0xec40ab84f30b26) (w 0x100a068c1e1081e 0x31401a830307e6 0x6b402380d102e6 0x14240a2831b0706)) (q (w 0x108c24484850292 0x1b437a82d9032a 0xd6123871f08ea 0xbbc07a81a5080d) (w 0x2ac01a801305f2 0x17201ac6c900da 0x8fc00983bf0092 0x6dc0d7404780da)))) (q (q (q (w 0xd40618047032a 0x14340f5805b028e 0x1c8c03886f50a66 0x70c029833100be) (w 0x190c0ac868f00da 0x15b411f8093012e 0x56411f805f0e46 0x21404980970c86)) (q (w 0x24017403580ae 0x21f4017c0110026 0x10c2b58174808f 0x61412088a88093) (w 0x173401e85890aaa 0x11940b782cb0e26 0x11041b1828d05e2 0x1b24258868f088a))) (q (q (w 0x14e429b84fd10fa 0x14ec05080430ad6 0x4c004800a80a7 0x14e429b84b10022) (w 0x5bc42b400b8086 0x1652009c1e104ae 0x12c10e405b8096 0x17e025858080bb)) (q (w 0x17c2036c04b0b05 0x12c44b40718096 0x24e0258736810b 0x29204bc04b0259) (w 0x12c02240a58096 0x2ae025857c808b 0x8e2061c04b0751 0x12c19640c58096))))) (q (q (q (q (w 0x396025840881c7 0x9a075c04b045d 0x12c14440278096 0x2c27e82508097) (w 0x10fc008802481db 0x14dc27e848101da 0x4600580530a72 0x10c2b580490e31)) (q (w 0x2840a5801281db 0x11e40b088a90a76 0x14c0ae80110e26 0x17ca009c0430ad6) (w 0xa8413d82b107ce 0x4c17d83f5087e 0x11e4347803d06ee 0x13f407687131152))) (q (q (w 0x2c0a580490a6a 0x440b080430ad6 0x15ac364805302ba 0xe241f1400b8086) (w 0x2122008c56b0ae6 0x21bc3d34013871a 0xf043c140499106 0xf440234053864a)) (q (w 0xff42a840478786 0xe341c182a881db 0x14941f8855e81df 0xe0c0be873e81eb) (w 0x74402d4103871a 0x89c39781510392 0x4260b7803d03de 0x1c6208bc56f0ec5)))) (q (q (q (w 0x15cc38c412d8ade 0x14e42a883c3025f 0x12dc257865f0482 0xd6a096c12d0ec6) (w 0x4f408b413187e2 0x1c64096856b0eca 0x12c2718092825b 0x1fcc43084dd0bf6)) (q (w 0x176c2ee85df0f42 0x92402c826900ca 0x34c1158121020e 0x1ba40ea84a10e52) (w 0x3b43b1404b88ea 0x12c2a0856f0ae6 0x4ec3688697025a 0x45a025c56b0eca))) (q (q (w 0x2172025c04b046e 0xe341fd80938496 0x1c02076c12d0dd2 0x41e3af804b0496) (w 0x49c090811d0089 0x62c14281070272 0x6740cf814d0862 0x17e42dc87e90fe6)) (q (w 0x19cc2b980ed0e7e 0x1c0411181d50942 0x4b437481530096 0x1a5c368875f08ea) (w 0x181c16240458e32 0x1d6c2db83f10f42 0x1cfc08c810f044e 0x11bc09781031092)))))) (q (q (q (q (q (w 0x1d94096888502de 0x1142b5813b0da2 0xfaa025c6970e32 0x15cc076c0ef071a) (w 0x11438c804b067a 0x3be1f8835c8097 0xfc4081c38306b5 0x14fc3de8364820f)) (q (w 0x45e1e6854c821f 0x47628381ed0019 0x1c9201dc03b0219 0x4360518205049e) (w 0x49e17d827d058d 0x60a096c1551101 0x234059811b0156 0xc2059c0e101be))) (q (q (w 0x28c02f805b0bca 0x7b44024031814e 0xc94191864c81bf 0xf342dd840b0802) (w 0x220c35140e18712 0x18b42e081d302a6 0x12840a987651052 0x154074804c8237)) (q (w 0x16ec17783230606 0xe241e680e10a9a 0xabc21380430236 0xc94357404d8f02) (w 0x16ec2a682ef0de6 0xabc21380e1009a 0xe243c08043079a 0x25404d81ba809b)))) (q (q (q (w 0x38613e844080ab 0x7c2074c1bd0de9 0x1494098411b864e 0x1da097c37b0646) (w 0x1c418840778182 0x7940a988a480e3 0xc242ad413188d6 0x5162cc86c0826f)) (q (w 0x16ea0a3c38d07f5 0xf1c410414d879a 0x56e191810682af 0x187437588a9053d) (w 0x8dc0fe85990dba 0x1b1402183cd083e 0x15ac34580570dd2 0x15bc36f40578dbe))) (q (q (w 0xfda02bc0570de2 0xabc46f833d0712 0x15cc02b415d869a 0x12141b140578dbe) (w 0x9f415f83990282 0x9840fd827282e7 0x2c16a41758716 0x5f6005855082ef)) (q (w 0x13b4190849101c9 0x14dc43f834281cb 0x60e20f855509fe 0x8020c5c11507f1) (w 0xe1c02940038006 0xc8c1bd834480a7 0x153c28a84bc832b 0x107a0cec4fd0516))))) (q (q (q (q (w 0xc40cc419f846e 0x5c401d812d0986 0x172431885b904e2 0x103c237816f0a32) (w 0x16dc27188868063 0x16a073c0e711ce 0x666101803b025a 0x24404583b70189)) (q (w 0x59419983ab04be 0xa0418e87950fe6 0x686072833282cb 0x1e543f984c101c9) (w 0xa0436382b50bd6 0x39601e847706ee 0x1e543f984c10341 0x68623b83770502))) (q (q (w 0x5ce17682fb02e5 0x14841bf83231039 0x14841c1852e834b 0x47440b81a48353) (w 0x46446f871b06fe 0x6b628e868f0e26 0x1f9a020c0410d11 0x146440d41af8016)) (q (w 0x8cc10c8508836f 0x2843d580570377 0x77c0f0824911ce 0x29c105830709c6) (w 0x1464213876d0f02 0x18bc439813b0f42 0x76438d41bd82de 0x11a41c480448387)))) (q (q (q (w 0xabc2b683170a5e 0x179c2dc82a50fe6 0x5540a780010332 0x6e421381c30bea) (w 0x9b40b8802b0f42 0x11d42078519089e 0x5bc31788730276 0x6053850b093a)) (q (w 0x78405085410375 0x109c000882f03be 0x18bc439813b0f42 0x142c473805702de) (w 0x16c0aa85f48003 0x16438d806503b2 0x20bc0f081e30142 0x1e8405380010492))) (q (q (w 0x18bc227826d02e2 0x11d4207851902de 0x2ba000c49d0a16 0x82c18381e10492) (w 0x4ec3d085190002 0x9c4261816f10e6 0x38c05a40018c5e 0x239439285a9010e)) (q (w 0x52c0aa85bf0c0a 0x28402e85f5030a 0x9c105830703c2 0x43b7810d014e) (w 0x5c4439802b0f42 0x5bc317844f04da 0x127423a840f0a32 0x628588e700ae))))))) (q (q (q (q (q (q (w 0xb92013c0190095 0x17fc11384db0ada 0x16c2ba81cd0996 0x142c24e88a7085a) (w 0xec207809f0052 0xa60b78475025a 0x148409d856b0e35 0x11618f81f88057)) (q (w 0x16634e80190e3d 0xdb4398405b8ebe 0x19618e80a70b0e 0x27e3bd856b0e3d) (w 0xcf2035c38b00d5 0x14d406f40af81da 0x38e0b08056816b 0x3b61e183d11069))) (q (q (w 0xd72086c17d0b36 0xa4418480b5031a 0x3d40d4855b062e 0x10c351838307e2) (w 0x2d6347856b0276 0x3c444e822101b9 0x17142c58333074e 0xa4c079862d0c56)) (q (w 0xc741b5868902a6 0xa0425080b50d32 0x10c351869d0a1e 0xabc34781d50ad6) (w 0x16941a0858e816b 0x2a206ec36b0546 0x3d4083835d0222 0x37434c838307e2)))) (q (q (q (w 0x2bc08c81e10496 0x8dc344868d08f2 0x1a8c15780b5021a 0x1a3c2b5813b0086) (w 0x239c34440a98662 0x51c424869d0a1e 0x4ec0548693071a 0x1a32054c68f0ad6)) (q (w 0x754344819f0126 0x1a5c0218117092a 0x24e347856b0152 0xa7425e80070035) (w 0xaa40fe834b05e6 0x24c0a385bb0646 0x107c0cd86a30d3a 0x1a5c08b8389079a))) (q (q (w 0x1a3c2b580430152 0x10e40ab8834800f 0xf8c00387f104ee 0x1a5c1e68389022e) (w 0x15ac02186a30152 0x12bc07640078d1e 0x1a8c09e824101e2 0x1c02b868f0ad6)) (q (w 0x6e1208056800f 0x212049c1eb0629 0x2f419b82e7075a 0xf0c11d4085811e) (w 0x2a6120813d0aa2 0xdec29283f106bd 0x2d638c871b0646 0x1e4a05ec1af00ad))))) (q (q (q (q (w 0x18402f40dd8116 0xc1c0e881c90af6 0x424113872f02a2 0x17e0b7803d03de) (w 0x19242ac810104b5 0x13bc0f0844f054a 0x6d42ea85e30032 0x1bec460857880c3)) (q (w 0x6e410581e300c2 0x1494210406182de 0xcdc276889481db 0x15a079c7950fe6) (w 0x57c02b40f5847e 0x4360ac80568213 0x15a08bc23300ad 0x6c402b414f8366))) (q (q (w 0x55e0cd84bc82a3 0x12fa0acc4af00ad 0x64402b415f8336 0x5c6302805682c3) (w 0x15a0c8c19b1151 0xbd402b41998c1a 0x6c64228056835f 0x15a0d9c32f00ad)) (q (w 0x66c065406f80de 0x6d60df80568197 0x15a0ddc19b0f3d 0x2c402b40cd819a) (w 0x6fe1b480568163 0x67209ec13d00ad 0x66c07b419d8336 0x60e0cd818281ef)))) (q (q (q (w 0x8b202bc0a900ad 0xbdc1a140a982de 0xe241a2419b85e6 0x8020e1c3cf0132) (w 0x141c193834b004a 0x70c1e78099035e 0x21f2012c38901ea 0x5642a741af8796)) (q (w 0x6c32980470a6e 0x6c408c811c808f 0x159c39141b1867a 0x7a023c725008e) (w 0x5a434187810036 0x5c200fc0470ad6 0x38c3b780a10772 0x46418b88df0fb6))) (q (q (w 0xf4232813b02d2 0x15ac35186db0e92 0x27c341804c8387 0x1d240ec81c3067a) (w 0x1b6c1c483e3003e 0x7e023856b02d2 0x6438d858d0d55 0x1a842b7868e808f)) (q (w 0x25c05582868387 0x2ec15a80fd061e 0x23c04580910c92 0x18442d185b90bd6) (w 0xc74053816511aa 0xf41bb850d0032 0x4dc08e408b8502 0xa8442d40918a02)))))) (q (q (q (q (q (w 0xcac31581070b66 0x6cc0a586431052 0x147401a81b50402 0x1204bc6c9003e) (w 0x68418585a30cce 0x1aac1dd808f01ca 0xfc41c18091012e 0x1274045871b0352)) (q (w 0x161402c8377007a 0x14740a380af0e26 0x19a43878331003e 0x22e28680190d92) (w 0xa842ad84ff020d 0x1474138888b0986 0x65c050409787e2 0x4b401480eb040a))) (q (q (w 0x18ec0dc87f30076 0x18c431785d10b82 0x146428e80970c6e 0x1f8a01dc46f02de) (w 0x41c1ae84ff00fa 0x147442481b10232 0x1f61c1801f07e2 0x1fcc31d80290415)) (q (w 0x18bc0ef85d10b82 0x25c01d86370c62 0x1c3c00f807d00b2 0x1b24045816f0a32) (w 0x22d410f40298032 0xc201dc1df03d2 0x1e54018c00109fe 0xc2055c51d0c06)))) (q (q (q (w 0x52c23386230fe6 0x10ec35580350402 0x212402c803b0156 0x29c46f8713071a) (w 0x22c014871b063a 0x19a439186c90a1a 0x14740e180190e1e 0x13fc44f4029803e)) (q (w 0x18bc000820504e2 0xd340b7851d0f42 0x14cc0684001814e 0x13fc19280cd0142) (w 0x2fa018c50b0636 0xd0c1e083cb1082 0x26c04a86430062 0x52c13d85c303ee))) (q (q (w 0x119428e8467085a 0x7c2ab838907c6 0x103c24e850b0d92 0x404b871a8063) (w 0xc431180018c5e 0xc6364868f003e 0x1c4c01dc15d0e35 0xc438f884900fa)) (q (w 0x1a3c1c4801f0a3a 0x3ac05040318d92 0x23404480b30346 0x36406a80d7010e) (w 0x2ec08f80b901b6 0x1a3c17185af0b82 0x208a03ec6c90e1e 0x28427385330452))))) (q (q (q (q (w 0x142c0a581a30402 0x46a045c71f093a 0x9ec2e183470212 0x1c7c0da808b0ac6) (w 0x17204bc6570c5a 0xfa4080857b00ee 0x7340ed820906a2 0xa1413f84ef09da)) (q (w 0x158c32e88a3030e 0x127428588a70a36 0x152418d86a880bb 0x78429982290b26) (w 0x2ae2a080b080ef 0x136c060830f01d5 0xb4c0c484c3042a 0x82c0b381790292))) (q (q (w 0x2840f085330452 0x162402e81550156 0x11432185a30b4e 0x7dc04d80950172) (w 0x190404b808703fe 0x174c307807d0c5a 0xf8c232851d0f42 0x1aac334870f0aae)) (q (w 0x1274364803d004a 0x146c1c4833d0e3e 0x1c4c3478371014e 0xc40c7834d0552) (w 0x22c0594045803e 0x35406b80870112 0x47c05c80db01b2 0x16b42db864f0176)))) (q (q (q (w 0x29c1b880450b42 0x1c3c2ab83e308ca 0xe2419e80250d56 0xc40c78713007a) (w 0x11634786c9003e 0x4441e581330809 0x158443e85410f22 0x13c04880750a12)) (q (w 0xfc419183090556 0x11405a871b02b6 0x9428e87230062 0xa4025838907c6) (w 0x15bc018c01f0aae 0x43408d8850808b 0x29202ec1ff0212 0x99c0b8408b861e))) (q (q (w 0xe240c780ab00ba 0x14742a0806f03d2 0xfbc027405d803e 0x75c0de85b6809f) (w 0x231415c814b025e 0x46c3bc83470402 0x174066806f04ce 0xf8c28e81e9037e)) (q (w 0x13c01880410aae 0x7c014804b0712 0x32202ec0450d42 0x3b2037c24b0b96) (w 0xa7c3b6815b0612 0x284112806f03b2 0xe241f1851d00ba 0x1b0409080410aae))))))))) (q (q (q (q (q (q (q (q (w 0x7c014804b004a 0x17601880450d42 0x102c2008161007d 0x841758151029e) (w 0xd0c0ff8199031e 0x66c474805500de 0x1eac3a682250796 0x48402e84ff0a7a)) (q (w 0x13c02286a10d82 0xe2401280310082 0x8600f80290096 0x107c003802700ad) (w 0x7c2ab80210086 0x12c00c80728043 0xaca012c0210036 0x38c1b18597041a))) (q (q (w 0x10ec38f860909b2 0x1c6c3898495093a 0xd9c1c1838d008e 0x6c39185330442) (w 0x3d435581170142 0x94347804b0042 0x1c6c04e80ee804f 0xddc01e88df024a)) (q (w 0xa60b781190e26 0x12742a480010c9d 0xec401488490e3e 0x9aa000c50d0a3a) (w 0x1c4c38f83770502 0x7840008147015e 0x9c1f184650d92 0x1aac29983bb011e)))) (q (q (q (w 0x12c012868f0e46 0x6c110801f0aae 0x8408b80a101ea 0x27405380b48003) (w 0xd4424b8070804b 0xc6c38d8739117e 0xd2c1a2861d04f6 0x15241d383af077a)) (q (w 0x1e8430787f30ca2 0xe2405c85a10b46 0x127428585330e1e 0x65403a81ae804f) (w 0x6bc1a240298646 0x1e8403e403180ea 0x13ca01fc64f0cae 0x36c06280bb05c6))) (q (q (w 0xfc2a483af077a 0x23404480310636 0x1c6c39c8371004e 0xf4285849d0052) (w 0x63c19e87130e3e 0xe241f18465009e 0x14cc36486690aae 0x1a3c28e802503c2)) (q (w 0x199403b40278662 0x1fcc285840f093a 0xc8c09a40298ca2 0x1c7c42481ad0e26) (w 0x5bc10585c90052 0x78401280270762 0x1a3c39186ab0d92 0x119428e804f0662))))) (q (q (q (q (w 0x962ab838907c6 0x2840f981fd0ade 0x88400d80f5022e 0x9e00f80010042) (w 0x9c350812100dd 0x7cc0fe80250082 0x6c07a81170142 0x7c00080210442)) (q (w 0xa62b78144804f 0x7cc0fe8025004e 0x6c07a81170142 0x7c00080210442) (w 0xa607a8028804f 0xf2c03a80091189 0xa7c3b684c50646 0xa42b786a103b2))) (q (q (w 0x104013818f067a 0x7cc0fe804f004a 0x28400083310712 0x88408b801b01ea) (w 0x600f851d0042 0xffc34340098ae6 0x1acc350401f8d62 0x2434187228043)) (q (w 0x8f4456854e804b 0x6c00483c707ae 0x9400d8653004a 0x42c00040258012) (w 0x9e01280f10012 0x1c8c09e81590f15 0x9400480010ada 0x6c0854025804e)))) (q (q (q (w 0x400480250037 0x9e240883a804b 0x6c2b680bd0e45 0x27405b40298002) (w 0x8b438d82bd036e 0x1c4c174840f02de 0x1aac0478123109e 0x56411e83db0726)) (q (w 0xdd429686530a9e 0x84c0e5403188ea 0x1aac047884f0e26 0x153c1d3815907b6) (w 0xc401fc50f0ca6 0x16408581e10d92 0x13ec28085070052 0x6c0b880a10402))) (q (q (w 0x434780250e32 0x1162b680008053 0xe5435584f10061 0x56411e83db007e) (w 0x147409e80f10a6a 0x4347801b04ba 0x1c6407180590a1e 0x226c01f4031804a)) (q (w 0x6c09e8535092a 0x1c6428780010d1e 0x18243cd825d004a 0x16402287230062) (w 0x1b24014814b01c6 0x2401280010e32 0x1be4148803e8053 0xe5405e871f03ee)))))) (q (q (q (q (q (w 0x156c0e282db0d92 0xf7c09d880b0726 0x1c9401480350a2a 0x6c2a781590ca6) (w 0x434780250096 0x6e00085690012 0x400d85690085 0x600080090216)) (q (w 0x14542cd83c310f9 0x21dc36d40098aa2 0x129c11881c08037 0xe4c040402582a6) (w 0x342c88345034e 0xc8c0d287ad0f82 0x1aaa006c52106fe 0x39a014c6c30ad6))) (q (q (w 0xc60b7846f081e 0x694087811d0ce1 0x7c08c837f0646 0x14d401886bd0256) (w 0x7e000851d0d4a 0x7c018c56f0d81 0x1a1c35580190d6e 0x50c11a401f8052)) (q (w 0xd24161803300d2 0x147407d83910282 0x1aaa01ac2fb04fa 0xd435b803f8032) (w 0xd600f80290d0e 0xd2a01fc03f0d0d 0x107c1fe804583fa 0x9ec1c480310a6a)))) (q (q (q (w 0x16e43f984310ae6 0x12840a986ab1106 0x63c358800103a6 0xa4343803f0d6e) (w 0xd435e8475003e 0x37402f401f8d4a 0x540164029807a 0x1fb200ac0950136)) (q (w 0x7fc3eb402d83d6 0x12040ba828f002a 0x28403d82e88063 0xb841f18749003e) (w 0x151c021804d033e 0x1ee41c480010db6 0xd6392806702d2 0x1dbc154801b02e5))) (q (q (w 0xfe1c4833c8037 0x6c3ed800d0141 0x1b6c3a4803d08f2 0x1b6c0e9803f0232) (w 0x5a401887250002 0x19c01a877b0e4a 0xf3c00f400d8d46 0xc8c1be86348037)) (q (w 0xd615181928063 0x1b242b580410019 0x10604c801e807f 0x141421f829700a1) (w 0x104424d842e808f 0x1e40ca80ac809b 0xf2400f404f820a 0x15623c871280a3))))) (q (q (q (q (w 0x3202bc0f1013d 0xbb4093405987e2 0x17e15680fa80bb 0xa033c53b033d) (w 0x14643d740038a0e 0x1be0e9813080d3 0xd2032c51b00c9 0x2c00440358a2e)) (q (w 0x1c61c283188013 0x3ca039c17d0305 0xddc01440758a1e 0x1de1be87ba8053) (w 0x3203cc5410019 0x14f4006407b8a4a 0x20629f800c80fb 0x32044c55d0019))) (q (q (w 0x156c006408d8abe 0x246121801e801b 0x7a04ac3d9003d 0x34c1f0401f87aa) (w 0x18628c8060812f 0x1e6c441889906b1 0x26623a82ed0b12 0xafc38d82a10f49)) (q (w 0xbb4174839f028e 0x27e13c87128137 0x143c04c86130136 0x26e15080488133) (w 0x3408a81a507f1 0x10c413d85690112 0x59c0c085b90fe6 0x11cc176809b05a6)))) (q (q (q (w 0x1c4c347803d0322 0x10c413d8044814b 0x107c44185b90fe6 0x6440528389079a) (w 0x11cc34786c90196 0xb7c24a871f0e26 0x31c24284870912 0x64404c4045831e)) (q (w 0x125434786c90196 0x12c38f8485090e 0x5bc0574045808a 0xf41578055030a) (w 0xd6c19588f0814b 0xe0c02c800506ba 0x1c6c1ee8450800b 0x1626d830b000a))) (q (q (w 0x16dc159808b0069 0x3201ac5bf0b66 0xe0c02c835b09fe 0x130c26580350e36) (w 0x5bc1bb803d000a 0x2bc38980550232 0x18bc198870f0026 0x159c430863d0b6e)) (q (w 0x1641a7871a806b 0xa0c01a408b87ca 0x1bd426b813f056a 0x130c045800d00f2) (w 0x2bc08c816f000a 0x1c4c02a8377007a 0x18f42b3813b0026 0x2184307862f0b66))))))) (q (q (q (q (q (q (w 0xcc40c885b70b7e 0x4c0528712800b 0x1600283310322 0xa8415383530e35) (w 0x1c8a009c2a7109a 0xc2eb856702fa 0x13fc19583f30436 0x7a4074836106ba)) (q (w 0x13b420a80850706 0x15a437a824904b2 0x1ecc034809d0146 0x1e542d482cb0b6a) (w 0x16fc3d0862f019e 0xac38f85b70b72 0x237c03782270e36 0x11b41bb811902de))) (q (q (w 0xf400081910992 0xe36487130d1e 0x1a3c38786690051 0xb8c31187a108da) (w 0x1284234862d0b82 0xfc38980010e3e 0x166c028887c8053 0x2c30c817d0a2a)) (q (w 0xd6c041818c8057 0x1641c1835d011a 0xd6347803b0276 0xee09d80590205) (w 0xc09d80050d1d 0x439184a30052 0x140058034800b 0xa400181190e26)))) (q (q (q (w 0x16015810a8007 0x6142df85a906e6 0x1c4c01e819102de 0x11b434780010d92) (w 0x1b22014c0290e26 0x1c7a001c0290006 0x2124364802982f6 0xc1c680010276)) (q (w 0x234c3d882c88057 0x5fc0c2814b006e 0xab407c85b70c76 0x1ccc38f84811092) (w 0xc1c6868f02de 0x40c8802b0992 0xa2015c6c908de 0xc36480010a56))) (q (q (w 0x814030860a8053 0x1e84307862f0b52 0xd60b785b70b7e 0x14140f680270c85) (w 0x32a013c2010126 0x29c01a817f000a 0xa438d80a902de 0x1c3c334819108de)) (q (w 0xdd400182af0002 0xe364868f0056 0x185c171816d0009 0x79c38d831d0676) (w 0x1a3c00180490e26 0x3c00086c90322 0x9f40a082a1015e 0x419881bb05f6))))) (q (q (q (q (w 0x160a5800305da 0x9e43898003028d 0x40c8871f0942 0x3e347814b0d92) (w 0x14542a7804502ad 0x15b42b487230086 0x40018859001e 0x127a002c1f5000a)) (q (w 0x3ac026806d0186 0x1e543f981470252 0x95412982e30ba2 0x29c03286170c22) (w 0x1ce4150801306da 0xba403883910e36 0x143c23a82790e26 0x19a438f80cb0942))) (q (q (w 0x64434780030e1e 0x22007c0010d92 0x121426d815f061a 0x6140b3805d0986) (w 0x17cc2f685c10c7a 0xddc01e82a10562 0x15424a827b05e6 0x11c019871307d6)) (q (w 0x5c007802705f6 0x7ac0c886f50c86 0x77c28381ed03d2 0x1410086c90a0a) (w 0xc34780010662 0x15441ca848e800b 0x1c8c02182bf02d6 0x15b42b482b703ee)))) (q (q (q (w 0xbec17680af07f6 0xbcc011829b04fa 0xcc417d80e10066 0x123a004c0050006) (w 0x67404c854f01ee 0x15b42b487230086 0x1c4c17681f7028e 0x64438f84a104f2)) (q (w 0x14001868f0002 0x436480090196 0x1a3a002c00503fe 0x64406584a104f2) (w 0x2638f80010d92 0x24389856d028d 0xc00286190e46 0x1d42d1836e8013))) (q (q (w 0x51c1b3871b076a 0x425083fb067e 0x1c7c00186c908ea 0x27c3478009011e) (w 0x128436480cb0322 0x2634780010e3e 0x240018331015d 0xfac1ab8176801f)) (q (w 0x1c8c19e81f3071e 0xadc16e401385da 0x7ec38d8033045a 0x15b4009833d067e) (w 0x14176868f0662 0xc004827d05f6 0x15b40074003801e 0x1400186190e46)))))) (q (q (q (q (q (w 0x7fc36588488007 0xc4c43e841b0ff6 0x14c240828f0716 0x110a002c0030096) (w 0xf2c0ff887d0836 0xb0412681ab0062 0xa3c1c58053000a 0x1624080030096)) (q (w 0x141420e82670895 0xe2c14784f709fa 0x25a004c0030096 0xd2c1a3839505ee) (w 0x2440c87fb03fe 0x3fc1478481000a 0x16001804b0716 0x9f403f802d0721))) (q (q (w 0x1c6c15488df05f6 0x3fc095837f0e26 0x10c09d80030096 0x62a004c68f0d92) (w 0x21c0068089104e 0x29c26d80b90986 0xdfc1c4871b061a 0x4ec001804b06ce)) (q (w 0x16fc2d4803d0086 0x10c413d88610c7a 0x1a3c44185b90fe6 0x1b2423a84a10322) (w 0x2438f80010196 0xf340918094801b 0x18a405c80870696 0x3e01e80a706e2)))) (q (q (q (w 0xc8c089809b0299 0x9ec006800f0e36 0x16fc3f985a90862 0x12c15788830b72) (w 0x1a3c021813b0006 0x1b2423a80cb0322 0x4004871f0942 0x2243178334801b)) (q (w 0x217441582490b6e 0x12840068713031e 0x644004871f0196 0x4ec001804b0002) (w 0x842004c6c90086 0x15a42db8067014e 0x24001804b0856 0x1b2401e80010322))) (q (q (w 0x7f430e400d8d1e 0xdfc2b483cd00e6 0xc025800d0e36 0x3638f80010012) (w 0x6441d985fd1055 0x1c4c0c7803f0196 0x24001804b001a 0xe22006c71f0002)) (q (w 0x12c00680ff0ad2 0xe22004c0090006 0x12c00487230ada 0x1ac00e400d8006) (w 0xe9c012801a801f 0x21c1b887968027 0x4c300834b0e36 0x1fcc2d4843104f6))))) (q (q (q (q (w 0xf421585b90b7e 0xcf4389871f0196 0xc025856d031e 0x1c8c251868f001a) (w 0x3600081910012 0x15423a800f0e3d 0x36001804b001a 0x12c0ba80050081)) (q (w 0xc8c01d40058006 0x159c46f871b001f 0x1438981190ada 0x2439180030096) (w 0x239a001c00d0d1e 0x34001871f0a16 0x1b2400080090e46 0x16403b80628007))) (q (q (w 0x16191837b00f6 0x1de4048809500ad 0x101a004c05b0ade 0xf340a6804f0576) (w 0xc8c002800f00b2 0xa7c3b440058086 0x441c48707000a 0x1de434e805b00ce)) (q (w 0x15ac0ea85730ade 0x1ca004c0010012 0x1c7a006c3cd0712 0x2442a840098012) (w 0x4e23a80088023 0x46021801f0021 0xa003c0070d41 0x75c3ee40178ade)))) (q (q (q (w 0x10c431685c11106 0x1284020834b04f6 0x6c1c483e30026 0x4400b8039000e) (w 0x40a98003039e 0x1a008c03f0012 0x4e02580190ade 0x1f401740198006)) (q (w 0x83c2ef401b8102 0x54c31c8269028e 0x1ab200ec4a1039e 0x9bc0c7401f86e2) (w 0x1db4053801f0e8e 0x22404684c300b2 0x19c03c801d0492 0x7e09d81cf02a6))) (q (q (w 0x4e400e80050e81 0x484004824b053e 0x14bc11581cf000e 0x48418283890276) (w 0x48400f80a1000e 0x5c00380010456 0xc00880190012 0x15cc0014005807e)) (q (w 0xa002c005000f 0x1600280098ad6 0xa6400240118902 0x7614a80048033) (w 0x1200fc1630009 0x19f400240238886 0x9e0198004804b 0x12014c2fb0009)))))))) (q (q (q (w 0x9f4002402b86c6 0xc603f8004805f 0x12005c00b0009 0x2bc002403382ea) (w 0xb60168004806b 0x8a002c7bf0009 0x85a00cc019003e 0xaa419180df005a)) (q (w 0x57c242801b057e 0x64013802b003a 0xc004818f005e 0x6617680290002) (w 0xbc00c805f0281 0xe4200cc2ed0052 0x14bc02f8031005a 0xa417680190016))) (q (q (w 0x1c01a400b805e 0x1400a400b8016 0x1600180330022 0x341e681fd0049) (w 0xf8c08c800f0042 0x5c01f8389000a 0x2c00380010012 0x180070026)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h27 h56 h64 h90 h92 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u96 := (R u124 (R u92 (R u90 Z1433 90) 92) 124)
  have u84 := (R u124 (R u92 (R u90 Z1435 90) 92) 124)
  have u76 := (R u124 (R u92 (R u90 Z1436 90) 92) 124)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u90 Z2976 90) 121) 124)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2462740 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R u90 Z1339 90) u122 122),(R Z2482 u128 128),Z3696⟩,⟨(R u65 Z427 65),Z1726,(R u124 Z2687 124),Z3936⟩,⟨(R u7 Z725 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121),Z4056⟩,⟨Z993,Z2254,Z3327,Z4167⟩⟩,⟨⟨(R u65 Z68 65),Z1500,(R u121 Z2529 121),Z3763⟩,⟨Z497,Z1765,(R u56 Z2766 56),(R Z3958 u76 76)⟩,⟨Z770,(R u57 Z2074 57),(R u124 (R u121 Z3028 121) 124),(R Z4074 u96 96)⟩,⟨Z1106,(R u101 Z2320 101),Z3432,Z1106⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R u90 Z1544 90),(R Z2589 u122 122),Z3832⟩,⟨Z605,Z1865,(R Z2805 u120 120),Z3978⟩,⟨(R u65 Z840 65),Z2158,(R u121 Z3144 121),Z4106⟩,⟨(R u71 Z1172 71),Z2356,Z3515,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z1600 u91 91) u96 96),Z2644,(R Z3900 u84 84)⟩,⟨Z677,(R u101 (R Z1904 u69 69) 101),(R u57 Z2917 57),Z4004⟩,⟨(R u90 Z908 90),Z2220,(R Z3261 u128 128),Z4135⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2379,Z3620,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R u27 Z1364 27) u28 28),(R Z2486 u128 128),Z3712⟩,⟨Z441,Z1732,(R u101 Z2734 101),(R (R Z3940 u76 76) u84 84)⟩,⟨(R u71 Z740 71),(R u101 (R u71 Z2000 71) 101),(R (R u121 Z2945 121) u122 122),Z4060⟩,⟨Z1023,(R u124 Z2261 124),Z3335,Z1023⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1510,Z2559,Z3780⟩,⟨(R (R Z540 u76 76) u91 91),Z1813,Z2772,Z3964⟩,⟨Z776,(R u121 Z2102 121),(R u124 (R u92 Z3087 92) 124),Z4085⟩,⟨Z1118,Z2330,Z3437,Z1118⟩⟩,⟨⟨Z293,Z1553,Z2594,Z3861⟩,⟨Z635,Z1869,(R u56 Z2811 56),(R (R Z3984 u84 84) u96 96)⟩,⟨Z859,(R Z2168 u122 122),Z3183,Z4113⟩,⟨Z1183,Z2365,Z3574,Z1183⟩⟩,⟨⟨(R u71 Z362 71),(R Z1627 u28 28),Z2650,(R Z3909 u96 96)⟩,⟨Z688,(R u37 Z1912 37),(R u57 Z2922 57),Z4008⟩,⟨(R u27 Z919 27),Z2224,(R u64 (R u56 Z3272 56) 64),Z4141⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2395,Z3652,(R u121 (R u90 Z1268 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1447,(R u57 Z2493 57),Z3718⟩,⟨Z455,Z1753,(R u101 Z2745 101),(R Z3947 u76 76)⟩,⟨(R u71 Z748 71),Z2033,Z2999,(R Z4066 u96 96)⟩,⟨Z1050,(R u37 Z2278 37),Z3372,Z1050⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1520,Z2564,Z3786⟩,⟨Z555,Z1842,Z2796,Z3968⟩,⟨Z799,Z2117,Z3105,Z4090⟩,⟨Z1127,Z2340,Z3469,Z1127⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u27 Z1560 27),Z2619,Z3874⟩,⟨(R Z651 u69 69),(R u37 Z1880 37),(R Z2855 u120 120),(R Z3990 u84 84)⟩,⟨Z876,Z2193,(R (R Z3207 u122 122) u128 128),Z4120⟩,⟨Z1194,Z2369,Z3579,Z1194⟩⟩,⟨⟨(R u71 Z368 71),(R u37 (R u1 Z1678 1) 37),Z2657,Z3920⟩,⟨Z699,(R u101 Z1936 101),(R u57 Z2928 57),Z4015⟩,⟨(R u27 Z935 27),Z2232,(R u64 Z3280 64),Z4147⟩,⟨(R u121 Z1280 121),Z2414,Z3658,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1495,(R u121 Z2516 121),Z3746⟩,⟨(R u90 Z485 90),Z1758,Z2758,(R Z3952 u76 76)⟩,⟨Z758,(R Z2060 u120 120),(R u57 (R u27 Z3014 27) 57),(R Z4070 u96 96)⟩,⟨(R Z1072 u69 69),(R u101 Z2311 101),Z3386,(R Z1072 u69 69)⟩⟩,⟨⟨Z155,Z1534,Z2579,Z3823⟩,⟨(R Z570 u28 28),Z1847,(R Z2800 u120 120),Z3972⟩,⟨(R (R Z810 u76 76) u96 96),Z2141,(R u121 Z3137 121),Z4101⟩,⟨(R u71 Z1163 71),Z2347,Z3509,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z327 71),(R u27 Z1571 27),Z2626,Z3881⟩,⟨Z664,(R u101 Z1892 101),(R u64 (R u56 Z2873 56) 64),(R Z3997 u84 84)⟩,⟨(R u90 Z895 90),Z2207,Z3231,Z4131⟩,⟨(R u56 Z1200 56),Z2374,Z3613,(R u56 Z1200 56)⟩⟩,⟨⟨(R u65 Z415 65),(R u101 (R u65 Z1704 65) 101),(R u56 Z2666 56),Z3924⟩,⟨Z704,(R u101 Z1941 101),(R u121 Z2937 121),Z4052⟩,⟨Z971,Z2241,Z3319,Z4156⟩,⟨(R u90 Z1320 90),Z2430,Z3665,(R u90 Z1320 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u27 Z1358 27),Z2483,Z3707⟩,⟨(R u65 Z428 65),Z1727,(R (R Z2696 u84 84) u120 120),Z3937⟩,⟨(R u71 Z733 71),(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121),Z4057⟩,⟨(R Z994 u28 28),(R u124 Z2255 124),Z3328,(R Z994 u28 28)⟩⟩,⟨⟨(R u65 Z70 65),Z1502,(R u121 Z2532 121),Z3775⟩,⟨(R u27 Z499 27),Z1773,(R u56 Z2768 56),(R Z3959 u76 76)⟩,⟨Z771,(R u121 Z2093 121),(R u121 Z3036 121),(R Z4077 u96 96)⟩,⟨Z1108,(R u101 Z2322 101),Z3433,Z1108⟩⟩,⟨⟨Z247,(R u90 Z1545 90),(R Z2591 u122 122),Z3835⟩,⟨Z618,Z1866,Z2806,Z3979⟩,⟨(R u65 Z851 65),(R Z2164 u122 122),(R u121 Z3149 121),Z4107⟩,⟨(R u71 Z1174 71),Z2358,Z3528,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1601 u91 91) u96 96),Z2646,Z3902⟩,⟨Z679,Z1905,(R u57 Z2918 57),Z4005⟩,⟨(R u90 Z910 90),Z2221,(R Z3262 u128 128),Z4138⟩,⟨(R u57 (R u27 Z1250 27) 57),Z2380,Z3644,(R u57 (R u27 Z1250 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R u27 Z1365 27) u28 28),(R Z2487 u128 128),Z3713⟩,⟨Z444,Z1749,(R u101 Z2736 101),(R Z3941 u76 76)⟩,⟨(R u71 Z742 71),Z2011,(R u57 Z2951 57),Z4063⟩,⟨Z1025,(R u124 Z2263 124),Z3337,Z1025⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1514,Z2560,Z3782⟩,⟨(R (R Z543 u76 76) u91 91),Z1814,Z2784,(R Z3965 u96 96)⟩,⟨Z777,(R u121 Z2106 121),(R u124 (R u92 Z3088 92) 124),Z4086⟩,⟨Z1121,Z2335,Z3439,Z1121⟩⟩,⟨⟨(R u7 Z306 7),(R u27 Z1554 27),Z2615,Z3866⟩,⟨Z644,Z1870,(R u56 Z2813 56),(R Z3986 u84 84)⟩,⟨Z864,(R Z2169 u122 122),Z3204,Z4114⟩,⟨Z1187,Z2366,Z3575,Z1187⟩⟩,⟨⟨(R u71 Z365 71),(R u37 (R u1 Z1666 1) 37),Z2651,(R Z3910 u96 96)⟩,⟨Z689,(R u101 Z1932 101),(R u57 Z2923 57),Z4009⟩,⟨Z921,Z2225,(R u64 (R u56 Z3273 56) 64),Z4142⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2406,Z3653,(R u121 (R u90 Z1270 90) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1470,(R u57 Z2497 57),Z3721⟩,⟨(R u90 Z472 90),Z1754,Z2748,(R Z3948 u76 76)⟩,⟨(R u71 Z749 71),Z2048,(R u57 Z3010 57),(R Z4067 u96 96)⟩,⟨Z1054,(R u101 Z2304 101),Z3382,Z1054⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u90 Z1531 90),Z2565,Z3789⟩,⟨Z557,Z1843,Z2797,Z3969⟩,⟨(R (R Z805 u76 76) u96 96),Z2138,(R u57 Z3112 57),Z4094⟩,⟨Z1128,Z2341,Z3477,Z1128⟩⟩,⟨⟨(R u71 Z319 71),(R u27 Z1564 27),Z2620,Z3875⟩,⟨Z652,(R u37 (R Z1888 u5 5) 37),(R Z2856 u120 120),(R Z3991 u84 84)⟩,⟨Z877,Z2194,(R Z3209 u122 122),Z4128⟩,⟨(R u56 Z1195 56),Z2370,Z3589,(R u56 Z1195 56)⟩⟩,⟨⟨(R u71 Z369 71),(R u101 (R u65 Z1692 65) 101),(R u56 Z2659 56),Z3921⟩,⟨Z701,(R u101 Z1937 101),(R u57 Z2929 57),Z4016⟩,⟨Z956,Z2234,(R u64 (R u56 Z3284 56) 64),Z4148⟩,⟨(R u92 (R u90 Z1315 90) 92),Z2415,Z3660,(R u92 (R u90 Z1315 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1496,(R u121 Z2519 121),Z3750⟩,⟨(R u90 Z486 90),Z1760,Z2760,(R Z3953 u76 76)⟩,⟨Z759,Z2064,(R u57 (R u27 Z3015 27) 57),(R Z4071 u96 96)⟩,⟨Z1076,(R u101 Z2313 101),Z3390,Z1076⟩⟩,⟨⟨Z158,Z1535,Z2583,Z3826⟩,⟨(R Z571 u28 28),Z1850,(R Z2801 u120 120),Z3973⟩,⟨Z811,Z2143,(R u121 Z3138 121),Z4102⟩,⟨(R u71 Z1165 71),Z2348,Z3510,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z328 71),Z1577,Z2632,(R Z3896 u76 76)⟩,⟨Z665,(R u101 Z1898 101),(R u56 Z2882 56),(R Z3998 u84 84)⟩,⟨Z897,Z2217,(R Z3258 u128 128),Z4132⟩,⟨(R u56 Z1201 56),Z2375,Z3614,(R u56 Z1201 56)⟩⟩,⟨⟨(R u65 Z418 65),Z1712,(R u124 Z2675 124),Z3926⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1962 7) 37),(R u121 Z2938 121),Z4053⟩,⟨Z973,Z2250,Z3321,Z4157⟩,⟨(R u92 (R u90 Z1325 90) 92),Z2434,Z3666,(R u92 (R u90 Z1325 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u27 Z1362 27) u28 28),(R Z2484 u128 128),Z3708⟩,⟨Z436,Z1728,(R u101 Z2729 101),Z3938⟩,⟨(R u71 Z736 71),(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121),Z4058⟩,⟨(R Z995 u28 28),(R u124 Z2257 124),Z3331,(R Z995 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),Z1503,Z2537,Z3776⟩,⟨Z500,Z1787,Z2770,(R Z3960 u84 84)⟩,⟨Z774,(R u121 Z2096 121),(R u121 Z3037 121),(R Z4078 u96 96)⟩,⟨Z1109,Z2325,Z3434,Z1109⟩⟩,⟨⟨(R Z269 u5 5),Z1546,(R Z2592 u122 122),Z3841⟩,⟨Z628,Z1867,(R u56 Z2807 56),(R Z3980 u84 84)⟩,⟨(R u65 Z853 65),(R Z2166 u122 122),(R u121 Z3150 121),Z4108⟩,⟨(R u71 Z1175 71),Z2359,Z3534,(R u71 Z1175 71)⟩⟩,⟨⟨Z334,(R (R Z1602 u91 91) u96 96),Z2647,Z3907⟩,⟨Z683,(R u37 Z1906 37),(R u57 Z2920 57),Z4006⟩,⟨(R Z913 u84 84),Z2222,Z3263,Z4139⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2382,Z3645,(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R u27 Z1366 27) u28 28),Z2488,Z3715⟩,⟨Z451,Z1750,(R u101 Z2738 101),(R Z3944 u76 76)⟩,⟨(R u71 Z745 71),(R u56 Z2028 56),(R u57 Z2952 57),Z4064⟩,⟨Z1028,(R u124 Z2266 124),Z3339,Z1028⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1515,Z2562,Z3783⟩,⟨(R (R Z544 u76 76) u91 91),Z1817,Z2786,Z3966⟩,⟨Z782,(R u121 Z2109 121),(R u124 (R u92 Z3098 92) 124),Z4087⟩,⟨Z1123,Z2336,Z3451,Z1123⟩⟩,⟨⟨(R u7 Z315 7),(R u27 Z1558 27),Z2616,Z3868⟩,⟨(R Z647 u69 69),(R u37 Z1873 37),Z2843,(R Z3988 u84 84)⟩,⟨Z865,Z2170,(R (R Z3205 u122 122) u128 128),Z4115⟩,⟨(R u56 Z1189 56),Z2367,Z3577,(R u56 Z1189 56)⟩⟩,⟨⟨(R u71 Z366 71),(R u37 (R u1 Z1672 1) 37),(R u56 Z2653 56),Z3914⟩,⟨Z691,(R u101 Z1933 101),(R u57 Z2926 57),Z4010⟩,⟨(R u27 Z922 27),Z2227,(R u64 (R u56 Z3278 56) 64),Z4145⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2409,Z3654,(R u121 (R u90 Z1271 90) 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1472,(R u57 Z2499 57),Z3722⟩,⟨(R u90 Z476 90),Z1755,Z2753,(R Z3949 u76 76)⟩,⟨(R u71 Z751 71),Z2055,(R u57 (R u27 Z3012 27) 57),(R Z4068 u96 96)⟩,⟨Z1056,(R u101 Z2307 101),Z3384,Z1056⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u90 Z1532 90),Z2567,Z3791⟩,⟨(R Z567 u28 28),Z1844,Z2798,Z3970⟩,⟨(R (R Z807 u76 76) u96 96),Z2139,(R u121 Z3132 121),Z4099⟩,⟨(R u7 Z1149 7),Z2342,Z3488,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1565 27),Z2621,Z3876⟩,⟨Z653,(R u101 Z1890 101),(R u64 (R u56 Z2861 56) 64),(R Z3992 u84 84)⟩,⟨Z880,Z2196,(R (R Z3210 u122 122) u128 128),Z4129⟩,⟨(R u56 Z1197 56),Z2371,Z3608,(R u56 Z1197 56)⟩⟩,⟨⟨Z386,(R u101 (R u65 Z1698 65) 101),(R u56 Z2660 56),Z3922⟩,⟨Z702,(R u101 Z1938 101),(R u121 Z2935 121),(R Z4050 u96 96)⟩,⟨(R (R Z964 u84 84) u91 91),Z2236,Z3317,Z4151⟩,⟨(R u92 (R u90 Z1316 90) 92),Z2418,Z3661,(R u92 (R u90 Z1316 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1497,(R u121 Z2523 121),Z3752⟩,⟨Z493,Z1761,(R u56 Z2764 56),(R Z3954 u76 76)⟩,⟨Z764,(R u57 Z2067 57),(R u124 (R u121 Z3026 121) 124),(R Z4072 u96 96)⟩,⟨Z1098,(R u101 Z2316 101),Z3401,Z1098⟩⟩,⟨⟨Z161,Z1536,Z2586,Z3828⟩,⟨(R Z572 u28 28),Z1852,(R Z2802 u120 120),Z3974⟩,⟨(R u1 Z814 1),Z2145,(R u121 Z3142 121),Z4103⟩,⟨(R u71 Z1169 71),Z2349,Z3512,(R u71 Z1169 71)⟩⟩,⟨⟨(R u71 Z330 71),Z1594,Z2641,Z3897⟩,⟨Z670,(R u101 Z1899 101),(R u57 Z2914 57),Z4001⟩,⟨(R u90 Z899 90),Z2218,(R Z3259 u128 128),Z4133⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),Z2376,Z3615,(R (R (R Z1233 u84 84) u96 96) u120 120)⟩⟩,⟨⟨(R u65 Z422 65),Z1723,Z2676,Z3930⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121),Z4054⟩,⟨(R Z991 u28 28),Z2251,Z3322,Z4160⟩,⟨(R u92 (R u90 Z1326 90) 92),Z2435,Z3670,(R u92 (R u90 Z1326 90) 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u27 Z1363 27) u28 28),(R Z2485 u128 128),Z3710⟩,⟨Z440,Z1729,(R u101 Z2732 101),(R Z3939 u76 76)⟩,⟨(R u71 Z739 71),(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121),Z4059⟩,⟨(R Z996 u28 28),Z2260,Z3333,(R Z996 u28 28)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1504,Z2541,Z3778⟩,⟨(R u27 Z503 27),Z1799,Z2771,Z3961⟩,⟨Z775,(R u121 Z2100 121),(R u121 Z3039 121),Z4080⟩,⟨Z1112,Z2329,Z3436,Z1112⟩⟩,⟨⟨Z287,(R Z1550 u96 96),(R Z2593 u122 122),Z3854⟩,⟨Z631,Z1868,(R u56 Z2810 56),(R Z3983 u84 84)⟩,⟨(R u65 Z856 65),(R Z2167 u122 122),Z3158,Z4112⟩,⟨Z1182,Z2361,Z3572,Z1182⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z1604 u91 91) u96 96),(R u56 Z2648 56),Z3908⟩,⟨Z685,(R u37 Z1910 37),(R u57 Z2921 57),Z4007⟩,⟨Z917,Z2223,(R u64 (R u56 Z3266 56) 64),Z4140⟩,⟨(R u57 Z1253 57),Z2388,Z3651,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u27 Z1367 27),(R u57 Z2490 57),Z3716⟩,⟨Z453,Z1752,(R u101 Z2742 101),(R (R Z3945 u76 76) u96 96)⟩,⟨(R u71 Z746 71),(R u56 Z2030 56),(R u57 Z2954 57),(R Z4065 u96 96)⟩,⟨Z1032,(R Z2271 u76 76),Z3341,Z1032⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1516,Z2563,Z3784⟩,⟨Z548,Z1818,Z2788,Z3967⟩,⟨Z788,Z2112,(R (R u124 (R Z3099 u122 122) 124) u128 128),Z4088⟩,⟨Z1124,Z2339,Z3458,Z1124⟩⟩,⟨⟨(R u7 Z316 7),(R u27 Z1559 27),Z2618,Z3873⟩,⟨(R Z649 u69 69),(R u37 Z1879 37),Z2850,(R Z3989 u84 84)⟩,⟨Z868,Z2191,(R (R Z3206 u122 122) u128 128),Z4116⟩,⟨Z1193,Z2368,Z3578,Z1193⟩⟩,⟨⟨(R u71 Z367 71),(R u37 (R u1 Z1677 1) 37),(R u56 Z2654 56),Z3916⟩,⟨Z696,(R u101 Z1934 101),(R u57 Z2927 57),Z4012⟩,⟨(R u27 Z926 27),Z2230,(R u64 (R u56 Z3279 56) 64),Z4146⟩,⟨(R u121 Z1279 121),Z2411,Z3656,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨Z35,Z1494,(R u57 Z2503 57),Z3724⟩,⟨(R u90 Z483 90),Z1757,(R u56 Z2754 56),(R Z3951 u76 76)⟩,⟨Z754,(R Z2058 u120 120),(R u57 Z3013 57),(R Z4069 u96 96)⟩,⟨Z1058,(R u101 Z2310 101),Z3385,Z1058⟩⟩,⟨⟨Z141,(R u90 Z1533 90),Z2568,Z3792⟩,⟨(R Z569 u28 28),Z1846,Z2799,Z3971⟩,⟨(R (R Z809 u76 76) u96 96),Z2140,(R u121 Z3136 121),Z4100⟩,⟨(R u71 Z1161 71),Z2346,Z3508,(R u71 Z1161 71)⟩⟩,⟨⟨(R u71 Z321 71),(R u27 Z1566 27),Z2623,Z3879⟩,⟨Z663,(R u101 Z1891 101),(R u64 (R u56 Z2867 56) 64),(R Z3994 u84 84)⟩,⟨(R Z889 u26 26),Z2198,Z3211,Z4130⟩,⟨Z1199,Z2372,Z3610,Z1199⟩⟩,⟨⟨Z410,(R u101 (R u65 Z1703 65) 101),Z2663,Z3923⟩,⟨Z703,(R u101 Z1939 101),(R u121 Z2936 121),Z4051⟩,⟨(R (R Z968 u84 84) u91 91),Z2238,Z3318,Z4152⟩,⟨(R u92 (R u90 Z1317 90) 92),Z2420,Z3663,(R u92 (R u90 Z1317 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1498,(R u121 Z2525 121),Z3760⟩,⟨(R u27 Z496 27),Z1763,(R u56 Z2765 56),(R Z3955 u76 76)⟩,⟨Z769,(R u57 Z2070 57),(R u124 (R u121 Z3027 121) 124),(R Z4073 u96 96)⟩,⟨Z1102,(R u101 Z2317 101),Z3403,Z1102⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R u90 Z1543 90),(R Z2588 u122 122),Z3830⟩,⟨Z599,Z1861,(R Z2803 u120 120),Z3975⟩,⟨Z833,Z2148,(R u121 Z3143 121),Z4105⟩,⟨(R u71 Z1171 71),Z2353,Z3514,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 Z331 71),Z1595,Z2642,Z3898⟩,⟨Z676,(R u101 Z1901 101),(R u57 Z2916 57),(R Z4002 u96 96)⟩,⟨(R u90 Z907 90),Z2219,(R Z3260 u128 128),Z4134⟩,⟨Z1235,Z2377,Z3616,Z1235⟩⟩,⟨⟨(R u65 Z424 65),Z1724,(R u124 Z2681 124),Z3935⟩,⟨(R u7 Z722 7),(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121),Z4055⟩,⟨(R Z992 u28 28),(R u124 Z2252 124),Z3324,Z4161⟩,⟨(R u92 (R u90 Z1328 90) 92),Z2457,Z3689,(R u92 (R u90 Z1328 90) 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
