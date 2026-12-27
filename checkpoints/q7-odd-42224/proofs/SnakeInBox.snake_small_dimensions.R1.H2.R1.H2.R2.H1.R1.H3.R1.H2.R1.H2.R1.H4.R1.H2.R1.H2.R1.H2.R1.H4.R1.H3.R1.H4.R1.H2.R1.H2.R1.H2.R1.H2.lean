import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s1723844 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 130303739076749) (lf 68725718556749) (lf 3539297)) (node (lf 1433759) (lf 1384601) (lf 57731139051561) (lf 1015815)) (node (lf 10268893321) (lf 811075) (lf 8389501021) (lf 13422362676)) (node (lf 6644097059) (lf 909391) (lf 3408169) (lf 1695828))) (node (node (lf 78582687194285503361908741) (lf 16040452267) (lf 122610245099679) (lf 3309933)) (node (lf 7674638256168252833928) (lf 4362510381) (lf 130307833036972) (lf 123155503644696)) (node (lf 121506572181645) (lf 127008023060679) (lf 70927023841377) (lf 12214501430)) (node (lf 95119098552483) (lf 15101206729) (lf 3506487) (lf 139652339056726))) (node (node (lf 1368199) (lf 11879686313) (lf 123709958095008) (lf 3441021)) (node (lf 46732801155093) (lf 69823216705591) (lf 15973843120) (lf 10469998620)) (node (lf 12819112095) (lf 114362699792520) (lf 3514795) (lf 12885450816)) (node (lf 8486322024707295297670) (lf 103367511432038939215151174) (lf 3408201) (lf 8486322024707295297670))) (node (node (lf 110511187435657) (lf 1499191) (lf 13134568226422339960868) (lf 12214919222)) (node (lf 84023517546408279781031942) (lf 140200551866527) (lf 8523800679) (lf 139649252048936)) (node (lf 87046201075363972919820304) (lf 6241755205) (lf 3277079) (lf 15033983072)) (node (lf 102816082665643) (lf 53332287332377) (lf 3490133) (lf 102816082665643)))) (node (node (node (lf 1597573) (lf 1062946280693858444) (lf 123709890863261) (lf 3457381)) (node (lf 3288473609) (lf 12752216234) (lf 109412288176133265261609002) (lf 92369177608216)) (node (lf 10404224882845128286226) (lf 55531042054213) (lf 69826438225983) (lf 14362001460)) (node (lf 29139809902627) (lf 1958095) (lf 3309873) (lf 1695868))) (node (node (lf 10000375941) (lf 1450033) (lf 9371954918371161129118) (lf 3482023)) (node (lf 10134659219) (lf 8389140509) (lf 69826438324271) (lf 139648178307096)) (node (lf 990879889489084556) (lf 1646665) (lf 3162371) (lf 126456051843126)) (node (lf 30239321546787) (lf 8265082710607389065360) (lf 3350935) (lf 15435874404))) (node (node (lf 40133852209157) (lf 12953460905) (lf 6913040483) (lf 3383707)) (node (lf 86321931657363) (lf 96114251527134608856825886) (lf 15839396016) (lf 102265856147496)) (node (lf 14966579355) (lf 1679555) (lf 3227913) (lf 13893107776)) (node (lf 26940786663433) (lf 14899929286) (lf 3244363) (lf 26940786663433))) (node (node (lf 95117487743109) (lf 11437512784544503578646) (lf 108203214782563847118798886) (lf 1105987)) (node (lf 118209782210711) (lf 9371810785588483047582) (lf 7986798647) (lf 109962706092076)) (node (lf 123705863954585) (lf 14027432133) (lf 3424537) (lf 1597564)) (node (lf 129205167038635) (lf 6376104027) (lf 3424599) (lf 129205167038635)))) (node (node (node (lf 1597587) (lf 4228243499) (lf 69825498701911) (lf 3408231)) (node (lf 5436219409) (lf 104466155389082) (lf 130857723322538) (lf 102264782405656)) (node (lf 981871590655615122) (lf 97926681079912863791333380) (lf 115457138711704186097745982) (lf 1015860)) (node (lf 55528357437477) (lf 53331750363153) (lf 3424565) (lf 819284))) (node (node (lf 13221798021) (lf 11215841098488869093392) (lf 53332690051105) (lf 3539315)) (node (lf 1220629) (lf 1564735) (lf 17114718443) (lf 102265050841116)) (node (lf 4228128799) (lf 57729796874249) (lf 3252619) (lf 13087752250)) (node (lf 88859811084653856798556166) (lf 46734814781461) (lf 3506497) (lf 139653412798566))) (node (node (lf 40134926082057) (lf 3557187619) (lf 55531981545509) (lf 3539327)) (node (lf 85772108734596) (lf 140200686117051) (lf 974899) (lf 11274936360)) (node (lf 1318945) (lf 1925327) (lf 3244303) (lf 12885721152)) (node (lf 10920940892388331929608) (lf 122060220711062) (lf 3178833) (lf 10920940892388331929608))) (node (node (lf 112711552966797) (lf 12819292311) (lf 131407143297191) (lf 688135)) (node (lf 18143619768341) (lf 8657575999) (lf 8389615707) (lf 11543543852)) (node (lf 123705863938201) (lf 15906480325) (lf 3195163) (lf 13422461000)) (node (lf 1417261) (lf 14967070875) (lf 3359067) (lf 1417261)))) (node (node (node (lf 1409359877) (lf 11879702695) (lf 140202833862871) (lf 3539303)) (node (lf 14026940553) (lf 3959857181) (lf 68726792429613) (lf 109961363914776)) (node (lf 121506840682651) (lf 56630687899719) (lf 17114710238) (lf 13087719478)) (node (lf 55528894341157) (lf 114912724066449) (lf 3359031) (lf 123159664394326))) (node (node (lf 319495) (lf 11879702701) (lf 106390194929471084095537184) (lf 3219847)) (node (lf 29139004497941) (lf 35738356211743) (lf 140203773485287) (lf 117658213859356)) (node (lf 6375596055) (lf 99135754527527676485861384) (lf 3326211) (lf 123157785346106)) (node (lf 127005875364007) (lf 12544182333624451366932) (lf 3211591) (lf 127005875364007))) (node (node (lf 84122371432581) (lf 3691405331) (lf 13134568226422340206660) (lf 11275395112)) (node (lf 47832447000599) (lf 105015911309487) (lf 811091) (lf 123156577386536)) (node (lf 53328528744465) (lf 1679437) (lf 3277077) (lf 13423370312)) (node (lf 11342766217) (lf 53332287348809) (lf 3375445) (lf 11342766217))) (node (node (lf 1302673) (lf 1499305) (lf 15503769766) (lf 15033491552)) (node (lf 10330573015638421454856) (lf 106115624206496) (lf 8523833403) (lf 12482723892)) (node (lf 123705863905425) (lf 8707854109071898083468) (lf 3309861) (lf 126457259802696)) (node (lf 95119232770189) (lf 68725718605909) (lf 3408225) (lf 95119232770189))))) (node (node (node (node (lf 1106053) (lf 792728653582860428) (lf 68725718556701) (lf 3375461)) (node (lf 927837191354318982) (lf 105565331456152) (lf 1621353597059760200) (lf 1106044)) (node (lf 10805780629) (lf 1614019) (lf 14020102025499227553884) (lf 647220)) (node (lf 11476983971) (lf 1712335) (lf 3424553) (lf 14362001487))) (node (node (lf 10000343173) (lf 12819226791) (lf 140202699612319) (lf 3211631)) (node (lf 1204243) (lf 4362510365) (lf 1957999) (lf 10201366552)) (node (lf 720662262378037388) (lf 7896134315035445444742) (lf 70927023841345) (lf 117659958689846)) (node (lf 95119098552453) (lf 123709085524113) (lf 3522871) (lf 15033204832))) (node (node (lf 1630343) (lf 106114751766673) (lf 1013431976714698912) (lf 3506557)) (node (lf 46732801187861) (lf 69823216672815) (lf 130857723101360) (lf 94569274638376)) (node (lf 14966595743) (lf 114362699776136) (lf 3522821) (lf 13087801408)) (node (lf 1384489) (lf 103367511432038939215151126) (lf 3457353) (lf 1384489))) (node (node (lf 110512261177481) (lf 34638307581975) (lf 1892455) (lf 12483354682)) (node (lf 118207768879251) (lf 140200551833775) (lf 8523800663) (lf 11543150636)) (node (lf 88521357631641) (lf 7315497029) (lf 3326231) (lf 1597540)) (node (lf 129204361732267) (lf 48933972287513) (lf 3539285) (lf 129204361732267)))) (node (node (node (lf 1204359) (lf 3288719399) (lf 123160135155916) (lf 3506533)) (node (lf 5435957257) (lf 12752216218) (lf 16040960235) (lf 94568200896536)) (node (lf 102815008792731) (lf 46734143692805) (lf 115457138711704186634747998) (lf 15033172020)) (node (lf 55528088969251) (lf 1712209) (lf 3277107) (lf 17047347326))) (node (node (lf 13221601413) (lf 35737416622121) (lf 9371950412022486253726) (lf 3359091)) (node (lf 10403094675) (lf 8389042221) (lf 69826438291503) (lf 92369446043676)) (node (lf 990878240020267148) (lf 44535120453701) (lf 3187075) (lf 12214829110)) (node (lf 30239724216359) (lf 5839167571) (lf 3375425) (lf 1015908))) (node (node (lf 22541666230281) (lf 11879653521) (lf 7181475939) (lf 3408255)) (node (lf 86321931657349) (lf 106115691405495) (lf 1007735) (lf 105564391079976)) (node (lf 12819095703) (lf 1794253) (lf 3326217) (lf 12885590080)) (node (lf 10920688686960707141640) (lf 122060220711062) (lf 3260747) (lf 10920688686960707141640))) (node (node (lf 95118293082253) (lf 11437512780695877238806) (lf 108203214755541699262988326) (lf 13422362631)) (node (lf 6715326495144419672198) (lf 1581121) (lf 7986667575) (lf 11543412780)) (node (lf 123708011454623) (lf 14832771277) (lf 3473689) (lf 17046683715)) (node (lf 129205167055019) (lf 104576584825608357357961242) (lf 3473751) (lf 129205167055019)))) (node (node (node (lf 1597603) (lf 4228243495) (lf 69825498701855) (lf 3424615)) (node (lf 14026940557) (lf 4362559541) (lf 1941613) (lf 105563317338136)) (node (lf 1286173) (lf 109964384813188) (lf 115457138711701987074490430) (lf 17046683700)) (node (lf 29139809902597) (lf 12396576851988690042896) (lf 3473717) (lf 15435874388))) (node (node (lf 1105927) (lf 11215908654132681342992) (lf 53332689952801) (lf 3252619)) (node (lf 29138736029715) (lf 35738356244535) (lf 17114718439) (lf 105563585773596)) (node (lf 2080595991) (lf 99135754527527676485877828) (lf 3260675) (lf 109963645616186)) (node (lf 88859811120685952352403462) (lf 48933972254741) (lf 3522881) (lf 17046683772))) (node (node (lf 79790579942186610048679940) (lf 3557187603) (lf 59930430971973) (lf 10200743943)) (node (lf 1237015) (lf 140200686117047) (lf 1007715) (lf 13892911144)) (node (lf 53328528793625) (lf 1794243) (lf 3260687) (lf 126456722931776)) (node (lf 10920940892388331913224) (lf 53332287348821) (lf 3211601) (lf 10920940892388331913224))) (node (node (lf 385041) (lf 12282290327) (lf 15973802182) (lf 1106004)) (node (lf 13745439023113) (lf 4362477601) (lf 8389615675) (lf 126455380754476)) (node (lf 106113677893777) (lf 13758931085) (lf 3522847) (lf 117661166649416)) (node (lf 97318390292645) (lf 122060556427418) (lf 3277149) (lf 97318390292645)))) (node (node (node (lf 2483101701) (lf 12819243183) (lf 123710025162911) (lf 3211625)) (node (lf 11879587985) (lf 8389091381) (lf 13429720636300764741676) (lf 10201194520)) (node (lf 86322065875085) (lf 98530627489893313900199942) (lf 17114710206) (lf 109963377180726)) (node (lf 55528894275589) (lf 15101206733) (lf 3408183) (lf 14362116182))) (node (node (lf 581639) (lf 11879702697) (lf 106390194929471083827036192) (lf 3375485)) (node (lf 46731190542357) (lf 69823350956087) (lf 140203773452463) (lf 123155772080156)) (node (lf 86441664369572614550798358) (lf 114912455614601) (lf 3350935) (lf 12483067962)) (node (lf 6715398561535624495238) (lf 12544200348022960848916) (lf 3227975) (lf 6715398561535624495238))) (node (node (lf 92918464454789) (lf 92484965266054652776169490) (lf 13134568226422340206628) (lf 11543085063)) (node (lf 47832446984211) (lf 105015911309471) (lf 811059) (lf 11275108392)) (node (lf 53330676293657) (lf 5436448837) (lf 3326229) (lf 688195)) (node (lf 11342749833) (lf 53332287348761) (lf 3391829) (lf 11342749833))) (node (node (lf 1433745) (lf 1499289) (lf 57731273498697) (lf 819207)) (node (lf 10330573015638421438472) (lf 565315) (lf 8389615725) (lf 12885426228)) (node (lf 123708011454609) (lf 663631) (lf 3211559) (lf 13422788680)) (node (lf 130303739125925) (lf 53332555767885) (lf 3440993) (lf 130303739125925))))) (node (node (node (node (lf 1204357) (lf 1062946280693907620) (lf 105181121531399715726917660) (lf 3391845)) (node (lf 1187857) (lf 1531963) (lf 7449976939) (lf 17046757502)) (node (lf 10268876937) (lf 1630403) (lf 2089087) (lf 1695796)) (node (lf 93469629776035) (lf 1695943) (lf 3457321) (lf 819279))) (node (node (lf 11074084997) (lf 16040452263) (lf 140202699579551) (lf 3285391)) (node (lf 3422724115) (lf 8389140533) (lf 69826438324327) (lf 126454038577176)) (node (lf 8117288054694580748428) (lf 8486430125394151096454) (lf 70927023611969) (lf 123157516910646)) (node (lf 92370051022980) (lf 14027399313) (lf 3244349) (lf 126458870415456))) (node (node (lf 1122313) (lf 12953460909) (lf 123709957996704) (lf 3539325)) (node (lf 46732801122309) (lf 69823216672799) (lf 130857723101360) (lf 11274715176)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 3547567) (lf 109964048269376)) (node (lf 22542605918217) (lf 103367511405016791359471638) (lf 3162443) (lf 22542605918217))) (node (node (lf 6198790635083801870468) (lf 11437260579116744491030) (lf 61029808365639) (lf 12885426183)) (node (lf 118208171548823) (lf 140200551833759) (lf 8523800631) (lf 100067101294636)) (node (lf 106113677910173) (lf 7315628109) (lf 3375385) (lf 15436636262)) (node (lf 102815948431523) (lf 53332287234073) (lf 3359063) (lf 102815948431523)))) (node (node (node (lf 1335431) (lf 4228259887) (lf 1826911) (lf 3539301)) (node (lf 3288604689) (lf 104466155389082) (lf 15906726059) (lf 10200973336)) (node (lf 102814874558611) (lf 55531042086981) (lf 115457138711704186634747966) (lf 819252)) (node (lf 55528894275619) (lf 53331750395977) (lf 3375413) (lf 14362001492))) (node (node (lf 11074183301) (lf 35737416605737) (lf 1843297) (lf 3391859)) (node (lf 10403111059) (lf 8389042205) (lf 13503516619794991923246) (lf 10469408796)) (node (lf 990879889489035404) (lf 40136939708425) (lf 3195139) (lf 139650191573046)) (node (lf 56628540153895) (lf 6107603027) (lf 3408193) (lf 17046683748))) (node (node (lf 40133852274697) (lf 12953460881) (lf 6778806307) (lf 3441023)) (node (lf 85772108734610) (lf 106115691405487) (lf 974947) (lf 13087604776)) (node (lf 14966579351) (lf 1925325) (lf 3162383) (lf 117660629778496)) (node (lf 10920940892388331929636) (lf 14899929238) (lf 3293515) (lf 10920940892388331929636))) (node (node (lf 112710479126669) (lf 11437512784544503480342) (lf 108203214782563847118569510) (lf 13422878792)) (node (lf 7895918115861830975622) (lf 4362592305) (lf 8523849851) (lf 117659287601196)) (node (lf 88521223381137) (lf 15906513101) (lf 3490073) (lf 17047249022)) (node (lf 1053937981860438178) (lf 14967087323) (lf 3490135) (lf 1053937981860438178)))) (node (node (node (lf 873787397950718084) (lf 7449468967) (lf 123710025195735) (lf 3457383)) (node (lf 10805715081) (lf 8389140539) (lf 68726792478821) (lf 10201096216)) (node (lf 88521223397525) (lf 112163408068740) (lf 115457101795695841518534718) (lf 102266795671606)) (node (lf 55528894308389) (lf 12396644407632502292496) (lf 3506485) (lf 1015892))) (node (node (lf 73735) (lf 97318524526761) (lf 53332555735073) (lf 3449251)) (node (lf 46730922074131) (lf 69823350956091) (lf 16040911023) (lf 109961632350236)) (node (lf 6375596059) (lf 99135754527523827993837576) (lf 3285391) (lf 12482936890)) (node (lf 127005338443943) (lf 12544200349672429731908) (lf 3547567) (lf 127005338443943))) (node (node (lf 79791760533807327459983364) (lf 3959873587) (lf 59930430971941) (lf 10201653272)) (node (lf 30238247673875) (lf 140200686117039) (lf 1007699) (lf 11274977320)) (node (lf 53330676293663) (lf 1925339) (lf 3293455) (lf 12885917760)) (node (lf 11342766245) (lf 48934106603593) (lf 3244369) (lf 11342766245))) (node (node (lf 9961593105864873607174) (lf 104465886920854) (lf 15973802150) (lf 14362001415)) (node (lf 10330573015638421454868) (lf 11806492703664705503264) (lf 8523833451) (lf 11543740460)) (node (lf 123705863938193) (lf 15906611405) (lf 3178785) (lf 123158724870216)) (node (lf 97318390292621) (lf 1810525) (lf 3318163) (lf 97318390292621)))) (node (node (node (lf 4630585349) (lf 11745452199) (lf 140202833862815) (lf 3228009)) (node (lf 14027071633) (lf 8389091373) (lf 15906726061) (lf 10201235480)) (node (lf 121506840682645) (lf 98531217785703672605851654) (lf 17114579134) (lf 12214460470)) (node (lf 88253503491431971867082756) (lf 123709085556881) (lf 3424567) (lf 126458199326806))) (node (node (lf 1122439) (lf 12953460911) (lf 106390194929469984315408416) (lf 3391869)) (node (lf 29138736029701) (lf 69823350956079) (lf 9372022478413690945710) (lf 10469802012)) (node (lf 10805829787) (lf 114362699792580) (lf 3449251) (lf 126456320278586)) (node (lf 8486285992611741450374) (lf 12544200349672429617172) (lf 3342663) (lf 8486285992611741450374))) (node (node (lf 110510650499205) (lf 3557187621) (lf 13134550210374361710628) (lf 425991)) (node (lf 47832447049751) (lf 140200551866551) (lf 679987) (lf 126455112319016)) (node (lf 53330676293649) (lf 6241787981) (lf 3211543) (lf 1597524)) (node (lf 11879653513) (lf 48934106505241) (lf 3424597) (lf 11879653513))) (node (node (lf 1302663) (lf 1581225) (lf 57731273498665) (lf 1106020)) (node (lf 10268893333) (lf 581699) (lf 70926889492573) (lf 548916)) (node (lf 7084274890716363292816) (lf 647239) (lf 3309863) (lf 139651399532616)) (node (lf 130303739125901) (lf 68725987057749) (lf 3490145) (lf 130303739125901))))) (node (node (node (node (lf 1335429) (lf 1062946280693907596) (lf 123709890977949) (lf 3424613)) (node (lf 2214731785) (lf 105015911211163) (lf 7315742819) (lf 85772107743256)) (node (lf 10805780617) (lf 1613893) (lf 69827243663455) (lf 688180)) (node (lf 1351717) (lf 1827023) (lf 3522857) (lf 1015887))) (node (node (lf 13221568645) (lf 16040583343) (lf 8265145767599913156766) (lf 3309935)) (node (lf 3422740499) (lf 8389140525) (lf 61030076833839) (lf 10201563160)) (node (lf 990879889489084564) (lf 8486466157489704943750) (lf 70926889394241) (lf 12214632502)) (node (lf 1368103) (lf 15101206673) (lf 3277119) (lf 15033401440))) (node (node (lf 22541666164741) (lf 11879686289) (lf 123709823778976) (lf 3359103)) (node (lf 83417800140907063963435012) (lf 96111964126363120197550110) (lf 15973613744) (lf 100066832859176)) (node (lf 12819095707) (lf 1695949) (lf 3178761) (lf 12885549120)) (node (lf 57727112241189) (lf 122609976533143) (lf 3195211) (lf 57727112241189))) (node (node (lf 7379454317793297612932) (lf 11437512784544503578662) (lf 108203214782563847118798918) (lf 12886007872)) (node (lf 118209782145171) (lf 7084410014100092207262) (lf 7986798679) (lf 105564659515436)) (node (lf 123705863954589) (lf 7315496973) (lf 3408153) (lf 1015875)) (node (lf 129204227498147) (lf 1794139) (lf 3408215) (lf 129204227498147)))) (node (node (node (lf 1335443) (lf 7449485359) (lf 69825498701915) (lf 3359079)) (node (lf 5436088337) (lf 12550750362) (lf 16040943787) (lf 100065759117336)) (node (lf 120409073885339) (lf 55531042021381) (lf 115457138711704186634616894) (lf 15435874356)) (node (lf 29140078370853) (lf 53331750395921) (lf 3391797) (lf 15033172052))) (node (node (lf 13221666949) (lf 35737416572945) (lf 53332690051153) (lf 3506547)) (node (lf 84672462880915) (lf 11658630516849915559964) (lf 16040943847) (lf 100066027552796)) (node (lf 2214846487) (lf 44535120437257) (lf 3227907) (lf 105565599039546)) (node (lf 56628540137507) (lf 5704933395) (lf 3440961) (lf 15436054630))) (node (node (lf 40134926016521) (lf 3691421747) (lf 59930162520101) (lf 3506559)) (node (lf 83572884127876) (lf 106115691405471) (lf 974931) (lf 109962437656616)) (node (lf 14966841503) (lf 1794255) (lf 3211535) (lf 123158187999296)) (node (lf 10920940888539839889416) (lf 14430027926) (lf 3342667) (lf 10920940888539839889416))) (node (node (lf 95118293049477) (lf 12819292327) (lf 108203214782563297027211302) (lf 1105999)) (node (lf 1253401) (lf 4362592289) (lf 8389615723) (lf 123156845821996)) (node (lf 106113677893785) (lf 14832738501) (lf 3522841) (lf 13422420040)) (node (lf 1053944579064422562) (lf 14832853147) (lf 3539287) (lf 1053944579064422562)))) (node (node (node (lf 1089541) (lf 7449600047) (lf 140202833862875) (lf 3506535)) (node (lf 11879456905) (lf 3959857197) (lf 68726792429645) (lf 13087473688)) (node (lf 88521223397517) (lf 1630279) (lf 140203773386943) (lf 105565330604086)) (node (lf 55528088969221) (lf 14027432137) (lf 3522869) (lf 17046683732))) (node (node (lf 188423) (lf 106114751783085) (lf 106390194929471084095537232) (lf 3187075)) (node (lf 46732801122323) (lf 35738356211759) (lf 17114718383) (lf 10469670940)) (node (lf 4228112407) (lf 99135754527527676485877768) (lf 3293443) (lf 117660227125306)) (node (lf 127005875314855) (lf 12544200349672429731860) (lf 3178821) (lf 127005875314855))) (node (node (lf 79791760605864921497911300) (lf 3691405347) (lf 59930162274341) (lf 11274616839)) (node (lf 30238650343447) (lf 140200686117023) (lf 1007667) (lf 117659019165736)) (node (lf 53328528777241) (lf 1053962173398220994) (lf 3326223) (lf 139650862661696)) (node (lf 11879653543) (lf 48934106603545) (lf 3342673) (lf 11879653543))) (node (node (lf 1187975) (lf 1581239) (lf 130857387475110) (lf 14362402902)) (node (lf 10330573011789929414664) (lf 12953575601) (lf 8523833435) (lf 12214255668)) (node (lf 123708011454621) (lf 14832738445) (lf 3178789) (lf 13422592072)) (node (lf 130304007577771) (lf 53332555817045) (lf 3375457) (lf 130304007577771)))) (node (node (node (lf 2483200005) (lf 12819226795) (lf 140202699612375) (lf 3359083)) (node (lf 14027202705) (lf 8389091357) (lf 15906480301) (lf 117657945423896)) (node (lf 121506840682637) (lf 98531217821735768159698950) (lf 140203706269886) (lf 13893025846)) (node (lf 88255274378863047984037892) (lf 14027432081) (lf 3473719) (lf 14362312790))) (node (node (lf 1237127) (lf 97318390276241) (lf 123709958095056) (lf 3416479)) (node (lf 46730922074117) (lf 69823350956063) (lf 15973843152) (lf 126454307012636)) (node (lf 10805829783) (lf 110514207752328) (lf 3482023) (lf 12483264570)) (node (lf 8486322024707362447494) (lf 1761367) (lf 3375433) (lf 8486322024707362447494))) (node (node (lf 110512261111941) (lf 1387137825643986964) (lf 13134568224772871192612) (lf 1105972)) (node (lf 84023517438318590189256710) (lf 140200551866543) (lf 13651140118577370775602) (lf 11275305000)) (node (lf 87045020344130017658339344) (lf 7315529805) (lf 3227927) (lf 14362894422)) (node (lf 792726454291169416) (lf 53332287332425) (lf 3473749) (lf 792726454291169416))) (node (node (lf 1433735) (lf 1581209) (lf 57731273269289) (lf 15436144742)) (node (lf 10805780631) (lf 680003) (lf 8658067549) (lf 1597492)) (node (lf 2617548835) (lf 778319) (lf 3375401) (lf 688207)) (node (lf 130304007577741) (lf 53332555767837) (lf 3514795) (lf 130304007577741))))))
set_option maxRecDepth 524288 in
private def p1723844 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x137a2a8c63109bd153631684de8913187c24443eb8be20faa1a2c5cd0689096e2c5825a827715cc09d40758aaa01d22a1c54d00e914de2a880748043150c01040018a6e0002299c533000114e629c800086570f6419542e591220b92417c03710cd171e1c085c6900b0f7c4304369900a0da23e4c47d0f91151e01a85468fa30f5c46244ad85960a2a215c255105d06ce01c81b2836300e40d8439386f60e4a188c2fb06210e561c084ac80af00d402b4055806a0152029c03500a50c7e01d831e863b00ec18e431b80760c6a1c3c37b0729038601b80e081bf00dc06f4143870e050a032c03d00c90ea61c183a881db00fc07640eb807e03aa214c21d0fa106fe02081be837b01040de41bb808206ea0e0c04103810c4e1c3842886070c0c1894427870e10aa193c387084d0c16182832686470c1419144bd871212f2192c3050649019e01e806683db08840f64837870e20da3f2c03f0fc9232e1d180829193112423448c7864211ca462c3ab01b20f0a2d3c5610aa7154c03a42c78b4e0b1a296c52d0001230e1848334918306b40e748bf81a60f3a400c09b10011f6632487d88473091c11c80828c47079414441e783ce06122e3c345095a171c31c8622850f0a1c101437786ea0ddc10348bd83d20a2245dc4b10a3522e634481950d4522d604287e8914f22d445346b1855a0a6c358480b8a1a140c251880a916f0ec41da48b585a21f5c41d48b3896613022bac57500e90cae21b832b0781057e03a815f0aeb153431b857491630e1c1c1844485930b242d3c5a700e9154e31285528fa709140b987d2915f065437848ad849e211a455c3ef05151f4e1d287d2915301ac091489d89da143a172c2e511390c561818314914f0b4417c48a58966131a2c2c25f0b0a07321d8c4d907621172451c3ab076d228625184c6913f0c5c44a489d898e13241ba848b06ad226e15884a30a1922661f683c8912f0dbc1b5833c912b0c1c19e48938332063c36d42e586060c1419e42e385c60b94041489187120e0c263488f862e22361d583c4836b06d425d84749117034c1e6488989661462443c0d3081a0f320f6c48f03d922160da8883896a11d2440c4b308e921fe320850290fb13b4290850e90f701ac0b6812c8a5318dc294800090f3082c1334877862e0f122a4c6330a9117a625984728a7b10e429e85e890eb183c2bf47dd854a1d5a2e7c5cf0689163e1f080c107fa03ec3ee858e90e7072c0d3827490e30e4419b486f8bf610f2436c3ab07aa0c241dc860908b121ae1fe83b690d313541db486781ae03542984865832a18ae127825e8bb70c24315458f8b1e176c3ffc25f09ba0eda2c2c7ff0b09218e06c84eb04d1212e18c846a8c6b090c11b80828adf0f9442545698c6a15a22a2c5450add153e2a780748a7f14fc2c245838c6a160a430c0bb1095217e0d3831708f117262e4834490bb1f742ed485b8c0a1602315c44908b1178622483ab09ce0ee42f085d90c9218aa42cc43101e9215e02281d290ab0f840ad80f490a70ffc427485188ba13641dc484f87be213a3fdc3090ff5213e18483bc9097055c425484d87c6212e02880fa8b9703041dc4535868a14d42e5484980e208222b6c5ff0ad91f0e3e18568908f13a40d68266908b00dc01c826a908711f40d681cc908306b423f81ce8bcb19242f245a78aa618942d341438286026c041483f88e2077a41ec415079108ee11d80829077093411e80828b8b0e94041452b8a5617141a248398112021c17a483782920fc4214483587560f0a289c33501160cca288c51309961442419c4d109ae143a418c4b70476131a2eec6350bb920be27282c104d120b616c808305b7042c16d828a85b3078416c482b875a0fe41dd48298b8e0d1216cc2d90511209e38a82970dc9209616f82e10105208e20c851c90430794147481f85d20a2a401c2cd10052076208850e901b0a2c14781411019206e1d084469033191c31d481785aa0b5c04148158fb60ee2409c2a50d4d204615082a50de9203e158828a901b087c041480b8926130a404c4b30a35201e19083ce85a70b4c28d480586060c1419f4803859e020a304c6090c52177a400c21b0282020a3ffc53f0b25181631f86048ffb0b44145436986820cfc1b483148a7b14f42fd47fb87560ee23fcc32108f115c631c85708fcf1f9c2ed42498482092437347f78f7216b23aec75d00291fd61d083408fe719cc3c080828c0f18d430347318e62198c00a47f18c8e17da3f7c26b0f8a15fa3f6c14902211fae07a85998b3219242b247e980ea0d142a786390b8d17f62ff85fc8fcf18fc2fc46138c6a184a2d1c5450b45191e32486468fcb051405680ea8fc719342cec6350b391f8632687df8c6a17a22cbc5450b2d1f7631f85668fb715042ca47d98c56137a2a3c07500ae153431b85468faf042c14547d580d608222abc5bd0a7701d429d85568fa701ac05047d1830607023e7c16b02f6020a3e6c27d0d9d17861d584de8a8315042f0463d8c7e18f23e5c3a708851f262748449032206b422d84690f8f180c307c6490c1d1f1632485988f8718d42d74531800201d429686390a9d14be00085310a5d1f0631486088b6715142d947bf8c7e176a3dec001068a14bc31985c88b2314f42c847bb874e092c26347b98c7e163a3dbc287040d1ed60ba81670105) (q (ReplayFast.packedGroup 6 0x1a4439a86f90e760f8c4b0496d81ee25ae05a80bf0a5925a615c82b70b46161c0e781d1032e062c117882f0a9e24bc135495d864217a2348c6910e7e09fc4ae49678c2225963df83b492c713a40d68841065a11aa494c40d12512586184881492bf1cfc13b895d927e1cba4adc419104609c41e6495987560304435448d840612340f7491d923a0ce2195c5fd06560ed23f5c7eb0c65255e1b78314919b16842ce858b0c9a23323f3c7e70769254627a895092ab0eac1e049538666119c30785be92a313dc3f4494f81b20f6c43184dd0785253626c845e9297183c23348d9832a2362466c3c309aa20721fbc3f707f62332068c47b089203424a4c85d10a903462f385eb0c0a15542b9845d066a071423540cd819a0014068459984d6166407b494787560edc1e087bf0bcd2516060876d10c9250e2a085a0902b030440a49418786234c07a415782ae03d2496c319125924a64948518927f0a9449ec2950df1242e485872e9277088c112851a8c130c24240884f0c121182312c19b04bd188e49c86230c4924e6086828a926f218c32186288477092c11d492b925610ea49ac24f057609a2478c419079120560ca88f109b6136440a825e8b770c6c2dd85c891e30654478493387420d0a498c5730b3d232e2208447083a232a497c25704b214b23e7c4b708321f3c222492d89d211fc49684db09b2211c32183c0925b13a40d6846b0c32185c2d1858b108e13741e0453d87c214f4314492b8ad217ea494c4a308cd249e12282f891cb138c2f286470782239428548d78932235a492c47908e608940dd49238772248642e80f6923f0c24240845909b20ed2321c58b0b4103c61d583d707fa140c31d86410c8617942ee85fd076e03c4060871281cf039c403491787c20ff448b8502923b15542ef491b87ae228a078c3fd0756138c208886b078603c421c491987c221aa48bc6410bba0ef2121c2430fa919de03586768273103444e412f825e04e421c4915842a083c0e64913841e171a488c4b10a31243e2e4844d0a5d243630287bf061e065c428490b852a0a6c37d490980ea18862c482328937126c1a28620920f0eb41da490589521432481c05106690dee1bd837f086d240617f82fb07691b3613386cd04d123fe03883788f0302d41dc45778f12004c00480110c4910163c0857687d30b14161854e86c30fa41db8361080923f61fb843891f700dc01a80f88be70d741ad83bc8a6b0e4c2fe843a86c30edc1b083b8880b14d42f9840491f30bfc17d83b887d30eb41f483b691ef104407043eb875a0fdc20783ea8aeb150c2a785b70a5a0ebc1db83b906c20c420b0c57502c123d617f83010fb11b4e36980090026004421448eb8182065447548f3875a0fdc1db4577801215da478c45d0c1a182c2cb854104be13742e548ef8a821f043b448ed834e034c13a47438e921d0a475c3e30ed122be0c788ae91d30e6c26448e7806e00d407b48e5862e128c23948e38ae6164a470c41301c1237e15e82bf0a6d2366224847d08b514ae1c9852b0ba1201605d83ff11b2201246ec6050b81236e2ef87c108b923662b387bf109d1d66382875891af064422d48d58e3e004c00480110c39234e2f2856491a30f8405d83ff076d233e23c8273079d233605b80c50f79231628587e10781230e184845c91230fdc1fd85ce90cf0e441c68760903b138c40e48618a6e16ec18e482989d206b423e88288edb03641d583e10b1a16542f2856d0a821db242cc1ad1053112423547d1864211e41e781a701a609923b6c62910b20eda3b4c481061221423b2c1950f551d8e339825e8ec3103c20987e88ebf012c0ac80fa8ebb0ebc1db47598026004400485fe8e87004c00880090c290ea63f1850c83ff01ac03883a9098e07fc25f47198902230a2bbc0130aed1b360d586cc8dff218c31482b1081a1472366c1a9105d155e07b859908550c2e18583bc863f0df42ab831e8d2f1394133468580d6080a33cc3a7099119de12183a3014119ce3dc859a8cdb0b7414844ad821e12b2324c25104a614ba31fc2dd051108de11b82431006020c085828c8c730fbc14746378d56065435e4633849e09a2318c24f04cd15de00885f4833f14a429785770b92125c0cf462f840e080c24e801300120692316c74903d200243a481e503d2004430a462989d61f4200ac6790029189634186288c3f1954312461d8cc2187a30ac6670c3917fe32f86148beb19cc3ae45f18cee17fa2f6c67f0be9173633e85f08b531a142f644298cb217321c2c66d0b510d5e0208428860b0e141824323870a0c8a192c38506490c7e1be831e863b0df418e431b86fa0c6a18fc2fd063d0c7617e831c86370bf418d401380260d5a004c00906ad00460088356802b1d8400a46298ed20052312c6970029187e38c80148c3b1d0c00a46158dfe00522ffc75f002917d63b280148be31d8c00a45ed8eda00522e6c6cd002916a63ac801486a70d4c00a43498692005229cc5a90a71158e2d485628ab716a42ad454b8b52152a1a2c5f5068901d62fa8074800317d400045338c4a14ca2e1c6330c39157e319855e8b7718cc2dd45b58c7220a2296c6390a59150e31b8542827716d409d40218b6a00822c3c5b50b0d153631f854c8b1717fc2f645738c5218522aac6290b851226324848887d719241f544df8c5e) (ReplayFast.packedGroup 6 0xe2c3ca87ab01a603bc4b080c10ef60e843d388e30eaa09dc075800500ca0da2471c3e102b62154292892a88b70a0413e82790fca1d5414981998cc60a2c4da828e825704ac3d58711079a201c3d7819908fa1b7c13e82790eaa116c1d083a510a21bd41208853106e0a4c331828b051e053c4da48538d061e24212841f010607fc25b84c090a309f4417c2a10ea9116e09588070f5e1eac0cc847d0dbe09f43aa8711079a214413e875504821324263849d03fe0fc420f84bd044e1086149828b0cc5066609587110f2a1eac1e78317100e1ebc10c86a708920f34206845b030e06640ca86f50dbe090413e82790eaa1cac274882f0c32185c2d185fd0526265433186c110a6132426381ff07e21084113828a90a70e2c1d0833b0f4e077c1f0815b034e10ec1788630905f0c5c2358467034e128c0ef833b098d116e09587110f2a1eac1e78317100e1ebc10c86a701821124417827d04f21d5439584e9049e097c2c685930c1e1f04233845b0946124c260824110a30a8437a482f82561c443ca87ab079e0c5c40387af04321a9c06083cd0dbe12bc3958277103f1d5434187890526265415086630d821bd441682d9048e0e9426384c9093a07fc20f84bc895f112427481ad10ca238c2354219889209fc140827b0eaa1b7c395819508fa13a412781ad08d618642d18587043104ae09583ce866306b427480510b46161c423826d1082074412b8197045e08ac4174219908e0bb4421412b8ef61a0c3c483250f561c441e687950256106c20a82190dbe2584353827f0eaa0a4c15086630dea117c11c81ff11d215da10cc7110d061e2413e888504761d5404182a1074e1bd426481ff893e12742bb414384f21caa095c77b0f561c443ca87a70ade1b043418789066202c406086a704fe09ec3aa82930542198c37a845f043207fc0a1849f0aee0fb4087812a843312cc25a883708420a2c0a78312828711d426081ff0432050c11c814902450cc638887950ade1b041ef840d10a61b7c140827d04f2221435387550e560a4c150824f0cc61bd4120833104be061c4af84210aee117e0f4849d095e1242210c10f083e108440f4331849e056c1ef83090f0e1d9c2c685950b261f142b685410bfa1f0442a899d01f60ee4022804d099e0cc40c3818d03be20bc0d382b704cd0cc61ef830907721364428845f0662124c21d84c10a4a12cc3d94853832a2584353827b0e5621942ca88ef0b2515be06188530bc615144ca827f04fa1a9c2b786de8f9f043c1f9436191f20d822ddc3890f9d0bf617e85ba8083010402184768aeb23e42ba436186fe0d824a7c47f12c5250e1ed8942806b00d44dc486786fe219a298c0390a61232e275894e8d9313a436448b19162232a462c4e311891d861bf87608b770dfc2dd429d87ba0a724bec52712f9257e24f895e92b30f844ac467782f619da2edc47b0bb5242e49f890a87d713dc1f5431f80760c7a182c04306090c960218324935b04b4093806f021a16a23c5c78b001226b24ddc183037926e6025804712f11d8e12780c10ec609aa4dbc863112b168c2a8409981de0da402280651246026444a49b5843e0ba24d9c1e1051126c60f4828e82af03641ed8156935f06b423f8984935b1e2c00980110b51044615287b280d301a40028031004a07cc0fd828b01420de408c81109357104449b45bb8822103c2dd432380860c8a48ec91d076925c623d844911850e461c8815d0879212e23d844910950a76224847b061225c414e845c934313b4290850a8c1713244d084c6891f1f1c233429d8b16182a148c48f052103b60768711052e1bd2076c29b053a1b8a056c0ad01d926a618a83710991269e1b88314934b0e9426442d585aa268e25b851a9343122c25e499f8a4a20724c9c15b132503b60a280ec933b02f402480fa9337105c28e4999804e0c524cbc403123525861f1848112c1265615682a30ea906de0db84748fcf1f9c21b499380a20f9407d4185843e088c0c246918d2209aa434c8690a0502ce0ca82530166097a487c44b121d12ee25d82d50a352646107820b08d111860ca846091d705cc475498f895e231a4b7c4af08e9257e120884891d70594041473f914a1ccc2e2473b88321462399c4b30a32053c28d46c9908e06b426d84688cc7198c364873f127e09f43974531835606a42984691838a03da331c95f0e2a1a4439980d909d625bc331873d0e6a1be439d83d7018221942c687c50bca09ac42f888c8e67198c39e869112be1c540e180ef0e6e1cd437c873b018221942ca85930a821f044758733131b0c8440389250792003c4c5c14d01d525be4af8715049e1be24a1c0d9049e25644a1826a8cc7198c23e873a8cc71be44af8715049e25bc0d684e908c61a440e180ef0e7e198c4c58737060a03644bb826b0e72166c1ed87bf12b21cd24c5c95f0e2a093c0d684e90d221cec39a8449018221942c687c50c1e09ac235898981a6261e18b83ce92df25bc399498589d203641ee8319130a0f1426e84d904d624c4235498589d217bc2f585a30ae609ac26d846a9307052c28e49818b6617ba4bfc89d081a0f224bec15b12f70f841fe843892f324bc2a7497787420cf41a0802700ca025404b881b088a25d61f682e48fe3143c3f8843892df11fc4b74973892a062c3de497189d2036418c888c92df))) (q (q (ReplayFast.packedGroup 6 0x1e7a4cec8110eaa0aac373490b8cc6242c14987549303265436082a50d651f763ee87b292d3030442a49638e2e253e152872a8133139404c872b054a24d6156892b8e2e047608e86ae813309e404c86df054a09dc36548e3880e1f3a04cc8e309c6138404c87530e9a1d2c3aa87510182070c07784cf09a206544b0825f0e8a1654474854112321d3a04cc4e509c2026413b87288133139427184cf04ee0262486c195099e1344060896104be1dec3ba85950a82246247cc7730f1a25843cd43318fb6097a04cc1c301de1c8c39080c106620c844748807124a1c94069800707c20262477c9610ef1238e15288e291d30c844bb48e389c62376072879e919b216c22e4887854a1e52438c7af08be1bd21aec43906ba10ea2bcc3090b950f0620888cc833b00042bc819c83af075c101438986320f021c1c18303750d1e1a38383071212fa434c8dd06691c1601380648a9301542a485368d2f06b413241eb834607aa1a8c2550d2d0d3e4c083c0868f0d441a384a1069e1c140ff4749832a073a382c70507060e241528749048a131a42bc25901aa09aa429c13701e921463c880c10d4509b611c849f040d099613684d104c9207e06083fd07c2140c32286410b2e17743ff41e589c61c220d0c3b90fb621920c2c8870a1d051e0f28289051e051c0c2800d103e08e40d0483789da2072100c20105e920be38b8685849e218a100c15b10261a320d0c1a10c5d06160f2800d103e01c40358013100620941478147105a0ba40c28227040212420d0c1e5001a0684342828f030a051c041462f840e127c3174827893a081a410c04f10e11a5e1608696903f043c41043b781820eda38fc0bf12191c5605a875c8c1b0b441444357859a0a3208ec6f70e3e04740b9866106ae200c40f871486af18341ab481f85361caa3fcc4c706da1302306c11d0cc21c7c4758165107618340f0828d021e045c3fc8206823b183449383570c1a091408e86610e3e200c03581290f6e043c3fcc49f093a23523c4c27f019d1836372860d0e5518761fe83bc8c1b0aac37b411d823a1bda0f5c06f041105be28782170a1504860ac804b01f1047e16681eb05110476395812102de1cac08f811d048a249c30686610e3e200c03581230f6e0fbc1ba88d482df047c0b7872a86631c8438d89610e4d087e13f897682df198438f829b05561c543728245124e12740f483311005047e39586610e3e23ac0b2883b02ee1c9410f816f0d1e04640a883f50e420f84060811f092615bc2fc843d0716131c1138221051a183614d87148adf1efc31e8868823f198438f88eb02ca20ec08c811f0982089c1108207051a209a10fc52105aa1cb208ec6f7023a1b94155872a83df1efc3ff412185561b9208ec35703de091408e81210cc21c7c453821f040e08240f2827d0349087e396849306ea127439588d509da18e41f6840703ca1c84392861d0a420324054868f01e20f3439141ef848a047409086610e3e001c065802d00461bdc34787210412080c24e8727124e087c13e81ef0d8e200c4b087d30e35116e0f082028843043c14543578e561c5414d86f6866301ac10342738562147210cc44909ca06b423e846b0c32184c2d1864d03fb20cc4234145835a13a40288969066104ae4b0879481d30654224824f09d206b4135859b0b3e181429f8573129e1172072c12b01a61c443d5879501d2039413c827b04ee09c413986df0d4e25843bd87f912c21dec06087550f5e04942b588550526207c3d389950cc610fc22286c102320a2a092c47d0892065429f87c111b21174249830709920d0c114885681cb03a43ca87ab0e2204ac39580e504fe09f435386df01822584432877b0b261f04092814d028a0f22092c6df0d061e24075883b001e132424988d90f5e03fe190892481cb03a4388812b024a0a0c07280ff01fa1d543418789132a0a4c15086c10cc61bd411c84c903fe043c09181fd051d04963aa86830f120a043f2899505260a8436086630dea0a2c14782410296087c26484c708b603ac04181fb03fa12cc054812306ae02540ef40e98e2203a437a885101d21bd4388812504ee20ba092c6df0e2203a437a812b0e56049410c827f105d086639586df0f2a1eac35380eb01822584002877b074a01941b48145862e0c8425787ae824b1e543d58711025605140a5814d01ca0f2435380c112c218343bd40e982561a0c3c481250482091411c80e901ca0a0a092c7950f561c4409586830f1204941e4856f043205140a580e901ca1cac35380c10c1a1dec4b084208c1b0c5c19087af095e108636f827d08421d52257c47d095d086618b88370f66034c341878908b6020c36f860d06421ebc10c847d0d4e0304257872b04ee1d5414982d90cc518363bd8325061212044b084b50d4e130413f827b09261d54395846109ca0aec31985a30c1920de3d9838b01a601e41d283a708b61dec3d386df061212044b083df0d4e0ccc13f827b0b7e1d5439587c50b8b139449a456f8a3a14640a584b3096e171419241258e2204ac1e38125083e214c0ff839f098212c42bb4125829a1e543d586830f12116c36f88e30106024c1d283a7013a1dec3d38837062625842b783ed0d4e1b0407e812491c7053422d87b3081a01ec47186a704fe1d54149866303c20a3c14483f1044e07fc26048e38dbe) (ReplayFast.packedGroup 6 0x6b423e88ad0892166c2cf85a10f8a16743df86050ae617f42d5864d11b21174235846902aa121418682fc8c87022c21e40e38192038a0aac50f0a22135427a84f7095614ac0aa89de8a0306b44254039806e00e413244358a020ed2219c2bb0a4a10cc380832b0e2110ce20882bb0a4a093c15284330ece1e1c3bd86430f5e27744ea4433806e0f04422415f8872057c21b40e381c602ba1c6c3350666072421a82f4863f0e44097831f066a0ccc0e4838d05ea2544219850e8b8f13d42e3455986121efc437884f076a062c0cb83af0a66156406349df82ba14ec4a88891086e0d6c1da4643863222b4321894e865710441fe832b106d277624083f70b36192c31889d90a21276e133826901b614c24ecc4a3034e11da441c30f08b907f63e2864703f906e60dc888293af0e941a049d5854a1eaa4e9c0851005058e085816291af112423e88d691fb103c47e49c78e120a8c35c49c38196032400a450789a6141c23440d1861203424ddc21d1375057e047815e82c7058c0914183830606f2295c2f506ba10ec117852a915300f44e348a3801604344548082830709d40c18288837b09d4144821d03790ffe1ff80c3114526d606585fe80ab01540e5494f88222552430c37d10c119d601b803b111a19d245bc53711be08ac17a43f7861218143df819507ed1da64088711054e1b8a398c6c5054a1b7a226c7310bfd0fde22e886f0ed2112c22683f690df0c2430287bf116e213a409c15508711ff649f890b0e21142e0b785c70a150cae1d5864b0c9e1efc2c5832a804f133c1838027076a0d042ee838b10dd079602081e50e2502be08680ae80a70cd42898052897712ec28e45bb8012004c4da4337863e0cda28fc3a5114912fe212851e897710940414041897e09fc02084bb04ee204a25dc27f00821a9c2dd89c3097600fc14d82ab055a198c345868705a21ff4453851d029218d417c45bb8082270c2dd894e938701044e149d18f66138c3cf49c384fe09dc4e149cf883e1462409c68f09d21a9225fc4bf0082204c1408692902712fc1408041102526d6008861e929f1a3c275869e897f26d425f894f136a12cc23a8981133a242c49d8147037526fe004801100261732455c8ab0f9d262e15280e4897f26fc152898a82030c8449283cf000e04041b4409f897e027c26049c780c2020a4a7c9b5129e1d5c2728716929f1f74272894e93871aa4272868e937b09ec34948c3899a120446149b5808209ec4c6c8130d2520c641880828e6f1e7c14d873692b71e5414d8734921b002c001800d0d060a9430a479d910e1d2a398c2930e611ca608787288ee70b7413a429985321b0239dc0090022004c2f847298022002400980148c6f0e2c262460d872610da2ddc4b305a513460088013001217b20dac24d074a0b9204cc4b30e75016e25984be808306d413e809900821344192877311e2016a268c1b50132016c268803f1046106440b8519074616ea268c1b500820c1410f405b836a0104394803f00b609dc4e3405b80b606d404c8041099e13443ce80c11232178c156829b0b2e198c12f860d0c6e22bc0f088a710751e7613b879c8e5306d417580410e5102660da804101321ec427482770e5906d60da8041121a09e415289be921b06d40208279131506d602089bd036a0c943b988f1036a016c15286cb0e9624343a8477380821dca0dac1b5137a016c02080ef099e0a0c130895b007e23ac1d2898d0d961d2c3a887531382049406085df12312636152805a807f00fc02183ce91d70b8c28e851b084a075625b8082836b016c02082a51385016e02080e511d501064c6827d131a26d40778279137a06d425980e50e6611d4020851b04760b9c0ea87f913020a94155805b0dcd2716190880708f20f240a680eb03b200141b449bd81321f724c6c9b5013203bc4e28277131a26f44e584b30a360b444e6c29b0cc5272e36f812b0ef526f64de877c938b02640778283139a1f724dac9c504f209f44da49c5938a273c25d89ca939f27140778283139b12cc4e448b183ae22c24e5c5e90e66010c191882d0e7d272623a826f0a35271604c87a109d61cb413b87dc825704ac3d549bd8dc21eb44b087968ee727143b989bc938f1e942748724938b1e4c273878c93171ebc274872a8f3b1c8427487928af30f8c2bc47738ee625844c54729938609dc3ce872893871d34273875293831d3c13b87248ee71de42738772937b1b7427386d693171e6c27387a88f3b13a44c547298e5213ac3ce48eb91d61e7a4c5c4e70e4523ae27387ae915f224c45786c2868f262c1e4426d868e09b2317c3470c5d051e1a381468e7f0d1c39f48a7868e23aa11dc347047500261a3800880230d1c0084635868e18d211bc347046d004e1a3801290030d1c40042e3868e0b8a412c3471049205e1a3881690770d1c4534239868e08e2416c347107520361a3880c90070d1c41647b5868e200a041c3470105075e1a387b480b70d1c13e8279137a0014001806f03ae016c3a149bd868e051c30a810d051e26f4316483f8346257a02dc41f0a3a1464170882501d608fc02d883f07a126f620f888889731ebc152875283af12e40f481d708e926d64da82a5137926fe38b84e90ea526f638b84eb0e9926e60f082e88297053c0a583cc86ef01c41018377005a04b24dac72b09d6)) (q (ReplayFast.packedGroup 6 0x7615287870d021d9c0ad83e10a4a030400e822b040216ac2d685af0c8e15a407d80470eca1efc47987b903de097c1fd84d70c92143425485c8803b030429283e106220a9400e84130eca1494060815502550d7606b87ea82ab16ac2d686470f7220cc12f412b854a1e1c340876702b60f8429280c10f5604ac1d8825f0b1a165432385410bfa143c28888f302aa0d742e343b187c2135c18788330fe2175432783fb0a6900761528765018214941f08311054a1e1c3b3815b003a093c315858d0b2a1f142b686cd071b011c07d4311845e1d7c3e18200803b0a943c386810ece056c1f08525018214dc18885ab0b5a16bc2d885e50f721efc0f785690bfa097c1fd896901f60c3c00e4311854a1a043c3853b0a6e1d9c0ad83e10a4a030410087ab061e097c2c685950c8e15b42fe8969063a0fec448831112a2112c1c0c3af0fb10c3e06084dd0c92011c18780fb10ba172a1a7c03913190726060815b07c21fac06b824f03910cde2f185970c5506c6039815b07c2149441c80fb0aca15a40d885fb112202420f7c7b903dd0cae0ad8525076e04bc26a80fe836313d43e2864704ce143425281b085eb13d415d84a90a1a19442d985a310f20bd20e4c2bb0b1a16542c887c50ada16bc13380fb05ea082c41c81c9046103fe07f850c863f135427a836086230c444cf850d01c2083c2d3431187f613d44a88891041e158c47b8510803b137412882530b96007429685290aba16dc188832f065a10ec4a788e085ff0bfc17d875b0b961a5218ec3e10182056c292812f087222dc208855f063a178c38a87ff01c216542b68968863b165c2a280b301c225a201cc0390e2600e43ee423593b2143210cc1470c2907e60af864080730a0401c415f8c0e17744a683b482bb05fc0d8412f8826204a07fc2f5087a083c23540c5818a0c3c07f87db077902460ae82f5012210f207fc0c50c49038e1c0837f0a21036e11a845a807300e438587a7054a1d3a05bc123024e01c40fc8639081500e601c80b70a421d5205bc0390df600e43a5875507fa13b413d871701b60b0c16286650e8e03bc12782ad016e1d3420883d30756057c2fb85e50c8e1f644a789a108ca23943a940b7807209ec38b874b0eaa13b415686b301b60b0439786cb07fa26740a381f105860b1433287410e8e03bc0718615002e1d440ca812f0ea603fc3a283df09020c241fb82190b021704206831d07920c5c199882110ce14c424a80b70c110c760e681cf009e242210cc3df07ee17e40af412f849e06b423e812f0b361844135898910b104be23e8449032a093c3dc86050a9a0ec443240db80721d2c3aa852107fa04bc3a6841107a60eac41b832b0c96193c3a287bf0b1617f406d412f80721d2c13d86fb0eaa0ff427685210d961c5c33287410e8e03bc127812f081a103c10c8751032a0bcc3dc86050c7a219428180b7018a125c487854d07620f2424083210e890bce2cd888b0c6508663a985070ea104be29082ad07fa19943a3889d0ca2193c2d185fd0c6622b431880d30ea606ac403874507be04ba01cc0390e6107f605b875c834317641da40398072037e15182a90e2100e601c86ad054a1b0201cc03900ab1e743834039919200e420880550e12015410c8711081a03bc32e86fd0e1e1c3406f81fd0e01037e1fe84ed057614941ef81a10b3617e41c880df0a0619042ee8607123d037e2088413081e0dfc24a84970ec2173c0d5856304ce099412c80de8433104c20682bb0a4a03bc38884ed07fa197437e821906521c3423e83cb0b36167c31e85730a06216424a849705f90866231840d02030c941e4405588220a943cf82a50d021d9c20680550f5e1eac080877b03fb0c841e441018822104c1bf82bb0a4a0f7c184848107ee16b42cd85c10bf2192c2e2863103560cda02ac2bb0a0e1eaa01cc8c90576149402a80390e220ff444e864b0c9e1efc2c585fd0e120f4c1d5838d01b710dc1da894f0716227a01cc8c900aa0aec292827b01de036c38883fd113a194432585a300721bf4387870d0342040438041a187be12042ac40db85761494388870d113a086432883170b4622fc34b40558576149407782a50ece1a043c3831f0f3e0f4c1d581fd0f5e1eac0ca838d0652068406d859f0b421f142ce853f0b1617f42d5864d129e143c2888317063a13d427b84a30b7a14ac23b854b02ba0bcc0d3805481b7093c15d85250b8a18c406d80dd03520d3a0d0c0c5061e06821a7c9db0a5a08bc0ae85b905ea0c741a7438d87a60c8c21941fd87a60aec292892d115a07f42ce85ab0bb217dc3268154863f0a9415086f50f0e1a043b382930cc6051c13d83bf0f560ecc3d7831f01fe1dea18fc3b3057614941ef8309090227741fb83170b5a166c2e085f90c96171431881ab071a0c7a1d9c19505761494456847d0766166c42283f787be0fda283c195049e06b4456847d0892166c2cf87b90c0a15cc43285070762153219bc337063d25e608689b10021232613d89630ded220e0d688c88d9306b41a8412f825e057a235c091046301d42c4823088630aec23e8449108e1b242558843086208bc4bc43cb889211f40d683bf108e1a5c12c80d301be0f2c2ae8317125e11ac3e38431832e220a19bc431085e0bd411781c9066d0ece23e88ad0892166c3dc860510ca0ecc22e48458576) (ReplayFast.packedGroup 6 0x2d41d78715021217642ee80a70c821f64227850282bf25f4284852507fa0f840ad843d11fa062c0cb82bb057a0afc17684ed0a7214cc000852f0b7a15842be88df01c204841c8838f02be159418d890f0366071c4a540918316065c1f0815b07fa149407c81090ad202d42d785fb0a5e024445b415f87c20ff40c5810912d6153c090804b0ace15ac31e853f0a0611540e8410987c20ff442a85670f7e15bc22b83bc80431414175801d004103fe27684c70992128c249819f0a1903ce3f08832808f02fc1c6402180420aec37b80390d1a09e436282b50cc60aec37b82bd057e0ac438883fd07c2011c2fb86010bf217942a285870f7e1c5415482ed01fe1c2420883ab12360f0c07980d310e503fe37b815b07c21c0c37e865d0a4a0efc07f8121021103fe06980e104ea15840d385530096072a023c2bb0dee0af415f815b07c21c0c37e865d0cbe1c44292876905521ab438689d3008d008638883fd09da00e4346815b07c21c0c32e8525054e1b8c01081c302be10f41c58241099206c4249819f01fd057e38884ed0a4a17dc30085f90c8e16cc31e850d0402140c251822909261302039c2790dee1c4434683e107fa0aa435682a700e500863fe86c5036e057c01086f682bf057c0dbc68d0e220ff4276829507c214940ad87f108260aa438186fd0cba17dc30086470b661434100820f045e04220afc68d0e220ff427683e10a4a056c3f882a70dc60aa435684130cbe10f41c581bd036203ee16d823880e71b8c12081c3028e1c4427685250d1a056c3f884110e12104c381865d00e617dc30085f90c8e16cc2a2863d0a1a0804281820f092608c404480fb01f202c406980af03d617fa039c241038613b429287f10826103421e838b0362080404880ff0462194410585a311160992010c71109da1a341f0852507fa056c3f88413081e0a9c38186fd0cba10f40db85ab0b5a16bc3e2860f0c8e181431e85830a1a140c242835f068a126c313843112260e54039815f004106de34683e102b61c441fe852509da1fc420981b68213042438641bd8d1a1c440ad852507fa0f840dbc7030dfa197410080910456011c38641b189da16ac2d686470c7a202a0cfc8190a0504261fe84ed07c2153c2b880470bee17e43df863d0e2a140c0848497092a0fac3f440478a76175c1fe84ed11fa10f402387e9072612540bfc309025f07e42814047892e011c43f40ff8a4a04bc07f40e3911a234c07b402187c210f447e85ab0b5a16bc32387bf0ad20f8447d80e301f60ef42f982fb0041057e0d581cb01e60992010c32f0041022e240886e808f0d6c1af815e80430e4c2e985d10b6a150c27a8904803b00e400e86930e8e1d04332874f0e9603043aa8981133a242c1558021030e097402382b10ea206540c6819b0d9609244af805709260814210862c80af0ff4276852107c2245c281856f08a20c3431d86410ace17e43ec85dd00ae022c1d683af02b214b429c854f0b9e085c1088488808f1d5412e81871302242c4ce81470556030433287410e8e011c365824912be1d440c6819b02fe124c24a8205041218b403783e70c2a028c0cf417f87fa13b429083e10cca1d043a380f1122e140c2b7874d08a20c34184863b0c82159c2fc864b0e8a1f642ee80570a1a143c1d683af02b2054c20683c90a7214b419085cf0a9e129c3a94047832a1d42010c0390e9e1a4c1f087550a420ff4155829b09da030433287410e8e207c0f7859b0bf2192c01086cb0492011c0458751092a125c0d8817f058609e438b41b181820f841fe81ef0bf20564321858e82ff1fa4163833711e5011e24984ed0a4219943a0850d0a1e128c24284c3071610f40ac8751092e1d8425582150ea618c40db8716804300e434980c10e9e0f843aa83fd03de192c2fc85810ace13b4290881f0cca1d043a3875f0042022c3a88961092a125c0aa820d042605bc0e581cd081e011c22985c9077a192419841558a761d842eb860c81171484209813112f5008606083e107fa07bc2b3875f0c9613b4290881f055619943a087470a1a143c40e84a3090a103c209874d0042258424b87450ec212ac46387528043121406081ef0b02126c1b18367077a178c2cb825f04a2094c01086490a5a14dc30d820f122a12ac10a848300a2072a010c0470041015e1f083bd087a03ec04585f3065e0e4c02b81438a96175a00ec79d003a0a943d3412b9006091c3ea401d869e0a944868981133a007415d82ed0e5604ac13c873082570a943b282a505761cac149866313a60a9415d872b057a0afc158815b0526198c0a387870d021d9c1f080c111be157c2e1814304be1fdc09541438d021d9c18787aa825714ec0e183e10182097c2c685950b2617942b685fd0a7e25a44c980d304ea069c0e6812b08fa0c7443083fb1122253c4a8844b07020382095c0d30906118c0de401d8a4a0d3c0ad899d05420a943c386810ece0f840608039003a1cc4120812b030e097413c89630fd60d7406a81430402055411882f5041618c42cd85a10b3a1efc2b685fd0c9a03ec195801b112214e40c687aa82ab03041f0815b054a09040c381430fd603543c386810ece149441c80fb0aca1f14133817f0f56066c29685390af606c20a1c5ab0b5e1f142b4826701f6069c02281de82570a943c386810286149406081c90c55)))) (q (q (ReplayFast.packedGroup 6 0x7560eb84090f95072628e851b083a07520c5c3f10fd90606266818104d5042605880c10d5a067c37140f381e6083c22e897308b103ce1fc890681cf002c001861e804f03641ed841101e500860138711008200843ca402783ca08bc0c581c902120bac129802100821384272865f0e161c3c37b815b07fa0f8449f82a90ed20c8407386ad028e17fc013833f00ba200a12dc6f3028e25e42f6422f854a096a0f2c1e504b60a9412e41e58a0a0bac0f2801d0a0a08ba12ec5050f2a2744010425b8316042407785050e0e008427084e503ca1c3c37b827911d103ce1e0886301e6232a129c7070082094a12cc7a30f1e258438542538a0a0074383425187a21f941f9423580e206c2118c041003908be38381e50041085e24f84c8830b191c3e284f9030a10aa0c5c2eb03160104010879c827301042c687b90c8e04e410b422d8736127c47f418b83161c1c01084e504f21bda0c5c1090a0a08bc11684cb099a133c27084e309ca2374383865d0dfa1c0c38687010d8a079438786f70a460c240cb818b00a20f8c24088cf062e0cd42e087bf0c0a18f41dc83b508b2012405a83f9092a1ef2117c1090a0a08b427084e50e0e1c0436281e50e1e1bdc02883e3119e0c5c3868309090221a4461422d80421c1a084c10900820084443410982121c1a115c449112a211a0ccc1990d3d087e14086d4821300842728108843b125c22c41358ce62192099c6470f8a04d4099883304d1085e27282f280d30d2c03441f989d207e210ac3d307fd05561bd815480d301e4034421189020fda107c301121d082e0a389ac840b01043f5420189d6250a0fcc47d1105072e27585008393148c07240e988fe03a20dec0410ec502462738090836f018c4eb41b389ce212a0ccc521106d059e13e821e81ff010431940a7808218c2039c21d0705019e17587fc8093100424b8502804300844ea870c804300840338281085a012435388dd07560f5c38880c104f21cac15d824f02ce218c49b89b70546166c22581b680930a940e580670042012413c865f0dee1c3c15486ad110a075c039893f0ed2117c07f844508820e6c05340ff8cbe075c20d841501061d641d38409088d029e203875880e7008432f852305760aa43568067110a075c276870900e60c8c1d0881b0ed20fd412080fe80e7036423981b309460ea40de40498392118c0e584ed00ce008414085050dee0aec15486ad054e24fc3b482410092029c1d084c9098e127c24e84bd0eb2089c21040498482197437e844908c6070c3848305075626dc12b825900921c041d0833d0fea132424f899880930f5c23d829d009201ca053c6f70576118c29180210a0a0bac19283c9079e029c20d87e5033107460ee805f13510126024819c8397019c14082a50d19072613c806682cf093c15d8167126d06f61d583d701b2099442f83c4836f1efc1b04167849e03041eb88630546166c3df831e828b0f543fd4107889208b40c888cd1085019e01082eb00ce1a0c08388dd077e05140db83a112ee0a0c18281b90526198c4088167130106de0a28067020e272c353414580ce1c42083c06700421c440a283a101ca0bac083830508c60a844c087fd10e205c440d844507da10242bb414580ce1eac03386df0e221dec13d872b01ca0c8c3cf82eb102226043fe8147028a24943d7414585760f54283892c80cf0a94033410787420cf41a081071332225c40d406780ce1b12053c3c9079e1034069889d0fc610aa033c02105d6029c07781450cbe019c1d0828303720aa449f87690d5a059e40181d7048e206c093c40705c9019e05380ef0a46008417582a9127e1da43568283024e197c16c880303ae0e9c123806b014203fc033802307ea067a093c65f05620ad433188bd08421d6424f839b081201c4264837904720c0c0858167005e049a0d9c5ef0fbe168c326823504c9051605380ef0a460084175814512ee010c1828283054e1b8c154893f0d5a200c0db83a1048e05d40d980fe836f0ac415a8663084206da0a2c325014e148c0de870f0dfa1974381870d0e021bdc23e8145057626bc328897f0e11071e2d180d30d2d06f619280a700420aa4387870d0e021ab423e82a707c60144371893f00e606f4384407386120eac18c83350b821efc3028072837b20f40db8271079d06de32f88bd0eb20e6c2048071087e111c20d81d703c209b20d9c3f51035029e010868d054e1b8c32f82a9127e1ab40a38171014e067c203840901c21d642ff81e900de18bc091810b0471042608486f68363075c094419f828e04b4093806f021a17fa0afc10d01c2049a084c27b0d1903c602881d081c3101c2048978814f03244da409187560f541c44073886a176a010c50505d6007438582eb0a0a0074388850505d6007401086c5007203c4039893e80430bac2828039003a1a3407887030dfa197401081c30506098438683fd09da14940ad83e10fe2104c20881970316029c29c85330a5e175c2b080e10122012c02888b70b5a16c431e85fd0a0610f424b839281e31414175801d05761bdc01c868d004209e4362870d05760ad41f0815b0e061bf432e83fd09da149428281970316029c299825b021203c41d58411089e10e42fe84de8213062c0cb852509da029c29788df0a66158415f82bb07c2057c30080e10a8a0482053c3e107fa) (q (ReplayFast.packedGroup 6 0x178c2ef85970f82097c2ed890b133a061c249828f109218b2124c47b0892093c017874f01620f643a58755061221b427d85e0845b00bc0c64181805e063401780b102ae0ca433384b30bd20c8c4e78889084a08ec26087f90e8612744ce41578e2e1b2c06d88650ea616343e2818d096611d404cc1a70a360ac4053402f81621d043a8802f05021bec3658041032a120402b871710ca16342ca85930c8e15043e080db0ea61d5407e874b06120514415846108ba1d34243849709a613641e68099077610343ab84fd0a15036e43285930f8214fc2408195089212bc420832d08b9015e37d81b10e9500be194802906061d2c34987510df6033c066896101561b2c485899d01c208b44bc80b708421f3c147814f03c209e417440298ea21bec011802f00ae1d3c4998745005200b4333899d1216260406586930e962584365818112be036c24e8009021e055a0d8c2790d9625844de40578eaa1d2c02b899d0df5015e0148023005a02c437d81b104ce0334216818d0d261c5c3a881f107fa001c141824903be069c02b8201109e1d343a289c50382199c03d808104ea08c614d872e831b08c43ab4057834e07c412481c30e2e093c0208017000e19943a387410bb2178c3e28597014e097c158890b031a07ac06d84930382015c404875684cf032c4c041b18df610b414d872f0df606c411887dc83630b740d8401d84f61a4c02086670ea225843a28343074a007447587568177099c05d418183e209240f5415987fa139427684110756009c06c853d0c520b1416181590bde179c2a785a30f7e246405f8180847f13bc24a8502840b0e9426341ff859a26ca0bfc49902fd07ee0f48237040d075645381e106ad074e33689bb0ee506c628d84b10a3a199c14583f102921d0c13a81f7133906be28d8519139e0ac416e840d0e9a232c38b4157880e06c205dc0bb02ad068e010879700da1aa20cec0ab1361056e1a5835509410076282801d0df5044e01c80410df504460ca81d2821303ac15a410180da0bac3ce806d0e0d037e3ea827480db008403681110e2502de20b88e2813b1f5c041406d80da027406f86c10d061da403381ff0201027603687110182037c36087ab0d06019c08482790e56093c04e879f07560f5c06c8863126e08142cd840d02b61efc3d38579123614743bd83f505be22c204ec0e500db037c03382a50d5a0274036810105ba0b6c0898421064e1472036c0df054a1ab43b4806703aa0b743b48067054a197c06f86ad03aa209411f82df013a1bdc036873f060a06da036c09d06460a94380870901b2070c38680df0d5a1bf432e876903e2019c03685e90e161c3c1fe829508f6261414e80b5017e06bc0ce409d81be0a94356876900ce027408082dd016d040617580ef050502de0a3865f12720a24210828b0bfe07840f48759021601bc0418239093e0e7c0348208813b09e4152876900ce037c35680ef013a051c32f824103aa0b7c41289c5074a018c4d281c106860a9c0ef409d854a037c356876900ce051c32f824100da075441281f70202068c2ff810d12f20a3c20f81fb09920f3404e80a9016d040632f81d5104a07dc0358241041212743ac841f139e12cc08041d5828e24e414484210bfe07a441f875880db07540364235821a038449c897905be08d215ac41f079907fe16e81fe854f068c4d342959292246a10bc51d0a36103425185e50c1e0f0c476846883ab197c4128175074e0b7c170822f0f76122c28b81d5042e1d6213ac083104a268a133c5670f7e02ec4cb425d881a24da128c41f04a105060a082e684b3211c4988828842f101c3e5410982121a0c10b82b105d62604485899d03ff1084144862303d215dc145810b05120784041842103fe08e41cf80691091094e36084090f4d085e388810980420bac084819f8fba1c4a095c7c708b10426152829502121be40cf870b02560f5c158851d0a361034259897d0e1e17dc27385e5106a034c13c818282570a9409541f7873e091c10b41e584b21dd2095c7090cbe0424158851d0a3623ac20f84b10eb20a541cf82b10212197c33182a90ed218fc14586ad028e127c095810d00d217fa0e4c3d7077e19d446988e6826304c4429419f854a0ac403641138cbe0aa449f87690c7e1ab416c8803117a051c03589390842075c3ac85ff08120e740cf802f00460de40fb80a080db266c32f80ef1046147428d81c90e12103425984b107ae1c3c182875909ce01b435680bb0806251c18c8701036e25da036c8230e120f5c32f81c9022610240ba881b0e0202442f385eb0c0a155403684930bb61c32036c51b09661c3c41187090632197c0e4899b09621d64356806d08120e9c0f283790d8a0c1c23f890282130424159825282130ac40848253056e0ae417882ef054a1c2c1fe825d09de13c437e865d0e06197c28e851b081a12c425b853d0e12107c212875901060d6445a425d854a1c2c12982a507fa197c28e851b081a128c25884b7096625f429e870f0bee17e4384860f0c7a107c21285030eb2020c249839f0e1a08bc0fc873084a70a9437b418192d624bc0c0854c82130424331422f84761322084c2b105de0aa415382a50cbe1ab437b8823039205d413987090a36266c20683ab07ae036427584b10eb225042048108841f23e436b41e58a3a10740e4823b0cf1) (ReplayFast.packedGroup 6 0x33628d851d019a07b414440cd801e062c14540258d4a009436e8101024d00963d786a5023e1e94387867f055a0a6c15584b90f261afc39e86f302ee03340558409080e134412d81e9046e0be410187a90f6a009433b88ee815704b405580e2819b051c33f81128157033408a80ab0216046c0678635005a0a1c17c4115822a075204ec7b503fe027208fc7af0e1e047c14d873c823f04143a9827f02621b7408f87790f521c3c35289610f25047e0828753027e047c08287530cfe05140a687b5027e08f417c814f099213041cb822109a2043c146414f8f5e051408287530cfe053c25084d1021e07520a7c70f093e0aac379413f820a1d4c0a2867f026204fc0a687b5114e249c379883b0f621a9438787a90dba06543d787930a4213b424c881e829b19fc03d824d02e60e9441d860a828b1afc38782ad0f5d04fe082827f0ea504c6082812784fa1d4a092c8170975044e035806f0f6a24e42f64109914e07540f08117040d041617584b90e1d040e158826881eb18d4041806b091a090a071c1d50251021e024830901e500ae01583730629006e06c80c1049e01042ec85e30f8a17942cb85450d0a09ac446825f01ee03d409882130d22006c043854700ea0c642be80e281fb0c6412c40fb8cce197c152868281e303c4358829881e31c4414f86ac81c707140ae40e185820612014c449035a00a206fc449061212044668840816f11fc0d98875039d02be290815880cb02fc185405f88fe03c2014c5510b4609aa00ec01d00be1bec0148667121626044ce814702e2057c30a806f025a048c204840702161d0c3168239104d017e00e81130df600a4333890b1302267402bc04d02da21ec0fb806b0816043c091404d904a09d428e803182920a2a00ec693003a00c43a787450cce1d2c3aa87510df603041fe8961031a213c36585d90bc6177c13c87c50bca165c3e087170c56093c4858981133a061c37f824112be1d340268753064a176c1e48493084a037a026c4b308be06bc3a14031803a1d1401486670e961d4437d81b1050600c41928885121626044ce81d7028e090422f815f0c2a07ac037849f025a101c3a1403183621c5c2168693121626544ce80310e9a23c41e783c90fca053414589b9051d00c6127804106120f8c06086650e8e0eac0a280d9124617642f1804d0f8a1514342826b01ea04c41098160803b007437d86930e9600c413c897700ae199c485898101f6267202bc2790d961d443aa8317018201041d08667098e13242518493008a1d4c452832103721d5c3a684ed07ae0eac02b840d128e13fc4624057888a075c4c040458082112423e848f11b100c600e86fb0e960e843498667050600c41eb874d00be08ec11784c7091601141e684150e86127c4ce40458742017c14180eb000a269c499833d00c60f1c222843f024e05f2018c01d05061c5c37d874b0d26030402083a10cce015c3a689c5008a0744018823b00bf106c1e6813f088900c626384c9134e001c01881df044a0702022c0c10ea21d4c224804100ae1d343aa83a10cce24cc19e804500be018c0ed81dd062e02bc26386190ca2128c237806501a6098c1e680e1081a1d5c276851480cb030407b85650f8a03fc158890b13022674144842112be18b202bc3a101b2015c1838933067a011418b80e280af0eac1dc89230bb201142f2888f0fe9007637d80570e9e1a4c3a5818d07c21d440328753016e09e4365847d102a0c1c19f801d060902de349874f0e96063403280570cce0a0c05b84b1096e03f411d8083074a06dc4d28343060a269c1b880050212002207ec0fd0e860e5c1a08305084a260c1e640fd88461474170890a816f199c28d8519029e08ec26383a504ea242a032c7550bd212cc44083211392069c3a682010e2d015e37d8057031a12cc44089c903b20a0a02bc74f0df61a4c3a98057074a018c36587510eaa1d2c0ca812507fa03041f085930bbe1ffa02bc05700ca09e438b874f0df6011434986670e9606343aa80c107c202dc3a680e101a61f9407b85650f8a03fc407890a81c30f341e78425067620c2057c7550052151414d80f70e5e26044ce80d3015e086205bc3e101820364490895880af1d3c37d80410d26199c02f805d0d960a0c3a5818d0ea20f8447582e30eaa1d3428d8959075612cc2ec8753089211f410b402980521bea017c09700f60e943054029805e1d1402b869304f61c5c14086cb020a03f401480b10e960da43a883170eaa219425785950ea61504403874d075602dc1d0874f07a621aa05bc02f0e8a0414081802906860c544d3836f00b6111c0894057805e1d14014866701de015c06780cd015202ac40383cd121626740ce8939051e053c0f0823901060e9426385170979015e02b818d01de00bc3a280290cce0e8448580cf019a02ac4ce80e1088e05d440640578e9a03bc02b890b0052033c06680b70cce08d44ce4057805203bc06780ab01521d2c1eb8755008202c43a7805707fa256420689470bb20c5c2f285e90c520a6c38b872f04f2074a02bc18d0e961d3c02b89590ea9015e2ec87c500ae147415882dd105d055e46d8144805f00bc3a8405784621d52017c0570df61c5c017874f065200a4058866702ae06043a98325045a09243a682810e96033c06680a901560f44212841f0476093c3aa83fd109e))) (q (q (ReplayFast.packedGroup 6 0x219405c86b7000209b43ca82ab12b61bac04e802f0fa504460fd80bd867a0d04017870480031c1c000828512b5009e0a784a30015000600087350e0e09dc390827d0daa09fc34e826d0f2e1e543c8852105560ab437586b7048a06e404e817300d607dc00182f9080a0ac41f7802702461e34058813910c9000639a870704ee1c8413e86d504fe1a7413687950f2202cc3b88051090202f4000874904de15fc06987c5079a029c0fa82b1055a00fc13a86b6800309b439a80b30ee21e540d3814f029a128c00040bd8ee21204028878d064603640a681a704dd02ce13e827704fe062c0fd80fb0072084c1f681b5084e00f4018400184fa1b5413b8721035606a438387910e6a093c13f869d05d619c43ad832900a2120419182290b36167c3dc853f017a0aac0598111055a000437586b70b120274042823284531c1c13e86d50f221cd413b8721049e09fc34e804104da1e5c3ad82290f7202f415582ad0dd61adc122809d04ea0214158825a8453120402884ed008216043258111045209e4005c0d304c6002c1e6427981fe0ac413a82ad0d6d09d60bb82f884df093c02087ef0e9109b6383879512b60ab403486b684d326bc07488bf0f1908660bb8207043108c60ef851c81f705ec0b58230808f03ec023408981f60222025c0fb009502be07d80ae803703ec00d40f381f603ca01ac0fb0069099e07d82c884b703ec366425981f615d2124c0fb07d1090607d85ce80eb03ec03a423d8d5e030c39040038006249c11dc06b007908e6345806d0dcd08de100817b007108d60fd84c881f703ec3814231806600fc0ae84c6809711f4025402989d200a2115c4e90455041623f8104804f13ac013413389ca04ca066c2d1019908be273838881e30a14078422d885a102a112c42d0625088621683268073111401c4219888600e210bc4410071084e223803882f305e401c417b82f600e20b4c169007105ae0b580388423105401c4207880e00e2101c3a7007108061d1803883f70e8401c41f5883600e20f9c41d0071079620b803883bf106401c41dd873600e20c0c409007105de0bb803880d301a416a811a826f057c0a640fb83021a6c09b81dd0da2060434d827701f61dbc3bf89610f0903ee38e81810d36077436880fb06fe0df4020877f0182062c3c183d712aa17bc2cb88650f0902662c687c501310776140827d026e1a6a07dc0fb030309fc3a382a50f0d04de3a3806d0efd03ee34d877f0f0a01b43a380fb04fa1b4207dc06d0e8e03041be84af04ee1c72043c1a30039015e0f980fa807307d435d808703ba07ec39c814713861c2c020827f00ae00e209ac145029e146c0c6826f05cd021e3d381350e720a6c3854047808e213405a8086826b07743c786a100da1d3c12281f50d76079409b81dd0f1e1a84036874f048a077c36c82770e160be439280c105621e8c09a8180826f07740fa878f0d4201b43a782450d76077c36c870b04ee030439281fb0e72079417c82b1115a166c3dc81370f4507ee385829b0f4d07d60fa870a8317057c007c18b001e00320fac2ad0f4d02660a2809902e107960ee81090396127c24e872883bf077c0f241dd83ba1c2a066c2d5019a046c03441ed86de0dac1a141eb834e05320f2c27d0e9d077e08082810d41060612786a10d0a1e640c081e483bb1e9c15586ee83b7051428d41d981f604640fa810b01c5075e0a2851883ab00f414541d380ee147209bc74f04fa270438588650db102260d6824f008209ac456813710861d2410680890a91012e0d68449049e010406081bd0c5612bc2c280d901ae16342c9831b0c1e14fc2de89910e92012c29d40ab800e003c3c44003800602aa08ac00302290276001809c824b000c09241098006042207ac00301e9038e00180e283a3000c0fd404d800601320e5c00303a9015e0018056838b000c13a41b7800609b20b3c003036d046e00188a68233000c31a411380060d4a07dc003046d033e00183488107000c400407f80060b8a03ec003104901de001881680d3000c41d4043800608e201fc003105900f600187b48067000c041401580060dac1ba806f0216046431a837704121edc0f08069010500361a383ce8017103428a40038226010c01e800d0006002c08d807700fe01f43f9800b000600340b3861f0bfe09fc02080fb007210a4021803f0be205d42e6800d0006002c07d8015019e19a43378033042218440e54167801a002c001807700fe01f43f98429008600f42ff85cd12c2046e1b4838481f70034001800b01f6010c0b3838504fe046c30f402f88c600ba012c9c90049060e23181828383147c012405b80b600920dfc95d004906e622f8024836f1cfc01241b1918e00920d7c98f004906764b78024831b1ccc012418b924a00920c2c8b3004906063e8802482fb229401241758bd200920b8c88100490586238802482bf0c84012415d896a00920acc463037d053e23a8024829b11e401241458966009209fc463060904c623184bc824f118c192411b801a002c00185f500da199c13e811b0cb1047e168851a823719f44b0865e82270034001800b04fa185408082810ca9039e29780e6820b014446040bd817a1892073c5a5055d033e07380cf0ccd039e03b807f00fa003408280e700da1fca082c27b0cc1033e13b8660804b04143a9827f0049) (ReplayFast.packedGroup 6 0xaa43b4804d0d5a091c035816d028e023c05080590bfd01ce1ef83fd0a4e0c2407786fd086e1f9c49f82a90ed217e426a83af075a1ab43df863d0282051c047884f0ab617fc00b80c68063127409c4029808618ba00fc01f0df61c440108713005201ec04081c5127900a600f86fb00ce007c37d870700da1a3413d86f70e020a04362870d00421c4c01485190a3a09cc251807d00c20e940a2834103f204fc1e681c70c3100a600f86fb00521c1c036868d04f61c04140870d00421c4c042803100c201cc28b8079074a027c1a184c706e2010c250407380e60a22049c1f7019101ce03c86f70d8a01cc14583f10eb208841cc8137068611f418381f7020e0322018c07d006200ca042c01f0df60084389808500fa00cc28d8149052102161aa8029003e1bec010871300f2088404284930962027a042c701003e1bec383806d0d1a018413d86f705021b1438683a5035e11f41a08343062e057c1838829089204aa014c01f0df60084389870103f600a4024c4b7098e086c28d40298e0207ec00f86fb0e0e01b4346827b0502008438980c50072084c0ef81f303ca22a40f6834106861d6409f8957033a001c0dd401f8e0200a4024871305aa007c05881f303ca06d4019404983f61c3438882770dee09f4362827f0a0a012405e83171052186430785a30d92198c02b860311ae032202bc1fb048a08d4263848b03fe04c2024c50503f61c1c13b86f704fe1a3413e818b016603ec38486f900720954160825c80531c04386870705d61c4413b86f704fa1b1413f868d0dfa19741f083fd00521c240c584e9010a1c4c27685210126034c06b83cd079e103418b88290c22185c309863d0bfa193411f804900ae05bc0aa4093835a13a41f086fd0cba028c16182c1058a029442b826b09ba095c0558567012502ae23e83e10dfa19743df86050e3e234446b80e6814b148427683fd07c2166c2d0863d0ada17f411f804902420552051c52109da13a41fe86970b36167c2ce863d0ae6193411f804910520bf443e408585aa049412683a50992131c249848b09461f240fc80c90c3207dc2d18759083e0ad428e80d3010900a637e865d01b20eac05780bb0e261ab416a80690df213cc12a802903b60bdc0b34093824200d60d684e904d61a5c12b82c3058a092401a896c810b0ac434b401f846e074a006c2b10d1a014438383e30e1a120418483290e221bf432e826109ca02142248127135e037c3848197001a0f3c05180d30d2e166c3df8605003d0216158868d0e1a1c1c38886fd0cba024c04282270446053a049c05107c6120418483290dfa19743848323075603640a68923034e02fc05a82650b361efc30283b5080203ca042c261056201441f1848103860c2400783170e32024c042814b0065024e2df85c10f8a1efc302871f022e096c1dc84db014a007a011c27d0d8a04ec356827f0d1a09dc37b87110e0e1c3419482d5023605a403b82d705ee008c0ba814502e20c8c4e784c70ff206ec1168093015604b2011c0690d8a1a3402886f70652049c01189af02b2037c0648709030e07dc0d580f503ce1d620b4c1db124e008c06441538a4213b41ef83fd032205fa0a1c52109da17642ee86470c8217ec2868503087a128c249863682771c34383827f100a1a32029c3870286014a099c153058a04ca058c0b9042e084c0f980b08267035c09984130275050611f8503092e090209ec1df0645045e26c83af003f087407940198032007c0e7410b8492096a015c02b0685038e16e81828193032407786eb0472042c071411587c20452085c0c901de1bac11c82770dca070c371865b0de222bc4b0804b02161ba208ac01b12b1043600d85788217010437286c3019203bc0c586eb0de222bc37683ab07ae030406c8865037a16340d385e510ee0532071c27d0d8503460688091081a1464251895308ce10bc4b340c98d161b8c13f899c818b05e40b4803281630804019407f8a32147403f807d044e0502054c179040200e2047c0c9127201f416f82e102da228a038c29b0d4d015e21c808f086d008e0c888d710b6041200ac147002a0d341aa89790b5201bc24e81d0802b00540ec8057022a008c3c5810f01c600b603581d48047051c0388129021a042c2d4802d06ee008c10481e106da02840194057802a082c0e5813d0236045c08781e1036e1e2a00ac0150396015c1ba878b07da02a4455823b024502a602b83750f16081c00a81cb0f2e0fd40a380b103661c4c35483e1095a1cb412780410ed61eb4062827d124e1b84158803d032a02140f7859b04b5015e02b8243007a09140e64057802a072c0a3818700ae0ac401e82cf059601ac3968123016200b438985a9019202a4354862b0b1a1f1434287a104521e2c0c08225079908a61f683cc802b043c00a878a80af015c08482f8802b051c08680150b5107360a3820900de24e42d441b983f6084a0d9c0cb019216a20d5c89904a106a60ef83c8827312c448881f3027105ee0eb818d044105960b282cf05f105ae0e68875036504e602184c4817305ac0bd8032805f080c01c40018e0e010413f827704fa1a7439086d5049e00040d6802f0b1a1f14307826b01a603643c68791130e20a2017c0010e0e09dc390827d0daa09fc34e8791005e1dc40938268805f1c1c13f869d04fa1b5413b87210f22)) (q (ReplayFast.packedGroup 6 0x9ec04280190022004c0ca88bb08fe08c428d851d096e07940f980c50066080c109801f0062235439d81ad05da05aa018c1811301004e008804b010a006423f827b0046010439381ad0462146c28e879b0946103418c846d0c2e162c04887908023008c01b801d0026004448881f309620a8401880b10406013c248401383ca146425b80c5042e081c4c04011806e0074029820303ba01f4009800900221132029c019010a09ec0258023006e007402980c50106089c26340538562084c01c840d03be007c3cd8727125a0f543c8401f88fe11240ca801f0e4623540c08721047a032200fc24f01fa271c0c0873a8033021413d80ef0096008c01b801d0cd61c6c3bb847d0526006433184a30a32146c0f2807d02f2080c15082a3054a084c018801e809700dc00e810100961b3c14086988097021401b801d0202012c10f869c809f02ec019404b806e007408081270096013c14081a90dad013e0d4869e809700dc00e80230096017c14086da8097112423d80a30202066c23d830908920f5418c80ed010202941b285bf0a26014c199403f8cae1b5c01f8688806f008c0668023006e09f406d403f822a1b7a01bc03f04fe09dc0008023028a128c01b82eb020e012c07a872a809711f401d8653003100fe28d807705ae00fc10280370f9a00dc169851b00ee0b5c01f82050e36070c025806901f5012e28d82d7007e008c16980370e3609fc34c866b020e012c0004037804600dc083827d04fe09dc01b832905ee00fc04f804f0db6224c084404f82ea051425f8322806f0ca407c8323018605d4240819505d6141413f8113049e06b40748037021a1a7c07e816b016e0374106804f04ce0a5c03a410d81f20434061411384fe09dc07c80c30d1e04364b0800081f309f413b827f000203e436389610d1d03e613e8069019b027c06682970cc5030e13e80c304ee1b1a061c6d7018609fc34440a3814625c2061c657000202661ee83ab021901a613f810700460264329868900d21a640df847d05aa049400c83a5114101a604c8023020e00040348145030a044c08f89cf0b76198c14b80b080d30ca403486a68133008c08380010132030c07240998002030406d88650076026206dc0f90dbd00ee06084af0076012e0ca804a8187258407c40698d121a6406d80c30d0e01a44e641078046041c3d541098e4e214412786a3020a16043dc825e820f041c13b8726820f09fc00086a3020e22ec08489bf022e0e5c26482ab015d045e13e86db020e22ec13f86a3000204244df8113035a093c42880410eee049c4d7805107c61e6c45f8598822705143fc41098a3a19ec0f2841f022a1e6a083c2d10cc6008c14d87aa81f705d40e0832281f30ab414d86ab00d2198a07ac01d04ee24d2079c8f50bb2240202fc05f0f2103b61d58449061202040d0405f80be1d42064c30902ad022604480c8805b00b406440298052032202bc0570191005600a80c881cf07c4076408f811e0322018c0310191000e00180c8819b07c4066409d813a0322070c1090191037e0ff80c881af07c40ad40d583960322068c1470191033e49380c8818f090c06440438086032205fc87b019101ae03580c88177078c06440b583d20322037c06f019102c624e80c8815f127c064408982320be200cc1ad03f2065430c85970b46161c4328019011101d603a8620814b112405240ab83f603ea052c5db01470204301408d874a01841a1400f83f6003a032c975007100b60bb8207021e00b4094405f80da1a8a023c0c103fa0354490403582021a22017c0cf022608b200fc2530aed003e0628038801b007c011871300421bec0068707005e1a341f1870d0e221bf432e827d04ee1b1437b805100ca1f142f280a3014a0e2c02385670b02170438c8317001e1c2431489af081a03ec01c400f80a20f8c00783cf035a034c02f8035011a03e2023c48107c60c243df86050e3e011a052c05109020f8c184891d067217043df86050e3e045a051c05109020f8c18486fd0cba0fd420084030d5a05dc109838b067217043df86050e3e045c3c080f280cb014424083e306121bf432e85bf00ca0ce41fa840307161ab40bb8212804f13943e286470d9210ac1a881a7004d019624083e3061217643018065008f045c1da400d8e0e00bc34683e300461c4c38884ed0e1a008437d86fd0cba148413e83fd0d8a09dc09d848102a61bdc35680c909ca00340578927048a1c240a88173013a1be416080e102861594301863b008d020627383190bca183c4948090804700bc346801f01021c1c011806d0df5020634680810d8a040413e86fa8103007c19480850d1a1c1c03680810df5027e12280c8810b05140ba813d0a31020613b86f7003e0ca43468127135e06a4384407387560c2424084490632139c068402f84f61c3437b802f04fe1bea017c01f0e0e1c4419482eb00421c4c039802f0df213cc12a82b3010a049c0d48709075608ac040408583b604d41118170805f01cc00f80210e261c1c1848707003e0ca4017840d03be07cc3848323038a0eac1ea8175040605e411782130bce0fd44b2402f8a3a0b7c03e80c5005d01ce00f80210e261c1c184871106520ff41ef806700e610340eb851908f6049c22484e909460f2438483190756259c233408185021b12039c7110e0e008438980730716) (ReplayFast.packedGroup 6 0x70016003413e8277000600240008011023a001434386bd12c2251401d86b503161ae2002c009001a0004001801907c2030413b800b002204740078005002a18ac2ca854105fe15b43af858d0f8a004c020827d002e0aac0018277001a002c0008011023a0064060800f000a0054315876d11b9005e04f80d102ca038404482b1007a096c0638017034900560c3818f018e027c01e80e105f1001600080030032003413b800b002204742498005002a25143d5401589262374002c001000600641f0800d0182003c00282770016004408e801300820ff41558015003613b4290805112c2207c079856f008e19ec0c481930b36159c296875f0215006e001800107fa00641f0800d0182003c00282770016004408e8013008200542768521103e03cc281856f032a06240c9863b0c8a19042cd85670cf604cc2ee875f04b60b0c12c4019801e0034000800b04fa09dc0018009000a1aa435384ed07fa148415586a300321a6400d8493016202bc28185bb0c76190408786470c0e035446c80cf03160ac40cc401b813e038426480cf074a00f200cc009001a1a9c15586a30032000c00286a90a4200041fe84ed001e002c02083df0612022c325812f0926027c07084c11136033a00cc00d001209f445c400f8012003433180710cc6001400787b3001a198c0078277000600040088013023a0b044d580e50e6d004e175824f1255004613b800d00220ab43954011801a0ab400080030012003400883e10d0203943cf801b0429004615686a68017000413e86db0dbe09f400586cf06120024344800d0182000c1f282770d8e093c00286e1055613b429082ad0c3a027c48b800f0d56178c24986630b2e038412f80cf030e031c01e400b84fa09dc363800d0006002400983a50016062c008401384fa003413b86c70012000c000803f01ca0aac156829b0d5602743314011807e0002005c00d04fa002400280bd027e0394155829b013e198c26484c701be02c40984003800a007c008800d000e027c00181fb046a131c05880190262004c03d800b0dbd006600181fb0022001c04f80ab00ca0072009c011000e027c0018235001a07ec26384a3015e02c4249801f000a006418b813f008a26fc02b82110cc60864078400b801e0ab433180210d55000e0088007013e003400f80090046002c07282ad0d5605dc007866300060274016818104061b4c05884c88017001c000801300161ddc1f18051001a09dc393824f000a1eb406080410012009406987e50aae03dc33185650f8a040c145402580460044003809f079e0f3409381f5042200940b084c10ff202c44df40258022053c0ce815d137e024c019400b8046004c008800d000e0004060809f04ee01040028961032a1df438d862b0b1a00943e2864709da009c33180df01720be4158803d014e03fc10188a10015008e009800d000e000406082770082007c191820f039200a40118961032a1c6c01d80d9029a069c0de40298db61b1c04c86ce8047004c006800704ee000402080c1003e083c1eb83230e4e1ddc12789af01b201440f585988023002400280870022007c01180290032039409f40298046003413b8013005200ac3bb871b00760002015c27700221cac0148023003e00344498013020a16043dc800d049e004c00080c104bd00a600f80110dbd008e008800d0002008c012c01f00261eac36f89610ef5008e00280b301ce198a010c03d04e9007600280090346007405581b8803f0024002827d010d006600480050221004e00280090d52008400e800d04fa1a9c009809f001e0ab4331868702ca05dc067802d000600f40c0806b0b7602d4014401380121a9c008c2ab0019003e14d800c800f007400280068013001413f801d000f00840cf4005804600dc00e800500222372002c0090502001c1df832302ea004c002800f006e007400883d30ef601cc36f400f801e002400287ab055a0aac35e808f01a21734065806f0032058c05f81c480330aac068802f00de058c0e2804302da016409180a1021e0e7c1164013806e0152008c2a50045002601b8008800f001c1d28037003a0134033400f806e242a003c023000e00dc026890a8013008c00e82a50d4e01b43ca400780f201ec01b801d0046002428e80071152018c00c4007800a01e40038023006e00741a0898b027d002600780950136004c1a184c70992107c4d3837109620022007c00500f2001c011807b006e007400784c70992128c2498011062e0094454801f008a017a012c02b0141007e03c807b1152018c01a401186820cf402e89a6801f01e40118037003a0a840214007828a06c40be805b02f6035c0214005806e00440fd8049000e003c00281df03ca004c10982e50496025c1418341027e05140124013812a026c1a0813f02f9001601b801103f601240078079000e075c28e80390106025411a83410686269c09f83cd000a09c4075400f806607cc03f8038800f00440fd8049000e004c01981f3001d004e03080a90682077c09f4007802209ec14081fb006e05140a781db02fa063449d81bb01060b9c0e288a9000e084c04681ed0629004601b801d0046012c00880850026070c00cc28305ba0062009c023006e007400980198526198a009c0370022012c11881c305060a2c05680e28023012c0118037003a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1723844 : (runProg 6 (evenMask 217) (s1723844,get4 s1723844 0) p1723844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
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
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h30 h92 h120 h122 h124
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u60 := (R u124 Z3052 124)
  have u128 := (R u124 (R u122 (R u92 Z3091 92) 122) 124)
  have u116 := (R u124 (R u122 (R u92 Z3093 92) 122) 124)
  have u108 := (R u124 (R u122 (R u92 Z3094 92) 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1723844 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1121,Z2346,Z3764⟩,⟨(R u71 Z330 71),(R u124 (R u92 Z1440 92) 124),Z2663,(R Z3935 u126 126)⟩,⟨(R u92 Z580 92),(R u37 (R u1 Z1678 1) 37),(R u30 Z3178 30),(R Z4022 u90 90)⟩,⟨(R u1 Z827 1),(R u37 (R u7 Z1974 7) 37),Z3509,(R Z4115 u106 106)⟩⟩,⟨⟨Z61,(R u71 Z1171 71),Z2421,Z3816⟩,⟨Z386,(R u30 Z1511 30),(R (R Z2804 u114 114) u126 126),Z3953⟩,⟨Z696,Z1799,Z3267,(R Z4041 u106 106)⟩,⟨Z891,(R u120 Z2054 120),Z3578,Z4146⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u120 Z1221 120),(R (R Z2484 u108 108) u128 128),Z3876⟩,⟨Z456,Z1566,(R (R u120 (R Z2907 u116 116) 120) u128 128),(R Z3978 u126 126)⟩,⟨(R u71 Z739 71),(R (R Z1869 u108 108) u116 116),Z3337,Z4065⟩,⟨Z969,Z2191,Z3653,Z969⟩⟩,⟨⟨Z185,Z1341,(R Z2567 u58 58),Z3906⟩,⟨Z519,Z1595,(R u57 Z3010 57),Z3998⟩,⟨Z782,(R u37 Z1910 37),Z3427,Z4090⟩,⟨Z1051,Z2236,Z3713,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1128 u94 94),Z2370,Z3780⟩,⟨(R u7 Z340 7),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2722,Z3940⟩,⟨(R Z620 u5 5),Z1726,Z3231,(R Z4026 u90 90)⟩,⟨Z866,(R u101 (R u71 Z2000 71) 101),Z3550,(R Z4129 u126 126)⟩⟩,⟨⟨(R u65 Z66 65),Z1182,Z2432,Z3830⟩,⟨(R u65 Z415 65),(R u30 Z1516 30),Z2821,Z3959⟩,⟨(R Z702 u94 94),Z1818,Z3317,Z4045⟩,⟨Z919,Z2059,Z3613,(R Z4153 u114 114)⟩⟩,⟨⟨Z156,(R u120 Z1226 120),(R u57 Z2490 57),Z3881⟩,⟨Z467,Z1577,(R (R u120 (R Z2911 u116 116) 120) u128 128),Z3983⟩,⟨(R u71 Z746 71),(R u101 Z1890 101),Z3353,Z4069⟩,⟨Z976,(R (R (R Z2217 u105 105) u108 108) u123 123),Z3665,Z976⟩⟩,⟨⟨Z285,(R Z1364 u28 28),Z2616,Z3913⟩,⟨Z538,Z1604,(R u57 Z3014 57),Z4005⟩,⟨Z791,(R u101 Z1932 101),Z3434,(R Z4100 u126 126)⟩,⟨Z1058,(R u37 Z2278 37),Z3719,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1143 7),Z2388,Z3786⟩,⟨(R u7 Z344 7),(R (R Z1499 u89 89) u125 125),(R (R Z2748 u113 113) u125 125),Z3944⟩,⟨(R Z647 u69 69),Z1735,Z3235,(R (R Z4032 u90 90) u126 126)⟩,⟨Z877,Z2029,Z3566,(R (R Z4134 u106 106) u114 114)⟩⟩,⟨⟨(R u65 Z71 65),(R Z1205 u56 56),Z2439,Z3841⟩,⟨Z440,Z1553,(R u120 Z2834 120),Z3964⟩,⟨(R u7 Z713 7),Z1837,Z3322,Z4052⟩,⟨Z940,Z2126,Z3618,Z4161⟩⟩,⟨⟨Z161,(R u57 Z1244 57),Z2551,Z3886⟩,⟨(R (R Z492 u90 90) u106 106),Z1583,(R u57 Z2922 57),Z3988⟩,⟨Z758,(R u101 Z1896 101),Z3385,(R Z4073 u114 114)⟩,⟨(R Z995 u28 28),(R (R Z2222 u105 105) u123 123),Z3689,(R Z995 u28 28)⟩⟩,⟨⟨Z293,(R u92 Z1373 92),Z2639,(R Z3921 u106 106)⟩,⟨Z547,(R u30 Z1610 30),(R u57 Z3111 57),(R Z4011 u114 114)⟩,⟨Z797,(R u101 Z1937 101),Z3443,(R Z4105 u106 106)⟩,⟨Z1076,(R u101 Z2317 101),Z3733,Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u71 Z1161 71),Z2414,Z3792⟩,⟨(R u71 Z367 71),(R u30 Z1506 30),Z2771,Z3948⟩,⟨Z682,Z1773,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4037⟩,⟨Z882,Z2050,Z3572,Z4140⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z1212 120),Z2458,Z3868⟩,⟨Z452,Z1559,Z2843,Z3972⟩,⟨(R u7 Z723 7),Z1844,Z3327,Z4058⟩,⟨Z961,(R Z2141 u58 58),Z3644,Z961⟩⟩,⟨⟨Z178,(R u57 Z1251 57),(R Z2562 u58 58),Z3900⟩,⟨Z503,Z1590,(R u57 Z2926 57),Z3992⟩,⟨Z776,Z1905,Z3417,Z4080⟩,⟨(R u92 Z1004 92),Z2228,Z3707,(R u92 Z1004 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u124 (R u92 Z1429 92) 124),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3926⟩,⟨(R Z571 u28 28),(R (R Z1656 u94 94) u128 128),(R u57 Z3118 57),(R Z4018 u90 90)⟩,⟨Z802,Z1957,Z3495,Z4109⟩,⟨Z1108,Z2335,Z3759,Z1108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1123 u94 94),Z2348,Z3775⟩,⟨(R u71 (R Z333 u69 69) 71),(R u92 (R Z1441 u90 90) 92),(R (R Z2668 u56 56) u60 60),(R Z3936 u126 126)⟩,⟨(R u92 Z584 92),(R u101 (R u65 Z1692 65) 101),(R Z3179 u58 58),(R Z4023 u90 90)⟩,⟨(R u65 Z849 65),(R u101 (R u71 Z1988 71) 101),Z3510,Z4116⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1172 71),Z2424,Z3820⟩,⟨Z387,(R u30 Z1512 30),Z2806,(R Z3954 u114 114)⟩,⟨(R Z699 u94 94),Z1813,Z3268,Z4042⟩,⟨Z902,Z2055,Z3579,(R Z4147 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1222,(R Z2485 u128 128),Z3878⟩,⟨Z459,Z1571,(R u120 (R Z2908 u116 116) 120),Z3980⟩,⟨(R u71 Z740 71),(R (R Z1870 u108 108) u116 116),Z3338,Z4066⟩,⟨Z970,Z2193,Z3656,Z970⟩⟩,⟨⟨Z186,Z1358,Z2594,Z3908⟩,⟨Z523,Z1597,(R u57 Z3011 57),(R Z3999 u90 90)⟩,⟨Z785,(R u37 Z1911 37),Z3430,(R Z4092 u114 114)⟩,⟨Z1053,Z2238,Z3715,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u7 Z1135 7),(R (R Z2376 u106 106) u126 126),Z3782⟩,⟨(R u7 Z341 7),(R (R (R Z1496 u89 89) u94 94) u125 125),(R u101 Z2729 101),Z3941⟩,⟨Z628,Z1727,Z3232,(R Z4027 u90 90)⟩,⟨Z868,Z2011,Z3559,Z4131⟩⟩,⟨⟨(R u65 Z68 65),Z1187,Z2434,Z3833⟩,⟨(R u65 Z418 65),(R u30 Z1518 30),Z2824,Z3960⟩,⟨(R Z703 u94 94),Z1819,Z3318,(R Z4048 u126 126)⟩,⟨Z922,(R u57 Z2067 57),Z3614,(R (R Z4156 u114 114) u126 126)⟩⟩,⟨⟨Z158,(R u120 Z1227 120),(R u57 Z2493 57),Z3882⟩,⟨Z477,Z1580,(R u57 Z2919 57),Z3984⟩,⟨(R u71 Z748 71),(R u101 Z1891 101),Z3359,(R Z4070 u106 106)⟩,⟨(R Z991 u28 28),(R (R Z2218 u105 105) u108 108),Z3666,(R Z991 u28 28)⟩⟩,⟨⟨Z287,(R Z1365 u28 28),Z2618,Z3915⟩,⟨Z540,Z1606,(R u57 Z3015 57),(R Z4008 u106 106)⟩,⟨Z794,(R u101 Z1933 101),Z3436,Z4101⟩,⟨Z1064,Z2299,Z3721,Z1064⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1146 7),Z2392,Z3787⟩,⟨(R u71 Z364 71),(R u30 Z1501 30),Z2753,Z3945⟩,⟨Z652,(R (R Z1762 u106 106) u114 114),Z3236,(R Z4033 u90 90)⟩,⟨Z878,(R Z2034 u56 56),Z3568,(R Z4135 u106 106)⟩⟩,⟨⟨Z88,(R Z1206 u56 56),Z2444,Z3854⟩,⟨Z443,Z1554,(R u120 Z2837 120),Z3965⟩,⟨(R u7 Z716 7),Z1839,Z3323,Z4053⟩,⟨Z943,Z2132,Z3619,(R Z4167 u126 126)⟩⟩,⟨⟨Z162,(R u57 Z1245 57),Z2553,Z3895⟩,⟨Z493,Z1586,(R u57 Z2923 57),Z3989⟩,⟨Z765,(R u101 Z1898 101),Z3386,Z4074⟩,⟨(R Z996 u28 28),Z2224,Z3690,(R Z996 u28 28)⟩⟩,⟨⟨(R u7 Z305 7),(R u92 Z1375 92),(R (R (R Z2641 u113 113) u116 116) u123 123),(R Z3922 u106 106)⟩,⟨Z548,(R u30 Z1620 30),(R u57 Z3112 57),Z4012⟩,⟨Z798,(R u101 Z1938 101),Z3467,Z4106⟩,⟨Z1103,(R (R Z2325 u105 105) u125 125),Z3746,Z1103⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u71 Z1163 71),Z2415,Z3794⟩,⟨(R u71 Z368 71),(R u30 Z1507 30),(R Z2776 u56 56),Z3949⟩,⟨Z683,Z1787,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4038⟩,⟨Z884,(R u120 Z2051 120),Z3574,(R Z4141 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u120 Z1215 120),Z2460,Z3873⟩,⟨Z453,Z1560,Z2850,Z3973⟩,⟨Z728,Z1851,Z3328,(R Z4059 u114 114)⟩,⟨Z964,(R Z2142 u58 58),Z3645,Z964⟩⟩,⟨⟨Z179,Z1256,(R Z2563 u58 58),Z3901⟩,⟨Z509,Z1591,(R u57 Z2927 57),(R Z3993 u114 114)⟩,⟨Z777,(R u37 Z1906 37),Z3420,(R Z4085 u106 106)⟩,⟨(R u92 Z1010 92),Z2230,Z3708,(R u92 Z1010 92)⟩⟩,⟨⟨(R u71 Z321 71),(R u124 (R u92 Z1430 92) 124),Z2650,(R Z3927 u114 114)⟩,⟨(R Z572 u28 28),(R u37 (R u1 Z1666 1) 37),(R u30 Z3167 30),(R Z4019 u90 90)⟩,⟨Z804,(R u37 (R u7 Z1962 7) 37),Z3500,(R Z4112 u126 126)⟩,⟨Z1109,Z2340,Z3760,Z1109⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1124 u94 94),Z2353,Z3776⟩,⟨Z334,Z1447,(R u37 Z2703 37),Z3938⟩,⟨(R u92 Z586 92),(R u101 (R u65 Z1698 65) 101),Z3211,(R Z4024 u90 90)⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 (R u71 Z1997 71) 101),Z3512,(R Z4120 u114 114)⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1174 71),Z2427,Z3823⟩,⟨(R u1 Z395 1),(R u30 Z1513 30),Z2817,Z3955⟩,⟨Z700,Z1814,Z3274,Z4043⟩,⟨(R (R Z914 u90 90) u114 114),(R u120 Z2056 120),Z3601,Z4148⟩⟩,⟨⟨Z141,(R u120 Z1223 120),(R (R Z2486 u108 108) u128 128),Z3879⟩,⟨Z460,Z1572,(R (R u120 Z2909 120) u128 128),(R Z3981 u90 90)⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),Z3339,Z4067⟩,⟨Z973,Z2194,Z3661,Z973⟩⟩,⟨⟨Z188,(R Z1362 u28 28),Z2606,Z3909⟩,⟨Z526,Z1598,(R u57 Z3012 57),Z4000⟩,⟨Z787,(R u37 Z1913 37),Z3432,Z4094⟩,⟨Z1054,Z2241,Z3716,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u7 Z1137 7),Z2382,Z3783⟩,⟨(R u7 Z342 7),(R (R Z1497 u94 94) u125 125),(R u101 Z2736 101),(R Z3942 u90 90)⟩,⟨Z631,Z1729,Z3233,(R (R Z4028 u90 90) u114 114)⟩,⟨Z873,Z2022,Z3563,(R Z4132 u106 106)⟩⟩,⟨⟨(R u65 Z69 65),Z1193,Z2435,Z3835⟩,⟨(R u65 Z424 65),(R u30 Z1519 30),(R Z2829 u56 56),(R Z3962 u90 90)⟩,⟨(R Z704 u94 94),Z1822,Z3319,Z4049⟩,⟨Z926,(R u57 Z2070 57),Z3615,(R Z4157 u114 114)⟩⟩,⟨⟨Z159,(R u120 Z1228 120),(R u57 Z2497 57),Z3883⟩,⟨(R (R Z489 u90 90) u106 106),Z1581,(R u57 Z2920 57),Z3986⟩,⟨(R u71 Z749 71),(R u101 Z1892 101),Z3382,Z4071⟩,⟨(R Z992 u28 28),(R (R (R Z2219 u105 105) u108 108) u123 123),Z3668,(R Z992 u28 28)⟩⟩,⟨⟨Z288,(R Z1366 u28 28),Z2619,Z3916⟩,⟨Z541,(R u30 Z1608 30),(R u57 Z3106 57),Z4009⟩,⟨Z795,(R u101 Z1934 101),Z3437,Z4102⟩,⟨(R Z1072 u69 69),(R u101 Z2304 101),Z3722,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1148 7),Z2409,Z3789⟩,⟨(R u71 Z365 71),(R u30 Z1504 30),Z2758,Z3946⟩,⟨Z679,(R (R Z1763 u106 106) u114 114),Z3237,Z4034⟩,⟨Z879,(R Z2035 u56 56),Z3569,(R (R Z4138 u106 106) u126 126)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1209,Z2450,Z3861⟩,⟨Z444,Z1557,(R u120 Z2839 120),Z3968⟩,⟨(R u7 Z720 7),Z1842,Z3324,(R Z4056 u106 106)⟩,⟨Z950,(R Z2138 u58 58),Z3620,Z950⟩⟩,⟨⟨Z163,(R u57 Z1248 57),Z2554,Z3896⟩,⟨Z496,Z1588,(R u57 Z2924 57),(R Z3990 u106 106)⟩,⟨Z768,(R u101 Z1901 101),Z3388,(R Z4077 u126 126)⟩,⟨(R u92 Z998 92),Z2225,Z3691,(R u92 Z998 92)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1393 u89 89) u123 123),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3923⟩,⟨(R Z569 u28 28),(R Z1631 u28 28),(R u57 Z3116 57),(R Z4015 u126 126)⟩,⟨Z799,(R u101 Z1939 101),Z3469,Z4107⟩,⟨Z1105,Z2329,Z3756,Z1105⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1167 71),Z2418,Z3795⟩,⟨(R u71 Z369 71),(R u30 Z1509 30),(R u120 Z2783 120),(R Z3951 u106 106)⟩,⟨Z691,Z1788,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4039⟩,⟨Z885,Z2052,Z3575,Z4142⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u120 Z1217 120),Z2461,Z3874⟩,⟨Z454,Z1562,Z2858,(R Z3974 u114 114)⟩,⟨(R u71 Z733 71),(R (R Z1865 u108 108) u116 116),Z3333,Z4060⟩,⟨Z966,(R Z2143 u58 58),Z3651,Z966⟩⟩,⟨⟨Z180,(R u30 Z1293 30),(R Z2565 u58 58),(R Z3903 u90 90)⟩,⟨Z512,Z1592,(R u57 Z2928 57),Z3994⟩,⟨Z778,(R u37 Z1907 37),Z3424,(R Z4086 u106 106)⟩,⟨(R u92 Z1013 92),Z2232,Z3710,(R u92 Z1013 92)⟩⟩,⟨⟨(R u71 Z327 71),(R u124 (R u92 Z1438 92) 124),Z2651,(R Z3928 u114 114)⟩,⟨(R u92 Z575 92),(R u37 (R u1 Z1672 1) 37),Z3172,(R Z4020 u90 90)⟩,⟨Z805,(R u37 (R u7 Z1971 7) 37),Z3505,Z4113⟩,⟨Z1112,Z2341,Z3762,Z1112⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1126 u94 94),Z2359,Z3778⟩,⟨(R u7 Z339 7),Z1487,(R u37 Z2706 37),Z3939⟩,⟨(R u92 Z589 92),Z1712,Z3225,(R (R Z4025 u90 90) u106 106)⟩,⟨Z864,(R u101 (R u71 Z1999 71) 101),Z3515,(R Z4128 u126 126)⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1175 71),Z2430,Z3824⟩,⟨(R u1 Z401 1),(R u30 Z1515 30),Z2819,(R Z3958 u126 126)⟩,⟨(R Z701 u94 94),Z1817,Z3280,(R Z4044 u114 114)⟩,⟨Z917,(R u120 Z2057 120),Z3610,(R Z4151 u126 126)⟩⟩,⟨⟨Z155,(R u120 Z1224 120),(R (R Z2487 u108 108) u128 128),Z3880⟩,⟨Z461,Z1574,(R (R u120 (R Z2910 u116 116) 120) u128 128),Z3982⟩,⟨(R u71 Z745 71),(R u101 Z1889 101),Z3351,Z4068⟩,⟨Z974,Z2214,Z3663,Z974⟩⟩,⟨⟨Z191,(R Z1363 u28 28),Z2615,Z3910⟩,⟨Z535,Z1600,(R u57 Z3013 57),Z4002⟩,⟨Z788,(R u37 Z1915 37),Z3433,(R Z4099 u126 126)⟩,⟨Z1056,Z2276,Z3718,Z1056⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u7 Z1139 7),Z2385,Z3784⟩,⟨(R u7 Z343 7),(R (R (R Z1498 u89 89) u94 94) u125 125),(R u101 Z2742 101),Z3943⟩,⟨Z635,Z1732,Z3234,(R Z4029 u90 90)⟩,⟨Z875,Z2026,Z3564,(R Z4133 u106 106)⟩⟩,⟨⟨(R u65 Z70 65),Z1199,Z2437,Z3840⟩,⟨(R (R Z436 u89 89) u105 105),(R u30 Z1521 30),(R u120 Z2833 120),Z3963⟩,⟨(R u7 Z710 7),Z1831,Z3321,Z4050⟩,⟨Z932,(R u57 Z2074 57),Z3616,(R Z4160 u126 126)⟩⟩,⟨⟨Z160,(R u57 Z1239 57),Z2548,Z3885⟩,⟨(R (R Z490 u90 90) u106 106),Z1582,(R u57 Z2921 57),Z3987⟩,⟨(R u71 Z751 71),(R u101 Z1895 101),Z3384,Z4072⟩,⟨(R Z994 u28 28),(R (R (R Z2220 u105 105) u108 108) u123 123),Z3670,(R Z994 u28 28)⟩⟩,⟨⟨Z290,(R u92 Z1372 92),Z2620,Z3919⟩,⟨Z546,(R u30 Z1609 30),(R u57 Z3110 57),Z4010⟩,⟨Z796,(R u101 Z1936 101),Z3439,Z4103⟩,⟨(R Z1075 u69 69),(R u101 Z2311 101),Z3724,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1149 7),Z2411,Z3791⟩,⟨(R u71 Z366 71),(R u30 Z1505 30),Z2770,Z3947⟩,⟨Z680,Z1765,Z3257,Z4035⟩,⟨Z880,(R u120 Z2049 120),Z3570,(R Z4139 u106 106)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1210,Z2456,Z3866⟩,⟨Z450,Z1558,(R u120 Z2841 120),(R Z3971 u106 106)⟩,⟨(R u7 Z722 7),Z1843,Z3325,Z4057⟩,⟨Z952,(R Z2140 u58 58),Z3632,Z952⟩⟩,⟨⟨Z164,(R u57 Z1250 57),Z2560,Z3899⟩,⟨Z499,Z1589,(R u57 Z2925 57),Z3991⟩,⟨Z771,(R u101 (R Z1904 u69 69) 101),Z3390,Z4078⟩,⟨(R u92 Z1001 92),Z2227,Z3696,(R u92 Z1001 92)⟩⟩,⟨⟨(R u71 Z319 71),(R u124 (R u92 Z1427 92) 124),(R (R Z2643 u113 113) u116 116),Z3924⟩,⟨(R Z570 u28 28),(R u92 Z1637 92),(R u57 Z3117 57),(R Z4017 u90 90)⟩,⟨Z800,(R u101 Z1940 101),Z3488,(R Z4108 u114 114)⟩,⟨Z1106,Z2330,Z3758,Z1106⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u71 Z1169 71),Z2420,Z3801⟩,⟨(R u71 Z370 71),(R u30 Z1510 30),(R u120 Z2795 120),Z3952⟩,⟨Z693,Z1791,(R (R Z3262 u123 123) u128 128),Z4040⟩,⟨Z887,(R u120 Z2053 120),Z3577,(R Z4145 u126 126)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1220,(R (R Z2482 u108 108) u128 128),Z3875⟩,⟨Z455,Z1563,(R (R u120 (R Z2906 u116 116) 120) u128 128),Z3975⟩,⟨(R u71 Z736 71),(R (R Z1868 u108 108) u116 116),Z3335,(R Z4063 u126 126)⟩,⟨Z968,Z2170,Z3652,Z968⟩⟩,⟨⟨Z183,(R (R Z1312 u28 28) u58 58),(R Z2566 u58 58),(R Z3904 u90 90)⟩,⟨Z515,Z1594,(R (R u57 Z2929 57) u58 58),(R Z3997 u126 126)⟩,⟨Z779,(R u37 Z1908 37),Z3425,Z4088⟩,⟨(R Z1019 u116 116),Z2234,Z3712,(R Z1019 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R u124 (R u92 Z1439 92) 124),Z2657,Z3930⟩,⟨(R u92 Z578 92),(R u37 (R u1 Z1677 1) 37),(R u30 Z3174 30),(R Z4021 u90 90)⟩,⟨(R u1 Z814 1),(R u37 (R u7 Z1973 7) 37),Z3508,(R Z4114 u106 106)⟩,⟨Z1118,Z2342,Z3763,Z1118⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1723844 ok1723844)
