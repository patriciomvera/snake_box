import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2369361 : Store4 := (node (node (node (node (node (lf 155653) (lf 16040468655) (lf 68725718556749) (lf 3277089)) (node (lf 10403111059) (lf 1515577) (lf 8707908163813707907236) (lf 3441009)) (node (lf 8117288054694580748428) (lf 55531042054213) (lf 139104127590573) (lf 109963242962996)) (node (lf 55528894275589) (lf 132506252353681) (lf 140754267521214) (lf 55528894275589))) (node (node (lf 11074183301) (lf 62126769446957) (lf 9298167940976811344076) (lf 3473717)) (node (lf 99516071190675) (lf 12416524441) (lf 7584161865) (lf 3416479)) (node (lf 1318945) (lf 2670663) (lf 1958063) (lf 123158187999296)) (node (lf 8412526040113556504708) (lf 990910679573217476) (lf 17249050865) (lf 8412526040113556504708))) (node (node (lf 110511187435657) (lf 132503030833297) (lf 123710025212113) (lf 3227973)) (node (lf 86871620378770) (lf 16980123829) (lf 15906726115) (lf 131951596797976)) (node (lf 123705863954589) (lf 1794253) (lf 9445818463007429755056) (lf 131956428636256)) (node (lf 89464347826477860678565896) (lf 123709622493385) (lf 3449251) (lf 89464347826477860678565896))) (node (node (lf 2214731785) (lf 169328549208100) (lf 15772459235) (lf 3359067)) (node (lf 7969822190145161576596) (lf 12953575599) (lf 68726792429613) (lf 116559507521576)) (node (lf 2885984291) (lf 13758931085) (lf 2056411) (lf 2885984291)) (node (lf 1417261) (lf 14967070931) (lf 3326223) (lf 1417261)))) (node (node (node (lf 1335443) (lf 12819226791) (lf 139103322218715) (lf 3408169)) (node (lf 46730922074131) (lf 31339638497305) (lf 16040927399) (lf 3252619)) (node (lf 4228112411) (lf 11953868503918762827780) (lf 9298226494919463764140) (lf 131953475846196)) (node (lf 99517413499043) (lf 14295916691) (lf 137454927200446) (lf 99517413499043))) (node (node (lf 1122313) (lf 91882494582086001678942224) (lf 9298167940976408625308) (lf 3277119)) (node (lf 99516339658901) (lf 1531963) (lf 16175145189) (lf 3539325)) (node (lf 35736342732825) (lf 57729259970569) (lf 111225898279995991999184944) (lf 116561655005256)) (node (lf 11745435815) (lf 990910679573102740) (lf 17248952513) (lf 11745435815))) (node (node (lf 900812294652559497) (lf 132504104607889) (lf 123710025179297) (lf 3490121)) (node (lf 31337759301641) (lf 12148121757) (lf 15772442795) (lf 98966515908636)) (node (lf 88521223381137) (lf 5436448837) (lf 1859795) (lf 138554572243056)) (node (lf 8560118009301034123428) (lf 123159866671304) (lf 3178761) (lf 8560118009301034123428))) (node (node (lf 5436088337) (lf 1387139475112755220) (lf 15772442787) (lf 3408225)) (node (lf 50031738724379) (lf 1564847) (lf 139104396091627) (lf 131952670539816)) (node (lf 15235080355) (lf 62128917192777) (lf 1711438235534458972) (lf 15235080355)) (node (lf 11068532859376786292772) (lf 1810525) (lf 3227927) (lf 11068532859376786292772)))) (node (node (node (lf 2483134469) (lf 35737416622125) (lf 123709890928845) (lf 3326251)) (node (lf 46731190542357) (lf 4362543145) (lf 130857454583974) (lf 3449251)) (node (lf 10805829783) (lf 125907840344261) (lf 16175194347) (lf 1523770)) (node (lf 125905692598437) (lf 1531274456747122756) (lf 8658067521) (lf 125905692598437))) (node (node (lf 40134926082057) (lf 106114751783081) (lf 15101321375) (lf 3408193)) (node (lf 117110136316053) (lf 9224227823600260169882) (lf 16175145129) (lf 98966247473176)) (node (lf 35736342700049) (lf 119310502125765) (lf 132507192074417) (lf 131954818023496)) (node (lf 1433767) (lf 53332287332377) (lf 3162371) (lf 1433767))) (node (node (lf 112710479126669) (lf 1482931) (lf 141302345441489) (lf 3342667)) (node (lf 84628054252200188107210772) (lf 1135012671697289372) (lf 68726792478821) (lf 1277980)) (node (lf 123705863938193) (lf 5167947789) (lf 1056857) (lf 123705863938193)) (node (lf 8560118009301034107016) (lf 6376104027) (lf 3178765) (lf 8560118009301034107016))) (node (node (lf 11879587985) (lf 12819308711) (lf 1603340847951945796) (lf 3391845)) (node (lf 981886983952621714) (lf 11806492703664705568816) (lf 139104127639725) (lf 105564659515436)) (node (lf 29139809902627) (lf 123709085556937) (lf 1711438235534458972) (lf 29139809902627)) (node (lf 15906218155) (lf 51133398294557) (lf 3490073) (lf 15906218155)))) (node (node (node (lf 10000343173) (lf 35737416605737) (lf 123709890863261) (lf 3326257)) (node (lf 46732801187861) (lf 12416622761) (lf 62129454227497) (lf 3187075)) (node (lf 12819095703) (lf 117111747289221) (lf 16175194287) (lf 138550948364346)) (node (lf 99517413499013) (lf 121510599237843) (lf 8657969249) (lf 99517413499013))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 106390194929471084095471648) (lf 3522881)) (node (lf 1237015) (lf 16980074677) (lf 128108474212521) (lf 116558433779736)) (node (lf 87046200935750735069642768) (lf 8560262142083443753096) (lf 9445818464107210014928) (lf 1867876)) (node (lf 57727649128457) (lf 6510288969) (lf 3252619) (lf 57727649128457))) (node (node (lf 1302673) (lf 1466531) (lf 9445746397716005126304) (lf 3424597)) (node (lf 101715094462613) (lf 35738356244511) (lf 62129722662957) (lf 94569274638376)) (node (lf 123708011454617) (lf 14832771277) (lf 2072827) (lf 123708011454617)) (node (lf 129204227498147) (lf 14967087323) (lf 3211535) (lf 129204227498147))) (node (node (lf 1812111379) (lf 104465954128022) (lf 13134568226422339960868) (lf 3178861)) (node (lf 10478164982626875817996) (lf 106115691389105) (lf 139104396091597) (lf 131952938975276)) (node (lf 55528357437477) (lf 132505178579089) (lf 16846282975) (lf 55528357437477)) (node (lf 4228243495) (lf 53332555767837) (lf 3391773) (lf 4228243495))))) (node (node (node (node (lf 286739) (lf 11745452199) (lf 68725718556701) (lf 3326241)) (node (lf 1220629) (lf 35737953542185) (lf 1044961022799544484) (lf 3457393)) (node (lf 2214846491) (lf 55530236715013) (lf 130307497500845) (lf 1474612)) (node (lf 95119098552483) (lf 1080987069898653896) (lf 140754267390142) (lf 95119098552483))) (node (node (lf 13221666949) (lf 35737416572945) (lf 8265136760400524181660) (lf 3506485)) (node (lf 117108257235091) (lf 101716973658265) (lf 7584161833) (lf 3441021)) (node (lf 35736342749213) (lf 1638599) (lf 1974385) (lf 125357211287616)) (node (lf 1368103) (lf 990910679573217428) (lf 17249050849) (lf 1368103))) (node (node (lf 110512261177481) (lf 106114751733905) (lf 141302345490653) (lf 3342661)) (node (lf 1253401) (lf 12953428125) (lf 16846266603) (lf 138548666662936)) (node (lf 106113677910169) (lf 1925325) (lf 2056419) (lf 138553498501216)) (node (lf 97318121824393) (lf 123709622493337) (lf 3482023) (lf 97318121824393))) (node (node (lf 3288473609) (lf 169328549208084) (lf 15369789603) (lf 3178845)) (node (lf 7969822186296669536392) (lf 12953575583) (lf 59930162339885) (lf 1376296)) (node (lf 11208532131) (lf 15906611405) (lf 2056379) (lf 11208532131)) (node (lf 26941055131661) (lf 14698569883) (lf 3178773) (lf 26941055131661)))) (node (node (node (lf 10872832132) (lf 16040452263) (lf 123709890977949) (lf 3424553)) (node (lf 46732801122323) (lf 3825639465) (lf 130857454813382) (lf 3375481)) (node (lf 4228112407) (lf 11953940561512800755716) (lf 1957999) (lf 138550545711156)) (node (lf 125906229436579) (lf 14698569875) (lf 2105473) (lf 125906229436579))) (node (node (lf 22541666164741) (lf 97318524526761) (lf 1826911) (lf 3326271)) (node (lf 117108525703317) (lf 172627486793770) (lf 15638241481) (lf 3383707)) (node (lf 53328528777241) (lf 99135754527527676485877768) (lf 111225898279995991998988336) (lf 1638472)) (node (lf 11745435815) (lf 1777753) (lf 17248821441) (lf 11745435815))) (node (node (lf 24740957921293) (lf 7084346957107568115856) (lf 141302345474265) (lf 3162443)) (node (lf 18143619751945) (lf 16980025517) (lf 9224444023324234498218) (lf 102265050841116)) (node (lf 106113677893785) (lf 7315529805) (lf 1859763) (lf 106113677893785)) (node (lf 8560081976655523119240) (lf 119311240331416) (lf 3211529) (lf 8560081976655523119240))) (node (node (lf 5436219409) (lf 12416622741) (lf 1876069) (lf 3440993)) (node (lf 10404368998033204142098) (lf 1564831) (lf 132507057873069) (lf 138549740404776)) (node (lf 8338730055520019054755) (lf 12396644407632368042000) (lf 208915800236140) (lf 8338730055520019054755)) (node (lf 11068532859376786292748) (lf 68725987057755) (lf 3277079) (lf 11068532859376786292748)))) (node (node (node (lf 2483200005) (lf 35737416622121) (lf 139103322218709) (lf 3391789)) (node (lf 29138736029701) (lf 4362543129) (lf 130857051930790) (lf 3473785)) (node (lf 12819112095) (lf 125908377215173) (lf 132507192090799) (lf 123157785346106)) (node (lf 99517145063557) (lf 1531274456747122708) (lf 70926889525345) (lf 99517145063557))) (node (node (lf 9740205143287027277828) (lf 132503030849705) (lf 123160269373598) (lf 3440961)) (node (lf 117110136348821) (lf 12953542813) (lf 15638012073) (lf 102264782405656)) (node (lf 53328528744465) (lf 110514274869385) (lf 132507057856689) (lf 138551887888456)) (node (lf 1384489) (lf 5973385289) (lf 3187075) (lf 1384489))) (node (node (lf 112710479093893) (lf 12148170915) (lf 9445746397716005191888) (lf 3178833)) (node (lf 84628054252196339615170568) (lf 1135009372759752860) (lf 59930565189677) (lf 123155772080156)) (node (lf 123708011454621) (lf 7315628109) (lf 860249) (lf 123708011454621)) (node (lf 32438613270563) (lf 6241869851) (lf 3195149) (lf 32438613270563))) (node (node (lf 14027071633) (lf 12819259559) (lf 1603340847951945764) (lf 3424613)) (node (lf 1286173) (lf 11806492703664705568800) (lf 139104396091621) (lf 1409068)) (node (lf 55528088969251) (lf 132505178579145) (lf 17249050861) (lf 55528088969251)) (node (lf 11611185293) (lf 68725718605853) (lf 3522841) (lf 11611185293)))) (node (node (node (lf 11074084997) (lf 26941055115281) (lf 139103053717709) (lf 3375413)) (node (lf 46732801122309) (lf 12416622745) (lf 7047258185) (lf 3219847)) (node (lf 14966579351) (lf 125908377182341) (lf 1958123) (lf 109964048269376)) (node (lf 125906229502117) (lf 119311307530389) (lf 8657969217) (lf 125906229502117))) (node (node (lf 110511187370117) (lf 132503030833321) (lf 106390194929471083827036192) (lf 3547567)) (node (lf 152834129715218) (lf 12550774941) (lf 132506789159081) (lf 1245208)) (node (lf 87046201075363972919820304) (lf 745549) (lf 9445818464107210014896) (lf 1966192)) (node (lf 89464347826477860678582308) (lf 53332287234073) (lf 3326211) (lf 89464347826477860678582308))) (node (node (lf 1433759) (lf 1466515) (lf 9445746397715736690848) (lf 3473749)) (node (lf 119307280507029) (lf 1432179320012783646) (lf 68727060930637) (lf 102265856147496)) (node (lf 123708011454609) (lf 15906513101) (lf 16980599019) (lf 123708011454609)) (node (lf 837765199746654370) (lf 14832853203) (lf 3244303) (lf 837765199746654370))) (node (node (lf 1812127763) (lf 101167016493206) (lf 130307766132901) (lf 3285391)) (node (lf 14832345243) (lf 12953526433) (lf 139104396091565) (lf 138550008840236)) (node (lf 29139809902597) (lf 132506252353737) (lf 16846282943) (lf 29139809902597)) (node (lf 7449600047) (lf 68725987057741) (lf 3522845) (lf 7449600047))))) (node (node (node (node (lf 141839281831940) (lf 12819226795) (lf 105181121531399715726917660) (lf 3211559)) (node (lf 15944596496403) (lf 35737953542169) (lf 1062975421309026468) (lf 3482023)) (node (lf 2214846487) (lf 55531042086981) (lf 139104127393965) (lf 123157382692916)) (node (lf 99517145063587) (lf 1008921229187940496) (lf 1153058959534047422) (lf 99517145063587))) (node (node (lf 13221798021) (lf 62126769446953) (lf 9298167940976811344028) (lf 3522869)) (node (lf 117110136283283) (lf 106115288604825) (lf 62129453998121) (lf 3473789)) (node (lf 35736342749209) (lf 57729796874309) (lf 62129454063665) (lf 131954281152576)) (node (lf 161631296610338) (lf 972894631594852500) (lf 17249050817) (lf 161631296610338))) (node (node (lf 110512261243017) (lf 132504104607913) (lf 123710025212065) (lf 3211591)) (node (lf 13745439023113) (lf 16980123821) (lf 15906726059) (lf 92369446043676)) (node (lf 123705863954585) (lf 1925339) (lf 2056403) (lf 131956697071716)) (node (lf 128104447385737) (lf 119311307448473) (lf 3514795) (lf 128104447385737))) (node (node (lf 5435957257) (lf 1387139475112755220) (lf 1925347) (lf 3277151)) (node (lf 7969822190145161576584) (lf 12819325103) (lf 110016824868412175078228012) (lf 123156577386536)) (node (lf 12013838499) (lf 15906480269) (lf 16846250171) (lf 12013838499)) (node (lf 59926403964965) (lf 16846119067) (lf 3162391) (lf 59926403964965)))) (node (node (node (lf 2483101701) (lf 1450033) (lf 139103053766869) (lf 3457321)) (node (lf 15944596496389) (lf 3825639449) (lf 130857454813350) (lf 3408249)) (node (lf 6375596055) (lf 11953940565911115702276) (lf 201218077835310) (lf 105565599039546)) (node (lf 99517413531813) (lf 119860996235410) (lf 8658067569) (lf 99517413531813))) (node (node (lf 22541666230281) (lf 106114751783085) (lf 192420910940190) (lf 3350935)) (node (lf 99516071190661) (lf 172627486793754) (lf 15638241449) (lf 85772107743256)) (node (lf 35736342732817) (lf 99135754527527676485861384) (lf 111225898279995991730552880) (lf 123158724870216)) (node (lf 1384615) (lf 53332287332425) (lf 141304224686305) (lf 1384615))) (node (node (lf 9887797112474236461060) (lf 8855234388183685070992) (lf 123709890896033) (lf 3195211)) (node (lf 48930482233353) (lf 16980025501) (lf 1941613) (lf 105563585773596)) (node (lf 123705863938201) (lf 6241755205) (lf 1728691) (lf 123705863938201)) (node (lf 8560118005452542083208) (lf 123159866572952) (lf 3227913) (lf 8560118005452542083208))) (node (node (lf 10805715081) (lf 12148056213) (lf 59930430971973) (lf 3490145)) (node (lf 981871590655615122) (lf 1581121) (lf 139104127639781) (lf 98967589650476)) (node (lf 1351717) (lf 12396716465226405969936) (lf 208915800236124) (lf 1351717)) (node (lf 11068532859376786243596) (lf 53332555816989) (lf 3408153) (lf 11068532859376786243596)))) (node (node (node (lf 4630683653) (lf 62125695688745) (lf 123709890928797) (lf 3522861)) (node (lf 46730922074117) (lf 3825541145) (lf 1908841) (lf 3506553)) (node (lf 14966595743) (lf 125907571875973) (lf 1974511) (lf 125356808634426)) (node (lf 125906229469349) (lf 1531272257522401300) (lf 70926889525313) (lf 125906229469349))) (node (node (lf 9740205152083120300036) (lf 132504104607919) (lf 1843297) (lf 3473729)) (node (lf 117110136283269) (lf 12550840493) (lf 132506789388489) (lf 105563317338136)) (node (lf 53330676293657) (lf 119311039013063) (lf 132507057660081) (lf 1736788)) (node (lf 26940786647049) (lf 48933972287513) (lf 3195139) (lf 26940786647049))) (node (node (lf 253969) (lf 12148170899) (lf 8302034753247350751392) (lf 3244369)) (node (lf 84628054252200188107210760) (lf 1564735) (lf 68726792478765) (lf 125354795368476)) (node (lf 106113677861009) (lf 7315496973) (lf 860217) (lf 106113677861009)) (node (lf 58827831877675) (lf 6376087579) (lf 3326221) (lf 58827831877675))) (node (node (lf 14027202705) (lf 12819161239) (lf 13134568226422339960868) (lf 3457381)) (node (lf 18143888236565) (lf 96718788228421268019740704) (lf 132507057823949) (lf 123156845821996)) (node (lf 29140078370853) (lf 132506252353741) (lf 1153060609606910172) (lf 29140078370853)) (node (lf 3288719403) (lf 53332555767885) (lf 3195163) (lf 3288719403)))) (node (node (node (lf 13221568645) (lf 62125695672361) (lf 121510330736797) (lf 3391797)) (node (lf 83418980732527781374738436) (lf 12953526441) (lf 7047258153) (lf 3375485)) (node (lf 14966841503) (lf 954875284611965060) (lf 16040943791) (lf 116561118134336)) (node (lf 125906229436549) (lf 121510330785989) (lf 8657838145) (lf 125906229436549))) (node (node (lf 110512261111941) (lf 106114751766673) (lf 106390194929469984315408416) (lf 3178821)) (node (lf 10268893331) (lf 12953493677) (lf 7315742763) (lf 123155503644696)) (node (lf 88521357631641) (lf 876635) (lf 9445818464107209818288) (lf 2064508)) (node (lf 89464347826474012186542088) (lf 6510288921) (lf 3350935) (lf 89464347826474012186542088))) (node (node (lf 11678236816) (lf 1482805) (lf 9445746396616225063072) (lf 3490133)) (node (lf 6789122479188201341064) (lf 12953575599) (lf 68727060930605) (lf 105564391079976)) (node (lf 7084274890716363292816) (lf 14832738501) (lf 16980599003) (lf 7084274890716363292816)) (node (lf 1053937981860438178) (lf 16846135515) (lf 3260687) (lf 1053937981860438178))) (node (node (lf 10134659219) (lf 104465954029718) (lf 1062977070778040516) (lf 3309935)) (node (lf 14832378013) (lf 9445602264933327044768) (lf 132507057627309) (lf 102266661453876)) (node (lf 55528894308389) (lf 123709085524113) (lf 16040845503) (lf 55528894308389)) (node (lf 11879702695) (lf 53332555702301) (lf 3178785) (lf 11879702695))))) (node (node (node (node (lf 1335429) (lf 16040452267) (lf 123709890978005) (lf 3227943)) (node (lf 29138736029715) (lf 4362543157) (lf 1062977070777794724) (lf 3539313)) (node (lf 4228128799) (lf 55531042021381) (lf 9298240007368015970476) (lf 125356405981236)) (node (lf 125905424130211) (lf 14698586323) (lf 140753462083774) (lf 125905424130211))) (node (node (lf 7231862348606289805445) (lf 62126769446929) (lf 9298154428528259072156) (lf 3359035)) (node (lf 86321931657349) (lf 864792845361676440) (lf 7047028777) (lf 3506557)) (node (lf 53330676293663) (lf 48933166948361) (lf 111225898279995991999184976) (lf 138551351017536)) (node (lf 11342766243) (lf 990909030104334484) (lf 17248952545) (lf 11342766243))) (node (node (lf 756688309946753156) (lf 132503030800529) (lf 123710025179345) (lf 3342663)) (node (lf 18143619768329) (lf 16980123805) (lf 16040943787) (lf 94568469331996)) (node (lf 123708011454623) (lf 15705260236) (lf 2056371) (lf 138553766936676)) (node (lf 6789194545579406164104) (lf 123709622395033) (lf 3547567) (lf 6789194545579406164104))) (node (node (lf 3288604689) (lf 169328347742228) (lf 1859747) (lf 3318163)) (node (lf 7969822190145161560200) (lf 1564859) (lf 132507057873125) (lf 125355600674856)) (node (lf 11476983971) (lf 1712209) (lf 2072701) (lf 11476983971)) (node (lf 11068262641749675245580) (lf 9224371956933029675162) (lf 3211543) (lf 11068262641749675245580)))) (node (node (node (lf 4630585349) (lf 26941189365801) (lf 121510733455517) (lf 3522857)) (node (lf 29139004497941) (lf 35737953443865) (lf 127558517047462) (lf 3424633)) (node (lf 6375858207) (lf 117111747322053) (lf 16175194347) (lf 116560715481146)) (node (lf 95119098552453) (lf 1744981) (lf 8658067553) (lf 95119098552453))) (node (node (lf 40134926016521) (lf 132503030849709) (lf 15101321435) (lf 3375425)) (node (lf 117108257235077) (lf 172627285327898) (lf 16175145161) (lf 92369177608216)) (node (lf 53330676293661) (lf 114912455614661) (lf 111225898279994892218925104) (lf 125357748158536)) (node (lf 1368227) (lf 6510288981) (lf 1157563658807279808) (lf 1368227))) (node (node (lf 86321394720901) (lf 8855301943827497320592) (lf 141302345474209) (lf 3244363)) (node (lf 84626873552489231146975240) (lf 16979959965) (lf 68727060930667) (lf 109961632350236)) (node (lf 106113677893777) (lf 7315497029) (lf 137454121795762) (lf 106113677893777)) (node (lf 8560118009301034123400) (lf 1794139) (lf 3326217) (lf 8560118009301034123400))) (node (node (lf 11879456905) (lf 828761849185206420) (lf 59930162274341) (lf 3514795)) (node (lf 981886983818403986) (lf 35738356162593) (lf 130307900350637) (lf 102266124582956)) (node (lf 24741763391523) (lf 12396716473473078755344) (lf 208915598770268) (lf 24741763391523)) (node (lf 11879686315) (lf 68725718605909) (lf 3424537) (lf 11879686315)))) (node (node (node (lf 4630814725) (lf 62126769446959) (lf 139103322218701) (lf 3178801)) (node (lf 46732801155093) (lf 12953526453) (lf 7584161893) (lf 3539321)) (node (lf 10671579287) (lf 125908377247941) (lf 16175194287) (lf 131953878499386)) (node (lf 125905424130181) (lf 1531274456545656852) (lf 70926889394241) (lf 125905424130181))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 106390194929471084095537184) (lf 3506497)) (node (lf 7822230220957683957892) (lf 12550840477) (lf 132506789388457) (lf 109961363914776)) (node (lf 53330676293649) (lf 119310502125705) (lf 141303419314353) (lf 1835104)) (node (lf 57727112224777) (lf 5973385241) (lf 3227907) (lf 57727112224777))) (node (node (lf 148437157003280) (lf 1532083) (lf 9445746397716005191840) (lf 3391829)) (node (lf 84628054252200188107194376) (lf 35738356244527) (lf 68727060930661) (lf 131951865233436)) (node (lf 123705863905425) (lf 14027432133) (lf 1693423835615526968) (lf 123705863905425)) (node (lf 10994736874783114616866) (lf 1558297154291458074) (lf 3162383) (lf 10994736874783114616866))) (node (node (lf 7674638256168252833928) (lf 104465954128038) (lf 1603338648727093284) (lf 3539301)) (node (lf 10477894764999764770828) (lf 11806492703664302850080) (lf 132507057823917) (lf 125355869110316)) (node (lf 24741763391493) (lf 123709085556881) (lf 17248936127) (lf 24741763391493)) (node (lf 4228259887) (lf 68725987057749) (lf 3277083) (lf 4228259887)))) (node (node (node (lf 11074117765) (lf 35737416605713) (lf 139103053717661) (lf 3424565)) (node (lf 86321931657363) (lf 12953526425) (lf 57731139051561) (lf 3391869)) (node (lf 8191210140627843104918) (lf 1026932878649892996) (lf 16040943791) (lf 1572928)) (node (lf 8412490009117514285188) (lf 121510330785941) (lf 70926084087873) (lf 8412490009117514285188))) (node (node (lf 92919001391241) (lf 132504104607917) (lf 123710025212121) (lf 3195205)) (node (lf 10671562903) (lf 12953493661) (lf 16040960235) (lf 125354526933016)) (node (lf 106113677910173) (lf 181426532859980) (lf 9445818464106941382832) (lf 125359358771296)) (node (lf 89464347826477860678582280) (lf 5973286937) (lf 3416479) (lf 89464347826477860678582280))) (node (node (lf 1140957193) (lf 31339638464533) (lf 1876195) (lf 3539285)) (node (lf 7969714099905612644488) (lf 1581247) (lf 68726792429645) (lf 109962437656616)) (node (lf 2617548835) (lf 15906480325) (lf 2056427) (lf 2617548835)) (node (lf 1053944579064430763) (lf 14832853147) (lf 3293455) (lf 1053944579064430763))) (node (node (lf 10403094675) (lf 104465551376534) (lf 1062977070778040484) (lf 3408241)) (node (lf 14832345237) (lf 1613893) (lf 139104127590605) (lf 105565196386356)) (node (lf 55528894341157) (lf 132505178546321) (lf 140754267521246) (lf 55528894341157)) (node (lf 12819243183) (lf 68725987057693) (lf 3211553) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe823a5c22105e1 0xee439587350626 0xef435d474d8756 0x1cdc1dc872a8e9f) (w 0x1d4e0d681ce8ea3 0x50402e47558962 0x15841a3475782a2 0x1a6430b47598abe)) (q (w 0x1a8430e46178bae 0x1a323aec68d0eb7 0x1d8634f875f8d42 0x1d8e1c082470a7d) (w 0x109a3b2c5c10c3d 0x104c2ba4767868a 0x1dae35086568ed3 0x19d231cc5c70c71))) (q (q (w 0x1dbe310876d8d0a 0x16e42db477188e6 0x1a6c2ec45b7800a 0x16e600280570b6a) (w 0x1a3c3b9c6910c65 0x11623bbc2f30eeb 0x1a8434f47798702 0x15b43bec6310ef7)) (q (w 0x1df4179477f85e6 0x1dfe09a877e8f03 0x1a8a3c1c5c50cb9 0x66c23f47858eca) (w 0x56c02e478789ee 0x5fc1304789828e 0x1e360ba82608f17 0x16f602b85bd0bc1)))) (q (q (q (w 0x1a642e445e18c8e 0x172602b80350bae 0xe8a323c4030ad9 0x188a3c7c0a30712) (w 0x1a842f647918f06 0x189230ec61d0f27 0x1e5e13187958b8e 0x1e6620c840b068d)) (q (w 0xbda3cdc25b0015 0x12b4246479d8252 0xe242a7479f88be 0x1e8e348868e8f43) (w 0x1e961fc812f086d 0x19a23d3c77b0cfd 0x1ea621b869f0d42 0xbda336c66f0cd9))) (q (q (w 0x46406047ab8efa 0x19323d6c27704f6 0x15c19f85d90d36 0x179634c85e48f5f) (w 0x1c823d8c2450a7d 0x1a4433947b38b46 0x1ede1bd845c8f6b 0x72a3dcc75b0c61)) (q (w 0x184a0e5c1910972 0x1a6c2fa46138d42 0x1dd417a45e78bce 0x10f42e0866a8beb) (w 0x1eee1c383a28cd7 0x19fc3dec6a10ce1 0x1efe118805c8cff 0x17ea3afc75f0ce1))))) (q (q (q (q (w 0x170c31045fb8b8e 0x44e089805c8f83 0x19bc35347c383fe 0x6a416e827c8f8b) (w 0x19d4342865a85bb 0x9943b784768cb7 0x1f2616f85808f8f 0x1a923e5c3130905)) (q (w 0x1dd417b46a58d0a 0x1f3e28a85808f9b 0x7323e8c5590ae9 0xd742ba47d3835a) (w 0xbac13c47d586be 0x17e635085f88faf 0x66c3ecc50108fd 0x1f7622f847c8fb7))) (q (q (w 0xe523efc7b905ed 0x6a402e47e18f22 0x73c0b181d08fc7 0xb84171805c83a3) (w 0x16742cd87408fcb 0xdec1e3845c8fcf 0xf541e984388fd3 0xdc61b8845c8873)) (q (w 0x9e23f5c5490745 0x53406f47ed85ce 0x1e6e12c879a81bf 0x1fbe39184f30e49) (w 0x18c42df86570729 0x65413747f185ee 0x1936326833e8fe7 0x11f23fac46308fd)))) (q (q (q (w 0xfa41d347f78626 0x37e1e380de8ff3 0x188c2e2865d072d 0x17163488658872f) (w 0xe5c13347fb8d46 0x8cc29f426787ee 0x129c2ab43978a32 0x11dc3b782608ffb)) (q (w 0x200604b82628fff 0x1a8a09ec13d00b9 0x1e142b548038d22 0x201e2598322900b) (w 0x192e2d9864b067d 0x172404c37f00b9 0x1f3a11ac249046a 0x14543e4480b8ab2))) (q (q (w 0x203e2a18580901b 0x172408c0af0749 0xe1c1d048138466 0x205e05f805c902b) (w 0x206628784650915 0x161a40dc4e90a71 0x8d4171881d8862 0x122a171c5150a7e)) (q (w 0x120a40fc5150646 0x120a410c1970636 0x208e22f83130956 0x178a412c387074d) (w 0x1404e85b10d32 0x454038805c813b 0x178e0cb81cc8b63 0x18a2413c7610ad5)))))) (q (q (q (q (q (w 0x15c16d85dd0cf6 0x4e4018836a9053 0x175c2d985fd0ca6 0x6ec0e081f900ae) (w 0xa9417e45b380d2 0x3b2415c1550486 0x9a2416c07f07be 0x1034412482f812e)) (q (w 0x20c63ae8260904b 0x165c09a87ab0ad5 0x20d63ae82629067 0xcaa41bc3bf0aad) (w 0x155a41cc4a506d2 0xc7241dc58f0772 0x11fc241835f003a 0x20f64108197039a))) (q (q (w 0x187c2e086a30add 0x20fe18a84828b83 0x1a54420c66f0be1 0x21162ab80d11087) (w 0xefc41b884301a5 0x45c07848478062 0x212e41a85569093 0xe52426c1a704ed)) (q (w 0x20c42ab484f812e 0x21463b882609063 0xed4429c03101ad 0x214e0958852876b) (w 0x342424c0811091 0x195a42ac3b1026a 0x19c423b46578f26 0x4a417945bf8b7e)))) (q (q (q (w 0x193e327833e8ce3 0x214a305c7730c15 0x1f343fe47738122 0x12a423f47938522) (w 0xd861b0848490a7 0xe4a305c60b0381 0x1f342ab485787f2 0x21662ce812f0f9b)) (q (w 0x1f3242dc1ad04ed 0x1a642eb485d8b36 0xdb442fc0570ca6 0x170e2e1860c90c3) (w 0xe82431c3af10b1 0x15141e1845d06ae 0x219e2cc884a90cb 0x2162432c15910c9))) (q (q (w 0x21a61de82930442 0x15a435c61d01ad 0xa4c42e45d98bb2 0x171c2f9485d8442) (w 0x17ce34b80d70b8f 0x1d76132875d0aad 0x15aa2f7c6910bdd 0x1f142f8486d89ae)) (q (w 0x19d635286748be3 0x185c02b46a588e2 0x21be0d387ac8c2f 0x15ac438c7a70a5d) (w 0x21d63fd839290e7 0x9a2306c7c10c19 0x19ac3474269850a 0x19ae2cc83690aae))))) (q (q (q (q (w 0x155a3e0c7fb0ad9 0x125c26b87fb904e 0x9e41048112904f 0x1874131411384f6) (w 0x774158461d81ae 0x21e625f853e90ef 0x21ee1d880970c39 0x15b219fc651067d)) (q (w 0xf341d4465187fe 0x1e441c9487d883e 0xb7243fc2630f23 0x145424542dd853a) (w 0x173634485cc9103 0x73a320c6890c81 0x52401f80dd04ea 0xbac174805d048e))) (q (q (w 0x91c02181ce84eb 0x221626381dc9107 0x187c401c8030ad9 0x163c443c2630c3f) (w 0xedc04b87909113 0x25c146826307d2 0x222e22f88808f23 0xc8c01ec03d0bc5)) (q (w 0x117c13b848f0f36 0x9f22f1c4ad035a 0xf64219488d835a 0x9f42a380bf0b06) (w 0x3fc06e488f84ee 0xbf412b81c305a6 0x17405f814304f2 0xb7c415888f0352)))) (q (q (q (w 0xd04212488f854a 0x12d423e44258852 0x12d41ac83848853 0x17428c853b0a7a) (w 0xa2c30f878c9123 0x187c13048938b1e 0x11cc39c461f8b1e 0xb7c39d84dd0bc6)) (q (w 0x141c1a28420912b 0x19641c8489786c6 0x13742b886a30d22 0x741e480e69133) (w 0x20c23f84ab063a 0x225c24282ff04ce 0xe3c212814b03c2 0xfa430f82810ace))) (q (q (w 0x741ae8484803b 0x159c1c781e1112e 0x99e0cb86e2803b 0x99c005489b8f36) (w 0x9e413b80bd02c6 0x99e1f488931136 0xb7c133845f0039 0xfa439b861f0502)) (q (w 0x1b9c26e8472803b 0x1a4433988950dd2 0x224c2c7856d0d46 0x99e1f4861f0502) (w 0x225627084dd0e89 0x187c00e855504cd 0x73200ec3e90e6e 0x12840d6872f008a))))))) (q (q (q (q (q (q (w 0xe4a133c745092a 0x1a84346855704be 0x1a8c34886590d3e 0x15c4152826704bf) (w 0x224c2c788950dce 0x99e0bf816d075e 0x15c2347c8030d1d 0x15b232ec65d0f8a)) (q (w 0x1ba212fc49504be 0x121c17f88990bc6 0x99c14f82df04be 0x224c2c7801d02da) (w 0x225c1f48737075e 0x762b3838f03c2 0x1aea12fc49708e5 0x11f200ec791003a))) (q (q (w 0xe4417f845f095a 0x196444986dd075e 0x13742b886a30d22 0x5fc12f42678b1e) (w 0x1a4433982670e46 0x1c9426e85710d46 0x7841f48897003a 0x159c1c787370b1e)) (q (w 0x97e1758276803b 0x220c2a5823300ba 0x6b4022848d039e 0x125424d871b0a2a) (w 0x1a8c348867308e6 0x138430f85710502 0x1ad436e872302fe 0x11ca133c8930b1e)))) (q (q (q (w 0x1a8c34886730aaa 0x5fc270861f0ae2 0x223c37345558b1e 0x224c0f0825d0aaa) (w 0x15562b385a907d2 0xa0416f80fd05f9 0x1afc122817f0c3e 0x99c2d485550d5e)) (q (w 0x159c1c784250f22 0x741f487371126 0x1d641ec858481fb 0xb8428c84f50842) (w 0x1abc122805d1122 0x10940a7813f0296 0xa7417e413f8b52 0x16a4357824505be))) (q (q (w 0x91614f82fc829f 0x3843cd803b0791 0x3fc05f80dd04f2 0xb7c1228235053e) (w 0x10942d4813f029e 0x159c1c783e91126 0x1e6c05380dc827f 0x2fc13e82790386)) (q (w 0x91c119805d05d6 0xa842f1414f8542 0xfc0e8800a8387 0x9d402e80a7013e) (w 0x12dc0e182e905d6 0x4f40a741c38542 0x1b740e182470466 0x7407e813f0d6a))))) (q (q (q (q (w 0x159c21287371126 0x763c883e9071e 0xb4a07ec3430ecd 0x4f62b187590832) (w 0x17203bc03f00ed 0x53e22d813f8862 0xba40e1c2eb00b9 0x160c2a3885a83a3)) (q (w 0x91612187be8467 0x772133c7910d75 0x2dc12b82b1000e 0x1f416980fd105a) (w 0x1bc07380e501fe 0x10fc2188201029e 0xbf42c185810882 0xb7c14f85ab02b2))) (q (q (w 0x159c12e813c800f 0x159c12e800703c2 0x99c38f81e1071e 0x1f9440e4007803a) (w 0x2de3cc86c4803b 0x396254845f103d 0x109207ec5c104c1 0x37209ec14b02b2)) (q (w 0x2fc3f1414b817a 0x12020a7c27904ee 0x109a100c19108be 0x145429f426781e6) (w 0x13f429e4275895e 0x10861d7873685a7 0x109e1d783b70d79 0x120628a880f1101)))) (q (q (q (w 0x98a25bc67b0bb9 0x18ec31286d10132 0x1b8a2aac56d0d52 0x26444345858946) (w 0x178e28d85808bbb 0x17f62eb86990bf9 0x15a30fc50b0925 0x133429e45fd8bfa)) (q (w 0x196604b88868c4b 0x1d12339c4f7090d 0x25c444467b82fa 0x1a7e28a84908d23) (w 0x1c7a350c4a31095 0xa2c35746bf8586 0x145429e4767851a 0x1efe43a856c8f23))) (q (q (w 0xa7c16f85ab05f9 0x159c1c78425027a 0x1f8e2a382768f8b 0x16ac17e84450465) (w 0x159c1c78425053a 0x1d9c2aa480385be 0x200e3e283e91006 0xedc40ec09710fd)) (q (w 0x1ab404c887e905b 0xedc35d481d903a 0x22041f4881c9103 0x200c2c582fd0502) (w 0x9da3e2c7c505be 0x151c3c4820b05f6 0x1f1422285870b06 0x109416f88030b16)))))) (q (q (q (q (q (w 0x9e2105c567071e 0xbee05f829f04ae 0x10c43eb85470b05 0xb7c14f805d017e) (w 0x1094105822d047a 0x3ba3e2c38f0ace 0x38408f83df00fe 0xbec3e2844b0886)) (q (w 0xa7c16f805d017e 0x159c1c78425027a 0x1fe105823d045a 0x15542c6882d0d81) (w 0x8fc11b807f0ece 0xfa435f871f0416 0x5aa003c0070de6 0x8bc02e407f83b2))) (q (q (w 0x100c2ee40ef8482 0x766231816a827b 0x1f0a105c5a70fd1 0x1aac313407180e2) (w 0x12742518744845b 0xde01b81c6845f 0x15a11bc5b50009 0xdf402e423d896e)) (q (w 0x81e103888485f7 0x982212c4210e69 0x12b41004443850e 0x112e20888648403) (w 0x211a25bc3af0e99 0x12843354555852a 0x17762c688268b6b 0xb8a1d6c3ad0ee5)))) (q (q (q (w 0xa840a742e38b56 0x162dd8004829f 0x15a2ddc5db00ad 0x177c02b45d78bae) (w 0x1aac33083d680af 0x176e342868287af 0x18522efc66f0c91 0x18ec30746158c76)) (q (w 0x175e34c85d68c1f 0x18fa2e9c69b0ba5 0x1a6c11b46278d36 0x18ee34d864c846f) (w 0x181a2f4c6890bd1 0x199c02b46078d12 0x173e31685ce80af 0x180a2eac62d0ba9))) (q (q (w 0x18b430846038c5a 0x186631686188c23 0x12315c62d0c55 0x129c2aa40058c5a) (w 0x16d61dc85b48aab 0xe9a2d9c1070b65 0x15141d2462d8a9a 0xd8c1af83a68c7f)) (q (w 0xef41dc86b68c93 0x1af41df872c8c9b 0xefc35d464d8c9a 0x1d3c39b46618e56) (w 0x146c23284ca8ccf 0x85c26787ae8cd7 0x19be2a283a2842f 0x1a0e39f849d0dc9))))) (q (q (q (q (w 0xc82342c51b0915 0x87429745e18bc2 0x1a6601888388d13 0xd1a34dc21905e1) (w 0x1afe37c86ab89f2 0x1d3601884a50381 0x1d3e016813301ad 0x1d9e24f830108ed)) (q (w 0x1dce39c81790de5 0x1f0e1d8809110ad 0x19fe239867f0a51 0x1b4a3e2c76b0f85) (w 0x3023f4c1350252 0x9dc13d811900fa 0x200e0bc84728233 0x207627f84ed068d))) (q (q (w 0x98a413c7b905e5 0xd5c1a347df8fbe 0x150c2ad855d08fa 0x1be427985410aea) (w 0x15063dc82f086af 0x20b60d180b904fd 0x1340ea864b0ba1 0x16022e8c1ed03d2)) (q (w 0x98241cc2d50a16 0x12ac23e48478f72 0xc4421448578622 0x10a62ed86208623) (w 0x187a303c6070349 0xf441c9461f8346 0x21962d286fe87a3 0x220e2d285a10e49)))) (q (q (q (w 0x1d6c34685570946 0x1f7a442c86504c6 0xb5c17848898372 0x2ec06942138426) (w 0x17ac18580010056 0x62eb823d0c7a 0x223e09282d905e5 0xe541a682130002)) (q (w 0x129c42087830c62 0x21fc311875b093a 0xa541db82631096 0x225611287cc9123) (w 0x226609a88978946 0x168c2d087050e12 0x35a44ec2951137 0x188c01681311082))) (q (q (w 0x221444e82631122 0x2192442c295076e 0xedc44280971136 0xf441eb4865852a) (w 0xe52074c0e907e2 0x7021a6c393069a 0x14a21e8c02b002e 0x7e40fd81bb08de)) (q (w 0xedc44b43d7842a 0x17d42ab43f1852a 0x1b422fac4a3044a 0x14043a24885859a) (w 0x226e3e188849123 0x4d406b81b905ed 0x1a542ab84a31106 0x197c3c186390b8e)))))))) (q (q (q (q (q (q (q (w 0x197e14a83b71136 0x16cc23781e509c9 0x143415785290a5a 0x19f4202833d07a6) (w 0x175c02b86630cf2 0x4a4178822505ae 0xe4c1ca834d07e2 0x18e4345822d044a)) (q (w 0x1a5c34985db0c1e 0xedc14a84a30aae 0xb2c16686c680af 0xb6409285f4867b) (w 0xedc02b83d3852a 0x168c2d0874080af 0x1dac02b87b287e3 0x128c2ab868d0b4a))) (q (q (w 0xa541db865f07e2 0x220c11182f6880b 0x18dc34a85570946 0xedc099874f1082) (w 0x4c42f94133852a 0x169425187b30aae 0x1014016813307e2 0x4ce4328295076e)) (q (w 0x1b32202c0911109 0x6f2237c2c1059a 0x101409944e58062 0x49c2fa413390ca) (w 0x1ab2202c29105b2 0x1dac1c983f9059a 0x1e5413186b10d1a 0xa4425185570d2e)))) (q (q (q (w 0x17ce30385ba8a1b 0x1762286c50d0d69 0x1f340b88237026e 0x110c045809b0426) (w 0x1ab428682cd0d62 0x18e43ca840510c6 0x89425185570d2e 0x109c35e86c10522)) (q (w 0x16942d185a10d6a 0x101609782f28137 0x1c5a04dc1330135 0x168c2d087131132) (w 0x4ce3598295076e 0x1436016813101ad 0x1c322fac17308e5 0x26e04d81330b4a))) (q (q (w 0x1bc2099c7e90f99 0x15fa303c21d044a 0x4ac1fc84370856 0x19b421a813308de) (w 0x15641db85570d2a 0x143402b465f859a 0x1a343b586970b8e 0xedc14a84a30aae)) (q (w 0x14a4285865f0e3e 0xb0416584cd0c0e 0x156434985db0aea 0xedc14a84a30aae) (w 0x1414278834680af 0x10bc16a869b0dda 0xd9c28584590b02 0x200429785290e0a))))) (q (q (q (q (w 0x1f3232fc4cd044a 0x128c14a8225026a 0x19e640086fe8cc7 0xb1c40087c30d91) (w 0x1dac33186798cf2 0x155c34b87950d1a 0x19f614a83b70946 0x874294850b0f91)) (q (w 0x197c37f82c50dda 0x197e2ba8801099a 0x1e5431c80570cfa 0x155c34985db0d2e) (w 0x15641db82950946 0x19f6331846e80af 0x1b2416386630dfd 0x8da331c3b70cfa))) (q (q (w 0x32c2ec81c102de 0x84c33ec7cd0262 0x11bc19e860707a6 0x183c31c82c10596) (w 0xa5425185570d2e 0x22404a86630cbe 0x156402b80970122 0x176c34b87950c72)) (q (w 0xa5425185570d26 0x1f0c19e4057876e 0x1dac16681330432 0xedc14a85570d1a) (w 0x1f0c2374133886a 0x155c346876b0266 0x1f3a099c3b7052a 0xcf436b869b05aa)))) (q (q (q (w 0x1afa19ec2cd0ab2 0x1bd42748583085e 0xbdc16a82190df2 0x156419e81290ce2) (w 0x200c391465f8596 0x197c39286f109e6 0x1a3431c87bd0266 0xa541db85570d2e)) (q (w 0x15d426682cb0582 0x13cc36a41338ab2 0x1f14318465f8dae 0x8641ab86f68cc7) (w 0x13cc37b4357841a 0x75432546718df2 0x6dc185863d03d2 0x3a41a680d70056))) (q (q (w 0x18cc309876b0bde 0xbdc3f8862f0c62 0xa541db812906ae 0x19c42538495099a) (w 0x1fbc2ac8575093a 0xb34099849d0cbe 0x15642ba82c10596 0xac1a885d081d3)) (q (w 0x7040f684770252 0xf3c10c81790f9a 0x13e427d83470dda 0x1434384870709d2) (w 0x183c30a84cd1002 0x1ef434b87950b8e 0xedc14a85570d1a 0x6de1bd84588267)))))) (q (q (q (q (q (w 0x1c143b3842f0e02 0x1c1c376867902f2 0x13cc27d83470266 0x1ef43b584e909f2) (w 0x1e5440087090d1a 0xa541db85570d2e 0x15c07485590aea 0x4ce27d889081d3)) (q (w 0xd5e38484f30e0d 0x15d439c84f30e75 0x15c074849d0ab2 0xcf619e846e81d3) (w 0x1a6c10c82d90cf9 0xb3c37f86ed0426 0x183c19e86c9058e 0xedc2ab86970c72))) (q (q (w 0x2240488097052a 0xb3432f433d812a 0xd5c2ba43cf8aea 0x24419e849d079e) (w 0x15c2ac80e9012e 0x3a61ba845880af 0x1b2c19ec1290f99 0xb2c166870d0c0e)) (q (w 0xd5e25182950582 0x1bf41e7c0971095 0xa541db84a306ae 0x1b2c10c833c86af) (w 0xb2c166870d0dde 0x15d219ec2950582 0x5f4417446f89e6 0xcf434b86fd0f2a)))) (q (q (q (w 0x11bc38a849d0aae 0xa541db83570e2e 0x1aec04d80570ab2 0x1ec15740578e6a) (w 0xcf604480d30137 0x57e0e0815f037d 0x15c39e43578b6e 0x79c1aa804c80af)) (q (w 0x5be0b781d303d2 0x1b8a0f3c2210db1 0xfbc3d7405780ae 0x15ac2b684db099e) (w 0x18e43bd821306ab 0x1f3434b868d0262 0xa541db855707a6 0x12ac23f43d3844a))) (q (q (w 0xc2c1ca447f88be 0xf461e8830a8ba3 0x1746325863d0ba1 0x18be20084db0ad1) (w 0x1bc432fc2c90d99 0xac1db85d08cf3 0xafc15e86c68ba3 0x1ab61df87288cfb)) (q (w 0x194c018836f0655 0xb642eb80010bc2 0xa5428682ab072a 0xb2437a4001876e) (w 0xb2437c436f8da6 0x4c417b450d8dae 0x1bfa111c2230bc3 0x1a5c3ca880107a6))))) (q (q (q (q (w 0x1ac614a83b70aae 0x1fea35ec171046d 0x123235fc3b7052a 0x12bc366c467035e) (w 0x1dec2b580568dab 0xa541db85570d1a 0x1bc4201865e8df3 0x1dec2b683d309ba)) (q (w 0xa541db85570d1a 0x6116800087a7 0x404480eb055d 0x8f425e84d10bee) (w 0x100c11680018f5e 0x223c20083ef07ee 0x18e434582230426 0x1a343b586970b8e))) (q (q (w 0xedc2ab86950bbe 0x1be433c83d3052a 0x1eba1e9c0570806 0x88c25ec213111e) (w 0xedc2ab86970c72 0xed42e845f7852a 0x17461db829501ae 0x22404a816f0b6d)) (q (w 0x16f409d820f0ba2 0xcfc30185d50c9e 0x40e08182ac82df 0xaaa107c5d1020e) (w 0x16dc0e982af0212 0x193c1078089012a 0x5dc19e80048213 0x86c0af81c103ca)))) (q (q (q (w 0xcfc084816f005a 0xf4c27084d50bee 0x100c1fb83ef0802 0x183c30a868b045a) (w 0x1a343b586970b8e 0x1be414a83b70aae 0x1dec02b856d00ae 0xa541db85570d1a)) (q (w 0x155408283b4800b 0x18f409d830b052a 0x18ec32585d10bfe 0x4ec08280d2841f) (w 0xa542e8820f0056 0xe541db863b0bfe 0x138433e413b876e 0x1a343bd86470d7e))) (q (q (w 0x83e14a83b70aae 0x7940bb809b0b6d 0xb40af81c101a6 0x193c2e8813b00ce) (w 0x171c307868b045a 0x155c346876b0d2e 0x1354033c3b7052a 0xfdc1f784010cfa)) (q (w 0x1dec32386bf05da 0xa541db85570d1a 0x190c185409b841e 0x1dac04d839281a7) (w 0xa541db85570d1a 0x426084816e8137 0x424016821b06ad 0x1354084c2950c9e))))))) (q (q (q (q (q (q (w 0xfdc1f784010cfa 0x183c30a868b045a 0xbb43b586970b8e 0x155c346877b0c8e) (w 0x2540448295076e 0x1afc107809b0ada 0x155c346877b000a 0x1cd414a8057076e)) (q (w 0xb6408182f2800b 0x41408684368137 0x1600286ba8207 0x88c109888f0001) (w 0x1bfc1fb83ef0802 0x2004323856d0ad6 0x1e543b5877b0bbe 0x1a5411686390b8e))) (q (q (w 0x155c34586970d1a 0x1cd414a83b70d62 0x41616186ec8003 0x19c04480950211) (w 0x1a2c11684e109aa 0x1a5c2e3860f0c2a 0xfdc2b586470ed6 0x1dec2b6840107de)) (q (w 0xa541db85570d1a 0x191c40086c9020a 0x1a5c34687950ef6 0xbb414a83b70aae) (w 0x602b80050002 0x1cd2002c4cf0ad5 0xe52000c6bb0002 0x6fc01880cb07a2)))) (q (q (q (w 0x49431e87af03f2 0x13843e682f10c96 0xb24377821909aa 0x100c1f784010d96) (w 0x183c02b856d0ad6 0x88c346877b0ed6 0x155c34b86390e1a 0x1acc14a870f076e)) (q (w 0x191c36540678002 0x1dec02b8067057e 0x1c3c1db85570d1a 0x19e00086b3052a) (w 0x19c37e82951001 0xa542ab86970f2a 0x438786b3076e 0xe441a4836c8003))) (q (q (w 0x19e09a83f7087a 0x1cda082c45f0f0d 0x217c03341098b4e 0x1cea033c223111e) (w 0x7f4125410d8212 0x123429c853b0702 0x19a09dc45f0a2a 0x171435486390426)) (q (w 0x15b4353866d0d46 0x1b4415f871f07ee 0x15b435185c50f86 0x19e1db829507ee) (w 0x4120afc49d0e71 0x10bc1a3416f892a 0x13d4273872b036e 0x4ee24a87370276))))) (q (q (q (q (w 0x128c253810d02de 0x128c033873b02be 0x57e02b8001094e 0x24420188750c8d) (w 0xb8a0bbc3b702df 0x1b5c36781b786f6 0x57c15f81770da6 0x128c253849500ce)) (q (w 0x1cd435d80570002 0xbfc266847c80cf 0x1e0c351884f0ad6 0x117c13186230eca) (w 0xedc3848745012e 0x14e41bd872a82bf 0x1cdc09d84f70a2a 0x4ee39c84950212))) (q (q (w 0x1c0c0bbc3f70d21 0x129c0af813b03cb 0x12742518295092a 0x1cdc0db80e48277) (w 0x79439c813b092a 0x127424a829502be 0x19c39a86bb0946 0x153a000c00100ae)) (q (w 0x1c4202bc38b04aa 0xfdc3bf40018002 0x4ee112879c80cf 0x57e26e821d10e5) (w 0xa3c04881290769 0x7962708802836f 0x7f62b5878504c1 0x149a107c4d702fa)))) (q (q (q (w 0x14a210dc56b0f4e 0x147c2c0424b8f4e 0xd5e3d58570867b 0x906120837905a5) (w 0xcc18486270b95 0xc9c00783bd075e 0x94414d827a85a7 0xe2e269880286f3)) (q (w 0x9dc13c81b1102d 0x35a1dac29f0fca 0x115a046c02b011a 0xbea1e8c407085e) (w 0xbee22b845d0862 0x1f1a011c023063d 0x1f8413243d382fa 0xf4e14483d289a7))) (q (q (w 0x77228fc2471025 0x3c269416782ce 0x5c427400d801a 0x17b43ad876b04ca) (w 0x36049800d01ae 0x200200bc20302cd 0x59e14282f30f72 0x18d2293c77d0ad5)) (q (w 0xa1443d45558bb6 0xee442c45cb826a 0x17562ac846e8ba3 0x123a2fbc60b05ed) (w 0xa64437460388be 0x25c1e9425384a6 0x11c432d839087a7 0x18ee26c85288c17)))))) (q (q (q (q (q (w 0x14b2325c7b904c5 0x153a252c369094a 0x1554295465b88ca 0x203c24942f585ea) (w 0x9fa295c5150b4e 0x7322aac259035e 0x98200cc0190042 0x1ea42b6465f8f2a)) (q (w 0x85e10b856a8cf3 0x11f40b682ff09a5 0xf4a269c45f08fe 0x21c42b843d38602) (w 0x20c1f483a28cfb 0x4a443582688d23 0x9ea134c285011e 0xfac32746b18172))) (q (q (w 0x1ace2b6856b06a6 0xea235fc3eb0ad9 0x25411b46c98156 0xfdc21b40898112) (w 0x1a442b640958762 0x165c17b43b184c6 0x13542b54437826a 0x31c413826289ab)) (q (w 0x14c400e40c5818a 0x4fa00ec249046a 0x31e29e85870702 0x14542bf811d0b01) (w 0x926254888a827f 0x14c613a813f1011 0x1a4628784650919 0x1f72082c4a90209)))) (q (q (q (w 0x168440546cb8952 0x1be615087d28de3 0xb8629082e10b01 0x15b237fc75f08e5) (w 0x23c44343f387e6 0x1c061ff858f051a 0x1f9402e80bf04f9 0x8c615282430462)) (q (w 0x1eda268c4d10ad5 0xd941b047078782 0xc41dd80d686c3 0x89414182f08777) (w 0xcde19b83228e1b 0x61e0cb81870015 0x7320cbc3ff0cf1 0xf4a387c1c900de))) (q (q (w 0xfdc2b643d3893e 0x9640d7827a893f 0x10bc2b085828e2b 0x2ac1e283a88e9f) (w 0x45e08b80c08157 0xeee09a828f0775 0x14e05380530201 0xaac0b081f50b71)) (q (w 0x191a0fac13705de 0x29400542ef8ef6 0x1c7c11086f28b73 0x197632e83928ebf) (w 0x45a3b3c7a70ad1 0x6b413d40818102 0xe2403e83a6822f 0x1dfe12c884c80fb))))) (q (q (q (q (w 0x73a3c2c25910dd 0x9da3c3c1c90036 0x93a3cec1a905d2 0x1dfa127c1c90e1e) (w 0xd7418f470f85aa 0x15c23d4c3a50746 0xbfc1f484710cea 0x15b233ac3a50746)) (q (w 0x64c00547ab8ef6 0x15341374185830a 0x1bca3d9c389030a 0x3023dbc6d10586) (w 0xe342a747b984b6 0x158c17385808f8f 0x1ace26886b28fa7 0x180a3c2c0090f09))) (q (q (w 0x12e401e4603895a 0x63e0c78036807b 0xda25cc25704ed 0x6b430140378486) (w 0x4ee147813a8487 0x19662cb83f70cb1 0x606181818108ed 0x2b43f4c19304dd)) (q (w 0x183630682608fdf 0x19aa342c4650d09 0x4cc338466b8abe 0x19c627986ca8267) (w 0x215a188c4f50621 0x117c42946cb88be 0x63e11c818e8fe3 0x20f2111c28f0445)))) (q (q (q (w 0x24129403d807a 0x7629b801c84a7 0xf5a033c59700cd 0x169c06343d78932) (w 0x31606480c4818f 0x85a064c4ab09a5 0xa144004217844e 0x85e2ca821689a7)) (q (w 0x13162b284c50561 0x9e229bc5fd0271 0x139c1a34565853e 0x1fee1f587ae8bfb) (w 0xfee26f83fb0ae1 0x137e11e85eb0175 0x14ea2f5c3b30ff9 0x11ca1adc53f06b6))) (q (q (w 0x202e25188098f6a 0xc0c11b86050349 0x6f423c85f5042a 0x1a3430787bd0e9a) (w 0x128c01888370d2e 0x85604b8392834b 0xc0e374867b0e11 0x9da023c06f008d)) (q (w 0x1be0d7855501b2 0x15aa06cc8090d45 0x211c17b44798d46 0x181610f87ae8beb) (w 0x16ea33dc219086d 0x9ea019c0330b9a 0xa6c13745cd817a 0xe24005470984a2))))))))) (q (q (q (q (q (q (q (q (w 0x20260c5819d0e9b 0x1a32407c22505e1 0x75c157481385de 0x4dc11382f683af) (w 0x205e09a885c844f 0x103e20e840f068d 0x209e39c85010de5 0x4cc37d84f70e91)) (q (w 0x13de0be865e8267 0xa24047864b0275 0x183630681c08513 0x1ec07585e70175) (w 0x136424c880281d7 0x1cd41e987388bcf 0x1dc413243d38e56 0x5f424c84d70cbf))) (q (q (w 0xe8c3ea8022905f 0xbfc43e40238742 0x25c1428854907b 0x5f426b8472850b) (w 0x1e863cd87a0908f 0xbc2328c5970ca1 0x176c319852d1072 0xec2426c6210eca)) (q (w 0x1e5a1d8c75b0ef6 0x19d633a86a90106 0x1e5e3a182c50de9 0x214e08581f70b91) (w 0xbda42ac5150919 0x18322cfc1350b3e 0x167a42bc1750432 0xfdc43f485d8442)))) (q (q (q (w 0x2196393871d012e 0x1a8c435c59510d9 0x5f424e875c90db 0x25c2cd86a08ebb) (w 0x86425187cc8d43 0x1fdc33888270e76 0x11ac255845f0626 0x5f424e883090df)) (q (w 0x21bc43ac73910e3 0x1c7c39b859d026a 0x21be37180c30cce 0x92439d82250f25) (w 0x4d42ce83230e56 0x129c25187308f27 0x30c326879290f7 0x20f243ec7370e3e))) (q (q (w 0x1d7423b86cf0106 0x1cc4397828902fa 0x8bc2ab868d0f7a 0x11da367c0c30c9a) (w 0x1d1418186d7107a 0xeec041808f112a 0x1a342e387bd0d9e 0x97411785570d2e)) (q (w 0x4d42ce80c30c9a 0xc0e438872e845f 0xb5418187770ff9 0x167409a822f0de2) (w 0x21f438f80c30c9a 0x215c37a422f90de 0xc413486d3059e 0x1c84396868302fa))))) (q (q (q (q (w 0x193443e822f0e7e 0x8be371886f0186 0x1fdc0b684cd03f9 0x7f6255845f1046) (w 0x17d411282190265 0x208c3fb816d03fa 0x1e4c23584ab08be 0x1c7c1de859d026a)) (q (w 0x1a342ab41338e6e 0x16741de887484d3 0x20c2181c1330e6e 0x163c0be849d077a) (w 0xc0c39387230e42 0x4ce371822f0266 0xbdc0fb810b0b79 0x222442540c5818a))) (q (q (w 0x16741de80970b96 0x20c2117c735026a 0x4cc117430382fa 0x31419480d2845f) (w 0x1e0c0318285109e 0x188c1fa82f71082 0x21fc2e5884b0c96 0x25c2ce846b1002)) (q (w 0x31609a83bd001a 0x2e437484971089 0x95c17387ed0de2 0x18c24d85c881a7) (w 0xb642e5884b03ee 0x34c36d81670fbe 0x3437580c50dce 0x8bc37080970cb2)))) (q (q (q (w 0x974153859d026a 0x3161de81330186 0x19c439284a310cd 0x188c3c1884f05fe) (w 0x34e04b83bd1002 0x11cc1f484cd0ae9 0x18843c1876d042a 0x1d74132858b0c46)) (q (w 0x34c391817d093a 0x219404b83bd0ab2 0xef4062871d0dba 0x14e2062c7370266) (w 0x1eb2069c515095e 0x6c0234133835e 0x12d419c882304ea 0x17ca023c31306f6))) (q (q (w 0x32c0b881bf03f2 0x212c1118261020e 0x1e54307870d0f9a 0x128c2ab86970c72) (w 0x1d22065c2250b36 0x11a0b3c5a30b4e 0x11e39a873b0782 0x92439d41bf82ce)) (q (w 0x6fe0df82158646 0xba413a85b108a5 0x104c378837b0e0e 0x1cf439a873b0782) (w 0x215c379422f82ce 0x129c018876909f6 0x156439583d30e76 0x59c0df822f0e7a)))))) (q (q (q (q (q (w 0x6fe06580c50186 0x9760be849d10a1 0x11c0698739099a 0x11e39d837b0b4e) (w 0x1ff439c84f70d2d 0x1644023872b042a 0x31406180cb037e 0x34c21786aa8197)) (q (w 0x14541bd881b0afe 0x1cf439d8559095e 0x32c350816782ce 0x8541e941bf818a) (w 0x1a841c781bf04eb 0x169c39d41bf8196 0xeee1bd80d2854f 0x9d415383d38e76))) (q (q (w 0x1d94351856b099a 0x1a840df85911002 0x32e06280cb071e 0x1c7a0dfc4a71095) (w 0x3342fa40cb8196 0xb3c379817510ae 0x894144873d0da2 0x154c2a883b7045e)) (q (w 0x1ce2117c3bf0e56 0x1cd402381fd041e 0x8bc2a883b70186 0xefc39580c50196) (w 0x11e371871f0196 0xc341f4834f0ad1 0x32e163873c818b 0x13fc0418825068d)))) (q (q (q (w 0x5b43fb826509da 0xc4c22f88230956 0x16642ab86970f2a 0x19c439d422f8946) (w 0x1cdc11782758626 0x1e3404786c6845f 0xa263e8850104c6 0xd1c153c51b0f91)) (q (w 0x1e54144841b081a 0x16942cc85570d2e 0x13fc3e842898946 0x11c1448214861b) (w 0x1cf439b83bd045e 0x1cea117c0470196 0x23c378875d0b32 0xef4368873905be))) (q (q (w 0x1bc2144c047058e 0x179c3cb434f85be 0x9943a086210eda 0xb7c047817d0de2) (w 0xb1c14486d30e7e 0x16641814289808e 0xc0e3a3849d077a 0x1d221dfc5a91019)) (q (w 0xa243a183bf0606 0x312117c047045e 0xbfc32283a90c4e 0xda434c832d0642) (w 0x30c39583cd0062 0x11ac41a80830126 0x1a542ef868d0ef6 0x163c1de84a30aae))))) (q (q (q (q (w 0x24e117858f03fa 0x3162c781fd0429 0x312144c317068d 0x24e39b822f0126) (w 0x1a343de88470e71 0xef404984a30aae 0x1cea062c22f0b1e 0x11c0628303877e)) (q (w 0x1d042c6820e818b 0x11c062873f077e 0x24e39a8093045e 0x21ec23e84f5068d) (w 0x20c3fc40c5892a 0x1e542a282630ada 0x8be346877b0d2e 0xa242a180c50aae))) (q (q (w 0x163c1de855f0ac2 0x1cf439b858f03fa 0x1cf2196c0930ab2 0x24e04983f58ab2) (w 0x106e1de858f10e9 0x13de253849d0e5d 0x1db40f282c30de9 0x1a0c0be82610c42)) (q (w 0x11c049841b0e7e 0x1c0439b42c3865a 0x1cd416180930da2 0x5dc06580468127) (w 0x163442540cb8126 0x1cda161c4a302ef 0xfe443f40cb8196 0x24c1db80970da2)))) (q (q (q (w 0x195c1d640938196 0x24c39b40cb8f86 0xcb61db83ce8127 0xc321d6c40310fd) (w 0x146c1a3430d882e 0x16ac16f87c90e9e 0x106e2d5830d079f 0x197a27dc3f50e7a)) (q (w 0x1da436884cd011e 0x15462ac85ab058e 0x1db42f382c50de5 0x1cd404b82650c42) (w 0xc0c0be849d0aa2 0x13ec39e85590e72 0x17227dc093008e 0xf041b845518362))) (q (q (w 0xddc02e45538822 0x3c22b4c41108ba 0x17402881010566 0x124a028c3890736) (w 0x15e41bb83230aa2 0x115c22e83710862 0x1e242b442b38a86 0xe9c02886d086e3)) (q (w 0x1cac0df8083011e 0xdc41d583c10892 0x10c429083170b1a 0x16041e783030e6a) (w 0xb7c2d5874f0b06 0xedc161830280a3 0x11c0498051012e 0x104439a405189f6))))))) (q (q (q (q (q (q (w 0x14400383cf037f 0x11c04984fb05da 0x39443d817680a3 0xeac1e08083042a) (w 0x39614483a1074e 0xf2c2c683110e75 0x1b440a982b30002 0x1cd404b83b7075a)) (q (w 0x24c2d580c301ca 0xd1c2a28543008e 0x1442b185610abe 0x1c0df40e589f6) (w 0x11c176834701ca 0x15842af84fb0126 0x135c0d2405180a2 0x5de2af82a681cb))) (q (q (w 0xb8c239801d0c49 0x188428a83750eda 0x5f441782650e76 0x1d3c0bb8347093a) (w 0x163407241a58b56 0x740d880c681cb 0x1454240852b0c92 0x394181873b0a8a)) (q (w 0x54c2a983230e56 0x20c04780870da2 0x5dc0be8347034a 0x762d5874f0e72) (w 0x1ce439a80970349 0x24c02884fb003a 0x1b8c02382df008e 0x5fc11085f4803b)))) (q (q (q (w 0x3ac00181d6808f 0x18c16d80cf0176 0x1864315822900aa 0xfac2f4833f0c22) (w 0x13440fb835309c2 0x15ac2b686510d66 0x18cc351843705e6 0x188c3b2822d1082)) (q (w 0x740d982630c36 0x72a001c597026a 0xa439c86f3041a 0x187424b885d0b3e) (w 0x740d6884b0c96 0x209440e4029826a 0x14622f83130fee 0x11c043c2cf0de5))) (q (q (w 0x23c36880510e72 0x7425980290106 0xb3c3684029826a 0x1f34047875f008f) (w 0xa439584a11096 0x1cdc39e873b026a 0xa63f380c30cce 0xba4191851f0a61)) (q (w 0x16843788491027e 0x145439e81ad0ab2 0xa400e80518962 0x24e3cd854e8053) (w 0x31e256845f1042 0x180a014c0290e3d 0xe9a067c1fd0646 0x152420783a30662))))) (q (q (q (q (w 0x1a44248848d0646 0xc25885150106 0x33c39c85dd0e76 0x1cdc0d687010da2) (w 0x164400e80c30cce 0x1cf2001c71f0052 0x46c2c185a50bba 0x31c18180c10e72)) (q (w 0x9f42a3854d04b6 0x6b416f829d04ee 0xc00e80c30cce 0x6b43c3879a8007) (w 0x31e08788288053 0x214a072c0030e69 0x34179832900c6 0x172c142884b05ee))) (q (q (w 0x740d9859d026a 0x1d943198841012e 0x20043118783109e 0x1cdc072871f077a) (w 0x23c42080d0801b 0x5b413086d10c46 0xbf4090806d038e 0x46c163824500ba)) (q (w 0xef42d282e10b06 0x9dc2a3827d0172 0x6b400682df053a 0xfdc39e400d803a) (w 0x3439a809710fe 0xe39b83bd0006 0x3628d84650925 0x5fc294842904c1)))) (q (q (q (w 0x133428286f30ebe 0x1da4196873481cb 0xc3439c849701ca 0x142c28d859b068e) (w 0x16043a7873b0e3e 0xc2d185590de2 0xe843ea834681d7 0x1234217854908ca)) (q (w 0x104c2d185590afe 0x574167875e82a7 0x4841b3837d05ea 0x142c2be845708a6) (w 0xb541e084b302a6 0x1da426684130e3e 0x21a0a9c5a30ab2 0x23c31c86d10e96))) (q (q (w 0x128441b884b0d2e 0x166c0a986610e56 0x30c38f80510e76 0xb540018567003a) (w 0x209c064408f81d6 0x12843a587390e56 0x166c425864b092e 0x1cd439d8097076e)) (q (w 0x159c00e871f00a2 0xbac04780eb05aa 0x23e00e81ad01d6 0x4fc3b1839700b9) (w 0x135c33a40c986f6 0x3ae2c8849710d6 0x3ac39d85a70191 0x1ce424685430a92)))))) (q (q (q (q (q (w 0x12cc1e08591019e 0xc3c04183a88193 0x1e541a382630822 0x21ac07586a9070e) (w 0x32428d85150e76 0x164406787390782 0x3ae258869e8193 0xc8c0a9c5dd0e76)) (q (w 0x33c39c80c90cc2 0xc061873d0b22 0x23c38f801d035a 0x124c403848c8193) (w 0x1bcc26e873a819f 0x1ce43cf82010a2a 0x15ac17f84cd08da 0x1d943c186a3109e))) (q (q (w 0x25c400884b0c46 0x1cf439a88810b22 0x1ab204bc01d0186 0x6b404b41a5876e) (w 0x23c064871f003a 0xa743f18582811f 0x1ee204bc1ad05be 0x25c13e82770862)) (q (w 0x16ac0d682df053a 0x23c001801d0186 0x12b401e4003851a 0x6403880dc803b) (w 0x6b413e827b0052 0x17d200cc0390542 0x894252403d825e 0x23e125856a80e3)))) (q (q (q (w 0x7d204bc04100b9 0xc043ff40c9824e 0x7ec3fd41bf82fa 0x4c04586bc8397) (w 0x53a009c26304c2 0x187c038414f83a2 0x18842e185db0376 0x75e112828304c2)) (q (w 0x1ebc30083f30271 0x7e408384db047a 0x6ec386856b000a 0xbc2e186330d46) (w 0x18342fa86210eca 0x894141800304c2 0x14317864e83eb 0xc8c19780d28403))) (q (q (w 0x34e12484f30ce2 0x18408383d70065 0x170c00185f50e1a 0x1d9431986210bb6) (w 0xa0c30687ff04c2 0x14ea019c499044a 0x107c364407580ea 0x92e29080ce8493)) (q (w 0x6b40a7805d0a96 0x9f628f875484cb 0x98a141c597093d 0xfbc10042858fc2) (w 0x6443ec42018ada 0x5540a1805c8323 0x6b411881ce8287 0xa9e3b785e6851b))))) (q (q (q (q (w 0x8c2159c55f0bc5 0x2fc3eb4231835a 0xefc11a85470587 0xb8e18d8810858f) (w 0x9ea17ac2a11119 0xa840d680190f36 0x89c00985d88033 0x1674145809b0426)) (q (w 0x1a4017832a8137 0x19142ff83210272 0x166c019402f820e 0x1a600186ba8067) (w 0x5b4124803d0da1 0x4e62ce88230626 0x75c3688175010d 0x1d44191872b10b2))) (q (q (w 0x167422f828b0272 0x21e25182250e6e 0x1c342a288390949 0x1a4c31c83b10bb6) (w 0x1cac2ab86970d1a 0x1cf42d781fd0ea2 0x148c11284a3010e 0x1cdc2ce80690516)) (q (w 0x9d40fe873c810f 0x1cdc2ce8087042a 0x21e38f828b0e6a 0x7ec23f80710e55) (w 0x1e34414816d104e 0x176c38682610136 0x1a4c11686390f2a 0x49c09b868b0d2e)))) (q (q (q (w 0xa2c25188970aae 0x34a04dc59d08d6 0x26e04d873b0b42 0x125425186730e75) (w 0xe442ab816d05fe 0x1e542e287a304c2 0x224c35486a30de6 0x26c39e83f70506)) (q (w 0x108438f87370b3a 0x21e043809b8516 0x89416a86f10e75 0x1b44097803d05e6) (w 0x1d9417f86330492 0x167414582610ffe 0x1d4201ec17d093a 0x155c36883e90156))) (q (q (w 0x1a8c34686510ada 0x1ffc3b2875b05fe 0xa2c01e873d04c2 0x5f424e87370b3a) (w 0xf42128830807b 0x1ce42ce849d02fa 0x21c034828b0e6e 0x21e3b08282807b)) (q (w 0xf438f40ab8aae 0x166c09085f4807b 0x1cec3af817507a2 0x14042768827068e) (w 0xa2c235830d01a6 0xf42ac85a30ed2 0x4e412e87388273 0x15641458769099a)))))))) (q (q (q (q (q (q (q (w 0xd1a09cc03d0b46 0x116c16a842f0566 0x48431983670e1a 0x9842fa8765109a) (w 0x128c112859b0516 0x2641d98284844f 0x1214368872b05fe 0x1bcc41382cf08fe)) (q (w 0x1cec113816d02ea 0x11ac22f830d01a6 0x34e2d185590516 0xc1c395803302cd) (w 0x12740be87ff0602 0x4e439a80d30e72 0xce01e85670516 0x121418d87a10015))) (q (q (w 0x117c00684ef035e 0xd1c281848481a7 0xb8c04941398512 0x117c0698139070e) (w 0x157c2b081388127 0x5b40ba86f30126 0x1cac10a84a703ea 0xa2c22f81fd0646)) (q (w 0x124a049c591086a 0x6f400581a308ce 0xea419380af0146 0xf4c1f483230e56) (w 0x1a34266856d0aae 0x14542d385c30d46 0x1d943ad877105fe 0x9843ff873b0c42)))) (q (q (q (w 0x1ce424e817d041e 0x24e2c8828b0126 0x1cec11284a30375 0x68c0d882fb0b4e) (w 0x16cc29640a3891a 0x894251870d0bea 0x170c28585150e76 0x1d9431986210bb6)) (q (w 0x28a069c28b04c2 0x1caa051c45f0956 0x100406980a30bd6 0x1a8c346856d07d2) (w 0x18843b2875b0b86 0x164409e843504c2 0x27c06f40a38516 0xc54199800b017a))) (q (q (w 0x1a1427786cd090e 0x115204fc4ab0a36 0x21cc1a38367085e 0x128c23f84cd0a06) (w 0x1644105873b044a 0x27c3cc809f029a 0x1dec2db8200813f 0x155c425868d0116)) (q (w 0x1cac10a84a70766 0x5ec0b886f3013e 0x534051816d02ea 0x24c39a813d0da2) (w 0x1caa045c28b0b22 0x169c04fc4cd07a6 0x1ffc39d87710602 0x12740be820f04c2))))) (q (q (q (q (w 0x24c39a808b0e72 0x22e145873d0b22 0x24e2c8859b0e91 0xf403480330115) (w 0x11c37940338e3e 0x8940ba8859007b 0x1cac10a84a703ae 0x26c39a83c50646)) (q (w 0xc35d828b08be 0xeac38f87370b3a 0xeac14588750066 0x1c7c39b859d0066) (w 0x15b40e58070808f 0x176c26784db0e1a 0x49c09b86390ef6 0x1a5c346869310e6))) (q (q (w 0x20ec1b48225112e 0xf143958215094e 0xeac145809b0e6a 0x167400186bb0066) (w 0x1c7c023873d0e6e 0xa2c39b859d10ea 0x11e38f80330756 0x1c6253828b037d)) (q (w 0x177c3868013005d 0x1a5404c86390f2a 0x225c3fe884b0d2e 0x1c439c82150b36) (w 0xf1c39a872b094e 0x1aec02384350786 0xeac14580030e3e 0x16743a140138066)))) (q (q (q (w 0x12dc39c402f8b22 0xf641f085e70aae 0x1d6c219876d0d1a 0x9343c680590c42) (w 0x50c16282fd0de6 0xa7c1df84a30b06 0xc0c35d873705be 0xb8414581b30006)) (q (w 0xce00985a50ab2 0x11e18185990e6d 0xce00985590066 0xfdc038c68f0aad) (w 0x15b41ff87b68117 0xda4346815f0ef6 0x7f43a8872b0aae 0x83c39c84a30e6e))) (q (q (w 0xcc39e80130606 0x1094045409b8516 0xc0c251809b0e6a 0x1cf439b80130516) (w 0x31441d409b8066 0xa2c0fe822f0e56 0x28e2b0855f0a86 0x1c09e80530da1)) (q (w 0x18fc1d58874800f 0x1cd418c80af0146 0x5540d7800b000e 0x9dc1a380bd1092) (w 0x157c2b08565076a 0x1cf404d85470ac6 0xcc176828b0e6e 0x4c16f8069053e)))))) (q (q (q (q (q (w 0x1cdc2c7873c800f 0x1e019800700a7 0xb1413082a70de5 0xefc39d873902fa) (w 0x1c2ac841b0516 0x10c42b440338026 0xf0c22582e10b06 0x26e0ac85ab05be)) (q (w 0x1edc26e88050f19 0x1cec04d8735027a 0x5dc145873d068e 0xa7c0ac82fd058e) (w 0xcc2d5874f0d76 0x4c16f8003000e 0x1cf42c6873a8137 0xa7c0ac82fd058e))) (q (q (w 0xcc16f809b0d76 0xc00980070b56 0x60403c80c8800f 0xab417882f304c2) (w 0x8b431c87950f7a 0x212c34586970d1a 0x5fc33f40138aae 0x1d7c379849709b2)) (q (w 0x740c7850b0e72 0x152c0058265019e 0x9dc3bf80bd017e 0x1b8c0d682a105ea) (w 0x2f400c4033800e 0x12b40c8824f030e 0x26e0d682a108be 0x5b410685410885)))) (q (q (q (w 0x11425986f9039e 0x28e0d682a1050e 0x28c3a880130e55 0x1c4404d8739092e) (w 0xcc16a82e705d2 0x1b8c14380510e76 0x159c003871f0e6e 0x743cd401380d2)) (q (w 0x1b8a00ec54b035a 0xb840a182fd0462 0x4c2d282df053e 0x4e2ac800700d2) (w 0x1c7c028c59d0e6d 0x1564009804700d3 0x99401f827c8027 0xbd439d80bf008f))) (q (q (w 0x1c37182a10066 0x1ce2019c0030d76 0x1d44191860302a6 0xa1c01982d50146) (w 0x1cf400186bb0e3e 0x1b8c0d6801300a6 0xd9c10d409b800e 0x125428584d700ee)) (q (w 0x33c1818739003e 0x2c0aa80370052 0x8c42a58547003a 0x9dc05e80bf04ca) (w 0x26c16f82f50efe 0x14c37182a1035a 0x1c00186bb0e7a 0x1c37140138026))))) (q (q (q (q (w 0xd1c28580e4800f 0x8c2a48387019e 0xa1c1e184130ed2 0x1ce439584a1001a) (w 0xb5405183230c06 0x166c00186bb0066 0x156400381ad0e3e 0xf200ec0130b46)) (q (w 0x212c3ff809902fe 0x7439a83b30602 0x1ce439584a1050e 0xb5405183230c06) (w 0x166c00186bb0066 0x7600381ad0e3e 0x1e40b080f50139 0xbcc13182610302))) (q (q (w 0x1e543da82ad0556 0x1a8c1d9822d0c72 0x21ac2ee869d0d52 0x128439c801d0e7a) (w 0x28c191872b0c06 0xcc16a82e70e22 0x1aec00381ad0b36 0x7638f82870006)) (q (w 0x33c3b1854b029d 0x6b428a84b10b4e 0x20ac05f82648067 0x7416f85ab05ea) (w 0xc35d80330e76 0x2a001c0070026 0x4ca003c0a5016a 0x64c3d440138012)))) (q (q (q (w 0xb9413f401d84de 0x943f840338362 0xde33884f3063a 0xda01ec7750aad) (w 0x86417b403786ba 0x4bc0cb40538522 0x284056800a80f3 0x26e10c88588133)) (q (w 0x2a030c0610a6d 0x17204ec19d0316 0x60c0e3822b0472 0x38403681128147) (w 0xad437d40af81c6 0x32623084ca818b 0x34e25681870df1 0x37e255845f0fb5))) (q (q (w 0x10f2071c40d0511 0x65400e40e580d6 0x284137401d84de 0x20241d240f584aa) (w 0x1ae2089c3131046 0x93a093c3bd084e 0x185c1144133835a 0x11bc01b8670826f)) (q (w 0x4e626a8604806f 0x1b0a09ec34b0879 0xa6437541438526 0x54e0c587f4829b) (w 0x3120afc1310bb1 0xb2c37740c58572 0x15b2062c0c50e32 0x1fbc005416187de))))))) (q (q (q (q (q (w 0x88431d416788ce 0x5d620b857482e3 0x3420bbc77d0c8d 0x2440bdc6470be2) (w 0x4940af417d8252 0x57e41680d4824b 0x346094809101a1 0x49a019c2570065)) (q (w 0x9640374127886a 0x5fe2d383ba80df 0x4a0c0c2a30fdd 0x165c202401384b2) (w 0x60d980008307 0x225a00cc4ad0031 0x165c03c41878b36 0x64614e828c80f3))) (q (q (w 0x202a0c3c291030d 0xa8c0b3419389ae 0x4e6108813882cf 0x216a08bc299022d) (w 0x79c17b41978532 0x9ba0d1c1290276 0x1ea2056c0ad033a 0x2a0dec0450072)) (q (w 0x8642fb41bf804a 0x73e1fb86788397 0x72a0ebc4f508f9 0xfbc3df41cb82f2) (w 0x1b1416486d883cf 0x7f615b86d083eb 0x2a100c4bb0a7d 0xcec1b6420b817a)))) (q (q (q (w 0xd343d7420f885a 0x18c11e41e783ce 0x18a43d585ed01ae 0x18e201809105b6) (w 0x252108c17705ed 0x256353866d018e 0xedc0be810b00c5 0x8440fe82a903ee)) (q (w 0x131c00b406383fa 0x18e1498062802f 0x7ac0f480110099 0x10041a883908023) (w 0x18c09481fc809b 0x1e8c24a855680c7 0x18e2c88062818f 0x79a085c77b0505))) (q (q (w 0x2260ea81d30112 0x2240f5804d0021 0x185409881250ba6 0x15ac35185c50d52) (w 0x136147867a8023 0x18e417b81290021 0x88426e856b0d52 0x462c88293076e)) (q (w 0x18bc3d782170bc1 0x18e43bd8161000a 0x164414986970d1a 0x4e42f087ae800b) (w 0x2262c8829309aa 0x10da092c0630e21 0x1eac318866901ca 0x164414983b71052))))) (q (w 0x18c2072c3f7026a 0x42e14984370216 0x39402a80950505 0x4d42c8810b03ee) (w 0x12b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66498742336049359281455145),(1,53),(2,933444572722386686799549546521),(3,117110136389781),(6,15772205222),(8,2535581000597409308213655619485721),(9,12349366424),(11,131403183644839),(12,125905424031894),(14,4381527900321481439729077982666900),(17,5192923331760982463072209833967816),(20,1044936280633639081),(23,138553498542145),(25,12550791318),(27,77380587633869977577750728),(30,1445725856110149688),(35,1085468676608737433),(38,96718677692073662367473689),(40,15033442369),(41,11806492703663564595232),(43,1126024166354886803),(48,29015916919841163728584713),(49,56523960351335283803283481),(51,37782510914149167978184729),(52,15033958529),(55,104464544637077),(56,4722929490003845906488),(58,77380144857966264442298513),(59,62870636635070971071570060),(60,4612122919274195460125),(62,990909029164441747),(63,71032730632416633300484259),(64,10403119255),(67,1697925785505669185),(68,63144820480368885953950754836358348825),(69,38690238382114254445256760),(70,693273020434064477219677478917),(71,38690238422653799259504688),(73,138554572283969),(74,37782510914149168045309977),(75,905319193217540233),(76,99516675203221),(77,257520847869404473674510442525),(78,125906229436562),(79,1153045207182057544),(81,55616971036922052972101768),(85,316950432826279972415543451704),(86,8449437547608159756421),(87,7969822200040766226580),(91,8634089657919538003996),(98,99514124288044),(99,1896143544818270264),(100,9224444023324234522794),(101,29319587400940849985724441),(103,130857051693222),(104,693273021504083733080027897878),(105,1031417233669243016),(108,1715930838636208164),(111,1139536613296480429),(113,9335106469518751998149),(116,77380144799411771899748512),(117,132504440086694),(119,132503030833310),(122,828761848245592211),(126,4612172457768437325860),(129,106390194929469984315006999),(130,132506520559789),(132,17248952416),(133,4612122914324849491993),(134,17247895648),(137,8449581680389965389972),(139,99517749076118),(140,828760199112360085),(146,54708505406422104226086937),(147,116558433886297),(153,594281343638898662748672303268),(155,33851730937318615227285520),(157,96718788444595698394177561),(158,871548477304962489478552330272),(159,140754267545759),(161,1134990677303107641),(165,6789122479188067115144),(166,1135008823070654504),(167,97867877523600),(169,1062977070777671843),(175,5679545160037842015240684939976712),(176,1711438235534319701),(179,8375637058864568017042),(183,4722929481207282638873),(184,911162558709727164258098618413),(186,9445872513899808170189),(187,1445725857519411229),(189,21270183451662249079337113011246776340),(191,132506990682313),(192,815249400431583365),(193,96718677692073663508447261),(194,99517145063570),(195,508955140766900256),(199,6789181034780523896965),(200,1044941227764686984),(201,15532721522146049073188),(203,104465752801449),(209,6490796975321656005717476472234009),(210,116561655046169),(219,84627943648315082530856985),(222,564565947767651419570452988041),(223,108312969625746),(225,12819218576),(229,2596405951323360447587716981587976),(231,38690238350587407786221600),(232,1564816),(235,8892375604550803497156),(236,8449410519962276364451),(242,13134644787616005070889),(250,815243894483910684),(254,12550840348),(256,77380144857950869198864553),(259,131403183644834),(261,89070710743172),(263,866659581401112380290655043600),(265,96718788228419618752290857),(267,940872212958121492495670321182),(273,11806492703663296028689),(278,3383611),(280,106114751733913),(281,1153043563149721769),(282,132504104607902),(283,216056316706820),(286,220455168622608),(288,9445818464105129156753),(289,15369552041),(290,106114751733918),(293,124256559374502),(297,99517145047192),(303,101167016493215),(307,9298154428528259072029),(308,1873567820710346808),(318,1085468676608737416),(321,1711436584387780673),(324,1053968221517553861),(345,17181794494),(353,101167016435865),(361,3579069212452561485833),(366,106114617516182),(375,1878071421746978845),(378,104464947290262),(411,14564253833),(414,1153058959332458671),(422,1531272257522475028),(423,16980517057),(426,940873120095311648974537211920),(427,316950432973831394360752996384),(429,9445818464106941358256),(432,1031448573240443021),(439,1008905828776116252),(444,99516943638678),(453,13134563722822712401961),(474,106114818711696),(504,141304223629408),(506,2056316),(509,14020102025497818177613),(514,96718788372538105765756957),(532,3023157),(539,96718677692073663105728537),(540,106390194929469434022330395),(572,230906032791660),(575,129757741654180),(604,104466155503782),(606,435582699456892062053223306964221928087568),(610,8744815141316914987162),(616,1711438235534450789),(617,1387155418836803609),(623,207182077077110800),(626,732891938021731961982089986073),(635,125357748199465),(646,1080963423887786012),(655,132503030800542),(659,176480207216748),(664,9445858998150774522030),(682,12752019606),(690,869299193633775766),(706,11275214953),(728,122607426191521),(730,4169401060404647886880),(732,959366237305086084),(733,217706389553168),(735,1878058225996693540),(736,169882935984220),(738,3449173),(739,3547417),(742,828760199112368275),(743,3350793),(744,31435650307129168879812637),(746,1153060609002873052),(747,213858098855952),(748,215507366297616),(749,3481969),(750,563012082606997560),(754,3186967),(755,1603343596529229865),(759,3449113),(763,2596405940442695993631731259539464),(764,3416349),(765,3547421),(766,1085497817693896908),(771,864785694038827049),(773,32644834507276465109377092),(775,3547433),(777,3416365),(790,990909029164671124),(791,14020102025498623385677),(796,3547457),(800,3252549),(803,1711438235534270493),(804,1067470223769706644),(807,217710416576588),(808,1711436584387616797),(813,137454725775538),(814,38690238400125904175669268),(816,13423018073),(817,1445708812404367385),(821,15839617194),(822,3514721),(823,1130524467246309524),(824,139104396026052),(830,316950433158370914134779363376),(833,1026943871617933408),(836,911162558709718157057434427433),(839,207266532794460),(845,96718788228421268019716137),(850,1715930838636208196),(853,1139543212782600410),(856,101167016493079),(863,1711438235534368859),(869,129757741686985),(870,15973810339),(874,132507124703395),(888,16980517054),(892,1044928033289609352),(895,1697916440126726180),(896,563003283292266521),(900,99516809420948),(903,101166412488767),(906,12349366422),(934,117112149655684),(935,140752589643966),(937,1044936280432255112),(939,123706736386205),(940,2056396),(941,3416373),(943,105564659916849),(945,77380144857964064948953233),(947,1661898639633383516),(949,3416405),(950,3481957),(953,125355868626981),(956,77380144799411771899379857),(957,3416445),(960,14056995480657270865952),(962,101166412488856),(965,1387164214325846061),(966,1387139475112828969),(967,990910679572750483),(968,1153054011597390000),(973,1466500),(974,101167016566953),(977,3449209),(978,871548476862227118711416299549),(979,3121521),(982,828760199112360082),(984,77380144857964063808299177),(985,7859263336088862007444),(986,3449189),(988,98416895131799),(989,990912329042010260),(990,3416421),(992,187475323494492),(993,1531277205324406809),(994,1878054376631935001),(995,9224389970231557505170),(997,8560320698775009566884),(998,38689463546787970272329760),(999,140754267545790),(1000,140754468831452),(1001,17181819067),(1002,1153060609606656197),(1006,129757943210180),(1010,12953575568),(1011,131956428775489),(1012,6789217068525546537093),(1013,1022438076189417620),(1014,102816686686358),(1017,8449437547608159887508),(1019,8707908163813708046537),(1022,13872528052565297266729),(1025,13134568226422339772457),(1027,15637995689),(1031,96718788444595699803684905),(1033,1697927436652159005),(1034,990912329042010308),(1035,34155991763778152501190681),(1036,132506923630790),(1038,139104127590618),(1039,132506722255048),(1041,125908377215140),(1044,283758665448800272),(1045,9445602264932320223377),(1049,37782916796561984714047513),(1051,13872528061361390288921),(1055,8560320698774203957381),(1057,3088665),(1066,132506722255014),(1069,104465954128041),(1071,185270796533776),(1072,33852911664062715025145872),(1073,31435650361172364408258589),(1076,34155991763765506775162905),(1077,1711436585461653569),(1078,1891580570556473409),(1083,5071181814282179479670321510105242),(1084,77380144853462115059105968),(1085,131954817966121),(1089,141304223629376),(1090,16980025372),(1095,96718788228419618752159769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2369361,get4 s2369361 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2369361 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x65a072c5a70f9d 0x61c371413984a2 0x5f6128873b032e 0x7d20e9c0e5076e) (w 0x155c25181390022 0x461db82930b22 0x756346877b06a9 0xedc2ab81390b09)) (q (w 0x1cec0ea85910526 0x164407281d30262 0xc94035886081cb 0x19b41c8843d0692) (w 0x42c35186a70b8a 0x1cdc141813507ee 0x164414983b70aae 0x1004044836e8217))) (q (q (w 0x191c0b0856d07ee 0x1a5c34686390ef6 0x22629185910216 0x16441db8135039d) (w 0x16bc2c1842b0e6e 0xb5c16c80e50112 0x159c16a82ed024a 0x116428c875681cb)) (q (w 0x4c61ba84190b0e 0x65a0e7c0ef0a79 0x6c43ab41d38a8e 0x75620c86e30002) (w 0xbdc06a81b90aad 0x1a8c31c85c70f46 0x1f3206ac2930d52 0x14e429e8495041a)))) (q (q (q (w 0x48406a856b099a 0x9fc05c86e30002 0x1064098857903aa 0xa4c1db838f0186) (w 0x74c2d385470b22 0x5bc368400186ea 0x16440008131876e 0x157c2b08063068e)) (q (w 0x639d80e505aa 0x403180950e25 0xb5c16c8088812b 0x42a044c001012a) (w 0x1d0416b82d9010e 0x18c00080890e2e 0x4c407980108003 0x49416b82d9000a))) (q (q (w 0x1c0c000859105aa 0x61c37240018006 0x6000873c800b 0x1dac36887c30e6d) (w 0x105c3e840118cd2 0x16843a7834709f2 0x1a400887a480c7 0xb3436880630e6e)) (q (w 0x160c2c0842b0a22 0x462ac82ed0b42 0xb34368812902f9 0xb5400087030022) (w 0x243e34001876e 0x1a040b8401182d2 0x155c3e2868c80c7 0x6001800080d3))))) (q (q (q (q (w 0x21e3ea84ff0fb9 0x2263178161042d 0x14441a3841901d1 0x149c17840958afe) (w 0x222072c22109ba 0x18e43bd82f1111e 0x22600086970d1a 0x2dc35180c70ec5)) (q (w 0x2542af857b0ada 0x1d5c3bc83e90816 0xbc204ac2e903a2 0x2de11284a3007a) (w 0x15aa033c00100cd 0x39438b40c78f02 0x14e2074c5910dde 0x1b8a085c4f5096a))) (q (q (w 0x1d8a092c251032e 0x7442be86e30962 0xedc2d38125012a 0x25603387370b22) (w 0x1e7424a81950265 0x177414c85570dee 0xbb428681f50112 0x2262c883b704a2)) (q (w 0x3a404480e50e75 0xadc2c88001012a 0x1ff404f40898592 0x18cc3bd87a30ad6) (w 0x1cec2d3869b0c62 0xb2403387370de6 0x41db8591016e 0x19e39e86d10112)))) (q (q (q (w 0x203a044c2e704ed 0xc38140958b2a 0x1c0c4428067013f 0xbca033c2930006) (w 0x5d2072c59102ee 0x13a433540e989f2 0x4a400080e4824b 0x4c6033873d01cb)) (q (w 0x7bc139801103b5 0x1104191853d0926 0x1194092857502fe 0x15fc217834709d2) (w 0x1bc428a82e905ce 0x4c42ac838f01d2 0x1ec07b40118e76 0xd402a805f0176))) (q (q (w 0x18f432185e50b9e 0x3c25084970616 0xd3406880d70aae 0x1dac2f787a3072a) (w 0xbcc31886330bf2 0x441db859b016e 0x19c04881290002 0xd633182f28023)) (q (w 0x4a4000802f0e86 0x1f9c01a402f81ca 0xd609480010e82 0x4a4000805105e5) (w 0x200a028c0670022 0x1334279873f0d06 0xdfc07785390dea 0x6dc3968531095e)))))) (q (q (q (q (q (w 0x1c1412881170dca 0x4fc17481d109a6 0x34405c86f10a2a 0x198c3ad87bd0bde) (w 0xd402886310c66 0x440178559076e 0x944358403580ce 0x1c1406881ad0532)) (q (w 0x18cc33185ef000a 0xd42cd800305e6 0x4a40008011076e 0x1cf2008c29300ce) (w 0x45c00240358b46 0xbc38283f104a2 0x17bc06880b9006a 0xc17986330cc6))) (q (q (w 0x162c1db829301ca 0x19c09480010022 0x1626b83568003 0x3aa008c10309bd) (w 0xa240eb402f835a 0x1460008734806b 0x15611084dd1065 0x17e128829704ed)) (q (w 0x19e0b1816504ed 0x1ee1c4838701e1 0x2ee14982910d5d 0x2ec36e82950d69) (w 0x34604e88228177 0x39612882990fd1 0x92a074c5910d35 0x138423940eb8356)))) (q (q (q (w 0x3de270856a81e3 0x40e318877b0ca1 0x44042c08501ad 0x1b6403581b901aa) (w 0x171c3368197087a 0x194435486a704a2 0xffc09a859d0aae 0xa4c1de8103086e)) (q (w 0x167434787010dda 0x10dc0fb83ff05aa 0x3e2008c2930206 0x10b41ea82af03c6) (w 0x17ec11e88290cca 0x1a74354810f045a 0x4410f865100f2 0x10dc0fb83ff026a))) (q (q (w 0x4614983bd0206 0x1ff43328653041d 0x149409b823d0bae 0x43c336843d00d6) (w 0x155c32880790d4e 0x7dc1ff81350b3a 0xa4c1de8103086e 0xffc347801103c2)) (q (w 0x69c05140118b3a 0xd041a2850880d7 0x28e3da85e680f3 0xa643f940d58d46) (w 0xdfc29f410f84a2 0x4c63208654822f 0x4ce20187c10f85 0x132a09bc4dd0ae1))))) (q (q (q (q (w 0xd4423a4161840a 0xcf20b1c4e303da 0xc3c1a341658abe 0xffc2c9813682d3) (w 0x12c4014885a82df 0x11425981cc82eb 0x5f63bd856e82ef 0x14c31887bd01e1)) (q (w 0x5fe24e859102f2 0x1820c3c7bd03c9 0x6ec0e0810703f2 0x186307863905e2) (w 0x41e24e818704d1 0xa4c00881030305 0x40e050814a8023 0x1a2205ac0b501c9))) (q (q (w 0x16843e840e589ba 0x7cc00f81a08297 0x13842e0878c803f 0x6862738538832b) (w 0x216a0d3c1ad091d 0xb7c0ba41ab8542 0x119c12c854e82eb 0x6e628a857e836f)) (q (w 0x2b614d82510159 0x44a0ddc45f0a9d 0x11a052c0d1014a 0x1140c840478542) (w 0x6bc0b541138966 0x137405184788323 0xb7c0cb41cd8b1a 0xc24098836a832f)))) (q (q (q (w 0xa5c13741318692 0xa6413741d384a2 0x96c2e641d584a2 0x78e27f86ca83af) (w 0x1cda0f2c3c10e6d 0x168c39b41e78b56 0x7ae2d6873683d3 0x1cda0f6c4130e6d)) (q (w 0x10fc39b41ef8786 0x5460a8873683e7 0x1cda0fac4150e6d 0x104439b41f7882e) (w 0x8161ba873683f3 0x1cda107c42f0e6d 0x110439b42118862 0x85e2228736842b))) (q (q (w 0x1cda10dc37b0e6d 0xe0439b421f88a2 0x8a62268736844f 0x1cda115c4470e6d) (w 0x56439b422d878e 0x8be203873682b3 0x1cda11cc44f0e6d 0x51c39b423d8812)) (q (w 0x5160a28736828f 0x1cda0a0c1410e6d 0x55c39b415b82b6 0x92622e873682af) (w 0x1cda125c4530e6d 0x116c39b424d88ae 0x95621a8432849f 0xe1212bc4350705))))))) (q (q (q (q (q (q (w 0x10d41e6425d886a 0x98e21a842284c3 0x42a132c4350791 0xa940ba410b86e6) (w 0xd61a0803482eb 0x1ce12680730495 0x9a6255845f0fed 0x153a052c1e50149)) (q (w 0x1b7a139c3e307ca 0xc8c12142758942 0x9ee10282488487 0x18c213fc0bd06f1) (w 0x190432742838b7e 0x1bfc2ab42858612 0x68628781a08517 0x155a146c2510a9d))) (q (q (w 0x14fa14fc5910522 0x56c02e42a58a3e 0x8ec0e4415b828e 0x63414c81ad0962) (w 0x8ee0cd847e8393 0x592153c1f70ae9 0x944161416583fe 0x6e2023c0470553)) (q (w 0x54402e42ab841e 0x6405e80d282a3 0x11d4098852e8033 0x15d2069c5db0eda) (w 0x97c13e413183da 0x65a13ec251035a 0x56417e419784a2 0x86c29c42ad8b52)))) (q (q (q (w 0x7bc0f6878e855f 0x92610d8248856b 0x7442c142b783ca 0x55c0a2805c8587) (w 0x2fc075805c828b 0xed416f854b05ea 0x95c1ac862c858b 0x87e06d821f04ca)) (q (w 0x87c07380210015 0xbd4415801f00ee 0x8c40ba81130542 0x6fc16281550032) (w 0x7e16f825b04b2 0x65c00f82df0355 0x71401483b4803f 0x8c4150801f007e))) (q (q (w 0xfc3cd83b4803f 0x8c400f81c70072 0x95200fc2a1035a 0x7bc073402187b2) (w 0x9640a7402982b2 0xe601c803f0016 0x6612180450031 0x1de0eb8185013d)) (q (w 0x44e15081ad02ee 0x44c191854b034d 0x6b403b86f88227 0x44c0a7803f0542) (w 0x63c035800a807f 0x75c01c814f04be 0x2fc17a40398542 0x2c0c781d100ba))))) (q (q (q (q (w 0xe42a5825901d6 0xe615081ad03ae 0xa1c3c5842902e1 0x94406787030a16) (w 0x1ae0d6859b0a96 0x6040c2816b0015 0x18e417882870e06 0x33c28581710d0e)) (q (w 0x27a03bc2d50b36 0x2240ef807702ce 0x75c035879d0356 0x125415081ad001a) (w 0x6439c803f100e 0xe43af86f30e3e 0x12c439d400d803e 0xaa2006c03f001a))) (q (q (w 0x94405740198536 0x166c05b40398536 0xc8c249403f8522 0x215428a84af00d7) (w 0x2262ac81ba80ef 0xbf2057c27307cd 0x2052067c5a902b6 0xe1c01140eb881a)) (q (w 0x82011c40d0aba 0x1e140034021823a 0xa640c2826f0162 0x21da089c38904a2) (w 0x206060808100b6 0x1392088c11100b9 0x141a0a7c4a7052a 0x117c24184850952)))) (q (q (q (w 0x59e263849282ab 0x35a0b8c0b10751 0x561848015001e 0x119c0d786d500d5) (w 0x6bc0b381d881af 0xc4c18d800b0646 0xe1c04e84850512 0x59e12885490712)) (q (w 0x54203ac07504b9 0x80c24641418282 0x16020a8c20703b6 0x4bc1ab417583fe) (w 0x8fc379417787fe 0xde2ac80368303 0x14a20c2c145049d 0x1e9c0c7c58d09ba))) (q (q (w 0x4de251858d026e 0x39626e876701c9 0xd1a0d3c0510d75 0x8ec37941ab86c6) (w 0x175407180368377 0x86c0c240378ce2 0x61616586f281c7 0x18e2cd80a300c5)) (q (w 0x7160ce84ab107d 0x1bca0e3c2c90de5 0x66c37941d1857a 0x76612086f28337) (w 0xdaa039c0730585 0x11a403f41ff90be 0x41e148810680ff 0x1bca101c2bb0de5)))))) (q (q (q (q (q (w 0x664379418d831a 0x6260c486f28333 0x1bca103c4fd0de5 0x784168421f89d6) (w 0x8ee28286f28463 0x77a11fc5030de5 0x7840ed41df83c2 0x7760f081dc83b7)) (q (w 0x14220cfc1e1033d 0x13bc379424183c2 0x96627886f284af 0x141a0f8c1f10de5) (w 0x3bc379425b83c2 0x9760f0860681df 0x68a12fc1e10ee5 0x78400b41a383c2))) (q (q (w 0x1fe03f86f2802f 0x1bca03cc1e100f1 0x41437940df81be 0x7260e486f2820b) (w 0x5520e7c1cf0de5 0x784040415583c2 0x5460f081508103 0x120f0c189037d)) (q (w 0x6243a64005844a 0x72439d42738332 0x1c0b681d48393 0x44e08981b708e6) (w 0x1ca20dbc20f068d 0x14a143c6b70002 0xa6c08142a18b22 0x6de0db81b88207)))) (q (q (q (w 0x1b4208bc4bb022d 0xda407241c7838e 0x7d60fa86d081cb 0x372154c2350559) (w 0x3da06ec0e1066e 0x2cc36840f78ef6 0x86412e87248167 0x9ec0ba85b084bb)) (q (w 0x7ac27c81f70a7a 0xaee0d3871e82eb 0xaf627482150295 0x1dc0d787d303b5) (w 0xaf429e8165039e 0x8440f5851109d2 0x1c6a03bc1250992 0x1dc2bf4125850e))) (q (q (w 0x1de2ac81eb0a22 0x5962ac81eb0371 0x1aac0b281f30295 0x52e03b8165041e) (w 0x7ac107823d00e5 0x1ca0b2c14b0ab2 0x1ce0a5855903d6 0x1de0b28077068d)) (q (w 0x59636e80010dc1 0x814039851502e9 0x15640a5807703ee 0x1de289816080e7) (w 0x9dc13c81b10221 0x2406085548223 0x3060d8848c8013 0xe920a5c0c30cc1))))) (q (q (q (q (w 0x1b420b0c1e104e6 0x62c3e54175857e 0x82424841b988c6 0x55c07341db8a2e) (w 0xe8a020c22d0082 0x55e1c381ef045e 0x21aa03ac0750a71 0x4ee09d86310ef6)) (q (w 0x82a0f0c6a90ca1 0x80c36841eb835e 0xd61a1803483ef 0x1b42101c0010d75) (w 0x8ec1a341418282 0xc140ff420584b2 0x826039873a83ff 0x3220b8c1ef02e1))) (q (q (w 0x29403540c989da 0x1c324406b88be 0x8ee14886e2814b 0x682064c55b0191) (w 0x117c0e241a18952 0x45e1238116838b 0x9f2074c29101d1 0x8b407142478532)) (q (w 0x41e2c8810681c7 0x2da00ec7b30039 0xa4c02a40b78522 0x9661de881680ab) (w 0x1209bc21d026d 0x3ec36840058b2a 0x87620e86d081f7 0x1b42054c0a90da1)))) (q (q (q (w 0x3fc36841498292 0x29e05386d081ff 0x1b42027c04f0da1 0x3cc07641018202) (w 0x576079815c81db 0x8c2131c0f304c5 0x21e40b440f381e6 0x92c08a820f0a3e)) (q (w 0x45610d82b70976 0x14fa115c22b0f21 0x87c0e742318962 0x80628f82008497) (w 0x39a139c51d0afd 0x162201dc03b014e 0x1eea053c56305ce 0x12bc157427d845e))) (q (q (w 0x21c2878074855f 0x156401b84f30952 0xcd4075403780e6 0xa543714075865e) (w 0x86c2578338810f 0xaf616f858281d7 0x99a043c0870d75 0x47c0f780fb07be)) (q (w 0xf7415540fb849e 0xafe22f828c823f 0xaaa161c23b0e3d 0xaae1a383dd0212) (w 0xaa429a80bf01f5 0xd8c03982df055a 0xaa205fc5a902b2 0x3fc070811b05be)))))))) (q (q (q (q (q (q (q (w 0x2fc1ec81f304ce 0x2fe0ac836300e6 0xaa429a8211049d 0x2fc0f782df055a) (w 0xa0404385a902b2 0x50c39340878586 0x3ee084857e817f 0x3fe0848759036d)) (q (w 0xd8c07f411b89ce 0x85408e82a482b3 0x6de258857f0b02 0x4240ac84c3010e) (w 0x86c2d487b0810f 0x16a42bf41598976 0x21e28a8086849f 0x6aa152c22f068d))) (q (q (w 0xb7c06741ab845e 0x1eb440c81b10a66 0x6c07580290646 0xe6406b826f0016) (w 0xa341cf839d0712 0x130c28a829704a2 0xbf200dc1ab0982 0x14d411482270fca)) (q (w 0xd8c08d40298b52 0x3ae133817481af 0x14fc0c080d700f2 0x14541b180730052) (w 0x1602014c5a90036 0x60417c82410986 0x16a428a836300e6 0x130c12740298052)))) (q (q (q (w 0x8541b180730482 0x14542d480290a7e 0x6941d986b68053 0x46c01481d080f3) (w 0xd14075402986c6 0x6e00d836300e6 0x1cc00d824103a1 0x6e01484a906c6)) (q (w 0x130c08481b70dc5 0x1cc1b18241097e 0x35e10f83468053 0xa611783630052) (w 0x35e117836301ad 0x18c400d80e90e3d 0x97c07e817d0e06 0x13341f4858105aa))) (q (q (w 0x12fc2618109010e 0x3a603983630482 0x1cc39e802901ae 0x1cd4180860a8053) (w 0x1cd206bc4cd07d2 0x1cac01480d70766 0x1d640db86de8053 0xa424d84f70a2a)) (q (w 0xa639c810906c6 0xd8c01484e70555 0x35e1b185fc8053 0x1b8c0ca801b0e05) (w 0xa404383e902b2 0x35c39c80730e7a 0x6e1b18347043e 0x69c179812903e9))))) (q (q (q (q (w 0x161c07182d50d76 0x16e084805b0422 0x16c10080e90dc5 0x16442b886a90c72) (w 0xd1c10f801b0e3e 0xfa403980d70e7a 0x4240438363099a 0x42408f80290436)) (q (w 0x5423b401b8a2a 0xa60d1873a802b 0xbc403982210e75 0x164076405b880a) (w 0x8ec2ab40878562 0x16a42c040d78b36 0x94404f40e38a2a 0x234421855681d3))) (q (q (w 0x1f943ac80e2811b 0x25c174806681d7 0xee01d80e7033e 0x52402e82e90221) (w 0x40c0d8809681fb 0x9da04bc29b03ae 0xebc0454017802e 0x106020805c8117)) (q (w 0xa6c0b88067037d 0x3aa033c0b10e12 0x145429f835b044e 0x40e10782bc81d7) (w 0x8ca075c1e701d5 0x44617e82450422 0x12e208dc5210289 0x1ee413b411f85ce)))) (q (q (q (w 0x51c0ad81a905ba 0x7e16f829d003e 0x18631c806105ed 0x3c20a3c1c7013d) (w 0x5e410c80610cee 0x5260e3870a81e3 0x5220acc885013d 0x3340e041498006)) (q (w 0x61c31886090542 0x5e4083859101e2 0x1cf2066c219093a 0x51c066809f110a) (w 0xb0c371871f0e72 0x3c61168248819b 0x73c0adc207068d 0x8ac10f815a82fb))) (q (q (w 0x3be108820f01de 0x15842af82eb02f9 0xd1a07dc0fb0b0e 0xac20adc24b03b2) (w 0x158c3e982e7002e 0xba4020831e802f 0x5f61d980708083 0x25423881fb03fd)) (q (w 0x1a8c04786390f6a 0x19f409681230d52 0x89426b80050ae2 0x1644201849d02fa) (w 0x12740be872a800b 0x3c2047c5910806 0x6c10683570242 0x12bc157853f099a)))))) (q (q (q (q (q (w 0x1cec047821b0a2a 0x3342018591000a 0x23e39c87350e3e 0x160204ac1850e79) (w 0x18cc34d82d507ea 0x25403180a30a16 0x18e2cd8739093a 0x18c051c2090e79)) (q (w 0x18e04f871f011e 0x1ce439d80050e79 0x33403181e90212 0x1c7c14887350e3e) (w 0x1c7c39a80010d76 0x18e0fc82a4800b 0x2f407980ed002d 0x94414d80190072))) (q (q (w 0x2f40b040178162 0x2c401c80170e12 0x55c2b381ef002f 0x64c436408f8162) (w 0x1cec058870902da 0x1ce404f808f0212 0x23e002871f019a 0xa0c34d82d500cd)) (q (w 0x5c410282ff02f2 0x7a40f682b50262 0x12742cd873d0ab2 0x5a078c0b102ae) (w 0x55c0f787490212 0x9402040178162 0xa6c00c870900ce 0xad4098817106be)))) (q (q (q (w 0x5c2ac81e903da 0x8ec04f80b101e2 0x1c7c0668739011e 0x7e41d44017800a) (w 0x79413e834702d2 0x56c10780fa804b 0xba4175805d044e 0x1aec2c8813a8083)) (q (w 0x7640ae40678e72 0x84407781f904f6 0x3342c085870eb2 0x14540208017000a) (w 0x1c7c00b80670e76 0x4a435d4041819a 0x5c39c804102fe 0x19c08680cd0e3e))) (q (q (w 0x10638f8017019a 0xc401580d30c69 0x5e40e582f7005a 0x166c26c84990432) (w 0x10404a809e8057 0x4a401580a2805b 0x1ce41c782910d76 0x1400b8041005a)) (q (w 0x1637180cd0e3e 0x100c04883b70cb9 0x75412985b8802f 0x1454118402b816a) (w 0xc04352856a805b 0x1062c884e10936 0x4033c00d0d75 0x23e002871f0e6a))))) (q (q (q (q (w 0x6e0f2801b0229 0x8e410b855f04e5 0xe8c0738063028a 0xa8c05887b3037a) (w 0x27c04781ef000a 0x71c38140638d76 0x28e16a8138812b 0x88407b863105e2)) (q (w 0x2d62c882930e72 0x143c00d80770b01 0xea433787eb0282 0x7d40f282b7004a) (w 0xba00dc1090166 0x2d439d801b0646 0x1c7c0028147013e 0xaa00dc063011e))) (q (q (w 0x9604f80c3031a 0x27c015c0a3018d 0x6c094802509c2 0x1ce404780050b22) (w 0x1cf438f80630526 0x960c2809e8037 0xbdc31887bd0225 0x1aec149809f0252)) (q (w 0x5640128221001a 0x1cec266859b092e 0x15640f480730262 0x1438f808f0036) (w 0x74404f40058e72 0xa5c04f401b800a 0xc8c24981b1019e 0x145407184af0a86)))) (q (q (q (w 0x84439d823501d6 0x1ce400282df039a 0x73439d402f8036 0xb7c01785870a2a) (w 0x1ce400d800503ce 0x44200dc73d0dc6 0x6c16f829d003e 0x27a00dc00503ce)) (q (w 0x1600d80050582 0x165c1d7849d0155 0x1cd400287390e7a 0x1c7c11d86e30e3e) (w 0xe9c03d81008037 0xb541058278803f 0x6240f086390306 0xa6c12881c70332))) (q (q (w 0x1caa017c0b10e12 0xeac1dc80fd0076 0x864270810702ee 0xa6c384823b005e) (w 0x165c39c80190162 0x94400d871f000a 0x1b8c39e86bb013e 0x13441fd84bc8037)) (q (w 0x7dc37e82230d7e 0x1dec31c81070006 0x12742ab86970d1a 0x71c14783bd0b2e) (w 0x1439c83bd020e 0x12017c01b0e3e 0x6c38f802f0022 0x12741de87cc805f))))))) (q (q (q (q (q (q (w 0x1ce40a482190b3a 0x1c9c1478005026a 0xa2a01dc02f0036 0x57c0a74063893a) (w 0xff409e40318062 0x40318031002a 0x183c2e3813501d2 0x19b434687bd0d2e)) (q (w 0xa3c1de85570d2a 0x8da00ac59d093a 0x540b981b5010a 0xb542dd85d90c82) (w 0xbcc111888f0426 0x18e42e380c50f9a 0xef404685570d2e 0x4d439c859d093a))) (q (q (w 0xc385828f000a 0xec017801b0e4e 0x12741de809a802b 0x1c9c147803b002a) (w 0x6c0028739005e 0x842bf40158dc6 0x5200dc5150b02 0x56400a4021804a)) (q (w 0xfb421c80f8802b 0xb4c142804b00ca 0x19b400781630716 0xa0c2fc86130f7a) (w 0x14c2fb86310c6e 0x127404d85d110c6 0x54097823b0b3a 0x1c7c010821902f2)))) (q (q (q (w 0x3e37180050e72 0x4404a401580ce 0x1c7c00280150006 0x1c38782f28043) (w 0x1a5c31c814d03aa 0x6cc39c84970aae 0x6340008735026a 0x16740618143001e)) (q (w 0x1c7c001870b077a 0x72400a80050042 0x3c00180210e16 0x340074001804a) (w 0x9602a86ba8043 0x1c7c01282590d85 0x400284970042 0x10414340258e72))) (q (q (w 0xa4c35d402f8e6a 0xa64130801c8063 0x7601780b301d2 0xaa017c0430385) (w 0xae2ce86bb026a 0x91c09c879d005d 0xac1408251005f 0x76270809f003a)) (q (w 0x1a5c31c80a305e5 0x4d42ce849b106e 0xba015c0030e16 0x1c2c0158733029a) (w 0x1b0c05f800301d2 0x1cec38f8021003a 0x6cc0028739004a 0x760ac8001001e))))) (q (q (q (q (w 0x8602284bb0ea5 0x1564010813f0a3d 0x952010c2a30b42 0x17410081db00ea) (w 0x1f3c2bf8117023a 0x16842ac84bb0a2a 0x1cec01082030e6a 0x114123873a8043)) (q (w 0x1aea012c00f013e 0x84012873d0022 0x1404f801d001e 0x125c43480148043) (w 0x1ce400e80010042 0xa8c0234015800a 0x8a010c09f001e 0xd9c1a3843b0756))) (q (q (w 0xb41ad866d09d2 0x16c28f86370a76 0xb54215811d0e6a 0x14543e7857f0406) (w 0x7409780010962 0x156400a80050b3a 0x1cec01080310b42 0x4435b4023801e)) (q (w 0x28c20240258e66 0x16742ab86970c72 0x9401883b90936 0x1ce439d80210046) (w 0x1404f801d001e 0x21a40334015802a 0x1439c8015092e 0x1c7c00e8001001e)))) (q (q (q (w 0xef42cc80688003 0x560ba8000801f 0x7604f82c10001 0x1b8c0008197013d) (w 0x41a7873c8043 0x8c16087488047 0x15b2011c09f0002 0x40ba83ff01b2)) (q (w 0x8424e8179013e 0x8c2c7873909c2 0x5404f4023800a 0x7600e873c802b) (w 0x7400a80d502dd 0x1439c80210046 0x27c0e88000800b 0x13438f4001800a))) (q (q (w 0xffc2da871a800b 0x4439280110256 0x8bc1c380ae8023 0x34200ac561041e) (w 0x122c2a783230712 0x12a428a80350eb2 0x40a00ec00108be 0x2010c1e70ac2)) (q (w 0x11f40004023890a 0xae18d8000804b 0x2016c4ff0001 0x62c000402f847e) (w 0xd60ce80008063 0x201dc47b0001 0x13b400040418906 0x11612b80008087)))))) (q (q (q (q (q (w 0x2023c81d0001 0xd84000404b8baa 0x14e1448000809b 0x202ac1530001) (w 0x43c000405b8216 0x19604e800080c7 0x2033c4a90001 0x12ac00040699046)) (q (w 0x1d6082800080e7 0x203bc45f0001 0x2b4000407b83c6 0x2361218000810b) (w 0x2047c1bb0001 0x59c00040958342 0x27613480008137 0x2044c0890001))) (q (q (w 0x71400040a382aa 0x2b60cd80008157 0x2057c0df0001 0x1ac00040b58372) (w 0x2fe064800080d7 0x2062c2bf0001 0x157c12d4001806e 0xde3a680c5014a)) (q (w 0x94400e809d0156 0xa541de8070814b 0x1b02038c3ff0b1e 0xffc03886b701ca) (w 0x1c643d81d10b1e 0x74c0fc807d00c9 0xacc0298007068e 0x5d403881e70042)))) (q (q (q (w 0x9e400e81970dc6 0x17c0d7829704a2 0x214105402185be 0x9e40d780a50042) (w 0xa5c0e882df00be 0x8639e870304a2 0x2b2038c08d0dc5 0x1cc05a80ab006e)) (q (w 0x4201bc09d00d2 0x4601b8071052a 0x8a034c08d0175 0x8e0298347005e) (w 0x1142af809b0cb5 0x71c00880150046 0x94400e8077015a 0x21ec01e80048023))) (q (q (w 0x52c034858f00e2 0x157c0294005806e 0x7a017c0c5074e 0x9c024806d00b2) (w 0x8442c4401f8056 0x124c0d8827100ba 0x13402780a30a36 0xc8c031826f003e)) (q (w 0xbc2a2801d006e 0x94400a80b303ea 0x1d34032802b00ee 0x7d40fe802f0712) (w 0x1dc12880150166 0x7740438048803f 0x2041b28033004e 0x8440764027868e))))) (q (q (q (q (w 0x9c28d84c5014e 0xe2404d874d0056 0x3cc2b182e7051a 0x5400e803700c6) (w 0x7e00f807704a2 0xbc2af81f9068d 0x7c01a874d018a 0x1dc0088005002a)) (q (w 0x1aec0038251003a 0x15841c3828c800f 0x1fc011401180ee 0x148428d81de802b) (w 0x1c9200fc1fd00d6 0x18e42ed8029031e 0x162c2ab86970d26 0x2428582110b06))) (q (q (w 0x9742b182e700d6 0x18c37180f310f6 0x7c01b814b00d2 0x4400a801d000a) (w 0x94403b803102d6 0x9ac0094005835e 0x1600386bb000a 0x157c079821d068d)) (q (w 0x1d34062802f0ac6 0x21438480ad0062 0x1cf400880050162 0x9d2002c7030042) (w 0x12003c73b10f6 0x168400040038006 0x156404d80c48003 0xe1c0748088800b)))) (q (q (q (w 0x2402380048013 0x22a001c09f0006 0x6c02540058946 0x262ac873b1106) (w 0x207a008c3db04c5 0x25407f401380ee 0x424009821b00b6 0xa9a00ac51500ce)) (q (w 0x11a00dc559005a 0x15fa00ec55900ae 0x8f4107824d0236 0x2da00fc1e90ab2) (w 0x1374047402185aa 0x14840604023899a 0x594357402780ee 0x18c14c81188053))) (q (q (w 0xaea015c251035a 0x27c0ba802d8006 0x2c05e80dc805f 0x1cec28a80670916) (w 0x6411d80fd000a 0x94403b871f0b1e 0x3437180850536 0x5d439a87090062)) (q (w 0xc04f802f0152 0xce0ba871e800b 0x8ec03086a90ad5 0x163425184dd0066) (w 0x1400a873b04ba 0x3437181c70186 0x2a40ba870902da 0x4a002c09f005e))))))))) (q (q (q (q (q (w 0xeac01f873b00ce 0x25c13c80e105aa 0x2c00c80bd01fa 0x1b8c01880050e4e) (w 0x214054870902ea 0x944017800d0536 0xa540bd4005813e 0x1aec2c780910256)) (q (w 0x2e400181270e6a 0xa5c16f82790dc6 0x1aea009c02b04a2 0x163426e8017802e) (w 0x4c00a873b0e6a 0x1aea009c00303a2 0x163c00187350266 0x8c00b4019800a))) (q (q (w 0x5e001858d0e6a 0x49403c88130ff9 0x5439d858d002e 0x1cd405d80290032) (w 0x1401580030026 0x1592009c73d013e 0x94416f805f03d6 0x6440054015810a)) (q (w 0x23c07a81f1002f 0xa6c1288077015a 0x1fb40794019810a 0x8e14d8251017a) (w 0xbe28a86d50015 0x142c018c6cd0015 0x8c017873b026e 0x1b8c04280730032)))) (q (q (q (w 0x5439a8403001a 0xa7c38f402f8006 0x3437182ef0d1a 0x1caa019c0030e6a) (w 0x1c2c680330766 0x3403a80338e76 0xc201ac0030e6a 0x8c019851500ce)) (q (w 0x214006802f006a 0xbe00180150e6a 0x2c0d7811f01e5 0x8e042829b0046) (w 0x26403783b30041 0x1cec04987090e66 0x8c03a80ad0032 0x1cd4371802f0e4e))) (q (q (w 0x14009800d002a 0xaa002c003013e 0x2214002400d801a 0x128c0074013813e) (w 0x2ec01480510012 0xc16087350d76 0x15dc05f4009801a 0x2f402b8279068e)) (q (w 0x15cc02a81510016 0x1cc128855900ee 0xa6c055807b015e 0x19400b400b8572) (w 0x15d4021801d03be 0x2401382b90016 0x94400180770022 0x2bc0398559018a))))) (q (q (q (w 0x27c00280ab00f6 0x7403240098026 0x192005c0250082 0x3e3848039017a) (w 0x3c050801f0719 0xc004802d045a 0x142ac80c50582 0x32c0924009813e)) (q (w 0x1cd435d80bb0052 0x44132800e8023 0xb040068009110a 0x460018005013e) (w 0x1dac34680d70e3d 0x1c00880830726 0xebc1fc80010e76 0x3400182c10e6a))) (q (q (w 0x1404f8009110a 0xc16082ba8003 0x7a003c09f000a 0x2641c6871501b6) (w 0x314001870901ea 0x15fa006c29b0ab2 0x3c2ba848903e6 0x194136803b04fe)) (w 0x2c00681e90ab2 0x2140f4801b063a 0x27c0048001000e 0x18077000a)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h59 h60 h94 h107 h122
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u91 := (R (R (R Z4042 u27 27) u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u115 := (R (R (R Z4142 u43 43) u51 51) u107 107)
  have u127 := (R (R (R Z4146 u43 43) u63 63) u107 107)
  have good : Claims4 f s2369361 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u71 Z1165 71),Z2346,Z3472⟩,⟨(R u65 Z424 65),Z1394,Z2590,Z3828⟩,⟨Z700,Z1726,Z2797,Z4022⟩,⟨Z884,Z2057,(R u127 (R Z3259 u123 123) 127),Z884⟩⟩,⟨⟨(R u65 Z69 65),Z1197,Z2376,Z3568⟩,⟨Z469,(R u91 Z1428 91),(R u60 Z2664 60),Z3875⟩,⟨Z758,(R (R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43) u51 51),(R u127 (R u115 Z2850 115) 127),Z4072⟩,⟨Z915,(R Z2164 u122 122),(R u127 Z3292 127),Z915⟩⟩,⟨⟨Z185,Z1224,Z2463,Z3635⟩,⟨(R (R Z541 u67 67) u107 107),(R u94 Z1539 94),(R u101 Z2732 101),Z3956⟩,⟨Z788,(R u101 Z1891 101),Z2911,Z4149⟩,⟨Z996,Z2260,Z3333,Z996⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1310 u25 25) u30 30) u58 58),(R u121 Z2519 121),Z3733⟩,⟨Z595,(R u127 Z1588 127),Z2771,Z3990⟩,⟨(R u1 Z817 1),(R u101 Z1938 101),(R u127 (R u121 Z3143 121) 127),(R u1 Z817 1)⟩,⟨Z1076,(R u101 Z2313 101),Z3390,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u71 Z1172 71),Z2358,Z3509⟩,⟨Z444,Z1408,(R u115 Z2627 115),Z3854⟩,⟨(R u7 Z719 7),(R Z1734 u33 33),Z2804,Z4030⟩,⟨Z895,(R u121 Z2100 121),(R u127 (R Z3263 u123 123) 127),Z895⟩⟩,⟨⟨Z141,Z1205,Z2381,Z3610⟩,⟨Z478,Z1447,(R u115 Z2674 115),Z3879⟩,⟨Z770,Z1834,Z2881,Z4105⟩,⟨(R u91 Z948 91),(R Z2169 u122 122),(R u127 Z3299 127),(R u91 Z948 91)⟩⟩,⟨⟨(R Z192 u67 67),Z1228,Z2468,Z3658⟩,⟨Z554,(R u94 Z1543 94),(R u101 Z2745 101),Z3962⟩,⟨Z795,(R u37 Z1906 37),(R u121 Z2942 121),Z4163⟩,⟨Z1018,(R (R Z2270 u107 107) u124 124),Z3351,Z1018⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z1314 u30 30) u58 58),(R u121 Z2532 121),Z3759⟩,⟨Z609,(R u127 (R u91 Z1597 91) 127),Z2781,Z3995⟩,⟨(R u65 Z853 65),Z2028,(R (R Z3179 u58 58) u61 61),(R u65 Z853 65)⟩,⟨(R Z1098 u30 30),Z2329,Z3425,(R Z1098 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1184,Z2366,Z3525⟩,⟨Z453,(R u60 Z1412 60),(R (R u115 Z2645 115) u123 123),Z3861⟩,⟨(R u71 Z736 71),Z1750,(R u127 Z2834 127),(R (R Z4057 u43 43) u107 107)⟩,⟨Z903,(R (R Z2138 u41 41) u58 58),(R u60 Z3277 60),Z903⟩⟩,⟨⟨Z161,Z1213,(R u127 Z2418 127),Z3615⟩,⟨Z482,Z1499,(R u115 Z2680 115),Z3942⟩,⟨Z775,Z1846,Z2892,Z4110⟩,⟨(R u115 (R u91 Z961 91) 115),Z2236,Z3317,(R u115 (R u91 Z961 91) 115)⟩⟩,⟨⟨Z288,(R u121 (R u91 Z1265 91) 121),Z2478,Z3670⟩,⟨Z569,(R u94 Z1550 94),Z2758,(R (R Z3972 u43 43) u107 107)⟩,⟨Z799,(R u37 Z1912 37),(R u60 (R u59 Z3058 59) 60),Z799⟩,⟨Z1022,(R u37 Z2278 37),Z3372,Z1022⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1372 91),(R (R Z2562 u49 49) u58 58),Z3776⟩,⟨(R Z651 u69 69),(R Z1628 u30 30),Z2788,Z4002⟩,⟨Z866,Z2048,(R (R Z3184 u30 30) u58 58),Z866⟩,⟨(R u94 Z1111 94),Z2336,Z3437,(R u94 Z1111 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1193,Z2370,Z3551⟩,⟨Z459,(R u91 Z1422 91),Z2660,Z3866⟩,⟨(R u71 Z748 71),Z1756,(R u127 Z2841 127),Z4063⟩,⟨Z907,Z2144,(R u60 Z3281 60),Z907⟩⟩,⟨⟨Z181,Z1220,Z2459,Z3619⟩,⟨Z493,(R u94 Z1533 94),Z2689,Z3951⟩,⟨Z780,Z1870,Z2906,(R (R Z4141 u43 43) u107 107)⟩,⟨Z989,(R u60 Z2240 60),Z3322,Z989⟩⟩,⟨⟨(R u71 Z320 71),(R u121 (R u91 Z1276 91) 121),Z2485,Z3710⟩,⟨Z575,Z1556,Z2766,Z3980⟩,⟨Z803,(R u101 Z1933 101),(R u127 (R u121 Z3132 121) 127),Z803⟩,⟨Z1056,(R u101 Z2304 101),Z3384,Z1056⟩⟩,⟨⟨(R u1 Z392 1),(R (R u91 Z1390 91) u123 123),(R Z2567 u58 58),Z3810⟩,⟨(R Z676 u30 30),Z1637,Z2793,Z4013⟩,⟨Z877,Z2053,(R u127 Z3251 127),Z877⟩,⟨(R u7 Z1146 7),Z2342,Z3452,(R u7 Z1146 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u71 Z1167 71),Z2348,Z3475⟩,⟨Z440,Z1405,(R Z2591 u122 122),Z3829⟩,⟨(R u7 Z707 7),Z1728,Z2798,(R (R Z4026 u43 43) u107 107)⟩,⟨Z891,(R Z2058 u103 103),(R u127 (R Z3260 u123 123) 127),Z891⟩⟩,⟨⟨(R u65 Z70 65),Z1199,Z2377,Z3569⟩,⟨Z470,Z1434,(R u60 Z2665 60),Z3876⟩,⟨Z761,(R (R (R (R Z1813 u67 67) u97 97) u103 103) u107 107),Z2859,Z4073⟩,⟨Z917,(R Z2166 u122 122),(R u127 Z3293 127),Z917⟩⟩,⟨⟨Z186,Z1225,Z2464,Z3641⟩,⟨Z546,(R u94 Z1540 94),(R u101 Z2734 101),Z3958⟩,⟨Z790,(R u101 Z1892 101),(R u121 Z2939 121),Z4151⟩,⟨Z1002,Z2262,Z3335,Z1002⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z1311 u25 25) u30 30) u58 58),(R u121 Z2523 121),Z3742⟩,⟨Z596,(R u127 Z1589 127),Z2772,(R (R Z3991 u43 43) u107 107)⟩,⟨(R u65 Z840 65),(R u101 Z1939 101),(R u127 (R u121 Z3144 121) 127),(R u65 Z840 65)⟩,⟨Z1079,(R u101 Z2320 101),Z3412,Z1079⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u71 Z1174 71),Z2359,Z3510⟩,⟨Z450,(R u60 Z1409 60),(R (R u115 Z2641 115) u123 123),Z3858⟩,⟨(R u7 Z722 7),(R Z1735 u33 33),Z2806,Z4032⟩,⟨Z899,(R u121 Z2109 121),Z3264,Z899⟩⟩,⟨⟨Z155,Z1209,Z2382,Z3612⟩,⟨Z479,(R (R (R Z1469 u25 25) u30 30) u61 61),(R u115 Z2676 115),Z3881⟩,⟨Z771,Z1843,Z2883,(R (R Z4106 u43 43) u107 107)⟩,⟨(R u115 Z950 115),Z2223,(R u127 Z3300 127),(R u115 Z950 115)⟩⟩,⟨⟨Z261,Z1229,Z2473,Z3661⟩,⟨Z557,(R u94 Z1544 94),Z2748,Z3964⟩,⟨Z796,(R u37 Z1908 37),(R u121 Z2943 121),Z796⟩,⟨Z1019,(R (R Z2273 u107 107) u124 124),Z3352,Z1019⟩⟩,⟨⟨(R u7 Z344 7),(R u94 Z1326 94),Z2541,Z3760⟩,⟨(R Z621 u5 5),(R u127 (R u91 Z1598 91) 127),Z2783,Z3997⟩,⟨Z859,(R Z2033 u39 39),(R (R (R Z3180 u30 30) u58 58) u61 61),Z859⟩,⟨(R Z1100 u30 30),Z2332,Z3427,(R Z1100 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1187,Z2367,Z3528⟩,⟨Z454,(R u60 Z1413 60),(R (R u115 Z2646 115) u123 123),Z3862⟩,⟨(R u71 Z739 71),Z1752,Z2836,Z4058⟩,⟨Z904,(R (R Z2140 u41 41) u58 58),Z3278,Z904⟩⟩,⟨⟨(R Z163 u3 3),Z1215,(R (R Z2430 u103 103) u107 107),Z3616⟩,⟨Z485,(R u94 Z1529 94),(R u115 Z2683 115),Z3944⟩,⟨Z776,Z1848,Z2898,Z4112⟩,⟨Z970,(R u60 Z2237 60),Z3318,Z970⟩⟩,⟨⟨Z291,(R u121 Z1270 121),Z2482,Z3689⟩,⟨Z570,(R u94 Z1551 94),Z2760,Z3973⟩,⟨Z800,(R u37 Z1913 37),(R u60 (R u59 Z3060 59) 60),Z800⟩,⟨Z1028,(R u37 Z2285 37),Z3373,Z1028⟩⟩,⟨⟨(R u71 Z369 71),(R u91 Z1378 91),(R (R Z2563 u49 49) u58 58),Z3778⟩,⟨Z652,(R Z1629 u30 30),Z2790,(R (R Z4009 u43 43) u107 107)⟩,⟨Z868,Z2049,(R u94 Z3199 94),Z868⟩,⟨(R u94 Z1119 94),Z2339,Z3439,(R u94 Z1119 94)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1194,Z2372,Z3563⟩,⟨Z460,(R u91 Z1423 91),(R u60 Z2661 60),Z3868⟩,⟨(R u71 Z749 71),Z1758,(R u127 (R u115 Z2843 115) 127),Z4067⟩,⟨Z908,Z2147,(R u60 Z3282 60),Z908⟩⟩,⟨⟨Z182,Z1221,Z2460,Z3620⟩,⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R u94 Z1534 94),Z2692,(R (R Z3952 u43 43) u107 107)⟩,⟨Z782,(R u37 Z1875 37),Z2907,(R (R Z4143 u43 43) u107 107)⟩,⟨Z992,Z2241,Z3327,Z992⟩⟩,⟨⟨(R u71 Z330 71),(R u121 (R u91 Z1277 91) 121),Z2486,Z3712⟩,⟨Z576,(R (R Z1579 u27 27) u63 63),Z2767,Z3983⟩,⟨Z804,(R u101 Z1934 101),(R u121 Z3136 121),Z804⟩,⟨(R Z1070 u69 69),(R u101 Z2307 101),Z3385,(R Z1070 u69 69)⟩⟩,⟨⟨(R u1 Z398 1),(R (R u91 Z1391 91) u123 123),Z2580,Z3823⟩,⟨(R u94 Z688 94),(R u94 Z1644 94),Z2794,Z4015⟩,⟨Z878,Z2054,(R u127 Z3252 127),Z878⟩,⟨(R u7 Z1149 7),Z2343,Z3458,(R u7 Z1149 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u71 Z1169 71),Z2353,Z3500⟩,⟨Z441,Z1406,(R Z2592 u122 122),Z3830⟩,⟨(R u7 Z710 7),Z1729,Z2799,Z4027⟩,⟨Z892,(R Z2059 u103 103),(R u127 Z3261 127),Z892⟩⟩,⟨⟨(R u65 Z71 65),Z1200,Z2378,Z3570⟩,⟨Z476,Z1437,Z2666,Z3877⟩,⟨Z764,Z1830,Z2878,Z4075⟩,⟨(R (R (R Z943 u3 3) u27 27) u51 51),(R Z2167 u122 122),(R u127 Z3294 127),(R (R (R Z943 u3 3) u27 27) u51 51)⟩⟩,⟨⟨Z187,Z1226,Z2465,Z3644⟩,⟨Z548,(R u94 Z1541 94),(R u101 Z2736 101),Z3960⟩,⟨Z791,(R u101 Z1901 101),(R u121 Z2940 121),Z4154⟩,⟨Z1012,Z2264,Z3337,Z1012⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z1312 u25 25) u58 58),(R u121 (R u115 Z2525 115) 121),Z3754⟩,⟨Z597,(R u91 Z1590 91),Z2778,Z3992⟩,⟨(R u65 Z845 65),(R u101 Z1941 101),(R u121 Z3149 121),(R u65 Z845 65)⟩,⟨Z1083,(R u101 Z2322 101),Z3422,Z1083⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1182,Z2361,Z3512⟩,⟨Z451,(R u60 Z1410 60),(R (R u115 Z2642 115) u123 123),Z3859⟩,⟨(R u7 Z723 7),(R Z1737 u33 33),(R (R (R Z2832 u39 39) u51 51) u63 63),Z4050⟩,⟨Z901,(R (R Z2112 u97 97) u107 107),(R u60 Z3275 60),Z901⟩⟩,⟨⟨Z158,Z1210,(R (R (R Z2408 u39 39) u43 43) u63 63),Z3613⟩,⟨Z480,(R (R (R Z1470 u25 25) u30 30) u61 61),(R u115 Z2677 115),Z3939⟩,⟨Z772,Z1844,Z2884,Z4107⟩,⟨(R u115 (R u91 Z952 91) 115),Z2234,Z3304,(R u115 (R u91 Z952 91) 115)⟩⟩,⟨⟨(R Z269 u5 5),Z1231,Z2476,Z3663⟩,⟨Z564,(R u94 Z1545 94),Z2753,Z3965⟩,⟨Z797,(R u37 Z1910 37),(R u121 Z2944 121),Z797⟩,⟨Z1020,(R (R Z2274 u107 107) u124 124),Z3353,Z1020⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1331 94),Z2553,Z3762⟩,⟨(R Z647 u69 69),Z1606,Z2784,Z3999⟩,⟨Z864,(R Z2034 u39 39),(R (R (R Z3181 u30 30) u58 58) u61 61),Z864⟩,⟨(R Z1102 u30 30),Z2333,Z3433,(R Z1102 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1189,Z2368,Z3534⟩,⟨Z455,(R u60 Z1414 60),Z2647,Z3863⟩,⟨(R u71 Z740 71),Z1754,(R u127 (R u115 Z2837 115) 127),Z4059⟩,⟨Z905,(R (R Z2141 u41 41) u58 58),Z3279,Z905⟩⟩,⟨⟨(R Z164 u3 3),Z1217,Z2435,Z3617⟩,⟨Z486,(R u94 Z1531 94),Z2685,Z3945⟩,⟨Z777,Z1849,Z2901,(R (R Z4132 u43 43) u107 107)⟩,⟨Z982,Z2238,Z3319,Z982⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1271 121),Z2483,Z3691⟩,⟨Z571,Z1553,Z2762,Z3974⟩,⟨Z801,(R u37 Z1915 37),(R u60 (R u59 Z3061 59) 60),Z801⟩,⟨Z1032,(R u37 Z2291 37),Z3380,Z1032⟩⟩,⟨⟨(R u71 Z370 71),(R u91 Z1384 91),(R Z2564 u49 49),Z3780⟩,⟨Z653,Z1631,Z2791,Z4010⟩,⟨Z875,Z2051,(R Z3205 u122 122),Z875⟩,⟨(R u7 Z1132 7),Z2340,Z3443,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1195,Z2373,Z3564⟩,⟨Z462,(R u91 Z1425 91),(R u60 Z2662 60),Z3873⟩,⟨(R u71 Z751 71),(R Z1760 u97 97),(R u115 Z2845 115),Z4070⟩,⟨Z910,Z2148,(R u60 Z3283 60),Z910⟩⟩,⟨⟨Z183,Z1222,Z2461,Z3632⟩,⟨(R u91 Z522 91),(R u94 Z1537 94),(R u37 Z2710 37),Z3953⟩,⟨Z785,(R u37 Z1885 37),Z2909,(R (R Z4145 u43 43) u107 107)⟩,⟨Z994,(R u60 Z2242 60),Z3328,Z994⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1288,Z2487,Z3713⟩,⟨Z593,(R u91 Z1584 91),Z2768,Z3984⟩,⟨Z805,(R u101 Z1936 101),(R u121 Z3137 121),Z805⟩,⟨(R Z1072 u69 69),(R u101 Z2310 101),Z3386,(R Z1072 u69 69)⟩⟩,⟨⟨(R u65 Z415 65),(R (R u91 Z1392 91) u123 123),(R Z2588 u122 122),Z3824⟩,⟨(R u94 Z694 94),Z1657,Z2795,Z4018⟩,⟨Z879,Z2055,(R u127 Z3257 127),Z879⟩,⟨(R u71 Z1161 71),Z2344,Z3469,(R u71 Z1161 71)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u71 Z1171 71),Z2356,Z3501⟩,⟨Z443,(R u60 Z1407 60),(R Z2593 u122 122),Z3832⟩,⟨(R u7 Z713 7),Z1732,Z2803,Z4028⟩,⟨Z894,(R u121 Z2096 121),(R u127 (R Z3262 u123 123) 127),Z894⟩⟩,⟨⟨Z87,Z1202,Z2380,Z3589⟩,⟨Z477,(R Z1446 u124 124),(R u60 Z2667 60),Z3878⟩,⟨Z768,Z1833,Z2880,Z4077⟩,⟨(R u91 Z945 91),(R Z2168 u122 122),(R u127 Z3298 127),(R u91 Z945 91)⟩⟩,⟨⟨(R Z188 u67 67),Z1227,Z2466,Z3651⟩,⟨Z551,(R u94 Z1542 94),(R u101 Z2742 101),Z3961⟩,⟨Z794,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u121 Z2941 121),Z4156⟩,⟨Z1017,Z2267,Z3339,Z1017⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z1313 u25 25) u30 30) u58 58),(R u121 (R u115 Z2529 115) 121),Z3756⟩,⟨Z598,(R u127 (R u91 Z1592 91) 127),Z2780,Z3993⟩,⟨(R u65 Z849 65),Z2011,Z3158,(R u65 Z849 65)⟩,⟨(R Z1097 u30 30),Z2325,Z3424,(R Z1097 u30 30)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1183,Z2362,Z3515⟩,⟨Z452,Z1411,(R (R u115 Z2644 115) u123 123),Z3860⟩,⟨(R u7 Z725 7),Z1749,(R u115 Z2833 115),Z4056⟩,⟨Z902,Z2117,(R u60 Z3276 60),Z902⟩⟩,⟨⟨Z160,Z1212,(R u127 Z2411 127),Z3614⟩,⟨Z481,(R (R (R Z1472 u25 25) u30 30) u61 61),(R u115 Z2679 115),Z3940⟩,⟨Z774,Z1845,Z2885,Z4108⟩,⟨(R u115 (R u91 Z958 91) 115),(R u60 Z2235 60),(R Z3316 u124 124),(R u115 (R u91 Z958 91) 115)⟩⟩,⟨⟨Z284,Z1232,Z2477,Z3665⟩,⟨Z567,(R u94 Z1546 94),Z2755,Z3968⟩,⟨Z798,(R u37 Z1911 37),(R (R (R u121 Z2945 121) u122 122) u123 123),Z798⟩,⟨Z1021,Z2276,Z3359,Z1021⟩⟩,⟨⟨(R u71 Z366 71),(R Z1338 u122 122),Z2560,Z3763⟩,⟨(R Z650 u69 69),Z1614,Z2786,Z4001⟩,⟨Z865,(R Z2035 u39 39),(R (R (R Z3183 u30 30) u58 58) u61 61),Z865⟩,⟨(R u94 Z1104 94),Z2335,Z3434,(R u94 Z1104 94)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1191,Z2369,Z3545⟩,⟨Z456,(R u91 Z1421 91),(R u60 Z2658 60),Z3864⟩,⟨(R u71 Z742 71),Z1755,(R u115 Z2839 115),Z4061⟩,⟨Z906,(R (R Z2142 u41 41) u58 58),Z3280,Z906⟩⟩,⟨⟨Z179,Z1219,Z2458,Z3618⟩,⟨Z491,(R u94 Z1532 94),Z2686,Z3948⟩,⟨Z778,Z1853,Z2903,(R (R Z4140 u43 43) u107 107)⟩,⟨Z986,(R u60 Z2239 60),Z3321,Z986⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u121 (R u91 Z1274 91) 121),Z2484,Z3708⟩,⟨Z572,Z1555,Z2764,Z3976⟩,⟨Z802,(R u101 Z1932 101),(R u60 (R Z3078 u58 58) 60),Z802⟩,⟨(R Z1046 u5 5),(R (R Z2299 u41 41) u61 61),Z3382,(R Z1046 u5 5)⟩⟩,⟨⟨Z386,(R (R u91 Z1389 91) u123 123),(R (R Z2565 u49 49) u58 58),Z3783⟩,⟨(R Z673 u30 30),(R Z1632 u30 30),Z2792,Z4011⟩,⟨Z876,Z2052,(R u127 Z3246 127),Z876⟩,⟨(R u7 Z1137 7),Z2341,Z3446,(R u7 Z1137 7)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1196,Z2374,Z3566⟩,⟨Z467,(R u91 Z1426 91),Z2663,Z3874⟩,⟨Z754,(R Z1761 u97 97),(R u127 Z2847 127),(R (R Z4071 u43 43) u107 107)⟩,⟨Z913,Z2150,Z3284,Z913⟩⟩,⟨⟨Z184,Z1223,Z2462,Z3633⟩,⟨(R u91 Z525 91),(R u94 Z1538 94),(R u101 Z2729 101),Z3954⟩,⟨Z787,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2910,Z4147⟩,⟨Z995,(R u60 Z2243 60),Z3331,Z995⟩⟩,⟨⟨(R u7 Z335 7),Z1302,(R u121 (R u115 Z2516 115) 121),Z3715⟩,⟨Z594,(R u127 (R u91 Z1586 91) 127),Z2770,Z3987⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),(R u127 (R u121 Z3142 121) 127),(R u1 Z814 1)⟩,⟨(R Z1073 u69 69),(R u101 Z2311 101),Z3388,(R Z1073 u69 69)⟩⟩,⟨⟨(R u65 Z418 65),(R (R u91 Z1393 91) u123 123),(R Z2589 u122 122),Z3827⟩,⟨(R u94 Z697 94),Z1712,Z2796,Z4019⟩,⟨Z882,Z2056,(R u127 (R Z3258 u123 123) 127),Z882⟩,⟨(R u71 Z1163 71),Z2345,Z3470,(R u71 Z1163 71)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
