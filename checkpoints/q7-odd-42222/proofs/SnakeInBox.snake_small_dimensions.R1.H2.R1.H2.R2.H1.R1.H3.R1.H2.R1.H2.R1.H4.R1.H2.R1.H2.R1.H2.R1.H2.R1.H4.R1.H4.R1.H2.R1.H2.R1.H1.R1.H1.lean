import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2337941 : Store4 := (node (node (node (node (node (lf 155653) (lf 837765199746654370) (lf 122060287819926) (lf 3178785)) (node (lf 1234000593027235859) (lf 97318390276241) (lf 141302345474257) (lf 3514795)) (node (lf 121506572230797) (lf 68723839311925) (lf 68726792233005) (lf 105564391079976)) (node (lf 11476983971) (lf 1646791) (lf 17248805055) (lf 11476983971))) (node (node (lf 1122313) (lf 97318390243469) (lf 14967070875) (lf 3375413)) (node (lf 117108257235091) (lf 1387141674136010772) (lf 13134568226422339960868) (lf 3441009)) (node (lf 4228112411) (lf 139101174472877) (lf 9298240007368016167084) (lf 102266661453876)) (node (lf 95119098552483) (lf 15705260236) (lf 8657969217) (lf 95119098552483))) (node (node (lf 900812294115631236) (lf 7449468967) (lf 139103053766813) (lf 3547567)) (node (lf 87421443301523) (lf 3825541145) (lf 7584161865) (lf 3441021)) (node (lf 35736342732825) (lf 12953575583) (lf 1958063) (lf 105565599039546)) (node (lf 161631296610338) (lf 8707854109071898083468) (lf 3285391) (lf 161631296610338))) (node (node (lf 3288473609) (lf 62125695672361) (lf 15101321435) (lf 3178833)) (node (lf 7969822190145161560200) (lf 855787295844155546) (lf 1630363545496281130) (lf 131951596797976)) (node (lf 123705863938201) (lf 9445602264933595545760) (lf 1876181) (lf 138551887888456)) (node (lf 8560081976655523119240) (lf 1744981) (lf 3211535) (lf 8560081976655523119240)))) (node (node (node (lf 1335443) (lf 1417261) (lf 14564368537) (lf 3359011)) (node (lf 1220629) (lf 132503030833297) (lf 9445746397716005191840) (lf 3457381)) (node (lf 121506572181645) (lf 68723570810909) (lf 130307900350637) (lf 125355600674856)) (node (lf 29139809902627) (lf 12101532530700077023300) (lf 17181687998) (lf 29139809902627))) (node (node (lf 40134926016521) (lf 130304812884109) (lf 68725987057755) (lf 3506485)) (node (lf 99516339658901) (lf 12685058213) (lf 15973810374) (lf 3375481)) (node (lf 10805829787) (lf 139100905971869) (lf 9298240007367613317292) (lf 123157382692916)) (node (lf 125905692565667) (lf 7315628109) (lf 17249050849) (lf 125905692565667))) (node (node (lf 95117487743109) (lf 16040468655) (lf 139103322218701) (lf 3211591)) (node (lf 1253401) (lf 106115288604825) (lf 13282160193960214593576) (lf 3383707)) (node (lf 53328528744465) (lf 1581121) (lf 111225898279995991999184944) (lf 125356808634426)) (node (lf 1384489) (lf 12396644407632368042000) (lf 3416479) (lf 1384489))) (node (node (lf 82209907429036952849055752) (lf 62126769446953) (lf 1827035) (lf 3391829)) (node (lf 102815008792731) (lf 103366643761306) (lf 130857723322538) (lf 98966515908636)) (node (lf 106113677861009) (lf 1613893) (lf 1056873) (lf 138552693194836)) (node (lf 1400875) (lf 186923151433748) (lf 3326223) (lf 1400875)))) (node (node (node (lf 4630585349) (lf 90673421238059478307651620) (lf 123709622493385) (lf 3326247)) (node (lf 29139004497941) (lf 132504104607889) (lf 1876069) (lf 3309929)) (node (lf 8117414157133615939732) (lf 103916399665325) (lf 132507057823917) (lf 1409068)) (node (lf 29140078370853) (lf 119310502125765) (lf 2105473) (lf 29140078370853))) (node (node (lf 92918464454789) (lf 8707709974640019669132) (lf 53332555767837) (lf 3244351)) (node (lf 99516339626117) (lf 35737953542169) (lf 15973531814) (lf 3473785)) (node (lf 12819095703) (lf 35738356244527) (lf 201218077835310) (lf 1523770)) (node (lf 99517145063557) (lf 15906513101) (lf 17248821441) (lf 99517145063557))) (node (node (lf 112711552966797) (lf 16040583343) (lf 139103053717661) (lf 3424585)) (node (lf 10330428900450345598984) (lf 105565532782744) (lf 16175145129) (lf 98966247473176)) (node (lf 87046201075363972919820304) (lf 96718788228421268288241712) (lf 9445818464107210014896) (lf 116561118134336)) (node (lf 57727112224777) (lf 123709085556881) (lf 3547567) (lf 57727112224777))) (node (node (lf 10805715081) (lf 91882494649641645491191824) (lf 12987084341976450695200) (lf 3539285)) (node (lf 120409073885339) (lf 68723839311931) (lf 59930565189677) (lf 116558702215196)) (node (lf 8265006124671624773776) (lf 11953940561512800755716) (lf 68726792364093) (lf 131956697071716)) (node (lf 10994736874783114616866) (lf 990910679573102740) (lf 3277079) (lf 10994736874783114616866)))) (node (node (node (lf 11074084997) (lf 97318390292621) (lf 6241869851) (lf 3309867)) (node (lf 46732801155093) (lf 11363464596172608667668) (lf 1603340847951945796) (lf 3244399)) (node (lf 2214846491) (lf 106115557138605) (lf 139104127590573) (lf 125355869110316)) (node (lf 55528894308389) (lf 181426532859980) (lf 70926889525345) (lf 55528894308389))) (node (node (lf 110511187435657) (lf 4228259887) (lf 123709890978005) (lf 3350935)) (node (lf 7822230220957683957892) (lf 3825639449) (lf 62129454227497) (lf 3219847)) (node (lf 35736342749209) (lf 106115691405487) (lf 1974511) (lf 1835104)) (node (lf 8412526037914533249156) (lf 13758931085) (lf 3187075) (lf 8412526037914533249156))) (node (node (lf 1302673) (lf 62125695688745) (lf 9298167940976408625308) (lf 3244363)) (node (lf 6789122479188201341064) (lf 1414164371881811994) (lf 132506789159081) (lf 109961363914776)) (node (lf 123705863954585) (lf 106115691389105) (lf 9445818463007429755056) (lf 138551351017536)) (node (lf 89464347826477860678565896) (lf 132506252353681) (lf 3178765) (lf 89464347826477860678565896))) (node (node (lf 14027071633) (lf 106114751783081) (lf 123710025212065) (lf 3318163)) (node (lf 18143888236565) (lf 68723570860077) (lf 68727060930637) (lf 94569274638376)) (node (lf 2886000675) (lf 1026937276964864197) (lf 1711436585126035516) (lf 2886000675)) (node (lf 129204227498147) (lf 14966907031) (lf 3490073) (lf 129204227498147))))) (node (node (node (node (lf 141839281831940) (lf 1053937981860438178) (lf 14899789974) (lf 3211553)) (node (lf 10134659219) (lf 132503030833321) (lf 123709890896033) (lf 3375461)) (node (lf 121508719730843) (lf 68723839311917) (lf 132507057873125) (lf 109962437656616)) (node (lf 93469629776035) (lf 57729796874309) (lf 16040845503) (lf 93469629776035))) (node (node (lf 22541666164741) (lf 130304007577765) (lf 122060556427418) (lf 3391797)) (node (lf 99516339626131) (lf 11363464596172608667668) (lf 1062977070777794724) (lf 3457393)) (node (lf 4228112407) (lf 139101174472861) (lf 8855504637150434525356) (lf 105565196386356)) (node (lf 99517145063587) (lf 1679437) (lf 8657838145) (lf 99517145063587))) (node (node (lf 1155085) (lf 11879702699) (lf 123709890928845) (lf 3178821)) (node (lf 10268893331) (lf 106115288703145) (lf 7584161833) (lf 3473789)) (node (lf 53328528777241) (lf 12819325103) (lf 1974385) (lf 109963645616186)) (node (lf 11342766243) (lf 1712209) (lf 3293443) (lf 11342766243))) (node (node (lf 3288604689) (lf 35737416605713) (lf 15101321435) (lf 3211601)) (node (lf 1269787) (lf 104466222637226) (lf 16040960235) (lf 138548666662936)) (node (lf 106113677893777) (lf 9445602264933595480224) (lf 1876149) (lf 123159530176596)) (node (lf 8560118005452542083208) (lf 51132995510293) (lf 3244303) (lf 8560118005452542083208)))) (node (node (node (lf 10872832132) (lf 59926403964965) (lf 15101272265) (lf 3424547)) (node (lf 29138736029715) (lf 106114751733905) (lf 9445746397716005126304) (lf 3506533)) (node (lf 121508719730837) (lf 68723570745373) (lf 139104127639725) (lf 131952670539816)) (node (lf 55528088969251) (lf 12101532526851584983048) (lf 140753462083774) (lf 55528088969251))) (node (node (lf 40134926082057) (lf 6936768500368374268044) (lf 68725718605909) (lf 3522869)) (node (lf 117108525703317) (lf 846777897163456660) (lf 15973810342) (lf 3408249)) (node (lf 12819112095) (lf 139100905906333) (lf 1957999) (lf 125356405981236)) (node (lf 99517413531813) (lf 7315496973) (lf 17249050817) (lf 99517413531813))) (node (node (lf 95118293082253) (lf 11745452199) (lf 123709890863261) (lf 3227975)) (node (lf 18143619751945) (lf 105565532881064) (lf 16175145189) (lf 85772107743256)) (node (lf 53330676293657) (lf 35738356260921) (lf 111225898279995991730552880) (lf 131953878499386)) (node (lf 26940786663433) (lf 12396716465226405969936) (lf 3449251) (lf 26940786663433))) (node (node (lf 10805715085) (lf 62125695639569) (lf 1826975) (lf 3424597)) (node (lf 120407194837147) (lf 1548349) (lf 1941613) (lf 1277980)) (node (lf 123705863905425) (lf 55531042054213) (lf 860217) (lf 125359358771296)) (node (lf 32438613270563) (lf 186922681532436) (lf 3490065) (lf 32438613270563)))) (node (node (node (lf 2483134469) (lf 90673421238059478307651596) (lf 123709622493337) (lf 3408169)) (node (lf 46731190542357) (lf 1482805) (lf 59930430971973) (lf 3359083)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 139104396091597) (lf 102266124582956)) (node (lf 24741763391493) (lf 8560262142083443769540) (lf 8658067569) (lf 24741763391493))) (node (node (lf 92919001325701) (lf 8707709976289488437388) (lf 68725987057693) (lf 3277119)) (node (lf 117108525670533) (lf 4362543157) (lf 1908841) (lf 3506553)) (node (lf 14966841503) (lf 35738356244511) (lf 16175194347) (lf 1572928)) (node (lf 125905424130181) (lf 14027432077) (lf 141304224686273) (lf 125905424130181))) (node (node (lf 918828891648401540) (lf 1450033) (lf 139103053652125) (lf 3490121)) (node (lf 10330428900450345582600) (lf 1531963) (lf 15638012073) (lf 1245208)) (node (lf 106113677910173) (lf 96718788228421268288241696) (lf 8892402629997261095088) (lf 123158187999296)) (node (lf 57727649128457) (lf 132506252353737) (lf 3178761) (lf 57727649128457))) (node (node (lf 11879456905) (lf 97318524526761) (lf 12987084341976316379168) (lf 3440987)) (node (lf 981871590655615122) (lf 33539064504365) (lf 68726792478765) (lf 123155772080156)) (node (lf 1335331) (lf 117111747322053) (lf 1711438235534458972) (lf 138553766936676)) (node (lf 102816082665643) (lf 14967054535) (lf 3375385) (lf 102816082665643)))) (node (node (node (lf 13221601413) (lf 95119232770189) (lf 1558297154291458074) (lf 3522861)) (node (lf 46732801187861) (lf 1387141674337476644) (lf 1603340847951945764) (lf 3285391)) (node (lf 2214846487) (lf 106115557138589) (lf 130307497500845) (lf 131952938975276)) (node (lf 55528088969221) (lf 1794253) (lf 70926889525313) (lf 55528088969221))) (node (node (lf 110512261177481) (lf 7449485359) (lf 139103322218715) (lf 3408193)) (node (lf 1237015) (lf 35737953443865) (lf 7047258185) (lf 3375485)) (node (lf 53328528793625) (lf 106115691405471) (lf 16175194287) (lf 1867876)) (node (lf 8412526040113556504708) (lf 15906611405) (lf 3195139) (lf 8412526040113556504708))) (node (node (lf 1433745) (lf 62126769446959) (lf 1826911) (lf 3260747)) (node (lf 7969714099905612644488) (lf 1414163272302936090) (lf 1925227) (lf 116558433779736)) (node (lf 123708011454623) (lf 141300197744825) (lf 2072805) (lf 116561655005256)) (node (lf 101716168335497) (lf 1080987069898653896) (lf 3195149) (lf 101716168335497))) (node (node (lf 14027202705) (lf 132503030849705) (lf 123710025113761) (lf 3408225)) (node (lf 51129237069845) (lf 68723570860061) (lf 68727060930605) (lf 98967321215016)) (node (lf 1306066984232058915) (lf 1026932878649892996) (lf 14020102025498287898684) (lf 1306066984232058915)) (node (lf 129205167038635) (lf 14899937478) (lf 3522841) (lf 129205167038635))))) (node (node (node (node (lf 1204357) (lf 1053944579064430763) (lf 15101272277) (lf 3277089)) (node (lf 10403094675) (lf 106114751766673) (lf 9445746397716005191888) (lf 3391845)) (node (lf 121506840682645) (lf 68723839311901) (lf 139104396091627) (lf 116559507521576)) (node (lf 1351717) (lf 57729259970569) (lf 17181819102) (lf 1351717))) (node (node (lf 22541666230281) (lf 130304007577741) (lf 1810525) (lf 3424565)) (node (lf 117108525670547) (lf 12416622741) (lf 15637995687) (lf 3482023)) (node (lf 6375596055) (lf 103915996946589) (lf 9298240007368015970476) (lf 109963242962996)) (node (lf 125905424130211) (lf 6241755205) (lf 70926084087873) (lf 125905424130211))) (node (node (lf 9887797112474236461060) (lf 11879702695) (lf 139103322218709) (lf 3227973)) (node (lf 10671562903) (lf 106115288703129) (lf 62129453998121) (lf 3506557)) (node (lf 53330676293661) (lf 12819325087) (lf 62129722695729) (lf 116560715481146)) (node (lf 11745435815) (lf 62128917192777) (lf 3326211) (lf 11745435815))) (node (node (lf 5436088337) (lf 62126769446957) (lf 1843423) (lf 3244369)) (node (lf 10404368998033204142098) (lf 104466222637210) (lf 15906726059) (lf 92369446043676)) (node (lf 123705863938193) (lf 9445602264933327044768) (lf 1745077) (lf 125358553464916)) (node (lf 8560118009301034123400) (lf 186923151433796) (lf 3260687) (lf 8560118009301034123400)))) (node (node (node (lf 1409359877) (lf 59926672416805) (lf 15101272217) (lf 3227943)) (node (lf 46730922074131) (lf 132504104607913) (lf 9445746397715736690848) (lf 3539301)) (node (lf 121508719730829) (lf 106115557187757) (lf 139104396091621) (lf 138549740404776)) (node (lf 55528357404707) (lf 12101532530700077023240) (lf 140753462083774) (lf 55528357404707))) (node (node (lf 9740061028098951421956) (lf 8707709976289488486564) (lf 68725718605853) (lf 3359035)) (node (lf 99516071190661) (lf 1515577) (lf 15570878630) (lf 3424633)) (node (lf 12819095707) (lf 9298010295745849426076) (lf 62129856929839) (lf 131953475846196)) (node (lf 95119098552453) (lf 14027432133) (lf 17248952545) (lf 95119098552453))) (node (node (lf 112710479126669) (lf 12819226795) (lf 139103322218653) (lf 3342663)) (node (lf 10330428900450345598996) (lf 105565532881048) (lf 15638241449) (lf 92369177608216)) (node (lf 53330676293649) (lf 35738356228129) (lf 111225898279994892218925104) (lf 138550948364346)) (node (lf 26940786647049) (lf 12396716473473078755344) (lf 3482023) (lf 26940786647049))) (node (node (lf 11879456909) (lf 62126769446929) (lf 1843297) (lf 3473749)) (node (lf 102814874558611) (lf 35738222026805) (lf 68727060930667) (lf 102265050841116)) (node (lf 123708011454617) (lf 46734143692805) (lf 206716776808504) (lf 131956428636256)) (node (lf 58827831877675) (lf 1531274456545656852) (lf 3391763) (lf 58827831877675)))) (node (node (node (lf 4630814725) (lf 90673421238057828838834188) (lf 123709622395033) (lf 3457321)) (node (lf 29138736029701) (lf 31339638464533) (lf 57731139018789) (lf 3457387)) (node (lf 8117414155484147122316) (lf 103916399599773) (lf 139104396091565) (lf 105564659515436)) (node (lf 55528357437477) (lf 8560262138234951729288) (lf 8658067553) (lf 55528357437477))) (node (node (lf 110512261111941) (lf 1433647) (lf 68725718556749) (lf 3309887)) (node (lf 117110136348821) (lf 31339638497305) (lf 7584161893) (lf 3539321)) (node (lf 8191210140627843104918) (lf 1432179870104141854) (lf 16175194347) (lf 1638472)) (node (lf 99517413499013) (lf 14832738501) (lf 141303419248833) (lf 99517413499013))) (node (node (lf 253969) (lf 26941189365801) (lf 9298167940976811344076) (lf 3162443)) (node (lf 88520954912905) (lf 11584834534455803985946) (lf 132506789388489) (lf 102264782405656)) (node (lf 123705863954589) (lf 96718788228421268019740704) (lf 9445818464107209818288) (lf 125357211287616)) (node (lf 89464347826477860678582308) (lf 123709085524113) (lf 3211529) (lf 89464347826477860678582308))) (node (node (lf 14026940553) (lf 106114751783085) (lf 123710025212121) (lf 3490139)) (node (lf 981886983952621714) (lf 33539064504349) (lf 68727060930661) (lf 125354795368476)) (node (lf 2617548835) (lf 125907840344261) (lf 1711438235534458940) (lf 138554572243056)) (node (lf 129204361732267) (lf 14967054487) (lf 3408153) (lf 129204361732267)))) (node (node (node (lf 11074183301) (lf 130303739125925) (lf 14967087323) (lf 3211569)) (node (lf 46732801122309) (lf 1387141674337476628) (lf 13134568226422339960868) (lf 3342703)) (node (lf 4228128799) (lf 139101174472885) (lf 139104127393965) (lf 138550008840236)) (node (lf 55528894341157) (lf 1925325) (lf 70926889394241) (lf 55528894341157))) (node (node (lf 110512261243017) (lf 4228243499) (lf 123709890977949) (lf 3440961)) (node (lf 17044108140563) (lf 4362543145) (lf 7047258153) (lf 3391869)) (node (lf 53330676293663) (lf 12953575611) (lf 16175194287) (lf 1966192)) (node (lf 1368103) (lf 14832738445) (lf 3227907) (lf 1368103))) (node (node (lf 11678236816) (lf 35737416605737) (lf 53332690034719) (lf 3293515)) (node (lf 7969822190145161576596) (lf 1414164371814563866) (lf 7449976939) (lf 123155503644696)) (node (lf 88521223381137) (lf 7121298999747529801888) (lf 2072789) (lf 125357748158536)) (node (lf 128105521160357) (lf 1008921229187940496) (lf 3326221) (lf 128105521160357))) (node (node (lf 7674638256168252833928) (lf 132504104607919) (lf 123709890961617) (lf 3440993)) (node (lf 121506840682651) (lf 35738221977645) (lf 68726792429645) (lf 1376296)) (node (lf 11208532131) (lf 1630279) (lf 16980353213) (lf 11208532131)) (node (lf 129205167055019) (lf 14899937430) (lf 3195163) (lf 129205167055019))))) (node (node (node (node (lf 1335429) (lf 1053944579064422562) (lf 14564368585) (lf 3326241)) (node (lf 84672462880915) (lf 132504104607917) (lf 8302034753247350751392) (lf 3424613)) (node (lf 121506840682637) (lf 68723570810925) (lf 132507057873069) (lf 123156577386536)) (node (lf 24741763391523) (lf 57729796874249) (lf 17181819070) (lf 24741763391523))) (node (node (lf 40133852274697) (lf 103915460010125) (lf 53332555817045) (lf 3473717)) (node (lf 86321931657349) (lf 103915996881045) (lf 16040648871) (lf 3252619)) (node (lf 6375858207) (lf 139100905971885) (lf 9298226494919463764140) (lf 116560312827956)) (node (lf 99517413499043) (lf 5167947789) (lf 17249050865) (lf 99517413499043))) (node (node (lf 86321394720901) (lf 12819243183) (lf 123709890928797) (lf 3342661)) (node (lf 86871620378770) (lf 101716973658265) (lf 7047028777) (lf 3539325)) (node (lf 35736342700049) (lf 864796144299262110) (lf 111225898279995991999184976) (lf 123157785346106)) (node (lf 95668787273890) (lf 62128917192721) (lf 3350935) (lf 95668787273890))) (node (node (lf 5436219409) (lf 35737416572945) (lf 15101321375) (lf 3342673)) (node (lf 87421711769747) (lf 855787295844155546) (lf 16040943787) (lf 94568469331996)) (node (lf 123708011454621) (lf 9445602263833815416992) (lf 138553767657652) (lf 131955623329876)) (node (lf 8560118009301034107016) (lf 1531274456545656852) (lf 3293455) (lf 8560118009301034107016)))) (node (node (node (lf 2483101701) (lf 90671650296583557193433100) (lf 14564270233) (lf 3309863)) (node (lf 46732801122323) (lf 132503030800529) (lf 9445746396616225063072) (lf 3228009)) (node (lf 6936696433977169445004) (lf 106115557187741) (lf 132507057823949) (lf 98967589650476)) (node (lf 55528894275619) (lf 12101532530700077006856) (lf 15973728446) (lf 55528894275619))) (node (node (lf 9740205152083120300036) (lf 8707709976289488486540) (lf 68725987057749) (lf 3440955)) (node (lf 117108257235077) (lf 35737953542185) (lf 130857454583974) (lf 3449251)) (node (lf 14966579355) (lf 1564735) (lf 201218144985134) (lf 138550545711156)) (node (lf 125905692598437) (lf 14832771277) (lf 17248952513) (lf 125905692598437))) (node (node (lf 95118293049477) (lf 16040452267) (lf 121510330736797) (lf 3408201)) (node (lf 10330428896601853558792) (lf 101716906541208) (lf 16175145161) (lf 94568200896536)) (node (lf 87046200935750735069642768) (lf 35738356162593) (lf 132507191877809) (lf 109964048269376)) (node (lf 57727649128485) (lf 123709085556937) (lf 3514795) (lf 57727649128485))) (node (node (lf 14026940557) (lf 91882494582086001678942224) (lf 12987084341976450695248) (lf 3490133)) (node (lf 120407060603027) (lf 35738222026797) (lf 68726792478821) (lf 105563585773596)) (node (lf 123708011454609) (lf 55530236715013) (lf 2072701) (lf 138553498501216)) (node (lf 58827831861283) (lf 14832803989) (lf 3211543) (lf 58827831861283)))) (node (node (node (lf 10000343173) (lf 90673421238059478307602444) (lf 1794139) (lf 3522857)) (node (lf 46730922074117) (lf 33538661720085) (lf 59930162274341) (lf 3211631)) (node (lf 8117414157133615890572) (lf 139100906021021) (lf 132507057627309) (lf 116559775957036)) (node (lf 29139809902597) (lf 8560262142083443769480) (lf 8658067521) (lf 29139809902597))) (node (node (lf 92919001391241) (lf 3288719403) (lf 68725718556701) (lf 3326271)) (node (lf 7822230218758660702340) (lf 3825639465) (lf 62129454227529) (lf 3187075)) (node (lf 1318945) (lf 1432179320012783646) (lf 132507192090799) (lf 1736788)) (node (lf 125905692565637) (lf 15906480325) (lf 1157563658807279808) (lf 125905692565637))) (node (node (lf 148437157003280) (lf 35737416622121) (lf 9298167940976811344028) (lf 3195211)) (node (lf 119309428007061) (lf 1414164371881812010) (lf 132506789388457) (lf 105563317338136)) (node (lf 106113677910169) (lf 96718788228420168508112928) (lf 9445818464106941382832) (lf 131954281152576)) (node (lf 89464347826477860678582280) (lf 132505178546321) (lf 3326217) (lf 89464347826477860678582280))) (node (node (lf 11879587985) (lf 132503030849709) (lf 123710025212113) (lf 3211615)) (node (lf 1286173) (lf 68723570860085) (lf 62129722662957) (lf 131951865233436)) (node (lf 2885984291) (lf 125907571875973) (lf 1711438235534327868) (lf 2885984291)) (node (lf 102815948431523) (lf 14564253847) (lf 3424537) (lf 102815948431523)))) (node (node (node (lf 7231862348606289805445) (lf 130303739125901) (lf 14832853147) (lf 3309873)) (node (lf 86321931657363) (lf 1387139475112755220) (lf 1603338648727093284) (lf 3408241)) (node (lf 2080595991) (lf 106115557073053) (lf 9298240007368016167116) (lf 1474612)) (node (lf 55528894275589) (lf 1925339) (lf 8657969249) (lf 55528894275589))) (node (node (lf 900803498022609028) (lf 4228243495) (lf 121510733455517) (lf 3522881)) (node (lf 152834129715218) (lf 4362543129) (lf 57731139051561) (lf 3416479)) (node (lf 18143888220177) (lf 12953575599) (lf 1958123) (lf 2064508)) (node (lf 161631296618535) (lf 15906480269) (lf 3252619) (lf 161631296618535))) (node (node (lf 1187857) (lf 26941055115281) (lf 192420910940190) (lf 3342667)) (node (lf 7969822190145161576584) (lf 105015911211163) (lf 7315742763) (lf 125354526933016)) (node (lf 106113677893785) (lf 9445602264933595545776) (lf 2072757) (lf 131954818023496)) (node (lf 6789194545579406164104) (lf 1080978823225868432) (lf 3162383) (lf 6789194545579406164104))) (node (node (lf 1812127763) (lf 106114751766697) (lf 141302345474265) (lf 3490145)) (node (lf 121506572230805) (lf 35738221977629) (lf 68726792429613) (lf 102265856147496)) (node (lf 11476967587) (lf 2670663) (lf 1153060608667254972) (lf 11476967587)) (node (lf 129205167022243) (lf 14497136790) (lf 3277083) (lf 129205167022243))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dde39d84b50e79 0xd8a3bcc36b07c9 0x1723bdc31f02ce 0x188a3bec16502aa) (w 0x1e06355877f8d7e 0x1af43c1c6bf0d55 0x1e1e2e586248f0b 0xe642de86a70cb1)) (q (w 0x1afc33447898006 0x18fe2e8863e8f17 0x189c3c6c6a50d11 0x16f23c8c49b0f1f) (w 0x17822dec0030b7e 0xc02b85bb0d72 0x1e4e357863c8b7f 0x1d42ac47958d5a))) (q (q (w 0x156626b828f03ce 0x122a3cbc2c306bd 0x1afc35e479987b2 0x15dc3cec63b0f37) (w 0x19ba3cfc14b06a6 0x1e1c36045cf8b9e 0x56c0b7805c8f43 0x1e9614383628f47)) (q (w 0x21a3d3c16300b9 0x67414d40c18182 0x64414d47a9860e 0x1eb621984708f57) (w 0x171e02b85c70bd1 0x12c11945e98c9a 0x177c35b85d28f5f 0x1722e9c057005e)))) (q (q (q (w 0x10dc2bb47b182d6 0x1ed62e786288f67 0x17d23dbc4eb0ae9 0x1eee31187b98d7e) (w 0xe823dec5d10c55 0xd5a3dfc44b087a 0x12aa3e0c25d0282 0x1abc35647c3899a)) (q (w 0x1f1e3cd869e8f8b 0x1af43e4c6bf0cf5 0x19fa3e6c4710f97 0x1e741ab467f8d02) (w 0x178435c86568f9f 0x1da23e8c0570732 0x1c023e9c55f0aca 0x37a3eac2c5058e))) (q (q (w 0x1a1a3ebc41502da 0x1e2c35547d98d5e 0x1f763bf863a8fb7 0x1c6e38a828d0e35) (w 0x1c6c13f82830ead 0x6ac16181de8e37 0x1f2433447df84fe 0x17bc35c85fc8f93)) (q (w 0xd563ca83548bdf 0x79c0f2817d0375 0x17f635f86848377 0x1a123f0c27900b9) (w 0x173431347838f06 0x91c095805c8fc7 0x1f9e34086c48fcb 0x1fa634486a50cd9))))) (q (q (q (q (w 0x127a19dc33b00b9 0x1b0a3f5c29f0f1e 0x1e541ab47ed8d4a 0x1fbe29c85868f2b) (w 0x1fc60d5828303cd 0x1723f9c7dd06ad 0xc0438e47f5849a 0x1ed41f5471d85fa)) (q (w 0x7940be81e68fef 0xcfc1a0805c83cb 0x168c2d0876c8ff3 0x9ce139805c8ff7) (w 0xba4095c12b0fe9 0x4a609487f585ca 0xba219dc3390675 0x6840ef47fd83ee))) (q (q (w 0x2006074805c8fff 0x172401c4650b11 0x1c42402c343068a 0xfaa403c73105e6) (w 0xd5c31d85c90cd2 0x202e18882e49013 0xb8232bc6570731 0xe04201480d83ee)) (q (w 0x20460f98800901f 0x19aa3ffc27f0ffd 0x205636088138d5e 0xa6a40bc4c70ad9) (w 0xa7240cc49f0f1e 0x137424c481b8132 0x207635786c089bb 0xe6240fc2ed0535)))) (q (q (q (w 0x1722dcc5b90caa 0xfea124c0770492 0xf5c02e46558702 0xa4413e805c9043) (w 0x20961c084a89047 0x9ec02e48278a72 0x20a60c2829a84f7 0x1612230c46107f5)) (q (w 0x2a415c53908ca 0x15d20dbc1b70352 0x1a6c319482d8f0a 0x20be02b83370bca) (w 0x5a414582c906c9 0x21420f80f29063 0x20d6183829a9067 0xa6a151c0990545))) (q (q (w 0x1f3c2ba48378f02 0x126a41cc59d0296 0xd043d346858d0a 0x1e9e18f835f06ce) (w 0x15b241dc7810539 0x5643d8483d8b2a 0xbce17987aa8f63 0x18942e586c10af1)) (q (w 0x1e4e3c985f68b97 0x1acc41fc6810bf1 0x210e2b680cd1083 0xac2b68841019d) (w 0x92c0c082069083 0x211602882328497 0x17061cc85c10cb5 0x15b232dc2ef06a1)))))) (q (q (q (q (q (w 0x2641f5483b9076 0x21260288116908f 0x212e2b68781103d 0x674426c7910535) (w 0x214601580d2909f 0xdac1f348538286 0x215e0a580cc90ab 0x21661b584b70941)) (q (w 0x216e25085fd0c25 0x19b42e68689093d 0xb5a336c18507d6 0x19641cc485d83d2) (w 0x172433483e88cb3 0x2186049885290bf 0x218e15e8795102d 0x15b2432c43107d1))) (q (q (w 0x90c10247958f2a 0x219e2d087948487 0x1a122e6c5cd0c29 0x21a631d85c98b92) (w 0x218a435c369093d 0x1eec069486d84ba 0x21be0cc82b50532 0x219a2f0c5e100ad)) (q (w 0x17ea433c265057e 0x1e042b645d18ba2 0x17da438c29f0bf7 0x13d42ba45f78d5e) (w 0x17e63f385f890e7 0x15cc344c7ed0d11 0x1a2634484988fdb 0x21d6142827500b9)))) (q (q (q (w 0x1532170c0e905c1 0xfa243bc5750f8e 0x1f8c30a4815902a 0x188e311829e8c2b) (w 0xfa23f1c2f70539 0xf41ca4879885e 0x29c04f800a872b 0xae404c80d290f7)) (q (w 0x21fe18d82aa90fb 0x15da440c2f10ae9 0x20b42b6488385ee 0x221625a84f5105b) (w 0xa72443c2ed0539 0x188a3ddc0d30f76 0x12e40ec46238f72 0x2643dd47b98332))) (q (q (w 0x197e32f83989113 0xfa2445c4330aed 0x223e14e888d8f6a 0x1c400b80d5007d) (w 0x35629c84a8807f 0x45a322c6a70c89 0x12aa448c04b02ba 0xa82449c539099e)) (q (w 0x14ec255489585ee 0x7dc0c14897838a 0x6840fb822a9133 0x227627382029137) (w 0x189444fc81d0aed 0x1654451c29d1143 0x109404c888c914b 0xc1c04c82b9053a))))) (q (q (q (q (w 0x11641cd8456914f 0x4d623581348737 0x155426a83af07b9 0x115e02e853d0aa2) (w 0xc1c15b88a10f55 0x228414d44598b2a 0x6cc00544d58b2a 0x3640f381e50186)) (q (w 0x12aa0f2c28b006e 0x1532450c1c50a82 0xd7439a8253078a 0x4d406c8103007a) (w 0x228402e8341018a 0x126c39d84cd03ca 0x57c39e86fd09f6 0x1152081c56f0736))) (q (q (w 0x4d61dd8525073e 0x128c292c4cd0df9 0x1abc33583e49153 0x13ec2bd88ab8d82) (w 0x22a4456c3690e7a 0x82409a84590b2a 0x1094183856f07c2 0x40e2ca81029153)) (q (w 0x6cc005809f0ad6 0x1a7c34388a9034a 0x1af436086bf0d5e 0x1cf437e84fb0af6) (w 0xf841cd84590b2a 0x1ce426a82ad0ade 0x40a0d2c425060e 0x224357869f0d0e)))) (q (q (q (w 0x1a1415086c10d7e 0x1cec27d85cb0af6 0x11642ca873d0eee 0x109418384d5055a) (w 0x13fc27d87708207 0xf840d281028d0b 0xa541f441038e72 0x1af435f86ab0ada)) (q (w 0x69636086af0cd6 0xc1c342857b0eee 0x227c35642958b2a 0x19bc3f3857a8d3f) (w 0xc1c45684a28d5b 0x149414a81850b2a 0x1ce4081829508b2 0xf841048135084a))) (q (q (w 0x12d424d41038ade 0x229c08186d2826b 0x15ac24d41038e66 0x15ec36086af0d0e) (w 0xc1c0ce84ff09aa 0x1ce4212873b0b2a 0x115420e858a852b 0x115c19f853d0a1e)) (q (w 0x57c366828d00ba 0x16bc1cd816302a6 0xcfc0f2805c88af 0x135c16483650682) (w 0xd9c08585af051a 0x1bf42d782c9051a 0x11641cd84570da6 0x1ccc2b783e1084a))))))) (q (q (q (q (q (q (w 0x229c39c8103052a 0xb243fc83648207 0xf6424186d303cb 0x1f214ac28d0b5a) (w 0x4340f28457806e 0xd941b3833d065a 0x1b4c086c16d0592 0x16b4399828d052a)) (q (w 0x229c104856f0526 0xa4c08642958206 0x119c02e410d8ade 0x1fe42c444d7891a) (w 0x9e426b84750a1f 0x1ccc0b6810d0516 0x229c36981030412 0x11d61ea850e821b))) (q (q (w 0xf43eb80c500b9 0x120c0f283df04f2 0xcb20f2c2c9075e 0xd9c070833d0216) (w 0x79414580371062 0xa4c23e84830592 0x1b4c39982090ade 0xa5408188a7021a)) (q (w 0x4342d88732821b 0xa2c3f0410d8206 0x190431587aa83cb 0x9e627d857b0d8e) (w 0x11dc23388230aa9 0x16c441542958b62 0x40e081873308ef 0x9e223ec2b70df9)))) (q (q (q (w 0xc1c37e873d0b26 0x11d4246427988fa 0x9e223ac5b108ca 0x40e212810d0206) (w 0xe6a086c13100b9 0x128a098c15f02da 0x30c1fe41af835e 0x120e08082e884f3)) (q (w 0x1fe402e827506c5 0x1fe429e858c89af 0x11e623c816f0f46 0x155223ac40b08e9) (w 0x11d2287c5350a0e 0x164c39e873908f2 0x149639985910b2a 0x133c2b5c5390aad))) (q (q (w 0x1a1e19e83628b17 0x1c423d5c2b90da5 0x107c17247d7863e 0x1f9e408822e8fc3) (w 0x1f8422a83bd021e 0x2074441489f8736 0x229e1dd8454903b 0x2a44fc7e1113e)) (q (w 0x27c07f80a7101a 0x1c62406c39b113e 0x13ac2b9489f8332 0x133c41348a98466) (w 0x10742078654915b 0x12c03e83af08aa 0xe6c09882850072 0x1fe4457c56f07c2))))) (q (q (q (q (w 0x220c0d284d49163 0x1cc4459c4c305ee 0x22d639e87390dfa 0x22d22f2c69b0bc9) (w 0xab44578425101a 0xe6c18f835d0592 0x4c429288ad1162 0x1a6e399856f07c2)) (q (w 0x7dc10c887b021d 0x86602e80e905ce 0x9fc13a847d116a 0xc7c45888af0d36) (w 0xe6c29288ad084a 0x15bc1f087330262 0x203607f82e48d37 0x1a6e081869b0e21))) (q (q (w 0x115243dc5b90c85 0x61425183b50fc2 0xa7c259877709d6 0x1b14314856d0ae6) (w 0x1afc340833d0d56 0xbdc334866f0e62 0x1b4c04c88a307d2 0xf841cd8425063e)) (q (w 0x1a6c38887ab0ade 0x40c3998525115a 0x2e604180b8876b 0x1a6e184809b1145) (w 0xf842b7813108e9 0xb9c0fd87be915f 0xc7c02e833b01d2 0x1baa458c28504ea)))) (q (q (q (w 0x109423a869b02ce 0x14941da88af0f56 0x30402e43b58e66 0x13c0f981f70016) (w 0x8cc116804b0202 0x1802080c39b062a 0x11d602b85df0d6e 0x9fc292c33d06b9)) (q (w 0x402300c2c9063e 0xdac39d81b710ea 0x1aac35f866907ca 0x3b430086fd102e) (w 0xeec1de810f01d2 0x4c440687e108aa 0xf841cd831f084a 0x16bc29c85508203))) (q (q (w 0x13ac39e871b036f 0x15cc25984c10dfa 0x1aac362856d102e 0x19a433786bf0d02) (w 0x40619e81008c03 0x19be25185110e79 0x6140d284b30982 0x1cc417b888309aa)) (q (w 0xdac369873b0202 0x21e41f2809906d2 0x40c212856f0c02 0x1ce41da87350e66) (w 0x115c1d783da8203 0xd742d787f90096 0x1eac13f813106ce 0xed408082ad08fa)))))) (q (q (q (q (q (w 0xf841cd8733063e 0x165439c41018ade 0xb92080c1010737 0xcf4187882301d2) (w 0x40c080871087b7 0x120e18a84828203 0x13563df81fb045e 0x9d4142833b0431)) (q (w 0x15b43c188588433 0x61439e87770e76 0x8ac27585070a12 0x1efc0fd848309aa) (w 0x866186821889ab 0xd9c19d848108ad 0x1354156847d06ba 0x1efc0fd84830432))) (q (q (w 0x12405c4219861a 0xdc22b80e101be 0xd9c19d848108fe 0xab423e827f06ba) (w 0x1bac184809b1146 0x1094149830d0432 0x2e62b783e10262 0x13042d8882b0e79)) (q (w 0xd9a06fc7350ada 0x37c156847d04fe 0x1cea06fc5b1063e 0xda425984c10cde) (w 0xfb40c281a5092a 0x37c375809b0542 0x1abc355862b0cd6 0x1b1c36086bf0c82)))) (q (q (q (w 0x1cc417b88830d7a 0x1ccc09887350172 0xed421283e10ade 0x22c426a40b98202) (w 0xc2417b86eb0e62 0x1b4c04c88a305d6 0x2e43d587330e6a 0x2e608083b5084a)) (q (w 0x143c3bd83d90ff1 0x37e39e87bf050e 0x4c618482f70dd9 0x159a0d2c425111d) (w 0x115c11382290ab2 0xd9c1b287f907b2 0x694156847d0f56 0x11e414383090136))) (q (q (w 0x1ccc06f873d0dd6 0xa4c05c85910b26 0x2e608083e10ade 0x37e18783db0d0d) (w 0x1fe414883d90aa9 0x1c42080c2950b1a 0x2a05cc1030172 0x223414f410383ee)) (q (w 0x8660cc8770834b 0x1552113c0990349 0x161a114c3af0776 0x22cc36642958a7a) (w 0x21e2187c5930daa 0x1aac1dac6bf0cd2 0xbdc37f84c30ada 0x164c18780991146))))) (q (q (q (q (w 0x1b340cc86de861f 0xfb63c2857287b7 0x161a22bc81d0c49 0xadc36644798b5a) (w 0x20542bb447f8572 0xeec1de822e8903 0x44c16f822a877b 0x27c0604483862a)) (q (w 0x7dc02e800b01d2 0x8cc116804f03e6 0xc54119804b062a 0x44c408822a8183) (w 0x87c1714495862a 0x135629b84e8843f 0x8bc04f80a70205 0x40e18a804b1122))) (q (q (w 0x14f618a87e70225 0x40c29e821b05c5 0xb8a060c3150182 0x29c005810383ee) (w 0x17229ec315013e 0x16322acc28904ee 0x159e233848b0a9e 0x2c300c0ed05c9)) (q (w 0x8cc0fb804f0c4b 0x1f2315c315045a 0x2dc1d080170762 0x8ac07880ed09ca) (w 0xc5424a81170226 0x87e18a821e802f 0x125610f853d022d 0x2da29ec4370d35)))) (q (q (q (w 0x45c089801d01da 0x5a241c04b0906 0x1f9200bc62b043e 0x226c005421f80ee) (w 0x69621781a48c57 0x10bc45282f70e61 0x19be364862c8cd3 0x1222343c2d90c42)) (q (w 0x1ce42d8836701ae 0x27c07a84210cd2 0x12c44881130112 0x1fe419e831f00b2) (w 0x69206bc7330172 0x116c2c74669830a 0x2e424a80c08d37 0x306399831f01ae))) (q (q (w 0x16bc39c842f1169 0xd7416483630182 0x306399831f01ae 0x125625e84c30ee1) (w 0x35c1b185b10181 0x1ffa060c733063e 0x29c31540d7806e 0x11f40258891013e)) (q (w 0xc7c156835d0676 0x21e404481108c57 0x18b433582d901c6 0x1aec36086c90d5e) (w 0x19ae17b842f1106 0x1ce235ec4eb0459 0x1cc433586ff8b62 0xab41ae832f06ce)))))))) (q (q (q (q (q (q (q (w 0x2e4060862b063e 0x120c19d40c18e66 0x2643344483863e 0xa4c3698739002e) (w 0xf84149848307c2 0x10bc17b888e802f 0x1b4c39c87310132 0x30439980b9002e)) (q (w 0x120c2d88362802f 0xc7c05c83e10526 0x120e00b80c10e66 0x44a2ddc5bb0005) (w 0x1fe416c804b01c6 0x1b241b1862d065e 0xbdc3f186210b62 0x120c36987310132))) (q (q (w 0x1ccc18f80b9002e 0x5e06087ab0182 0x15a060c53d0dd5 0xe041ca44838bca) (w 0x30600b80c0872b 0xc3406082ad0a49 0x119424440c18e66 0x26c24045258b62)) (q (w 0x30409886eb086e 0x10bc1874017802e 0x4c607f88328183 0x225a187c24f1139) (w 0xacc40f45e589a2 0x6be26681ae8c57 0x210206bc2c901ad 0x164c442462d8582)))) (q (q (q (w 0x17162e280028cd3 0x15a001c5c30005 0x177c02b45c38bc6 0x15e2f380568bbf) (w 0x202034c5eb00d1 0x182c0bd40818bda 0x5ee304817a8bc7 0x106a1ccc65d0731)) (q (w 0x19cc20d45e78cea 0x17ae34a84e08837 0x5ea270c69309c1 0x1b24270417b8d92) (w 0x17b635286a289c3 0x194a2f5c6a50bd5 0x1a0403446098d02 0x179e34085e680d3))) (q (q (w 0x1942040c6bf0101 0x1abc2f1460b8d5e 0x186e320861a8bc7 0x177a30bc6410c2d) (w 0x1ae42ed45df8d6e 0x16ee35c85ba8bb7 0x192a320c6b90cad 0x1a9c306464b8d4e)) (q (w 0x1946353868e8c1b 0x15a001c6790005 0x19e41cc40578cf2 0x175e31c85d68733) (w 0x181a2eec6390bb9 0x18e430846078c72 0x18de31c86368c23 0x18b22e2c6390b89))))) (q (q (q (q (w 0x16bc06f462d898e 0x8bc28383a081bf 0x194e0fd83a08c73 0x17220fc41f05d1) (w 0x9d4142833b05c2 0xb241ae4275861a 0x14fc27442e184fe 0x195e18a87ae861b)) (q (w 0x36e06d81db01b9 0x76e18a804b0455 0x19763b584bd0e0d 0xdfa335c53f0951) (w 0x97432d45e98bd2 0xe3c1f184728cb7 0xac26283c510a2 0x44c05180f48ce7))) (q (q (w 0x13140ec4675822e 0x52406946798056 0x14542bf4681804a 0x157c167468f8642) (w 0xdac24f469386c2 0x14ac2a44695897e 0x2192352c5ed0d47 0x65424d46a78126)) (q (w 0x17d43c588548d5f 0x127c2fe864e8d6f 0x1adc430464f8716 0x198235bc0930862) (w 0x1a9a35cc3cb0b72 0x18540ec46bf8f6a 0x1c6e01587b88d93 0x17623c1c191113d)))) (q (q (q (w 0x84402281ed0b72 0x1f7414d41ed842e 0x109e21383e88f73 0x702042c085016d) (w 0x3ac1d0460d8c1a 0x89611288750226 0x9413583c700d1 0xf1e23a815080d3)) (q (w 0xfa41f583a506e1 0x1a223ac5df0c86 0x26444340698292 0x16ac2ad87548fc3) (w 0x1c8a3f2c29f0332 0x169c3ab47e78b56 0x1aac2b684c30b56 0x1f963f387e50efe))) (q (q (w 0xcc612b833106a1 0x401180bf019d 0x120c32185f106e2 0xccc1a940018bbe) (w 0xcc400085f18272 0x173c31d83eb074a 0x1dfc25e84c7107e 0x221c41d888f0c52)) (q (w 0x34a1d2c2c105da 0x18a40128147107e 0x1f9438f8887074a 0x26438f43a58582) (w 0x9c40ea43a5874a 0x7620bcc1eb02f2 0x152a138c023002a 0xac1e281d70482)))))) (q (q (q (q (q (w 0x1ac42f686b50c2e 0xd542b6454b84b2 0xdc21aac4c304d2 0x4e41aa46458c8a) (w 0xe923f2c2c10666 0x32c0ec43a58abe 0xccc09e83548fcf 0x18342e1480d857a)) (q (w 0x221c2af86d08b87 0x130c2b686b50f7a 0x1782306c6d7057a 0x1e540c485bb029a) (w 0x18ac047809d0662 0x18342af86d105da 0x1ad431f87bd101a 0xaf413484c30ada))) (q (q (w 0x169c36b86dd0dc2 0xe82306c5ab0b52 0x1832315c1a7108a 0x51c06943a5874a) (w 0x2c4005460d804a 0x126a406c0a30dbb 0x66424d481d8316 0x146627585190e92)) (q (w 0x1c521d2c3a50e61 0x1612415c26104d2 0xcbc2c3483388b6 0x2106160814b06aa) (w 0x1d5442cc199053d 0x216439d48618e46 0x15b435a87bd0e3e 0x2102432c2c10986)))) (q (q (q (w 0x1ac42f682690d46 0x1a8e16084c30ada 0xe82420c2cf06cd 0x1c3c442c51d0a16) (w 0x161c231832f0cb6 0x1ca41e1852b0916 0x9a43f0854d0a92 0x156c432488789d6)) (q (w 0x52c3ca48658abe 0x224626182c104d2 0x225e17583230e46 0x1fe4167806d06cd) (w 0x1fe41b1489d8b0e 0x94c452c04b113f 0x14ac27185490a46 0xefc3518723113a))) (q (q (w 0x15fc08b84eb0ab6 0x150c2af86e9112e 0x130c2b686b10bda 0x61c2dd46a38582) (w 0x51c06585e103b2 0x118c24548978f2a 0x151c1d083c3115f 0x1c8c44e852b09c6)) (q (w 0x45c2758887077e 0x1f9a443c7290afe 0x20ac3878795032a 0xbac191832b0e46) (w 0x1ba42ad872b110e 0x26404986a30abe 0x185c31f88650112 0x1ac42f686b50f7a))))) (q (q (q (q (w 0x1a8e16084c30ada 0x7b23f3c55b10c1 0x127c0a08023074e 0x6543ca81d9042e) (w 0x1c3c20b82ef04ba 0x141428985150742 0x1f84306872d0e56 0x174430b861b09d6)) (q (w 0x1aac2fe86b50f7a 0x1dc20f6c2c10ada 0x208a10bc72d10b2 0x1a4c1b382ef8682) (w 0x7b43f38217059e 0xb042b686b50f7a 0x7b62ad857f0abe 0x85e3b888270eb9))) (q (q (w 0x7b425984bd098e 0x206c38f41ed8ab6 0xbac2b686b50f7a 0x1a8c0f6855f0582) (w 0x1a4e205852483db 0x12f4263855b042d 0x7b635181ed0966 0xe8421085390b09)) (q (w 0x4442828513042f 0x225a3f0c72d0afe 0xcc432d825d0666 0xc8c19587230e1e) (w 0x157c37487e105d6 0x15b435a863f0c2e 0x24c04c80890582 0x1caa32dc097011a)))) (q (q (q (w 0x196c25e855f0ab6 0x7b635181ed0132 0x4fe012813f01a5 0x126a32dc25f03b1) (w 0x1d2439085190f06 0x15fc275855b0abe 0x1a8e0a087948a33 0xca43a0882b0dda)) (q (w 0x130c160831d064e 0x26441d478385d6 0x146417587830e42 0x130c2b686ab0bfa) (w 0x17f428c47838582 0x1d2425e856d0d56 0x1d2c160857f0a1a 0x97435145198f06))) (q (q (w 0xca43a087130dda 0xbac160831d064e 0x1ef40cc82a28d47 0x15b435186b50e42) (w 0xbac2ad8749097a 0xe940f682c10a32 0x45c11288a483db 0x147428586cb044b)) (q (w 0x1b3c044809b0dae 0x15fc179829f103e 0x66423f87910da2 0x157c36f86d1097a) (w 0xa8e2bf84eb0ab6 0x157c36883db0535 0x1b7a1edc2eb0922 0x1ef41ed847f8ab6))))))) (q (q (q (q (q (q (w 0x11fa1edc56d0d6a 0xc74368447f897a 0xf6c15e82b70dae 0x7b436a82a308fe) (w 0x1f4c39341ed874a 0x1d8c3b3889105da 0x16ac2d485a70ea2 0x1aac2b642a38e8a)) (q (w 0x664160884a874b 0x22411286f087b7 0x1c9c14d829f05ea 0xbcc38b851d0a16) (w 0x6641ed87510f22 0x156c3e987650e4e 0x15fc27586db0582 0xf6e2ad8764844b))) (q (q (w 0x1d4438b87c10de1 0xbac18e83270652 0x24419586f0863b 0x1c9c179829d0e2e) (w 0x1ad431f87bd063a 0xb0411282eb0ada 0x12f41ed42258db6 0x1d1436d82a3044a)) (q (w 0xb4415541ed83da 0x7b60f6873e844b 0xa8e04680bd1085 0x33c18ec07f05b5) (w 0x14fc2c74327811a 0x14b42a4432988b6 0x7640ba81d687b7 0x76223fc5bd02eb)))) (q (q (q (w 0x20920cdc0230336 0x12c33a4519899e 0x1a8e233846300ba 0x84410783ab0089) (w 0x208a0c3c18703d6 0x2102107c3630ace 0x7b437e43ab850e 0x13b421587d083db)) (q (w 0xcc42ba857709f2 0x1aac0a3863f0f36 0x15b43f287950d6a 0x159e17882690582) (w 0x19a4365c5630ec9 0x1b3e2b382f10582 0x190405e852d0bbd 0x199433186610b7a))) (q (q (w 0x2f62a685490792 0x2f43b2c1cd0935 0x210c0698023004a 0x17f435a85d110a2) (w 0x15b435885ed0d56 0x14b432047838582 0x1f060a883c70c06 0xf2433280810b79)) (q (w 0x1f0408d81190c5a 0x66c2a6854900ca 0x17b435a86170d56 0x196160856d0d62) (w 0xf1c08d8765019d 0x196032825904d6 0xfaa135c1850935 0x171432383c786e2))))) (q (q (q (q (w 0x2f412c84750546 0x17f440e87828547 0x11d6160856d0d56 0x11d4323c3e30931) (w 0xb042b686ab0bfa 0x15cc217842b086a 0x15b4355879b09ea 0x16c43b544758582)) (q (w 0x1e0e2b9842f0ecb 0x34c1f3802306e1 0x174403247c190a2 0x1aac2fe881d0d6a) (w 0x191c032c2c10ada 0x9c613883708c8f 0xa8a1e3c643078d 0x1ac42f686ab0f16))) (q (q (w 0x94011884310a2 0x15b435a85d101a6 0x47c16e42a38582 0x72c0bd411f8246) (w 0x19841e4854d039a 0x17ac296811f0bbe 0x1aa433782a303de 0x210c42886b10bda)) (q (w 0x1ad42e880d3004a 0xf1a08fc2c10ada 0x1e2c08f81cb8b72 0x34c01188510d56) (w 0xb042b686b50ba2 0x1ce43498734823f 0x109c43d87c083df 0x152c32182708547)))) (q (q (q (w 0x185c3e885b904b2 0xf9c21382718d6a 0x15ca1e3c6ab0f16 0xf1a1f3c43509f2) (w 0x174434082a30276 0xa8e355878b0d6a 0x10bc2b984f50e75 0xb042b686ab0f36)) (q (w 0x15cc2158064878f 0xf9c3aa84f508ea 0xb042b686ab0f36 0xf9c23a811e8a97) (w 0x1aac3cd85730856 0x1e0a08fc2c10ada 0x15cc215811f00ca 0x15b4355879b07ce))) (q (q (w 0xfa2032c54b0582 0x1aac3c580650ae2 0x19617d82c10ada 0x1d5208fc7650ea9) (w 0x12643c145eb8932 0x17f42b983e30bd6 0xb042b686ab0f36 0x1a4c27a811e8d27)) (q (w 0x1962b183c700ca 0x47a0e5c0230395 0x19a42bb842f0ac6 0x15b4355879b00ca) (w 0xac1c540658582 0x1b3c0328736823f 0x16b43b5406583da 0xf341c643c78ee2)))))) (q (q (q (q (q (w 0x42f486610056 0xb5c1f583330bbe 0xf1a000c2c10c1a 0xd5a199c4ef0ac6) (w 0x1f442f4c267028e 0xea421583330be2 0xcc42ba8577085e 0x1ad431f82c105e2)) (q (w 0x17aa199c6ab0f36 0x1d4a2f5c3e30ac6 0x1b3e21786938b5a 0x15b4355879b0ae6) (w 0x117a3b2c7570582 0xf2c239846f0276 0x215432086630cee 0x1ad42e884270d02))) (q (q (w 0x1acc33f86ab0f16 0xb72213c2c10ada 0x18d40c5833502f2 0x178402b85bb0c3e) (w 0x7e427440578cde 0x39c1d0800b0a6a 0x198c1e5417981d6 0x117406886410056)) (q (w 0x4ec2388473024a 0x174430b86a900ae 0x15b4359867f0d6a 0x109c04b808d0582) (w 0x76424b83e480af 0x940a4847300ce 0x5e402e823500ae 0x12c027805101c6)))) (q (q (q (w 0x109c04481170222 0x1aac3c586b50c2e 0xb042b686b30cfe 0x13f434984eb0eae) (w 0x15c42b1875509de 0xbec38a86ef0eca 0x15e3ab82eb05f2 0x1d5c02b86cf0aed)) (q (w 0x15b4355879b0666 0x16bc39e40578582 0x16b43b1405780ae 0x15d427786ca80cf) (w 0xbc42b686ab0f36 0x10a403341258ea2 0x171c1d481250cbe 0x17c42f485750aee))) (q (q (w 0x18fc3a882f10662 0x15b4355879b0d6a 0x15c3b385af0582 0x1c8a02bc1ed00ca) (w 0x1c8a032c2f105ee 0x1ef4032881b0ace 0x19e160856d0d6a 0x10bc092c5b10e51)) (q (w 0x13b40bcc5730293 0xb042b686ab0f36 0x5e20c5c2f700ce 0xb042b686ab0f36) (w 0xdc20bcc2f700ce 0x9c4321813b0ce6 0x182435a85d10b72 0xe8209dc6b30cfe))))) (q (q (q (q (w 0x4ec20b841b0652 0x1aac3c587c507ca 0xb042b682a3012e 0x14407180690ff2) (w 0x45c08880430096 0x15b435982a30112 0x13d42b881250582 0x1c3c374818b02f2)) (q (w 0xbac17c82f705f6 0x15b4355879b07ce 0x15da021c0670582 0x19c021881b0292) (w 0x1aac3cd86b50f7a 0x1cb2021c2c10ada 0x10c17b80650b5e 0x10bc2d6872880d3))) (q (q (w 0x1a440d85770e5a 0x1aac3de879b0086 0x10e160856d0d6a 0x1784034c1890b75) (w 0x18fc3de85f10536 0x22c04a826704ae 0x15b441d87950d6a 0x20b2092c2c10296)) (q (w 0xbdc160813b89da 0x5242d687668293 0x49617b81250ec6 0x1d4409d85af0ecd) (w 0x49617b82c1024a 0x1784045809500d1 0x17c42f487e30536 0xbdc31f87bd0662)))) (q (q (q (w 0x1a435a856c80d3 0x8f40f840698ea2 0x196420c82db05b2 0xea400185bd0c32) (w 0x15d404580950312 0xbcc3f1829b1106 0x1aac33787bd0f36 0xe17b86a90d6a)) (q (w 0x10c39381250ada 0x10e0f682c100ae 0x1b4a02bc46507f5 0xdac1f540438086) (w 0x190429685c6824b 0x210c33186670272 0x183409280bd0792 0x15242a6878b0ba2))) (q (q (w 0x9a40cd86b10bda 0x17f440e86b50c2e 0x2f6160856d0d56 0xf8c2e284dd0cbd) (w 0x66c40e80bd011a 0x1aac2fe86b50c2e 0x1ac42f682690a92 0x1d2205ec2c10ada)) (q (w 0x11b405e813b8ac6 0xf9c21586d50e82 0x15b4355879b0ae6 0x150c2db86d50582) (w 0x3bc1d040bd8ade 0x44402780510016 0x45a077c80d022e 0x526406800b009e))))))))) (q (q (q (q (q (q (q (q (w 0x5e621785ad0e8d 0x2f43a5879b0ae6 0x1b54160856d0d56 0x2f602181ed0e8a) (w 0x52407384d500b9 0xaac10d81a701de 0x45c088804b05a2 0x13d43a5885f0112)) (q (w 0x1bb438985630e92 0x7b418283030ae2 0x1d14160856d0d56 0x13ac02187410daa) (w 0x5e42bb40e7817a 0x1aac3cd84f50e96 0x39c09d82c10ada 0x10c36a874503da))) (q (q (w 0xc9437640e7817a 0x13ec1ab87130282 0x1d2a077c2eb04d2 0xbac2bb80ef02f2) (w 0x7b43a080bd01ce 0x1aac3cd86b50c7e 0x1b543a282c10ada 0x16c43a340bd8086)) (q (w 0x1e6c2b9842f01cf 0x3be160856d0d56 0x1d2a09dc4f50275 0x2f4077813b0b5e) (w 0x10c36a874503da 0x1ef4180881a817b 0x3be160856d0d6a 0x16bc3a580c101cd)))) (q (q (q (w 0x1b5407787410582 0x10c3a280bd0e42 0x158c2a5404383da 0x15cc2f5842f05f6) (w 0x17f43cd857505e2 0x2f6160856d0d56 0x119c1d080510ce9 0xdf4201405188c6)) (q (w 0xac316838d0176 0x122c1e183d30e9e 0x15b4359860900a2 0x9dc35140518582) (w 0x1d52060c48b0a1e 0xe3c1b580e78ac6 0xf0c1e9874f0056 0x1acc30480510182))) (q (q (w 0x1d5c028c2c10ada 0x1bbc3a985eb017a 0xbe417d842f0e2a 0x15d42b982eb05e2) (w 0x1e6c2fe81ed0086 0x2f6160856d0d56 0x3062b384f501cd 0x2073c5630ed5)) (q (w 0x39416d40018cde 0x13bc2ff8001011a 0x63e8848309be 0x10bc21b85710cde) (w 0xcc42f884350856 0x174431f86a90bd2 0x1824355878b0d6a 0x304160856d0d66))))) (q (q (q (q (w 0x61424f40ef8ae2 0xf8c2b182250eaa 0x1c5419280510112 0x3bc3ab86ef0ea6) (w 0x15b435585fd0086 0x10dc05e80c10582 0x1f42028c1ed085e 0x18fc2f483310be2)) (q (w 0x306160856d0d6a 0xb0406988510395 0x25c0c385bc81df 0x54412a80ef011a) (w 0x181c2ee86590b8e 0x46416c413b8cbe 0xb5a08cc0ef023a 0x16f40f582db0242))) (q (q (w 0x196408c808d012e 0x64c19385c48233 0x97c0ba81d90416 0x197c08c813b004a) (w 0x14427f84f30182 0x10dc217842b086a 0x186c354866f0ae2 0x1e2c35a85d10c2e)) (q (w 0x2f4160856d0d56 0xbc4399405183da 0x1e6c0f680510aee 0x146160856d0d56) (w 0xbec2fe864708e9 0x10d4215842f0aea 0x15b4355879b0ae6 0x9641ed40bd8582)))) (q (q (q (w 0x5262b1873a8183 0x1ce205ec349017a 0x21420bcc73d08ee 0x61e160862d0236) (w 0x1aac3c5812503dd 0x5e20c5c2c10ada 0x1e6c2b9842f017a 0x2f6160856d0d56)) (q (w 0x190c0a8818706e1 0x19042dc80ef0c06 0x54408d80ce82f3 0xb0407781790046) (w 0x8e1f586410c06 0x19241bf811f03dd 0x13d40a4411b8c82 0xfa4217818a823f))) (q (q (w 0xb042b686ab0f16 0x5e617d87b282a3 0x10bc21583e30235 0x154208dc4fd09de) (w 0x1c4429c84cf050e 0x61e1f2836b0e6a 0x62e120823b03a9 0x54408d81870e79)) (q (w 0x1acc304878b09fe 0x15b435580bd09d6 0xc742de411b8582 0x764067820b0326) (w 0x8c031802502ea 0x1aa4337865901de 0x1e2c35a85d10c2e 0x8e160856d0d56)))))) (q (q (q (q (q (w 0x11fa031c1190275 0x1964031802504be 0x46c0a440638582 0x10c02880bd023e) (w 0x1e92028c73703da 0x13cc16b8717065e 0x14436940bd89be 0xcc42f8800080a3)) (q (w 0x10bc21584350bd2 0x5e42bb85750e46 0x1e2c3cd86091036 0x19bc31f85d10f7a) (w 0x1aa435a86ab0d66 0x19416080670ada 0x403487268003 0xbdc38f40018582))) (q (q (w 0x1fe2033c1ed00a2 0x1a61b08367050a 0x13ec387831f059e 0x1e6c0bc86e90aea) (w 0x1ad43de881b0d56 0x18a067c2c10ada 0x13cc011808d012e 0x186c354866f09fe)) (q (w 0x1e2c35a85d10c2e 0x10ac217857502f2 0x1aac3cd8577086a 0xeaa011c2c10ada) (w 0x1cb4011870f063e 0x19c40d86e9019e 0x1aac3de879b02f2 0xd24160856d0d6a)))) (q (q (q (w 0x7b402180510002 0x18e27685748047 0xbdc35580030f36 0x1bc2033c2c10ada) (w 0x1c5c04880bd063e 0x1e6c17987e30aea 0x1aac001866f0f7a 0x1d9c2b686a90d6a)) (q (w 0x8c39382f700ce 0x7b402182c10002 0x639886d300a2 0x206a001c2850f5d) (w 0x12f40a440238582 0x22ac2b940438002 0x19e413873480a3 0x2f63b388270eb5))) (q (q (w 0x12cc26388270db1 0x15a067c4c30dc2 0x3be20580578702 0xbdc451842f0eda) (w 0x466396875f0132 0x131c08c84b300cd 0x2f406784c30582 0x131c25981ed0086)) (q (w 0x1d2a021c0010986 0x130c0218743104e 0x600084b3098e 0x1e7a021c7cf0aed) (w 0x1b7437540bd885e 0x1a618c8068819f 0x8a08cc4ff0d5d 0x1de2011c2f708ae))))) (q (q (q (q (w 0x10bc2bb86c11026 0x47e3d0829a8237 0x4ee27a81990aea 0x5462ba87c70a8d) (w 0x5d63c686c30ae9 0x5e6143831f06c5 0x15ea0c3c7c70a91 0xf0c2a941938f9e)) (q (w 0x72e27886ae8337 0x7ae21c84630911 0xa7a0f6c1990fd5 0xad40f641ef8fee) (w 0x7c6147827a83db 0x3e007801103dd 0x1e2c14f8015108d 0x3c06985f50efe))) (q (q (w 0xac4444400f812a 0xbc439040158296 0x9a433c41ef8602 0x2640f6420b8576) (w 0x6e60ee81b883db 0x77624c87e907c9 0x152210dc28b06cd 0x1f7414e423589ee)) (q (w 0xdf4010838c8477 0x1a9c3e48470847b 0xdac42342418862 0x9661f6856c84ab) (w 0x81a12fc1430f59 0x13c119822b09ca 0x1f342bb4207835a 0x6640ba84a084e3)))) (q (q (q (w 0x7b61b581ec82eb 0xa7213bc0991145 0x9ee2f085bb0116 0x15d41d484290cb1) (w 0x10bc23842858aee 0x16741ab428f8296 0x13cc2ba42a38296 0x1614099858685a3)) (q (w 0x16b42c242f38a72 0x132c06a431d88ca 0x162c1798820864f 0xcce0a9805c8653) (w 0xcca19ac2831089 0x14e418e433382c6 0x63e0c785bc86e3 0x161a1d5c5a70fdd))) (q (q (w 0xca21e5c541067e 0xbcc3f78823067e 0x13ac212857e87b7 0x105e216857687cf) (w 0xc2415c80911145 0x20d220cc4330b2a 0x106e0ce856d0f02 0x1bf2213c4ef0ae9)) (q (w 0x20d20c8c7110322 0xabc1a8442d8d0e 0x1176180845784d2 0xd4a22fc77f0535) (w 0x16943ba44718562 0x12fc0f644758b3a 0x1bf4157873283db 0xabc15a86d688ff))))))) (q (q (q (q (q (q (w 0x1c0415886cc856b 0x10bc2bb42b5856a 0x5dc11b85be892f 0x5de0a6834f05ae) (w 0x1bd211bc33f0529 0xfa214ac00b0146 0xb5e04984370d5a 0xa0401881ad03cd)) (q (w 0x11cc3e5857a89ab 0x13c60a1843309bb 0x1372287c79b0aed 0x1baa0a2c433028a) (w 0x1a242bc44dd8fae 0xf142cc84f08a5b 0xd7c19f833289e3 0x1e41ee454b86ce))) (q (q (w 0x159e2a885570762 0x4522b8c4270509 0x1c7a2c5c31501da 0x114c2bf45bf8572) (w 0xce410145c78646 0x13d40ba420385d2 0x10bc180827682eb 0x67c24f42778b3a)) (q (w 0x110c1d0419f86de 0xdbe0fd82e88673 0x26c218888d0541 0xdb61b685c48887) (w 0xa6a2f0c0fd0fe9 0x16cc34745eb8c2a 0x4a602c81288bff 0x8da001c31f0005)))) (q (q (q (w 0xaec30642378b5e 0x17a615d85e88c07 0xa3a19ac5170669 0xaf41aa428f8b3a) (w 0xf6e2d383da86ab 0x512103c007040d 0xc943154145860a 0x2f62ce80bc8c0f)) (q (w 0x83a0bac30102e9 0xe74294420f8b6a 0x16841aa45218a42 0x5162ce814486ab) (w 0x3620bac59b02e9 0x108a294c2c9006e 0x14cc27445b581e2 0x18360d088988a67))) (q (q (w 0x1856232840d0911 0x16f22ebc5d70c99 0x15b230cc1970312 0x12c117461f857a) (w 0x117e180845e8c57 0x165c31ac55b0e7d 0x191e23282788c87 0xd8412380730219)) (q (w 0x194c117410d86ce 0x17fc02785c70882 0x19262d98515050e 0x1104329c5050741) (w 0x3c410182e48ccf 0x80e28985050742 0x15fc06f81630bc1 0x16cc00386490406))))) (q (q (q (q (w 0x5e409680f48407 0x7d400e8333021e 0xa1c027822f0466 0xe842af871f100e) (w 0x142bf85c70882 0x1617582030b66 0x1454403855f0e3d 0x161758203000a)) (q (w 0xb92101c5650e6d 0x2e439f45c781e2 0x1cdc11985150bc3 0x2c4059801d0e3e) (w 0x192614381090692 0x1094113c7ab044d 0x1cdc38f86d3030a 0x2c04f80a3014a))) (q (q (w 0x424117823302fe 0x21e2052c649050e 0x16542b986c11026 0x1cfc2758089084a) (w 0x1ce421f87370a2a 0xeec28383a1087a 0x5fe2e588948213 0x199a052c1090149)) (q (w 0x2e439b41098776 0x113c21f83a08a2b 0xe822e5c515087f 0x110422981090a66) (w 0x5fa299c3490bc2 0x5fe18384ff033a 0x5fc2f0c5610e75 0x114439f82e90e62)))) (q (q (q (w 0x22421285330e6e 0x1c7c052871101fe 0x5fe29a831c81ff 0x120218ec39f08aa) (w 0x1ce4299c2f90b2a 0x109420f843d0e62 0x1cdc05287110112 0x3fc2af873f016a)) (q (w 0xc7618e83a0883f 0x1ce429980df0e61 0x1cfc20f831d0896 0x3fc05a87370abe) (w 0x1c440828089084a 0x9341b140ff814a 0x1152102c2050486 0xe7c27284e70202))) (q (q (w 0x16bc06f8205073a 0x41405a855f0203 0xd9a102c0ff014a 0x90e156847d051a) (w 0x2942b783ef0201 0x223a07fc0ff020a 0x1cfc22887370486 0x16bc06f880701fe)) (q (w 0x41405282050e3e 0x8ca052c4250112 0x18bc10087871052 0x38c07a82d50012) (w 0x1cc42aa806f021e 0xcf43fc82431046 0xccc0f4832f0266 0x8dc2c284e90b0e)))))) (q (q (q (q (q (w 0x89c36940f58a6a 0x16cc05280f481ff 0xe842af871f0212 0x29639f844108a6) (w 0x180417181ff0015 0x154426c83dc81eb 0xc27381018aaa 0x1bf4388828d045a)) (q (w 0x4160c28199033a 0x1e9c00181b90aa1 0x201c0fc87f91046 0x37c27485870266) (w 0x1429a82370b0a 0x157c38f855b014a 0x114c08484410742 0x3fa001c73f0b66))) (q (q (w 0x1cec082800302be 0x1cdc1d0871f0ab6 0x110422981090abe 0x1cfc2d9844d08a2) (w 0x1e6c2b94003884a 0xc1a485ca800b 0xcec0fe82e6814b 0x1c440ce85e081ff)) (q (w 0x642082c1850456 0x4140fa84e50202 0xe741af82ad0536 0x1b1c3de87f90a6e) (w 0x3fc398888305ee 0x2941ce839f08aa 0x41c0b1856f084a 0x59c39c859501fa)))) (q (q (q (w 0xc19981531046 0x18ac19d40a58b5e 0xa1c0bc850703f6 0xbdc18387310e22) (w 0x1b043e2883c81fb 0x1cc42a888830966 0x109414880df0a6a 0x1ce40018595087e)) (q (w 0x2942d78243088e 0x2941a0836281ff 0x116438841018b5e 0x40414682870dfa) (w 0x111c39c8003084a 0x1b1c3de87a88203 0x140c2bd87110e76 0x17407f84eb0a0e))) (q (q (w 0x10942ca82430202 0x10fc07e84470e72 0x3f600180a50b5e 0x3fe27f836b0a59) (w 0x40600183490a29 0x3f413e833f06c5 0x29605285af0202 0x3f61b382ef06c1)) (q (w 0x1cd2080c2f31045 0x11ba082c8170652 0x13ac2aa83c31066 0x1acc3cd867f0ae6) (w 0xd8c19f81050d56 0xab416186fd0202 0x109429a859501fa 0x10fc052871f0006))))) (q (q (q (q (w 0xcca052c4470e72 0x16bc0528101846e 0x4160278232814b 0x152c07e81531045) (w 0x14e42c640fd8b5e 0x208c1ac846b020f 0x10742c241098b5e 0x14e42b7822908aa)) (q (w 0xc2d780fd0212 0x5fc3df4003814a 0x14d42c640038006 0x14142bf40a58b5e) (w 0x4b405283a08213 0xc088812f01d6 0x4ce2d7889e814b 0x1552052c0a51046))) (q (q (w 0xd8a0a9c35b04a2 0x208c02e81530b5e 0x4b42d7810682a7 0xefc0888153025e) (w 0xc08b80a50766 0x28c16740a581fa 0x29c167409f813e 0x3dc04f800b019e)) (q (w 0x27e14680a501fa 0xe8402980eb0225 0x14e2bf81090a26 0x42ca820f0e71) (w 0x1bf400180b50152 0x41e05582ce81d7 0x1ce408381a50e6d 0x3ac38f81910112)))) (q (q (q (w 0x1c029873f051a 0xd8c04f80031046 0x3f415680df0b5e 0x1fe4001820f014a) (w 0xf6c0928734800f 0x201c14c86290b9e 0x15740ce873701be 0xab439d855f0e3e)) (q (w 0x16cc2bf83670a1a 0x1c14887110006 0x14e42aa40538112 0x155c259849a813f) (w 0x13fc04f852709c6 0x27e39f87110922 0xe6a052c4cb0ad5 0x1552075c42308c6))) (q (q (w 0x15d2083c5030a6a 0x160c21140eb81d6 0xe8407584eb0aaa 0x67404f40eb820e) (w 0x13403780eb0e76 0x1b0416c80e30226 0x189c3c3866f0f1a 0x1cc419787e30c42)) (q (w 0xc2d780df06c6 0xc1c04480070522 0x1c7c029873f0e22 0x14e07e82a5055a) (w 0x27e07880f50741 0x16bc0018109042d 0x674052873a81d7 0x3f415685af085a)))))))) (q (q (q (q (q (q (q (w 0x2052c71105f2 0xb1416186fd0aca 0x38c2ca80a50e3e 0xa441b1832f01fa) (w 0x1cc402680eb0e7e 0x1084245873901be 0x14c08b806f0222 0x2962d780070006)) (q (w 0x3d617c819d0859 0x1654084c4650e71 0x1bf42b285850002 0x3d438f82c50586) (w 0xe8429a81070e76 0xcbc075873f014a 0x37c1b182ad0e62 0x1bc07185af01fa))) (q (q (w 0x14c08b8111009a 0xc38880070522 0x43cc839a800f 0x45c33a80b50842) (w 0x4b426b86fd0096 0xc2ff873f06b6 0x13616182c5000e 0x1c029c5af02f1)) (q (w 0x44c02587f8814b 0x1c00180a5009a 0x164444f404d81fa 0x8bc2c887b6814b) (w 0xb6c19781e902f2 0xa1c08980e305b2 0x1e1c36086210cde 0x2d40258132816b)))) (q (q (q (w 0x22407e82ad0fc6 0x13438f82f7050e 0xc00385ff0e7e 0x61435e40b58e62) (w 0x1e1c35d829b0aea 0x174317866f049a 0xbdc197812d05b2 0x1c7c143805301c6)) (q (w 0x1cc42ff873f009a 0x44400381170096 0x3f2026c003016a 0x12c052804d055a) (w 0x1c14380b5022e 0xe08080df0006 0x1e2ab83b10aa1 0x1cfa011c42f0045))) (q (q (w 0x14e38f804d8abe 0x19d2052c3ad07e1 0xcf417140b5915e 0x19bc42e830c81bf) (w 0xbe43df85750d76 0x1b403d8731016a 0xcf41a087110a42 0xd84034832f0ff2)) (q (w 0x164c0b385b10a96 0x1cf42b1873b09ea 0x1b62af873f0006 0x126c044818510fd) (w 0x1b0440987d910f2 0x1ce205ac42f0ae6 0x164c27a80b500da 0x1cec00187770e7a))))) (q (q (q (q (w 0x80c2af873f0ac6 0x2d63ec849a80db 0x17f424c40eb8986 0x2641f440f58d56) (w 0x44c02584d681fb 0x3c43fe4101863e 0x216c33c4107862a 0x1c0415a84bf09ea)) (q (w 0x1d3c39187590eaa 0x1282092c7570dae 0xc0414c412f89ea 0x1dfc2fe812f0e56) (w 0x1c940ba875c8267 0x4ce09986130416 0xc0401586c90531 0x4ce099872d0ebe))) (q (q (w 0x1b4436f81750dc1 0x54c15d813282a7 0x1dc425f875e8267 0x12e4262875c82a7) (w 0xa62099c13302a6 0xc0425b812f0f1e 0x1c0c384870b056a 0xe82097c1330df6)) (q (w 0x145c31c41338a36 0x12c4024153845e 0x4ce284813282eb 0x5e60fb831505d1) (w 0x5d4083855902a5 0xc5417182e9025a 0x4cc118417f83ee 0x86439641338352)))) (q (q (q (w 0x13ac13541918e16 0x9ca0d4c22f0456 0x18320dcc89b0502 0x5d408141f58386) (w 0xc043994175862a 0x7f618a810283f3 0x6640ea85c90c25 0x1c7c23f873b097a)) (q (w 0x8c4129827509d6 0x4cc0de817d0456 0x159418a810703ee 0x5f60fa81750dfa) (w 0x4920ffc55d0e7d 0xf041b48373025e 0x2ac098830d0742 0x4b40c181850112))) (q (q (w 0xaf415b8722824b 0x4c618683a0825f 0x4960928117089e 0x12e42cd886908ad) (w 0x4940ff42018602 0x4b402e855900f6 0x88c10f824702f2 0x41c099825304ea)) (q (w 0x5d42ae8565062a 0x5f40c181fd03ea 0x804399412583ee 0x13ac19780df0e76) (w 0x60c0c28125045e 0x41c09981fd02fa 0x5d437e831503ee 0x1cf42b2871f03ea)))))) (q (q (q (q (q (w 0x7dc0ba812502a6 0x1d62092c315020e 0x1cfa0a9c5a101be 0xf02092c55d024a) (w 0x15b20bcc45310d6 0x5e41d0417d8986 0xe920bcc4b5061a 0x12d40bc81fd8bfa)) (q (w 0x69c03d86fd025e 0x2214118822f030a 0x6e406f81070e7e 0xb8c4028175068a) (w 0x4cc39d81f7062a 0xc5408381f702ea 0x4bc0bf873c825f 0x9d43fd8756825f))) (q (q (w 0x22142bf822f089a 0x5e62c883150eea 0x8bc22682750ea5 0x167c2d088850afe) (w 0x16440bf817902a6 0x7dc0838315025e 0x41c098412f82ea 0xc0409d413183ee)) (q (w 0x7dc18a80de8277 0x2d605a86c081bf 0x1bf20a9c4250ae6 0x37c399417983ea) (w 0x81636085748403 0xc04105c4f501d6 0x80439e873b0b2e 0x4cc097817902fe)))) (q (q (q (w 0xc540fb810702ea 0x5fc0cc873a82ff 0x7dc0ba813302f2 0x1cea0bcc315020e) (w 0x41c0fb81750266 0x3042ef4133862a 0xf2433186610c82 0x75c215854d0056)) (q (w 0x4e430b80050bda 0x1ad435586b10296 0x9a42cd856d06aa 0x10bc12c40c18576) (w 0x15b421a83ec82ff 0x166c05486d30182 0x109412c40c1857a 0x6f415e80c1022e))) (q (q (w 0x69c115818300ee 0x12e40bc87370e3e 0x4bc09984f50b36 0x201402f8175024a) (w 0x1de0fb831505c6 0x1bf418a8103065e 0x7dc17480e90372 0x141c39e831502ea)) (q (w 0x1c8a060c1070742 0x41e06080df02f2 0x8ac13a80c10e65 0x7dc18a8107034e) (w 0x8ba060c13102ea 0x1db2083c5590a2e 0x1d9c39686e104ee 0x4be3dc8356824b))))) (q (q (q (q (w 0x1bf419780770e65 0x7dc0fa80df05c6 0xd14083873d062a 0x7dc0ba80c105c6) (w 0x10bc0c94077862a 0x11041d040c18606 0xd1c2c7410788a6 0x4160d681048263)) (q (w 0x4ce22683170afd 0x5d6142808b0c31 0x1420bcc181038d 0x15ea028c36b09ea) (w 0x9fc00b418189f2 0x5341368356802f 0x60e0a58866829b 0x1d9a0c9c5eb03b1))) (q (q (w 0x17bc05f41b983da 0x1aba03fc07f01ca 0x1d7a05fc4f70972 0xa7a072c7710372) (w 0x66425c84f50f22 0x6f631188528373 0x9520ecc7f31035 0xac442b42018f6a)) (q (w 0x80440d420f8132 0x1cdc04c81b88403 0x85e37e873d0e76 0x8660cc84f50935) (w 0x1420fcc1f90e7d 0x16744454051885e 0x18ec3cd82848447 0x9a441c82a309da)))) (q (q (q (w 0x9a40cc812e844f 0x89a114c7750ee6 0x22c0c481910b7a 0xa4c14e829b012a) (w 0x1da413481d8844f 0x5d414e41d98eea 0x13b431d877f0f36 0x9a441c82a3025e)) (q (w 0xa4c0a581d9024a 0x9dc38241258192 0x1694092c1250e1a 0x174a0bac54308da) (w 0x1da20ecc1230472 0x492117c77303da 0x166c439412588ea 0x1c3411787608463))) (q (q (w 0x8de13b8736845f 0x90e0cc84bd10e1 0x15b2123c4c30f29 0xe920e7c29b039e) (w 0x9360cc84bd08be 0xa8a114c8ad0451 0x20ec11d87bb03a6 0x1252135c14b0b46)) (q (w 0x352136c4b301aa 0x1ad43de8227099e 0x8a41c0826d0ada 0x89e0fc814b0b46) (w 0x1d840cc8837102d 0x9343ae42298ee6 0x48c13d424d8b46 0x11c414d80d10312))))))) (q (q (q (q (w 0x95c31f87bd0ba2 0x205c43186b504ce 0x9ac04a824d0056 0x52c11381f90452) (w 0x17ec14d42278b46 0x165c18082298332 0x89c3b7876b0cba 0x89e39985610aba)) (q (w 0x1e6c22f818f0ae1 0x1aac04a808b031f 0x1c0c25d856d1076 0x19a438585390a32) (w 0x165c18085610e12 0x89c380870d0e0e 0x9a412342278aba 0x1d9c1c08326848f))) (q (q (w 0x8ec0e98356849b 0x168c04c80151076 0x90c39d423b8296 0x1cdc133c09904af) (w 0x264121426b844e 0x168c2ad826a84db 0x14440cd838c84d7 0x1acc38b82530c12)) (q (w 0xac40b886d10c6 0x9341be875b098e 0x8ec19385390996 0x89c0fc812502ea) (w 0x496135814b0b46 0x8dc3b9826d0ed1 0x168c113826b024a 0x49639c87330dfa)))) (q (q (q (w 0x5d62ad85610ed1 0x1d820cdc0ef0249 0x1cda113c7730e36 0x5d411382378aba) (w 0x1ad430b82690336 0x5d62d084c30ada 0x6240eb823f0b85 0x17a414d811d0196)) (q (w 0xc0422e87951076 0x18fc3de861702ea 0x1684261856d0d6a 0x16b43ba40cb84d2) (w 0x14e43b341758b52 0x66e23285850aba 0x1dd20ebc41100ad 0x4940ba819b06e2))) (q (w 0x75c3b3419b8196 0x1f140e7835683af 0x1b1c360863f0f7a 0x123421281370aee) (w 0xf4c232840b090a 0xc042cb81d70b5a 0x39f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,544757697216952384430357348393),(1,132504104698013),(2,1878071421747167324),(3,9445818464106941358256),(7,3136198723248962347013),(10,29319587364914252795289608),(11,3914933431841384546748081767972917),(17,316950432567971496243015000089),(31,109961968525449),(33,316950432383413984063329271840),(38,1482876),(40,38690238422648850718826569),(41,1015860),(43,15101264073),(49,14020102025498623565884),(50,864790092890742843),(51,16175136840),(52,9445602261634590810272),(54,869298094525030557),(59,102815948365981),(63,405340461017030679),(64,1878015339741216787),(66,7822230220408129495172),(79,61662227409873642359840900),(82,8117540287063730528404),(90,1715930838636208164),(92,995364242830393397),(94,309514329408709984077557989401),(95,1603343596529229865),(96,21270183501183478498270957802543751200),(101,3894638625909574359052661404540953),(103,815240602996326428),(106,16175136966),(107,58337054131054968615149713),(109,65288230010875998232559764),(111,869297544030871709),(114,594280135451020834569070125081),(115,123157449834592),(117,15532667476201741557796),(119,1843401),(122,1697916440126726212),(126,1531274456545533977),(127,309516445619311729872514547757),(128,633891798155415928511917170842),(129,855787295844180131),(130,71333560125763489614766213),(131,139103926198429),(132,1826912),(134,77378373745326614822183049),(140,13134644787616005070889),(141,38690238368603455361720380),(143,1715904447135522852),(146,8265006128513069522969),(148,103366643687583),(149,105014837387408),(151,316932297315487607662823374880),(152,8781650083768622760094),(153,9445872506202488266909),(154,1603343596999450660),(157,316950433158339367494494887977),(159,84626873593023827017891857),(162,4612172460518827106333),(164,1482852),(166,792320314938272089629398597649),(168,316950433158379923533862666300),(169,66797874463200465577091108),(186,141302344679536),(187,427410771060652797090494075670800032219140),(188,95668988608679),(189,1860009738398629923),(190,1693423836219244585),(191,38690238400132501849415736),(192,114852675792884723245228092),(193,34155991763765507781926937),(195,115154907193743536816980016),(197,89464606297072073175277604),(199,567612258207609209374119228549197149126660),(200,8855464075062946955301),(201,257509664124927370043389673480),(205,3894638629234120362992891634982937),(207,13134550210372683866117),(210,37782510914144219571716116),(212,881470133978745773448569356389),(215,1062975419295572137),(219,1085497268139204784),(220,37783101282012172315336724),(221,4706083584322330994628697533776004),(222,1967574487726864710787018183090196),(229,13134563722822712401961),(231,4564039850500482880226420221976617),(236,178282408046714765849063923716),(237,56523776100114064710279313),(238,3984965149814021595204),(242,106114751733918),(245,9445746396066469290144),(246,3726625148993387438105),(247,837768495126552637),(248,132503030800542),(250,102815948415139),(252,138551350501429),(254,196271416344632),(255,1745020),(256,30528513220557679190515737),(257,1482836),(258,1891582220629278780),(259,465521676315952699018717667461),(261,38690238422648848235438116),(263,84628386424216047893815318),(267,594280135450876726528021274649),(268,107599010140684363212693545),(269,77378373745326615426236561),(271,12819243169),(273,14020088499303357055005),(274,58035376132517817715196052),(276,38689463605332016649117737),(279,623990696393869991957739511833),(280,14020088508101866037308),(282,911162558709727164258098479149),(283,2072660),(286,12101960404002839068745),(288,38689205319403529608339481),(289,4722821377221892317204),(291,38689795484595756835610656),(292,131403519107230),(293,128655344099495),(298,12544240880419003080729),(299,8412291789153741643796),(300,4722929492203674501176),(303,106390195055573523063087129),(307,68913494467353490812641305),(312,38690238350587408054452256),(316,122060287451283),(327,106390084249006641368277017),(330,68915450169053607925415964),(337,792319407653467450361688490009),(360,14020102025498220527661),(363,38690238400122054005465113),(368,58337681405925716353351833),(377,17181843615),(390,15839617194),(391,131403183644834),(408,792320313167218022068265541673),(409,106114550341789),(410,72845344643623477736407197),(412,1053966022695665877),(426,508942496181854240),(438,15089819498399544918034),(439,1058449279075852442),(440,1974497),(458,8560262138234817290393),(460,222658218901580),(466,228707009364024),(469,16980517054),(474,1878069770600488980),(478,8154384221869138354346),(483,1157550456076796000),(485,17181450415),(499,1153060605445120093),(523,14020102025497146785821),(524,563003283292266521),(525,38690238382116451320766509),(531,14020102025498220863548),(543,128657693253789),(545,3579051189256885403677),(556,4612122918172334858281),(558,792320315381066004992599957545),(560,123709756735686),(571,16175079617),(572,132507124900030),(576,4722929483406306148372),(577,220455168622608),(586,131956697014313),(587,14020102025497549643836),(618,8560118007651766509701),(622,106115556016156),(624,1860047126492176426),(632,309519165960682791220285775897),(647,1878071421747036220),(652,16175186121),(658,1013430876934512800),(660,58336906516562834594365585),(662,37782916828106975731023932),(670,4722929479556069236765),(684,132503030833310),(691,633898146676441619514149699745),(709,66497819940297229112336524),(730,999920078253678749),(732,213862125879372),(733,216056316706820),(734,218255339962372),(735,12080062489),(736,220459195646028),(738,224852409729028),(739,986392784616775837),(742,3481897),(743,3514709),(744,3547417),(747,2679049),(749,3219725),(750,3350797),(751,213858098855952),(752,1744996),(753,1896038535417593891),(754,16174669993),(755,1932095923363209242),(756,96718788228420167501291537),(758,3481969),(760,792320313167218022068265410585),(763,3449113),(764,3121433),(766,3416421),(768,855787295844049043),(769,10330469437794794242065),(771,584378428746742609997659922589),(772,3514697),(773,3449161),(776,3350823),(778,1153045214430232729),(779,3547433),(781,3547437),(783,1693423835615338537),(786,7010609527554785386628),(790,4722695268184109531156),(794,1876092),(795,3350847),(799,3547457),(800,216061149134924),(801,15368986689),(802,14647165196274395291652),(803,123709554892947),(805,3252551),(807,31435797881084508140503048),(808,3252585),(809,1139543212782469324),(810,14899937481),(811,71333523232275341860118673),(812,217710416576588),(813,732891937394493123879929782280),(814,1026943871617933408),(815,224307486343244),(820,563012082606768184),(821,15772483782),(822,6087893974216440578068),(823,3383611),(831,3514721),(834,1080989263283986477),(836,1715930838636208196),(842,13134536690777708634148),(845,15973466207),(847,1697927436652216380),(850,128457186454244464937205808),(859,250093207523047756379608817689),(860,33853834064321745101848592),(863,1391665616875921433),(878,815240603533222034),(895,17248559200),(910,1135001668459929653),(955,16107995241),(956,1531279404817883209),(957,77379554359468629979144349),(958,123706736386205),(959,3416373),(962,3121529),(963,3449141),(964,3911115109376611991556),(965,3416405),(966,3481957),(969,2629913),(970,38689463443202430063738912),(971,77378373754336014509670569),(972,77380144799411771899379857),(973,3416445),(974,3121473),(977,123708011561121),(981,10201014325),(984,123706736386201),(985,14020102025496744132637),(989,18135953568264067204939784),(990,3547445),(993,130857253019814),(994,3449209),(1000,3911115109377417396240),(1001,12147720276),(1002,833265447134036008),(1004,3449189),(1005,3088725),(1007,7121258459103539544200),(1014,1607855444104937564),(1015,17181843646),(1016,72846340749793457857699976),(1018,846779545088639120),(1020,12953575568),(1023,58337459977440638203617416),(1024,842268798367260816),(1025,17181712574),(1026,12819325072),(1027,102266124607541),(1028,2596358899628229609337026416738324),(1029,855786745685713050),(1030,99516675235989),(1031,14899814550),(1032,6899861500321688936592),(1033,3449173),(1034,209463139803156),(1035,1693423833534890025),(1036,31435797858561011640344612),(1037,11363577188362517651481),(1038,13134568226422339739683),(1039,11363487115820214427684),(1041,132504104607902),(1042,15973810377),(1045,864785694038827049),(1047,283758665448800272),(1048,9445602264932320223377),(1052,309517654397435780977037541401),(1053,4722834890219999109140),(1054,1693422186348159032),(1055,3514649),(1057,38689463402654638174027796),(1059,1531270607113986073),(1060,66498484090646673965162644),(1062,32644834507258870775586852),(1063,32644834507258870775586861),(1079,250082023778480571959042277384),(1082,106114751766686),(1083,316950433158370914133973893168),(1084,1531292599292960788),(1086,10330559516384881221640),(1088,14020102025498287677499),(1089,14020102025497213886517),(1095,3394583748519991353364),(1097,16174882982),(1104,15570690217),(1107,9298226489421435977940),(1108,7707781168041525439243818044989532),(1110,1974473)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2337941,get4 s2337941 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2337941 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef414d85610321 0x1d9c3af88170d6a 0xc040e783710526 0x494065819b0b2e) (w 0x66e2ad873a8197 0x130c121883b03f2 0x1cf40e7c0990b42 0x11942c285390196)) (q (w 0x32c0e78175024a 0x102c32a4175824a 0x131c0778734839f 0x5d42cb83011076) (w 0x1ccc09280cb0132 0x6440de40cb8dfa 0x49604882930ebe 0x1cc401582f510dd))) (q (q (w 0xeac19e873b0e6a 0x1bac0488143024a 0x14fc25841258196 0x17f410c873a82eb) (w 0x130c2ca856d0d56 0x13720dec1ff0ac2 0x1cf400184bd0836 0x158406581bd0e76)) (q (w 0x1ce40ff859501ee 0x75e20c86ea837b 0x1cdc0ff81bd0e72 0x131c25e875c837b) (w 0x8ee13381bc844f 0x1e3407e83e70935 0xa7c31486270b9e 0x22b43b88191049b)))) (q (q (q (w 0xc8c11d859f0ad2 0x26406582930b56 0x99e39f8635037a 0x16ac19181990499) (w 0x32c3b7876b0cba 0x93631a81bd0132 0x95c2cf800301c9 0xf84133822f0646)) (q (w 0x32c0de86350132 0xcf404f40e5849a 0xdd409b80b70222 0xcf4300887d06ee) (w 0x12cc39881d10946 0x1aac2b9856d09d6 0x1e2c17585d10d82 0x61444786711026))) (q (q (w 0x69421788790046 0xf8406482930b2a 0x3941a480b90132 0x8e39c80cb037a) (w 0x1e2c35588170e69 0x26439c859510f2 0x6f40728023013f 0x22b424a856c8047)) (q (w 0x165443c878b0d56 0x8c0de80e50132 0x22b40dc876c816f 0x39404c80b70ed6) (w 0x39404f8023037a 0x18d411d4023837a 0x1bac35f829e813f 0x22b404f859f0322))))) (q (q (q (q (w 0x8c0de80990526 0x167c092409f8c6a 0xf8404f822f04ae 0x6f401186350132) (w 0xc24447409f8e72 0x27c0eb86f3086e 0x8e0de80990046 0x1cd41ea840b0919)) (q (w 0x1cdc0f687a300ba 0x200c1a0833f0e76 0x1cfc2d884650aba 0x27e01180cb0c6a) (w 0x1cda05bc5b11005 0x2dc01140e58ac2 0x164c39e40b78196 0x1e8c02e80010f32))) (q (q (w 0xd0419e833f08ca 0x32407283e1016e 0x32c01185b1013e 0x49405c80e4824b) (w 0x496065809f0692 0x12243cc8405042d 0xcfc23287a30ff2 0x16c4092809f016e)) (q (w 0x161205bc0cb0046 0x10e4092c3390a7e 0x2dc05c873708ca 0xd24011809f0b62) (w 0x952011c6fd0196 0xc5c172409f8fb6 0x1fc26f82da816f 0xea4214882f0fa2)))) (q (q (q (w 0x15dc11181230472 0x33415183530aea 0x19bc41f863d0d82 0x18843148787004e) (w 0xc040a5829d0f76 0x12d43ae407f8b3a 0x12ec3af40cb8982 0x782065c0cb0ee2)) (q (w 0x14ac0c284af047a 0x15342a3849b04a6 0x1cf433485e08323 0x1aaa0dcc1ff0602) (w 0x165c25d856d031e 0x25404585e10602 0x1ce4412873500fe 0x8c0dc84d10a72))) (q (q (w 0x189203fc73303fe 0x1cc4388833d03ea 0x22e17582f7060e 0x7cc21f8333022d) (w 0x6b4027822b03f6 0x1cc438880b304fe 0xbac17b83070116 0x1cd425d841a812b)) (q (w 0x14e4001882509ba 0x254334873d09a2 0x106437585610e76 0x1fc01181ff0b2a) (w 0x3a405b407f8e72 0x79c0f1824500ba 0x6b4269803509aa 0x203c2c0857e806b)))))) (q (q (q (q (q (w 0x3b41748083043a 0x1f6c2b640b78b16 0x1cec3bb873504aa 0x1804005855b006a) (w 0x1bac388873103ea 0x168c17f82fd05da 0xeac16687330e6e 0x1fc01180c90526)) (q (w 0x2dc005403585d6 0x19ac26a81e7020e 0x7d426983810076 0xee402804b0502) (w 0x12ec1b5866d03cd 0x162c089873b007e 0xba40fd81070ab6 0xa0426a800b01da))) (q (q (w 0x1cea01fc7350096 0x12cc266856d013e 0x201401d8735007e 0x1bac388873103ea) (w 0xbfc17e82ed0132 0xb3439987370b46 0x8c0648293006a 0x1d3201ac2eb00fe)) (q (w 0xd40fc403b85da 0xe1403081d8806b 0x20ec1ab800f06a6 0x168c0a58015041e) (w 0x20fc04c80230392 0x173c42387870c7a 0x1ccc39b881b0c52 0x3e39c803500fe)))) (q (q (q (w 0x58c09b82410dd5 0x167c0f2805d06c6 0x162439e845b08d6 0x562d583cb0756) (w 0x7a408080e305b9 0x17f407e81a9084a 0x1aa4355866f0f16 0x1cf43bb859f0ada)) (q (w 0x1cec00183330096 0x201c17a855b0dd6 0xcf43fc81e50e62 0xf2c00a832f0682) (w 0x3c39b82eb0b56 0x22a200ac07f0046 0x1c4402786c104fe 0xc1c04581851026))) (q (q (w 0x69421788790b2a 0x26400a873f03ae 0x1fc01182eb0e6e 0x1ddc41d4015801e) (w 0xc39e855b0b3e 0x10c439f86eb0646 0x1cdc04c888f085e 0x1ce4007807f002a)) (q (w 0x44c1038084801f 0x1ec0378523022e 0x15fc2ad848b07a2 0x1d6200ac44d0efa) (w 0xc043a040358076 0xd6149803500ca 0x4cc28e85b50741 0x1c44398853f089a))))) (q (q (q (q (w 0xbf417685850dd6 0x16a4399846505fe 0x1cf201dc1f9001e 0x1cec334803f86e2) (w 0x3c2ae873f0ac2 0x16a42c240658076 0x1c4427d803e80df 0x1cfc2ba84eb035e)) (q (w 0x3c01186430ab6 0xda43c386c10e66 0x206c31485cf108e 0x1ee03287370076) (w 0x19ac1c983cf0741 0x102c269838108c2 0x1ec39d82550e6a 0x18a42e7884706d2))) (q (q (w 0x8c03287371036 0x31a01dc03b001e 0xfc4292808302b6 0x12642bc8369084a) (w 0x189c3c3878d0d82 0x196232840507fa 0x10140b384470a49 0x1fe18486ea80f7)) (q (w 0x20e2ae807b0e7e 0x1cc400a82f50dd5 0x14fc29c833d0ff2 0xa4c03788030796) (w 0x16c4232808305d6 0xcf413f877a802b 0xc2439887110dd6 0x5439f82f7060e)))) (q (q (q (w 0x80439d40158b62 0x1cd42ae855b0e6e 0x3c01d801501de 0x6da041c0c90046) (w 0x19414684d109d6 0x12ec334829d0e7a 0x1584375873b0122 0x54077873500f6)) (q (w 0x3c06480830e7e 0x15b2032c0230076 0x11dc39e85930982 0x1cdc40d877f0d56) (w 0x54041873f00ca 0x8c06480ef0e6a 0x3e15c803b001e 0xdac25b86890461))) (q (q (w 0x1cfc39a873d09ea 0x5639d873703f2 0x382011c1870ae9 0x4f40bb403b82ba) (w 0xe601c803a80cb 0xee0cc836b1031 0x11e0d98047003d 0x1ee180859d0235)) (q (w 0x1f443028417029d 0x8fc08e84f90906 0x75422e857500c6 0xa42e6863d0d82) (w 0x64c09786270f0e 0x9a4157800f0536 0x167424b40298602 0x2160fd830c8107))))))) (q (q (q (q (q (q (w 0x17f41f58297093d 0xdc02e408b8f16 0x24606e80e1018a 0x78432b84a70261) (w 0xfe406d40998502 0x16401b815d0132 0xf7422780a480b3 0x161202cc0ab00b2)) (q (w 0xfcc254409988d2 0x1fb410c409f8b0a 0x1cd40288736814b 0x66434a40ab8e76) (w 0x5a40ab805c816f 0xbdc08f888281b7 0x1334450809081c7 0x3f6235805c81df))) (q (q (w 0xe22080c00f0da5 0x156c0fc411b8786 0x130c033873c823b 0x1f142b688170966) (w 0x156c39f80830d82 0xadc39c85a3023a 0x20f2072c73301ca 0x66414d877f0d56)) (q (w 0x1ce439f811f897a 0xadc11b81f90e76 0x2044172412f81ca 0x1c4401c880505c6) (w 0xbac17e87310e6a 0x1bac14d881f0d2a 0x22404d87bd0bfa 0x15b412186b50d56)))) (q (q (q (w 0xb2c25e81990b46 0x724149873b0e72 0x4bc0728101056e 0x1ec424440398e66) (w 0x14fc2a086eb020e 0x16a417f84650b0a 0x10ec22483a081cb 0x14fc2a087b10c2a)) (q (w 0x4042d484650b0a 0x12f4114412f8072 0x163410f84888263 0x14e426585ad0aa2) (w 0x1cd426380290e7a 0x15dc275842500ae 0xa6c3c386c10aea 0x165c232846d056e))) (q (q (w 0xf8c1bf838a8053 0x17142bb80210c9a 0x23c3cd860901c2 0x58435586b30112) (w 0x14f4375856d1076 0x1cd426385610e6e 0xa40cb818900ae 0xa4c165873f0b2e)) (q (w 0xe40fc82b70392 0xfa014c101025e 0x1cfc39d85970276 0xe415b812f0052) (w 0xadc01d40298e66 0x2dc39a4039898e 0x1aac2fe873b0e6e 0x89c20482b70ada))))) (q (q (q (q (w 0xa4080840f0ab6 0xec2d187388077 0x187a01fc1f90077 0x1cd404184c70f0a) (w 0x1cfc204840f0e6e 0xa400786d30e72 0x1dba01fc03b007e 0xfc02bc5970b46)) (q (w 0x1b4a01dc7330076 0x3c014803b081a 0xc340bc81748053 0x13ac1c0857f020e) (w 0x1bac34a849b0e6a 0x90c355809b0bfa 0x6642ae87370ada 0xbac2ad873b097a))) (q (q (w 0x16ac1e582b70392 0x4c439d403b8052 0xee15b803b0ab6 0xcf437582f50e61) (w 0x167c39e83ab0006 0x8da01fc2eb0e72 0x1cd42ad873b0072 0x1ce42cf873d115a)) (q (w 0xe6014803b007e 0x29201dc69f0ad9 0x1584042873b09d6 0x109405c8737087e) (w 0x130c053804f022e 0xc300873d0016 0x1c4419e80df02be 0xc2418387310dd6)))) (q (q (q (w 0xa41a482eb05ee 0x1f140be873c807f 0x1bac26e86c10006 0x10bc29e84590aee) (w 0x47c39d4085856e 0xfc04287370ac2 0xadc08087390e7e 0x1cfa01fc0390052)) (q (w 0xe401f87390b2a 0xebc21d83a08073 0x1bc24684890a7e 0x1b4c232840d02da) (w 0xa401c85b1001e 0x1cdc0f58124807f 0x10340b685250172 0x3c369873f08ca))) (q (q (w 0xa401c85b10692 0x175c0164029807e 0xb61c4838f06fe 0xeb41d0846907f5) (w 0x134c1ca866b072e 0xe62078381007a 0xdac045814d0059 0x3c1e2855d0e6e)) (q (w 0x1acc30486b50c7e 0x15b435585fd033e 0x1542016c4bb0566 0x7c400380990ca6) (w 0x14e426885a705e6 0x1ce4016819a807f 0x3c36980390e6a 0xa437e803f0e7a)))))) (q (q (q (q (q (w 0x20c407e8588805b 0x1cdc0c28442810b 0xb24266856103ce 0xa437e800f0da6) (w 0x3ec07c84728117 0x1ef433f82d90542 0x1a0c346868b0cde 0x1cec27b819d0936)) (q (w 0xc8c38886eb0116 0xdc1b382eb0642 0xcf43fc81e50e62 0x36c042832f0682) (w 0x1ccc2d583cb0592 0x1cf41e284c1005a 0xe439a8739007e 0x3c36980290dfa))) (q (q (w 0x1ce401f873d0b3e 0xd4a016c0290dfa 0x274047835100ca 0x223c071866f0c7e) (w 0x20c21786bb0d8e 0x1cda01fc3010566 0x1aac3cd85610106 0xe0c34d846e80cb)) (q (w 0x1b14409867f07ca 0x1cdc041842f0d82 0x130439e85390ac2 0x1cfc2ca8065107a) (w 0xa437e80390e6a 0x7e439c800f0da6 0x21639982b3005a 0x35425580590aa5)))) (q (q (q (w 0x17940c286eb09d6 0xa0c14d82230aea 0x14e426887bd0f36 0x1ad435587110812) (w 0x15b420d87370e7a 0x165425d807b0cd2 0x1bf401c87350e7e 0x1ce400786d30052)) (q (w 0x1ccc159802d03f2 0x30c076808680b3 0xdc1b480470016 0x204c044880507ca) (w 0x1b0424086eb0e62 0x20c217853d007e 0x1f0c0e185610e6e 0x20f4260873d0a72))) (q (q (w 0x1cec0428065065e 0x1ccc0fc82b300b2 0x1cd4016873f0b2a 0x1b4c01486fd0072) (w 0x1c4201fc739001e 0x11e175830705c2 0xfdc1c6802101b1 0x6bc388402186fa)) (q (w 0x14ac0a884eb09f6 0xf941b480210952 0x224305881301de 0x1cd42bb84810d82) (w 0x1cc2010c4cd0072 0xbdc0238059867a 0x1cdc2178020808f 0x16541e284c10ac2))))) (q (q (q (q (w 0xb2439c80390e6a 0x133445080db008e 0x1bf4016873f007e 0x8600786d30052) (w 0x1c04c85030741 0x16bc29c828d036e 0x1bf426680210e7a 0x1fa010c03f0052)) (q (w 0x2840484047812a 0x71401980db0016 0xb240c881e70386 0x8f425840658812) (w 0x2a03dc1c30ffe 0xffc04880c3015e 0xb240e284a501b6 0x8f40ef407f8812))) (q (q (w 0xb2403d807f0962 0x6140ce871100ca 0x182c3ec85ed026a 0x1b04361852b04a6) (w 0x11c2ba815110ee 0x165405584f5078a 0xfc39c802d0e7e 0x1cd4010873b0976)) (q (w 0x1b4c01486fd0072 0x74048402d801e 0xcfc0f381bb013e 0xd941ee80750a0e) (w 0x159c2ab80990742 0xa3426881b7000e 0xb439e85af0a72 0xe401f82c90042)))) (q (q (q (w 0x3c14986d30dfa 0x46c243401d8052 0xfec21283e306fa 0x1acc3cd86090aee) (w 0x1cdc2b6883b0d56 0x1ec42ad873f0ac2 0x1194266811d1142 0x1304159801d081a)) (q (w 0xa437e80390e6a 0x1ccc2d0800f0da6 0x1cfc0fc86688043 0x1cec39982b30aba) (w 0x113430a402d8042 0x150404d87b10dd6 0x16a403780e51076 0x840168737002a))) (q (q (w 0x11942a184c10b42 0xe439a801d081a 0x3c36980290dfa 0x35a00ac7330566) (w 0x2bc196800b0386 0x1cfa010c10b088a 0x8439b80b90afa 0x20c40488367067a)) (q (w 0xebc1ef805b0516 0x16c40b68525091a 0x1cf400a83490592 0x103401c864706e2) (w 0x7436986fd08ca 0x3e00782930052 0x1cba00ac0190081 0xf9200ec1ef006a)))))))) (q (q (q (q (q (q (q (w 0x1c3a010c36b0f16 0xa638e872f0606 0x172016c5590465 0xaf439940358502) (w 0xdea01fc6fd0073 0xdbc1d0401b8036 0x314200404181da 0xba409680f2808f)) (q (w 0x6c4005405b85c6 0x68400540658346 0x224155406f835a 0x16ec2ea802e80f7) (w 0x1c6403b8294805f 0x69c005407f8dea 0x21603286f9036a 0x1ea045c42b0aed))) (q (q (w 0xc143d9407b830a 0x2561328234811f 0xfa01bc03701c1 0x1e74047403f8692) (w 0x26e2fc80cc8133 0x10621e844b0081 0x44204ec04b0fe9 0x23a04fc0ed0082)) (q (w 0x23e0a080930136 0x15ca04dc2df021d 0x2122050c43509fa 0xee400d40a58896) (w 0x761a4801c8037 0x1b2053c1690a51 0xc14111406d8636 0x10618a80408157)))) (q (q (q (w 0x27a057c40f0729 0x724000409f862a 0x2de2d082468003 0x2ba05cc59d0181) (w 0xaf405b40af89a6 0x30627a80ea816f 0x1c42062c6110d39 0x19841e640d58606)) (q (w 0x26c0ed40d78bbe 0x10ac240409b8096 0x1404279865e81b3 0xc4c18886e681b7) (w 0x38e01e87f081bf 0x38a072c2ff0e5d 0x392071c2c709b2 0x6d401640e5860a))) (q (q (w 0x27404f402d809e 0x1baa04ec0a30b16 0xb9417181f31002 0x17c06f832f0e22) (w 0x1804042822480bf 0x602042c0df0dca 0x17c417409f886a 0x16b4401405f85a6)) (q (w 0x524213864081d7 0x3be0e4826f0c3a 0x3ce27a84b50931 0x3cc27a83e30af5) (w 0x3be0a4808b01de 0x17f407784350a1d 0x200c3b540ef8f36 0x2dc079c563078e))))) (q (q (q (q (w 0x2140e681d3093e 0x143c044834907c6 0xe82077c0ef0bfa 0x1cf40fd85c7066a) (w 0x19a40d582e30dd6 0x3e606f81490e22 0x1aac2e880ef01a1 0x3cc25e856d0d6a)) (q (w 0x3242178085016e 0x212077c0890692 0x1f14068856d03a6 0x15dc36386c10ba2) (w 0x3e41a480c901de 0x12f407940ef8112 0x20c05bc085016e 0xd5c3ca863b0f36))) (q (q (w 0x15409180f901de 0xcbc1a480c900be 0x3e404240558112 0x33a02fc3490192) (w 0x136c38884eb0c0e 0x17042ba85c70146 0x143c04584350dd6 0x18406985f50f36)) (q (w 0x1322042c0df04a6 0x197c249802700c6 0x17dc21a857501a6 0x18f406c84810f36) (w 0xd5c40487950c76 0x194402f8483010a 0xcdc31886330c6e 0x9e02a82d3065e)))) (q (q (q (w 0x20bc30187930bd1 0x9e02a82d3004e 0xfac2a2849301e5 0xed431e83570aea) (w 0x17d42fb878b0f36 0x9c09180cd1086 0x179a013c055065e 0x3e405b40558856)) (q (w 0x158c03f405f8692 0x22405888090926 0x1bac041857500be 0x18ec3cd80c90f2a) (w 0xcbc013823906ae 0x1842414027857e 0x18cc28785f501a6 0x17e21b8093066e))) (q (q (w 0x23c09184370086 0x2641ab4043857e 0xafc021823900c3 0x522013c2d3004e) (w 0xb8c0f48215031a 0x1bdc07586f28087 0x114021407f8626 0x16e42de85d9010b)) (q (w 0x158c34240998cb2 0x2dc23c80e6816f 0x5cc187857509fe 0x1fc17186590b7a) (w 0x23404b82d10412 0x25e21a842f0116 0x8340bd836d0991 0x2041f581bf09fe)))))) (q (q (q (q (q (w 0x17cc2fa878b0aea 0x1a4404b80cd1086 0xe6432f81e90c1e 0xb44045807f05c6) (w 0x4840918435085e 0x15dc169832f105e 0x16f42ed808480ff 0x138429786990d2e)) (q (w 0x20617181e90132 0x1e242f18611037d 0x204279820d01b6 0xba040c2e303d2) (w 0xf941d383850086 0x23404084350a02 0x15406880cd001a 0xc4c0908123024e))) (q (q (w 0x1f14375856d105e 0x1b142e8861b1026 0x1fc35d86c70d82 0xcbc132826304ba) (w 0x332006c02705a6 0x18dc19b8123012e 0x22c169832f01b6 0x17dc2ba857709f6)) (q (w 0xd5c31d863d0f36 0x1912006c027001a 0xfac32c8011070a 0xb44045809701a6) (w 0x15dc27d850109fe 0x1e2c3cd85f70aea 0xd5c3ca863b0c7a 0x9c197800d0472)))) (q (q (q (w 0x23c091805e801b 0x18400682d30472 0x112006c2bf001a 0x4610982110026) (w 0x42009c5630195 0xb4432f85dd016e 0x1aac30d879b0116 0x102c009856d0d6a)) (q (w 0xe8c22583d1090e 0x93c27383a100ba 0x1194401858f0b5a 0x3a42e382e303d2) (w 0x1bac197873905ca 0x52c0a38141026e 0x46006834d069e 0x50400883130dd5))) (q (q (w 0x33c0524011801a 0x7ec009c7390742 0x171c30087110206 0x52c37580df05c6) (w 0x3400881370282 0x1df4009400d865e 0x40c008c1fb03e6 0xb8c18183050e22)) (q (w 0x1ce417586010b8e 0xcbc00683050dd6 0x9e06a800c8027 0x1892016c5170059) (w 0x1ddc2b6402f8206 0x116c147867d0f8a 0xe8401685b70b12 0x15bc1a48563005e))))) (q (q (q (q (w 0xb9407485c708da 0xcbc01382e303f6 0x4c006834b05d6 0x165c00683050dd6) (w 0x19a40a4400d8e62 0x16b400682f10e7a 0x4e15f832f1006 0x16242c785390b6d)) (q (w 0x52c217827108b6 0x4c00682f10e72 0x165c2b7832f0692 0x4e007871e801b) (w 0x752006c053001a 0x252013c4b9032a 0x3c006402d8d42 0x272017c0bd001b))) (q (q (w 0x1cba020c0ed0082 0xbc39f4043801e 0x1161b88738805f 0x1f42029c55f005e) (w 0x1cf4031809f04b6 0xd440458139028e 0x1aac31f879b06a6 0x73c065856d0d6a)) (q (w 0x14c2b1800d0b2e 0x1ce42af873f08ca 0xafc009855f005e 0xc40d6801e805f) (w 0xc62128004803f 0x7cc07480350209 0x180417182e50016 0xe44201403580ee)))) (q (q (q (w 0x35439f405387fa 0x454035811080ab 0x15602a802e80bf 0xbac02080770db9) (w 0x171c0084061805e 0x1dc23680f705c6 0x15401782eb0082 0x1df4140809a8023)) (q (w 0x441a1834500ba 0x6ac01782eb00c2 0x6d4005401180aa 0x32436e8061844a) (w 0xbac02080770692 0x460088055005e 0x13c00f83b70069 0x33c00583a100ba))) (q (q (w 0x171c300807701ee 0x7ec0f9880b01d2 0xd601782eb05c6 0x2c00f805306f1) (w 0x19a00fc3e1018e 0x11cc2b684b3070e 0x17d433d86ab01a2 0x21c05d80050296)) (q (w 0xeec20e851f003e 0xb7c406805f114e 0x195c0ed84eb09ca 0x10bc02e82810096) (w 0xbac1f080c90e72 0x1dc02b8563005e 0x1cfc1a283430356 0x7e02a8011006a))))))) (q (q (q (q (q (q (w 0x32430080cf00c1 0x3dc01782eb0692 0x224c39a403580ee 0x1cf42b686ab0042) (w 0x52c2178355097a 0x71c39c86fd0e76 0x158c00680350686 0x15400f873f00ee)) (q (w 0x3c38f801100ae 0xbc1788730801b 0x1baa006c00d0e7e 0x3439f802f060a) (w 0x4a006c0130abe 0xafc00640118abe 0x99427d8838801b 0x861308026803f))) (q (q (w 0x1b04013c7d9017d 0xd60078722805f 0x15ca020c3d70aad 0xc2c2bd404f89de) (w 0x5a41b3405389f6 0x10cc2cc805280ab 0x15e06183fe80a7 0x17e00785650e45)) (q (w 0x12f41d285fd0231 0x6600c807c80c3 0x18e01e82c903cd 0xfa2033c0c50a61) (w 0x9fc167407d8856 0x14203fc36306c2 0x101c1fd40518b32 0x1bac001873c8103)))) (q (q (q (w 0x3c39640038e66 0x7dc03b805a810b 0xe0402b40098012 0x16e0ab882280af) (w 0xda03bc43701fd 0x9c102403782d2 0x1e5a043c59309f6 0x1fba045c27f0632)) (q (w 0x12046c5af0ff2 0x12b2047c3a509ea 0x104439c40958702 0x2660b38738812f) (w 0x1ce204dc5a90e71 0x113439c409d8826 0x2960b28738813f 0x1ce205bc1610e71))) (q (q (w 0x16b439c40bd888e 0x31622487388187 0x1ce2063c4630e71 0xf4c39c40cb88ce) (w 0x33e23d8738819b 0x1ce2068c3d90e71 0x102c39c40d3882a 0x366206873881ab)) (q (w 0x1ce206dc4050e71 0x10ec39c40df82da 0x3ae0ad873881cf 0x1ce2077c1590e71) (w 0x5bc39c40f382aa 0x3ee0b5873881f3 0x1ce207ec48f0e71 0x122439c40ff890a))))) (q (q (q (q (w 0x40e24687388203 0x1152082c46d07b9 0x11b40b8410788da 0x15e20780568223) (w 0x7a01bc2c9006d 0xd2400b401f8606 0x40403c80fe802f 0x2061c0808081ff)) (q (w 0xea08ac00d0da5 0x116c04041198b2e 0x46e2cb861e8103 0x3ae07580f900b9) (w 0x8cc116806b0255 0x47e15381e6823b 0x213a090c2f90ae9 0x1b4375412389fe))) (q (q (w 0xd92092c71f00db 0x1b32093c5af01be 0x4ae3ea86d70586 0x3f2096c5650db5) (w 0x25204bc097019a 0x3bc02e40958386 0x134c04a40ef81f6 0x34c06f80e0812b)) (q (w 0x1eac2df86d081f7 0x4be06d83fa81fb 0xb8a002c42f0009 0x13ec2a441318686) (w 0xc2c16b41338b26 0x2863cd80a0826b 0xb205fc1fd017d 0x8d2013c5a1004e)))) (q (q (q (w 0xb14034402d84c2 0x4e6115871080d3 0x1c4209dc1f30e21 0x3640804017802e) (w 0x96012865a827b 0x1c42030c2bd00c1 0xc9438841418632 0x52618a8710828f)) (q (w 0x1c420a5c1ab0e21 0xc44388414d8506 0x5461198710829f 0x1c420aac51d0e21) (w 0xcac388415784fe 0x56e0fb871082b3 0x1c420b0c50b0e21 0x88438841638512))) (q (q (w 0x126024871082cb 0x1c42025c04b0e21 0x156438841678fbe 0x5ae1de871082d3) (w 0x20aa0b6c8750e21 0x824014416f8412 0x1be03787108053 0x1c42071c0e30e21)) (q (w 0x22c388407f80fe 0x2600487108117 0x1c4208ec11d0e21 0x45439b406980d2) (w 0x1da20b8c733022b 0x3ba0b9c6e3001a 0xcc070417584a2 0x32c0b64033815a)))))) (q (q (q (q (q (w 0x25402b800a815b 0x1bfc06f806880af 0x207403381c080d3 0x17f4010818b0396) (w 0x65435a86ab0c2e 0x264375402189ee 0x25605e86ea80cf 0x1baa04cc10d01b9)) (q (w 0x208c09340b7816e 0x9740b78756817b 0x1c04006870481bb 0x5be00786fa821b) (w 0x24607780d90121 0x4f2077c53b0aa9 0x19a439740c7818e 0x55c1258138827b))) (q (q (w 0xbc4041416782ce 0x45e08b86ea8107 0x4e60a081570271 0x5de18284330075) (w 0x1baa098c13b0261 0xafc399413b8292 0x47610f811c8293 0x4e2019c2c70065)) (q (w 0xc1c09141398296 0x1862cb80608247 0x7a016c4b90059 0xc2c03b401f857e) (w 0x3b607686ea80ef 0x1baa074c0e90dd5 0x2a437540f181e2 0x28e05186ea8153)))) (q (q (q (w 0x1baa0bcc31b0dd5 0x574375415f82be 0x42e08586ea82bb 0x1baa058c0b10dd5) (w 0x12c37540b38166 0x27e04f86ea8097 0x1baa052c0a50dd5 0x56437540f381e6)) (q (w 0x51e0a386ea82b3 0x1baa089c1130dd5 0x3dc088410f821e 0x446268855681ef) (w 0x40407f80f300b9 0x2c4051800a82f7 0x2c6295858c8147 0x56c00480f105d1))) (q (q (w 0x12c08940098276 0x36c08483fc8227 0x106267804082fb 0x3820a4c1490da5) (w 0x5e41b340e181b2 0xb14093418180ce 0x61e0848584824f 0x772097c109025d)) (q (w 0x15b20c4c73706d6 0x5420c5c5a1007e 0x1241dd83af0032 0x1cfc17c87308033) (w 0x63605482aa8093 0x11e06c80cb008d 0x63e06f85af0205 0xd1409d80e905c9))))) (q (q (q (q (w 0x1740b480ee81d3 0x64607c821a81df 0x14e42ab80d10119 0x64e3fc835c81a3) (w 0x2f2067c0cf0aa9 0x65e2d7858d0196 0x37c069809901f5 0x5603980148133)) (q (w 0xd8a02ac82300a9 0x5b2039c589015a 0x56c00540ad8682 0x3b4083816b0032) (w 0x12c08b810f01e2 0x134437f80d08033 0x10404640d1851a 0x42408040418b5e))) (q (q (w 0xdac07a811a81bf 0x4c4074805c81e3 0x13d425e80f081eb 0x2a078c73b0e6a) (w 0x1952005c00901da 0x3d2076c0d30212 0x3b407840f5828e 0x1bf402287330e7a)) (q (w 0x3c62b2801281db 0x3b607680fb8e6e 0x41e3ac855f0069 0x5840aa80c70741) (w 0x26c04f81590afe 0x27e07680b70e7e 0x2de386855f02dd 0x12f401380210315)))) (q (q (q (w 0x3b43ac87750e76 0x2dc0228011013e 0xf840b8402781da 0x45c059800a813f) (w 0x17402580a50226 0x1c8409d813101d2 0x46c355879b1102 0x25425e808509ea)) (q (w 0x1cdc2b2800f0b2e 0x1cec0138733013e 0x3c3e9872e8017 0x27c39b855d0016) (w 0x36c1f8400b804e 0x6e04a81170036 0x22431680bb02f9 0x1c942cb801b0da2))) (q (q (w 0x1cdc04a80c3012e 0x163200dc09f001e 0x220419784eb019e 0x4c400e872106a6) (w 0x2940b4805d0a76 0x157400d813701e6 0x18fc2cb80c30e6e 0x46c355879b0d6a)) (q (w 0x1cec25e809f001e 0xe341be812e8037 0x3ba00ec4bd0056 0x25c06680f3014a) (w 0x13f406b801d0e4a 0x220419885f109d6 0xbac09d85e90e42 0x18fc3cd86090036))))))))) (q (q (q (q (q (q (q (w 0x46c35a86ab0d66 0x12f42cb800f0da2 0x1cec04f8737012a 0x159402180c30a86) (w 0x27c39b855d0016 0x15b2005c0270e66 0x1a8409985930042 0x1d5c25e81950182)) (q (w 0x19941e6401b81ba 0xdfc012838f0c96 0x193c21a86170c12 0x12740c4868d0d16) (w 0x12f40ca802b06d6 0x14643a7401d89fe 0x150c39b8539003a 0x2c36b801b00be))) (q (q (w 0x2e08380270e76 0x1b4c00dc00d01f5 0x1bea005c00b004e 0x1b34007810d0aca) (w 0xe4005c0270016 0x7401f8700803b 0x5d42c4400b8016 0x26c08481870202)) (q (w 0x862c9808e803b 0x12f401080450ead 0x2c01a8203086e 0x157c3ac40258e76) (w 0x9601c8035004a 0xc1421b84bd0231 0xae39d8737004f 0x314073853f0741)))) (q (q (q (w 0x3c397801d030e 0x9400580d90056 0xae157871e803b 0x1cdc21b84bd0075) (w 0x26c07285910056 0xac00e809b0086 0x7639d80250016 0x1cdc01280270015)) (q (w 0xaf400e804d0e76 0x1cdc00686d3004a 0x1cf2005c0f1004a 0x2c37e401d808a) (w 0x24c40a85728017 0x962c984f5086e 0x79c01980470491 0x134c02b8381104a))) (q (q (w 0x1632013c03d01a6 0x51c0c6402b8a82 0xd60a582c70067 0xb1c01340438026) (w 0x1bc39a8013004f 0x11e08480d904f2 0x11c02184370311 0x7439b84b509ea)) (q (w 0x1b4c39d800b0e7e 0x363998737001a 0x15d2021c5390221 0x13fc25d836b0d12) (w 0x9a023c5970606 0x42413c873500ca 0x11c005801301b2 0x1cdc39f873b0e66))))) (q (q (q (q (w 0x443998115001a 0x37a005c0130aca 0x2c03386ff013a 0x2b41b3400d812a) (w 0x1bfc00682cf00fe 0x2c03384dd0aca 0x26400a80e0801b 0x2a416282ab0302)) (q (w 0x1ca00ac17900ce 0x1bfc19e813101d6 0x1a400940278282 0x2c4011404d8016) (w 0x13741b140238196 0x134369405780ce 0x1762c9820a809b 0x34c39b80770e69))) (q (q (w 0x17439e405f813a 0x2c19e8049008a 0x11639d804d032a 0x213200ac0150e3d) (w 0x12f427f8307056e 0x1bfc00a873b032a 0x21a00ac04d0016 0x153c0c740498616)) (q (w 0x49c05e81970196 0x1c7c39e805f058a 0x11400a8049001e 0x2c026873b097a) (w 0x5639f86d30dfa 0x164c00680310001 0x2c3fc80f9067a 0x82000c73b09ea)))) (q (q (q (w 0x3616084bd086e 0x12f406480010749 0x62c982c10e76 0x4010c2fb0cd1) (w 0x2c39d833d0e62 0x1ac2000c0150582 0x32c2b6858d0d4a 0x1bfc02b825302da)) (q (w 0xb0439d84bd0016 0x9c01087308063 0x3c00080310e3e 0x164c00a82c10016) (w 0x1bf400e873b09ea 0x1b0409080588003 0x13fc2c981950182 0x1a84016852b0b0e))) (q (q (w 0x65437f85930182 0x439d800b003a 0x1622000c73f0dfa 0x5c39b40158dfe) (w 0x861618012802f 0x43fc84dd0322 0x5ea013c00b0dfe 0xb606c80910216)) (q (w 0xb407e81230279 0x840c8818105d6 0x9c00e81e5096a 0xd0419f86ff0e76) (w 0x42400587f90002 0x151c2958584803b 0xf0c2bd86c30bda 0x9e07f8103084a)))))) (q (q (q (q (q (w 0x36c07e80170279 0xbac0a0802701b2 0x12d427a80210322 0x1bfc39d873d0b26) (w 0x2c3fc80f90002 0x2c00080d10212 0x4d403b86d8802f 0x36406a80db0e6e)) (q (w 0x1bfc2c984b5004e 0x42400587f901f2 0x5c185873b09fe 0x34439e4017803a) (w 0x40058017003b 0x19c0108364802f 0x7940658014804f 0x4a00ac6ff004e))) (q (q (w 0x8c0f240278116 0x2c37f836504a6 0x12d42c980170002 0x8e185873b09ea) (w 0x8c07581090055 0x1bfc00a8021004e 0x7400b80010016 0x4439f80010016)) (q (w 0x62c00286aa8003 0x1cfc25c85a509ea 0x437e87330e6e 0x28c00c400b8e76) (w 0x51c07a800902c6 0x1e6c04187308013 0x2ac00440158d56 0x15b4355879b002a)))) (q (q (q (w 0x1cdc2ce84bd00c2 0x2c37e873f0e7a 0x1cec00080130e66 0x2e2004c733007e) (w 0xea005c25d09fe 0x3da00ac15d060a 0x1cc40a780f50252 0x1e6c041800b002a)) (q (w 0x10bc25e856d0d56 0x4c0b881370b3a 0x2439d87370002 0x1bf401c873f0e66) (w 0x1ae2004c0130aca 0x34050807d027e 0x1ad42e880930d6e 0x1aac3cd804f0f16))) (q (q (w 0x15b4359867f08e6 0x16542198143097a 0x2600880088017 0x362ce817f0e6d) (w 0xf4269840f072d 0x51439a83c30702 0xd410184f500a2 0x1cec369800f0e3e)) (q (w 0x5639980010012 0x52400bc0af0e69 0x340ee836906d6 0x1cd2006c737085e) (w 0x76369801981c6 0x3425d80130e7a 0x862ce8176801b 0x1b540a8804b01e9))))) (q (q (q (q (w 0x20c0108035028e 0x16742b686ab0f36 0x860a5873d029a 0x1b4c36080ab0069) (w 0x8e21787791026 0x6601180190291 0x6401084bb0039 0x1cdc009800d09d6)) (q (w 0x1cec00a80f10e7a 0x1cfc39980090002 0x3600887330036 0x562968369002d) (w 0x13dc1818047085e 0x159439f8737096a 0x24399800f0e3e 0x26000800d0e76))) (q (q (w 0x5e01481830da1 0x5ca00cc01f0da5 0x3c00b80190aca 0x425a80090e66) (w 0x1cd2004c73b001a 0x4c1018047115a 0x34004873d0e66 0x26008873f0e76)) (q (w 0x361a080550ff1 0x341af805b06c1 0xdc1fa8584801b 0x1c0208105014e) (w 0x134429c828d0086 0x1e00480010b5e 0x2400982c300d9 0x1d408f8006801f)))) (q (q (q (w 0xa340068557011a 0xb0c2d7853909a2 0x52003c0130012 0xc2c219820300a2) (w 0x1cf43bb84f70e7e 0x1cec0088001000e 0x79a003c00f0026 0x1e403a83670552)) (q (w 0x13441468557011a 0x2416185af0a72 0x4d436940158026 0x1cdc040825e802f) (w 0x13c439a40198da6 0x19fc00b80190da6 0x1cfc18580530d8a 0x13dc0078001000e))) (q (q (w 0x1cec00880150e7a 0x400a873d0b3e 0x3e00686cc800f 0x1cfa003c0070df9) (w 0x2d42bb40118022 0xa00ac30b0866 0x54001c34902f2 0x12f40ca80130012)) (q (w 0x165439d84ff000e 0x49200ac0010022 0x4c1498009058a 0x1b4c16080be802f) (w 0x167c39d80070972 0x5e00b8001002a 0x4400b802f00a5 0x439d8007002a))))))) (q (q (q (q (w 0x562698062800f 0x1c409c84e502cd 0xcf43fc811d00d6 0xb0c0a0808b06ce) (w 0x49200bc14b02ae 0xa4c00483490256 0xc00440198026 0x5940c940038026)) (q (w 0x54c08b401b8096 0xcc0af81850036 0x6e0a082c50152 0x7627a84bd04b1) (w 0x7e14982ad0249 0x7c00e842f0259 0x12f400184f50036 0x1654004873b0032))) (q (q (w 0x400880070026 0x16bc00b800e8033 0x3e1a4812b0282 0x55c0a580150e69) (w 0x1b4c10180510dfa 0x1cec004800f0e7a 0x4400080070026 0x362d7800c801f)) (q (w 0x1f641f4807b0935 0x16542b986c11026 0x3439e84f50406 0x12f42198141058a) (w 0x400c800f0da6 0x1c009873b0022 0xb0c37e400d8012 0x3e004801300da)))) (q (q (w 0x562d780170df9 0x5439e80250e6d 0x4439d800f0aca 0x3400480070026) (w 0x13d40028202800f 0x15b435580130006 0x12f400885950582 0x3400080070e76)) (q (w 0xb0400587368007 0x3400380030aca 0x1cec00080110026 0x130ac6) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h44 h59 h60 h91 h122
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u58 := (R u59 (R u57 Z2914 57) 59)
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u63 := (R u60 (R u59 (R u57 Z3000 57) 59) 60)
  have u51 := (R u60 (R u59 (R u57 Z3001 57) 59) 60)
  have u43 := (R u60 (R u59 (R u57 Z3002 57) 59) 60)
  have u27 := (R u60 (R u59 (R u57 Z3003 57) 59) 60)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3905 u27 27) u91 91)
  have u67 := (R (R Z3906 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u39 := (R (R Z4039 u27 27) u91 91)
  have u103 := (R (R Z4040 u27 27) u91 91)
  have u107 := (R (R (R Z4042 u27 27) u43 43) u91 91)
  have u115 := (R (R (R Z4045 u27 27) u51 51) u91 91)
  have u127 := (R (R (R Z4049 u27 27) u63 63) u91 91)
  have good : Claims4 f s2337941 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z1070 u69 69),(R (R u107 Z2221 107) u123 123),Z3469⟩,⟨(R (R Z410 u25 25) u41 41),Z1220,Z2475,Z3763⟩,⟨Z687,Z1513,Z2773,Z3984⟩,⟨(R u65 Z849 65),(R u115 (R u107 Z1799 107) 115),(R u127 Z3247 127),(R u65 Z849 65)⟩⟩,⟨⟨Z141,Z1114,(R u101 Z2317 101),Z3563⟩,⟨Z470,(R (R Z1313 u25 25) u58 58),(R Z2567 u58 58),Z3828⟩,⟨(R u7 Z719 7),Z1541,Z2801,Z4018⟩,⟨Z891,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u60 Z3282 60),Z891⟩⟩,⟨⟨(R Z190 u67 67),(R u7 Z1148 7),Z2365,Z3620⟩,⟨Z520,(R u60 Z1414 60),(R u60 Z2664 60),Z3876⟩,⟨Z770,(R u127 Z1589 127),(R u127 (R u115 Z2850 115) 127),Z4050⟩,⟨(R (R (R Z943 u3 3) u27 27) u51 51),Z1957,Z3324,(R (R (R Z943 u3 3) u27 27) u51 51)⟩⟩,⟨⟨(R u7 Z340 7),Z1195,(R u107 Z2409 107),Z3689⟩,⟨Z598,(R Z1494 u89 89),(R (R Z2722 u49 49) u61 61),Z3956⟩,⟨Z797,Z1655,(R u122 (R u121 Z2980 121) 122),Z4112⟩,⟨Z1019,Z2117,Z3384,Z1019⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1076,(R u107 Z2253 107),Z3477⟩,⟨Z440,Z1224,Z2484,Z3780⟩,⟨Z696,Z1519,Z2786,Z3993⟩,⟨Z866,(R Z1839 u44 44),(R u127 (R (R Z3260 u123 123) u125 125) 127),Z866⟩⟩,⟨⟨Z160,Z1122,Z2332,Z3569⟩,⟨Z478,(R u122 Z1332 122),(R (R u115 (R Z2641 u113 113) 115) u123 123),Z3858⟩,⟨(R u71 Z733 71),Z1545,Z2805,Z4027⟩,⟨Z897,(R u37 Z1913 37),(R u127 Z3293 127),Z897⟩⟩,⟨⟨Z285,(R u71 Z1165 71),Z2369,Z3644⟩,⟨Z546,Z1437,(R Z2670 u51 51),Z3881⟩,⟨Z776,Z1606,Z2881,Z4059⟩,⟨Z970,(R Z2033 u39 39),Z3331,Z970⟩⟩,⟨⟨Z360,Z1200,(R u127 (R u107 Z2420 107) 127),Z3708⟩,⟨Z628,(R (R Z1498 u89 89) u125 125),(R (R Z2748 u113 113) u125 125),Z3962⟩,⟨Z801,Z1712,(R u60 (R u59 Z3057 59) 60),Z4138⟩,⟨Z1023,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3390,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1098,Z2260,Z3506⟩,⟨Z452,Z1228,Z2541,Z3799⟩,⟨Z701,Z1531,Z2792,(R (R Z4000 u27 27) u91 91)⟩,⟨Z875,Z1846,Z3264,Z875⟩⟩,⟨⟨Z179,Z1127,Z2342,Z3609⟩,⟨Z483,Z1406,(R (R u115 (R Z2646 u113 113) 115) u123 123),Z3862⟩,⟨(R u71 Z748 71),Z1555,(R (R (R Z2832 u39 39) u51 51) u63 63),(R (R Z4034 u27 27) u91 91)⟩,⟨Z904,(R u101 Z1934 101),(R u127 Z3300 127),Z904⟩⟩,⟨⟨Z293,(R u71 Z1175 71),Z2374,Z3654⟩,⟨(R Z571 u44 44),(R (R Z1445 u91 91) u124 124),(R u115 Z2680 115),Z3942⟩,⟨Z782,Z1628,Z2907,Z4070⟩,⟨Z986,Z2052,Z3339,Z986⟩⟩,⟨⟨(R u71 Z365 71),Z1206,(R Z2458 u44 44),Z3715⟩,⟨Z635,Z1504,Z2760,Z3971⟩,⟨Z808,(R Z1735 u33 33),Z3178,Z4154⟩,⟨(R Z1046 u5 5),(R Z2165 u105 105),Z3427,(R Z1046 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1105,(R u37 Z2285 37),Z3524⟩,⟨Z456,(R Z1309 u25 25),(R (R Z2562 u49 49) u58 58),Z3821⟩,⟨(R u7 Z707 7),Z1537,Z2797,Z4011⟩,⟨Z879,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3278,Z879⟩⟩,⟨⟨Z185,(R u7 Z1137 7),Z2356,Z3613⟩,⟨Z491,(R u60 Z1410 60),Z2660,Z3868⟩,⟨Z764,Z1581,(R u127 (R u115 Z2837 115) 127),(R (R Z4043 u27 27) u91 91)⟩,⟨Z914,(R u101 Z1938 101),Z3318,Z914⟩⟩,⟨⟨(R u71 Z320 71),Z1189,Z2381,Z3665⟩,⟨Z593,(R (R Z1470 u25 25) u61 61),Z2692,Z3948⟩,⟨Z791,Z1637,Z2911,Z4077⟩,⟨Z996,Z2057,Z3372,Z996⟩⟩,⟨⟨(R u71 Z369 71),Z1213,Z2465,Z3756⟩,⟨Z653,Z1509,Z2767,Z3980⟩,⟨(R u1 Z823 1),(R Z1759 u97 97),(R (R Z3183 u58 58) u61 61),(R u1 Z823 1)⟩,⟨Z1056,(R u107 Z2214 107),Z3437,Z1056⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1072 u69 69),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3470⟩,⟨(R u65 Z415 65),Z1221,Z2476,Z3775⟩,⟨Z688,Z1515,Z2780,Z3987⟩,⟨(R (R Z859 u89 89) u113 113),Z1830,(R u127 Z3257 127),(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨Z155,Z1115,(R (R Z2325 u105 105) u125 125),Z3564⟩,⟨Z472,(R Z1314 u58 58),(R Z2590 u113 113),Z3829⟩,⟨(R u7 Z722 7),Z1542,Z2802,Z4019⟩,⟨Z892,Z1905,(R u60 Z3283 60),Z892⟩⟩,⟨⟨Z247,(R u71 Z1158 71),Z2366,Z3632⟩,⟨(R u107 Z523 107),Z1431,(R u60 Z2665 60),Z3877⟩,⟨Z771,(R u127 Z1594 127),Z2859,Z4053⟩,⟨(R u115 Z947 115),Z2011,Z3325,(R u115 Z947 115)⟩⟩,⟨⟨(R u7 Z342 7),Z1196,(R u127 Z2411 127),Z3690⟩,⟨Z599,(R (R Z1495 u89 89) u125 125),(R u101 Z2729 101),Z3958⟩,⟨Z798,Z1656,(R u122 (R u121 Z2981 121) 122),Z4133⟩,⟨Z1020,Z2135,Z3385,Z1020⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1083,(R u107 Z2254 107),Z3481⟩,⟨Z443,Z1225,Z2485,Z3782⟩,⟨Z697,Z1520,Z2788,Z3995⟩,⟨Z868,(R Z1842 u44 44),(R u127 (R Z3261 u125 125) 127),Z868⟩⟩,⟨⟨Z161,Z1123,Z2335,Z3570⟩,⟨Z479,(R Z1335 u89 89),(R (R u115 (R Z2642 u113 113) 115) u123 123),Z3859⟩,⟨(R u71 Z739 71),Z1546,Z2806,Z4028⟩,⟨Z901,(R u37 Z1915 37),(R u127 Z3294 127),Z901⟩⟩,⟨⟨Z287,(R u71 Z1167 71),Z2370,Z3645⟩,⟨Z557,(R (R Z1442 u91 91) u124 124),(R u115 Z2674 115),Z3939⟩,⟨Z777,Z1607,Z2884,Z4061⟩,⟨Z976,(R Z2034 u39 39),Z3333,Z976⟩⟩,⟨⟨(R u71 Z362 71),Z1201,(R u127 (R u107 Z2427 107) 127),Z3710⟩,⟨Z629,Z1500,Z2753,(R (R Z3963 u27 27) u91 91)⟩,⟨Z802,Z1726,(R u60 (R u59 Z3061 59) 60),Z4147⟩,⟨Z1028,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3397,Z1028⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1100,Z2262,Z3509⟩,⟨Z453,Z1288,Z2553,Z3801⟩,⟨Z702,Z1532,Z2793,Z4001⟩,⟨Z876,Z1865,(R u60 Z3275 60),Z876⟩⟩,⟨⟨Z181,Z1128,Z2345,Z3610⟩,⟨Z484,(R u60 Z1407 60),Z2647,Z3863⟩,⟨(R u71 Z751 71),Z1556,(R u115 Z2833 115),(R (R Z4035 u27 27) u91 91)⟩,⟨Z906,(R u101 Z1935 101),Z3305,Z906⟩⟩,⟨⟨(R Z296 u69 69),Z1182,Z2375,Z3658⟩,⟨(R Z572 u44 44),Z1447,(R u115 Z2683 115),(R (R Z3943 u27 27) u91 91)⟩,⟨Z787,Z1629,Z2908,Z4072⟩,⟨Z989,Z2054,Z3351,Z989⟩⟩,⟨⟨(R u71 Z366 71),Z1209,(R Z2461 u44 44),Z3737⟩,⟨(R Z647 u69 69),Z1505,Z2762,Z3973⟩,⟨Z811,Z1749,(R (R Z3179 u58 58) u61 61),Z4156⟩,⟨Z1051,(R u107 Z2201 107),Z3432,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1108,(R (R Z2299 u41 41) u61 61),Z3534⟩,⟨Z459,(R (R Z1310 u25 25) u58 58),(R (R Z2563 u49 49) u58 58),Z3823⟩,⟨(R u7 Z710 7),Z1538,Z2798,Z4013⟩,⟨Z880,(R u101 Z1891 101),Z3279,Z880⟩⟩,⟨⟨Z186,(R u7 Z1139 7),Z2358,Z3615⟩,⟨Z493,Z1411,(R u60 Z2661 60),Z3873⟩,⟨Z765,Z1582,(R u115 Z2839 115),(R (R Z4044 u27 27) u91 91)⟩,⟨Z915,(R u101 Z1939 101),Z3319,Z915⟩⟩,⟨⟨(R u71 Z321 71),Z1191,Z2382,Z3666⟩,⟨Z594,(R (R Z1472 u25 25) u61 61),Z2700,Z3951⟩,⟨Z794,Z1639,(R u122 (R u121 Z2977 121) 122),Z4105⟩,⟨Z1004,(R Z2058 u103 103),Z3373,Z1004⟩⟩,⟨⟨(R u71 Z370 71),Z1215,Z2470,Z3759⟩,⟨Z659,Z1510,Z2768,Z3981⟩,⟨(R (R Z833 u25 25) u49 49),(R Z1761 u97 97),(R Z3184 u58 58),(R (R Z833 u25 25) u49 49)⟩,⟨Z1058,(R (R u107 (R Z2217 u105 105) 107) u123 123),Z3439,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1073 u69 69),(R u107 Z2250 107),Z3472⟩,⟨(R u65 Z418 65),Z1222,Z2482,Z3776⟩,⟨Z691,Z1516,Z2781,Z3990⟩,⟨Z864,Z1834,(R u127 (R (R Z3258 u123 123) u125 125) 127),Z864⟩⟩,⟨⟨Z158,Z1118,Z2329,Z3566⟩,⟨Z473,(R u122 Z1330 122),(R u115 Z2630 115),Z3830⟩,⟨(R u7 Z723 7),Z1543,Z2803,Z4022⟩,⟨Z894,(R u37 Z1910 37),Z3284,Z894⟩⟩,⟨⟨(R Z269 u5 5),(R u71 Z1161 71),Z2367,Z3635⟩,⟨(R u107 Z526 107),Z1432,Z2666,Z3878⟩,⟨Z774,(R u127 Z1595 127),Z2872,Z4056⟩,⟨(R u115 Z950 115),Z2028,Z3327,(R u115 Z950 115)⟩⟩,⟨⟨(R u7 Z343 7),Z1197,(R u127 (R u107 Z2414 107) 127),Z3691⟩,⟨(R Z621 u5 5),(R (R Z1496 u89 89) u125 125),(R u101 Z2736 101),Z3960⟩,⟨Z799,Z1657,(R u122 (R u121 Z2982 121) 122),Z4134⟩,⟨Z1021,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3386,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1089,(R u107 Z2256 107),Z3501⟩,⟨Z444,Z1226,Z2486,Z3783⟩,⟨Z698,Z1528,Z2790,Z3997⟩,⟨Z871,(R Z1843 u44 44),(R u127 (R Z3262 u123 123) 127),Z871⟩⟩,⟨⟨(R Z162 u3 3),Z1124,Z2339,Z3589⟩,⟨Z480,Z1394,(R (R u115 (R Z2644 u113 113) 115) u123 123),Z3860⟩,⟨(R u71 Z745 71),Z1551,Z2810,Z4030⟩,⟨Z902,(R u101 Z1932 101),(R u127 Z3298 127),Z902⟩⟩,⟨⟨Z288,(R u71 Z1169 71),Z2371,Z3651⟩,⟨(R Z569 u44 44),(R (R Z1443 u91 91) u124 124),(R u115 Z2677 115),Z3940⟩,⟨Z778,Z1612,Z2885,Z4063⟩,⟨Z982,(R Z2035 u39 39),Z3335,Z982⟩⟩,⟨⟨(R u71 Z363 71),Z1202,Z2435,Z3712⟩,⟨Z631,Z1501,Z2755,Z3964⟩,⟨Z803,Z1727,(R u60 (R (R Z3078 u44 44) u58 58) 60),Z4149⟩,⟨Z1032,(R (R Z2143 u44 44) u58 58),Z3403,Z1032⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1101,Z2267,Z3512⟩,⟨Z454,Z1302,Z2557,Z3806⟩,⟨Z703,Z1534,Z2794,Z4002⟩,⟨Z877,Z1868,(R u60 Z3276 60),Z877⟩⟩,⟨⟨Z183,Z1129,Z2346,Z3611⟩,⟨Z485,Z1408,(R u60 Z2658 60),Z3864⟩,⟨Z754,(R (R Z1578 u27 27) u63 63),(R u127 Z2834 127),(R (R Z4038 u27 27) u91 91)⟩,⟨Z907,(R u101 Z1936 101),Z3310,Z907⟩⟩,⟨⟨(R u7 Z304 7),Z1183,Z2376,Z3661⟩,⟨Z583,(R Z1468 u25 25),Z2685,Z3944⟩,⟨Z788,Z1631,Z2909,Z4073⟩,⟨Z992,Z2055,Z3352,Z992⟩⟩,⟨⟨(R u71 Z367 71),Z1210,Z2462,Z3739⟩,⟨(R Z651 u69 69),Z1506,Z2764,Z3974⟩,⟨(R u1 Z814 1),Z1750,(R (R Z3180 u58 58) u61 61),Z4163⟩,⟨Z1053,(R u107 Z2203 107),Z3433,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1109,(R u101 Z2304 101),Z3546⟩,⟨Z460,(R (R Z1311 u25 25) u58 58),(R Z2564 u49 49),Z3825⟩,⟨(R u7 Z713 7),Z1539,Z2799,Z4015⟩,⟨Z882,(R u101 Z1892 101),Z3280,Z882⟩⟩,⟨⟨Z187,(R u7 Z1143 7),Z2359,Z3616⟩,⟨Z494,(R u60 Z1412 60),(R u60 Z2662 60),Z3874⟩,⟨Z768,(R u127 Z1583 127),(R u127 Z2841 127),(R (R Z4046 u27 27) u91 91)⟩,⟨Z917,(R u101 Z1940 101),Z3321,Z917⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1193,Z2386,Z3668⟩,⟨Z595,(R (R Z1473 u25 25) u61 61),(R u37 Z2703 37),Z3953⟩,⟨Z795,Z1653,(R u122 (R u121 Z2978 121) 122),Z4108⟩,⟨Z1011,(R Z2059 u103 103),Z3380,Z1011⟩⟩,⟨⟨Z386,Z1217,Z2472,Z3760⟩,⟨Z682,Z1511,Z2770,(R (R Z3982 u27 27) u91 91)⟩,⟨(R u65 Z840 65),Z1765,(R u122 Z3203 122),(R u65 Z840 65)⟩,⟨Z1064,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z3443,Z1064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1075 u69 69),(R u107 Z2251 107),Z3475⟩,⟨(R (R Z436 u89 89) u105 105),Z1223,Z2483,Z3778⟩,⟨Z693,Z1518,Z2783,Z3992⟩,⟨Z865,Z1837,(R u127 (R (R Z3259 u123 123) u125 125) 127),Z865⟩⟩,⟨⟨Z159,Z1119,Z2330,Z3568⟩,⟨Z477,Z1331,(R u115 Z2639 115),Z3854⟩,⟨(R u7 Z725 7),Z1544,Z2804,Z4025⟩,⟨Z895,(R u37 Z1912 37),(R u127 Z3292 127),Z895⟩⟩,⟨⟨Z284,(R u71 Z1163 71),Z2368,Z3641⟩,⟨(R (R Z540 u67 67) u91 91),Z1434,(R u60 Z2667 60),Z3879⟩,⟨Z775,(R Z1600 u91 91),Z2880,Z4058⟩,⟨(R (R Z964 u67 67) u91 91),Z2031,Z3328,(R (R Z964 u67 67) u91 91)⟩⟩,⟨⟨(R u7 Z344 7),Z1199,(R u127 Z2418 127),Z3696⟩,⟨Z626,(R Z1497 u125 125),(R u101 Z2742 101),Z3961⟩,⟨Z800,Z1658,(R (R u122 Z2998 122) u124 124),Z4136⟩,⟨Z1022,(R (R Z2139 u41 41) u44 44),Z3388,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1097,(R u107 Z2258 107),Z3505⟩,⟨Z450,Z1227,Z2487,Z3795⟩,⟨Z699,Z1529,Z2791,Z3999⟩,⟨Z873,(R Z1844 u44 44),(R u127 (R (R Z3263 u123 123) u125 125) 127),Z873⟩⟩,⟨⟨(R Z164 u3 3),Z1126,Z2341,Z3593⟩,⟨Z481,Z1405,(R (R u115 Z2645 115) u123 123),Z3861⟩,⟨(R u71 Z746 71),Z1553,(R (R (R Z2831 u39 39) u51 51) u63 63),Z4032⟩,⟨Z903,(R u101 Z1933 101),(R u127 Z3299 127),Z903⟩⟩,⟨⟨Z290,(R u71 Z1171 71),Z2373,Z3653⟩,⟨(R Z570 u44 44),(R (R Z1444 u91 91) u124 124),(R u115 Z2679 115),Z3941⟩,⟨Z780,Z1614,Z2895,Z4067⟩,⟨Z983,Z2048,Z3337,Z983⟩⟩,⟨⟨(R u71 Z364 71),Z1205,(R Z2456 u44 44),Z3713⟩,⟨Z632,Z1502,Z2758,Z3965⟩,⟨Z804,Z1728,Z3158,Z4151⟩,⟨Z1041,(R u122 Z2162 122),Z3424,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1102,Z2276,Z3515⟩,⟨Z455,Z1305,Z2560,Z3820⟩,⟨Z704,Z1536,Z2795,Z4008⟩,⟨Z878,Z1869,(R u60 Z3277 60),Z878⟩⟩,⟨⟨Z184,(R u7 Z1132 7),Z2348,Z3612⟩,⟨Z490,(R u60 Z1409 60),Z2659,Z3866⟩,⟨Z758,(R (R Z1579 u27 27) u63 63),Z2836,(R (R Z4041 u27 27) u91 91)⟩,⟨Z909,(R u101 Z1937 101),(R Z3316 u124 124),Z909⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1187,Z2378,Z3663⟩,⟨Z588,(R (R Z1469 u25 25) u61 61),Z2686,Z3945⟩,⟨Z790,Z1632,Z2910,Z4075⟩,⟨Z995,Z2056,Z3359,Z995⟩⟩,⟨⟨(R u71 Z368 71),Z1212,Z2463,Z3752⟩,⟨Z652,Z1507,Z2766,Z3976⟩,⟨(R u1 Z817 1),Z1754,(R (R Z3181 u58 58) u61 61),(R u1 Z817 1)⟩,⟨Z1054,(R u107 Z2205 107),Z3434,Z1054⟩⟩⟩,⟨⟨⟨Z87,Z1112,(R u101 Z2311 101),Z3550⟩,⟨Z467,(R (R Z1312 u25 25) u58 58),(R (R Z2565 u49 49) u58 58),Z3827⟩,⟨(R u7 Z716 7),Z1540,Z2800,(R (R Z4017 u27 27) u91 91)⟩,⟨Z884,(R u101 Z1901 101),(R u60 Z3281 60),Z884⟩⟩,⟨⟨(R Z189 u67 67),(R u7 Z1146 7),Z2362,Z3619⟩,⟨(R (R (R Z519 u3 3) u27 27) u43 43),(R u60 Z1413 60),Z2663,Z3875⟩,⟨Z769,(R u127 Z1588 127),(R u127 (R u115 Z2843 115) 127),(R (R Z4048 u27 27) u91 91)⟩,⟨(R (R (R Z942 u3 3) u27 27) u51 51),(R u101 Z1941 101),Z3322,(R (R (R Z942 u3 3) u27 27) u51 51)⟩⟩,⟨⟨Z334,Z1194,(R (R (R Z2408 u39 39) u43 43) u63 63),Z3670⟩,⟨Z597,Z1487,(R u37 Z2710 37),Z3954⟩,⟨Z796,Z1654,(R u122 (R u121 Z2979 121) 122),Z4110⟩,⟨Z1017,(R Z2060 u103 103),Z3382,Z1017⟩⟩,⟨⟨(R u1 Z398 1),Z1219,Z2473,Z3762⟩,⟨Z685,Z1512,Z2771,Z3983⟩,⟨(R u65 Z843 65),(R (R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43) u51 51),(R Z3208 u125 125),(R u65 Z843 65)⟩,⟨Z1067,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z3446,Z1067⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
