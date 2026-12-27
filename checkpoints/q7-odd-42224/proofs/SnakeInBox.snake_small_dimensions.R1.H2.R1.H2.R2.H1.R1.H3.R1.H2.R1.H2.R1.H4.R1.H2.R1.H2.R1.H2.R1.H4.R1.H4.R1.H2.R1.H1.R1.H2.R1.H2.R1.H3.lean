import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 35737416572945) (lf 132506789388489) (lf 15302098972)) (node (lf 14027202705) (lf 139100906021021) (lf 140753059381432) (lf 1597526)) (node (lf 103914654638229) (lf 1695949) (lf 3424553) (lf 16107159664)) (node (lf 3154452519) (lf 15101272217) (lf 3539313) (lf 3154452519))) (node (node (lf 13221666949) (lf 8855301943827497320592) (lf 16040943787) (lf 11275124776)) (node (lf 117108525703317) (lf 8523341855) (lf 1720444884026638398) (lf 123158724870216)) (node (lf 1318945) (lf 15906611405) (lf 3473719) (lf 1318945)) (node (lf 8560118009301034123428) (lf 123709890928845) (lf 12482723847) (lf 8560118009301034123428))) (node (node (lf 40134926082057) (lf 4362543129) (lf 139104396091565) (lf 16912842796)) (node (lf 1253401) (lf 9445602263833815416992) (lf 1157563658807279808) (lf 16107044943)) (node (lf 88521223381137) (lf 132506252353737) (lf 3375433) (lf 88521223381137)) (node (lf 1053937981860438178) (lf 53332689952801) (lf 2064391) (lf 1053937981860438178))) (node (node (lf 1302673) (lf 1548349) (lf 111225898279995991999184976) (lf 109964048269376)) (node (lf 32437539397651) (lf 98531217821735768159698950) (lf 3293455) (lf 16107044950)) (node (lf 3020234789) (lf 1540282755513507910) (lf 3440993) (lf 3020234789)) (node (lf 11879702695) (lf 129757943210148) (lf 15302066200) (lf 11879702695)))) (node (node (node (lf 1597573) (lf 106114751783081) (lf 128108474212521) (lf 10470015004)) (node (lf 10403094675) (lf 864795044787617948) (lf 140754468831452) (lf 835651)) (node (lf 2214846491) (lf 1925327) (lf 3244331) (lf 2214846491)) (node (lf 88859811084653856798556166) (lf 14967087323) (lf 3416479) (lf 88859811084653856798556166))) (node (node (lf 319495) (lf 170428463513638) (lf 62129722466349) (lf 102266124582956)) (node (lf 954848893111279762) (lf 105565935485086) (lf 70927023611969) (lf 16913072200)) (node (lf 35736342732825) (lf 909391) (lf 3391803) (lf 35736342732825)) (node (lf 8560118009301034107016) (lf 139103322218653) (lf 13422878792) (lf 8560118009301034107016))) (node (node (lf 110511187435657) (lf 12953526441) (lf 130307497500845) (lf 109963645616186)) (node (lf 84628054252200188107194376) (lf 1613893) (lf 3285391) (lf 1032271)) (node (lf 123705863905425) (lf 8855378520966094717072) (lf 3490121) (lf 123705863905425)) (node (lf 90671650296583557193433100) (lf 106390194929469984315408416) (lf 85772107743256) (lf 90671650296583557193433100))) (node (node (lf 1433759) (lf 4094124077) (lf 132507192107217) (lf 12885606464)) (node (lf 120409073885339) (lf 99135754491495030974873608) (lf 3424537) (lf 15033221216)) (node (lf 125905424130211) (lf 1777753) (lf 3359079) (lf 125905424130211)) (node (lf 12819226795) (lf 61029942616103) (lf 10201579544) (lf 12819226795)))) (node (node (node (lf 1597587) (lf 132503030833321) (lf 15638012073) (lf 13087604776)) (node (lf 1677893651) (lf 69823350956091) (lf 139104060407996) (lf 2064451)) (node (lf 10805829783) (lf 1053962173398220994) (lf 3391797) (lf 10805829783)) (node (lf 89462576903014139050622984) (lf 53332555816989) (lf 3441023) (lf 89462576903014139050622984))) (node (node (lf 1368199) (lf 1515577) (lf 132507057873069) (lf 109962706092076)) (node (lf 1677910035) (lf 96718788228421268288241712) (lf 17249050817) (lf 704591)) (node (lf 53330676293661) (lf 1958095) (lf 3375425) (lf 53330676293661)) (node (lf 10994736881380318601250) (lf 139103053652125) (lf 704519) (lf 10994736881380318601250))) (node (node (lf 7379382255801213173892) (lf 1414164371881812010) (lf 1957999) (lf 12482953274)) (node (lf 6789122479188201341064) (lf 117111478853765) (lf 3482023) (lf 1867988)) (node (lf 1335331) (lf 119311307415701) (lf 3293515) (lf 1335331)) (node (lf 130303739076749) (lf 9445746397716005191840) (lf 105563317338136) (lf 130303739076749))) (node (node (lf 2214731785) (lf 4362575901) (lf 9445818463007429755056) (lf 131954281152576)) (node (lf 981886983952629915) (lf 119310502109321) (lf 3244315) (lf 1867878)) (node (lf 125905692565637) (lf 53332287234073) (lf 3309933) (lf 125905692565637)) (node (lf 16040583343) (lf 1612345848116068390) (lf 105563585773596) (lf 16040583343)))) (node (node (node (lf 10000343173) (lf 132504104607913) (lf 7315742763) (lf 14228455464)) (node (lf 86321931657363) (lf 69823350956063) (lf 1720445434923434078) (lf 13422420040)) (node (lf 12819095707) (lf 15906513101) (lf 3522869) (lf 12819095707)) (node (lf 89464347826477860678565896) (lf 139103322218715) (lf 10470088732) (lf 89464347826477860678565896))) (node (node (lf 40134925950981) (lf 4362543145) (lf 139104396091621) (lf 123156845821996)) (node (lf 5838725143) (lf 96718788228420168508112928) (lf 17248952545) (lf 1867855)) (node (lf 87046200935750735069642768) (lf 62128917192777) (lf 3506497) (lf 87046200935750735069642768)) (node (lf 129205167038635) (lf 69825498701911) (lf 1867911) (lf 129205167038635))) (node (node (lf 112711552966797) (lf 104466222637210) (lf 69826438324271) (lf 131953878499386)) (node (lf 7969822190145161576584) (lf 8412634141899923931268) (lf 3162383) (lf 1736830)) (node (lf 11476983971) (lf 120960776315028) (lf 3277149) (lf 11476983971)) (node (lf 8707709974640019669132) (lf 130307766132901) (lf 13892780056) (lf 8707709974640019669132))) (node (node (lf 11879456905) (lf 106115557187741) (lf 1908953) (lf 1695939)) (node (lf 85837127663781805736280076) (lf 8560262138234951729288) (lf 3178785) (lf 16107044966)) (node (lf 1026915284114751620) (lf 14564368585) (lf 3408241) (lf 1026915284114751620)) (node (lf 35737416605737) (lf 62129454243881) (lf 13892812828) (lf 35737416605737))))) (node (node (node (node (lf 1106053) (lf 62126769446953) (lf 132506789388457) (lf 10469818396)) (node (lf 1543675923) (lf 139101174472877) (lf 141304224653533) (lf 15033172035)) (node (lf 8117288054694580748428) (lf 1794253) (lf 3457321) (lf 2064510)) (node (lf 6912548903) (lf 14564270233) (lf 3449251) (lf 6912548903))) (node (node (lf 13221798021) (lf 4093943829) (lf 130857723322538) (lf 131952670539816)) (node (lf 117108257235077) (lf 96114251527134608856825886) (lf 2105473) (lf 15302459464)) (node (lf 35736342749213) (lf 663631) (lf 3506487) (lf 35736342749213)) (node (lf 8560081976655523119240) (lf 139103322218709) (lf 12483354682) (lf 8560081976655523119240))) (node (node (lf 92918464454789) (lf 3825541145) (lf 132507057627309) (lf 11543756844)) (node (lf 84628054252200188107210772) (lf 581699) (lf 3195139) (lf 16107823216)) (node (lf 106113677893777) (lf 132505178546321) (lf 3408201) (lf 106113677893777)) (node (lf 1053944579064430763) (lf 106390194929471084095537232) (lf 2064519) (lf 1053944579064430763))) (node (node (lf 1433745) (lf 4362575931) (lf 111225898279995991999184944) (lf 12885549120)) (node (lf 10404368998033204142098) (lf 113263053914246) (lf 3490065) (lf 2064470)) (node (lf 2751766533) (lf 1540282755513507862) (lf 3490145) (lf 2751766533)) (node (lf 12819243183) (lf 127558718357668) (lf 10201382936) (lf 12819243183)))) (node (node (node (lf 1204359) (lf 132503030849705) (lf 16175145161) (lf 94569274638376)) (node (lf 10403111059) (lf 1564735) (lf 140754468831420) (lf 1597542)) (node (lf 4228128799) (lf 1794243) (lf 3309867) (lf 4228128799)) (node (lf 95668720124038) (lf 14832853147) (lf 3359103) (lf 95668720124038))) (node (node (lf 581639) (lf 170428463513622) (lf 1639370194860736556) (lf 105564659515436)) (node (lf 954846693886673028) (lf 105015844126878) (lf 70926084087873) (lf 13422805064)) (node (lf 53328528777241) (lf 1712335) (lf 3522875) (lf 53328528777241)) (node (lf 32438747504683) (lf 139103053717709) (lf 1695879) (lf 32438747504683))) (node (node (lf 110512261177481) (lf 12953526425) (lf 139104127393965) (lf 12482895930)) (node (lf 101715631349909) (lf 117111747322053) (lf 3326211) (lf 1695870)) (node (lf 123708011454617) (lf 8855446076609906966672) (lf 3539273) (lf 123708011454617)) (node (lf 90673421238059478307602444) (lf 141302345474257) (lf 92369177608216) (lf 90673421238059478307602444))) (node (node (lf 1695903) (lf 4094124061) (lf 9445818464107210014928) (lf 123158187999296)) (node (lf 102815008776339) (lf 99135754527523827993837576) (lf 3473689) (lf 131956428636256)) (node (lf 125905692565667) (lf 53332287348809) (lf 3457383) (lf 125905692565667)) (node (lf 16040452267) (lf 61029808136231) (lf 92369446043676) (lf 16040452267)))) (node (node (node (lf 1597603) (lf 106114751766673) (lf 1080992018976014504) (lf 109962437656616)) (node (lf 1946361877) (lf 4362592303) (lf 70927023726687) (lf 2064579)) (node (lf 12819112095) (lf 6241787981) (lf 3424565) (lf 12819112095)) (node (lf 89464347826477860678582308) (lf 53332555702301) (lf 3506559) (lf 89464347826477860678582308))) (node (node (lf 1630343) (lf 532537) (lf 139104127639781) (lf 13892943916)) (node (lf 2080579607) (lf 96718788228421268288241696) (lf 141304224686305) (lf 1695830)) (node (lf 53328528744465) (lf 1712209) (lf 3408193) (lf 53328528744465)) (node (lf 102816082665643) (lf 1826911) (lf 1106006) (lf 102816082665643))) (node (node (lf 7379454313395251101828) (lf 1414164371881811994) (lf 69826572574823) (lf 123157785346106)) (node (lf 7969714099905612644488) (lf 125908377247941) (lf 3514795) (lf 1736806)) (node (lf 2886000675) (lf 121510330671253) (lf 3359063) (lf 2886000675)) (node (lf 6936768500368374268044) (lf 9445746397715736690848) (lf 13087473688) (lf 6936768500368374268044))) (node (node (lf 82209907429036952849055752) (lf 35738221912093) (lf 2105577) (lf 16913006656)) (node (lf 1286173) (lf 119311039013001) (lf 3277083) (lf 16107995248)) (node (lf 774711505958748292) (lf 123709622493385) (lf 3285391) (lf 774711505958748292)) (node (lf 1450033) (lf 13208364209916567142438) (lf 13087506460) (lf 1450033)))) (node (node (node (lf 11074084997) (lf 132503030800529) (lf 7449960491) (lf 11274993704)) (node (lf 117108257235091) (lf 8523341883) (lf 1720445434923434046) (lf 13893173320)) (node (lf 12819095703) (lf 14832738501) (lf 3359031) (lf 12819095703)) (node (lf 101716705222821) (lf 139103053766869) (lf 11275395112) (lf 101716705222821))) (node (node (lf 22541666230281) (lf 4362543129) (lf 132507057823949) (lf 15302230060)) (node (lf 87421443301523) (lf 9445602264933595545776) (lf 17248952513) (lf 1867983)) (node (lf 88521357631641) (lf 53331750363153) (lf 3522881) (lf 88521357631641)) (node (lf 102816082649251) (lf 69825498701855) (lf 1106022) (lf 102816082649251))) (node (node (lf 918828891648401540) (lf 855787295844155546) (lf 110620845065368920025317422) (lf 16912957498)) (node (lf 7969822190145161560200) (lf 8412670170696942895236) (lf 3211535) (lf 15033172054)) (node (lf 93469629776035) (lf 118761551593620) (lf 3318163) (lf 93469629776035)) (node (lf 4228259887) (lf 128108474179749) (lf 14228324376) (lf 4228259887))) (node (node (lf 14026940553) (lf 139101174472891) (lf 1908921) (lf 1736771)) (node (lf 86322065875085) (lf 8560262142083443769480) (lf 3260711) (lf 2064486)) (node (lf 1026915284316102788) (lf 119311307448473) (lf 3441009) (lf 1026915284316102788)) (node (lf 62125695672361) (lf 57731273269289) (lf 14228357148) (lf 62125695672361))))) (node (node (node (node (lf 1204357) (lf 62125695639569) (lf 15638241481) (lf 131951865233436)) (node (lf 1812127763) (lf 139101174472861) (lf 141304224522429) (lf 15033983072)) (node (lf 8117414157133615939732) (lf 1925325) (lf 3506473) (lf 8117414157133615939732)) (node (lf 6912532515) (lf 1008925627771322520) (lf 3187075) (lf 6912532515))) (node (node (lf 73735) (lf 1387141674337337364) (lf 1941613) (lf 16912810024)) (node (lf 117108525670533) (lf 106115691405487) (lf 70927023743073) (lf 13422608456)) (node (lf 53330676293663) (lf 647239) (lf 3522871) (lf 53330676293663)) (node (lf 8560118005452542083208) (lf 123709890928797) (lf 12886007872) (lf 8560118005452542083208))) (node (node (lf 92919001325701) (lf 35737953443865) (lf 139104127590605) (lf 105565599039546)) (node (lf 84628054252196339615170568) (lf 1614019) (lf 3227907) (lf 2064463)) (node (lf 123708011454621) (lf 132506252353681) (lf 3424585) (lf 123708011454621)) (node (lf 1417261) (lf 106390194929471084095537184) (lf 1032199) (lf 1417261))) (node (node (lf 1302663) (lf 35738222026797) (lf 111225898279995991730552880) (lf 13893107776)) (node (lf 102815008792731) (lf 1646665) (lf 3375385) (lf 1032278)) (node (lf 3020201989) (lf 1540279456911376406) (lf 3514795) (lf 3020201989)) (node (lf 16040468655) (lf 129757741613220) (lf 131951596797976) (lf 16040468655)))) (node (node (node (lf 1335431) (lf 132504104607919) (lf 16175145129) (lf 102265856147496)) (node (lf 84672462880915) (lf 4362592315) (lf 140754468700348) (lf 16107044931)) (node (lf 4228112407) (lf 1925315) (lf 3457325) (lf 4228112407)) (node (lf 1384489) (lf 122060556427418) (lf 3383707) (lf 1384489))) (node (node (lf 1122439) (lf 170428060712982) (lf 132507057873125) (lf 11543273516)) (node (lf 954848893111279748) (lf 1581121) (lf 17249050865) (lf 1736783)) (node (lf 35736342732817) (lf 1695943) (lf 3277119) (lf 35736342732817)) (node (lf 32438613270563) (lf 121510330736797) (lf 1736711) (lf 32438613270563))) (node (node (lf 110512261243017) (lf 12416524441) (lf 8855504637150434525356) (lf 13893058618)) (node (lf 101715094446217) (lf 125907840344261) (lf 3416479) (lf 1736790)) (node (lf 7084274890716363292816) (lf 121510599237829) (lf 3195211) (lf 7084274890716363292816)) (node (lf 130303739125925) (lf 123709622460577) (lf 94568200896536) (lf 130303739125925))) (node (node (lf 1695919) (lf 33539064438813) (lf 9445818464107210014896) (lf 15302393920)) (node (lf 120409073868947) (lf 99135754527527676485877768) (lf 3490073) (lf 16913268832)) (node (lf 125905692598437) (lf 53332287348761) (lf 3506535) (lf 125905692598437)) (node (lf 12819226791) (lf 1612349146718330950) (lf 94568469331996) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 132504104607917) (lf 1925227) (lf 11274936360)) (node (lf 1677893637) (lf 8523358271) (lf 70927023595583) (lf 1032259)) (node (lf 14966595743) (lf 14027432133) (lf 3473717) (lf 14966595743)) (node (lf 89464347826474012186542088) (lf 1567303803656044572) (lf 3539327) (lf 89464347826474012186542088))) (node (node (lf 1122313) (lf 466985) (lf 130307900350637) (lf 14228488236)) (node (lf 5838675991) (lf 96718788228421268288176160) (lf 141304224686273) (lf 15033172047)) (node (lf 53330676293657) (lf 53331750395977) (lf 3440961) (lf 53330676293657)) (node (lf 102815948431523) (lf 53332690034775) (lf 15033171975) (lf 102815948431523))) (node (node (lf 24740957921293) (lf 855787295844155546) (lf 62129856897071) (lf 15302344762)) (node (lf 7969822190145161576596) (lf 125908377182341) (lf 3547567) (lf 16107864176)) (node (lf 11208532131) (lf 120960776315076) (lf 3490135) (lf 11208532131)) (node (lf 8707709976289488486564) (lf 9445746396616225063072) (lf 109961363914776) (lf 8707709976289488486564))) (node (node (lf 9731940489) (lf 4094009373) (lf 2105561) (lf 12885934144)) (node (lf 18143888236565) (lf 8560262142083443769540) (lf 3473693) (lf 2064612)) (node (lf 1026915284316102818) (lf 15101272277) (lf 3342703) (lf 1026915284316102818)) (node (lf 62125695688749) (lf 1908841) (lf 109961632350236) (lf 62125695688749)))) (node (node (node (lf 13221568645) (lf 132504104607889) (lf 16040960235) (lf 123156577386536)) (node (lf 117108525670547) (lf 69823216705567) (lf 1720445434923302974) (lf 14228717640)) (node (lf 14966579351) (lf 15906480325) (lf 3408183) (lf 14966579351)) (node (lf 101716168319113) (lf 121510733455517) (lf 11543085063) (lf 101716168319113))) (node (node (lf 40133852274697) (lf 3825541145) (lf 132507057823917) (lf 11543560236)) (node (lf 86871620378758) (lf 9445602264933595545760) (lf 17248821441) (lf 835663)) (node (lf 106113677910173) (lf 132505178579145) (lf 3547567) (lf 106113677910173)) (node (lf 129205167055019) (lf 122610177917086) (lf 16107044871) (lf 129205167055019))) (node (node (lf 9961593105864873607174) (lf 103366643761306) (lf 131407344681134) (lf 12483280954)) (node (lf 1269787) (lf 8412670172895966150788) (lf 3244303) (lf 1867862)) (node (lf 1351717) (lf 120960574849172) (lf 3375457) (lf 1351717)) (node (lf 7449468967) (lf 130307497435301) (lf 10201251864) (lf 7449468967))) (node (node (lf 11879587985) (lf 103916399599773) (lf 1777849) (lf 1736899)) (node (lf 121506572230805) (lf 876635) (lf 3326247) (lf 1032294)) (node (lf 1368103) (lf 14564368537) (lf 3457393) (lf 1368103)) (node (lf 62126769446957) (lf 62129453998121) (lf 10469687324) (lf 62126769446957))))) (node (node (node (node (lf 1335429) (lf 106114751783085) (lf 15638241449) (lf 16912711708)) (node (lf 10134659219) (lf 139100905906333) (lf 139104127525053) (lf 1867971)) (node (lf 8117414157133615939724) (lf 1794255) (lf 3522857) (lf 8117414157133615939724)) (node (lf 6912598055) (lf 6376087579) (lf 3219847) (lf 6912598055))) (node (node (lf 188423) (lf 4228177943) (lf 62129722712109) (lf 11275321384)) (node (lf 702645114753925252) (lf 106115691405471) (lf 70927023743041) (lf 131954818023496)) (node (lf 18143888220177) (lf 778319) (lf 3359035) (lf 18143888220177)) (node (lf 8560118009301034123400) (lf 139103322218701) (lf 1597575) (lf 8560118009301034123400))) (node (node (lf 92919001391241) (lf 106115288604825) (lf 139104127590573) (lf 13087752250)) (node (lf 84628054252200188107210760) (lf 1630403) (lf 3252619) (lf 2064591)) (node (lf 106113677861009) (lf 8265082710607389065360) (lf 3457353) (lf 106113677861009)) (node (lf 59926672416805) (lf 106390194929471083827036192) (lf 1106046) (lf 59926672416805))) (node (node (lf 1433735) (lf 35738222026781) (lf 111225898279994892218925104) (lf 14228652096)) (node (lf 102814874558611) (lf 99135754527527676485877828) (lf 3408153) (lf 15302656096)) (node (lf 95119098552483) (lf 12617996333166656798742) (lf 3539297) (lf 95119098552483)) (node (lf 11745452199) (lf 1062977070777794724) (lf 16912678936) (lf 11745452199)))) (node (node (node (lf 1335443) (lf 106114751766697) (lf 132506789159081) (lf 105564391079976)) (node (lf 1220629) (lf 35738356244527) (lf 1153060608667254972) (lf 16107724912)) (node (lf 10805829787) (lf 1925339) (lf 3375413) (lf 10805829787)) (node (lf 26940786663461) (lf 1810525) (lf 3408255) (lf 26940786663461))) (node (node (lf 1237127) (lf 1396149973103722518) (lf 139104396091627) (lf 13087637548)) (node (lf 1237015) (lf 96716463925156082222497824) (lf 17249050849) (lf 1736911)) (node (lf 53328528777233) (lf 1827023) (lf 3350935) (lf 53328528777233)) (node (lf 10994736874783114616866) (lf 139103053717661) (lf 1736839) (lf 10994736874783114616866))) (node (node (lf 6198790635083801870468) (lf 105565532782744) (lf 9298240007368015970476) (lf 14228602938)) (node (lf 119307817394313) (lf 125908377215173) (lf 3449251) (lf 15034122336)) (node (lf 8264866511433774596240) (lf 121510599237781) (lf 3260747) (lf 8264866511433774596240)) (node (lf 103915728511141) (lf 9445746397716005191888) (lf 102264782405656) (lf 103915728511141))) (node (node (lf 927837191354318982) (lf 4362575917) (lf 9445818464106941382832) (lf 12885737536)) (node (lf 981871590655615122) (lf 99135754527527676485861384) (lf 3522841) (lf 15033417824)) (node (lf 125905424130181) (lf 48934106505241) (lf 3539303) (lf 125905424130181)) (node (lf 16040452263) (lf 1612349146718330918) (lf 102265050841116) (lf 16040452263)))) (node (node (node (lf 4630814725) (lf 106114751733905) (lf 7449976939) (lf 13892911144)) (node (lf 1946329093) (lf 69823350956079) (lf 69826438225983) (lf 1597566)) (node (lf 10671579287) (lf 14832771277) (lf 3506485) (lf 10671579287)) (node (lf 89464347826477860678582280) (lf 123709890978005) (lf 10201653272) (lf 89464347826477860678582280))) (node (node (lf 40133852209157) (lf 466969) (lf 139104127639725) (lf 11543429164)) (node (lf 5838659603) (lf 96718788228421268019740704) (lf 141304224555201) (lf 15034081376)) (node (lf 53330676293649) (lf 62128917192781) (lf 3473729) (lf 53330676293649)) (node (lf 129204227498147) (lf 69825498701915) (lf 15033491552) (lf 129204227498147))) (node (node (lf 95118293082253) (lf 104466222637226) (lf 69826438324327) (lf 12483084346)) (node (lf 7969822186296669536392) (lf 7822338331541218279556) (lf 3383707) (lf 2064596)) (node (lf 11476967587) (lf 990910679573102740) (lf 3539287) (lf 11476967587)) (node (lf 8707709976289488486540) (lf 130307766132933) (lf 10201194520) (lf 8707709976289488486540))) (node (node (lf 10805715081) (lf 106115557187757) (lf 2105529) (lf 13423370312)) (node (lf 85837127663781805736280084) (lf 7969930299079227113608) (lf 3490077) (lf 1867902)) (node (lf 1026913085091496068) (lf 123709622493337) (lf 3375473) (lf 1026913085091496068)) (node (lf 35737416622121) (lf 62129454243913) (lf 10469629980) (lf 35737416622121)))) (node (node (node (lf 11074183301) (lf 7084346957107568115856) (lf 15906726059) (lf 15302197288)) (node (lf 86321931657349) (lf 8523341871) (lf 14093889002892771967038) (lf 13422477384)) (node (lf 14966841503) (lf 13758931085) (lf 3424567) (lf 14966841503)) (node (lf 101716705222793) (lf 139103053766813) (lf 11543830572) (lf 101716705222793))) (node (node (lf 40134926016521) (lf 4362543145) (lf 139104396091597) (lf 131952938975276)) (node (lf 86871553228934) (lf 9445602264933327044768) (lf 141303419248833) (lf 1695846)) (node (lf 106113677910169) (lf 132506252353741) (lf 3342663) (lf 106113677910169)) (node (lf 129205167022243) (lf 1843297) (lf 16107233392) (lf 129205167022243))) (node (node (lf 1187975) (lf 104466155389082) (lf 1974385) (lf 13087801408)) (node (lf 32437673631771) (lf 56630687899719) (lf 3260687) (lf 835670)) (node (lf 2751766563) (lf 990910679573102740) (lf 3408225) (lf 2751766563)) (node (lf 11879702699) (lf 129757943210180) (lf 123155503644696) (lf 11879702699))) (node (node (lf 14027071633) (lf 139100906021037) (lf 17248887001) (lf 704579)) (node (lf 121506572230797) (lf 12175328519692063703106) (lf 3375401) (lf 16913399920)) (node (lf 2751782947) (lf 15101272265) (lf 3482023) (lf 2751782947)) (node (lf 62125695672337) (lf 16175145189) (lf 123155772080156) (lf 62125695672337))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16bc33e457d8b6615fa2b5c5bb0af915962cc856a8ab716e42b245558b8e156a2a8c59b0aa914f62cf85508a5f16a429e43118b560c420f3c03103cd0b8e19682e285c316ac29742c3864a0b0c17043118b4e0c42009c0130621002600483108023004418840158d1e00522e9c6850029162634980148b0f174c00a45838cbe00522bfc681002915f634580148ad717cc00a45658d0e00522adc6970029155630880148aa318bc00a453d8cee0052297c67900290c2e1858014858b0b1400a40018a5e000227ec52f09f90bfe2ad82fe80bb156c02e41d58b0e0752283c53d0a0d15162c185448a53162429440738aca01ca2a4c5650aa9151e2b2854889c715fc2be44e18afe15aa26ec57f0a8d0bfe2a882fe80e7138c039405d89c20172265c4dd00b9000626580008aa712942a9450d8ed614323b6c7eb0fd91d961fe87b8804f009c3b24767894a1e52163c2c70ef11d8612587608e3f092c3b641898052062222dc32908b50b8601582e08b1b0cac3fa445d89721f4216bc2c505ad014e0168052809f00b40274051805a01421a4c32b06910d1e195834686970cac1a540bf805e02fa05ec02f0179079e0f3871e831700c40c542d9858a0b6216dc2c505b50ef619783bc85c70b1c1714421866211720f5c1eb0841161607e87a68a5702d41b144df89be0172261c0b50ca107562618000836f06dc0ea45278a7a14aa27cc58d0a4d01f603e876689e306d412b44c581c6000426284f089b3017426c858509f11fe60b683e68fef018c03082aa8ae70cbc19583d28a5b060c22983f285470a8c296805c89bf15cc26f47f5862e0d2a1c5c38b04b11fc6329865d077219423f6c7ed0fe10b7616282dc8fe70b241f347f188de11c4190841d06211fbe18d831705e91fb616282c705e91d7e10b875e8fd70cc4195846e832b00d40ca4421884207023f4c16f07c11f9e0b381b503a51f961fb82df05ce1f8e1b0817b0a811f8621f8488841f083c15d47df881a1f7625684808fb709c433a47178e2e0aca3ecc24f09011f5e12487528fab0ebc1ac47d38706104402682f8855f08ec14682af0e2e1f323e8c40b0f9f0dfc2404765816602c438845038eca140a3e6c0b50455095607282548f97101c1f147c987f60b7c1f847c78426081c03747b786e21eea277c3710f6d13a62c184e889ab135427744db89b601723e2c2250e12150a273c22509ce03223e1c28b057d1c2e1be835889af135c05a870a8f8314d428f87b089a3134428141df83be070a280c5830a011c4e0cc82b70e2614023dfc339026a0bbc15b87bd8e2615123ddc3390791099e133812905651ee609a8203048a01040cc80c90a0615fc27547b782560104064454f859a0f7a132c2650561132617f84c90a9d13b62b284ec8f6b1c4c27447b387fa0ce417647b1830608a23d7c027005208b238cc26f0e311eb60c183fb03291eae14a84a705611ea61cd835c86bf0e8c1ba835e8aa7114c1dc846506c215dc0bdc58d0aa505d60ba800702f51e9e04487a5871603ba296c4df0ae614b23d1c07d00dd1e860b782d507c51e7e217846a8f3b0484159479b841601ba1f4c3e909351e66051835a8f2f0874106806e8f2b114c1dc849e876b0a541da479383de07940d3478f84e21e3a3c8c29b04551e3e119878a8f1b0d041e944f788a61182269c4d309ed1e2e26682b88f1319b421c86708f0f06d412e4769854a1da23bdc3b90939106612c825d02261dea0e5c2810919072612684110a2106c60e481cb083206c23c2c3a909191e0e1d7828509191e0613782630c5105560d3815503511dfe16783af06a91df613786408ef707a4037477980660b8a3bbc28309191dd622383e0829b10e41f04115879e0f5408a814c8ee70c7418d84888ee30e043aa476f8ec60be417d82cd0695143628682fb05f20b2c1a5476d82960e0406c476b858a0b1c17c4769854e01ba3b3c1e3022601ba3b2c4d10a291d8e195832d05f51d861c187528ebf0824037475d8882122a286c2fb05f20c5416e44f58a1a15fc27a475b849612023acc44709150dee1bd809b01ad14ce16783e28a230e0c24044cd8a66133428882248cfb19f400a475786820bea3aac4af09011d4e25884808ea30b3c1ef474f8b5e1abc03746478c8e168c00a474d896e0f523a5c219034d13ee2b984fa8e471c8c15847498e6215723a3c29b09391d16061851b8a361634272454d80ba0bfc26d85870a991d0e29d82b88e830dd41d283588e7b0dd439e473f875e123239ec3a306b11c6614a871905611cee29c85638aca158a39cc47f07b60d6a39bc7310aed1c8e24d858b8e46162a292c4d50a491cd6223816d0e67101c1f047318b1a162a397c245056d1cb61dc83c48e5704a415c472984760a5405a849d04561c9e2c8851f8b06147a392c18307dd1c8e2c685308a33135428c44e78a221624273472180ae01ba38fc15903151c761ff843d07c105260a4838107a515a62c685688e3708e40fc8183055e1c6611487178a621c562c6851a8e27160c29a471180020174261858709b5131e00084c5898e131229dc4d50a75144e1d18488899f133c289470f868a086c237470d81d20972385c51b04551c262c48510861b0c3400a43b5830608e41144393830e11541f74337866e0e4c1e4439187220ed41e24707859e0d52382c1fd0561) (q (ReplayFast.packedGroup 6 0xfd4007812f0c1a01cc2d18655080a195c32487810b4e12241a983a3099e0f9432981710c5207ec1ed836b0ca1169e0558655080a1924003800f025e1834039808f090e0f5c223862906aa05841be83750b9e029c32985a7050a19123c0c48b0866133c246465d81560ffc32a40ab80e602ac2e787810c9e028432d86550cba1964256847f08720a240b583e08cbb02ac2e780730c9e1e0432280a10bde09c4097860d047e080c32b865d08a6129c391c2950e451e0605585cf0c9e092c1be87530cb51dfe26a84ee815702ac39cc7390cb1125e09a820300820ce41fe80c909d613a427185350ac2119415b8497078d1dae1b1876b01851ce6097860d0cba195c328823d0a5702d41fc818308a608b441183ee81570304003800f00e602ac295865b00e60d4432a862f88720f7a295c62f0e7204bc3068073011e195c3288183016a08b441b85230c9213b42a480c306c614ac09083b309721e3239cc12f047a1832317c5a10c920da40608007001e01cc32780a70cb61dfc32a45a186de1942097c12f080e1952097c12f0ca9133e326839b106104be097864f0cb60924322824d0b9e08c4039808f0f4218bc0ae816d02d218a43c08647044a027426785ef051214d4094865d052a16841598659094611fa317c12f0cb60924322823107c2053422386590c521e0432e85a183fa0a54253872308a6195a097c64f025e1944240836900e6023c1ba835106fa1e8432983e30b9e05a405a852b0c8e155c11b809d09aa17bc2a9c12b018504be03984a30cb6193c25884af095a191432986590aa60f8c32982c9059e192432b865106d604ba2a9c08f02ba007c0b681690c521e0432381fd0136173c12081350f1501ce039864e8a0b0b7c40d447f8872122a1edc3390cba194416f855287270e8c257848c80e701cc32a430d86e218ba151c24504061a1a039c65b061a0b24167864900e60e6c39e835906d2195c0978659095a1f42097c6510ca60ce43f887e480e70c3432d8839059e19242d0864b0e7a194c1ed83e107ea0ffc20386570cb2183423f83af0bde1ce432284b109160a0c11a81830c5205840fd819309fe141438a85690f6208b43928393021a114c151812f007e01ca39cc653095608fc101813104e21ea223fc47f06b10f6e32d873d061a20e41ed83af06b2184623a848887b70f6c0ae86530c9a0b4c308865b10720b3c32485ef0e720df41a685cf0fda122404984b1095a191414486590b4e05b4306473982ba194c32d8739094612c425686450cb204c413887b30c1a05b431481fd04661ea23d9c23f04061ea615c85310e6220ba39cc6530cb6120424586570462098432e87f10ca20dac16f83610aae146411280930b9e092c126864510661832186c65b06be1ea4329883907ca0f7c0ae83ff080e101432b86590c1a19241ae83af0bde0d6c39c836906fa122c2e7865104c2090c020809305be1f143d9417182d605c4186447f88fe122241cc64d086611143084837830620d616f881690670a5440d483187561842295c6510fe214aa0a6c403029920be32e87f1052a1272092c12505650ad615a8467105b138c29b479b84361e6a406c4a9101920ae14a822a90530e940508358904f060c3d8882587e6208e27085209043008416c481f87420cfc1ea481d837e056a40dc3fb030608e41f8856f0e6f14943d844618e6e1182175c3fb05be0bac16483de903312e41a0837f07a91f3e20287ce902f10c411648158a92148a395c2030e55204e14d877b0e4e1f32408c29b052f1ec4393869683ef07dc14b82b0901f07f4305480d826a0aca405c2910406098c15841d38d5e074a21fc43f101310e422286818d86004c0048011002910fe37986bb087e004c00486808fff11043ff48078c7e10e431d48058c0a10e430042a183f6080c315429f85420a7c26d480382620aca400c29104c91ffe22386f28ffb0c8c19383c6851f07dc14782b08ff70ca41938498853b0eec14e44fb851a0acc298871509f21cc43c8822904a2094c3fa849d093602c405981dd02a60e1c071818909f613ca3fac2910d2d0f0623283c1093d0a7614e849c8fdb10cc24841d38012074a133c29104cd19e633286788acb00242b247eb82c218ea3e8c43909111efe22384888f7305843c547a7852e0a642654795888e12423bcc2910ef51dbe09a81290bfd1dae0bd84e48ecb0a4415887198b161a5a19ac33b066a1a2a34bc4530935184600486108d2712c4246468f85061104247468b876e0eec2a6468780820ff40cc468584c2123229ec0090a791a06008855a8cfb12c433a46798026004400485828cef1f34334465f8f621b4a317c04104060ff43df453d8022004c29e426583f20992308c0130022191a2b2c013002215922f9c04106e21eca0e9c01303a5174e25884af0cd516de0d587108b5f031428d87908863148c2a48364861714042bd42558476172a08bc3e307c20c7416b407380aa0cec039408b822e022c05f42138e121472076c0ed04b1081e13b820704260952075c0bb01d6023212ac76904aa01ba076c0ed0615074e008857e82ef075c0e98431087a004c00481768b5719940dc80090cca06d40dc80110b0514363b7850c8b4f0dc43b2459f84661c62163c32d058d00562df80148b3316dc2e945898b8616222c3c5970b0d160e2d285828aff) (ReplayFast.packedGroup 6 0xa2c05c80b7016a17a43e2813105260a3403987c70c8605840fc871701d603dc047809706b203b41c7848700aa05cc1f086f680ab05440ea84c7037e136c284825f00aa03740d884f501f103de11a81830f16089425585150e0213440c983fb0dee04bc35540eb8dfa1b94304810d0c4e08d42a38703030608a4145822d016a17a43e2828d00e61f1c321871703f2058405d86ef026202bc12c825701ba03ac0df80ed011e1e2c11284a30a2e1234269838f01ed03b61ad835906360e6c43e40eb84ae1bf43728627046a151c3e385c70d9615540768173013603ac1ad8359063621f420f81bd07c2122c037887308ee01241bd47c78b8e09fc12b81b503721554076887d01360eac1ac47c5846a060c11680b50bd208a414585c70d9619d433e824b09021c5c321828305760af409f87c68e2f0fd411a818302c21bdc1ff84050e021aac0fd82df032613fc2b483f08e231c5c114454786f20df435580cb0bd10436130827104ea1c0c321867d091a122c21b839b075621f2066c40d09721202065c1830f8902ee05d800f0b8e0b8c37b80cd0d56032c053888481971824442815106ea1b9437e86c90b8a1a5404787db06aa0b2443f823108f6093412584770196189c33a83d504e20ccc086822502ba05841f0864305d3111c381410d87f6060c16f850f0a2e1c542a387b1045a0ba40868293016e00fc01c871090ff0dd443f848107ae144c381487f895e1c0a3edc3a30e0503361ba82cf0e0e101417a835b05f20f2c05380cd0f9d05260308047017e036205dc6f70c1221fc05d87db04c212f438183a3091902ee3138555110619d411a84bd0dfa189c0c186e50176023c04d85e9016a08b428e8709044a058432187bf0e0502ee25e86fd0c4e060c1ba86e506b60d6416783970d561f142f4824b0296036c06a8053017601ec1de81489107189c2aa83751106221c11c86fd030608b428e8709110a023c11281610e06190c25787bf87461efa443c6e5015e02d42f4809b01aa0d6c06b8077059e014a441c8830bd2026c442c73d0e05220e15680c1049d21fe1ba86090b8e0b8c37286fd080e1f9433a887f046209342f480b5012604a41b286ab059e2206299819d05f10d9616f836f01860d94272487f86ea101c3aa8702906b030420387a10dca1bf429986ab0f8a05f441a487d8d96004c008855490f71a8c40d86dc90f314d415b472b848a1caa152c25904ba0a940e0484185be0d960bd8364842f085c420487784f60af241ac83500a20692107c283041d21d615d82bd041204f2424c2350c3d206e1fb84530ad90bbe19d82ee8e1f210c206884d046212ec10c8481068a06860d0846d08de0c641a3846980c61c3a0d0c46908e2206c03181ef0341206e2108305068e1c3e03d885088d3107423484211092018c0d0c793103606821e6c46d08de0c6403f8346868b08641e681a1034e006c02880630e1e0d14210841d08e10f3610c8849079a0d1415f81ed0316001c0288154908f11c4423846e856b12ac09a8339056921ce1ad835906360b62438c23b0ce508860d08835044121be0d0801b034d21b61bf875490d71bb425686ea90d31b5c25686d490cf19a40fe863690cb199c0fe863490c719b40fe863a90c3218425d84b10dfd218633884ad0ce5217e37c885d897619ba42dc66709621b5a42cc5830976005242bc5d30dd921560168031034d214e1208666909b08dc42985e709622132429c411046212041bc85da90a3069c427c1550315213611985d0909712ec38048438466210a424c47108de07bc423c41d084121162ed86cf06da1b32421c2370ba1210602581a8907f12a43bd483d826a09144174095812a00dc064483b80a6036241cc0d50032036212ac83904aa183a41cc23f0486174241bc2350466183a16ec01d05b920d60d08079034920ce04985da906309c433945f984820aca2b2c5f90ac915b616f836b077215b23b2c4a70ec91e8e08787a2905f01041b880c883d307a40f6815a904f02241c6482386720f0a088c0db0222035a09ec143027a01ba40dc01b00a1051625e81450581205603180508fe3162c40647e5849212f42404181830205fc38847c5816a0dbc41a438986fe12e41a082f505f60074027807700f220641e983890ed91d2626a85948e8712743a483c48a971d0c2a547b585661ed40634023803a008c0d247c1880e05b40d040ad86720fdc05647b387fe0f8a3d4c2d7088a0c6c248478d86720f1a3a2c74504551e0640a83668e77148c2a483628e73140427480c904460662397c73b078d169e2d383de8d0f0e6c1ac465d87fe0f7c18a865188e211ac0f2842089df024c277464986da2034298864782f60d8a314c3ff08720f7c1f087730b4f008c16b45a3873612322d0c1350e5d15b61f6856d09ef15241b040ad894a13da054c0a9000a02b2281c143042e0b02267c22d0a3603121f3c5030d0d0f6e11c8203052a1f043d540ab85be209a039c0730b9e1ce405586490816196c3278655025f0b3c31740ab80e604bc2e74073815601cc32780a30136191a097c64f025e183402080ab00e6023c121865b0caa12b41ff8439091609841ed8647013a17bc1f3815d02e6089414185170c8a13b409485a101910f9e1f0865487b70b5400f83e68157196c1ed84730155125e122849687b7193c32e86590156))) (q (q (ReplayFast.packedGroup 6 0xf841f1831d089e20740be859e81cb1b1c02b845f0dea05a420383e107c60c7422781bf061a09740f480e505521b1c00686f502d2101c1f0805708be0f8c18e844f061a07a40df825d01ca01bc37d8249042e1d7c02a86a9028a1b8c40d86ec83a309e4281876910e905de0b4873282d708cc39140fb80b61a9a02cc30b08c5015e13e837b036a015c02c816b01f61bd20b5c27d036a003402b81d7040e095c0f184c704b9046e29a857b07820ada069c2ff0ae210aa02bc27d00ae13c202cc16b00b2076203ec11900fa078c03780790116034a083c45f0956187a02cc4350891015e0da800d06f609f402c805700261da412e8119055207a40f881d1084503fe33586710cc219d407ec81b0cdd03ee2258437002501d60da800d06f609f407e825704ba0dd41be837908fa11e423a81190e7e0c7c08d810700ea10b40bb80ff01f60d720bbc1d7088605da216c42d063501d600381550fce01d4028411b82d6046c1f084498892004a216c6e30dce1bec02a86a91036016c2f2431b8c3a184c30d842d0c4103f60da800d06f609f407e8497002613c412e811906360c7c25f81d7086e1bd225fc0ff01f60d6218fc1e3063d0f9630f86f107f21bca18fc20705510c6e167831a81fb06d4006837b04fa12fc07e816b03d20c6c1698013086a09740ec81190e410c6e0b5835507ca0eb421a801281fb12fc0da800704fa21cc083835501fa0972083c1b504fa003400382d9063a0c6c18f81d700fa078c1038107098f046415444bf84fa13c2255c6f307fa1a8a24bc2cb075a0d52168c2d1014a0d6a21dc48b06421232216c6231036189a1c6c29b04510e2602980d286f709f4074878686a711bc18c846c868b09241a2435184960e04240434584320b0219ac35307bd0c3620f825685d30de438342e3852a1bda16dc16302be131a09cc4d9027103361c0824d019908ee074838c843708ec10d42af887619720f0c37103c1077e12281de837308fc0dc4293897e0d12146c4a50d2d086e25384fa8427090c39c421187721922105c327066907ae3d482da830308dc3a24029805206020f0c4ab092d077e255830c83870c9c34541bd8ec614320dcc4a7101506de2058388823710d408d41b18182210a0d4c4a90ef1068625387f482eb0ddc414416f886620220adc7ff100d054625a868e825f18cc29e411b82d606da02ac0550db10436256875c810f021c06c41038ade03762838192819706a40f0818a812f103424040558dee015437286fd05aa025c0b7801f0c4e0d6c11a8546812f015416a86e50dfa03dc1f186ab080e11e4313835b014617a402dc2350195015637286fd00aa016c31380dd0dee08d42a380f70d56032c2f480a1012d03de202853281bb037437b40eb8372097206ec0eb00aa05ac2aa809d01b903ae02d86270b8e0b8c37286fd01d603dc2f4823d0196151c3558405059e0bd417c807b009d03de075805501420372075c17500b7016c37b40bb84261f3202dc05b00aa02ec06ec703075e0d741ac83dd0c2102ee02d80550e060ebc1ac847d06fa17a411b883480b7016c22f840700aa1b9437e80a1013a17a42aa80b5046e05a4299883507c20f8c3558477063a0d4c16f836f102e05f40ad82e9083e113c246828103be070c40a81a280b70154380805b013a15540b4814d0e05016e02a87410e02101c02a86e50b8e1b2c37780bb08fa11d41bc837d02a203ac2f4867503e6086c108820b0f3604d4028864304de0abc03980e501ba05a43d981a5069a0b4c0f3805b04be01f408140dd8aaa023408d825f03d60704182842d068e11aa05dc055012f0d641d7870280ab182405d86ef00aa025c06e870101ee0df412681a081ef1b9437e85e90e1e02d4095809306ca1aac1bc835b059e1bda06ec09700aa182408680bb0dde1b9437e80dd0bd202d411b812b01260d9407b86ab02ba104429986f681bb117c04b80550c1202ec37785c705c61b9437e86cb06fa09341ad835905920e3c09786ab10e60b7c1b580dd0a8a15840d88702825f0934208804d01b6143403f82fa81ef1b940de870301ee145c2768563025e17a41be835b06b20e3c37b81b1880e1f5c24082cf0cea128c355813106d61eea097c23701d903de1128233046e19d42f486f706fa101c3eb409780aa025c11982370cea17a41be812e812f1b9430480bb021a015404780f70dde089428b84ed01da17a41be8097025e19d204bc6e50c1202ec377808f021a03dc112851709da03b42f4809b0aaa01540de81b1026212ac3c781fd0c86059c04b41bd8462093411285e90a2e13b407641b18e021bbc0a886750466089428b84ed01da17a41be81a18fbe1c0a0a8c7011096086407540f781ee08dc2f4837d046619d402a812f8dee101c3eb870281f310dc24540f782ba0154304810d0176025c37740ed816a0db42a940eb881a12041bc837d0341037619c83f705cd025e37286fd0e061bdc203814d07c20f8c2998701088e0b241a886ab0672190c3eb82df06d60fdc33a82e7026207f4255854a80ab182408686e50dfa189c0c182350e06015428e85210e12138406e808f044a05740b080970dee190c22383e481bb015429084e10dfa1b9431382350a8e060c1ad80978dee0b3c3e486aa80ab1c0c37e86e50c4e08d42a381830c12043405d86ef0d92171434a8229045a) (ReplayFast.packedGroup 6 0x3be12b80ef04b90a8620287508233046433340dd87e618ac15080dd0add13ee22984fa81bb058406e449f8ece1cdc2ca4217811a08aa08cc619093e1b5c11c821681df0464077449f893e17ea2a5c4ad02d50ed61da8602893f127c36b4547871a1c9c24e449f893e01cc2a3859503521b322a3c239052a149432f449f893e0ee4366453d891a10ec245839f085e074a24fc281093e1b5428386d0893f08e414a84a90a7a1b4a1dac29508a6127c2ca8525076914fe07380eb002114f63d884530a3e164424f452b83060e32196c39b06591436375886b08fd085e14a84a90d9a085c09882b7056607e410182610c6a043436a450986fa18643338383052a1b3434e85050da5141e21c84ad0915041609c863881d303a40824503888e0f1a27dc56907dd0966206825889eb0134204c2cf08120be212cc259034d136620784d889e302843ea44db8c06181440d85f489b30d0c17d44d384061d92161c6370c62206c31f41f787360b0a096c23f04de05842668476824707dc09182b3025a0ae2263c6710cda1e2425544bf859e100417a44ab88021d42239c26f08e5051620386e68277051437940d181a204ea24bc731107e1b8a09dc13b00dd0346023814101a104e6143810c80e301c409c4201840211dc13885ec820b0e7c082447784de07e4158447383f20ae2100c2b1056607e409885ec825b08043d34123824604b4265429984fe1e52092c29902491126398883f0cfd110e37181a90cb510f639881a8886f1294411409f8132027c2c444358b1606a2216c1f90f710cce1d5833288330a0c3ac43338012004c20c42e786660b9a16ac2d50f3110ae0a3813f00dd108e0b68774883300442c343e380120044009855a878f09fc24543c18d9a0dac34e437b8092050406d4331872e1db20e8c1d104e2098c2f7432f8cce098c327432d87560c4a195c0090022004c2be431380220024009859886130b5416983110022004c16243078022004c004856a818b023c062430184c61832178c6cf075217ea170c6a90eb218c2161c3ab0cf10aae1d181b4855304d439782b280fb0f5c244406b80d601f202bc06b00ad01d60358074854b01ac3d1413d80d604f212cc06b0f3500260358008802301ac008401380d6004a11dc06b0f2d08860358418841f01ac3b4406f80d601ba000c001058507ae3be867283cf01cc131867283c720c430341d7891a10ec24581d70732159421b85ec83a317c4135807283830a0439f402186aa00841ac41b586aa0d643b98820834b01ec04081a682ef058431e416b8816120208fc15b0c8210f437f411b82b60ebc24584ad0c0903c61e28313078d02f61d7839b07561592054c29104c60aca035c6c706560cbc03586b7095e1abc1ba81e280d701ac35f408d87721cea035c6b300d61994365811b023e0cb4195881b0d36104404685d9109a04d41b686af06f20bec01a80b5052a031c3a48766811b046c208838302d501b611d82b680d701b435986c70962046c35f86cb023e01ac0e481d1036901ae35d81a502361b1c258830700d6101c0bb87d7017a122424587e907be0a14170834d01e202a4046406d834a193436384b10236092435f86cb023e117c184830100da083c22684070fae1acc14d81c10bb2076428f86af0b220dd415441c18d8e12c408d82490d66101c35f86cb023e1dc40e481b584b21ada036c1a500da01ac15541a58d8e12c435f86cb023e01ac184827b063e12340d281c10a3e164435d84470d6606d415282570b0a0a2c3b386b70e7a1aba0e0c1a50d8e12c408d824904f60c7c365806d06121acc35d8407088e070412b828b03b217643b882210d6d076611b87cc836b1b1c258827b00da0c240e087590d75069636384b10236092413d81e70602123418f811f08be0c1c0358309001e001c07281d901de09740da844d080e0f8c3eb81a5069a0bc40f541e78236047c183806d00d6062c0f3800f01ca03bc12e431f89620c2e13d848a85ff09bc38242a98ece1ada000c0010a7d046e08d861684ef0b7c1b042218236185c08f81c90d361afc40d86b28237088436384b10d96046c332425990361a6a110c2350d96088433282770bb21acc0e886b70496096434d8511080a1aea13bc6cb023e1afc29586b284b3047c40d86be847720b423242218d96046e35f8295023e129c11f8203060e0c2418083f907b6114c0df826104e21b1c28f856503ae164408d86b6842f162c41f41d18702074208fc6bb0d860cc4195811f07fe11ac25686c6840f007402741fd82c208920f4c271100507560c281d483c70e8c1e741d1829615ca0dfc2350f6106ee13b82ba82d701343b1415984660a54114411f8d8e0c1c184843e81cb03940b5845f001a06ec0df81590cda05a40bb81e9088a10cc154811f0cf106fe12484b103a106ee140830106120c1c33284b10e7e074a0b5c0e50502075c156805502d601ac03686bf0d6e1acc154829504661d9c27885950c6614ec0fe826f0f5505ae156845f02b205ac0b4817703d2111421982a90026047e08f839f0475056602b828104b2095c074815702b206fc0dd8013087611dc239822082d7015c0b541d982d2059c22641d7895e1e120b5c4a7055a18ec43186f104de114c0b541458de221ec37340e58d8e015c07282790ce6015432081fd08be129c37a8169080e)) (q (ReplayFast.packedGroup 6 0x12bc1d181e8805300e401441e9843e06d2024c2ad013e00fc36886d70da60124203827280930ab430c804901061b520eec381007d027e15681dd0b96179c42185e10bc617742ed829503d2177c17e85e5095a1f441d7809f0b910bf625485db10361d9c2ea8595059e14ec08882ff0b9907a620385db052a12bc1d184230b9a1f442f284a70e320bfa0eec2ad031a07742f3824f0bc207a41ff87dc83bb176c2f1829506f2177428285d482a71c5427c8731071a094424d81dd0836054c22d84fd0ae90b76130827f02521cac40782b882a7054c1c640e9811e03a216bc2330e210b2e11f82ca83d7140c0f5422189660882168c29b0a8d0b2e137842c81e3070407842af847e11ca14bc04b09b10a3e25d8344850f0e8c196410785ca041a13ec4bd06a101c601280708337066c2384277894e0bfa139c24d0ee1050620684af06fe0d040a082f50ee60b7210fc41110d901261ff8439095e0f842838381058e08e41a082fb08d611c402481cf03cb079410f425f8de60f6c3784257888a04ba0f5c261039607aa11cc4af0c510886245848d087610bc1cc83e284030a1c24741d7895e0984138826f03ad07ae245848d087610cc1cc856504e604ba0f4c5e50106178a0e5c3a90395020e253808283cf05740b0871d0c8106de18282ae83130b1c0db415384a2054c0c441b38082065a0d7c46f08e210bc21041a5855a06c2065c49307d9008e0658022832b011c06d408b8966100c21c81950ee6022a0cac4030c5d063e11f86248283103c3ab4139855a039a092c0b1098904161d88104824713a443c4111880e111c3fc40e781ce199a082c445092103fe203811081e30a0429e40e7852a1b3c01f85db10a6211436680d7816a085a02bc5390ac614c439880f100ae0f1204cc1050bfd015e02b83950ab2132424e849b0776116426f4057876e127201fc05700a900a601f802880af015c04c86ec81ab0a5438a873107d2056204cc09900ae19ac14a800f04660df412687df0dd21bac25380af0a620bfc31c87350dcd02be39886968133015c367408b8fd20b5a02bc0570ce6015c04c800f0cd20df412687df058e035c07f40578132003c0738057058e09341be808b009a102437a408b8dc608cc14a84a90d520dac04f8217092e181c057853101421e7406a405784660a54163824d06fa09840f181eb03ce015c2e186e3014202bc045821706d61aa402680d709b2088406d411989b617f2073c0990952003c1be824d0fbe0b1c06b82950466046407381e90a621cc441f84a9052a08cc0f485310e621f7c36f86970dc1039e1be824d0fbe136c073411986fa13c2073c37d09e217f206bc24d01a30df402684110fa60bec1658122813f12a4119829504ad026604c86d680af170c02b809f01ae035402280d10b1206cc073825c8133003c126811906d21f7c36a86d30cce0a5425482330272003c126811906d21f7c04c85fa8233199c007824d023204943ef86d50da6199c14a84a9046604dc09c85fa826f09843338281050e01cc4328764824b0e0c366869d052a12a4119813707720a0403981a90b26152413b86d28233199c14a84a9001e093411981250fbe1b543698119027307a429887310ece1b3208cc00f049a04943ef86d30daa199c11982950bf61b341638217103602bc34e804d08221f4c08c82fa824b199c119829509521b34092813784ae17ea092c3830d3a1b34092881b0da5049636a88690a79048e1a580630102213c0d24119862a0d2c0a080d881330da412683c1058e013420887d305f60c5404c834a822310cc1f040e9850203a204cc14106f602640a4410f822202fc06b400f801e1bb4007810f0cd6187411c82950232128c25386eb0dd21ec429084d1024618e422086e70a1a0ffc1f081cf0ea21b6c23686a108a20fec0554123830608e40fc816103261b9c1fd843909561a8208cc00f0cd618743748239052a16d434186b503060a5c3d886eb10d6147438a87090a5214c423b8639027211042ff83c704e2194c388812304a6038407a82db0449043e00786ce810708e414a829680bb1524041400f80ba19cc02e8509023220dc334860f0cde0b1c0c1800f0cda043c33888610f120ffc19a87d0821f19bc22f83f901fe13ec167840501ee13fc17c815d0329003e02e85090232049414d8645051620dc334866d06b20e6c1d5867906b6183c337818309e20b5416784330cc203fc1b582df095a0ffc40b83c707c202bc0b98157001e097c3d28061021e0e22092c8370c1e19a41dc866f093e1ec429185490106131c33040e3859e19b2041c36b04ed01d61dc836b086d017602e82010c49017611a82950402017403a84a903d2181a02ec29502320804284805d00eb0ed4298405d81e612a423b85c10d8a1b8c03a83b900e6079c2218547051e02a415881250b2a05fc0c781370a321494293822509be0174415825104a6020c279850b01c60bf40d7407587e601d413e80a10b861b8c1ac835b075a0e7429f82c505a21aa428286fa87e712a423b8640840320dc10081190a12186c14a84a909e217ac12bc1e90a621cc43bd4201846a12a408c8509052a080403984f1076a14c40f485fd0772151c0c1860284030a5425484f1076a14c410081e904ad0ed614a84a90e2a1cc43d8877b0dbd095e13f810d095217f430283b90769) (ReplayFast.packedGroup 6 0x6140924107848201c40c680c904c603a407986e7026a086a07ac071027612b407880e8811712a436d808b0bfd03a612086dd016a035c03f85fe817301c405c40a9810a07e40f440998c0a0dbc045c0b500fd0216000829503d200a415680e70d9a214c368840708461f3431a87150a6209dc04586d480ff04a40498180802f107c12e4001852a07a4014807f002e01cc00086130c360dbc30c8085095a02dc30e813509520ee43a1838f0fa102160008619002e188c18d84af04820c0431085130eca111c4074001848a02a403880010a0e09840f384a9101a0214298843d0d3d02162838261048a0214065804108720ffc04c85350a8a0bac3744099848a099c1328098810b0104122867f0b621b6c09a880d0f6a14c429a84f90e6213a4129849d053a20f404a8387010a024c262817f05ad000612282ab0192000434f86a1086a06e2064c6e10dd6098c0654001848a098c0dc800109a614c4398883f0dd102a600b80e9095e091406483930a260984212844701ea129c26980a90d4903d60c886f881930ab436a832f019103a605b82388193134c3694017802e184c30d836f0482032406b861c8193186425781cb07260e8c2f587d10c42188c253871905b9005e1228221020e01c400b80b98d3e035c3504017820e01c41228041002e12b428387d101e2140c130838f0ede015c25485ff035218e202bc76f056614d429c84e90ac6032404985fd0e5a17fa00bc10700e20aac00b86e10dd604d41dc805702c218fc14c838f0e85015e36085bd0d1a015c31f829904fe084c08d4057826a091413782af0552048c19d8056802f041c1558017024204d43b783af0502041414c87ed0c720c4c074812c802f0aac0008203008201c412280b501e9000610183fd0082091433f85b10db604d419c80b903be0784389806d002e02440af84530001041e25781cb0746144c0f585030fa2047c35385f50c62129c083411f848a01040bb84a70dc2201408f836f025206a6049816109cd05de21280a9100a047c083c161024502a612283fd04060ac429a85370a02138c151846308a605da052c43303a501fe14a81e90052041c03986a30482041c03f80a50c36186418080a90c3a032e3f881a8815312b41df81f2814b029415a8223048202a4298873105fe1b72052c07f095a090410086d106ea0e8c06581210252207c1718601014a0b641aa40cb8da21b741b780410de20fec16f82e3011e0324272817b0ad2032c1b042e386ea12b41af86870ee6144c21783e28403010403f84ad08be0904368837507461b741b782e3024204a41e883b3093a165429d88010c0218ec0ad820085c70e8c25682e30d0a0aca03fc241020e01fc03882ab0de60cb430d861d06020cfe19c83b905510cb636e81b90a621cc417fc1a90dcd01fe30f80410da21b741b7807f094e1bca03fc2410de60e8c1ba84af040601fc09083d1076612742ca853b0d0a0ac217ec5fd00b6180a171c3a306ea12bc29885350e6213a424e80c90766023c1e7835f0d0e0cfc16c8513085e002203fc3a306ea12bc15b85310a6a1cc4274849d01920ecc04783d1079e0d7c18a807f0691041e36881f9020e0ad625486e6821b024c27341078da2041c30f84ad01e20ad4245848d021a10bc3f5821301790ad6130827f0fd6048c30041078da207e403882ab020e1a8a155c4a9094e1baa083c1070de5084e13881228423035c37541078556187c083824104220ebc24884250426088e09a86e68427010410182b70a6a084c15a86e684230104101810704821dbc15b87130a6a13a4064822304210aae12082610502084430f425f88721f442408229869a0f7a110c2ad0c32039c25782390396140c36a85fb0c6a129c094821f81260b2a108c2030ede0ae429a860109d21b9c049883c83e707cc30e41f9895e07ce1ba82aa83d300a437186fb055a21c4354836f052a0b7c05a8431045501c603886a100e20db434f41e78d421b6c02d86e883af066431083fd0d4906661fb83f90c2505d614a80d6805700ac01282ec824709040948093099a0aca07ac123018d02e610185f30f7a168204fc295016a0842038c37106de1b6a024c7ab0a62129c0574029855a027c0ee804900e200a41268407058e00fc066877102ea13d437d82ad03c608cc37f84070902128c22986a90dc60a541fb82df015e14c417f87ab0c8207cc3e0817d104a08a2014c0710092027c07a8621055a00fc01486fb016f0e8c0d54029855a20dc01f86fb03ae12bc08486bd0d121be4352829504061eac1fe85310a6a1b7c38a8501045208ac05b80b9005206640b087bf0c7903d604f804900e20ab401f80f5095e0e8c41b81090356079c3118295094e02bc29882ff0f7e182a0f3c083032106ae25787d083231a9c3708295030606fc1fd818f85be148427083f082130e8c17440f5813e012403882ad007e07740c78625052a060c0df80830a3a148437f870909c21b8c0ba81e703c60894047835b059e1f24354407180920ab404f81dd007e1bd4038861f049a00e2038c6f1013e0124156803f0dea12bc11982e303ae0efc0ee83db037e097c28e87090a5207a4039825304a201c4220851280e306fc29084d10a3a1c240c186b90c761fac0fc871b035608940c8810901ea01c20f4c2210a2609fc21787eb087e089404786868073)))) (q (q (q (ReplayFast.packedGroup 6 0x9840ae82250a32007c2c1809d0be205e420380b90ce2009417480d3091219f42e980a90cd1034e1ee835506ea015433480a90cd500961d1802500a902e621c84ad066a1222044c66d011219c4283867281130224330866d080a19b4044866105d20224330866d0ea219cc24180f0811319cc33680890462007c047815d017209340b681690ba218ac2c1809d0be209d4112851709da034a05cc66d011208c400f808f0c1e0e4c33580f10cfa03ac2e880b901ae0ebc06a877f0be103c6246848b08760e6c219867881d712bc01f40d3872619ac07686688113034c044816d0cd9039633a80bb903619a2044c0e501a6117c00f815d0cda05a42c1809b0ba2101c07482c7011202ec33083790ea20ba43f7841f0906113a05dc669011e0dbc33781b1016a0894420850e8113057404780e5003e034c33681690b06026c2e886690112015412e81b10c8a089414d80ba81d3101c33484810cde01541bc837508a6198433583f70ad90396069801f01d218ac13482750c8a17c404e80e50b0503a600f81670b06022404e81e303a209740e6849107360eac2d540d3803e1694336867301a6035c1d7839b075617c40e8867904ea18ac0b8808901d5035e3f68795092218ac0b9844504d209d40ab86790c8a1c342f840d38ce619b41c980d30cfa003c2e882370173057404780b90c1d03561d780250be1034e246848b069e0f6424040cb8ba2095405cc2250a1e19bc33480b501710326181830f089902f61d1835481731c54057c183045902a607e8660804b19ac01f85d10256159c252838f004a19a204fc001096218aa011c01d004502662328467082e034a046c0b50301022e0b7843f085e1bca042c00100a9020e0d6825080db169c1f04057873206aa024c165044900a600580030b0d00961b6872c8003000402b841100920b1c012837900da0e4c01482cf0a0e102417a804b0b1a0ba2014c2950106000401480c100ae213403f86dc81070124012806d07261b9a036c0010052030402b884d00da1bb414a86e300ff02d41b6821680db00040128379058e015c20886f5059e102417a80f705d206741e58480804b000401480c100ae21343668295016a1b5c03686cf108a0092036c049095e123421d848b0732074c21986d080af000402b807f06f20ab401480c1049e152c036824101060b1c00d829505561b9c3798029040616842988731107e1b72041c61d0c360db40ba401b86f2101400d407f827201b602b80490726000401480c10312186436a80830da5015e02b8029048201b2027c379080a0b1c00dc2cf05f20bd403d804f003614ca02bc029000203040c4805680db1bb431286e30df60db40c18295016a0234117405780da1bfa024c08b00ae0984000802901820124426813900fe1b9c04f86dc80ff0de4208808500fd020607b819d08110126045800100520304156808106f2012420287d9010b12141744049810a022c13080290152012404f861a809300a4130809900e6012436e4099895204d4130827f0502027c04c40a980ae1b9a04cc637043e17f2045c05704c202143768029013e1b8a042c1a50051020602b813880ff0b3c24082c7110101b631280830df5015e0008029018201b4257805700fe101408487cf0daa0d040c484390336053203fc05700020dfc03684af00fe0b1c04083a30e7a021408088190de50216000802901820ab43798341052e0452040c2c702821b5203fc057000200a406081890de5015e000806d095e00a412080c1055a129c02b840502121f3c36986cd026e093c14a85fb09ae108c094853110ca0ada02bc029094e090436e82950f9a147c2c8805680db00041bf86d70dea01b403f86fe80db129c00086d70dea1bec14a8261005201b430381290e3217e203fc341058e12fa036c3a505d1015e34b86f080930a440654025811a1f32000c08500020a540f48029015201240388241004a01cc02b850704c201fc34f86db095201b203fc50704c2032c25680b50fa201fc1d785fe80db1ac433f85b10db61b7c09a880d05ae14c429a8185030e1c5439880d509d215143c8849b093a025422b83eb0416009c01e82ec80af090403882ab0192098c05c8057067e1f3428f859103421ba202bc2630db61b7c406858b03410096038806d095a141c3e880f104c20e3c1d5839b01161dbc1208071017217e402b85310a7200942b184d70cfe1b6c36f832b078a0f2416b8415030e082a036c24100e201b4108806d055601c404080d7016a18e403f816d053203fc05e406d855601b4088816d05320b4c07f839b0655020613b85310a721cc42b18081026a0ee43b3878d0d49020605786e880db0ab434f86db0dc21b7c433813506720fdc229806c809300040548407010a0a540f48029055a12bc1ba80b70746108c0d883930a261cf41aa844507ba0124039828902020f441ea83b3069201ec04081a302fa0b4425386a70dc21be41b780b502b20b7c3c04049895e02dc0e58049094e1a9c04c86e080930e8c1ba84af0a2610cc203835506121cf406087a10396029c41383b30726098415681b1084602dc39482ad0dc21b7c4338048815300040c6829503d200a405480f500e6041c15a845f048201c405c826301d203cc3738135101a14c429a871509f21cc422484e90f5e094c14e849d012a0e1c16b81530f22) (ReplayFast.packedGroup 6 0xee403a855d0df61cc43eb83af07560e6c3a38407060e195c002831f04f6026c20f80ee802f010c2f183bf007e03a402185e3003a0efc2dd824b0df6043418f827b01be0c84369839b06fa0c1c1868017054e161403540e98df6195c36980430bc60efc08680850cde1b7c00e838f00321be407e86fd020e0ee43a385930ac601d437884050d49034616380d08087006437c80f70086014425886fa81330a0c07c4043803a1bec36983ab07360c1c02186030256024c04c838f00321be4378843305421a943db85670a321354112882f02ba03fc31040998086180c13a826b0c7a195c37d85030de1010e37d801d075e1b4a00ec6fb01d2006437c80f700861b4c0878379003a19bc3c1860301e2195c35286df02220262021c0430e161b4a089c761007d04461b4810f80860d64369404380861b4a086c4b1007d010e02183690dbe0dac35287070de1041e00c86f9094a0152021c0190df2010c07bc4a50df9010e36f805101ee195c02185e30142204c37e404380861a9437d8761080a1bc2021c6f101ee195c02180990c061bec02882850d25028611b85e28133178c09580190df202643c6855d0e621d1c37e409987721bf2021c0190df20ce4172808f0d7a1a240508603020e18840eb810d0cde08fc101813100860b2c29b853909c6158c1c88337013104361be824b0df61d4c258810989120f5c1aa410786fa093404284070cde1d4c37d40f78df60144078c27b0d2503a62588050819b09e40748143027a083c06640e9857a0b0410e820e80ef092c078406f843210341248481051e0aec03b8113041e01bc0f681f104b211bc17980e880ef018c0308077109e096200cc0850de2041c07b82350c4219bc22f82370bc6217c0e48018820f021433786fb087212d4083830b0c0609ac32b40f781ee1b4a083c439096a0a1424540f781ee180c37880850cde1bec080c3af087212d4142848e81ef1bc407b86a508020214337845f10be1b4c07e8379009e092424040f7810a19bc172810101ee188400cc403049200642404101810a217207bc6d3010a19bc1ff80fd0bc604ac07b40fd84960df424040f7810a19bc07081610c7a1bec141847e81c30dc4020810c819b083415d40518dfa00043374043826209c415c401d80021bf200cc45f08ea015436f8001003e086407086e9003a0064021804586fa1b4a021c45f0002014400f401d843205540d3818b0f2607b41e682be8033001c00c801d00860114437838503160d740f780cd08dd038613e829280a308642f1870f00a201fc03b87c281bf0b0415d8147041d0176129825101be03842db40118496004402e84bb019603c436883ff036e01b421c86d681eb20e441d40f188161442066c317068d032e125837d097612041ff86f10976092c1be848107fe102c1fa861f0d461b740c1818f037d0016439835b000a032a02ec6d500ba0df412586ff0ea61014379405d8e020df4311824b0d4e1bfc25887530dc21be420981bf00261bac28983d70179004e1dc805d0a45004615680110dae21841be824b0902103437f4011849612c40e480110daa1a7436987df0432103406686d906d2215436786cd07720b7c009827b01d21144076c4a109ee164a074c353079a11bc15f87f7068d004e15d82c1085607c41e6401184960df43eb87df080e1bca004c3110026002400882c506a9031e1df80d506f2031c33040dd840a065a007c00f01ba0e8c257848901e20f5c243835481bb003c20280e6801f003c073800f0cc2007c074860f07fa19d425787550cd208c4289866f088e114c0c182df01b903a60078661003e19bc07383f70e7a0e8c25782731086023c33485d105be02d41b7884106ca02f42a0812105920b9c1ea400f859e1d442998433001e07dc1ab40e78cc219d433580c7803e02ec337407982c2064a00fc861003d015e22f8675077e130401f866f01aa03a4334804f1036198200fc05700f219c4126840d08fa007a01ec03d0266031a03cc0e700f21742073c67100ae10340ee848080f319a40d88667016a01e4330867100ae1034240836906ea19ac33a866f07720b7c1b3855709aa14943c886450ce607042f880e3812603b203cc67100ae1034240845d06f2035202bc67100f2015c1ff866c80f311e433780790c1d02de19e8650813b0fec0d9407980f219a402b81dd0cc2016c2e8407981ce015e339867110c219b40db80b7058e120400f824d013a1cf402b81ab0f1211fc11c867907c20d043b682fb0f3e073c03c81e4816f00fc00fc861090208c404e85d101c6198405b866b06e201543378669016a0b7c054855709aa03541ac8673075e007c07685f081c72184240809d0ce2038c1a08667058e062417d8359033e0cc2071c09d01aa038c1ad40eb80f2018c1a1884681cf0de41bf80d4813b19c4336809d01aa02de33686710cce02dc33940d782f60dbc05a84d7092a0d9a06ac0e70ce9034e33481b11025032e00e810e8173016c36640a987720d9a044c1c708c900961cd8332803f024c33383af0be1003e33a8673003e183c0448261011e0574065866d003e0df4007802507ba02f204ec3ff017219ca012c3bf0746174c244401f803e05a4336401f803e160c04d88430ce6023c044826102ba08942878715003e160c04d85d1004a09fc3228675053619da012c08f0112)) (q (ReplayFast.packedGroup 6 0x38612180e080df12c40374109848613ba071c23701c500f61b8803c80f3091c03c4077897601da083c0c705e103fe1df814e81f70efc1c240f9877e0d1a07bc3bf069500de1e9803681df0f4401b40e987aa00da073c397006d037e0a5803681af0d0401b40d5874e00da069c3a9006d034625c8036819b0ddc01b40c7874600da05ec381006d02ee2598036816f12f401b408f86ea00da040c4af006d01f625b803680af0dcc01b403f86fe00da019c0050d7200cc01f82370bad00fe01f803300ae08d430a4057806608c420386c50ea60df4356403f8cc600043644033806600fc34c80570bae0dbc358405780ae01f402a827d010101f602b803f00660da436286ad095e0e8c05e807d0369015e01f8699006600dc1b586b0807f1b1401f805700aa1d84040c0010cc500fe01983690d8a175c01f80570eaa0154000866304921ab402786b880af101435c403f806600dc1b686b0806700cc3564039882209cc08940338d921b1402b84a3007200dc19284a5007e1b04040837d06f2175c34c86b1011e18540198285016a035c2fb84e50015023e1938325064601041fd87e305d90206040861503061ae421c831f0c9612ac358838d00261a62040c40d0fad00e6193832906ea0e8c36480010cc603c4325829b0942165429281bf0071015e3628057006e1b241d18375064e000433180f10c960b440c180398c2a1f5c12484070071015e02b80810ab9015e02b86c481031cc43fd805480af0c9c19183c3071e1ff41df80810d72015c2fb81310256198c03785d6810312c401f4057877e1e0c01fc085006e035400f808f0cda015c01f860f01ce0de41638080807f00dc047801f0cda015c01f818d049d028e05d86608143007c25280d2811f035401b8675018e020e007866c80f3051c0ca405980b201aa03ac13f005100b6104802c803b020c00e4071896a1f82035c1fb00f100de36786ed0dde000442b80010cd601ac14386e700de177c3bb863901e201cc2da86830d6a00141748783046e1b6c35080710bfe0a6c05a82df01261f3404688170b5e14740938185006e14a400e406f86fa042407e406b80de01ac24484330dcd01be3738433054101ae000866b0d42001436d82df00d6177c07e83f5028a187411a818307e21b9c2b784330a4a0c7c1c6807280d7000433581e70c3a1b9c219840707be0d343eb40678492019633880010e01017e02286fe80bb0c741908354808b19643388045061e022c37f405180221792022c0f107560e6c340400380060332019c00300dd00c600180de805f000c215402d80060a92014c00304750076136805c802b09d40fe400d86f20d6a005c0930aa5000e00680030016155400680030016005400e84110a5e0014022802f0b32206c2be401d801a000c005802f0b3200540228555005a0014014805f003a0d2c0338065006615f440d852f05f60de43a74015801a002c00180750002160c00a84b10b110056001800d001601d40008583011e0054297803101fa10142ad403180060034005808f002a14bc019801b0ab50056006800b00061554006800b000601ac00a8031011e00042c180510b0e03f41ff855a80a30034005800300a101d6006800b00061552018c06b001a000c005803110b101ae001800d001615542be800d0006002c017859910360012017c02f00be019c03283750e9d00be0068003001601d4017800d0006002c3f284070ab501460508550805f00340058003005e00b4028871f0b0e1544035852f0143001402d857c80d7000c006800b0ab600bc01680510e3e019c032805f0066006c3a74045803a16fa014c0a100520c6418e8033005a0034001800b008a16a403582f6808b0034001800b0b3201142df80a30b65011605b80c1008902de00680030016165c2bf8029063a0c841be835480a30034005800300e900a6006800300160284014859b00a2017c019802d016e16a4208806b037902de05085b3001a000c005859900a216fc051c5c7103616ea050c00d0006002c047807506ea0e841818065097a0ef41aa8315079d023e0068003001615fa014c00d0006002c01480758b0600c60008554805301442df80290b7600c42cb808f0b5210142dc40318b72101401885a8805301442df800d000a01d42d48029011f171c016800d000600bc005871f0b32206c2d940758a9e16e2035c3790afd00760068003001600742c180010b8d014622f806700ca017c00680030016171c00088590e9e01442d485c700021694005845f001a000c42c804501fa0ffc2dc40458b8e00042d2801d0b3601140024051860a102c05b4045801a00a6014803180b616ca00ec40d006200b4124874a802f179431180fb0dc1001636980050dd21bec02283a306b21bec00b801d0de1005e00b80a3000a1ba402280850cde1bec0a583a30e9a01ac028827c80d71bec00286e9008a02f2028c0050dd2021433784b7062a01f416c4045808a005a021c4070901007600286e90746005c1bb8706803307c421040178df6014400286e9095e02842f186d306ea0e8c07886850cae02f436f80550e7a0e4c28980b50f22023c141851d0c7a1c24378822507ae05843f28620800b005c0508017046200641df82350c42001406886d2800b1b4c3528017046a1884119866f046200741c780190df20df408386fd0dbe) (ReplayFast.packedGroup 6 0xba031c47907be0422023c45f010a007c25d861f01fe097a018c45f010a007c25d8019081a025c10c83790f0601c408680db00c606ba017c12b04ea038200cc45f00ea00641ff845f097603f406e401980621034126845f00aa000400f84bb00ee025c10c80bd019601fc017821910a2036c02380f9060a00641a940cb806212ec04b80bd043201dc206824d01960afc06787930221032e01884bb012e02f410c8077081a09340f88110806300c425d804c80631bd408e824b0246032c02a828b053601cc13d80308247000c08ec45f00eb021400f4031857a01d4018410980b61a8a03cc0790bcd03fe1ff840d0c3d016e36e805b0bc101fe125807e81b7036c15f40ef803a188a05dc0bb0bcd03262fa82fd0b9102ee371805b0d5102ae01f8108804f10640134099838a0322033c099004d01960a8802680bf112c013401d80ca007403980dd055a017c18f86fe803b0154055860501ba0a6c02886e1055a019c37f8861000a08dc0ec851b01c6031c0478011003a06d2055c0dd055a1bfc4308782814302f401b80ef062e0d22043c43901ad01a6212844700d2118a03fc02f057d01a60fd802680c7018c03480fe80f301e42e880010bd101e6043808100fe020403c85e504f6173c05087530bd200141fa829b08a617742f08043080a172c2ea823501550286141802704f6173c03c85e5046209242e5800503060fe403584ff0e2a14ac2f44079817601e43e885e0810f023c2ed407f891a01e606385da803b1cd404280270182101c05280a10fae01541b4829b00f217ec36688330cf616b40ec808d0a3a049c3848529003901e61b484b106f2023c08e8079023210e411487d080f3023c14d83690962024c095807900fe0e6c1d5834d010e0f7a03fc4890fa2109437084a506720fdc03f411d8bea1a7c081c093025601e2050c6670cea003c050808e818b1bd42038624810f04ac0498079065610cc36e4079846e0ee405a876a809b1bdc000866c80771b541fe869c806b07ec0b0803b0306040a006c2c7055a12ec05b88610e06206c1dc86a90dea01342f3884d016a0db432386d709ca0de420482cf006a0314006404d88220e0c3e9804d059a0bec07b81470292021c03c40598d520ffc353800507ea12c402a823503061aa42528453102201cc13d830b05c210940fd8058822b05b4013411188de0d4c086c46901f1010613d804080870924021406f818e01ba038c3ab00e103d6030813f023a03d2084c4bb02d50416141802681670edc24c40a5814a027c059866106f2020a07dc5db109a04ca06ec0030da9027e04f80a58cce0a1442d86d1091a0414245839f0149027e04f80dd050a0396047808281bb0a1400f80e50009027e04f80b389621e0a058c0fb0db9027e33683af091a11d4007409d80ae0492020c07d0219009e013864080770fe42964027822218ec04f8123022a04bc2f6812b004e101c02a87d706d218dc05a809303020a2c14d807301e209ec18f838b0269009e08a809f025e17b409180c1004e013c09440278c1602c408a8093024618b4318810909ca13ac38a84d109ba00141b88041047a0fec0c181bf0f5a133c04e81db02ba057c0b1802700760bbc0ad87f281630454049823d024618b42ce83f5080a00141ff8631030618fc02083710212133c27284eb016602c438a84d1037e1eb401d809d03b60372097c285091612341cf813482470014091808f0c69048e31d81110c8204e409a8635024a04bc31881230ea504e63208111016e035c31a41358866095a097c445025d048e08882490c16045402d8636812f092404b41158c6a173404f8115024618fc1ff863a8247173404f864102460442097c43307ae04bc1cd83548247045432180050246031c037863a8247117c16184050c75045607e8110813f190404f86428093031c0da401d84d2024c024801c81db0b7c22980ec81b711bc238841d0031033606f80cd01b503ee37b881b0de503ae08c860881bb0b6c08a402584f6176c2f284b5061612342178024807700ec06e40d7818e122205cc0d5091101fe22984610d2d0046208803f0901000e00880030496092400285db0c321b3436c83b9016a0db40c182310e7608b2008c0050006092430c824b0bb612ec00882c708f61b3402d869d0053035c17a82fb01d6081a008c03f0171000e00286d90976117c001801105160a6c327802901f60aea014c4bb0006117c00886d90536193c1458029027e21dc36b40038bb604d403f828b0bb61b6425d81230c320a6c32780030bf620cc09c8635042a06ea09cc183002a143c38a822d026f02d4366412385161b6425d821905760a6c32780fb84f61b5a03fc5db0db212ec07d8619081a1c3c240807f0d3a12ec07d8619081a12041b485db0d9a0b7c0ec80b5086103ee2ed82430db212ec07d840b090201fe366807f007d03ee36884bb07fe120436680fb026200fc09185da817302e434e41358e1e04ce1218618826302f424080b7025b199c00086d882531b342ed836d01c602d4272817b06c60ee436c412581ce1c1a089c0930225048e02d869c806708f4408401d8066007208fc033053d046e019854c822b00cc26540278066009a079c38d045a130c2e740a781e6029a089c24303f605841f3801482230214315410f88aa07d4232410d818e123200ec26d0039))) (q (q (ReplayFast.packedGroup 6 0x1436688410d39006e00283f7094a150c2af85790b1e001422980b3067202b40158465021e10a421381ff051a046c0e1810b0f19002e00285770b0215a439884d507de126c113800a802b02240564011800a00b4258802700360054008803500aa114c002861907f2007200dc055007200b43b082c70036176c366836d026e03ec01a83b9094a191c40984e500e6002c18f80f10092009200ac02d00fa01140268057018e005400c402d807600e4008802d009500ee00086d7058e006e00d8379007e00e4001803b0fde0d52025c04b0dad014e1d98826808b011405c405180fa009a00ac0490011001e0038014809f045400a4027804e0052021c0430029013604e80148097013c00a401b80360052024c433002901162228014807f0b3c00a4039880a0052018c36d0205004e0098692804b00c40124023846e008a007c0b7006e003a016c0b7017a1d6a012c02503a5008e0008078803f021401c4011816e092400840158dea0134258801504f6195402480010bc200dc09580930dba0db400f4015802a195402480010bc21b4436e836d091a004c049812b003f023414d8054802b012400085e1002a092436886dd06da00fc001804501320ab400f80230642024c09583e3011a107c14582bd057600b412d4049802a092400886d1011e012200ac61f008a00042f080510096005401b405180060f92025c61f0bc21b4400a80130919005600186f30486005428a84d100960012022c1050089012e0c1806a808b00fc033805f07c6168c368403f80021b442f0831f0caa000c3798019046e015425288130db900a60478028803f03c400f403b85f20bd402580f6807319cc00fc12d003e0154002803900760de4051403b810604b201cc0e50259004e1d78012806f0a1400940318762004a00ec2350061005e00e8016802b090c00a403581ba04b2019c0030d4d00be049809f0025005604980148053039c1ac4025873e004a007c01301a61232006c0350d510006007837d001a000c06080550002092c01284b10ea60fd40028033046a00a401384530061009601282e5001e0df4006818d000200bc00180550dfe001401ac81b0dc50096007837d001a000c02a8001049600d435486f5059e101415082c70902017417a82f9004a02da01ac24b06fa000c2588753000a0fd4019806f080a0162019c18d0de621242298031020a019c246843b07360f8a018c18300d613fc2b487248003015400080830ce500a600080030ce2014437f829b00e6011418f400f80aa000436b8667001e1d8420286d0801f0154000885b0dae0034002800300761a7400086670d9a092c36a818d10360b7c0988413004e08d401a400d80aa000400180ef001a1b5c42d86670c32001401c86cd0d3a206c05e80430da1003600180ef00aa00041be800d0ce6183c0078005007200a41be808100910036125837d001a1d4c00280310c3600cc202861e80670df400180ef00aa184c40d802e80630df400284b1000600e4021804901621a8a006c625000a092c00680c501f9003600686e2805f02dc125848101be000c20982d5005e026c01880d9017e018407a80a08063014c030807b01d200dc07383bc805f037c066835900a6039c030807b077a00da014c0010145009603d80f680470704009401980fa035a009c0030c0a182400c84a5000217c40028453002617ac1fc860701d6060c27d86010aee10140348761063e172401980728033182400085f10032181c01185fb020e023c1aa875301ae0f5c30040198c0e12c400c40238046092c00c4023802617ac06486010026013c2fd401380261802003c249080e02dc0088043011e1f2c08b80070045004e00980198be200043044013880e092430486070ea6004c04785fa8027000c124875302320de42fd400388be01d40098003055a029437a4003800600c41248019009e004c080803d007d004e001803f0062092400c8063009e032425d800300c600c41248019009e00fc01482310026001402d869f005e009c05d4013800600c41248019009e00fc014823108be17a400285dd0baa060c00980f3004a02ea031c0190c02178401f8005006200a411886dd00b702d4071851b015d00fe0188249097600a400c86270b96016c3098371007e189421c847f063e0a1403985eb053604ac049808d0c35016e01f80310492006422f804f01b900fe01882490c3d00a6031803f08160b1c014403f80c600fc30f8005007e016c35140638062117c1248074807f00c400c845f07fe021400f8249000a0b1c014804707fe034422f8085003e00c412482c7005210e43e8808701aa01b2014c0d1003200fc01440478176189201ec0bb000900c6018845f010a007c25d804707fe00f424040478062018c3518005008e016e00c805a80c7117c04280ab003d011e22f8085003e12ec30f8097007b023c06e403188be021400f80dd08be021400f800500aa12ec00c80310bce1bd42e086910dc60ffc1b6848106f206dc05a86a901760b7c31280a90e1e0864086855701b61354292822b024200f4061822d023e025404881d48063117c042801f0976001400c8031008e018c240854b07fe0422031c031008e117c042801f09761e0c00c837900c601942448439100a178401786a280c70de4018804708be001400c839b069a022c031402f82c2) (ReplayFast.packedGroup 3 0x160028003001a004c0058015001e044c05b8045011e031c00c8041008601240398009053600a4010861b014e0dbc02980ec802b004401e80b70c4a010c04786d6802700140058013009e001a009c0510022011a001c0050006004400b400d8022002c006869d000a00440198453016e023c0218199003a184a006c01100160144354400b800a0034009881b00161b32009c00b00221a72006c035001700140018011002e114c2528027001a00ac13a881b06720fdc2ee867f06e208dc049801b0e12002c00a8224801b00140088003002e003401b8012804f00140088003002e0034258802680571754018869e804b)) (q (ReplayFast.packedGroup 1 0x2c03c800b00460014001800d0026002c00a800f022618640088005001600340098015016e010c1b4800f04ea0ab4017800702ba089428781370049) (ReplayFast.packedGroup 0 0xf80550002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478545 : (runProg 6 (evenMask 217) (s2478545,get4 s2478545 0) p2478545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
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
  intro h26 h27 h58 h90 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u62 := (R u58 (R u57 (R u26 Z2953 26) 57) 58)
  have u50 := (R u58 (R u57 (R u26 Z2955 26) 57) 58)
  have u42 := (R u58 (R u57 (R u26 Z2956 26) 57) 58)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1199,Z2685,(R Z3974 u50 50)⟩,⟨(R u71 Z370 71),Z1536,(R u124 (R Z3104 u122 122) 124),(R Z4088 u107 107)⟩,⟨Z690,(R u101 Z1889 101),Z3510,(R Z4164 u127 127)⟩,⟨(R u27 Z922 27),(R u124 Z2268 124),Z3832,(R u27 Z922 27)⟩⟩,⟨⟨(R u65 Z70 65),Z1232,(R u101 Z2742 101),(R Z3994 u115 115)⟩,⟨Z479,(R u27 Z1572 27),(R (R Z3237 u59 59) u61 61),Z4107⟩,⟨Z758,(R u101 Z1939 101),Z3577,Z758⟩,⟨Z1018,Z2366,Z3907,Z1018⟩⟩,⟨⟨Z161,(R u26 Z1406 26),Z2794,(R Z4015 u62 62)⟩,⟨Z546,Z1658,(R Z3314 u127 127),Z4124⟩,⟨Z795,Z2054,Z3652,Z795⟩,⟨(R Z1072 u69 69),Z2444,(R Z3935 u62 62),(R Z1072 u69 69)⟩⟩,⟨⟨(R u71 Z320 71),Z1500,Z2880,Z4067⟩,⟨Z605,Z1791,Z3388,(R Z4143 u107 107)⟩,⟨(R u26 Z875 26),(R (R Z2191 u41 41) u59 59),Z3760,(R u26 Z875 26)⟩,⟨(R u71 Z1161 71),(R (R Z2589 u113 113) u122 122),(R Z3954 u50 50),(R u71 Z1161 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1213,Z2689,(R Z3979 u127 127)⟩,⟨(R u65 Z418 65),(R Z1547 u90 90),(R (R Z3205 u122 122) u125 125),(R Z4093 u115 115)⟩,⟨(R u7 Z707 7),(R u101 Z1896 101),Z3521,(R u7 Z707 7)⟩,⟨Z940,(R u101 Z2304 101),Z3875,Z940⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R u27 (R Z1363 u25 25) 27) u59 59),Z2769,Z4001⟩,⟨(R Z489 u90 90),(R (R Z1604 u91 91) u127 127),Z3274,(R Z4112 u62 62)⟩,⟨Z770,(R u37 (R u7 Z1974 7) 37),Z3591,Z770⟩,⟨Z1022,Z2371,Z3916,Z1022⟩⟩,⟨⟨Z185,(R u124 Z1438 124),Z2798,Z4053⟩,⟨Z572,Z1712,Z3324,(R Z4130 u127 127)⟩,⟨Z802,Z2060,Z3658,Z802⟩,⟨Z1097,Z2461,Z3939,Z1097⟩⟩,⟨⟨(R u71 Z330 71),(R u26 Z1505 26),Z2888,(R Z4071 u107 107)⟩,⟨Z635,Z1841,Z3434,(R Z4148 u115 115)⟩,⟨Z894,Z2223,Z3784,Z894⟩,⟨(R u71 Z1169 71),Z2601,(R Z3959 u127 127),(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1221,(R u124 Z2693 124),Z3986⟩,⟨(R u26 Z443 26),Z1557,(R (R Z3209 u122 122) u125 125),(R Z4099 u62 62)⟩,⟨(R u71 Z736 71),(R u101 (R Z1904 u69 69) 101),Z3564,(R u71 Z736 71)⟩,⟨Z991,Z2333,Z3883,Z991⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1394,Z2783,Z4005⟩,⟨(R u27 Z496 27),Z1628,(R u124 Z3303 124),(R Z4116 u107 107)⟩,⟨Z774,(R u101 (R u71 Z2000 71) 101),Z3614,Z774⟩,⟨(R Z1049 u5 5),Z2375,(R Z3923 u107 107),(R Z1049 u5 5)⟩⟩,⟨⟨Z189,(R (R Z1469 u25 25) u61 61),Z2806,(R Z4057 u107 107)⟩,⟨Z593,Z1753,Z3335,(R (R Z4134 u42 42) u50 50)⟩,⟨Z811,Z2158,Z3668,Z811⟩,⟨Z1121,Z2484,Z3945,Z1121⟩⟩,⟨⟨(R u7 Z339 7),(R u26 Z1512 26),Z2911,Z4075⟩,⟨(R Z649 u69 69),Z1859,Z3445,(R (R Z4153 u50 50) u115 115)⟩,⟨Z909,Z2241,Z3816,Z909⟩,⟨(R u71 Z1175 71),(R (R Z2618 u49 49) u59 59),Z3965,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1226,(R u37 Z2710 37),(R Z3990 u42 42)⟩,⟨Z467,Z1563,(R (R Z3232 u59 59) u61 61),Z4103⟩,⟨(R u71 Z745 71),(R u101 Z1934 101),Z3570,(R u71 Z745 71)⟩,⟨Z996,Z2358,Z3898,Z996⟩⟩,⟨⟨Z157,(R u27 Z1399 27),Z2790,Z4010⟩,⟨(R u27 Z512 27),Z1632,(R u124 Z3307 124),(R Z4120 u50 50)⟩,⟨Z780,Z2028,Z3618,Z780⟩,⟨Z1058,Z2388,(R Z3928 u50 50),Z1058⟩⟩,⟨⟨Z293,(R (R Z1496 u89 89) u125 125),Z2821,Z4061⟩,⟨Z597,Z1761,Z3382,(R (R Z4139 u42 42) u127 127)⟩,⟨(R u65 Z849 65),(R (R Z2166 u105 105) u122 122),Z3746,(R u65 Z849 65)⟩,⟨Z1127,Z2580,Z3950,Z1127⟩⟩,⟨⟨(R u71 Z366 71),Z1529,(R u124 (R u123 Z3086 123) 124),Z4084⟩,⟨Z676,Z1868,Z3469,(R Z4158 u115 115)⟩,⟨(R Z915 u90 90),(R u124 Z2263 124),Z3827,(R Z915 u90 90)⟩,⟨Z1193,Z2654,Z3970,Z1193⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1200,Z2686,(R Z3975 u115 115)⟩,⟨(R u1 Z389 1),Z1541,Z3198,Z4089⟩,⟨Z700,(R u101 Z1891 101),Z3512,(R (R Z4167 u62 62) u127 127)⟩,⟨(R u27 Z926 27),(R u124 Z2269 124),Z3861,(R u27 Z926 27)⟩⟩,⟨⟨(R u65 Z71 65),(R u26 Z1305 26),(R (R Z2748 u113 113) u125 125),Z3995⟩,⟨Z481,Z1577,Z3264,(R Z4108 u50 50)⟩,⟨Z761,(R u37 (R u7 Z1962 7) 37),Z3578,Z761⟩,⟨Z1019,Z2367,Z3908,Z1019⟩⟩,⟨⟨Z179,(R u26 Z1408 26),Z2795,(R Z4016 u127 127)⟩,⟨Z569,(R u37 (R u1 Z1672 1) 37),Z3319,Z4125⟩,⟨Z798,Z2056,Z3653,Z798⟩,⟨(R Z1073 u69 69),Z2456,(R Z3936 u62 62),(R Z1073 u69 69)⟩⟩,⟨⟨(R u71 Z321 71),(R u26 Z1501 26),Z2881,Z4068⟩,⟨(R Z621 u5 5),(R (R Z1817 u107 107) u115 115),Z3397,(R (R Z4145 u62 62) u107 107)⟩,⟨(R u26 Z878 26),(R (R Z2193 u41 41) u59 59),Z3762,(R u26 Z878 26)⟩,⟨(R u71 Z1163 71),(R (R Z2591 u113 113) u122 122),(R Z3955 u115 115),(R u71 Z1163 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1215,(R u124 Z2690 124),Z3980⟩,⟨(R u65 Z424 65),Z1553,(R (R Z3206 u122 122) u125 125),(R Z4094 u115 115)⟩,⟨(R u7 Z713 7),(R u101 Z1898 101),Z3524,(R u7 Z713 7)⟩,⟨(R (R Z969 u91 91) u115 115),(R u101 Z2311 101),Z3880,(R (R Z969 u91 91) u115 115)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R u27 (R Z1364 u25 25) 27) u59 59),(R (R Z2778 u50 50) u62 62),Z4002⟩,⟨(R Z490 u90 90),(R (R Z1605 u91 91) u127 127),Z3284,(R Z4113 u127 127)⟩,⟨Z771,(R u101 (R u71 Z1988 71) 101),Z3596,Z771⟩,⟨Z1025,Z2372,Z3920,Z1025⟩⟩,⟨⟨Z186,(R u124 Z1439 124),Z2799,Z4054⟩,⟨Z584,Z1749,Z3327,(R Z4131 u127 127)⟩,⟨Z803,Z2061,Z3660,Z803⟩,⟨Z1102,Z2475,Z3940,Z1102⟩⟩,⟨⟨(R u71 Z331 71),(R u26 Z1506 26),Z2906,Z4072⟩,⟨Z637,Z1842,Z3436,Z4149⟩,⟨Z897,Z2228,Z3789,Z897⟩,⟨(R u71 Z1171 71),Z2613,Z3960,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1222,(R Z2696 u115 115),Z3987⟩,⟨(R u26 Z452 26),(R u27 Z1558 27),Z3219,(R Z4100 u62 62)⟩,⟨(R u71 Z739 71),(R u37 Z1907 37),Z3566,(R u71 Z739 71)⟩,⟨Z992,Z2344,Z3885,Z992⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u27 (R u26 Z1395 26) 27),Z2784,Z4007⟩,⟨(R u27 Z499 27),Z1629,Z3304,(R Z4117 u107 107)⟩,⟨Z776,Z2011,Z3615,Z776⟩,⟨Z1051,Z2382,(R Z3924 u107 107),Z1051⟩⟩,⟨⟨Z190,(R (R Z1470 u25 25) u61 61),Z2811,Z4058⟩,⟨Z594,Z1755,Z3337,(R (R Z4135 u42 42) u115 115)⟩,⟨(R u1 Z823 1),Z2161,Z3716,(R u1 Z823 1)⟩,⟨Z1123,Z2486,Z3947,Z1123⟩⟩,⟨⟨Z360,Z1514,(R u124 (R u123 Z3083 123) 124),(R Z4077 u62 62)⟩,⟨Z652,Z1862,Z3446,(R Z4154 u50 50)⟩,⟨(R Z911 u90 90),Z2260,Z3823,(R Z911 u90 90)⟩,⟨Z1182,(R Z2619 u59 59),Z3967,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1227,(R u37 Z2716 37),(R Z3991 u107 107)⟩,⟨Z470,(R u27 Z1566 27),(R (R Z3233 u59 59) u61 61),Z4104⟩,⟨(R u71 Z748 71),(R u101 Z1936 101),Z3572,(R u71 Z748 71)⟩,⟨Z1007,Z2361,Z3900,Z1007⟩⟩,⟨⟨Z158,(R u27 Z1400 27),Z2791,(R Z4011 u50 50)⟩,⟨Z520,Z1654,(R u124 Z3308 124),(R Z4121 u50 50)⟩,⟨Z785,Z2029,Z3619,Z785⟩,⟨Z1060,Z2392,(R Z3930 u115 115),Z1060⟩⟩,⟨⟨(R Z296 u69 69),(R Z1497 u125 125),Z2829,(R Z4063 u62 62)⟩,⟨Z598,Z1762,Z3384,(R Z4140 u107 107)⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z2167 u105 105) u122 122),Z3756,(R (R Z859 u89 89) u113 113)⟩,⟨(R u7 Z1137 7),Z2583,(R Z3951 u42 42),(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 Z367 71),Z1530,(R u124 (R u123 Z3087 123) 124),(R Z4085 u42 42)⟩,⟨Z683,Z1869,Z3503,(R (R Z4160 u62 62) u115 115)⟩,⟨(R Z916 u90 90),Z2264,Z3828,(R Z916 u90 90)⟩,⟨Z1195,Z2657,(R Z3971 u42 42),Z1195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1201,(R u124 Z2687 124),Z3976⟩,⟨(R u1 Z398 1),Z1542,Z3200,Z4090⟩,⟨Z701,(R u101 Z1892 101),Z3514,Z701⟩,⟨(R u27 Z932 27),(R Z2271 u107 107),Z3866,(R u27 Z932 27)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u26 (R Z1309 u25 25) 26),Z2753,(R Z3997 u62 62)⟩,⟨Z484,Z1581,Z3272,(R Z4109 u115 115)⟩,⟨Z768,(R u37 (R u7 Z1971 7) 37),Z3579,Z768⟩,⟨Z1020,Z2368,Z3910,Z1020⟩⟩,⟨⟨Z181,Z1411,Z2796,Z4050⟩,⟨Z570,(R u101 (R u65 Z1692 65) 101),Z3321,(R Z4128 u62 62)⟩,⟨Z800,Z2057,Z3654,Z800⟩,⟨Z1076,Z2458,(R Z3937 u127 127),Z1076⟩⟩,⟨⟨(R u71 Z327 71),Z1502,Z2884,Z4069⟩,⟨Z628,Z1818,Z3432,(R (R Z4146 u107 107) u127 127)⟩,⟨(R u26 Z881 26),(R (R Z2194 u41 41) u59 59),Z3763,(R u26 Z881 26)⟩,⟨(R u71 Z1165 71),(R (R Z2592 u113 113) u122 122),Z3956,(R u71 Z1165 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1217,(R u124 Z2691 124),Z3983⟩,⟨(R (R Z436 u89 89) u105 105),(R u27 Z1554 27),(R (R Z3207 u122 122) u125 125),Z4095⟩,⟨(R u7 Z722 7),(R u101 Z1899 101),Z3531,(R u7 Z722 7)⟩,⟨Z970,(R (R Z2325 u105 105) u125 125),Z3881,Z970⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u27 (R Z1365 u25 25) 27) u59 59),Z2780,Z4003⟩,⟨(R Z492 u90 90),Z1606,(R u124 Z3301 124),(R Z4114 u42 42)⟩,⟨Z772,(R u101 (R u71 Z1997 71) 101),Z3610,Z772⟩,⟨Z1028,Z2373,(R Z3921 u42 42),Z1028⟩⟩,⟨⟨Z187,(R u124 Z1440 124),Z2802,Z4055⟩,⟨Z586,Z1750,Z3331,(R (R Z4132 u42 42) u107 107)⟩,⟨Z805,Z2154,Z3663,Z805⟩,⟨Z1109,Z2479,Z3941,Z1109⟩⟩,⟨⟨(R u71 Z332 71),Z1508,Z2907,(R Z4073 u50 50)⟩,⟨Z644,Z1843,Z3437,(R Z4151 u62 62)⟩,⟨Z903,Z2230,Z3791,Z903⟩,⟨(R u71 Z1172 71),(R (R Z2615 u49 49) u59 59),Z3961,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1223,Z2700,Z3988⟩,⟨(R u26 Z454 26),(R u27 Z1560 27),Z3221,(R Z4101 u127 127)⟩,⟨(R u71 Z740 71),(R u101 Z1932 101),Z3568,(R u71 Z740 71)⟩,⟨Z994,(R (R Z2354 u42 42) u62 62),Z3886,Z994⟩⟩,⟨⟨Z141,(R u27 (R u26 Z1396 26) 27),Z2786,(R Z4008 u42 42)⟩,⟨(R u27 Z503 27),Z1630,Z3305,Z4118⟩,⟨Z777,Z2022,Z3616,Z777⟩,⟨Z1054,Z2383,Z3925,Z1054⟩⟩,⟨⟨Z261,(R Z1494 u89 89),Z2813,(R Z4059 u50 50)⟩,⟨Z595,Z1758,Z3339,(R Z4136 u42 42)⟩,⟨(R u65 Z840 65),(R (R Z2164 u105 105) u122 122),Z3722,(R u65 Z840 65)⟩,⟨Z1124,Z2487,Z3948,Z1124⟩⟩,⟨⟨(R u71 Z361 71),(R u26 Z1517 26),(R u124 (R u123 Z3084 123) 124),(R Z4078 u127 127)⟩,⟨Z653,Z1865,Z3455,(R (R Z4156 u50 50) u62 62)⟩,⟨(R Z912 u90 90),(R u124 Z2261 124),Z3825,(R Z912 u90 90)⟩,⟨Z1186,Z2647,Z3968,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1228,(R u101 Z2729 101),Z3992⟩,⟨Z473,Z1569,(R (R Z3234 u59 59) u61 61),(R Z4105 u42 42)⟩,⟨(R u71 Z749 71),(R u101 Z1937 101),Z3574,(R u71 Z749 71)⟩,⟨Z1010,Z2362,Z3901,Z1010⟩⟩,⟨⟨Z159,(R u27 Z1402 27),Z2792,(R Z4012 u115 115)⟩,⟨(R (R Z544 u91 91) u107 107),Z1655,(R u124 Z3309 124),(R Z4122 u115 115)⟩,⟨Z787,Z2049,Z3620,Z787⟩,⟨Z1064,(R (R Z2434 u107 107) u127 127),Z3931,Z1064⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R (R Z1498 u89 89) u125 125),(R (R Z2858 u115 115) u127 127),(R Z4064 u127 127)⟩,⟨Z599,Z1763,Z3385,(R (R Z4141 u50 50) u107 107)⟩,⟨Z864,(R (R Z2168 u105 105) u122 122),Z3758,Z864⟩,⟨(R u7 Z1148 7),Z2586,(R Z3952 u107 107),(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z368 71),Z1534,(R u124 (R u123 Z3088 123) 124),(R Z4086 u42 42)⟩,⟨Z685,(R u37 Z1885 37),Z3506,(R (R Z4161 u115 115) u127 127)⟩,⟨Z917,(R u124 Z2265 124),Z3829,Z917⟩,⟨Z1197,Z2666,(R Z3972 u107 107),Z1197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1210,(R u124 Z2688 124),(R Z3978 u62 62)⟩,⟨(R u65 Z415 65),Z1546,Z3204,(R Z4092 u50 50)⟩,⟨Z702,(R u101 Z1895 101),Z3515,Z702⟩,⟨(R u27 Z935 27),(R u37 Z2291 37),Z3868,(R u27 Z935 27)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u27 Z1358 27),Z2757,(R Z3998 u127 127)⟩,⟨(R Z487 u90 90),Z1582,Z3273,Z4110⟩,⟨Z769,(R u37 (R u7 Z1973 7) 37),Z3589,Z769⟩,⟨Z1021,Z2369,Z3914,Z1021⟩⟩,⟨⟨Z184,Z1437,Z2797,Z4052⟩,⟨Z571,(R u101 (R u65 Z1698 65) 101),Z3322,(R Z4129 u62 62)⟩,⟨Z801,Z2059,Z3656,Z801⟩,⟨Z1089,Z2460,(R Z3938 u127 127),Z1089⟩⟩,⟨⟨(R u71 Z328 71),Z1503,Z2885,(R Z4070 u42 42)⟩,⟨Z631,Z1839,Z3433,(R Z4147 u50 50)⟩,⟨Z891,(R Z2195 u59 59),Z3764,Z891⟩,⟨(R u71 Z1167 71),(R Z2593 u122 122),(R Z3958 u62 62),(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1219,Z2692,Z3984⟩,⟨Z440,Z1555,(R Z3208 u125 125),Z4096⟩,⟨(R u71 Z733 71),(R u101 Z1901 101),Z3563,(R u71 Z733 71)⟩,⟨Z971,Z2329,Z3882,Z971⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R u27 Z1366 27) u59 59),Z2781,Z4004⟩,⟨Z493,Z1627,(R u124 Z3302 124),(R Z4115 u42 42)⟩,⟨Z773,(R u101 (R u71 Z1999 71) 101),Z3613,Z773⟩,⟨(R Z1046 u5 5),Z2374,(R Z3922 u42 42),(R Z1046 u5 5)⟩⟩,⟨⟨Z188,(R (R Z1441 u90 90) u91 91),Z2803,(R Z4056 u42 42)⟩,⟨Z590,Z1752,Z3333,(R Z4133 u42 42)⟩,⟨Z806,Z2156,Z3666,Z806⟩,⟨Z1113,Z2482,Z3944,Z1113⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u26 Z1511 26),Z2910,(R Z4074 u115 115)⟩,⟨(R Z647 u69 69),Z1844,Z3439,(R Z4152 u127 127)⟩,⟨Z906,Z2232,Z3792,Z906⟩,⟨(R u71 Z1174 71),(R (R Z2616 u49 49) u59 59),Z3964,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1225,(R u37 Z2703 37),Z3989⟩,⟨(R u26 Z457 26),Z1562,Z3231,(R Z4102 u127 127)⟩,⟨(R u71 Z742 71),(R u101 Z1933 101),Z3569,(R u71 Z742 71)⟩,⟨Z995,Z2356,Z3896,Z995⟩⟩,⟨⟨Z156,(R u27 (R u26 Z1397 26) 27),Z2788,(R Z4009 u107 107)⟩,⟨(R u27 Z509 27),Z1631,Z3306,Z4119⟩,⟨Z778,Z2025,Z3617,Z778⟩,⟨Z1056,Z2385,Z3926,Z1056⟩⟩,⟨⟨Z287,(R (R Z1495 u89 89) u125 125),Z2817,(R Z4060 u115 115)⟩,⟨Z596,Z1760,Z3341,(R (R Z4138 u42 42) u62 62)⟩,⟨(R u65 Z843 65),(R Z2165 u105 105),Z3724,(R u65 Z843 65)⟩,⟨Z1126,Z2579,Z3949,Z1126⟩⟩,⟨⟨(R u71 Z365 71),Z1528,(R u124 (R u123 Z3085 123) 124),Z4080⟩,⟨Z675,Z1866,Z3456,(R (R Z4157 u50 50) u127 127)⟩,⟨(R Z914 u90 90),Z2262,Z3826,(R Z914 u90 90)⟩,⟨Z1187,Z2653,Z3969,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1229,(R u101 Z2736 101),(R Z3993 u50 50)⟩,⟨Z477,(R u27 Z1571 27),(R Z3236 u59 59),(R Z4106 u107 107)⟩,⟨(R u71 Z751 71),(R u101 Z1938 101),Z3575,(R u71 Z751 71)⟩,⟨Z1013,Z2365,Z3902,Z1013⟩⟩,⟨⟨Z160,(R u26 Z1405 26),Z2793,Z4013⟩,⟨(R (R Z545 u91 91) u107 107),Z1657,Z3310,(R Z4123 u115 115)⟩,⟨Z790,Z2051,Z3651,Z790⟩,⟨Z1067,Z2435,Z3932,Z1067⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z1499 u89 89) u125 125),Z2859,Z4066⟩,⟨Z602,Z1773,Z3386,(R (R Z4142 u107 107) u115 115)⟩,⟨(R u26 Z866 26),(R Z2169 u122 122),Z3759,(R u26 Z866 26)⟩,⟨(R u71 Z1158 71),(R (R Z2588 u113 113) u122 122),Z3953,(R u71 Z1158 71)⟩⟩,⟨⟨(R u71 Z369 71),Z1535,(R u124 Z3095 124),(R Z4087 u107 107)⟩,⟨Z687,(R u37 (R Z1888 u5 5) 37),Z3508,(R Z4163 u62 62)⟩,⟨(R u27 Z919 27),(R u124 Z2266 124),Z3830,(R u27 Z919 27)⟩,⟨Z1198,(R u124 Z2684 124),Z3973,Z1198⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
