import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2442044 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117659019165736) (lf 155653) (lf 155653)) (lf 99517145063557) (lf 125358554259588) (lf 13651140118577370775602)) (node (node (lf 647185) (lf 12885450816) (lf 647185) (lf 647185)) (lf 6936768500368374268044) (lf 12544182333624451366932) (lf 3162383)) (node (node (lf 47832447000599) (lf 15435956326) (lf 47832447000599) (lf 47832447000599)) (lf 8120623157) (lf 139103322218653) (lf 3359063)) (node (lf 6375596055) (lf 103915996946589) (lf 62129454227497) (lf 12885426183))) (node (node (node (lf 2483200005) (lf 15033794604) (lf 2483200005) (lf 2483200005)) (lf 96218610196643) (lf 99135754527527676485877768) (lf 7986667575)) (node (node (lf 11879456909) (lf 917571) (lf 11879456909) (lf 11879456909)) (lf 16040452263) (lf 118761685827734) (lf 3227943)) (node (lf 1253401) (lf 8120508441) (lf 123710025179297) (lf 3359079)) (node (lf 35736342700049) (lf 140200686117051) (lf 1117020816129425608) (lf 16912539772))) (node (node (node (lf 581639) (lf 125356405981236) (lf 581639) (lf 581639)) (lf 92919941079177) (lf 647245) (lf 140203773386943)) (node (node (lf 84672462880915) (lf 1835087) (lf 84672462880915) (lf 84672462880915)) (lf 106114751733905) (lf 123709622509769) (lf 3359035)) (node (lf 972865490711117960) (lf 33539064504365) (lf 59930162520101) (lf 3424627)) (node (lf 123708011454617) (lf 9371806279240076607646) (lf 68726792429645) (lf 125354526933016))) (node (node (node (lf 110512261177481) (lf 12214730806) (lf 110512261177481) (lf 110512261177481)) (lf 58827831877675) (lf 123709085524113) (lf 3293443)) (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (lf 103915996881045) (lf 1810587) (lf 3490121)) (node (lf 51129237069845) (lf 106115557187765) (lf 130857454854342) (lf 3473789)) (node (lf 55528357437477) (lf 581699) (lf 70926084202577) (lf 117658213859356)))) (node (node (node (node (lf 1204357) (lf 11275206696) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 98531217785703672605851654) (lf 2039989)) (node (node (lf 1187975) (lf 117660629778496) (lf 1187975) (lf 1187975)) (lf 8707709974640019669132) (lf 121510330671253) (lf 3293455)) (node (node (lf 84022336846697872777953286) (lf 16643981424) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 3691323417) (lf 15101321431) (lf 3539287)) (node (lf 14966595743) (lf 9298023808194401632412) (lf 66528037642313) (lf 14228185172))) (node (node (node (lf 11074084997) (lf 136350985551916) (lf 11074084997) (lf 11074084997)) (lf 127005338443943) (lf 128106595147913) (lf 16712016089)) (node (node (lf 14026940553) (lf 13422420040) (lf 14026940553) (lf 14026940553)) (lf 35737416605737) (lf 48934106603593) (lf 3522857)) (node (lf 1677893641) (lf 94905178124558541550665754) (lf 1013431976714764496) (lf 3162479)) (node (lf 123705863954589) (lf 140200686117039) (lf 7449976939) (lf 92369177608216))) (node (node (node (lf 1630343) (lf 138550545711156) (lf 1630343) (lf 1630343)) (lf 128104447402121) (lf 6241755205) (lf 140203706269886)) (node (node (lf 46732801122323) (lf 16912449615) (lf 46732801122323) (lf 46732801122323)) (lf 3959857203) (lf 119311441666201) (lf 3408193)) (node (lf 102815008792731) (lf 68723570860077) (lf 13134550210374361710628) (lf 3408249)) (node (lf 2885984291) (lf 8657575997) (lf 16913375460) (lf 138548666662936))) (node (node (node (lf 24740957921293) (lf 105565599039546) (lf 24740957921293) (lf 24740957921293)) (lf 95669055742114) (lf 5839167571) (lf 3449251)) (node (node (lf 117108525703317) (lf 17047404630) (lf 117108525703317) (lf 117108525703317)) (lf 4228309015) (lf 68725718556749) (lf 3260747)) (node (lf 103914386186389) (lf 103916399665325) (lf 1908841) (lf 10200743943)) (node (lf 55528357404677) (lf 55530505183301) (lf 111225898279995991730552880) (lf 136349911810076)))) (node (node (node (node (lf 1335443) (lf 98967589650476) (lf 1335443) (lf 1335443)) (lf 8412526040113556504708) (lf 126458200121478) (lf 1876181)) (node (node (lf 1433735) (lf 12885819456) (lf 1433735) (lf 1433735)) (lf 11879702699) (lf 103367511432038939215151174) (lf 3211543)) (node (node (lf 100615985504407) (lf 17047683192) (lf 100615985504407) (lf 100615985504407)) (lf 4362510361) (lf 123710025162911) (lf 3342687)) (node (lf 12819095703) (lf 35738356244535) (lf 128108608659625) (lf 1835143))) (node (node (node (lf 13221601413) (lf 102266661453876) (lf 13221601413) (lf 13221601413)) (lf 127005875298467) (lf 128106595131529) (lf 2072701)) (node (node (lf 7674638256168252833928) (lf 125357748158536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446957) (lf 48934106505241) (lf 3375413)) (node (lf 119307280507029) (lf 104466222637210) (lf 1013431976446263456) (lf 3342703)) (node (lf 88521223381137) (lf 140200551866551) (lf 62129722712165) (lf 102264782405656))) (node (node (node (lf 84122371432581) (lf 12214362166) (lf 84122371432581) (lf 84122371432581)) (lf 792726454291169416) (lf 647239) (lf 70926889525313)) (node (node (lf 46732801155093) (lf 125358553464916) (lf 46732801155093) (lf 46732801155093)) (lf 3959840787) (lf 123709622493337) (lf 3178821)) (node (lf 12550643867) (lf 68723839311925) (lf 108203214782563847118798918) (lf 3506553)) (node (lf 11208532131) (lf 106115691421857) (lf 62129856897071) (lf 98966515908636))) (node (node (node (lf 86321394720901) (lf 117660227125306) (lf 86321394720901) (lf 86321394720901)) (lf 90671650296583557193433100) (lf 48933972369477) (lf 3547567)) (node (node (lf 99516339626117) (lf 16644833400) (lf 99516339626117) (lf 99516339626117)) (lf 12752183462) (lf 1567320846287601692) (lf 3244369)) (node (lf 6936696433977169445004) (lf 139100906021037) (lf 57731273498665) (lf 11275395112)) (node (lf 95119098552483) (lf 55531042086981) (lf 974931) (lf 98967321215016)))) (node (node (node (node (lf 2483101701) (lf 109962706092076) (lf 2483101701) (lf 2483101701)) (lf 56628540153895) (lf 48933703852101) (lf 8121147479)) (node (node (lf 3288473609) (lf 14227767363) (lf 3288473609) (lf 3288473609)) (lf 11745452199) (lf 122610110881943) (lf 3359011)) (node (lf 118209782210711) (lf 8120606745) (lf 123710025212121) (lf 3424613)) (node (lf 18144022470681) (lf 34638576148511) (lf 136904835899593) (lf 1106032))) (node (node (node (lf 7231862348606289805445) (lf 12080242740) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8486322024707295297670) (lf 8560226109437932765320) (lf 14020102025499227422780)) (node (node (lf 82814444134824463330082835) (lf 138551887888456) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 106114751783081) (lf 66526426865689) (lf 3506485)) (node (lf 720660063086346376) (lf 35738222026805) (lf 6778806307) (lf 3457393)) (node (lf 123705863938193) (lf 140200551833759) (lf 68727060930661) (lf 10201194520))) (node (node (node (lf 110511187370117) (lf 117659958689846) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881915941000) (lf 62127843418185) (lf 3195139)) (node (node (lf 86321931657363) (lf 138552693194836) (lf 86321931657363) (lf 86321931657363)) (lf 29140480991253) (lf 136904298930329) (lf 3342663)) (node (lf 837756402579759250) (lf 33538661785629) (lf 131407277777095) (lf 3375485)) (node (lf 1351717) (lf 869299194305052832) (lf 16040902830) (lf 10469531676))) (node (node (node (lf 85771571798148) (lf 12483166266) (lf 85771571798148) (lf 85771571798148)) (lf 90673421238059478307602444) (lf 51133264076821) (lf 3178765)) (node (node (lf 7822230220957683957892) (lf 15301738596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 104465886920854) (lf 14832803997) (lf 3424597)) (node (lf 8117414155484147122316) (lf 139101174472885) (lf 66527500755017) (lf 12080701492)) (node (lf 125906229436579) (lf 117111478853765) (lf 1007667) (lf 11274838056))))) (node (node (node (node (node (lf 286725) (lf 15033761832) (lf 286725) (lf 286725)) (lf 125906229469349) (lf 1630279) (lf 2072825)) (node (node (lf 647199) (lf 109964048269376) (lf 647199) (lf 647199)) (lf 8707709976289488486564) (lf 12544200348022960848916) (lf 3211535)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 4362526761) (lf 1135030266232471708) (lf 3408215)) (node (lf 10805829787) (lf 139100905971869) (lf 66527500738633) (lf 12886007872))) (node (node (node (lf 4630814725) (lf 125355869110316) (lf 4630814725) (lf 4630814725)) (lf 100616656707747) (lf 99135754527527676485861384) (lf 2039929)) (node (node (lf 14026940557) (lf 16643981379) (lf 14026940557) (lf 14026940557)) (lf 16040583343) (lf 999917878962077846) (lf 3309863)) (node (lf 13745439023113) (lf 1531963) (lf 123710025113761) (lf 3408231)) (node (lf 10625612834976808763408) (lf 106115691372719) (lf 1117020816129425576) (lf 2080775))) (node (node (node (lf 1122439) (lf 126455917625396) (lf 1122439) (lf 1122439)) (lf 128104447402149) (lf 876623) (lf 17114710238)) (node (node (lf 1220629) (lf 15301640271) (lf 1220629) (lf 1220629)) (lf 797232803100295312) (lf 136904298930391) (lf 3440955)) (node (lf 1269787) (lf 33539064504349) (lf 57731139018789) (lf 3473779)) (node (lf 123708011454609) (lf 1581121) (lf 68726792429613) (lf 126454038577176))) (node (node (node (lf 110512261243017) (lf 136351656640566) (lf 110512261243017) (lf 110512261243017)) (lf 96218878664867) (lf 15034097864) (lf 3326211)) (node (node (lf 117110136283283) (lf 14362214486) (lf 117110136283283) (lf 117110136283283)) (lf 12685058197) (lf 1826971) (lf 3162443)) (node (lf 51129237020685) (lf 106115557187757) (lf 130857454854310) (lf 3506557)) (node (lf 55528894308389) (lf 680003) (lf 111225898279995991999184976) (lf 15033663516)))) (node (node (node (node (lf 1335429) (lf 136350717116456) (lf 1335429) (lf 1335429)) (lf 125906229436549) (lf 127008023060679) (lf 2072805)) (node (node (lf 1302673) (lf 15033958464) (lf 1302673) (lf 1302673)) (lf 8707709976289488437388) (lf 14832803989) (lf 3326223)) (node (node (lf 87421443301523) (lf 16912449648) (lf 87421443301523) (lf 87421443301523)) (lf 8120623145) (lf 17114603743) (lf 3277149)) (node (lf 10671579287) (lf 9298010295745849426076) (lf 66528037642281) (lf 14362001415))) (node (node (node (lf 13221568645) (lf 138550008840236) (lf 13221568645) (lf 13221568645)) (lf 127005875314855) (lf 128107132035269) (lf 16712007896)) (node (node (lf 11879587985) (lf 116561655005256) (lf 11879587985) (lf 11879587985)) (lf 26941055115281) (lf 66526426882133) (lf 3440941)) (node (lf 48930482233353) (lf 94905178124558541550600218) (lf 8302034753247350751392) (lf 3244399)) (node (lf 106113677910169) (lf 140200686117023) (lf 7315742763) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 17047126068) (lf 1122313) (lf 1122313)) (lf 97318121808009) (lf 5167947789) (lf 140203706269886)) (node (node (lf 29139004497941) (lf 2080847) (lf 29139004497941) (lf 29139004497941)) (lf 3959873587) (lf 136903762043033) (lf 3440961)) (node (lf 10671595675) (lf 68723570860061) (lf 13134568224772871192612) (lf 3424633)) (node (lf 2886000675) (lf 8657575985) (lf 1957999) (lf 17046896664))) (node (node (node (lf 24740957888517) (lf 109963645616186) (lf 24740957888517) (lf 24740957888517)) (lf 102266259734699) (lf 5704933395) (lf 3482023)) (node (node (lf 99516071190661) (lf 15302656100) (lf 99516071190661) (lf 99516071190661)) (lf 93696104730988573316399126) (lf 51132995575837) (lf 3342667)) (node (lf 121506572181645) (lf 103916399665309) (lf 62129454243941) (lf 10201653272)) (node (lf 55528894275589) (lf 55531042054213) (lf 111225898279994892218925104) (lf 138548935098396)))) (node (node (node (node (lf 89070240841860) (lf 100067101294636) (lf 89070240841860) (lf 89070240841860)) (lf 8412526040113757855876) (lf 1646665) (lf 1876149)) (node (node (lf 1433759) (lf 136352327729216) (lf 1433759) (lf 1433759)) (lf 11879702695) (lf 103367511432038939215151126) (lf 3277079)) (node (node (lf 118208171548823) (lf 17047715964) (lf 118208171548823) (lf 118208171548823)) (lf 8120705077) (lf 140202833862815) (lf 3514795)) (node (lf 14966579351) (lf 35738356244527) (lf 136904835915977) (lf 15301640199))) (node (node (node (lf 11074183301) (lf 105565196386356) (lf 11074183301) (lf 11074183301)) (lf 127005875364007) (lf 128107132035209) (lf 70926889607261)) (node (node (lf 1204243) (lf 126457259802696) (lf 1204243) (lf 1204243)) (lf 62126769446953) (lf 66526426882073) (lf 3391797)) (node (lf 88520954929289) (lf 103366643761306) (lf 1013430876934635680) (lf 3375473)) (node (lf 106113677893785) (lf 140200551866543) (lf 68726792478821) (lf 105563317338136))) (node (node (node (lf 92918464454789) (lf 109963377180726) (lf 92918464454789) (lf 92918464454789)) (lf 1044931881915957412) (lf 778319) (lf 70926621089857)) (node (node (lf 46731190509573) (lf 126458065109076) (lf 46731190509573) (lf 46731190509573)) (lf 1482805) (lf 119311307448473) (lf 3227973)) (node (lf 102815008776339) (lf 35738221912093) (lf 108203214782563847118798886) (lf 3539321)) (node (lf 11476967587) (lf 869299194305052832) (lf 13503521126143666798638) (lf 100066027552796))) (node (node (node (lf 95117487743109) (lf 15033909306) (lf 95117487743109) (lf 95117487743109)) (lf 90673421238059478307651620) (lf 48933972369429) (lf 3178761)) (node (node (lf 117108525670533) (lf 16913268860) (lf 117108525670533) (lf 117108525670533)) (lf 12752183446) (lf 15101305045) (lf 3342673)) (node (lf 8117288054694580748428) (lf 139100906021021) (lf 66528037642343) (lf 11543085063)) (node (lf 99517145063587) (lf 55531042021381) (lf 974899) (lf 100066832859176)))) (node (node (node (node (lf 1409392645) (lf 11543371820) (lf 1409392645) (lf 1409392645)) (lf 56628003266595) (lf 48933703852041) (lf 8121147447)) (node (node (lf 5435957257) (lf 14362001475) (lf 5435957257) (lf 5435957257)) (lf 12819226795) (lf 119311441649815) (lf 3227941)) (node (lf 7895918115861830975622) (lf 4362412057) (lf 123710025212113) (lf 3457381)) (node (lf 35736342749213) (lf 106115691405495) (lf 136904835899561) (lf 16643981319))) (node (node (node (lf 73735) (lf 116560312827956) (lf 73735) (lf 73735)) (lf 1384489) (lf 8560262138234951729288) (lf 14020088513050138345532)) (node (node (lf 10134659219) (lf 17047289928) (lf 10134659219) (lf 10134659219)) (lf 106114751766697) (lf 66526426767385) (lf 3522869)) (node (lf 972865490711134356) (lf 35738222026797) (lf 7181492323) (lf 3482023)) (node (lf 123708011454621) (lf 7084410014100092207262) (lf 62129722662989) (lf 116558433779736))) (node (node (node (lf 110512261111941) (lf 15033876534) (lf 110512261111941) (lf 110512261111941)) (lf 1400875) (lf 62127843385361) (lf 3227907)) (node (node (lf 99516071190675) (lf 17047388244) (lf 99516071190675) (lf 99516071190675)) (lf 4094074917) (lf 136903761928345) (lf 3375433)) (node (lf 1286173) (lf 68723570810925) (lf 131407277777063) (lf 3391869)) (node (lf 55528357404707) (lf 106115624206496) (lf 17047609518) (lf 109961632350236))) (node (node (node (lf 94567664820356) (lf 136351925076026) (lf 94567664820356) (lf 94567664820356)) (lf 103915728511147) (lf 51132995510293) (lf 3195149)) (node (node (lf 1237015) (lf 136354743648356) (lf 1237015) (lf 1237015)) (lf 4362526773) (lf 16980353181) (lf 3473749)) (node (lf 8117414157133615890572) (lf 106115557073053) (lf 66527500754985) (lf 12214255623)) (node (lf 99517413531813) (lf 125907571875973) (lf 811091) (lf 109962437656616))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 125355600674856) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905424130181) (lf 56630687899719) (lf 2040037)) (node (node (lf 647215) (lf 12885549120) (lf 647215) (lf 647215)) (lf 8707655931444491223180) (lf 12544200349672429617172) (lf 3244303)) (node (node (lf 47832446984211) (lf 138553901154406) (lf 47832446984211) (lf 47832446984211)) (lf 4362526745) (lf 1826911) (lf 3473751)) (node (lf 10805829783) (lf 139100905906333) (lf 66527500738601) (lf 13422878792))) (node (node (node (lf 78582687194285503361908741) (lf 126455380754476) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 127004935774371) (lf 128107132035271) (lf 8121147497)) (node (node (lf 10805715081) (lf 16912449603) (lf 10805715081) (lf 10805715081)) (lf 1450033) (lf 122060220711062) (lf 3326247)) (node (lf 1677910037) (lf 94902964506261946789871642) (lf 123709890961617) (lf 3457383)) (node (lf 88521357631641) (lf 106115691372703) (lf 1049465172316979368) (lf 2080903))) (node (node (node (lf 1237127) (lf 12080513076) (lf 1237127) (lf 1237127)) (lf 97318121824393) (lf 1486246156383649858) (lf 17114710206)) (node (node (lf 46730922074131) (lf 917583) (lf 46730922074131) (lf 46730922074131)) (lf 864788446912544912) (lf 123709622509721) (lf 3473723)) (node (lf 32437673631771) (lf 68723570860085) (lf 13134568226422340206660) (lf 3252619)) (node (lf 1335331) (lf 4362592317) (lf 59930162339885) (lf 10201464856))) (node (node (node (lf 7379454313395251101828) (lf 138550679928886) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 102816082665643) (lf 14027391120) (lf 3350935)) (node (node (lf 86321931657349) (lf 136353804124246) (lf 86321931657349) (lf 86321931657349)) (lf 103366241058964) (lf 14899970202) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 106115557187741) (lf 127558852591782) (lf 3539325)) (node (lf 55528088969221) (lf 811075) (lf 111225898279995991999184944) (lf 125354795368476)))) (node (node (node (node (lf 1204359) (lf 138549740404776) (lf 1204359) (lf 1204359)) (lf 8412526040113757855906) (lf 117661167575174) (lf 2072789)) (node (node (lf 1433745) (lf 125357211287616) (lf 1433745) (lf 1433745)) (lf 7449468971) (lf 990910679573102740) (lf 3358995)) (node (node (lf 100615582834835) (lf 2080880) (lf 100615582834835) (lf 100615582834835)) (lf 8120623129) (lf 15101321375) (lf 3211615)) (node (lf 12819095707) (lf 9298023808193998979228) (lf 62129453998121) (lf 14362402902))) (node (node (node (lf 10000375941) (lf 17047060524) (lf 10000375941) (lf 10000375941)) (lf 100617059360931) (lf 114912455598217) (lf 8389615723)) (node (node (lf 14027071633) (lf 117661166649416) (lf 14027071633) (lf 14027071633)) (lf 62125695672361) (lf 48934106603545) (lf 3457325)) (node (lf 88520954929301) (lf 94905178115550791936065562) (lf 1013431976714764448) (lf 3285391)) (node (lf 123705863954585) (lf 105015911309487) (lf 7449960547) (lf 98966247473176))) (node (node (node (lf 40134925950981) (lf 102266795671606) (lf 40134925950981) (lf 40134925950981)) (lf 128104447385737) (lf 6241755149) (lf 70926889590897)) (node (node (lf 46731190542357) (lf 117661971955796) (lf 46731190542357) (lf 46731190542357)) (lf 3691405331) (lf 123709622493385) (lf 3522881)) (node (lf 102814874558611) (lf 35738221977645) (lf 13134568226422339960868) (lf 3449251)) (node (lf 6644129827) (lf 96718788228421268288176160) (lf 62129856929895) (lf 92369446043676))) (node (node (node (lf 42334217805837) (lf 12482895930) (lf 42334217805837) (lf 42334217805837)) (lf 102266259726498) (lf 5839151123) (lf 3490053)) (node (node (lf 117108257235077) (lf 15436873830) (lf 117108257235077) (lf 117108257235077)) (lf 105015642742935) (lf 68725718556701) (lf 3178833)) (node (lf 121508719730837) (lf 139100906021045) (lf 66527500755045) (lf 10470088732)) (node (lf 88253503491431971867082756) (lf 46734143692805) (lf 1007735) (lf 17046929436)))) (node (node (node (node (lf 1089541) (lf 102266124582956) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 44535120453701) (lf 1745077)) (node (node (lf 95668115996806) (lf 138551351017536) (lf 95668115996806) (lf 95668115996806)) (lf 12819243183) (lf 103367511405016791359471638) (lf 3522845)) (node (lf 118209782161559) (lf 3557105689) (lf 17114587351) (lf 3375461)) (node (lf 14966841503) (lf 35738356244511) (lf 136904835915945) (lf 15301927012))) (node (node (node (lf 13221666949) (lf 12080144436) (lf 13221666949) (lf 13221666949)) (lf 8486285992611741450374) (lf 8560262142083443769540) (lf 14020102025499227553884)) (node (node (lf 1543675923) (lf 13422690376) (lf 1543675923) (lf 1543675923)) (lf 97318524526761) (lf 66526426865737) (lf 3424565)) (node (lf 119307817394327) (lf 104466155389082) (lf 6913040483) (lf 3408241)) (node (lf 123705863938201) (lf 140200551866527) (lf 59930565189677) (lf 10201096216))) (node (node (node (lf 110510650499205) (lf 12214460470) (lf 110510650499205) (lf 110510650499205)) (lf 1044928033423917192) (lf 909391) (lf 3162371)) (node (node (lf 46732801187861) (lf 14227996756) (lf 46732801187861) (lf 46732801187861)) (lf 3557187621) (lf 136904298930377) (lf 3211591)) (node (lf 12550660251) (lf 68723839311917) (lf 108203214755541699262988326) (lf 3187075)) (node (lf 11476983971) (lf 106115624304816) (lf 13503516619794991923246) (lf 102265050841116))) (node (node (node (lf 95118293082253) (lf 125356808634426) (lf 95118293082253) (lf 95118293082253)) (lf 90673421238059478307651596) (lf 51132995624981) (lf 3293449)) (node (node (lf 117110136348821) (lf 2080992) (lf 117110136348821) (lf 117110136348821)) (lf 12282282134) (lf 16980386013) (lf 3375445)) (node (lf 8117414157133615939732) (lf 106115557138605) (lf 62129454243913) (lf 11543830572)) (node (lf 125905424130211) (lf 97926090784102505085681668) (lf 1007715) (lf 102265856147496)))) (node (node (node (node (lf 2483134469) (lf 116559775957036) (lf 2483134469) (lf 2483134469)) (lf 56628540203047) (lf 99135754527527676485877828) (lf 7986798679)) (node (node (lf 9731940489) (lf 1835075) (lf 9731940489) (lf 9731940489)) (lf 16040452267) (lf 122060287959238) (lf 3309861)) (node (lf 7896026205551489900678) (lf 8120705065) (lf 123710025212065) (lf 3506533)) (node (lf 35736342749209) (lf 106115691405487) (lf 128108474212521) (lf 16644104312))) (node (node (node (lf 188423) (lf 117659824472116) (lf 188423) (lf 188423)) (lf 89464347790445215167578120) (lf 8560262142083443769480) (lf 14020102025498287898684)) (node (node (lf 10403094675) (lf 14227767375) (lf 10403094675) (lf 10403094675)) (lf 97318390276241) (lf 123709622509781) (lf 3359031)) (node (lf 972861642219094152) (lf 35738222026781) (lf 6913024035) (lf 3359091)) (node (lf 106113677861009) (lf 9371810785588751483038) (lf 62129722662957) (lf 117657945423896))) (node (node (node (lf 92919001391241) (lf 125356540198966) (lf 92919001391241) (lf 92919001391241)) (lf 32438747504683) (lf 12396576851988690042896) (lf 3252619)) (node (node (lf 117108257235091) (lf 15034138710) (lf 117108257235091) (lf 117108257235091)) (lf 3557072917) (lf 9150562459341049888920) (lf 3408201)) (node (lf 18143888236557) (lf 68723570810909) (lf 128108608413863) (lf 3416479)) (node (lf 55528894275619) (lf 106115489988768) (lf 62129856946257) (lf 10469629980))) (node (node (node (lf 94568470126724) (lf 138550948364346) (lf 94568470126724) (lf 94568470126724)) (lf 95119232770189) (lf 12544200349672429731908) (lf 3244301)) (node (node (lf 30238247673875) (lf 138553766936676) (lf 30238247673875) (lf 30238247673875)) (lf 3691421737) (lf 139103322218709) (lf 3490133)) (node (lf 1302559) (lf 139101174472877) (lf 66528037642341) (lf 12214919222)) (node (lf 95119098552453) (lf 125358554284229) (lf 811059) (lf 11274936360))))) (node (node (node (node (node (lf 1106053) (lf 126455112319016) (lf 1106053) (lf 1106053)) (lf 99517413499013) (lf 98530627489893313900199942) (lf 2040021)) (node (node (lf 9961593105864873607174) (lf 116561118134336) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8707709976289488486540) (lf 121510599237829) (lf 3260687)) (node (node (lf 47832447049751) (lf 17047535718) (lf 47832447049751) (lf 47832447049751)) (lf 8120705079) (lf 192420910841886) (lf 3490135)) (node (lf 12819112095) (lf 9298023808194401697964) (lf 57731139051561) (lf 14227767303))) (node (node (node (lf 10000343173) (lf 11543642156) (lf 10000343173) (lf 10000343173)) (lf 100617059377319) (lf 119310502125705) (lf 13872528070710259417176)) (node (node (lf 11879456905) (lf 2080835) (lf 11879456905) (lf 11879456905)) (lf 62126769446959) (lf 1777753) (lf 3408169)) (node (lf 2214797333) (lf 94905178124558541550665770) (lf 123709890896033) (lf 3506535)) (node (lf 106113677910173) (lf 140200686117047) (lf 1117020815994978472) (lf 85772107743256))) (node (node (node (lf 1368199) (lf 136351522422836) (lf 1368199) (lf 1368199)) (lf 128104984289447) (lf 5436448837) (lf 17114579134)) (node (node (lf 46731190509587) (lf 16643981391) (lf 46731190509587) (lf 46731190509587)) (lf 3691421747) (lf 136903762043081) (lf 3350935)) (node (lf 32437539397651) (lf 33539064438813) (lf 13134568226422340206628) (lf 3375481)) (node (lf 2617548835) (lf 4362592289) (lf 68726792233005) (lf 136349643374616))) (node (node (node (lf 1155085) (lf 17047142454) (lf 1155085) (lf 1155085)) (lf 102815948431523) (lf 15034097808) (lf 3416479)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 1810525) (lf 3244363)) (node (lf 85837127663781805736230924) (lf 139101174472891) (lf 130857387475110) (lf 3383707)) (node (lf 55528894341157) (lf 1613893) (lf 111225344864161882050265136) (lf 10469900316)))) (node (node (node (node (lf 1335431) (lf 17047027752) (lf 1335431) (lf 1335431)) (lf 8412490009117514285188) (lf 126457260597382) (lf 2072757)) (node (node (lf 1302663) (lf 126456722931776) (lf 1302663) (lf 1302663)) (lf 7449468967) (lf 1761367) (lf 3522835)) (node (node (lf 118207768879251) (lf 138555109113976) (lf 118207768879251) (lf 118207768879251)) (lf 4362510377) (lf 140202833862871) (lf 3318163)) (node (lf 14966579355) (lf 1564735) (lf 128108608659657) (lf 1835015))) (node (node (node (lf 11074117765) (lf 100067638165556) (lf 11074117765) (lf 11074117765)) (lf 127005338427555) (lf 128107668906181) (lf 8389615675)) (node (node (lf 14027202705) (lf 15034024008) (lf 14027202705) (lf 14027202705)) (lf 35737416605713) (lf 66526426882121) (lf 3522861)) (node (lf 84122774184073) (lf 104466222637226) (lf 1013431976714698912) (lf 3309935)) (node (lf 123708011454623) (lf 105015911309471) (lf 1941613) (lf 100065759117336))) (node (node (node (lf 79790579942186610048679940) (lf 105565330604086) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 128104984289417) (lf 663631) (lf 70926889590849)) (node (node (lf 46730922074117) (lf 15034122324) (lf 46730922074117) (lf 46730922074117)) (lf 3959840803) (lf 136904298930389) (lf 3547567)) (node (lf 10537361555) (lf 35738221977629) (lf 1892455) (lf 3473785)) (node (lf 87650737709102135901454371) (lf 106115691421873) (lf 62129856929839) (lf 94568469331996))) (node (node (node (lf 9887797112474236461060) (lf 116560715481146) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1417261) (lf 1744981) (lf 3514795)) (node (node (lf 117110136316053) (lf 1835120) (lf 117110136316053) (lf 117110136316053)) (lf 104465886920854) (lf 68725718491165) (lf 3211601)) (node (lf 121508719730829) (lf 103916399599773) (lf 57731273498697) (lf 11274616839)) (node (lf 88255274378863047984037892) (lf 55530236715013) (lf 974947) (lf 94569274638376)))) (node (node (node (node (lf 872488965) (lf 105564659515436) (lf 872488965) (lf 872488965)) (lf 30239321546787) (lf 48933166964805) (lf 8121147495)) (node (node (lf 1187857) (lf 17047224384) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 103367511432038389123694614) (lf 3277089)) (node (lf 118209782145171) (lf 8120606761) (lf 17114587295) (lf 3391845)) (node (lf 1318945) (lf 34638576148527) (lf 128108608430249) (lf 917511))) (node (node (node (lf 13221798021) (lf 109963242962996) (lf 13221798021) (lf 13221798021)) (lf 8486322024707362447494) (lf 7969930299079227113608) (lf 14020102025499227553852)) (node (node (lf 1812111379) (lf 136352864600136) (lf 1812111379) (lf 1812111379)) (lf 106114751783085) (lf 48933972287513) (lf 3473717)) (node (lf 119307280507017) (lf 1548349) (lf 7181475939) (lf 3441009)) (node (lf 106113677893777) (lf 140200551833775) (lf 68726792478765) (lf 109961363914776))) (node (node (node (lf 92919001325701) (lf 116560447045686) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957384) (lf 1712209) (lf 3187075)) (node (node (lf 46732801122309) (lf 136353669906516) (lf 46732801122309) (lf 46732801122309)) (lf 3557187605) (lf 123709622395033) (lf 3227975)) (node (lf 12550627475) (lf 68723839311901) (lf 108203214782563847118569510) (lf 3219847)) (node (lf 93469629776035) (lf 106115624304800) (lf 140203773452463) (lf 105563585773596))) (node (node (node (lf 95118293049477) (lf 126456320278586) (lf 95118293049477) (lf 95118293049477)) (lf 90673421238057828838834188) (lf 46734814781461) (lf 3326217)) (node (node (lf 7822122132367603810436) (lf 126459138850916) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 104465886920854) (lf 15101304989) (lf 3391829)) (node (lf 8117414157133615939724) (lf 106115557138589) (lf 62129454243881) (lf 12080021511)) (node (lf 99517413499043) (lf 97926681079912863791333380) (lf 1007699) (lf 105564391079976)))) (node (node (node (node (lf 4630618117) (lf 117659287601196) (lf 4630618117) (lf 4630618117)) (lf 88858040197222780681601030) (lf 99135754527523827993837576) (lf 7986798647)) (node (node (lf 10805715085) (lf 15301640259) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 122060287959190) (lf 3211559)) (node (lf 7896026205551422750854) (lf 8120705049) (lf 123710025179345) (lf 3539301)) (node (lf 35736342732817) (lf 106115691405471) (lf 136904835670185) (lf 16912449543))) (node (node (node (lf 319495) (lf 15033860148) (lf 319495) (lf 319495)) (lf 97318121824421) (lf 8560262142083443753096) (lf 139104060407996)) (node (node (lf 10403111059) (lf 14362001487) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 119311441764505) (lf 3408183)) (node (lf 972865490711134344) (lf 68723839311931) (lf 1876069) (lf 3391859)) (node (lf 123705863905425) (lf 9371810785588483047582) (lf 68727060930605) (lf 15033630744))) (node (node (node (lf 110511187435657) (lf 126456051843126) (lf 110511187435657) (lf 110511187435657)) (lf 32438613270563) (lf 12396716465226540220432) (lf 3285391)) (node (node (lf 99516339626131) (lf 125358687682646) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 1827037) (lf 3457353)) (node (lf 15944730714125) (lf 68723570745373) (lf 131407143297191) (lf 3441021)) (node (lf 29140078370853) (lf 565315) (lf 62129856913489) (lf 116558702215196))) (node (node (node (lf 139271) (lf 17047175226) (lf 139271) (lf 139271)) (lf 130303739125901) (lf 12544200349672429731860) (lf 3326221)) (node (node (lf 47830433718291) (lf 17047519332) (lf 47830433718291) (lf 47830433718291)) (lf 3691421721) (lf 123709890928797) (lf 3539285)) (node (lf 4228112411) (lf 139101174472861) (lf 62129454227529) (lf 12483354682)) (node (lf 125905692598437) (lf 125357748953220) (lf 679987) (lf 116559507521576))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x245617d83050f59 0x1df43c183070f39 0xbec1838846922f 0x15f42b689009233) (w 0x23dc2b988f89237 0x12bc457491b9236 0x74c134491d91ba 0x21bc1f5847c923f)) (q (w 0x4a490c86b10ea 0x252491c1f30402 0x1aca492c1b90352 0x1d22359c7490eba) (w 0x24a63ad89278eba 0x1ad2495c62f0c6d 0x1d14373492d8cd2 0x24be00284450cb6))) (q (q (w 0x1b32498c75d0ded 0x1cec38d46cd8ce2 0x196a49ac6b71267 0x1a0a32ec0050cba) (w 0x1404386590eae 0x1ac0a38145126f 0x83a0b3c16702ca 0x1af249cc0090022)) (q (w 0x1d9c39046bd8ece 0x154c49ec7151277 0x78410c8547127f 0x1d6a4a0c61f0a6a) (w 0x1b2636489438eba 0xa2c14381d304d9 0x19be33786fc928b 0x12024a3c92d0ebd)))) (q (q (q (w 0x70c04a494987ce 0x6dc04a494b835e 0x253e0ea8238929b 0x2524a8c05d0f6d) (w 0x1a2a4a9c1ab037a 0x1802332c0870cca 0x6fc04a468b8e7a 0x255e0ec825892ab)) (q (w 0x1d624acc4ed0c71 0x18e439e895b8ece 0x19c435d495d8c02 0x258625988ac92bf) (w 0x1d1a4b1c2a30bb5 0x158a4b2c5531276 0x1d343a549678b22 0x25ae08682f292d3))) (q (q (w 0x46a4b6c9430e69 0x25be17882f50322 0x1b924b8c1930c8d 0x21c22286830eae) (w 0x25d63b3873292e7 0x25de2ce820304a9 0x23924bcc1c111e1 0x23624bdc4db0992)) (q (w 0x200a4bec60f0c2a 0x4fa4bfc7f70382 0x23aa4c0c4d70382 0x4a4c1c88d0382) (w 0x1d3438c49858efe 0x152c355c6ab0e33 0x1e14491498784f2 0x26263c480949247))))) (q (q (q (q (w 0x262e26d84d311ad 0x208a4c6c4d711e1 0x24c43a4498f83f6 0x134c06e813c9323) (w 0xaec0fd82509327 0x265e07180c0932b 0x18ea4ccc40b0ac9 0x26761ae899b89da)) (q (w 0x12ac4cfc4690901 0x268e200843a9343 0x170c13c86ab0a99 0x95c0e882108d57) (w 0x1d7438b49a584b2 0x2524d4c735134f 0x249c38b49ab8572 0x1ab639d86ac8e2f))) (q (q (w 0x19c434a49278ec2 0xae411382568ce3 0x26b611182f48d2b 0xa544d7c1870129) (w 0x26ce38987629363 0x26d611383a305ed 0x26de38d873b0df5 0x15221cfc39f0129)) (q (w 0xe9c32249b9926a 0x70426c813e9377 0x26fe39d8760937b 0x249e13c89270c6d) (w 0x18e24e0c4db0c55 0x24f42aa49c38c5e 0x271e1118012938b 0x21124e4c40b0941)))) (q (q (q (w 0x1d2431349cb8ca6 0x191a4e7c667139b 0x13543df49d18312 0x2756115825493a7) (w 0x9524ebc3b905e5 0xa6c04a49d983ea 0x271e06c89c693b7 0x20aa4eec50b0a59)) (q (w 0xa0a4efc34d06a2 0x167c31549e184ce 0x89c04a49e389b6 0x279e1cd82f293cb) (w 0x962390c9750e41 0x2524bac25703a2 0xf5c4f4c3a90756 0x1f440da883e93d7))) (q (q (w 0x27be0da888a93db 0x1f224f8c38f0799 0xeb417749f38c1e 0xec417949f5844e) (w 0x27e6307890e93ef 0x276a4fdc2b50129 0x276e1988333030e 0xe7419749fd8306)) (q (w 0xe741cf49ff84ca 0x28061338332873f 0x942501c50f0a59 0x52404a4a0583e2) (w 0x28262878646940f 0x252505c64d11dd 0x189a506c3b3076a 0xaec1ee4a0f8ad2)))))) (q (q (q (q (q (w 0x61c32388f49423 0x1202509c1ad0312 0x2082333c6670dee 0x21f250ac8f306aa) (w 0x6cc4f74a178676 0x274e4e9862a93df 0xcba50cc5130c8d 0xda41984a1b875a)) (q (w 0xb2c1c88328943b 0x1b963728444943f 0x286a503c265140d 0xebc1984a1b84ca) (w 0xebe50d80950292 0xf7250dc267065d 0xaec5024a218382 0x28963a686f89447))) (q (q (w 0xa5c12b4a278ebe 0x78c47d4a298542 0x69404a4a2b908e 0x1072516c1b1034b) (w 0x124a517c41f0136 0x16b42a24a3188d2 0x251c31b45a98b52 0x16b6164834505be)) (q (w 0x28ce20885970819 0x151a51ac7570cb1 0x4544e44a378a6a 0x195c37184449473) (w 0x2ac14b80948caf 0x28ee1d386468dc7 0x10ea51ec64d0fcd 0x159251fc05907f2)))) (q (q (q (w 0x256c3604a418456 0x290e088809492b7 0x127a522c5090939 0x2ac04a4a478226) (w 0x18da0c4c1891493 0x15f42dc86271252 0x6f416083da9497 0x8340058212949b)) (q (w 0x84e1cd8330841b 0x18da527c7670e01 0x294e2a38a518bea 0x253252ac59104a5) (w 0xdec1ea83dd0756 0x102c2c78564929b 0x296608a82f494af 0x151a0d6c1ad12a9))) (q (q (w 0x1c6c4aac63b0bea 0x1adc334866b0ebe 0x197c37446698d6a 0x88c178465f888a) (w 0x1ad609982508cd7 0x1ba60a1825b0659 0x241a52dc0d10901 0x4541794a5d8c2e)) (q (w 0x29861f5899e94bf 0x298e29a85bd0a8d 0x29961f5857f0a99 0x1512533c1150941) (w 0x194c4864a698a6a 0x29b6373844494d7 0xbd2537c61b10cd 0x264423f4a71822e))))) (q (q (q (q (w 0x29ce11582f09323 0x1a0253ac29104d5 0x29de04386ed0eaa 0x21a53cc93505bd) (w 0xc4444b46838d06 0x29f62dc863694f7 0x151438dc9bf0e35 0x25253fc637137f)) (q (w 0x1552540c2bf056e 0x16e447f4a83880a 0x2a1e111896e950b 0x18dc544c96d0bd5) (w 0x166c542890c9517 0x2a36513847e950b 0xfac5344a8f8c76 0x2a4610a82f494d3))) (q (q (w 0x18aa549c5f708fd 0x14f44974a9589aa 0x18c21d4a978a76 0x2a6e26d859f1533) (w 0x120454ec9b70a89 0x2a7e23484a907d6 0x17f431d871b0a8d 0xddc1724aa18bf2)) (q (w 0x2a9619f892a9547 0x26ba4e1c3451385 0x26be17a82f3053e 0x225a375c6eb0889) (w 0x18844334aa786a2 0x187c4334aa991d2 0x18c21f4aab920e 0x1cda556c4db0b3e)))) (q (q (q (w 0x95a557c74b0e9a 0x2ace1158ab180c6 0x4fc0a080bb023d 0x18642be8626956b) (w 0x2ae6180884e956f 0x12369c7450da5 0x5ea32ac7550caa 0x1eca55dc0750362)) (q (w 0x2af618c825900c6 0x2afe164834505bd 0x75a560c06104ad 0xb5c2404ac384ce) (w 0x19344484ac58bfe 0x2b261158a56958f 0x2b2e1d384df0c8d 0x2b2c566c30110b5))) (q (q (w 0x175c2b14acf9116 0x16fc47c4ad18452 0x11a424a4ad38b86 0x2b5e160809495ab) (w 0x189c16e85f108fd 0x1be43ad875d0e92 0x11f256cc75f0e9a 0x1d7c37b86390bee)) (q (w 0x1d2c3a4874d0eba 0x1bf44d9863c95b7 0x26ce1b283308dfb 0x16243e18ac90f6d) (w 0x11a431387bd0ae6 0x17bc3134ac98be2 0x151a56ec57d0a8e 0x4e2312c5ef0c4a))))))) (q (q (q (q (q (q (w 0x223a56fc0450086 0x5b456f4ae18af2 0xea41d5838b012a 0x2b7e1ed83dd0742) (w 0x2b7c571c05d0161 0xf741d0838b02de 0x18c416981c107b6 0x114021813e82df)) (q (w 0x14c4289809515cb 0x2ba6180877c95cf 0x191a575ca4f0e8d 0x14645748aed93d2) (w 0x5bc16082b915ce 0x2b3c1378ab90382 0x2ba618087ae82df 0x2520b7c31902de))) (q (q (w 0x18c4c080450226 0x149c56f84650572 0xe840b6838a95bf 0x17452683dd0282) (w 0x14942938adf0582 0x22c02e8ab495bf 0x2b7c55c8ae515da 0x149c137863105a6)) (q (w 0x2ba455c851b0a4a 0x5be567831902de 0x223c55ac22b14b1 0x2b7e30c86171112) (w 0x18c572c115027d 0x143c08a849e95d3 0x129c255888915db 0x2bc6230853095df)))) (q (q (q (w 0x95c0d68641058a 0x18c26b8ad10ac6 0x223c441822b14e6 0x189c2b485730b12) (w 0x18f43ad875d0e92 0x9bc448864d0b7e 0xee404a4af38f06 0x139c5794af5876e)) (q (w 0x13145764af395de 0x2bcc30c888915ef 0x146c28c8ae695e7 0x29341ed82b90c8e) (w 0x2bce57981c1074e 0xf6c57cc2c11355 0xe9c323851d0a26 0x5bc57987b30ed6))) (q (q (w 0x5be567831906b6 0x2b2e18c8acb0f65 0x3e419a800b04d1 0x5b405d838b09c2) (w 0x2b9c0538141027e 0x191428d8519052e 0x7041eb83db0c8e 0x18c41698519874e)) (q (w 0x1fda573c26f08de 0x2b2c5738af3862e 0x237a565c16f159e 0xc5c3f94acf8956) (w 0x146c3234ae78602 0x5bc5658ae68a37 0xe941d1809482df 0x4fc02f82f31597))))) (q (q (q (q (w 0x7045738afb822a 0x4544334afd89ae 0x2bf418080631302 0x2bf60b787a502de) (w 0xf5c1ee81911355 0x1584150856495ff 0x201c2018111012a 0x18c02f849515ce)) (q (w 0x30c09d814101f6 0x189c23f85690ae6 0x186423484ab062e 0x135c3d28afd11d2) (w 0x1d9c380816f0382 0x1d6c3ae87490eb2 0x18f43af874d0df2 0x139c1ad864d0b7e))) (q (q (w 0x5bc18c87cb112e 0x2bf607d84928e03 0x23d2580c063027d 0x252380c16f0e02) (w 0x10342b24b038322 0x1fec3c288530456 0x189c18085690b12 0x123c30c84ab062e)) (q (w 0x18f43ad875d0e92 0x2c161ad864d0b7e 0x1d2431385891175 0x16fc31e875b0eba) (w 0xbd2583c35b0c9a 0xc5c4078b098456 0x1f2c4748867022a 0x2c145838b0b8c36)))) (q (q (q (w 0x2c1e25a88ba960b 0x16244594b05960a 0x2c1c3134b0d8ae6 0x1c045828a5d161a) (w 0x18f43ad875d0e92 0xd6c273864d0b7e 0x5bc486816f0632 0x1c0601980f882df)) (q (w 0x2c160d981c10a05 0x2792583c10d0271 0x2c3617982f10222 0x11fa4e7c9cf0eb5) (w 0x11fa587c5ff05ae 0x43c24f4b1188d2 0x17ec23b85489627 0x2c56205849c88ef))) (q (q (w 0x193458bc30110c1 0xd8c1d083d89633 0xc0418c87ae9637 0x2c7e03a8170963b) (w 0x2c8630c861b10b1 0x2372503ca07050d 0x12e43df4b238956 0xa042cb894e964b)) (q (w 0x2c9e0f889751446 0x11bc594cb0507b9 0x11bc281837b0c62 0xaec5734b2b8c62) (w 0x1cb43434b2b9656 0x20845958ab88d0f 0x14c2396cb1d02de 0x135c582846109be)))))) (q (q (q (q (q (w 0x2cb620584a29657 0x2cbe27389c310fd 0x2602598c9290c71 0x288a599c0450086) (w 0xf4c0098b27053e 0xaec1bd816b01ca 0x17241424b2780c6 0x16742cb82390532)) (q (w 0x7f4016825904a2 0x2ec59380f90016 0xaec03181411302 0x2c141698ae71666) (w 0x2606318846f09ae 0x2604593c3011025 0x2cce1d08a089303 0x2ae439689811639))) (q (q (w 0x12d4457498182de 0x2cde2c48860966b 0x2c141b18a1115cd 0x2b62508c63108de) (w 0x1f4c06a82df166e 0x1d9436786bb09ee 0x213416483451386 0xc0442984b51422)) (q (w 0x1cb44c084e71572 0x1474323472d963a 0xd741a287d48a3b 0x2c9c58c872c9303) (w 0x29cc447472d82de 0x2c6613380129423 0x189a1d7c36f075d 0x23e2593c6170ae6)))) (q (q (q (w 0xe9c47a4b3983c6 0x2b2c0db83dc9677 0xdec39683d506f6 0x2ca43b54b3d9116) (w 0x11bc3188319167a 0x1f02594c88b06f6 0xf5a59ec7a903c6 0x1dc43d48acb160a)) (q (w 0xaec15f8319062e 0x18c4445837b1652 0x18d2594c72d08de 0x18c0a04b3f9252) (w 0x2d0e57a88969683 0x2ca25a2c7830e5a 0x1e945654b2989ee 0x4542514b47874e))) (q (q (w 0xc6418b87a89693 0x2d361d888969697 0x1d245074b4f8e5a 0x1d6c0ff875d04b2) (w 0x193452589c3111a 0x1741de8aef1122 0xd74273808d0116 0x2d3c434862f0fae)) (q (w 0x11bc594850315be 0x1cb45a1872d0c62 0xedc44b43bd8f06 0x2bca507c783035a) (w 0xef618c87b3077a 0xef61de82bd1689 0x2bca577cb4d10d1 0x45444443bd877a))))) (q (q (q (q (w 0x2d1625384ab027e 0x4c039851b15c5 0xbcc178810d0446 0x18e228dc783112e) (w 0xef428d4b4f951a 0x18c42378b290a06 0xef43c18b0d0e5a 0x6fc586451b8e5a)) (q (w 0x140c18c87b30a36 0xef43c1863108de 0x176228dc72d1652 0x146c5794b518542) (w 0x2d4e15e8b0c8a37 0x146c39683bd0f06 0x146e287864a877b 0x1eca1dec3bd15e5))) (q (q (w 0xef61de8b558632 0xb7a5abc64d1219 0x35425a858915b2 0x21fc3f688bb0592) (w 0x1d9436786bb121a 0x2cac5ab8b2f16b3 0x18c4237850309ce 0x2cae1cd8981074e)) (q (w 0x1c02180f90271 0x2b2a597c00d008a 0x18c45828b2f1656 0x3e2595c2d308de) (w 0xc5c4074b5b806a 0x2c1459583da96bb 0x1f2a595c63108de 0x2d861d38b5f8632)))) (q (q (q (w 0x140c5af851d07b5 0x2cac5b0863108de 0x11402382f88a3b 0xbc4113894a9657) (w 0x25450c8b5c96c3 0x2c1415f8b47165e 0x140c28e82bb056e 0x140e169846f0c62)) (q (w 0x1ef250cc11905e5 0x2d2a582c4ab0972 0xef428e82bb0a06 0x20b21dec72d1652) (w 0x11bc16988210a32 0x193441345038c62 0x140c18c87aa8a33 0x5bc39683bd102e))) (q (q (w 0xef60a8817682df 0x52406c810b0181 0x99413380950026 0xdbc145828300ee) (w 0x140e1b7828b00ea 0x2c6213fc27f065d 0x2aec14380d901ca 0x5da28ec36f00ea)) (q (w 0xcba396c36f140e 0x140c28e872d04fa 0x1d9c345427d86de 0x14760a683308a07) (w 0x2ae213fc36f04fd 0x9fc1de468b969a 0x1e0c0b7868b04fa 0x2644593427d86de)))))))) (q (q (q (q (q (q (q (w 0x22245a2888f08d2 0xbc408a805d0456 0x1fdc5a682f3161a 0x1f5c27680d5062e) (w 0x2ae43c1889104fa 0x9fe56d862684fb 0x6fc0d683ad1619 0x9f418b87f71116)) (q (w 0x9f65638ab90f06 0x76414280751685 0x18dc55f825b0b5e 0x1b043af86bb064e) (w 0x1d4c3b3874d0d9e 0xb243c187470e96 0x1cb61c783450c5e 0x2af41158ae11105))) (q (q (w 0x15a418b87f704a6 0x220c26b813a9323 0x4c2c1810d01b2 0x7fc0fe81f1111a) (w 0xc5c3fb87831322 0x196c0e68004940f 0x32423a87450c02 0x111439686e701ae)) (q (w 0x1e041c783270b56 0x1b0416488851102 0x18dc3a387670e7a 0x1d343af863909d2) (w 0x73631783450e96 0x11160b986e90509 0x111232dc7831619 0x942373c07701ca)))) (q (q (q (w 0x1d402e8445138e 0x2afc0ec86e70cb6 0xb2455c878302de 0x9f443483450c5e) (w 0x2a5c50844458b5e 0x35c06484750c02 0x18dc27481cd088a 0x1cf43af86bb0c72)) (q (w 0x1d9c3a686cf0d82 0x189c3a3874b0ea6 0x1e044458adf140e 0xb2455c88851102) (w 0x9f443483450c5e 0x2b620e6c3170fee 0x1aec55f81d91322 0x3544e187650d9e))) (q (q (w 0x734222c7d709da 0x73613e88691572 0x12d45a280631105 0x2ae418b87f7039a) (w 0x11164f78444839b 0x4541138a0f05ed 0x12ac4458889035a 0x73418b87f7088a)) (q (w 0x9f44348ab90f06 0xcc20e6cb55158e 0x17f42a3427d82a2 0x196e3af863a888b) (w 0xc5c3fb82bd1685 0x1b9e0e68ab90f06 0x1ecc18b8b530fed 0x2ae43c186e70632))))) (q (q (q (q (w 0x2ac4d841cd839a 0x1b063b386c08dcf 0x1ba62c2858b11f1 0xf72396c05d1445) (w 0x94239ec1cd06f6 0x1964002499180a6 0x1451a86908cb3 0x1a1e34380868d23)) (q (w 0x124a4d8c40b1531 0x15824e3c4690202 0x255c16f45618816 0x255e3138b0f0ad2) (w 0xf4c1cd83a110cd 0x281e0e683630602 0x1fb4507c3a707b5 0x214a508c3010fa6))) (q (q (w 0x17c44ab8063166e 0x1be455f847f15b2 0x1b3c3a687490d76 0x1d6c3b2875f0eba) (w 0x2b9c58e884d1386 0x18c5ac4a358602 0x1be423f85f112ae 0x1b3c3a687490d76)) (q (w 0x1d6c3b2875f0eba 0x260443f8b5d1386 0x255e54986388eb7 0x1d343ae875f0dee) (w 0x2d3a37bc74b0e92 0x1d6a3a5c5ed0be2 0x1d6e4c08a35141e 0x150c3e08ac90f89)))) (q (q (q (w 0x1be455f847f090a 0x1d7c367874d0d76 0x2d2c3d889c30eca 0x1bdc3a586270eb6) (w 0x284427680d5146a 0x154a2a1c3191302 0x280c43346bb8a6a 0x1bde180885b10b2)) (q (w 0x1be64748ae91175 0x1be23a5c4610129 0x12ac25a84a7141e 0x200457d87fa8df3) (w 0x129c18b86f70df2 0x2d7a37bc4ab096a 0x150c37b8b1d141e 0x7340b7873d140e))) (q (q (w 0x150e14e8268839b 0x8e237bcb23119d 0x11c11a4239808e 0x8de0238236846b) (w 0x47237cc299129d 0x11408f411d808a 0x46e022811a823f 0x192a032c04300c9)) (q (w 0x113c22f473d8762 0x1176227845c88bf 0x1022203c041080d 0xec02744098082) (w 0x13e1ef83f48077 0x17521fac4530a0d 0xf7c1fb450788aa 0x174e22a85d287ef)))))) (q (q (q (q (q (w 0x87a084c03d0211 0x18c4bb421f807e 0x1d6e2b68a368bab 0x26ca4a7c4d3147d) (w 0x12b44e349778736 0x25062b889409303 0x2bfa4d9c3e5152d 0xd1c0b349c3808a)) (q (w 0x198e331800482cf 0x92002c6610009 0x1a1404340258cda 0x19b634080868cc3) (w 0x2e2043c689010d 0x1a3c05c46818d1a 0x73e34c81ce8173 0x1802342c73f0c01))) (q (q (w 0x1d0c30046898e82 0x1a063b386808c03 0x1b7a0e7c767039d 0x1cec392468d8e76) (w 0x1a6639d87388d1f 0x1c1a36fc7130dc1 0x1c4c01246e18e26 0x1a163ae8684804b)) (q (w 0x1aba344c74d0d11 0x1b3c35446af8d9e 0x2e636780b88d53 0x19b2367c7550e51) (w 0x1d5c33d466d8eaa 0x19663ab86588cf7 0x1b5a372c7570dc9 0x1d1434d46d78e8a)))) (q (q (q (w 0x1a863a286a08d37 0x1233ac70f0ce9 0x1c3c04340058e1e 0x19de3638676810f) (w 0x1a9233fc6c70cfd 0x1b1c33146a58d8e 0x101e1f084068cc7 0x101a204c3e10811)) (q (w 0x1144204440788a2 0x1b1e02386f88813 0x4a37cc0490025 0x1dd400947078f0a) (w 0x1c4e3b880128e1f 0x4a392c7a50025 0x1db400947298f2a 0x1cee3c680128e73))) (q (q (w 0x4a39fc7890025 0x1e0c00947418ef2 0x1d163be80128e87 0x4a3a6c79d0025) (w 0x1e8400947558ed6 0x1d763c880128eaf 0x26023b3c7990025 0x23c4fe476d8c42)) (q (w 0x16b631785ac8f23 0x4a4c0c64d1495 0x54c060415782ae 0x16e440441538216) (w 0x14e428149c7900a 0x281e02980b093fb 0x1c92508c3b1065d 0x25da51aca5d0462))))) (q (q (q (q (w 0xec419a497782a2 0x12bc25d87bc947f 0x292c4b087b69497 0x292e2e4828a92c3) (w 0xf4c540811105e5 0x25254bc39b06c6 0x4e44fa8a9980ba 0x54e06e810d02a6)) (q (w 0x25402e82bd04a1 0xbd41788111075a 0x47a4fac1f10446 0xb0a55ec18b017e) (w 0x7845314ac98116 0x2b6615685ea94c7 0x2b7e30186091091 0x1d32570c5bd14c9))) (q (q (w 0x280a574c0f101be 0x1a413c4afb8986 0x3f434042ab8556 0xafc4f540fd88d6) (w 0x182c47d468187ba 0x2bfe18487c693d7 0x1efa587c5350aa9 0xa8c3234b198986)) (q (w 0xfac2a44b238c86 0x2cbe14b85d89653 0x2cde1d38a0f0c8a 0x8d25a1c0d7125d) (w 0x26a42f24b45853e 0x2d4e05d811a969b 0x2d6617882f50322 0x151a5aec55b16a1)))) (q (q (q (w 0x142c3234b6383c2 0x2d9e261887296cb 0x2da643584d510e5 0x15245b5c9a70db9) (w 0x3ec17c4b6d883e 0x2dbe24d82f485f3 0x2dc62c9853510ed 0xf741eb83a51501)) (q (w 0x98432b867896e7 0x2dd613c827300de 0x2dca5bbc315108d 0x81c1724b7986fa) (w 0x2df61f3803896f7 0x2dfe1f183e50a05 0x13c632f870b09e1 0x112623f84490901))) (q (q (w 0x1b4416789fd07ed 0xfde37586570cc6 0x17a622784550bd1 0xe0e1bc83830fad) (w 0x197434185cf14d9 0x186c41745cf8cb2 0x1b46285852e8cbf 0x20bc287876d1079)) (q (w 0x28c2385c505107e 0x8542a949fd8c32 0x2a4607d8a909703 0x11725c1cb4b0f59) (w 0x17942f5828f14ee 0x2e16168865c94ef 0xbc25c3c3a705e5 0x184c47e4b89874e))))))) (q (q (q (q (q (q (w 0x2e3620385549717 0x12525c7c2cf1709 0x17342a84b91949e 0x200c1d38a089727) (w 0x227c3c98972972b 0x30c4a447939186 0x113c22a85e29293 0xf8c1ef847c972f)) (q (w 0x37c078875c9733 0xdd43e74b9b8fc6 0x12ec4554b9d86ee 0x1e8c45389728977) (w 0xcfc1a28832973f 0x29b429c865c9743 0x2e9610a82f09747 0x15125d3c5fb0aa9))) (q (q (w 0xd2c4ac4ba98a6e 0x11ac34249598c5e 0x142c43f4bab85a2 0x2ebe03a817a975b) (w 0x12025d8c53716c5 0x289423e4bb388d6 0x28942424bb58ebe 0x16dc3754bb78ebe)) (q (w 0xe5c3304bb98b8e 0x164c4214bbb8732 0x2b2c1eb4bbd906e 0x5140cc8164977f) (w 0x2c462568b108333 0x2f06184831b109d 0x27224cfc4ad133d 0xdec40849c9822e)))) (q (q (q (w 0xdec3f14bc38fa2 0xdd43404bc59042 0x16fc1568a8a8d03 0x15142fd847c978f) (w 0x2f2e2e18b629793 0x2f3649987610c6d 0x15425e7cbcb0b86 0x25b42f24bd18b96)) (q (w 0x2f561bb87d497a7 0x12545ebc46d125d 0x2ec62da8bb097b3 0xbc417982331485) (w 0x27725edcacb1487 0x144c3a549dd89e6 0x2b7a3a5c52d0a66 0x14142984bdd862a))) (q (q (w 0x2f8630288fc97bf 0x15125f1c3e7086d 0x177420e4be5969a 0x1bec49d868d0aa2) (w 0x101454f899f0dea 0xfac29a84b70c3a 0x2fa6287849c97cf 0x2d841ed4beb8986)) (q (w 0x239c5f5891296c3 0x241420788fd17ce 0x167c2ca859b1172 0x23cc4858bdd101a) (w 0x2f762b487a1019a 0x1d5a5f6c1d504d1 0x2fb25f7c51d1436 0x1b542034bed8532))))) (q (q (q (q (w 0x11a423585550cb2 0xa8432246d58be2 0x18245d04bf1853e 0x1b2431b4bf390d2) (w 0x1b2615885bf079a 0x2fd61a8833f1061 0x21925fbc6890ebd 0xb925fcc84d0c5e)) (q (w 0x2f443214bfb8406 0x2ff6370872697a3 0x29942a38b7110d5 0x13643d84b718ad2) (w 0x141422b81230a52 0x1254248841d083e 0x1c5438e8a4f0dbe 0x14d41f58a9f0a8a))) (q (q (w 0x12a4202861d08d2 0x15144db847c8247 0x48c1f584e717ff 0x48e29a84690952) (w 0x191c32182a30bb1 0x15bc0914c018a16 0x300e49887028247 0x3016234847f0922)) (q (w 0x6dc603c2c107b9 0x69c4d583d49813 0x26ae6048bbf1596 0x17925dfc7210aa1) (w 0x26a42a24c0b8b7a 0x303e07d813e981b 0x47a608c4690921 0x1ba609c1410176)))) (q (q (q (w 0xf52336c66d0cf2 0x6f409f46799502 0x17c2d244298852 0x2b2c0de813f0492) (w 0x181431482f305ea 0x30563048bf48493 0x19144f8c19713e1 0x21fc31e84e70a66)) (q (w 0x17942f585cb08ae 0x1944365875f0e6e 0x182441846cb982a 0x1c642a381e3182f) (w 0x14d415985690d96 0xf9c2a246cb89aa 0x189a60dc4371833 0x2cfe2f785f5167e))) (q (q (w 0x95205ac0b50211 0x95260ec02b006e 0x21da60fc0270066 0x165443581238246) (w 0x2f7c5184c218b3e 0x9240a080fb0866 0x1f543d8861d0366 0x30c06a80d110ee)) (q (w 0x19bc490847f0b26 0x2dc438a871d149e 0x16e461087f503c6 0x180c43e877f10f2) (w 0x181443a862b08de 0x2eb4296424988d2 0x2dc606181409243 0x13b43ea81bb1241)))))) (q (q (q (q (q (w 0x924273860310fa 0x2e02124c86910e6 0x26ec17889218b96 0x1c5449d887f074e) (w 0x14d430e81e30a8e 0x21e443b87f50b72 0x12a443585930b3e 0x15a4301887d0492)) (q (w 0x21a430288750c56 0xe9c50488728493 0x21a4124887110fe 0x2e065f488708493) (w 0x103c439887f1842 0x16e4315877f0b3e 0x180c43e860510ea 0x16943658872975b))) (q (q (w 0x21e42dc8bad0fea 0x21d4315860310fa 0x1b2e43b82490c0a 0x1b2c2ca830f0fe9) (w 0x18d2124c62b0492 0x165452046cb8bea 0xc543fa812310ef 0x103443984d90f62)) (q (w 0x16e4124877f10e2 0x21e4209860310fa 0x9245b4824916ce 0x926544863c8247) (w 0x48e091860510e9 0x6dc0d38acb0cf1 0x181c437467996e6 0x78c51b41238246)))) (q (q (q (w 0x17d42a24a378b72 0x26ec2ad82f09513 0x48c60b4b67874e 0x2da62828bd08247) (w 0x20c25d6c68f0df5 0x48c426860905fa 0x2f7e2ca862a97a3 0x1654610840f1701)) (q (w 0x16e443984d90c56 0x104c301887d0efe 0x21d443c860710de 0x2dac20e4b818c0a) (w 0x21fa610c54516d7 0x1ec45e887f51702 0x2e044f1886a9703 0x2f443fa4b818f62))) (q (q (w 0x33c32c4b819702 0x16e45f24bd1818a 0x308e2028ad497cb 0x252a612c61f0202) (w 0x1c341fa4c278752 0x20542e188749853 0xf5c0c486469857 0x62616082b913d2)) (q (w 0x16de31685b70c6d 0x305a616c21504a9 0x48c4268b8105fe 0x2e062fb863a8247) (w 0x305e4a1893108fa 0x21e20a5c14b09c9 0x30be091887b0c9a 0x1b8a544ca890c6d))))) (q (q (q (q (w 0xe9c1eb83d513a2 0x30ce0d983dc9863 0x26604c809b0bd5 0x25204dc07b02e1) (w 0x268261ac1b7034e 0x197261bc0d507d6 0x17f42a44c3983ba 0x48c189887a9877)) (q (w 0x5040c2813c987b 0x3106088813e987f 0x310e2eb83a90c89 0x1fd2622c7170a8d) (w 0x311e091887b062e 0x28861be82bb1441 0xbba624c5f90c6d 0x2540888c41048a))) (q (q (w 0x1dfc16082b91596 0xcc30680f885df 0x4fc17680bb04a2 0xb7a625c05d0282) (w 0x1bec4af89331876 0xfac06a8c370dfe 0x1344438886b10de 0xc643d884c509ae)) (q (w 0x79c1ac812310f6 0xf6c6258aca986f 0x30ee0e0877f05de 0x135c61b858310d5) (w 0x1dfc5bc88151876 0x2134623815b05a6 0xc643d881c10602 0x30f4434812310f6)))) (q (q (q (w 0xfac276827e8eff 0x21ac43786190b06 0x131426b84d110e2 0x9fe091887b094e) (w 0x9fc1778a0f10fd 0x21f41ae8c2f0382 0xc6442687b10efe 0x21a4091887b0602)) (q (w 0x128213fcc47187a 0x264a177c115097e 0x44417b477f821a 0xae45658095185f) (w 0x14dc5d14c378582 0x30ee09882f49747 0x21ca61ec21504a1 0x17ec2a2427f84fe))) (q (q (w 0x18da625c481188f 0x18d2626c62d0b66 0x1142524c4f9526 0x1296009873b0df2) (w 0x75a628c3470651 0x1fb214dc29b053e 0x2922629c87f0696 0x109c20641838306)) (q (w 0x7d437c85649493 0xd3c44a4c55840a 0x32c3dd4c5786ba 0xaf41084c5981aa) (w 0x95412b80090022 0xbd424d8a4912de 0x254315849b8092 0xa8c02482f50322))))))))) (q (q (q (q (q (q (q (q (w 0x181452082f10ac6 0x29262ca822b0c12 0x316e12980a704a9 0x136c37387010281) (w 0x45402e840d04ae 0x25462d8a49021a 0xbc402482a30322 0x1824520856305ea)) (q (w 0x29262ca822b0c0e 0x31763fd830f1105 0x213a62fc02b0801 0x1fca630c30f05fa) (w 0x318e63087f705f6 0x319618783150f65 0x31943fb83110f51 0x319e22282de98cb))) (q (q (w 0x4fa634c55d081d 0xbd2635c13b004e 0x62c08d4c6d8462 0x31be03082588317) (w 0x129c2078be90f7d 0x31c6031825897d3 0x182441d4c738b3e 0x24544174c758c0e)) (q (w 0x20cc17f87b298ef 0x14d42b5855298f3 0x218417f88448aa7 0x1d04188874298f7) (w 0x31de1888c7698fb 0x31de63b8c79109d 0x20f263fc38105c9 0x20f2640c85905fe)))) (q (q (q (w 0x2252641c8890622 0x32163018adf0622 0x211253dca7b1095 0x1eba643c8910622) (w 0x15ac2a34c89922a 0x32362dc8c8b8a6a 0x2bf24e9c59f13a5 0xe9c32382f30a0a)) (q (w 0xbfc304883e95fb 0x167c31584d513a6 0x167c31584d510b6 0x32461cd83d4991f) (w 0x216a649c311110d 0x20ea64ac83f05fe 0x219a64bc85705fe 0x219a64cc897060a))) (q (q (w 0x208a64dc84b05fe 0x207264ec88d0562 0x207a64fc8870562 0x2d3a650c8890562) (w 0x32960668ca389da 0x33427686fd08fd 0x329e2cf8a948dfb 0x32a60f982010e49)) (q (w 0x48a655cca711e9 0x109c12b4cad8c5e 0x167c315822b10ee 0x32be115849a884f) (w 0x16c658c20504b1 0x2104188888c9967 0x210c188888e996b 0x324e649883a996f))))) (q (q (q (q (w 0x20420c5c0bf0315 0x20aa65cc3450692 0x32ee65c88490682 0x16e02d83fb0871) (w 0x20fa390c7210bc9 0x32f6304859f152a 0x19145f8822b0bb1 0x222c65fc3a705e2)) (q (w 0x32f41888cab152a 0x274e64789d30b3e 0x9625d3cba70929 0xaf40298c8f83fa) (w 0x16e45e68c8c9957 0x18dc2fb8494997b 0x1c8c39389430dc2 0x18742dc85350aaa))) (q (q (w 0x220c18888369983 0x89c1db82f09987 0x94c62d82c4998b 0x33261a587d6998f) (w 0x332e022804705e9 0x34003800f18f9 0xec4656863698fb 0x3ec39182f31286)) (q (w 0x187429a8cc10aaa 0x16e44b78215195b 0x24ec2f0855092df 0x14d453487151842) (w 0x2efc2f145e187d6 0x31645db863c977f 0xb745324bb789da 0x289438c84851983)))) (q (q (q (w 0x16e41f5863d0ebe 0xbd2666c3510ca2 0x30c10a8175017e 0x10144b78a9f195a) (w 0x103443b87c30a6a 0x33342738afb0f7a 0x1dac5db87a7124a 0x15fc30387bb07d6)) (q (w 0x1f042dc89d30f6e 0xd4432887bf0c0a 0x33143d686030f92 0x25be30489150f5e) (w 0x18ac3de859517d1 0x1edc3b584a70952 0xf5461383dc976f 0x2edc4b787b30312))) (q (q (w 0x1eec3b589d30f7e 0x25c44eb496f8c0e 0x1f124b8c09515ea 0x32f43e1496f92de) (w 0x1944317887703b2 0x1ecc091849b18b6 0x1f041d383b105da 0x33144b8862b0c0a)) (q (w 0x1784656449b8ed6 0x1ef43e1861d080a 0xbc424c82150456 0x18ac253849b0c8e) (w 0x18143e085b90afe 0x126e5f587be8933 0x1ef25f4c61d0f7a 0x1efc5db8beb1846)))))) (q (q (q (q (q (w 0x29a438a8a4f17d2 0x12642ca87c3081e 0xcdc3dd876b01f6 0x1f142dc87b70afe) (w 0x274c303860912de 0x180c3e486050f82 0x19443178bcc8933 0x1f0c3d9812314d2)) (q (w 0xbcc11583a70762 0x15fc2dc849905ea 0x1f044e987b70f8a 0x1f2430387bb0c0a) (w 0x12664b783370c06 0x18bc3d383650245 0xcdc31e863709da 0x178420287bc97d3))) (q (q (w 0x2fa43df8bb717d6 0x16e453487190ebe 0x18143e087b70ade 0x1f0c207861f0f8a) (w 0x10325dbc7bb0ed6 0x312a611c76b1632 0xfac51287191982 0x13b43d34c278afe)) (q (w 0x17d43d5863b06f6 0xfac532854503ce 0x32b62dc857f066e 0x35c0648ba30a05) (w 0x11f424084e90c66 0x32b438a871d0cde 0x11a4613875f17d2 0x1efc5f587bd0c42)))) (q (q (q (w 0x129c3e285b91846 0xb1c5db85950c56 0x12643d7891518f2 0x1f243d683eb12de) (w 0x181c30186090f76 0x1da43da87b70f82 0x126630289d30f72 0x24563f0837b103d)) (q (w 0x103c4b7c5590c85 0x143c5dbc62b0092 0x2f1448a84c317d6 0x33144928afa97d3) (w 0x31dc63e8c830fae 0x308e30484991116 0x2fa463cc1e705bd 0xd6c63c4c83866e))) (q (q (w 0xaec3ba818898f3 0x32543be894a8eeb 0xf541ee83a70752 0x320c63c87758eea) (w 0x121427384ed1846 0x257c337899f158a 0x18244e9871f0e3a 0x126406882ff0622)) (q (w 0x1dd63048774958b 0x223c247840d10ed 0x274c63b8c7d1846 0x204a611c6090932) (w 0x2fa457e87d306f6 0x139c2768c230eea 0x17ec37a863b149e 0xb6c0f385ef0bea))))) (q (q (q (q (w 0x29a453285451896 0x344613875f158a 0x16e44e9831105fe 0xfac24c84b70afe) (w 0x18bc512865a85b7 0x3342768123090a 0x18244088bc306c6 0x2924421465b866e)) (q (w 0x191c499870b14d2 0x12141d087030df6 0x334276838b182e 0xcdc304860302b6) (w 0x12dc1f5865b04de 0x289438c8bc88eeb 0x24ba562c63b0ebe 0x15fc5328ba903b6))) (q (q (w 0x21dc3854afd87d6 0x115c202852f1086 0x293c36f8423083e 0x33c57e87150e3a) (w 0x12dc2bf8129018a 0x20e43bb883507d6 0x191a094c609107e 0x85408082eb071e)) (q (w 0x21dc2b2882f0e16 0x17bc35e8a4f0b2a 0x2a7c37a88430bfa 0x1034094899f17ce) (w 0x139c2748afb107a 0xd94091862f158a 0x20fc3ba87d10376 0xcdc30487790afe)))) (q (q (q (w 0x16e425b83eb0cb6 0x139c27481288203 0x11f4240883d081a 0xdbc3378a091022) (w 0x1514091871d0762 0x12dc2fa85f70c5e 0x1de4662892507d6 0x18242dc857f107e)) (q (w 0x29a443b88428253 0x1d7c57d8719081a 0x4a4562863709ce 0x1de41f584b7124a) (w 0x15fc328883f198a 0xcdc08088330b72 0x17dc56241298c12 0x4a43e884ed0dfa))) (q (q (w 0x40463b88330ca2 0x16e430489d3066e 0xfac24c84b70afe 0x4945c8410185b6) (w 0x2f9c30e84050e2a 0x11a443b8cb714d2 0x12dc2bf883d081a 0x103a092c6090ef2)) (q (w 0x130c5f5862b0b2a 0x274c63b883f024a 0xb6c3bc84990b72 0x252c64a41258c12) (w 0xf541ee83a70752 0x1de408081250312 0x406304849905b6 0x26241608b61119d))))))) (q (q (q (q (q (q (w 0xe9c32382f30326 0x1e246498c97198a 0x182430384990202 0xb045b088ae8203) (w 0x191c1798193012a 0xbfc4298cc5074e 0x4043c288371986 0x406304849913a6)) (q (w 0x210417f8cbf10b9 0x182424c8605196a 0xbfc65f8864824b 0x4940808adf190a) (w 0x283a080c4990c06 0x191c290851315ae 0x3345f34125874e 0x79c53c8c8a8253))) (q (q (w 0x1b8438e42db8b7a 0x13b40668a8e8a43 0xea461a465b88d2 0x222a385c3dd07aa) (w 0xec432247758ca2 0x12643048c868f13 0x91c31548438202 0x33141788b61024a)) (q (w 0x126463d8799074e 0x49630488430202 0x406092810111dd 0x1eca092c6031215) (w 0x1032123cc771912 0x21dc115804916de 0xbd40c882f08933 0x309429085489087)))) (q (q (q (w 0x249629a856f07d6 0x29e61f483ef125d 0x2a0e2b785351505 0x2c3a543c011150d) (w 0x40464c4ad78ade 0x210417e885c95f7 0xc543f94afd900a 0x1fc25b0c2ff161f)) (q (w 0x2dbe5b0882f0612 0xf541eb82b91869 0x211c186882e9723 0xbfc18c88629793) (w 0xdfc4d54bc99792 0x79c2de8c8a97d3 0x89c1d682f0982f 0x2b2c50c8094875b))) (q (q (w 0x1036024840c9847 0x1fc2612c5bf11f9 0x31f64058c778632 0x15925bbc32116ed) (w 0x165c4cc4c838b22 0x7f44c849998456 0x32161cd82f09323 0x31ba643c3eb0901)) (q (w 0x8ac6414c6f8582 0x14d42b785469913 0x1c4638883f49927 0x32661f781eb0a91) (w 0x22c02e811f027d 0x32de38d863a995b 0x192660c5b50ba5 0x140c38a4cc3814a))))) (q (q (q (q (w 0x12c061813c999b 0x125420f848101f6 0x1c7452786df0cde 0x15bc1f585490e2a) (w 0x12a420284690a6a 0x15545d68480999f 0x11a420284a907d6 0x101c5c94bad8a6a)) (q (w 0x8d2203c6d90dd6 0x198c203423583aa 0x48c43d440788d6 0x103e024840e8db3) (w 0x28ca208c0490821 0x11c634487b8092 0x2e4e5ce8bc29467 0x1e425bbcb7718f9))) (q (q (w 0x28d453747918116 0x27f625589fc946b 0x2bea5cecc1517e5 0x16746594afb8242) (w 0x16e2ce805a9787 0x2642534c56f14d1 0xb3407e4991857a 0xb361dc89d081fb)) (q (w 0x31524e8c00f150d 0x132451c4a878b22 0x26be66589ae9473 0x2f9a5cfc8cb173d) (w 0xf8c5eb4be78aea 0x2fbe1b78bee97af 0x4a251bc577146d 0x12c449241298ad6)))) (q (q (q (w 0x1b2632886c88963 0x333a492c3df14f1 0x15d42f04a798c3a 0x173e22a85ce8bc3) (w 0x29da36ac5fb0da9 0xf7c1fb45e98bd2 0x3f606280fc87bf 0x54a1fbc00f13e9)) (q (w 0xd543644153801a 0x1b561f186d48d93 0x17a24fac08d0bb1 0x17409c45e9807e) (w 0x2fce0f88ac294ef 0x9f239ec5050e79 0x13142964c5586de 0x12a45a74c698a1e))) (q (q (w 0x18aa63ec4ed08d2 0x109e21384998932 0x27a2659c50f1625 0x10c28785310152) (w 0xa540538b02999f 0x2c0e02183dd07ae 0x83610683fd0071 0x18bc55f89470c75)) (q (w 0xd6c2e181e7128f 0x24c44a18c4e99a3 0x170c1f58ac4989f 0x335626c862a99a7) (w 0x249a397c0870e5d 0x31e266bc5c303c2 0x12d46254cd98592 0x33762c18cdb87d6)))))) (q (q (q (q (q (w 0xcba368c4f70da1 0x2bc3684cdf8742 0x6ec38583d713d2 0x76455146d18efa) (w 0x216c368886699c3 0x338e62787488da3 0x28061b781511401 0x1032672c5ed0c6d)) (q (w 0x1532673c4cb09b6 0x161c45a4ce98b72 0x16344584ceb91f2 0x201a2c6cceb0b02) (w 0x33ae40288090ad6 0x33b62b885811201 0x33b447b857711f1 0x15fc4024ceb99d6))) (q (q (w 0xacc3f84ced8b1a 0x164c2084cef908a 0x3332678c43f086e 0x16e44874cf38a6a) (w 0x33de47d8cf59212 0x2ce64048b391089 0x2fca67cc1d90a8d 0xd444274bf3844a)) (q (w 0xc7418b883299f7 0x32434880b499fb 0x129c0a040b581ae 0x195632a86728d23) (w 0x20ba67fc651112d 0x31844198d018606 0x2b9c17e886298c3 0x341611882f09a07)))) (q (q (q (w 0x294a683c16f110d 0x1adc49689330ebe 0x313e0618c4e9a13 0x2432685c0e705c9) (w 0x1ba44844cff99fe 0xe7c5c84d0d9012 0x2d325c8c3651812 0x2d362de8c170ad6)) (q (w 0x14d420289c514d1 0x343e0fd82e4938b 0x344606181d905c9 0x2a8a689c10d05e9) (w 0x289c31a4d1581ce 0x345e1f585b908fa 0x18da68cc1b307a5 0x2e942a94d1b8b7e))) (q (q (w 0x12462028490974b 0x16002869d03d9 0x11f20f6c2bb0399 0x26a42f1469d894e) (w 0xfac52d4d1d94d2 0x1bb636786ec94b7 0x2d8e2de858116c5 0x2d8a68fc5810a8d)) (q (w 0x164c3fd4b638bde 0xfac54e4d218b2a 0x12dc67689c714b6 0x1ffc3fd880d100a) (w 0x95a54ec5f10bde 0xffa676c0a9015e 0x2a1c52a402b8056 0x13d427d87e29a47))))) (q (q (q (q (w 0x2a9e55389129a4b 0x315c3f583510fad 0x349e1d8827c98af 0x1b645ce83391129) (w 0xd6c40b4b9d8c46 0x239a694c9df112a 0x1f82695c8650c42 0x151a696c7d30c42)) (q (w 0x191a697c1e30b72 0x13840bd4d318a2a 0xd6c489417182e2 0x18844444d33905a) (w 0x34ac1a88d35909e 0x33ee67d88649a6f 0x241269cc38f16c9 0x188442d49058c3a))) (q (q (w 0x187442c4d3b91ba 0x207c30e88249a7b 0x241648288e6904b 0x34fe430862111c5) (w 0x350642f862111c1 0x23da69ec61f1a79 0x237247bc8df0c3a 0x20026a1c8ed0c3a)) (q (w 0x238a403c8070c3a 0x237a480c9010c3a 0x22b26a2c85d0c42 0x22b26a3c8530c42) (w 0x22ce4598d498c3a 0x223a4b7c50f12dd 0x3502447c8890c3a 0x145424e4d3d9a7a)))) (q (q (q (w 0x190c4fa8af49a83 0x27d6024850f1412 0x233252dc4b714b5 0x216a469c8d30c3a) (w 0xcc26a5c8ed0c3e 0x23a26a6c2f30316 0x26ea6a7c9070c3a 0x26dc52d4c319862)) (q (w 0x23fc46d8d5194d2 0x167c4074d53920e 0x4044034d559176 0x188442b4d579a9e) (w 0x164c54a4d59919a 0x164c54a88029ab7 0x29f254ac809153a 0x21da54ec5ed0ca2))) (q (q (w 0x18ac6658971195e 0xf3c1784caf8b2a 0x292411584271356 0x109e2ca87a51552) (w 0x181c30286031529 0x109c53d47a5862a 0x48416987a50202 0x25be4b78bea884f)) (q (w 0x326a54ac10114f5 0x18ac26384990202 0xb4c21387a50b2a 0x2a5463244278242) (w 0x203a3d2c12105a6 0x355c3d28b61172a 0x1e960908427062a 0x23fc45d85b91aa5)))))))) (q (q (q (q (q (q (q (w 0x4044e9890d1226 0x181430384270f4a 0x109e09085f10c06 0x12323d2c58b1219) (w 0x130458a49d387f2 0x1fec2c48808952b 0x2d86500874c962b 0x34c25cac5ef1a5d)) (q (w 0x33dc31d4c9b874e 0x15f44584d2f8ebe 0x160c45a4d538b12 0x152a6a9cd5311f2) (w 0x172c3c44d57926a 0x239430e89029abb 0x185c30c88e09abf 0xce44c248e19abe))) (q (q (w 0x221c1a888d89abf 0x225419c887c9ac3 0x2e841a888689ac7 0x23ea5d0c2d31ac6) (w 0x19444844d639906 0x159c43d85629acb 0x12ee25c84ba9acf 0x1884431822b1711)) (q (w 0x2ddc4788a0911ca 0x224c1698bc9074e 0x109c18c89110622 0x109c18c88f09ad3) (w 0xe9c6b488e11412 0xc445e489111126 0x109e16984270632 0x1f2a1d7cabb075d)))) (q (q (q (w 0x109c3df4d69884e 0x15fc4df8a9c9ad7 0x309c3af4d6d87d6 0x29642ae8a669adf) (w 0x225c187880e8abb 0x17bc2c38b289ae3 0x2f7c6738a409ae7 0x353c2ca87cb1aeb)) (q (w 0x16542cf840e9aef 0x454250862b1af3 0x35dc6b58d7b8996 0x16e46b64d77884e) (w 0x359c4b182f09adb 0x2c024b1cd4f0456 0x299c113840f035a 0x45455a8ccb14b2))) (q (q (w 0x35dc6b484d912c6 0x1b9c019825092c7 0x2ad602b8c6b027a 0x258e6b889631221) (w 0x2182580c57f137d 0x33ec43288531ada 0x33ee2f7885d10ae 0x1f2c2658bdf18c5)) (q (w 0x24445558aa9084e 0x2f4c31b496392c6 0x2f7e0d8814097a7 0x2f7a6b6c05f0129) (w 0x2bd45214d7180be 0x1440a04a439996 0x222c18788029aef 0x3940288bde9afb))))) (q (q (q (q (w 0xd441d88bef1486 0x2e765ce8c571a52 0x1f0a5efc4cb0c55 0x35ba5f7c7bd0c3a) (w 0x1ffc4e38a9d0952 0x20044068809100a 0x18145ce8c5d061e 0x319426c86071ab6)) (q (w 0x2e764b18d7d0c06 0x50427380a90a65 0x315e33780c308fa 0x290c38e8a9f037e) (w 0xfac2548b950b72 0x220c446858d112a 0x356c3028603110e 0x1fdc44484d90c0e))) (q (q (w 0x17bc5ce88910f66 0x258c6be84270be2 0x201c187888e973b 0x130c5764807973a) (w 0x258c6be880718ca 0x18145688cae900f 0x35d2576c59505a6 0x2bb65768b9d8b2a)) (q (w 0x1c610280710071 0x2c324ecc22313b1 0x350a62ecccb15ea 0xfac53f4caf95da) (w 0x22cc32885b906a2 0x23dc482856911a6 0x18ac30389e31202 0x32bc26c86050c06)))) (q (q (q (w 0x17b4576888f17de 0x18aa447c4270bde 0x234e21388b39632 0x109c4698d790935) (w 0x201c4478d7b111e 0x8c42b2449b92c6 0x20a41d786d8900f 0x1e7419b834d0672)) (q (w 0x39406c8b60875f 0xce41d788290db2 0xd3c3f484fb069a 0x223e187880a875f) (w 0x127a469c49b1126 0x27d425148f7898a 0x240608a84c50a1e 0x264415e8a050e99))) (q (q (w 0x27d62eb8d66920b 0xe54225801f0cd9 0xca413c854b0726 0x1adc36086ad1266) (w 0x17bc2f685f30d62 0x152c1f88b74803f 0x1b0c36287190d5a 0x97c49b466d8bde)) (q (w 0xca41968393072a 0xb7c06b80c90cda 0x50c1b986d9003e 0x56c27d817302f6) (w 0x228c46385ed0be6 0x79c47d401f8f36 0x241462d88290b22 0x8ac0868c5d00ba)))))) (q (q (q (q (q (w 0xcb611582f503b2 0x3e21c9cb0911c1 0x1d2c60f850109fa 0x2b8446b43958b2e) (w 0x103464188fb0c1a 0x1adc4998395116e 0x17cc0a080c305be 0x6fc046832d05a6)) (q (w 0x8ac08689051052 0xe4c62e805d1212 0x1e7421387c711c2 0x19c00f87e8872b) (w 0xfac54f898701aa 0x320c47d857f0b7a 0x4c446b88b7081a 0xac41ca84d109ae))) (q (q (w 0x6fc48288291212 0x43462e809700ba 0x23942f783af0726 0x1f1c470832d0456) (w 0x358a00fc8f1084e 0x235c45b840d15c2 0x30c0a084d109ae 0x1d7c4af871905be)) (q (w 0x19442df86370eca 0x6fc48288291212 0xe4c0868c5d00ba 0x23c400f890f06a2) (w 0x17cc470822b065a 0x7e21387c70bda 0x23c2033c4c511e1 0x317402e813f037e)))) (q (q (q (w 0x39406c874c865b 0xe560d881390727 0x109c3e38067003d 0x1f1c00f8115065a) (w 0x126c44988d3084e 0x1884400401f92c6 0x188446e432d8fe6 0x126e00f8c62875f)) (q (w 0x1f22336c6031a6d 0xd44336860317be 0x126c2ca801f084e 0x1ebc31087bc8cdb) (w 0x34b40d880948d5b 0x30c06a8c3f0282 0x1ab2362c4270d5a 0x33ea469c42713c6))) (q (q (w 0x181431584d9075e 0x1ab430188d30c0e 0x18aa1d7c595084e 0x131e1d78595098e) (w 0x4ec0a081131531 0x24de2dc8b0091a7 0x1eec1f587c5153a 0x1edc30187c90c0e)) (q (w 0x131c21385ef0f82 0x19b41d7860517be 0xebe24d8595003e 0xebc3d98bdf1a69) (w 0x126c00f84270b2a 0x1ebc30f87c2875f 0x103c5f58d4a898f 0xebc69e84c713c6))))) (q (q (q (q (w 0x7c4b184270936 0x8140fa874c875f 0x19b628a86428937 0x6b44b1c4f518d1) (w 0x143c3ce86430bae 0x218c17d8892835b 0x7e1d7801f130f 0x1c721d7c4d911e9)) (q (w 0x12a45ca8a9f18ae 0x236c40785b907d6 0x23d447488ff1176 0x6f448985f10bde) (w 0x2f6c48684270f96 0x15a42ca85931996 0x2aa430386050c56 0xebc30184270f96))) (q (q (w 0x203a502c4270f96 0x35a42ae886705fa 0x29fe502862b0b2a 0x29fc26184cb0f7d) (w 0x18aa502c427140a 0x2840b94a7f96ce 0x1e9c3df81bb141e 0xb7c31d8c5909ce)) (q (w 0x1c7c38c895f0ebe 0x2cf42dc85810a8e 0x8ac3e283370f52 0x310c6188b53012a) (w 0x1140c5819305e2 0x17cc17986470c0e 0x18143e085ef0bda 0x1ab430187c9074e)))) (q (q (q (w 0x1eba0c9c427140a 0x16543d48b6705fa 0x281421381931166 0x2a04050820c8327) (w 0x4c409b83db0026 0xbcc04581bd021a 0xe9c5ce89710462 0x11c62189c10c0e)) (q (w 0x34ec3158ce70aca 0x281430282d319aa 0xbf442d41378326 0x29fc09b8595065a) (w 0xe84091420d940a 0x48e19b834507ae 0x14cc356c4570845 0x1b1427384790096))) (q (q (w 0xbf416f863b0efa 0x1d7c10681c10246 0x1c7438c895f0dbe 0xfac0f18d730e3e) (w 0x35641968c430b72 0x34fc6958d451a8e 0x18142f685f314fe 0x180c0c98a050c0e)) (q (w 0x4dc2c985950ad2 0x138c0b9838a8247 0x25454080a109be 0x4d40888c3107b6) (w 0x321417b80450262 0x310c4dd86470ab6 0x48c26c8d3b074e 0x64c1698603026e))))))) (q (q (q (q (q (q (w 0x181c4674123940a 0x216c17e8802826f 0x132c315859514fe 0x25bc50281930246) (w 0x64c09184cb0c56 0x10a42074123940a 0x332c1798a671596 0x2aac26581150c56)) (q (w 0x35aa0c9c7cb1a9e 0x131c5f783a71412 0x83621381230326 0xe9c4dd8b5105e1) (w 0x109c09181931a96 0x70459b432d803e 0x14c4212840e8853 0x10a469e850f17d6))) (q (q (w 0xcb426c8cd50382 0x109c0918193041a 0x34143a64123803e 0x8361d38a5e8327) (w 0x3b40a080511485 0xe9c179810d0326 0x8ac61b8256865b 0x10a60918910884b)) (q (w 0x188447281ad11e1 0x24d45b141ad90c6 0x2be406a880b05be 0xbcc196811111ae) (w 0x24241d383db0be6 0x30c41bf87e9066e 0x23ec5bc882903ce 0x10a462189530c16)))) (q (q (q (w 0x7c3ce84270f8e 0x26a42f3432d8246 0x235c26888f0898f 0x22ce4c688b68d8b) (w 0xb7c35b893315c2 0x79c19686c501aa 0xcdc1bf88290fd2 0x17cc6188b791212)) (q (w 0x310c4a9860b11f6 0x1e7421387c70852 0x10a40d68123003e 0x6b609184270f8e) (w 0x2392196c515093d 0x8ac61b44299a62 0x24d609188f08d6f 0x24d24b7c11113ad))) (q (q (w 0x218c1d3893596ca 0x7c48888e50c42 0x280c47849718246 0x48c49a8910931b) (w 0x4fc66788f0926b 0x24444b8801f126a 0x26a609184270f8e 0x157c6918d031015)) (q (w 0x23c42878643148a 0x109c3e389a9021e 0x244449a83a712e2 0x26324d4c123003e) (w 0x16fc061894709ce 0x20a4405814103be 0x26a45408af9014e 0xeac4b884270f8e))))) (q (q (q (q (w 0x1b641a2879d13d2 0x7c48889350742 0x19c09181ad121e 0x48c21387c71212) (w 0x307c405498d92e2 0x28ac2af855901f2 0x251c52289dd09ee 0x139c0a086430186)) (q (w 0x143c6598a03199e 0xe8436c834511e2 0x7c16985b9126a 0x6b448784270f8e) (w 0x263447d89711222 0x19c09189090246 0x48c21387c712e2 0x48c3e3801f12f2))) (q (q (w 0x8344314067884e 0x2384481861f1222 0x7c09187c700ce 0xc4c44b401f884e) (w 0x48e189801e80cf 0x2c2a0d6c317003d 0x24d600f8619084e 0x242a4b8c4570839)) (q (w 0x23ca4bcc64f0ca6 0x15c128498d8c9e 0x48e091888a9353 0x254c1ed86b71005) (w 0x48c1d38c431656 0x48e49a81ad1ad6 0x275e264840b1a81 0x7c30d812310b5)))) (q (q (q (w 0x107c517803a8247 0x1ea457b880093bb 0x24d400f8619084e 0x2222502c123035a) (w 0x7c30c8a2b8626 0xe9c5268c5c94cf 0x109c3de8a6714ff 0x281449a801f0c32)) (q (w 0x299e18987b2940b 0x143c51d801f084e 0x2a6649a8123140a 0x143c54c811511ed) (w 0x23de0918935140a 0x186c47b8313109d 0x8943964a05803e 0x13f4076838b0e8a))) (q (q (w 0x13d44324a9982da 0xe8454c885702de 0xb0452688d307ba 0x280c2988465011a) (w 0x32cc50283c30382 0x1df428784c513ae 0x23dc59087af0fe6 0xb4c49a81ad0246)) (q (w 0x48e00f861b084e 0x1f0c42f890111d9 0x186c09188e114ba 0x109c00f86230c2e) (w 0xa401b8438803f 0x7cc100874c8247 0x6b60d889ae82df 0x109e06c80e50e7d)))))) (q (q (q (q (q (w 0x10e606c80e50ead 0x217e06d80eb0e99 0x4e4014c02900c9 0x2122032c08b030e) (w 0x1d0247bcbf51742 0xd5440849019abe 0x1fc249ac9df1092 0x109a4ebc313063a)) (q (w 0x4d40d6442781d2 0x277e0728740835b 0x1d0a501c33705c9 0x189a502c0db01d6) (w 0xd3c3e74a5d8b0a 0x53458f80949533 0x10c6b64a9d801a 0x2aae20287da9553))) (q (q (w 0xbc411ac2990469 0x2d1417a4299865e 0x2cac4f282f69597 0x1740d8813893cb) (w 0x2bb40d2813895db 0x1cea0d2c05701ca 0x1cea57bc0db01d6 0x1cfa580c1f30402)) (q (w 0x1d0a585c1f30402 0x1d7258cc1f30402 0x1a7c10f4b1f81b2 0x39458f469f8cb2) (w 0x2cde075875c963f 0x2d160f982010eb9 0x1f825a8c22704a1 0x199a5a9c83d069e)))) (q (q (q (w 0x305c416466787d6 0xaf404a4b61921a 0x2d8e0f88251056a 0x15a45b2c9cf0c71) (w 0x2944d74b678c5e 0x4545cac13d0276 0x14d42b88bca973b 0x2fae1b4882a97bf)) (q (w 0x43409f80ad135d 0x10f421d83fb0026 0x2fbe031859d13b2 0x4f25fac0ed0e99) (w 0x2a1c4ea4c1f8086 0x1d0a543c22b0b22 0x3b437c4c3181da 0xd44d146f99326))) (q (q (w 0x36c086813c9327 0x2cde4d68b3698af 0x7e610581f90e25 0x1522105c07702e1) (w 0xc744314c5987e6 0xc2c4494c638606 0x3162631cc63109e 0xdc21d41e583ca)) (q (w 0x7dc4f04c599346 0x128e08984a293c3 0xea5bdc0eb16f5 0x65c1e646558caa) (w 0x20ac19f881498d3 0x30c606e8c309907 0x1d160f982010e89 0x342a5d9c0c91765))))) (q (q (q (q (w 0x30fc04a4caf83f6 0x16a2659c0e71ae2 0x14d42814ccf8b06 0x36c075872499cf) (w 0x1fb4657882c99f7 0x31fa657c35706aa 0x17e416f4c7f81ce 0xef627d83bc9a17)) (q (w 0x1bca24cc5950931 0x8043aa46778cee 0x2bec3f946f383e6 0x8040f987669a53) (w 0x1f0c4cc87b69a57 0x184c3e0856d0b06 0x45e08b849e8f87 0x1f1a24fcae90fd1))) (q (q (w 0x243a574c31b063a 0x1a0a696c7c9063e 0x25ac3a64d358342 0x34de414820703ee) (w 0xbc419781d50025 0x25ac59582e501d6 0x81c0fb871283ab 0x8043874b2b8fde)) (q (w 0x2cae59581fb03e6 0x11fa1b6c36d17d5 0x1f9a5f5c4690956 0x80c0fc4d3b8b7e) (w 0x1fd41b587cc83f3 0x34fe0b7880a9a7b 0x101456a8bfd0aad 0xc744234bfd8952)))) (q (q (q (w 0x275c4054d43861e 0xc4c4724d439a86 0x2eb62b78bac9a8b 0x1242575caeb15a9) (w 0x189a6a3c4690952 0x7ec63f4d4b896a 0x35663f288231a9f 0x356e2078b491159)) (q (w 0xd4c0cf82af0799 0x13ac1f8847c833f 0x357e0f98756855f 0xfac2dc8bcd19d1) (w 0x81c0fb874c979b 0x2bc626b8af0840f 0x302a4efc0d913bd 0x1740a04c0b8562))) (q (q (w 0x35a6631880a9ac7 0x318c6b483070fe5 0x35b618388649ad7 0x22da6b7c30710b1) (w 0x120a6b9c853060e 0xf0c6b54c47988e 0x35d60a184e49ad7 0x312a6bdc16308f9)) (w 0x18dc3af8a250e32 0x6bec5b907d6 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1338767792904755849467804898082820),(15,974901),(18,129659803073003585993244677),(20,900812295524974729),(21,125357748953225),(29,9740061028098951421956),(39,11953868503918762827780),(45,8449545644995675234437),(50,495233748120887898629110677652),(51,139650862620725),(56,567035781593571926162277466245),(67,14942214005766452543494),(76,111225898279994892218408969),(77,465517444485211665817465389188),(90,14124386227962115924295612256487645190),(92,130869245464505973024653331),(126,15237393441090730926099),(128,140204444033176),(132,10256632915856673923090),(139,999917878961954963),(141,963857191877664914),(142,963870386419859607),(143,963870386419851410),(145,8560226109437932511365),(146,16711123056),(148,279805582444985181619504783385),(155,16711942228),(165,122060555935901),(169,64382199801014222205427859),(171,842262201163104388),(179,25942680003081725013854013281011702741382419578886),(183,9150400305012298367096),(184,846764701413179532),(193,797232802361991302),(196,9408708775685926494342),(197,117658147291287),(201,74961924067653606957940856),(204,703177749821822150881258446868),(207,96718788228421267281387537),(210,52594508859882547132285061),(214,977381735259152537),(230,29246525160310897252075375594937253941),(231,124825206662251983023669283),(234,57430913249740348370223257),(242,107598235323386772274356229),(246,262726735246496746932918251689483386224693),(252,1031423831544315944),(259,9150400307211321622648),(261,6936754982421794029701),(262,1148536115432972441),(265,869298094726373530),(271,10846928735012546469922),(282,126455314186407),(283,1035927981531660455),(284,1035927981531652258),(291,105565331554456),(292,2596457948433374528592112544874544),(318,104466222637213),(319,837725059920863261),(332,8486358061202238005416),(333,105015105847459),(341,742796666782169733297973993489),(343,102762421305909871135793181),(358,140200014782623),(365,279805582444863566835836362772),(375,968391031162069145),(380,104465886920727),(406,140202229817494),(438,851283146057941036),(449,1139514621720789020),(457,9150314730021503279224),(458,614067226774209781192432091256),(463,869299743993495686),(470,102816619552937),(471,139654688612505),(478,9334899280842054672524),(495,37726371519691933065122082431145185838202387218436),(506,23488880670),(507,6899906537418279641241),(515,17978342792608882045847998855509549887244278937122912692387844),(516,179227241021511),(518,14362935495),(519,15436677319),(520,15436792007),(530,574474000815766656490729963654),(531,729669461565677652),(532,1148554257172987990),(540,9297888682611179692156),(546,13134568226422339821604),(548,12544182333624451440660),(558,1513254010118275088),(559,1513271052884082704),(571,107598235323379625314517013),(584,846786653983331405525146026057),(588,1121523314231533737),(589,9150616477794412150904),(591,9150400301162933714972),(593,8191327264457341788313),(594,999888187517075542),(600,255046176679849920945535090713),(605,954873080286224409),(611,107900798860221651819823152),(632,37480611536674782240587804),(641,15237560108916392214578),(643,1648378493627318318),(652,774690062797316140),(653,1148548761964437694),(654,855787295844049043),(656,2924887),(673,131403183644834),(681,108203214796077944535818278),(686,8597223188624259342489),(688,1071984270166909129),(710,125357748199465),(724,13134581738870691110980),(726,38690238400107759884599316),(731,14020102025498220527661),(743,18777596976114776542098490935151214596),(745,1648379043718709294),(746,8449514108801221181593),(752,21436195036172093023793642868339974214),(756,500916914047733688568053822463071360368656),(768,15643388478538002350130),(786,13134626781464303018020),(810,1338738079320908069915986548015108),(811,1751958534398509122),(812,14499438098204019703812),(813,2535603290470288584192343247396889),(814,14647012050793696116740),(815,819754096349077556),(816,14610172612439680614406),(817,15089733908562725355524),(818,15089787958356128956422),(819,126034243333491482748854292),(820,765084727195193116863389728804),(821,104465886945443),(822,17114710231),(823,3514709),(824,3547421),(826,3318025),(827,2760969),(828,7121289989798757638278),(829,3219725),(831,3350797),(832,9408708771837367287942),(833,14462598659850004201478),(834,15385134061506068627506),(835,14794640053176776130566),(836,15532708014095745040434),(837,7084410014645753479221),(838,3481929),(839,3481959),(840,720660062952030297),(842,8560158545546373832840),(844,3481969),(845,3252517),(846,12544763301824874299460),(847,1338772745269375909803418336673796),(848,3252519),(850,3350823),(852,3547433),(853,2535558722512516134796365530431500),(854,99139628415845147576139784),(855,3547437),(857,3088693),(858,53198971810228306418278551),(859,69822587350213336656715910),(861,108203214782563847118823462),(862,3383607),(864,3383611),(866,1117012014868136020),(867,126456052408487),(868,37783433377453643022049312),(869,14020102025498287956060),(870,3547457),(871,3187055),(872,869298094390616118),(873,3252549),(874,59485062437015105915108400262820184068),(875,3252551),(876,12483231802),(879,3514697),(880,3514711),(881,1076457628526428294),(882,1769972932907991106),(883,105015240040582),(884,125352446599209),(885,1837526927318548546),(886,3006801),(889,6678482553739794333720),(891,1008923978503233625),(892,527423212600541440821798543496),(894,2596457946921479298736985873817625),(896,7822230225905956069522),(899,900808995714924616),(901,9408708775685859287174),(903,774708206148550700),(904,27381194782),(905,756693807639068712),(907,3088741),(908,3449189),(909,3121509),(912,108505815185863076356096048),(914,139648849559684),(916,1026909785281298532),(918,58337054131054968615149713),(919,13540261456164526620678),(924,729668911339962396),(925,963859390498111574),(926,1148548759414038623),(927,954852191243370580),(928,810737003167514676),(929,864780198695960640),(930,6715430087282637553718),(933,631417430230437543553942159494),(934,1116981777828708472),(938,729666712316706840),(939,1134996176338190460),(941,13134626775416653520932),(942,123156175143044),(947,89070240825456),(950,12617996332616766644249),(954,1008911878305325169),(959,7859218299540953260168),(964,140203705983159),(968,103366643687583),(969,68912682878179236649353232),(978,139646097760297),(993,532369531927443434082254266392),(1027,1044962120432017571),(1042,1035945573583085612),(1057,12282282143),(1071,9150400301163202388088),(1083,1121523314097316009),(1085,128107467563177),(1095,1116985074618212405),(1113,1117012014868136008),(1129,534855083154316699033710788742),(1136,136354878636151),(1147,9298023806544730660925),(1152,56221692169610204904169533),(1154,614070551762994123787824332920),(1162,7896075762185391144988),(1163,136352328237191),(1164,136351521972279),(1165,126459139006569),(1166,1008923977697927257),(1167,95669055742117),(1168,108207679151342560238952546),(1169,7379512873936181411912),(1170,262473816583466763872196771846),(1171,2596457951153457424542452978843660),(1172,3121529),(1173,14020102025498287636539),(1174,3449141),(1175,262466865186185459019685085188),(1176,3416405),(1177,3481957),(1178,1135006073687121981),(1179,115154796513274146086002756),(1180,1026915284316102803),(1181,3383655),(1182,2941285),(1183,107900983327660189825122342),(1184,33249445000048514215288873),(1185,3416445),(1186,71333560170801135491588236),(1187,309517654212945821691847933972),(1188,12544673261168609632338),(1189,1013416030708703366),(1190,77076142236374265314386054),(1191,8560248627436069265541),(1192,7379458817544633778200),(1193,869290396399902854),(1194,7708197100478522779962659396091940),(1195,7708157487304587147752997806112788),(1196,14020102025496744124445),(1197,3121467),(1198,2596457951153826530584904748990514),(1199,3547445),(1200,963880281621602393),(1201,9408979012007083901081),(1202,113945612425733335698653222),(1203,1071983720276500646),(1204,3449209),(1205,104465886814355),(1206,3121521),(1207,140200014766233),(1208,99139628415845147576156228),(1209,262466865186185465617560240134),(1210,1044931881915932808),(1211,106115422937245),(1212,138547123134529),(1213,977391630326628438),(1214,12147720276),(1215,756693258352459816),(1216,309521886523486867637536489532),(1217,1026909235994984512),(1218,837758600931737658),(1219,1116998272918945845),(1220,954858789118541908),(1221,977391630326628436),(1222,1135030260057710657),(1223,8412530542063915925548),(1224,779215655408902277),(1225,4706083593994918255770734557307016),(1226,7121258459103539544200),(1227,959366236768223379),(1228,1040449724912951465),(1229,114852565098906732856836125),(1230,114852565098906732856778781),(1231,12544177830023884120084),(1232,12544330953511867547668),(1233,574473094970082794893887996036),(1234,574473093641755076055350182020),(1235,3416421),(1236,6494015113553259995269),(1237,7121289989798489202822),(1238,100616656674966),(1239,100616119697552),(1240,574474001664461016664517189785),(1241,31133492661725849324666884),(1242,869295345141883030),(1243,2924885),(1244,11400556267445663858724),(1245,140203706032311),(1246,9187491964736656031880),(1247,14056905430107817787460),(1248,136904768561305),(1249,7121289982101303779472),(1250,2393591759715254546336093397655590),(1251,1026913082406707240),(1252,8523368657784315240595),(1253,810718859547385908),(1254,15348267596607023546456),(1255,14056995511447354933336),(1256,963870936913961112),(1257,8117540287063193190533),(1258,8560329682331811217544),(1259,98967321780289),(1260,8560320675132556468360),(1261,6936818033366131671174),(1262,54503702640835042062978554688285376516),(1263,6641557535997004259380),(1264,71333560175307484032245923),(1265,136902687924377),(1266,7010586999660775391376),(1267,106115422937238),(1268,1148524020670529670),(1269,139104864895076),(1270,810736453880807452),(1271,88521223381056),(1272,96721112950556404138606640),(1273,99516003876888),(1274,9408879926765283516582),(1275,140200283398294),(1276,136351589564536),(1277,6530926617748053295238),(1278,12618117933655130808342),(1279,869298094726308013),(1280,102815948365981),(1281,99516809379901),(1282,7084364964907732607040),(1283,62870636635070970534658181),(1284,140202833797310),(1285,123153960378489),(1286,1148522920890466438),(1287,1148524020133920928),(1288,1148521271623344298),(1289,10805829785),(1290,1135030262942933053),(1291,9297996750854388424749),(1292,118210252169375),(1293,855787295844180131),(1294,855786745685713050),(1295,94905178138069340432818202),(1296,9335065917327674777753),(1297,7121222428107295973512),(1298,3449173),(1299,3121493),(1300,1076487866035806344),(1301,963875881494429749),(1302,783714856385847430),(1303,99135754527523827993837585),(1304,103367511432038939215175702),(1305,128106528039079),(1306,9371698170855431282807),(1307,107599010140683813456879657),(1308,1040449724912951449),(1309,140202632290487),(1310,702632468759388188),(1311,1148520721598988442),(1312,1044962120432017577),(1313,1148544910854660240),(1314,123709555400902),(1315,999917878961758361),(1316,1121523313090568348),(1317,76170739197792748142100620),(1318,869299193029795985),(1319,3383639),(1320,14020102025498287956028),(1321,7708197101385844351988185782779940),(1322,8523427183136846692516),(1323,1040457422434017446),(1324,118209782268057),(1325,102762421292397422382063641),(1326,113643749955258444944179241),(1327,118210252169369),(1328,102762421305910970848714772),(1329,107598567378293647781240873),(1330,107598567396306945705582628),(1331,864774699459452952),(1332,13134568225872584286281),(1333,139646634762305),(1334,1783483731790102594),(1335,139650191532151),(1336,118209782268051),(1337,127006345191593),(1338,102266461061291),(1339,6235720156976914792593),(1340,534836342184368728903346888740),(1341,139650863104025),(1342,114852675792889672457035836),(1343,1148524020133863577),(1344,869292046472691846),(1345,108203214751036999385817126),(1346,9372067513856114532461),(1347,8523427186985137225864),(1348,7708197101385844351988185782845500),(1349,2596457951153642108186760862728240),(1350,14056833363716612964372),(1351,2535603290470436162648534027829268),(1352,12281241623),(1353,12544339963460102823956),(1354,1040455223880638665),(1355,58337570702943275355152518),(1356,6346382558636177530924),(1357,9187383881097264046233),(1358,3813556047655863219273580453986451),(1359,267426484283635823224025587732),(1360,309517654655852345188011106340),(1361,869294244891959444),(1362,14020102025498287677499),(1363,1144052856702607413),(1364,905319193217540233),(1365,7379400247656378327068),(1366,9187415407943923081369),(1367,3088753),(1368,8560194570494699421849),(1369,70126220838734688173760665),(1370,534847829414918055874192785541),(1371,113643749955255696165109847),(1372,864791192133959733),(1373,66497856833785376866992273),(1374,117659959255191),(1375,11363757331797655191572),(1376,8560194570494699421841),(1377,842268249215500451),(1378,20771662155537440301522509057554415676),(1379,864762055344726080),(1380,797232803100295327),(1381,8486362562051811066006),(1382,123157517115445),(1383,8412679134458977919061),(1384,1148545463831879849),(1385,125352715067437),(1386,103367511405016791560798230),(1387,108203214751036998446268454),(1388,911162558709718157057434427433),(1389,933445479859504793384852684860),(1390,7627067462971090118860004261560356),(1391,16711122996),(1392,107598567364772951415431204),(1393,62870636635070971071570060),(1394,7969961814378463568008),(1395,100066833408053),(1396,136349642924073),(1397,113945612326644796839477270),(1398,6235706646178032681105),(1399,864796144097034298),(1400,8302034742798231740561),(1401,864783495552565301),(1402,1148522920622030982),(1403,7896021704150952878166),(1404,869292046204256390),(1405,1121501872546717721),(1406,1026920782679572580),(1407,1116976278525108265),(1408,7896021708000048857174),(1409,869298092914172041),(1410,963853891261898837),(1411,6752228991040648011912),(1412,127005875314838),(1413,7822234731705210650708),(1414,7010586999660439797894),(1415,819747494782476313),(1416,12544200349122673451028),(1417,999917878961709203),(1418,900812292571865128),(1419,100063679217717),(1420,7084364968756828586048),(1421,9408708775136103604384),(1422,100065759666229),(1423,1008895387510186133),(1424,117659958976631),(1425,17114579119),(1426,1008889887535603797),(1427,13872528070709923864664),(1428,107598235323386772274618404),(1429,815242252061605928),(1430,8523395679932774949014),(1431,16040902833),(1432,13909421561056970113084),(1433,1148541614467588283),(1434,1008916275814670421),(1435,554652452634580279582140833938),(1436,1026919682362179621),(1437,123158255886519),(1438,8412471985915394564120),(1439,316950433453518819314602049624),(1440,7969898756287098986644),(1441,17613995142108063862262407106675228678),(1442,1008905833676054674),(1443,106115691372688),(1444,8191327264457341984921),(1445,92369178271797),(1446,316946806270209086154976133165),(1447,2596457951152867254853227287904276),(1448,6752301060730723270792),(1449,7896017197248293642301),(1450,864774699459543093),(1451,139646634795129),(1452,963870936712544405),(1453,7822306795345958576274),(1454,16040927399),(1455,139648178266165),(1456,13135225789351465885749),(1457,52292277445516784579969158),(1458,2596457951153937301127937294794812),(1459,4726118388084292772628422617169979),(1460,886442141503232741825787453510),(1461,107900466719733738002497604),(1462,2109620692289638907222691686940680),(1463,100067639099417),(1464,972865490711019541),(1465,7121289989798757662854),(1466,27404360046375877854049095322733916357993647177732),(1467,136351522816025),(1468,9334921796642040709254),(1469,846776247359053957),(1470,6051198665896525602885),(1471,1860053724232704050),(1472,14020088505352483135548),(1473,810740302104961048),(1474,119988322832710093093519364),(1475,140200686051478),(1476,140200686051494),(1477,138550612820068),(1478,7261909810680061145035885890830374),(1479,14647012064539806056452),(1480,869297543762387078),(1481,869298635421351964),(1482,972878135094853780),(1483,13577380161132188991567),(1484,1531274456747122755),(1485,1008905833206161436),(1486,972895729294188692),(1487,9371423412789482602512),(1488,1135012671696379957),(1489,250093811727716662957159006212),(1490,886422498856803789577086885989),(1491,59489889687644719326815724927050891286),(1492,13134568228071808999492),(1493,126035018231857714397929491),(1494,292184982837838984368496099348),(1495,66497856833787026402869393),(1496,13134563722822712401961),(1497,12544182333623511719955),(1498,14056833363716612964420),(1499,9408960995959374414023),(1500,15053106174029034176557),(1501,119686534117683002794442758),(1502,9187527986383426224180),(1503,21270041536699583187071434083579592774),(1504,105565330415641),(1505,1031434827398979717),(1506,1008912432087007260),(1507,2596457951153642090159166871412777),(1508,136351657132057),(1509,107599010100150317097525289),(1510,21270183535850636002678484348562800676),(1511,2596457951153310035264936822022185),(1512,118780098020886115820675078),(1513,2596457951153642117196160751337520),(1514,7121294495048188510236),(1515,262469585527588075253608267780),(1516,31240913386209110030563433625758671538044578873348),(1517,8523265057397478129798),(1518,76171514163677233965932569),(1519,13134644787066249257001),(1520,138555176222820),(1521,7969930299079226622021),(1522,2596457948433448315573356393431088),(1523,279805582444985181619504750612),(1524,9334921796641772249222),(1525,12544330956260780974100),(1526,11544125607),(1527,567041827403446286853348728966),(1528,17114194087),(1529,1040434329870999715),(1530,74961259858749671374733432),(1531,14056968488198980911154),(1532,1135009372893569078),(1533,1031427680908943508),(1534,2393596711475411624805697893744662),(1535,2190757759251544686370865824809028),(1536,17114644705),(1537,2810197),(1538,292182262422707962826025648148),(1539,869298093518225553),(1540,869298093518200977),(1541,911162558709727164258098618413),(1542,13614183572338788548676),(1543,972865490711019543),(1544,103367511432038939215175750),(1545,534854781217969167059612000392),(1546,1121498570185777213),(1547,13134590743870720876589),(1548,13134969048988400787554),(1549,59155027327946957275708018381730652258),(1550,1044943426788049029),(1551,972861642219094151),(1552,2190757759251544668352068463411268),(1553,7932969247040181764230),(1554,9298185895994377142317),(1555,1042379669217645936607092088885),(1556,26307452958),(1557,8412553061708635938874),(1558,1044928033289469991),(1559,855784545655709849),(1560,7859177755599434850368),(1561,869298093987963033),(1562,869290396399935622),(1563,58337423101966889293914246),(1564,982954919004746136508650536964),(1565,977381735594664085),(1566,792726454156722215),(1567,972864940955304072),(1568,7969817686545936883848),(1569,140203236270255),(1570,13909331477518141374500),(1571,7221379650771543236788617770205204),(1572,14020102025498287636531),(1573,7221379650771543236786418746949652),(1574,14020102025498220863548),(1575,1032487029973717286405496569941),(1576,777463219196379063835288641562),(1577,1144016570403495997),(1578,104466155413661),(1579,7969817698090406273160),(1580,574473094970082794893888233608),(1581,1044928033423917201),(1582,1148518521636069520),(1583,125358554259593),(1584,105565331554345),(1585,136352328237097),(1586,105564391800885),(1587,7221300422609028972433429892464660),(1588,96720005997258559044681776),(1589,972865490711134341),(1590,127005875265686),(1591,8560194579840548241553),(1592,8560194570494699405465),(1593,9187383869000824160409),(1594,16710795316),(1595,810740300023922713),(1596,93091900251237576618647572),(1597,100067638640665),(1598,2596457951152682773895092763861012),(1599,815246651317002393),(1600,963870387895713817),(1601,9297996777242667491372),(1602,106115422937254),(1603,102762421305909871135760404),(1604,1040457421293019305),(1605,13134590746619634556964),(1606,13134644792563942072356),(1607,8560081978854747472005),(1608,869298094726373552),(1609,13134568225872584187940),(1610,123157517598745),(1611,954863188640956441),(1612,107598235323386771469148165),(1613,140202162528439),(1614,8412580083305594781745),(1615,7822284272946888998961),(1616,7896071249241727221809),(1617,2596457951152719667388187985289236),(1618,2596457951152719667388187985289241),(1619,136904298799273),(1620,1144013822497169554),(1621,1044930232648343685),(1622,534854781218009700555769921681),(1623,628930366148977614360878260285),(1624,8560320671284265549957),(1625,534850852172224981212402352262),(1626,1026926280237154329),(1627,13171538285659498971196),(1628,810742499315785787),(1629,1135006073687089211),(1630,316950433490434824910536146980),(1631,140200686051497),(1632,110620845065370569225388077),(1633,900812295256481924),(1634,140200014897321),(1635,70124781871093701105991844),(1636,7084252354570109820987),(1637,1499271),(1638,13171524772660922433586),(1639,107598862557726223549145156),(1640,37782658519623655907237908),(1641,20771662145633012960815346511126167597),(1642,136904768757913),(1643,2596457951153199170125421045161996),(1644,93091900251240875354857492),(1645,7221379654700699738004498948890644),(1646,881516071130456509336536031252),(1647,1148524020469555370),(1648,869294244422123557),(1649,933445479859576853178115334164),(1650,14020102025499026227260),(1651,124826092412245835076223026),(1652,107599010140684363212816420),(1653,126459139391593),(1654,1044950023857815697),(1655,810740296265924657),(1656,75263602228335191608819848),(1657,107901130937641026630336562),(1658,1135043453593165925),(1659,1135043460841013357),(1660,13134824933800324931682),(1661,1144013822027309205),(1662,105565196853289),(1663,139650862686333),(1664,819754092590432297),(1665,1116992774420733993),(1666,127006345191587),(1667,66800973817955370804969525),(1668,765085634516765142389776416804),(1669,11363748325148156264468),(1670,1117018063188656233),(1671,846776247359185044),(1672,103366240018453),(1673,100616455266451),(1674,869294244891959449),(1675,21270183535850635891957489159732084809),(1676,7121298999746992775321),(1677,114852675792889672456699949),(1678,21269940117223320082518768093653237833),(1679,107598567396306946577735716),(1680,1121524415822626856),(1681,8523427183136846692498),(1682,16980353052),(1683,1148521271623344285),(1684,9187343339894994173977),(1685,815244452360765552),(1686,1135043455740772417),(1687,8519236030275314504138046770479164),(1688,17114521790),(1689,1144052855360430133),(1690,970568567251504534098876243974),(1691,614075690214303884465992040492),(1692,17114603583),(1693,702630268661768220),(1694,6973684503757633945628),(1695,9150400302811999830056),(1696,140202229817542),(1697,136351522816065),(1698,1117010361103949877),(1699,103367511472574634396393545),(1700,963880279406862408),(1701,113643749955258445145481289),(1702,7896062250843532353688),(1703,815246651652546713),(1704,267426182052122370021991555097),(1705,125357748330601),(1706,1144051210186719272),(1707,11400574281844173340708),(1708,68915450200581002192322588),(1709,569519521424157798756376035400),(1710,140200283398255),(1711,76169005118275377398055036),(1712,9298113881829370470453),(1713,7969754636150751002769),(1714,1116963634477465665),(1715,1071983719269867686),(1716,1116998272919339128),(1717,136351657033793),(1718,1135007169977983041),(1719,963870383936290881),(1720,7969898749689559416977),(1721,1117002670965063745),(1722,14899970075),(1723,7969714099905478402181),(1724,136904835653801),(1725,841825826218405933858657837069),(1726,174245343525688410133942157300823287627796)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2442044,get4 s2442044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2442044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d025e6c57f1799 0x5ec0ba8077029a 0x12a45304d7f9402 0x34d26c0c0c314c3) (w 0x33c5d14d35833a 0x15fc6258545018a 0x18d2062c4b707d6 0x9f2067c4e90b82)) (q (w 0x25ac5954d8386d6 0x217c1724d8583aa 0x361e0fd836917e6 0x2b526c4c6131ab1) (w 0x36c3ab4d8b81f6 0xdb45f982e501d6 0x2521b6c82b03f6 0x211a08cc0450232))) (q (q (w 0x17ec2414bf38c1e 0x363e02e82509b1b 0x15a448d8ab31aa5 0x343e1ba8d0e9567) (w 0x23da681c23b1a05 0x39c4ef48f78786 0x36460de8a7693bf 0x2782368c3770da1)) (q (w 0x187454149e186d2 0x351e30e8d469507 0xef2694cbc11a51 0x6fc57843bd86e6) (w 0x251e1a2894695e3 0x26c25d6c61d1759 0x14c03849b18992 0x2d8e0078b6280e3)))) (q (q (q (w 0x361a0d2c0070349 0x15bc4e24d878c12 0x1576265855c938b 0x19255ac0071569) (w 0xdbc54e40658322 0xf961f28ba2953b 0x2ff25d1c337195d 0xdbc6bf4bfd8c3a)) (q (w 0x34762ba8d1c995f 0x26c2203c5f1080d 0x18744e249b18b2e 0x101e2348406938b) (w 0x311a6bfc60f105d 0x21022ddc3f10b76 0x10da623c60b0c1e 0x13a40624d939552))) (q (q (w 0x3162dc84b71a2e 0x365618d83110fe1 0x20a41b48d3703a9 0x1a9635287309a6f) (w 0x106020803f0aa9 0x35da398c2011abd 0xdc0094d5f81da 0x274e07689d29aef)) (q (w 0x23b25fac0dd17e9 0x34a26cbc80314e6 0x1542694c3c3060a 0x14d460c4d998a76) (w 0xdac1b487ce9833 0x1f441b788109b37 0x88c3a64d9d9b36 0x152e2fe854a9b3f))))) (q (q (q (q (w 0x368600680070ea9 0x189a6d1c34f1091 0x285a6d2c583095e 0x368a50bcc8306aa) (w 0xf942a44c8386ae 0x369e304880a9b47 0x366c304827d0fd1 0x366e224897284fb)) (q (w 0x9f26d4c1431439 0x5926d5c38f063e 0x36a63b286711b52 0x20b441481010fdd) (w 0x18f43048cf69b5b 0x36a430984ed0c62 0x13b418f831b1b5a 0xe3c0908dab019a))) (q (q (w 0x36ae2e3863c9b53 0x1824478851b11c9 0x36be30489108a37 0xf84372451b8a36) (w 0xfd61fa8ad50e1a 0xc7c1828d2910c5 0x1fb408087e8860b 0x1c36191836b1a7a)) (q (w 0x1c341978bed05e1 0x34a627186468e1b 0x36c61788bed066a 0x19ac2a14db3921a) (w 0xcd4304851b1016 0x1d9433881650286 0xe3c6d985bf0c7a 0x146e27680cd04de)))) (q (q (q (w 0xbcc07d83f51461 0x293c338816502fe 0x1bfc2f6862d0b8e 0x2c4465286fd0dea) (w 0xe3c28d8469095a 0xc1438684ed019a 0x36a4137831b063e 0x1ba0b2c121071e)) (q (w 0x7613a8273003a 0x5fe274844b08f9 0x36aa0b2c3c702c9 0x1e2c4b943c789d2) (w 0xf140b243f59136 0xf16694833082cb 0x193c28dc6091211 0x5960b285c78ca2))) (q (q (w 0x13b465185ed1809 0x360c3ee8357019a 0x282445f8469095a 0x2304465845308a2) (w 0x5961c781650b8e 0x34fc4e8849f05c9 0x2f446cd449f9016 0x722e3c26104be)) (q (w 0x19ec2e3827502fe 0x1d9435781a11a6a 0xcfc31b875f144a 0x1764325417f8c5e) (w 0x29cc4708a310a0a 0xbcc405822701f6 0x1d64527831b05e2 0x12b448485bf0c6e)))))) (q (q (q (q (q (w 0xcfc4148a0911ca 0x37c17241a18c5e 0x56c405849f03f6 0x282418d82758702) (w 0x218c36c81210342 0x2c44214449f91e2 0x2564276875f144a 0x1b6424f87e9019a)) (q (w 0x1b641c8838f0c12 0x194428d416582ca 0x22fa0b2cdaf02ca 0x592214c4511822) (w 0x22fc1fa4165863e 0x29846018d4687eb 0x35442fb8d7c893f 0x10a228dc57f096e))) (q (q (w 0x34e441f45c788a6 0x28fa33dc31102ca 0x4046ca478b89c6 0xf0c53d47dd8242) (w 0x59633d8165147f 0x179a142c0730509 0xa742ec467b8e6e 0x1d3c34c8c0a853b)) (q (w 0x20325e8c57d1623 0x328e3078d2d0202 0x329609081650636 0x32943eec7dd108d) (w 0x28fa652c311063e 0x59465289130c1e 0x28fe3278d6482cb 0x9f2652c4b911e1)))) (q (q (q (w 0xec4178427d84de 0x298e2bb8a629a53 0xeea696c5170c8d 0xb244264d35830e) (w 0x79c5324d39858e 0x208445788eb1acb 0x1c00784a49b07 0x40440144a5801a)) (q (w 0x366e38b8a689b2b 0x29637380a504ad 0x10da6d4c1c9064d 0x211a6d5c43f10f6) (w 0x2f844874db395be 0x27ae30189ea97c3 0x2b7c4fc4be197c2 0x17d46be49f99b66))) (q (q (w 0x2b7e2dc857f153e 0x10d621a8c5f0879 0x3fc36b840915a9 0x239a07fc3e514da) (w 0x2122204c83d0c1e 0x23ea5c5cc471716 0x317e3048c478c26 0x1f7618f83110fb9)) (q (w 0x176220fc6db083d 0x11d406245d98a9e 0x1c645128d7d158a 0x15fc1f58a7d0ebe) (w 0x240c54a88b7096e 0xec436c862f0bb2 0x1e6c62f8a090c86 0x33dc51f88a3118e))))) (q (q (q (q (w 0x184c18889f90c62 0x18244058cc51212 0xc1418d831f0fba 0x1f7430488e50a1e) (w 0x68436c40c5863e 0x1bf43f482750e1a 0x18c467b8a3f08d2 0x12b4309831113f2)) (q (w 0xc6c062848f060a 0xc7c3ee86090242 0xc9c5c7867c8343 0x112412e83f3003a) (w 0x1abc512817f133e 0x1d7c0ce81270d82 0x29f436487590eca 0x2bd436c80970c5e))) (q (q (w 0x36b415881a10762 0x12b437e87e904ea 0x484062848f08d2 0xc14665831b02ca) (w 0x228c463879b18be 0x27e43188cf7147e 0x182448486130622 0x1824478831f0fba)) (q (w 0x29ea00ec31f0fba 0x74062c31f1b5e 0x7f401c401d8786 0x27c0ba405380a6) (w 0xcfc3ea412782f2 0xd343e8416586ae 0x2a64408417986a6 0x145c0a5417982f2)))) (q (q (q (w 0x251403a80948297 0xec413e870c82ff 0x1b6419f8ca2833b 0xd5c651419d833a) (w 0xc7c18287dd033a 0x7600e81210636 0x3120cec1eb1871 0x179200ec3c3003a)) (q (w 0x3161588c0b184a 0x170c0d0c1e71925 0x9f60fa825284eb 0xc6e62d89fb04a5) (w 0x2342142c1fd0509 0xf8c24a45178b72 0x1cbc2e943e187c2 0x15e42aa467d88aa))) (q (q (w 0x23d2364c619080a 0x744178470d837e 0x19345988b268e5f 0x3bc26881408fbb) (w 0xc7c18e87a89207 0x1fdc19087b2928b 0x61408d4945928a 0x18f43178c2a8237)) (q (w 0xd2443446398c72 0x267e50b8895102e 0x2eba4fdc26b03ad 0xc1c4454a178702) (w 0x8a44fa4a7b90b6 0x2a562d3856493eb 0x294a54cc045183d 0x170c4954a538b86))))))) (q (q (q (q (q (q (w 0x223444a881710d2 0x2e3e18387ae9663 0x24016811f1b21 0x307e1118b62975f) (w 0x4e2612c9b714c1 0x44085821101b6 0x38c58c4c2b8012 0x2514303889281c7)) (q (w 0x328e4a288929873 0x38e07780e31871 0x16e465e8d091a15 0x21a456385ac9873) (w 0x205c44b85c31422 0x3743a181f103a6 0xc043fb87b3109e 0x30c0ec8cfd0632))) (q (q (w 0x224c07188330066 0x2254308888d0c0e 0x2bcc41941d38c1a 0x2846303889301c6) (w 0x7c41c680e916a9 0x18340e980e31066 0x74e50886071126 0x74c3a180dd16a9)) (q (w 0x20cc01986071126 0xc5c44940e381c6 0x28462be8ce883a7 0x1972579c5cd1b31) (w 0x2abc3134b55828e 0xcbc14e8644955f 0x24c44a189569997 0x1b4e36986f092af)))) (q (q (q (w 0x33a62df835f0c79 0x1f5a685cbf70c75 0x2f043fb4d7d86d6 0x26e416f4afb95f6) (w 0xcc413d83349373 0x2f060808c6484f7 0x2d0a6ccc62f0a05 0x14dc29c82df1766)) (q (w 0x140c4af866f09d2 0x1c5438f871d158a 0x7c1f58a650952 0x27da5a1c4690b72) (w 0x112c2a64dad822a 0x2442225c5c504f2 0xbec4314db38626 0x223c4234db5908e))) (q (q (w 0x36d4449488f9126 0x1d2e4a5874a9b6f 0x24f6541893d1925 0x32da6dcc60711a9) (w 0x6f41cf4cb78b86 0x2f7a6ddc3dd07aa 0xe9c4b54cb7996e 0x36fe08784a09b7b)) (q (w 0x186429b853501fd 0x145447a40ff8956 0x29b2522c49d148a 0x4f21e3c5b7078e) (w 0x45417789ad0df2 0x224225fc063097e 0x165c12a45b78afe 0x2cfc2a346f980c6))))) (q (q (q (q (w 0x2cfe494863c94db 0x25564d3894312a9 0x37062dc857f0a89 0x250c4d381e114a5) (w 0x370e3268a7c94a7 0x256e194895b0c6d 0x2bb60868aed18b9 0x363e1118d8f18b9)) (q (w 0x440868acb05e5 0x37161f3854c9597 0x23b64838c0111d9 0x10da483c0db160d) (w 0x371e0758b078802 0xd54544c5c31511 0xcbc52582689b93 0x292e50c8af90cd6))) (q (q (w 0x2be26e5c4ed17d5 0x37361ee83d7074a 0x14e410b825f039d 0x85e6128ae0839f) (w 0x3f2612c0c31b95 0xd2468d40fd828e 0x373e2df8ad89a37 0x9f2671c5b919c5)) (q (w 0x15c658427d8446 0xd941cd8d189963 0x37461b38c909a33 0x19aa6e9c37f1865) (w 0xafc1cf4dd58736 0x2b926ebc3dd07ae 0x8b41784ae58992 0x376e1cd832e9bb3)))) (q (q (q (w 0x121e24384890281 0x45457289b512a5 0x18bc68d448980c6 0xcc627183309bbb) (w 0xe7a56fc4a915bd 0xd9c6dd83d70582 0x378638d8a7c9bbf 0x352a6f1c1e7042d)) (q (w 0x19343cc4de58b12 0x1df402282f49bcf 0x13b45b2477d808e 0x34003875c9bd3) (w 0x15f43cc4deb801e 0x7043ae4ded8f2a 0xc3448b876b027e 0x3c0038045001a))) (q (q (w 0x188c3be82e70086 0x277c09c4def894e 0x6cc021800f008a 0x9540fc8dec9be3) (w 0x11c021800d0ad2 0xc2c3b883010ef2 0x183c3d040478efa 0x1dc6186877c83f3)) (q (w 0x4e40618dcb03f1 0x37ac0e08043008a 0x189a0fcc7710ed6 0x37bc3be861b008e) (w 0x1dc61868da0808f 0x24c40fc87391be2 0x1c00680470e92 0x11e169877d001e)))))) (q (q (q (q (q (w 0x1df41738623122d 0x143c2524047808e 0x3c003800d0e4a 0x11e0238deb0f1a) (w 0x12602480450941 0x26243b881c11205 0x224048808f008e 0x1df400780431bd6)) (q (w 0x11e3be83070f06 0x11c044c3010ef1 0x379c3d040478efa 0x1df43078088811f) (w 0x3e2023c047011e 0x182409f8a99036a 0x10c022801d0ed6 0x1c39f80470f3a))) (q (q (w 0x1ce2044c00f001a 0x3340ec87791546 0x2f9c25880c301a2 0x16542cd88ed0f2a) (w 0x329c3158da10f0a 0x1140448783137a 0x11c3ce877d0086 0x3c00680070e7e)) (q (w 0x11c304879c8113 0x246184877c811f 0x16820fcc54f081d 0x153c2d1440f8a9e) (w 0x10462a78410894b 0x23b2258c54f1235 0x158c47645658aca 0x159e2b388ec8ac7)))) (q (q (q (w 0x8da11cc54f0471 0x153c36342378a9e 0x163e2c788ec8b43 0x23b22c9c59311d9) (w 0x165447645978b2e 0x16462c888ec8b2b 0x16922acc55911d9 0x8ac47645a38a9e)) (q (w 0x16962eb88ec8457 0x23b22adc55b11d9 0x8c4476440b8816 0x89611288ec8463) (w 0x23b22afc55f11d9 0x8cc47642298452 0x8be11788ec8467 0x23b22ebca5711d9))) (q (q (w 0x290447646c794aa 0x1dc656888ec8ed7 0x23b23bcc9c911d9 0x21dc476478397b6) (w 0x1e364ea88ec8f0b 0x23b22b0c56111d9 0x310c47647959492 0x21de4cc88ec8f43)) (q (w 0x23b2481c54f19d5 0x348c47644998932 0x246e59688ec922f 0x23b211ac54f0469) (w 0x348447649899a0a 0x27266b388ec9333 0x23b24eacb0911d9 0x26c44764425884a))))) (q (q (q (q (w 0x201e40388ec9363 0x23b22aec55d11d9 0x153c41241938326 0x290653988ec904b) (w 0x23824b3c96711d9 0x28e447648e18a9e 0x290e52188ec9473 0x23b235bc6b711d9)) (q (w 0x2a1c4764a4998da 0xa662a7829894ab 0x23b252bc54f1ab5 0x361c4764a739912) (w 0xdb61b688ec950f 0x23b237cc6f911d9 0x153c6654a95952a 0x23b64fa88ec9533))) (q (q (w 0x2b2a14ec54f0539 0x153c59749f58a9e 0x153e2a78c009597 0x1df2023c0470f39) (w 0x3400387430606 0x3c0068713001e 0xbfc3a0479d800e 0x1d54048871295a3)) (q (w 0x114021879d137a 0x3c0068007008e 0x1cec30380888087 0x3c003800d0092) (w 0x10e0218799008e 0x1d543be808f15a1 0x34003804309b2 0x3c3ae8047001e)))) (q (q (q (w 0x3792003c00d000e 0x17fc547400d8c9a 0x2a4c31d400f8bf2 0x1ae4496866f0ebe) (w 0x3541ae800f05be 0x1c009400f89da 0x10e28b88d48027 0x143c5048af113d1)) (q (w 0x1c04a4045800e 0x126003839e808f 0x2532044c00713b5 0x1c4a5408f800e) (w 0x25600386e28123 0x27a21cfc0071619 0x1c5064517800e 0x1df60038af48dc7))) (q (q (w 0x732373c0070dcd 0x1c54b41cd800e 0x1e760038a808f33 0x2de20abc00702ad) (w 0x1c3c1492d800e 0x1a0600386808f07 0x30d24a5c00716e5 0x1c0c4494d800e)) (q (w 0x26ae00389aa8313 0x2fa24dec0071845 0x1c61b49db800e 0x60e003818293d3) (w 0x2be2385c0070e15 0x1c5c84a09800e 0x10960038424941b 0x254a469c00711a5)))))))) (q (q (q (q (q (q (q (w 0x1c35b4953800e 0x2a060038bee8d6f 0xc6a549c0071965 0x1c0bf431b800e) (w 0x29600380a482ff 0x36ea0f6c00703d9 0x1c6bb4a97800e 0x1d2e003874a95a3)) (q (w 0x292a516c0071459 0x1c33c4a4b800e 0x2bc60038dd68cf3 0x377a244c0070911) (w 0x1c6e64af5800e 0x2be66dc8908800f 0x1e72584c2c115c5 0x2c365788a970356))) (q (q (w 0x11a596c2fd1011 0xf5c14981850156 0x293c49d8ba6965f 0x2de6307890a96e7) (w 0x14845344b9195a6 0x2e9e202861d15aa 0x2ece5d980d707c9 0x36525edc229008d)) (q (w 0xb7a5f4c7bf062a 0x2fa447a4bef8686 0x300630188f297d3 0x1be2611c111008d) (w 0x16f46c14c358456 0x191a61bc8eb1042 0xc5c4784c438a2e 0x2a5c4394c6d9802)))) (q (q (q (w 0x2cd2644c3370686 0xf6a659c6f70912 0xd9c54b4ccb968e 0x141451d88f499d7) (w 0xb7c3588a4f0926 0x94446e81d908d2 0x89c07d81150266 0x1ac600f8953136a)) (q (w 0x1ac4682cb3b07b5 0x233c06a88f11966 0xb246e987e31912 0x23c45668ceb10e6) (w 0x23d41d58d2c8d63 0x26ea358c6b11412 0x1ac44014acd8bb2 0x300447987bf18da))) (q (q (w 0x1ac660088f10632 0x23c435883131115 0x7e417746b19802 0x254c09f44bf897e) (w 0x2740548ae29803 0xe8c5a3897512a6 0x2b8e111866b13d2 0x84c1eb82b90305)) (q (w 0x60e1b38dd10736 0xd9e28b8d2d008d 0x1ac6479860d0d61 0x1ac441f860f11e5) (w 0x18c59a88ce8d63 0xc7440148f38c2a 0x32262058dbe98db 0x23d2690c1e115c1))))) (q (q (q (q (w 0x13b46694d238202 0x359e0e480049ab7 0x120a6bbc2970585 0x1c64337875f1702) (w 0xfac2c3854d0e3a 0x19a633482de9703 0x18f26c1c3451255 0x21ca6c3c35d09da)) (q (w 0x15fc5068b430c5e 0x3c46e88af0fc6 0x1e3c25384cb09b6 0x18ac35888c1113a) (w 0xd6c2ca8607119e 0x23bc2df888b058e 0x11d431d478f8d62 0x2834439862f0c02))) (q (q (w 0x31e446780d50fc6 0x24cc4af875f0c0e 0x14d4646871f0e32 0xb1c1ad801f0f1e) (w 0x1ac447785bf1116 0x23c430288eb03ce 0xbf418087bf1006 0x180641082fb05fe)) (q (w 0xf6a3c7c60511d5 0xc643df489d8366 0x23045f488f09183 0xab42e58b4c9183) (w 0x270440185931376 0x200a5a1c8f513c6 0x2d0c445830f13c6 0x172c10a893e9687)))) (q (q (q (w 0x19141788a630a6a 0xe9c40185690b26 0x23d43ba89e31382 0x24fe358801f1686) (w 0x237428284a91461 0xbcc52f864701f6 0x28c630388cf074e 0x28c25a1c63308f9)) (q (w 0x233c61b8715149e 0x7c47a87750c0e 0x24fc457853f0d62 0x2084300885b1182) (w 0x293c51888f48eeb 0x181c4678c370e2a 0x24fc457853f003e 0x2084300885b1182))) (q (q (w 0x3ec5d388dc9463 0x27dc6d684791b2e 0x31e4439863d0762 0x1c642fc862f0ebe) (w 0x181c4678c37179a 0x23d4518888b061e 0x22bc2bf87751a12 0xd6c29f81e7127e)) (q (w 0x16fc460860110b6 0x1dd63c786b11042 0x1e3e29a8ccd1925 0x222a3bac77511dd) (w 0xc5c401831314fe 0x23c4300885b1182 0x45419646018eea 0x1dd62be88ee865b)))))) (q (q (q (q (q (w 0x1092460c3a71481 0x24fe2cb842580c6 0xbca300c60111e9 0x23d2518cd91168e) (w 0x294c3a44b4d970e 0x26044774be994ba 0x21cc3178349186f 0x184c37b88eb12ee)) (q (w 0x186441086b10c2a 0x23c45a6811511ba 0x25de300883f0c12 0x184c37b8c3711d5) (w 0x45446e86190c2a 0x20fc30488f1169a 0x25dc3f1835f0c02 0x1ac24bbc8210d62))) (q (q (w 0x30de30488f11416 0xd846948bed1bb5 0x25dc317887311ea 0x25de300883f0d62) (w 0x23d443983b11b61 0x23c2649c6b10c5e 0x180441f8609063a 0x342640189771116)) (q (w 0x10dc37b80ad15c9 0x105c25388af0c2a 0x1514313840307ce 0x23c430b805d0aaa) (w 0x25a42b685350c12 0x1d643af893b0e32 0x184c47585c30c6e 0x854684822b18ba)))) (q (q (q (w 0x222c4c6882106aa 0x23c4358863112ee 0x324c300883f0c12 0x189c30a86f6882f) (w 0x15a468d875f12d2 0x20845a28c5b11de 0x18c44bb888b131a 0x21cc0868c930d62)) (q (w 0x1864178877d1a52 0x105c17a811511ba 0x180441f860911e2 0x23c44bb888b18da) (w 0x23d4300883f0c12 0xf4c148891e882f 0xe844f78d1519be 0x285443987e31116))) (q (q (w 0x18c419b834906be 0x180441f88210d62 0x1854467429191ea 0x18f44bbc4ed123f) (w 0xc2c4014a158d62 0x1824478841710b6 0x18f2636c601107e 0x1ac430488f11416)) (q (w 0x34261b08a969927 0x1824478841714f5 0x20fa6cac601107e 0x358a61bc601186e) (w 0x43c48e4d63837a 0x95c1288597168a 0x8a430488f111e6 0x36661658d989b2f))))) (q (q (q (q (w 0xd84467887308e2 0x15140ec82e50c2a 0x28246cb85350eb6 0x4f40a08c3f12a6) (w 0x186c35884a711e6 0x1c643ac860911e2 0x282c3134d978ebe 0x1ac43af89691b2e)) (q (w 0x1dd420b885b0c36 0x18244788c6d1b2a 0x33e2505c601107e 0x1d242fa8d15134e) (w 0x285431386370fc6 0x216c30d86b1186e 0x36543ba8291082e 0x180441f860911e2))) (q (q (w 0x25dc3f147759416 0x129c479814113de 0xf0c5058c930eea 0x182447886b11b2a) (w 0x180441f8c6d0522 0x346c494800c8eeb 0x20fa494c62f0c9a 0x1dd24bbc6010c26)) (q (w 0x1ac44bb88eb0b86 0x289c64947759042 0x22bc59a83eb090a 0x30c148860911e2) (w 0x233c07387e309da 0x180441f877501de 0x25de35888210b86 0xcc466f829d0c95)))) (q (q (q (w 0x1a22198c3610742 0xcc443982cb0c5e 0x1c6429a854508e2 0x222c30d857d0c4e) (w 0x105c42d8969060e 0x23bc326863d0ebe 0xa4441085c309da 0x3bc467860911e2)) (q (w 0x20fc3ba80e70fc6 0xa4647a86b10c02 0xa44198c2250df1 0x25dc1858803168a) (w 0x1824478841710b6 0x1dd407580db0eba 0x23aa148c601107e 0x180441f82910c26))) (q (q (w 0x105e19088028523 0x44172861501ed 0x2cec17847758016 0x1efc186885b0446) (w 0x20fc30488f10522 0xc7c44549778c02 0x23c414887bf12ee 0x105c300883f0c12)) (q (w 0x182447882910f7e 0x26aa4bbc601107e 0x2a8c4454a0b86ee 0x20fc14887bf003a) (w 0x180441f891f0c02 0x180441f87e31736 0x316c5a3497792ee 0x15a42b9822b1482))))))) (q (q (q (q (q (q (w 0x2cd659d8a40942b 0x13b437e85f716c9 0x185c30a88cf194a 0x216c4458a15166a) (w 0xc84186831f1006 0xa443df897706be 0x23bc32688210b7e 0x180441f860911e2)) (q (w 0x311431349778d62 0x189250ac5ed0bea 0x18dc4c0875f0e32 0x80c475857d142a) (w 0xa443df83211006 0x23bc32688210b7e 0x180441f860911e2 0x32944bb81d90d62))) (q (q (w 0x1efc300883f0c12 0x283420b46258522 0xd241af88730fc6 0x1efc00e888b0c4a) (w 0x182447888210522 0xa463588601107e 0x111c02786d308b9 0x20fc148891e809f)) (q (w 0x8c45c442918c02 0x111e08a89d4882f 0x186430d88dd10b6 0x17462e46018c2e) (w 0x1b4e08689f68c4b 0x5d2410c3b11531 0x82a044c1270112 0x614179412781ca)))) (q (q (q (w 0x160c21288ae830b 0x2672105c5690ada 0x14d42dc8dc10e36 0x22bc47588ef07d6) (w 0x18ac2ca859f0b36 0x32cc42d48dd8d62 0xc4c1808b251116 0x17ec6e0497788de)) (q (w 0x370259ac3eb0906 0x23bc1f58483136e 0x17d42fb859f115e 0x181447588dd0c56) (w 0x23c406a86b109da 0x4dc46ec4a712ee 0xbdc55a875c92ef 0x8ac08a8a71135a))) (q (q (w 0x26dc49f891c936f 0x119c21b49b7894e 0x1d7407683f91ac6 0x18c3bf8291183e) (w 0x119c0d58c4088cf 0x12fc48e841100c6 0x1efc445885b136e 0x23c418c83130602)) (q (w 0x129c46e88cf12ee 0x45459b8b9c88cf 0x129c62b86150dee 0x12fe30488f111e6) (w 0x1d74110895307b9 0x343c4ca80eb01b6 0x12fc53d82bb06ea 0x1824478829111e6))))) (q (q (q (q (w 0x12fc592891e897f 0x119c41f860911e2 0xa04525826c88cf 0x3dc1e9802d0236) (w 0x89c15d80bb05da 0x18c44ca8b4d01ef 0x56c3ba86131a1e 0x222c30a837503f6)) (q (w 0x1efc18c883f063e 0x2d3208dc6b10522 0x46c013875d0176 0x7ec1ba8d0f0eea) (w 0xc6418f883f1116 0x46e3df815b0522 0x46e08d8d2311e1 0x3254186860911e1))) (q (q (w 0x46e3df811b10b6 0x1bec2fa89331b81 0x15fc2428ac5097f 0x76463988af07d6) (w 0x46c23385b9001e 0x35435884ed06ba 0x23bc37bc609107e 0x233c30288eb11bb)) (q (w 0xbec44582bb0c0e 0x216c1488609107e 0x1d2400688ee91e7 0x1ac41f584851262) (w 0x19346718b26923b 0x22bc638859711de 0x13b430988eb123a 0x7ec06180ef119e)))) (q (q (q (w 0x29ec41f82bb1a1e 0x23cc47883010c02 0x119c14886b110b6 0x7ec0ea48af8236) (w 0xd741a5883f10e6 0x46c14886b1066e 0xd8c54b48f3915e 0x23cc6e1862f10e6)) (q (w 0x1d244a188f5074e 0x82c477864d0c4e 0x22bc23382910576 0x82e08d86010d62) (w 0x30c439836905c9 0x1d245b289570c5e 0x15a4467862709da 0xaf402e82590c2a))) (q (q (w 0x263441f81fb18ba 0x222c47a831306ae 0x22bc23382910c62 0x119e08d86010d62) (w 0x254c11386b51369 0x7b430888ce8c03 0x23bc309864d107e 0x7fc30083c30d62)) (q (w 0xa4415d820b11d6 0x82e08d88af08ce 0x4da233c05d1995 0x237446746b58dee) (w 0x23ac62e82bd0c0e 0x23d4457829103fe 0x1bde10588f10236 0x9642cd86b511d5)))))) (q (q (q (q (q (w 0x23bc62e82bd00ba 0x46c47a88af0dee 0x46e148820b11e2 0x11a105c2bd18b9) (w 0x216a35ac2bd056a 0x222c47a82fb18ba 0x353c41f82bd0576 0x1bde08d87e30522)) (q (w 0x7c60f88d8f11e9 0x2c7c439caed11e9 0x4440d281f10eba 0x46c3f182910126) (w 0x36443941f18dee 0x1d74111872c90e7 0x6cc1e98127168e 0x21cc37b826f178a))) (q (q (w 0x49e08d87e30522 0x1d740d282ed1321 0xedc3be805d183e 0xa4447a81f110e6) (w 0x281a0d2c11b0fc6 0x89c516804708c6 0x15c03b8c7304a2 0x694335875d03fa)) (q (w 0x49c445831311e2 0x353c41f81f110e6 0x1bdc08d87e30522 0x27bc5e283dc80ef) (w 0x1dc42d82fb1116 0x9bc6a7883f0dee 0x1de08d87e30522 0xe044d541279a46)))) (q (q (q (w 0xc7c41f885b1116 0x49c4788319061a 0x46c3f180770f7e 0x2d1c1ea40778522) (w 0xdd41ee81bd0237 0xf5a093c88b0522 0x49c3ce81ab074a 0x20fc445885b06ea)) (q (w 0xc5c18e830b0f7e 0x200c14888f10642 0xe94179412780ee 0x1efc148879d0222) (w 0x216c187888b062a 0x200c304883f05fa 0x222a0d2c12700ee 0xbf442d830f1a0a))) (q (q (w 0x1dc4018609107e 0x49a0d2c1a5024e 0x2a8433441ab8c0a 0x78c2dc858103e3) (w 0x13b406a81ab11d6 0x27bc3f1835d11de 0xc543df830f034a 0x182441f80771006)) (q (w 0x49c09b86b1024e 0x1e741ce83d480ef 0xd8c57881a7129a 0x4de1b18b0c824f) (w 0x23520d2c31914cd 0x12bc24841ab993e 0x1dc2a788ca8523 0x118e6538076873b))))) (q (q (q (q (w 0x18ac26cc4d900ed 0xe74334c5950a9f 0x171c6018a608d63 0x135426188a9117e) (w 0x181c45e80d100ee 0x1814461862b094e 0x165400f86b10f72 0xc3c3fe45c7873a)) (q (w 0x156c17846b18b8e 0x3354396c9bb0def 0xbf442a8077074e 0xe7435888851196) (w 0x1ee2358c5c70ffa 0x171c3fe86b1062a 0x135626a80768b8f 0x1ac62e38317118d))) (q (q (w 0x1d762e38313118d 0x23241be84fd0c7d 0x13f62de85b91036 0x230a31fc60d1191) (w 0x22fa27ec4fd0c22 0x189c43684af1666 0x1cdc4a189691b06 0x19345cb88cb0e6a)) (q (w 0x7c27e860d1192 0x231c462858900ee 0x13f63ae88850b8e 0x1ee442a8447117d) (w 0x189c18c8301095e 0x7c5cb873712d2 0x162435887fd073a 0x1efe2e388c7118a)))) (q (q (q (w 0x18fa3f1c3190f71 0x13f42d787bf0c9a 0x13f62e388c7118a 0x18fe2e38319118d) (w 0x1efc0f685bf1035 0x1ff42e388c70c9a 0x13f445e88c50d62 0x1dc31f87b90382)) (q (w 0x230a3dfc75d110a 0x2152401c5bd0c16 0x258c2068a730602 0x18fc3dc81c10826) (w 0x231c46586b10ffa 0x1dc3df88c90b8e 0x20fe3ae8885073a 0x230c6b283eb16d5))) (q (q (w 0x288440d8803107e 0x18fc3dc87bf1192 0x221427e88bd096a 0x1dc46285890eba) (w 0x114422786b10ffa 0x301227ec5c7118e 0x50445f84e70186 0x135c03180450e96)) (q (w 0x22f4465845308a2 0x1e843f180910c1a 0x171c463839d003e 0x24627e88a91196) (w 0x135c1ce840b1489 0x22f4442801d0f72 0x18fe27e88a90c1a 0x231c04883131109))))))))) (q (q (q (q (q (q (q (q (w 0x11431f40918b8e 0x12e425587b9117e 0x232c30688bd0122 0x13f445485c7118e) (w 0x2462058564808b 0x1da022c04500ed 0x109442a44f589ea 0x231c18c83010f72)) (q (w 0x13f445485970b8e 0xc5c3fe4425873a 0x1162e388c7008a 0x1da266c4cd00ed) (w 0x133c03b41bb8376 0x130e2618076899f 0x1da268c4d100ed 0x6e403b45018a02))) (q (q (w 0x6d60da80768373 0x1da27fc4ff00ed 0x142c03b450f8a1e 0x143628680768a17) (w 0x1da289c51300ed 0x118403b45118a22 0x148e291807688c3 0x1da292c52500ed)) (q (w 0x147c03b45278a4e 0x135e26b80768a3f 0x1da260c4c100ed 0x12f403b44c5898a) (w 0x7060e08076897b 0x1da279c4f300ed 0x142403b44f789ee 0x6be0d780768a13)))) (q (q (q (w 0x1da0d4c1a900ed 0x6fc03b41c38386 0x14ce2998076837f 0x1da294c52900ed) (w 0x14bc03b452d8a5a 0x14ae29580768a5f 0x274a03bc53100ed 0x6f4584453189a6)) (q (w 0x18fe2648c888acb 0x612358c1210201 0x16f46b24185830e 0x124630e84908e97) (w 0x73a01fc03f0d3d 0xf0c0f641cf83b6 0x1a7e4cf8b3083db 0x20e23aec62f12b5))) (q (q (w 0x2d22022c0450c1e 0x182441c47bf8a1e 0x200e28783f48fc7 0x176240dc653164d) (w 0x2b4294483f8546 0x109444245298a5a 0x231c18b83130ffa 0x1f8e3f185c78b8e)) (q (w 0x171e2e386151071 0x1864401c8031195 0x110404280830102 0x15f42f1485b8886) (w 0x232422a844f0b72 0x15f4557844f808a 0x16e4606844e88ab 0x20e2436c0451192))))) (q (q (q (q (w 0x13f627e88738c26 0x1752445c39d1471 0x20e43fe8b270456 0x293c189831d0e8e) (w 0x1e4c229888b0852 0x20c3f188c708aa 0x110c04080850882 0x171c45e801d0f72)) (q (w 0x2aa4230843c8f27 0x246c0898839808e 0x21ca445c4c90816 0x22be3f188c70602) (w 0x222c26485111071 0x102c2eb85610542 0x24fc3fe458f8b1e 0x189c3c9858b110a))) (q (q (w 0x293c3a388c50c9a 0x22f42558c111192 0x186422884530b8e 0x1f8c463858f117e) (w 0x22bc42a4451808a 0xc843dc445188a2 0x163e3f188c708a2 0x163c3fe842510e5)) (q (w 0x11443dc801d110a 0x22a2212c5c7117a 0x1922212c42509fa 0x130424e44518a26) (w 0x186421444fd8816 0x171c45e8453117e 0x200a214c7e3118e 0x22f43f188c70956)))) (q (q (q (w 0x21404184410b8e 0x102c24e84430102 0x12ac25a83f51152 0x2140418081094e) (w 0x171c45e84430882 0x22a2040c7e3118e 0x216c43683eb09fa 0x20422a84290bde)) (q (w 0x113c2be8733149e 0x109446188c50c9a 0x171c45e80451192 0x1161ce87e3118e) (w 0x20623081c300ed 0x4fc1ed81131411 0x20e26080630382 0x11a042c4d71501))) (q (q (w 0x764501439d835e 0x80c4c743f58c7a 0x10a61a58b64884b 0xb04637895104b1) (w 0x1eac00e88168883 0x5ac0a5817e8887 0xe04141828b04c6 0x1d5450081f70f96)) (q (w 0x39c00e80f101be 0x113e28a87bc82d7 0x114e3048ae90f51 0x19aa22ac01d01ce) (w 0x1f1c18387af0772 0x5ac22a86b50c12 0x3c406f87550f96 0x1eda0b5c0e7003a)))))) (q (q (q (q (q (w 0x1f0460f8cdb00c2 0x184c421877d0f86 0x1f1c111866b13a2 0x289438c8b8f0c12) (w 0x1f1c32786370ebe 0xcfc00e87cb0c12 0x182457444558c5e 0x30c22a845289fb)) (q (w 0x37c3aa8a010f62 0x16bc073801d01e2 0x110c00e89f302d6 0x8c002416b81ce) (w 0x269c3ad8c4b1756 0x114e29a86171262 0x3fc5d580050a8d 0x220c2cb80911112))) (q (q (w 0x312c66d80cf07e6 0x293c49889a71286 0x1e0431387470e92 0x18bc25c823b1102) (w 0x17240bf40cf808a 0x186c42788430d6a 0x8940eb8263019e 0x21a40fb81c505a6)) (q (w 0x14fc44a864d1402 0x182444988910afa 0x114c3a440cf8702 0xb4c2be80cf164e) (w 0x8ec0e288810f02 0x2804434862f0972 0x182444988910c9a 0x184c44640cf912a)))) (q (q (q (w 0x1d0c061860f019e 0x1ecc22180df01e2 0x2242067c0e702d6 0x184c44a888d0b72) (w 0x33e0b580cf0c1e 0x5ac06786091945 0x118421b40cf81ce 0x5ae0498ac881ff)) (q (w 0x259a0bfc1c3168d 0x12ac41e42638456 0x59e022816688a7 0x198222ac0451365) (w 0x1140434515808a 0x163e0228682810f 0x19922e3c0450d0d 0x11437545d7808a))) (q (q (w 0x199602286e48cc3 0x2dd232bc0450cad 0x1141ef4683808a 0x1a1e022897287bf) (w 0x2f62372c0451775 0x1145eb46eb808a 0x1ee602289248f27 0xf92203c045080d)) (q (w 0x1146d143e5808a 0x1f8e022892e8f87 0x13c23fec0451771 0x1141e344f1808a) (w 0x1160228bb2878f 0x200e23484a908fd 0x20e62e5850b0c85 0xb9242ac60911ad))))) (q (q (q (q (w 0x36c51a485b86f2 0x296408a8b9d18d6 0xc2c433486d94de 0x31ac06e872490e7) (w 0x22160e08a490276 0x2214445c31d112d 0x236c08a82ef03f2 0x22ec25784b511d2)) (q (w 0x129c43983210f96 0xc5c30a884a85df 0x17c5a38a5e910b 0x22a608a81c1027e) (w 0x236c25588e91116 0x1f2c25382ef110a 0x21b2442c8730642 0x186442588e9098a))) (q (q (w 0x2d5c52e486d803e 0xc7444b81c110da 0xc843e588ff110a 0x21b45ab8626910b) (w 0x1f2c18e88970382 0x184446d486d8642 0x1f2c45488e90956 0x129c44288730642)) (q (w 0xc7444b886d05de 0x54404442ef8f4a 0x1354261840c8113 0xf540e180488f4b) (w 0x3582436c36315e2 0x5b40a048738c06 0xb0c05780a70a66 0xf6c322838b052e)))) (q (q (q (w 0x9ea161c1c107ae 0x1ad41da864b031e 0x9ee1bd8678831f 0x3692442c8431411) (w 0x1be4455888b8c32 0x296408688cd1616 0xc4c3dd883b05ea 0x8ac4428887063e)) (q (w 0x22be1838856910b 0x11a45ec3b111b5 0x236a45fc1af0386 0x22bc44348c38a16) (w 0x230c32383a10762 0x19e2457c8db10aa 0x111c3dd46798702 0x2adc18f87ff119a))) (q (q (w 0x215c3288b27063a 0x18c42e44447860e 0x23160e185169187 0x1ffa463c307110d) (w 0x184c46148c9863a 0x184c46848c392fa 0x29643dd48cb8afa 0x111c25784bb119a)) (q (w 0x1b1c2cb88d11156 0x8ac42186b50636 0x1114193444783f6 0x764104825b11a2) (w 0x236a104c28b050e 0x1c64104809f0a2e 0x18dc3ac875f0d82 0xdd4457886f0c5e))))))) (q (q (q (q (q (q (w 0x232c30788d90c9a 0x1f7a04fc38f1186 0xf7404f834b0376 0xdd4457886f07aa) (w 0x236a04fc60f11b2 0xc2c42b894b059a 0x27c15d879d0ffe 0x191204fc8d506ea)) (q (w 0xa1409e829d05da 0x94462b873f01d6 0x317415e805d1b1e 0x111c59384a711b6) (w 0xc7c3ff87bb03f6 0x23541838857063a 0x18dc3af89690c9e 0x27c443833f0c9e))) (q (q (w 0x21bc30788d90c5e 0xf5204fc8c3115e 0x27c42a4209918a 0x1e7428b83d4813f) (w 0x10a142c1af0386 0x27e4be809f0c26 0x236c317883917a5 0x23442be85bd12fa)) (q (w 0x27c40e833b0ca6 0x235404f88870356 0xf5c0d78a08850f 0x7043dd42cd87aa) (w 0xb343ff832107ae 0x111e0a387e2888b 0x236c1d3830b10ad 0x1a363c287088a)))) (q (q (q (w 0xf7241ccb470386 0xeac28b8a090386 0x111436387ff11b6 0x68c0b34287850e) (w 0x1994061869709de 0x129c6b185c70b1e 0x51412f826104ba 0x1d7419389810f76)) (q (w 0x25c165861b061a 0x22641d3851710ae 0xf0c1c785bd0f0e 0x19c43ac86c10c5e) (w 0x236c3268ddd0eca 0xddc1bc87df11b2 0xcdc46a809f103a 0x22142e58b10888b))) (q (q (w 0x45458582511392 0x15f44ea822b021a 0x13be18388570ca6 0x2b5c207821518b5) (w 0x7a402784150826 0x1d6c2a285eb03b2 0x1d3c49d89a70d32 0x188c2de87470e92)) (q (w 0x14d430b80970afa 0x103c0578b06882b 0x3ac66382510822 0x50417681151616) (w 0x2c9c253813f18ae 0x6fc02e84ef082a 0xc1c42b877d076e 0x194c46d831f0f76))))) (q (q (q (q (w 0x207422288870356 0x23544688623013e 0x1a42222c7ff050e 0x43439f8b2701d6) (w 0x19ac0df805d082a 0x290446d8c5d05e6 0xc1c18f88570f76 0x6ac46a865311a2)) (q (w 0x1ffc04f881d110e 0x144c46d41ab888a 0x2824545845700ee 0x129c0e083db054a) (w 0x186c18689810f76 0x13be326862f0afa 0x2f4c2e589bb11b5 0x236a348c64d0afa))) (q (q (w 0x6bc0e18047198a 0x215c34882a507b6 0xde446c862f09de 0x20742de84450356) (w 0xcdc46a88d1013e 0xbaa0d5c7ff050e 0x50407d82e1187a 0xe3c1e883cf027e)) (q (w 0x13be50483da888b 0x29742a68419009d 0x1ac3a485ef0e32 0x2f3c5e3875f00d2) (w 0x19346ee8cd714a6 0xde43ef88d90c5e 0xcdc2be85bd06ee 0x221a348c2ad03c2)))) (q (q (q (w 0xa1c0d58691063a 0x2354468809f103a 0x191c14e878a813f 0x22f452088db0f12) (w 0xd84443831d0ffe 0x29020d5c09f10de 0x21bc46d83b11042 0x236a143c1ab013e)) (q (w 0xa1c464429d8f12 0x25414e4287910e 0xe6c64883d7030a 0x27c43781ab050e) (w 0xd841d082cc830b 0xc2c3ff88c70357 0x1e44504428790ae 0x236a14ec3d507ae))) (q (q (w 0x27c4378185050e 0x168c37b409f90aa 0x7a41f78548830b 0xfbe1a4892a850f) (w 0x2f1a348c1b50281 0x11a363c62f0692 0x114450441b98372 0x184c04f44519596)) (q (w 0x27540868a54813f 0x27c189883a8def 0x153402785ea8f17 0x221a027c6991266) (w 0x24846424791861e 0x130c24e48558f12 0x1c92442c50f10df 0x28c2457c0e501b2)))))) (q (q (q (q (q (w 0x36ba45ec0db021a 0x230e2bf8d5b096a 0x1324462c1c10281 0x243446188bb00c6) (w 0x18bc19b8d150fda 0x20b4172836110fe 0x32a442d89131a1e 0x230e30a88da90b7)) (q (w 0x216e30988ff10b6 0x34c23b81db0fc5 0x269c23e848508d6 0x296447444779262) (w 0x185c30c8a6f0456 0x1fb2463c6091222 0x2326416862f1ab6 0x183c465cb571225))) (q (q (w 0x160c4638d4b119f 0x185446d861311fe 0x21fa46ec6091222 0xd841bb83751192) (w 0x13b424248c9866e 0x353c68787ed0186 0x1532475c61511b6 0x20b42e18cdb1a22)) (q (w 0x160c1f588c911d6 0x236c25a861311fe 0x232630489110c2a 0x1fb46a78a891059) (w 0x193c5d18adb09da 0x160c1f588c9112e 0x236c25a861311fe 0x24c430489110c2a)))) (q (q (q (w 0x23263a48943134e 0x11f433184eb0cc1 0x17ec29c8021018e 0x151466d854d1752) (w 0x8625a858307d6 0x2324275c60f1225 0x13b4275466391ba 0x237630a88db1193)) (q (w 0x353c41685c309d5 0x225a475c61311fe 0x43c433830710b6 0x216e264813d022a) (w 0x121423480c311d2 0x23ac3f688dd08fa 0x1824488861511b6 0x216c48848dd80c6))) (q (q (w 0x11f242dc0630c12 0x216c47484691192 0x1212475c61511b6 0x236c47580c31192) (w 0x23ae33188bb0c2a 0x1e3444b830710cd 0x14d40ec85971a2a 0x184c47f85450a9a)) (q (w 0x23be03186091222 0x30cc6548c2b1411 0x184c1bb8aa30366 0x13aa478cd4f01ce) (w 0x189c47888970c9e 0x1fb447789a70e92 0x182448888dd11d6 0x198c45d8063118e))))) (q (q (q (q (w 0x24442be890c91bb 0x23ae30988ff0c12 0xfd453648dd91ba 0x23be2dc890c87eb) (w 0x1c344d748f187ea 0x198c26b88ba8e1b 0x2b9408a870c91e7 0x11ae23587e28e1b)) (q (w 0x30c67d847f038a 0x23c247ac8a70f46 0x189c3a48943134e 0x1824488861311fe) (w 0x23c647584eb118e 0x14dc47484071361 0x23d45f5847f038a 0x24ec47880c319f6))) (q (q (w 0x229c3d186270e8e 0xfc446386091222 0x236c30988ff07e6 0xf9c48688eb0c2a) (w 0x237633188bb11ba 0x233e30488cf1221 0x2372348c0e70d21 0x233c34887ed1192)) (q (w 0x18c30a88db11e6 0x189a464c6631176 0x182448888eb119e 0x23244988749118e) (w 0x23762308be29193 0x155402385450806 0x165c10a82210a6a 0x44c5048c7104a2)))) (q (q (q (w 0xc1c44b81c1027e 0x33ec654870d10ce 0x24ec38c885b01b6 0x184c47f87590ebe) (w 0x129c4758063118e 0x12ac47486631176 0x244430a88db1192 0x17244f0470d8c12)) (q (w 0x20b468782bb19f6 0x21fc1ab835f112e 0x184c38689590c7a 0x1a443f684ed0c62) (w 0x22ec03188c9094e 0x23bc30a88db0cc6 0x233c275861311fe 0x115c2ee8c1a89d7))) (q (q (w 0x16a42ee867c8cc7 0x28bc20e8181051e 0x2b54541855114d2 0x24ec4d386df1a8e) (w 0x1d1c3a48751149e 0x16a6202853507d6 0x24c42be85b91895 0xc3443345dd934e)) (q (w 0x19f627587cb1b5e 0x2a3a386c5c30c79 0x12e42dc89810be2 0x236c47f80c309da) (w 0x1f2c30a86131a1e 0x1ee445d485b89d6 0x151443b814704c2 0x76c4748c51064e)))))))) (q (q (q (q (q (q (q (w 0x2b7455b85f30bde 0x23fc1c7857d1302 0x1e8c59386131482 0x1d6436085bf0cfa) (w 0x37743af89690e32 0x1934317885b105a 0x17cc25c88c28be7 0x314c48684eb0f96)) (q (w 0x225c6d787ed10fe 0x292c01682e48be7 0x62c05f8ca90e4a 0x3754178822713ce) (w 0xd8430984eb0426 0x244c2f9867d0736 0x225c50588970c1e 0x74461418b8cfa))) (q (q (w 0x62e0c584eb0f96 0x212a109c4d70a65 0x36340f244eb862a 0x29720f2c0d307e6) (w 0x14d40f085bd188a 0x1fb22bbc6170aee 0xd74699887f024e 0x3212093c631068a)) (q (w 0x195c33945f38456 0x19f629a86688caf 0xe8415f8cb90db1 0xcdc1ee83d70a2e) (w 0x21de2c989c090b7 0x1b4641786d10fa5 0x230630b88c10fd9 0x89c07b89e704d9)))) (q (q (q (w 0x9c01682510502 0x2e1c3f640278576 0x1ce40758026805b 0x183c3098d0f03f6) (w 0x4445b1402786ea 0x1dd411189ad025e 0x3de1ba8d0f03f6 0x3dc01380bb0059)) (q (w 0x9e3e68d0f0c2a 0x20e40d78a0907a9 0x134c0a0402d800e 0x89400940f780c6) (w 0x1ce615c895284db 0x35f23bacbd510d1 0x124a3bac77506c2 0x2d0241cc46d020a))) (q (q (w 0x2c8c02348c789ae 0x24611280909193 0x2a7227cc4f90111 0x1b8c1d983b50362) (w 0x14761b780d90a3a 0x14ca371c50b0a59 0x118403b48cf88c2 0x118402348eb837e)) (q (w 0x23c60df804691df 0x23ce0df8a13008d 0x46247ac4bd1a81 0x2904206805d0546) (w 0x29cc37b826313aa 0x24766a9857904c7 0x18641158a5911c5 0x1804233491f8c2e))))) (q (q (q (q (w 0xf6a492c2511243 0x1ade35b892f8382 0x30c01982df0e81 0x2b4c6c1493f83b2) (w 0x210447e88751046 0x1ade5a386b6929b 0x27224a8c8cb1221 0x35410b495b8456)) (q (w 0x235c41487e912c7 0x211c45b88fb11ca 0x2342ed895a92e7 0x296452083a70d6e) (w 0x9144f445db8456 0xd0416d42459242 0x21fc47f882d05b7 0x282235bc90d1096))) (q (q (w 0x135c20749219a5a 0x255e276895692ef 0x189a4becbf511ad 0x15e430b8b730e8e) (w 0x28224c6c4af080a 0x18024c7c3db1882 0xdfc21c46018e72 0xbb45268046932b)) (q (w 0xf3c61749ab8222 0x180400389251412 0x249411389aa924b 0x18c26b813e9357) (w 0x23545d688f89367 0x17d44b249b7916a 0x17445cf49658c4e 0x2bcc2ab84490302)))) (q (q (q (w 0x293c49d89310922 0x189c4c687470e92 0x270620284690c3a 0x6042e885d70e21) (w 0x24ec5b984910aae 0x1c46202861d149e 0x22ec4e0860b1195 0x2d1c04b80c3042a)) (q (w 0xf3c12c840f0ad2 0x4fc25384d905e6 0x176c53f89250272 0x26ac4d98245000e) (w 0x4fc26c89110c02 0x9143008a7f1356 0x26ac09f84d111b6 0x2434122860114fe))) (q (q (w 0x1314474492594fe 0x26ac122813f14fe 0x1cea122c9250c02 0x4fa300c0dd01da) (w 0x2d1c17b4925898a 0xbde122824100ba 0x4fc26c8b871221 0x26ae4da895305ee)) (q (w 0x1d344e0c1f5081d 0x236c24f88fe93a7 0x5b4296850511d2 0x1814003860901f2) (w 0x104c2ed89d30c0e 0xcc06189ab021a 0xe9c1768257048a 0x26ac0888a09131e)))))) (q (q (q (q (q (w 0x2d1c4c749d38282 0x1745a3839e93df 0x280c0e089d29407 0x14d42b78b2893a7) (w 0x101456a85211417 0x288626c89d28a43 0x126c47d85210d89 0x129c51088e511c2)) (q (w 0x26ac07d810d13a6 0x148612281d90bb6 0x26d417b89531249 0x2fba290c521022a) (w 0x135c4c749258592 0x254c09c49ab8382 0xe9c4d549d3936a 0x148445b80631222))) (q (q (w 0x28861d389109357 0x181426d841118b1 0x18c244859f0c0e 0x248a26dc2450bb6) (w 0x136c2908245117a 0x21541c548bd9356 0x24ec1d3889d07aa 0x15ac60b87151176)) (q (w 0x20dc40c85db0a6a 0x26ac26d8521117a 0x44450488b50c06 0x91401981fd13a6) (w 0x26ac26d85211a92 0x36f445d489d8bb6 0x22f64d584db0a42 0x19ac57183a71aa9)))) (q (q (q (w 0x8ec44e88bd0e0e 0x22764d584db0a42 0x148444e86051161 0x300226dc9ab09b6) (w 0x4542658521936a 0x132e50189ab09b6 0x132c2ed8623081d 0x43406e89d289b7)) (q (w 0x9140fa84da913b 0x704268814089b7 0x248e102840e917b 0x176c2658623048a) (w 0x26ac26d80129357 0x2e1c46d44db913a 0x270439f489d821a 0x91426586230bb6))) (q (q (w 0x176c26d889d1246 0x136e12284cb0c46 0x248e01981c1118d 0x10dc2308c5d11b5) (w 0x136c244841109ae 0x167449184010bb6 0x14ca491c24509b6 0x26ae0e08487890e)) (q (w 0x26aa16dc2c905b5 0x27ba215c4d30856 0x134c21b81c108c2 0x12262ed84890822) (w 0x1222359c6b31249 0x10ae26d89230856 0x11c12b82ed1499 0x148462084899412))))) (q (q (q (q (w 0x136e268869512a6 0x25d2491c3a5185d 0x26ae12281d113d2 0xcc4e981110911) (w 0x12262158695048a 0x1cfa34ac23f07b5 0x26ac26d8489113a 0x254c34a442b8856)) (q (w 0xe2a244c245044e 0x132c31881ed115e 0xe9c11389530446 0x136e12282e10736) (w 0x1fb443f86b3164d 0x132c2ed81d9121a 0xe6c1d384a70186 0x4fc24484db132a))) (q (q (w 0x10ac111822712a6 0x232a26dc9d3048a 0x89c4a984cb125a 0xb84305838a8d2b) (w 0x1a544d288af048a 0xcc11f82430446 0xb84244839b074e 0x212a34ac24513a6)) (q (w 0x274c170869509b6 0x1c24483a7048a 0xf6a170c22712a6 0x8fc4a982e105da) (w 0x25da11fc245044e 0x188c1228013040a 0x282412b84cb0bb6 0xb6a170c23f1246)))) (q (q (q (w 0x1f8446f881f01aa 0x212a244c83d10e2 0x188c4bb44db96c2 0x282412b84cb0bb6) (w 0x9140fa823f1246 0x1a5468982e08d2b 0x257c49f42e1847e 0x2b5416483410e12)) (q (w 0x1c1c68c8405130a 0x16743a087010e1e 0x176c30b820303fe 0x248c504825708de) (w 0xcc08680fb047e 0x132c21584ab048a 0x10dc2308cca8d2b 0x1a543948a790e0e))) (q (q (w 0x10ac0ec8ad10e76 0x104411f89231412 0xcc290810d0bb6 0x91417081c10282) (w 0x2d1c0b688ce8d2b 0x7040a0898f000e 0x11bc34a81f30e02 0x504290810d0856)) (q (w 0x103c12282e10382 0x9142ed869503ea 0x282412b84cb0c46 0x1482003c23f1246) (w 0x1e0038115098a 0x92c17b813308cd 0x11a003c245000e 0x6fc09c4133844e))))))) (q (q (q (q (w 0x15cc2bc88b4847f 0xb8602b8c8e848b 0xbde11181f304a9 0x3b461f88f10281) (w 0x10ae25384ab1156 0x10ac456850f14ad 0x20da215c057094e 0x148610084678626)) (q (w 0x148438381f308cd 0x15140758b7c8a43 0x305c2de80a1106e 0x14d445a8819058a) (w 0x189c3a489a70416 0x95412c82270856 0x185c311840f1162 0x22ec3128653048a))) (q (q (w 0x1c44188b50a42 0xad615a8b508417 0x220c105861308cd 0x29d40eb420b800e) (w 0x317469482bd0857 0x82c38382231b1e 0x1c44188bb0a42 0x119e268813c8417)) (q (w 0xc4c41b80db047d 0x220c45d8c5d021a 0x22ea105c20b000e 0x82e105805d18ba) (w 0x28aa290c4c50f7d 0x184c41e85db800e 0x1a5430288e48d2b 0x2f0c057805a8d2b)))) (q (q (w 0x1bdc208808480b7 0x135c21d408580c6 0x1efe03184110d67 0x2c045568d451079) (w 0x8ac37c8d1319da 0x317400388890f7e 0xc4c41e47bf91d2 0x1dae206876a913b)) (q (w 0x233244ec0eb1139 0x129c2688b271b36 0x194c44e81bf0282 0x22be2de854f11ca) (w 0x232e41e854f1a89 0x174003888905ee 0x478c8e918ba 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,1338767792904755849467804898082820),(3,106115154387097),(6,113643639274794003492151369),(7,37782916756040582982565917),(9,10872832132),(14,5704785945),(15,974901),(16,59157542131308132142980326755477463046),(18,129659803073003585993244677),(19,58337423119983486154637340),(20,900812295524974729),(21,125357748953225),(22,106115490046121),(29,9740061028098951421956),(31,163424407381515613989675089924),(32,13208400238713586335751),(33,1026937271662518356),(34,56494238589367620699950238495420882950),(35,11678236816),(36,106115691405456),(39,4739082598037157136290821113590499427693494276),(41,59243748495756043683463301),(45,8449514118147069845637),(50,60453338393663073563123860),(51,139650862620725),(56,69218235057809073017856133),(59,122060287901856),(64,999917878022512785),(65,7933005281335832813721),(66,8449572666592432824473),(67,1823983139865886726),(68,990895284665163924),(71,9408708769088655433885),(72,8560257634633377931366),(74,131403519107230),(76,111225898279994892218408969),(77,465517444485211665817465389188),(79,14228562004),(82,8560149530649933652113),(90,14124386227962115924295612256487645190),(92,130869245464505973024653331),(98,7464550724837109141155108247576621),(103,7084364962158684577836),(113,959372284820365376),(123,7859218291844841676948),(126,124824727087445609443172371),(127,7969898772232433442952),(128,140204444033176),(132,10256632915856673923090),(139,999917878961954963),(140,968374536876777616),(141,869298094457880720),(142,963870386419859607),(143,963870386419851410),(145,8560226109437932511365),(146,16711123056),(147,1144020416613294133),(148,279805582444985181619504783385),(153,824251651749822608),(155,106115422855321),(165,140202497794205),(169,64382199801014222205427859),(171,102815210102916),(178,837755300987019325),(179,3166831053069703132748883200831401373210902534),(181,97318323159199),(183,9150400305012298367096),(184,846764701413179532),(188,810742501396193341),(191,106115691372705),(193,1139516821147672745),(194,72241914931643120795181224),(196,1148524020469473449),(197,17047134377),(199,9408911437119402385577),(201,74960411403094023478378598),(204,703177749821822150881258446868),(206,119989614136321549866778630),(207,96718788228421267281387537),(208,107598382906348209667743789),(210,105563317805109),(212,10805829789),(213,1148524020402397353),(214,977381735259152537),(215,12953329823),(218,10805813401),(220,95668317438109),(221,12953329821),(223,10805780625),(224,12953329817),(225,12953329809),(230,3570132465858042450274347536351285),(231,1022569000003632902621381337123),(233,1116998264999551017),(234,57430913249740348370223257),(242,7221379649562506696173298448048133),(246,3914933431841384546748084184064053),(248,2535568626940742411780187117355028),(252,13423403111),(259,9150400307211321622648),(260,1148524020469465249),(261,60453043250254894217355336),(262,1148536115432972441),(265,990906280720990361),(267,279804977465557526442846486548),(271,10846928735012546469922),(274,92919941062758),(276,96218610196582),(277,100616656707686),(279,96218475946086),(280,100616522457190),(281,100617059360870),(282,94019519832167),(283,819750800968704103),(284,819750800901554279),(287,689133216293068936),(290,109959283810407),(291,105565331554456),(292,2596457948433374528592112544874544),(305,8449509606301105332326),(310,761200156045508710),(314,107599010095646715792498733),(317,106115154419869),(318,8560320675133026279587),(319,837725059920863261),(322,1148524020469440673),(323,107598235323386771469082629),(328,846787561231138974403494821961),(332,7010609527556194762855),(333,105015105847459),(334,869299194305142953),(341,742796666782169733297973993489),(343,102762421305909871135793181),(346,6752296556031584272520),(353,42374254067712748322436885875772424345),(358,106115624304809),(365,34155954888288459867660308),(368,8560081978854747611269),(375,1693493106257633321),(379,8560113508450185797768),(380,104465886920727),(386,12214345753),(397,8560068465856641007774),(406,1148536666665181337),(408,7416352316139158839398),(435,140200685977744),(438,623978303760381189603921281068),(449,1139514621720789020),(457,9150314730021503279224),(458,614067226774209781192432091256),(462,106114550341776),(463,855784545856987280),(470,102816619552937),(471,139654688612505),(478,1139513520800637068),(482,140200484765883),(483,980563363789814047048443854893),(495,4605269960899894172987930842523376364684361732),(496,12618104419557713666070),(498,3726688201035088969732),(503,14020102025498287628333),(506,4237626179888099331469253842434369770838786136),(507,6899906537418279641241),(515,32702359268957250212457692545293912996525304233988),(516,117656066375732),(517,118210990497894),(518,14362935495),(519,1117020815994978407),(520,14362927207),(522,4204000835524537035356263031869370274008137773),(523,1148524020133814374),(527,124523196739431040662667272),(530,815244452360388652),(531,729669461565677652),(532,21270183535853054370840062318959091741),(533,6862986027123139182755),(538,70126110225840185393356998),(540,9297888682611179692156),(544,70124818742059450730348568),(545,864785696656367660),(546,3456909541808766084311906569676564648971132978),(547,2150123604822501335320604474130436),(548,12544182333624451440660),(549,7221280614359363798183568682098724),(551,1148540510727225368),(552,9408708776785438122087),(553,7896017178007041646644),(554,3800475177329927176196),(558,1513254010118275088),(559,1513271052884082704),(560,14027399313),(561,16711753897),(563,959350843336982664),(565,262468981064669255242208034820),(571,38091568504006427437466809384741607941358917754886),(579,65289853509022410830192776),(580,37887338776093386457655931532376457301),(584,103366958029716727928602697),(588,1121506270660337766),(589,9150616477794412150904),(591,31133566520765790011596820),(593,8191327264457341788313),(594,1117020815994716263),(600,125352446599271),(605,954873080286224409),(606,14564384981),(607,103065538362170447883739204),(608,14564384969),(609,16711885015),(610,14564384921),(611,107900798860221651819823152),(613,869295344739098744),(614,14564368585),(615,16711885013),(616,14564368537),(618,16711885001),(619,14564270233),(620,16711884953),(621,13135225793754142924901),(629,139650056658969),(631,869299193029853342),(632,4575269962972861579292),(633,1810645),(634,2072797),(635,1810589),(636,959370087273570452),(638,99516003393577),(639,14832803997),(640,16980353181),(641,15237560108916392214578),(643,1648378493627318318),(644,1827031),(645,2089183),(646,1826975),(647,17114587351),(648,14967038111),(649,17114587295),(650,1783450743219552262),(651,140200686117008),(652,774690062797316140),(653,1427417852666956546035325347934166358295781396),(654,9408681745840482754707),(655,14967054545),(656,1148536115768516761),(657,14966988961),(658,14832836817),(659,14832771233),(660,122060556402833),(661,999920078052524192),(662,122060556402848),(663,122060556337312),(664,990909029500002437),(665,120960776274080),(673,131403183644834),(677,13134568224770857787428),(679,16712007833),(681,108203214796077944535818278),(684,131407277514854),(685,131407277252710),(686,9187528005630316191846),(687,131404995551334),(688,1071984269093052518),(689,130857454321766),(690,7674714822310257369228),(691,130855172620390),(699,316949224232528779857931640873),(710,125357748199465),(711,1765436344710070278),(712,128108473950310),(713,136904835670118),(714,136904835407974),(715,128106594902118),(720,100067035111527),(721,1049464070926041191),(722,140203772993638),(724,62642262883220053145554774862628200454),(726,38690238400107759884599316),(731,864748859594186816),(733,7221379652282700511306904238661652),(739,1805968741356404742),(743,18777596976114776542098490935151214596),(745,1648379043718709294),(746,8449514108801221181593),(747,1841997538375368710),(748,16040444007),(749,64684283618906096328687669),(750,8458074326306743374269866041704468),(752,21436195036172093023793642868339974214),(756,500916914047733688568053822463071360368656),(761,869297544702009446),(768,7896165819339028734038),(786,1148518521636069513),(796,940903345491570527719287128124),(799,968384431072108646),(810,1338738079320908069915986548015108),(811,145692404842562),(812,14499438098204019703812),(813,2535603290470288584192343247396889),(814,14647012050793696116740),(815,819754096349077556),(816,224307486228546),(817,484597983728557160397603940590513384341585),(818,216061149020226),(819,126034243333491482748854292),(820,136900540309606),(821,104465886945443),(822,17114710231),(823,3514709),(824,3547421),(826,3318025),(827,2760969),(828,869295345544568989),(829,126941380519152061321445424),(830,1121489226216284259),(831,3350797),(832,1148524019999678624),(833,3345258794391108064207753862736873961671491588),(834,15385134061506068627506),(835,32039338422149743168847878),(836,15532708014095745040434),(837,7084410014645753479221),(838,3481929),(839,3481959),(840,972877035851686024),(842,8449572656695888519254),(844,3481969),(845,3252517),(846,12544763301824874299460),(847,940910600596104821567476727872),(848,3252519),(850,3006759),(852,3547433),(853,2535558722512516134796365530431500),(854,99139628415845147576139784),(855,3547437),(856,140204444033049),(857,8560194582591139160200),(858,97318390276254),(859,628942455591690751429505859604),(861,108203214782563847118823462),(862,3383607),(864,3383611),(866,1117012014868136020),(867,316950433158352886539915468841),(868,108203325431499792375685158),(869,14020102025498287956060),(870,3547457),(871,3187055),(872,869294787264938012),(873,1148520721598849171),(874,59485062437015105915108400262820184068),(875,3252551),(876,12483231802),(879,3514697),(880,3514711),(881,140202498261152),(882,14610105065593773359110),(883,12819243169),(884,125352446599209),(885,3813588059839979251777158209480600893631021060),(886,3006801),(889,6678482553739794333720),(891,8449433037409784758374),(892,7416352317238737576038),(894,2596457946921479298736985873817625),(896,7822230225905956069522),(899,900808995714924616),(901,1148524020469465245),(902,114852675792878126175322157),(903,774708206148550700),(904,562165247608456444605644264505122373107718),(905,756693807639068712),(907,3088741),(908,3449189),(909,3121509),(912,108505815185863076356096048),(914,139648849559684),(916,1026909785281298532),(918,9408888922420672913510),(919,104465886912675),(920,9297974257601974780028),(924,869292046204280985),(925,963859390498111574),(926,1148548759414038623),(927,954852191243370580),(928,810737003167514676),(929,864780198695960640),(930,6715430087282637553718),(933,107598567364772951415496749),(934,1116981777828708472),(938,729666712316706840),(939,1134996176338190460),(941,13134626775416653520932),(942,316950432973696283623354155034),(947,89070240825456),(949,8560253130484934320230),(950,12617996332616766644249),(952,1148545460073734246),(954,851279839670779932),(956,7969961824275611672678),(958,140200551833744),(959,7859218299540953260168),(961,869295343665283174),(962,1121505171148709990),(964,140203705983159),(965,116556353404993),(966,8560113501852780265574),(967,2474746158139572755249259975426084),(968,954868679756390441),(969,32039744327097051387052036),(970,1121496923871871078),(972,7121285486199130292377),(974,106114751766686),(976,140200685985894),(978,16711884999),(988,32040260790891270690193414),(991,574468863176239753988901380182),(993,7220795340956347186655558067339268),(1006,309521886523464344141237518396),(1009,32039338422143145293692932),(1022,1837537374759305261),(1025,12544200349122673844244),(1027,1044943977483362406),(1037,13872496541113814548545),(1040,1148521271623344231),(1042,963864886244073516),(1052,103367511432038939214929939),(1055,16040583271),(1057,12282282143),(1066,7261734045864904258626349540630626),(1069,77076142254380964020944957),(1071,9150400301163202388088),(1078,106115422879917),(1079,136904097587398),(1081,9187433417387113160757),(1083,136902687793254),(1085,128107467563177),(1090,140204444410054),(1093,13872528070709118427209),(1095,1116998272785121400),(1102,64683176724178686091903041),(1108,7969961824276283056281),(1111,21194160129311238662404547939054895524155847352365),(1113,1117012014868136008),(1118,959372833770864776),(1119,12953436321),(1120,58337423065930942429192220),(1121,17047134292),(1122,972883632652976264),(1123,905316444572688532),(1124,140202632003728),(1125,8560253119487804096577),(1127,990910678767501457),(1129,65289927142860925175013524),(1134,7969898772229010817093),(1136,136353804116071),(1141,999917878022185105),(1142,1148535564469084262),(1143,114912455409822),(1144,70125593568363691302395990),(1145,11678261401),(1146,140202162692294),(1147,1135009372758876221),(1152,56221692169610204904169533),(1153,125355600715879),(1154,614070551762994123787824332920),(1155,6752323570481449033864),(1162,7896075762185391144988),(1163,8449401512213265662054),(1164,136351521972279),(1165,8191327264457543041126),(1166,60453043250254894217371721),(1167,6752269523435482177648),(1168,1148524020603691177),(1170,11363460090922572947476),(1171,2596457951153457424542452978843660),(1172,309521584181328966144806576173),(1173,14020102025498287636539),(1174,1139516820879155360),(1175,106115624206489),(1176,3416405),(1177,3481957),(1178,1135006073687121981),(1179,115154796513274146086002756),(1180,1026915284316102803),(1181,3383655),(1182,32644797613785567904186404),(1184,33249445000048514215288873),(1185,3416445),(1186,105564391800953),(1187,37782916774040687840886804),(1188,12544673261168609632338),(1189,869298094457856160),(1190,940910600596077796671177621604),(1191,8560248627436069265541),(1192,139654890193025),(1193,106114550341785),(1194,1032479775680835256241600561188),(1195,1032480683002317199327327658004),(1196,14020102025496744124445),(1197,1071974371340656742),(1198,2596457951153826530584904748990514),(1199,3547445),(1200,963880281621602393),(1201,2292162375397847256624197068423197),(1202,2596452999091437988209941866545190),(1203,1071982616738316390),(1204,3449209),(1205,104465886814355),(1206,3121521),(1207,140200014766233),(1208,99139628415845147576156228),(1209,337597995324411428069092424337701102034980),(1210,1044931881915932808),(1212,138547123134529),(1213,977391630326628438),(1214,9150314727822211350612),(1215,756693258352459816),(1216,309521886523486867637536489532),(1217,1026909235994984512),(1219,1116998272918945845),(1220,104465886896230),(1221,977391630326628436),(1222,38690090803652566576316438),(1224,779215655408902277),(1225,4706083593994918255770734557307016),(1227,959366236768223379),(1228,1121524407165583400),(1229,114852565098906732856836125),(1230,114852565098906732856778781),(1231,1135012671697289277),(1232,12544330953511867547668),(1233,574473094970082794893887996036),(1235,3416421),(1236,6494015113553259995269),(1238,100616656674966),(1239,100616119697552),(1240,7933005282983690838118),(1241,905316444572688534),(1243,564564738361775069973033828372),(1244,2109620692288900978903601092263956),(1245,140203706032311),(1246,968380035039084688),(1247,14056905430107817787460),(1249,7121289982101303779472),(1250,32644797613785568709779494),(1251,1026913082406707240),(1252,1071974370401108070),(1253,810718859547385908),(1254,15348267596607023546456),(1255,14056995511447354933336),(1256,963870936913961112),(1258,100616656568422),(1259,98967321780289),(1260,8560320675132556468360),(1261,1139516820879122589),(1262,54503702640835042062978554688285376516),(1263,729669461565677620),(1264,8707705475438841536675),(1265,136902687924377),(1266,7010586999660775391376),(1267,106115422937238),(1269,16979525732),(1270,810736453880807452),(1272,96721112950556404138606640),(1273,99516003876888),(1274,824251101054394471),(1275,140200283398294),(1276,8322482228),(1277,6862972516324257071267),(1278,12618117933655130808342),(1279,869298094726308013),(1280,102815948365981),(1282,7084364964907732607040),(1283,62870636635070970534658181),(1284,106114751733918),(1285,13134545706773861965860),(1286,106115422822557),(1287,1148524020133920928),(1288,107599010176718108034105380),(1289,10805829785),(1290,316949828990609012000148881444),(1291,66497598579369994469146769),(1292,118210252169375),(1293,855787295844180131),(1294,855786745685713050),(1295,94905178138069340432818202),(1296,1116998823279255672),(1297,7121222428107295973512),(1298,3449173),(1299,3121493),(1300,1076487866035806344),(1302,95668317429913),(1303,99135754527523827993837585),(1305,128106528039079),(1307,107599010140683813456879657),(1309,140202632290487),(1310,702632468759388188),(1311,136348099911745),(1312,104465886945382),(1313,1148518520562253926),(1315,999917878961758361),(1316,100616253915238),(1319,3383639),(1320,14020102025498287956028),(1321,1032480683002389265717458739241),(1324,118209782268057),(1325,102762421292397422382063641),(1326,113643749955258444944179241),(1327,118210252169369),(1328,12544240881519320178708),(1329,13134590743870720811049),(1330,107598567396306945705582628),(1332,13134568225872584286281),(1333,139646634762305),(1336,118209782268051),(1337,1031433178601300070),(1339,6235720156976914792593),(1340,534836342184368728903346888740),(1342,114852675792889672457035836),(1344,69218973071709751813152921),(1345,13208332683068834390054),(1346,9372067513856114532461),(1347,56523960567554251311480934),(1349,2596457951153642108186760862728240),(1350,14056833363716612964372),(1352,12281241623),(1353,65289410665554807276904584),(1354,74961813432233408788217958),(1356,1148522371202113639),(1357,9187383881097264046233),(1359,267426484283635823224025587732),(1360,309517654655852345188011106340),(1362,14020102025498287677499),(1363,1144052856702607413),(1364,905319193217540233),(1365,7379400247656378327068),(1368,8560194570494699421849),(1369,68915524019091294072545385),(1371,113643749955255696165109847),(1372,864791192133959733),(1373,66497856833785376866992273),(1374,117659959255191),(1375,11363757331797655191572),(1376,8560194570494699421841),(1377,842268249215500451),(1378,20771662155537440301522509057554415676),(1379,864762055344726080),(1382,1148524020133904487),(1383,8412679134458977919061),(1384,108312969625746),(1385,125352715067437),(1386,103367511405016791560798230),(1388,911162558709718157057434427433),(1389,933445479859504793384852684860),(1391,2596457948433116197610038185394196),(1392,107598567364772951415431204),(1394,7933005275836261277832),(1395,100066833408053),(1397,113945612326644796839477270),(1398,77075773269958246540673171),(1399,864796144097034298),(1401,108203214796076295335501894),(1402,9334921798840795529369),(1403,7896021704150952878166),(1404,8053981268),(1405,1121501872545857561),(1406,1026920782679572580),(1407,1116976278525108265),(1408,7896021708000048857174),(1409,869298092914172041),(1410,963853891261898837),(1411,564565947730748941818984988804),(1415,819747494782476313),(1417,999917878961709203),(1418,900812292571865128),(1419,100063679217717),(1420,7084364968756828586048),(1421,9408708775136103604384),(1422,100065759666229),(1424,117659958976631),(1427,13872528070709923864664),(1428,107598235323386772274618404),(1429,815242252061605928),(1430,92366493376565),(1431,7121298999747059966103),(1434,7221379655909810011544118534676500),(1436,1026919682362179621),(1438,8412471985915394564120),(1439,13909421561056030588988),(1441,841838219183981168288059768900),(1443,106115691372688),(1444,8191327264457341984921),(1445,92369178271797),(1447,2596457951152867254853227287904276),(1449,7896017197248293642301),(1450,982944340645484518681075564548),(1451,139646634795129),(1452,963870936712544405),(1453,7822306795345958576274),(1454,16040927399),(1455,139648178266165),(1457,6383334649110935617672),(1458,2596457951153937301127937294794812),(1459,4726118388084292772628422617169979),(1460,886442141503232741825787453510),(1462,2109620692289638907222691686940680),(1463,100067639099417),(1464,972865490711019541),(1465,8376927351593282970459234346778646),(1467,136351522816025),(1468,12147720304),(1469,846776247359053957),(1471,1860053724232704050),(1472,20771378184468201260301011912183021588),(1473,810740302104961048),(1474,119988322832710093093519364),(1475,140200686051478),(1476,140200686051494),(1477,8322318388),(1478,7261909810680061145035885890830374),(1479,819738703185846296),(1480,1026920228359872557),(1481,869298635421351964),(1482,972878135094853780),(1484,1531274456747122755),(1486,972895729294188692),(1488,1135012671696379957),(1490,886422498856803789577086885989),(1491,267426182052135883570458206230),(1494,31133566489239492302782484),(1495,4340913555048982131126227610738821),(1496,13134563722822712401961),(1498,14056833363716612964420),(1499,9408960995959374414023),(1502,9187527986383426224180),(1503,21270041536699583187071434083579592774),(1504,1148554807063281717),(1508,136351657132057),(1509,107599010100150317097525289),(1510,2596457951153642076651117640908836),(1512,933445479712025428483052675117),(1513,2596457951153642117196160751337520),(1517,761200156850913382),(1518,76171514163677233965932569),(1519,13134644787066249257001),(1520,8322482276),(1522,2596457948433448315573356393431088),(1523,279805582444985181619504750612),(1524,21270183533376267081382243733627838505),(1525,12544330956260780974100),(1526,11544125607),(1528,17114194087),(1529,139104864895028),(1530,9150544416351278243960),(1531,14056968488198980911154),(1532,1135009372893569078),(1533,1031427680908943508),(1534,272378244514514779922241994774),(1535,2190757759251544686370865824809028),(1538,292182262422707962826025648148),(1539,869298093518225553),(1540,869298093518200977),(1541,911162558709727164258098618413),(1543,972865490711019543),(1544,103367511432038939215175750),(1545,534854781217969167059612000392),(1546,1121498570185777213),(1547,13134590743870720876589),(1548,13134969048988400803941),(1550,1044943426788049029),(1551,6752287546632903573640),(1552,2190757759251544668352068463411268),(1553,824254399589310608),(1554,102764192359993925010366493),(1555,1042379669217645936607092088885),(1556,26307452958),(1557,564552647812523042094487593096),(1558,1044928033289469991),(1559,855784545655709849),(1560,7859177755599434850368),(1561,869298093987963033),(1562,7416415369282788204646),(1564,21270183513564995175554004592078651412),(1565,977381735594664085),(1566,792726454156722215),(1567,972864940955304072),(1568,7969817686545936883848),(1569,140202632290448),(1571,136351589531748),(1572,14020102025498287636531),(1574,14020102025498220863548),(1575,1032487029973717286405496569941),(1576,777463219196379063835288641562),(1578,104466155413661),(1579,7969817698090406273160),(1580,574473094970082794893888233608),(1581,1044928033423917201),(1582,1148518521636069520),(1583,12147687524),(1584,105565331554345),(1585,136352328237097),(1586,105564391800885),(1587,7221300422609028972433429892464660),(1588,96720005997258559044681776),(1592,8560194570494699405465),(1594,16710795316),(1595,810740300023922713),(1596,93091900251237576618647572),(1597,100067638640665),(1598,2596457951152682773895092763861012),(1599,815246651317002393),(1600,963870387895713817),(1601,1135006066506440733),(1602,106115422937254),(1603,102762421305909871135760404),(1605,13134590746619634556964),(1606,13134644792563942072356),(1611,954863188640956441),(1612,107598235323386771469148165),(1613,140202162528439),(1614,8412580083305594781745),(1616,7896071249241727221809),(1621,1044930232648343685),(1622,534854781218009700555769921681),(1623,544750141209241382111973376052),(1624,8560320671284265689221),(1626,1026926280237154329),(1627,309521885859327508242703425577),(1629,1135006073687089211),(1630,316950433490434824910536146980),(1631,140200686051497),(1632,110620845065370569225388077),(1633,900812295256481924),(1634,140200014897321),(1635,70124781871093701105991844),(1636,7084252354570109820987),(1638,13171524772660922433586),(1639,107598862557726223549145156),(1640,37782658519623655907237908),(1641,20771662145633012960815346511126167597),(1643,2596457951153199170125421045161996),(1644,93091900251240875354857492),(1645,7221379654700699738004498948890644),(1646,881516071130456509336536031252),(1647,1148524020469555370),(1648,869294244422123557),(1650,14020102025499026227260),(1651,124826092412245835076223026),(1652,114852675792884723244965917),(1653,1139516821147615385),(1654,1044950023857815697),(1655,810740296265924657),(1656,75263602228335191608819848),(1657,107901130937641026630336562),(1658,1135043453593165925),(1659,1135043460841013357),(1662,105565196853289),(1663,139650862686333),(1664,819754092590432297),(1665,136351656091689),(1667,66800973817955370804969525),(1668,869297544567849113),(1669,2535603293493341052535310234648626),(1670,1117018063188656233),(1671,869294245496037524),(1672,103366240018453),(1673,100616455266451),(1674,869294244891959449),(1675,21270183535850635891957489159732084809),(1678,2596428236965737310255891595526217),(1679,107598567396306946577735716),(1680,107598567364772951415431209),(1682,16980353052),(1683,1148521271623344285),(1684,140200283398310),(1685,815244452360765552),(1686,17114316959),(1687,8519236030275314504138046770479164),(1688,17114521790),(1690,7084410014100092207265),(1691,614075690361886853051016216620),(1692,102266795630643),(1693,702630268661768220),(1694,6973684503757633945628),(1695,9150400302811999830056),(1696,140202229817542),(1697,136351522816065),(1698,1117010361103949877),(1699,12618036868861838139465),(1701,113643749955258445145481289),(1702,7896062250843532353688),(1703,815246651652546713),(1704,267426182052122370021991555097),(1705,125357748330601),(1706,1144051210186719272),(1707,11400574281844173340708),(1708,68915450200581002192322588),(1709,20771662145633012813227876524625338397),(1710,140200283398255),(1711,7969952794534355280005),(1713,7969862727489610219665),(1715,1338767792904866543444695304945668),(1716,1116998272919339128),(1717,136351657033793),(1718,1135007169977983041),(1719,963870383936290881),(1720,7969898749689559416977),(1721,1117002670965063745),(1722,14899970075),(1723,1076457629264707728),(1724,136904835653801),(1725,841825826218405933858657837069),(1727,139100435169332),(1728,12544457061998149673033),(1729,14020102025498287628341),(1730,470474041341872933848129830952),(1731,114852675792881973996199965),(1732,6678482547139234070556),(1733,103368729025234195102474310),(1735,77075773301490041740353689),(1736,7121204404911619604625),(1737,534852968530387177594783252633),(1740,124826203092707527279206455),(1742,851283137400242204),(1743,74960153085638142573183096),(1746,113643749955258444944171081),(1747,99517077585960),(1748,777463219196383572383053946915),(1749,65289890402512759688601736),(1750,1148536115030319257),(1751,17047134328),(1753,139654620258357),(1754,1116992775226589249),(1755,1116998272919437432),(1756,16711024724),(1759,972895730300821651),(1760,107599010140682713744089156),(1761,114852565098913881561800764),(1762,13134969048988400787492),(1763,37887379405293939354674200972111290504),(1764,7708197101385844333972135791304749),(1765,102763306898245296610058260),(1767,911162559152462532824600518697),(1772,104465886994595),(1774,14020102025498623172653),(1776,107901352330105554702475324),(1777,279804977465557526443383431188),(1780,21270183535853054370840060119734517789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2442044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4c09c80db1079 0x22bc39d81bf021a 0x17445680071112 0x317446f881f11c6) (w 0x153c47248af91d2 0x1dac34a88f1115e 0x9640fd88ca8ed7 0x317402e876b057a)) (q (w 0x23a400388890f7e 0x22be0df813e8f7f 0x1cec08688cb8c52 0x3472478c05d11ca) (w 0x115c2e586510b72 0x180c503864511ce 0x233446581bf05da 0x7f403980390c02))) (q (q (w 0x307c15e88f11322 0x237c47480071112 0x21ec54d88ad0b2a 0x17404588e511c6) (w 0x233441084888c03 0x18243018607071a 0x23321c6c15b11c6 0x684534883d0c2a)) (q (w 0x19446248c788343 0x50441e88e70186 0x1d7c26c86910c06 0x68438f871912be) (w 0x16f41c687e10362 0x222402e8601103e 0x1a5446f88e9000e 0x21ec54d88ad0b2a)))) (q (q (q (w 0x31743df88e511c6 0x12262ed81a191d2 0x231a2edc07300a5 0x2bdc4748c5d037e) (w 0x122441e896f183e 0x1a54474840f00c6 0x12260d086230f7e 0x210c4c88c1f0e75)) (q (w 0x23a4689862518ba 0x1226244822b0c03 0xfbc456c3130811 0x172c60587351286) (w 0x232e2de86531392 0x8ac478cd2910e2 0x237c3df856911d2 0x207c44481a10d2a))) (q (q (w 0x10da491c0070912 0x2c0412880af09ae 0x222462e8313107a 0x103c031887b000e) (w 0x1a540d086231246 0x24fe4748d130f7e 0x154c2f584d70cc5 0x1d3c49d89a70d32)) (q (w 0x25de29a87470e92 0x1cec051889d0071 0x206c2538c57086e 0x90c189883d12ee) (w 0x317449f82150446 0x248c30b840f00c6 0x122440f8ca10b7a 0x23a400388890ca6))))) (q (q (q (q (w 0x188c3df887b0ad2 0x68634a88df0342 0x238a244c0eb0bb5 0x180c6a241a18342) (w 0x1c444860f107a 0x18bc6f085448bb7 0x15ac29a86510b72 0x176e2ed88e68e77)) (q (w 0x1c44488710e76 0x6841f3869511be 0x35742a947bf8456 0x16e42a287151276) (w 0xdc441e88e7003e 0xf9c3df882106d2 0x15ac29a82150342 0x207c47488e30456))) (q (q (w 0x30ba1b8c69511be 0x9444c886b50efa 0x1894568801306e2 0xdc640f81a111d2) (w 0x241ff877f0801 0xdc41ffcc5d00ba 0xdc60d0869511d2 0x68434a83ff11d1)) (q (w 0x339436b8b8c87ff 0x1d7c2ed8651078e 0x151438a87191276 0x2334471856b0b7a) (w 0x222444d841307f2 0x8541b883e7000e 0x1a5446f822b0a6a 0xf1e0d083ff0026)))) (q (q (q (w 0x1f8451684d90281 0xe36137840f071a 0x1a5400383c70ed6 0x8ac113837104de) (w 0x4c01a88e90c4a 0xbc21e3c1a107fe 0x94421781410dce 0xd43128ad104aa)) (q (w 0x23a41e38d130026 0x33141c643f98342 0xdc434a800707f2 0x2b44009803504aa) (w 0xf1c68986250342 0x23c4472438d91d2 0x15a4471838d0b2a 0x344c3128ad104aa))) (q (q (w 0x1c4448371078e 0x68434a88df11d2 0xe362be88ca86e3 0x23941e3c9e30931) (w 0x1c44488e3071a 0x34a4438869511be 0x88c300881f11d2 0x180c473438d86e2)) (q (w 0xf9c46f88e30e76 0x238c39d88ac87f3 0x21c41fc88e507ce 0x6841b882231a52) (w 0xe34003888911d2 0x207a0d0c69511be 0xcec41e87e11a9e 0x2d4a19cc339067a)))))) (q (q (q (q (q (w 0x8ec40f8d8518aa 0xce443883b1066e 0x23a400388890342 0xd341aa84088673) (w 0x1c44481a10672 0xce62628b9c8343 0x22ba1b8ca5f0341 0x7e45a4438d80ba)) (q (w 0x26bc02389b3032a 0x2964113822b071a 0xdc40d08115098a 0xc942fc832a8343) (w 0x17f42fa8328864b 0xdc60a286868657 0x15e42028aeb1a95 0x123c206883714e6))) (q (q (w 0x4cc12a43f98c32 0x10443a0820500b6 0x18c2ce86f713b2 0x3ec0d0848f07f2) (w 0x1d02099c111021a 0x43402e8991183e 0x1df432543ff8222 0x1d041118cec8803)) (q (w 0x174269894f087a 0x32c413e87408813 0x75c1ff826a84fb 0x7d46628c5d1a52) (w 0x212c6898741135a 0x206c388874684d7 0x91441d8469108a 0x26cc25384d1106e)))) (q (q (q (w 0x317404b81bf071a 0x88c1158741021a 0x1814423826b042a 0x9163bb81a11096) (w 0x176442585130801 0x95411386f70116 0x9ae1228057040a 0x27dc41889291715)) (q (w 0x20dc42588471076 0xe3402d84d909a2 0x9ac35a80471022 0x14fc13e8255044e) (w 0x123c20882050012 0x91402b86f70c3a 0x30a2102c8450342 0x9f6224826b8cca))) (q (q (w 0x4e40df877d13c9 0x2bcc0c0827d0186 0x293c49d89311a8e 0x352c42587470e92) (w 0x20d441d846907f2 0x1bdc20285690c3a 0x684257824500ae 0x211c329859d106e)) (q (w 0xfe642282050b36 0x100626880ed0279 0x30c6a38af304f9 0x4e4527893b1262) (w 0x5f450987470e92 0x20ec1fc84691a96 0x101425786530802 0x16742cd8837108e))))) (q (q (q (q (w 0x187441a82050ad2 0x68412280570dee 0x12ac099417d908a 0x68430288470ca6) (w 0x20ea099c17d108a 0x212a099c1330c22 0x5040df817d98ba 0x3314425420589a2)) (q (w 0x444509813a848b 0x81402e8245008e 0x1740be420589a2 0xe344d7813e848b) (w 0x371213ec24509a2 0x165c37c843f03b2 0x25a46d2883708c2 0x302c39a8737134e))) (q (q (w 0x18642be85bd0ca6 0x272442388450b96 0x21040d0848f0f2a 0x88c07484d10266) (w 0x9f40888c1f1022 0x81407680dd0e82 0x206a1fcc17d048a 0x21142578653082a)) (q (w 0x95c20482a5106e 0x2044111846f1082 0x1d0413e8111183e 0x91410280ed01ba) (w 0x123c1fc841102fa 0x211a06ec1330342 0x118420744018c0e 0x103c24384368813)))) (q (q (q (w 0x188c204841109a2 0x5f41fc840101ba 0x814122827d025a 0x37609981a1091e) (w 0x20dc26b84611b55 0x81602e83e707d6 0x302c29a85cb12b5 0x1d3c4d386990a8a)) (q (w 0x12ac3298ab70e92 0x2b7a122c5bd091e 0x24d441b80c30ca2 0x180c23181411092) (w 0x15f4122427d89b2 0x6fc02e827d108e 0x37441d817d040a 0x68424781331082))) (q (q (w 0x2c2102c8451022 0x91665580730812 0x4341ff87410456 0x22c60f86b5037e) (w 0x272c6d2427d80ba 0x30c64389310e92 0x20dc30c827d0272 0x129c26c84d7108e)) (q (w 0x68441d84691082 0x6fc02e813301ba 0x20da1fcc17d040a 0x8541158463175a) (w 0x5041ff827d0186 0x6fc10283f9071a 0x37441d817d00ba 0x3760d081331082))))))) (q (q (q (q (q (q (w 0x264417685d90c89 0x307c04687071176 0x10f2099c10d0116 0x30f20bec4610b3e) (w 0x81653c8bad03b2 0x2efa07cc60701f1 0x191402186510b96 0x180c46a845711b2)) (q (w 0x1cc46d82ed0162 0x109c07c80ed1322 0x7c29a856f040a 0x22c60f82bd01ba) (w 0x4cc20280c3021a 0x504247841102fa 0x2ff207cc1a1071a 0x85417686450b96))) (q (q (w 0x18ac4c888d10ad2 0x3e447f87290c0e 0x22c60f817d0266 0x10441c6810d01f6) (w 0x91207cc1a1091e 0x3e40098133857a 0xe34086808b183e 0x8ac4c8801281f3)) (q (w 0x4340458c1f01f2 0x195c01d40f9871a 0x1b6c37a84210892 0x17340588b7308ae) (w 0x5403984050952 0x22dc484846917fa 0x228c5fa88d70e9a 0x15a42ce859b0626)))) (q (q (q (w 0x1bdc1288259042a 0x43406180f903fe 0x8ec1c6814101f6 0x37400f81a10242) (w 0x22c60f82bd012e 0x2c41f389708077 0x4c43a6807300a6 0x22c60f82bd021a)) (q (w 0x111c05c4053894e 0x120422483ed08aa 0xe5406186d90fd2 0x14f4029813913ee) (w 0x1bd434785550bfa 0x1c2438285cd0db6 0x307c56a8bfd16e6 0x1e6c45184a70116))) (q (q (w 0x15d40d0840508d2 0x7fc12882151212 0x13b45f04053857a 0x7ba05cc53f00e7) (w 0x1a4c34d81090002 0x14f42e885c70a2a 0x257c2aa8557124a 0x60437a86ff1276)) (q (w 0x1fa405c8c051006 0x27dc1ca80c30db2 0x85402980fb0272 0x7fc48482510aea) (w 0x484173823b0a7e 0xaf404b826f003e 0x1e6c253808b183e 0x101448884d111ae))))) (q (q (q (q (w 0x135c26c88b70342 0x8540618bac8003 0x1d340868d130272 0x684000813311f6) (w 0x134446b808b183e 0x626c84d7116e 0x41158d131209 0x37401d831309b2)) (q (w 0xee18980dc8003 0xad40fe8c5d0e49 0x4340888047183e 0x1df469689e480a7) (w 0x14c09f84d91222 0x1c92000c0010076 0x14c4f2877d1a26 0xad40fe8227183e))) (q (q (w 0x40df8a13008e 0x14e18e880e8003 0x2e64b78daf12de 0xa7c0238aa9115d) (w 0x100c6c540f985da 0x2aa40df80ff027e 0x15643214109808e 0x504054853282fb)) (q (w 0x142c27a852e83df 0x88c4828c5c848b 0x16c099427d8022 0x7f461a841100ae) (w 0x244462e81a1091e 0x224c02b800080b7 0x18541fe41338996 0x317409986130912)))) (q (q (q (w 0x1d3402d874d1222 0x2444312827c80b7 0x4e406d80008267 0x16c0868c5d00ba) (w 0x4cc26588931222 0x24440df8c5c8003 0x6405800100b7 0x3fc099c0350281)) (q (w 0x104426b8c5d037e 0x24440d0848f186a 0x139c371427d80ae 0x2b5438189311006) (w 0x123c470838d01f6 0xad625481bf080a 0xcac2e88b550a29 0x15542ab81810a7a))) (q (q (w 0x1bd4360893b16e6 0x1cc234847f180a 0x1b641c7821505b6 0x4c44fb82f305ea) (w 0x1fa40bc84a9056a 0x3ac1c9897d01ba 0x24443cd88a30186 0x2c41484cb1126)) (q (w 0x123c4708097002a 0x1ce2ba81a1080a 0x243c01c80a30489 0x200c24084ed07ce) (w 0x195a0bcc46901aa 0xf9c20e89dd08b2 0x23ec0bc87e900e2 0x5440588a3182e)))))) (q (q (q (q (q (w 0x2e9a038c575080a 0x184c30788fb19ee 0x1c406e41798342 0x1a343478af302f2) (w 0x1c0c3828931134e 0x134407d88d715aa 0x1cc0a08139094e 0x132c44989110242)) (q (w 0x123c47080571052 0x22dc2ba81a1080a 0x6fc405800104fa 0x235c2688d5e80e3) (w 0x5e62e58bd280e7 0x272436c8a3f0c5e 0xb94694890f066e 0x684247885f0c1e))) (q (q (w 0x2c26588931222 0x15c3c685690456 0x3740618de2856b 0x11bc1fe82b50072) (w 0x2ac05085bd00e6 0x8ac539825111f6 0x132c44982b100e2 0x103445b80571052)) (q (w 0x684247800104fa 0x30b44e240399016 0x22dc47d840f0b7a 0x244401c8c5c80e3) (w 0x43423340399016 0x174111874d12fa 0x1ce46b891118ba 0x34a413ec9fb0e99)))) (q (q (q (w 0x244466280731a26 0x113434e8d7080e7 0x35434187e907e2 0x228c16d80c301ae) (w 0x9e438e866f012e 0x79c60b871f0d5e 0x367c69442b58b7a 0xe22195c9110da6)) (q (w 0x217c57682e50c1e 0xcac26589110e9a 0x363c05588c68727 0x4c458340ab98ba) (w 0x26b46c780af0156 0x1c415a88470726 0x317402e82b10a7e 0x1cc234846f1222))) (q (q (w 0x224c19586d90676 0x123c20888290996 0x10ac6c740718342 0x2ae19589110446) (w 0x13b45a784a70719 0x2f842348a3f0c5e 0xe543f480d507db 0x1d341c9810d01ba)) (q (w 0x1740d080710156 0xcec039891118ba 0x132c449832b0db2 0x344c13e40719052) (w 0x331419580710456 0x440589110072 0x1c630689728073 0x1ce51f862f17a5))))) (q (q (q (q (w 0x235c22b84c714c9 0x6fc280860d0a5e 0x20a42de88930562 0x1c447d88b70afe) (w 0x15fc039890f03b2 0x1b6419d82b1116e 0x20a447d85bd1126 0x183438088c680e3)) (q (w 0x1cc27d852e80e7 0x1c42cb80a519da 0x27242e5866b0c82 0x6842478c5d0936) (w 0x1ce26589110446 0x30c0af81710fd1 0x18bc2d6875d124e 0x1cc4878387147e))) (q (q (w 0x165c12b80a50142 0x27242e5864100e2 0x76415881a1091e 0xb2462e805d0676) (w 0x23ec2de86d901ba 0xe3c11188290936 0x132c44989110cd6 0x16f45d386c480e3)) (q (w 0x11a415a4073894e 0xac403988b71316 0x6fc0a040738676 0xb6c0618073014b) (w 0x6844d680fb00e2 0x244462e805d0db2 0x23ec265889301ba 0x13c2038c8290936)))) (q (q (q (w 0x9e423e8261089a 0x1abc337863104e6 0x5c438f871d070e 0x11a453283eb02b6) (w 0x134445b88d712e6 0x16c0a084a7118e 0x1c43a6802f0066 0x34fc24d88fb0b7a)) (q (w 0xac40d0848f1146 0x1b6419d803903b2 0x317402e80011052 0x202c26588931222) (w 0x84442f823e805f 0x4408680090a7e 0x235c06183ec8013 0x6fc1c684d10272))) (q (q (w 0x4341ca87e90012 0x317402e802f0022 0xcec01c89110342 0x202c26588930db2) (w 0x19ea004c0011052 0x1acc45b402f88ae 0x23ec20885bd127a 0x8ac1208243006e)) (q (w 0x34a4195849b042a 0xe40ec80090da6 0x202c48881a1091e 0x648480011052) (w 0x8ac004ca2105e1 0x282456040339016 0x165c52083a5168e 0x185446b40378456)))))))) (q (q (q (q (q (q (q (w 0x1f1c449801d0073 0xcc4498311108e 0x211a019c0010f8e 0x7446b83110c2a) (w 0x16e00087c71126 0x16c15c8acd1221 0x196a019c0331016 0xf6a038c4ad0b86)) (q (w 0x79c4dc40738386 0x2402d40ab8682 0x1cc1ce83da8013 0x89c48883a700e7) (w 0x202c019805b0012 0xce2ce82588013 0x6d426884ff0a59 0x2a7c16e8a7880b7))) (q (q (w 0x15bc29a85b909b2 0x181c40e882702bf 0x181441189e31032 0x182440886031056) (w 0x5c4442881e82e3 0x20b433489e303f2 0x181441441719052 0x182417e88108423)) (q (w 0x2154161423f9052 0x20b426c8609074e 0x204451b87151276 0x204c4548609104a) (w 0x136431585a3047e 0x5c43f785811052 0x14d4413882b0f56 0x2042108c2111046)))) (q (q (q (w 0x1fbc4148609061e 0xe9c396423f82e2 0x5c43f782fd1026 0x136430488110c56) (w 0x205c108882d1052 0x20a430187ab047e 0x846304893482e3 0xc5411fc6091021)) (q (w 0x90e41481710483 0x5c43c28d51047d 0x11a426a88190f4a 0x130c40f84cf103a) (w 0xbfc408423f9052 0x1fbc11f88130c12 0x5c441185b90486 0x20a43028829104e))) (q (q (w 0x95e3098810847f 0x2f9c40f88851059 0x181c408881d01a2 0x16546bc81710c12) (w 0x90c3f7859b1046 0x209c414823f0c56 0x167c12087ee8487 0x8fc31582431032)) (q (w 0x20aa0b8c82902e2 0x5c641481710c06 0x297c52c80b901f1 0x207c0d08819047f) (w 0x5c425384ab096a 0x8fa120c443102e 0x8fe26b881f0342 0x2942121c6131045))))) (q (q (q (q (w 0xec42dc8dc1133e 0x20ac3278a41104e 0x16a213ec81702e2 0x90c1f5827d0b06) (w 0x1dcc3a489a71286 0x5c40d08619096a 0x1e3213ec443105a 0x36942b48579084a)) (q (w 0x317402e827d1a96 0x110c0d08619105a 0x205c0b8882b0c9e 0x5c213ec8190c1e) (w 0x205c13e87ef063a 0x2adc413427d9022 0x1d2411f82b582e2 0x1f3c327835712ae))) (q (q (w 0x30c067882b1046 0x5c4172860f0c26 0x8fe1208443102e 0x2cac03184d718ad) (w 0x8fe221823f0fde 0x8fa161c4d71525 0x8fe40b8171063a 0x42428282a10c95)) (q (w 0x2b6c52783e713fa 0xcae26b86190e8e 0x13b419582b50485 0x90426b86910f9e) (w 0xbcc07d82f112de 0x207c11f8337105a 0x20ac327844314be 0x1c3a120c81702e2)))) (q (q (q (w 0x90402c8aa9045a 0xbc4179810d0c1e 0x906416844312de 0x2aa41d882c30711) (w 0x20b44b78241076e 0x91211fc443047e 0xedc3be88f308c2 0x8fc221882d0482)) (q (w 0x90626b80f8847f 0x8fe408823f04f9 0x242121c6151021 0x90c40e40918b2e) (w 0x142c323423f847e 0x1554147821e8487 0x1aec115421f8aa2 0xc4c40b4245842a))) (q (q (w 0x28ea11fc171047e 0x20b411f827d8a16 0xad628c8170847f 0x14ca161cb2f07a9) (w 0x2d1c05788eb09be 0x70426b83d707ba 0x4244a481408657 0x11a426b808d00be)) (q (w 0xd065548ae48677 0x8fc409830104ad 0x209c2dc882302e2 0x204c18587ee84af) (w 0x205a1c3c171047e 0x8fc4098393860e 0x28544c0439582e2 0x186c0ec84250afa)))))) (q (q (q (q (q (w 0x5c4326823f1026 0x345418687aa873b 0x5c411f88130f9e 0xe1c413839d072a) (w 0x157c2b0439d84ae 0x175440f83e70876 0x1214411806309ae 0x15f440c87ab17d6)) (q (w 0x2c9c1868a250ad2 0x1d243af8627001a 0xe7427689570c7a 0x95c11f88130c36) (w 0x5c4413864d070e 0xe76180881084af 0x5c411f881304ae 0x2054506838684af))) (q (q (w 0xd743e786311976 0xe964088257072a 0x145c1a58c090f9d 0xcdc0d582cd102a) (w 0x28241258c2a87db 0xfe62ee87488497 0x95c1d283ed1059 0x1f3a12bc387072a)) (q (w 0x11ec2768a1119c2 0x1d244d3894307ea 0x209c2dc857d0c4e 0x186c3098823056a) (w 0x30c0b8823f1026 0x8fc409839304ae 0x8fc409839d02e2 0x11d4281425782e2)))) (q (q (q (w 0x5c425a8256856b 0x204c30a839c870f 0xca1c9c171047e 0xc1c0b8403380c6) (w 0x14ca1cac23f1026 0x144c47743a589ee 0xfb645f852d0a66 0x19221fec4d71189)) (q (w 0x145c04183db1aee 0x704416850f0102 0x12e425587ab103e 0xe1c12b8819094e) (w 0x205c0b8860f1056 0x95e1c9881d072a 0x143c69880810a2d 0x95c1ce43878982))) (q (q (w 0x5c611f881302e2 0x2bd211fc2291561 0x79c2a642578e72 0xe5600488628727) (w 0xe4e2db85bd0725 0xb4c5e48b1d0f8d 0x2ddc5a587c6873b 0x2f243d643ff85a6)) (q (w 0x1c3fd439d873a 0x269c633440190a6 0x330c09e441592be 0x6a40dc44218276) (w 0xfac5cc84768373 0x17142da89310b06 0x277433a86a2884b 0x35fc4324427843e))))) (q (q (q (q (w 0x12540c082908857 0xfc351846d010e 0x15441478041043e 0xa1a01fc617080a) (w 0x170c1f742878b06 0x24ec02085a8885f 0x369221fc5350e8e 0x15244d383cb0e92)) (q (w 0xf2e29a86170b06 0x110e346868f084d 0xf8404381810921 0x87c01f86a307c6) (w 0x15441478041095e 0x78418384050c2e 0x2a0c2c1853503b6 0x174c352821e807f))) (q (q (w 0x1d44667881b060e 0x28bc36e86df134e 0x2a0c2a8828f007e 0x12bc29a86170b06) (w 0xfe0ed81e1080a 0xc7c22f867713b9 0x1074517881b0b8a 0x269c36f87470a8a)) (q (w 0x160c39187271276 0x10620284af0a6a 0x1a34183831f084d 0x76c020803f0e0a) (w 0x14d430b858303c2 0x330201fc405095e 0x86c1e482730d9e 0x189c40d81cb0ce6)))) (q (q (q (w 0x109c4ee8a830aa2 0x24ec35786df0e92 0x269c183831d063e 0x152438a871f0e3a) (w 0x185c2c1803f0796 0xfe20284af0a6a 0x9c413c85ab0ba5 0x1a8414783c90e56)) (q (w 0x2a0c2a886271036 0x24ec3578749043e 0x269c0268017060e 0xf2c5b687150e3e) (w 0xfc00181e9050e 0x12bc29a86170b06 0xdf443e4003880a 0x136c47f401786c6))) (q (q (w 0x1c18c87a6807f 0x1f441c1802c8083 0x1f42020c3c30082 0x2822026c3010c1e) (w 0x21e1eb83dd0756 0x106020804d0fa5 0xc043d380070fa5 0x18543ef404d8632)) (q (w 0x1e9c4c084b90397 0x1343e880071182 0x13430a87d08437 0x18c2228082843f) (w 0x24a425587db0fc2 0x1e9c253821f0fbe 0x186c165830d1302 0x1f445c9821b0fa6))))))) (q (q (q (q (q (q (w 0x29f43ac86bd009a 0x18bc32687e5066e 0xf72041c0410fd6 0x22c4e1421f9412) (w 0x87e0e089b3043e 0x12d46a583eb07f1 0x15f4061821f0fb6 0x1f6a10fc61b0c9a)) (q (w 0x343c46381711252 0x72c30d81c1043e 0x9c618687a6843f 0xd240b8421f843e) (w 0x87c3e980270436 0x1f42013c62f0476 0x1fac0418027009a 0x21a013c7e50082))) (q (q (w 0x1fb4020c1890412 0x283c66288be8107 0x350448a42098fda 0xbfc3d384d902be) (w 0x1f6c0fc86070fbe 0x1e9a10dc08308c6 0x86c2ca854f05fe 0xaec3f682090fa6)) (q (w 0x18c4041838b04de 0x5c2041c7d10646 0x180c3f5420986fa 0x9c3f487e50106) (w 0x9e01387e90c12 0xf52041c1890e15 0x21c4a983a90572 0xbc415085d88313)))) (q (q (q (w 0x2ef442583a71376 0x25040b8421b8c56 0x212a10fc3630b96 0x303a143c837070e) (w 0x145c17581bd00be 0x172c3d68645071e 0x1afc39185530612 0x187c31782cb0d0a)) (q (w 0x191210cc5350432 0x1b641d08a99043e 0x16e4234884b0432 0x211431189f918ea) (w 0x1664420859f0fe2 0x2ef4143883d0c56 0x86c41788370c56 0x86e0408c428433))) (q (q (w 0x50210fc36313fd 0x28044ef874100b2 0xd5c3e88a2d0a3a 0x180c42588370422) (w 0x743d6862313f2 0x84610c883318ea 0x268c21d80ad0265 0x84460a40ad887a)) (q (w 0x188c4fc82191066 0x8463be82f08267 0xa1e4258bf11a02 0x11c181896f105d) (w 0x2b92143c84b050e 0x1914678838f18d2 0x1d942e584570d9a 0x2f4c54583e7105e))))) (q (q (q (q (w 0x18bc39d830314fa 0x16e432885691096 0x234099805f108a 0x167c3f88cef050e) (w 0x743d68bbd106e 0x27e4302884118ea 0x18ac31182191066 0x187439085528267)) (q (w 0x1e2410a883d0b96 0x1b646808d291b5a 0x211432885b90266 0x2ef42cf87f119de) (w 0x743d6862b0ad2 0x18144fc8c751082 0x864419884b106e 0x19fc33041338c46))) (q (q (w 0x11f425f8d168433 0xa1e254846907d6 0x37042a6801907c9 0x1a3449988390846) (w 0x15fc37a86fb149e 0x370200cc6210b72 0x2a2c39a85f5134e 0x5c449a82b10bd6)) (q (w 0x6453080c3195e 0xfac3bb853308ae 0x139c25485b90afe 0xa1c27687d109d2) (w 0x13b43e881b50ca2 0x2212147c651050e 0x4cc209850f176e 0x27b429642b99096)))) (q (q (q (w 0xa3c27384ed0a0a 0x194415c883d050e 0x31d44fc8603108a 0x18aa147c1330c46) (w 0xc0c3f882b98b2a 0x20c447b88450e76 0x188c4fc8603051e 0xa3e0998c7507d6)) (q (w 0x5c43e8835f1335 0x212a191c137141a 0x140c234883d110a 0x16e419188310596) (w 0x2822191c61f0a6a 0xe8432383db0a26 0xc8c317884b0db2 0x29a438a87190ebe))) (q (q (w 0x104c31181f90b46 0x210442285b90382 0x17942548b428647 0x34c42e582a5107a) (w 0x19bc39b864507b6 0x1b6438e87190742 0x17dc3178dc11096 0xe0e2dc83eb0bea)) (q (w 0x2a400c8d810281 0x115c41e80470952 0x14cc282850f0a26 0x18ec27384e90a5a) (w 0x1d7c425885b0f42 0x16e40e083eb0eee 0x144c3ce808e8033 0x139c276852d0fa2)))))) (q (q (q (q (q (w 0x2214287817c811f 0x23c56284a9107a 0xfac311885b0f42 0x212c31585690266) (w 0x6438c8d2102e2 0xc8c2ca87f10706 0x18ac2b488450b72 0x31d414788330382)) (q (w 0x4cc311882f13f2 0x6144dd40199082 0x132c42583a7011f 0x18ac09984130c46) (w 0x30c333417d8032 0x2a42f581410e6a 0xa1c273853308ae 0x16e432884690952))) (q (q (w 0x2114677883d037e 0x27e4099855d1486 0x374315856918ea 0x104c2d186231096) (w 0x37431588410266 0x6600c817d1066 0x62099c36302e1 0x743d6401989b2)) (q (w 0x20cc00e8c7482fb 0xb9c0808b6e830b 0x9f441741018242 0x1eb2080c1850202) (w 0x351a00cc1010032 0x1014527893b16d2 0x181400c41018c3a 0x24b40b840199096)))) (q (q (q (w 0x6448c8832830b 0xc8e30b8964851f 0x2d6a1c1c92100e5 0x4fc07f83fd0176) (w 0x135c0e080471552 0xf2e27a83ec8793 0x135c1e543e1852e 0xf2c15183da8797)) (q (w 0xf2e26b83e10382 0x16fc1f0c35f0df9 0x20343e684690c9a 0x202c40088090f52) (w 0x18f21f1c80b160a 0xfb62df8dcf12da 0x23321fcc1ff02e1 0x1f0220ec7bd003a))) (q (q (w 0x142c10d4427803a 0x10ee561874c8437 0x68e2e386970345 0x7fe2ce81ff18e1) (w 0x275c06ec0dd105d 0x1eb400c8847060e 0x112600c8847063e 0x1136260850f0101)) (q (w 0x1d5222ac35f14a5 0x33b45388c5b0246 0x8ac04885970422 0x2e244a241238816) (w 0x1f2c30c87bd0246 0x105c4a2445f8c2e 0x1ef409187790eaa 0x130430b87cb0c32))))) (q (q (q (q (w 0x113a091c6190f7a 0x10f220bc7cb0c32 0x192c02a84610ab6 0x130448d82ed0232) (w 0x1ef420b82330816 0x48c22f87cb0c32 0x1bcc62d40558c2e 0x105e32387ca8247)) (q (w 0x1f046e183eb126d 0x8ac53881230b22 0x17bc2f6831d0f52 0x1ef400f87ad0c2e) (w 0x1df402a87b70c32 0x1ec41d387b3067e 0x1eea02ac7cb0762 0x7c3d680550c2a))) (q (q (w 0x7c3d689f3082e 0x18643de87cb0a1e 0xb2405540558f8a 0x8ac2cb8c5a8157) (w 0x105e0c0826a8247 0x113e30181a50f8d 0x113c58e827d0f95 0x113e3d686030f8e)) (q (w 0x352a22fc46109b9 0x119e2be8ae10e2e 0x2b62227c60f089d 0x113c3e444778b7a) (w 0x11fe4a983da88f7 0x20ea240caab0fc1 0x5ac0394487813e 0x50224dc0930756)))) (q (q (q (w 0x242a05dc13f0176 0x49c55344bf96ae 0x6843fb41278c62 0xa040b844c7909e) (w 0x94c031840e8503 0x95c675425384a2 0x996132817084af 0x11aa207c6051211)) (q (w 0x267428185b30b82 0x7ac00f862f0592 0x28943af86f503ba 0x134e15d886c88d7) (w 0x7e4530888511c5 0x3544f18669116a 0x110a26dc01d0f8a 0x12a42028c99038e))) (q (q (w 0x26dc1f58a0b0ade 0x24cc237801f116a 0x1e544f188f90a6a 0x1bec17d88610342) (w 0x3540ad823b09b6 0x224400e87c511f2 0x144c14983c8838f 0xe9c51d8a0f05e2)) (q (w 0x164c45484110382 0x24341e4c4d90c56 0x110e484846f05a6 0x168c530855d11c5) (w 0x13643158443116a 0x103c47c80d502b6 0x165459644db9212 0xa7c4d4876689bb))))))))) (q (q (q (q (q (q (q (q (w 0x5c41b183c10536 0x7640f383dd07b6 0xd7408989b91412 0x180c48588850942) (w 0xb1c2b481c11b7e 0x13643158d7910c2 0x1a344b88076853f 0x12a420286fb0a0a)) (q (w 0xa7c4718a61093e 0x2cb44f188b507d6 0x70406a84dd0a6a 0x218426c862b0ad2) (w 0xa7c30288f8853f 0x17f4594429f9212 0x24cc22182df116a 0x23e459c835d12be))) (q (q (w 0x181448586ff0df6 0xa7c003860309b6 0x56c26c862b0ad2 0xa7e48480d505a6) (w 0xb7e23585411339 0x1da14fc29f1121 0x24321b1c4d908ca 0x11d466940838106)) (q (w 0x14d43c780ab08e6 0x15a42ca81e707d6 0x181431588f915a6 0x22d426c862f003e) (w 0x132c43082c713c6 0xdec0b883370f8a 0xdfc4858609108a 0x188c04183650db2)))) (q (q (q (w 0x2aa041c62315f2 0x5c429a83eb0ade 0x181424c827b11f2 0x283436c88b51b72) (w 0x1f9c2318c7b0c46 0x2ae6dc80d105a6 0x13b4668840f11f1 0x188c06886031216)) (q (w 0x24921e0c0ab1b72 0x28944af875f05be 0x18bc27684850dfe 0xdf40168c7a85bf) (w 0x23e41f582df1216 0x1e5c1e081710c0a 0x12dc06882d31142 0x36e40558463116a))) (q (q (w 0x5c413a85f286fb 0x24cc17f84d310c2 0x242c27684850df6 0x12dc06883eb0c06) (w 0x36e40558463116a 0x2ae311837d0db2 0x23e213ac623081d 0x2112055c2750156)) (q (w 0x2ae05582758c12 0x20c3f3829f04e9 0x2ac3e286230786 0x2a1c0b840839b72) (w 0x307c66881708157 0x210c694812f0db2 0x9d60618223135a 0x224430482fb1089))))) (q (q (q (q (w 0x81424c437d8106 0x14cc23180af116a 0x4c4096812f09ce 0x6844d6827518ba) (w 0x3943b3837d10c2 0x1ac43e280c301b2 0x21140e387e711f2 0x20c311890d0c12)) (q (w 0x181430388d5024a 0x12a4202841e824b 0x221429a88e30202 0x35e42ca804b07d6) (w 0x18ac0a088b50ad2 0x1f1426c81b508c6 0x71c3f388f90d62 0x20c4868609108a))) (q (q (w 0x494302860711aa 0x243462e88608107 0x24241bb8891060e 0x2fc69541258106) (w 0x353c09282e50136 0x17402b813b108a 0x2c5a04dc1b50282 0x2fe1898891000e)) (q (w 0x26e04189090136 0x49604180bf1211 0x24220e3c1ed02e1 0x21120f6c083060e) (w 0xfbc43c427596f2 0x250c309836b15a6 0x352c695874905ca 0x2184486891d15da)))) (q (q (q (w 0x238c45a861903da 0x6d426288c711aa 0x353c0b8809b09a2 0xc4c13a864f108a) (w 0x30ca04dc0831212 0x34545fd8d2b0496 0x22440d98d4f06ee 0xc0448441ed8136)) (q (w 0x1c430824b8106 0x7b4422809b1122 0x39c09288448137 0x44c4d9409b8136) (w 0xc4051807a824b 0x2422018c48d0a66 0x1ee3e28083063e 0x6ec44841ed8136))) (q (q (w 0x2112043c08703da 0x1f1404383770632 0x21e04189090136 0x243404381ed1121) (w 0x26e1838860810f 0x2424189860f1089 0xcec45a41ed8106 0x31742558da511e6)) (q (w 0x68448f896f198a 0x28944b4830710c2 0x1f143ac875f149e 0x23e446a801d12b2) (w 0x242c4bc86130c2a 0x211404387e703da 0x243404189090626 0x9d20f6c89110f2)))))) (q (q (q (q (q (w 0x21c3f383430696 0x242c25f8de884eb 0xdf665f890c8687 0x1f9a1e0c86103da) (w 0x20c48480870686 0xdf61be88608687 0x1d6c0ed81e90da9 0x140c51287190042)) (q (w 0x18ec3ac875f1276 0x103e27685350b86 0x103c20fc61311f1 0x186c4508797042a) (w 0xf0416580831212 0x1f9c43c862f0696 0xdd40b888d5010e 0x1f12207c1ed0082))) (q (q (w 0x94402e8443861a 0x11ae04189090406 0x23e45c885351a15 0x242430d846908d6) (w 0x21c3f384ed0106 0x12d46ad841e88d7 0x11ac471844d116a 0x20c4848517079e)) (q (w 0x5c446a80870fce 0x24ba226c04106ea 0xc343e2845188a2 0x20c484840f089a) (w 0xd2c0f683c10596 0x1f9c48588790c5e 0xc04422440f810e 0x20c484840f089b)))) (q (q (q (w 0x145c228440f8782 0x144c08f44518102 0x26cc26b80bb08a2 0xc343e281c100c6) (w 0x103c2bc88b5070e 0xb9c0f680831212 0xde4226440f8782 0x20c48483c10312)) (q (w 0x2424221840f03da 0x103e48683c10106 0x356a13ac27510f1 0x21c3f388f91aa6) (w 0x20c48488b5096a 0x231c0b8861308d7 0x242c0e088d51a1e 0x1041a144738c1e))) (q (q (w 0x22d40b884b506ea 0x184c37c8d5308d6 0x3ac6958767044a 0x242c317847301b6) (w 0x186c46a88790c1e 0x103c04189090782 0xf04221827503da 0x14b213ac0831212)) (q (w 0x9d42264343898a 0x185404189090782 0x7b41be824b108a 0x92e4f0817083db) (w 0x21841b0839b0539 0xc7c18688451122 0x20c48481ed0632 0x4de09b817084eb))))) (q (q (q (q (w 0x1b4c1d8866b0ecd 0xdf613a87c503da 0x12241fa8ad302e1 0x269c4a183e701d6) (w 0x1d2456d8c5d06fa 0x25e41ab8627121a 0x1c0d088910956 0x184c25888f90c2e)) (q (w 0x235427680831212 0x242c04387e70c2a 0xdf613a87c50c1e 0xc1c44881ab03d9) (w 0x20c484837d10c2 0x2fc42241ab921a 0x242413a87c50356 0x1e841c140bf8106))) (q (q (w 0xc4c448890d0742 0x2fc0f680831212 0xa7416080488357 0x2432024c3611a12) (w 0x21140f683610082 0x1b4c04d40418356 0x20c48481ed121a 0x352a04dc0411122)) (q (w 0x12d42c183eb15b6 0x1d9c07588c684eb 0x1be43b8822511e6 0x211469580bf0b2e) (w 0x247c430429d8356 0xb0604189090c36 0x24242768275083d 0x22441ab82c10106)))) (q (q (q (w 0x242c04387e70082 0x1060d588450c1e 0x2114020861511a9 0xec452040418356) (w 0x22d404d829c810f 0x2242020c90d0082 0x242c020864f0092 0x24240d588450c1e)) (q (w 0x1ec020c1ed0106 0x17cc186886080f7 0x1043e2807b1122 0x20c48481ed017e) (w 0x1ee33c81708083 0x26e4d38c4f07e9 0x32144f383610585 0xdd40b840bf8736))) (q (q (w 0x7b61c081708357 0x5c214ec36f02e1 0xafc0b842c186f6 0x7ee0fd8170857f) (w 0x5c215ec2bd02e1 0x7f40b841f783ee 0xda61b4817083fb 0xe221b7c26f0715)) (q (w 0xa2c0b8437584de 0xa0e14181708517 0x9a2144c28902e1 0x9bc162426984de) (w 0x83e137820e858b 0x5c215dc2bb02e1 0x99c0b8437b870a 0x1f6137807c84cf))))))) (q (q (q (q (q (q (w 0x5c215bc2b702e1 0x288c0b8407580ea 0xe0655d817086fb 0x5c21c1c26f0a85) (w 0x7340b843859636 0xe263cc8170839b 0x5c21c5c3f702e1 0x1a040b843c18f3a)) (q (w 0xfde4a5817087eb 0x3272207c26f17d9 0x9bc663441f84de 0x113650e81708887) (w 0x5c2235c99102e1 0x343c0b844739436 0x127e50081708913 0x24d225fcb6302e1))) (q (q (w 0x31fc0b844d384de 0x81e103817089b7 0x5c226ecd4f02e1 0x9bc34f431b8636) (w 0x13c6137899e89bf 0x5c2280ca1702e1 0x9bc31c4519983e 0x150e13789388a83)) (q (w 0x5c210fc21f02e1 0x2dec0b845498d6a 0x5ae137816a8aaf 0x5c213dc27b02e1) (w 0x9bc35b455f90da 0x147628e81708b33 0x5c22cdc26f1299 0x63c0b84285850a)))) (q (q (q (w 0xfe137803e831f 0x5c200bc01702e1 0x10ec0b842e185c2 0x5c60ff81708877) (w 0xc20ffc26f0935 0xcfc664403184de 0x256406787d684df 0xa1614283f4819f)) (q (w 0xa22213c4271119 0x2342050c24b0142 0x6ac4344289884e 0x104404442786d2) (w 0x167606a82de8937 0x22aa2d5c4d914f1 0x23622d6c7b7003a 0x21622d9c7c9003a))) (q (q (w 0x170c00745b78342 0x17163048018801f 0xbfc2e24345868a 0x1c22e3c7c910ca) (w 0x17fc6a8407186be 0xfac0f385c31372 0x31e22e6c0d10a6a 0x1bec4af89330a96)) (q (w 0x152e0f385c30dfe 0x17fc2fd8d5718f1 0x3440f3854b14b6 0x1ff22a5c5c307d6) (w 0xd7c4aa45d18bae 0x1fea2e9c1e10b86 0x1c6c68f45d58afe 0x157a2ebc5b914fa))))) (q (q (q (q (w 0x22143f0455f8576 0x1fac6bc859502be 0x1f7c301862b0032 0x181c26c86090fb6) (w 0x18143f287e708c6 0x176e3f686b10f4e 0x294a0cec19d0a29 0xc3c3e6451586aa)) (q (w 0x153a2fcc7d70bb6 0x1fb41d385db011e 0xb4c1e486050bf2 0x23e3f685f90c0e) (w 0x1f3404782fd0fa5 0xc543d3408f8bb6 0x17142ed87cd011e 0x23c19087e8811f))) (q (q (w 0xe8c15b83d48793 0x616104818512a6 0x1e9c3f683cb1375 0x326c24043a38792) (w 0x16f42bb85e10fda 0x1fa43ed84b50c2e 0xc843d343c9811e 0x1fa41d183c9030a)) (q (w 0x1f4a0c2c7e5011e 0x23c3f481850616 0x1e9c18687d2830b 0x9c3ea82570306) (w 0x23c3f481850f9a 0x1f320c2c60b0fce 0x23c3f48317009a 0x1fa21d1c7d1009b)))) (q (q (q (w 0x6143f5808f147a 0x282428984508793 0x80c3ed803309ae 0x1243ea80271252) (w 0x1fac04787e90c2e 0x1f9c02687d1030a 0xcc18587cc8067 0x1343e881c107ea)) (q (w 0x1fa4138808f0fd2 0x12ac3f04033811e 0x25a43d38627041a 0x6ac6ee875f0642) (w 0x2fc16187cd0faa 0xe9c5c48b87197e 0x1fac30b80330fa6 0xf2402687d1030a))) (q (q (w 0x23c3f487e70ae6 0x16e43f340338fda 0xc1c3eb41859b12 0x9c604787e90066) (w 0x1134239855702ad 0x55e1d887d11b3a 0x351c4c6853b082d 0x24c419d87db0d92)) (q (w 0x1d1c3a48a4f1276 0x9442b482150c4e 0x11c2a4805d04b2 0x7ec662896f11e6) (w 0xc1c3e687d30342 0x1f6418987d1063a 0x193c00e87a70c2e 0x1f5c3f6808f0fd2)))))) (q (q (q (q (q (w 0xf2669d84e90066 0x1743ea8b6704b1 0x7ec62e8157057a 0xc7418387cd0fa6) (w 0xb4c04787e90c9e 0x743d386171a76 0x1f5c3f6808f0fd2 0x1f421e4c3c90066)) (q (w 0xcc3eb83c90626 0x1f321e4c08f0fd2 0xd543e88185063a 0x23c3f483c906a2) (w 0xcc3eb801d0f4e 0x23c18987e8830b 0x297c1208a588793 0x1f4a120c1a10172))) (q (q (w 0x105e12083cb860e 0x1f843ed83c90fa2 0x1e9c0c284ab096a 0x1fa401987d7003a) (w 0x105c3f44185811e 0x1e9c24787d1011e 0xf2601987d7003a 0x9c43e985210fd9)) (q (w 0x743d383c903f2 0x9aa138c0330fae 0x18dc0c084e90c5a 0x250c6a38ad50c7a) (w 0x189c3a38749149e 0x1f643ed8aab0af2 0x12ac0c2864f0c2e 0xcc3eb808f0fd2)))) (q (q (q (w 0x27f42e5873c84d7 0x27dc10a80fb0646 0x2a9431b87d51a52 0x1d1c3a48a4f1286) (w 0x61432786170c4e 0x1fb404787e90956 0x1f320c2c0330fae 0x15b42bd87e51502)) (q (w 0x1fa413584d7030a 0x1f5c00e87a7011e 0x55c3f641858066 0x1e9c0c2835502ca) (w 0x1f8401987d7003a 0x1f5c1e582710822 0xc4c04787e90066 0xcc3eb808f0fd2))) (q (q (w 0x293c19d804682af 0x5963a489310e8e 0xcc0c2c3130fad 0x1faa019c08f0fd2) (w 0xcc3e881570c1e 0x61430783a28067 0x23c3f4860f0fa2 0x23c0c287e882af)) (q (w 0xf12135c04d030b 0x7041c442718742 0x2f2c2e186ca8647 0x5021d1c943134e) (w 0xf021e2c0eb00ae 0x18fc00943c98a26 0x344466d43cb8122 0x15f44d3893114ca))))) (q (q (q (q (w 0x1f441b08270882f 0x250c6ee87d504d6 0x23c3f487e70c9a 0xe12138c1570fd6) (w 0xe8445f86470792 0xfd21c2ccdf04ca 0xaec0b843c98382 0x12ac30c862682e3)) (q (w 0x9c43f0858b0e92 0x32fc1e4820d0f9a 0x23c3f487e70c9a 0x9ac3e881570fd6) (w 0x18644c087e484e3 0x1f340d086130956 0x9c43eb826f063a 0x1f443f3808f0fd2))) (q (q (w 0x55c3f5862f04d6 0x32fc3e6426f8fda 0x1e9c00e83210fae 0x1fb404787e904de) (w 0x1dc4220836684df 0x9c49482030b22 0x1f5c3e687a70792 0x186c183830b061a)) (q (w 0x1fa43f6826f0fa6 0x55c3f58033011e 0x9e13587d10fce 0x1f5c3e685f30fa5) (w 0x1fa400e8321061a 0x9c3ea8033011e 0x6f4134838882af 0x1e0c1198231065e)))) (q (q (q (w 0x80e1b0839b190a 0x1f4c18580490f99 0x23c3f480330406 0x9ac3e881570f4e) (w 0x1f4a024c0270faa 0xc1c3f687cd010e 0x1f5402487d7063a 0x23c3f48033004e)) (q (w 0x614013c7d10396 0x126327842e8067 0x9a043c3550e19 0xfba013c033009a) (w 0x185c2e1856d139e 0x1362c28be88067 0xe6c6428235065d 0x55e1a5892a811f))) (q (q (w 0x11720c2c57d0935 0xa942f5823d0132 0xf4c377890d042a 0x6ec332839b190a) (w 0x9c19b83eb10fe 0x294c2a683ef09d2 0x170c5d883a308aa 0x1d4c35488a703c2)) (q (w 0x1a643a48943134e 0xc8c3e540998e9e 0x55c04d887f0972 0x16e403d802709da) (w 0x161404c87491286 0x1ee486891305de 0x2d5c03d861311fd 0x62c029407b9226)))))))) (q (q (q (q (q (w 0xc2c40740539b5e 0x230a04ccdaf0316 0x36bc0c5880f00f6 0x1ec04c886680f7) (w 0x2660dd802680f7 0x1ee44b860f00f5 0x135c1fe8b030275 0x14e029807a82af)) (q (w 0x1ee02983171095 0x212c18a84d90f95 0x3540f8418b80a6 0x236a0e5c35d09da) (w 0x16e40e582698c0e 0x212c486858103c6 0xc3c425426b80a6 0x181447f426f80a6))) (q (q (w 0x9ae03d891104d6 0x244a138c05309d5 0x244413582ef8c06 0x13641d2407b80f6) (w 0x294c39a847708ae 0x243430288ff0b02 0x212c3018913024e 0x9ec44b81b300a6)) (q (w 0x1f2a135c027112e 0x212c1358323862a 0x1ee03d886700a6 0x1ec135c3171221) (w 0x50203dc0531096 0xc3c03d4367875e 0x23fa03dc0531096 0x236c2b486050396)))) (q (q (q (w 0x25442df86070a9e 0xe6e029884b1226 0x14c425860304d5 0x212c0ef839b074b) (w 0x243413887cb00a6 0xfc67988fe84e3 0x25442a785930c0a 0x23a4164862f08d2)) (q (w 0x135c1b288a910fe 0x212c44b801f0656 0x7ba01fc91300a6 0x85c23e80c309ce) (w 0x23a433784690952 0xfac3c1855d0e3a 0x181447f85a315c2 0x24344a884d90a9e))) (q (q (w 0x8ec01f88bb112e 0x6ec029884b03be 0x9bc44b8271004e 0x138c0b9403f874a) (w 0x13fc268805b0062 0x6ec01f88db01d2 0x9c4013826f112e 0xc6029884b0646)) (q (w 0x23fc0f185b903e1 0x243431586050ad2 0x62c029884b024e 0x181c46d80d509da) (w 0x244c67f827b004e 0xc4029884b0c06 0x1ec029884b04d6 0x152c45d403190ce))))) (q (q (q (w 0x181c23188ff11b6 0x1f2c4a886050abe 0x219c029884b000e 0x33fc4898031101e) (w 0x180c004403f9226 0x225c03dca6b00b7 0x203c433803f0306 0x1ec433403f8062)) (q (w 0x16643ca407b8062 0xfc43f82c90c0a 0x9c065802d0412 0x1f2c029884b13b6) (w 0x203c03d8897000e 0x2442016c8670062 0x1c3e5802d0632 0x14c425807b112e))) (q (q (w 0xb6018880f10ce 0x12dc13d82df004d 0xfac3e585cd01a2 0x22ec24c80070ad6) (w 0x126c67f88ff11b6 0x24302860708c6 0xb4489812716ae 0x229c3d1803f10fe)) (w 0x203c43380531096 0x2d8062 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1116993323170463784),(1,299612623073551259420485754925),(2,1338767792904755849467804898082820),(3,106115154387097),(4,136351723749416),(6,113643639274794003492151369),(7,309515538445300130192728293405),(9,10872832132),(11,869298640253304876),(12,16711581748),(14,5704785945),(15,974901),(16,59157542131308132142980326755477463046),(18,129659803073003585993244677),(19,1277980),(20,900812295524974729),(21,125357748953225),(22,17046708278),(23,126944922307526112217727024),(24,17046093865),(25,316950433453496299666459287597),(27,905329640255856742),(28,136351589531732),(29,6752319071829623775297),(32,1384560),(33,1026937271662518356),(34,56494238589367620699950238495420882950),(35,11678236816),(36,114852565094399283596582957),(38,2596457950851595089189845837652009),(39,4739082598037157136290821113590499427693494276),(41,2080949),(42,824242302813659160),(45,139100502818856),(50,60453338393663073563123860),(51,139650862620725),(56,309521885785477477703784570905),(57,106115624206510),(58,86321394720812),(59,122060287901856),(62,85771370397741),(64,999917878022512785),(65,16711491696),(66,8449572666592432824473),(67,114852675792878126175363117),(68,990895284665163924),(71,7121289991998452072551),(72,968384432145981542),(74,131403519107230),(76,12953329692),(77,4650222633167734614059234439866940720023273557),(79,14228562004),(80,4787114188440526077075617695801388),(82,972861642084851848),(85,56523960549531054494236716),(86,4706083593994918255770731604484232),(90,14124386227962115924295612256487645190),(92,6752323574879898247233),(93,972865490711109768),(95,106115422937269),(98,7464550724837109141155108247576621),(103,63142224470606736514670017242410213420),(110,6641589058989466239028),(113,959372284820365376),(123,7859218291844841676948),(124,65289410710595752024064153),(126,124824727087445609443172371),(127,7969898772232433442952),(128,1022615545308111231651678953545),(132,465542171180979666169953503517725845807189),(139,999917878961954963),(140,968374536876777616),(141,869298094457880720),(142,963870386419859607),(143,963870386419851410),(145,7416415369282788139110),(146,7933005268139679932569),(147,139646365835317),(148,279805582444985181619504783385),(153,106115557187628),(155,106115422691372),(165,140202497794205),(169,64382199801014222205427859),(171,7416460415724153938068),(175,41375324886994031025939231260631703605),(178,62643946496545991030304284857401532501),(179,3166831053069703132748883200831401373210902534),(181,97318054649901),(183,9150400305012298367096),(184,8449514115398290841644),(188,4847812845706239666151052573900848),(190,810731501515186228),(191,106115691372705),(194,66527500738600),(196,1148524020469407897),(199,9408911437119402352684),(201,74960411403094023478378598),(204,703177749821822150881258446868),(206,2048686794073968760013257003106310),(207,96718788228421267281387537),(208,100616656592982),(209,19344510362924130062434310),(210,105563317805109),(212,10805829789),(213,106115557138476),(214,977381735259152537),(215,12953329823),(218,10805813401),(220,11678261405),(223,10805780625),(224,12953329817),(225,12953329809),(227,3914923525599806564439251615129644),(229,309517654655852341339250524189),(230,3570100269745503774971533376004140),(231,1022569000003632902621381337123),(233,1116998264999551017),(234,57430913249740348370223257),(242,7221379649562506696173298448048133),(246,103915996815404),(251,99516876611628),(252,13423403111),(253,99517145063468),(254,92919806599212),(255,1148524019127148589),(257,7121285486199667105894),(258,294033211463704174357991523675551434350612),(259,9150400302811999830060),(260,139101174472748),(261,60453043250254894217355336),(262,1148536115432972441),(263,8412471993069535789101),(264,140200014823568),(265,990906280720990361),(267,279804977465557526442846486548),(268,147891428098114),(269,140202229702849),(271,106115422871596),(274,92919941062758),(276,96218610196582),(277,100616656707686),(279,96218475946086),(280,100616522457190),(281,100617059360870),(282,94019519832167),(283,819750800968704103),(284,819750800901554279),(287,70125113921495876399997030),(288,64987179219662197259681857),(289,2089150),(290,886420382720331309042683936869),(291,105565331554456),(292,2596457948433374528592112544874544),(293,8707705475438841454636),(297,614087174751281763766183862375),(299,1139516821147558041),(305,8449509606301105332326),(306,102816082649132),(307,102815814148140),(308,17047691348),(310,761200156045508710),(314,2596457950851595089192046538858556),(318,17114341559),(319,837725059920863261),(320,6936768498718703976492),(321,8707709976289287110700),(322,1148524020469506092),(323,316950433158339382339982499913),(324,1026937276159164516),(325,8707709976288884260908),(327,105565196312628),(328,846787561231138974403494821961),(332,7010609527556194762855),(333,105015105847459),(334,103916399468588),(335,46245840323287148029976605),(341,742796666782169733297973993489),(343,102762421305909871135793181),(346,1022575349041095358548436992021),(347,106114751782956),(348,136903694557286),(349,106114751733804),(350,97318121644076),(351,106114751537196),(352,106115556941868),(353,869299194304979095),(354,864788446912315437),(358,106115624304809),(365,34155954888288459867660308),(368,8560081976654650449964),(375,17047691388),(379,8560113508450185797768),(380,104465886920727),(386,12214345753),(397,8560050449808729817132),(402,11584834534455803985946),(406,1148536666665181337),(408,7416352316139158839398),(412,118209782161556),(413,465562774214825195847267183219316640899157),(416,64987179219658349439336601),(417,999920077985022105),(418,136897586765883),(433,9187478457786534404240),(435,9372067473722866565256),(436,103916399665196),(438,623978303760381189603921281068),(439,9298010295745849294893),(440,2150123604822501389363800002658310),(442,9298023808194401501229),(445,139100905775148),(446,7121204412059317501996),(448,66497856761725583470239788),(449,131403116462125),(450,1148524020469555244),(451,140202162593985),(452,7121285486198257819692),(453,6899906535218853650476),(454,972870438513459345),(457,7221013222030961232167106725191725),(458,136347495350312),(462,136351657132184),(463,855784545856987280),(465,1032480683002389265719606222889),(470,102816619552937),(478,1139513520800637068),(480,106114751643692),(482,7969808684294551576709),(483,1121496923871846502),(484,1148524019999514668),(485,7933005268139209949286),(495,4605269960899894172987930842523376364684361732),(496,2596457946921479298736984867184665),(497,5111781303063436653487595003945000),(498,3726688201035088969732),(502,2596457948433226900589728927948841),(507,869298094457749548),(508,125905424130092),(510,905329638242418824),(511,136350717378613),(512,7379566908329374957608),(515,32702359268957250212457692545293912996525304233988),(516,9150634524631467434087),(517,118210990497894),(518,14362935495),(519,11476983853),(520,14362927207),(522,8783315833018771807977296250568724),(523,8458230324885875828363312023380041),(526,963886878691082305),(527,8412580050869128929325),(528,65289373713508319360090244),(530,567611094808594342403995099243303550558214),(531,851279839670779948),(532,21270183535853054370840062318959091741),(533,100063880069172),(538,70126110225840185393356998),(540,9297888682611179692156),(541,614074782892673303347551207468),(543,7646760605861822893744479353348169),(544,70124818742059450730348568),(545,70124781871092051637207085),(546,3456909541808766084311906569676564648971132978),(547,2150123604822501335320604474130436),(548,12080128052),(549,7221280614359363798183568682098724),(551,16979787800),(553,7896017178007041646644),(554,1032480683002389265716452073501),(558,1513254010118275088),(559,74961407666921881294012561),(560,14027399313),(561,16711753897),(563,2596448046424401973994289273085988),(565,761199606222594092),(569,855787295844098092),(571,911162558709700141009657503785),(573,10201563160),(575,869299193499730073),(579,14227767348),(580,869294245227429932),(584,103366958029716727928602697),(588,1121506270660337766),(589,917544),(591,102815277228076),(593,8191327264457341788313),(594,1117020815994716263),(600,125352446599271),(605,954873080286224409),(606,14564384981),(607,6235747184072773926956),(608,14564384969),(609,16711885015),(610,14564384921),(611,7084238822330750910504),(613,869295344739098744),(614,14564368585),(615,16711885013),(616,14564368537),(617,1135006066506440749),(618,16711885001),(619,14564270233),(620,16711884953),(621,815241703044882476),(622,815244451823951916),(623,940910600596104821564523413549),(631,869299193029853342),(632,1135012671696379949),(633,1810645),(634,2072797),(635,1810589),(636,959370087273570452),(638,99516003393577),(639,14832803997),(640,66497598520821549441884204),(641,15237560108916392214578),(643,1648378493627318318),(644,1827031),(645,2089183),(646,1826975),(647,17114587351),(648,14967038111),(650,1032480683002389265717794283561),(651,140200686117008),(652,6752269528935523483692),(653,1427417852666956546035325347934166358295781396),(654,9408681737044121247788),(655,14967054545),(656,1148536115768516761),(657,14966988961),(658,14832836817),(659,14832771233),(660,122060556402833),(661,999920078052524192),(662,122060556402848),(663,122060556337312),(664,990909029500002437),(665,120960776274080),(672,940903345491372367684200529965),(673,1026913085091373101),(676,97318121750572),(677,37782658488106155097038873),(679,16712007833),(681,108203214796077944535818278),(683,846776246016712748),(684,131407277514854),(685,131407277252710),(686,9187528005630316191846),(688,1071984269093052518),(689,130857454321766),(690,7674714822310257369228),(691,130855172620390),(710,125357748199465),(711,1765436344710070278),(712,128108473950310),(713,136904835670118),(714,136904835407974),(715,128106594902118),(717,940910600596077796668224602157),(718,20771236175412418429783007280524140550),(720,100067035111527),(721,1049464070926041191),(722,140203772993638),(724,62642262883220053145554774862628200454),(725,616540384777203827046689087524),(726,954873082366459969),(729,1135023664531472449),(731,963863239258193974),(733,7221379652282700511306904238661652),(738,2039860),(739,1135044007510081660),(743,18777596976114776542098490935151214596),(744,309517955485106975423336677382),(745,1032479775533247787902085439517),(746,7379454296350673117224),(747,2596457951153642076658263593918500),(748,16040444007),(750,8458074326306743374269866041704468),(752,21436195036172093023793642868339974214),(756,500916914047733688568053822463071360368656),(810,1338738079320908069915986548015108),(812,14499438098204019703812),(813,2535603290470288584192343247396889),(814,14647012050793696116740),(815,819754096349077556),(817,484597983728557160397603940590513384341585),(821,104465886945443),(822,17114710231),(823,3514709),(824,3547421),(830,1121489226216284259),(833,3345258794391108064207753862736873961671491588),(835,32039338422149743168847878),(836,15532708014095745040434),(837,7084410014645753479221),(844,3481969),(853,2535558722512516134796365530431500),(854,99139628415845147576139784),(855,3547437),(856,140204444033049),(862,3383607),(864,3383611),(867,316950433158352886539915468841),(870,3547457),(872,869294787264938012),(873,1148520721598849171),(874,59485062437015105915108400262820184068),(876,12483231802),(879,3514697),(880,3514711),(882,14610105065593773359110),(884,125352446599209),(885,3813588059839979251777158209480600893631021060),(886,3006801),(889,6678482553739794333720),(891,8449433037409784758374),(905,756693807639068712),(908,3449189),(914,139648849559684),(916,1026909785281298532),(919,104465886912675),(920,9297974257601974780028),(925,309519165776233362133256470587),(927,954852191243370580),(929,864780198695960640),(930,6715430087282637553718),(933,107598567364772951415496749),(934,1116981777828708472),(939,1134996176338190460),(942,316950432973696283623354155034),(950,12617996332616766644249),(954,851279839670779932),(958,140200551833744),(961,869295343665283174),(962,1121505171148709990),(965,116556353404993),(968,954868679756390441),(969,32039744327097051387052036),(988,32040260790891270690193414),(993,7220795340956347186655558067339268),(1006,309521886523464344141237518396),(1009,32039338422143145293692932),(1025,12544200349122673844244),(1027,1044943977483362406),(1037,13872496541113814548545),(1055,16040583271),(1057,12282282143),(1071,9150400301163202388088),(1079,136904097587398),(1081,9187433417387113160757),(1083,136902687793254),(1085,128107467563177),(1090,140204444410054),(1093,13872528070709118427209),(1095,1116998272785121400),(1108,7969961824276283056281),(1113,1117012014868136008),(1118,959372833770864776),(1119,12953436321),(1123,905316444572688532),(1124,140202632003728),(1127,990910678767501457),(1129,65289927142860925175013524),(1134,7969898772229010817093),(1141,999917878022185105),(1142,1148535564469084262),(1145,11678261401),(1146,140202162692294),(1152,56221692169610204904169533),(1153,125355600715879),(1155,6752323570481449033864),(1163,8449401512213265662054),(1170,11363460090922572947476),(1171,2596457951153457424542452978843660),(1172,309521584181328966144806576173),(1176,3416405),(1181,3383655),(1185,3416445),(1186,105564391800953),(1187,37782916774040687840886804),(1192,139654890193025),(1193,106114550341785),(1194,1032479775680835256241600561188),(1196,14020102025496744124445),(1198,2596457951153826530584904748990514),(1199,3547445),(1200,963880281621602393),(1201,2292162375397847256624197068423197),(1203,1071982616738316390),(1204,3449209),(1205,104465886814355),(1207,140200014766233),(1210,1044931881915932808),(1212,138547123134529),(1213,977391630326628438),(1214,9150314727822211350612),(1215,756693258352459816),(1216,309521886523486867637536489532),(1217,1026909235994984512),(1219,1116998272918945845),(1220,104465886896230),(1222,38690090803652566576316438),(1225,4706083593994918255770734557307016),(1227,959366236768223379),(1228,1121524407165583400),(1230,114852565098906732856778781),(1232,12544330953511867547668),(1233,574473094970082794893887996036),(1235,3416421),(1238,100616656674966),(1239,100616119697552),(1240,7933005282983690838118),(1241,905316444572688534),(1244,2109620692288900978903601092263956),(1246,968380035039084688),(1247,14056905430107817787460),(1250,32644797613785568709779494),(1251,1026913082406707240),(1254,15348267596607023546456),(1255,14056995511447354933336),(1256,963870936913961112),(1258,100616656568422),(1265,136902687924377),(1266,7010586999660775391376),(1269,16979525732),(1272,96721112950556404138606640),(1274,824251101054394471),(1276,8322482228),(1278,12618117933655130808342),(1282,7084364964907732607040),(1284,106114751733918),(1289,10805829785),(1292,118210252169375),(1295,94905178138069340432818202),(1298,3449173),(1299,3121493),(1300,1076487866035806344),(1305,128106528039079),(1307,107599010140683813456879657),(1311,136348099911745),(1312,104465886945382),(1313,1148518520562253926),(1315,999917878961758361),(1316,100616253915238),(1319,3383639),(1324,118209782268057),(1326,113643749955258444944179241),(1327,118210252169369),(1328,12544240881519320178708),(1329,13134590743870720811049),(1330,107598567396306945705582628),(1332,13134568225872584286281),(1336,118209782268051),(1339,6235720156976914792593),(1342,114852675792889672457035836),(1346,9372067513856114532461),(1349,2596457951153642108186760862728240),(1350,14056833363716612964372),(1352,12281241623),(1354,74961813432233408788217958),(1357,9187383881097264046233),(1359,267426484283635823224025587732),(1360,309517654655852345188011106340),(1362,14020102025498287677499),(1364,905319193217540233),(1369,68915524019091294072545385),(1371,113643749955255696165109847),(1372,864791192133959733),(1374,117659959255191),(1375,11363757331797655191572),(1378,20771662155537440301522509057554415676),(1379,864762055344726080),(1383,8412679134458977919061),(1385,125352715067437),(1386,103367511405016791560798230),(1391,2596457948433116197610038185394196),(1395,100066833408053),(1399,864796144097034298),(1401,108203214796076295335501894),(1405,1121501872545857561),(1406,1026920782679572580),(1407,1116976278525108265),(1410,963853891261898837),(1415,819747494782476313),(1417,999917878961709203),(1418,900812292571865128),(1420,7084364968756828586048),(1422,100065759666229),(1424,117659958976631),(1427,13872528070709923864664),(1434,7221379655909810011544118534676500),(1438,8412471985915394564120),(1439,13909421561056030588988),(1444,8191327264457341984921),(1452,963870936712544405),(1454,16040927399),(1455,139648178266165),(1458,2596457951153937301127937294794812),(1463,100067639099417),(1464,972865490711019541),(1465,8376927351593282970459234346778646),(1471,1860053724232704050),(1472,20771378184468201260301011912183021588),(1473,810740302104961048),(1474,119988322832710093093519364),(1475,140200686051478),(1476,140200686051494),(1477,8322318388),(1479,819738703185846296),(1482,972878135094853780),(1486,972895729294188692),(1488,1135012671696379957),(1490,886422498856803789577086885989),(1491,267426182052135883570458206230),(1494,31133566489239492302782484),(1495,4340913555048982131126227610738821),(1496,13134563722822712401961),(1498,14056833363716612964420),(1503,21270041536699583187071434083579592774),(1504,1148554807063281717),(1508,136351657132057),(1510,2596457951153642076651117640908836),(1512,933445479712025428483052675117),(1513,2596457951153642117196160751337520),(1517,761200156850913382),(1518,76171514163677233965932569),(1519,13134644787066249257001),(1520,8322482276),(1522,2596457948433448315573356393431088),(1523,279805582444985181619504750612),(1525,12544330956260780974100),(1528,17114194087),(1529,139104864895028),(1531,14056968488198980911154),(1532,1135009372893569078),(1535,2190757759251544686370865824809028),(1538,292182262422707962826025648148),(1539,869298093518225553),(1541,911162558709727164258098618413),(1544,103367511432038939215175750),(1545,534854781217969167059612000392),(1548,13134969048988400803941),(1550,1044943426788049029),(1552,2190757759251544668352068463411268),(1553,824254399589310608),(1554,102764192359993925010366493),(1555,1042379669217645936607092088885),(1560,7859177755599434850368),(1562,7416415369282788204646),(1564,21270183513564995175554004592078651412),(1565,977381735594664085),(1567,972864940955304072),(1568,7969817686545936883848),(1571,136351589531748),(1574,14020102025498220863548),(1576,777463219196379063835288641562),(1579,7969817698090406273160),(1580,574473094970082794893888233608),(1583,12147687524),(1584,105565331554345),(1585,136352328237097),(1586,105564391800885),(1595,810740300023922713),(1598,2596457951152682773895092763861012),(1600,963870387895713817),(1601,1135006066506440733),(1603,102762421305909871135760404),(1605,13134590746619634556964),(1606,13134644792563942072356),(1611,954863188640956441),(1612,107598235323386771469148165),(1622,534854781218009700555769921681),(1624,8560320671284265689221),(1626,1026926280237154329),(1627,309521885859327508242703425577),(1630,316950433490434824910536146980),(1634,140200014897321),(1638,13171524772660922433586),(1641,20771662145633012960815346511126167597),(1643,2596457951153199170125421045161996),(1644,93091900251240875354857492),(1646,881516071130456509336536031252),(1650,14020102025499026227260),(1651,124826092412245835076223026),(1652,114852675792884723244965917),(1654,1044950023857815697),(1658,1135043453593165925),(1659,1135043460841013357),(1662,105565196853289),(1665,136351656091689),(1667,66800973817955370804969525),(1670,1117018063188656233),(1673,100616455266451),(1680,107598567364772951415431209),(1682,16980353052),(1683,1148521271623344285),(1687,8519236030275314504138046770479164),(1690,7084410014100092207265),(1691,614075690361886853051016216620),(1692,102266795630643),(1694,6973684503757633945628),(1697,136351522816065),(1699,12618036868861838139465),(1701,113643749955258445145481289),(1702,7896062250843532353688),(1705,125357748330601),(1706,1144051210186719272),(1708,68915450200581002192322588),(1709,20771662145633012813227876524625338397),(1713,7969862727489610219665),(1715,1338767792904866543444695304945668),(1716,1116998272919339128),(1717,136351657033793),(1718,1135007169977983041),(1719,963870383936290881),(1721,1117002670965063745),(1722,14899970075),(1724,136904835653801),(1725,841825826218405933858657837069),(1727,139100435169332),(1729,14020102025498287628341),(1731,114852675792881973996199965),(1736,7121204404911619604625),(1737,534852968530387177594783252633),(1740,124826203092707527279206455),(1746,113643749955258444944171081),(1747,99517077585960),(1748,777463219196383572383053946915),(1753,139654620258357),(1754,1116992775226589249),(1755,1116998272919437432),(1759,972895730300821651),(1760,107599010140682713744089156),(1761,114852565098913881561800764),(1763,37887379405293939354674200972111290504),(1764,7708197101385844333972135791304749),(1765,102763306898245296610058260),(1767,911162559152462532824600518697),(1772,104465886994595),(1774,14020102025498623172653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2442044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12642dc80d10a35 0x118c47f88db1176 0x49c01686050c0e 0x203c43380531096) (w 0xfe48980310936 0x1c9402b80ed06cd 0x31042a4407b82a6 0x2a6c4c988c68197)) (q (w 0x13642cf860700c6 0x54e2b58c3881db 0x22ec54f807b11b5 0xeb41c588f301da) (w 0x15ac0d0848f0822 0x23fc1e385350936 0xc440788670c0a 0x1ee42028af280f7))) (q (q (w 0x140c54d846d1176 0x1cec3ac83e71276 0x1ec43f8aa50c5e 0x54c0f381dd05aa) (w 0x49c016801f0f46 0x132c44b80531096 0x123c20885b90c46 0x14d424d856b0342)) (q (w 0x219c30288ff078e 0x1e4a03dc031101e 0xfa449d850315e6 0x2a94317873b0eb2) (w 0x101429a856b0b72 0x4ec02e8c2281db 0x35520c1c8f30282 0x77416c831b01da)))) (q (q (q (w 0x7c3d181d903d6 0x14c4258127101e 0x18bc65e81e70936 0x24c1d6822710fe) (w 0xf1c03d80c30306 0x684302889711fe 0xfc3e584cb09b2 0x203c43386230936)) (q (w 0x244c093802d0062 0x212016c0531096 0x9a01fc1a1091e 0x1c033407b89fe) (w 0x212c018880f10ce 0x2d7c016891100a6 0x14c425802d1222 0x18c6208164805b))) (q (q (w 0xc6402d406789ae 0x219c029884b0f96 0x225a02dc02d0062 0x16c00386031b66) (w 0x203c43380531096 0x9a016c02d0062 0xfec4d84031893e 0xc04016405b8796)) (q (w 0x9a042c0531096 0xa6c39240ed8582 0x94402e8057008e 0x203c50482ff0f96) (w 0xb417d889705fa 0x26e20c5c0531096 0x62c0ec824d16e2 0xf6c1c782eb042a))))) (q (q (q (q (w 0x36fc07d81131412 0x1c5447486bd0942 0xfac33e8a6902be 0x16546bc8a851aaa) (w 0x7042a788ff0ad2 0xb1c00f84d90c0a 0x225c0428911121a 0x1f2c17e880f05f6)) (q (w 0x212c093802d05fe 0x21448882ef00a6 0x14e0748026805b 0x214488802d04d1) (w 0x180c30388d8805b 0xaec10483dc810b 0x17405d8cac81d3 0x57e0da8026824f))) (q (q (w 0x126a007c1e7001d 0x594313818b8ca6 0x3bc30c87ff0956 0x17c1a081411002) (w 0x290c0df808d0172 0x25143118d6b1a86 0x292438941bb8786 0x169a0efc0db025e)) (q (w 0x103438988070c26 0x77c5ca8b9d021a 0x350c1e1894500a2 0xb2028c6231ad6) (w 0xf0c4a280511486 0x2a52028c6231ad6 0x454118840d0c26 0x241c09f80eb0e26)))) (q (q (q (w 0x4566b58d430282 0x45401681bf1485 0x35ac1e1894500a2 0x6ec01640518c46) (w 0x184c4028051030a 0xb2028c6231a86 0x251402f81158efa 0x6163118d6b0786)) (q (w 0x16a40ddc6150ffd 0x77e3fd88050ede 0x12bc0ef881b0935 0x296440086170ff6) (w 0x25143118d6b1a86 0x144402856d0786 0x350c1788613030a 0x1c4a0c2c6231ad6))) (q (q (w 0x77e02c8aa9045a 0x3ec406864f1319 0x350c210860f03df 0x14431183c3128a) (w 0x184c40241f18ff6 0x3bc3ff8bad0413 0x1fec10a81f10186 0x350c05c818503be)) (q (w 0xf0c4a286231ad6 0x2e520f8c80100a2 0x7c4075860f03de 0x1fec10a80511002) (w 0x350c05c818503be 0xf0c4a286231ad6 0x7e4290802c83df 0x2e40c281df03de)))))) (q (q (q (q (q (w 0x35ac6a183c3128a 0x8420c2c0510c46 0x14c438981d1037e 0x25144fa81850282) (w 0x35ac01680510786 0x31620e8c4f30c46 0x10440c281d1094a 0x1444fa8613173a)) (q (w 0x35ac6a183c3128a 0x21c1b441d18c46 0x1d2431789430fea 0x13b4255862716ca) (w 0xcdc40687ff0c9e 0x744172860f0c2a 0x2e744008617004e 0x251430988050ada))) (q (q (w 0x188c6a18d6b0786 0x6140a081b500a2 0x1441e1894513ea 0x20320dac6231ad6) (w 0x16a4313860f0c9e 0x20142b686170ede 0x1fec25780510c26 0x350c5ce8801036a)) (q (w 0xf0c4a286231ad6 0x6d63118d430376 0xb453081010de9 0x842080c5350ada) (w 0x268a0e8c047045a 0x14fc08087fb094a 0x27d407580c3030a 0x6d407787ff1ad6)))) (q (q (q (w 0x188c6a183c3128a 0x824028848f0822 0x2002028c6231a86 0x25140168051065a) (w 0x1463118d6b0786 0x1441e184c51289 0x13b4307880c830b 0x82423483eb08fa)) (q (w 0x2c5431387491262 0xf0c4a284d70ff6 0x186402884a71a86 0x62e0c586231002) (w 0x25140c584d10ffd 0x251426280510786 0x126a0c5c0510786 0x184c6a141b59252))) (q (q (w 0x12428041df8c46 0x16a427389431486 0x160c6d282750e92 0xb430c864f01ce) (w 0x135c3fd41ef867e 0x2034253876f03de 0x20040ef88050c1e 0x350c02881ad030a)) (q (w 0x188c6b5818b004e 0x349a028c3c3128a 0xb402887f51a7a 0x350c0c580271ad6) (w 0x188c6a181bb0c46 0x616212802080a3 0x16941ed82930ac5 0x135c19d81090a2e))))) (q (q (q (q (w 0x1f743fd856907ce 0x11a4006862708fa 0x42632686190956 0x186c006821b0ff5) (w 0x200410684c50fe6 0x293c51289690212 0x193467487590ebe 0x9c276849b03fe)) (q (w 0x5142e84109901a 0xc9c194863b04ba 0x62e31786c30ebe 0x6ac6d383370211) (w 0xd843fa862f06ee 0x25fc0168379101a 0x2f4a084c7a90fee 0x126c32685bf0b12))) (q (q (w 0xa842e58073054a 0x143c1d38b890c92 0x1fcc30d81b480e7 0xb4400862f00e6) (w 0x200401683870ff6 0x1cc24783e280e7 0x20343fa81090242 0xde40d5837706c2)) (q (w 0x369c31183370fee 0x1fda039cda700a2 0x16244e7410980a2 0x2dca0d6c64d1bba) (w 0x1cc0dd41b5880a 0x6ee3118da680e7 0xb207ac0f5004d 0x7c32f41df870a)))) (q (q (q (w 0x7c6147882e83df 0xb20ffc2430059 0x191c01642098a16 0x20cc68388948437) (w 0x90e00c8846845b 0x2f040d28009048d 0x936187802d05a6 0x9a646b878b110d)) (q (w 0x14d42b783eb1841 0x314412e837084d7 0x16d42a3426f864e 0xfcc1ef42718a6e) (w 0xf7213dc3eb07e2 0x1444523428f8382 0x131446942c1898a 0x269c0c242d591e6))) (q (q (w 0x1f8a0c2c4b51262 0x58c13b825f04c2 0xabc23e80d3018e 0x1c74357866f1342) (w 0xfac25a854d0e3e 0x12cc42c416388d2 0x13a42e0863a84ef 0xb7e284834285b3)) (q (w 0xb2175c36107ad 0xc5c20042ef91ea 0x13b4214431b8602 0x9a191c64d0c5e) (w 0x139c602432b89ee 0xcb603b85330a0a 0xcee484858118bd 0x7c31782c90d11))))))) (q (q (q (q (q (q (w 0xd9e4fa82068687 0x842052c05f0149 0x135c052804717e2 0x8ec01688930172) (w 0x12a423e42118002 0x11a410888b707d6 0x136c01384ed18be 0x411d89f5040e)) (q (w 0x2fcc487861511ae 0x2392108ca2505a6 0x84469743718672 0x13b436c862f06e2) (w 0xb94013833706d2 0x8ec4fa820709b6 0xb4c5f9890f0a7e 0x185446b8c5f0002))) (q (q (w 0x6ac1b382e48423 0x846000823b0422 0x6ac15f81bd07b9 0x9a0dec2110f06) (w 0x139c276817b82f6 0x241c04e8cf5158a 0x41f58587037e 0x4345ca84a71486)) (q (w 0x1b64317833f0422 0xb417282070da6 0x185446b81bd1126 0xb4c5f9890f18be) (w 0x81c0868b951166 0x135c052409d85ca 0x12a467b8ac4814b 0x2942c688b707d6)))) (q (q (q (w 0x1b64276862f06e2 0xcdc0f68369004e 0x235c0168a43013a 0x2fcc48780010c2a) (w 0x84462f853f05a6 0x1b640478202813b 0xcdc1ab834b1126 0x23e01380010476)) (q (w 0x34dc0dec3b10059 0xf0409683d28407 0x6ac4b78b87074e 0xb440a285ce825b) (w 0xc9c19281e50b76 0x1d7c3608a250e32 0xacc53e8bd30eb2 0x28fc67b825b0b02))) (q (q (w 0x26240eb838f1212 0x43cd88a30462 0x18bc27681c50186 0x22da0a2c53f121e) (w 0x11a4530848311ba 0x2394208812f0262 0x235c0618a5905ea 0x1484472421181de)) (q (w 0xace45b81f91006 0x1b5420888dd0905 0x104c26b805f0682 0x79410882150566) (w 0x1d7c49d8a250e32 0x235c061879b0eb2 0x39c01381c501de 0x217c0e881bf011a))))) (q (q (q (q (w 0x2562108c0010ae2 0x25c0a28211147e 0x224c01680b903a2 0x235c27680010476) (w 0x7dc047802701de 0x1b6404e80e710be 0xb4c5f9890f0406 0x4096802c8003)) (q (w 0x9a000cc47013a 0x8dc0eb408f8a3a 0x11a04ec267043e 0xccc0aa85c90142) (w 0x184c133843b045e 0x183c005801106d2 0xf24449401183ee 0x96c193802d0722))) (q (q (w 0x1b0400088630596 0x184c67b863b0eb2 0x18bc30a88d709da 0x243c00886d90696) (w 0x7dc26d80270c1e 0x2861e4802c8023 0x202c181812d9126 0x440eb8225028b)) (q (w 0x460fb800110c6 0xb842a484d7187d 0x2f320e8c0570b2e 0x74445b8c471ace) (w 0xc9c18181471016 0x25643ac86c1143e 0x24243cd88a305a6 0x5451f801110be)))) (q (q (q (w 0x443183910c5e 0x7460008c62802b 0x17445b859704b1 0x23b42a48047050e) (w 0x304087810b11ca 0x543ae874d0286 0x1b6427682cb0722 0x13740fd80ab004e)) (q (w 0x235c67b81d11016 0x28fc30a861318be 0x44318893005a 0x18c4008885f1212) (w 0x1c6413d854c802b 0x17ec29b87590ebe 0x1e6c2eb8a7d0bde 0x2ae31780b30b02))) (q (q (w 0x6ac318828512a1 0x2ac09b86d88167 0x76430a88d70166 0x202c3a688fb19ee) (w 0x12242ab861305ca 0x217c48480150356 0x23a00ac6310022 0x4dc449802d06ae)) (q (w 0x23e19b82e5040e 0x23c36c833f0259 0x46008885f002a 0xaec00ac5c90495) (w 0x224c36c808f813a 0x27648783570696 0xefc125818f046d 0x5542e4829b0bb2)))))) (q (q (q (q (q (w 0x11cc04781d70666 0x101c6cc86d904ce 0x322c59a85450046 0x24ec51287190b76) (w 0x27431e87590ebe 0x33dc276856b0a6a 0x184c01380c318be 0x1d3426d82e5038a)) (q (w 0x24243cd88a3040e 0x443180110c3e 0x243c2ab861511ae 0x7ec0a2408f8c1e) (w 0x218c04780db05ca 0x2cc449408f8002 0x36a4002409d947e 0x8c3ac81470d82))) (q (q (w 0x1cec65e8a7d0eba 0xc0c62f862f0b72 0x224c36c83910596 0x7b40d58369004e) (w 0x4404e808f066e 0xb4c484860f121e 0x4431879b1146 0xf2c5ed8c1c8003)) (q (w 0x25ec4d88c3f015a 0x102c2cb885f00c6 0x2172002c8e50122 0x186c01688df041a) (w 0x62401640118c32 0x354c25883308047 0x2765fb8636811f 0x7c31782c916fd)))) (q (q (q (w 0x2ce1e182688157 0x235c3048bc10031 0xb41e18121063e 0xbec68988568183) (w 0x94425f81fd0e7e 0x42e2a486090032 0xb43be82fb10ad 0x32b4176810a821f)) (q (w 0x6fc02e838d0176 0x190c3368195021e 0x13643c887ff0c8a 0xb406087bb0786) (w 0x42e46b86090032 0xa9c37581030d0d 0x17940ee84190fc6 0x323464c8545189a))) (q (q (w 0x269c4a186e10e66 0x116c39187271276 0x10145df855108b2 0x16544428535119a) (w 0x19443ff854f1af2 0x22643c380430f22 0xb406087bb11a2 0x64439801f11aa)) (q (w 0x172c46b83c30c12 0x10e46b80850216 0x1e44042c9e30ffd 0x3043dd80431156) (w 0x235c1e186090032 0x160404288aa8087 0x235c46a80430afe 0x1e2c06087bb11a2))))) (q (q (q (q (w 0x16542a787ba8087 0x121c3c887ff0d62 0x1e2c46b802d0786 0xb41e18bc0810b) (w 0x30c0c140c191ae 0x168c3288153198a 0x1364301862b11b2 0x21cc01684130182)) (q (w 0xbec42b81e70786 0x235c46a808511a2 0x1ffa021c78b0086 0x235c1e1879108c6) (w 0x121c02188ab0f16 0x9a021c0b30c0a 0xa74013408586d6 0x30618984488167))) (q (q (w 0xbca081c27d0059 0x1d5a085c2f10586 0x16cc27c80f301c2 0x2e841a8834d093e) (w 0xcdc1a780270786 0x2241a7832a81c3 0xd3424f8439066e 0x2e841a7802701c2)) (q (w 0x2322044c3510786 0x9c27d814b0a16 0x3860168089069e 0x4c42ec8a490775) (w 0xb429686430c8e 0x39406c84e31202 0xf0c27d838102ee 0x1d4045808d066e)))) (q (q (q (w 0x1d40d883bd0362 0x9c1a682d301c2 0x113a070c089069e 0x3843068043003a) (w 0x194c47c40898112 0x3ce0dc802681c3 0x20cc67e8301098d 0x2bec1868892821f)) (q (w 0x10c443412d909e 0x28e05184648263 0x2028c31d00a1 0xc1409641458c12) (w 0x51e0208d0c825b 0x22a20a5c4d711d5 0x304087415589ae 0x626307836c821f))) (q (q (w 0x2e9a0c7c2cf039d 0x186414841958952 0x6fe19f873a8373 0x9020e2c58108ed) (w 0x1c5d741cf891e 0x75e256865a83a3 0x6d20fec58b0d8d 0xf405a41b58c3a)) (q (w 0x2d61af8d5a807b 0x16a202fc05f0159 0x187421f40ad8c3a 0x81e2ef86628407) (w 0x26a106c5fb080d 0x23cc0b2409b9286 0x62e1a4818a82cb 0xb2108c34704dd)))))))) (q (q (q (q (q (q (q (w 0xe84016421f874e 0x8de2d2802c845f 0xb2120c3b90059 0xea4016424b876e) (w 0x99e1d5802c84b7 0xb2134c3b50059 0x1924016426f8766 0x9f6322802c84f7)) (q (w 0x9a016c6430059 0x534013416982d2 0x53e0a78026829b 0x9a0a4c149004d) (w 0x39c013415182a2 0x37e06f802681cf 0x9a06cc0d9004d 0xdfc013428586ee))) (q (q (w 0xa761b280268523 0x9a153c373004d 0x6c401341b38366 0x6de0db80268363) (w 0x9a0b6c16d004d 0x39401340f181e2 0x1d603a802681cb 0x9a0d3c1a7004d)) (q (w 0xdec01341a98352 0x7b60f680268567 0x9a0bac175004d 0x5dc013417382e6) (w 0x5660ad8158804f 0x1f203cc15b00f1 0x56c1b7407d82b6 0x56e0ad837482ef)))) (q (q (q (w 0x1a642f185cb0059 0x15f4167c74f0587 0x22442558ab70b72 0x11bc1168613111a) (w 0xb4622b8ac70c62 0x6943fb80f71105 0x1d7c4b483171116 0xd7444885b90c7a)) (q (w 0x122c03d8833111a 0xb4409886150c22 0x3de56384e70a4e 0x14b402381870435) (w 0x220c09884cd08c2 0xb3c313888b0956 0x3dc30c8457158e 0x2244444857d0b72))) (q (q (w 0x21a4345821a81ef 0x184c4198ac71b06 0x213a0c3c0f7111a 0xc0444187f7007e) (w 0x20cc0068317034a 0xfe30881310c26 0xaf42a48241073d 0x23cc3fb884f039a)) (q (w 0x2b1c0d28cfd0602 0x184409886131066 0x14a40d48046857b 0x16fc15e41a98a5a) (w 0xfc3a48943030e 0x186444880f7111a 0x90410d403f9112 0x61e125804681ef))))) (q (q (q (q (w 0x3643a142bd873e 0x97c32a42cf81ca 0x1b0c36f83250846 0x309c1c7871d0192) (w 0x16f4520874b042e 0x102441983eb03ce 0x182c3078869111a 0x225419b82a70286)) (q (w 0x224401f817b02e6 0x1e0422b851f0a4a 0x129c11d81211102 0x15a40d0808d012e) (w 0x222201fc6291126 0x48628285091a8e 0x86a0a1c50910dd 0x1d0a153c02d107e))) (q (q (w 0x127206fc0f101be 0x130c284862b1af2 0x10345f3878481e3 0x224406880f11112) (w 0x118c44186091066 0x2712168c605111a 0x16e43c281951522 0xb84301889485c3)) (q (w 0x1ecc263848f081a 0x8ec448884f05a2 0x118c4418605111a 0x87422d819c85a3) (w 0x27141358105020e 0x12a42d58405032a 0x22542dc84d90572 0x222417f87b30c06)))) (q (q (q (w 0x20cc44888810f02 0x220c302888d0c12 0x18aa082c2d108c6 0x41e08285950986) (w 0x41408381f90285 0x35e40a1410588c6 0x182418a8832820f 0x1ab20cac1050fee)) (q (w 0x139c0a085330096 0x12a4530847d0186 0x31842ae888908d2 0x299438e86df0cde) (w 0x18ac2c9888307d6 0x78c0e5815f09b2 0x22542dc86091066 0x1fdc44885810c06))) (q (q (w 0x12e0ca87b3020a 0x136429f85a30c55 0x41402581950f66 0x1640728140833b) (w 0x1d0c1258dd880b3 0x10c408681111b26 0x50409d84110866 0x8d419a421d973a)) (q (w 0x6f414c82f102d2 0x8740618abf10d2 0x674630862b00b2 0x12c51b871f12be) (w 0x22542dc81cb02be 0x78c44885810c06 0x4143fb86091066 0x12e0ca87b309b2)))))) (q (q (q (q (q (w 0x9f2082c5cb04f5 0x181444641698b96 0x181c098404b8096 0x1232025c04b032b) (w 0x9f20cec05300f6 0x8d62e5821d837a 0x74a135c209054d 0xcdc20b41d38096)) (q (w 0xb742fa88331b86 0x250c2ee854d0a8a 0x12d42dc8583134e 0xa661f5804b1126) (w 0x251458c822b14e1 0x30c19b833905ca 0x19bc3af8c8719ca 0x20cc427871d0e32))) (q (q (w 0x7c30d88891b82 0x2adc59385ef0be2 0xfac14c87490c4e 0x224c3268583096a) (w 0xa6644685b90096 0x4be088812f0a31 0x30d444682db15dd 0x20cc07180c30c22)) (q (w 0x183444a40e381de 0x6f44348891035a 0x30c4111861905e2 0xb9c11d84c7095e) (w 0x19aa15cc04b1126 0xae4441889101c6 0x4bc17a40e39862 0x38e618822301c6)))) (q (q (q (w 0x3372097c1b307b9 0x340c12142b98b5e 0xc2c41742d19016 0x86a16ecae70fe2) (w 0x1d2452e42e1843e 0x2732181c5850746 0xe344f2409b8136 0xc7e59f8626860b)) (q (w 0xcce43283011091 0x1ecc3d783070f8d 0x131408f412d825a 0x2ae219ac1410272) (w 0x96c02343418182 0x35b444a434784ce 0x26414283dc869b 0xd4602e8346869f))) (q (q (w 0x1eda1b2c3eb0b39 0xb21b3c4bb096a 0xfac5ff436b8a12 0x17bc2f8801f090e) (w 0x74e0e987f686db 0x1f2211fc23f12a5 0x994197436f861a 0xdc610f83da84cb)) (q (w 0x51c47d857f116d 0xc1c42e41479aa6 0xdd62868a0886e7 0xd2643283491099) (w 0x26ba1bbc0e705c9 0x128a09ac1350362 0x21921bdc4c50a1a 0xdfe30c861b0342))))) (q (q (q (q (w 0x11c230807d0ac9 0x184c50482530442 0x188c4d980910226 0x87c13e40918382) (w 0x43e08781a48227 0x3d607380f50511 0x992110c2d31715 0xc1c47d425384de)) (q (w 0x25ac39442658c12 0x21740de855708e6 0xf0c144836904ca 0x1f74520805084cb) (w 0x1ca42ab81ed09da 0xbcc46f810d0956 0x10c30488fb14be 0x99443a862f067e))) (q (q (w 0x9be1e182890442 0x18642558ab30645 0x10c02881a10a92 0xcfe1e182410512) (w 0xcfc6ac831d1009 0x21d430488fb04de 0xf0c144822104ca 0x7b407a82e484df)) (q (w 0xcfc335805086d3 0x88413781f706d2 0x21d41e1860911f6 0x182447d837304ca) (w 0x7560de81d484cb 0x23ea132c26511f1 0x992137c60900a2 0x92c39742658c2a)))) (q (q (q (w 0x1640a0820f1552 0xcbc20782f0841f 0xbc219fc085037a 0x29dc15e43698496) (w 0xbcc5ca8241026a 0x8040f98728826b 0x6b40b288b083e7 0x9542b488f90c4e)) (q (w 0x18640de82ed10ea 0x59608881a10956 0x8544c688c71161 0x7cc0b28a4105e2) (w 0xaf404681b100ba 0x4d407d8111021a 0x384183885d0342 0x9bc110804304ca))) (q (q (w 0x185462f83c301ea 0x3d430a828881eb 0x6f417940f58786 0x5960de8a40826b) (w 0xbdc39488f3120d 0x18644b486270ad2 0x6c602e81a10956 0x3ac4c680a51161)) (q (w 0x3ec0868729042a 0x29041cf866b05e2 0x3840de81350342 0x1854144831d100a) (w 0x142110c3730786 0x21741e182890342 0x11a12ac615060e 0x25ac11382410362))))))) (q (q (q (q (q (q (w 0xb9410081f31a26 0x9546e580510186 0x1d7c512830710ba 0x13b4110815b0a82) (w 0x10c144860f11fa 0xd4c1e180e10c2a 0x10e62f826501ea 0x42c021821f1119)) (q (w 0x301a070c043111a 0x22341a380f58386 0xc2c402415b8086 0x182447d815b0363) (w 0x9f2070c0e110ba 0xf541eb816b012a 0x10c44680e1059a 0xf5c15b88be81c3))) (q (q (w 0x96c45f415b87aa 0xd1a100c043111a 0x9561ee8221857e 0x2234070815b0402) (w 0xf0408d40e18086 0x46e1fb81a7036e 0x23ea085c21f0215 0x5e20d3c6090642)) (q (w 0x2b4c258827b0c9a 0xa94504850d11f2 0x290411388bf06e2 0x87c17881a7100a) (w 0x6ac19b860911f6 0x3841b088750c5e 0x38642e8043111a 0x384304830d11f5)))) (q (q (q (w 0x354c01b880481c3 0x10c44684b10dd2 0x86a01bc60911f6 0xf641e081798a1a) (w 0x55e0e08156834f 0x12bc11781ad10e9 0x23e430488fb0022 0x8c03283c11162)) (q (w 0x1f04073828505ca 0x6de021888d01c2 0x6dc0a084c511bd 0x55c0328047014e) (w 0x8c0e083d7052a 0x10c446828505ca 0x6de07087c101ce 0xf72014c0a70051))) (q (q (w 0x1f040e08285036e 0x6de021888d01c2 0x10c44680230361 0x182447d80e10f82) (w 0x250c67483888363 0x189c191874910ea 0x237c46884ab09da 0x6c442e83390c2a)) (q (w 0x4401188050dd2 0x182447d88f90c9a 0x223407087c10382 0x23420d8c1b70086) (w 0x237c25582018c2a 0x4401b83390c4e 0x1d7c4b480e10f82 0x19341b088751bba))))) (q (q (q (q (w 0x6ac47c860911f6 0x996021888d0362 0x231c458800d0401 0x99442e830b100a) (w 0x21d46ee875f12d2 0x440d881ab06c2 0x182447d88f90c9a 0x223407087c10382)) (q (w 0x7cc04841b18086 0x36c3948043111a 0x28945f588df01d6 0x23e43268ce90ebe) (w 0x13b4061860911f6 0x1f040d880ef11a2 0x8c0d581b701c2 0x34458830b100a))) (q (q (w 0x23ec021888d0022 0x3bc46888f90c12 0x24607087c10362 0x21d416083c10029) (w 0x2fac4ac8ce911be 0x223431889311286 0x23ec47c864d0086 0x36c39480c30c12)) (q (w 0x3bc46884ed01d6 0x6dc07087c10362 0x5545678626802b 0x244458885d006e) (w 0x234400a8749001a 0x1f0400881b101de 0x1934021888d01c2 0x4630488fb11f2)))) (q (q (q (w 0x561fb817f02b5 0x46008860f11f9 0xde180810310b9 0x18c4008884117c2) (w 0x246104852c8087 0xd1c10d40db89ae 0x13d40e082de81c3 0x5fe28684ee81d7)) (q (w 0x21020d8c34707b5 0x27aa0dbc0110626 0x10c44680110182 0x4417d88408087) (w 0x3b404c825483e7 0x4a100c0ed02b6 0x17407280d90a32 0x95602384d90306))) (q (q (w 0x92c12a830f1009 0x1f0417d885d0482 0x99600888410622 0x18ac1788b5d04f9) (w 0x136413282fb10ba 0x4442083110f82 0x80647d8201111a 0x210410f830110b9)) (q (w 0x56c100888d0022 0x802132c88d01da 0xf5a100c265036e 0x3b40d983dd0442) (w 0x46e076811a8443 0xde00880371081 0x264117829d07ad 0x358c12781b084cb)))))) (q (q (q (q (q (w 0xd1c0bf41b18282 0x3640b68cad0a5a 0x153c6bc81430362 0x1f040d9802309b2) (w 0xc0417f888d11f6 0x4442082fb15fa 0x1364048402390ba 0xf6c0bc8a0882ff)) (q (w 0x2640d8c21f02f3 0x3ec10a81b4849f 0x4d60de813505e2 0x168c299816d07f9) (w 0x11c2ad80af014e 0x5ac1eb82f1052e 0x6cc1b8821f0226 0x8c0b5c4d90c56))) (q (q (w 0xc3c44683150f82 0x44420831711f6 0x3120d9c201100a 0x6d611a81350e66) (w 0x124419681810079 0x293c22b853d092a 0x18bc3ac8a8b013a 0x6d443a859b0592)) (q (w 0x12642b484a9080a 0x118c31584691162 0x23445698651083e 0x57c26c86070106) (w 0x3043e088fb0342 0x227c127888d196a 0x23f4100835b003e 0xb9c00888410086)))) (q (q (q (w 0x21d2011c1b30046 0x223201ec62f026a 0x20140088841061e 0xdac2ac81428303) (w 0x3820a1c54f0b46 0x4457e40e18102 0x6d628482e08367 0x6060c081030365)) (q (w 0x2b541b180fb0719 0x16546a384050a0a 0x260c26c854f149e 0x200c25487c10dea) (w 0x22c407888df05fe 0x234423184ed01aa 0x23f400f81f30c0e 0x8c00888410086))) (q (q (w 0xc0447d41b38302 0x217400888410366 0x31f401e86f48367 0x19440d088030952) (w 0x13b41ae888d0512 0x234406a804311fa 0x15d401180111082 0x301428282e0807b)) (q (w 0x1f0446f84b7080a 0x35401e8007036a 0x2344458849909da 0x7c041860708c6) (w 0x44420804311fa 0x460d981810046 0x8e00881b711f5 0x23ec01180371119))))) (q (q (q (q (w 0x89c17840118022 0xb82011c21f117e 0x8c0d840378a1a 0xf6195852c8047) (w 0x10e1518269008d 0x442c685d50935 0x4340fb87428303 0x6ce5ca855705ca)) (q (w 0x135c0d9830b109d 0x4c407382991106 0x224441981ed0c2a 0x269c4a18dc88367) (w 0x12c44941b78e92 0x22dc30188b883e7 0x8060af809083ef 0x13f2134c2090059))) (q (q (w 0x7cc1878449028a 0x183c0d9889484df 0xc5c67e8051128a 0x92c0c941b384de) (w 0x4ec0238bdf021a 0x135c02c80a50e32 0xa1c04388b70ebe 0x4ee51f890902be)) (q (w 0x6c316821900dd 0x85c22d8bcd0d56 0x84c45b401b87d6 0x4ec27384e90036) (w 0x57c1aa82a903c2 0x1cd40e284571146 0x28fc48485810a2a 0x1ec26885328037)))) (q (q (q (w 0x71422b801b0262 0x28fc2c085150e6a 0x23940af81f31212 0x2e430480e70672) (w 0x112400886091ad2 0x13f40d981f3061e 0x27e40f9830f0892 0x83a00dc1f3061e)) (q (w 0x135c17281750292 0x220c19b84f109ce 0x12ac14c804d0606 0x18640af81b30022) (w 0x188c63183391112 0x14467e894501ce 0x1be00d864d0c62 0x33f403786150261))) (q (q (w 0x6c02888910036 0x4ee307889480df 0x6c67e805100de 0x1440bf880a8037) (w 0x90c632815f0656 0x1fdc028880b0376 0x33f40f9401b8036 0x8c407c81f880a3)) (q (w 0x297c5a48a050482 0x26a037ca59173a 0x12ac30c864d0b72 0x334c2fa8bfe81f3) (w 0x22420a4c5c307d6 0x1442c2888901f2 0x4c427681f30022 0x1314037417f8036))))))))) (q (q (q (q (q (q (q (q (w 0x5fc09d406f8a12 0x318c0f9894500de 0x14430a80510096 0x1be27680f880a3) (w 0x52c11b8241008d 0x112209dc02d0436 0x5220bfc051061e 0x35ea0d9c4690952)) (q (w 0xfac23482170952 0x23cc22b8076838b 0x86c2e582a30bce 0x239428484c506d6) (w 0x19bc39b8279038a 0x1c7c38e87190d5e 0x7162de81e11a42 0x23cc02384f5119d))) (q (q (w 0x10d20fcc4d7046e 0x12942088719005e 0x9a42e581f914c6 0x24242de82a90172) (w 0x135c0a280110c12 0x2e630788b8805f 0xa3422e86ed0a0d 0x112c5d88d2114c6)) (q (w 0x1abc38c82ab04e6 0x302c04387650ebe 0x174c32883ed0e6a 0xd4c15481e109da) (w 0xba0fcc5bd0b02 0x243c0e288b7039e 0x4c4008858103f2 0x41a982a918c6)))) (q (q (q (w 0x6c0bf8609063a 0x182418e890900a2 0x1eb2000c05102fe 0x400e830f09fa) (w 0x1122000c0510262 0x4028830f0c2a 0x6f411a8ba48003 0x7ac10683430fea)) (q (w 0x72c2dd853503ba 0x2cd431585691332 0xbec51287190fe6 0x361c3ac875f1276) (w 0x1fe44e384ed0ca2 0x4400f849b0ede 0x35418887a909b2 0x2032017c1bb0032))) (q (q (w 0x1fdc00d802f0c06 0x202a00dc1950002 0x6000801b0212 0x6e0af80e7118d) (w 0x37c067803110d1 0x135c03180ca805f 0xa643268883039a 0x18cc666403183e6)) (q (w 0x2a7c5ff854505ae 0x1461f58469003e 0x6940af80311121 0x7cc00088330682) (w 0xae444140318262 0x18451287190516 0x152428c875f00ea 0x210c017824b0232))))) (q (q (q (q (w 0x2b1c17882f516b2 0x30c06f812d0446 0x7ec0f682e506ee 0x12c00080110062) (w 0x2ada017c13103e6 0x1d2444880318c9a 0x3542558beb1262 0x13b40f98833021e)) (q (w 0x155c03c82808197 0x1c64238854480f3 0x18bc165875f12ba 0x1e419b84270c7a) (w 0x9442cb85a10a6a 0x18c0fd84ed04b2 0x1524509812480f3 0x17c45468634819f))) (q (q (w 0x33425c809b0bda 0x19342be85b909da 0x1724171828281bf 0x1e42cb85a1014a) (w 0x18c4008825904a2 0x26c067806303f6 0x1ecc0d084c70c36 0x3e4441888901be)) (q (w 0xa642dc857d0c9a 0x32c27681f30476 0x440008131005e 0x186430d84c6805f) (w 0xbc448407983e6 0x32e1138368805f 0x60c04680930579 0x13441a0808d81c6)))) (q (q (q (w 0x20cc01781f30002 0x18540f98833034a 0x8ac61d402f805e 0x135c05183bb02f6) (w 0x14bc0a8818d046e 0xa9c016821b0a5a 0x34940af820909ca 0x14643a140cf8566)) (q (w 0x904023805d08d6 0x824016821b046e 0x7cc080822b1a26 0x183c41980cf01aa) (w 0x86c0a58114819f 0x4406788830412 0xd040d2810f0002 0x2254307883303e6))) (q (q (w 0x183409840cf805e 0xbe0178895019e 0x26ca067c2991121 0xa8c69a83bb0322) (w 0x38e284836b0436 0x26cc09e85231b8d 0x3044249840301f6 0x11a403184d70a0a)) (q (w 0x406307883281f3 0x4c4067c0cf1105 0x2d42fb81488213 0x25205ac4ed06be) (w 0x158412c83c506f6 0x135c2cb83cb0816 0x10c10d410f80c6 0x38c021c50906d6)))))) (q (q (q (q (q (w 0x1ba08ac5090296 0x49644881198afa 0x42400d81151112 0x4442783011066) (w 0x42609881f30002 0x14cc3358461030d 0x231c620822d059e 0x135c0f9815f0036)) (q (w 0x494419411580c6 0x12ac0678115001e 0x40f981090342 0x4401786310262) (w 0x213c1808100819f 0x4260f980cf112a 0x26b409c80570e85 0x124c11580fb1a26))) (q (q (w 0x8ec03c85050242 0x68423481f3096a 0x11c01f8cec80af 0x90412580a3048a) (w 0x86c296852f0b96 0x293c49d8057005a 0x85c38a80c301ae 0x183c41981e70726)) (q (w 0x8ec03c8d2502be 0x220c1f580410afa 0x68424781f30262 0x15e0f38962807f) (w 0x101405685e10c4d 0x402056c4b50afa 0x4240d0803f00ae 0x10401781311106)))) (q (q (q (w 0x4400080cf112a 0x22546928200807f 0x45601f84d7019e 0x48638484150e05) (w 0x26cc182824b11e5 0x1414286849301f6 0x9fa092c1a109ae 0x4ec10d82db037a)) (q (w 0xd6406a8121024a 0x8ec03c81e7022a 0x1042be802f0b7a 0x12ac234803f0022) (w 0x4c400081090342 0x33c44a810103e6 0xc044198615007f 0x1344046884f03e6))) (q (q (w 0x4b401fc001007e 0xe0c197404b8096 0x137c3ba81bd043a 0xc43a489431bba) (w 0x1934008888913a2 0x110a03cc89503e6 0x165c1158a410496 0xcfc58c88690066)) (q (w 0x1e428484c1022e 0xa6444183191066 0xbc00080110c9a 0x1ecc0f984b90096) (w 0x2862025c895007e 0x12c44840798482 0x694419404b8262 0x7cc025808d8c1e))))) (q (q (q (q (w 0x1854419404b807e 0xfc3d981f30632 0x2242025c04b019f 0x12e4007883301be) (w 0x225206fc7b303e6 0x12c09880df011a 0x7cc008802f007e 0x17c418f402f819e)) (q (w 0xd7c25c83e109da 0x90c17d8858807f 0xbec429404b828a 0xe32046c651050e) (w 0x94c0138047157a 0x272013c15f0166 0x9c36c8d390c5e 0x14b4299850d0146))) (q (q (w 0x165429a808d09ce 0x261c26c89e30c56 0x16e4328804b08d2 0x5141218089003e) (w 0x2192013c04102be 0x90c013804b85f6 0x29a44294027828a 0x18f43af871905f6)) (q (w 0x22427685b90ca2 0x153c2ca80270096 0x90c4c3808313c6 0x7b41bb4027828a) (w 0x35ba025c0c103f6 0x104046c57d00de 0x9c1a6804b0182 0x2ce28680f6804f)))) (q (q (q (w 0xbb449d81690489 0x9546c3875904a2 0x19442dc815303b2 0x7c4f184990106) (w 0x15a40a280190112 0x15240c180c30a9e 0x2cc023838d00ba 0x8ec00484d90196)) (q (w 0x6410281f68033 0x2cc2a4804700ba 0x126406581830186 0x8ec00484d913c6) (w 0x22602580198342 0x33e2be85b9063d 0x2241ab84ed0082 0x6425586190c9e))) (q (q (w 0x75443e40df8342 0xcdc641833d03f6 0x23cc03381a081ef 0x1f0c0e4832480cf) (w 0x5843f1887d071e 0x62452080c701a6 0x80c530847d0b62 0x19c05c83eb0042)) (q (w 0x269c15780c10196 0x1d1c3a486c11262 0x11a4329857d156e 0x68400c84ab0c32) (w 0x10407b88a50f3e 0x4c401380df0112 0x1f1c30482468043 0x745c74027803a))))))) (q (q (q (q (q (q (w 0x1b62013c131004e 0x29a40df8715026a 0x12642bf83eb0952 0x1f142dc84630b5a) (w 0x7423d823b0012 0x91417c89fc8113 0x87410d85cb0a0a 0x250c55287b1037a)) (q (w 0x1d1c3a48a4f1276 0x742be80310b72 0x10432784ab0c32 0x11ec20e80270112) (w 0x86098801d0042 0x153a013c1451b6d 0x6840714031820e 0x14240a58043091e))) (q (q (w 0x123c0d0830710a6 0x13b41b682748087 0x10c25a804b06ae 0x193c098857d0b72) (w 0x68401880270082 0x9c1a68021091e 0x8424781a10062 0x9e0088001005e)) (q (w 0x4c400e80f10f8d 0x12e311812c8087 0x100c07f40898086 0x151410a83e70aaa) (w 0x24ec38c82510a6a 0x1d643af80610246 0x33c31e84a706ce 0x15f4327835709da)))) (q (q (q (w 0x7423d80550b72 0x1d42e4828a8173 0x152402380b903da 0x3040fd80790196) (w 0x401080430112 0x9c01781310022 0x214a010c0010082 0x165417d88590b56)) (q (w 0x79c4c389e30a9e 0x5d40a6816e804f 0xf92021c08505ca 0x2f3404e80b703d2) (w 0xb2c31783910eba 0x139c27480430db2 0x22dc0a381b315be 0x170c0af80e7118e))) (q (q (w 0x1e6c32883550022 0x10e31084690c12 0x18c26b8c131365 0x15a460c859680eb) (w 0x125c201843d086e 0x65c29183cd05d2 0x1884282850d00ea 0x922044c06309ae)) (q (w 0x21ec29a8553040e 0x96410a82250ad2 0x5bc04982c504a2 0x2ec03a885f195a) (w 0x218c31085c3118e 0x18c26b860911ca 0x1a6408280c48127 0x194400880870ec2))))) (q (q (q (q (w 0x15a4514827a813b 0x23cc1e6838f013a 0x18c0448093032e 0x293c49d86cd0e32) (w 0x1d643b2875f116e 0x10c2768087050e 0x1824472886308d2 0xac432880270486)) (q (w 0xd5400885c30002 0x2ed431d4043805e 0x40218040810f 0x243c01385c48087) (w 0xbc00080110086 0x7dc3288152804f 0x79c0c185ab0186 0x171426984990196))) (q (q (w 0x20c30484d913c6 0x4401381a10012 0x9e01780010476 0x21340ec808505c9) (w 0x193c4948467060e 0x57c07388c71ae6 0x188c18981f1011a 0x6dc6a540439642)) (q (w 0x226327858307d6 0x21aa021c0430081 0x19c317820b02ca 0x18642558ab71302) (w 0x22402080cb0342 0x193c02181a10c32 0xbc000801106aa 0xc4c0f84043804e)))) (q (q (q (w 0x172c5e88ab6811b 0x8ac2b3804112f2 0x104c1f5840d0006 0x25e431340038956) (w 0x315c3ab8731011e 0x135c0318067078a 0x32c47980031172 0x239c255834d0076)) (q (w 0x4013804306fe 0x2f92001c011005e 0x1d32013cbd30bea 0xee1e282d50536) (w 0x5bc262815f01ce 0x65c061803a8087 0x289438c83cd166a 0x33a43b2875f0d9a))) (q (q (w 0xd54262804309da 0xe3c32882b102de 0xec08280268077 0xc415886510afe) (w 0xfac1aa85c31626 0x9e0208509098a 0xf340cf819b0bd1 0x9ec201838f0aaa)) (q (w 0x3141f885cb040e 0x1b3438c86990a8a 0x1d943af87611276 0x15ac67482490eb2) (w 0xd542e182b10ca2 0xee27680110a6a 0x18c30f801b0082 0x90c01388b7000a)))))) (q (q (q (q (q (w 0x44431890f130e 0x123c0d08031005e 0xc26285090002 0x232002c1310042) (w 0x3392013c48f0342 0xfac04485ef137e 0x193c1aa85c30b06 0x10e18388528063)) (q (w 0x1d1408786170075 0x10c031801b060e 0x1424589848f0342 0x40018027098a) (w 0x104008802f0062 0x684002834d0002 0x4c40008003091e 0x17143e340038042))) (q (q (w 0x2146a64005803a 0x46431787b1037a 0x10430c8b051302 0xd543d6841d0096) (w 0x11ec000824d000a 0x440988021003a 0x1bc2013c02f0006 0x11740ed8689170a)) (q (w 0x32f41f883f308e2 0xcc0df82490ebe 0x1ec427380490c5e 0x1ed4079833f0a56) (w 0x193c1aa85c30ed2 0x7402a847b0062 0xec15885350ada 0x118409180610082)))) (q (q (q (w 0x1e43798047012e 0x12c02a81170196 0x16b401385090982 0x11ec3d680050062) (w 0x440108003049a 0xbc098801d0002 0x5143018db48007 0x1600e844f0032)) (q (w 0x44002860f0181 0x4001802f0262 0xbec31889f8800b 0x180c11d800910c6) (w 0x660018001005e 0x3ec4ea81b90415 0x10ac016850513fa 0xd4c4f8402188d2))) (q (q (w 0x6c26b807704f6 0x172c06e802101f2 0x1a642f58c0b08ae 0x1d4c3a78a4f0d9a) (w 0x12ac30c8ab70e8e 0x113c31883070b6e 0xac42de8131003a 0x1401783130ca6)) (q (w 0x10400880190afa 0x35fa002c0010006 0x1424781a1060e 0xc22780190626) (w 0xbc0008131003a 0x1630a82428007 0x8ec3038009130e 0xa000c0030002))))) (q (q (q (q (w 0x30400040038c2a 0x202a000c02f0006 0x884000400385fa 0x6e17e87a88033) (w 0x1f1a00cc2430032 0x1eba00ec609028a 0x7400c82210236 0xbf43ff40198002)) (q (w 0x9e26080e08043 0xbe1738b6f0031 0x182400c83091015 0x130401e402f805e) (w 0x2c3a018c5090132 0xf02019c2430236 0xbc0194037806e 0x218a00cc0010032))) (q (q (w 0xbc00c86090216 0x14200cc00101da 0x324274802f87ca 0x12a40d98bcd01ae) (w 0x126c4008999042e 0xd6c0f382fd0ede 0x168c010862f0b86 0x50c132854f0db2)) (q (w 0x90c00081810036 0x11d43ff40218022 0x1d7c17e8cd90c76 0x1c7c38c850312be) (w 0x1b642a3862f0e2a 0x21dc13285351206 0xb1c0f3801f0002 0x442e1824306b6)))) (q (q (q (w 0x6e12180210036 0x6c010c2fd1019 0x90c17f82430032 0x171200dc2430006) (w 0xa419a403385a6 0x55c1eb854300ca 0x26407382e5069e 0x202c57f8029850a)) (q (w 0x4173801b0066 0x1fc022401b8032 0x11d423c86830a06 0x336416c863b01ae) (w 0x257c357866f0ebe 0x1c7c38e87190156 0x7c1f58d210e2a 0xab42e1835b03ce))) (q (q (w 0x214a019c62f0592 0x1b6401987b702d6 0xee000801104ca 0x43e2816b10c1) (w 0x11ec0b58864807b 0x5ac42b40438002 0x1fca022c0010f76 0x12600087a902d6)) (q (w 0x18bc38a82b5196d 0x14d451b82db0592 0x18ac13285930db2 0x114024803b09aa) (w 0x4401e804306b6 0x7c00d80190002 0xc54121403b8486 0xb6c4cc403d8076)))))))) (q (q (q (q (q (w 0x99426a86d90c56 0x126c068854b0ff6 0xec01e880d0ffe 0x90c00c80010022) (w 0x22dc01989088077 0x413286d90022 0x1294208805e8067 0x4341498193008e)) (q (w 0x16417982f10222 0xdc4019803109ae 0x87c46b880b0132 0x243c43183ff0002) (w 0x6c00c82430076 0xa1408586d08063 0x400d803105a6 0x1ec26780908037))) (q (q (w 0xc6000801b0132 0x14cc45e842d0055 0x2642688053033a 0xc41ff802b80f6) (w 0x6e00d80010486 0x18244058aff10c5 0x6c142810b0052 0x90a00cc0010032)) (q (w 0x834673401b85fa 0x1c6459a85bb1332 0x1d643af893b144a 0x251c4ce81dd03d6) (w 0x153c36c85690c5e 0x13b424d801f026e 0xbfc3d4401f81aa 0x1dbc3ff89c7003e)))) (q (q (q (w 0x44163801b0ff2 0xdc200dc2430002 0x215c018c1c1006e 0x16e40e540338f76) (w 0x1f1201bc1e30b02 0xcc01dc037053e 0xce12183150786 0x251c00f81d71679)) (q (w 0x4cc36c82c90c5e 0x87c0da815b1002 0x1fcc4e384ed01aa 0xcc3fc876f0ffe) (w 0x4008835d0036 0xa8423f401b8486 0xbc408983c10f92 0x135431580b317ba))) (q (q (w 0x1ae43378a611172 0x56c4738017124a 0x84432821f036a 0x203446c81e301aa) (w 0x6400080110036 0x15a42a740178486 0xbf43ff87a90396 0xbfc00885c303ce)) (q (w 0x7e08188568037 0x240c0c088770f51 0xf0c00f81cb0076 0x442e181e70002) (w 0x6412180170036 0x6d42568800803f 0xc543ff87f3001e 0x4008801b003e))))) (q (q (q (w 0x3e00b82430032 0x8400bc10310c9 0x1824121800f0002 0x90c01b8908801f) (w 0xbaa00dc80b0022 0x31c0b3401f845e 0x1b941cb81a30cba 0x292010c18f0732)) (q (w 0xbc43c1823110be 0x22dc1c7802110c6 0x15341f883eb0422 0x1c6415581e504e2) (w 0x1b0433886af144a 0x32dc3ac87650ebe 0x7c36c862f0c76 0xd7c0e0833b1542))) (w 0x743e381e10b86 0x228c00083c30022 0xec4ed0f36 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1867968),(1,1116985074618130485),(2,14295171124),(3,106115154387097),(4,136351723749416),(6,113643639274794003492151369),(7,9298280534815383289976),(8,1867876),(9,10872832132),(10,106115490045996),(11,138551418126390),(12,1135032461698203676),(13,614087174898851190213291188253),(14,5030602137072033962603357143277592),(15,106115422920864),(17,12953510057),(18,129659803073003585993244677),(19,122060220735681),(20,564558995300359897943755825180),(21,1026937825982095388),(22,1949918),(23,96540679328354938589146716419673763367770542949056516),(24,106115154255916),(28,136351589531732),(31,2596457950851226167817520254525465),(32,1384560),(38,2596457950851595089189845837652009),(39,4739082598037157136290821113590499427693494276),(42,824242302813659160),(43,279804977465557526443383431197),(44,7969898751338826735644),(45,8449577170191120539750),(55,3671425659844949167736260580253725),(56,309521885785477477703784570905),(57,103915996905512),(58,64684947760248343739220121),(59,122060287901856),(62,77524428496925),(64,999917878022512785),(65,16711491696),(67,2535603290470436162648534027894844),(74,131403519107230),(76,12953329692),(77,246385703834292823814712185494871344873557),(79,14228562004),(80,106115020038188),(81,14027391117),(86,20106967040387177150889835258303815686),(90,309516445619293715474004942877),(93,972865490711109768),(95,106115422937269),(96,12080586817),(108,84122639949852),(109,120959769247897),(114,84122639835164),(116,1139516819939524652),(117,139102650900633),(118,106115556016156),(120,16711868585),(122,106115489931409),(126,124824727087445609443172371),(129,1581239),(130,14899724399),(133,12953551031),(140,448172077617791644801973264413),(142,963870386419859607),(143,963870386419851410),(147,65289890285401574774874257),(148,279805582444985181619504783385),(151,869298093987930140),(152,14228652116),(153,106115557187628),(155,106115422691372),(163,136354744303721),(165,122059280818321),(167,10403078172),(170,968384433756758169),(172,837756402512576541),(177,90552815731752320040159659864622289442349021267206150),(179,3166831053069703132748883200831401373210902534),(182,121508719665180),(184,8449514115398290841644),(185,8117288053044910587932),(187,9298010295745848385565),(188,106115624149152),(190,810731501515186228),(194,69288463701942478093005484225485578246),(197,571695147480755868290649956702293539815430),(204,703177749821822150881258446868),(210,105563317805109),(211,869299194304921644),(212,999920078052245532),(213,106115557138476),(214,309521584181328967794074017837),(215,12953329823),(216,106115154387104),(224,12953329817),(225,12953329809),(227,3914923525599806564439251615129644),(232,529896673720650313291829190789),(233,105564391079989),(235,309521886043731894736724926489),(239,106115490078764),(247,100067638714487),(254,316950433453541324115914629161),(255,190),(260,223),(264,3501383071578177821898116451357111458084290566),(267,279804977465557526442846486548),(269,1818814),(271,12953575607),(276,96218610196582),(279,12953575611),(281,100617059360870),(283,16040452198),(284,819750800901554279),(287,574464933872088021575065084006),(289,12080578612),(295,106115154386972),(299,1139516821147558041),(301,12953575599),(305,8449509606301105332326),(306,12953542684),(307,12953575583),(309,103),(310,761200156045508710),(315,7896026185206296133657),(317,15973728446),(318,1949886),(322,106115557138460),(327,106115489988761),(328,139101174472732),(334,106115557187612),(349,106114751733804),(353,128456559264945958812450896),(360,1116992775226982520),(362,968369588738924692),(366,100067639099513),(368,14899749047),(375,14430150854),(397,7379566908332663439413),(401,2535600817613446976234896474202141),(405,1810460),(408,7416352316139158839398),(409,1135007173736104057),(416,864791196093849653),(418,136897586765883),(419,12953575568),(420,9297996782739957137453),(423,106115020226588),(424,869299742785609865),(433,9187478457786534404240),(434,20771236175412418614250448017619656710),(439,1134990677303566391),(440,106115154444448),(442,122608499957929),(446,7121204412059317501996),(458,136347495350312),(462,136351657132184),(480,106114751643692),(485,7933005268139209949286),(508,125905424130092),(544,70124818742059450730348568),(546,3456909541808766084311906569676564648971132978),(547,2150123604822501335320604474130436),(548,12080128052),(551,16979787800),(553,7896017178007041646644),(554,1032480683002389265716452073501),(559,74961407666921881294012561),(560,14027399313),(561,16711753897),(573,10201563160),(579,14227767348),(588,1121506270660337766),(589,917544),(606,14564384981),(608,14564384969),(610,14564384921),(616,14564368537),(619,14564270233),(620,16711884953),(631,869299193029853342),(633,1810645),(644,1827031),(646,1826975),(655,14967054545),(658,14832836817),(660,122060556402833),(662,122060556402848),(663,122060556337312),(665,120960776274080),(677,37782658488106155097038873),(685,131407277252710),(690,7674714822310257369228),(711,1765436344710070278),(712,128108473950310),(715,128106594902118),(739,1135044007510081660),(747,2596457951153642076658263593918500),(812,14499438098204019703812),(824,3547421),(864,3383611),(876,12483231802),(889,6678482553739794333720),(891,8449433037409784758374),(908,3449189),(934,1116981777828708472),(942,316950432973696283623354155034),(950,12617996332616766644249),(1095,1116998272785121400),(1119,12953436321),(1123,905316444572688532),(1163,8449401512213265662054),(1171,2596457951153457424542452978843660),(1172,309521584181328966144806576173),(1185,3416445),(1194,1032479775680835256241600561188),(1200,963880281621602393),(1203,1071982616738316390),(1204,3449209),(1210,1044931881915932808),(1214,9150314727822211350612),(1216,309521886523486867637536489532),(1227,959366236768223379),(1240,7933005282983690838118),(1246,968380035039084688),(1284,106114751733918),(1298,3449173),(1299,3121493),(1305,128106528039079),(1374,117659959255191),(1410,963853891261898837),(1422,100065759666229),(1424,117659958976631),(1434,7221379655909810011544118534676500),(1472,20771378184468201260301011912183021588),(1473,810740302104961048),(1508,136351657132057),(1510,2596457951153642076651117640908836),(1513,2596457951153642117196160751337520),(1532,1135009372893569078),(1554,102764192359993925010366493),(1555,1042379669217645936607092088885),(1567,972864940955304072),(1595,810740300023922713),(1600,963870387895713817),(1611,954863188640956441),(1624,8560320671284265689221),(1627,309521885859327508242703425577),(1643,2596457951153199170125421045161996),(1652,114852675792884723244965917),(1659,1135043460841013357),(1722,14899970075),(1736,7121204404911619604625),(1755,1116998272919437432),(1765,102763306898245296610058260),(1767,911162559152462532824600518697),(1774,14020102025498623172653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2442044 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x22da010c1ab03bd 0x23942848b35004e 0x1d7c51287191212 0x33427681d70c76) (w 0x9e317834b11ae 0x4401086d919ee 0x235c00d801d0002 0x64007880b121e)) (q (w 0x2394381876c8043 0x1604282850912aa 0x1b6411789090436 0x78446b84ed004e) (w 0x26f2013c35f0b86 0x8cc28484c10102 0x18bc0388cb711ca 0x87c05f82f10db2))) (q (q (w 0x2e0445b802710c6 0x840f085c306be 0x13b400d801d019a 0x3c405890f11ae) (w 0x3e00c80010022 0x6ac08540198c0e 0x1600180048037 0x4002810310c5)) (q (w 0xb72002c019001e 0xb74002400f85ce 0xc2c3d4401985ce 0x1400080190142) (w 0x76284811e8033 0x72010c30b0009 0x129c03b813f0176 0x2bc053849b1302)))) (q (q (q (w 0xf743178267068e 0x1cc1af87f507ae 0x7040078029003e 0x400880210f52) (w 0x64002861b05ce 0x660e080da801f 0x14007830b1019 0x7610f82dc801f)) (q (w 0x18bc286810517a5 0xcdc41882a50782 0xb7400a813706e2 0x161432685b9062e) (w 0x218200ac0a10382 0x5400fc20905c2 0x400880a1003a 0x6c5c14015800a))) (q (q (w 0x1400080150f5e 0xc43d44015801e 0xc4432401b8fe6 0x400d801508f6) (w 0x2d44294015801e 0x129c26884d7090e 0x1b4223875c8037 0x17f429b853900d6)) (q (w 0x193415685d719ae 0x214400e802910c2 0xd244268bf90ef6 0x41c7822f043e) (w 0x78400285c3001e 0x20ba00ec011002a 0x114c4c040218052 0x175c41b85ef02aa))))) (q (q (q (q (w 0xa14418862f179a 0x9941eb8487066e 0xc5c32680210056 0x40e0800f000a) (w 0x74008801503c2 0xf5c14288448043 0x7040028021062e 0x27a010c01d0002)) (q (w 0x6c037853309e6 0x40c0e0882f10b2 0x115c2e5827b0a12 0x115439a8dcf0bca) (w 0x170c18b864d055a 0x74010801f0b0a 0x5400780050022 0x40c3f9401b8002))) (q (q (w 0x6e00780010036 0x9ec02785091609 0x172c03580690836 0x2f4c4938761047a) (w 0x18bc6ee81fd0d4e 0x1ec410a8455009a 0x2fc1788285066e 0x193415687ad0216)) (q (w 0x7842c285c3062e 0x1ebc3e28055043e 0x4008801b0f52 0x5c00a800f000a) (w 0x12007c001001e 0x42a00ac00f0642 0xc343f98c7700e6 0x3c0028001002a)))) (q (q (q (w 0x1eec25487b6800b 0x49c3e3860708c6 0x22da007c1c3094e 0x235c451879b06ca) (w 0x1d409384d109b2 0x49c00787bc802b 0x214a007c1c3094e 0xa1412182ff0a96)) (q (w 0x27c64b401780e2 0x5e3038463002e 0x165c11c800b00f9 0xf62005c0b104a2) (w 0x49a00dc099053a 0xca200ec1c309b2 0x139c61386c31aea 0xb2c30480870486))) (q (q (w 0x1edc3d7846907d6 0x181c00787bd0f76 0x18bc23180830b72 0x7e078801d068a) (w 0x325c00b81d701d9 0x20c2dc86071902 0xd1400f860901e2 0xd1c36c80f50c5e)) (q (w 0xb8410d838f045e 0x5dc519837c802f 0x235c4ba80ef05de 0x289438c8b3512fa) (w 0x139c0b6863b0ebe 0x14a4061804119ee 0x18bc12d84c505aa 0xcdc02e822f0db2)))))) (q (q (q (q (q (w 0x22dc1338a09051e 0x82400b83470296 0x7e0088001000a 0x2f3406b80c9005d) (w 0x13a40208147042e 0x170c121808703ce 0x28243cd80ed069e 0x8bc36c862f04ce)) (q (w 0xfac23483370002 0x6aa010c011116e 0x13b412180870b86 0x11a41f58021002a) (w 0x3c09384d111ae 0xcdc45b801f11ca 0x243e3828f0296 0x8ec0088209002e))) (q (q (w 0x70c00282671412 0x8bc36c862f068e 0xd3c5e4400f8002 0x7a40958024802b) (w 0x5741f88659090a 0x9740b382110b1e 0xca40cc825f04c2 0x1b0407e8671064e)) (q (w 0x28943ac87650ec6 0x334276818b0c76 0xe42e182cb0c5e 0xcdc00a8bc90356) (w 0xe543cd88a301ea 0x1b6411d80170012 0xd1c504800f012e 0x8241c7822f04ce)))) (q (q (q (w 0x7fc00280110002 0xf540d78094801f 0x24a4426401587ae 0x2c7418d8857002f) (w 0x24a4243401f8602 0x134400f8831106e 0x188c1ce8075024e 0x28241a78b210386)) (q (w 0x215a00fc0f501da 0x960e380218602 0x20dc24384af0645 0x1934012883d1062) (w 0x2c843118041028e 0x188c03a839c804b 0xa62538126804f 0x26a015c4d1024d))) (q (q (w 0x46427687bd0052 0xa62be864d1642 0x1eda015c1c30055 0x1102017c961035a) (w 0x104c23080610016 0x1ec44cb802f0de6 0xa404f802b023a 0x170c59081c31412)) (q (w 0xa61868bf88017 0xa44c0830d04ed 0x5dc19b8b210016 0x5b40d4400b81ea) (w 0xd3c1ce84c505aa 0x2824311801f01ea 0x87c117800f0082 0xd1c002826704b6))))) (q (q (q (q (w 0xe7200fc2090002 0x6ac01380250056 0x960e1862301ea 0x115c31e82c30ec1) (w 0x9e294807709ce 0x6ac01384c50739 0x16e401280f5066e 0x44020864d0afa)) (q (w 0x8bc0078623000a 0xd1c0e18267043e 0x9600f82090002 0x14b42978d9108bd) (w 0x56427080bd0c2a 0x70c311800b157a 0x2e00880f502ee 0x27c01f80b50f6d))) (q (q (w 0x129c26284c1097a 0x3d40bb800b004e 0x3c002864d0afa 0x96c133821f045e) (w 0x82400083470386 0x941af80110b86 0x7fc0028041003e 0xd1c00e85c68017)) (q (w 0x3e48780f1043e 0xaec1ed81c10b8d 0x90c17f87c8803b 0x22c286828506c6) (w 0x118c04c84ef07ae 0x1824121401f921e 0x219400e801f00ae 0x22e430388d90106)))) (q (q (q (w 0x243c07888e708c6 0x4a43e4400f801e 0x3c12780070932 0x236407888b911ce) (w 0x243c041860708c6 0x762be8040801f 0x99c504834f0665 0xccc007401f801e)) (q (w 0x4400080050016 0x9e0e8807c804b 0x156c12c40298aca 0xb40b181d904a2) (w 0x22943cf85bd015a 0x2364104804111ce 0x17403a802b1172 0x70c30d830d08f6))) (q (q (w 0x74432822f10fa 0xcdc00782671412 0xd1c07a81ab003e 0x139c0c288d8803b) (w 0x14b430a88b90d7e 0x174262814b088a 0x186c452879f0022 0xdbc0d581c310ca)) (q (w 0x7c012801d0a12 0xd1c43e80f50596 0x2c0078865045e 0x760088001000a) (w 0x3a00fc1c102f1 0x7400f87c9061a 0x4002800b10ca 0x400280230022))))))) (q (q (q (q (q (w 0x86c1ba801a800b 0x3e30180048017 0x87c00782dd05a1 0x5413e400f8002) (w 0x14307800e8023 0xd1c008400f83fe 0x1494014401181ea 0x5600381c1024e)) (q (w 0x17428f80270161 0x6e00381c1024e 0x56455e80bd1b21 0x3a400a801b09ca) (w 0x1c12b82910382 0xf3c1a38267089e 0x4002800f0022 0x14000844f01d6))) (q (q (w 0x1422781c102f2 0x2f22003c001001e 0x1c00883790c06 0x4002800f0362) (w 0x141e881fe800b 0x6000800f0022 0x1607280d90e99 0x50461f8a09047d)) (q (w 0x4ba003c0630b2e 0x1a007c0ed0576 0x26c426483cb006a 0x1e3f8883d106e) (w 0x20c4005c22f0015 0x184400040118fe2 0x9641a883da802b 0x42c883f90576)))) (q (q (q (w 0x7618388328037 0x200fc0c11065 0x184c00040238c16 0x9e0fa8000804b) (w 0x2014c9170001 0x1644000402b92ce 0xbe6588000805b 0x2018c6f70001)) (q (w 0x5c400040338c0a 0xde1318000806b 0x5ca000c05b0001 0x4cc0d34039829e) (w 0x8a4015403b845e 0xbc13680288057 0x8dc0154029805a 0x4c01383308057))) (q (q (w 0x135c03180bb00b2 0x20ca009c39d0132 0x4c013c3410892 0x4449488368027) (w 0xc6a008c83b1092 0xccc0108301002e 0x1041ce800f0022 0x8ec00a81ef0016)) (q (w 0x5f4419400b8026 0x2e0058026801f 0xb72008c32b0031 0x3094003400b8016) (w 0x5441d8413118e 0x1e41981c10476 0xd40038a2719d1 0xf0c020864d073a))))) (q (q (q (q (w 0x7400a883b09da 0x1e424882f0016 0x33a400e88bf0075 0xc8c3a488311286) (w 0x1043268589001a 0xac0038837096a 0x2124276882f03de 0xb7400580151076)) (q (w 0x21640008852800f 0x28944b48dcb001a 0x13b43268ce90ebe 0x215c00d804101aa) (w 0xe741a083010382 0x2c199801503de 0x8c01282dd000e 0x1e008839c8003))) (q (q (w 0x25d401480050071 0x2a40578001005a 0xcac297821b068e 0x28c00181c10412) (w 0x218c104832b0a5e 0x1c1ce81c10486 0x5dc14740058002 0x8bc0e0801b1412)) (q (w 0x82410d800304ce 0x90c002839d10c6 0x46db80250002 0x40c000c023004a) (w 0x4c40d2800e8007 0xc2002c0150006 0x74a003c03700c6 0x1c001801f0182)))) (w 0x160128001000a 0x2411d8003111d 0xcc01280050002 0x4d6))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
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
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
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
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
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
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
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
  intro h28 h48 h58 h63 h109 h120 h122 h123 h125 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u109 (R u101 Z1891 101) 109)
  have u103 := (R u109 (R u101 Z1895 101) 109)
  have u97 := (R u109 (R u101 Z1898 101) 109)
  have u117 := (R u109 (R u101 Z1901 101) 109)
  have u45 := (R u109 Z2276 109)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2442044 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3991,(R u1 Z5 1),(R u1 Z5 1)⟩,Z904,(R (R Z1763 u97 97) u102 102),(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u7 Z306 7),Z4065,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1123,(R Z2141 u58 58),Z3382⟩,⟨⟨Z503,(R Z4158 u120 120),Z503,Z503⟩,(R u28 Z1398 28),Z2371,Z3716⟩,⟨(R u7 Z723 7),Z1543,Z2660,Z3909⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4010 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,Z944,Z1843,(R u57 Z3015 57)⟩,⟨⟨(R u71 Z363 71),(R Z4095 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u71 Z1174 71),(R (R Z2220 u105 105) u123 123),Z3501⟩,⟨Z546,(R u28 Z1414 28),Z2468,Z3784⟩,⟨Z775,Z1583,(R Z2694 u120 120),Z3936⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4028,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z999,(R u37 Z1873 37),Z3257⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4118 u48 48),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1225,Z2254,Z3589⟩,⟨(R Z598 u92 92),Z1505,Z2548,Z3837⟩,⟨Z803,Z1605,Z2770,Z3954⟩⟩,⟨⟨⟨Z186,(R Z4046 u120 120),Z186,Z186⟩,Z1032,Z2055,Z3325⟩,⟨⟨Z473,Z4142,Z473,Z473⟩,Z1331,(R u109 (R u101 Z2311 101) 109),Z3658⟩,⟨Z659,Z1527,(R (R Z2641 u113 113) u123 123),Z3877⟩,⟨Z877,(R u37 (R u1 Z1672 1) 37),Z2867,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3995 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,Z908,Z1788,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z319 71),Z4071,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1127,Z2161,Z3388⟩,⟨⟨Z514,(R Z4162 u120 120),Z514,Z514⟩,(R u28 Z1402 28),(R u109 Z2409 109),Z3724⟩,⟨(R u71 Z740 71),Z1550,Z2664,Z3922⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4014,(R u65 Z64 65),(R u65 Z64 65)⟩,Z950,Z1854,(R u122 Z3092 122)⟩,⟨⟨(R u71 Z367 71),Z4103,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1193,Z2225,Z3515⟩,⟨(R u28 Z560 28),Z1470,(R Z2482 u128 128),Z3818⟩,⟨Z788,Z1588,(R u37 Z2703 37),Z3940⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4032,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1006,(R u37 Z1910 37),(R (R Z3262 u123 123) u128 128)⟩,⟨⟨Z450,Z4128,Z450,Z450⟩,(R u57 Z1242 57),Z2258,Z3615⟩,⟨Z628,Z1509,(R Z2565 u58 58),Z3859⟩,⟨(R u1 Z817 1),(R u28 Z1619 28),(R (R (R Z2800 u102 102) u117 117) u120 120),Z3958⟩⟩,⟨⟨⟨Z261,Z4050,Z261,Z261⟩,(R (R Z1072 u69 69) u117 117),(R u57 Z2067 57),Z3333⟩,⟨⟨Z479,(R Z4146 u63 63),Z479,Z479⟩,(R u28 Z1347 28),Z2346,Z3666⟩,⟨Z684,Z1531,Z2647,Z3895⟩,⟨Z883,Z1724,Z2884,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3999,(R u65 Z31 65),(R u65 Z31 65)⟩,Z915,(R (R Z1817 u97 97) u103 103),(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨(R u71 Z328 71),(R Z4075 u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u71 Z1158 71),Z2191,Z3424⟩,⟨⟨Z525,(R Z4166 u63 63),Z525,Z525⟩,(R u28 Z1406 28),Z2415,Z3757⟩,⟨(R u71 Z748 71),Z1554,Z2677,(R Z3926 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4018,(R u65 Z68 65),(R u65 Z68 65)⟩,Z958,Z1860,Z3158⟩,⟨⟨Z386,Z4108,Z386,Z386⟩,Z1197,Z2232,Z3563⟩,⟨Z576,(R (R Z1496 u89 89) u125 125),(R Z2486 u128 128),Z3825⟩,⟨Z795,Z1592,Z2754,Z3944⟩⟩,⟨⟨⟨Z178,Z4036,Z178,Z178⟩,(R Z1017 u92 92),(R u37 (R u7 Z1971 7) 37),Z3279⟩,⟨⟨Z456,Z4134,Z456,Z456⟩,(R u57 Z1254 57),Z2262,Z3632⟩,⟨(R u109 Z635 109),Z1513,Z2615,Z3863⟩,⟨(R u65 Z840 65),Z1635,Z2813,Z3962⟩⟩,⟨⟨⟨Z284,Z4057,Z284,Z284⟩,Z1097,Z2119,Z3339⟩,⟨⟨Z483,(R Z4150 u48 48),Z483,Z483⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2353 u45 45) u48 48),Z3691⟩,⟨Z699,Z1535,Z2651,Z3900⟩,⟨Z891,Z1729,(R u57 Z2921 57),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4005,(R u1 Z38 1),(R u1 Z38 1)⟩,Z926,Z1829,(R u57 Z3002 57)⟩,⟨⟨(R u7 Z340 7),Z4085,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1167 71),Z2203,Z3477⟩,⟨Z538,(R u28 Z1410 28),Z2462,Z3778⟩,⟨Z759,Z1565,Z2687,(R Z3932 u120 120)⟩⟩,⟨⟨⟨Z87,Z4023,Z87,Z87⟩,Z969,Z1867,(R Z3181 u58 58)⟩,⟨⟨Z410,Z4112,Z410,Z410⟩,Z1213,Z2239,Z3569⟩,⟨(R Z593 u92 92),Z1501,(R u57 Z2497 57),Z3829⟩,⟨Z799,Z1598,Z2764,Z3949⟩⟩,⟨⟨⟨Z182,Z4042,Z182,Z182⟩,(R Z1022 u92 92),Z2023,Z3319⟩,⟨⟨Z467,Z4138,Z467,Z467⟩,Z1296,Z2268,Z3651⟩,⟨(R Z646 u69 69),Z1517,Z2626,Z3873⟩,⟨Z864,(R Z1656 u128 128),(R (R (R Z2855 u103 103) u117 117) u120 120),Z3966⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z4061 u120 120),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,Z1102,Z2130,Z3372⟩,⟨⟨Z491,(R Z4154 u120 120),Z491,Z491⟩,(R (R Z1393 u89 89) u123 123),(R u109 Z2362 109),Z3710⟩,⟨Z703,Z1539,Z2655,Z3904⟩,⟨Z899,Z1753,(R u57 Z2925 57),Z3985⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3992 u48 48),(R u1 Z6 1),(R u1 Z6 1)⟩,Z905,Z1765,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u7 Z315 7),Z4067,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1124,(R Z2142 u58 58),Z3384⟩,⟨⟨Z506,Z4159,Z506,Z506⟩,(R u28 Z1399 28),(R Z2381 u102 102),Z3718⟩,⟨(R u71 Z733 71),Z1545,Z2661,Z3910⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4011,(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,Z1844,Z3052⟩,⟨⟨(R u71 Z364 71),Z4097,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u71 Z1175 71),(R Z2221 u123 123),Z3505⟩,⟨Z548,Z1447,Z2470,Z3786⟩,⟨(R Z783 u48 48),Z1584,(R Z2695 u120 120),(R Z3937 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4029,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1000,(R u37 Z1880 37),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨Z440,Z4120,Z440,Z440⟩,(R Z1231 u120 120),Z2255,Z3593⟩,⟨Z599,Z1506,Z2557,Z3839⟩,⟨Z804,Z1606,Z2771,Z3955⟩⟩,⟨⟨⟨Z187,Z4047,Z187,Z187⟩,Z1050,(R (R (R Z2058 u102 102) u103 103) u120 120),Z3327⟩,⟨⟨Z476,(R Z4143 u120 120),Z476,Z476⟩,(R u122 Z1333 122),(R u109 (R u101 Z2317 101) 109),Z3661⟩,⟨Z670,Z1528,(R (R Z2642 u113 113) u123 123),Z3878⟩,⟨Z879,(R u37 (R u1 Z1677 1) 37),Z2880,(R Z3973 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3996,(R u65 Z22 65),(R u65 Z22 65)⟩,Z910,Z1799,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z320 71),(R Z4072 u48 48),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1128,(R u122 Z2162 122),Z3390⟩,⟨⟨Z520,(R Z4163 u120 120),Z520,Z520⟩,(R u28 Z1403 28),(R u109 Z2411 109),Z3746⟩,⟨(R u71 Z742 71),Z1551,Z2665,Z3923⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4015,(R u65 Z65 65),(R u65 Z65 65)⟩,Z952,Z1856,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨(R u71 Z368 71),Z4105,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1194,Z2226,Z3530⟩,⟨Z564,Z1471,Z2483,Z3821⟩,⟨Z790,Z1589,(R u37 Z2710 37),Z3941⟩⟩,⟨⟨⟨Z141,(R Z4033 u63 63),Z141,Z141⟩,Z1008,(R u37 Z1912 37),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z452,(R Z4130 u63 63),Z452,Z452⟩,(R u57 Z1248 57),Z2259,Z3616⟩,⟨(R u109 Z629 109),Z1510,(R Z2566 u58 58),Z3860⟩,⟨(R u1 Z823 1),(R u28 Z1624 28),Z2806,(R Z3959 u63 63)⟩⟩,⟨⟨⟨Z264,Z4053,Z264,Z264⟩,(R (R Z1073 u69 69) u117 117),(R u57 Z2074 57),Z3335⟩,⟨⟨Z480,(R Z4147 u48 48),Z480,Z480⟩,Z1367,Z2347,Z3670⟩,⟨Z696,Z1532,Z2648,Z3896⟩,⟨Z884,Z1726,Z2885,Z3978⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z4000,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,Z916,Z1818,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨(R u71 Z330 71),Z4076,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u71 Z1161 71),Z2193,Z3427⟩,⟨⟨Z526,(R Z4167 u63 63),Z526,Z526⟩,(R u28 Z1407 28),Z2418,Z3763⟩,⟨(R u71 Z749 71),Z1555,Z2681,Z3927⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4019,(R u65 Z69 65),(R u65 Z69 65)⟩,Z961,Z1863,Z3161⟩,⟨⟨Z387,Z4109,Z387,Z387⟩,Z1200,Z2233,Z3564⟩,⟨Z577,(R (R Z1498 u89 89) u125 125),(R Z2487 u128 128),Z3826⟩,⟨Z796,Z1594,Z2758,Z3945⟩⟩,⟨⟨⟨Z179,Z4038,Z179,Z179⟩,(R Z1018 u92 92),(R u37 (R u7 Z1973 7) 37),Z3282⟩,⟨⟨Z458,Z4135,Z458,Z458⟩,Z1288,Z2264,Z3635⟩,⟨Z637,Z1514,Z2616,Z3864⟩,⟨(R u65 Z843 65),(R Z1653 u92 92),(R Z2830 u63 63),Z3963⟩⟩,⟨⟨⟨Z285,(R Z4058 u48 48),Z285,Z285⟩,Z1098,Z2121,Z3351⟩,⟨⟨Z484,(R Z4151 u48 48),Z484,Z484⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),(R u109 Z2356 109),Z3696⟩,⟨Z700,Z1536,Z2652,Z3901⟩,⟨Z892,Z1732,(R u57 Z2922 57),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4006,(R u1 Z40 1),(R u1 Z40 1)⟩,Z930,Z1836,(R u57 Z3003 57)⟩,⟨⟨(R u7 Z341 7),Z4087,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1169 71),Z2205,Z3491⟩,⟨Z541,(R u28 Z1411 28),Z2463,Z3780⟩,⟨Z761,Z1580,Z2688,Z3933⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4025,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z970,Z1868,(R Z3183 u58 58)⟩,⟨⟨(R u65 Z415 65),(R Z4113 u63 63),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1219,Z2243,Z3570⟩,⟨(R Z595 u92 92),Z1502,(R u57 Z2499 57),Z3830⟩,⟨Z800,Z1600,Z2765,Z3951⟩⟩,⟨⟨⟨Z183,(R Z4043 u48 48),Z183,Z183⟩,Z1023,Z2030,Z3321⟩,⟨⟨Z469,(R Z4139 u63 63),Z469,Z469⟩,(R u28 Z1299 28),Z2269,Z3652⟩,⟨Z652,Z1518,Z2627,Z3874⟩,⟨Z871,(R (R Z1657 u92 92) u128 128),(R (R (R Z2856 u103 103) u117 117) u120 120),Z3968⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z4062,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,Z1104,Z2135,Z3373⟩,⟨⟨Z493,Z4155,Z493,Z493⟩,(R u28 Z1395 28),(R u109 Z2365 109),Z3712⟩,⟨Z704,Z1540,Z2656,Z3905⟩,⟨Z901,Z1754,(R u57 Z2926 57),Z3987⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3993,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z906,Z1773,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u7 Z316 7),Z4068,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1125,(R Z2143 u58 58),Z3385⟩,⟨⟨Z509,Z4160,Z509,Z509⟩,(R u28 Z1400 28),Z2382,Z3721⟩,⟨(R u71 Z736 71),Z1546,Z2662,Z3916⟩⟩,⟨⟨⟨Z61,Z4012,Z61,Z61⟩,Z947,Z1850,(R u28 Z3061 28)⟩,⟨⟨(R u71 Z365 71),Z4099,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1182,(R (R Z2222 u105 105) u123 123),Z3506⟩,⟨(R u28 Z549 28),Z1468,Z2472,Z3789⟩,⟨Z785,Z1585,(R Z2696 u120 120),(R Z3938 u63 63)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4030 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1002,(R (R u37 (R Z1888 u5 5) 37) u45 45),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨Z444,(R Z4124 u120 120),Z444,Z444⟩,(R Z1232 u120 120),Z2256,Z3594⟩,⟨Z602,Z1507,(R Z2562 u58 58),Z3854⟩,⟨Z811,(R u28 Z1607 28),Z2772,(R Z3956 u120 120)⟩⟩,⟨⟨⟨Z190,Z4048,Z190,Z190⟩,Z1051,(R (R (R Z2060 u102 102) u103 103) u120 120),Z3328⟩,⟨⟨Z477,Z4144,Z477,Z477⟩,(R (R Z1335 u89 89) u92 92),(R (R u109 (R Z2325 u105 105) 109) u125 125),Z3663⟩,⟨Z675,Z1529,(R (R Z2644 u113 113) u123 123),Z3879⟩,⟨Z880,(R u37 (R u1 Z1678 1) 37),Z2881,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3997,(R u65 Z25 65),(R u65 Z25 65)⟩,Z912,(R (R Z1813 u97 97) u103 103),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R u71 Z321 71),Z4073,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1145 7),(R Z2165 u105 105),Z3401⟩,⟨⟨Z522,(R (R Z4164 u63 63) u120 120),Z522,Z522⟩,(R u28 Z1404 28),(R u109 Z2412 109),Z3752⟩,⟨(R u71 Z745 71),Z1552,Z2666,Z3924⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4016 u63 63),(R u65 Z66 65),(R u65 Z66 65)⟩,Z954,Z1857,(R u57 Z3110 57)⟩,⟨⟨(R u71 Z369 71),Z4106,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1195,Z2227,Z3531⟩,⟨Z573,Z1472,(R Z2484 u128 128),Z3823⟩,⟨Z791,Z1590,(R u37 Z2712 37),Z3942⟩⟩,⟨⟨⟨Z157,Z4034,Z157,Z157⟩,Z1012,(R u37 Z1914 37),Z3275⟩,⟨⟨Z453,Z4132,Z453,Z453⟩,(R u57 Z1251 57),Z2260,Z3619⟩,⟨Z631,Z1511,(R Z2567 u58 58),Z3861⟩,⟨(R u1 Z830 1),Z1630,Z2807,Z3960⟩⟩,⟨⟨⟨Z267,Z4054,Z267,Z267⟩,(R (R Z1075 u69 69) u117 117),(R u57 Z2080 57),Z3336⟩,⟨⟨Z481,(R Z4148 u48 48),Z481,Z481⟩,Z1384,Z2348,Z3689⟩,⟨Z697,Z1533,Z2649,Z3898⟩,⟨Z885,Z1727,(R u57 Z2919 57),(R Z3979 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4001,Z35,Z35⟩,Z917,Z1819,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),Z4077,(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,(R u71 Z1163 71),Z2194,Z3458⟩,⟨Z529,(R u28 Z1408 28),(R u109 Z2420 109),Z3775⟩,⟨(R u71 Z751 71),Z1556,Z2682,Z3928⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4020,(R u65 Z70 65),(R u65 Z70 65)⟩,Z966,Z1865,(R Z3179 u58 58)⟩,⟨⟨(R u1 Z389 1),(R Z4110 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1209,Z2237,Z3566⟩,⟨Z579,(R (R Z1499 u89 89) u125 125),(R u57 Z2490 57),Z3827⟩,⟨Z797,Z1595,Z2760,Z3946⟩⟩,⟨⟨⟨Z180,Z4039,Z180,Z180⟩,(R Z1020 u92 92),(R u37 (R u7 Z1974 7) 37),Z3317⟩,⟨⟨Z459,(R Z4136 u120 120),Z459,Z459⟩,(R u28 Z1290 28),Z2266,Z3644⟩,⟨(R u109 Z641 109),Z1515,Z2618,Z3866⟩,⟨(R u65 Z849 65),(R (R Z1654 u92 92) u128 128),(R Z2832 u63 63),Z3964⟩⟩,⟨⟨⟨Z287,Z4059,Z287,Z287⟩,Z1100,Z2124,Z3357⟩,⟨⟨Z485,(R (R Z4152 u48 48) u63 63),Z485,Z485⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u109 Z2358 109),Z3707⟩,⟨Z701,Z1537,Z2653,Z3902⟩,⟨Z894,Z1734,(R u57 Z2923 57),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4008,(R u1 Z41 1),(R u1 Z41 1)⟩,Z935,Z1839,(R u57 Z3013 57)⟩,⟨⟨(R u71 Z361 71),(R Z4089 u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1171 71),(R (R Z2217 u105 105) u123 123),Z3495⟩,⟨Z544,(R u28 Z1412 28),Z2465,Z3782⟩,⟨Z764,Z1581,Z2689,Z3934⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4026,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z993,Z1869,(R Z3184 u58 58)⟩,⟨⟨(R u65 Z418 65),Z4114,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1220,Z2250,Z3572⟩,⟨(R Z596 u92 92),Z1503,(R u57 Z2503 57),Z3833⟩,⟨Z801,Z1603,Z2766,Z3952⟩⟩,⟨⟨⟨Z184,Z4044,Z184,Z184⟩,Z1025,(R Z2033 u48 48),Z3322⟩,⟨⟨Z470,(R Z4140 u48 48),Z470,Z470⟩,(R u28 Z1302 28),Z2273,Z3653⟩,⟨Z654,Z1519,Z2630,Z3875⟩,⟨Z873,(R (R Z1658 u92 92) u128 128),Z2862,Z3969⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z4063,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1108,(R Z2138 u58 58),Z3375⟩,⟨⟨Z496,Z4156,Z496,Z496⟩,(R u28 Z1396 28),Z2367,Z3713⟩,⟨Z705,Z1541,Z2658,Z3906⟩,⟨Z902,(R (R Z1759 u97 97) u102 102),(R u57 Z2927 57),Z3988⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3994,(R u65 Z19 65),(R u65 Z19 65)⟩,Z907,Z1787,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4070,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1126,Z2154,Z3386⟩,⟨⟨Z512,(R Z4161 u63 63),Z512,Z512⟩,(R u28 Z1401 28),(R (R (R Z2406 u45 45) u48 48) u63 63),Z3722⟩,⟨(R u71 Z739 71),Z1548,Z2663,Z3921⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4013 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,Z948,Z1853,(R Z3073 u58 58)⟩,⟨⟨(R u71 Z366 71),(R Z4101 u63 63),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1191,Z2223,Z3509⟩,⟨(R u28 Z558 28),Z1469,Z2476,Z3791⟩,⟨Z787,Z1586,(R Z2699 u120 120),Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4031,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1003,(R u37 Z1906 37),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨Z447,Z4126,Z447,Z447⟩,(R u57 Z1239 57),Z2257,Z3613⟩,⟨Z605,Z1508,(R Z2563 u58 58),Z3858⟩,⟨(R u1 Z814 1),(R u28 Z1612 28),Z2773,Z3957⟩⟩,⟨⟨⟨Z247,(R Z4049 u63 63),Z247,Z247⟩,Z1054,(R (R (R Z2061 u102 102) u103 103) u120 120),Z3331⟩,⟨⟨Z478,Z4145,Z478,Z478⟩,Z1341,Z2329,Z3665⟩,⟨Z678,Z1530,(R (R Z2646 u113 113) u123 123),Z3881⟩,⟨Z882,Z1712,Z2882,(R Z3976 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3998 u63 63),(R u65 Z26 65),(R u65 Z26 65)⟩,Z913,(R (R Z1814 u97 97) u103 103),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨(R u71 Z327 71),Z4074,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1148 7),Z2170,Z3410⟩,⟨⟨Z523,Z4165,Z523,Z523⟩,(R u28 Z1405 28),Z2414,Z3756⟩,⟨(R u71 Z746 71),Z1553,Z2676,(R Z3925 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4017,(R u65 Z67 65),(R u65 Z67 65)⟩,Z956,Z1858,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z370 71),(R Z4107 u48 48),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1196,Z2231,Z3534⟩,⟨Z574,(R (R Z1495 u89 89) u125 125),(R Z2485 u128 128),Z3824⟩,⟨Z794,Z1591,Z2753,Z3943⟩⟩,⟨⟨⟨Z162,Z4035,Z162,Z162⟩,Z1015,(R u37 (R u7 Z1962 7) 37),Z3277⟩,⟨⟨Z455,(R Z4133 u48 48),Z455,Z455⟩,(R u57 Z1253 57),Z2261,Z3620⟩,⟨(R u109 Z632 109),Z1512,Z2594,Z3862⟩,⟨Z833,Z1634,Z2810,Z3961⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4056,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1076,Z2117,Z3337⟩,⟨⟨Z482,(R (R Z4149 u48 48) u120 120),Z482,Z482⟩,(R (R Z1388 u89 89) u92 92),Z2349,Z3690⟩,⟨Z698,Z1534,Z2650,Z3899⟩,⟨Z887,Z1728,(R u57 Z2920 57),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4002,(R u1 Z36 1),(R u1 Z36 1)⟩,Z919,Z1820,(R u57 Z3001 57)⟩,⟨⟨Z334,(R Z4078 u63 63),Z334,Z334⟩,(R u71 Z1165 71),Z2196,Z3472⟩,⟨Z535,(R u28 Z1409 28),(R u109 Z2424 109),Z3776⟩,⟨Z758,Z1564,Z2683,(R Z3931 u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4022,(R u65 Z71 65),(R u65 Z71 65)⟩,Z968,Z1866,(R Z3180 u58 58)⟩,⟨⟨(R u1 Z392 1),Z4111,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1210,Z2238,Z3568⟩,⟨Z581,Z1500,(R u57 Z2493 57),Z3828⟩,⟨Z798,Z1597,Z2762,Z3948⟩⟩,⟨⟨⟨Z181,Z4041,Z181,Z181⟩,(R Z1021 u92 92),Z2011,Z3318⟩,⟨⟨Z460,Z4137,Z460,Z460⟩,(R u28 Z1291 28),Z2267,Z3645⟩,⟨(R u109 Z644 109),Z1516,Z2619,Z3868⟩,⟨(R (R Z859 u89 89) u113 113),(R (R Z1655 u92 92) u128 128),Z2850,Z3965⟩⟩,⟨⟨⟨Z290,Z4060,Z290,Z290⟩,Z1101,Z2126,Z3359⟩,⟨⟨Z488,Z4153,Z488,Z488⟩,(R (R Z1392 u92 92) u123 123),(R u109 Z2359 109),Z3708⟩,⟨Z702,Z1538,Z2654,Z3903⟩,⟨Z895,Z1735,(R u57 Z2924 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4009,(R u1 Z42 1),(R u1 Z42 1)⟩,Z938,Z1842,(R u57 Z3014 57)⟩,⟨⟨(R u71 Z362 71),Z4091,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R (R Z2219 u105 105) u123 123),Z3500⟩,⟨Z545,(R u28 Z1413 28),Z2466,Z3783⟩,⟨Z772,Z1582,Z2693,Z3935⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4027 u48 48),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z997,Z1870,(R (R Z3208 u125 125) u128 128)⟩,⟨⟨(R u65 Z424 65),Z4116,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1222,Z2253,Z3574⟩,⟨(R Z597 u92 92),Z1504,Z2541,Z3835⟩,⟨Z802,Z1604,Z2768,(R Z3953 u48 48)⟩⟩,⟨⟨⟨Z185,Z4045,Z185,Z185⟩,Z1028,(R Z2035 u48 48),Z3324⟩,⟨⟨Z472,Z4141,Z472,Z472⟩,(R Z1313 u58 58),(R u109 (R u101 Z2304 101) 109),Z3656⟩,⟨Z657,Z1520,Z2639,Z3876⟩,⟨Z875,(R u37 (R u1 Z1666 1) 37),Z2865,Z3971⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4064 u63 63),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1112,(R Z2140 u58 58),Z3380⟩,⟨⟨Z497,(R Z4157 u63 63),Z497,Z497⟩,(R u28 Z1397 28),Z2368,Z3715⟩,⟨(R u7 Z719 7),Z1542,Z2659,Z3908⟩,⟨Z903,(R (R Z1761 u97 97) u102 102),(R u57 Z2928 57),Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
