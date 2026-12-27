import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2482633 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 109963645616186) (lf 155653) (lf 155653)) (lf 4228259887) (lf 120960776315090) (lf 811059)) (node (node (lf 1187975) (lf 126458065109076) (lf 1187975) (lf 1187975)) (lf 4501284809600976371738) (lf 139103322218715) (lf 572024230268092478)) (node (lf 17593863929864) (lf 46734143692805) (lf 15504007331) (lf 3260743)) (node (lf 123705863938193) (lf 1679437) (lf 7449960547) (lf 85772107743256))) (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 401455) (lf 9076798001593970114710) (lf 8523800631)) (node (lf 5436219409) (lf 35738356211759) (lf 53332690034775) (lf 141304157438144)) (node (lf 18143888236565) (lf 125908377182341) (lf 127558718603460) (lf 3211615)) (node (lf 6778298403) (lf 15906611405) (lf 68726792478821) (lf 92369446043676))) (node (node (node (lf 1630343) (lf 15302418532) (lf 1630343) (lf 1630343)) (lf 3691405331) (lf 8255152219) (lf 8523833451)) (node (lf 15944596496389) (lf 106115691405495) (lf 140202699612375) (lf 3178765)) (node (lf 6375596059) (lf 44535120437257) (lf 9076843046387410583718) (lf 10201653272)) (node (lf 88859811120685952352403462) (lf 53331750363153) (lf 1957999) (lf 100066832859176))) (node (node (node (lf 7379454317793297612932) (lf 14228774996) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 1581239) (lf 51133398294557) (lf 8389607532)) (node (lf 118207768879251) (lf 4362469408) (lf 9445746397716005191840) (lf 3227943)) (node (lf 53328528793625) (lf 745549) (lf 7047258185) (lf 1105999)) (node (lf 7181131819) (lf 14698602707) (lf 7449747505) (lf 105565330604086)))) (node (node (node (node (lf 1106053) (lf 117660227125306) (lf 1106053) (lf 1106053)) (lf 4228243495) (lf 1761367) (lf 2023651)) (node (node (lf 1433735) (lf 125358687682646) (lf 1433735) (lf 1433735)) (lf 16980123835) (lf 123709890928845) (lf 9445881521099734106302)) (node (lf 32437673631771) (lf 97926090784102505085681668) (lf 59930162520133) (lf 3244363)) (node (lf 2617548835) (lf 6241755205) (lf 4501501009324950700074) (lf 105563317338136))) (node (node (node (lf 4630814725) (lf 138551351017536) (lf 4630814725) (lf 4630814725)) (lf 4362477609) (lf 123709622509769) (lf 17114783975)) (node (lf 7674638256168252833928) (lf 69823350956063) (lf 53332690001951) (lf 3219847)) (node (lf 51129505521677) (lf 56630687899719) (lf 61029808365639) (lf 3342687)) (node (lf 6778298373) (lf 647239) (lf 893029) (lf 10469531676))) (node (node (node (lf 40133852209157) (lf 16913031292) (lf 40133852209157) (lf 40133852209157)) (lf 34638307680295) (lf 14967087323) (lf 8255135803)) (node (lf 1237015) (lf 105015911309487) (lf 1843297) (lf 3244303)) (node (lf 3468267126628559306774) (lf 468418346611146760) (lf 7047274597) (lf 11275395112)) (node (lf 127005875298467) (lf 123709085556937) (lf 8523735143) (lf 13087604776))) (node (node (node (lf 1946263557) (lf 15034081376) (lf 1946263557) (lf 1946263557)) (lf 12282306713) (lf 53332555767837) (lf 17249050875)) (node (lf 118209782145171) (lf 565315) (lf 1859683) (lf 3309867)) (node (lf 53328528777241) (lf 876635) (lf 860201) (lf 14362001415)) (node (lf 128654538793122) (lf 1744981) (lf 495455339618631728) (lf 12214460470)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 12819226795) (lf 531472590289027094) (lf 1859795)) (node (node (lf 927837191354318982) (lf 125359358771296) (lf 927837191354318982) (lf 927837191354318982)) (lf 2072769) (lf 123709890863261) (lf 9408965512754617893054)) (node (lf 10404224882845128286226) (lf 125907840344261) (lf 486445941139456036) (lf 3178833)) (node (lf 6644097059) (lf 6241755149) (lf 15906726059) (lf 10201194520))) (node (node (node (lf 1105927) (lf 1597519) (lf 1105927) (lf 1105927)) (lf 532529) (lf 123709622493337) (lf 16577781943)) (node (lf 1812127763) (lf 69823216705583) (lf 69825364418591) (lf 3285391)) (node (lf 10537361549) (lf 127008023060679) (lf 4353927054535982596134) (lf 3211631)) (node (lf 56627600613411) (lf 1695943) (lf 68726792429645) (lf 13892812828))) (node (node (node (lf 40134926016521) (lf 13893173320) (lf 40134926016521) (lf 40134926016521)) (lf 279253416822489110) (lf 14698569883) (lf 16980598971)) (node (lf 30238650343447) (lf 140200551833759) (lf 53332622934096) (lf 3211543)) (node (lf 10671579287) (lf 119311039013061) (lf 7047274569) (lf 12483354682)) (node (lf 1384489) (lf 5839167571) (lf 69826438324271) (lf 116559507521576))) (node (node (node (lf 112159850864772) (lf 15436734566) (lf 112159850864772) (lf 112159850864772)) (lf 105565331456152) (lf 68725718556749) (lf 16980484317)) (node (lf 1253401) (lf 1614019) (lf 7181492323) (lf 3350935)) (node (lf 35736342700049) (lf 1794253) (lf 128108608659625) (lf 15301640199)) (node (lf 7315218469) (lf 50583239802900) (lf 1007735) (lf 123157516910646)))) (node (node (node (node (lf 873787397950718084) (lf 109964048269376) (lf 873787397950718084) (lf 873787397950718084)) (lf 16040583343) (lf 8191327264458147414166) (lf 974935)) (node (node (lf 3288473609) (lf 138553901154406) (lf 3288473609) (lf 3288473609)) (lf 35738356244535) (lf 139103053717661) (lf 141304224555201)) (node (lf 120407060603027) (lf 125907571875973) (lf 130307497681093) (lf 3178845)) (node (lf 15235080355) (lf 15906513101) (lf 1941613) (lf 125354526933016))) (node (node (node (lf 581639) (lf 14362894422) (lf 581639) (lf 581639)) (lf 3288670225) (lf 1008925627905540248) (lf 8523849851)) (node (lf 115459056910483) (lf 96111964126363120197550110) (lf 140202833862875) (lf 3178761)) (node (lf 2214846487) (lf 44535120453701) (lf 131407143526599) (lf 3252619)) (node (lf 56628540137507) (lf 53331750395977) (lf 139104127639781) (lf 125354795368476))) (node (node (node (lf 79791760605864921497911300) (lf 126457259802696) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 531458844581478422) (lf 53332555817045) (lf 16846250171)) (node (lf 47832447049751) (lf 35738356162593) (lf 141302345490653) (lf 3326235)) (node (lf 18144022470681) (lf 7969930299079227113608) (lf 57731273269289) (lf 1597575)) (node (lf 468400752277356552) (lf 5839151123) (lf 1076488969238724782) (lf 126455112319016))) (node (node (node (lf 385055) (lf 17047347326) (lf 385055) (lf 385055)) (lf 549473243359494186) (lf 105180088500219139439820828) (lf 69826438225983)) (node (lf 18143619751945) (lf 1613893) (lf 15504023779) (lf 3293509)) (node (lf 87046200935750735069642768) (lf 1794243) (lf 1925227) (lf 16912449543)) (node (lf 486415150853947404) (lf 119311307530437) (lf 1007715) (lf 139650191573046))))) (node (node (node (node (node (lf 286725) (lf 12482895930) (lf 286725) (lf 286725)) (lf 7449485359) (lf 118761551708356) (lf 679987)) (node (node (lf 1302673) (lf 138552693194836) (lf 1302673) (lf 1302673)) (lf 12819325099) (lf 123709890977949) (lf 572022031244836926)) (node (lf 972865490711134344) (lf 55530236715013) (lf 15772442787) (lf 3342663)) (node (lf 123708011454609) (lf 5436448837) (lf 8255299691) (lf 92369177608216))) (node (node (node (lf 2483134469) (lf 123158187999296) (lf 2483134469) (lf 2483134469)) (lf 35737416622121) (lf 123709622509781) (lf 7986798679)) (node (lf 2951695242168969035784) (lf 35738356211743) (lf 69825498701915) (lf 3162371)) (node (lf 51129505521691) (lf 7822338331541218279556) (lf 129757741859012) (lf 3244383)) (node (lf 2751766533) (lf 15906480269) (lf 8389501035) (lf 100066027552796))) (node (node (node (lf 1122313) (lf 15435874371) (lf 1122313) (lf 1122313)) (lf 3959840803) (lf 6241869851) (lf 8523833435)) (node (lf 46731190542357) (lf 140200686117051) (lf 140202699612319) (lf 3326221)) (node (lf 4228112407) (lf 468418346611163204) (lf 9076870068535266164902) (lf 10469212167)) (node (lf 127004935774371) (lf 5436416017) (lf 7449960551) (lf 102265856147496))) (node (node (node (lf 7379454317793767399558) (lf 14362001487) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 1499305) (lf 68725718605853) (lf 8389607516)) (node (lf 118208171548823) (lf 1581247) (lf 9445746397716005126304) (lf 3309863)) (node (lf 53330676293663) (lf 876621) (lf 7047258153) (lf 1695879)) (node (lf 58827831861283) (lf 14430134419) (lf 7315529777) (lf 12214362166)))) (node (node (node (node (lf 1335429) (lf 123157785346106) (lf 1335429) (lf 1335429)) (lf 7449468967) (lf 52232641372183) (lf 2023635)) (node (node (lf 1433759) (lf 126458199326806) (lf 1433759) (lf 1433759)) (lf 1532061) (lf 139103322218709) (lf 9445881521099733975230)) (node (lf 32437539397651) (lf 97926681079912863791333380) (lf 55531981545509) (lf 3260747)) (node (lf 2885984291) (lf 7315497029) (lf 16040960235) (lf 10201096216))) (node (node (node (lf 2508919334607006007301) (lf 139650862661696) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 3288670225) (lf 123709622509721) (lf 17114783959)) (node (lf 1204243) (lf 34638576148527) (lf 69825498701855) (lf 3227907)) (node (lf 144131132739452940) (lf 98530627489893313900199942) (lf 61029808365607) (lf 3195235)) (node (lf 1368103) (lf 778319) (lf 8389501005) (lf 13087506460))) (node (node (node (lf 40134925950981) (lf 17046683715) (lf 40134925950981) (lf 40134925950981)) (lf 34638307680279) (lf 14832853203) (lf 17114833147)) (node (lf 17044108140563) (lf 140200551866551) (lf 53332690051105) (lf 3260687)) (node (lf 10805829783) (lf 114912455614661) (lf 7047274597) (lf 12214255623)) (node (lf 127005875364007) (lf 123709085524113) (lf 7449927727) (lf 109962437656616))) (node (node (node (lf 5167620109) (lf 15301640271) (lf 5167620109) (lf 5167620109)) (lf 1581225) (lf 68725987057741) (lf 16980599021)) (node (lf 118209782210711) (lf 581699) (lf 6913040483) (lf 3211583)) (node (lf 35736342732817) (lf 12175328519692063703106) (lf 7047028777) (lf 14362402902)) (node (lf 128655344124075) (lf 46734814781461) (lf 60480387940400) (lf 13893025846)))) (node (node (node (node (lf 1335443) (lf 139650460008506) (lf 1335443) (lf 1335443)) (lf 16040452267) (lf 531476438915268630) (lf 137455464104146)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (lf 2072733) (lf 139103322218653) (lf 141304359002337)) (node (lf 10404368998033204142098) (lf 112713432342661) (lf 468429893160960036) (lf 3211601)) (node (lf 6644129827) (lf 3984911095072614285324) (lf 16040943843) (lf 116558433779736))) (node (node (node (lf 73735) (lf 14227767363) (lf 73735) (lf 73735)) (lf 401425) (lf 119311307448473) (lf 16577650871)) (node (lf 3422740499) (lf 69823216705567) (lf 105784551419033653416149022) (lf 3293443)) (node (lf 14832378013) (lf 7896134315035445444742) (lf 4353900032388126785574) (lf 3285391)) (node (lf 30239724216359) (lf 1827023) (lf 8389501029) (lf 116558702215196))) (node (node (node (lf 40134926082057) (lf 116561655005256) (lf 40134926082057) (lf 40134926082057)) (lf 531458844581576742) (lf 16846119067) (lf 17114816747)) (node (lf 47830836387863) (lf 7084410014100092207262) (lf 53332622934048) (lf 3227927)) (node (lf 12819095703) (lf 128107668906181) (lf 7047274537) (lf 12885426183)) (node (lf 468400752277372964) (lf 6107603027) (lf 110621361574202983892762670) (lf 117659019165736))) (node (node (node (lf 253969) (lf 16912449615) (lf 253969) (lf 253969)) (lf 1531963) (lf 51132995575837) (lf 1153060609606910172)) (node (lf 18143619768341) (lf 1630403) (lf 6913024035) (lf 3178821)) (node (lf 53328528744465) (lf 1925325) (lf 128108608430249) (lf 15301927012)) (node (lf 3288637453) (lf 46734747664404) (lf 974947) (lf 125356540198966)))) (node (node (node (node (lf 1089541) (lf 12885549120) (lf 1089541) (lf 1089541)) (lf 1450033) (lf 9076798002144061571222) (lf 974903)) (node (node (lf 5435957257) (lf 139653412798566) (lf 5435957257) (lf 5435957257)) (lf 35738356244527) (lf 9298167940976811344076) (lf 141304291885280)) (node (lf 981871590655615122) (lf 125908377247941) (lf 130307766132933) (lf 3244381)) (node (lf 124256223805603) (lf 14832738501) (lf 7315742821) (lf 126454038577176))) (node (node (node (lf 1122439) (lf 15033172035) (lf 1122439) (lf 1122439)) (lf 4362477585) (lf 1794139) (lf 8389615723)) (node (lf 15944596496403) (lf 96114251527134608856825886) (lf 140202833862871) (lf 3211529)) (node (lf 4228128799) (lf 40136939708425) (lf 9076870068535266394310) (lf 3187075)) (node (lf 56628540203047) (lf 5436448841) (lf 139104127590605) (lf 126454307012636))) (node (node (node (lf 110512261111941) (lf 138551887888456) (lf 110512261111941) (lf 110512261111941)) (lf 12819292327) (lf 68725987057755) (lf 16846119099)) (node (lf 84022336846697872777953286) (lf 4362584112) (lf 141302345490649) (lf 3178785)) (node (lf 35736342749213) (lf 8560262138234951729288) (lf 860261) (lf 13422362631)) (node (lf 1400875) (lf 14430150867) (lf 1144045712696787118) (lf 138549740404776))) (node (node (node (lf 647199) (lf 117661971955796) (lf 647199) (lf 647199)) (lf 549473243359494170) (lf 105181121531399715726917660) (lf 572024230805094494)) (node (lf 17593863946260) (lf 46734412161093) (lf 15772459235) (lf 3342661)) (node (lf 87046201075363972919820304) (lf 1925315) (lf 7449976939) (lf 16912539772)) (node (lf 59376849469452) (lf 121510330785989) (lf 1007699) (lf 105565599039546))))) (node (node (node (node (node (lf 286739) (lf 13893058618) (lf 286739) (lf 286739)) (lf 4228243499) (lf 120960574963908) (lf 549504032302579762)) (node (node (lf 1433745) (lf 139652204838996) (lf 1433745) (lf 1433745)) (lf 1126004372998013082) (lf 139103053766869) (lf 141304358887647)) (node (lf 1269787) (lf 55531042086981) (lf 8634112179769926238370) (lf 3162443)) (node (lf 7084274890716363292816) (lf 6241787981) (lf 7449960491) (lf 100065759117336))) (node (node (node (lf 2483200005) (lf 125357211287616) (lf 2483200005) (lf 2483200005)) (lf 3288719401) (lf 119311441764553) (lf 7986798647)) (node (lf 10805715081) (lf 69823350956087) (lf 53332690034719) (lf 3187075)) (node (lf 18143888187405) (lf 8412634141899923931268) (lf 129757943210180) (lf 3277151)) (node (lf 6778331173) (lf 1695823) (lf 8389501029) (lf 102265050841116))) (node (node (node (lf 22541129293829) (lf 15436636262) (lf 22541129293829) (lf 22541129293829)) (lf 3959840787) (lf 6376087579) (lf 8523833403)) (node (lf 46730922074117) (lf 140200686117039) (lf 8265145767599913156766) (lf 3162383)) (node (lf 6375596055) (lf 468414498119122952) (lf 9076870067985174806694) (lf 10470088732)) (node (lf 127005338443943) (lf 6510223377) (lf 8523735147) (lf 105564391079976))) (node (node (node (lf 1946296333) (lf 14362992726) (lf 1946296333) (lf 1946296333)) (lf 1499289) (lf 53332555767885) (lf 68727664902236)) (node (lf 118209782161559) (lf 1581233) (lf 9445746397715736690848) (lf 3326247)) (node (lf 18143888220177) (lf 745551) (lf 57731139051561) (lf 14227767303)) (node (lf 10994736881380318601250) (lf 14698569875) (lf 60480388137040) (lf 13087719478)))) (node (node (node (node (lf 1597573) (lf 125356808634426) (lf 1597573) (lf 1597573)) (lf 7449600047) (lf 531476438915366982) (lf 2056419)) (node (node (lf 1695903) (lf 138552827412566) (lf 1695903) (lf 1695903)) (lf 2072763) (lf 123709890928797) (lf 9445881521099197104318)) (node (lf 50031738724379) (lf 97926681115943859833552900) (lf 59930162274341) (lf 3293515)) (node (lf 6644080675) (lf 5167947789) (lf 15906726115) (lf 13087473688))) (node (node (node (lf 13221601413) (lf 13422362691) (lf 13221601413) (lf 13221601413)) (lf 401449) (lf 119311441666201) (lf 17114783927)) (node (lf 1543675923) (lf 34638576148511) (lf 69825364451415) (lf 3252619)) (node (lf 414348759850500108) (lf 98531217785703672605851654) (lf 61029808136231) (lf 3228003)) (node (lf 25841275035683) (lf 909391) (lf 1024109) (lf 109961632350236))) (node (node (node (lf 22541666230281) (lf 17047249022) (lf 22541666230281) (lf 22541666230281)) (lf 30239992635415) (lf 14967070931) (lf 16980599019)) (node (lf 30238247673875) (lf 140200551866543) (lf 53332689952801) (lf 3293455)) (node (lf 12819112095) (lf 119310502125765) (lf 57731273498665) (lf 12214919222)) (node (lf 6715398561535624495238) (lf 941365585509941392) (lf 8523735087) (lf 11274936360))) (node (node (node (lf 9887797112474236461060) (lf 15302516836) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1581209) (lf 53332555702301) (lf 17249050861)) (node (lf 6715326495144419672198) (lf 680003) (lf 7181475939) (lf 3277119)) (node (lf 53328528777233) (lf 1695949) (lf 7047028777) (lf 15033171975)) (node (lf 3288686629) (lf 51132995510293) (lf 60480119504944) (lf 116560447045686)))) (node (node (node (node (lf 1597587) (lf 12885450816) (lf 1597587) (lf 1597587)) (lf 12819226791) (lf 122610110881943) (lf 1040503)) (node (node (lf 2214731789) (lf 139653010145376) (lf 2214731789) (lf 2214731789)) (lf 138551351525532) (lf 139103053717709) (lf 141304359002305)) (node (lf 87421711769747) (lf 125908377215173) (lf 486444291670442020) (lf 3244369)) (node (lf 3615787041520735256611) (lf 14027432133) (lf 16040943787) (lf 117657945423896))) (node (node (node (lf 188423) (lf 14228676692) (lf 188423) (lf 188423)) (lf 35737416572945) (lf 123709622395033) (lf 1144050110474928310)) (node (lf 3025491222364862709779) (lf 69823216672815) (lf 105785658228184424664121374) (lf 3326211)) (node (lf 990879889489084556) (lf 8486430125394151096454) (lf 4353927054535982366758) (lf 3309935)) (node (lf 56628003282983) (lf 1958095) (lf 7315693645) (lf 117658213859356))) (node (node (node (lf 79790579942186610048679940) (lf 117661166649416) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 531458844581576726) (lf 9224371956933029675162) (lf 17114816731)) (node (lf 47832447000599) (lf 9371810785588751483038) (lf 53332622835744) (lf 3277079)) (node (lf 14966579351) (lf 119310502109321) (lf 7047274569) (lf 12886007872)) (node (lf 468396903785332744) (lf 5704933395) (lf 140203773485287) (lf 123156577386536))) (node (node (node (lf 385041) (lf 16913129596) (lf 385041) (lf 385041)) (lf 67624193450011) (lf 68725718556701) (lf 2089087)) (node (lf 13745439023113) (lf 1728707) (lf 7181459491) (lf 3195205)) (node (lf 53330676293657) (lf 1794255) (lf 128108474212521) (lf 15435874311)) (node (lf 26391097933836) (lf 414377900465750036) (lf 974931) (lf 126456051843126)))) (node (node (node (node (lf 1409359877) (lf 13893107776) (lf 1409359877) (lf 1409359877)) (lf 3288719401) (lf 9076770979996205891734) (lf 8523800679)) (node (node (lf 3288604689) (lf 139654889193596) (lf 3288604689) (lf 3288604689)) (lf 35738356244511) (lf 9298154428528259072156) (lf 141304291885248)) (node (lf 981886983952621714) (lf 117111747289221) (lf 1062977070778040516) (lf 3277149)) (node (lf 2751766563) (lf 15906480325) (lf 8389501035) (lf 138548666662936))) (node (node (node (lf 1237127) (lf 15033983072) (lf 1237127) (lf 1237127)) (lf 3959873587) (lf 6376104027) (lf 8389615707)) (node (lf 46730922074131) (lf 96114251527134608588390430) (lf 123710025162911) (lf 3227913)) (node (lf 6375612447) (lf 44535120453641) (lf 9076870068535266394278) (lf 3219847)) (node (lf 88858040197222780681601030) (lf 6510223437) (lf 130307833233612) (lf 138548935098396))) (node (node (node (lf 110511187435657) (lf 139651399532616) (lf 110511187435657) (lf 110511187435657)) (lf 12819292311) (lf 53332555816989) (lf 2072701)) (node (lf 84023517438318590189256710) (lf 4362584096) (lf 141302345490641) (lf 3277089)) (node (lf 53328528793629) (lf 8560262142083443769480) (lf 7047258185) (lf 13422878792)) (node (lf 3959808043) (lf 14698586323) (lf 7449976913) (lf 139649252048936))) (node (node (node (lf 647215) (lf 123159530176596) (lf 647215) (lf 647215)) (lf 549473243359428634) (lf 105181121517887267174711324) (lf 572024230805094462)) (node (lf 13745371906056) (lf 55530505183301) (lf 15369789603) (lf 3211591)) (node (lf 123705863954585) (lf 1925339) (lf 7315742819) (lf 17046683655)) (node (lf 59376849420300) (lf 121510599237829) (lf 1007667) (lf 12482797626))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 116560715481146) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 7449468971) (lf 120960776315076) (lf 2056439)) (node (node (lf 1302663) (lf 123159664394326) (lf 1302663) (lf 1302663)) (lf 1581243) (lf 121510733455517) (lf 9445881521099734106334)) (node (lf 17044376608787) (lf 55531042021381) (lf 1876069) (lf 3195211)) (node (lf 1335331) (lf 7315529805) (lf 7181459499) (lf 102264782405656))) (node (node (node (lf 4630683653) (lf 126456722931776) (lf 4630683653) (lf 4630683653)) (lf 4362477615) (lf 119311441764505) (lf 7986667575)) (node (lf 14027071633) (lf 69823350956079) (lf 69825498701911) (lf 3195139)) (node (lf 51129505521685) (lf 1630279) (lf 1892455) (lf 3318163)) (node (lf 55528088969221) (lf 663631) (lf 7315693645) (lf 105563585773596))) (node (node (node (lf 22541666164741) (lf 16912449603) (lf 22541666164741) (lf 22541666164741)) (lf 1499191) (lf 4501428942933745877018) (lf 8255266875)) (node (lf 46731190509573) (lf 140200686117023) (lf 9371954918371161129118) (lf 3211535)) (node (lf 6375858207) (lf 468418346611163144) (lf 1908841) (lf 11274616839)) (node (lf 127005875314855) (lf 101553310987325458780586000) (lf 7449960495) (lf 11274838056))) (node (node (node (lf 5167521805) (lf 15033172047) (lf 5167521805) (lf 5167521805)) (lf 12953510057) (lf 68725987057749) (lf 8389492828)) (node (lf 100615985488019) (lf 1581217) (lf 9445746396616225063072) (lf 3195179)) (node (lf 35736342732825) (lf 876623) (lf 860233) (lf 14228185172)) (node (lf 102266259726498) (lf 8043744303020015894674) (lf 60480388137008) (lf 109963377180726)))) (node (node (node (node (lf 1204359) (lf 126456320278586) (lf 1204359) (lf 1204359)) (lf 11745452199) (lf 531476438915366934) (lf 2056403)) (node (node (lf 1695919) (lf 139652339056726) (lf 1695919) (lf 1695919)) (lf 1581213) (lf 139103322218701) (lf 9445881518900173848766)) (node (lf 50031738707987) (lf 117111747322053) (lf 486445941139456068) (lf 3342667)) (node (lf 2886000675) (lf 7315628109) (lf 16846266603) (lf 109961363914776))) (node (node (node (lf 107761535877253) (lf 1695811) (lf 107761535877253) (lf 107761535877253)) (lf 4362477585) (lf 123709622493385) (lf 16577781975)) (node (lf 1812111379) (lf 69823216705591) (lf 52232909938719) (lf 3260675)) (node (lf 10805813403) (lf 98531217821735768159698950) (lf 4353927054535982596166) (lf 3342691)) (node (lf 30239321546787) (lf 1712335) (lf 893005) (lf 10469629980))) (node (node (node (lf 40133852274697) (lf 13422420040) (lf 40133852274697) (lf 40133852274697)) (lf 34638307581975) (lf 16846151899) (lf 16980599003)) (node (lf 47830433718291) (lf 140200551833775) (lf 53332555735073) (lf 3326223)) (node (lf 14966595743) (lf 128107668906183) (lf 860263) (lf 12482723847)) (node (lf 8486285992611741450374) (lf 1728595) (lf 69826438324327) (lf 13892911144))) (node (node (node (lf 86321394720901) (lf 15435874383) (lf 86321394720901) (lf 86321394720901)) (lf 1384601) (lf 68725987057693) (lf 17249050845)) (node (lf 7895918115861830975622) (lf 811075) (lf 6778806307) (lf 3309887)) (node (lf 53330676293661) (lf 1679555) (lf 128108608659657) (lf 15033491552)) (node (lf 7315267627) (lf 50583239802948) (lf 59380607877168) (lf 117659958689846)))) (node (node (node (node (lf 1597603) (lf 13087801408) (lf 1597603) (lf 1597603)) (lf 16040452263) (lf 9076798002144061571270) (lf 974951)) (node (node (lf 2214731785) (lf 138553766936676) (lf 2214731785) (lf 2214731785)) (lf 1564735) (lf 121510330736797) (lf 141304358772929)) (node (lf 120407194837147) (lf 117111478853765) (lf 486445941139210276) (lf 3342673)) (node (lf 11476983971) (lf 14832771277) (lf 9224444023324234498218) (lf 123155503644696))) (node (node (node (lf 319495) (lf 14362001475) (lf 319495) (lf 319495)) (lf 4362477609) (lf 977398781112287384) (lf 2056315)) (node (lf 10403111059) (lf 69823216672799) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 2214846491) (lf 1646665) (lf 128108608413863) (lf 3342703)) (node (lf 56628540153895) (lf 1712209) (lf 8389501005) (lf 123155772080156))) (node (node (node (lf 79791760533807327459983364) (lf 125357748158536) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 531454995955236886) (lf 1810525) (lf 17114816699)) (node (lf 47832446984211) (lf 1581121) (lf 53332488618016) (lf 3195163)) (node (lf 1318945) (lf 128107668906121) (lf 7047274537) (lf 1105987)) (node (lf 468400752277372936) (lf 6107619411) (lf 140203773452463) (lf 125355600674856))) (node (node (node (lf 647185) (lf 17046683727) (lf 647185) (lf 647185)) (lf 279255615845777434) (lf 68725718491165) (lf 69827243532351)) (node (lf 18143619768329) (lf 1859779) (lf 106993846205060452603936802) (lf 3227973)) (node (lf 53330676293649) (lf 1925327) (lf 128108541313192) (lf 15436144742)) (node (lf 59376849469476) (lf 50583239688212) (lf 974899) (lf 138550679928886)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 4362477615) (lf 9076798002144061472918) (lf 8523800663)) (node (lf 5436088337) (lf 69823350956091) (lf 1826911) (lf 141304291655872)) (node (lf 1286173) (lf 125907840311429) (lf 129757943210210) (lf 3162463)) (node (lf 55528088969251) (lf 13758931085) (lf 893035) (lf 139648178307096))) (node (node (node (lf 1368199) (lf 15301640259) (lf 1368199) (lf 1368199)) (lf 3691405347) (lf 6241869907) (lf 8389615675)) (node (lf 46731190509587) (lf 96114251522628260181950494) (lf 140202833862815) (lf 3326217)) (node (lf 2080595991) (lf 57729796874309) (lf 8781695141208057757862) (lf 10200743943)) (node (lf 88859811084653856798556166) (lf 6510223433) (lf 138554371817676) (lf 139648446742556))) (node (node (node (lf 110512261243017) (lf 14227767375) (lf 110512261243017) (lf 110512261243017)) (lf 1107989974220062870) (lf 68725718605909) (lf 68727664902236)) (node (lf 84023517546408279781031942) (lf 35738289045536) (lf 9445746397716005191888) (lf 3211559)) (node (lf 35736342749209) (lf 647245) (lf 7047258153) (lf 1695751)) (node (lf 3959775267) (lf 14295916691) (lf 7449976881) (lf 102266795671606))) (node (node (node (lf 9961593105864873607174) (lf 125358553464916) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 549471593488007194) (lf 123709890978005) (lf 572024230804963390)) (node (lf 17593863946248) (lf 55531042054213) (lf 15772475619) (lf 3227975)) (node (lf 123708011454623) (lf 1053962173398220994) (lf 7315742763) (lf 17046757502)) (node (lf 3288719399) (lf 990910679573217476) (lf 811091) (lf 13087752250))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xffa44fc23105b5 0x128426948a1862a 0x11b426b48a388ba 0x180c12a48a5877a) (w 0x12a415188a7881e 0x172c29848a981b2 0x35420848ab8376 0x94a457c627115b)) (q (w 0x22c60db85310c02 0x19821bdc37b0031 0xdf424e48b38c7e 0x1aac39c8708893b) (w 0xb4a45ac00706d6 0x1aaa45bc083010a 0x1b1a355c0070d5a 0x1c03f86a70e7a))) (q (q (w 0xf961f286128d5b 0xb6a45cc17505b9 0x7be13c866103de 0x1b3a45dc46f09a5) (w 0x1c0c35bc07f0d6e 0x14c430082568d9f 0x1cec35c48bd8c4a 0x22fe03f80590d8a)) (q (w 0x1982460c4750cc5 0xf6c20b48c38b32 0x231e0db8530918b 0x19ea464c3db0835) (w 0x59c17048cb893e 0x134a467c229119b 0x2dc07648d1894e 0x15c429e40ed82a2)))) (q (q (q (w 0x194430948d389f2 0x235e246840091ab 0xfe630883f90a41 0x1b1c46cc73d0e0d) (w 0x19fa46dc07f06d6 0x18ac34348dd855e 0x238613787c491bf 0x1a4c41148e384da)) (q (w 0x1ffc3a8801891cb 0x239e1ef80b88fff 0x23a63b388610121 0x1b9a41ac8350031) (w 0x1cf436b46e78e7a 0x23ae23483f68daf 0xfca476c62b0835 0xf7420048ef87a2))) (q (q (w 0xbc4179835a91e3 0xc5429048f38032 0x23de2d4851691eb 0x198247cc63f0cc5) (w 0x23f631c88fb8b66 0x23fe198862f0839 0x19ca380c7330e01 0x115c33949018c96)) (q (w 0xb1c04849038b32 0x18442004905858a 0x24262d98666920f 0x1002485c4a70cfd) (w 0x20aa486c49907b6 0x18ac345490f855e 0x244e34989118976 0x20a248ac5870501))))) (q (q (q (q (w 0x1c1c1b549178526 0x246627e851e8e0f 0x179248dc3310841 0xc5428e491d8b92) (w 0x24862fe8662923f 0x952491c3cf0835 0x19fa492c621055e 0x9e2493c5f70bfa)) (q (w 0x17c434049298c8a 0xf4420746818d06 0x15ec2c0850e8d07 0x17242a988b09257) (w 0x1982496c621054a 0xf142f7492f8c72 0x1a9a499c23b1263 0x13ac28849358e7a))) (q (q (w 0x1a94382836a926f 0x24ee15282da9273 0x148249ec3210a41 0x13e418a893f8ade) (w 0x250e1ee84049283 0x1bb636587330dd9 0xf1a15fc07f057e 0x1b6c388817900a6)) (q (w 0x82403f86c50d4a 0x1a9604f81d303b2 0x1b024a1c4851285 0xdac03687050e76) (w 0x74a382c3bd078a 0x19824a2c54d036e 0x95a4a3c5110bf2 0x22ca4a4c035006e)))) (q (q (q (w 0x6dc129494b8b5a 0x15bc2a0494d8c4a 0x253e27c862f0662 0x15ac4a8c3bf068d) (w 0x25562fc851092a7 0xc6429046658cca 0x1e7c13287f892af 0xb8416d81670532)) (q (w 0x256e02980fc92b3 0x94a4aec1510239 0x1fc4afc1b30556 0x1c35386a90d8e) (w 0x8f406680d10c36 0xdac358870a8d53 0x762385c71d0d63 0x15c428f49618346))) (q (q (w 0x2596029810092c7 0x8c4170496782d2 0x25ae17f83f692d3 0x25b628985ff07e5) (w 0x13ac4b7c5a90a21 0x25ce234896a92e3 0x3ea4aec0b712b9 0x157428b497582ea)) (q (w 0x59c16e497785fe 0x1e7c4bdc29912f3 0x98c13787f912fb 0x25664ac82290fba) (w 0x227a384c70906d5 0xefc26b497f8532 0x8f414c894c9303 0x261606189669307)))))) (q (q (q (q (q (w 0x1efa4c3c22905c1 0xa44149882b12b2 0x256632586511026 0xb6a4c4c39f0a45) (w 0xf441f8498b8532 0x3ec02686a8931b 0x152c4b846a98202 0x263e0b782e092e3)) (q (w 0x1efc4c8c16712d1 0xa4441589938526 0x1cec36249958f3e 0x263a4cbc07f0e22) (w 0xa4441549998452 0x2676275852e9337 0x1fa4cfc231131d 0x35407d46c78d8e))) (q (q (w 0x5a426b49a182d2 0x35431382549347 0x269e24f8420934b 0x26a617c85990a45) (w 0x1ab24d5c3bf0691 0xfc24d6c0d1019a 0x17c1ad49af8bf6 0x26ce30885449363)) (q (w 0xd1a4dac63f11f5 0x10bc20349b78782 0x109420049b9891a 0xffa4dec3db1377) (w 0x7a414249bf8c16 0x1c3e387836a9383 0x18fc4e1c46f0cc5 0x1af639c86bc938b)))) (q (q (q (w 0x3f24e3c56f0a75 0x1ce437b49c981aa 0x1cec35180068def 0x272e31c867e8d47) (w 0x198a3a8c7510121 0x175c29e49cd8c72 0xefc2f749cf838a 0x274e1e8841093a3)) (q (w 0x198c4eac5fb07dd 0xdce1b9849c93af 0x127634786070d19 0x181e16782d10121) (w 0x1a363e5855710b1 0x1a342b685550fb1 0x112c22484168d1b 0x17fc1f585128893))) (q (q (w 0x112e1e883ee87d7 0x1fba347c0c904ad 0x14ca42cc6190c36 0x93c20849d98816) (w 0x1b2e39986ca93b7 0x107a376c6ed00fd 0x107a4eec62f0662 0x1a2220cc4190c16)) (q (w 0x1cec36d441f8baa 0x17042a249df8d8a 0x277e4ef807e93c3 0x197a4f1c3eb07dd) (w 0x20143a849e58c72 0x39607284188ea3 0xfc3bf862d04bd 0x1bc439749e7807a))))) (q (q (q (q (w 0x1cbe00384f70d6a 0x197a4f4c4fd0335 0x8e446d49eb88ce 0x27b62f285ef0b8a) (w 0x1a4f7c1b703a9 0x236439046a78d4e 0x35412b48d986d6 0xae637682b893e3)) (q (w 0x1bb631686570d21 0x1b424f9c5c10d21 0x37449ac007126a 0x1b2e365807e93eb) (w 0x15ec33d49f78daa 0x26c619889b093f3 0x27ee1e880d5081d 0x27f631783310a75))) (q (q (w 0x198a4ffc4bb09c1 0x13ac2984a01935e 0x3b601e80ec9407 0xcd2030c03b00c1) (w 0xbcc199433585e6 0x13161d984c48667 0x176a282c2f70a09 0xbc419245db876a)) (q (w 0xf9e17a83e6864b 0x732263c3b3098d 0xed42ec41cd807e 0x73e01f81ce8bb3) (w 0xf32077c03d01dd 0xec03143af875e 0xc8e178832280c7 0x3721e6c2cb0dd9)))) (q (q (q (w 0xd406f40dd806a 0xf1e1d383c681bf 0xcb2195c0390655 0xe4197432d8072) (w 0x1560198054865f 0x16202bc03300ad 0xba418440598066 0xc36174830c8613)) (q (w 0x12ca25ac3ab0969 0xeac25b44b38756 0x174e1d685d2896f 0x13da185c2e90615) (w 0xdc0df44f785de 0x36e01a80da837f 0x7020dec0370379 0x8f449241c1806e))) (q (q (w 0x24962a589368ddb 0x22aa49bc629139d 0xcc45f48ab8c4a 0x22a631388a8917f) (w 0x26b2382c3a70e09 0xe9c35249ad806a 0x1ad635a80068d4b 0x1a357c6af000d)) (q (w 0x1b2403f40078d66 0x1b16362807e8d67 0xdaa03fc6cd00fd 0x1cac27b436b8e1a) (w 0x13de39684f68d93 0x1b12366c73b0e3d 0x1cf437a46c58e76 0x1a9e39e86a68deb))))))) (q (q (q (q (q (q (w 0x1b22383c73d0e0d 0x1ce437f46c98e7a 0x1b4e39c86d28dff 0x13da370c7390dc1) (w 0x1ccc35744f78e72 0x1be639386f88d5f 0x1fa003c727000d 0x1c9c1b5407f8e4e)) (q (w 0x1afe37886be86d7 0x1b62361c6f10d85 0x1bc437246d98de2 0x1ad637886b48dcb) (w 0x6217bc2f70031 0xdbc00c42f185e2 0xbd617a801886df 0x62179c2f30031))) (q (q (w 0x20c400c437986f2 0x1c363e480188de3 0x6238fc84d0031 0x1eac00c47279082) (w 0x1cb642280188e57 0x62399c8390031 0x1f9400c4739902e 0x1cf63c680188e77)) (q (w 0x623c6c8490031 0x541bf4019907a 0x36006837e802b 0xdfa00bc01706fd) (w 0xbac195437f8eb2 0xcb6175832c8657 0xcaa197c2eb065d 0xea4196432b8752)))) (q (q (q (w 0xcbe1d4832e865b 0xcca19ac3b10669 0x10417943338762 0x1bc63b086f085e7) (w 0x1c321bfc76306fd 0x1dfc38f470d8e92 0x1c9e3b987268e3f 0x1cb2395c7450e55)) (q (w 0x1dac399472d8eee 0x1d163b388348e67 0x1cea39cc7550e71 0x1d0439e473b8e9a) (w 0x1d663bd878c8e7b 0x27ea00cc76f0031 0x4ec35247638c4e 0x1d9e17884048d4b))) (q (q (w 0x150a3b7c0150e89 0x1c2229fc53f0c12 0x198423184770c76 0x13bc30245438cce) (w 0xe841ce84048ee7 0x1e3627d86128eef 0x106420d862f0669 0x175427f85968f57)) (q (w 0x89c2ce88da8f93 0x205e30784008fcb 0x20c631485d50a75 0x77412985f104f1) (w 0x94a41ac23d0366 0x16a42f748398c42 0x147c1ce8322907b 0x8c42f743238a42))))) (q (q (q (q (w 0xea4367832e9083 0x6bc0ce81d4908b 0x6cc10e81d69093 0x8b42f7484d935a) (w 0x27ee0d789ac939f 0x20d2502c1dd0d59 0x6cc4fd48358556 0x12c0d1802a93f7)) (q (w 0x281e06380690602 0x254a3b7c0170edd 0x54395495380a6 0x543ff4a09802e) (w 0x27ec1294a0b802e 0x188411e86ed141b 0x8a416d4a0f855e 0x284e2cc85ee9423))) (q (q (w 0x22d250ac611082d 0xef446d4a1783c2 0x286e1dd83489433 0x107434286110a75) (w 0x16a44bb46858832 0x540068738943b 0xf541f84a1f802e 0x288e11681d89443)) (q (w 0x7f2512c23903b1 0x652513c22b00ca 0x1082514c1df09e6 0x15ac0ec49b39366) (w 0x5cc0804a2b80a6 0x12ac46d4a2d809a 0x345054a2f8946 0x153427585329417)))) (q (q (q (w 0xcb2518c625036e 0x19f2519c6b30dfe 0x242a51ac61d0b92 0xc9c1a1461f8c3e) (w 0x28de2e287069217 0x28e61e083b9145d 0x179a51dc29f05b5 0x191451a4a3d8b82)) (q (w 0x2906322861e947f 0x290e061846907e1 0x5c00680150e75 0x59c3db4a458fd6) (w 0x162c2ec4a4782ea 0x292e0d285109493 0x2936322829f0c3d 0x293e15382a90d65))) (q (q (w 0x294601a803301f9 0x290a504c00d1411 0x207450f4a5387a2 0x6ac064825e943f) (w 0x295e14f897894ab 0x11523b7c00d0edd 0x1472082c105093e 0x19fa52cc3110ade)) (q (w 0x11641f84a5b8566 0x13b42884a5d87a6 0x187433d4a5f8b36 0xa7c51f4a618b92) (w 0x5c00a870c94c7 0x6ac4f04a65801a 0x299e2e0853c93c3 0xc2a532c7cf14c9)))))) (q (q (q (q (q (w 0xfc41f98a6988ca 0xc143834a6b87aa 0x29be52f851714db 0xf54302850b07e5) (w 0x29c60cf81a70d4e 0x29c452f8a6d12d9 0xfcc18386a694db 0x29b43018243048a)) (q (w 0x29c62e6867c94db 0x28da539c6450562 0x28de2f785e7077a 0x29d62cf85af0e0d) (w 0x181253bc22d146e 0xfae0cf84ef07d6 0x296a53cc19d03b1 0x37a53dc6450956))) (q (q (w 0x1bd453686d514d6 0x28b402386c70d96 0x29ae07d810114ba 0x28a1f5c24307d5) (w 0x29f60268239078a 0x29fe17682ef0c09 0x2a061d683ab0cf5 0x5ea541c4f10e0d)) (q (w 0x4f433f4a8593be 0xe24185413d8276 0xf541f883f3150f 0x1b1436386f30d4e) (w 0x19140a28a5a9513 0x24d649a80de94b7 0x111a545c3d107aa 0x2a361e984590946)))) (q (q (q (w 0x29b253ec17314f9 0xfac3534a8f94ba 0xfae54780bd018a 0x2a461e9843d07e1) (w 0x12cc4c6838911dd 0xb7a549c7070e4a 0x3ea54ac23502e2 0x2a5e322813d14b6)) (q (w 0xbec1978a830c09 0xd241a383d5019e 0x1bfc029895b077e 0x1b1c3598a890d4e) (w 0x15a452e8a7f14a2 0x88c14d82da9507 0x11c06f80fc9533 0x1bcc36a830b0002))) (q (q (w 0x2a6e52886c50d96 0x2a760af829d05b9 0xba44f689f90e0d 0xfcc23284cf0996) (w 0x27b652e8a8107e2 0x15a44f682ed14ed 0x19145408a730d8e 0x185452e8a51152e)) (q (w 0x263453488ee93db 0x18545478a0f14d6 0x1bcc36385690c8a 0x11c4b28a510d8a) (w 0xba41f949f98202 0x27b44fc4a6985da 0x29a454b86451502 0x18124f6c61514e6))))) (q (q (q (q (w 0x29a453684ef07a6 0x29ae54884b293f3 0x191415789a50cfe 0xa40238a22953f) (w 0x1c1a511c3f30d4e 0x9fc23084730b0e 0xf5408583f10c0a 0x13d43834aa194d2)) (q (w 0x29a41f8860508e6 0x13e419889c689eb 0x20642e085c9104e 0x12cc319895b0cf6) (w 0x13d41e8882101be 0x13d63f086151502 0x4342308a91088d 0x161c13f444787a6))) (q (q (w 0x181423981230e0e 0x3f406f83d1131a 0x2a8427a86a7008e 0x29b44128a97153e) (w 0x29a45408569088e 0x13d630a864514a2 0x70433d840b0a5d 0x2a6c0ea80fd0b8a)) (q (w 0xa418080470e0e 0xfc41f986a708e6 0x180c11e8243048a 0x111c53684f50c02) (w 0x15a4534817b0522 0x1b8c36286db0d8e 0x1b2c36a872500fe 0x19145408a5114e6)))) (q (q (q (w 0x10620bdc615152e 0x209c198835909ba 0x208417c84eb0852 0x33c54483f30c0a) (w 0x324534800507aa 0x27e454343599032 0x37c353898d11de 0x29a4148869f06b2)) (q (w 0x1b1437986c70ad2 0x1a9a1acc6cb0daa 0x283c1ac8243048a 0x25940808043008e) (w 0x1b1c4f6817b01f6 0x1914540867514e6 0x18545348a9714a2 0x23ac1c184d682f7))) (q (q (w 0x1b5c383811308ca 0x29a405880df0da2 0x1b2436f435994ba 0xfcc30281c10a1a) (w 0x13760c483d5019a 0x1b7c3908a9f0381 0x13d40d186a689eb 0x624534864509ba)) (q (w 0xa435386de89bb 0x8f412283f30382 0x17240c484dd0c06 0x75c2f681d90af6) (w 0x2a5c52885690bde 0x3f4516807514d2 0x134080809f013a 0x5ee0bd84dd8c2a)))))))) (q (q (q (q (q (q (q (w 0x1b1c36584c91525 0x19d453985c50d3e 0x13d630a86451502 0x23bc1f8838908f5) (w 0x1c6439284b307a2 0x161e54886c50d96 0x1b6e1f8838907e5 0x19f454a8a9109e9)) (q (w 0x5ec16b829f0cfe 0x19145288a9714d2 0x914541417b8c2a 0x179a27ac0050002) (w 0x16042be86df845a 0x29a430286db0e0e 0x119426849c794ba 0x6bc15e49ed877a))) (q (q (w 0x44c0ce8281032a 0x261418588ea832b 0x29a435381e3032a 0x65636b8a5114ba) (w 0x93c0f1c22d03ad 0x5a408981e10502 0x11c07e810101be 0x12dc4f68707032a)) (q (w 0x29744e385ff07a2 0x29a42b48a8f0dae 0x90c511419594a2 0x2a3c27a81950c06) (w 0x1b14379856914d2 0x1c94363807f0dde 0x65652886cb0daa 0x191c15ec6db0e0d)))) (q (q (q (w 0x29a436381950bf6 0x206a0caca5114ba 0x74a27ac8770d2a 0x172c10584f70a16) (w 0x142418544f7844a 0x13dc2f685e7077e 0x89449c87090de6 0x16042be85e689ef)) (q (w 0x91430284f789ee 0x142611280050002 0x6360d6818d03a5 0x142e023802903b1) (w 0x636112818d09ed 0x179c1df859b0615 0x1c2437985c70bda 0x181412186ab0d46))) (q (q (w 0x1b6c284850b031a 0x294452e8a6907e6 0x6740e9418d844a 0x13de53486b5035a) (w 0x3f40eb81b301bd 0x29a427b870e8a13 0x167c2f344f794ba 0x11c27b457d8b8e)) (q (w 0xf5425b850913da 0x294452e818d07a2 0x1c8436882250ad2 0x13de0d281d2831b) (w 0x894285830b0416 0x24e437983f30ad2 0x142652e8a690db6 0x1424377c5a90bcd))))) (q (q (q (q (w 0x8941f9850b0616 0x1b6c49c86f30ad2 0x17b2284ca5d14d2 0x14c1df81d70416) (w 0x17ec2844985844a 0x6362b48985031a 0x11942f7838b07ed 0x6343838509877a)) (q (w 0x15a40ca82250afa 0x271e52e8a6909ea 0x28324f6c175130d 0xf441ea80df0532) (w 0xeac26a49f98c06 0x27b44e34a0d874e 0x90c3b9830a938f 0x24e435a86f30ee7))) (q (q (w 0x24543024a238e1e 0x29b60d28a5e922b 0x90c35186f30616 0x29a41f98a23122a) (w 0x288e0ef86b4922b 0xa0451181e10e1d 0x245653489150c06 0x1bcc185819f12dd)) (q (w 0xfcc38789390d6a 0x24542fc85fb0c8e 0xb7a48aca690ad2 0x119448a4a23846e) (w 0x32c09f804709a6 0x3ec0808143028a 0x271c03d816112ca 0x74a48aca5d14a2)))) (q (q (q (w 0x17b42f7820b0a1a 0x14342f349c7844a 0x894104820d03a6 0x2a0c0ee82809507) (w 0x271c26780fb06b2 0x1b1c37989850616 0x297453487071272 0x2542140c56914a2)) (q (w 0x1bcc536830b00a6 0xd6652886c5108a 0xa041ac82250af9 0x89454d42818ad2) (w 0xa0428583070602 0x18642f885f70ad2 0xfcc1f886170c36 0xa0648a85f50db6))) (q (q (w 0xd6617a82f70c25 0x13d44a8c1751419 0x271e09f827a89eb 0xa040b080fb0286) (w 0x13d448a85f70be2 0x17b40f886a48503 0x110c2e9827f0bce 0x1c6439a847b06d2)) (q (w 0x8dc14d86c500fe 0x1a9639a85d289eb 0x261c0b384f505b5 0x17d430b83f10db6) (w 0x294411b85f70be2 0x2a6436544f58ad2 0x20f223dc47b0e3a 0x1c44379830b078e)))))) (q (q (q (q (q (w 0x14ac0f885e68e33 0x704122860504fe 0x28ac0eb81890d4e 0x1b1c371871900a6) (w 0xa6414d86c500fe 0x110c50882370a16 0xfc41f9847b0c92 0x256a48ac16714d2)) (q (w 0x1b2c38c86d513f2 0x15a42858a510d8a 0x11ec1fb8a99046e 0x261c0b3891507a6) (w 0x13d42b48a5114d2 0xa6c4fb89f888f7 0x3ec0808a23008e 0x63c0e9471994a2))) (q (q (w 0x3f402386a70316 0x1b5408980df04fe 0xa6c36386cb0dae 0x24560b38a510532) (w 0x27de1c2838307ed 0x245416d49f98bde 0x17ec1e883d50e32 0x11ec1b086db0c06)) (q (w 0x15a411b8a6909ea 0xa740af8a2288f7 0xe9c1d685ec89eb 0x8dc27a847b0e33) (w 0x2394415447b8ad2 0x1a5434c889491cb 0x245423d88e4922b 0x5c408042818502)))) (q (q (q (w 0x28b448a88e51507 0x5ee0bd8281009a 0xa44140c2930f4d 0x2a3e06189ed150f) (w 0x2a4e01a803301fd 0x134a54ac4f30a65 0x8f43f14a9f88b2 0x1a4c3df4a7f94fe)) (q (w 0x2842550c2930f6e 0x2a965438aa3853e 0x2a9e0ec80f905bd 0x30c5478aa51541) (w 0xa4c3c0417b82f6 0x1b1c2e38708951f 0x75a2e3c6a70d56 0x2a3a00fc1d3003e))) (q (q (w 0x1e5c3c48237131e 0x2a8c3cf86950d26 0x2a860b782dc951f 0x17bc51b83c50d8d) (w 0x2aa61488788946f 0x2aa2555c16d09ad 0x2a0a0bdc17b151e 0x233c3d24a83809a)) (q (w 0x2ab63c38293151f 0x1442557c14301f5 0xa443fd4ab1833e 0x1b1a556caad1567) (w 0x2ab255ac2b7056a 0x291c170417b82f6 0x208424f88de955b 0x5a4234898d09a6))))) (q (q (q (q (w 0x1324556882b150e 0x237e149829112b2 0x7da23dca8308f5 0x24c2e3819d03be) (w 0x118431686890c0e 0x33c3f080d30a16 0x1d8c34188ef131a 0x127c25d88210c32)) (q (w 0x20ac543882309c6 0x27dc23d881d0eaa 0xe9c1db85c111be 0x166411685ef0bce) (w 0x29444ac86730522 0xb8223dc56914d2 0x67435348df82ea 0x5c407c86c703b2))) (q (q (w 0x1ebc27a8a9905c2 0x2a1c11687430f52 0x2f406285690526 0x29da23dc47b0186) (w 0x13743638a6914ba 0x294454b86451502 0x2a0e2b4861514e6 0x259438384471509)) (q (w 0x179c4fb83c70b8a 0x1b1c53486450bde 0x2ab652886b70e2e 0x12cc2e283d10579) (w 0x2a0433f867d1522 0x29d455642bd94d2 0xa7c552822d088e 0x1b1c5348a83057a)))) (q (q (q (w 0x29cc26e86b70e52 0x19145408a9714a2 0x2a9215ec6150ad2 0xaf623d82bd0186) (w 0x40223dc6190d05 0x1fea341c04d02ca 0xaf41488293151e 0x18b43c242bd82f6)) (q (w 0x284414b82990d12 0x179c2e082910f12 0x15a43398599045a 0x1e2253ac79f12b2) (w 0x1e1c53a82911546 0x1dba0bdc17b057a 0x2a8c40f42bd90c2 0x1eca430c2910edf))) (q (q (w 0xa4c40f8a759322 0x5ee0bd87930522 0x5c00680150eb1 0x82c3634a8390ea) (w 0xf1a547c5e714de 0x17bc1058997932e 0x9143554a978bce 0x185c29581b10c0a)) (q (w 0x1fc35987350ba6 0x43c05a452b8416 0x2a9c35580f7048a 0x1b1414d81ad05be) (w 0x17b41e387150e22 0x764023804d0a56 0xd8411b8a2b03a6 0xfca087c64906d2))))))) (q (q (q (q (q (q (w 0x1c3c35a83d5017a 0x6b62d3859b0a1a 0x1aa41b4c2610fed 0xf5405e83f1099e) (w 0x179c2f783bd0b8e 0xf1443988470ef2 0x69c0cf81ad0bde 0x67e43988470ef2)) (q (w 0x1c1c36381b306d1 0x7640268a8f0b4e 0x1de40cf8a5f03a6 0x3ea0cfc873108e) (w 0x1c1a065c0bd0196 0x6b652f8a6f0b4e 0x952286c0d106d1 0x21144a9452b855a))) (q (q (w 0x185c36d83f31536 0x6542fa86190c36 0x13e449f4195945a 0x185c1f9889905f2) (w 0x1c1c0c6459b8bea 0x171e30b852e831b 0x179c4928a5f0ba5 0x1aa611685a9034a)) (q (w 0x7dc0fd81a300d9 0x8b41b1859f03c2 0x27e62d789f8927f 0x14c4ad8a5503ad) (w 0x43c1f981a30616 0x27b44fc870f07a6 0x1bcc35b8a11052e 0x2a8c03f87350d52)))) (q (q (q (w 0x13d436286c1127e 0x233417081711532 0xfac54b410f845a 0x17cc2fc83050d8e) (w 0x144428b820b009a 0x179c51581d303b2 0xfae11685a9034a 0x166c0c6c57d0319)) (q (w 0x65452e898510b6 0x20a433a86971126 0x211c43983eb112e 0x15f611689f90ef2) (w 0x2a1428589650615 0x1c3c1e9844707e6 0x1adc55686f30b3e 0x29cc26e84c90d8a))) (q (q (w 0x227434d86150c8a 0xfac11689f90afa 0x142e3bc884710e6 0x1aaa2bec1c103ad) (w 0x2f406280f914f2 0x1fdc316810f0b37 0xb6c0b882990d66 0x8dc54c869d05c2)) (q (w 0x21cc423877905ae 0x1ef4061850a8d53 0x142e3548829051e 0x30c0ac850d01f5) (w 0xb72286c28f0f7a 0x2a7441446a982be 0x220c408850b0a1a 0x2232285c17b0f3a))))) (q (q (q (q (w 0x142a360c5c113fa 0x1b6c387450b8ad2 0x24fe2fd86470c92 0xa643fb862d021d) (w 0x21cc42387791422 0x5c444e86b30b36 0x2a6416d82e1053e 0x211c3bc84f5046e)) (q (w 0x43e3ce881110e6 0x14ca27ac4fd0a45 0x5c4359459b8656 0x5ec0878882930b) (w 0x295614787bc821f 0x652537c61b06d1 0x211c3bc819f031a 0x2974284882910e6))) (q (q (w 0x211c3bc83ea831b 0xf4c383419590e6 0x17bc185859f07e6 0x259408083c7008e) (w 0x12ec21b419f93f2 0xf1c27184e7066e 0x1c1c2cf85ef076e 0x24fc0cf8a85088e)) (q (w 0x1b1435b86f70e22 0x67e4fc86b30d8e 0x67c13088350fed 0x65414787bd0d06) (w 0x21cc42387791106 0x63444988290f3a 0x1e74414889d14de 0x20a4286822d1106)))) (q (q (q (w 0x29520c6c8830f3a 0x220c0c681958186 0x2ab20c6c8290f3a 0x27e453b87070b3e) (w 0xa3c3de8447045a 0x211c3bc84dd0d8e 0x29cc322882910e6 0x65641481950c2a)) (q (w 0x1384446842910b5 0x3fc24f84b100a6 0x29ec09e867f1126 0x19140ca82b314b6) (w 0x1e74441818d0c2a 0x94c4fd8254831b 0x6740d781d2832b 0xfae0238960833f))) (q (q (w 0x632223c19f0d56 0x142c0bd8811021e 0x8ec170410f8ad2 0x6362e1852e82f7) (w 0x1e8226ec62f1235 0x227a284c2931322 0xa443e2450b853e 0x14263c187db0a12)) (q (w 0x1f54286c17512d1 0x43e0878508906b 0x21ac41f877111b5 0x294453488da8a13) (w 0x24fe2d686609237 0x258627c856f0a3d 0x17924fcc4ef1561 0x1d2a528c3a7075a)))))) (q (q (q (q (q (w 0xba41f74a559292 0xeac2684a6f85da 0x27c2f74a77874e 0x2a6e2d5865e951f) (w 0x1c2c23c4aa588e2 0x2a9e2e2867c8e17 0x43a556c0530689 0x5c41704ab19296)) (q (w 0x236a55cc235156f 0x19f255dc77d1096 0xf4c1f745d18ba2 0x2afe157867c957b) (w 0x2b0618381a712d9 0x11c40af820d11b5 0xb8416d863b0c7a 0x179c55c86610cce))) (q (q (w 0x200c3fe874f046e 0x201c08787fb0f0e 0xa9c16d4ac39562 0x16b40874ac58446) (w 0x9043024ac39586 0x2ad453888da958f 0x93c0eb4a718e0e 0x1d0c3d488da9593)) (q (w 0x1c2427786aa9597 0x13e42e3886e959b 0x171e1d683a909d2 0x14aa567c5ff0a65) (w 0x257a568c23d01a2 0x13b4287495f847a 0x2b5609c80fc95a7 0x230209bc13704f5)))) (q (q (q (w 0x80c0e948c18c7e 0x4dc16e4ad78416 0x5142694137853a 0x253c4004ad98272) (w 0x11d45004adb901a 0xa3c3d280c315bb 0x1e1c403810f1586 0x119c3314ab19562)) (q (w 0x2b7e23a89cc9587 0x1aca558c5691561 0x2532570c2ad0556 0x2902571c23d055e) (w 0x16043024a41855e 0x44c36c870e8b03 0x44e13c827b0afe 0xfba36cc27b0162))) (q (q (w 0x732572c50f0bfe 0x16cc5254ae7842e 0x2bae14787a495d3 0x2312576c6110805) (w 0x2bb42904aef8976 0x35412c4aed862a 0xc2437a86ba95e3 0x8fc12086a695e7)) (q (w 0x694116894495eb 0x34c06786ac928b 0x1c2425786b295ef 0xf5c1ec88b4895f) (w 0x2bee2fe867c95f3 0x2bf602380c10201 0x14bc0da86cf0655 0x1bfc38446cf8a62))))) (q (q (q (q (w 0x19144084aff8656 0x2c0e37e832a9603 0x85c3444b058d4e 0x1b5406e4215842a) (w 0x95c12986af0286 0xa8c0b182dc8d5f 0x1f7c31f87f6960f 0x32424f87aa9613)) (q (w 0x2c3627c85409617 0x26b2292c39b0a49 0x15ac2f64b0f9156 0xca42974b11877e) (w 0x2694301840e9627 0xf1450c4b1581aa 0x2c5e321867a9433 0x184a58cc4850801))) (q (q (w 0x17fc2974b1b89fe 0x2c7e0648418963b 0x28ba590c64311b5 0x172451a86810c82) (w 0x2c961ed83fe9647 0x2c82593c3d10819 0xefc26a4b218c82 0x2cae17c850e9653)) (q (w 0x2672596c5f90cbd 0x26762a4861d0b92 0x2cbe2a88329068d 0x28d2598c0ad01b5) (w 0x5a445d4b33854e 0x17342e288da966b 0x2ce631d8660966f 0x2cee11387e511b6)))) (q (q (q (w 0x143a2cec59d1671 0x128446d4b398bf2 0x5dc1704b3d8952 0x2bd43474235846a) (w 0xa840bb88da8d1f 0x2cfe16d82e1160e 0x116c5a0c63d0cc5 0x2d1630584029687)) (q (w 0x236a5a3c38311b5 0x2b2407f4b498786 0x2f406286a69593 0x274a5a6c0fd1697) (w 0x2d3e31280d50652 0x1b1a5a8c6030821 0x119c2694b5395ea 0xcc43424b5582ea))) (q (q (w 0x104430182568d0b 0x2d5e31280d50652 0x1ab60d981af0d59 0x2d6622d846b0e0d) (w 0x1f925adc7210969 0x198c333863d0b56 0x116c2358b3a8fcb 0x11523f2c2a30fca)) (q (w 0x25c26a4117822e 0x2ce43304b5d8136 0x26404d85ee9673 0x253c57389fc96bf) (w 0x156c56d4ae789f2 0x71c3e14adb8ace 0xc2256dc56915b6 0x13425b0c6a30de6))))))))) (q (q (q (q (q (q (q (q (w 0x2d025b1c45d0946 0x17242984b4188c6 0x2b362768acc96cb 0x134a5b3c3bf09a1) (w 0x144222ec45d0946 0x17fc2874b698c02 0x16843304b6b87e6 0xe8c4c445a18c76)) (q (w 0x1854152867e9313 0x1ec63d88a0896db 0x1a2a504c6391385 0x3ba5b7c4b90caa) (w 0x17842c4415182a2 0x12ac33f4b719432 0x2dce3108ab50d8e 0xd6a51fc2af147d))) (q (q (w 0x8c440f4b758662 0x2de6118882096ef 0x1e025bdc2930f45 0x2dc0a84b7d82de) (w 0x5462d6892e816f 0x1012567cacf0821 0x17e42994b7f8c22 0x2e0e22b86669703)) (q (w 0x2e162e181e10b11 0x2e1e32b82cb0d11 0x22d25c4c6390cf5 0x13525c5c2fd0606) (w 0x5dc26b4b8d8782 0x30c4b943c18782 0xcce020833292e7 0x179a586c5711619)))) (q (q (q (w 0x2bfa5c7c5a90442 0x106a57fc4a70946 0x2c321a7c421069e 0x147a20dc1c70c62) (w 0x2c742084b0d8c12 0x27c04e85ea963b 0x15441948b1c9723 0x2dc62f18b709727)) (q (w 0x2e5623f8489002d 0x2d5a5cbc5990ccd 0x17ec3304b99836e 0xefc2a883429737) (w 0x2e7e18a8402973b 0x2d4e026804716a5 0x1c0c387832b0319 0x6361e983d50d6a))) (q (q (w 0x282a19ac0410669 0x13fc4184a0b900a 0x1f2632987c89063 0x2112472c91511c9) (w 0x13e452c48458072 0x29663218a8c922b 0x2b9a514c2431451 0x1ebc5654a8d8ade)) (q (w 0x2aee43b8aba9597 0x2be2545c0351515 0x18a43424ae785da 0x2be61748b608d0b) (w 0x2c7257fc3ab15fd 0xeac5174b1d8c46 0x12be1d584ae945f 0x2bc257bc03515ed))))) (q (q (q (q (w 0x18944584af18c4e 0x2c563138b149163 0x229a356c0370d59 0xeac59e48a78c4e) (w 0x28661d38a18967b 0x28e259bc3ad166d 0xba45c54a398756 0x2d4e0198b5296c3)) (q (w 0x2a5a2c3c3ab0b0d 0xe9c5b84a978e32 0x29c65408a7096e3 0x2cea544ca691511) (w 0x119c4e64b3b8476 0x194c32a8a0a9717 0xbb45454ba18cae 0x2bfe1758afe9517))) (q (q (w 0x2a5a5d1c04f136d 0x18845384a97806e 0x1476308851c94e3 0x2e9632c85910509) (w 0x97a533c1ab14cd 0x249c4a64215842a 0x277e4ef8178974f 0x198a5d4c46b0ccd)) (q (w 0x13407f4bab8c6e 0x83433d417382e6 0xbfc5b54bad8cfe 0x7e25d8c561175f) (w 0x2f451041f98e0a 0x28860628ac08e0b 0x26da41cc2af1071 0x17c433049b780a2)))) (q (q (q (w 0x157c2b588569583 0x2ed631c861e9767 0x94a5dbc713078d 0x22b25dcc6010be6) (w 0x17dc12848ad87a2 0x3dc0eb425184b2 0x179c5b885e484b3 0x26ce31789b296e3)) (q (w 0x2eee12080cd04ad 0x1c1c10f822f0d8d 0xa645d08690977b 0x8bc46d4bbf852e) (w 0x2f0e05682569783 0x18e450583cd10f1 0xecc1b683b50c7e 0x1c1a1e6c37506ee))) (q (q (w 0x3244d945cf8b9e 0x94c12a88710356 0xec41d983b5129a 0x20e611e88389367) (w 0x1ada5e2c1b704a1 0xa5c16d4bc782ee 0x15125e5c21b1793 0xa645504a15942a)) (q (w 0x2f3e0da81d6979b 0xecc1b683b5177d 0x2f465a586c6977f 0x7325e9c43d0cc5) (w 0xa3416941cd832e 0xecc1da8693093a 0x23616b808f011a 0x8f4047c28d1415)))))) (q (q (q (q (q (w 0x21d41bb837506da 0x21b40d3896e97ab 0x5dc27484f90d5a 0x36406b8a230a8a) (w 0x21c40d588650c52 0x253412a82531366 0x20bc1d883a5076a 0x2344348bd50ad2)) (q (w 0x23643a82470c36 0xdb40468299011d 0x23643a837506ee 0x288a0bbc2371275) (w 0x5dc43c43b182de 0x18b4348408d811a 0xece1d983b50c96 0xdd41b6829f011d))) (q (q (w 0xa5c1d9887906ee 0x21d404687eb1422 0xdd60b484d2811b 0x23440e829110e9) (w 0xece3568256811b 0x199a1dac94b1009 0x21a62d5886588ee 0x2341e6c3cd127d)) (q (w 0x23414383b492df 0x27c31e88da876b 0x198415082a3070a 0x199c2f782e10b3a) (w 0x1d7c1d285ad05b6 0x25bc3f58569105e 0xed440e8237011a 0xed62d58666811b)))) (q (q (q (w 0x236a4b7c3290819 0x4e411d82270712 0xb6c16e8b390cce 0x1d7c1d2855b04aa) (w 0x16941e687eb105e 0x21e45df889e9367 0xf343f5893f0c72 0x198c2218b3a90f3)) (q (w 0x288e13d82db026e 0x2d22046c08d0f9d 0x17bc455813b070a 0x18f416d82e10cce) (w 0x21c442885f90c76 0x151c2b885750cc2 0x16fc2d682310a3e 0xddc1b683cd0fd6))) (q (q (w 0x234417875f074a 0xdb643c86090cba 0x2cec46d8a8f05c1 0x199c1c482a10546) (w 0x18ec31e850f1366 0x186c33085fd0bf2 0x20bc3af83a50ab6 0x1fac1b6886d0b4a)) (q (w 0x16b432f436d879a 0x9ac046437788ae 0xdb61b6881d074b 0x2aaa1e6c6b50e05) (w 0x26c2f6475f878a 0x16262e285888f9f 0xdb61b6828d10e9 0x2012046c2630119))))) (q (q (q (q (w 0x2343f5836d12fe 0x1ec2046c3a5103a 0xdb624c8485092a 0x1ef424b84871505) (w 0xe1426a43a59106 0xc5420347eb89a6 0x207618c82f0900b 0x2282417c55f0a21)) (q (w 0x113c3094851884a 0x16c1898b7490db 0x246046809080b7 0x181a189c08d1209) (w 0x23400b4607811a 0x560468014802f 0x2e52006c08d0019 0xf6c428408d811a))) (q (q (w 0x135c21e84b690a3 0x21d624a8a1e90e3 0x1eca43cc14301fd 0x107243ec87d0926) (w 0x184a482c03d0082 0x13f430949b38cae 0x2aae2dd8900951f 0x5c1784b49892a)) (q (w 0xc6c1bf8b75802a 0x5c00c4b958642 0x2aaa5dfc015001a 0xbcc4624aab891e) (w 0x108c046800d002a 0xf8c309408d8912 0xfa41b683a485e7 0x159c2ad8856874b)))) (q (q (q (w 0x2f56165825e90af 0x2efa5ebc3890685 0x13e43094495892a 0x10041a68404977f) (w 0x2f6e329878c97b3 0x222a5c3c5c1170d 0x148a445c6170c32 0x13fc2a24bdd8b72)) (q (w 0x11fc0464bdf8baa 0x17602e8090811b 0xa5c2e0849f0939 0x2f8e3c68b9497c3) (w 0x2e524f9c9f30bd5 0x89c16d4be58caa 0x38440e42278542 0x253c342835b0386))) (q (q (w 0x15c4216833100be 0x1954260869086b7 0x107e329841e8d0b 0x5a40ec3210805) (w 0x2c6a5f3c6530caa 0x271c36c4be98c9a 0x72c164825e8db3 0x278c4b542c98c62)) (q (w 0x29343d2496b85fe 0xea451949c78f6a 0x28ce2538b2693c7 0x2fae0ad816b0d65) (w 0x20425c6c16d1719 0x2fb64e687db1546 0xa4c4148b8b103d 0x2fc614b8a1097df))))))) (q (q (q (q (q (q (w 0x1c3c0ad816b0d6d 0x2fce5a0859d130e 0x1725faca091051 0xe4209405d8076) (w 0xca43d64bf7806a 0x2fee04b89de97f3 0xbb441b84a70819 0x2e2c4144bfd85d6)) (q (w 0x30065fa87a697ff 0xd123b3c2f50ecd 0xa344074c038652 0x301e1468806980b) (w 0x277a604c28d1131 0xb7416d809d043e 0x2a7e2518a9e9817 0x1f6a606c0a109a9))) (q (q (w 0x15345744c0f9716 0xa2c3d04ae989d6 0x304e0a1840e9823 0x21d20edc1db0335) (w 0x2b7c3db4875890a 0x305e1e7840c982b 0x298260cc4fb0b2d 0x1e9260dc5310bf2)) (q (w 0x11a44c04c1d851a 0x198c5ac86c6983f 0xa2c3ef4b598b3a 0x308e152829f1843) (w 0xa7c3ef4c259422 0x30a65088c27854a 0x1f445c582930fb5 0x1fda612c265184a)))) (q (q (q (w 0x2fba615c7ed1716 0xa2c3fd4bef984a 0x30b61838512984b 0x30be2e081ab0a7d) (w 0x94c12a80d70d59 0x2ffe5438bfe9863 0x207a04ec09d1819 0x5dc4114bff97fe)) (q (w 0x2ee44ec4c0d8faa 0x6dc2ab8ba7178a 0x2e9e04f89de93b3 0x1fc2619c38f0a2d) (w 0x30d61328c0d981a 0xf341964bef97de 0x30de31c8b6c879b 0xc9261cc28d0ff5))) (q (q (w 0x2934610402d805a 0x30860bb84270fde 0x1f4c3ed84a7186d 0xa4c6108c378f82) (w 0x30865f7842704ca 0x30965da82af1849 0x1f8441082931052 0x2fbc21382651842)) (q (w 0x1e8a5f7c265181a 0x5dc1328c219332 0xd401b82509877 0x30ee5f78c3a987b) (w 0xb725e3c163178d 0x5bc61fc7c1054a 0x2fbc1328c3b0f42 0x207c60f88189877))))) (q (q (q (q (w 0x17bc2d78b369883 0x1d4c40a822d1622 0x15b45b384a31887 0x5745b384cd1032) (w 0x11a440c8c4102da 0x30c2620c81f0f4e 0xfc4013816d02ba 0xf4422584d3124e)) (q (w 0x31042168821094e 0x11a43f088151036 0x30c6132881f0f4e 0x207c3d3846916cd) (w 0x207c60f87a6988b 0x5b42668c42983f 0x15b462284a3183e 0x1f8461882b70f4e))) (q (q (w 0x173c33d44cd84ca 0x2c8455a89e314b2 0xfc41c1816d0242 0x112c51984d309a2) (w 0x10b441084a707a2 0xadc15a84cd1032 0x1d4c40a881b1862 0x207c3d384690fc2)) (q (w 0x2fbc61d87c504ca 0x1336063898c8897 0x2c82225c44b1869 0x364129820b08da) (w 0x187c493868116ce 0x173e2538b8d114e 0xabc3fd828d17e9 0x208440c85cf1467)))) (q (q (q (w 0x20543a987e10f4e 0x2fbc1328c3b1036 0x112e22584270866 0x3032242c4850929) (w 0x2dea225c2650896 0x12561328c2b04ca 0x19f424f85c11429 0x9540d585fd124e)) (q (w 0x94a2e7c62f04a2 0x82c12949e193c2 0x277406485ce942b 0x2c045b645cf8662) (w 0xb7426582a51396 0x272e152828b17da 0x272a55ac01f00ad 0x30b24e5c4950526))) (q (q (w 0xc9c2994b01834e 0x1e825bdc0c90832 0x12564e5849502ee 0x2bec12949cb9332) (w 0x5bc4e58c3e971b 0x2ffc24ac265092a 0x280e0db8a029397 0x5741f781b3168d)) (q (w 0x1904321825302da 0x249c26984d10bf6 0x2dea5a3c4690cfe 0x6dc2ab8bc51772) (w 0x209c2e78c4096f7 0x127c253882116f6 0x1d4c40a881b168e 0x207c08f82650fc2)))))) (q (q (q (q (q (w 0x173e13287e11466 0x14d445e8327163d 0x272a519c1b70aae 0x112c24a87c50b9e) (w 0xf441ea80dc892b 0x2cdc590867c8b9f 0x2c7e2e48c1a9397 0x2d1e20084571399)) (q (w 0x112c0bb890d1841 0x1e825bdc265092a 0x1f04152890d1542 0x1254225826516f6) (w 0xf6c5a387f6921b 0x1254225826502ee 0x2d1c3ed4b7b921a 0x112c1ed890d16f6))) (q (q (w 0xa343ef490d892a 0x9943f78a4d16f7 0xec44e34bed921a 0xa94486828d0526) (w 0x82c50c43b197da 0x94c454868109aa 0x2db42fe86410c86 0x1e840b784a7054a)) (q (w 0x1f1c3a387d30526 0xec64868bed0762 0x270c3d18c231769 0x5dc3fb87ef0c72) (w 0x99448683b1186e 0x22a608f8a868763 0x243641483db168d 0x20a44868c251041)))) (q (q (q (w 0x1f8424a844b1152 0x1eaa454c2650762 0x32424f882713ba 0x8f4376867f129a) (w 0x1f8414687fb0c8a 0x24361ed82650eaa 0x30e24e3cb0b0cfd 0x112c4868b0b855e)) (q (w 0xec43e282650fc2 0xc9c4f0490d892a 0x10344938681104e 0x182c1e7861113b2) (w 0x6cc50c84d093b3 0x1904321825308ae 0x187c493840101b2 0x1d4c40a89d9114e))) (q (q (w 0x24344108b0b094e 0x1f143f084950896 0x22a460082650762 0xbe428b43b18762) (w 0xec61d88c348897 0x12561d683ab0d01 0x15742d483bf1081 0xec613783b08abb)) (q (w 0x24aa454c5710a41 0xf7458c490d8ac2 0x276627d8bdc9257 0x2786146897f1015) (w 0x204a028c0510d59 0xa4c14687bf179a 0x9943fc882b112a 0x2f0459f4b0b8762))))) (q (q (q (q (w 0x87c58ccb070b3a 0x18f42db8b3f168f 0x1df433186670c76 0x1fe444a88771096) (w 0x20ac585889d04ca 0x2d1c4c54bc18762 0x212c3be828b1026 0x11ac22d87bf10ee)) (q (w 0x9943fc8bc108de 0x22544158b0b113a 0x2ef459f43b18762 0xe246194895960e) (w 0x190c251867e960f 0x11941de84d69617 0x2ef637b8308968f 0xc2a5e0c0470201))) (q (q (w 0x37c25388ef0fd6 0x1c5a002ca89000a 0x82429847eb8d7e 0x2f76146878691df) (w 0xec45f6c89f053e 0xa4c5be82dc97df 0x15962b2896a96fb 0x5d43d2829f05b9)) (q (w 0x8a413187c292d7 0xa7c6138bf585c2 0xa344b581751542 0x202a4b5cbef0526) (w 0xa4c14687b714ae 0x1e724b5c96b17de 0x2ffe45c8bef9716 0x236a600c3b112d6)))) (q (q (q (w 0x2d1c0ec859f009a 0x21cc54f8569146e 0x2a4c15382a9108e 0x303c5c5822902ea) (w 0xec44b58c0117de 0x2d1e14587bc953f 0x98c3fb4bef8186 0x2ffc1528b8b1803)) (q (w 0x25ae1d8896b153e 0x25aa54fc0c51781 0x1e724b5c67505ae 0x2f0616b83b1051a) (w 0x1bdc36981a50009 0x25944ba8a2d149e 0x2a7c15482a7054a 0x2a4c4398bef02ea))) (q (q (w 0x2e2c5e0828d02ea 0x1f6a002c67512d6 0xa344b5c7f704c6 0x165c582a5000a) (w 0x1e1c613817517e9 0xb5c1d8829f000a 0x1e745be80058cea 0xb5c33a83b11716)) (q (w 0x224a002c0051172 0x25d6146828b182a 0x299e41c8a670cf9 0xb7254fc1710d8d) (w 0x25d44054b7d948e 0x2a7459d4975853e 0x2734238845f05b6 0x219c60a828b1016)))))))) (q (q (q (q (q (q (q (w 0x1e5c4ba883b0eda 0x1416b86750762 0xa4c4ba8b7c9783 0x2f0444983b10f2e) (w 0x16002867505ae 0x25d6275854d1495 0x25c25becc110f85 0x117c3314971834a)) (q (w 0x2fbe1e8896e9783 0x2fd617582ef0a5d 0x2e25ffc2310ddd 0xaa05cc0e7022a) (w 0xae03481a90092 0x39e019803703ad 0x4560268053132d 0x75a259c7290965))) (q (q (w 0x27dc08a499780a6 0x143a07cc03301f2 0x15f2606c2e905de 0x57c4c2457d94f2) (w 0x15c3f583c6930b 0x2a7e0af8a9e981f 0x197a608c58d0a09 0x139260ac4710b62)) (q (w 0x12b424f888d0856 0x2b1459088db14c2 0x167c0ad816b02ae 0xe1c14587bd130e) (w 0x17b42f38811076e 0x154c11b85c914c6 0x1de442388730f3a 0x1a7400281510fb6)))) (q (q (q (w 0x161a1dbc67505ae 0x29e455c88cf17a2 0x298459982a9022a 0x179c2f68387146a) (w 0x4562e48553046e 0x1c1c0da8a9f05c1 0x17e432086430a62 0x17b42f38387022a)) (q (w 0x21cc2a982370b92 0x5443ed8779108e 0x45600284c9076e 0x1fda1dbc03317f5) (w 0xb6c15284ad84ca 0x5443ed82370f3a 0x70407c81d6958b 0x2cce2d489f90bde))) (q (q (w 0x17b42b789d30d81 0x3e407b885b13c6 0x225c27c857d00a6 0xb8452786e11666) (w 0x1de400284c91572 0x15a411b889910e6 0xb6c15282a9054e 0x5443ed8237158a)) (q (w 0x9a43fb4005822a 0x54444f879d054a 0xa944b540f9800a 0x30c07d411583a2) (w 0x45444f426982ce 0x160028151022b 0xb82153caf504a9 0x293e11d86c182d6))))) (q (q (q (q (w 0x1e1a562c28d0009 0x2b16562829f04ca 0x179c2f68387078d 0x2f462b481d69667) (w 0xcc01b8747046e 0x2b6e56d880e97f7 0x2b14152829f16f5 0xa4c3d24ac5800a)) (q (w 0x17fc1fa4c1b853e 0x2b16562889e87eb 0xb20e6c20f0399 0x18a45ef402d873e) (w 0xe7e314841e841f 0x1a1220fc62d17a9 0x1a4c55546858c56 0x121624584849557))) (q (q (w 0x278a4d9c62d1365 0x188c5f749e38072 0x22a627c88a897ab 0x26c202dc57300b5) (w 0x153450149b1885a 0x280e0e88ab08a9b 0x2e4a558c6471709 0x18c45df4b858c46)) (q (w 0x2b361778acc9727 0x2e9a58fc61d163d 0xc0c0154ba7874e 0xc0e24a89ca8057) (w 0x26c20c6c5f50319 0x18942a649b18ae6 0x272e2cf8ab08a9b 0x28ca015c0c10055)))) (q (q (q (w 0xf440c64a338c4a 0x1ac0f281fa831b 0x952558c3630b5e 0x4fe0a0813f124e) (w 0x2e362e681b31719 0x4e409e85fd04a9 0x2b1630a8ac4977f 0x28aa002c6150009)) (q (w 0x5c1ac4bdf834a 0xa340024bef801a 0x188457d89a4983f 0x8c44668ac495f7) (w 0x308622b898c958b 0x29fe3fe864514fd 0x307c5628c1b113d 0x1b9439b4ac5800a))) (q (q (w 0x307e30a80f89837 0x236a089c38f0225 0x12c0284c23887a 0x196c5ca83fe80a3) (w 0x94232cc60f0cb2 0x196e06a8afb185e 0x2bee21e83d70819 0x1bb25a8cb511349)) (q (w 0xd1a4e3c645138e 0x299a612c0390066 0x3545a84a678c42 0x15442a987ca96a3) (w 0x30ae278852e8aa3 0x1c3a595c4eb1655 0x1c2a616c5b70b46 0x116c6164c2f871e)))))) (q (q (q (q (q (w 0x108407684549863 0x30ce11e89a481db 0x424255892704f5 0x17245ff4c358c8a) (w 0x2c562538b14986f 0x30da61dc57515d9 0x307c44145498a92 0x3e607c887e983f)) (q (w 0x185407c88fd183d 0x3e45628c0681f3 0x2439e40f9853e 0x117c55e4c1f801e) (w 0x3e607c889e957b 0xfc261bc2930f65 0x24a261fc1230242 0x144a0efc24303be))) (q (q (w 0x18e44394c41959a 0x18f45e04a819502 0x310e23883b49783 0x95a2d8c5b10ccd) (w 0x199a0c8c5f30322 0xcfc1e345f38b5a 0x1d410685eb0bce 0x7dc011806c867f)) (q (w 0x1da446d402383f6 0xa2c565406d906e 0xa845e0859d1886 0x25a40b8815f02ce) (w 0x1c3c36180228ed3 0x8145e0859d1886 0x1ea43a185ad057e 0x9cc56287690516)))) (q (q (q (w 0xb640b8815f02ce 0x18dc49f402392d2 0x1b0e30c8b26840b 0xe9c11885ad0bd5) (w 0x236a011c023075a 0x16746218231156e 0x200c3a785eb9782 0xa8415187698ffa)) (q (w 0x2ada593c0230fbe 0x2c9a55bc8db1676 0x167455b4b279296 0x311e350868a988b) (w 0x32410a4c49893e 0x127c25f847b0122 0x1da210ac62d0d16 0x4ec4b447698046))) (q (q (w 0x2b6e2a78ada9897 0x2b6c626c5ad0bcd 0x115c50187c295b7 0x11ec079898d04c6) (w 0x310c3838721096a 0xb840ab8bc10b3a 0xfa40788adb1012 0x13243fe8803158a)) (q (w 0x312c3b4820d0402 0x2d523b4cb270046 0xb5c3b4880b1892 0x18b4011865d052e) (w 0x17aa3b4c94b164e 0x2b1442588770efa 0x1da4409829b053a 0x1f5a011c023158a))))) (q (q (q (q (w 0x81401145eb91f6 0x1b6431806c8047 0x2ada0c8c1910c09 0x11ea102c63d0c76) (w 0x2aba3b4c143028e 0x195c4084aaf8276 0x23343de4ab78c96 0x2444349828b0462)) (q (w 0x2b6e0118ab7052e 0x8c56d828d1119 0x8c286889295b7 0xb8256dc28d15b6) (w 0x14344054b2796f2 0x2b6c40888091226 0x2ade0118ab7052e 0x2ccc353805314f1))) (q (q (w 0x15a422b83eb0e0a 0x1c4413187db021e 0x5c416c8a9f0d8a 0x1a442e0896902ae) (w 0xfa407888930976 0x211c4398779052e 0x8c446862b0fee 0xa7414d82730a1a)) (q (w 0x224a56dcab70532 0x43c248c7bd0922 0x261c0ab816702ea 0x194c54182630fb6) (w 0x3c43fb8adb0caa 0xa64139802307d2 0x6c45144ab7956e 0x157c27b4adb833a)))) (q (q (q (w 0x2d5600a8bee89ef 0xfc25bcc50d0fe1 0xa4c5234c4987a6 0x2b144ac891312d2) (w 0x2c9a489cab7052e 0x244c14987b502ce 0x2d1a489c2d7156e 0xa6440880d504d2)) (q (w 0x216a55bc0230fee 0x15a412c4b278652 0x25ac0d58237130e 0x312e12380c904be) (w 0x9fa627c28b1021 0x192422286050326 0x2d2c3948243096a 0x64e36386b70b0e))) (q (q (w 0x64a0bdc17102f5 0x313c0118ac50536 0x1ef442388730ef2 0x11ec286817b0046) (w 0x18b43b48c4b04d2 0x8c14b8619156e 0xf9a0c9c91307a2 0x4c0cc8613089a)) (q (w 0xdfc5aa41cf839e 0xf9e4c887a28487 0xa6406a82691839 0x25a2134c29307ce) (w 0x98c0e743e7948e 0x13dc3dc41cf84be 0x90c3d08aab0462 0x98c0d5839f1322))))))) (q (q (q (q (q (q (w 0x11ec064825f039e 0x1a2c10a849f010a 0x10241f4869316de 0x2b144f3862d12b2) (w 0xa5c134829307ce 0x1fda042c9130326 0x141430941938532 0x8561e78a42839f)) (q (w 0x9a640582990fe1 0x2272222c44304fd 0x21456280231326 0x216264869e8047) (w 0x1d22011c023113d 0x1c9425a450584c6 0x2ebc48183f68b0f 0xb4a34fc56105fe))) (q (q (w 0x189c5a8414d829a 0xf8426080ec8ed3 0xb4e10c82d281db 0xcd2168c2d10989) (w 0x31021a7c421069e 0xfb6232845907da 0x13065b8864711b5 0x2bba08bc4c3022d)) (q (w 0x62c0f244c38846 0x8141c881fb03fa 0x16742d686670cc2 0x7ee1c2870a8317) (w 0xba44168b9d1085 0x29c0c2439185d6 0x240e4d38b288c8f 0x2232489c42313fd)))) (q (q (q (w 0x1f9445c499381aa 0x1f960ba82e1045e 0xa8454f86e70315 0x252c4b4815f113e) (w 0xb5c3f68b770317 0x220c419876510be 0x252c40349a78046 0x269e13189a693ff)) (q (w 0x81254eca9d16b1 0x14e42ec4205870a 0x1a1c30982cd0b26 0x12ec31586571222) (w 0x137c0a58646859b 0x12ec1ed88ed1226 0x864048414b8846 0x244434388b702a6))) (q (q (w 0xb340a5808d0ca6 0x18ac48284c311ae 0x108c25d83db11da 0x52e16b80f1011b) (w 0x3543658587081d 0x103a166c7b50f5e 0x35431e83d717a6 0xb32261c7b51596)) (q (w 0x130c1b085b71736 0x103a166c7430b3a 0x130e2fd863d096a 0x30b41eb843d081d) (w 0x1c9426186630cc2 0x7ba1ebc6cb0d6e 0x7be31f823d0532 0x130e11e82991349))))) (q (q (q (q (w 0x1d3c40182310315 0xa2c166418b8ffa 0x19d40f7818b044e 0x5c40af81670992) (w 0xa2c584866082e3 0x59c0b887a30b5a 0x52c0b8c85912d2 0xbb4208414b934e)) (q (w 0xeac209418b85d6 0x313a166c3d70752 0x2c9c0df43d78532 0x261427086e1085e) (w 0x229c10f823f093e 0xb6c3b489a504a2 0x59c3de848d07ae 0x1de4439896902ae))) (q (q (w 0x3c4046888d01aa 0x52c3fb89a705ae 0x25a41458a46811b 0x52c0ba880a8297) (w 0x23444f829912d2 0x221c06a82cc8297 0x20da11fc83b0eda 0x1f9417582ed115e)) (q (w 0xf5e0ba8a0d1526 0x8fa29cc2a30d51 0x14e4113817b07ae 0xa2c3d1423f8c36) (w 0x9cc15f81471176 0xf5e3f4874b0cea 0xf5c3ef8b091539 0x5d43f4874b0fc6)))) (q (q (q (w 0x22e446f821f045e 0x2340a58b7887af 0xa5c16c89f2811b 0x52c11382048297) (w 0x195c16d86610cce 0x1ea43a182310b5a 0x57c0f787af0f4a 0x18ac46b896902ce)) (q (w 0x1a8421184bb07b6 0x2364d3808d05ae 0x23433a8171047d 0x52e1eb87f0811b) (w 0x8c446b88cd0f45 0x52c0b883db0846 0xc0a046c9a7011a 0x21e20a5c3bb0786))) (q (q (w 0x155429941718276 0x288a0f7c6190652 0x110c61742058c7e 0x9e413d86630afe) (w 0x47211fc63f0cc2 0x10e2181c3df07ba 0xdf40e743d784ca 0x11520e7c4c5089e)) (q (w 0x164c348457f8caa 0x5412e86530c26 0x1c322c3c62d11ce 0x1cb4393875915d2) (w 0x73c2bf85868c8f 0xc5c31686470172 0x9942008439061e 0xdfc17841cf880a)))))) (q (q (q (q (q (w 0x161e202857f0b0e 0x14562d681a50a29 0x20a2323c9871049 0x14563238515130e) (w 0x14543c188350f89 0x1314227861309d2 0x73c4188587029e 0x2f6418b8353061e)) (q (w 0x1004202843905f2 0x18b4149812f0266 0x98c1328157051e 0x53e3298b1a8267) (w 0x2e604380b905e1 0x20a43fd89b51049 0x20a447c87fa86a7 0x18fc484880c8c8f))) (q (q (w 0x6944b546a98cc6 0x27b43ce4727848e 0x91c132896b0e5b 0x191c35487af9126) (w 0x123414784570516 0x2eac1d246478932 0x47c3238bdb0486 0x125c24384570c5a)) (q (w 0x20d650887da8c8f 0x1aa4449872d0fb5 0x1a1a396c3530d53 0x162c350868905a2) (w 0x1cb4168c62d0a46 0xfec121826304ca 0x191c308860f07b6 0x123424384970516)))) (q (q (q (w 0x18b414784570932 0x222447d888c87f7 0x1e52243c5f10c32 0x308a24bc88713da) (w 0x10440c5840f0752 0x6ac104825f0192 0x74c01982970276 0x76416d8097160e)) (q (w 0x158c1148987034a 0x1e644f688908317 0x62e24b818b0be3 0x1f0c3ed863f0bd5) (w 0x62c2ce87ae8bd7 0xd4c24385eb0d52 0x98c147828b0317 0x98c0c5448784ca))) (q (q (w 0xf3c243418b84ca 0x181c34844878c5a 0x474121800f0b26 0x472323c62d098a) (w 0x47632a8653002a 0x1aa600c89ed0e79 0x164c0548bcb0d21 0x184c26282430c8e)) (q (w 0x18b4098811d0232 0x82427b880c8b27 0xb6409d89e31532 0x127c20985151422) (w 0x53c06480930b0e 0x73c47380710a4e 0x125c3548593026a 0x98c09983530bd6))))) (q (q (q (q (w 0xd541a8833705f2 0xc3c0c585ff0bea 0x10142008439062e 0x18b4132848707f6) (w 0x28442f54071851e 0x66412f8353052e 0x4c5f380ef0c26 0x10e4187826300e2)) (q (w 0x121c1fd84050802 0x4e147862d04ca 0x184c08b85030485 0x1c631680b917ce) (w 0xc3c038828b0025 0x10142008439062e 0x4e13283fb090e 0x2ecc0e981a50be1))) (q (q (w 0x2f7c40c40718bd6 0x2e641287c50f12 0x8c41a9407180e2 0x3a412f81ab00e2) (w 0x98c14789e70ece 0xf6c200842504ca 0x1e0c45c87d4822f 0x86c05441339422)) (q (w 0x2e430388e7025e 0x97409987550e72 0x1841ca8117052e 0x18b41478675064a) (w 0x1094016826504c6 0xa2c1fd84050802 0x311a05cc01307b6 0x4d40758415023a)))) (q (q (q (w 0xb840d5815704be 0xa5c316822900e2 0xc742f583530266 0x994131828f0172) (w 0x10142008425005a 0x4c1ed828b07f6 0x97c4ae81348173 0x1c417081ab02ae)) (q (w 0xd4c09982970452 0x2c19283710bd6 0x1094016828b0172 0x4c1ed84050802) (w 0x98c1fd862d051e 0x16cc4a3401384ca 0x158c038c1a5005b 0x252c40687c30173))) (q (q (w 0xbe447b40eb84c6 0x8a4515885b1372 0x1f6c3ce85630e4e 0x98c1a980eb112e) (w 0xa2c147801304ca 0x20c031802e8027 0x1a42075c3030262 0x45e2ea839f09b6)) (q (w 0x4d4017818100c5 0x3408b8576823b 0x26e4075811d1312 0xa2c13282630c5a) (w 0xfec20383dd0c1e 0x45e30883210a42 0xd5c1218989005d 0x1484316843905a2)))))))))) (q (q (w 0x1bc08e412f8642 0x26e408b80eb0c0e 0xd641908407025e 0x183c1ed83df07ba) (w 0xfec316828f0c22 0x3ae145826504c6 0x15fc07484b907ad 0xbc45ca811911ce)) (w 0x10045ed83150642 0xfec31680eb080a 0x1d3 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,138546988621889),(3,14942159955973048942596),(6,128657491853445),(9,9408974510056589942941),(10,128657491853459),(11,128657491853475),(12,1008895386771816544),(15,468400752277372933),(17,5704785945),(21,454903696485195781),(22,68726456885284),(40,1582208708279871308746537518120969),(42,9740061028098951421956),(43,9740205143287027277828),(44,9740205152083120300036),(45,69823436044571310682349701),(46,905319193217540233),(48,900812294652502148),(49,900812294652559497),(54,529870376669163829950157144080),(56,68726456885289),(63,14942214005766452543494),(66,141304291393633),(70,631425589077555681727701385241),(71,1139539363216588858),(72,95668115996806),(78,53332622581777),(91,117658147291287),(92,8389435433),(101,382823562593116179),(109,10256632915856673923090),(110,10256777031044749778962),(111,10256777044239291965458),(114,8191327264457341984921),(115,57177826205703),(116,631425590811747814932351262854),(118,5172633493307874108342654270357656),(119,963857191877664914),(124,1026937271796375576),(130,9224362949183414198299),(135,66498742336053757865033852),(137,1360493835676446601806320211010271904629227538),(138,1135000023353753665),(155,549474892626935839),(158,572024230804463647),(159,4686004453566807531547),(165,21103887980272460892195515005181083654),(166,7084410014100092207265),(168,1040509),(184,34636696854536),(185,436871705521209361),(187,69823350890537),(189,4362280977),(198,1159778962943530988709957474658654256957014020),(200,36876591299172994652594198),(201,9297978736455878959163),(202,19607695129203419520865495694713159684),(207,468404601037856803),(214,973052306676266550019525984292),(222,10846928735012546469922),(223,10847144907794660253730),(224,10847144912193109418018),(230,100067035119783),(237,124255955345451),(239,69823149596707),(241,57177356419080),(247,463924643527991334),(252,147019596748406151595960239036282521747460),(253,2150173130585465956271489454456860),(258,2535494342074613157980039253737478),(263,1148547113099509926),(266,950312853393612825),(275,4362526767),(282,53330676359185),(287,2535538910334321797260562628231196),(289,1126035162478100684),(296,34088551759894),(300,31433842382079912317231127),(308,8264979114614571147327),(320,139101106339868),(339,973056536625236998775969464324),(348,1582186424452580546205703156662278),(350,1053962173800874068),(351,2555776747748960717202868393869318),(356,1040434330542137494),(358,171523084509149168911066581187475563216902),(360,2843688058981652558097304898796195405897400503),(361,8818408463377465000094),(376,887298196832829572),(377,1126035161941205139),(378,950348591616016516),(379,1022406185653944452),(385,959382731590189211),(388,11953868503918762827780),(389,11953940561512800755716),(390,11953940565911115702276),(393,1148524020670529670),(401,8560320698774942449796),(402,1026932878649892996),(405,179226167279687),(406,179227241021511),(407,179227241136199),(409,14362935495),(410,15436677319),(415,831928350939022313381222023215),(423,74357535124988017411506326),(428,9224480011433349791876),(429,5213210687382430502809668093681798),(436,138551418126390),(437,14942340130748496445506),(438,1139539363417989148),(439,923326993851793540),(441,1135036313546424476),(442,436900847075696665),(443,14832083066),(444,986377388634980484),(445,1058434982672908420),(447,128657491853447),(456,126457259761731),(463,1153061708111863998),(466,1053963823134769180),(471,114912656949392),(472,1144037463540572278),(473,160626238498417080042890779954383341879300),(474,8389361741),(475,237708063293524588113074257929),(480,436899746289295377),(483,12396644407632368042000),(486,252561531298705554139634515972),(498,1126035161941237907),(499,123155771826201),(501,468400752277266437),(502,141574248110181199457729880137267545161732),(506,445906946349367316),(508,1044961022195704019),(509,1148539415310033053),(524,999917878962077846),(525,1040457421293019305),(527,1148520721598955670),(546,4501424438782214946858),(547,8052374124127189899089050991738886),(548,9076793500193768792262),(549,887268507200036900),(558,572010485097168925),(573,51682885672982),(578,1139539363417989216),(584,9298154421375527026716),(586,8523472958),(590,1153061708313116862),(598,138548733771830),(599,8032096675049588280127517135863814),(601,15052975561944064507934),(602,12913288357932669026334),(603,12913288357382577635358),(608,674378862676382458495548414253372630843432519062249406470),(609,391848905669009433),(610,1008928926708973726),(611,1144037465621479582),(614,414379000178384901),(622,8523395679382683590806),(634,129757741613219),(635,55528558764070),(642,12282028072),(644,564532698138107373520033136656),(645,8523358267),(646,6510092313),(654,1062977070777917636),(658,1062977070777999565),(661,4353697344013394501654),(668,35737819144217),(671,1071984270166769830),(673,14610384315710249123869),(676,69825901404225),(678,495452590638030889),(680,109962437927015),(686,55531847360577),(690,3726656680789190975524),(702,727940178934492593807220350984),(704,4501537039771236974642),(708,4686022493257574662186),(717,807172572763133262769930436646),(718,1024107),(720,8389484645),(728,68726255485005),(739,125909315944527),(743,10256772556582583205911),(744,4686022498755132506159),(745,13503584176538450182190),(748,131407344877742),(749,139654017663150),(761,1024092),(783,572024229395619902),(812,9261296970277639069883),(813,574474000999981850562608422937),(818,4612172464368527310884),(832,69826371108926),(833,184663529318678545),(834,1148548761561784510),(838,126457260343401),(839,973066512181728217532037382148),(847,77380587633793002098991124),(849,14351864145614343290884),(850,14905536726140376105006),(851,14499438098204019703812),(853,14647012050793696116740),(854,1582191373794258791636246970105860),(855,160627567726412864958653021312499385942020),(856,14794766178158820032578),(857,14610172612439680614406),(858,15089733908562725355524),(859,15089787958356128956422),(862,3252489),(863,3350793),(864,35737349365777),(865,51682885673030),(866,14351918195407746891782),(867,14462598659850004201478),(868,14499618279578013556770),(869,14794640053176776130566),(870,3187039),(871,1315893708236805254329856215789287278739849222),(873,3252503),(875,3219739),(876,166075907614470545595699802427335911899159),(877,46734747738132),(879,60480388137001),(880,3252519),(882,3350823),(883,3219755),(886,69822948237334),(887,60480119676976),(888,89070240825423),(890,3219781),(891,3252549),(892,3318085),(895,3252551),(896,3285319),(898,50583239335955),(899,14499618272979467206722),(900,14610298737421724516418),(901,2150173130585465956269840052797468),(902,756693807639068712),(903,15053020595190753755202),(908,6979969072),(911,1144003375592931454),(917,729668911339962396),(919,2150187987981889525463080228667396),(921,963859390498111574),(924,864780198695960640),(925,819744202422255670),(926,729666712316706840),(930,954852191243370580),(936,837765198806908986),(940,1134996176338190460),(943,53332488200209),(945,423386199433338905),(947,8117526748223073468548),(948,391851654649405465),(951,7822284248205931012137),(953,53836208575439373411277148594419032068),(955,130306423800013),(966,1126035162545299666),(981,67103352950441143751065734),(984,1053962173263609884),(996,1148547663124029610),(999,495453136836763657),(1010,309514329150460072294183280646),(1013,2760969),(1023,837758600931737658),(1026,1031445275444158665),(1035,138003475005653),(1038,1031443076219551877),(1047,486444291670220836),(1048,1148547113166889158),(1050,1134999473396129854),(1052,69822948237350),(1054,57181383295024),(1056,59380607877185),(1058,3763523139640452431888),(1060,468404600568045576),(1062,141570425950844523368600430870808229904388),(1064,1031445275377049801),(1067,15302459497),(1072,9335007334242661654569),(1074,68726725124125),(1076,8389238813),(1078,1108009768114151634),(1080,866596112242180292797012377630),(1082,9335106465120168443968),(1086,9335047913369357680668),(1093,15436791927),(1098,2150175605558407404426254113759238),(1103,532542),(1104,8449599696438547857609),(1105,436899197472735261),(1106,53331481591837),(1107,423386197889835030),(1108,127008962543785),(1109,468430992672481327),(1110,4353823461296977666073),(1111,391858252256043033),(1112,4058752127206357917737),(1113,8389492795),(1114,2150158270771006118228631549427716),(1115,864796144299327633),(1116,53330676531225),(1118,4058752127205888016406),(1119,193140408490553001469529890820),(1120,68725181472797),(1121,15905824890),(1122,9076798002144061595846),(1123,35667370430758769427669033),(1124,9076798002144061595798),(1125,1004372544080232558),(1126,35737349365785),(1127,35736879603737),(1128,572010485164728352),(1129,9076870067985375895718),(1130,1139545960823275707),(1131,1013428677710069917),(1132,12950091770787864870978),(1133,2150158270771006118235229424582662),(1134,4686022498754260066359),(1135,53330676416537),(1136,105563384447016),(1137,10268180520),(1138,1157564200911634496),(1140,954858789118541908),(1141,436895897662758932),(1142,9408839395470833500310),(1143,35667370430758769427734575),(1144,120960977666261),(1145,574469467638996418572978274436),(1146,1044961022799683785),(1148,8389361723),(1149,8389607525),(1150,8523849829),(1151,8523368657784919367830),(1152,1153061709319864540),(1153,609131486839735687722622853152),(1154,1108004270019068039),(1155,124809335472341),(1156,8389435484),(1157,896273505820680260),(1158,499958389288804420),(1159,9371810715761507786807),(1162,1062976521022054601),(1163,105563653374016),(1164,129757943210147),(1165,17614096571487847502423012084151386128),(1166,572016533284118608),(1167,8707908163813708046537),(1168,8389361715),(1169,9076798002144061079635),(1170,59380540940324),(1171,69825297104947),(1172,571991241496346666),(1173,139102919524565),(1174,572013781887410217),(1175,8523849836),(1176,486445940870610961),(1177,486445940870750225),(1178,1744450650320982405170890815881220),(1179,9408884439714182324393),(1180,14352044320389790793794),(1181,69823350890544),(1182,1044961022799683717),(1183,1024122),(1184,127008962683081),(1185,139102919499972),(1186,56631627276329),(1188,64874877435911),(1189,1024059),(1190,463904850171019305),(1191,1040457422434017446),(1192,53331616079897),(1193,436889300727308313),(1194,554002134774620196),(1195,1044961022799585413),(1196,16980598910),(1197,328785314464317460),(1199,531457195314110505),(1200,129757876101321),(1201,1062976521022226601),(1202,328785314934104084),(1203,3578997135614385790996),(1204,532512),(1205,138546787041320),(1206,3837377677627759034388),(1207,4353895523839958990921),(1208,6913040425),(1209,3726679198787327729689),(1210,59380540940329),(1211,486444290798067748),(1212,35738288889881),(1213,292766415063326745),(1214,76772397923216651433992221),(1215,4362559543),(1216,53332488560672),(1217,463906499706937385),(1218,119686534126683053747281926),(1219,4362412064),(1220,125909249663117),(1221,35738087776304),(1222,50583374045204),(1223,53330676416541),(1224,4362313753),(1225,9298122851643283415063),(1226,139654956515454),(1227,3837251556495415623705),(1228,53330676359197),(1229,139654956302400),(1230,69825901404230),(1231,6510092317),(1232,3579060193705750372372),(1233,436899746758762521),(1234,391847256133091353),(1235,1135023665671839769),(1236,125909248876613),(1237,468427692459982856),(1238,1582191373794443236556237485244420),(1239,67626139820052),(1240,8523364146487770816665),(1241,1148542163887808695),(1242,8389435451),(1243,3837359656632314044433),(1244,1013427027637207197),(1245,990910129817403593),(1246,120960709206217),(1247,1112510068736827588),(1248,75566497657927564705153178),(1249,68727664812061),(1250,68725986779165),(1251,35893517124252781412683819985146437687),(1252,391843405828882440),(1253,58830785101883),(1254,8523849820),(1255,59380607877161),(1256,486445940870815792),(1257,531472590490353686),(1258,67626139820100),(1259,68725651447876),(1260,139103993372868),(1261,35666521781434042695475239),(1262,8523395679932774949014),(1263,1947304454500553425822304321011718),(1264,1139533857470029879),(1265,3763460089245669244944),(1266,69827377856604),(1267,104465886666878),(1268,125905491247267),(1269,563017030879158357),(1270,53330676359193),(1271,3837386668332527419400),(1272,4353823444802960932889),(1274,1744450644276205706123557501714436),(1275,46734680629268),(1276,486445941138989091),(1277,1582191373794258791633498526580740),(1278,8781695141208057897161),(1279,116560715817044),(1280,68725651447828),(1281,8117522257818525302825),(1282,12961311744026692613809543955792052228),(1283,382846103252606981),(1284,69827377766429),(1285,1053962173263855674),(1286,6510207008),(1287,2576059158259343650326785458044932),(1288,4362584105),(1289,130299107868720),(1290,4353931535042644164655),(1291,14955397168716223824771814654413422596),(1292,262472608100405034160608231430),(1293,468416697343705096),(1294,55531042054180),(1295,1053962173263904832),(1296,3837377677625947004933),(1298,468396903650959368),(1299,486411302160539665),(1300,463903199762612259),(1301,328789163828871193),(1302,436871705521192977),(1303,2576128492272046993798200480104454),(1304,463926291654434857),(1305,67103352950386161659338793),(1306,69827176489022),(1307,172881389083390622154782520503118493630470),(1308,2576128492272047016320048250077190),(1309,69823350923312),(1310,131398888128560),(1311,69825901060151),(1312,572010484828954679),(1313,436895898602283033),(1314,1053962173263822902),(1316,131407546204334),(1317,486445941139456041),(1318,572010484829003835),(1319,4362313745),(1320,7248609359),(1321,436896998315237401),(1322,100063477383175),(1323,571992890763616281),(1324,572010485097603098),(1325,572022027821768727),(1326,53332421550100),(1327,58830852235300),(1328,69827176489054),(1329,69825901109307),(1330,1053962173263708200),(1331,4990047236500343923828955613192247),(1332,5704802324),(1333,105784551419031454325391380),(1334,58830852235305),(1335,6174711875),(1336,21103969149527676949783973099494047750),(1337,69826907693103),(1338,954848888547188761),(1339,6510313551),(1340,468400752277348360),(1341,572022030372134943),(1342,436871705521168396),(1343,837769594772832323),(1344,138546988892239),(1345,1135035763589218428),(1346,1947304459941199242945950717706246),(1347,16979066908),(1348,136127071398036826470888273034426607255556),(1349,25692736069540179337207812),(1350,69823915659915026832359586),(1351,1126035162142490787),(1352,52232909922324),(1353,2147688455),(1354,4353900032386247475235),(1355,2190757757739575665019350268755984),(1356,35738087710761),(1357,68727664771149),(1359,118477608307068424572575750),(1360,53330676531229),(1361,69823350923305),(1362,68727664713805),(1363,572024230805069886),(1364,139098421985304),(1366,3837251568591855493145),(1367,34636696854548),(1368,90067814621112394540400669),(1369,139100703686714),(1370,5354813648654648176182131672875017),(1372,35736879570961),(1373,628911625031406149845175746576),(1374,68725584339012),(1375,4686022498755333808183),(1376,8389582956),(1377,68727664812117),(1378,8523522113),(1379,4501537032622733451283),(1380,257510570782376071020819980296),(1381,386269332112014665571836854288),(1382,250093812170447533423001124868),(1383,35667149065317487313469462),(1384,531457195313979417),(1385,486447590608248900),(1386,148635831811342344),(1387,499956736397221924),(1388,53332488216599),(1389,56628808589347),(1390,68725181227028),(1391,69827377668125),(1392,119686534117683002794442758),(1393,572013781484757033),(1394,3984965149814021595204),(1395,262469585527588075253608267780),(1397,106115354804252),(1398,1044961022128595145),(1400,391847256132993049),(1401,9777152703221035737092),(1402,14499438109751106387972),(1403,1764762774112797123438590556241924),(1404,207996898847158477818741964804),(1405,531475889428029510),(1406,184665178854596613),(1407,38387305919409498479984711),(1408,3837377684775725506565),(1409,215510050996295),(1410,212947450041573385342862540804),(1412,1135009372893569078),(1413,572022030372397118),(1414,135805525623013),(1415,141574580437425411345925012702853777719300),(1416,495449290224042025),(1417,35667370430758769427931209),(1418,4685909891718998056985),(1419,572022031244836955),(1420,20771155050723648655206415468081823750),(1422,4058752127208035762198),(1423,572014334193680422),(1424,2576170576490284032236265043787782),(1425,21103583761458660083450233115375697926),(1426,990910679707459780),(1428,53332622778400),(1429,887268507200053349),(1430,68726725304412),(1431,463918595744276488),(1432,10256632915856673923093),(1433,101553827599752209413570576),(1434,563003286043729945),(1435,314470320990737138909272211462),(1436,563009334029361220),(1437,2535524053240387856300673834663942),(1438,2150175607069896720337866078683142),(1439,17614238560734473457059873699916021766),(1440,8389353501),(1441,8389402715),(1442,135804183290052),(1443,138551015473180),(1444,9445881522747860492493),(1446,973046562987099060803037364230),(1447,3800421139085892444185),(1449,1582191373794627758048966672064521),(1451,3800421132487614578713),(1453,14462814860124271362078),(1454,53332622319625),(1455,59380607361033),(1456,2150185509078721673959301611405318),(1457,572010485097562141),(1458,4686004476659773489190),(1459,53332622934089),(1460,486445941139071012),(1461,3984965149813551693844),(1462,572024229194113079),(1465,7951019038277249810684646955024390),(1466,8634058123378244501636),(1467,116561118134321),(1469,139100435202102),(1470,92362869375004),(1471,124809335447748),(1472,4538430524070096846886),(1473,14832083052),(1474,495452589698654230),(1475,9445881518896750977135),(1476,572025880072536158),(1477,69827377766485),(1478,4686004453566807662633),(1479,60480119676975),(1480,60480387555345),(1481,1126026915805282487),(1482,1053968221517553861),(1483,15905824860),(1484,3800421132487614603289),(1487,1031443076219551945),(1488,140204578537530),(1489,3837359656632313913361),(1490,1067482317055287450),(1491,237708969987889299084955287558),(1492,68726725288013),(1494,572024230804963375),(1495,3984965149813551734804),(1496,486444290798067732),(1498,572025878663061566),(1499,14462679743887837822992),(1500,54429986775078),(1501,531454995149824019),(1502,14647093138680357363716),(1503,4686004453566807547935),(1504,8389353557),(1505,4353679326865300561939),(1506,463904850170945558),(1507,123616244075262640916799494),(1508,12818325552),(1510,436884901942714397),(1511,3837386664484639416328),(1512,26391030841352),(1514,463922444504834121),(1515,3837341646082565283910),(1517,1148553160682152146),(1518,139098421936152),(1519,454903697760395289),(1520,1153061699789250623),(1521,75566940555442764249710789),(1522,9408970009756571443397),(1524,1139545961427427538),(1525,119686534126683053747314694),(1526,1139494277131804696),(1527,75566940577960761782059142),(1528,12818325545),(1529,2535494342074613157971241952583686),(1530,531485236149411907),(1531,64877494984711),(1532,7379400247656378327068),(1533,11274821639),(1534,963840147165290563),(1535,60480119676993),(1536,138549807513654),(1537,3837386685926861209608),(1538,139103656788026),(1539,139102448681018),(1540,126456387567718),(1541,237708063994631467303230963718),(1542,59380608049219),(1543,237708971094869580593655521284),(1544,1067479570826682530),(1545,4353854987594686259231),(1546,563017030409297997),(1547,950324398870159430),(1548,9224444023324234522794),(1549,3006759),(1550,139098690371612),(1551,89070643503128),(1552,121501874036756),(1554,57179973951495),(1555,837769594772398143),(1556,837769594772398121),(1557,4353927056185317187654),(1558,15053106174029839581250),(1560,123315045777656295147028546),(1561,391847256401567769),(1562,4685909877974901186589),(1563,139102448680988),(1564,139101106339898),(1565,1031443076219478185),(1566,4161200135),(1567,382851050518061083),(1569,8389304397),(1570,20771013044145257318815118404299726854),(1572,50583642480660),(1574,68726859563056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2482633,get4 s2482633 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2482633 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14144f38bf10ea9 0xa3c009867501d2 0x3ae0298c0281d3 0x1f6c3ce888d10b6) (w 0xccc1078576822f 0xf6c48c84f5062a 0x7ac329878d0b22 0x18b4167825b0336)) (q (w 0x3a427e828b04c6 0x2f9430941198026 0x7aa08ec40517b6 0x66c10785450426) (w 0x18b44a081c90666 0x22c262412f89fa 0x1a84344868b1492 0x148c29085771372))) (q (q (w 0x183c131828f172a 0xfec08e83dd07b6 0x26e416841318c5a 0x15dc2904133862a) (w 0x20040f7880e829f 0x19842fc863f1012 0x60408b88988303 0x16642c8819b0356)) (q (w 0x53c17c85770a3e 0x4bc09881330d1a 0x47430783db07ba 0xa2c07484fd0232) (w 0xfec316828f0026 0xa4c009c26504c6 0x45e14c8a1081d3 0x1f6a08cc7f71022)))) (q (q (q (w 0x4c63e1812f9296 0x4ce41281a50f89 0x2aec123808d0f8d 0x16dc0a382bf188a) (w 0x199c2ce8b35141a 0x197454989c51682 0x261c100846f139a 0x53e46f822f02ea)) (q (w 0x19ec34082011641 0x62e11684f68303 0x103c20680d913c5 0xdc41be85bc8333) (w 0x9e4103867c839f 0x8440f342078562 0x30c4d041e78506 0x84e5bf85228423))) (q (q (w 0xb6c16e815b1675 0x170c615421b9682 0xa0e145878084bb 0x179c2f785cb174d) (w 0x9ec0a0867e8563 0x6ac0ed41418566 0x76e11e825304f2 0x184a167cac50f25)) (q (w 0x24ba168c62f07b6 0x185433e82db0bbe 0xc7614f82d98c72 0x236a1a8c6f70e29) (w 0x1e9a1a9c239044a 0x2f8420943558516 0xd5e06a8769163a 0xeca1b8c559132d))))) (q (q (q (q (w 0x1bf21cac23d15a2 0x278c196804d169a 0x6bc0db81b3028e 0x10443b18257134a) (w 0x18121d9c0d507a2 0x191455f43d78c7e 0x105615789c687f7 0x14d2243c23903ad)) (q (w 0x145a24bc5cb036a 0xe362da81fd071a 0xffa262c60b0485 0x3400a82f105ea) (w 0x20921bfc37f002e 0xffe3e2882712ea 0x1f843e28945104d 0xc3c5ba44db904a))) (q (q (w 0x2cec360430f862e 0x16745a0886911b6 0xc5c151821a862f 0x37210dc22710d2) (w 0x37612b82530286 0x24a4084810b1409 0x17ca27ac64504f6 0x38420e44f788de)) (q (w 0x7842c440e187c6 0x68c45a45038c8a 0x2f043844505833a 0x258a28ac59d1886) (w 0x18b45c3457f89f2 0x16264a587fa8b0f 0xd5a2c8c8290516 0xd5e30b85550652)))) (q (q (q (w 0x103c20680cf0799 0x4ec10483b6879b 0x82616d81d303b2 0xede3318c310cc1) (w 0x7ea2c9c8491099 0x199c2f7863d099e 0x7ee2d6859d0cc2 0x2c422181230225)) (q (w 0x4dc16e86610cc6 0x8f430d825504f6 0x30d2058c63f0532 0x9943cd41138566) (w 0x2a8209bc0230247 0xaa4622414f829e 0x2d04497838f0402 0x59c4e682e105ba))) (q (q (w 0xc74407828b0f76 0x226c43788430eea 0x295c60242a9904e 0xacc14987ba8567) (w 0x209c44d82a91132 0x1ddc19241238246 0xa2c3dd42a9880a 0x994467879a8567)) (q (w 0x48c07487bb0fb2 0x2202074c263104e 0x3a641380e9026e 0x2262091c5b31671) (w 0x4de4a580e90522 0x3a409b8287101d 0x4de23489a281d3 0x2e3a18ec15d09a5)))))) (q (q (q (q (q (w 0x11d42f943258b9a 0x12dc15a85d08887 0x1bcc36686c51272 0x34401083830616) (w 0x134c09b83410136 0x3ec4758a5d135e 0x11a430d80c30202 0xa1c459880e826f)) (q (w 0x174614888990b5a 0x17ae068815901f5 0x2e322f8c64511b9 0x8b41f545f5856a) (w 0x191e2d689ce8c0f 0x116e31e845b0cbd 0x3a43fa897f101d 0xacc33fc5d1104e))) (q (q (w 0x21bc42187750436 0x174441380e90fea 0xace0fd898681d3 0x30222e8c22717e5) (w 0x2bb2074c67f01d2 0x109c200467f8866 0x6042f3468d87b6 0x11a418e46a1966e)) (q (w 0x82610482e0863b 0x1d32354cc1b0ba5 0x18e453046c184c2 0x3a414684a70ef6) (w 0x1d4420f877f0c62 0xfc04380810112 0x240078019007a 0x1d34319876b0022)))) (q (q (q (w 0x1b361328740883f 0x2400788cf0e55 0xbe407547278022 0x235c21784050eba) (w 0x1d242ab8727091a 0x1ce401188e904c6 0x2040088009001e 0x3a43058089010e)) (q (w 0x18cc3b586cd0c62 0x3ae3a6841f04c2 0x307a20fcac50e89 0x1caa366c01112f2) (w 0x1ce414b86cd0516 0x3c004825f0582 0x99401e803f0022 0x21c040875101d6))) (q (q (w 0x1d32075c74d0112 0x25e439542c184ca 0x97c14b82d50026 0xb0460f802311d2) (w 0x2401e800f05ae 0x21c040803f0022 0x3ac139874d0112 0x4c36087548027)) (q (w 0x1cac14b89788027 0xf460f829304be 0x4c39c874d007e 0x9940088009001e) (w 0x1d22009c6c10e9a 0x1ce414f82631422 0x1dfc008800f0012 0x3ac009862d0d82))))) (q (q (q (q (w 0xc410d40138e9a 0x1d2201fc7570ec2 0x9b40ab8739130e 0xf4007826f0206) (w 0xee01d80110012 0x3ae20783cf0801 0x1ffc3bd89c50e55 0x3c1438291051e)) (q (w 0x6412fc0110012 0xb060088009001e 0x97e0ba825f0ea9 0xb5649280290a1d) (w 0x1dea360c55b0bd9 0x97c00c46cd8522 0x307c004800f0022 0x14c4f7425f8022))) (q (q (w 0x1cac0a7877a8e4f 0xa643a8828b051a 0x44004800f05ba 0x4c04480870102) (w 0x1ce412f8c1f0032 0xb04008800f0012 0x1ffc058877a84bf 0x5bc395828b0526)) (q (w 0x1d841378749130e 0x6439c825f0eae 0xb040088009001e 0x2640ea40198026) (w 0xa343a8409983a6 0x2844137874882df 0xa3412fc7ff0532 0x4c0088009001e)))) (q (q (q (w 0xb0401f877a8583 0xfe00980230e82 0xfc395828b04bd 0x2400780230e82) (w 0x1caa01fc0130022 0xa3c3ff877b1182 0xfc3aa82870522 0xfe0088009001e)) (q (w 0x1dea12fc2870ea1 0x2db431c864502de 0xf420c849f0026 0x2414315877f0082) (w 0xfc474842307b6 0x640408089010e 0x1d542f8825e82df 0x18ac24f877f02de))) (q (q (w 0xf6c21189050832 0x4c30d8041007a 0x21c01f88e90032 0x24fa01ec0810112) (w 0x35430d840f0bf6 0x4c008826d183e 0x2362020c03d0ed6 0x2d0433184b508ee)) (q (w 0x1bb431f8ad10b3a 0xa1c14787ff0e56 0x1d840088009001e 0x3fa0b7c0130eae) (w 0x5bc0204127824e 0x307c06a84c90c36 0x4400c875504da 0x1b3401e876b0026))))))) (q (q (q (q (q (q (w 0xa9416640418eaa 0x59c113817b05ba 0x1dec14585390e56 0x3542618751051a) (w 0xc40088009001e 0x21c00c84c90eae 0xf43b580810112 0x26009861b0082)) (q (w 0x243a084310075 0x21c01f88e90032 0x18d2004c0810112 0x149c2bb400f8a4e) (w 0x4e29383348023 0x3a200cc4f901d1 0x14ec074403189fe 0xf62a080e88077))) (q (q (w 0x3a201fc53d01d1 0x151407440418a7e 0x21e29385d88103 0x3a2044c56f01d1) (w 0x15cc074416f8c62 0x97e2b880e882f7 0x3a2160c62f01d1 0x71c07442cd8c52)) (q (w 0xcd628080e8838f 0x3a225ac5d501d1 0xcc407444f98bae 0x7260e480e88663) (w 0x3a20e1c1c301d1 0x71407444ff8a6e 0x72e0e580e8838b 0x3a2280c8ff01d1)))) (q (q (q (w 0x25040744537929e 0x14ee49b80e88a73 0x3a229ec83101d1 0x2584074453f8f92) (w 0x151648a80e88a83 0x3a22b7ca8d01d1 0x1374074457193fa 0x15ce4ee80e889bb)) (q (w 0x3a202dc05b01d1 0x2e4c07445779362 0x83e10780e88bab 0x3a21cfc39f01d1) (w 0x149c44545d791a6 0xd6e1ad80e88bb3 0x3a2314cbe901d1 0x22a407442c98592))) (q (q (w 0x106e20d80e88c5f 0x3a2318c5271821 0x299c07446358cb6 0xe4629383908cb7) (w 0xffa1a7c527069d 0x149c26d43ff8a4e 0xb4616880e889b7 0xdfa074c57f01d1)) (q (w 0x149e2648431090a 0x1c7c52684850ecd 0x23543ff83590c96 0x1d1417a82f706f6) (w 0x1d9a2bfc0090046 0x1d144e686cd88ae 0x1cae00487590046 0x2401186cd0e89))))) (q (q (q (q (w 0x1cec31988d48d9b 0x295c15287331416 0xdb40ba88b911a2 0xdec3668767090a) (w 0xbd417b836f06f2 0x2439580230e8a 0x18b45e6873a8c67 0x1d14242836d0afe)) (q (w 0xdb6004837b0046 0xdb4399862b06b1 0x1d9c04780090c96 0x1d141b7837906f6) (w 0x23e38f80090046 0x95c0db808d0e19 0xb3439980d51242 0x2e843ac8bef0c56))) (q (q (w 0x8c3a2876708ae 0x282c17a89b30e76 0xbdc1bd836f06f2 0x26cc39d861b0012) (w 0x23c38f82f505ee 0xdec1b783791416 0x115c47c408d8012 0x8c3a28767011a)) (q (w 0x23a046c0090c66 0x23604687590c66 0xde41bd8527083d 0x185433a83b106de) (w 0x2416b808d0e7a 0x23c1488738811f 0xdb6212841686b3 0xde6255813d09a5)))) (q (q (q (w 0x3f21d8c0351269 0x107e34180530b26 0x25da293c32b1529 0x11bc333457f834a) (w 0x18ce23386668b27 0xc4a048c0090121 0x243d543138012 0xdbe004836e8d9b)) (q (w 0xdea17ac00905e9 0x24479437b8012 0xbde00482f68e1b 0xd6a178c00905e1) (w 0x2420a435b8012 0x26004830e882b 0x2402187c0d50dd9 0x5bc309471f8b72))) (q (q (w 0x3f40b289ac8e57 0x1214200472d8202 0x1cce2128b24890b 0x224a39cc4250a01) (w 0x224a39dc3e70526 0x9943cb474193c2 0x1cee3a087f10e76 0x28423a0c2cd0c25)) (q (w 0x382134c26504d2 0xa4441140e18662 0x28d239dc8930e76 0x643094745855e) (w 0x2bb41fc84048e93 0xa1c40543f9862a 0xa2c134474d8c7e 0x9a63ea828f1046)))))) (q (q (q (q (q (w 0x20ec3b688690ba1 0x1fc43ea873b10ce 0x1d3433045d184ca 0x1cec2d6873b0e9b) (w 0x9a43db85d11046 0x8f41eb426984de 0x17462ba895687af 0x150c01484751779)) (q (w 0x143c288866710d2 0x150e2ad86610bf2 0x198431f828b1015 0x15a401182b28ea3) (w 0x1d4439d42b3845a 0xf9c3a688228ea3 0x16b41348797023e 0x1d443db42698e76))) (q (q (w 0x9a639d85ad04d2 0xf1a1f3c5c10101 0xd461c1830906a2 0x111c0eb804d0d65) (w 0x1cee15781da888f 0x17b232dc2af0cb5 0x155c1d683a7046e 0x125615284948e9b)) (q (w 0x2e223a8c2ff0685 0xd1a3aac3ab075a 0x29da3abc56d00a6 0xcc401e475d88ce) (w 0x193424247618582 0x3437844858c1e 0x1512378c017002a 0xe8429247678b76)))) (q (q (q (w 0x10be21782688743 0x9a2292c69904d1 0x1a4c13446978d2e 0x122e24582688d27) (w 0x9a2218c43104d1 0x123413444938926 0xf261e48268891b 0x9a2247c48f04d1)) (q (w 0x136413444898912 0x12ee25d826889b3 0x9a225cc4b904d1 0x12f413444bf897e) (w 0xf2e1e58268897b 0x9a221ac43504d1 0x10ac13444298852 0x108e21182688857))) (q (q (w 0x9a223fc47f04d1 0x120c13444818902 0x5fe0bf82688907 0x9a20bec17d04d1) (w 0x139c13441838306 0x137e26f826889cf 0x9a2270c4e104d1 0x139413444e389c6)) (q (w 0x131e26484c684d3 0x126a21cc4c90871 0x132434d449b8992 0x1396245887c8993) (w 0x17c2242c42f0909 0x18841fd45f18c42 0x38621680e087f7 0x25ba24bc553092d))))) (q (q (q (q (w 0x188409f46998c46 0x17d631085f4827f 0x2efa2acc5590e4d 0x19140a0469b8276) (w 0x81e32282068283 0x66219fc201067d 0x16942a141998c4e 0x4de0b481368a87)) (q (w 0x1302350ca510d41 0x25443c844c194a2 0x100a393c433085e 0x134424540098012) (w 0x10341e7840108ae 0x1c9c1d583a9074e 0x223b4c2911036 0x2619883db0a7a))) (q (q (w 0x2443186190ed1 0xa4440d87271256 0xea4361400990ee 0xeb45ff47698756) (w 0x1d9c435876b8ab6 0xcc41f0853d0de2 0x1ec03b876900da 0xd9c1b2835f00fa)) (q (w 0x206a3b6c2911036 0x6443582910ed6 0x217c3b6864b0c26 0x21aa004c8770012) (w 0x1b063e682370d82 0x206a3b5c76910c5 0x122a3b6c291158a 0x5544958401098e)))) (q (q (q (w 0xcc41ed841d118a 0x1db442f87270cea 0x1076148881b0012 0x25442458c170801) (w 0x1dd630a83ab0752 0x1e4424a82650fd1 0x1db442f87270eea 0x107443182911036)) (q (w 0x12543f440098012 0x206c166816f10ee 0x224360441d8522 0xe9c20e800902f6) (w 0x26148881b075a 0x10762b382310e31 0xea41d385610ea1 0x206c0118790892b))) (q (q (w 0xa4420e881a8d83 0x1b2004c009109e 0x1da442f441d8976 0x153c11885ec8e33) (w 0xa4440d83ad074e 0x29c26f40098012 0xcc41b640a789c2 0x1c9e30a867a86db)) (q (w 0x21cc1d583ad0c72 0x1d563aa88768ea3 0x1db60448019123d 0x153c29c8567109d) (w 0x1dd42ad886a8eeb 0xe9c2d685e48eeb 0x1dd40048873075a 0x186420e88768eeb)))))))) (q (q (q (q (q (q (q (w 0x1f403d80770c2a 0x10761b3836506be 0x171c1a189a90bc9 0x171e1d683a9074e) (w 0x1d5643984bb0ea9 0xe9c2d2855b0bc9 0x1dee0048873075a 0x1d7442f477f90d6)) (q (w 0x1e3600488730eea 0x14242e3c5670b8d 0x1f403d8077092a 0x217c1b3836506be) (w 0x39436044958eea 0x217c214841d0d2e 0x1fa430a88770eea 0x186403683310c36))) (q (q (w 0x1f403d835f06ca 0x1d7430b836700ee 0x24439877510be 0x1e42072c495109e) (w 0x1dd442f802304ca 0xf841ce8016883b 0x105c2b7851f0a42 0xd6c04480190a7a)) (q (w 0x1f321adc62b0662 0xd6c51986c184de 0x10d43bd8509075a 0x1b425d80230f22) (w 0xd943ba885f0ed2 0x1dc03e807b06be 0x1a7420e87e906ce 0x2424a884f0f1a)))) (q (q (q (w 0x2a0443b435b9036 0x1e341ad8697083b 0x1342072c00901ca 0x1741ae83cb08ce) (w 0xe9c2b980e30122 0x21cc3ba885f0756 0x38e21683310012 0x24402e83cb06b9)) (q (w 0x38c3c6842d097a 0x14dc00c8571042e 0x1c6202ec0890662 0x17443180e38eea) (w 0xf8418886f080bb 0x12ec2cc84170a3a 0x15a43ae85e50852 0x21cc1d683a70a7a))) (q (q (w 0x1dd442f80890012 0x38c03683310582 0x1f403d835f06ca 0x21da1adc36700ee) (w 0xd6e004835b0ea2 0xd7630d80091501 0xf8c17a805b0de1 0x14f425d841707c2)) (q (w 0x1e34214835d10ee 0x14dc13381c30fd2 0x38c03682c10662 0xd7c03e807b00ee) (w 0x206c044836706ca 0x217c02e87910046 0x16e1ad87cd0eea 0x1dfc02d85c7109d))))) (q (q (q (q (w 0xa3c4608aca80b7 0x1f403d835f06ca 0xa1c401836700ee 0x24439877510be) (w 0x1743a6881a80bb 0x60c134405d80b6 0x98c3e6406d8796 0xddc26f405d80ba)) (q (w 0x194c32a86f10792 0x21dc315868b0c6e 0x1fa4004887306ba 0x1de072842900ba) (w 0x1ee2ab81b70a69 0x1b403b83130839 0x16c30b80e50012 0x1b043c8406d8852))) (q (q (w 0x206c3ba885f0046 0x1743f4807b00da 0x16c30b83ad0752 0x17424a884e80bb) (w 0x16c30b80090eaa 0x1e343ba885f0ed6 0x1c1c195825c8013 0x2439187210dfe)) (q (w 0x1144229861280b7 0x1b6226886c80bb 0x1de300824d0a65 0x23a03dc66b0a45) (w 0x287c00a8017001a 0x23e1168a2a80fb 0x19343068b9500f5 0x341ac407b8c9e)))) (q (q (q (w 0x193c3268015002e 0x233c3c940e392b2 0x1f82072c81f0f66 0x30c4b2424d8e8a) (w 0x1f1454388190f12 0x1f42189c291158a 0x43c0ab831301ca 0x39614982910cba)) (q (w 0xc4e403876f0fa1 0x9e4055810d142d 0x281c1b781df04f6 0x1f84157823d03b6) (w 0x20643a988150ff6 0x185456287c5150e 0xc4c00482910702 0x18dc14880e504ca))) (q (q (w 0xc444ac807b0ca2 0x16ec291839b063e 0x1fea072c0e30c1a 0x29d416741db849a) (w 0x98c13781db158a 0xa4414980e501d2 0x194431b80e30b76 0x1f2a03dc07b12b2)) (q (w 0x6bc4fa40e38ace 0x39641c86ed1482 0xafa0edc009117d 0x244d6424d8012) (w 0xb3e0048a0e857f 0x1c22188c0090d65 0x244fd43138012 0xd6600486c4863f)))))) (q (q (q (q (q (w 0x1b1a03fc00900fd 0x24365435b8012 0xd7e00486b686bb 0x1c1a1b2c0090e1d) (w 0x2435843678012 0xdde004893886df 0x246a1b5c00906d5 0x240d6439b8012)) (q (w 0xe9e004870a835b 0x2a221d4c00911b5 0x240ca43ab8012 0xeb60048a84832b) (w 0x28da1e5c00915c1 0x24367441d8012 0x11460048b0e889b 0x2b9a229c00915ed))) (q (q (w 0x2436c44958012 0x14260048b3e897b 0x2c8a28ec0090d59 0x2459d45378012) (w 0x171e0048b728ae7 0x2d4a306c00916c1 0x240c646518012 0x19ae00489de831b)) (q (w 0xae2356c00917d5 0x245e342b98012 0x1ace0048acc8d63 0x2fca35bc0091641) (w 0x2460546c18012 0x1b1e0048b188d8b 0x2612365c0091129 0x2454f46cf8012)))) (q (q (q (w 0x14600480508db3 0x30b2378c0091169 0x243f247078012 0xfb600483ec8e13) (w 0x1412102c0090409 0x2418b45058012 0x13d600484f4862f 0xe520c0c0090301)) (q (w 0x2411f43958012 0xd4e0048352847f 0x82228ac0090a29 0x240fd42098012) (w 0x2c600480b083f7 0x107a09bc009026d 0x2410d441f8012 0xede00483b68437))) (q (q (w 0x150a385c0090e59 0x2415945438012 0x2600484468567 0xea223c0970759) (w 0x1aac188470f8b82 0x104c02483d90952 0xca41df8b2f0822 0x122c38f82428093)) (q (w 0xc5a38cc07b1692 0x16b42f381fb041a 0xb4218bc2e10276 0x2bcc02c471f920e) (w 0xc2437b831280b3 0xb041ed836c8e43 0x23e04787c486db 0x1cb61ee847f1141))))) (q (q (q (q (w 0x1d16240848f00f9 0x1a2a3a6c6391469 0xaf23a8c62b0976 0xafa3aac6870972) (w 0x21240d1821d0456 0x6dc029855906e2 0x1da614888828ebb 0x169432f85f9105d)) (q (w 0x5fc0c180908ed7 0x207c10d87ec82ff 0x1d9441982c30596 0xb0419884488edf) (w 0x105e25d84168893 0x2d7c010834106a1 0x8b40ec85170bde 0xd462ad85a9034a))) (q (q (w 0x42e085810d0de1 0x1f444c88c37134d 0x1dee13787928eeb 0x1dd63e8881f0eea) (w 0x1dfe148894b1105 0x267c3d947758eea 0x1e361488293103e 0x25fc4598769103d)) (q (w 0x1c444147698b52 0x1a22038c55b0522 0xa5c44185c112b2 0x2214508894b0bce) (w 0x207c492850b02de 0x8b43b487ed00e2 0x156c2d48775034a 0x98c3e8407190fe)))) (q (q (q (w 0x21fc14688830172 0x171a3b4c071100e 0x842fc83090dea 0x145c1df83bd078a) (w 0x17d42f781d91496 0x6942ad85a906a2 0x1be439a4775845a 0xef401085d30612)) (q (w 0x2b5c5368517077e 0xd442f785e703b2 0x8b40d2855b0b52 0x1dd63ba86f9928a) (w 0x1ecc3c8c21b103d 0xa3414582871106 0x1da43f687651066 0x202038c071100e))) (q (q (w 0x10423b4c1ab064e 0x17ec31e860d01ae 0x16cc28786610b42 0xca42a584eb0c2e) (w 0x1e5e24786728b43 0x9a6270839704d1 0xe5e240848f0579 0x220a3cdc7071751)) (q (w 0xa4c3d5c28b13fe 0xa1c3bf88068f5f 0x86c0fd82e08eff 0x9b4132881f0fda) (w 0x27423dbc7651066 0x1eee2d68569045a 0x1eca3d5c78d0f55 0x1e3444187ab09ee))))))) (q (q (q (q (q (q (w 0xf1c03a85d28f1b 0xddc1b587110e6a 0x2d042ce8869125e 0xcdc41986470bce) (w 0xdde3c68569045a 0x1a1c146817d05a5 0x12e414884e10d16 0x5f6038807b0902)) (q (w 0x201a169c5b90a81 0x1d523d5c28d10c2 0x1eac44282cd05a6 0x1ec3b385e70b82) (w 0x1e3403883771106 0xdde2b4822d0f66 0x19cc24082d30579 0x16b42a2888300f6))) (q (q (w 0x1c43c683770b32 0x207c5bb88cc85a7 0x207a2a2c29106ef 0x139c04889a70306) (w 0x1a1c1a6834b097e 0xdcc2c5858f0a7a 0xb3429d85450b7e 0x9bc3c987b30f1a)) (q (w 0x640448521073a 0x1c416987d101d2 0x166449788828307 0x1e4c0c188850a8a) (w 0xb4c3e8826f01d2 0x24ea0c1c7b300e2 0xa443f6881f16ee 0x1eac3e842d384c6)))) (q (q (q (w 0x54444142d385a6 0x1dbc3a842d385a6 0x19844598637100e 0x16ec3cb434d8b5a) (w 0x5f434384b5057a 0x1ecc1a6888300f6 0xb4c44282cd0976 0x994038878d0856)) (q (w 0x201c143879082fb 0xd363b288331296 0xe7c107819703cd 0x1a1a0cbc5b90a7e) (w 0x16ec15e84b9147a 0x2ddc1cb89010b32 0x1c403d81970522 0x60c42985670f1a))) (q (q (w 0x65e1698885059a 0x8b440385870bcd 0x1fb420d87d11296 0x65c44185ad069a) (w 0x1ecc038817d0666 0x22140c188530ace 0x98440f417d85a6 0x65e20d87d1119e)) (q (w 0x1d420f3c34d0f65 0x198440386370596 0x65c19985ad1296 0x1e3403881e70fda) (w 0x1e4c16988850f66 0x220a038c18302fa 0x5f43c980710a8a 0xdda038c7af0f66))))) (q (q (q (q (w 0x260c3f6417d8efe 0x1e4c13782650fa2 0xa343d9880702fa 0x1dfc40f80710526) (w 0x1e4c0b381fa82fb 0x5f444187b705c2 0x2ddc038854f1066 0xb6a038c77f103e)) (q (w 0x1554589417d862e 0x8e402281d88307 0x65e2458672808b 0x1ad4230847306c9) (w 0x13bc01280bf07de 0x2ebc28b8ad30bfe 0x79e2b082ff0a1e 0x20aa0fdc28b1025))) (q (q (w 0xa4444e42d3851e 0xdce011899a869b 0x1efc1b984431139 0x1e7c011882b051e) (w 0x26443cf437384de 0x8fa1bbc7bf04de 0x1e7c42588b912fa 0x1efa11fc23d0532)) (q (w 0x8fc44e829312f6 0xa2c1bb423f8f3e 0x9bc415823f1026 0x148211fc3730ff2) (w 0x204a1b9c3150032 0x8fc1bbc2871296 0x227211fc23f069a 0x98c11f437786ee)))) (q (q (q (w 0xe5e2ba88f4847f 0xd6a1cec04d090d 0x2421cfc2bf169a 0xfd458040a98152) (w 0x14721fac0c7060e 0xc7c05d80ff02b2 0x149a0acc1af0e16 0x34418882bf0dfe)) (q (w 0x174c2f441af81aa 0x121e11683708857 0x3f2273c36f0e49 0x272223c0fb088e) (w 0xe3c2f7409d894e 0xcb426886fd06ce 0x190c320840d1432 0x2ff430f809d0bf6))) (q (q (w 0x1ce03984a70812 0x7d204fc09f09a1 0xc043558189031e 0xdbc189871d08fa) (w 0x5b404a83490712 0x2ed4039809d16ba 0xc9c020854701ae 0x134426a81ab0b82)) (q (w 0x17ec206852d1432 0x36449382530416 0x2ff43408641114e 0x187c3218c3d0812) (w 0x6fa039c4a70c36 0xd2402880550006 0x1adc35c86e30712 0x1cc1ac807f0332)))))) (q (q (q (q (q (w 0x10450c854709a2 0x6ac10583270a5a 0x19042e08253081a 0x36406b85fb0c86) (w 0x229c30f8681124e 0x102430d8c3d17fa 0x2042001cb15094e 0x1464148041850e)) (q (w 0x103a02ac28d1565 0x147a039c6030496 0x27c26940958032 0x1e241358782813b) (w 0xa9402a409f91c6 0x1fea0c4c003055e 0xa1c1aa418f95d6 0xabc152818f831e))) (q (q (w 0xa9402841f58006 0x28240c48003055e 0x2d1c408400383ea 0x6262c887a680a3) (w 0xb620fac2830f0d 0x70c3b0424b854a 0xf7c17a42d9866a 0x84e1908212866b)) (q (w 0x105a1aac57507f1 0xfe621183db0c56 0x2b3a20bc5a50b25 0x17e429844d18c2e) (w 0x13d2293c5c9146a 0x153c29344f583be 0x17f413e45278c2e 0x4241d4427784ee)))) (q (q (q (w 0xd9c5ad427d821a 0x14ee36d8a910a63 0x522a2c3330101 0x11522c3c5bb0b72) (w 0x108c38f405d80ba 0x19411e84f488ab 0x34c5ad44f580d2 0x2bec208869906ce)) (q (w 0x13f41cb40d38652 0xb660bd82d8872f 0x2e00584fd0551 0x2c31885190809) (w 0x184c2458693032e 0x22c4e0400b8c5a 0x6f2045c0ef016e 0x2de29785330416))) (q (q (w 0x1d22077c4231649 0x155c46341bd80f6 0x9045e142a98c36 0x7401281d48483) (w 0x18ec31e8312803b 0x164624f8698804b 0x143c56984eb0ba5 0x146438785e48b27)) (q (w 0x14fa301c5990a36 0xb34301825f039a 0xd0c194820f0a7a 0x16fc291420f85f2) (w 0x1a4c5a4453d8032 0x13c29688448a7f 0x243451c83490686 0x562027c20b0ac2))))) (q (q (q (q (w 0x257c12b83ad0182 0x3fc07e823d15a2 0x20e402783fa82b3 0x127c519404f8be2) (w 0x1654040420b963e 0x3e601180f88a5b 0x8f433085ab0409 0x762102c63f0532)) (q (w 0x12ac0a445958042 0x2f4209fc0d1027e 0xa8c12a4149956a 0x6ec1508bb88b57) (w 0x2cf40cc46319156 0x58c15182de8333 0x1ae61508a1485bf 0x1cb22c0c5830b01))) (q (q (w 0x108c200470b885e 0x156c59c470f87b6 0x1cc12b45a58b4a 0x5a44c0407395e2) (w 0x9ec08285f08e3b 0x41611e82af0c8a 0x4fa25ec4bd0dd9 0x82a09fc161056e)) (q (w 0x5862b485c9036e 0x17ba105c51d04ad 0x191432d472d8786 0x1d26116883c8cb7) (w 0x1d5643d80030fd9 0xc4a3b7c5af0bc9 0x167c2d78aff162e 0xd7c15b85368eff)))) (q (q (q (w 0x24742f380a1077a 0xcac38186ff0efe 0x8cc49845378b92 0x1e361a887c48eff) (w 0x1e2417c813f009d 0xf6c3468819080a 0x1d4c0018821137a 0x98c099404f902a)) (q (w 0x1a459e83cc827f 0x7f41c6878903ba 0x8b4513843303ee 0x98c17c87c5080e) (w 0x145c52f85ff09de 0x208430c89250a22 0x20543a98337137a 0x141c09f855b0b52))) (q (q (w 0x98c4e787c480d3 0x20641df855b0b52 0x98c3c6406980d2 0x1a614987a700d2) (w 0x179c26081ed0a21 0x3fc2e086b316be 0x1a4405d80c1114a 0x127c25089a102d2)) (q (w 0xaac207882b11ca 0x269406a8297055e 0xf6c410809f15a2 0x20543a983cf0c16) (w 0x8f430d855b0b52 0xaae3a0882a827f 0x43440c814b0bdd 0x81c13d842f03da))))))))) (q (q (q (q (q (q (q (q (w 0xabc02781411252 0x13a42fc84eb0556 0x101417c85170a1e 0x8f43ba813f0802) (w 0x156c03487e10c36 0x20543a980550b52 0x19a433782930f4e 0x6ec5d18048809f)) (q (w 0x61c5ab832901aa 0xf7c17a8821013e 0x186c40a875307b6 0x3b45f140698a9e) (w 0x3b6202862b0d1a 0x1004076826f0871 0x28fc41588e500d2 0xd5407488190026))) (q (q (w 0x1f1413182130fc2 0x64166811c80d3 0xc9c07688210652 0xbe404283bf0686) (w 0x21620283151032 0xabc3c489a51041 0x21447284310846 0x8f412385690802)) (q (w 0x3b6322873a810b 0x20ac47283bf041d 0xdec40c833301da 0x20845ca83150642) (w 0xf6c1ef83dd0a46 0x91c30d80850c22 0x27a2042c0690ad2 0xccc00881c90a5a)))) (q (q (q (w 0x2e5418a832106f6 0xf7c1ee851f0a46 0x3b6308860b07b6 0x1cac30980111619) (w 0x1bc208ec1d101da 0x68c0ce89cb1436 0x10ec3c4808f00a6 0xbdc5f180ab04ca)) (q (w 0x13a430484fd0032 0xc541908819023a 0x1f84076840505f2 0x1a40e88569010a) (w 0x19bc02a88150ea6 0x13c412866d0cd2 0x1cdc37685d2809f 0xd7c00885ed0192))) (q (q (w 0x9bc116895f0206 0x55c0ae816d0086 0x26041a48789013e 0x186c3a983bf0e3a) (w 0x2082034c8190a8e 0x1a402a40858c56 0x15e422b81970a3e 0xff417c887509f6)) (q (w 0x13ec291807b0ce6 0x1ec3d3867310ea 0x20ac194808480d3 0x15430981050686) (w 0xefc1ee840505f2 0xd5c00740858ace 0x10c441087890c26 0x206412380850846))))) (q (q (q (q (w 0x20aa007c8f107ba 0x15430982cd0dda 0x1e24211882101aa 0xc15540858862) (w 0x3c04282d11042 0x1ec20288f10a32 0x16ec50f83dd0cda 0x250a007c6710b72)) (q (w 0x16ec50f800f062a 0x13c339400f8b72 0x21d2047c3e9010b 0xc5403d808f13b2) (w 0x19bc034408f801e 0x214047800f0932 0x3e007807b07d2 0x191413d81df0215))) (q (q (w 0x216211841480d3 0x1bc2047c20d11dd 0x4761f783d507a6 0x135209fc45907dd) (w 0x128c58b4141887a 0x5060a084d6830f 0x77e3c984230f29 0xc42103c4231189)) (q (w 0x212107c6ab01b2 0xb5c543408587b6 0xbfc182818c8427 0x1bfc18842ab89d6) (w 0x6e40dd804885ef 0x2e8c3118b5701aa 0x13cc15f40498652 0x6dc31288c7117a)))) (q (q (q (w 0x2f423886b28373 0x13cc0d88b648377 0x6c4380859a8687 0x37c1d886d509e6) (w 0x2eb404e835a81bf 0xd2e1a584de8363 0x18ac25d8693118a 0x24a21aac48b164a)) (q (w 0x2a6a1bdc23d055e 0x2abc22343b188d6 0x11d422f86f1017a 0xed205eca21182a) (w 0x2d0c11386c708d6 0x168c5a186ca876b 0x2e421fec6330b6e 0xa8c34883a90b82))) (q (q (w 0x16746218bc1052e 0x16b411382db05c2 0x8c5d344158462 0xb6c0be85ef0546) (w 0x8c42b3821b12d2 0x7ba21cc2270b5a 0x186c2fc85fb13b6 0x21941b2443b8652)) (q (w 0x1b141af8b410e0e 0x111e16d822f0b3a 0x2742260c4a91825 0x13c44e545198ace) (w 0x2a0c24987b08a5b 0x124c24784908927 0x124e45283a88923 0x166e3ca802310f5)))))) (q (q (q (q (q (w 0xedc31e879b0a11 0x15ac3c743b78b3a 0x120e24184908ad7 0x124625589b706bd) (w 0x18fc4598b430979 0x273225ec2af047a 0x125a235c4bd08d6 0x11342788a2f15fe)) (q (w 0xf141de84a70956 0x11362a985c9077e 0x14bc1b384c11605 0x17e42fd86410d6e) (w 0x2c7c340867b036a 0xf141de8187089a 0x61e2a985c9077e 0x80e2f782030bc9))) (q (q (w 0xcca1dec1510f39 0xe5e1ed8335072e 0x1e1a226c43d074d 0xef224bc28d12fe) (w 0x2244ab43bd97da 0x12f61de87888957 0x149634985250f3e 0x2aa2297c23d0c09)) (q (w 0x227c3c443bd877a 0x168e14b85538522 0x8c4316898b0f09 0xa4424b87888c13) (w 0x2cc4610810e892f 0x55c35686d304c6 0x1cfc3c9847b05c2 0x1e62087c7850f2a)))) (q (q (q (w 0x98c38c878306a2 0xa7414d810f07d2 0xa4c3c0865d0aa6 0x1a2c25c849f0462) (w 0x1e1c30485a30ea2 0x1e7c1488789051a 0x125c3c283bd12b2 0x267c3c0410f8a4a)) (q (w 0xa6e554810f0526 0xf9a23dc22d0ddd 0xf9e41c867d0356 0x18844ce88ab0a6d) (w 0x166436f449789d6 0x14de2fc86628a4b 0x11bc2a9c28f0f01 0xa443ce82a90a6e))) (q (q (w 0xc2c1c58b2c8a6f 0x7412086b50df6 0x1cfc3c583f107de 0x168e19b861b0bfe) (w 0x35c3788353003d 0x11c41b386fd0656 0x1e2c19b85a308be 0x186c30082570e7e)) (q (w 0x80411583a886a7 0x2b41f9833b03ae 0x11c41b386d101ba 0x6dc12b814308be) (w 0xca430d8557129a 0x7412086ae815b 0x6dc19480ad07e2 0x1e3a056c61b0aae))))) (q (q (q (q (w 0x1cfc3c580ad06a6 0x50c27884f30bfe 0x18044a681b704ae 0x1c5a056c61b0aae) (w 0x80406ec3c706be 0x17942f383850142 0x1cfc19b85ad165a 0x28cc465879e8143)) (q (w 0xca43ca81df07f2 0x2b43c980a10f1e 0x14d40a183270a6e 0x18042fc894d04ae) (w 0xa443ce854d0552 0x2860db85570c36 0x19841c786c103e9 0x22c42fc82a10cc6))) (q (q (w 0x1e2c2ab82050552 0x2b605087890e7e 0x2b43ce898317b9 0xafa050c0a10f12) (w 0x3cc00e8ac90402 0x7c58240ad81ea 0x35411680f586e2 0x155c30d8bbb04ae)) (q (w 0x18043b8883f036e 0x155c30d853509e6 0x77e4a282a9036e 0x2fd41ce801f0371) (w 0xd4e11b81b70c62 0x1a9c1af801d1459 0x28222fc6fd0e06 0x11841cd41df83be)))) (q (q (q (w 0x30c34183f10db6 0x121e0db84868a6f 0xfe4211816110b9 0x20220b0c01310aa) (w 0x24b457188210512 0x223c34987188513 0x10bc42889bf0512 0x121c0b083150e16)) (q (w 0x89417b41618916 0xe407a832b01a2 0xaa429a88bd09e6 0xe7430d8bbb17ea) (w 0x6e201cc557036e 0x4411283230036 0xaa419b837109d2 0x186c0b0803917ea))) (q (q (w 0x6dc1ce81df03a2 0x22f20b0c5570142 0x2840db80390eba 0x5860b088470aae) (w 0x178c1d484630cbd 0x6e401483490776 0x2b40808225075a 0x13c402983710ab2)) (q (w 0xd406885f909e6 0xaa4458839d0072 0x186c1a988bd17ea 0x2840b081b70aae) (w 0x155c06a88bc8053 0x1d741954039836e 0x13cc07a820108be 0x14d4458803501a2))))))) (q (q (q (q (q (q (w 0x2eec45e8bf50552 0xa40db85570c36 0x2032014c0a10072 0x209414c8039851a) (w 0x155c458854d0522 0x8d41c783a88143 0xa843308b430cc6 0x50c01a861b17ea)) (q (w 0x13c42fc81b7117a 0x225c2ab88b10552 0x1ee207ac54d0142 0x3d441289c3051e) (w 0x17e42a680a1112e 0xbe429140a18552 0x207c543846907de 0x155c148800f0a4a))) (q (q (w 0x28415485ff09d2 0x3d613688288143 0x17e449f80290142 0x1afc0a440a18552) (w 0x17b419583c50e06 0x21c426a41619622 0x3c411481608373 0x6dc30d85350052)) (q (w 0xc420b0c5570142 0x7c0eb86ab16ba 0x35c205823703bf 0x13cc05082a102c2) (w 0x14d445880350286 0x186c45e8bf50552 0x1f3a01ac1b70aae 0x1fac59940a18472)))) (q (q (q (w 0x2842f6833d0292 0x155c30d822d0a6a 0xd401480f1036e 0xa60db855703c6) (w 0x1efa01ac299121d 0x3543da40a1851e 0x42c13f41618f02 0xf2c5af81f10b5e)) (q (w 0x91c52a894d0d56 0x3c26d4235847a 0x91c136881f1052 0x1a5c414427f83a2) (w 0x10c081428991ca 0x11cc09642a183ae 0xa84282815700d6 0x192413a822d03a6))) (q (q (w 0x206429484350c0a 0xf445ea85810d86 0x9b440a882101ae 0x127424f827f0976) (w 0xa42e085570512 0x91c52a88391306 0x95c064894d052e 0x252c30d81b7047a)) (q (w 0x4b41a68034825b 0x8f44a681b71072 0x245c3d3412d9296 0x252c096826d04eb) (w 0x264c3ce412d9306 0x192c3a8882084ff 0xd441480d50512 0x9fa150c2970f12))))) (q (q (q (q (w 0xa2424e84bb0522 0x186c11e82571072 0x252c09682a1069a 0x20e44c180290b82) (w 0xa5c30d81b704ae 0x502096c23d129a 0x22940d783a9077e 0x5a40db85c3073a)) (q (w 0x211c13fc16915fa 0x257c01482910f3a 0x91c52a81b704ae 0x271411e894d055a) (w 0xa2630d8557025a 0xa243c4881504fd 0x257c4c180290aae 0x91c52a81b704ae))) (q (q (w 0x8f44a682ad0c36 0x7c0d7427f825a 0x135459485e10513 0x78a150c1b7073a) (w 0x6dc2ab80f781ee 0xbac177853283c7 0xa40f182a08553 0x91c52a825712be)) (q (w 0x6dc2ab82a9047a 0x6e20f1c12d0c36 0x116c2ee85df04b2 0xd741d883670e4a) (w 0x170c1ce863f06b6 0x155c4108695111a 0x126c1d0887e84b3 0x3cc2658a0307e2)))) (q (q (q (w 0xe7405642f782ae 0x11c0d740ad8202 0x13cc17b80ad009a 0x28c419b84250bfe) (w 0xd3c19380130a66 0x183c32588ed0842 0x96431586850d22 0xa42e081e3093e)) (q (w 0x20e44af898304e6 0xab414b824714aa 0x155c15480c9129a 0x6dc11e825701aa) (w 0xa82056c12d0c36 0x127c07b81b70552 0xa42e080ad093a 0x91c52a825712be))) (q (q (w 0x4b411e894d052e 0x2b630d8557036e 0x1e220f1c2910f39 0x9fc4c180ad0aa6) (w 0x17841df8288815b 0x9660db839d0552 0x1c9412c80f70371 0x257c014839d06ba)) (q (w 0x2534156824714aa 0x8f412b80d50aae 0x20e4056879f0c36 0x282056c12d036e) (w 0x6dc0968839138a 0x28611e894d006a 0xd7439184b70139 0xfc42e786d50da6)))))) (q (q (q (q (q (w 0xd207bc98d14ba 0x227411e894d0522 0x2860db88390142 0x3d64e2898301e9) (w 0x1aac0ef822b0795 0x77e15681a3033a 0x8b40e9800f0265 0x207c0db855703a2)) (q (w 0x2b407a89830522 0x28a435540f5825a 0x77e04e81df0796 0x8d212cc26d0159) (w 0x75c0cf840b1702 0x170c116882103a6 0x170424f86910c56 0x253414b82571306))) (q (q (w 0x192c0db82a9047a 0x90412c882903be 0x3d423480f7003a 0x257c4c18029138a) (w 0x91c52a82571072 0x4b411e894d055a 0x186c2ab81b70552 0x7605080ad01e2)) (q (w 0x74050c2810311 0x76056826d1306 0xa2056c641154d 0x1dcc08840f58b92) (w 0x9c09080af0d56 0x134c18886f50dae 0x297409f8b67013a 0x173452c83790362)))) (q (q (q (w 0x190c1b086150cf6 0x100a04ec3d30946 0x30c4c640af85e2 0x21e10c808681ef) (w 0x87435581710621 0x21240d18bc50456 0x14c2ac875d06e2 0x51c15d4111836e)) (q (w 0x14cc19587630cf2 0x1bf40118601047a 0x22090c20d0dd6 0x95c06882bf0456) (w 0x68c353820d0242 0x260ce81b71776 0x94429980d50655 0x1a9c37e80091772))) (q (q (w 0x6dc5dd81a3033a 0x95c57a81208013 0x2b5c02381af178a 0x44400481d50132) (w 0x6dc2ab8bbb0052 0x13451240098c36 0xfc42ff8a4a8133 0x7c445981e481a3)) (q (w 0x48619888208223 0x4b64468b9910b5 0x1e72046c08d0e79 0x232096c7f7025a) (w 0x25b2046c015001a 0x472062c307018a 0x144c2d383ed09de 0x47652f851712da))))) (q (q (q (q (w 0x1e1209fc3070555 0x5c63f087ed0046 0x6761ea80bf07e1 0x6be11e8ad90a55) (w 0x23206fcad901bd 0x8c429408d802e 0x8c44141b18f1e 0x6dc3f141df8f3a)) (q (w 0xeda0f8c2a90f8e 0x3642d5421d8d62 0x33c05d80fa81b3 0x8ae0a284b6819f) (w 0x16b411ac8b3031d 0x9463de82d70483 0x51429842138426 0x18ac25d8414828b))) (q (q (w 0x2b1433087bf0c6e 0x9943d187a90e86 0x1e9c2d680230f02 0x9943c042598426) (w 0x84c3d3827f8046 0x261c04b8bd08503 0x6dc35c835b046e 0x1e8204bc6170052)) (q (w 0xd9c04b828984de 0x11c42fe863b01b2 0x1e8c33386611782 0x1d0c12c87b50502) (w 0x8c3c086170f52 0x25e2d682130f4e 0x25c06cc5ad0c65 0x88e1118bce812f)))) (q (q (q (w 0x1ef212cc2810f45 0x4e43354281851a 0x262c12a82dd0476 0x4e63a18299047a) (w 0x25fc3d280970501 0x25e10987a704b2 0x1e8a11dc27f150d 0x2a1c3d2823b12fe)) (q (w 0x1fc352423b851a 0xb64070870c84b3 0x63a02fc17b00be 0x8ec3de894b000a) (w 0x94611d825081c3 0x5e403a85d31721 0xdac09d86dd0e6a 0xb6c170863306de))) (q (q (w 0x8c45e08c430b3a 0x9443d341798b5a 0x25c3d480e102f2 0x63a04bc23b0f7a) (w 0x1ef44a580970046 0xdcc3d640978476 0x151c2ad85670f72 0x1ce2070c0970f66)) (q (w 0x15a418b423b87b6 0x164a128ca110452 0x1ee41b1857b0612 0x1eb459985390ba6) (w 0x1c442be8053008e 0xd6437a86e10e6a 0x2ae436c86cf00fe 0xa74132878111be)))))))) (q (q (q (q (q (q (q (w 0xb6c54c87a3053e 0x1ecc3a189871316 0x1fe11b8569012e 0x1e8213fc4e50e1d) (w 0x25fc03f87a304c6 0xb6c070831680ff 0x8c404b87a90e86 0x1e9c03f87a50502)) (q (w 0x1ed445c827e80ff 0xa343d282990986 0x65a070c0970f66 0x1ec005427f8d26) (w 0x89c1ab81388017 0xfe43da800b0f46 0x1c2c3d287ad0026 0x16e43d8828d07ba))) (q (q (w 0x185c13f853f0d26 0x1ec04b87a70f66 0x298c60e400b80fe 0x1e9c03f800b0f7e) (w 0xe9c1c28bd68017 0x514208413995f6 0x5f6118817c828b 0x1ea43a1827f8a9e)) (q (w 0x1ef4140c07f012e 0x1e02005c7a70016 0x98c3d0826513da 0x1ef214ec7a70016) (w 0x1ea43a1870901c2 0xa743d187a70016 0xa3413f87bc8017 0x1ea43a189830f4a)))) (q (q (q (w 0x1e8c3d3809700fe 0x2c3c08289053a 0x3861c483a68017 0x143c0d481a115f1) (w 0x2cc2d482898a22 0x1d0c3da896f081e 0x10f41b0854b012e 0x1ee427586170c0a)) (q (w 0x10fc220807f0016 0xa0614087a68167 0xfe421183550025 0x15744dd87ac853b) (w 0x115c05983db053a 0x2c3dc87a700fe 0xa043de80970f66 0x2c2d487b88167))) (q (q (w 0x1c6c2ce847c8503 0xe2418487210dee 0x144428781a9053b 0x1e9c04b87a90aba) (w 0x1ee403f84eb0a96 0xf64563429f8016 0x1b8435580b70b06 0x1ed438d8bf90306)) (q (w 0x3bc1d38479066e 0x68417c8389053a 0x25d4288850f05aa 0x25c3d987a90e86) (w 0x1fc275854b0c2e 0xa7c22b800b0f72 0x1e02059c0b30502 0x1a4c1ab80b784de))))) (q (q (q (q (w 0x98c3d185a10f7a 0x25d428887a10342 0x13ac2a587430502 0xcdc00983f90f6a) (w 0x1ee403f80970f66 0x10bc20341838016 0x60c28787ad05f2 0x24243de84e50502)) (q (w 0x13ac2a580970f66 0x2cc00587b900fe 0x25c20387b28307 0x13ac2a5850f05f2) (w 0xa0600587b900fe 0x135c1c1809b00b1 0x1e040b0817501fe 0x25c3d982810866))) (q (q (w 0x6a428789750166 0x1eb4275854b0a22 0x2c3dc807f0aba 0x1e8a0b0c1830f4e) (w 0x25d43d0816104c6 0x1ccc00587b900fe 0x25c3d9855d0f5a 0x1e9c0c1850f05f2)) (q (w 0x1ee403f84eb0a96 0xf6c20141618016 0x1c82140c0970f66 0x135c26983830942) (w 0x2de0ba80b6853b 0xa743da84250501 0x5841d28579016e 0x143c3d081a905f2)))) (q (q (q (w 0x152c3d489750a22 0x1fc2ae87ad09d6 0x1ee405981831212 0x25c3d987a70016) (w 0x25e00587b90b52 0x25c3df854900fd 0x2e3d3800b0f72 0x1fe17c890b0c05)) (q (w 0x2042005c2130015 0x25e3ce888d1866 0x29b44fc86a90381 0x16a40d2818b15ae) (w 0x2de14883768167 0x158c2d984750cc9 0x2a0c1c1a502c3 0x2842109c2931322))) (q (q (w 0x1f741468813006a 0xa4441582650ff2 0x87201ac995047e 0x8764c382270452) (w 0x1f7442582b31055 0xd444e879f047e 0xa06132800b051e 0x227442580b103f5)) (q (w 0xa043fc800b006a 0x86a058c00b05a6 0x2dc415884b0efa 0xd60588035113a) (w 0x1fe413288cf0f3d 0x2c405b882b006a 0x4e201ac23f0fba 0x123400540b18652)))))) (q (q (q (q (q (w 0x175449e8396816f 0x4e620d825f0032 0x17e21682c100bd 0x1f4a0fdc3190aed) (w 0x56c223423f8006 0xa0611382dd12f2 0xa3c3ed84430015 0x2df214ec7c50522)) (q (w 0xa86221829f9296 0x1e0c4bf82650f81 0xa343e1829d0046 0x4ba14ec2a10fb6) (w 0x4be0058b7d0526 0xa861ed8425173d 0x1e0a14ac11f0529 0x9943c142a99322))) (q (q (w 0x25fc3e082ab9322 0xaac09742ad825e 0x1f1c1da84388557 0x1f0c14687db0e8e) (w 0xaac3e087cb055a 0x2d0443485728557 0xa0614082a305c2 0xaee3eb827f0a71)) (q (w 0x4ba169c1a10d55 0x1c8428742a98552 0x198423b81a90bf2 0x16742d98909005a) (w 0x1d1c3e382bb1682 0x1f6c097829d0fa2 0xcdc15687c3051a 0x19fc3eb402d8556)))) (q (q (q (w 0xaac01685470ab6 0xb614e87d10552 0x1f1414882870261 0x2b143f6402d805a) (w 0x1eec414412f8fc2 0x47c24141319032 0xaa62cd8820853b 0x287a0d8c1b11031)) (q (w 0x1f42155c481091e 0xdfa156c7c50046 0x9f215dc48b0862 0x9f613c827b03ba) (w 0x66a16cc4730725 0xf6416942f78386 0xb4e30285110056 0xaf20efc1df1051))) (q (q (w 0xaf626f83c906fe 0xc5e05383af09bd 0x182c308864507cd 0x16ec2dc82ba8633) (w 0xa7400542bb832e 0xf74327872a853b 0x223400187f68647 0xcf60e685968657)) (q (w 0x23d2147c28f0015 0x11fc200434d89fa 0x2721a7c3dd0862 0xacc5d3409d88b2) (w 0xa8c2b486470436 0x20fc4c382db044e 0x87444b82290ee2 0x86e3b8883f112e))))) (q (q (q (q (w 0x86c114898b0071 0x86e25d80348073 0xa8e1c183870a2d 0xd4e441850b180d) (w 0x19d416b869d00e1 0x11321a9c3530cba 0xa4c00543558996 0xd561aa840e8527)) (q (w 0x25fc3c982650fd9 0xd403886930a1a 0x201c4ff888306a6 0xa344d3877a86a7) (w 0x9443e8435786a6 0x220c419876506ae 0x2a1a9c353051a 0x1a4c01a428b8516))) (q (q (w 0xd6625c803486af 0x179c1df85ad10b5 0x182c200435d8bda 0xd8e218840686c3) (w 0x1ca1b7c5b91831 0x14e42a2407381aa 0xd4c40f43738032 0xde6562835286ef)) (q (w 0xdba07cc0f906a5 0x64255436f8c9a 0xe1e2cf8502870b 0x19f203bc5f700ed) (w 0x8402c43898c72 0xd0e30e834280b3 0x1d221c7c55f08f5 0x159c4d543978abe)))) (q (q (q (w 0xaee03d82ba873b 0x13a1d0c6210d35 0x15a436f404f87d2 0xe9e177872e874b) (w 0x1ca153cc3d054d 0x13ac16a40738c4e 0x216310808485ab 0xeca0c3c61d030d)) (q (w 0x29a429d43ad8c4e 0x5262b481488763 0xf320c6c5ff0319 0x188c06943b397ee) (w 0xed621288c881a7 0xd21dbc6570069 0x18ac01a43cd8c5a 0xf9e329803487a7))) (q (q (w 0xd21f6c6550069 0xb2c01a42cd859a 0xb0e16180348597 0xd21fcc4f90069) (w 0xb1c01a42c5858a 0x100625a8034858f 0xd2201c6970069 0x127401a440b897e)) (q (w 0x106e3448034882b 0xd2210c68b0069 0x1a4401a442d8d0e 0x10d633a85da806b) (w 0x132221cc675098d 0x1264005443f8cea 0x1be037800a8883 0x46a005c1350015))))))) (q (q (q (q (w 0x47c0c2411b823e 0xca412e80d2823f 0xcc4456882081a7 0x21c2104135864e) (w 0x86c1994087885a 0xc4200842d0102 0x14c56a8964830b 0x5560aa843884bb)) (q (w 0x10e62e0849f0859 0xd2223c62910e9 0x21a226c3b70596 0x11fc478408786b2) (w 0x127c06484dc88b3 0x29cc04e841c88b7 0x29ec2b185a9045a 0x32c355441d8c2a))) (q (q (w 0xf1c54b8715027a 0xe5c4aa89f90546 0x16a450e822d0316 0x158c30a80991442) (w 0x20543a980cb834a 0x86c1da86cc827b 0xed61ed842307a6 0x117e4d285fd11f5)) (q (w 0x11b403582fd0725 0x5541b6406b8b6a 0x23450f41558476 0xb1c162809086db) (w 0x1f6c01487f6858b 0x5417a80ae858f 0x11fc218800d002e 0x225c2bf885a802b)))) (q (q (q (w 0xb3420d40178fb6 0x3de07b888c88c7 0x81e10d83d3040d 0xca417e81450d31) (w 0x17ec31d863d0c32 0x86c1e9842c828b 0x1fcc01c882485fb 0xd4e01183528073)) (q (w 0x11b640889990515 0x142238c3e906a1 0x11c41148aa3131e 0x3e444b81150fb6) (w 0x2a8c1a8880c822b 0x3e41f4828d005a 0xa4c4cc802c81f3 0x11240aa40f981f2))) (q (q (w 0x452224c4250e3e 0x98c5bd40f981f2 0x3e428582311276 0x84409b40f9822a) (w 0x84629c8882822b 0x9bc47a826b03bd 0x225c2a780190a8e 0x216c2b487db0ab6)) (q (w 0x7ec02f44798ace 0x7ee13787da80bf 0xbd61f185d105e9 0xf8e12b823d0081) (w 0x14e428081df0192 0x70c17a861b0356 0x71c3fb805f0032 0x387))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,69825498636343),(2,138546988621889),(3,14942159955973048942596),(4,31132976098837046600343558),(5,990879889287643164),(6,128657491853445),(7,9335083942722574745655),(8,128106527785063),(9,13423403111),(10,8634071639125398855776),(11,76170739251831542335242325),(12,15369789542),(14,56628808704041),(15,468400752277372933),(17,5704785945),(18,1783494180170465346),(20,60480052191273),(21,454903696485195781),(22,1376296),(24,15772442726),(26,9224480053219892379774),(28,1026926280371372073),(29,9076870068534930620518),(30,9076843043636752203878),(31,9076870068534930358374),(32,138551418126394),(34,468396903650959365),(36,2109625643747527700349786674896902),(39,1157564206750892096),(40,138546787074076),(42,16979066938),(43,9740205143287027277828),(44,25390246441303525526994953),(45,7119417956166879413181154668904514),(46,75566940541934164860690642),(47,8449577170191120539750),(48,900812294652502148),(49,900812294652559497),(52,21103644556690362094476323664372482052),(53,3726679196038817456157),(54,135255098646747),(55,79724056453148),(56,17181605972),(57,423386197419933721),(59,3837386676579804274711),(61,16980599013),(62,9335106463470297022591),(63,609138136632715314095987490889),(64,9076870065234516426854),(66,64987622018051469314842679),(67,633900867054692662054654632032),(68,128108474212454),(69,5071181821535845118348337049952402),(70,1053962173263577153),(71,4353900032388126728239),(72,11678236816),(74,129757943210086),(75,76170222679938287591211063),(76,468396903651024913),(78,4685909893919564906502),(79,4295295000),(80,12885426204),(83,9445732885817342435424),(84,62870636657588969543925896),(86,69826908086334),(87,7969952822022749962372),(88,160630891567252748335546459586648802344988),(89,38085258963475625641689129),(91,121510329843740),(92,8389435433),(94,51428144517437366810889410567940925198222751033840499267389800454),(98,3837377677625611460613),(101,314467298897589563618234671110),(103,391830761713639443),(104,32644834507276464907690004),(105,1405107578066669211977185711996571610190987289),(108,8389402709),(109,10256632915856673923090),(110,237708971094869592689223008262),(111,10779734354278186541225705536312792815661199015940),(112,262472305979671137239366647836),(113,109962437926952),(114,172879560624070758934241969925280336232452),(115,57177826205703),(116,129757741391974),(117,66498890031576045260038166),(118,8707894644217726034088),(119,990910129817288800),(122,69825901027369),(123,76170222400682122727890969),(124,125352849408065),(130,75565981279710531260211255),(133,2150123604822501335320604474130436),(135,139098422247448),(136,90069585724715153058209826),(137,572010482949677085),(138,247617327444445470081857822726),(139,35738087776297),(140,9297996782744185085993),(141,981871590588432413),(142,17282012708759934970547346048739753988),(143,7084274890716094791709),(144,7416487439517048553536),(145,68726456885316),(147,3431225015844542259208),(150,623986464710698409397213519913),(151,954868686333665334),(152,9298059838634714464297),(153,1026926279431553061),(154,4077257088502414569080298731397145),(155,2028481146727829771642927361236998),(156,9224403478279714316390),(158,475407362207033485224657100825),(159,2109625644956379778025767290814470),(160,53332421509152),(162,20937876539377264687771275219471736898),(164,79791760641907464358526992),(165,21103887980272460892195515005181083654),(166,7084410014100092207265),(167,563003284097572889),(168,1040509),(170,65894390228326215200850017),(172,1315874646109633591254315850739237719059267590),(176,4612140928721748262941),(183,16577388646),(184,954868686333870134),(185,436871705521209361),(187,69823350890537),(188,311998672595297419729609916440),(189,128106594902118),(190,4612154438972552519686),(191,106114550341728),(192,21103888029793991583204930840321720326),(193,563005484463104029),(194,5192915902912079095493477020778592),(195,38387195238937358969937926),(196,138551350525980),(197,6778331174),(198,17282053243867977163304203301941198852),(199,4295442460),(200,36876591299172994652594198),(201,9297978736455878959163),(202,2393487760056462351299445629517828),(203,9445872513899808071776),(204,1182078346846480990967247469579196805022875654),(206,50583239368723),(207,468404601037856803),(214,118780799154817694094082084),(215,4353868501140803870751),(216,954873085051469896),(220,105785658232683075817701406),(221,20771236202649517957442891528949252100),(222,1139545961024602214),(223,10847144907794660253730),(224,10847144912193109418018),(225,5111734261948140915458726706511974),(226,96218610196582),(227,100616656707686),(228,100616522457190),(229,100617059360870),(230,100067035119783),(231,15906668763),(237,21762362033678585266511876),(239,1135023667216056444),(241,106113073643544),(243,32644723754743981976821766),(247,463924643527991334),(248,6715371512445841236035),(250,83566776254488),(252,147019596748406151595960239036282521747460),(253,138548733771816),(257,59380607877167),(258,4611983291740882132998),(259,968391031161602144),(260,257520544789322773185970798616),(261,19607451713049867542484281890147794948),(263,14456693229382109350876470473903882244),(264,9298190447973522784340),(265,16979075097),(266,950312853393612825),(269,122609975935072),(270,37782510828580774588260358),(273,3837386673830488252424),(275,4362526767),(277,12913288357382577635351),(282,68726725017628),(285,968391031363125350),(287,7895963138110584709160),(288,8389132316),(289,1126035162478100684),(293,69827377504311),(294,311979932621640291905047756806),(296,4612064357084333154310),(300,311994441502579271313374969862),(302,328785314866995220),(303,128108473950310),(308,9445732883617581105248),(314,105561438289948),(315,34088820228122),(318,20272877059324789673911444251697348614),(319,4612149935372925149190),(320,309514026476278801769131384838),(321,102814537973784),(324,2190757759251544650335470863138822),(325,1531932),(327,1581084),(329,2072604),(330,138551351525405),(333,16979787800),(334,1053963817161850908),(335,92367365668892),(336,125908511531209),(337,468429892020183076),(339,118781315506010375827144708),(340,963886881375977558),(341,9335106465118758371392),(342,954868685393428505),(344,17946687568739808141420639915704778758),(345,4611983291739673952281),(348,158475367750253137817556353030),(349,77380587539281739945025632),(350,5192876281576713724406980030496852),(351,163424709612943488351884935172),(352,16577650790),(353,106115691405438),(354,106115691053182),(355,9297978760649094578279),(356,842273747377504358),(357,105015911309438),(358,16576921702),(359,314456719431473752424658894852),(360,1126024166086713446),(361,297081814076304284878334418937335265777394549161926662),(362,486445941273698309),(364,32644133436417824291790860),(367,436884901674221599),(376,108312768168068),(377,1126035161941205139),(379,1017906985616826470),(382,9445858996502446194784),(385,959382731590189211),(388,11953868503918762827780),(389,11953940561512800755716),(390,11953940565911115702276),(391,572004985391734809),(392,1783450743219552262),(393,1783483732595408962),(395,77379443800615673191268448),(396,522470543092505875709088456759),(398,436900846605951005),(399,163424709428498565612926271492),(401,9335070435223637778534),(402,69825968513071),(405,9298122883533953269857),(406,179227241021511),(407,179227241136199),(408,118210990497894),(409,14362935495),(410,117112149655684),(414,619041959436878880845826687143),(415,101553753776736122238918703),(417,572014334193246243),(421,633892403614643593133537402976),(422,1044961021927170211),(423,120410818682976),(424,55531780341801),(425,14227611673),(426,160630891344106624986937615991428941578262),(427,141304223744096),(428,122610244370528),(429,1765436344710070278),(430,9298059793555207757872),(431,1841997538375368710),(432,135804451750101),(433,990909029164458080),(434,1837526928123854914),(435,1769972933713297474),(436,138551418126390),(437,1824016129241743426),(438,1053962173263904920),(439,1139541563380900010),(440,3800358068347996520473),(441,74357719587920756698562662),(442,436900847075696665),(443,14228652116),(444,14228119617),(445,69822948237354),(447,8634067138275356352716),(450,125907571351654),(451,69826169815099),(452,572025880072536126),(454,468429891751510052),(455,7382802473),(456,109958075785283),(458,19607451722954899014019324377672318980),(459,6778650665),(461,2150158272886626212480041504374800),(462,53331213451272),(463,115706971999730732094931335204995917201412),(464,69822679621663),(466,7382859817),(467,262474119626695481120495026180),(468,262470491963644309505084358662),(469,16617074130405028361817667588107321348),(470,1764780107087473812536668566265862),(471,114912656949392),(472,311992929976338367799290478612),(473,19608181976366106143532830172054233092),(474,968391027940376672),(475,16845856894),(478,139098422501400),(480,436899746289295377),(483,12396644407632368042000),(484,114912724066400),(485,14610105065593773359110),(486,16577388670),(489,16577650814),(491,4612217497064990793783),(497,76169447637445318564691990),(498,1126035161941237907),(499,16846250110),(501,468400752277266437),(502,16846119038),(506,31435797966661145585754117),(508,131403384602726),(509,69826370822199),(510,37782510914149717935316998),(511,8412580081106236006464),(512,131407411134566),(513,141300197212256),(517,122606217838688),(522,1153052361390276734),(523,68726255525917),(524,999917878962077846),(525,9445859000902036734078),(526,314467298934483051766861864966),(527,2109551357974814739763668157890564),(528,9445859000900962992254),(529,119311441764448),(532,119311441666144),(533,7423673908471319598763024400646190),(534,9445859000902036996222),(535,119311307448416),(536,119311307055200),(538,131407344418943),(540,9445859000894519894111),(541,4538362960727824130103),(543,141304156643425),(544,139103053717532),(545,8389304349),(546,4501424438782214946858),(547,626472016970728981555059671104),(548,75565796785243248598499425),(549,887268507200036900),(550,9076870063034755113086),(552,17282053276049279475056317852958195716),(553,215421515808933400127878594564),(554,9224362946984592326752),(556,120411020501088),(557,7933045818124619472919),(558,572010485097168925),(559,4612140929822669332505),(561,9445858996500768473190),(565,38388006895668355383353372),(566,9297717512834084454441),(568,117104767139881),(572,16912449641),(575,121510733455456),(576,139103053766752),(578,1139548708729856096),(580,121510330736736),(581,139103053717600),(584,67959357408044335892045904457857572870),(585,17614238560730845572643243759289630726),(586,32039744327097051387052036),(587,21103604058730496304861333066420248582),(598,138548733771830),(599,8032096675049588280127517135863814),(601,15052975561944064507934),(606,105563317854232),(608,4353868498393568370719),(610,1126028564334534860),(614,414379000178384901),(616,3837386685926659637270),(620,141302211256416),(622,8191322758109136601190),(624,9445732885817342558304),(625,9445732885816805687392),(627,1580821749363736642),(634,314456719542172238962275491846),(635,8389402653),(639,128106460668006),(642,262470491963644306756775067654),(644,2150175605558333572413412574887942),(646,6510092313),(650,217711691604034),(652,59380138057776),(654,163424709428498568361369796612),(658,130299510718505),(659,69825901084710),(662,7181492283),(663,4501537032622733484087),(667,262468981027640645361804222489),(668,125908377215078),(670,9298212981370191904870),(672,129757741654118),(673,563005483590893597),(674,74357719574409956944035942),(680,109962437927015),(690,3726656680789190975524),(693,900803495404576792),(695,69218936178212807294337126),(696,8781695138458540515430),(704,531485786106380338),(707,1139541013222342803),(708,105565599539264),(712,1004359347591594057),(714,3837233542096906125317),(718,1024107),(722,8389435460),(728,68726255485005),(739,970583378695953333385852747782),(745,13503584176538450182190),(746,1126025815018365030),(747,9076870066881837711462),(748,14362271847),(757,247715023881969684),(760,69825297080375),(761,1024092),(762,69822679736361),(771,57177356312581),(774,262473817026188621641226010630),(783,572024229395619902),(791,125907236102246),(792,468430990457888815),(793,68726725288021),(794,574464024742419781414476505113),(808,163424709797464981081071755273),(812,9261296970277639069883),(813,74357498213433237096063031),(833,184663529318678545),(839,973066512181728217532037382148),(847,77380587633793002098991124),(848,172883050699532324084148913799870445387782),(849,14351864145614343290884),(851,14499438098204019703812),(853,14647012050793696116740),(854,14610114065644726231046),(857,30529029805961730265759748),(860,4353931536691911606319),(862,3252489),(868,14499618279578013556770),(871,14610114065644726198278),(873,3252503),(876,14462540113055049785350),(880,3252519),(882,3350823),(883,3219755),(886,69822948237334),(888,262470491963644302907209203716),(891,3252549),(892,567509084023480361),(895,3252551),(898,50583239335955),(899,1837537374759501890),(900,37782510828580774588129286),(901,1031444725486919776),(903,120960709206112),(911,9224362947534483267686),(915,69827176546398),(917,1126024165750923366),(918,486445939259998225),(930,9335106465118758625376),(934,69827377815614),(938,7896161326732772384852),(939,360328107062009881),(940,1134996176338190460),(943,53332488200209),(944,8560307181928007909478),(945,423386199433338905),(947,1139536613565079654),(948,9076870065228073197607),(949,563005484932866084),(950,1062975420436652134),(951,60480119504973),(954,454909745544110086),(955,130306423800013),(959,59380608016401),(971,9445872513899808006240),(1026,1031445275444158665),(1035,138003475005653),(1038,1031443076219551877),(1047,486444291670220836),(1050,1134999473396129854),(1056,59380607877185),(1067,15302459497),(1076,8389238813),(1082,9335106465120168443968),(1105,436899197472735261),(1106,53331481591837),(1109,468430992672481327),(1111,391858252256043033),(1113,8389492795),(1115,864796144299327633),(1116,53330676531225),(1121,15905824890),(1122,9076798002144061595846),(1127,35736879603737),(1130,1139545960823275707),(1136,105563384447016),(1138,1157564200911634496),(1141,436895897662758932),(1148,8389361723),(1149,8389607525),(1150,8523849829),(1153,609131486839735687722622853152),(1155,124809335472341),(1156,8389435484),(1169,9076798002144061079635),(1170,59380540940324),(1175,8523849836),(1177,486445940870750225),(1182,1044961022799683717),(1185,139102919499972),(1188,64874877435911),(1189,1024059),(1190,463904850171019305),(1193,436889300727308313),(1194,554002134774620196),(1196,16980598910),(1197,328785314464317460),(1199,531457195314110505),(1203,3578997135614385790996),(1204,532512),(1205,138546787041320),(1206,3837377677627759034388),(1208,6913040425),(1209,3726679198787327729689),(1210,59380540940329),(1211,486444290798067748),(1212,35738288889881),(1215,4362559543),(1216,53332488560672),(1217,463906499706937385),(1219,4362412064),(1220,125909249663117),(1221,35738087776304),(1222,50583374045204),(1223,53330676416541),(1224,4362313753),(1228,53330676359197),(1231,6510092317),(1232,3579060193705750372372),(1234,391847256133091353),(1242,8389435451),(1243,3837359656632314044433),(1250,68725986779165),(1252,391843405828882440),(1254,8523849820),(1257,531472590490353686),(1258,67626139820100),(1259,68725651447876),(1260,139103993372868),(1265,3763460089245669244944),(1266,69827377856604),(1269,563017030879158357),(1270,53330676359193),(1272,4353823444802960932889),(1275,46734680629268),(1276,486445941138989091),(1280,68725651447828),(1283,382846103252606981),(1284,69827377766429),(1285,1053962173263855674),(1288,4362584105),(1289,130299107868720),(1294,55531042054180),(1295,1053962173263904832),(1296,3837377677625947004933),(1299,486411302160539665),(1301,328789163828871193),(1303,2576128492272046993798200480104454),(1306,69827176489022),(1309,69823350923312),(1311,69825901060151),(1313,436895898602283033),(1314,1053962173263822902),(1317,486445941139456041),(1319,4362313745),(1321,436896998315237401),(1322,100063477383175),(1325,572022027821768727),(1326,53332421550100),(1327,58830852235300),(1328,69827176489054),(1330,1053962173263708200),(1333,105784551419031454325391380),(1334,58830852235305),(1335,6174711875),(1336,21103969149527676949783973099494047750),(1337,69826907693103),(1340,468400752277348360),(1341,572022030372134943),(1342,436871705521168396),(1343,837769594772832323),(1345,1135035763589218428),(1347,16979066908),(1349,25692736069540179337207812),(1351,1126035162142490787),(1353,2147688455),(1356,35738087710761),(1361,69823350923305),(1362,68727664713805),(1366,3837251568591855493145),(1368,90067814621112394540400669),(1372,35736879570961),(1374,68725584339012),(1376,8389582956),(1377,68727664812117),(1378,8523522113),(1384,531457195313979417),(1387,499956736397221924),(1389,56628808589347),(1390,68725181227028),(1391,69827377668125),(1394,3984965149814021595204),(1402,14499438109751106387972),(1406,184665178854596613),(1412,1135009372893569078),(1413,572022030372397118),(1428,53332622778400),(1429,887268507200053349),(1433,101553827599752209413570576),(1435,314470320990737138909272211462),(1440,8389353501),(1442,135804183290052),(1447,3800421139085892444185),(1455,59380607361033),(1457,572010485097562141),(1460,486445941139071012),(1461,3984965149813551693844),(1473,14832083052),(1474,495452589698654230),(1477,69827377766485),(1482,1053968221517553861),(1483,15905824860),(1490,1067482317055287450),(1496,486444290798067732),(1499,14462679743887837822992),(1504,8389353557),(1508,12818325552),(1512,26391030841352),(1514,463922444504834121),(1519,454903697760395289),(1528,12818325545),(1530,531485236149411907),(1533,11274821639),(1535,60480119676993),(1536,138549807513654),(1537,3837386685926861209608),(1542,59380608049219),(1543,237708971094869580593655521284),(1554,57179973951495),(1555,837769594772398143),(1556,837769594772398121),(1561,391847256401567769),(1564,139101106339898),(1565,1031443076219478185),(1567,382851050518061083),(1569,8389304397),(1572,50583642480660),(1574,68726859563056)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2482633 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220c0ef8115051d 0x1e740e184250852 0x225c423877900be 0x77a02fc1c70fee) (w 0x45630d83e907c6 0x9bc3ce80d50422 0x71c3fb805f111a 0x225c3ed885b0356)) (q (w 0x6fc124819080bf 0x1b9431a82b50cee 0xcb401e8703059a 0x4543b189d3064e) (w 0xf4413387f701aa 0x1e7429c888303be 0x15d43b0888d0c32 0x9bc00c87db10b6))) (q (q (w 0xf63ed889700be 0x17e14280830235 0xf0c06a81591021 0xd241ce888d050e) (w 0xe043bb830d07b6 0x1bcc00c853d0a46 0x75c05d86a3036e 0x211c3bc841f033e)) (q (w 0x14c23c82d707d2 0x186c00d8bdf112e 0xbf4199401b845a 0x16fc20083e70076) (w 0x25600c82cd012a 0x10041f3833d0101 0x14c1ce4115859a 0x204414c882882b3)))) (q (q (q (w 0x64c4084191812e 0x70e10d84208327 0x11b2035c3b900d5 0x9bc3fb87db1306) (w 0x8dc28441c784ca 0x18cc4eb863b0716 0x8465e084671586 0xa2c133c94b1019)) (q (w 0x1e62142c293112e 0x115c2f942999322 0x1f5c132803885eb 0xa1414c82d704de) (w 0x209414382668073 0x186c4f842678072 0xa6627b828e850b 0xb5e2a785c91899))) (q (q (w 0x13602686510415 0x225a0c3c1870bd9 0xe441282670522 0x16342c585708073) (w 0x69411482088417 0xe4120855b005a 0xf9c0c2420981e2 0x2d7c6074185859a)) (q (w 0xc1418381d90bde 0x99e11b85630a2e 0x5e01c85a9002d 0x3c400b833704cd) (w 0xd4401c85a9034a 0xa4c01c82091052 0x5c14987da802f 0x27e41d940178412))))) (q (q (q (q (w 0x82630c8563124a 0x2f2133c10f0f39 0x2b5c5368195063e 0x186c04c819f03a6) (w 0x25545b480b31442 0x31342d989250ed6 0x8b41a88563034a 0x1e2401c88150ea6)) (q (w 0xd4205ec275002e 0xe405c82670046 0x5e01680bd002e 0x11d401c81330ed5) (w 0xe42388377002e 0xfc406489228173 0x29c08f40bd81f6 0x26c21540a789c2))) (q (q (w 0x1aec398805700ea 0x118405f8c4880eb 0x8403a81ad0d4e 0x764536851713f2) (w 0x6942b1897712ea 0x1d4c07880758b52 0x17a204dc22d102a 0x2cc34181ad176e)) (q (w 0x25dc4c68461075a 0xc142d48b6912ea 0x6942b180c312da 0xaac0a980a6823f) (w 0x10a421084010832 0x208410d82fd0662 0x25d440c82cd023e 0x1d4c04d810f12ee)))) (q (q (q (w 0x8b40d28959102a 0xd8a04dc3570b52 0x16a40d285630896 0x29e04d83770916) (w 0xc241d986f7095d 0xe344fc81dd0bfe 0x181c5258a6d0a2e 0x18645ef8a2703ee)) (q (w 0x20543a9882107fe 0xe42d481a50ac6 0x154053810f0e1e 0x8b404d83770916) (w 0xe400b80b91052 0x29e23a89088137 0x2e601c8377002e 0x223208fc3c90b79))) (q (q (w 0x49420d898d12b2 0x261c0fe82970252 0x24942e082cd1422 0x158c0d285a917fe) (w 0x64a092c2370072 0xa5c1328421076e 0x4a610d8a1107a6 0x4a44ac8bc90841)) (q (w 0x8dc09283d30436 0xddc04d80170172 0x8dc01180748173 0xd5c05388470ef2) (w 0xddc04d80170172 0x60c13340758072 0xe41bb80750046 0x5200bc09b002e)))))) (q (q (q (q (q (w 0x11dc2d840158912 0x5c238803880eb 0xfb41f3808c802f 0x5e00b802c811b) (w 0x6a40dd409b84de 0x25dc5d88ae50a1e 0xbfc2b085b3157a 0x1a7c06182928173)) (q (w 0x2e4414895906ae 0x16cc11a40b98ea6 0xa4c092c0391052 0x2e440a85428253) (w 0x594455839a8267 0x2f42bc84010d66 0x115c15587051892 0x30c2ad85eb0ea6))) (q (q (w 0x138205ec21b07a6 0x86405e828d029a 0x86c21482fd0842 0x2f64ac87e107a6) (w 0x15e4339811f09c5 0x127c1d8845702ae 0xf443b1898d01f6 0x206405e882101aa)) (q (w 0xc142f589590172 0x1f842d48b6b060e 0x26c3c480c30ab6 0x4cc41483570072) (w 0x26c3c480390252 0xcfc0df40b986ee 0x1c4c22f8145050a 0xd9c0d086e11042)))) (q (q (q (w 0x2554012845701de 0xbe42fe863d0c76 0x169447d80750cce 0x16cc40a855b0a86) (w 0x74401c80259052 0x26c3f08789002e 0x28a03ac1290172 0xce4032823302ca)) (q (w 0xb4c28783cb0676 0x103c20985fb0bfe 0xb32032c23d01aa 0x105421085c1170a) (w 0x269414b8065093e 0x208402a80d5047a 0x20543a988190e1e 0x1f8430d809b0f12))) (q (q (w 0x65c2cc848b0252 0x1d42ad89590172 0x127c07540658072 0x354217848b0c36) (w 0x28e3c487e11042 0x28c20a858b0579 0x15411e89a5052e 0xfa43f087891042)) (q (w 0x10bc4ac81970916 0x81c1a580ee8147 0x19421780a30436 0x25642458197039e) (w 0x19605c809b00ea 0x4a403283570049 0x74401c87e10172 0x98c04d8789002e))))) (q (q (q (q (w 0x18fc0fa4025802e 0x8c13388fb014e 0x9404d803906ee 0x1d62ad817c80cb) (w 0xe403283e9004a 0x26c39f878b0f3a 0x215c60680748137 0x48a03ac0390b66)) (q (w 0x24242ce8c0d01c2 0x28e2d986610c7a 0x19842fe8a5500e9 0x16cc30d824707d2) (w 0x1d603280250072 0x10bc20382f90b49 0x19401c80b700ea 0x1d6012809b1322))) (q (q (w 0x2dc387828b0321 0x19404d807501e2 0x1d6012809b1322 0xfa401c855b0145) (w 0x9404d899100ca 0x5c0e8807512d6 0x9bc4c8810e80cb 0x5c01280650526)) (q (w 0x961d88762802f 0x19606a81271391 0x10c41f38015102d 0xf9c200841a802b) (w 0xa3c00b4075859a 0x100c0b080708137 0xe400b8471034a 0x26d43e1409b8136)))) (q (q (q (w 0x5c01c809b050e 0x99c13680168137 0xed444140a38136 0x9540d380c50192) (w 0x8f44d2888d032a 0xb0c16288110126 0x186c2b18847052e 0x20bc2ff82088127)) (q (w 0x8b42d4860717be 0x86c4468563034a 0x1f6c01c8847093e 0x220a053c0a30136) (w 0x10a422b829d01ee 0xf2413484e3085e 0x2f7c1f6885b1506 0xfe4116842102fe))) (q (q (w 0x170416382cd00ea 0x100c3fb8093082a 0x29c01c82610fb6 0x9ac00b80a30136) (w 0x17046264093802e 0x28e1e981c28137 0x5a053c55b0071 0x118a00bc0930522)) (q (w 0xc0c005409387f2 0xf6c2a2400b880a 0x48404040b98c22 0x6cc1e285c10332) (w 0x62c1cb838f0356 0x158c53688150ea6 0xb3427485ff1032 0x25c450e8a4b0546))))))) (q (q (q (q (q (q (w 0x1dd42d48563072e 0x1474252831c817b 0x7640ea82250382 0x1bc437186bb00ae) (w 0x24944fc80070d4e 0xc1452f85650ebe 0x11a41fa819d023a 0x297c12c40078ac6)) (q (w 0x186c4a482df0d72 0x2ffc1148b690166 0x16a449981a5124a 0x2f405940578ac6) (w 0x25c42d487530bce 0x6942b1822d00ae 0x15e01680170072 0x98c3c382050f09))) (q (q (w 0x2f639f878b0506 0xefc59484390bc9 0x3861828ae4818b 0x3ae4a184c50809) (w 0x2f207bc26f00ad 0x1e7205ec96902ea 0x3dc09280bd0a1a 0x7d205ec057002e)) (q (w 0x17ec26040f79166 0x1d2c3f78661049a 0xb8410f822f04c6 0x2b040ba88b91166) (w 0xa2c0c940f781ee 0x2f614980bc823b 0x5a08fc1db073d 0x290a090c0bd133e)))) (q (q (q (w 0x2ec0804123827e 0x1dfc091828900b2 0x24940d0850f114a 0x13ac2ad85a902d2) (w 0x164137878880b3 0xcdc40a875303a2 0x32410a84dc8203 0xdd407d8821093e)) (q (w 0x30c234816914a6 0x48e13787890202 0xf6c21284470e3d 0xa2406086b2824b) (w 0x228c3f080cf1342 0x4944108263114a 0x1e240b4812306ee 0xcdc3a9895904de))) (q (q (w 0x404166855b0b52 0x40627b88288183 0x15c00b80390182 0x4aa060c121017a) (w 0x18341d480bb020e 0x9bc3c481690282 0x17bc10185c303e6 0x1ac287877f0bca)) (q (w 0x1d4c27589250342 0xe42d48561102a 0x312083c819077e 0xb342d48561009e) (w 0x1e244b9837702d2 0x41c080895904de 0x2f409080c11032 0x15e00b803900ae))))) (q (q (q (q (w 0xa3c02b40bd8522 0x31613680568183 0x42c1d4814704ed 0x80c40885c303da) (w 0x5043bf85e50bde 0x68403582871652 0x16449283bf0056 0x1de43ce884702d2)) (q (w 0x30420b85a90a96 0x2f40628057002e 0xae01c89710072 0x119c1d286f90165) (w 0x158c0d285b30ed6 0x2ce135805680b3 0x32406a823b1119 0x2ce059802c818b))) (q (q (w 0x16a40d280f1000d 0x342003c8470ef2 0x11a4003879d0186 0x157c2d480bd1106) (w 0x30400b80b30072 0x1be405e8368800f 0xe402b800707d2 0xac05980590166)) (q (w 0xfa003c0170072 0x5e16680310802 0xae06480f31205 0xc623285b501c1) (w 0x116a01fc58500d1 0xabc2f886ed0632 0x1c47e803880af 0x1a6198805680b3)))) (q (q (q (w 0xabc1bd803f07f5 0x1914297403f847a 0x1d8410b84348167 0x9f205ec5710416) (w 0x52c2f7823305b2 0x77413d8109021a 0x306322827903c2 0x32623983bb0725)) (q (w 0x171a068c29110b5 0x297c0d68a7100f2 0x2743bf803112aa 0x16a40538007181a) (w 0x13044f140798072 0x3863bf85ff081a 0x1c01c84ed070d 0x69403c877481e7))) (q (q (w 0xc740fc40798072 0x173459b8a2f03ca 0x1dfc1cb83070dd2 0x29b428b836b074a) (w 0x274018841d13f2 0x69400380a70b52 0x20ba018c22d0072 0x1c9c2e6861f01c2)) (q (w 0x18542d484a712aa 0x1c4b881a5014e 0x8460740e18072 0xadc153402196be) (w 0xf1c228811f0e26 0x143c0d082330706 0xb5445585e70bca 0x16a42e484eb124a)))))) (q (q (q (q (q (w 0x1c01c80a70c2a 0x145c15180208203 0x1dd4065839703b2 0x69400380a70b52) (w 0x152010c22d0072 0x125c198810780ae 0x20543a988191042 0x29c30a80391052)) (q (w 0x426003800301f2 0x15c020410b8522 0x216c44684970662 0x4240858779108e) (w 0x29c30a80390006 0x11742494057800e 0x5a408980f314e6 0x12f43bf8a8700aa))) (q (q (w 0x20543a987c504de 0x29c30a80390b52 0x25ac148800701f2 0x193c224405780ae) (w 0x2084018837702aa 0x20a440a87531032 0xe4003897101f2 0x2f42079c05701c2)) (q (w 0x8b403c8033006e 0x55422784488067 0x1c40b78425118a 0x1fdc44680310662) (w 0x1de4423885b087e 0x38407980330522 0x1c01c805712e2 0x1c07c88e08063)))) (q (q (q (w 0x185407c81068067 0x8cc4f14057800e 0x19e44e982b50bce 0x1d8c06a86350962) (w 0x5ec09a80571042 0x205441485a90202 0x3e43e288190ea6 0x29c019803104ce)) (q (w 0x15e01c80070c2a 0x1e60778b2b08a9 0x1e4410830f00a9 0x15c1bb848b090a) (w 0xe42d4803304ce 0x20a440c8031014e 0x1f82019c00701f2 0x1f14019805784c6))) (q (q (w 0xa44019c00701f2 0x1f6c135803280f3 0x9943f0403380f2 0x1d4c40a802100f3) (w 0x1c01980f90062 0x99c09e83508043 0x1c07c80390042 0x8613680330062)) (q (w 0x74c60680370195 0x8b4010826706a2 0x16a40188033034a 0x8600380a70072) (w 0x2d8c0898a2f0d41 0x20a4543805500d6 0x1dfc07c8753102a 0x18542f285c50406))))) (q (q (q (q (w 0x841df80390b52 0xa4a018c007014e 0x20a43a9881503ce 0xe401080f90b52) (w 0x2144104033800e 0xc9401c40cb861e 0x30e2070c007014e 0xddc19b87e10196)) (q (w 0x20a413782670066 0x8407c87c50062 0x3e43e28263000e 0xce1488031800e) (w 0xc2077c1e7051d 0x1ac1d440f384da 0x17143bf80e116c6 0xe42d483bf0bca))) (q (q (w 0x29ec1478007014e 0x1de401882871022 0x18540108033108e 0x21404b406b800e) (w 0x3004042c811055e 0x1ac0778883050e 0xcc3bc88470fb6 0xe42d4803101e6)) (q (w 0x1e0108337000e 0x28741a883bf072d 0xe40108007034a 0x10fc038400780b2) (w 0x1fea018c9eb0043 0x25e2019c7e10196 0x1fda01cc033184e 0x35c1074059810a)))) (q (q (q (w 0x21611c872c80d7 0xd1204bc3af09c5 0x141c003404b8096 0x108c32c82d0814f) (w 0x252065c0070032 0x6412f85210636 0x1f0a04ac0070a72 0x25414386610c7e)) (q (w 0x54427b84030b5a 0x1944e640e1851e 0x641db82d080cb 0x14c03240ef800e) (w 0x1341ec841080cb 0x256c07e832d008e 0x2ec20f404781aa 0x2d043a788010de2))) (q (q (w 0x181c2ce819f10d2 0x14e42b4822d1296 0x1f7a026c007050e 0xa3c143804d1296) (w 0xd342b7404d81c2 0x92c3e040bb8112 0x230c07440e18f8a 0x386003863901c2)) (q (w 0xca079c9ed0311 0x16643b680f31852 0x3e6003828b125e 0x92c40c80651041) (w 0x19446787e080cb 0x14e422b80390196 0x38407c8a090cc6 0xe6003804d0c72)))))))) (q (q (q (q (q (q (q (w 0x22cc3fd874f0e11 0x23604682d080cb 0xc6c03287e101ee 0x3a429085990516) (w 0x1c078801904be 0x1f043a3870880cb 0x16fa032c0650f8a 0x148401d831b0802)) (q (w 0xb3400c825f01d2 0xccc14f80cb800e 0x19405b85390e1e 0xacc2c44065800e) (w 0x2062032c0650516 0x53c0b4846f1302 0x1f145cb80e881c3 0x3de003814f08de))) (q (q (w 0x32c19980ef0529 0xa0207cc0070a72 0x1f143e0874702ce 0x9c207bc0f701f2) (w 0xe403280f703a2 0x75a01cc04d01e2 0x14c4a985c10ed2 0x8b400c885b06ba)) (q (w 0x2ac1ca404d800e 0xe14062875902e6 0x15a430d8607009a 0x2ec0034065800e) (w 0x216c2b6804c8157 0xc44682c10156 0x162055c7db0fee 0x1c29c80f1050e)))) (q (q (q (w 0x204202cc26b0156 0xcd40328613076e 0x134044834d070a 0x1c2b482cd0032) (w 0x11fc1ee805c80cb 0x2a202ec3ed06b2 0x138c03080930816 0x10141cc801b0c1e)) (q (w 0x2e544c484890a46 0xb8c17380751506 0x3c413587db05ca 0x17429c885b0806) (w 0x1fdc0038019059a 0x9ac3ed805900ca 0x18d200dc7f7051e 0x163c168888d0666))) (q (q (w 0x148429c831b0b7e 0xa9400c825f01d2 0x20d400387f71052 0x16641487f7054a) (w 0x14e4199831b0119 0x6412f80cb0a42 0x1641388061800e 0x3c401c801b1052)) (q (w 0xe614387868037 0x6c13685ad1166 0x184128878280b3 0xfa425e87890e7e) (w 0x1d2c12887c080cb 0x14e400340758fc2 0x4c45fd821c811b 0x24e1f48075005a))))) (q (q (q (q (w 0x94c12b820d00d5 0x19840d585fd003e 0x184c41085c10172 0x3bc0cf8c4d010a) (w 0x20642d688b30ff6 0x186c16680190ea6 0x1ae0038569045a 0xb40358bfb04a1)) (q (w 0x24c00a807507d2 0x1ae046826f07d2 0x100408a851b0075 0xccc5c18363172a) (w 0xb34137801901de 0x1c1a785ad011a 0x1940a8806a80eb 0x1f6a02cc01b00b2))) (q (q (w 0x20a43ce826f02ee 0x26644c5805080cb 0x2e52035c829046e 0x1c00c8523022a) (w 0x146c26c8362810b 0x170420d803b006a 0xa5c04285990bce 0x6407783331422)) (q (w 0x8dc046885b0ada 0xd3c166826f0fb6 0x1ac08c8007002a 0x1f6c136882900ca) (w 0x1643fb879d04de 0xc5400340158036 0xee27d80068037 0x1a02cc523000d)))) (q (q (q (w 0xc8400340658a3e 0x24e2dd800680d7 0xc2a054c0a70619 0x148400340ab814e) (w 0x2ee2dc80068173 0x1b22062c93d000d 0x29c1d540cb814e 0x3e64c4800681ef)) (q (w 0x1a07ecb95000d 0x27640034101903a 0x42661d8006820f 0x1a085c62f000d) (w 0x224003410d900a 0x46605381368113 0x1a08fc541000d 0x3a400340198032))) (q (q (w 0x4862eb800681d3 0x1a091c25f000d 0x1c2c00341258ece 0x1ee03d8006824f) (w 0x1a007c00f000d 0x1db400340ed81da 0x4ae0de80068253 0x1a098c53d000d)) (q (w 0x161c0034133951e 0x4de1c28006826b 0xe9a09ec2a1000d 0x4e4003413f814e) (w 0x1fe03f80068273 0x1a0a2c34d000d 0xdbc003414b86e6 0x54e15d8006829f)))))) (q (q (q (q (q (w 0xf2003c5d5000d 0x252c400403d814e 0x5561308014814f 0x16fa0b0c2630059) (w 0xcd400387770b1e 0x4a40448145026e 0x58407080f2828b 0xf9c07e40e1828a)) (q (w 0x2a079c007080a 0xbc03180a50106 0x102c01a400b80d6 0x2040e5825b0122) (w 0x3e403781310802 0x1c3c19982630016 0x2dc079860f028a 0x1ac00c816f00ba))) (q (q (w 0x2dc14580f3066a 0x2e00c816f00ba 0xbc0f4805f00c5 0xdb404583a30592) (w 0x1134205811a805f 0x1ac0178401174a 0x1cac1ef80ed066a 0xa541db80ef0596)) (q (w 0x5bc02e814504c6 0xbe070800b0032 0x1cfc2b5817d0f11 0xfa40178035805a) (w 0xbe1318151028a 0x52c1fc840103d5 0x17605b870f0516 0x8b4077809b0295)))) (q (q (q (w 0x98c01682950ad2 0x640cd80e100ba 0xfa401a816f0392 0x544017814504c6) (w 0x2a8c028402f84ca 0x99425e40359322 0x20a413187db006a 0x2c02e819a80a3)) (q (w 0x26440eb804d0356 0x216c23c879d00a6 0x51413187db046e 0x640b7882900a2) (w 0x540aa802f04ca 0x5609982f08017 0x2e2017c56901c5 0x1fa026c0e900fe))) (q (q (w 0x100c04a4051877e 0x17e32e800a80bb 0xf5c3fe8a090515 0x3bc176861b05de) (w 0xf5c45787fd106e 0x1e2c17782ed05d6 0x18e02f87e30c36 0x2ab2035c8c301d1)) (q (w 0x1ac3e3806f8ada 0xba4175808d105a 0x1ae02f878b0c72 0x1f1c030805d1029) (w 0x1974046882d00de 0x17c3c582e905d6 0x1f8202ec06b00c6 0x5a44b4800f801e))))) (q (q (q (q (w 0x17e00582910526 0x17e02f826b0979 0x1412030ca1300b1 0x33404c8a7d00ce) (w 0x1bb41678b0b015a 0xf6c46a8801055e 0x1f2c42a86070582 0x1f4a031c0190eb6)) (q (w 0x19e03d801905a2 0x56411682f900c1 0x18c0338061877e 0xbc30a80190006) (w 0x1843f34063811a 0xbc00c80630f82 0xef402f808d0016 0x2ec1bf405f8016))) (q (q (w 0x4a4093842f024a 0x84c01940638916 0xa44031810f051a 0x13202fc00b00be) (w 0x52026c1230032 0x2ec07e83dd07ca 0x48c06280e90216 0x206200ac07b0032)) (q (w 0x84c14887c500c2 0x640468015005e 0x26641494061859a 0xa4400a87890f06) (w 0x3a00ac061059a 0x43c14882931322 0x5602f800b002a 0x211c14882131029)))) (q (q (q (w 0x5600a878b00ba 0x1ec09c80ed000d 0xc8c121405d802a 0x6402e80930176) (w 0x20b202ec16f00f6 0x17e17482eb00de 0x98c0178aad0f8d 0xba41758145105a)) (q (w 0x17400a800b0f16 0x2ec1214015802a 0xa1c53f405d8126 0x9bc00a40618c2a) (w 0x1f1c0bb87e280c7 0x2c030881500c6 0x18e132801480c3 0x211c005406180c2))) (q (q (w 0x16b428c40678532 0x20540468231105a 0x19e033800b108e 0x16b445980750ff9) (w 0x18400a800b108e 0x22400b400b80ce 0x7140904061830a 0x2e031800a80cf)) (q (w 0x2a035c23f0f81 0x64168406f8522 0x3a03ac00b00f6 0x1f203fc293131e) (w 0x1fa03ec0930176 0x1d4137806b045a 0x1ae037800b002a 0x3a203ac34f0029))))))) (q (q (q (q (q (q (w 0xb203ac07500fa 0x54c027828d1852 0x540358075069e 0x2ba035c06f0016) (w 0xf6c08082f30266 0x1ec00a8019084e 0x1d603582cd0016 0x1fe00c80bb0229)) (q (w 0x212040c3dd0255 0x3f403d80eb0126 0x9bc03f82cd0102 0x267c43a4081802a) (w 0xccc03f80810882 0x5403a808d04de 0x1be035806f0016 0x10c41ab845902a5))) (q (q (w 0x2c00a806b00de 0x5603d805c8017 0x2f2005c0630015 0x8202ec0190112) (w 0x8631c8ac30016 0x12441ad83a11651 0xd9c37f832f136e 0x17142d7831306ca)) (q (w 0x17d404e85ed0bde 0x1f6c2b683bf045a 0x1fdc08f885b01d2 0x844418779108e) (w 0xc2010c4090016 0x842cc800b0c72 0x8b402687da8063 0x11e442d83bf0bde)))) (q (q (q (w 0x842cc803100ba 0x2e2c19540218582 0x86010800b0eaa 0x47a018c3791051) (w 0xa44010404d80ba 0x20642b3805080c7 0x2b1441082c100ba 0x3a405c812f0006)) (q (w 0x2c1bb80190246 0x206450380e480a3 0x1d4c41080690232 0x29fc234819d0226) (w 0xa4c01683790ff6 0x2c1bb8615051a 0xc010806300a2 0xe0058063025e))) (q (q (w 0x8616683f900cd 0x1492028c6f70155 0x15c408f805d8b82 0x27aa031c0890032) (w 0xbe42cc846713aa 0x220a033c0b900ca 0x23aa034c00b09ee 0x1aac06381a30b2a)) (q (w 0x20444af81af0622 0x11e4116819f050e 0x1d7c2f987790fb6 0x1a4234819d14de) (w 0xa1c3ef40698c36 0xa3c03487f7138a 0x77a034c29104d6 0x2c1bb801900ce))))) (q (q (q (q (w 0x19e034812304de 0x1f0c40887fd0421 0xddc4bf8bfb0516 0x19c03481890016) (w 0x1ac06c87f680d7 0x1ae005806906ee 0x1f6c037c9991051 0x2c034837701b2)) (q (w 0xa4c033c06b00ce 0xfbc1e7812a80d7 0xbe4005837708d2 0x133435340758216) (w 0x6bc031835b1042 0x257c0cf819d0ebe 0x11a402a8569045a 0x205430d800b06ee))) (q (q (w 0xb3403a87c50ea6 0xc444af805480c7 0x281c0cf819d0d56 0x8b44c0815d02da) (w 0x1f14031802f1032 0xddc23488150ea6 0x186c16680750016 0x267c3f04063933e)) (q (w 0x1a4001806b00c6 0xf84095400380ce 0xc0402540638582 0x3a42cc892e8097) (w 0x2c147803080cf 0x11e427a80c080d3 0x204411e82af007a 0x16640e88615050e)))) (q (q (q (w 0x48c05c82f901d2 0x1de400588830032 0xf603487f7108e 0x220c01e80051051) (w 0x602002c00b00ce 0xafc1dd8a790bc2 0x14c4ad87570096 0xcbc535804d10b6)) (q (w 0x1c0c3948047111a 0x17d434185eb06be 0x99c14780c308f2 0x220c42387790c2a) (w 0xf63fb87db0016 0x13d417d85af0191 0xf201fc2af007e 0x140a8803104da))) (q (q (w 0x1e1a002c0030016 0x22cc145818f0046 0xa3a018c3770b5a 0xf620180710886) (w 0x1401880478016 0xddc221800b0006 0x2c0018005008e 0x1fec3fe81788063)) (q (w 0x3c414586610c7e 0xc402385ad06ee 0x110c0058003000a 0xc002804706ee) (w 0x9bc0ef40318016 0x102023c00b04d6 0x107c2f580f712be 0x181c14780c30d06)))))) (q (q (q (q (q (w 0x11e44238779033e 0x2c116861b1106 0x1063fb80470fb6 0x106020826d0f39) (w 0x2ccc12485810ba5 0x2102025c61b0292 0xd940eb859f0682 0x2d423083f3049e)) (q (w 0x1aac57a819d017e 0x2ac40258a07187e 0x1af437387170e6e 0x56c356835b06be) (w 0x261c5088a4f044e 0xedc30983cf0516 0x8c4bf819f1022 0x1f6c11680411052))) (q (q (w 0x211c3fb8479008e 0xb3401888830ef2 0xc0058019000a 0xc6503803e800b) (w 0xfe03d80930f2d 0x6432d860b0209 0x1d1403e812300f6 0x15409780e90176)) (q (w 0xc1488377158a 0xbda020c0050016 0xf9409a40478032 0x53404b404b80f6) (w 0x12041ac8421116e 0x12c1788137001a 0x8414681eb008e 0x2ec02082cd06ae)))) (q (q (q (w 0x64074810b0126 0xc002829100f6 0xd6c0d18044801b 0x35c52d813f0196) (w 0xabc37680b3015a 0x20841e8828d0ff6 0x1854026822d033e 0x4bc2fa85690ea6)) (q (w 0x2c1bb8ac50f8a 0x1fec01882928043 0x1f140108819051a 0x2b1409788150ea6) (w 0xa44006800b06ee 0x1742164021800a 0x1ec24083590ce6 0x53a018c56906ae))) (q (q (w 0x5e2008017039a 0xfc3e28031143d 0x13fc00b403186ae 0x5e1ab807f00c2) (w 0xd642108bf10059 0x1061ab82cd00f6 0x299452281171415 0xa3400b80310082)) (q (w 0x841668357007e 0xc0028291001a 0x1615687828007 0x2c14783790311) (w 0x8c3c58178801b 0xa3c0ef83770482 0xc132800b001a 0xddc56f81de801b))))) (q (q (q (q (w 0x1c200bc00b04c2 0x2c27b84030886 0x110c1bb4017802e 0xc00680170016) (w 0x3413081de801b 0xc13280030016 0xfca00bc293001b 0x2c1bb829b0186)) (q (w 0x5c05c82f904ca 0xf3c14880190112 0xc006807b000e 0xddc521829a802f) (w 0x1c1e7829304ca 0xc006829100f6 0x149402c40218016 0x1a0c1f88461166e))) (q (q (w 0xfcc17c82fb04ba 0x10dc18b40238186 0x19cc00a806300da 0x1d4c0118357007e) (w 0x140d88353102a 0x98c017816f0536 0x1c1e780170526 0xc148837700f6)) (q (w 0x8400680190016 0x100417e82a88063 0xc422b82ab131a 0x20543a9802306ae) (w 0x140d883530186 0xa441bb80190536 0xa4c03d8007079e 0x34010802f0016)))) (q (q (q (w 0x9940018263002e 0x8cc06e40038006 0x2a942f282b5056e 0x18e43a685c905ae) (w 0x1e51f8002800b 0x2e21780b70219 0xc2d6854f0009 0x1de400487f6800b)) (q (w 0x5e001800d908e 0x220a00cc4250211 0x9843fb80190232 0x211c3bc8409051e) (w 0x220c00687da8033 0x91c06f400d8006 0x3ec57e819d001a 0x4f444184690186))) (q (q (w 0x5a400c87db0aae 0xa64423879d0c2e 0xc14783370812 0x3fc2e58650801b) (w 0x211c03982570952 0x3540db828f02d2 0x22343fb82c70006 0x9ac13080030fb6)) (q (w 0x342ec82990f3a 0x432006c26d0006 0xb8c20d4019885e 0x6c5a280590b16) (w 0xbd400c401b8076 0x14428a4021801a 0x3401e40239886 0xb1a010c02102a2))))))))) (q (q (q (q (q (q (q (w 0x8413585c904c2 0xf9c00d402f8006 0x10bc00c84891506 0xbc2018021024e) (w 0xf44012400d801a 0x1f6c13080168037 0x1e74006888304d6 0x61a006c26d0042)) (q (w 0x185c0b48bf51526 0x5e001854f0b92 0x1dba006c2910019 0x804293402193ee) (w 0x12ca012c00303fe 0x8cc0a3843d06be 0x28d453089e50442 0xc2d6863905ae))) (q (q (w 0xc602f878a805f 0x105201dc2071011 0x7bc14b85ff0b22 0xca4268807704a6) (w 0xf600185550c2e 0x2042020c00d01a1 0x5441488287000e 0x341438800808b)) (q (w 0x12e14887f6808f 0x11a022c04502a2 0x34c01d40479296 0x21a423a85fb00e2) (w 0xa3c2f985ad0cc2 0x3400982870ffa 0x100c023854f0c2e 0x252c14c80390006)))) (q (q (q (w 0x139c0dc4039808a 0xa3c0b48141114a 0xa1c4088ad10a5a 0xe440248617008a) (w 0xe402083bf184a 0xa44001800d0a9e 0x1f6a01dc03903c6 0x106148803904d6)) (q (w 0x4b4103800900e1 0x100c0098779108e 0x11401c803b04ce 0xa44001800d0082) (w 0x2613680390096 0x36001837d010d 0x63a004c2610011 0x205413187e108d6))) (q (q (w 0xa2c01940398012 0x1f4a019c00904c6 0xc3e387cb0162 0xe400580328077) (w 0x12019c00904ea 0x8cc25882b9169e 0xe244a58727004a 0x18e45c582d7005e)) (q (w 0xc30e87530b92 0xa4c0ef40058012 0xcc1bb8005004b 0x2042017c009097a) (w 0x309c149874d1476 0xbc118828b04c6 0xb5c001402f8006 0x1f1411682750067))))) (q (q (q (q (w 0xd43ed40398012 0xe411882930066 0xbe00484bd005e 0xce0048263001d) (w 0x240a8800f1051 0x1c02a403584c6 0xddc25e800503be 0x2402b8009006a)) (q (w 0x1ec0278196800b 0x172429280078012 0xd9a01ac0030a9e 0x63438983f108c2) (w 0x14da01cc003078e 0x9741b88a8b036a 0x842cf803912b6 0x1a0c30385ed0bce))) (q (q (w 0xd41bb80c30686 0x8b407a8829002e 0x153c00287c502a2 0x12f440a87530b92) (w 0x26440048003005e 0x1600484bd005e 0x3a00bc0090141 0xcc41440218012)) (q (w 0x1bc2017c00909ee 0x154001852d15b6 0x205441088a3019e 0x5a457e88a50ea6) (w 0xce00484f71052 0x259c029802b01fd 0xf6c09e80131032 0x20a401083cd0066)))) (q (q (q (w 0x5a401787c509ee 0x243c48005002e 0x8ac1ba40218006 0x260452e80fb00b6) (w 0x30c52988a508d2 0x841bb801702d2 0x185c3c48815000a 0x8600480030a9e)) (q (w 0x2ec1e6800d06d9 0xfc03d8007001e 0x1e004800511ca 0x206410380d31041) (w 0x153c30b88150026 0x11dc00c80030012 0x198433385fb08ae 0x1400388290b5a))) (q (q (w 0x2400b80210f12 0xaa42f5801a800f 0x14b41e683d30fc2 0x20a4010800500aa) (w 0xddc00b80c315ba 0xc0048789000e 0xfdc17c81068027 0x287c05d867308ae)) (q (w 0x239401f8013001a 0x30c56e882900f6 0x8400b800706ee 0x1e0048789000a) (w 0x98c08e400d8a1a 0x1c16e89870fb6 0x18fc047824c8027 0x9fa00bc0030bf2)))))) (q (q (q (q (q (w 0x1e2c003801987d2 0x6e001800d0e7e 0x3400d82930f39 0x344cf8006801b) (w 0x1fbc0588662801b 0x155430b87e31612 0x10ec404401b8006 0x16b44a582db0cc2)) (q (w 0x98c053801b0462 0x2c2ce870f07d2 0xa4c00680b70516 0x1f0a00dc003000e) (w 0x154430b803b11f2 0x114c1aa40218006 0x2b6c33185b7092a 0x215431f88b31532))) (q (q (w 0x261c2ce875b1002 0xae00186171572 0x198c08884450e0d 0x5c37382451166) (w 0x1b641af86ab049a 0x29e401b81b70d9e 0x14c51583710446 0xfac55c815f0056)) (q (w 0xc411489871422 0x167400d85510042 0x2c38783e90c2e 0x3405b828b000a) (w 0x30ca00dc003000e 0x8640887f70326 0x300c1a383830151 0x2a6436786f707d6)))) (q (q (q (w 0xca42aa87790026 0xc02980070452 0x223401082630fb6 0x1c3c00d885b1022) (w 0x2dc005828b0526 0x2644003800d07d2 0x1e2c00c400b800e 0x2c00682670e7e)) (q (w 0x5a005c003000e 0x1e0c4c38a1102c6 0x5c42aa83c104c6 0x280401383fd0046) (w 0x142338ac313ae 0xd4c39f878b06ee 0xc00386170016 0x4ec15840058012))) (q (q (w 0x8c42d6896905b6 0xd4c39f80030a9e 0x110c00280070016 0x16004800b06ee) (w 0x267c004800b004a 0x1c1a9800504ce 0x1e07880058016 0x199c17084cf1081)) (q (w 0xc11885ad0a9e 0x13dc004865d0312 0x14219810c8017 0x4e1328004801b) (w 0x2c14981c71051 0x5e0048003000a 0x7ec004800b00de 0x3a00cc0050016))))) (q (q (q (q (w 0x14004801904ca 0x8c44c78016801f 0x9bc002400f801e 0x95a00dc02d002f) (w 0x17f41d4894d0286 0xa2c5a0866110d2 0x172c0db8bd116be 0x16b430b85e70b86)) (q (w 0xc00d822d0a9e 0x20544a587fb00f2 0x20a400480050ea6 0x7c40be40218012) (w 0x185c1f48bfb04ca 0x1400180170a9e 0xd6c34781028047 0x293c4c3815b02ae))) (q (q (w 0x7c40880430516 0x6dc00e863117a2 0x153c30b800f0862 0x211c3bc801b046e) (w 0xc00280210046 0x140108023095a 0x4400a80648047 0x122c0068361120e)) (q (w 0x10c41a780170046 0x160028003001e 0x16002800906ed 0x12006c0090fc1) (w 0x153c001400f88ea 0x560db80028023 0x12011c3f10009 0x31c0024025817e)))) (q (q (q (w 0xae00380da804f 0xa016c6170005 0x170c001402f8b96 0xce1e880048063) (w 0x1201ac3d50009 0x3dc002403788c2 0xee29680028073 0xfe0018bd50009)) (q (w 0xa020cac50009 0x27a021c0070562 0xec40024045800e 0x1e0038148800b) (w 0xa014c0290005 0x2b6c001401d803a 0x260048294808f 0x17ca001c2c70005))) (q (q (w 0x16b4021400f801e 0x6400b8bfb0fb6 0x4417082db0276 0x1f6a00cc0210462) (w 0x5e00c800f002e 0x2c4c3813b0085 0x5c07385ad05b6 0x2e01082310022)) (q (w 0xa2c16d80130325 0x2e01082310016 0x941b380370045 0x1b9c3538ab1006a) (w 0x540cf835b003e 0xc3fb802f0062 0x8c400880e703a2 0x56c0078847149e))))))) (q (q (q (w 0x840058017130e 0x2c00482730026 0x152004c2930007 0x2e0228003003a) (w 0x2e00580130019 0x1ab401e86bd000d 0x45c11385c11012 0xb840b58029002a)) (q (w 0x1ec16d82970146 0x244c7800306ae 0x4400d80e70082 0xfa003c00b0462) (w 0x1aac0128039000a 0x14207400d8066 0x3400080270056 0xec54c86ad0da6))) (q (q (w 0x1fbc3ef8033008e 0x5ac0ad80070fc6 0xa5c051802d05c2 0xc1ab807b05b6) (w 0x39c0208009131e 0x2c11880110036 0x1828d0026 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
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
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h60 h64 h90 h92 h94 h122 h188
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u89 := (R u94 (R u92 (R u90 Z1315 90) 92) 94)
  have u82 := (R u94 (R u92 (R u90 Z1325 90) 92) 94)
  have u74 := (R u94 (R u92 (R u90 Z1326 90) 92) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2482633 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4053,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u7 Z1137 7),(R (R Z2166 u74 74) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z319 71),Z4135,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1473 u157 157),Z2358,(R (R Z3235 u64 64) u191 191)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1727,(R u121 Z2529 121),Z3647⟩,⟨Z799,Z1905,(R u37 Z2712 37),Z3939⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4071,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u56 (R u22 Z1186 22) 56),Z2222,(R u57 Z3012 57)⟩,⟨(R u7 Z344 7),Z1558,Z2383,(R (R Z3316 u120 120) u124 124)⟩,⟨Z653,Z1758,(R (R Z2591 u82 82) u122 122),Z3752⟩,⟨(R u22 Z871 22),(R u101 Z1939 101),Z2758,Z3960⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4092,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u57 Z1251 57),(R u37 Z2284 37),(R u57 Z3116 57)⟩,⟨Z451,Z1580,Z2420,Z3372⟩,⟨(R u7 Z720 7),Z1831,Z2644,Z3896⟩,⟨Z943,Z2029,Z2806,Z3982⟩⟩,⟨⟨⟨Z191,Z4115,Z191,Z191⟩,(R u92 (R u90 Z1421 90) 92),Z2336,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z523,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2484,Z3501⟩,⟨Z765,(R u37 Z1875 37),(R u60 Z2661 60),Z3919⟩,⟨(R u22 Z1032 22),(R u121 Z2102 121),(R u56 Z2869 56),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u7 Z1146 7),Z2170,(R u121 Z2936 121)⟩,⟨⟨(R u71 Z328 71),Z4141,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u94 Z1530 94),Z2366,Z3259⟩,⟨Z602,Z1734,Z2547,Z3665⟩,⟨(R u1 Z814 1),(R u37 Z1910 37),(R Z2722 u181 181),Z3945⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4077,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u22 Z1193 22),Z2254,(R u121 Z3036 121)⟩,⟨Z386,Z1563,Z2389,Z3320⟩,⟨Z667,Z1773,Z2606,Z3757⟩,⟨(R u22 Z883 22),(R u37 (R u7 Z1971 7) 37),(R u56 (R u22 Z2766 22) 56),Z3966⟩⟩,⟨⟨⟨Z156,Z4100,Z156,Z156⟩,Z1352,(R u101 Z2304 101),(R u57 Z3124 57)⟩,⟨Z493,Z1590,Z2435,Z3385⟩,⟨(R Z728 u143 143),(R (R Z1844 u44 44) u164 164),(R u56 Z2648 56),Z3900⟩,⟨Z958,Z2048,(R u56 Z2811 56),Z3986⟩⟩,⟨⟨⟨(R u22 Z264 22),Z4119,(R u22 Z264 22),(R u22 Z264 22)⟩,(R u92 Z1428 92),Z2342,(R u94 Z3188 94)⟩,⟨Z535,(R u37 (R u1 Z1666 1) 37),Z2488,Z3524⟩,⟨Z771,(R u37 Z1885 37),(R u60 (R u56 Z2665 56) 60),Z3923⟩,⟨(R (R Z1072 u69 69) u86 86),Z2117,(R (R u56 Z2882 56) u184 184),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u71 Z1169 71),(R (R Z2194 u44 44) u171 171),(R u121 Z2942 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4147,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u94 (R u90 Z1539 90) 94),Z2370,Z3263⟩,⟨(R Z620 u5 5),Z1750,(R (R Z2563 u58 58) u178 178),Z3689⟩,⟨(R u1 Z827 1),(R u37 Z1914 37),(R u101 Z2736 101),Z3949⟩⟩,⟨⟨⟨Z88,Z4083,Z88,Z88⟩,(R u56 (R u22 Z1197 22) 56),Z2262,(R u121 Z3040 121)⟩,⟨(R u1 Z398 1),Z1568,Z2401,Z3324⟩,⟨(R u94 Z686 94),Z1799,(R Z2616 u179 179),Z3820⟩,⟨Z921,(R u101 (R u71 Z1997 71) 101),Z2770,Z3970⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,(R (R Z1362 u28 28) u155 155),(R u101 Z2320 101),(R u121 Z3138 121)⟩,⟨Z499,Z1598,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3424⟩,⟨(R u71 Z742 71),Z1855,(R u56 Z2653 56),Z3908⟩,⟨Z970,(R u57 Z2067 57),Z2821,Z3990⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u86 86),Z4123,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,(R (R u92 Z1445 92) u124 124),Z2346,(R u94 Z3204 94)⟩,⟨Z546,(R u101 (R u65 Z1692 65) 101),(R u57 Z2499 57),Z3613⟩,⟨Z775,(R u101 Z1891 101),Z2677,Z3927⟩,⟨(R u22 Z1083 22),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z2919 57),Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4067,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u71 Z1175 71),Z2218,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R u7 Z340 7),Z4160,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1554,Z2374,Z3306⟩,⟨Z632,Z1754,Z2573,Z3742⟩,⟨(R u65 Z853 65),(R u101 Z1934 101),Z2753,Z3954⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4088,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u56 Z1201 56),(R Z2274 u124 124),(R u57 Z3106 57)⟩,⟨(R (R Z436 u74 74) u89 89),Z1574,Z2411,Z3351⟩,⟨(R u7 Z710 7),Z1819,Z2632,Z3854⟩,⟨Z932,Z2022,Z2784,Z3974⟩⟩,⟨⟨⟨Z164,Z4109,Z164,Z164⟩,(R (R Z1366 u28 28) u155 155),Z2330,(R u121 Z3149 121)⟩,⟨Z512,Z1614,Z2464,Z3449⟩,⟨Z759,Z1866,Z2657,Z3914⟩,⟨(R (R Z996 u28 28) u148 148),(R u57 Z2080 57),(R Z2855 u120 120),Z3994⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4131,(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R Z1469 u30 30) u157 157),Z2351,Z3231⟩,⟨Z557,Z1712,(R u121 Z2516 121),Z3639⟩,⟨Z780,(R u101 Z1898 101),Z2700,Z3935⟩,⟨(R (R u22 Z1099 22) u150 150),Z2145,(R u57 Z2923 57),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4054,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1139 7),(R (R Z2167 u74 74) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z320 71),Z4138,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1475 94),Z2359,(R (R Z3236 u64 64) u191 191)⟩,⟨(R Z594 u74 74),Z1728,(R u121 Z2532 121),Z3651⟩,⟨Z804,(R u37 Z1906 37),(R u37 Z2714 37),Z3940⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4072,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1187,Z2250,(R u57 Z3013 57)⟩,⟨(R Z360 u136 136),Z1559,Z2385,Z3317⟩,⟨Z656,Z1760,(R (R Z2592 u82 82) u122 122),Z3753⟩,⟨(R u22 Z876 22),(R u101 Z1941 101),(R u22 Z2762 22),Z3963⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u57 Z1253 57),(R u37 Z2285 37),(R u57 Z3117 57)⟩,⟨Z453,Z1583,Z2424,Z3380⟩,⟨(R u7 Z722 7),(R (R Z1839 u44 44) u164 164),Z2645,Z3897⟩,⟨Z947,(R u56 Z2030 56),(R u56 Z2807 56),Z3983⟩⟩,⟨⟨⟨Z192,Z4116,Z192,Z192⟩,(R u92 (R u90 Z1422 90) 92),Z2339,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z526,(R u94 (R u92 Z1633 92) 94),Z2485,Z3505⟩,⟨Z768,(R u37 Z1876 37),(R u60 Z2662 60),Z3920⟩,⟨Z1041,(R u121 Z2106 121),(R u56 Z2875 56),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4058,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u7 Z1148 7),Z2188,(R u121 Z2937 121)⟩,⟨⟨(R u71 Z330 71),Z4142,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u94 (R u90 Z1532 90) 94),Z2367,Z3260⟩,⟨Z605,Z1735,Z2551,Z3666⟩,⟨(R u1 Z817 1),(R u37 Z1911 37),(R u101 Z2729 101),Z3946⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4078,(R Z61 u130 130),(R Z61 u130 130)⟩,(R u22 Z1194 22),Z2256,(R u121 Z3037 121)⟩,⟨Z387,Z1564,Z2392,Z3321⟩,⟨(R (R Z673 u30 30) u142 142),Z1787,Z2607,Z3767⟩,⟨Z917,(R u37 (R u7 Z1973 7) 37),(R u56 Z2767 56),Z3967⟩⟩,⟨⟨⟨Z157,Z4101,Z157,Z157⟩,Z1353,(R u101 Z2307 101),(R u121 Z3132 121)⟩,⟨Z494,Z1592,Z2439,Z3386⟩,⟨(R u71 Z736 71),Z1845,(R u60 Z2649 60),Z3905⟩,⟨Z961,Z2055,(R u56 Z2813 56),Z3987⟩⟩,⟨⟨⟨(R u22 Z267 22),Z4120,(R u22 Z267 22),(R u22 Z267 22)⟩,(R u92 (R u90 Z1431 90) 92),Z2343,(R u94 Z3193 94)⟩,⟨Z538,(R u37 (R u1 Z1672 1) 37),(R u57 Z2490 57),Z3608⟩,⟨Z772,(R u37 (R Z1888 u5 5) 37),(R u56 Z2666 56),Z3924⟩,⟨(R (R Z1073 u69 69) u86 86),Z2126,(R (R (R u56 Z2883 56) u64 64) u184 184),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4064,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u71 Z1171 71),(R (R Z2195 u44 44) u171 171),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z334,Z4151,Z334,Z334⟩,(R u94 (R u90 Z1545 90) 94),Z2371,Z3293⟩,⟨(R Z621 u5 5),Z1751,(R (R Z2565 u58 58) u178 178),Z3690⟩,⟨(R u1 Z830 1),(R Z1931 u166 166),(R u101 Z2738 101),Z3951⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4085,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u56 (R u22 Z1198 22) 56),Z2264,(R u121 Z3041 121)⟩,⟨(R u1 Z401 1),Z1569,Z2404,Z3325⟩,⟨(R u94 Z694 94),Z1813,(R Z2618 u179 179),Z3823⟩,⟨Z922,(R u101 (R u71 Z1999 71) 101),(R u22 Z2771 22),Z3971⟩⟩,⟨⟨⟨Z161,Z4105,Z161,Z161⟩,(R (R Z1363 u28 28) u155 155),(R u101 Z2322 101),(R u121 Z3142 121)⟩,⟨Z500,Z1600,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3425⟩,⟨(R u71 Z748 71),Z1858,(R u56 Z2654 56),Z3909⟩,⟨(R (R Z992 u28 28) u148 148),(R u57 Z2070 57),Z2832,Z3991⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4128,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1447,Z2347,(R Z3205 u122 122)⟩,⟨Z547,(R u101 (R u65 Z1698 65) 101),(R u57 Z2503 57),Z3632⟩,⟨Z776,(R u101 Z1892 101),Z2683,Z3928⟩,⟨(R u22 Z1088 22),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z2920 57),Z4044⟩⟩⟩,⟨⟨⟨⟨Z35,Z4068,Z35,Z35⟩,Z1182,Z2219,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R u7 Z341 7),Z4161,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1555,Z2376,(R (R Z3311 u120 120) u124 124)⟩,⟨(R Z647 u69 69),Z1755,Z2579,Z3745⟩,⟨(R (R Z859 u82 82) u89 89),(R u101 Z1936 101),(R u56 Z2754 56),Z3955⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4089,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u56 Z1202 56),Z2276,(R u57 Z3110 57)⟩,⟨Z441,Z1577,Z2414,Z3352⟩,⟨(R u7 Z713 7),Z1822,Z2641,Z3866⟩,⟨Z935,(R u56 Z2023 56),Z2796,Z3975⟩⟩,⟨⟨⟨Z183,Z4112,Z183,Z183⟩,(R u92 Z1372 92),Z2332,(R u121 Z3150 121)⟩,⟨Z514,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2467,Z3469⟩,⟨Z761,Z1868,(R u60 (R u56 Z2658 56) 60),Z3915⟩,⟨Z1023,(R u121 Z2093 121),(R Z2856 u120 120),Z3997⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4132,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1470 u30 30) u157 157),Z2353,(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1723,(R u121 Z2519 121),Z3641⟩,⟨Z782,(R u101 Z1899 101),(R u37 Z2703 37),Z3936⟩,⟨(R (R (R u22 Z1100 22) u30 30) u150 150),Z2148,(R u57 Z2924 57),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4055,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u7 Z1143 7),(R (R Z2168 u74 74) u122 122),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨(R u71 Z321 71),Z4139,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1499 u89 89),Z2361,Z3245⟩,⟨Z599,Z1729,Z2537,Z3661⟩,⟨Z805,(R u37 Z1907 37),(R u37 Z2716 37),Z3943⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4073,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u56 Z1189 56),Z2251,(R u57 Z3014 57)⟩,⟨(R u71 Z365 71),Z1560,Z2386,Z3318⟩,⟨Z663,Z1761,(R (R Z2593 u82 82) u122 122),Z3754⟩,⟨(R u22 Z877 22),Z1958,(R u56 Z2764 56),Z3964⟩⟩,⟨⟨⟨Z153,Z4094,Z153,Z153⟩,(R u57 Z1254 57),(R u37 Z2291 37),(R u57 Z3118 57)⟩,⟨Z455,Z1588,Z2430,Z3382⟩,⟨(R u7 Z723 7),(R (R Z1842 u44 44) u164 164),Z2646,Z3898⟩,⟨Z950,(R u56 Z2031 56),(R u56 Z2808 56),Z3984⟩⟩,⟨⟨⟨(R u22 Z261 22),Z4117,(R u22 Z261 22),(R u22 Z261 22)⟩,(R u92 (R u90 Z1423 90) 92),Z2340,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z529,(R u94 (R u92 Z1643 92) 94),Z2486,Z3506⟩,⟨Z769,(R u37 Z1879 37),Z2663,Z3921⟩,⟨(R Z1049 u5 5),(R u121 Z2109 121),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4059,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u7 Z1149 7),(R (R Z2191 u44 44) u171 171),(R u121 Z2939 121)⟩,⟨⟨(R u71 Z331 71),Z4145,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u94 (R u90 Z1533 90) 94),Z2368,Z3261⟩,⟨Z609,Z1737,Z2560,Z3668⟩,⟨(R u1 Z821 1),(R u37 Z1912 37),(R u101 Z2732 101),Z3947⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4079,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u56 (R u22 Z1195 22) 56),Z2258,(R u121 Z3038 121)⟩,⟨(R u1 Z389 1),Z1565,Z2394,Z3322⟩,⟨(R (R Z676 u30 30) u142 142),Z1788,Z2613,Z3769⟩,⟨Z918,(R u37 (R u7 Z1974 7) 37),(R u56 (R u22 Z2768 22) 56),Z3968⟩⟩,⟨⟨⟨Z158,Z4102,Z158,Z158⟩,Z1355,(R u101 Z2313 101),(R u121 Z3136 121)⟩,⟨Z496,Z1594,Z2444,Z3388⟩,⟨(R u71 Z739 71),Z1846,Z2651,Z3906⟩,⟨Z964,(R Z2060 u120 120),(R u56 Z2815 56),Z3988⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4121,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u92 (R u90 Z1432 90) 92),Z2344,(R u94 Z3199 94)⟩,⟨Z540,(R u37 (R u1 Z1677 1) 37),(R u57 Z2493 57),Z3610⟩,⟨Z773,(R u101 Z1889 101),(R u60 Z2667 60),Z3925⟩,⟨(R u22 Z1077 22),Z2135,(R (R (R u56 Z2884 56) u64 64) u184 184),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4065,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1172 71),Z2203,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨(R u7 Z336 7),Z4152,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u94 (R Z1550 u86 86) 94),Z2372,Z3294⟩,⟨Z626,Z1752,(R (R Z2566 u58 58) u178 178),Z3691⟩,⟨(R Z833 u145 145),(R u101 Z1932 101),(R u101 Z2742 101),Z3952⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4086,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1199,Z2267,(R Z3050 u124 124)⟩,⟨(R Z410 u137 137),Z1571,Z2406,Z3327⟩,⟨(R Z700 u74 74),Z1814,(R Z2619 u179 179),Z3824⟩,⟨Z924,(R u101 (R u71 Z2000 71) 101),(R u22 Z2772 22),Z3972⟩⟩,⟨⟨⟨Z162,Z4106,Z162,Z162⟩,(R (R Z1364 u28 28) u155 155),Z2325,(R u121 Z3143 121)⟩,⟨Z503,Z1603,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩,⟨(R u71 Z749 71),Z1859,(R u60 Z2655 60),Z3910⟩,⟨(R (R Z994 u28 28) u148 148),(R u57 Z2074 57),Z2843,Z3992⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4129,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1463,Z2348,Z3211⟩,⟨Z548,(R u101 (R u65 Z1703 65) 101),(R u57 Z2506 57),Z3633⟩,⟨Z777,(R u101 Z1895 101),Z2689,Z3929⟩,⟨(R (R (R u22 Z1097 22) u30 30) u150 150),(R (R Z2142 u58 58) u170 170),(R u57 Z2921 57),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u22 Z1183 22),Z2220,(R u57 Z3010 57)⟩,⟨⟨(R u7 Z342 7),Z4167,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1556,Z2380,(R (R Z3312 u120 120) u124 124)⟩,⟨(R Z651 u69 69),Z1756,(R Z2588 u122 122),Z3746⟩,⟨(R u22 Z865 22),(R u101 Z1937 101),(R u56 Z2755 56),Z3958⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4090,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u57 Z1248 57),(R u37 Z2278 37),(R u57 Z3111 57)⟩,⟨Z444,Z1578,Z2415,Z3353⟩,⟨(R u7 Z714 7),Z1825,Z2642,Z3868⟩,⟨Z938,(R u56 Z2025 56),(R (R Z2802 u86 86) u120 120),Z3978⟩⟩,⟨⟨⟨Z185,Z4113,Z185,Z185⟩,(R u92 Z1373 92),Z2333,Z3158⟩,⟨Z515,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2469,Z3472⟩,⟨Z762,Z1869,(R u56 Z2659 56),Z3916⟩,⟨(R u22 Z1025 22),(R u121 Z2096 121),(R u56 Z2862 56),Z3998⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4133,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1471 u30 30) u157 157),Z2354,(R (R Z3233 u64 64) u191 191)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1724,(R u121 Z2523 121),Z3644⟩,⟨Z791,(R u101 Z1901 101),(R u37 Z2706 37),Z3937⟩,⟨(R (R (R u22 Z1102 22) u30 30) u150 150),Z2154,(R u57 Z2925 57),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4056,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u7 Z1145 7),(R (R Z2169 u74 74) u122 122),(R u121 Z2935 121)⟩,⟨⟨(R u71 Z327 71),Z4140,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 (R u90 Z1527 90) 94),Z2362,Z3258⟩,⟨Z600,Z1732,Z2541,Z3663⟩,⟨Z811,(R u37 Z1908 37),(R u37 Z2719 37),Z3944⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4074,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u56 Z1191 56),Z2253,(R u57 Z3015 57)⟩,⟨(R u71 Z369 71),Z1562,Z2388,Z3319⟩,⟨Z665,Z1765,Z2594,Z3756⟩,⟨Z880,(R u37 (R u7 Z1962 7) 37),(R u56 Z2765 56),Z3965⟩⟩,⟨⟨⟨Z155,Z4099,Z155,Z155⟩,Z1341,(R Z2299 u173 173),(R u57 Z3123 57)⟩,⟨Z458,Z1589,Z2432,Z3384⟩,⟨(R u7 Z725 7),(R (R Z1843 u44 44) u164 164),Z2647,Z3899⟩,⟨Z952,Z2033,(R u56 Z2810 56),Z3985⟩⟩,⟨⟨⟨(R u22 Z263 22),Z4118,(R u22 Z263 22),(R u22 Z263 22)⟩,(R u92 Z1425 92),Z2341,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z531,(R u94 (R u92 Z1644 92) 94),Z2487,Z3519⟩,⟨Z770,(R u37 Z1880 37),(R u60 (R u56 Z2664 56) 60),Z3922⟩,⟨(R (R Z1070 u69 69) u86 86),Z2112,(R (R (R u56 Z2881 56) u64 64) u184 184),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4060,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u71 Z1167 71),(R (R Z2193 u44 44) u171 171),(R u121 Z2940 121)⟩,⟨⟨(R u71 Z332 71),Z4146,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 (R u90 Z1538 90) 94),Z2369,Z3262⟩,⟨Z618,Z1749,(R (R Z2562 u58 58) u178 178),Z3670⟩,⟨(R u1 Z823 1),(R u37 Z1913 37),(R u101 Z2734 101),Z3948⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z4082,(R (R Z87 u74 74) u82 82),(R (R Z87 u74 74) u82 82)⟩,(R u22 Z1196 22),Z2260,(R u121 Z3039 121)⟩,⟨(R u1 Z392 1),Z1566,Z2395,Z3323⟩,⟨(R u94 Z681 94),Z1791,(R Z2615 u179 179),Z3774⟩,⟨Z919,(R u101 (R u71 Z1988 71) 101),(R u56 (R u22 Z2769 22) 56),Z3969⟩⟩,⟨⟨⟨Z159,Z4103,Z159,Z159⟩,Z1358,(R u101 Z2316 101),(R u121 Z3137 121)⟩,⟨Z497,Z1597,Z2450,Z3390⟩,⟨(R u71 Z740 71),Z1852,(R u60 (R u56 Z2652 56) 60),Z3907⟩,⟨Z966,Z2064,Z2817,Z3989⟩⟩,⟨⟨⟨Z284,Z4122,Z284,Z284⟩,(R u92 (R u90 Z1434 90) 92),Z2345,(R u94 Z3200 94)⟩,⟨Z541,(R u37 (R u1 Z1678 1) 37),(R u57 Z2497 57),Z3611⟩,⟨Z774,(R u101 Z1890 101),Z2676,Z3926⟩,⟨(R u22 Z1080 22),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4066,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u71 Z1174 71),Z2217,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R u7 Z339 7),Z4156,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1553,Z2373,Z3300⟩,⟨Z629,Z1753,(R (R Z2567 u58 58) u178 178),Z3696⟩,⟨(R u65 Z849 65),(R u101 Z1933 101),Z2748,Z3953⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u56 Z1200 56),(R Z2273 u124 124),Z3105⟩,⟨(R u65 Z424 65),Z1572,Z2408,Z3328⟩,⟨(R u7 Z707 7),Z1818,Z2630,Z3825⟩,⟨Z926,Z2011,(R u22 Z2773 22),Z3973⟩⟩,⟨⟨⟨Z163,Z4108,Z163,Z163⟩,(R (R Z1365 u28 28) u155 155),Z2329,(R u121 Z3144 121)⟩,⟨Z509,Z1606,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3443⟩,⟨Z758,Z1864,(R u60 Z2656 60),Z3913⟩,⟨(R (R Z995 u28 28) u148 148),(R u57 Z2076 57),Z2850,Z3993⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4130,(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1468 u30 30) u157 157),Z2349,Z3227⟩,⟨Z551,(R u101 (R u65 Z1704 65) 101),Z2511,Z3635⟩,⟨Z778,(R u101 Z1896 101),(R (R Z2698 u120 120) u124 124),Z3930⟩,⟨(R (R (R u22 Z1098 22) u30 30) u150 150),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z2922 57),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4070,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u22 Z1184 22),Z2221,(R u57 Z3011 57)⟩,⟨(R u7 Z343 7),Z1557,Z2382,(R (R Z3315 u120 120) u124 124)⟩,⟨Z652,Z1757,(R (R Z2589 u82 82) u122 122),Z3750⟩,⟨Z868,(R u101 Z1938 101),(R u56 (R u22 Z2757 22) 56),Z3959⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4091,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u57 Z1250 57),(R u37 Z2281 37),(R u57 Z3112 57)⟩,⟨Z447,Z1579,Z2418,Z3359⟩,⟨(R u7 Z716 7),Z1830,Z2643,Z3895⟩,⟨Z940,(R u56 Z2028 56),(R (R Z2803 u86 86) u120 120),Z3979⟩⟩,⟨⟨⟨Z187,Z4114,Z187,Z187⟩,(R Z1393 u89 89),Z2335,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z519,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2482,Z3500⟩,⟨Z764,(R u37 Z1873 37),(R u56 Z2660 56),Z3918⟩,⟨(R u22 Z1028 22),(R u121 Z2100 121),(R u56 Z2863 56),Z4034⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4134,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1472 u30 30) u157 157),Z2356,(R (R Z3234 u64 64) u191 191)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1726,(R u121 Z2525 121),Z3645⟩,⟨Z794,(R u101 (R Z1904 u69 69) 101),(R u37 Z2710 37),Z3938⟩,⟨(R u7 Z1135 7),(R Z2164 u122 122),(R u57 Z2926 57),Z4052⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
