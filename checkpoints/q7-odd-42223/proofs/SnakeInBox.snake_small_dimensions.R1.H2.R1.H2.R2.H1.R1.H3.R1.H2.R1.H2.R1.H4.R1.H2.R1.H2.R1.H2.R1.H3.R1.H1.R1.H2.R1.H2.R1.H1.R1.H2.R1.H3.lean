import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2273351 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 11543314476) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 8707854109071898083468) (lf 69826438225983)) (node (node (lf 14026940557) (lf 16107044936) (lf 14026940557) (lf 14026940557)) (lf 132503030800529) (lf 122060556427418) (lf 3309863)) (node (lf 120409073885339) (lf 68723570860077) (lf 15973802182) (lf 3490145)) (node (lf 123708011454617) (lf 11806208975238779568160) (lf 140203907735787) (lf 688135))) (node (node (node (lf 319495) (lf 12214632502) (lf 319495) (lf 319495)) (lf 1062952877763674252) (lf 101553310987325458780586000) (lf 141304358772929)) (node (node (lf 1220629) (lf 15435874388) (lf 1220629) (lf 1220629)) (lf 93696104730989123407757334) (lf 121510666272924) (lf 3309873)) (node (lf 88521223348365) (lf 12684992669) (lf 66527500738633) (lf 3285391)) (node (lf 30239724216359) (lf 9445602263833815416992) (lf 13577312605488242360368) (lf 100065759117336))) (node (node (node (lf 92368641532038) (lf 12885491776) (lf 92368641532038) (lf 92368641532038)) (lf 12819226791) (lf 52232641372183) (lf 3514795)) (node (node (lf 100615582834835) (lf 16107044964) (lf 100615582834835) (lf 100615582834835)) (lf 35737953443865) (lf 9371950412022486253726) (lf 3408193)) (node (lf 12819112095) (lf 69823216672815) (lf 1941613) (lf 3449251)) (node (lf 127005875364007) (lf 1614018) (lf 1007715) (lf 94568469331996))) (node (node (node (lf 1302663) (lf 819267) (lf 1302663) (lf 1302663)) (lf 62126769446929) (lf 8120868937) (lf 3227927)) (node (lf 88520954929289) (lf 1531963) (lf 1153045214564843680) (lf 3293515)) (node (lf 53330676293649) (lf 140200551866527) (lf 132507057873069) (lf 3473791)) (node (lf 828759099802173576) (lf 1794243) (lf 8121032761) (lf 100066832859176)))) (node (node (node (node (lf 1597587) (lf 126455380754476) (lf 1597587) (lf 1597587)) (lf 59926672416811) (lf 909391) (lf 14093884496544365527102)) (node (node (lf 14027071633) (lf 688207) (lf 14027071633) (lf 14027071633)) (lf 8855301943827497287824) (lf 68725718605853) (lf 3457321)) (node (lf 981871590655615122) (lf 68723839311901) (lf 130857387475110) (lf 3424613)) (node (lf 2885984291) (lf 106115691421881) (lf 140203773485287) (lf 819207))) (node (node (node (lf 1368199) (lf 12214829110) (lf 1368199) (lf 1368199)) (lf 7449485359) (lf 132506252353681) (lf 141303352131776)) (node (node (lf 46730922074117) (lf 17046683732) (lf 46730922074117) (lf 46730922074117)) (lf 855785096552431766) (lf 69825364451415) (lf 3473719)) (node (lf 8117414155484147122316) (lf 35738356244527) (lf 66528037642281) (lf 3408241)) (node (lf 88858040197222780681601030) (lf 811075) (lf 132507192107185) (lf 13087473688))) (node (node (node (lf 42334217805837) (lf 12885721152) (lf 42334217805837) (lf 42334217805837)) (lf 35737416622125) (lf 14899929238) (lf 3178765)) (node (node (lf 118209782161559) (lf 131956831289446) (lf 118209782161559) (lf 118209782161559)) (lf 11511308765289750265880) (lf 6510321697) (lf 3522881)) (node (lf 12819095703) (lf 106115691405487) (lf 59930565189677) (lf 3219847)) (node (lf 8486322024707295297670) (lf 963883583311200390) (lf 811059) (lf 13087506460))) (node (node (node (lf 1187857) (lf 983107) (lf 1187857) (lf 1187857)) (lf 132503030849709) (lf 6510157849) (lf 3195163)) (node (lf 828746454143238280) (lf 94905178124558541550600218) (lf 6778806307) (lf 3244369)) (node (lf 106113677910173) (lf 9371810785588751483038) (lf 1957999) (lf 10201653272)) (node (lf 828759099802173576) (lf 1679437) (lf 8389615707) (lf 11274879016)))) (node (node (node (node (lf 2483101701) (lf 102266795671606) (lf 2483101701) (lf 2483101701)) (lf 90673421238059478307602444) (lf 1958095) (lf 140203773386943)) (node (node (lf 1812127763) (lf 16107044943) (lf 1812127763) (lf 1812127763)) (lf 3959840803) (lf 68725718556749) (lf 3326251)) (node (lf 51129237069837) (lf 106115557187757) (lf 57731273498665) (lf 3359079)) (node (lf 11409866915) (lf 141300197744817) (lf 1974385) (lf 983047))) (node (node (node (lf 22541129293829) (lf 12482838586) (lf 22541129293829) (lf 22541129293829)) (lf 7449468967) (lf 5704933395) (lf 3227907)) (node (node (lf 10537312403) (lf 14362280022) (lf 10537312403) (lf 10537312403)) (lf 104465886920854) (lf 123710025195735) (lf 3359035)) (node (lf 2214846487) (lf 35738356211743) (lf 7315742763) (lf 3359091)) (node (lf 100616656707747) (lf 55531042054213) (lf 1153054011731837104) (lf 117657945423896))) (node (node (node (lf 112711552868493) (lf 12885917760) (lf 112711552868493) (lf 112711552868493)) (lf 35737416605737) (lf 8120885333) (lf 3244303)) (node (node (lf 1253401) (lf 16107110512) (lf 1253401) (lf 1253401)) (lf 106115288719529) (lf 123710025212065) (lf 3227973)) (node (lf 18144022470681) (lf 106115691372703) (lf 62129722662957) (lf 3441021)) (node (lf 57727649128487) (lf 5436416069) (lf 8121147479) (lf 123155772080156))) (node (node (node (lf 3288473609) (lf 17047249022) (lf 3288473609) (lf 3288473609)) (lf 106114751766697) (lf 6376104027) (lf 3522845)) (node (lf 32437673631771) (lf 855787295844155546) (lf 13134568226422340206628) (lf 3490133)) (node (lf 88521223381137) (lf 35738356260921) (lf 69826572574823) (lf 11275395112)) (node (lf 32438613270563) (lf 6241755205) (lf 8523833403) (lf 11275108392)))) (node (node (node (node (lf 4630814725) (lf 12214403126) (lf 4630814725) (lf 4630814725)) (lf 846773498580123788) (lf 62128917192777) (lf 1153061708313116862)) (node (node (lf 10134659219) (lf 1695868) (lf 10134659219) (lf 10134659219)) (lf 93694038668630720082395158) (lf 123709890977949) (lf 3522861)) (node (lf 85837127663781805736280076) (lf 103916399599773) (lf 66527500754985) (lf 3359083)) (node (lf 55528088969221) (lf 9445602264933595545776) (lf 62129722695729) (lf 17046757502))) (node (node (node (lf 40134926082057) (lf 131953878499386) (lf 40134926082057) (lf 40134926082057)) (lf 16040468655) (lf 6241820741) (lf 3326211)) (node (node (lf 30238247673875) (lf 131956428636256) (lf 30238247673875) (lf 30238247673875)) (lf 66524816023607) (lf 140202833862815) (lf 3244349)) (node (lf 6375596059) (lf 34638576148527) (lf 16040960235) (lf 3252619)) (node (lf 127005875314855) (lf 55530505150469) (lf 1007735) (lf 131951596797976))) (node (node (node (lf 385055) (lf 688195) (lf 385055) (lf 385055)) (lf 62126769446957) (lf 8120885273) (lf 3490065)) (node (node (lf 84626873552489231146975240) (lf 17046683768) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 12953526425) (lf 1153045214564942032) (lf 3162443)) (node (lf 35736342732817) (lf 105015911309487) (lf 68726792429613) (lf 3359103)) (node (lf 89464347826477860678582280) (lf 876635) (lf 8523800631) (lf 10469965852))) (node (node (node (lf 82209907429036952849055752) (lf 14362001480) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132504104607917) (lf 104576584825608357357961242) (lf 3293473)) (node (lf 10404368998033204142098) (lf 35738222026797) (lf 108203214782563847118798918) (lf 3277151)) (node (lf 123705863938193) (lf 35738356228129) (lf 69826438291503) (lf 12483354682)) (node (lf 10994736881380318601250) (lf 15906513101) (lf 14020088513050138345532) (lf 11275305000))))) (node (node (node (node (node (lf 1204359) (lf 11543412780) (lf 1204359) (lf 1204359)) (lf 1053937981860438178) (lf 663631) (lf 14093884496544902529118)) (node (node (lf 10805715081) (lf 983112) (lf 10805715081) (lf 10805715081)) (lf 132504104607889) (lf 1810525) (lf 3326247)) (node (lf 102815008776339) (lf 68723570860061) (lf 15973802150) (lf 3514795)) (node (lf 123708011454609) (lf 11806208975238779502624) (lf 140203907735783) (lf 1106004))) (node (node (node (lf 581639) (lf 126456051843126) (lf 581639) (lf 581639)) (lf 1062952877965025420) (lf 101553901283135817486237712) (lf 141303419248833)) (node (node (lf 46730922074131) (lf 16107044948) (lf 46730922074131) (lf 46730922074131)) (lf 93696104730988573316399126) (lf 123160135041180) (lf 3359031)) (node (lf 6936696433977169445004) (lf 864795044787617948) (lf 66527500738601) (lf 3309935)) (node (lf 56628540153895) (lf 565315) (lf 13577312604388730732592) (lf 102264782405656))) (node (node (node (lf 1155085) (lf 13893107776) (lf 1155085) (lf 1155085)) (lf 16040452263) (lf 122609976533143) (lf 3547567)) (node (node (lf 118207768879251) (lf 983140) (lf 118207768879251) (lf 118207768879251)) (lf 66524816023593) (lf 1843297) (lf 3440961)) (node (lf 10671579287) (lf 69823216672799) (lf 62129722712165) (lf 3473785)) (node (lf 6715398561535624495238) (lf 1630279) (lf 1007699) (lf 100066027552796))) (node (node (node (lf 1433759) (lf 1597540) (lf 1433759) (lf 1433759)) (lf 91882494582086001678942224) (lf 5704851481) (lf 3277079)) (node (lf 6789122479188201341064) (lf 94902964506261946789871642) (lf 1153045214430625952) (lf 3342667)) (node (lf 87046200935750735069642768) (lf 140200551833775) (lf 132507057627309) (lf 3506559)) (node (lf 101166882300070) (lf 1925315) (lf 1693419988264484920) (lf 102265856147496)))) (node (node (node (node (lf 1597603) (lf 131952938975276) (lf 1597603) (lf 1597603)) (lf 59926672416805) (lf 1712335) (lf 14093884494345342271550)) (node (node (lf 14027202705) (lf 1695828) (lf 14027202705) (lf 14027202705)) (lf 3959873587) (lf 68725987057749) (lf 3522857)) (node (lf 1286173) (lf 68723570745373) (lf 62129454243941) (lf 3457381)) (node (lf 2886000675) (lf 106115691421873) (lf 140203773452463) (lf 1106020))) (node (node (node (lf 1630343) (lf 139650191573046) (lf 1630343) (lf 1630343)) (lf 3154468903) (lf 1080978823360118928) (lf 3162371)) (node (node (lf 46731190509573) (lf 14362116182) (lf 46731190509573) (lf 46731190509573)) (lf 104465954168998) (lf 69825364451359) (lf 3522871)) (node (lf 8117414157133615890572) (lf 35738356244511) (lf 66527500509225) (lf 3441009)) (node (lf 88859811084653856798556166) (lf 1614019) (lf 141303419363505) (lf 10201137176))) (node (node (node (lf 9887797112474236461060) (lf 126456722931776) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 62125695688749) (lf 14430027926) (lf 3326221)) (node (node (lf 118209782145171) (lf 15436021862) (lf 118209782145171) (lf 118209782145171)) (lf 12953526455) (lf 53332555735073) (lf 3547567)) (node (lf 14966579351) (lf 106115691405471) (lf 68726792478765) (lf 3375485)) (node (lf 1384489) (lf 1035941177349128326) (lf 13651140118577370775602) (lf 10469572636))) (node (node (node (lf 1140957193) (lf 1597560) (lf 1140957193) (lf 1140957193)) (lf 106114751783081) (lf 8120967193) (lf 3277083)) (node (lf 828750302635278472) (lf 105015911211163) (lf 7181492323) (lf 3342673)) (node (lf 106113677910169) (lf 9371810785588483047582) (lf 62129856929895) (lf 10469212167)) (node (lf 101166882300040) (lf 5436448837) (lf 8389615675) (lf 13892911144)))) (node (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 103915728511147) (lf 1712209) (lf 140754603065566)) (node (node (lf 5570224147) (lf 983119) (lf 5570224147) (lf 5570224147)) (lf 3959840787) (lf 68725718556701) (lf 3391789)) (node (lf 18143888187405) (lf 106115557187741) (lf 66528037642343) (lf 3408231)) (node (lf 55528088969251) (lf 106115557171361) (lf 62129856946281) (lf 1106040))) (node (node (node (lf 40133315338245) (lf 12482936890) (lf 40133315338245) (lf 40133315338245)) (lf 7449600047) (lf 102157552558725185994768402) (lf 3252619)) (node (node (lf 10537345173) (lf 14362312790) (lf 10537345173) (lf 10537345173)) (lf 1515577) (lf 140202833862875) (lf 3391803)) (node (lf 4228128799) (lf 69823350956087) (lf 7449960547) (lf 3391859)) (node (lf 127004935774371) (lf 55530236715013) (lf 9445818464107209818288) (lf 123155503644696))) (node (node (node (lf 112711552966797) (lf 139650862661696) (lf 112711552966797) (lf 112711552966797)) (lf 26941055115281) (lf 8120967255) (lf 3260687)) (node (node (lf 18143619768329) (lf 16107143280) (lf 18143619768329) (lf 18143619768329)) (lf 106115288719513) (lf 123710025113761) (lf 3293509)) (node (lf 35736342749213) (lf 140200686117047) (lf 68727060930637) (lf 3473789)) (node (lf 31339370061861) (lf 44535120437257) (lf 8121147447) (lf 10469802012))) (node (node (node (lf 5435957257) (lf 647240) (lf 5435957257) (lf 5435957257)) (lf 97318390276241) (lf 6241869851) (lf 3178785)) (node (lf 32437539397651) (lf 103366643761306) (lf 13134550210374361710628) (lf 3359067)) (node (lf 106113677893785) (lf 35738356260913) (lf 62129856897071) (lf 11543085063)) (node (lf 58827831877675) (lf 5167947789) (lf 1711436586065690716) (lf 126455112319016)))) (node (node (node (node (lf 78582687194285503361908741) (lf 13893025846) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1062952877965025450) (lf 62127843385361) (lf 140203706269886)) (node (node (lf 10403094675) (lf 14362001492) (lf 10403094675) (lf 10403094675)) (lf 93696104730989123407855654) (lf 123709890863261) (lf 3178801)) (node (lf 85837127663780156267462668) (lf 12953559213) (lf 66528037642341) (lf 3309933)) (node (lf 55528357404677) (lf 9445602264933595545760) (lf 13577312605488510992464) (lf 85772107743256))) (node (node (node (lf 79791760533807327459983364) (lf 12483231802) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11745452199) (lf 5704818709) (lf 3350935)) (node (node (lf 47832446984211) (lf 15033368672) (lf 47832446984211) (lf 47832446984211)) (lf 31339772715033) (lf 140202699612375) (lf 3277119)) (node (lf 6375596055) (lf 69823216705591) (lf 15906726059) (lf 3375481)) (node (lf 100617059360931) (lf 55531042021381) (lf 974947) (lf 10201530392))) (node (node (node (lf 9961593105864873607174) (lf 1597524) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 62125695672337) (lf 6510256201) (lf 3358995)) (node (node (lf 88520954929301) (lf 17046683772) (lf 88520954929301) (lf 88520954929301)) (lf 12416524441) (lf 1013431976714698912) (lf 3195211)) (node (lf 53330676293661) (lf 105015911309471) (lf 59930162339885) (lf 3383707)) (node (lf 89464347826477860678565896) (lf 12175328519692063703106) (lf 7986798679) (lf 10469998620))) (node (node (node (lf 9731940489) (lf 15033172040) (lf 9731940489) (lf 9731940489)) (lf 132503030833297) (lf 14967087323) (lf 3309861)) (node (lf 10404369013426501148690) (lf 35738222026781) (lf 108203214782563847118798886) (lf 3293535)) (node (lf 123708011454621) (lf 35738222010417) (lf 110620845065368920025317422) (lf 12886007872)) (node (lf 102816082665643) (lf 14027432077) (lf 1711436585126035516) (lf 139649252048936))))) (node (node (node (node (node (lf 1335431) (lf 117659287601196) (lf 1335431) (lf 1335431)) (lf 1053944579064422562) (lf 647239) (lf 14093884496544902529086)) (node (node (lf 11879456905) (lf 1015880) (lf 11879456905) (lf 11879456905)) (lf 8855234388183685070992) (lf 68725987057755) (lf 3408169)) (node (lf 120409073901723) (lf 35738221912093) (lf 130857387475110) (lf 3375461)) (node (lf 1335331) (lf 11806208975238511067168) (lf 132507192058031) (lf 14362402902))) (node (node (node (lf 1122439) (lf 131953610063926) (lf 1122439) (lf 1122439)) (lf 3288719403) (lf 132506252353741) (lf 141304291786976)) (node (node (lf 46731190509587) (lf 983124) (lf 46731190509587) (lf 46731190509587)) (lf 105015777091751) (lf 1826911) (lf 3408183)) (node (lf 8117414157133615939732) (lf 1564735) (lf 57731139051561) (lf 3342703)) (node (lf 56628540137507) (lf 581699) (lf 141303419363565) (lf 105563317338136))) (node (node (node (lf 24740957921293) (lf 12885590080) (lf 24740957921293) (lf 24740957921293)) (lf 16040583343) (lf 14899929286) (lf 3211529)) (node (node (lf 100615985504407) (lf 1015908) (lf 100615985504407) (lf 100615985504407)) (lf 66524816023577) (lf 6510338141) (lf 3473729)) (node (lf 12819095707) (lf 96114251522628260181950494) (lf 68727060930667) (lf 3539321)) (node (lf 8486285992611741450374) (lf 56630687899719) (lf 1007667) (lf 102265050841116))) (node (node (node (lf 1695903) (lf 16107044931) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 8120868889) (lf 3522841)) (node (lf 720660063086346376) (lf 94905178124558541550665770) (lf 6913040483) (lf 3178833)) (node (lf 87046201075363972919787536) (lf 140200551833759) (lf 131957302051020) (lf 3539327)) (node (lf 96768366002312) (lf 1925339) (lf 8523849851) (lf 105564391079976)))) (node (node (node (node (lf 106663500726406) (lf 11543707692) (lf 106663500726406) (lf 106663500726406)) (lf 90673421238059478307651620) (lf 1695943) (lf 141304358887647)) (node (node (lf 7674638256168252833928) (lf 15033172047) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3691405347) (lf 68725987057741) (lf 3195179)) (node (lf 18143888236557) (lf 11658900734477227884572) (lf 66527500755045) (lf 3506533)) (node (lf 6644097059) (lf 106115691421857) (lf 8855513644349823500462) (lf 16107044871))) (node (node (node (lf 1122313) (lf 105565599039546) (lf 1122313) (lf 1122313)) (lf 7449468971) (lf 5839167571) (lf 3187075)) (node (node (lf 86321931657363) (lf 126458199326806) (lf 86321931657363) (lf 86321931657363)) (lf 104465954168982) (lf 69825364418591) (lf 3277113)) (node (lf 1302559) (lf 69823350956091) (lf 1925227) (lf 3457393)) (node (lf 88859811120685952352403462) (lf 1630403) (lf 132507191877809) (lf 10201194520))) (node (node (node (lf 9887797121270329483268) (lf 131954281152576) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 35737416622121) (lf 6510272597) (lf 3162383)) (node (node (lf 118209782210711) (lf 15436054630) (lf 118209782210711) (lf 118209782210711)) (lf 12416639145) (lf 12986944728738600452128) (lf 3178821)) (node (lf 14966841503) (lf 140200686117051) (lf 68727060930661) (lf 3391869)) (node (lf 26940786663461) (lf 44535120453701) (lf 8523817079) (lf 10469670940))) (node (node (node (lf 5435957261) (lf 1015875) (lf 5435957261) (lf 5435957261)) (lf 132503030849705) (lf 8120770585) (lf 3326235)) (node (lf 828750302635262088) (lf 104466222637226) (lf 59930430972003) (lf 3342675)) (node (lf 123705863954585) (lf 9371806279240076607646) (lf 69826572574827) (lf 10470088732)) (node (lf 1400875) (lf 6241787981) (lf 8523833451) (lf 11274977320)))) (node (node (node (node (lf 1409392645) (lf 12214362166) (lf 1409392645) (lf 1409392645)) (lf 97318390292621) (lf 62127843418185) (lf 140754603065534)) (node (node (lf 3422773267) (lf 1695864) (lf 3422773267) (lf 3422773267)) (lf 12617973908) (lf 68725718491165) (lf 3440941)) (node (lf 85835946946058649289785356) (lf 12685107373) (lf 62129454243881) (lf 3424615)) (node (lf 55528357404707) (lf 106115288670369) (lf 62129856946225) (lf 1015815))) (node (node (node (lf 22541666164741) (lf 117660227125306) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 6241820755) (lf 3285391)) (node (node (lf 85772108734610) (lf 139652339056726) (lf 85772108734610) (lf 85772108734610)) (lf 35737953558569) (lf 140202833862871) (lf 3440955)) (node (lf 6375612447) (lf 69823350956079) (lf 7449960491) (lf 3424627)) (node (lf 100617059377319) (lf 55531042086981) (lf 1153054011731607728) (lf 10201366552))) (node (node (node (lf 112160656195725) (lf 589891) (lf 112160656195725) (lf 112160656195725)) (lf 62125695672361) (lf 8120885321) (lf 3293455)) (node (node (lf 2214797335) (lf 139654083887216) (lf 2214797335) (lf 2214797335)) (lf 101717107875993) (lf 123709890896033) (lf 3227975)) (node (lf 53330676293663) (lf 140200686117039) (lf 68727060930605) (lf 3506557)) (node (lf 89464347826477860678582308) (lf 5436416009) (lf 8523800679) (lf 126454307012636))) (node (node (node (lf 3288604689) (lf 1695816) (lf 3288604689) (lf 3288604689)) (lf 132503030833321) (lf 6376087579) (lf 3211553)) (node (lf 50029725442067) (lf 104466155389082) (lf 13134568226422339960868) (lf 3178845)) (node (lf 123705863938201) (lf 35738356260897) (lf 69826572574767) (lf 12214255623)) (node (lf 10994520702001000833058) (lf 7315628109) (lf 1711436586065690684) (lf 131952670539816)))) (node (node (node (node (lf 73735) (lf 12214501430) (lf 73735) (lf 73735)) (lf 1062946280693907596) (lf 62128917192721) (lf 141304358904033)) (node (node (lf 10403111059) (lf 15033172052) (lf 10403111059) (lf 10403111059)) (lf 93696104730989123407855638) (lf 123160135155916) (lf 3244337)) (node (lf 85837127663781805736230924) (lf 12953559197) (lf 62129454227529) (lf 3211631)) (node (lf 10773096719422698307588) (lf 9445602264933595480224) (lf 13577312605488510992432) (lf 92369177608216))) (node (node (node (lf 92919001391241) (lf 12483264570) (lf 92919001391241) (lf 92919001391241)) (lf 12819226795) (lf 12544200348022960848916) (lf 3482023)) (node (node (lf 84023517438318590189256710) (lf 139653010145376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279136297) (lf 140202699579551) (lf 3350935)) (node (lf 10805829787) (lf 69823216705583) (lf 16040943787) (lf 3408249)) (node (lf 127005338427555) (lf 97926090784102505085681668) (lf 974931) (lf 10201563160))) (node (node (node (lf 1302673) (lf 14362894422) (lf 1302673) (lf 1302673)) (lf 35737416572945) (lf 8120967253) (lf 3162391)) (node (lf 84122774184073) (lf 106115288604825) (lf 1153045214564941984) (lf 3244363)) (node (lf 35736342700049) (lf 140200551866551) (lf 110016382146554406048989228) (lf 3408255)) (node (lf 97318121824393) (lf 1794253) (lf 7986798647) (lf 139648446742556))) (node (node (node (lf 10805715085) (lf 819272) (lf 10805715085) (lf 10805715085)) (lf 106114751733905) (lf 14832853147) (lf 3211559)) (node (lf 102815008792731) (lf 68723839311931) (lf 108203214755541699262988326) (lf 3318163)) (node (lf 106113677861009) (lf 96716463925156082222497824) (lf 110621361574202983892762670) (lf 589831)) (node (lf 102815948431523) (lf 15906611405) (lf 2089087) (lf 100067101294636))))) (node (node (node (node (node (lf 1335443) (lf 11543543852) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 778319) (lf 14093884496544902398014)) (node (node (lf 11879587985) (lf 17046683720) (lf 11879587985) (lf 11879587985)) (lf 8855301943827497320592) (lf 68725718605909) (lf 3424553)) (node (lf 120409073868947) (lf 68723839311917) (lf 15503769766) (lf 3391845)) (node (lf 2617548835) (lf 11806208974138999439392) (lf 140203907735727) (lf 15033171975))) (node (node (node (lf 1237127) (lf 12214796342) (lf 1237127) (lf 1237127)) (lf 3288719399) (lf 132505178579089) (lf 141304291786944)) (node (node (lf 46731190542357) (lf 1015892) (lf 46731190542357) (lf 46731190542357)) (lf 105015642742935) (lf 69825498701855) (lf 3424567)) (node (lf 8117414157133615939724) (lf 35738356244535) (lf 66528037642313) (lf 3375473)) (node (lf 56628540203047) (lf 680003) (lf 132507192107217) (lf 10201096216))) (node (node (node (lf 24740957888517) (lf 117660629778496) (lf 24740957888517) (lf 24740957888517)) (lf 1450033) (lf 122060220711062) (lf 3227913)) (node (node (lf 118208171548823) (lf 17046683748) (lf 118208171548823) (lf 118208171548823)) (lf 66524279021593) (lf 6510338129) (lf 3506497)) (node (lf 14966579355) (lf 106115691405495) (lf 68726792478821) (lf 3187075)) (node (lf 8486322024707362447494) (lf 98530627489893313900199942) (lf 811091) (lf 10469531676))) (node (node (node (lf 927837191354318982) (lf 16107724912) (lf 927837191354318982) (lf 927837191354318982)) (lf 106114751783085) (lf 8120967241) (lf 3162395)) (node (lf 828750302635278484) (lf 94905178124558541550665754) (lf 7181475939) (lf 3211601)) (node (lf 88521357631641) (lf 7084410014100092207262) (lf 130307833036972) (lf 10200743943)) (node (lf 101166412513416) (lf 1053962173398220994) (lf 8389615723) (lf 13087604776)))) (node (node (node (node (lf 872488965) (lf 11543740460) (lf 872488965) (lf 872488965)) (lf 90673421184014633310388236) (lf 1827023) (lf 141304358756543)) (node (node (lf 1204243) (lf 819279) (lf 1204243) (lf 1204243)) (lf 3691405331) (lf 68725987057693) (lf 3309867)) (node (lf 51129505521691) (lf 12953559227) (lf 57731273498697) (lf 3539301)) (node (lf 11476983971) (lf 106115691389089) (lf 9372026984762365821102) (lf 16107233392))) (node (node (node (lf 13745036271621) (lf 13087752250) (lf 13745036271621) (lf 13745036271621)) (lf 4228243495) (lf 6107603027) (lf 3195139)) (node (node (lf 10268876947) (lf 131955757547606) (lf 10268876947) (lf 10268876947)) (lf 101167352037526) (lf 105784551419033653416149022) (lf 3309881)) (node (lf 2214846491) (lf 35738356211759) (lf 7449976939) (lf 3482023)) (node (lf 96218610196643) (lf 55530505183301) (lf 132507057660081) (lf 10201235480))) (node (node (node (lf 95118293082253) (lf 12885884992) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446959) (lf 5839167561) (lf 3211535)) (node (node (lf 7896026205551422750854) (lf 139653412798566) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12416639129) (lf 123710025212113) (lf 3195205)) (node (lf 1318945) (lf 106115691372719) (lf 62129722662989) (lf 3416479)) (node (lf 31338833174565) (lf 4899528773) (lf 8121147495) (lf 117658213859356))) (node (node (node (lf 2214731785) (lf 1597564) (lf 2214731785) (lf 2214731785)) (lf 132504104607919) (lf 1794139) (lf 3391773)) (node (lf 1269787) (lf 104466222637210) (lf 13134568226422340206660) (lf 3424597)) (node (lf 123708011454623) (lf 1581121) (lf 62129856929839) (lf 11274616839)) (node (lf 32438747504683) (lf 5436448781) (lf 8523833435) (lf 117659019165736)))) (node (node (node (node (lf 4630618117) (lf 13087719478) (lf 4630618117) (lf 4630618117)) (lf 103915460059277) (lf 62128917192781) (lf 140754602934462)) (node (node (lf 82814444134824463330082835) (lf 1015887) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1499191) (lf 105180088500219139439820828) (lf 3457325)) (node (lf 85837127663781805736280084) (lf 12685107357) (lf 66527500755017) (lf 3457383)) (node (lf 55528357437477) (lf 7121298999747529801888) (lf 62129856913457) (lf 1106044))) (node (node (node (lf 22541666230281) (lf 12483067962) (lf 22541666230281) (lf 22541666230281)) (lf 12819243183) (lf 5704933445) (lf 3293443)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 35737953558553) (lf 123710025162911) (lf 3522875)) (node (lf 2080595991) (lf 69823350956063) (lf 109412288176133265261609002) (lf 3539315)) (node (lf 127005338443943) (lf 46734412128261) (lf 1153054011597390000) (lf 126454038577176))) (node (node (node (lf 385041) (lf 1597512) (lf 385041) (lf 385041)) (lf 35737416605713) (lf 5839069209) (lf 3326223)) (node (node (lf 2214797321) (lf 1015928) (lf 2214797321) (lf 2214797321)) (lf 12953526441) (lf 141302345474209) (lf 3342663)) (node (lf 35736342732825) (lf 140200686117023) (lf 68726792429645) (lf 3539325)) (node (lf 89464347790445215167578120) (lf 745539) (lf 8523800663) (lf 131951865233436))) (node (node (node (lf 5436088337) (lf 688200) (lf 5436088337) (lf 5436088337)) (lf 106114751766673) (lf 6107586587) (lf 3277089)) (node (lf 50031738724379) (lf 1548349) (lf 1892455) (lf 3277149)) (node (lf 106113677893777) (lf 35738356228145) (lf 69826438324327) (lf 12214919222)) (node (lf 10994736874783114616866) (lf 14832771277) (lf 1711436586065559612) (lf 11275272232)))) (node (node (node (node (lf 188423) (lf 117659958689846) (lf 188423) (lf 188423)) (lf 8707709976289488486540) (lf 101553901350691461298487368) (lf 141304358904001)) (node (node (lf 84672462880915) (lf 819284) (lf 84672462880915) (lf 84672462880915)) (lf 93696104703966975552176150) (lf 123160135155868) (lf 3260721)) (node (lf 121506572230805) (lf 106115557073053) (lf 62129454227497) (lf 3244399)) (node (lf 1368103) (lf 9445602264933327044768) (lf 111225344864161882050265136) (lf 94568200896536))) (node (node (node (lf 83572548509830) (lf 13087801408) (lf 83572548509830) (lf 83572548509830)) (lf 16040452267) (lf 1761367) (lf 3490053)) (node (node (lf 87421443301523) (lf 15435874404) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 9371954918371161129118) (lf 3375425)) (node (lf 10805829783) (lf 69823216705567) (lf 130857723322538) (lf 3424633)) (node (lf 127005875298467) (lf 97926681079912863791333380) (lf 974899) (lf 92369446043676))) (node (node (node (lf 1433745) (lf 15033172035) (lf 1433745) (lf 1433745)) (lf 62126769446953) (lf 6510256153) (lf 3211543)) (node (lf 101715094462613) (lf 864792845495894168) (lf 9445746397716005126304) (lf 3260747)) (node (lf 53330676293657) (lf 140200551866543) (lf 110016824881924623630434348) (lf 3441023)) (node (lf 101716168335497) (lf 1925325) (lf 7986667575) (lf 94569274638376))) (node (node (node (lf 11879456909) (lf 15435874376) (lf 11879456909) (lf 11879456909)) (lf 132504104607913) (lf 14967070875) (lf 3227943)) (node (lf 102814874558611) (lf 33539064438813) (lf 108203214782563847118569510) (lf 3342687)) (node (lf 123705863905425) (lf 11806208975238779568176) (lf 132507192090855) (lf 1105992)) (node (lf 129205167038635) (lf 15906480269) (lf 69827243663455) (lf 102266124582956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ddc3bd82b90f25 0x69c2b984fa91bb 0x13ec2e4829a8ae7 0x7a246fc1a3056a) (w 0x1d1c34d48e18372 0x1a6e02d82630c9a 0x1d34471c74f0e79 0x17d4473c5e311cb)) (q (w 0x431d863891d3 0x23ae2f585f48c73 0xf6c31887390db9 0x190c36448ed8002) (w 0x23be397870a8d93 0x18c600086330c61 0x16c31787490c9d 0x3cc07886338002))) (q (q (w 0x23c608e8117008e 0x23ce39f87410d85 0x1d6c35148f58702 0x1c463ad87108d47) (w 0xe6247bc03d03d5 0x1a8c39d48f985ae 0x1d363a7874c91f7 0x1d3c36048fd8d82)) (q (w 0x240647e838091ff 0x7a2320c6410de1 0x63c0e446f1807a 0x16c31d86568393) (w 0x195e02782228c77 0x177427d85c9053d 0x241622c88789207 0x19a483c7310b95)))) (q (q (q (w 0x124c2fb490982fe 0x24363ad874a9217 0x1cc62e585f70e62 0x13ea487c75b0d7d) (w 0x6e428349118346 0x1a9e3a086a69227 0x55c1c349158ebe 0x24663a0873e922f)) (q (w 0x1c5448dc7410ebd 0x247616083848e2b 0x1aaa48fc75b0eb1 0x243c3ac46ab8c86) (w 0x243e48f87268eb3 0x1c02490c74d0e51 0x23f41c347018e06 0x193c3a486da9247))) (q (q (w 0x181a492c05b07b6 0x51c08449278676 0x19763a3865c9253 0x1f92495c2db0fed) (w 0x32496c2d905b6 0x1c223bcc82f0ef2 0x1a5634a87098e82 0x32417c5130bc5)) (q (w 0x23fc337485b90b6 0x1a363a4868c8cdf 0x19a2349c74f0d25 0x23cc1c246698e92) (w 0x13d247fc51b0bc6 0x1a562ac82110d2a 0x1c1a497c34d05dd 0x24ce39489318e9e))))) (q (q (q (q (w 0x1c1a49ac26b00cd 0x1cbc34b470791c6 0x19c2471c7530d2f 0x6d40f446718c86) (w 0xd3c154493784d6 0x24ee0a080669273 0x6c41544237846e 0x24e60da8938927b)) (q (w 0x15249fc34b00cd 0xffe10c821b07fe 0x13ca4a0c3530c29 0xaba4a1c4e50a1a) (w 0x1cbc3a949458362 0x84447185f4928f 0x2526019888291c7 0x19a4a5c5eb0bed))) (q (q (w 0x15642fa494d82da 0x253443d494f8bca 0x21dc0f3845d035e 0x3ac07480af001a) (w 0xb416d887510ae 0x252405b803300d2 0x1d0a016c0330efe 0x252638585e30c7a)) (q (w 0xab24a6c1b903cd 0x9d40f5495186ca 0xbc01687aa92a7 0x19bc08e402d8066) (w 0xcc01687e8805f 0x8f4033402d8062 0xce0fe821a8063 0xab2337c1b500cd)))) (q (q (q (w 0xd5c0334955868e 0x247c3a5495786aa 0xab24adc60712b3 0x994033495d86ba) (w 0xbcc0a0803092bf 0x4f609e803185de 0xbca49fc349127d 0x67c0c8496183fa)) (q (w 0xd7c1b0806692c7 0x259e1ac82ec92cb 0xf6a4b4c31505dd 0x15c42cd496b8db6) (w 0x259e0fd896692db 0x19c07e835b05dd 0x17142fb496792ce 0x176419d829c92df))) (q (q (w 0x1bbe3a086ee92e3 0x181a4b9c04f12cd 0xb924bac5bf0b8a 0x16e430449778be2) (w 0x14cc27746098c16 0x1bc1c2460b8a5e 0x145446f497980e2 0x237e2ec83330ae2)) (q (w 0x18ca4bdc5e50be9 0xa6c05d81a7034a 0x139427840bb853a 0x25f623387ca834b) (w 0x18b631686d907b5 0x8e6043823900cd 0x1f2a36cc5cd0bc5 0x11843e5497f88da)))))) (q (q (q (q (q (w 0x260e06484489303 0x1f0c25a897f0f36 0x1f742e885d30f9e 0x25f43e847dd8db2) (w 0xa0c13780668fa3 0x1f443ee85e292fb 0x1f760dc85028fa3 0x1d2a4bfc26d00cd)) (q (w 0x243435849858d46 0x261e199837e921b 0x11224c4c0c500cd 0x14843e9498b818e) (w 0x17d23e8c7d10f96 0x1c8435d498d91ca 0xd1602d83450ca6 0x5f413e82dd073d))) (q (q (w 0x26c23e81088d77 0x14440d181d4931f 0x13c42e085f49323 0x265647e837e9327) (w 0x265e2f583270bea 0xcec2ec895b0be9 0x68c14d49998bd6 0x324157499b8bba)) (q (w 0x24260b68908933b 0x267e2fc85c109e1 0x268611d818f0409 0xce60d083390535) (w 0x13f24d1c0530445 0x18d436f49a5833e 0xdfa31ac6f707b6 0x6c415546df85f2)))) (q (q (q (w 0x38607081e08def 0x269e06482d50559 0x4aa4d4c5cf119d 0xc9415549ab82e6) (w 0x26be06482ac935b 0x26c61d8851d09e9 0x13ba225c0c90895 0x24c434249b389ca)) (q (w 0x26de0ab8380936b 0x20aa36ec6dd07b5 0xbec4db482b8ba6 0x26ee06582ae9373) (w 0x1a1a4dec3250559 0x6e415546878e82 0x1b943a3864c937f 0x18f434449c180b6))) (q (q (w 0x1b0c353899a8c7b 0x270e27284f88d13 0x193c02d49c5878a 0x190e32186648c9f) (w 0x1c2a332c54d0be9 0x99c033470b928e 0xf1427e494784ee 0x272649085a2938f)) (q (w 0x67c0ec49cb8bea 0x26ce1d889b2939b 0x13c24cbc2fd132d 0x17242fc89cf8e16) (w 0xc7414a49d18b8a 0x275617e88ea93a7 0xabc15682411275 0x26444da84f09277))))) (q (q (q (q (w 0xf6a4dac4e50a22 0xb5c14a46e38dc6 0x276624785f693af 0xb4449c49db8bd6) (w 0x27762c185009273 0x1caa323c7390c8d 0x1b424efc73f0e82 0x18ac00046d18e72)) (q (w 0x5c4095462b8e8e 0x25ce4b3897313c3 0x181a4f0c04f13c1 0xa9c0f449e38bca) (w 0x279e07f812493cb 0x8624f4c1fd0321 0x14f410149eb83fa 0x128c1ee849e93db))) (q (q (w 0x128e2c18502893f 0x140a4f7c5290bc5 0x2322c5c1b70b16 0xd94033408d807a) (w 0x9f449a49f186c6 0xd441a78066926b 0x26a62e689a893e7 0x38a4fac1b50555)) (q (w 0x31433749f78182 0x1122337c2ad0556 0xb741d049f98186 0x16042b085b293f7) (w 0x128608584a093fb 0xc444ffc34d0739 0x280e2b185b29403 0x1272502c04f0245)))) (q (q (q (w 0x11943d9449d87fa 0x173441547b388ba 0x110622084fc9057 0x17da329c7210ca5) (w 0x162430a4a078bca 0x17c02e836c9413 0x28362b485b09417 0x283e32687470ce5)) (q (w 0x21ea508c5210fd1 0x16a43dc46108ba 0x160c2d84a0f941e 0x3f41774a138c3e) (w 0x28561a6831312fa 0x12b625684a91249 0x27fa50bc10905dd 0x17ca4ffc313142a))) (q (q (w 0x28562f286d911ca 0xc6450cc1ff05d9 0x287629486d89437 0xab250fc0c9088d) (w 0x11943d840cd819a 0x1c8433b4a2188a2 0xbac10c469f8d3e 0x288e48f873a8e43)) (q (w 0x15ec36d87490e39 0x7f417646db87b6 0x9ec1348066944b 0x241e3ad890684d3) (w 0x1ac211bc087046d 0x23ec14d46b18eb6 0x1ade36586b6944f 0x28a629185291181))))))) (q (q (q (q (q (q (w 0x1cfe39f891b0c09 0x16a317c62f0001 0x139427d46538ca6 0xe7a515c5711237) (w 0x263a516c3530c3e 0x8fc4f6411f823e 0xf2e1d683ca931f 0x13021e4c3ad0791)) (q (w 0x10442c744c1881e 0xeae1d583c08b1f 0x70a1e0c40f097d 0x10442c641c38052) (w 0x71601481c4881f 0x7220e3c029038d 0x9c06741c98476 0x102e205842a819f))) (q (q (w 0x10201fc025007d 0x104411c4025804a 0x2f600f80bc8083 0x108211cc403083d) (w 0x8c1e344118806 0xee00e803a878f 0x12ba1dec3a30779 0x10242be441f880e)) (q (w 0x10ae204857a8843 0x108a1dfc3a3077d 0xe9c21944238806 0x6ae01081aa8867) (w 0x6b20d4c0210351 0xb4449b41ad8042 0x12fe1458970895f 0x15ca0d2c50d0349)))) (q (q (q (w 0x19409e45738bba 0x4f620486da80cb 0x25ca2bdc2d50cdd 0xbfc478457d8632) (w 0x2ee2ed80ba8b1b 0x6a000c6370001 0x194402d401b8c7e 0x18de326805a8bb7)) (q (w 0x1e202dc65500b5 0x196c04b40798cb2 0xf6e37083da812f 0x11e2219c6ed0865) (w 0x1c6429b44798de6 0x18fe39985ca8a6f 0x172a326c7350b95 0x1d6c04b45cb8e6e))) (q (q (w 0x11e63ad8478812f 0x1c5a29bc75b0a6d 0x1cbc39646518e5e 0x6e381801a8cab) (w 0x1aca03cc70300f1 0x1d3c31f46598e9e 0x19363a0864c8c7f 0x1a2a32dc6cb0d31)) (q (w 0x1d1c333466f8d96 0x18de3a386368ccf 0x18ba345c7490d9d 0x1d244b5462f8e92) (w 0x1ace39c86d48d33 0x19fa330c7390cc1 0x1bf437d467f8e72 0x19e637e86788d97))))) (q (q (q (q (w 0x2367c6fd0da5 0x1bf402d40018dfa 0xf6e37e83da80b7 0x19b2325c6bd0c95) (w 0x1af4341466d8d7a 0x1a4635e86908d07 0x321f1c3e30019 0xf8400643ad875a)) (q (w 0x1af642b800c87c3 0x32369c7e70019 0x218c00646d590e2 0x1b863e4800c8db7) (w 0x32376c85d0019 0x205c00646f3907e 0x1bf6435800c8df7 0x32381c7a90019))) (q (q (w 0x219c006471790de 0x2600483e6801b 0xf1a005c00b07cd 0xf2a1d2c405074a) (w 0x10341e443c7881a 0x72601481c88793 0x1af21d6c02b0759 0x1dc436943cb8efe)) (q (w 0x10163cc86d487cf 0x1b82206c78b0db5 0x1e1437646bd8eda 0x1b563c1885a8da7) (w 0x1bea36dc77b0de5 0x1e4c37e46e18eee 0x1bce3b487028ddb 0x3237dc7970e2d)))) (q (q (q (w 0x184032400d8f1e 0x19618c896680c3 0x1b6a37ec61f13fd 0x2c20647038012) (w 0x2436a440d8ac2 0x41e08383e08e2f 0x24fc03380fd05e1 0xc4413382770e33)) (q (w 0x1cbe1ae82ec8e5b 0x1cce07e835b05e1 0x17344d481bf0809 0x1cd61ae82f4880b) (w 0x1cde23584670f55 0x1ce622a846d0f61 0x1ce639c89050f55 0xe5a3a0ca190011))) (q (q (w 0xab23a3c27105ba 0xb4c1cb8947018a 0x136a3a4c3470622 0x1bfa307c4e30c1e) (w 0x11c420f80750c76 0xe041bf85f7026a 0x247c364874d13c6 0x179439d87450e7a)) (q (w 0x195e18c86568dff 0x77e07281df01cd 0x1d3e12785451249 0x1d6e18c804f0431) (w 0x1da60a1809d019d 0x1db6247815b022d 0xa6a3b8c5890a01 0xadc3ce47778bb2)))))) (q (q (q (q (q (w 0x9542d1477b856a 0x18ce0f786328f07 0x1e1600580090dd9 0x220a38bc00b0e2d) (w 0x1e3e3dd878b88c6 0x1b7a3ccc91f0c09 0x1c8c21546df84a2 0x26c23d4c53500b6)) (q (w 0x2c437647c98aa2 0x210c00587028fcf 0x94c02282108e07 0x10c405c809684a7) (w 0x2e627284fc812f 0x205e2ee81a30a22 0x20fe2ea85710c09 0x20fa421c41309bd))) (q (q (w 0xcb43acc37f0eb2 0x17c441f48578be2 0x2176499859c90b7 0x206c00580090dc1) (w 0x218e0cb84f09037 0x108e211862d0dc9 0x18b619a83370bb5 0x26e2372c5690c29)) (q (w 0x243c2ce4867865a 0x18c02e828890d7 0x21be2eb88b080c7 0x88a438c78b1149) (w 0x150c2ce48f180a2 0x139c27849058ada 0x19fc0d645438a86 0x24de1a8897c9267)))) (q (q (q (w 0xf9a4b3c32d10b5 0x1fae3f5800b0012 0x150c27a83b50d31 0xcf42ba860492d7) (w 0xea448349718be2 0x101c30143a7874e 0x4d430349738812 0xca41bf49b18266)) (q (w 0x10242d04329849a 0xcb436f45a18806 0x193c2b786dc93db 0x1bca2b7c62f0c62) (w 0x440ec46dd8162 0x11843d5401183aa 0xbec0ad838093ff 0x64e0c984f0945f))) (q (q (w 0xd0e1a183410c9d 0x21da38bc88b0e2d 0x91c4d14a3188da 0x28ce29588769347) (w 0x1bea51aca310f5d 0x226644c800b0012 0x8c44e0c9c10821 0x1a6251bc59d0b46)) (q (w 0x150e2a1896b0a9e 0x76a200c0530801 0xe6a01ac0350332 0x24de16583a1126e) (w 0xdfa2b5c56b09f1 0x1e2449248f391e6 0x28c24b5c88f10c2 0x13a40c94a3188ca))))) (q (q (q (q (w 0x12442a985f28327 0xc7418d87c09473 0x28f61a982ac9477 0x181231ac635092d) (w 0xc844054a3f8ada 0x5741c34a418fae 0x217c492415d84ba 0xf6c38d47878f0e)) (q (w 0x18122aec55d0e37 0xa2c4cd485f8676 0x28c44ff87ae9487 0x291e0df8502948b) (w 0xdfa524c68d0c9d 0x184a126c24d066a 0xa2c19c45818b02 0x292e27384ee8673))) (q (q (w 0xb9a526c2290279 0xc0c4854a4f825e 0x8a40ea4a518bd6 0x2c436a4a538462) (w 0xcac52783808163 0x28365068604949f 0xe6c1d0827712ad 0x295e027812a94ab)) (q (w 0x1e1a52cc4e710c5 0xc9430c4787911a 0x296e23287aa911b 0x148c52ec52b10f9) (w 0x3c40a8811694bf 0xaec160881282a3 0x245e12f891694c3 0x272a52ac31b14a9)))) (q (q (q (w 0x1b8a531c55504aa 0xb9c29880f90cda 0x1564431466d85ca 0x9e418d83a094cb) (w 0x17d4490859a94cf 0x23bc3a985f494d3 0x29b6532855914d7 0x25ec490c9210b39)) (q (w 0x248e49185fa94df 0x109e13d84271405 0x280e146828f0c5d 0x65c12a85511369) (w 0x29ce16782ae94e3 0x26222a4c54914b1 0x27cc15582ad0382 0x1714302498985a6))) (q (q (w 0x29d632886a894b3 0x26b253bc4a509c1 0x217427749ad833e 0xa06140897e94f3) (w 0xbba4bfc18f0405 0x8ec4bf4a7b81fe 0x904121861492ff 0xe0c47e85f494fb)) (q (w 0xe0253fc2590aaa 0x17ac414415582aa 0x113c4184a819022 0x9f41d04a83906a) (w 0x2472542c17704fb 0x15442ce491d82be 0x29f653e8366950f 0x2492544c0b7088d)))))))) (q (q (q (q (q (q (q (w 0x64c0fa4a8b8bde 0x2a2e2f68a8a83eb 0x18de31b86490095 0x1422324c9470731) (w 0x6fc15845098b06 0x2a3e183837e951b 0x2402548c2b90bc5 0x2712549c97b0666)) (q (w 0x28aa4e2c5d70ae2 0x15c44e14a2b8a16 0x13fa4e1c50b0baa 0x25ea54ac83f0e2a) (w 0x14744e54a978e9a 0x15b44924a998a9a 0x179c2fa456d8aea 0x93c3a789251537))) (q (q (w 0x15162a28a9a8e9f 0x2a6e19a83371249 0x13bc54ec5c10be5 0x27264e485fa953f) (w 0x5dc0b489f30c91 0x2a8609f82ac8c93 0xe1a54ac5711529 0x4f20b0c25d02c2)) (q (w 0x17a42fb4aa388e2 0x78a242c485154b 0x25644f14aa7833e 0x20fc2b8886a92b3) (w 0x28c054862e9553 0x29e62a68a788153 0xa82435c86b0c09 0x25ea555c605122a)))) (q (q (q (w 0x156441b4aad8e16 0x142c5544aaf8ffe 0x179c2a585f49563 0x2ace13a85b08a97) (w 0x13ea2e1c5c30bf1 0x2ad64cd81a30b92 0x178a55bc5870b61 0x185255cc5cf0a32)) (q (w 0x2aee2c18613029a 0xe6c1cc8aa10081 0x5cc4fd404186a6 0x1c403985a2957b) (w 0x2afe0b4806680e3 0x78a560c2db0529 0x2afa561c27f05ae 0x15841024abf82ee))) (q (q (w 0x176a562c2230432 0x4fc1404ac78cfe 0x6e40f480ed01d2 0xb544a641e985aa) (w 0x2b2638384f0929b 0xef2565c8e512f5 0x2a92315c62b0d9a 0x273c4a746cd8912)) (q (w 0x2a962e384ee939f 0x2b362f385470be9 0x642567c2ff05cd 0x79a568c23d0482) (w 0x3aa569c1e3010a 0x6fc1574025804a 0x25b4263860295ab 0x1d2c48f850b0ae2))))) (q (q (q (q (w 0x17da263c7530caa 0xa2c17e899b130a 0x139428584fa92db 0xa2c19d82a295af) (w 0x2b6e3a6894e95b3 0x28aa56ec3210529 0x142c2784adf8baa 0x129c3034ae189ca)) (q (w 0x129e2ec83430c9e 0x1852571c54d15c1 0x2b9e1aa8ae58b0e 0x2b8a574c3470731) (w 0x200a556c54d155a 0x1412575c84504b2 0xc1c4a74aed8ad2 0x2bc62a68a6e95df))) (q (q (w 0x2ac62f2854d1561 0x175419a85790c09 0x1c440cf8ad695e7 0x167419287270556) (w 0x15c42a6850b1562 0x15544bd4af58baa 0x2be60dc82ae95ef 0x2bee2a68a6b15c5)) (q (w 0x2bf60da83630555 0xa1e0f18ad3050d 0x2bfe0138029055d 0xaaa580c35d0c29) (w 0x23b2581c2af0292 0x1ef21d9c3af0766 0x13944e34adb95b6 0x3fc09449c78a1e)))) (q (q (q (w 0x143c05c4b058632 0x2c260d98502960f 0xe641cd826b157d 0x6d41ac82aa9617) (w 0x27cc0668066961b 0x17c01f84ae819b 0xf2601583c8895f 0x2c3e5858a8513e5)) (q (w 0x92e2a8824b0b39 0x245a588c3470555 0x33c07549178582 0x17e2067c05d007a) (w 0xc9c4b64b138e16 0x7fc179496d8bd6 0x2c5e0fd82ec962b 0x15aa2e5c6ab0b95))) (q (q (w 0x15ae36b86e3074a 0x15aa0e2c18f0389 0x10be21784310c72 0x1e12015c02b078d) (w 0x2cc36e43c7912a 0x18602e80608ad7 0x2b9a202c4051055 0x176456c46d78c3e)) (q (w 0x143e28789b28dbb 0x25a3b6c3090ed9 0xb040ae4097851e 0x1e161b28aa082bb) (w 0x2712415c5d31521 0xc0c4ed49b38a16 0x24ee57f893a938b 0x103238cc3130e31)))))) (q (q (q (q (q (w 0xe8c315440d8ac6 0x276e1688b0e8c57 0x2ad2256c4070959 0x10242b64a918bba) (w 0x192618f86488adb 0x25b21d9c3a30765 0x10242b7496d856a 0x28de2d08a368adf)) (q (w 0x25a3a7c2610e9d 0xc1c53f40978146 0x131e2ea84c68147 0x38a51bc021146d) (w 0x14fa53fc2dd007a 0x14fe0ff85610afe 0x15fe2b185611131 0x58a44cc9751335))) (q (q (w 0xb4c1564975941e 0x64411e8368941f 0x17ea1b4cb030556 0x2082246c557091a) (w 0x279a55ac8c70666 0x2b66057831702ea 0x255a573c10105dd 0x2c3e1d0839b0506)) (q (w 0x2c662ac819711c5 0x2c6e2da83f90b61 0xbb242ec57110b9 0x118440c4b1d869a) (w 0x2074590c827163f 0x13c42dd89ee9647 0x2c9629487091232 0x258618c810112c1)))) (q (q (q (w 0x23423bbc33b0eed 0x2c9e46c88bb0c3a 0x13d2594c5b90be9 0x14944404b2b8a9a) (w 0x142c3f94b2d9182 0x2322597c7f10fea 0x2302598c5110a3e 0x2cbc59888bf0a2a)) (q (w 0x194568836a965f 0x24fc4b282f3028a 0x7f40028319009e 0x1fec55887f29663) (w 0x235a3f9c7f10fea 0x1fee46188d10a9a 0x144f5827312bd 0x2b2e56586d892bf))) (q (q (w 0x2892599c1b313d1 0x2852598c3191662 0x1cb410c4b358a9a 0x140fe8b31166f) (w 0x2cee4288b398632 0x23fc50181310c9d 0x1cc199829b0542 0x6fc0ec80111052)) (q (w 0x15c44668191033e 0x19542d1859d0aea 0x1d143a186a30cde 0x1e5416185e30e76) (w 0x173428d886d112e 0x257c07e82f2967b 0x231446d8b3d0ff2 0x7f459882210a82))))) (q (q (q (q (w 0x236e1238b3b0632 0x862499c9330c59 0xc640fe8b3111b6 0x2cee4b181d491b7) (w 0x18c414789630535 0x2cec0cc830d0d72 0x7f410382e1030a 0x19bc1bf886d0f2a)) (q (w 0x1cec3a286a30d92 0xb0c12f85d31056 0x146c42887f91052 0xc943978b1d0216) (w 0xbb4598836112be 0x231446d81fd0632 0x7f45988220861b 0x15fc46946b98632))) (q (q (w 0xc364b0830d0d72 0x15fe2e485bb0535 0x235a35cc3fd024d 0x148c452430d861a) (w 0xaaa46dc7ed113e 0x37e0df8a8d01be 0x258e0fe81bf0321 0x28a42e98a271055)) (q (w 0x67c4618a27856a 0x7f417683250322 0x2cf6243856e951b 0x17cc51c859d0262) (w 0x195415083850022 0x1a8c364866f0e9a 0x1cec3a2873d0e86 0xa3c4618a2913de)))) (q (q (q (w 0xc9454685bf0b8a 0x1e24430818505da 0x86412382b5113e 0x67c18c82210a82) (w 0x1a446081fd0322 0x64420682350512 0x1c41082190442 0xc644b081fd1662)) (q (w 0x258c59c8b33061a 0x2a361ea803a881b 0x17459fc36b1449 0xc644b18b3900be) (w 0x64411a828880bf 0xc6402f8b418432 0x2ce45998b3103fa 0x2d0e08f860e80bf))) (q (q (w 0x18aa5a2c9631645 0xe8c1f583d3167a 0x13bc00f81310be6 0xa840ec85c5051e) (w 0x67c0cc8a270afe 0x168c2ce81911676 0x19bc498874d0caa 0x1d1439e87430d46)) (q (w 0x174c41588ff0e76 0x153412f851f030a 0xa62315c2b500d2 0x2caa14cc2a10b7e) (w 0xa8628f81990776 0x120c245860f1175 0x2cc22f87ba8b7f 0x229445d849d0256))))))) (q (q (q (q (q (q (w 0xa6406981d8893b 0xec454f40d3870a 0x1a9444189310e9a 0xb7c07280b70532) (w 0x16fc24e8b43052a 0xbcc15a862b114a 0x17c0cf8b4505da 0x18c04380850116)) (q (w 0x86411081911682 0xc644b081fd1662 0x16444b18b391666 0xc34206854d0a3e) (w 0x289424ec32500bf 0x143c44345bf8632 0x12944f188a9119e 0x117445e460f89be))) (q (q (w 0x11c43c3462b9152 0x15d44d883ed0996 0x18ac2f28a150c0e 0x278c463452d8a5a) (w 0x14b426f860f094a 0x19541c285a30b3a 0x1d0c48f86c91262 0x178c39d87450e7a)) (q (w 0x97c00382c3080a 0x236457a88ca880b 0xa5408f84051186 0x71c39782a50c4e) (w 0x2b44043808b00d2 0xc9410c81911682 0x7f418c82f301fa 0x2cbc12f836f0a82)))) (q (q (q (w 0x257c512830d0ac2 0x2cc40fe82f301fa 0x16fc4b0800b0632 0x71c39787f28117) (w 0x8640c88ad1048e 0xa52202c32503fa 0xacc3bd852d8166 0x18ae23287f68b7f)) (q (w 0x1dee3f680b30f3a 0x2dc39d86a30531 0xb7c28d80e51056 0x16fc3bd82950fee) (w 0x2d040428237033e 0x258c3f082190322 0xc3404587f1080a 0x3f44af8a25064a))) (q (q (w 0xc6459881fd05e6 0x144b0800b0ac2 0x1184440408b86de 0x228c2dfc8d1080b) (w 0x1b2433780d28f0f 0x20ac39d87450d46 0x22c3c340d391a2 0x22e4b0800b0ac2)) (q (w 0x213245ec2c311a1 0xc6459881fd166e 0x144b0800b0ac2 0x2ce442449618116) (w 0x2bd44254a278a3e 0x1cbc0df82a510a6 0x2a7e23287a4854b 0x2cee14a80b3109e))))) (q (q (q (q (w 0x1d342f985c50535 0x1cec39e84830d46 0x174c05989ef0256 0xacc409884f05be) (w 0x21141528b3b9676 0x1504192830d1092 0x3f44af808b12c2 0x86411b824705e6)) (q (w 0x67c18c8a251662 0x1cb40fe80050322 0x7f418c80050432 0x2cdc3f242a59662) (w 0x3f44af808b054a 0x2cc40fe800505e6 0x7f459882210632 0x8d40e3408b8632))) (q (q (w 0x7f459882190322 0x2cc09542a58632 0x91c13487f28e5b 0x258618c8a248fe7) (w 0x257c11080fd0d71 0x25844f58237054a 0xc6400281fd1662 0x2ac442642a58116)) (q (w 0x1ae6424884b10a6 0x22dc48f89310c1d 0x117439d873d029e 0xb0c4d485e311fe) (w 0x2aa445f88a11196 0x2cc3d9484b8bca 0x247c498812b0c1e 0x23fc39d873d029e)))) (q (q (q (w 0x236416189a90bc6 0x1ece42588c71152 0x24c4307814f0709 0x1cf445c891f0d92) (w 0x178c22e873b0e8a 0x232446a88d10baa 0x1ecc45e88c11146 0xff41fc86270d72)) (q (w 0x88412387f30a82 0x145978b390432 0x257c397808b061a 0x2cc40fe82a50e66) (w 0x158c10f460f8632 0x2174570421f84d2 0x233c36c88ca8d73 0x1ece4ef859c8e5f))) (q (q (w 0x87c30783251449 0x2cc404582a50e66 0xa9618c800503fa 0x1fd2307c72d0f71) (w 0x18c59f472d965a 0x8840c88563046a 0xc640fe8b310432 0x258c59c8b330116)) (q (w 0x17c5134063854a 0xd8410f872d064a 0xa94599808b05da 0xc6400281fd1662) (w 0x1fc428d87f68e67 0xa94599872d0e66 0x22c1768361043e 0x1418c81fd1662)))))) (q (q (q (q (q (w 0xff43bd812a8e5b 0x1410c8221046e 0x8dc0cf8b3a8e67 0x17c10c8191108a) (w 0x258c1768733064a 0x22c1528b331672 0xc6400281fd1662 0x212202fc30d0a9a)) (q (w 0x17c1528b39081a 0xa9459982ed0e66 0xc640fe8b310116 0x67c069860e80bf) (w 0x644123823707fa 0x209442682190442 0x87c396873300be 0x18c176832506c2))) (q (q (w 0x140fe8b310116 0x258c59c8b330632 0x12743d2405f854a 0x2cc2b182ed0f72) (w 0xc6453082950442 0x2ce40458b3103fa 0x17c15982a512c6 0x1f8415c87f680c7)) (q (w 0x2ccc02f80630fca 0x17e15289631672 0xc1c54788fd129d 0x2c0c586806680c7) (w 0x2a1449f8b0a8117 0x263455c40d38626 0x23ec2f1421f8586 0xa961458777046f)))) (q (q (q (w 0xc36445846110e9 0x10364c388fd12f5 0x127628689490349 0x1dda307c2571249) (w 0x68c14c472d8516 0x1dde1938a2e8e67 0x178a3bdc0c1055d 0xc1c53647f39232)) (q (w 0x21360c781c29097 0x274a429c5550be9 0x17ea42ec0b305b2 0xdfa43ac553092a) (w 0xb64522488b84be 0x22e62e788e8916f 0x20aa45ec03f03c1 0x11cc3a748c98a36))) (q (q (w 0xb9c1bf8a4f0bee 0x233e35886c90e9a 0x6000867b0339 0xdfa0cec67f0c59) (w 0xbe433dc2b9064e 0xc3444a48d584b2 0x154428f8862861b 0x13c628f84f0912b)) (q (w 0x19a44ac5bb1129 0xc3449f4067861a 0x196186806491f7 0x2422018c30d0061) (w 0xc344be48ff861a 0x15f6186857c9213 0x9a249dc30d1275 0xc342bd4269861a))))) (q (q (q (q (w 0x1bf618686fc8af7 0x259249fc30d12ad 0xc344f84949861a 0x257e18689f292af) (w 0x2a3a4c30d0e91 0xc3438c400b861a 0x251e18689468e33 0x223a0c30d0e81)) (q (w 0xc3449b4009861a 0xa061868280926f 0x29524b0c30d1311 0xc3455f4965861a) (w 0x7a618681e892fb 0x276a324c30d0c91 0xc340664989861a 0x26361868b0e819b))) (q (q (w 0x17a49ac30d1269 0xc34045405f861a 0x34e18680d28117 0x185a186c5b913b1) (w 0xa415449a9864a 0x1044a04027804e 0x12f42c380668053 0x1064ab86170c2a)) (q (w 0x21f24e9c00b0795 0x22024ecc5270a36 0x27664ec88c10a42 0x17d24edc52f1499) (w 0x31403349219242 0x255c15582ad0382 0x6c40f349df95fe 0x2bfc4ab857a93d7)))) (q (q (q (w 0x27ce0df850693e3 0x19a513c0ad0dd9 0x93c1bf4a2f82e2 0xf40334a4d865e) (w 0x295607380ed018e 0xe02530c0090de5 0x12ec3094a85864a 0x158c2b083c69553)) (q (w 0x5ac0334abf901a 0x3144a84b0b82fa 0x29860058a6092a3 0x2362586c0ff013d) (w 0x175c44d486f90de 0x6e41b445d79152 0x2bfc0324369859a 0x2cb617b8294961f))) (q (q (w 0x1bb2598c0b3059e 0x5642ed4b37815e 0x9743164b3982a6 0x2cf618b82949677) (w 0x2cfe1618251070d 0xc07f8a0500cd 0x1be03789749683 0xdfc1c0825d12e9)) (q (w 0x71611d81c49687 0x15f25a2c2ed0556 0x13ea2bec0270166 0x28ba2ffc5c10bfe) (w 0x5c4071416782ce 0x9244ba40e3807a 0x28be1c0837f00ea 0x784132827300cd))))))))) (q (q (q (q (q (q (q (q (w 0x2d261828b3e968f 0x3a407380831275 0x299249dc0c90107 0xe1a5a5c4e50a22) (w 0x93459c83811676 0x2d3618a880e9677 0x11745a7c46710ed 0x2d4e49d88b096a3)) (q (w 0x32449d8ad5166d 0x11344524b55859e 0x2d5e05783ac889b 0x2bd242bc25f10ad) (w 0x106443b4b5984be 0x1f042728a6c96b7 0x181a5aec7bf0faa 0x3a25afc4a5064a))) (q (q (w 0x1132074c0af0182 0xb3c56e444d88a6 0x9740084b618166 0xec44a14b638ca6) (w 0xccc196881096cb 0x1a8c48f889896cf 0x2da61dd84f29133 0x18ba5b5c05f0dc1)) (q (w 0x2f432f866316c6 0xa34147813b0af2 0x266c44c87331522 0x1c4435183330346) (w 0x1ccc2bf84408277 0x1a8c0d185191132 0x1dc4ba44418e22 0x197e1288a8e8af3)))) (q (q (q (w 0x209a331c0b31679 0x213a5b1c2b50586 0x2db65b18813057a 0xa62564c5c11591) (w 0x281a00fc01f0042 0xe12480c3091202 0x157a5b7c25d02b2 0x12744a183b50e36)) (q (w 0x1c6e008803a8abf 0x2da24a1c05f0da9 0x116c4414b698332 0x2d445b9c8a516e3) (w 0x226c22988a496a3 0x2dde05786e096eb 0x8a452cca590535 0x68c3964b79844e))) (q (q (w 0x2df60d1891a96f7 0x13fc48183c31511 0x2227fc1a30a32 0x237a481c0ff162a) (w 0x1d943b086ab0ca2 0x1d8619985710c12 0x68c28a85ff107d 0x1a9c3af86a90ca2)) (q (w 0x1cb448a86068bff 0x31c22346518be2 0x17fc38a8a90818f 0x14562b88515107e) (w 0x266a354c28f0179 0x14562ff85150b8a 0x2f22ffc1450211 0x181238ac42d0862))))) (q (q (q (q (w 0x1ffa46fc56d1516 0xe0248ac80f05fa 0xbca544c15b0612 0xe9a2ffc2ed0bfe) (w 0x266a1d3c86d0bca 0x19bc09d4a9192de 0x2ae439d87450882 0x4ee15a83330a32)) (q (w 0x110644e887b1175 0x14543b0487b96a2 0x103228ac2b50666 0x103615a825f0a9a) (w 0x101e20484070c11 0xa52204c0b31581 0x14b43ec4609966e 0x5141b5476185b6))) (q (q (w 0x7f451282f315a2 0x22ee17b8408913b 0x2ea219c6390865 0x2ac21e40bb9406) (w 0x2cc56e43b7876e 0xfc41fa84f48c73 0x2b06218890687e3 0x195e032827b0cad)) (q (w 0x183a56ec4931201 0x3c31b460f8a96 0x2dfe0dc802a962b 0x15aa032c06900c9) (w 0x1f9a5c0c29500be 0x8a45554b8380be 0x2e0c3ec4aab844e 0x1f9c3ec4b83901a)))) (q (q (q (w 0xb0416187ba8fcf 0x25dc10485f4970b 0x2e1e2f286590e9a 0xab437b80990de5) (w 0x1e845c2879d052a 0x2e2615983250666 0x4225c5c0c10559 0xbb4062818f07c2)) (q (w 0x2cc15682ab05de 0x63e5c58027052a 0xaac16181b10fc5 0x2e2c0c7883b0ef2) (w 0x2ddc14a43e18566 0xf845b387fd113a 0xacc2fe836f1712 0xf86199832d064a))) (q (q (w 0x1de63d183150f3d 0x1f7c4d384511009 0xc9418a880d0586 0xab40648a82900b) (w 0xcb419282b3100a 0x2d9c18a87fc900b 0xcb41f08779100a 0xf9408443e18666)) (q (w 0x50c0d8897f0ad6 0xbbc176879d0132 0xa545c282ad0556 0x1e8410383250566) (w 0x42619687a30666 0x50e23b843101f5 0x67c0dc80b90f6d 0x11841df83a50556)))))) (q (q (q (q (q (w 0x50c21e85e108a2 0x193c36886b30cd2 0x11c02480450c5a 0xc94159811d022e) (w 0xde419b8335065a 0x1e843d6876706e2 0x2e143ce87bb0666 0x139421d84ee8173)) (q (w 0x6e42ac87b70a1a 0x1e7405c82ab0f6a 0xc941598b850f76 0x1d2c38883330f42) (w 0x1c2437787570ce2 0x1e6c24985f70ea2 0x1e8c1f08109062e 0x2e61b885e5065a))) (q (q (w 0x2922084c03b03ad 0x75c10681f9003a 0x50e0cb85490326 0x25437184eb0e61) (w 0x18ec318843101ea 0x12402288cb0c5a 0x45c0c280df008e 0xc940508b37023a)) (q (w 0x1e444348337066a 0x17dc3ab86711126 0x220a04ac5e50926 0x1140a180f58a4a) (w 0x230c0cf8b190ab2 0x196c33787090556 0x124c2fb87570ea2 0xcb416188930fb2)))) (q (q (q (w 0xdc41bb8337066a 0x50e15983250bca 0x3243f786f70da5 0x25422881f9855a) (w 0x194a04ac325015e 0xb242bd86ad00d2 0xacc01387910fee 0xf40bf80ec841b)) (q (w 0x11443f783778af6 0xefe15680c9004e 0x832013c02706ed 0x247c4b98095077e) (w 0x21ec24985f70e96 0xde419b83350666 0x2e42f283e106e2 0x79a04ac2b3064a))) (q (q (w 0x1af40d8893d01ba 0x79e1598325015e 0x50c04a87bf004e 0x2e41f0887b062e) (w 0x1f8a0a1c2b3064a 0xc8c16180b3004e 0x21ec1b781431076 0x2e41f08207065a)) (q (w 0x1efa013c2b3064a 0x20ea0a1c7e3062e 0xc9419682c3031e 0x79c3f1420d8566) (w 0xa540c780950166 0xcb405c8027041a 0x2c82013c2b3064a 0x9e01380958666))))) (q (q (q (q (w 0x2e60cb85510d71 0x1fe44d384511165 0x1ef419288d70586 0xccc0138829004e) (w 0x79e1f28a16804f 0x8362b8850b15e1 0x242a1b8c9ff0f75 0xc1c57b43778612)) (q (w 0x1f4c31c880686f3 0x271c50f88b0877f 0x13941d884f3039e 0x118425287f71186) (w 0x1c4448f870913c6 0x13dc015874b0ea2 0x1fc416188c287c3 0x13ce31c880c88ef))) (q (q (w 0x18e43df456b8fb2 0x15ac15982c30fbe 0xacc1f0837715de 0x26921f0c4770bca) (w 0x32450f8a730786 0x1fa416188828ad7 0x178616187e88af7 0x1fda1f0c3e10af5)) (q (w 0x11dc1f0850d0a22 0x11de22788b087c3 0xf8601383e106e1 0x287c1ed84a91161) (w 0x143c25285770aae 0x247c38489e30c0a 0xac2f2874b0ea2 0x12a6449886909ee)))) (q (q (q (w 0x2034334c3210ec1 0xddc57786ad8fb2 0x230c16486af0952 0x17941b88297004e) (w 0xb2623083e10396 0xf860158a1f10f1 0x247c4f184a508a2 0x2002254c4f70e96)) (q (w 0x21f43e58aef0c72 0x179425483770d5f 0x9c15982c91106 0xb2623088d706e2) (w 0x32449d8945166d 0x56412b83828953 0x114443c4383860a 0x112c4a28b568d73))) (q (q (w 0x1ae43bcc0c91276 0xb2444182b30af6 0x29ac59542c986e2 0x22c22bdc3b10a9a) (w 0x1184465844f16aa 0xb24402c8830fbf 0x2b541e5490b86e2 0x2516057893d90fe)) (q (w 0xb243ef85e11215 0xf44a645e186e2 0x2c0c281824500ce 0x21fc0dc8aff0556) (w 0xacc16487df0bc2 0x278458742c986e2 0x242e12c8a868bc3 0x1fda4a6c03d01d9))))))) (q (q (q (q (q (q (w 0xae43f049a596da 0x1f861b78b6d134a 0x271e3d082b90f75 0x1c2428749e18592) (w 0x285e57785590ea2 0x292646b82b91051 0x29ae45882b9103d 0x220a539c461104d)) (q (w 0x29aa541c8190572 0x181c252844f088a 0x1f641bb874b123e 0x230c50b880d0c72) (w 0xacc2f28a730572 0x2bde541802b1492 0x2c3e46882b91049 0x2bdc41182b91195))) (q (q (w 0x208e164802713c2 0x21ac3ae837b152d 0x10f21bdc5e50c0a 0x18e43e149e1954a) (w 0x17941bc83770ffa 0x29ce5398a82952f 0x43188b390145 0x13a421e80ab014a)) (q (w 0x1bbc38484ef0b8e 0x124c18487510af6 0x14742a683b106ee 0x26642098a768147) (w 0xc5c12c883b1532 0x18e414a880d05ee 0x28c3ec81750166 0x1474313837b0aea)))) (q (q (q (w 0x21ec2fe85910a9a 0x21a41b78b6d0566 0xae446188930f22 0x2c2437640a38bca) (w 0x1814252856913f2 0x29ac3a5891f13c6 0x29cc15c844f06ee 0x29aa052c7e10bca)) (q (w 0x9b40f1437b889e 0x2cc1bd8a55036e 0x2c3c05287d902ea 0x2374159887b0146) (w 0x29cc15c87e106de 0x208c4e38a491506 0x118c051c0270592 0xb2628e857a814b))) (q (q (w 0x28c16280a51105 0x1edc5ac87b4814b 0x1d621bdc7bd0f72 0x6740d4457b84be) (w 0x245c47e8376833b 0x18e43ea41a98612 0xe0409a8b428c63 0x14544144759849a)) (q (w 0x126424d89028a2b 0x25cc48785a08f6f 0x13bc21c85f28b43 0xdc01c89c08873) (w 0x76454685a28073 0x1d4c33786550022 0x1f562a685f30eae 0x1ca429b893103e9))))) (q (q (q (q (w 0x15b448284e70e4e 0x1a34196825f1536 0x7d619a83370c9e 0x25d400e802103b1) (w 0xe142d189b100ee 0x247c364866f0caa 0x15d43a587570ea6 0x17942f9825f10d6)) (q (w 0x3fc3db81248a6f 0x4d413089748d1b 0x278c1bf83810aea 0x1d5c48f86c90c0a) (w 0x24ca393c5e50e96 0x64c06b81d90042 0x19bc19a83330a3e 0xe1c0ae87510e12))) (q (q (w 0x17942fa87570d92 0x140a0aec54d04be 0x10c421e4823939a 0x12441da80a90c5e) (w 0x168c01b80390c9e 0x195401a81d90326 0x1d4c33786ef0e12 0xd628f87570ea2)) (q (w 0x2a402d803701b1 0x6b405b867d0d02 0x1c240cf81930562 0x1d5c3a880350c86) (w 0xea427740358a3e 0x62c0d540378746 0xdfa054c2e50073 0x11d409e40d98b2a)))) (q (q (q (w 0xce4173860513c6 0x179435186b1123e 0x1d644f1413d8516 0x1d2c3ab891f0d92) (w 0xce618c85e08563 0x25d21d1c639101d 0x1afc3ac4135826a 0x10c600489d28753)) (q (w 0x840c383330339 0x1c4448f8a2b0c0a 0x1d2c130824f0806 0x25ec556820d14d2) (w 0x142c2b8854d0bca 0x1a6433e81aa830f 0x13bc52584e90afe 0x22bc2a6821e833b))) (q (q (w 0x93e3f788b11156 0x61a201c45111a1 0x61e2b88af104be 0x61c2f0c4511185) (w 0x13dc597824f0806 0x3244de424f8bca 0x1ed42bd8643859e 0x15ee2f281870fe2)) (q (w 0x2cc3a683770fad 0x2ae4167893b0e7a 0x15ec3fa88d10f72 0x13dc59780a5049e) (w 0xb3c57a424f8bca 0x1fbc45587b104be 0xdee1bd879c8af7 0x1a0612f84510fed)))))) (q (q (q (q (q (w 0x17863408af50bc1 0x1ed42f1854d0f65 0xb3c2f047b38f76 0x15c42bd86810f66) (w 0x100c457457b814a 0x100e27b8b2f0af6 0xf0c0cf83251529 0x32422582af055a)) (q (w 0x179427b8b2f06f6 0x1e7412f87b2855f 0xdec16782ae86f7 0xabe27b8b2f0ae2) (w 0x3240ba80b301cd 0xabc3dc87d7059e 0x21ec12783090806 0x26cc442424f814a))) (q (q (w 0xabc4ce88b2855f 0x1cec3888a2b033e 0x234c3de85e3059e 0x29412788d7118a) (w 0x2082127c4f7165e 0x1e24430888f0276 0x209a157c8c30fe2 0x1674199872b0fe6)) (q (w 0xdee2a685711562 0x1fdc201c7f30ebd 0xdec1b9825f0c0a 0x61e2f28571030e) (w 0x2194468813b1049 0x61c3fa878d1122 0x13dc59780a5055e 0x1fe428a88d28277)))) (q (q (q (w 0x230a09dc24f0276 0x1d3421c418788ca 0x97c2ce87291262 0x153427285710bca) (w 0x13dc59781870c56 0x12442ab85f2830f 0x61c23288d0849f 0x61c23288d6830f)) (q (w 0xbf442b413b8276 0x124c32387d4830f 0xaac2bc862d033e 0xe1c192833700ee) (w 0x1d5c16786c906fe 0x25ec4e58575104e 0x97c2f28af1081a 0x147c3dd88930f22))) (q (q (w 0x120c56c86ec80ef 0x17c41383330a6e 0x203441d87d91662 0x1dc18382fd0612) (w 0x230c3fd87bb0a3e 0x29443d84c31126 0x20dc059833880ef 0x1ed43e98807059e)) (q (w 0x15344108483065a 0x23a44c38a0706fe 0x7d21b9c3790bca 0x6b40ec801d00e6) (w 0x168c24386e30d06 0x153450a80370326 0xcd4199825f0bca 0x1036167818e86f7))))) (q (q (q (q (w 0x2ad421cc32505ee 0xdea28ac7b5106e 0x97c2fe8515120a 0x120c421437b85fa) (w 0x208a28aca150b46 0x1e2445f897512f2 0x53c4d885150a9a 0xe142b48575094a)) (q (w 0x130c1bd86050c0e 0x17f41b7862710f6 0x247c12f8a290b42 0x1d1433786c90e76) (w 0xddc3a186551262 0x1cf43a68a3906f2 0xdcc2f280a513de 0x1cf4364874d06ee))) (q (q (w 0x1dc51489ef0e8a 0x97c2f2813b014a 0x1be00e806e80ef 0x1fa209dc4611061) (w 0x14563fb837b88c2 0x1940fa407780ee 0xd451c85f3090e 0x209c1838375101a)) (q (w 0xcd419b815d1076 0x97c192832d0666 0x224c3c888690f26 0x147c2f281a90fb2) (w 0x196232878a806b 0x120c19c407780ee 0x209421c82cf140e 0x2cc19683331072)))) (q (q (q (w 0x17c56c800c82bb 0x7d43db800c83eb 0x1d6417e883900be 0x202c520815d0c0e) (w 0x1d341bb8aef0fae 0x1d1439e891f0d92 0x28a446085e30e76 0x1794052887b0986)) (q (w 0x1ee446888910f1a 0x5763ac8606801b 0x1cec3a2891f0d92 0x119400687f483eb) (w 0x2212006c07711a2 0xce646b807788c2 0x164c2f1400d801a 0x1b0c48f89190c0a))) (q (q (w 0x100c4d843758d7e 0xdfc1c0874f0b32 0x63a1bac48706ea 0x113c4414403859a) (w 0x12a429bc8b10873 0xccc3dd8827059a 0x15e60dc88ac8953 0x27fc16a89a70556)) (q (w 0x144c230881908a2 0x1d4448c85e30af7 0xc942f280a506ee 0x164e00684a90666) (w 0x1d1436480a506e5 0x25aa1b9c73d0e9a 0xb6c54b426184c2 0x9841b945a18f42)))))))) (q (q (q (q (q (q (q (w 0x1d342a285e51472 0xb345c042618e7a 0x100c1b9c79b0f3e 0x245416686388807) (w 0xbdc20187a30f8a 0x25ec2a682608807 0x1cf43a68a07090e 0x168420180a50bc6)) (q (w 0x178c39e874d06f2 0x12a42c9857b014a 0xcb41998335066e 0x1822130c00d064a) (w 0xcd616d83151666 0x1c540d5818d0e61 0x20ec25f872d0516 0x19fc4028827066a))) (q (q (w 0x1eec40685db0cc2 0x165c2f1872f0f22 0x18141bf857504b2 0x1b2448c8973107e) (w 0x5640a986a3123e 0x24043a587570ea2 0x17f4184849306ee 0x6362f281cb014a)) (q (w 0xcde3ec83170ec1 0x2032254c6690fb1 0xbf439384a906f2 0x224c3dd83371076) (w 0xec43d543378f22 0x153450a8487033a 0x15d41b987a10f6a 0x20fc30283791472)))) (q (q (q (w 0x1a8c48f89310e9a 0x72c2f1873b0e7a 0x130c05283370bca 0xc5c3d687a710f6) (w 0x1eaa1b9c18d0f36 0x29419b83730a4e 0x9840c6887b0986 0xdd42fa4373801a)) (q (w 0xbf43938a071472 0x1e9c3d683730f46 0x63419b85e50ece 0x130c052800d04c2) (w 0x364474437390f6 0x3662f187450d92 0xdd616d87df0d5d 0x16840ce83b10d5d))) (q (q (w 0xdc50a848706ea 0x72c16d83bf0a9a 0x20fc4b989310d46 0x1cf43a68a3906f2) (w 0x1cec48f86050aea 0x130c0c683370bc6 0x67605285e510f6 0xdd612c899506f1)) (q (w 0xdd21bcc2db077d 0x146c1bc4375860e 0x130c0c68337033a 0x636052837510f6) (w 0x1cfa0cec2db0c71 0x3662f285e301b2 0x34130818d06e5 0x320c6c78b001b))))) (q (q (q (q (w 0x19a006c18d08ca 0x342df418d84ca 0xdfc11486fe801b 0x29443d84c308a2) (w 0x247c30287450d92 0x1bea130c5e50e76 0x2d345998295015e 0x1f6a19bc80f05b6)) (q (w 0x3419c43738a5a 0xde60ac8386801b 0x97c254c52903b1 0x12fe00e80210ede) (w 0x21322bdc5c70879 0xc6c4eb423b8476 0x16860be8a7e8b27 0x240a186c3090619))) (q (q (w 0xc5401945bf8632 0x3a616780e88067 0x26322f0c2cf1715 0x173c24e46098c3e) (w 0x189e16a89f0893b 0x2df2315c005168d 0xc64346462d8a22 0x22e57f808a8cd3)) (q (w 0x2c52340c3191681 0xcec328468d80d6 0x1abe16787788ca3 0x2e2152c5d90549) (w 0xaf427f40b98a22 0x2ee00f80ba89ff 0x183a288c40711bd 0x16f4217460f860e)))) (q (q (q (w 0x16f62ee862c885f 0x194200ec01d0d19 0x1534592462d8bb2 0x2e612a80b88ca3) (w 0x183a27fc5dd09fd 0x10b4217460f8492 0xdfc03a8134885f 0x153c4f041358702)) (q (w 0x68452c454f876a 0x1a3648f86a30aea 0xa2c2f880a90e59 0x26c42e2829c8153) (w 0x1c564ba86ff8262 0x1fba393c5910019 0x15e64d782ab0af2 0x232a397c0af0795))) (q (q (w 0x2d54413475996aa 0x1eea3b0c86f1196 0x1d823b3c7270b9a 0x17342ec85d50bfa) (w 0xd2393c7670e4e 0x175446187fb08be 0x164400685cd11ae 0x2c3201ac7270582)) (q (w 0x2e0c02f86ed0196 0x21bc01a8375101a 0x6a43ec82c10bfa 0x173439385b911ae) (w 0x2ca201ac591001a 0xdfc360874d0ff6 0xd441d832d05fa 0x235c393825f0582)))))) (q (q (q (q (q (w 0xd62c8800d0b9a 0x6e4065cad30115 0xda437641a9859a 0x6e416689bb0352) (w 0x21bc46580350fee 0x17342ea85fd06de 0x17644138591001a 0xd62c8800d0b9a)) (q (w 0x26fa0d4c2cd15f1 0xc54206445f859a 0x14da3b3c80d0e4f 0x1eec19282cf135e) (w 0x256a3bcc333104e 0x1f6450f8377094a 0xb3c49d80b30056 0x1eec3bc85370bca))) (q (q (w 0x1e3427b88048f1b 0x230a3c6c8d70f76 0xedc25647ad942e 0x2ee327842d0176) (w 0xede4cd86a90e65 0x1a6c354c7ad1105 0x2ce433080bb076e 0x181c57989870aee)) (q (w 0x247c36486ef0c0a 0x1d2c3ab87510d46 0x124c1bb815302b2 0xd4052830915ba) (w 0x179444988690f22 0x1eb633187d8876f 0x1ece3dd88cb076e 0x2ac21e80170235)))) (q (q (q (w 0x1cc41478a0301f6 0xf64299841f085a 0x1be433587230856 0x8a4329805b0c9e) (w 0x1bbc3028607130e 0x1d4448f86c90ce2 0x54c0ac874b0eae 0xc2456e849306ee)) (q (w 0x21ec26180a5006a 0x13dc3d680fb8bca 0x21a43c887bb0f66 0x2f208dc2e11126) (w 0xa3c2bb86610176 0x1ccc3028af31676 0x226436486ef1336 0x1d5c3a886a3123e))) (q (q (w 0xddc0a981590e96 0x2941848add0926 0x18c15740bb8bca 0x19a437642af84a2) (w 0xabc299c80d00be 0x2ec3ec80b302ea 0x21a43c8887b014a 0x209c08d892b1126)) (q (w 0x18c46142af8f76 0x2cc0ba853304a2 0xb6c15780fb0fb2 0x1de4170811b1256) (w 0x1e443dd887b014a 0x1e34413889310d2 0x18b435183a88237 0xabe14581a31336))))) (q (q (q (q (w 0xabc3fb86a90d59 0x130c0528779076e 0x224c3c887bb10f6 0x20ec17e878d104e) (w 0x89c3d443a98236 0x1cb44bb8605130e 0x1a8c358891f0d92 0x54c0ac874b0eae)) (q (w 0x29401a8add06ee 0xede17e828b0bca 0x27b42a5813d0d7d 0x1244279853385fa) (w 0x29401a82b10bee 0xbf42f288690986 0x1e4444983b70fb2 0x293a279c87b0f76))) (q (q (w 0x1d2c4ba86c10d62 0x2a4c12b8249170e 0x230c2ac806315de 0xedc27987f70d5a) (w 0x130c05287790752 0x224c3c887bb10f6 0x1e34413828b0bca 0x95e08d883b05fa)) (q (w 0x57205dc0bb076d 0x4f432c86bf0eba 0x230c0778acd05ce 0x14cc4068321024a) (w 0x5d42fb84830922 0x1f6415782b10166 0xbf412b892b0176 0x179408d883b0516)))) (q (q (q (w 0x21ec26180a50ef2 0x21a43c887bb006a 0x2ee3c688271126 0x10ac08dc6830e49) (w 0x181411885350152 0x1ac448f872d12ee 0x235a054c28b0d46 0xec444140bb8176)) (q (w 0x17643b087ba827b 0x2ee2fe80bb0baa 0x56401d415d93fe 0x9445a48b6503b6) (w 0x1d1433786c9032e 0x24c428c84e516d2 0x1da12bcab90e7a 0x2ae439e874d06ee))) (q (q (w 0xe92157c5cd014a 0x73427e845108c2 0x157c206832506fe 0x1acc3238257169a) (w 0x1e5444b88c51676 0x17bc2f283a7107a 0x17142e085f10bda 0x1c4428c8035055e)) (q (w 0x1b2439e89310e76 0x17340528ab90e8a 0xc5418b8b5c839b 0x8c01084fc84af) (w 0xc5c12b87da8043 0x8c192840c8047 0x130c272802103ea 0x14640e584f710f6))))))) (q (q (q (q (q (q (w 0x1cec48f89730e22 0x8e2e680a51572 0x7d418b83251689 0x130c01187890fa6) (w 0x7340e584f710f6 0x2ae439d891f12e6 0x1ffa011c5cd014a 0x1f1442582578c72)) (q (w 0x840fa832d107a 0x247c4b9871109ca 0xcb40fa42af8e76 0xabc3c488370563) (w 0x21ec26189730046 0x2ae439d891f0a32 0x8e0e685cd014a 0x17943ed86631079))) (q (q (w 0x8e0e680230be2 0x1f3a0e6c30900ed 0x15ac29687c7095a 0x1734272824f0042) (w 0x15dc03483bf094a 0xd6c302860700ce 0x2bfc5a2832506b2 0xbdc27b85cd060e)) (q (w 0x8617b837315e6 0xbf418382570f89 0x1c440e5802106e6 0x1cf40e682f70e9a) (w 0x29455c873b123e 0xdca010c5cd0a32 0xbdc0e680210bca 0x118435c40218046)))) (q (q (q (w 0x21e435787e88047 0x1efa0e6c45108c2 0x93e17081430a5a 0x2ec0ae80210399) (w 0xcb417e81f48043 0x178c291887c839b 0xddc3a884611232 0x95e2f285cd014a)) (q (w 0x1af2157c6311011 0x2cc05787c112c6 0x1f0418a829486e7 0x178c39e874d15de) (w 0x2cf42e680a50a46 0x1cf43a68aef06e6 0x173405285230bc6 0x1cf43a68aef055e))) (q (q (w 0x173405285230bc6 0x29742f142af84ae 0xabc33187d286e7 0x1dcc15842af84ae) (w 0x247c4b989150ffe 0x7343e242b18e76 0x1cec48f89730ed6 0x2bbc15886390bca)) (q (w 0x148c2f1873d0e9a 0xdca0e6c5e50b9a 0x20dc19682fd03ea 0xabc0e6888f0f12) (w 0x179443d84c3014a 0x7362e689ff04ae 0x2cc12bc93b10f1 0x7360e680768563))))) (q (q (q (q (w 0x291c1d6844b0da5 0x7e419286050ad2 0x247c43f8257015e 0xddc3a5845108c2) (w 0x21fa0fcc5e50b9a 0x1184158425788c2 0xda2158c7d108a2 0x1efc35e81b90196)) (q (w 0x22a065c0b3015e 0x93c0dc81e9007a 0xdbc2fe80cb15fe 0x50c19682608117) (w 0x1cec48f89730ede 0x50e17b85e50b9a 0xda448980c10759 0xac414a81430352))) (q (q (w 0x17f406585cd014a 0xfd433640cb86de 0x2ee05d88a48287 0x266a0f4c25100c5) (w 0x2982127c4e50b96 0xdce18c8a1b15ce 0x19c01e89e501d5 0xd6c1ac828111fe)) (q (w 0x9741bc43a585aa 0xe9e02f80b084bb 0x10021d4c559139d 0x2a6a1dbc4250ac6) (w 0x13ac27c43bf8aae 0x115c45844018a5e 0x2ec23188a488af 0x113c45240bb9106)))) (q (q (q (w 0x115c44144919162 0xfd423889da88af 0x1f02238c97b140e 0x1992256c317062a) (w 0x179433244eb8e9a 0x13e60d886ec89e7 0x226c27ec45510ed 0x1fb440e89a70a67)) (q (w 0x173416180270f5e 0x9e05d8333064a 0x178c1678adb0e79 0x2ec2e6850d0042) (w 0x152e16789ae8a6b 0x17942ac852111d1 0x229c2b5c8770abf 0x152c41a45cb8b9a))) (q (q (w 0xabc2bc45d58f46 0x2ec3d888b3059e 0x1ef42af87aa855f 0xabc2ea45798b9a) (w 0x1fe2157c32d064a 0xaba2eac8cd08be 0xc9429a854b08a2 0x157c41445358176)) (q (w 0x172c2bc85351032 0x14d619980bb0b9a 0xb3c2a58021055d 0x2ec228832502ba) (w 0x20cc3938802855f 0xcb419282af0f5e 0x2b645b545358a6a 0x118440e455f8f86)))))) (q (q (q (q (q (w 0xccc05d85351032 0x7342ea4535804e 0x229c41482cf0042 0xccc19280bb0f7a) (w 0xdcc1d583b68af3 0xdce3d1879f0f36 0x840e6818f0fc5 0x17340068373059e)) (q (w 0xdce19683250176 0x200c3e682cf0af9 0x100c1b987af1066 0xc1c17b832d064a) (w 0x1ff21b9c5790612 0xdcc3d08b670abe 0x14d42bc83070612 0x118444f43738666))) (q (q (w 0x2ec1b983ab90fa 0x236c22f88a086e7 0x840e643b78a1a 0x1eba0e6c0bb059e) (w 0x22c12b440382ba 0x14d658f80ba8117 0x63a04ac2af0129 0x1cf43a68a0705ee)) (q (w 0x173416783b70bc6 0x120c01380bb064a 0x227c201887b06e6 0x20741968833114e) (w 0x982013c333012a 0x117a04ac0bb0b9a 0x1e5c3fc88cd074a 0xb3c0e6802103f2)))) (q (q (q (w 0x63e05d85cd001a 0x6a41b480c10df5 0x840fc88cd0ff2 0x17f41b782cf039a) (w 0x21f20c7c18f0176 0x63c43d41f988c2 0x22c05d418f82ba 0x2ec2e6800d059e)) (q (w 0x5741678021039a 0x1a7c0b1400d831e 0xb3c158408b84c6 0x2ec0658256855f) (w 0xf2457640cb859e 0x17c435781b90c0a 0x32c41e87f9119a 0x247c16781cd0042))) (q (q (w 0x173405182af0e76 0x8a409a40218176 0x9c00680208197 0x2d92006c18f02ba) (w 0x2ea010c50f0416 0x2a407d418f88c2 0x9843a585e30a1a 0xd42e6830906ee)) (q (w 0xdda07dc5e50176 0x63c44241cd8bca 0x1cf43a681cd0417 0x173405185230bc6) (w 0x19a437042618176 0xbf440880b300be 0x7a404a81750ffa 0x101c3ba88290f86))))) (q (q (q (q (w 0x148c2f1873b123e 0x98405d85cd0146 0xe0437f8b42812b 0x2ec20385cd049a) (w 0x19a41e542af803e 0x20040ba80b300be 0x63c158c7cb1062 0xabc0f482fd031f)) (q (w 0x1a8c26187450d92 0x148c2f1873b123e 0x82c05d85cd0146 0x21ec0ae8261012a) (w 0x82e0068534812b 0x241a010c0211109 0x107c1dd842d1406 0x10ac1ec84e70c16))) (q (q (w 0x130c2e686070042 0x13ba010c86d123e 0x170454583b50ab6 0x984010860484c3) (w 0x16c32786f90e46 0xe0412481530ca6 0xd4182838306fe 0x7c49887450d92)) (q (w 0x1cec48f84070d46 0x1cf43a681cd10da 0x8605d85cd0bc6 0x5640a98b790d35) (w 0x7c2e6837f0702 0x1bea02dc0bb080e 0xb6c14a80af113a 0x16c17b82fb107a)))) (q (w 0x7343fc8021101e 0x1a8c48f86c90e9a 0x178c39d87450e7a 0xd42e685fd06de) (w 0x218176 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,163421384845592134983488684036),(4,128657491853459),(5,128657491853475),(6,824228556501950488),(8,89464347826477860678582277),(13,129659803073003585993244677),(14,23576857594766550171230217),(15,1396149973103861767),(16,20554396351052800733613311249284542350595566403613),(17,14362288213),(18,6789158511833712345232),(19,69823350956056),(20,77380661164111953577566342),(21,1884359),(22,12645524643845),(23,97019691495217125602263052),(24,6936818033366131671174),(25,1062952328209211555),(26,69826572361793),(27,1603340847951945795),(28,10847144907794861588519),(29,9740205143287027277828),(31,10201727113),(32,77380661380299579030896774),(45,34896920132478310820003227884749994449845918957597),(47,102815948365981),(48,103366643687583),(49,314474552636884617939814580269),(50,696345),(51,95668115996806),(55,237708063293524588113074257929),(56,13577312604388730216457),(59,8322490453),(60,129660245848911147956273160),(65,828762947018997908),(69,152462452110481824984272679494961498095632),(70,62870636635070971071570060),(74,450648561421276329135523045400),(75,15237393441090730926099),(81,4686004466211862552600),(82,572022029566877753),(84,4605276767212090052849161872487413612500410408),(88,89070979162196),(92,4685981958111746170921),(93,8523808833),(94,10256777031044749778962),(99,999917328065093785),(101,29231270568660791875937267763117832387560942534662),(102,64986884076261718455615622),(103,529893954117221069737363128465),(105,77378373740823015798841478),(108,21104030033903152929324159332497457208),(111,8523251546599267180693),(112,55617081717386495095152791),(113,55616823408919120069165201),(116,100615582802056),(122,65977744924713),(125,11602063180377150942893825129778661842417669611526),(131,986391133604241542),(132,402938189067800919618494819228475361198084),(141,3006759),(143,121506639339669),(154,3568249915979961981861591351663746570399186950),(157,102262702252090),(158,65977476358213),(161,234973840395916461804332000561300021585519225017171986),(168,703177749821822150881258446868),(170,96717644530288698296041503),(174,684616968053465112),(176,96717644530287598515855377),(179,783714856385847430),(195,314474553079777614144152731689),(198,6530926617748053295238),(199,557119263776877219699111591964),(201,13134568226422339739683),(206,95119098486937),(210,13134626775416653520932),(212,127005875314838),(213,10847144907794660253730),(214,10847144912193109418018),(225,819750800968704162),(226,126455314186407),(227,1035927981531660455),(228,126456052408487),(230,14020097521897116803101),(239,6235751686022798426260),(243,71031402511887018530930834),(244,314474552636884617939814555689),(250,282116494073912605265134135806042002832521152805666822),(252,8120991829),(261,572003886282752024),(262,38388006967746293205008432),(271,309521886523441826141288497193),(283,1400686012485402680),(284,12396716473473078755400),(285,100067035119783),(293,111225344864159682825412653),(294,96718751334932021089001513),(295,20273120515099374454171971516088336425),(297,742796666782169733297973993489),(299,126451958202453),(302,96716463916146682937712657),(308,1085464828586475654),(318,77378373745326615426236561),(320,1085464828318040198),(323,72542633555360055442088102),(332,11437260579666835849238),(336,107599010140682712871411717),(338,38387859353237114606510118),(344,8301723923498597187612),(356,309521886228262385869476298788),(390,14020088511400132485149),(404,96716463916148333211934761),(410,8523238030303229583480),(411,8523238028103132348460),(412,1015893),(417,118479416146543790589607942),(418,2555776747748960717202868393869318),(440,10201243672),(442,38388006967725399866802221),(444,96716463916146683407474705),(445,92367097602088),(449,11806208975237772714001),(465,828748653367623724),(467,842268248611397716),(468,314474552747727231760134938660),(469,991332),(470,13355991186),(473,2150185509078721673959301611405318),(478,11953868503918762827780),(479,1416267479403036666797807287573689943197876230),(480,1144037465621479582),(483,128657491853432),(484,1753287),(485,10872832072),(493,14942340130748496445506),(496,8486502173639252295752),(497,129203489095814),(499,92369849565224),(504,13134550210374026240036),(511,6936768500368374202512),(512,108203214778061896826019910),(513,83571407069208),(514,131949516423253),(515,210015244378174),(516,103365435695257),(517,131955422757008),(518,855787295844262041),(519,1080995317913796782),(520,12396644407632368042000),(527,12913153249393756520478),(528,13503584176538450182190),(529,2271892346101135253292025345753104),(531,9445818464105129156753),(533,13503521126143666995246),(535,267897727131297793740453417331652345778334388377927684),(536,128657491853384),(537,1825629815405912092242252031639556),(540,8053776469),(544,1835104),(549,118210789040281),(550,794711),(555,14362279961),(559,127006345191593),(568,63140905975322031565005558762646765617),(571,117655797932105),(572,124826092304153396034289690),(578,1711436584387829820),(582,14020088501504527933500),(584,14362280009),(590,4464598511229094789156),(591,15034196124),(592,121510666272797),(593,140203907670182),(595,65139919988403118505392991128179048454),(596,732897077432204853901338656776),(598,103916398542876),(599,869295345141883032),(607,89466709302489007018934279),(608,1144036915530088606),(611,943348697831747054072993980513),(629,15385147574504980783164),(632,107598567396306946577735716),(633,14020097521898996146236),(636,824251651749724280),(638,8120885332),(639,7261870228034970581103202684821545),(644,1148550411634393254),(647,13134568225872584286281),(648,4259615215970149929737662445656066197924478982),(650,11274985512),(662,103366442328217),(665,14362288212),(667,14362280021),(671,1085496718316232877),(673,65305546110558776927524043133746167844),(674,1711436585461702716),(676,13134563722822712401961),(677,118210252169369),(679,7221379652282700511306904238661652),(686,2271899778577775274351287710793772),(693,2576175541247943418763699563200557),(694,2576145827663652890332513010057222),(695,153826074712310752356334116195437035700228),(697,108203030288100962167349295),(701,12544231877068844466196),(703,11437427216151650689062),(704,1153061708514549982),(709,140203236122793),(710,25942680003081725013854013281011702741382419578886),(711,1144046262788374702),(713,106114483298452),(720,7121204404911619604625),(734,13208364209366676987945),(735,8043699253277296402579),(737,14020088505352483135548),(741,38387859339740059888189485),(747,139652338999380),(749,14610172612439680614406),(752,104465886814355),(767,8043627195683057139858),(772,77077913200374232416256134),(775,517249968732870609721648218416342255255558),(787,1148518521636069520),(789,55616971036922052972101768),(791,14499438098204019703812),(793,106179065807071620372715647736749119029252),(794,2150173130585465956269840052797468),(795,1582216129874555527191914881269764),(796,101166680875161),(797,15089787958356128956422),(798,3481897),(799,15385134061506068627506),(800,3514709),(801,118209782161471),(803,3252489),(804,633883637574137179581516587142),(805,3350797),(806,15532708014095745040434),(807,14462598659850004201478),(808,1042383296474774176751472156708),(809,14794640053176776130566),(810,3481969),(811,72846488337257945927753862),(812,3416379),(813,3547437),(814,3186967),(815,96718677547956825762406441),(816,3252503),(818,14020088513050473963580),(819,3186971),(820,68008977214817165452148883),(822,234973840395912376422046390803157348393671558875545618),(823,3547433),(824,3547421),(828,3318049),(829,96718529974003136775774256),(831,3252519),(832,463042169349179571497212215443),(835,3449129),(836,97020097332607142351749161),(837,3219781),(838,8376949638745599293726225085095977),(840,3350827),(841,3416365),(842,2535558722512516134796365530431500),(843,3481901),(844,14499618272979467206722),(845,2271823009066154195719340926566406),(849,3383607),(851,3449143),(853,3547447),(855,118209782292633),(856,3383611),(859,3547451),(861,9445602264932320223377),(868,3547457),(869,3318111),(870,1711436583984922653),(871,3318085),(872,3252549),(873,117658617004118),(874,10872832084),(875,140203907358895),(876,1693423287000694840),(877,105563989098560),(878,11437553315291882373142),(879,96716463925155532466659369),(881,15053020595190753755202),(882,140754602672239),(886,10872832120),(887,3449173),(888,6789194545579406074001),(889,89070643593240),(891,855785096552456355),(894,77077913200373681049804934),(895,7748648029807043521338126113185823),(896,3514721),(897,1053962173263904832),(899,3088741),(900,3449189),(901,3121509),(904,3383655),(906,2341885167584940457444876894596754363001354928427498602502),(907,128657491853396),(908,58337570662409229239976070),(909,402938189067800922036604726386664038072329),(912,57733144704640156836257932),(919,89070710726728),(921,93695551328666912121233430),(922,1148520721598988442),(923,10201538657),(924,14362542201),(927,13909417055807807012926),(928,65893984296366659362726035),(931,58337681405925716353351833),(932,58337570702943275355152518),(934,3416445),(935,4237311747681449916591401668566320081977720838),(940,968374535467237478),(941,6899875012220955107473),(947,7010605021755530477612),(948,117659959255191),(950,85838345315541998721253396),(952,140203505017030),(955,96717644530287048760156189),(957,828762947891437715),(961,111225344855152482161369129),(962,1148519072331473055),(963,1966192),(965,8053760025),(967,10201530453),(972,15237582629114894729278),(996,107598567364772951415431204),(1006,130857387352233),(1008,100066832949305),(1011,89070442053660),(1013,1053962173263708200),(1021,16107110509),(1035,13208332683067693391913),(1037,1053962173263822902),(1045,1693419987324641335),(1047,13872496543863264829496),(1055,14093884496544566927422),(1061,309521885896220999688992956457),(1065,14020088513050473627693),(1069,14093884491596093177915),(1070,12953297049),(1071,115457101795695841518247991),(1073,107598382910851810972770345),(1075,96718751334931471333040153),(1080,983065),(1082,14020088508100255383581),(1085,224),(1093,96718234826099057001693225),(1094,1153061708313116735),(1098,13134617770966043172905),(1115,12953526393),(1116,309521886523441826693594447928),(1117,92919269892157),(1118,6789194545579406065808),(1124,13872496541113680142391),(1127,21746436922996336034027249137290350735410839105830759260635142),(1130,96718530190178667668627501),(1133,11275149396),(1136,8523224525002375504008),(1137,309521886043610277204814233612),(1138,3121529),(1139,1715937986401337400),(1140,309521886523486864888958517304),(1141,1711436585125773371),(1142,2150158270771006118228631549427716),(1143,3481957),(1144,8707786544080424902801),(1145,13909137799641668452400),(1146,13909137799641668452384),(1147,828759099802067089),(1148,9445602264933595480233),(1149,869299743993495686),(1150,3121473),(1154,111225861386506195044180016),(1155,15237560108916392214578),(1156,1085473624947933318),(1157,111225344864159682825560109),(1158,3121467),(1160,886400735498763035597200613417),(1163,96718234826097956214775833),(1164,3449209),(1165,108203214782563847118823462),(1166,96717644530288697490612249),(1167,3383679),(1168,309521886228302930912586727472),(1169,309517654212968340239942025248),(1170,2150158270771006118235229424582662),(1171,115457101795695840444506167),(1172,1004422574141300882),(1173,101715094208552),(1174,101715093749800),(1175,1148524020469555354),(1176,3416421),(1178,869292046204256390),(1179,77380144655277889642823814),(1180,869295345141883030),(1181,968375087236587668),(1182,6789226060330094608456),(1183,1148524020670529670),(1184,1153061708312879287),(1185,842268248611373140),(1186,55617339899737136092201032),(1187,869292046472691846),(1188,1148522920890466438),(1189,1711436584052031547),(1190,6789163015433339699345),(1191,14020097521898190503981),(1192,1148519072331456665),(1193,1085468676877262984),(1194,869297544769233046),(1195,1148522920622030982),(1196,14056991010046750736446),(1198,1148520721666203798),(1199,869299743725060230),(1200,8523265057397478129798),(1202,77380661164109753815924870),(1203,14093884491596093202491),(1204,104466155413658),(1206,37782732306603249683062825),(1207,1711436584052031539),(1208,14093884494345543311407),(1210,1947304454500553425822304321011718),(1211,94905362591999278646181930),(1212,11806208975238510813193),(1213,1711437685778645052),(1214,869290396399935622),(1215,128654404575399),(1216,85770027835420),(1217,122060220588185),(1218,3121463),(1220,77378373745326065670398086),(1221,122060220391577),(1223,131403183644834),(1224,732891636823294734149783724068),(1225,940942028867007175288410308644),(1227,37782916652443498103365680),(1228,38388006945223344514359351),(1229,93695551328666912121307177),(1230,968375087236694169),(1231,7708197100478522779962659396091940),(1232,128655344099495),(1233,8707786544080223445041),(1234,864791195288535097),(1236,140754602934335),(1237,66498041368780108373065868),(1238,101167351193639),(1240,14093884496544901898271),(1242,267426182051991750787713015844),(1243,96716463925156082222342169),(1244,96716463925155532466528281),(1246,101167351906367),(1247,1040435979876753577),(1249,13208440776058035019846),(1250,1711436584387567645),(1251,819738699427684376),(1252,309519165960714326864380264496),(1253,309521886228293921512698118192),(1256,309517654655852345188011106340),(1258,1711436585125814331),(1259,106115489931412),(1260,16107118697),(1262,140203907670214),(1263,9408879910273145839760),(1265,14093884498194169839678),(1267,66497856896837421186056339),(1268,102815948390563),(1269,828762948092846216),(1270,96718751334931471333171241),(1271,13872496543863264444457),(1273,127006882062499),(1274,855785096552505513),(1275,55617339931263982684496008),(1276,122060220342419),(1277,77378373745322217379725465),(1278,77380661380310575825158317),(1279,83571004579864),(1280,77380661164111403284799648),(1281,14499438109751106387972),(1282,56825896815999337094086801),(1283,1711437685778513980),(1284,1153061708111863998),(1285,1144019321196298385),(1286,7748514366741540504336158621089854),(1287,869299193969320086),(1288,756671264898981928),(1289,9408924974859943420080),(1290,38388007003777839204630584),(1292,1058450378654703789),(1294,13872523567110296109097),(1295,999917328065290393),(1296,117657945710677),(1297,3137913),(1298,855787295844180131),(1299,729669461565677688),(1302,77077913200372033326022816),(1303,3568249913155088812065552803782055307384127494),(1304,991257),(1305,66527500599337),(1306,10201538644),(1307,500914421643819637894367853433639535886352),(1308,14020088513050473832525),(1309,106115556016156),(1310,1148524020201087126),(1311,115457101795695841719967806),(1313,93695551328668561455898665),(1314,1245305),(1315,130857387352227),(1318,96718234826097957221621807),(1319,6491148536387841599699946125541407),(1320,1711436583582261277),(1321,89464606297072073175277604),(1322,532369833900643925107808567430),(1323,66497856833787026402869393),(1325,83571004579912),(1327,8121032745),(1328,1053962173263577112),(1329,309521886228275893918706802729),(1330,107599010100150317097525289),(1331,9445818439364708245664),(1334,309521885896220999688657412137),(1335,314474553079809162984064254000),(1336,34155954888286810734436393),(1338,2941239),(1340,309519166034501308108228821040),(1341,855787295844049043),(1342,633902376219525147458331271326),(1344,102266796204086),(1346,11806776430441095692320),(1347,111225344864159682825420845),(1348,96718677692073663508447261),(1351,96718677547956825762431021),(1352,63144617656276779036442570165806620713),(1356,309521886228262383120697229360),(1358,1711436585126092892),(1359,864774699459715136),(1360,855785096552390815),(1361,2271904730338006225374926619557934),(1363,101166882299943),(1364,1153061708313092311),(1365,2576168112698947103756895929098262),(1367,837764097080401978),(1369,9445818464107209531561),(1371,9445881516151260184751),(1372,1693419987257458729),(1373,1153061708514517151),(1374,77378373745322217379700889),(1375,1085497816954896428),(1376,124826092412243085223149587),(1377,132504104542374),(1378,596743925312056704696082251916),(1379,10883930309550351187974),(1380,13909399033711776538660),(1381,38388007003777839204368440),(1382,1711436585059000380),(1383,777463219196379063835288641562),(1384,12819226787),(1385,101166412513425),(1386,1040432681274597526),(1387,108203214796077944535818278),(1391,13208440776058035019814),(1392,13134590746619634556964),(1393,13134644792563942072356),(1394,1153061708514181295),(1395,986392784616775837),(1396,77378373745328265700499632),(1397,864785694039113777),(1399,14020097521898190544941),(1405,37783433377474536360345636),(1406,1148519072331587753),(1408,1153061708312830135),(1409,101167352037535),(1410,66497819940297229112336524),(1411,108203214751036998446268454),(1412,130857387237539),(1413,869290396399902854),(1416,869297544769233062),(1417,13171538285659498971196),(1419,855787295844196525),(1420,309521885785355860172880551948),(1421,1153054011731583152),(1422,1148524020469555370),(1423,100063678996534),(1425,1490998),(1427,1157494381520748640),(1428,1711436585864364092),(1429,107599010140684363212816420),(1430,12349243453),(1433,1040434329870999715),(1434,314474553374970576763074871352),(1435,89070710726776),(1439,96718529974003135836135456),(1444,96718529973994889230417949),(1445,13134644787066249257001),(1447,8120967252),(1448,97),(1449,6789226061979496415318),(1453,62128917217361),(1455,14094316880042885333110),(1456,100616925061273),(1457,100059920670761),(1460,107598235323386772274356229),(1462,105565330546729),(1463,96716463925153882192453649),(1464,8053858389),(1465,983137),(1466,14362091604),(1469,93696436957031684236566569),(1471,109413689270439),(1474,83567246254121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2273351,get4 s2273351 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2273351 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ec37c83d7083d 0x7c20389e30ca6 0x11443a586a3123e 0x3ee05d85cd039a) (w 0xe041248153110a 0xc14261838306fe 0x1d340e6888484c3 0x98613082af8d82)) (q (w 0x3ec3a582290f31 0x2ec2e685e5039a 0xe040ac8153110a 0x3ee15784c306fe) (w 0x20f43fc83371199 0x98407d82fb0612 0x2ec010850d0a42 0x1814065837e8043))) (q (q (w 0x1b2400f840713c6 0x1cec3a286a3123e 0x32e2f280bb0b9a 0x247c00f84070e29) (w 0x253c124874b0d46 0xdfc1c080750b9a 0x8a4045401f8176 0x22e03a86051362)) (q (w 0x6ac0b181310531 0x1a74350867f0cf2 0x19ca07dc07504c6 0x2aac0b180bd0cba) (w 0xa3414780fb00b2 0x25ec21a84ed0c7e 0x1d74355874d140e 0x1d400f808b0eca)))) (q (q (q (w 0x179401a837f0702 0x32c22885e30a1a 0x7e05d85cd0146 0x2a43a68aef0561) (w 0x148400f86bf0d82 0x179406585e30a1a 0x173405180350986 0x28bc1d1401f8176)) (q (w 0x1a8c48f86ff05b6 0x1f6c3ca88970e76 0x2ec2e680a30702 0x178c2908884806b) (w 0x1d1436480348117 0x130c00f87f90116 0x7e05d85cd0146 0x7c17e8307031d))) (q (q (w 0x1fe445d87da806b 0x21ec010801f006a 0x57405d85cd0146 0x82c013800d012a) (w 0x247c364805a801b 0x7e39d87450d46 0x3600681f90175 0x1b342ab81531249)) (q (w 0x23a45668381049a 0x1cf43a685e50612 0x178c3a286c916de 0x2ec16185cd0a46) (w 0x1e044448027114e 0x86006889f10b2 0x207401ac6af0a65 0x22e05d805b8572))))) (q (q (q (q (w 0x25644f80bb0b96 0x16e05d805b0fd9 0x2ec2e6851b01b1 0x226c27e80ba8147) (w 0x178c00f881d0d5e 0x2ec2e688770a42 0xc2402d80a30fda 0x227c4538309012a)) (q (w 0x30436a401f8fda 0x96447985e280b7 0x25605d85cd0a36 0x1ebc0138021003d) (w 0x19a436a401f801a 0xbf441980b300be 0x17940f481f51006 0x222401384c3114e))) (q (q (w 0x7c3e681750f02 0x148c2f1887b0f5e 0x3444f82c30b9a 0x16451740218176) (w 0x1b244f1808b026a 0x253c3a58757123e 0x21ec26180bb0b9a 0x1e0444487af004e)) (q (w 0x843f6801f113e 0x200a013c00d114e 0x1ebc0138059833a 0x843f6801f0f9a) (w 0xc1c02c4027801a 0x1f343d788a7004e 0x3401087ed003e 0x2c1402985be801b)))) (q (q (q (w 0x860d78190803f 0x9e14881f112ed 0x209a02cc2cd0529 0x25fa045c2c5056e) (w 0x192c37540a38a7a 0x36623f89288197 0x3ee28f819703a9 0x4d629e823f081d)) (q (w 0x3e20aec72b1215 0xd7415540f98526 0x266c53a8816831f 0x736241896e835f) (w 0x248a0c4c18905c9 0x171433241e98a9a 0x1b04351874d053a 0x252457241f58d7e))) (q (q (w 0x1f409241f980ce 0xfb431a41298252 0x9260dc85088417 0xc9c4e288fd1511) (w 0x2b4c0c681e2849b 0x9862a6889e831b 0x1442131ca3110e1 0xaaa146c4150836)) (q (w 0x5fc43d42918596 0x894104869a8533 0xb94527837f0413 0x1cec3a286b10d92) (w 0xabe2f585e311d2 0x293c1bf82090be9 0x1ac4364874d05ca 0x17ac39d87450e7a)))))) (q (q (q (q (q (w 0x1d14467873c8413 0xbf42f585e30e76 0xade38584f48563 0xcde16282c30f39) (w 0xcdc3f282c70f49 0x17ec2f58aae866f 0x2b2447443698bee 0xdde1908a5686e7)) (q (w 0x264a1c1c3271485 0xefc47443a38ab2 0x1794184825d0d9a 0x1cf43a687450d92) (w 0xe9629185cd0bc6 0xbba1dbc1b10c55 0x20fa10bc2f5042e 0x1c4448f8adf135a))) (q (q (w 0x3ee12a80fa877f 0xf5e1ee83e50acd 0x178a1eccb290bc5 0x147c3848919112a) (w 0xb94116860487db 0x146c2f1422d867a 0xe040a9874e867b 0x181a203c6cd06fe)) (q (w 0x4e619f82e70272 0x157219fc349162d 0x17d42fb83f50802 0x25ec2ca84708803) (w 0x1d344f1860506fe 0x1d1439e891f0d92 0x179405d85cd0e76 0x11c619682fd086b)))) (q (q (q (w 0x13b617681350c29 0x17ca284c6d10dd1 0x17ea29ac5e70a8e 0xbba2afc5550616) (w 0x25240fc8617028e 0xbbc10982f483f3 0xbd62f589068427 0x13d22bcc5f110bd)) (q (w 0xfce2ad821107e6 0x21d4492874f06f1 0x101a1bcc5450d9a 0x293443a83790662) (w 0x15f62ac8b128ab7 0x922cac3c5035d 0x3cc31945cb8292 0x17c4173897701e2))) (q (q (w 0xe640be88fa8bab 0x15f45a545e78742 0x17be1a9854a8afb 0x17ea305c2cf1275) (w 0x1d344cf462b91ca 0x1474277462d9262 0x1d341d146318a9a 0x65c5a486c11262)) (q (w 0xe8a319c3090a46 0x18fe3a68931032e 0x76c099822f00dd 0x19bc364837f03aa) (w 0x17a4265820a845f 0x151447485fb0b46 0x195439e874d0aaa 0x17d2105c5e30e86))))) (q (q (q (q (w 0x2282265c2e7121a 0x2b1c01c425784ae 0x293c113807503a2 0x19ec1c0829b05ca) (w 0x174c36486ab0d6e 0x1516193828b0572 0x1a6c4ba86cd0c1d 0x1d406a81310992)) (q (w 0xe04113859903a2 0x17d42fb83f50cf6 0xa6c14e85eb05fa 0xc9c14582b90ba6) (w 0x74411c807881ab 0xb40d589ef0a56 0x43c088867d0dce 0x23b434c8925049a))) (q (q (w 0x8ac0c585310cda 0xb9409b809108e6 0x1afc36386b105ce 0xa2c14e829b01aa) (w 0x17d42fb83f5064e 0x174c2f185450eae 0xb62f582fd0572 0x244239810f0285)) (q (w 0x293c1c088e90bee 0x15143a6829d05ce 0x1cf435186b10d92 0xae42e9873b0e8a) (w 0x17ac17e83270516 0x304071862680f3 0x1bc431340e385aa 0x27da088c2d50362)))) (q (q (q (w 0x15644744143815e 0xe6c1a889348317 0x217452241d18742 0x174c15f88e8844f) (w 0x14ae13783988473 0x2cd22ccc30b1595 0x1d2c4a745e98926 0xcec0c585230152)) (q (w 0x25a054c5d30bd6 0x10c107409781e6 0x183e1808852841f 0x19761ce8ab712f9) (w 0x1a32331c5f1124d 0x15543c143418682 0x1b24184855a8cd3 0x156e39e874d0e8a))) (q (q (w 0x197212bc2571195 0xc7e30f8279063e 0x23ea32ec2dd0bcd 0x19ae1cd83a10506) (w 0x5dc4be88fb0a55 0x23ea0bbc3130cd6 0x14ae1d0839b04ee 0x183a339c48b1295)) (q (w 0x364177460f8bd6 0x263c1764679800e 0x19e630a86170cf2 0x1d14364822f070d) (w 0x1534474467d8bc6 0x46e08d84208d07 0x22e2346c70b0cc9 0x11843bf469d8a26))))))) (q (q (q (q (q (q (w 0xe00280030daa 0x95a002c30f125d 0x13dc015469f91c2 0x160e2c182568057) (w 0x95a280c50104ad 0x141412b45038a06 0x103e27b840e8a0b 0x7220e3c4f7038d)) (q (w 0x6e412b41c989ee 0x16262c482568373 0x95a2c2c58504ad 0x6cc12b41bf837e) (w 0x6de0db82568367 0x95a0e0c1c104ad 0x277412b41bd837a 0x1aa63b882568d43))) (q (q (w 0x95a355ca4704ad 0x258412b46ad9426 0x1ace55d82568d5f 0x95a35ccb3304ad) (w 0x13dc0e2453f8a7e 0x37e06f8256838b 0x95a35ec9f304ad 0x277c12b46d19412)) (q (w 0x1b9e56a82568dc3 0x95a1f0c4f707c1 0x117c12b46fb937e 0x6a60d4825688bf) (w 0x95a37fc7dd04ad 0xcd412b47159612 0x9261248256866b 0x95a251c4a304ad)))) (q (q (q (w 0x13dc27645078a0e 0x95e2c5825689db 0x2ea09ac4f70269 0xc3c944f78b9a) (w 0x162e187883a8007 0x1c962c383550c31 0x1c9e376846d0795 0x1752396c2611145)) (q (w 0xc03345d585fe 0x1cc600188fa80cf 0x2422018c0030061 0xc134474f8006) (w 0x1bf600186fc84d3 0x25223b0c003127d 0xc4ab476b8006 0x1dc6001895e8edf))) (q (q (w 0x1c623a4c0030e91 0xc1f147198006 0x1dce001894687c7 0x24da083c003020d) (w 0xc14047798006 0x1abe00186ae8503 0x25f23bfc00312c9 0xc32447838006)) (q (w 0x1e2600189888c93 0x1822066c0030199 0xc49a46098006 0x34e00180d28f1b) (w 0xa2020c0030081 0xc52a40298006 0x1e560018b0a8f27 0x63232bc0030cad))))) (q (q (q (q (w 0xc2f3418d8006 0x59e00181668bcf 0x197218fc003063d 0xc0fc465d8006) (w 0x19ae001866a83f3 0x14aa0bbc00302ed 0xc0e8452b8006 0x7f402f85fe8007)) (q (w 0x80401041d1800e 0x179c0b587728043 0x21c03342018a56 0x4fe1cd8235027e) (w 0x20ba3cbc0c500cd 0x31415447999446 0xb741c8878d0f37 0xe8414187708723))) (q (q (w 0xe7a3cfc2d30736 0xf43b847a98ee2 0xd3c3ca46fb8df6 0xe023d6c79f0732) (w 0x17523d9c32b02a6 0x6e40f147b7804e 0x110e22180ea8f7f 0xb0c46a83ed0d85)) (q (w 0x1f0e2c186128f83 0x1eb40b5c16b0e9d 0x1f160cb87c88f5b 0x10f23e3c2b51115) (w 0x1c2432087510b86 0xec429284f50e1a 0x170e06280248a4b 0x1bf2320c5830c29)))) (q (q (q (w 0xf2412446fd8f06 0x16843b882ac8493 0xc3c2f345a1859e 0xe640be87608e1b) (w 0x5f44a646098c12 0xbd614582f48f93 0x1f2e00380b513ad 0xfb439e875107b1)) (q (w 0x146c2aa82c70c7e 0xef4284841087b3 0x6cc25143eb87d6 0x1f3e0d98ac28a13) (w 0x19e23e8c5e511d1 0x19e630f86d70dfa 0x63236bc1b91585 0x63616681b91606))) (q (q (w 0x189a06ac0d50bc5 0x3044ae46fd807a 0x13b61ae84ec8fa7 0x4a609480310249) (w 0xc6c3e58ad10f29 0x1f5e18d82228fab 0x1f6e138831b11f1 0x18c23eec07d1589)) (q (w 0x10f61d8843d0b8e 0x23da37dc6fb0d3d 0x24e23efc62704e6 0x3863ca81b501c2) (w 0x996139826500cd 0xb64304c61f0c11 0x2bc14a47e384f2 0x14640d182a48fe7)))))) (q (q (q (q (q (w 0x1dcc1a48398854b 0xc4429581690f06 0xd2617e867a82d3 0x61c05d84351439) (w 0x8020c3c2fd065a 0x2bac45142018622 0x5ee0bd84408f07 0x1102310c6210881)) (q (w 0x5e422046238c46 0x5d60ba844082f3 0x110230ec61d0881 0x1094220449b8936) (w 0x12d625a8440884b 0x1102259c4b30881 0x12dc22044b98972 0x133e2678440896f))) (q (q (w 0x1102268c4d10881 0x10a422044d389a6 0x135626a84408853 0x11020c0c1810881) (w 0x126422044d789ae 0x12c625884408933 0x11020b7c16f0881 0x60c220416d82da)) (q (w 0x5fe0bf84408307 0x1102271c4e30881 0x137422044d989b2 0x137e26f844089bb) (w 0x110226dc4db0881 0x130c24f444189c2 0xf0626183c0893f 0x1892270c4c30c51)))) (q (q (q (w 0x13dc05244c38986 0x189630f8724814b 0x198a001c2d10005 0x17642bc46298bb2) (w 0x198e16e87c88af3 0x1eca392c1411541 0xb4c3d642fb85f6 0x19e61a686788f5b)) (q (w 0x38237dc2dd0df5 0x17641a040e185ba 0x4e62f881388683 0x62a116c5f10459) (w 0x17ac265418b8bca 0x93e2ee824e8997 0x101a3d9c2ff0f6d 0xbf415744078612))) (q (q (w 0x1d3c2c285b4855f 0x12d450f47b780ce 0x21cc23088888f93 0xa616580288feb) (w 0x22626e808909b1 0x14123fec2cb1479 0x13623ffc5b503ba 0x1fd444944d9896a)) (q (w 0x201616185e28feb 0x88a222c4b50889 0xd443b9480784d2 0x1924404c39b0742) (w 0x1e7e3d6879e8c93 0x16323d6c1830ee1 0x1fd41a2458d8fea 0x176e3fa85da868b))))) (q (q (q (q (w 0x194a327c7f50c9d 0x1fd431d46538fea 0x1b8e3fa86e28c77 0xf6a34cc7f50d31) (w 0x1fd42a143db8fea 0x18d63fa86348a87 0x24922aec7f50ab9 0x1fd41a1480b8fea)) (q (w 0x19b63fa866c8687 0x129a31bc7f50c6d 0x1fd41d944a78fea 0x10be3fa842e8767) (w 0x72407c7f512e9 0x1fd434d401d8fea 0x1be3fa806e8d37 0xac240bc7f511d9))) (q (q (w 0x1fd41d242b18fea 0x101e3fa8406874b 0x8221bcc7f506f1 0x1fd415742098fea) (w 0x108e3fa8422855f 0x10022eac7f50ba9 0x1fd433e44018fea 0x82e3fa820a8cfb)) (q (w 0xb203cc7f500f1 0x1fd4117402d8fea 0x156e3fa855a845f 0x1eca2a2c7f50a89) (w 0x1fd406a47b38fea 0x17c2df86d481ab 0x1e44c2802c8feb 0x229440e896d0bee)))) (q (q (q (w 0x17ac42c8781059e 0x20cc14a882185fa 0x2cc24183210fea 0x1a437047f58f5e) (w 0xcac40e88a9101e 0xca41a489ed1572 0x1b2448c8a8f167e 0xb0c2fb87570ea2)) (q (w 0x17ac18382510f02 0x229c45287af1042 0xc5c29687ae901f 0x236c0cb867c8a5b) (w 0x94416181cb113e 0x200a33ec10b060e 0x174c33e87f58fea 0x126429682cf103a))) (q (q (w 0x14b645387af0936 0x120c085880f0fe9 0x19f6453849b0932 0x19f4419852d1149) (w 0x17c2df87268a5b 0x17443a185e28b7f 0x168c1f7801c8cfb 0x1a5c32a81db0422)) (q (w 0xdfc195867d0c7a 0x94417c82c30652 0x32c208401d8a52 0xfbc22a844d0096) (w 0x76c2d1806b001e 0x1a4c34386550422 0x7436086c30d8a 0x14a412882f90586)))))))) (q (q (q (q (q (q (q (w 0x82c1198378801f 0x1d3432a8b290b3a 0x4cc2aa873d0e86 0x223200ec307070e) (w 0x91c134837f0972 0xa0c1ce404b8c3a 0x236c36c406b8306 0x5bc3db40cb9152)) (q (w 0x22a2105c6230306 0x1742e1421188c2 0x126c24c85be8b87 0x4a608081288b7f) (w 0xb0c1848acd0749 0x57c2df812a874b 0x2b9c38b800d00a6 0x28643e6805f0162))) (q (q (w 0xe1417b8309029e 0x1d1440186c906fe 0xb0c12f89ef06ea 0x117a0afc0bb09ee) (w 0x179439d891f107e 0x149e29388768c7b 0x2ec27b863d0bc6 0x19f6162800c8c7b)) (q (w 0x2ec0af87ed0c7a 0x18f633e80ba82bf 0x19f62f28799107d 0x14f429c807b0439) (w 0x6e428181e50b1e 0xdd440182650cfa 0x2ec27b85fd0c7a 0x57c1ac835b00ce)))) (q (q (q (w 0x24742df407b9146 0x17c0588377001a 0xc241c287cd029e 0x1d1421a88030d92) (w 0x97c4f783750cfa 0x19c03d87ed0586 0x21640af835906b6 0x1ee45180bb09ee)) (q (w 0x4940afc0ff0da9 0x7c36a412580be 0x17c18c80b10252 0xe640c18730803f) (w 0x84a094c3110a56 0x9941b0861b028e 0x84e14085b483cb 0xd6616a86fd03d5))) (q (q (w 0x184a1adc4b50c2d 0x19a1bac61d0b4e 0xc6c3044377847a 0xae415f88450f5e) (w 0x14f647389c4886b 0x18743b0818314cd 0x163c18d83988b1f 0x163e30e884504f2)) (q (w 0xd241c08075055d 0x1e435186c91336 0x178c193873b0e8a 0x14ca157c28b0ba6) (w 0x10a42208349896a 0x16cc2b187168c7b 0x189425984d313fa 0x188c0b780670b0e))))) (q (q (q (q (w 0x158438b462584f2 0xc6c1ce467d8ac6 0x9e431187610c4a 0x1a4e31184408d0f) (w 0x10a42d946978306 0xc4c0bd839c8d8b 0x14f418f87cc8627 0x1e6623687ae863f)) (q (w 0x11123dbc4290881 0x1fd643b88a508ce 0xa3c4838093053d 0x22a42f285770766) (w 0x64c277846f1552 0x9e42d885410cfa 0x16f453285691006 0x1cf435187111262))) (q (q (w 0x14642e787810e76 0x229443b82bd0346 0x32a049c89f09ca 0x72c45380930fea) (w 0x24e452802b057a 0x228c13f88db0bc5 0xdcc415429f867a 0x12621b9c5d30572)) (q (w 0x1cdc0bc43b388d6 0x200c17b804f0246 0x27c36a4179860e 0x7ec0bc80670292) (w 0xc1c401805f05e6 0x57c17e883305ee 0xbf4401883300be 0x229a0bcc8a7060e)))) (q (q (q (w 0x203e419857785fa 0x1dac02781710245 0x5e4068800d1152 0x203c02f82f70162) (w 0x203e18388a682f3 0x200a410c1791006 0x3fc40788239286 0x15dc422480f9042)) (q (w 0xbdc029812b02e6 0x29ea029c8330166 0x5e617b80ff02f2 0x8a451985970d35) (w 0xdfc2f189b100ea 0x1b2448c86050702 0x1d2c3ab8751123e 0x17942e688450f02))) (q (q (w 0xb9409780f88aef 0x1bd4298866705d2 0x1adc26484970c6a 0x202a07cc3f50eca) (w 0x18144d8852f0452 0xe041bf807501f2 0x17942e6878110b2 0x131431a40f987ea)) (q (w 0x247c4f186050a5e 0x17dc1fa80f90d7e 0x211442c857712f6 0x1eba07cc5e50b9a) (w 0xb14097c7ed033a 0x28c400642298586 0x12c33e86c4892f 0x156c36488a31512)))))) (q (q (q (q (q (w 0x216418485e30e8a 0x22942e982b90f02 0x165e2908876898b 0x131644f88a5098a) (w 0xd34422815f0f9a 0xc5445381d1064a 0x1854580881d08fe 0x19c39b818282bf)) (q (w 0x2c7450081fb0f2a 0x199e45283150ee6 0x201a35bc55b1191 0x12d444d46c58cfa) (w 0x10343d7846b08b2 0x1f3415986b7103a 0x216404d80ff052a 0x199c422889f0f02))) (q (q (w 0x1b1445188a5114e 0x1c5c0fd806700a2 0x11fc0a382ed03fe 0x289436a831505de) (w 0x3fe306809b862a 0x170419e870709e1 0x19443a885f30b72 0x184407f440d8a9a)) (q (w 0x183618a8b1681ff 0x199e3b981830739 0xe943e685bf003d 0x1cf448f874d13c6) (w 0x236c16185e30e76 0x343c088590fda 0x16fe452889f0b9a 0x3437aca311149)))) (q (q (q (w 0x1d9642288a90e0f 0xc5430680670cce 0x18360a3847f0782 0x86c19e867d1145) (w 0x16fc3af82651232 0xc941758607058a 0x179405d84f7001a 0xc5445483c10c1a)) (q (w 0x229c44f8147094a 0x1dac04d433d88fe 0x229204dc0ff02be 0x16fe16c815f946a) (w 0xcf442287730252 0x11fc0a3809b0782 0x15342ab84228137 0x17cc29a84cd08d2))) (q (q (w 0x1d8c247874d0e02 0x278c3e6846f0eba 0x53c44f87af0782 0x14ac386812902d2) (w 0xc5442c85e50b7e 0x5343b98325094a 0x20742ec873100d2 0x26c00288a9068e)) (q (w 0x5bc0c180668253 0x229c09482ee82d3 0x32094c09b062a 0xcf645480bb08d6) (w 0xf0618a814d05dd 0x1b5219ec33d1089 0xc5423587af0fe6 0xc5417981fd114a))))) (q (q (q (q (w 0x2c450244238136 0x11fe13485b288d3 0x104c23f8b5b1145 0x1c042fd84cd0a82) (w 0x123c36086c70e9a 0x1f34544830902b6 0x1dac21182b308d2 0xbcc4b481fd064a)) (q (w 0x129418a833d01fe 0x26c09483c1108a 0x131425d8b748783 0x11ac3d781670f9a) (w 0x7ec192881d114a 0xbcc4b480311602 0xc5419e83c101fe 0x229c09488450136))) (q (q (w 0x22a42eb89e2867b 0xf0625284b30962 0x2072211c4f713c5 0x22a407f835d098a) (w 0x1afc48f83c10846 0x5fc3d782c50702 0x25a401888a5064a 0x53c04d84a5062a)) (q (w 0x134400f87cd0612 0x229c0948845067a 0xc5419282ee8063 0x2ec51988048783) (w 0x2ea211c84509ee 0x4a43b24497892e 0xf0426288448963 0x2c0440e8129114e)))) (q (q (q (w 0x1dac23487cd01fe 0xcf425981d112d2 0xc5404d80310962 0x20742ad882a8063) (w 0x21641a6835d108a 0x146c15c88a70f02 0xd3442288a5113e 0xc430b835d103a)) (q (w 0x1c84234409b9146 0xe041bf814f048e 0x1f3402f804f101e 0x23243a286c90136) (w 0x211440e82b9113e 0xc943b5834d06ba 0xc418a88a30c2e 0xecc3d7409b914a))) (q (q (w 0xd8418a819d0d8a 0x3fe3b5804f003e 0xb7c175816708d1 0x17c18a82950eb6) (w 0x1dac1af80ff074e 0xd341b0826906ba 0xc2447a880481ff 0x266c0e684de8253)) (q (w 0x56c351874d0852 0x4a439d873d029e 0xae42e785191572 0x72417941298612) (w 0x137c14a81e1023e 0x1ebc21482db007a 0x47e0a7815702b6 0x178c0b3c50d113d))))))) (q (q (q (q (q (q (w 0x47c1c086c31232 0x1f3418481290fda 0x211440e82b901fe 0x1dac1a6835d04d2) (w 0x1f0c2e7832506c2 0x26c45388a50062 0xc60188617062a 0x1504453830912f5)) (q (w 0x3fe18489b68137 0x120c50381791285 0x4a605d811f803e 0x3bc02c80a10229) (w 0xccc0218217103a 0x26c07f8223064a 0x4a43e6830902ae 0x2ec162831504ea))) (q (q (w 0xb141d280fe8137 0x47c3e641158176 0x1d3404d87ed022a 0x1d1439e86c90ce2) (w 0x3428682c50db2 0x2ec3c08859113e 0x47e45380311152 0x120c184801f0f99)) (q (w 0x1cb41628a151596 0x229c094c0bb001a 0x2ec08f88a30a26 0x4a208fc0311152) (w 0x227c05d88a30a36 0x5e622f881c8253 0x2ec0e4c597113d 0xb7a0e6c0311152)))) (q (q (q (w 0x26c18a82950cae 0xe9c24185f30a82 0x3442f2836f003e 0x1d343a286710d92) (w 0x2ec16286d90e7a 0xccc0bc87ec803f 0x1f3407f8115064a 0x1cf4364874d003e)) (q (w 0x4a40e686d90e8a 0x216444f800d058a 0xc445480bb0f02 0x80200fc8a7023e) (w 0x7c422815f05b2 0x278c2528480803f 0x132c3a580ef123e 0x42c18189c5093e))) (q (q (w 0xc619d85d30516 0xc43e6819d0e6d 0x299a018c01f1066 0x3416d88450302) (w 0x19f40188a310f5e 0xc0c157858e8063 0x67416d87cd086a 0x9d42c8878110b2)) (q (w 0x45617e82ae8137 0x45442286970d0d 0xdd404d87af057e 0x216425987c30a1a) (w 0x164400f88330f02 0xc44548b4f0cfa 0x1a4a018c8a5113e 0x12cc34381830852))))) (q (q (q (q (w 0xc6c3f187370cfa 0x164415e8115108a 0x21643c0801f1066 0xc0c11387cc8137) (w 0x26c45487d1023f 0x174c2918115108a 0xc43f688a5057a 0x7c419878110b2)) (q (w 0x1922018c591113e 0x3e204dc3210596 0xbf400682c5065a 0x81c3e6809b108a) (w 0x1e7a07cc01f1066 0xb1c42287af0636 0x173429187d10586 0x1dc41a787dc8253))) (q (q (w 0x1e7c3bc87db0f96 0x3fa0bcc2750636 0x211400682c5065a 0x1b2409487ed02f2) (w 0x42c181897b0eae 0x227c00f883301f2 0x3fc25989a881f3 0xd643d740ff88d6)) (q (w 0x4a207fc0ff0253 0x19f413a80ff058a 0x1744554889a81ff 0x4a610f88e90b06) (w 0x3fc3f688db0586 0x17ac2fa87570d92 0xc440e80f91152 0x20cc181867d08de)))) (q (q (q (w 0xc6c01440ff803e 0x4a629181288053 0x2c4284850d1171 0x8a409487ed00b2) (w 0xbf407f87cd0642 0x3e44548029108a 0x227c00f88330bd6 0xc440e867d08de)) (q (w 0xf942b24029914a 0xb0c3f6403187ba 0x1f3436a8a890362 0x267449d80b3015e) (w 0x3e625a8737059e 0x184c30a83250a66 0x14e445288c9103a 0x1b24018889f0e2e))) (q (q (w 0x17d43a889190eae 0xbf42f580291146 0x189a07fc01f1066 0x1ebc27187ed02fe) (w 0x174422c8453100a 0x6fc2078612839b 0x2bc19286d501f2 0x267449d854b0482)) (q (w 0x1cdc26c4201859e 0x20740e6889b0402 0x2294451851b1192 0x3fc1ef83fd07f2) (w 0x24643ab86c9113e 0x17ac01485f50ea2 0x3fe00f883305fa 0x3428d82c511d1)))))) (q (q (q (q (q (w 0x3fc45480bb09ee 0x7c41985eb05fa 0x3fe01488a3113e 0x6040be84c70d5d) (w 0xffa0e6c31b1012 0x1f6c1388abd1416 0xaf417287ed03da 0x73440e828b0676)) (q (w 0xacc3588a310f5e 0x17ac2798acb0e96 0x146c18d801f1066 0x20cc08f81cd9152) (w 0x228c07f8845003e 0xe62014c89f0052 0x1dfc3ca835504ce 0xa451887af05b2))) (q (q (w 0x229407f88450636 0x248419286e48053 0x61c12f888b1152 0x1d5c36488590586) (w 0x3fe2f582fd0bea 0x12a014c029114d 0xd942c1854b0e6e 0x207436488a91136)) (q (w 0x4543ab85cd0ba2 0xb0c10f85f511d2 0x9a43f6884505fa 0x1e0442c827504f2) (w 0x1092025c8a30bd6 0x12c2db4187969e 0x20cc45388a30052 0x228c0c381c9003e)))) (q (q (q (w 0x1ebc100889a8097 0x108c48b85d11152 0x20741b78591100a 0x114c0bf41879056) (w 0x226c0288273011a 0x22a43d782010c4e 0x63434e8967058a 0x20ac40e81870fda)) (q (w 0x247c293859107be 0x24643ab86c90e96 0x12c18185f50ea2 0x7c41988a70bd6) (w 0x8f43ea8204811b 0x1f6c138821b0742 0xdda0c3c31b05ae 0x174c40e42058282))) (q (q (w 0x85e15982cb0bc6 0x89e2e982bd11d1 0x8f61cc88f10ee1 0x227c3b987850399) (w 0x89c40e823d1012 0xc6c0c387ed042e 0x1d4448c808d108a 0x17ac08583030bea)) (q (w 0x229c1ef801f1066 0x236014804b0a4e 0x80439b849b09b1 0x22a42e886c91136) (w 0x17d456588e90eae 0x26c42282fd0452 0xf7c00f88330bd6 0x12c29388a70b22))))) (q (q (q (q (w 0xac20c3c08d0f9a 0x1e0442c8229064e 0x2912100c5d30516 0x1d342f9848300a6) (w 0x17ac47485e30e7a 0x4ba029c5271066 0x174c02982bd057e 0x2343e68187103a)) (q (w 0x14e02588a7003e 0x168a046c0b31355 0x178c3a186551346 0x174c04687af057e) (w 0x12c293809b103a 0xfdc1fd84130052 0x1fb2046c32100a6 0x272c40e825f031a))) (q (q (w 0xbf411482010d3a 0x20cc2f5808d108a 0x149c45383e9003e 0x23602984130096) (w 0x22a40f086fd0f5d 0x1a744b389a1058a 0x2074166818d043a 0x149c12f882b0fda)) (q (w 0x24643a5891f048e 0x20cc2f585f50ea2 0x4bc3eb8844825f 0x1f3418189cb048e) (w 0x14c20983fb011a 0xa41ef804b0a4e 0x229c00f88330bd6 0x1f4102821a8097)))) (q (q (q (w 0xa418d80538446 0x85c18d83990742 0xaf42f1408d8a4e 0xc0c0e6412f8ba6) (w 0x20243e68785113e 0x1fb4097881d0136 0x85c04682710ee6 0x229c18d801f1066)) (q (w 0x22dc1d0408d8a4e 0x1d3408f85f4830f 0x229c2f5808d0e7a 0x152046c01f1066) (w 0x88c533807d0242 0x9e418d82d70b26 0xe6446d821680fb 0x17d43a8891900a6))) (q (q (w 0x20cc2f587cd0606 0x9e418d88a7003e 0x12c04688a300fa 0x5cc39b407d8052) (w 0xc6c0c3807d02f6 0x1f604688a304f2 0x9e41ce806b0c49 0x226c19280f880d7)) (q (w 0x184c38b85d10da2 0x20742c1812911d2 0xb4454889f11b6 0x72c10f82c30846) (w 0x1a8c025878110b2 0x24643ab86c90e96 0x211417e85f50ea2 0x20cc45385eb00fa))))))))) (q (q (q (q (q (q (q (q (w 0x160c559404b803e 0x2340b388b8811b 0xbf41968576811b 0x23445440f9908a) (w 0x17d4014820701f2 0x17ac03e884505fa 0x1fb400f8833114e 0x5fc31e408d8096)) (q (w 0x283207cc62708ce 0x3e445485cd065a 0xae43d7881d10ee 0x1fb413a808d058a) (w 0x1d2c48f80290096 0x1f442282fd0bea 0x7c41988a70bd6 0x44407486d48053))) (q (q (w 0x22a43138273007a 0x1fb43d7818d12ce 0x7c41982c3058a 0x228c293882b103a) (w 0x63407f87ec8097 0x20ac40e804b0d3a 0x246401488a30a4e 0x17d43a58751123e)) (q (w 0x17ac03e884505fa 0xa600f8833114e 0xd4c3c287730731 0x9c402983a08097) (w 0x229203ec7ed0fb6 0x1a2444540298052 0xa2c193808d856a 0x43c31a40ff85fa)))) (q (q (q (w 0xfd423985310992 0x17dc17282e70702 0x1a8c3ab86590d7e 0x178c01685450d4a) (w 0xae417e832700f2 0x43e2e9828b0bd6 0x1b6208fc1c91149 0x1ab42b488a90e7e)) (q (w 0x150445182790b62 0x43c422811f0bd6 0x174c42c87810052 0x98400f8833114a) (w 0xaf403e41218052 0x229401485410566 0x1904396407d8636 0xc9419d88a90052))) (q (q (w 0x43c422807d0242 0x7c419878110b2 0x1aa087c8a50052 0x18f2035c5d3063e) (w 0xa94454876108d6 0xb5c16c87ed0f5e 0xa42a0805314ce 0x43c452801f1066)) (q (w 0x22a2090c27900fa 0x1f6c3f6806b054a 0xa42a0801f1066 0x48403e810f114a) (w 0x211415c811480d7 0x20cc3c0885900d6 0x59c2c888a5003e 0x1b32035c10f114a))))) (q (q (q (q (w 0x1ac396407d8606 0x1572035c81d0052 0x20ac29883f50a1a 0xb9403e85f7105e) (w 0x1b0c358874d1232 0xa2c2f586bf0d82 0x48619382b90ba6 0x1e0442c8167055d)) (q (w 0x156c41741298572 0x1f3442282b90252 0x1ac17b83210636 0x216440e85d3021e) (w 0x229400f88330f02 0x43e130802880d7 0x1ebc00680f91151 0x189c00688a881f3))) (q (q (w 0x21da094c7af0852 0xb0c16287ed01f2 0x43c45188a500d6 0x1e140a584dc82cf) (w 0xc9457e82ad00ce 0x4a443389b91152 0x10a400f8833059a 0x180c02088a88253)) (q (w 0x10041e2889b083e 0x202c37c8acd0a5e 0x1fb4194825d0ca6 0x1e0442c84290252) (w 0x43c451806b040e 0x1cec48f87110a7a 0x1f43a286c905f6 0xfd424183210f9a)))) (q (q (q (w 0x178c39e874d0bee 0x173c0b388770a2e 0x20cc17e88a50bd6 0x22a2020c029003e) (w 0x226c20f860309b2 0x2b342978401078a 0x974329880b0df2 0xbec3c088590652)) (q (w 0x17dc1fa848300fa 0x16da094c2fd0bd6 0x10409487ed04ea 0x1c4448f86c90e9a) (w 0x14f439d87450e7a 0x81c43b85170bc6 0xa42a0801f1066 0xc843e688a50b9e))) (q (q (w 0x1060b3810f1146 0x2912087c32b02a9 0x2b3444f412996c2 0xbec12e807d1016) (w 0x1b24194878110b2 0x17dc1fa82c30e8a 0x173c402873d0e9a 0x22942f588770a2e)) (q (w 0xa400f883305fa 0x1f409487cc80fb 0x22f203ec8a500d6 0xb34058804f0362) (w 0x26e404c89bc8163 0x1ebc05887cd016a 0x34407c40b1859a 0x178c3a286c90162)))))) (q (q (q (q (q (w 0x145c2e7801f1066 0x88c02c88a510ee 0x104035872d04ea 0xa42a0807d0fda) (w 0x10416280f88083 0x21dc03e87ed0e5a 0x106452806b0052 0xb340dc827503c5)) (q (w 0x22a423880ca80b3 0x1f63f682c310b2 0x109438b876f0da1 0x12cc25c847f0852) (w 0x1f42c1861308ce 0x2294014854100b2 0x104035801f1066 0x211401488770e5a))) (q (q (w 0xb1c29e81828083 0x236c3d785cd0ee2 0x1e7c45483990fda 0x1cb4025827902f2) (w 0x26c16587cd1012 0x20cc03580410636 0x229c4528029003e 0x152c19286de803f)) (q (w 0xfb444d881d0d86 0xb0c0cb800f0f82 0x15443e684090fda 0x15a41a48612801f) (w 0x229c45485eb1242 0x146c2a880d1001a 0x7c40182f9113e 0x10630788a68053)))) (q (q (q (w 0x55c1c386c10e9a 0x226a025c2f9058a 0xa43d740598a96 0xa600f88030096) (w 0x252007c00f113d 0x102025c2f9065a 0x3c0af40418ea2 0x200c42287830052)) (q (w 0x3e5a788a3003e 0x1c400983d307d5 0x9540ed84f50b46 0x1e32014c551032e) (w 0xb5c1cc839b02de 0x19bc498802880d7 0xfb43a2873d0e56 0x1c628d86d90053))) (q (q (w 0xb1c1cd81810f5d 0x19443a8407d8566 0x65c03e88a70c1e 0x7c401806b0fda) (w 0x1f62f5822680d7 0xa42f1409b8602 0x3dc40b40298a36 0x26c45340b181e6)) (q (w 0x22a41a9881d016b 0x1ac28d855100e2 0x1eca07cc01f1006 0x1d2c02385c90d62) (w 0x229c3078b1914da 0x17c442e87cd05fe 0xd4c3b888a900d2 0xb1c15e87af103a))))) (q (q (q (q (w 0x1e0442c825501f2 0xc9428d801f1006 0x228c5a7800f00d6 0xfdc20540f9913e) (w 0xc26e84411416 0x28c425287af0302 0x183c3a5891f0c0e 0x17342f8832505c2)) (q (w 0xa094c8a31152 0x229a0aac7710306 0x1fb400f88030252 0xe82094c8a300d6) (w 0xd5c3b0878d0306 0x3e43f682d70252 0x227c5a7800f00d6 0x5942c6400f9146))) (q (q (w 0x1a640508677092a 0x7bc33186530c9e 0x3c407b81f103e6 0x8e426582e50f5e) (w 0x1d8440e80690516 0x15443c0885906a6 0x17ac1b783250a36 0x1d5c338874b0d62)) (q (w 0xf434f406b8c1e 0x102c1c583891416 0x1ebc22084dd07ee 0x216c3038a31094a) (w 0x247c03588a90b9a 0x229c2f5860f0e96 0x200c18e838d0f9a 0xbdc17088a3003e)))) (q (q (q (w 0xb1404a406b864a 0x267444d4095801a 0x173c2e880f98372 0x246441585e3103a) (w 0x4a616d837f0d86 0xf34583819f15a5 0x13bc2d1819b07d6 0x1c444988655034a)) (q (w 0x154439d873d0e86 0x13942e780690a36 0x3ac153828682af 0x1dbc1b1817f007a) (w 0xb6c09482b9103a 0x25445482630f5e 0xc9403588450f06 0x227c28d801f1006))) (q (q (w 0x1fb400782f71146 0xab437b805a80d7 0xae4162881d0f5e 0x55c417405b8566) (w 0x207422f86270b9e 0x1ebc16d8129064e 0x16c02588a904c6 0x7c40188450f06)) (q (w 0xbdc451889f0a36 0x12e03587ed001e 0x129425c86291151 0x1e344e584130882) (w 0x1ebc0c0839f048e 0x16e2f5851b0472 0x8342b489411151 0x28d204ac51b1242))))))) (q (q (q (q (q (q (w 0x254123839f01c2 0x247c02d881d08be 0x229c2f5860f0e96 0x1544035804b05ae) (w 0x228c44f801f1006 0x12e3f6800f05ee 0x16639b844d00b1 0x2d2025cb4f0095)) (q (w 0xfaa02dc51b0aa2 0x132c1e8832500b2 0x13a438480b109ea 0x11402385c909ce) (w 0x29b453187510092 0x229c2f5860f1632 0x1e0442c831d0f9a 0x65c17b851b0aa2))) (q (q (w 0x16e02d881d04aa 0x211416183ed0081 0x200c007804b00b6 0x3e451889f003e) (w 0x197c2ce82330689 0x1b04394815302b2 0x18fc31982c3001a 0x10628d855107b2)) (q (w 0x4d439a809d01b1 0x22a4580895d0c2e 0xb34451845f041a 0xd7403d88a88097) (w 0x1043f6804b064a 0x229c3e688450f06 0x1e0417b8317061e 0x228c44f801f1006)))) (q (q (q (w 0x10614b800f1066 0x12e1ae84ed08bd 0x1cf43a68aef114d 0x22a400682c50db2) (w 0x227c28d88030096 0x7c020800f1066 0x1c2025c8a3108a 0x2c04454800d08d6)) (q (w 0xfb4395859d0ad2 0x1e0c02587ed0586 0x7c4018551108a 0x20cc451889f0a36) (w 0x8d4155404b801e 0x1c94043878d050a 0xd1c1658ae90736 0x20cc00f80410096))) (q (q (w 0x1a2c2534041801e 0x107400985c1077a 0x218c27a8419082e 0x19bc49885a303b6) (w 0x1cf4395875f0682 0x1b641f6873b0e8a 0x65c28d855100e2 0x1c8a025c2bd04aa)) (q (w 0x4c21083bd0d9e 0x152427a8419082e 0x168c2ce81db14a6 0x1cf4395866f1262) (w 0x4bc1f680290e8a 0x65c2e9851b0aa2 0x12c15e8a7104aa 0x7c40187810027))))) (q (q (q (q (w 0xc1440787cc8097 0x207415c832506fe 0x1b2432a859d0dca 0x16e41587450e86) (w 0x2114035c2b90d6d 0xc5c18788a70f9a 0x16a038c78110b2 0x207400f880304b2)) (q (w 0x51c3c6405b9146 0xd3416b86170732 0x154402d8845000a 0x1fb428d801f1006) (w 0x228c40e80710096 0xe6c030878c800b 0x229a02dc2d70732 0x19743d782bf0b32))) (q (q (w 0x1f3402d834b0f1a 0x7c40182d701a6 0xae403188a680b7 0x16c42287830666) (w 0x1fb403880051152 0x20cc020881d0096 0x228c2a8851b001e 0x229444f801f1006)) (q (w 0x12243008478800b 0x15b431b85d50162 0x1b44b880170272 0x13d453785c90b8e) (w 0x22542a4819307e6 0x147c5318a6d1632 0x17942a8819704aa 0x3e48f86b10602)))) (q (q (q (w 0x1e6200bc4551149 0x1e243e640418bde 0x17d43f682f70616 0x1564498874d1696) (w 0x152c5af8a1e8097 0x12c3ae846d0f5e 0x173c00f88030bca 0x226c01588a5113e)) (q (w 0x10445488a7002e 0x10600b889b114a 0x2672025c4670969 0x2c1c3d7805b833e) (w 0x13bc2f183cf058a 0x1d4438887091232 0x143427285cf0e96 0xbb418b87cc80c3))) (q (q (w 0x63c1ad80a3091e 0x17ac419835d1602 0x2bbc2fa85fb1152 0x229c183855900c2) (w 0x7c4018041108a 0x5c44d889f114a 0x10416787988083 0x11144544041914a)) (q (w 0x22942368467001a 0x18600b889b0056 0x2292031c30111d5 0x119c45240718f32) (w 0x3dc219890680f7 0x66c0ca874b01e6 0x22a41d485f50996 0xc9418e87cd0fea)))))) (q (q (q (q (q (w 0x1ec0c0839f0742 0x20cc180828b0bd6 0x1c4453870d0ab2 0x24c3f6827f05ae) (w 0x10440e8061108a 0x216401580171136 0x1400f88030f02 0x227c28684e50b9e)) (q (w 0x92200bc877114a 0x207445481a90192 0xae43f687af001a 0x1fb2020c2c3058a) (w 0xafc163881d0dae 0x24427e80bc80c3 0x198433f81ab0dba 0x4e40f9842b0e3e))) (q (q (w 0x8b401382e50af2 0x1d2c35186b1123e 0x164419d894f0996 0xc0414585d30ab2) (w 0x110c1e440278bd6 0x1b443b0838d007a 0x2c6c2b385810d52 0x22a42c186090d5a)) (q (w 0x1c3440e8833004e 0xacc0e5827f0df6 0x5c45380610f5e 0x200c44f8005114a) (w 0xee44054027803e 0x175411684f508ea 0x1c244f181390996 0x172427384e90d62)))) (q (q (q (w 0x29b43a587510eba 0x17ac2e6894f0c7e 0x1f3441988a9064a 0xc741878a2d073e) (w 0x1a4141817d05ee 0xaf440e86af0f3e 0x9c3f688db032e 0x216415980610f5e)) (q (w 0x5c45280050f02 0x7c40188a70ab2 0x17340c54027913e 0xbdc51688a900c3) (w 0x1abc3cf828302fa 0x1444f801f1006 0x9c4538017114a 0x5dc419407185b2))) (q (q (w 0x1ee18583010f9a 0x20ca049c30f0cf1 0x62c454809300fa 0x236c038881d0ba6) (w 0x227c2ac88a50fda 0x229c16c807b004e 0x1c600f8803000a 0x21dc25a85210a79)) (q (w 0x1f342c086a90792 0x182458d831d0ace 0x2a445485830d5a 0x1c3440e88330ba6) (w 0x1ec038827f0df6 0x164400f880305b2 0x5c44f88a5000a 0x1b42038c027114e))))) (q (q (q (q (w 0x16d42b384290ec2 0x1cdc35685831636 0x186439b84b880fb 0x160c03e874f06ae) (w 0x5c4528005003e 0x83c093407d80e2 0x120c38c80fd03da 0x17cc3e68833072a)) (q (w 0xbdc185830100f6 0x65c0c5865b0e9a 0x1fb446d87450e7a 0x9fc1378283053e) (w 0x227c2ac82470e9e 0x24e45285e50b9a 0x18144f181a11545 0x2562f285cd0536))) (q (q (w 0x254192846b0625 0x15242f985c907e2 0x247c498874d14ca 0x65c39d873d0d46) (w 0x20743f688db0196 0x1f3441982cb05ae 0x2164185830100f6 0x1ebc44f85590b22)) (q (w 0x24c45285e500e2 0x229c013807d1152 0x7c4018005002e 0x1f445485cd0ad6) (w 0x229400f8803004e 0x15aa013c8a7113e 0x2294183889f0b9a 0x226c167805a80e3)))) (q (q (q (w 0x1a1422a881d03aa 0x65c128863f06e6 0x207202dc3070ab2 0x178c41585d101f2) (w 0xa0447b806680f7 0x1904359883306be 0x1cf43a685f50bd6 0x16c3f682db00f6)) (q (w 0x22a4183855910ee 0x200c002804100e2 0x2114453811f003e 0x5c44f88a5004e) (w 0x1f0a002c8a5146a 0x120c26f40178966 0x9e1878832803f 0x1062f5830114c5))) (q (q (w 0x1d14364801d151d 0xfac2d1401d8bc6 0x16e32a88ef09ea 0x1c605780c10b41) (w 0x19a03dc21111b1 0x1ec443407d8532 0x24e3118a6680f7 0x2563b889f50199)) (q (w 0x2da204ec1f50f8d 0x28e05583bb0af6 0x552054c4210b3d 0x188c1cc40ab8c46) (w 0x2ae168827f0156 0x2d63118181073d 0x24b43d282d70f39 0x32e1358794817b)))))))) (q (q (q (q (q (q (w 0x32013c0271089 0x5c434040cd81a2 0x29ec3b5835f06c2 0x19a056c319015a) (w 0x1ea2069c17f02da 0xb540f080e1007a 0xb541c881e281f3 0x30406486d2823f)) (q (w 0x1b4a093c11f0362 0x3ac038803d012a 0x1e540d882d5024e 0x1b5204ac11f036a) (w 0x47c0d88071089e 0x1c41e54095812a 0x1c608f81b1012a 0x19a04ac0cb01c1))) (q (q (w 0x32e06282a70d76 0x3e43c6838b0f35 0x1c404a800305aa 0x6d403880ca8007) (w 0x7743d440cb8006 0x25403882d5007a 0x25406580eb0006 0x1edc3b8400385aa)) (q (w 0x27ac1e540718c46 0x34443409585aa 0x254065c03d0c4e 0x3a4001884101a2) (w 0xc42080d10196 0x211c06688b4812b 0xb544f540cb8006 0x32c070c627007a)))) (q (q (q (w 0xf407486d281f3 0x32e07c80cb0c4e 0x15342f5868d09dd 0x3aa07cc50b09ca) (w 0x267208fc03d02fe 0x112c06582d516fe 0x171417440cb8196 0x3c4405412785c6)) (q (w 0x95c3cb412981ee 0x6e416a876f0552 0xb3c0a085c2826b 0x152c22888b482ab) (w 0x22a4167895102aa 0x34400682cf12a2 0x55405d88d882ab 0x20a0aac2cf12a2))) (q (q (w 0xb543ef4083859e 0xc42780bb11b2 0x13e40c741578fee 0x2ec46c82d50fa6) (w 0xa520afc003109e 0x1bb459b80e30646 0x213c05d88d905aa 0x2362071c15f0006)) (q (w 0xc42780bb01c2 0x47e226811e81c3 0x55c3fb80e101c5 0x38e43887ba81c3) (w 0x5a41cf415781c2 0x1c24007415f8c46 0x1d2c3ab87510cb6 0x1902007c30109e6))))) (q (q (q (q (w 0x246c0dc41678c3a 0x12bc0af4173833e 0x5be0b7874e82ef 0xe6209fc13f0731) (w 0x5be311839b02de 0x24420bcc28f1581 0x1e20c3c5d30a32 0x1cec35182bd0706)) (q (w 0x62e2c1861a80f3 0x178a0c6c67f0bb5 0x148c15e85d300f2 0x23a42a982b080f3) (w 0xa2c15c85d3022a 0x19b208ac5eb064e 0x244090847307ea 0xb9c2fa85f7026e))) (q (q (w 0x1ac42f582fd005a 0x1b0c48c86c10e9a 0xa2c35f86a3053a 0xb615c85d3064e) (w 0x200440684611005 0x48638d84a88123 0x15cc0d3832f0afd 0x209a09bc7110d46)) (q (w 0x1564031418f82ae 0x686317834280c7 0xaaa0d2c311067d 0x13ac36041a78ede) (w 0x23604687c70b8a 0x136026864b0dc5 0x66632781990c5d 0x1b04351874d1521)))) (q (q (q (w 0xc4404841a98d7e 0x6d613c80908357 0x25da0e4c76b0c35 0x4ba0e6c28b0676) (w 0x15542ce41e18e76 0x1ec4032889a83eb 0x2c00483ac8403 0x17942ac85f8840b)) (q (w 0x8464f486ec841f 0x110207ac0f51185 0x19dc0b2421788f6 0xc2c31f41658ca6) (w 0x123c0d48a88843b 0xfb40ae41a98612 0x87e213809082bb 0x35208ac2fd0229))) (q (q (w 0x1ad435886a70e96 0x1a6a06ac2b90ba6 0x3541728a4f044a 0xe0433d80750412) (w 0xae417e85eb005a 0x1e92016c28b064e 0x6b408440758806 0x42612a8a8681ab)) (q (w 0x7862de871103c1 0x826208863b0dd5 0x227a112c73b0bc5 0x892114c45d0b7a) (w 0x174c11482258e22 0x8da114c2bd0a32 0x8d628c82bd0ba6 0x78211bc6470bb5)))))) (q (q (q (q (q (w 0x24c04841e18a32 0x8e60c082d90127 0x21f211ec1e11155 0x8f611e845503c2) (w 0x3b2124c31b0121 0x13fa04cc0eb0132 0x174c25a80ed844a 0x8a411e8519057a)) (q (w 0x174c0764225846a 0x8d411e8519057a 0x170430188c681db 0x1cec388891f030e) (w 0x78428c85d3025e 0x3b607684a5044a 0x28fa0c3c451108d 0x86404841e18bda))) (q (q (w 0x89605785928433 0x39a0fdc1fb0121 0xcd404842298186 0x86e10d8090846b) (w 0x7aa11ec4051145 0xcc048425785ba 0x2944472812e8067 0x2554187813e84c3)) (q (w 0x242135c3471622 0xc64048426f8642 0x9de13b809084e7 0x24213ac2750121) (w 0x158c0484279862a 0xa1e2b08090850b 0x242111c2230121 0x884048405180a2)))) (q (q (q (w 0x80e10382028443 0x242138c2710121 0x81c2b341fd83fa 0x7fe0ff8090851f) (w 0x242133c2670121 0x854048427b84f6 0x13e0278090842b 0x24214bc9530121)) (q (w 0x1d24048426984d2 0xa6e3b980908533 0x24214ec7470121 0x25a4048429f8e82) (w 0xaa65128090854b 0x24202fc05f0121 0x67404842af8c72 0xac61db8090833b))) (q (q (w 0xf5a15ac20706d1 0x6940484207840e 0xb3629f8090834b 0x24216fc6b90121) (w 0x99404842e38fb6 0x7460e8809084cb 0x242029c0530121 0x2b40484125824a)) (q (w 0xba623f8090815b 0x2420f2c1e50121 0x89404842118422 0x89639386f28123) (w 0x8820f4c25f03d1 0x2a2217cc03300fe 0xbe0ad848f005e 0xa52004c0090449))))) (q (q (q (q (w 0x2c00442258492 0x1eac03288768013 0x1ef403288a685f7 0xe6c0b585e6860b) (w 0xc4602e85ca82d7 0x5ac2f382830e61 0x60c335416b861e 0xc2c31643138e62)) (q (w 0x209a18ac1970ab2 0xc6622e88d7049a 0x1534332870b09e1 0x289c4f386ec8637) (w 0xc1c31f405f80be 0xc8612280d2863f 0x50a191c9810fb1 0x11740b14143859e))) (q (q (w 0x1941c289790262 0x266c50186750e66 0x146400881d90586 0xa62008c1a30586) (w 0x156454e41318302 0x58e3a6893114ca 0x5f40f382030531 0x7040df80c505da)) (q (w 0x2c444aa86af0bc2 0x202a0bec30f068e 0x128a0b0c48502c2 0xc4c0b741d9837e) (w 0x71417641e78c46 0x1f320e2c3471622 0xc0c47542038646 0xc4e1b7892c8533)))) (q (q (w 0x15240c9811b0359 0x19bc49880fb14a6 0x15440cb87450e7a 0x6b642e82028237) (w 0x101a0bdc17b0405 0x293443a83790662 0x33a191c6c30ea2 0x80a067c03d0132)) (q (w 0xf6c347432b82ea 0xcbe00b807a865b 0x2bc06e86e707cd 0xf2435e83e681bb) (w 0x374041893b0182 0x1f841b783370566 0x107 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,163421384845592134983488684036),(1,106115154387097),(2,2097236),(4,128657491853464),(5,128657491853475),(6,8523358232),(7,2576175538829464432596203228962822),(8,239480748155193423526188492524307039091363238996312070),(9,299615645388086775297392058374),(11,9445881516150118727776),(13,129659803073003585993244677),(14,1393961291182158788191938478273566635142258694),(15,9445732879216514170973),(16,102816082632867),(17,14362288213),(18,6789158511833712345232),(19,103909486493754),(20,2454463750047004549850404588199977),(21,1630311),(22,20771641883019870840534578092851920902),(23,2535541380471412402016366828355596),(24,16108069083),(25,1062952328209129516),(26,824251650809995348),(27,1603340847951945795),(28,10847144907794861588519),(29,9740205143287027277828),(31,10201727113),(32,37783101295536165739667497),(37,1148540514955370569),(38,262470491963644308404633182212),(39,86321394720812),(40,112709673787436),(41,8707723493685641617452),(44,855784542635302996),(45,4739062180264293245549874890880678384057319428),(47,544750443698892154356508852268),(48,314474553374930042714409336877),(49,1711436584656003117),(50,696345),(51,11678236816),(53,2535600816101846808709408739270662),(55,29015916919841163728584713),(56,72845971855449878542155872),(58,105563317854232),(59,8322490453),(60,2535600812473778073273463384383494),(61,2080894),(62,95668317438105),(65,50779939376682256122191912),(68,1153043565162668128),(69,100059920670745),(70,2535581006038903689083188857462825),(72,869287647083913260),(73,8892199939421894344748),(74,100616656592968),(75,124824727087445609443172371),(76,828750302635253896),(77,309521583812353537979109974057),(78,170160791865569427988719274841223991730198),(81,7221379649562506696173298448048133),(82,69824693149753),(84,500956458844291995273170048441107347800110),(85,8892199941622461702240),(86,9408681737044121247788),(88,2150123604822501335320604474130436),(90,72844901930778955745534048),(92,4685981958111746170921),(93,8523808833),(94,101709120864280),(99,999917328065093785),(101,100616656592982),(102,10268696641),(103,64684320570949837614424209),(105,95668317397088),(106,1814694741419613348008145838254556868258111653805836861444),(108,122606016749714),(111,7010586996361904955494),(112,100615582580776),(113,1245304),(116,100615582802056),(118,544996034964021289),(122,8053923881),(124,37783101291044111588491323),(125,89464680070537568997154854),(127,37783101291024319775170601),(131,120409073926299),(132,111225344864159682825396265),(135,96717644530287598717304863),(136,9408663733092046102681),(138,309521583664608451902396882950),(141,513166746949895954664962155961120484335657),(143,6789163011584847650903),(144,3300869647668866342010059746729085360536748048),(146,544750443698892154356173013036),(147,11584834534455803985946),(148,2150123604822501389363800002658310),(151,1693419987324559401),(152,7121285486197787590700),(154,9408663729242681507942),(155,1022572628441514894171954405423),(156,945881095376874730880709836831),(157,102262702252090),(158,65977476358213),(159,77378373754336014710923415),(161,824246703007883400),(168,703177749821822150881258446868),(170,824251101457096769),(171,12281905192),(174,2454451369740028034308678749626409),(175,72844901930778955745706080),(176,284378989985787960574242494454140142850055341626081286),(177,126035128849273411609141289),(178,237703832053155936910694285318),(179,1148550408882143328),(180,106114550341728),(181,9445818439364909662361),(182,88521357598816),(183,8892199942722308997216),(185,886420382720331309042683936869),(186,88521223381088),(187,4888538616765982386726909710106720),(188,124826092412243085223190547),(189,106113677393948),(190,58337570707452372272226406),(191,88520954880096),(192,106113677860960),(193,106113677795424),(195,963875881494421568),(196,777463219196383572383053946915),(197,1148550411030347878),(198,1328587180855132166),(199,8053506088),(201,13134568226422339739683),(204,16782842199721280374776780230104317958),(206,92919269892140),(208,2576029446791558767948389159059460),(210,106115422871596),(211,1148519072331514000),(212,2535556245423401072968342272548893),(213,106115557187628),(214,12953264156),(215,255046176052557030302132092969),(217,92919941062758),(218,132504104607788),(219,96218610196582),(220,100616656707686),(222,96218475946086),(223,100616522457190),(224,100617059360870),(225,819750800968704162),(226,58337607614451870141317223),(227,819750800968704103),(228,1148548761762881680),(230,11585127268431583174698),(232,981888085410471980),(236,1148550408412880998),(239,6235751686022798426260),(240,14093884494345543704638),(242,9408911437119402352684),(243,8892199941622730260576),(244,2535581005434108737881447718002720),(250,111225787599531549472981037),(252,9445881516148039049360),(253,102816082649132),(254,102815814148140),(255,129205167022124),(256,14362542166),(257,1277980),(258,128657491853511),(259,15906594861),(260,237708971094869592689223008262),(261,8892267498364174385248),(262,38388006967746293205008432),(263,114852638899389978756218925),(264,842264399582265388),(265,9445818464105330450590),(266,97318255829036),(267,9445728381667422503008),(268,846773498378551340),(269,1062952877965000748),(270,126035128849273408454991901),(271,9445818464105128927276),(272,1062952877562101804),(273,1062952877964754988),(274,106115221323820),(275,309521886523441826690708725801),(276,7932928701997742456979),(278,945881095376874730880709836847),(279,4828252908898573475156243050080639426922512408),(282,6899843476025091342380),(283,1193479192034017286),(284,1085473623336812588),(285,100067035119783),(286,16107118704),(292,12953559084),(293,111225344864159682825412653),(294,37782510824073876493230109),(295,2474709017821999070609635818225705),(297,742796666782169733297973993489),(299,869291496448401544),(302,96716463916146682937712657),(304,309521583664694016996513488925),(305,25),(306,97318121750572),(307,106114751782956),(308,132503030710316),(309,1153027620029792439),(311,12684861484),(312,106114751733804),(313,103916399468588),(314,132503030800428),(315,106114751537196),(316,12685107244),(317,132503030603820),(318,77378373745326615426236561),(320,132503030800542),(322,132507057627180),(323,132507057872940),(326,4259615215970149929739173861203024712002945030),(327,130307833036845),(328,106115624263846),(331,1085468676608557100),(332,1711436585125765149),(333,106114751643692),(334,58337681405923516726059052),(335,65893984296366659362512940),(336,107599010140682712871411717),(338,104466155257900),(340,855787295844098092),(343,101165607100460),(344,55617339971801877559967788),(346,14020363234275601383469),(347,14056905430107817541668),(356,309521886228262385869476298788),(358,1085496715362746412),(367,842266049990410284),(369,1153027620230996012),(372,77380144857966262831267884),(378,124826203092707527279206455),(380,71333560175301435845648428),(381,1245256),(386,1245308),(390,14020088511400132485149),(392,7047484990858200342681),(393,106115288473640),(394,1032479775533247787902085439517),(396,55009703843657633516421149),(397,309521886228262393015429308452),(399,126035128849273409797201961),(400,1076465325107781728),(401,69787005359702938339119423929614311430),(404,96716463916148333211934761),(405,88520954478620),(406,1346634568740470850),(407,9445818453654466510944),(411,864783497633407033),(412,1015893),(417,14462819345579271913478),(440,10201243672),(445,92367097602088),(449,93695551342179360338010153),(465,940942028866989159237881798692),(469,991332),(470,13355991186),(479,1022594089789506735216878477413),(483,128657491853432),(484,1753287),(485,10872832072),(496,8191178611578402160712),(497,15771910290),(499,92369849565224),(505,7221280614359363798183568682098724),(518,309521583996807486059332313124),(519,1080995317913337959),(520,12396644407632368042000),(527,12913153249393756520478),(532,132505178087520),(533,13503521126143666995246),(535,32702359268957250212457692545293912996525304233988),(536,128657491853384),(540,8053776469),(542,7221379655909810011544118534676500),(544,1153043564357484640),(546,140202162569312),(555,14362279961),(571,117655797932105),(582,14020088501504527933500),(584,14362280009),(587,1040449),(588,121510732996704),(590,4464598511229094789156),(592,121510666272797),(593,140203907137638),(598,103916398542876),(601,140202699612256),(602,140202699579488),(603,122609976205408),(604,140202699120736),(607,89466709302489007018934279),(608,1144036915530088606),(609,141304291786849),(613,37782916638933249178353690),(615,122610379268192),(616,122610378874976),(617,122609573568608),(618,121510061940832),(619,141302076547168),(621,999920077515260000),(622,1153043565162791008),(623,9445732885816805687392),(624,141303351869537),(625,1153042464845856864),(633,14020097521898996146236),(640,15973531750),(641,15973269606),(642,130855172620390),(643,13288915046),(644,1148550407473356902),(647,13134568225872584286281),(648,4259615215970149929737662445656066197924478982),(650,11274985512),(658,20771378184468201260301011912183021588),(662,66798944243739154780069912),(665,14362288212),(667,14362280021),(670,309521584181288440344290459677),(673,7971868421699069449160649796501540),(674,71946940025443444697965747245590962182),(676,13134563722822712401961),(679,7221379652282700511306904238661652),(687,14020088508101261893661),(694,2576145827663652890332513010057222),(695,153826074712310752356334116195437035700228),(702,309521885859327508242703425577),(705,140203907735654),(706,132507191599206),(708,140203773485158),(709,106115556638778),(710,3166831053069703132748883200831401373210902534),(714,2089338279360887780989009563893801),(756,2576175541247758964843108876353565),(767,8043627195683057139858),(773,118209782161556),(775,1711436585461309485),(782,141304358903904),(784,141304358510688),(785,141303418986592),(787,1148518521636069520),(789,1697925786243924028),(791,14499438098204019703812),(792,107599010140682713744089156),(799,126035128849273409461657641),(801,118209782161471),(803,3252489),(806,15532708014095745040434),(807,1765436344710070278),(808,1042383296474774176751472156708),(810,3481969),(813,3547437),(818,14020088513050473963580),(820,111225787599528249327460393),(823,3547433),(824,3547421),(825,14020088499304699232315),(831,3252519),(833,2535603294400404419688349062103096),(840,3350827),(841,8892330557007442739296),(842,2535558722512516134796365530431500),(844,1769972933713297474),(848,140203907399782),(849,3383607),(853,130854165962854),(855,869295343665283174),(856,3383611),(857,1153061708513927270),(868,3547457),(869,3318111),(870,1711436583984922653),(873,117658617004118),(874,10872832084),(877,105563989098560),(878,11437553315291882373142),(880,9408668240538890272870),(881,1837526928123854914),(883,828762947690086502),(886,10872832120),(887,3449173),(888,6789194545579406074001),(890,688153),(895,130854166012006),(897,1053962173263904832),(899,8523513921),(900,3449189),(904,3383655),(906,130853226438758),(918,131949784834132),(919,89070710726728),(920,106115691405456),(924,14362542201),(934,3416445),(935,132504104607902),(940,968374535467237478),(947,7010605021755530477612),(948,117659959255191),(949,140200551866512),(950,85838345315541998721253396),(952,106115691372688),(955,96717644530287048760156189),(956,9445818439364976763040),(957,828762947891437715),(963,1966192),(965,8053760025),(966,106114751733918),(967,10201530453),(969,64986551989824697889136788),(975,9445818439364976763033),(982,869299743725199456),(987,9445818455306016006240),(991,828762948562657382),(994,107598567364772951415431209),(995,96718234826099057001685033),(996,9408807860375689306208),(999,1085473624411103334),(1001,9408681751889541537939),(1008,100066832949305),(1011,89070442053660),(1013,1053962173263708200),(1017,103366442295443),(1021,16107110509),(1022,140200686051478),(1023,633898146676333518827360952422),(1037,1053962173263822902),(1041,842259451779645484),(1045,1693419987324641335),(1055,14093884496544566927422),(1061,309521885896220999688992956457),(1070,12953297049),(1080,983065),(1093,96718234826099057001693225),(1115,12953526393),(1124,13872496541113680142391),(1133,11275149396),(1137,309521886043610277204814233612),(1147,828759099802067089),(1154,111225861386506195044180016),(1164,3449209),(1167,3383679),(1168,309521886228302930912586727472),(1173,101715094208552),(1174,101715093749800),(1176,3416421),(1182,6789226060330094608456),(1186,55617339899737136092201032),(1191,14020097521898190503981),(1192,1148519072331456665),(1196,14056991010046750736446),(1208,14093884494345543311407),(1213,1711437685778645052),(1217,122060220588185),(1218,3121463),(1221,122060220391577),(1224,732891636823294734149783724068),(1227,37782916652443498103365680),(1228,38388006945223344514359351),(1234,864791195288535097),(1242,267426182051991750787713015844),(1249,13208440776058035019846),(1251,819738699427684376),(1252,309519165960714326864380264496),(1253,309521886228293921512698118192),(1256,309517654655852345188011106340),(1258,1711436585125814331),(1260,16107118697),(1265,14093884498194169839678),(1271,13872496543863264444457),(1274,855785096552505513),(1276,122060220342419),(1277,77378373745322217379725465),(1279,83571004579864),(1283,1711437685778513980),(1287,869299193969320086),(1288,756671264898981928),(1290,38388007003777839204630584),(1295,999917328065290393),(1296,117657945710677),(1304,991257),(1307,500914421643819637894367853433639535886352),(1308,14020088513050473832525),(1309,106115556016156),(1314,1245305),(1318,96718234826097957221621807),(1325,83571004579912),(1327,8121032745),(1328,1053962173263577112),(1329,309521886228275893918706802729),(1334,309521885896220999688657412137),(1335,314474553079809162984064254000),(1340,309519166034501308108228821040),(1342,633902376219525147458331271326),(1344,102266796204086),(1346,11806776430441095692320),(1348,96718677692073663508447261),(1351,96718677547956825762431021),(1356,309521886228262383120697229360),(1359,864774699459715136),(1363,101166882299943),(1372,1693419987257458729),(1375,1085497816954896428),(1381,38388007003777839204368440),(1382,1711436585059000380),(1383,777463219196379063835288641562),(1384,12819226787),(1387,108203214796077944535818278),(1392,13134590746619634556964),(1393,13134644792563942072356),(1405,37783433377474536360345636),(1409,101167352037535),(1416,869297544769233062),(1420,309521885785355860172880551948),(1423,100063678996534),(1425,1490998),(1427,1157494381520748640),(1429,107599010140684363212816420),(1430,12349243453),(1435,89070710726776),(1447,8120967252),(1448,97),(1449,6789226061979496415318),(1457,100059920670761),(1462,105565330546729),(1464,8053858389),(1465,983137),(1469,93696436957031684236566569),(1474,83567246254121)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2273351 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3240df83c90a0d 0xacc0a180eb07ce 0x91403e40dd8fc2 0x32415583c90a0a) (w 0x3a41f386e7037e 0x554159808301ba 0x1f63f0836f066e 0x20e3f784550fd1)) (q (w 0x1ea06ec61d0881 0x287c3f680a50096 0xcdc3f480830056 0x12e03e87e106de) (w 0x1f603381bb034d 0x107a041c74f0169 0x3a639186cb08a2 0x213a0a1c5150fd9))) (q (q (w 0x111436941a78176 0x3403d83ad08a2 0x3636a86ed01a2 0x36006885d0db5) (w 0x2d20ddc0650fd9 0x7bc09442ab8626 0x27ea094c2e5159e 0x12dc4c543138302)) (q (w 0x143428c87f08667 0xcf62918a10866b 0x64219fc0d30f25 0x118442043418366) (w 0x188c0d38b26868b 0xc940b343498b22 0xcb21a5c1a700f6 0xb9417381f701ee)))) (q (q (q (w 0x9cc0ba805e865b 0xb64187839a80bf 0xd6628d8682869f 0x220a1adc30f03cd) (w 0xb6452d436594be 0x984418830f03ce 0x22041b288851106 0x986184820283cf)) (q (w 0x5ba1b2c3011075 0xb2c31187790f5a 0x17e44c28b7a82df 0x5ae16c816a86d3) (w 0x9364138b630499 0x22921b9c2fd0ce5 0xb3c5a943758872 0x4ac101437586ea))) (q (q (w 0x20ec0e2817c8257 0xbdc1848303109e 0x80c07081cb059e 0xd1c0d3807a82fb) (w 0xe5a0e2c76706ba 0x1ff41a9829b01b6 0x36e12482cf12a2 0xa4c07b80f10add)) (q (w 0xb9409380a30a9e 0x1d4435886ef0e12 0x97c33289210e96 0x23443fd81ed0a3e) (w 0x37c0ec8191064a 0x3843c88869037e 0x17ac24981850142 0x1f2445840a391ae))))) (q (q (q (q (w 0x2294441802b089e 0x55403e80690146 0xb3c0d3884f00f6 0x80c45280e10396) (w 0xdd40598b3702fa 0x2dcc46b81c51076 0x28e21e888280fb 0x13cc3a886ef0e12)) (q (w 0x36c11c807b11a2 0x124c0508b7300fa 0x2cc0be8203114a 0x1f646188d706ea) (w 0x59c3598a7d0945 0x37e22288b081b7 0xac22d844508ed 0x2ec03d80e19106))) (q (q (w 0x27c0a2818a82ab 0x1bb403380c3097a 0x6dc1e48297007a 0x22940aa84a30d42) (w 0x51605d807b166e 0x1ec1a4836f01b5 0x20ec12681678176 0x5c10f83c682fb)) (q (w 0xb342c1834903f2 0x62e13c8294802f 0xabc10141bf82fa 0x235c03e81bf038b) (w 0x9342ca80de837f 0x1ec413828b064e 0x62c41d42cd8176 0xabc10182cd0317)))) (q (q (q (w 0x1fdc4d281bf0056 0x1f41b788d7028a 0x5164418b371186 0x2cdc0a28225109d) (w 0x6fe0568202828b 0x80c41d824d11ad 0x5f2126c26f04f2 0xc9c1458b6d049e)) (q (w 0x20ec2f5884f104e 0x5560aa8508859b 0x6bc21683c301bd 0x5f412682cd01bf) (w 0xc9c0aa87f7134a 0x20ec452807b0516 0x92413c81a7109e 0x235c03e8827052a))) (q (q (w 0x51415782031186 0x37e06f824e82ab 0x17ac18c834901b6 0x209c41d828b064e) (w 0x2db405d807b11ae 0x10c01740db86de 0x9a40e38219002e 0x4141928ad10322)) (q (w 0x7f42ff82f305da 0x72c5b680db04f2 0x28400388c300fa 0xc241b78155114a) (w 0x514157820311ae 0xaa200bc0bb00f6 0xc94193883b04f2 0x1fdc0708508805f)))))) (q (q (q (q (q (w 0x229405d807b002e 0x71c0c84017828a 0x8e2021c1fd034a 0x229400b884f16e2) (w 0xc417c8066802f 0x6f40e882f3020a 0x1c13c81fd0422 0x36e01787c6800f)) (q (w 0x234414a80a10145 0x1d4438486ef1186 0x229424987fb0bf2 0x1c41d83030bd6) (w 0xabc10188d7002e 0x1fdc0f683408147 0x213c01780db05ca 0x1ac436480a30492))) (q (q (w 0x124c2fc874b0eae 0xa2c46888a50ff6 0xc0c2f5807d104e 0x235c00b80071076) (w 0x62a003c2af0406 0x209c5b6825f132e 0x5c42788d100fa 0x27c0618536805f)) (q (w 0xc9c26586ed01de 0x1fdc11a883b0516 0x213c45287fb005e 0x2cdc00b807d104e) (w 0x1c59b8225000e 0x1ec18481be805f 0xba051c1a7109e 0x1e0038b37165a)))) (q (q (q (w 0x74413880310065 0x213c41d802f8086 0x10e46b83090606 0xdac01981e5038d) (w 0x4140188ad1081e 0xbc0c882f307ca 0x20ec0fe81d10552 0x13bc00c842f05ea)) (q (w 0x1c242a78ae1087a 0x1d2c3a887110dde 0x142c27280430bf6 0x28446187fb0926) (w 0xabc14a81850406 0x23443c888690dda 0x209c00385dd002e 0x1fcc46b88a500fa))) (q (q (w 0x1ac40c480008087 0x132c00c874b01e6 0x153407c8afb0cca 0xa2c07f88c30bd6) (w 0x80c427883b064e 0xbdc137824904f2 0x234446b80070086 0x209c3c88869002e)) (q (w 0x1fec4cb400180fa 0x2344003c25f11ae 0x209c41d892b0566 0x416c884f00fa) (w 0x10e5b881668033 0xb64427807d0032 0xdcc06f40198002 0x1d34193828b0bd6))))) (q (q (q (q (w 0x235c06dc3830d4a 0x1f4413883b0032 0x1ec427892b0566 0x230c00082d9034e) (w 0x37e03f876a8033 0x7f415480330442 0x88406f821a8067 0x12cc22040df85da)) (q (w 0x1ec0d4808d164e 0x128c04e88d0811b 0x30c45885df011a 0xf1c04f80a3016e) (w 0x20402886ed0406 0x1dac02982eb009e 0x7fc42782b3064a 0x69c03d80df042a))) (q (q (w 0x1bb4083829e809f 0x40c376405180a2 0x13c152805100ce 0x2cdc46b892b104e) (w 0x37c11d81fb0066 0xb6c16c81a700f6 0x186a027c07d0002 0x19c0fc81470b56)) (q (w 0x17c10140518512 0x1bb2029c4830926 0x17e3a685fb0146 0x186c25a876901c9) (w 0x17c394859d0ad2 0x69c03d84e100a6 0x122c029408191a2 0xdfc091826080a7)))) (q (q (q (w 0x1852046c32505d6 0x23442ce85690102 0x17c39481a700f6 0x9ec028408180a6) (w 0x1b0404682a50102 0xb6c159807d00be 0xb640d3807b109e 0x14c12381fb0002)) (q (w 0xa9202fcb3711ae 0x17a028c76b00a2 0x234428f87fb010e 0x88c028827b010a) (w 0xcc06f81fb009e 0x1ec16d892b0032 0x230c00082d9034e 0x1e2c880068033))) (q (q (w 0x1c06d816711a1 0x9e4126883b11ae 0xacc03e88270032 0x69c03d884f1256) (w 0x66461800105b2 0x1c06d804311a1 0xacc03e882705c2 0x69c03d884f1256)) (q (w 0x235c461800105b2 0x1ec056800c800f 0x23c06c400d834e 0x15a4152861b0c5e) (w 0x29342ce83250c9e 0xa84364865506fe 0x1d4c0ac81530326 0x17ec0f487090eae))))))) (q (q (q (q (q (q (w 0x3410183090646 0x97c28f803103a2 0x209c3c888690b22 0x213c49582b300fa) (w 0x9e400c85411186 0x235c003883b00a6 0x416c81a700f6 0x10a406e400d96e2)) (q (w 0x41a019c4b302fe 0xcc3b582a50552 0x344688abf16e2 0x1ec003883b04f2) (w 0x6400082d9034e 0x1b045474001914a 0xc4a003c251063e 0xb7a006c27f0c46))) (q (q (w 0x12d403d4019805e 0x20cc1398124805f 0x10e30e807a8067 0x17401e82b10da9) (w 0xb540dc81350ef6 0x20cc08a88a6809f 0x229a028c6d505be 0x14e0ce820300d6)) (q (w 0x207402ec8590f02 0x17e383807b009e 0x14f403ec2791065 0x18741018295114e) (w 0x8f4002819d015e 0xae443b852100be 0x1ec027881d0ba6 0x21643c080510e0e)))) (q (q (q (w 0x13c40e88770a42 0x227c16d870700f6 0x13e45286f50f5e 0x80c14a877700f9) (w 0xb6c0ce80af0c3a 0x178c3a286c9000a 0x146383807b0572 0x32c060811f0c4d)) (q (w 0x14440e805f85aa 0x14342e7870700f6 0x1c1c02f807a80a3 0x17c029881c80bf) (w 0x21643c08051047a 0x444581826480a3 0x14e36a82d50362 0x1c1c03d805d103a))) (q (q (w 0x1ebc452804f00a2 0x72202ec89f0dea 0x187202fc067097a 0x1ec41980050eee) (w 0xf402f407d8e0e 0x17e383807b052e 0x17c2b48aa709f5 0x115444d802104ea)) (q (w 0x21dc0ce820300fa 0xae427285cf0daa 0x1d14364873b0e22 0x144029881d1056) (w 0x8f4286870700f6 0x1ebc027805d05b6 0x13e44f88a50dea 0x582028c0ad1045))))) (q (q (q (q (w 0x155c2a38329021e 0x14441989d505fa 0x1d34002861d114e 0x2ae43a2873d0d92) (w 0x1c1c03d88590f02 0xb0c44f86f50f5e 0x14e452804f0fda 0x1b540b880c101cd)) (q (w 0x2cc16781d90dc2 0x20cc4538115103a 0x1c1c03d88590f02 0x1c1c03d805300a2) (w 0x13c46d86f50f5e 0x12340264051914a 0x2072026c6cd159a 0x2464415805380b2))) (q (q (w 0x46400a804d0ea2 0xc9415280ef0eda 0x1b24338825d1512 0xc240ad82c310b2) (w 0xc342f14015891e 0x14a026c7450eae 0x54544807d064a 0x1874453804d0d92)) (q (w 0x1ec0288203000a 0xb0c46d889f0e0e 0x56452804f0fda 0x1b2444d86431115) (w 0x27541ac87570ba2 0x1b52026c2c30bd6 0x9e41ae87d30552 0x2074167804d1066)))) (q (q (q (w 0x229c396806b0612 0x1c1c03d88590f02 0x1fb444f86f50f5e 0x229400a823d009e) (w 0xbf4026881c80a3 0x5d42968033022a 0x1cb400280b309c2 0x8f40288203114e)) (q (w 0x13c3f688db002a 0xdbc37a87af114a 0x5644f88590f02 0x16e42dd884b114d) (w 0x65c24e811b13de 0x1e04161801302ba 0x227c2a8851b0e0e 0x32c40e4013802a))) (q (q (w 0x743d785d10ba6 0x96442c878104c6 0xd43d7401d914e 0x7415c82c5103a) (w 0x227c28d80130fda 0x2d3c30e4013802a 0x8f4383807b000a 0x80a009c8a50026)) (q (w 0x4fc1564015862e 0x2c200ec2cb0522 0xce08b811d008e 0x82201ac4b300f5) (w 0x115440c404d876a 0x213a027c81f104e 0x213a028c84708a2 0x2112029c813057e)))))) (q (q (q (q (q (w 0x211202cc84108c2 0xb0c025405d8026 0x14e04580528097 0x9a01cc22b0071) (w 0x12c25f40138026 0x17e165826a804f 0x42203ec5e50c09 0x50418840818a3e)) (q (w 0x1062948040810b 0x482043c5290135 0xbfc094408b8a52 0x23e30f807a811b) (w 0x1ea04dc35d00f5 0x160c03d409d8c22 0x28e2c3807a813f 0x1ea056c35300f5))) (q (q (w 0xd8c03d40c1869a 0x36e1aa807a81b3 0x1ea06ec35700f5 0xd7c03d40df86c2) (w 0x3962c4807a81c3 0x1ea077c62100f5 0x186403d40f38972 0x3fe30a807a81f3)) (q (w 0x1ea081c61700f5 0x186c03d41058c26 0x41e2fe84c080f7 0x130a084c5fd06d9) (w 0x3f4101410f8bfa 0x406080820281fb 0x80a059c0b30405 0x12641014111863a)))) (q (q (q (w 0x4661378202822f 0xba202ac10b00a9 0xbc1e4410b850e 0x39607281050a0a) (w 0x7f40e8810105e5 0xd144274101895a 0x47610285008237 0x1eea08fc36511ad)) (q (w 0x2cc14a412188c6 0xaf415f879c8247 0x4a61638142824b 0x209c09ac11102dd) (w 0xb0416382bb109e 0x4d4591413f8376 0x4fc3dd8125066e 0x92209ac3fd0942))) (q (q (w 0x1e8409fc16f040e 0x4d43dd8125066e 0x213c09f8826824b 0x4a43fb82c10576) (w 0x1aba092c135024a 0x3cc2f288c30afa 0x6d414185af0882 0x235c24180b50106)) (q (w 0xd243cf82f70302 0x230c2be87588253 0x120c23d8abf020e 0xd441a4879f05ee) (w 0x235c09480ad0bca 0x4a43b884290882 0x6041a482b3104e 0x1b740d185028253))))) (q (q (q (q (w 0x2dc03380db0482 0x10a41cf8025010a 0x1a8c22085a70b5e 0x150424185f90e96) (w 0x408f81810fee 0xd240b5883b0bd6 0x444091402591ae 0x48e23d84a0810b)) (q (w 0xff40948085004a 0x963fb81250566 0x392094c3fd0941 0x39c2f582a70afa) (w 0x2cc07f809b1076 0x4a429c88c30656 0x41838207078e 0x9442781a7134a))) (q (q (w 0x120c46b83490fee 0x9609282b307fa 0x17404dc60b030d 0xf9425040e58166) (w 0x1f945b680e507fa 0x396012804b024a 0x4a62288983108d 0x394381847b00ba)) (q (w 0x12c3f28b6d07fa 0x1282012c125004a 0xff411c8085040e 0x48e091844081cb) (w 0x39209ac4610009 0x9609280250566 0x55c06584550129 0x2a7a04ac0250396)))) (q (q (q (w 0x28c07c4125814a 0x2b41cf815f09a2 0x9fc0bb413f8c46 0x5041c680708283) (w 0x9405582b3012a 0x1ef44ac8a0680e3 0x1c425285cd1462 0xbdc09f8141064a)) (q (w 0xacc241827f0156 0x25401281cb02ae 0x28c403a802e80e3 0x940e581570e72) (w 0xfa055c09500e2 0xfe2da81eb0852 0x4fe3da82c51091 0x1720a0c0430209))) (q (q (w 0x55c29c8141024a 0x125c54f41258396 0x50602e8141028b 0x1c4c498850f05f5) (w 0x5042b481e302e6 0x494147827500ba 0xff42a0813f0a1a 0x2ac04a80710566)) (q (w 0x940e581570b9e 0x1efc2d486fe80e3 0x1c601282b300e2 0x25640d82b90e05) (w 0x2ae021832f0239 0x69c08ec49700b1 0x24e0b48092824b 0xacc0f181b7024a)))))))) (q (q (q (q (q (q (q (w 0x941fe828f04ea 0x84a055c3fd0156 0x41407f84cf029a 0x3ac1e487fe827f) (w 0x34c220814b096e 0x9b4140805300ea 0x50615985b504fe 0x19c1e481b70a09)) (q (w 0x2bc07380bf0186 0x14c03a83e30566 0x128408840bf8e2a 0x10a405f83a1028f) (w 0x4fc0a085af09aa 0x9403882b307fa 0x26209fc0ab07ca 0x1c5405f83e3007a))) (q (q (w 0x135c02980750566 0x2ac09f86230086 0x84a03ac071004a 0x1e9204cc16d09aa) (w 0xf8a029c053138e 0x3ac05781dd0322 0xacc220814b01ce 0x26429d85b50502)) (q (w 0x49408240ab804a 0x3ae24b8344817f 0x13e02882b9009d 0x14605584cf017d) (w 0x144021811d0691 0x1440a3800c80a3 0x14601283e507fa 0x2ae06e80db00cd)))) (q (q (q (w 0x9fc31182b3007d 0x1c4028803f80a6 0x4441d04051804a 0xfc01240bf82f6) (w 0x264012403f80e2 0x13c0004099807e 0x524223805d051e 0x133c214824100ce)) (q (w 0xac03885b503c6 0x941fe80510566 0x1102027c075007e 0x13c14085af029a) (w 0xd12027c099004a 0x1d60d3805d014a 0x3e423d8095078d 0x144038804f00ea))) (q (q (w 0xa3c11c404f87fa 0xff4028803f009e 0x188c03a8042807f 0x48c08c403f807e) (w 0x24c02980d3052a 0x1c42d285a7051e 0xff429c81e30486 0xfc15985a9004a)) (q (w 0x14609180b2809f 0x24c02980d3009e 0x169c0f18243051e 0xfc2d285390b52) (w 0xff4159802500e2 0x169c2d28440804b 0xfc0a581de807f 0xa5c01e806700a2))))) (q (q (q (q (w 0x34c2d385a507fa 0x70c10b800a807f 0x14e42d283fd007e 0x20a2005c0d30b4e) (w 0x27a01fc7f901da 0x1fac38180ed019a 0xff4220847b1036 0x169c29c85a50ad2)) (q (w 0x2c0f18239002e 0xfa005c5a901a6 0x28c0f18335142a 0x5c00582430b0a) (w 0x15a401285410906 0x118417d400b8b52 0x14027c78f002f 0x2e2d2800b00a3))) (q (q (w 0x14e2d280170009 0x1c0c23d81290009 0x14c29c85a507fa 0x11ec21840718016) (w 0x34c03ac4610882 0x125c04ac0a30127 0x14e42d283fd000a 0x14e03880530b4e)) (q (w 0x38a038c24902dd 0x2c03880530002 0x2e1fe8539051e 0x1d40a78a850205) (w 0xc242fd87570d92 0x941fe85410906 0x2a7c2d385390b4a 0x143c78145060a)))) (q (q (q (w 0xff4004847b022e 0x1102004c5390b4a 0xc2441682a50642 0x169c2d2830b0606) (w 0xff42c2809280a7 0x1c62d385390b4a 0x2b2c24b85191259 0x11ec23e8053012a)) (q (w 0x941fe85410942 0x1c400585a70a72 0x14e00485a5000a 0x45c40d80ed0fd5) (w 0x15a41fe807100a6 0x2416d82cf0a72 0x14e2d280050016 0x11ec05180d30881))) (q (q (w 0xff402983c7034e 0x242d385390b4a 0xfc24b809e80a7 0xb6c029885111ae) (w 0x2c2b48009059e 0x82c03a80048013 0x15a41fe88d7007e 0xb2c2d385390b4a)) (q (w 0xfe005800905ae 0x16941fe820b00e9 0x1e82029c5a70a72 0x14c23280bd01da) (w 0xb64165836f0ad2 0xda2038c00b0012 0x1794178883b0606 0xe3c0b480a3047e)))))) (q (q (q (q (q (w 0x150424184410726 0x11ec01f85a7004a 0xb2c413811708fa 0x169400280710fee) (w 0x96005800905ae 0x11ec012820b0881 0x962d280090b4e 0x206c3f580ed00a5)) (q (w 0xff40028025078e 0xb2c29c85a50ad2 0x26005800905ae 0x142005c2d90169) (w 0xb6407240258c46 0x240824025804a 0x69a004c47b0692 0x26004803f804a))) (q (q (w 0x220c082802f0921 0x241e38539007e 0x412004c3fd0692 0x1184453403f805e) (w 0x10a405580f880a3 0x60401784410b4e 0x11843d7889b00ba 0x240218a3108aa)) (q (w 0x14e42d3809480a7 0x11440278879007e 0xff443b80430012 0x36407f405380a6) (w 0x1d631585e280e3 0x24e07c80f30e9d 0x118401284971081 0x9600280530012)))) (q (q (q (w 0x125c012862300b1 0x229a004c0530012 0x41c04e40258672 0x2422085b308f6) (w 0x2560fd82ec80a7 0x1e1c461851d1105 0xc04408409993b2 0x3cc063409d9052)) (q (w 0x2f605680fe814b 0x1372063c1810d25 0x3f417740cd8906 0x38404a40d3895a) (w 0x34e06f80d2812b 0x9f200ac0150529 0x99c0b440d98306 0x72070c3990736))) (q (q (w 0x3b404f401d815a 0x134c2d940e38ad2 0x242d940e5873a 0x3cc041400989be) (w 0x138a047c08f01f2 0xeac461405380a6 0x92418782b481db 0x3cc14d40fd85ee)) (q (w 0xe6c06e829a81ff 0x27d40b441078742 0x19a08bc0ad05a2 0x1ba06fc24501be) (w 0x76c2ce81330462 0x1a14394838701f6 0x147c31f80070d82 0x65c183855911a2))))) (q (q (q (q (w 0x8bc1c3400784a2 0xfc458406f8d92 0xd244da809f089e 0x209c305847681f7) (w 0x1564059888301f6 0x1fdc0038251032e 0x3b40688001109e 0x1fdc0038349000a)) (q (w 0x3440768001109e 0x3ee08d805c800f 0x19a08dc059000d 0x8da08ec09501a6) (w 0x4dc008808b0662 0x15a403485030346 0x4042ce81c300ce 0x19bc32a809501a6))) (q (q (w 0x1d0c41886a30d92 0x23244cb873b0e8a 0x11843be88551032 0x2cc08c8295059e) (w 0x153412f852301a2 0x46408e401181da 0x46c008823c8117 0x9ec2db4011800e)) (q (w 0x34e021808b0852 0x22c214827b0b69 0x1d344ea813b0086 0x148c071812f0e7a) (w 0x20c2045cb1f01da 0x11843be885500f2 0x22c2a080d3163e 0x2cc08c8295059e)))) (q (q (q (w 0x46c003801101da 0x441bd80068023 0x1d5c1d1401180ba 0x65c128806f0e1e) (w 0x4419e837b060e 0x3b4068811b000e 0x1dc46b800780ba 0x172003c05d000e)) (q (w 0x291400380118f1e 0x10e402e4007800e 0x2694059860b1162 0x213c0038b85000e) (w 0x2cc04d8b6c80df 0x1c037804b066e 0x12c3fb406f80ba 0x1e003806f0fca))) (q (q (w 0xec02b80730151 0x28da01dc6450e3a 0x1c240ea83f30f8a 0x1d4434287290cb6) (w 0x58c0ac81530eae 0xc2428f81e90abe 0x156412881970926 0x209c4c8834a80af)) (q (w 0x284089860b06fa 0xc241d885250d2a 0x23442ac8251032e 0xc5434286c100ae) (w 0x22c444184930002 0x1be07680f50872 0x9c27782330099 0x1b2433787091116))))))) (q (q (q (q (q (q (w 0x16ec3ab87511242 0x27240ac81530b72 0x15340f480750bf6 0x124c291846104be) (w 0x38c08240278612 0x3241f0893c809b 0x27e40268819059e 0x11842288879005e)) (q (w 0x1c0378027047a 0x136076805d01f6 0x174026807711ae 0x402b88d6809b) (w 0x15c013807680af 0x134021878701da 0x1e02e80fb000e 0xbc50f802b0eb1))) (q (q (w 0x1c5b682c30a6e 0x1941b8805d01f6 0x145402e400780ba 0x24b414a4007800e) (w 0x10dc27740278166 0xfc06f8102809b 0x1bc40334057805e 0x1ce16d81c480df)) (q (w 0x1d602e80230001 0x80402e84510f1d 0x232440c407580ea 0x124c2fd87511232) (w 0x10fc06580730612 0x1e602e84610a9a 0x20c2045c17f0f6d 0x20643be8855005a)))) (q (q (q (w 0x1e1c045805708c2 0xbc02e81cb00f2 0x2c7a016c43f0196 0x17ec3a889191192) (w 0x153403983090926 0x17401680430f0e 0x1d421f80cb0002 0xae01580a4805b)) (q (w 0x174000802d00ed 0xb6076800701f6 0xb402e80170021 0x2cc00a88308023) (w 0x8e0118536802b 0xb649085c114f1 0x1ce19f8ad10dd9 0x28403940758166))) (q (q (w 0x1d443778709087a 0x1ce03a84930abe 0x1cc016856900f5 0x15644fc82590a3a) (w 0xb601783b1060e 0x28c04f802b06cd 0x22c01f810300ae 0xbc0168787164e)) (q (w 0xb6c441843f0196 0x1c07d80ed11ae 0xae02e80110046 0x215408a806b0029) (w 0x32c28d88190efa 0x1c01182db087e 0x5607680fb08c2 0x17ac3ab850d0a89))))) (q (q (q (q (w 0x21544188063022a 0x15c18388190efa 0x543c380430116 0xbc07d80ed08c2) (w 0x1c011843f0196 0x4402e802b00ee 0x1eea003c05d009e 0x6b43c740018002)) (q (w 0x4600380ef000a 0x13d200ac0c1069d 0x8e3a88709027a 0x5441d85eb0bf2) (w 0x1564185818101ea 0x3b400087bb032e 0x56249800701de 0x5a41ce80ff0205))) (q (q (w 0x92407780c1012a 0x229443880148057 0x4600887f711ae 0x298200ac2490039) (w 0x87c0858009006a 0x22dc05f402d8852 0xfe07780dd0536 0x28ec01f88b701c1)) (q (w 0xfe008800701de 0x22c021c02f00a5 0x3bc06e80ab0852 0xb64083404f8302) (w 0x14e12480ef0302 0xe7406e802d0155 0x2982016c1b501de 0x39401a8287050a)))) (q (q (q (w 0xb40b480db01f2 0xd643dc80e3036a 0x1e742e980ef057a 0x14c3d183030bd6) (w 0x3b401f82490056 0x1ef2015c011000e 0xae003802b00a6 0x22016c1ad000d)) (q (w 0x38c214874f0086 0xb43d180870f72 0x3bc06080dd0156 0x1c0bd80ed0ab2) (w 0x1524150803a8013 0x19bc498854303b6 0x1d1439e84870e56 0x15644f7840d0ca2))) (q (q (w 0x24a01ac1970a46 0x26d401a87b901c6 0x1184088839d048e 0x15642e980ef0f5e) (w 0x1e9c0bd8197057a 0x440038009005a 0x79a004c0ed0056 0x142498461081a)) (q (w 0xd615e819701de 0xee06e874f009d 0x3b40088035000d 0x260a180090056) (w 0x229c00480770021 0x14c00340098012 0xac00a87a08057 0x56004800701de)))))) (q (q (q (q (q (w 0x11c02480b10995 0x2c642e484e709d2 0xec41282550636 0x2a043ba8815035a) (w 0x304056809d1022 0x15640048007064a 0xae0768015032e 0x3bc40f84510009)) (q (w 0x15a407c802f017a 0x95410e87290b3a 0xd6291855901de 0x23c07985ad018d) (w 0x209416c800b0106 0x314041823c8017 0xd400582d3141e 0x44076802b005a))) (q (q (w 0x50c00380150012 0x16c0178a208017 0x11c02283d501f2 0x238c3a981d70ad2) (w 0x183c02086851242 0x1e8c0cf821d0bd6 0x17c148811105ee 0x15640778255003a)) (q (w 0xae05681970a46 0x27c2d6801f0af9 0xe7c3a780f301f2 0x28c038401f81de) (w 0x1e8c2f5801f02d2 0xb2c00e805f05ee 0x1e84056802b0f72 0x3bc076800b0f3a)))) (q (q (q (w 0x540048011000e 0x260088a31004a 0x1e341cf82dd0f75 0x3bc05681170017) (w 0x5616e80ce8023 0x4405581830f76 0x1c004802f01e6 0x2c0c087ba8023)) (q (w 0x2400380ef0022 0xbc22b400b81e6 0x92406c400b8016 0x3743c680be8023) (w 0x560c18014803b 0x3743c6803d04ad 0x7e00380090156 0x1eea015c0ef017d))) (q (q (w 0x35c00d401f803e 0x4341da862f0336 0x7bc2c6808d0c9e 0xb9c0a881f103e6) (w 0x1ac404b867105ca 0x17e43a587570eaa 0xa2c2f580a70926 0xac12488a50ab2)) (q (w 0x3bc16b80d905ee 0x72c0c7879110d2 0x63200dc0691076 0xb9c0f7803901e2) (w 0x6c00f402b85ca 0x30406e80ab0f1a 0x240768007064a 0x2c07781028037))))) (q (q (q (q (w 0x22005c01b000e 0x7400dc00705ae 0x7600380ef0012 0x3bc004801b0021) (w 0x1ce2008c0070156 0x2b4005802f002a 0x5600380ab0012 0x19542cd85690209)) (q (w 0x120c20985fb0ea6 0x3bc28d80890882 0x1c05581830016 0xc2c0768559002a) (w 0x1e1a008c01d0022 0x60c00a80110f6e 0x4600380ef0156 0x1ca43a680cd01f9))) (q (q (w 0x3cc07c856903ea 0xe7c1cd82470f1a 0x44004800701de 0x56076800b0a36) (w 0x3bc0178a210009 0xb8c00a81030302 0x2400380ef05ae 0x1ce200ac0110016)) (q (w 0x2d405180f9005e 0x1e1c13f801b02be 0x2400380ef002a 0x1e01280110016) (w 0x444013400996e6 0x117443b400b86de 0x1c23380070012 0xc40e40078012)))) (q (q (q (w 0xac15140098fda 0xc1c03040118516 0x5600380ed0096 0x1a00dc0eb000d) (w 0x5402c401d824a 0x39c06186ec802b 0x1f3c23b801f966e 0x83c3a887090a1e)) (q (w 0x1c07685590926 0x5ac08f82d90302 0x3408880250c46 0x364528b511106) (w 0x15642498023041d 0x65c0b5811f000e 0x943fb80f501da 0xb64311800d010a))) (q (q (w 0x743dd88a516a2 0x1434026864c801b 0x3dc074842b09ca 0xb9c09c822d03e6) (w 0x20c440c828b039a 0x17942ac8b5108c2 0x1f43a887090d62 0x253c3a5891f13c6)) (q (w 0x173407680250616 0xaac1928005000e 0x2fc1ad81cb0006 0x2d4416b862304fe) (w 0x32011c00d003a 0x188c002802313fe 0xca011cb51003a 0x10ec09c822d02ca))))))))) (q (q (q (q (q (q (w 0x64c27a89d1076a 0x65c29182530a92 0x1df442a88310fd2 0x15645a8849308c2) (w 0x1d2c48f86b10b9a 0x1c243ab865b0ce2 0x1c185894f0ea2 0x21400280ed004a)) (q (w 0x188c1b7816b05b2 0x8c0068b51003a 0x8c09a87aa8047 0x2d4400e8623001a) (w 0x8e4528065001b 0x12541d782b70bf1 0x345188022804b 0xb5c427400d8f0e))) (q (q (w 0x682011c0070176 0x5e40ca819b04b6 0x139457d820d107e 0x3b4332874b123e) (w 0x1c2ec85e5001a 0x213c00581208057 0x220c45280070176 0xa540e6858a805b)) (q (w 0x10f40c880a103da 0x1ac437787090366 0x1d2c3a88181003e 0x25ec01587bb1162) (w 0xc2c2498463089e 0x1fdc0c78023005a 0x21a405d884f0aa2 0x235c003845b0f22)))) (q (q (q (w 0x3b40068883114a 0x8e25284da803f 0xb62ec834313c5 0x1f9c033807f0255) (w 0xd1c35581c1072e 0xb441382cb1622 0x15b434c812d0046 0x121c209841b0ad2)) (q (w 0x19a404089050906 0x1cac0bd8a390be6 0xbdc185891f0ea2 0xb2438287091076) (w 0x65c12a87c5001e 0x179422d801f0172 0x3b42a888a511ae 0x21a400380bb109e))) (q (q (w 0x342c880990f22 0x15d4125400f9106 0xb1c2328028803f 0x276400f80ec8047) (w 0x34003800f0b22 0x2214028800e803f 0x117408780048053 0x1cbc11483ca805b)) (q (w 0x1e34037402f90f2 0x73441880210666 0xbc0d9819103da 0x1d2c22886b110f2) (w 0x3407686650056 0x1c01485e5001e 0x60440c88550efa 0x9a010c00305b2))))) (q (q (q (q (w 0x21dc01082f70616 0x3c014802d06de 0x74003800d0b22 0x3c51887ab0fd2) (w 0x2a6412d80108043 0x112407b828d016e 0xa2c25284cb0272 0x842e689990676)) (q (w 0x1d2c48f86b10d46 0x27643a88709006e 0x195400f85510b22 0x3400786650ea6) (w 0x3b400380290bca 0x2e00587ae8023 0x13944e183cf0c61 0xa4006800701da))) (q (q (w 0x1d44384874b0e22 0xe5c47b8730803f 0x4c41983330f1a 0x1794332801f0022) (w 0x2c004878105ae 0xa401687af0302 0x1c006859101da 0x11b423084551136)) (q (w 0xc2c00e8021001e 0x7423684610016 0x2600780290042 0x8400484610fd9) (w 0x72c00a4009801e 0x3c4ec80290012 0x352005c00d0b22 0x104437486470cfe)))) (q (q (q (w 0x1b402384e90aea 0x29b4537868507de 0x8741138b1914c6 0x16444ec85510616) (w 0x9540cb80290bca 0x3400380090172 0x2a008c0ed001e 0x1c24595400b835a)) (q (w 0x1994531875107a2 0x344005830b0022 0xb400481970bca 0x3b400789d90052) (w 0x2e003800d0b22 0x8c3d784610f56 0x1734076802d0016 0x342c8800f000e))) (q (q (w 0xc40e840098012 0x9dc02a400b8012 0x6ac00582210436 0x3b2005c00903fa) (w 0x422006c0070bd2 0x20fc19982df15a2 0xc14e83cb064a 0x1c3f488790122)) (q (w 0x247c00482490302 0x15342f984610e96 0x1dc2f2849308a2 0x2411c823d01da) (w 0x2512007c007003a 0x21e4064860b077e 0x1d2c00380ed1032 0x342f982bd08c2)))))) (q (q (q (q (w 0x179424984510a9a 0x8f44ec800f00ee 0x3b4004823905b2 0x3600b801d000e) (w 0x3e00482490031 0x3c08483330a65 0xc14e86d515a2 0x28c43d781810122)) (q (w 0x1c00282490c46 0x343f6801d0012 0x2c1ee81d08007 0xb6414a80af0daa) (w 0xd641818833148a 0x2412480ed0b9a 0x229c2f286231146 0x1c006801d000a))) (q (q (w 0x1a440fb81268017 0x78428886e301e2 0x1a413b8397064a 0x3e00389710012) (w 0x15c457181cf15ad 0x3a008c00701da 0x4e18184950912 0x12ac149819913a1)) (q (w 0x1794076800f065a 0x278c03489710606 0x9dc1cb832503c2 0x3e00980070012) (w 0x9420a81d31395 0x44357800f10ee 0x1c4448f87090326 0xa643a587510d62)))) (q (q (w 0x60409888330606 0xb1c15e87af103a 0x1cb42f2800b0566 0x92431188a71146) (w 0x1c2e68009000a 0x3442c8781003a 0xe07680030a46 0x1600d8a45035a)) (q (w 0xc00281ad00b9 0x1e2c0004003948a 0xc45280030012 0x16a2) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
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
  intro h44 h64 h66 h82 h90 h100 h113 h116 h122
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u114 := (R u122 (R u121 (R u90 Z2981 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2273351 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4005 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1060,Z1957,Z3231⟩,⟨⟨(R u71 Z364 71),(R Z4110 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1227,(R (R Z2325 u105 105) u125 125),Z3505⟩,⟨Z635,Z1509,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3762⟩,⟨Z803,(R Z1629 u64 64),Z2834,(R Z3921 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4044 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1127 u82 82),Z2033,Z3300⟩,⟨⟨Z440,(R Z4135 u106 106),Z440,Z440⟩,Z1366,(R (R Z2380 u106 106) u126 126),Z3550⟩,⟨Z689,(R u90 Z1543 90),Z2661,Z3823⟩,⟨Z922,Z1658,(R Z2884 u64 64),Z3943⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),(R Z4067 u100 100),(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,(R u71 Z1172 71),Z2188,Z3337⟩,⟨⟨Z522,(R Z4154 u114 114),Z522,Z522⟩,Z1411,Z2434,Z3615⟩,⟨(R u71 Z739 71),Z1571,Z2753,Z3861⟩,⟨Z961,(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),(R u57 Z2923 57),Z3961⟩⟩,⟨⟨⟨(R u71 Z327 71),(R Z4091 u114 114),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1202,(R u44 Z2237 44),Z3425⟩,⟨Z577,Z1447,(R Z2486 u108 108),Z3668⟩,⟨Z778,Z1595,Z2783,Z3884⟩,⟨(R Z1017 u82 82),(R u101 Z1898 101),(R u44 Z3072 44),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4012,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1080,(R u37 (R u7 Z1974 7) 37),(R Z3235 u64 64)⟩,⟨⟨(R u71 Z369 71),(R Z4114 u106 106),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1233,Z2339,Z3512⟩,⟨(R Z647 u69 69),Z1516,(R (R Z2646 u113 113) u123 123),Z3778⟩,⟨(R u1 Z817 1),Z1633,Z2843,(R Z3927 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4048 u126 126),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1139 7),Z2057,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨Z455,(R Z4139 u106 106),Z455,Z455⟩,(R Z1388 u89 89),Z2394,Z3577⟩,⟨Z703,Z1555,Z2665,Z3827⟩,⟨Z938,(R u37 (R u1 Z1678 1) 37),Z2889,Z3947⟩⟩,⟨⟨⟨Z267,(R Z4073 u114 114),Z267,Z267⟩,Z1184,(R (R (R Z2219 u105 105) u108 108) u123 123),Z3372⟩,⟨⟨Z529,Z4158,Z529,Z529⟩,(R Z1418 u26 26),(R u44 Z2448 44),Z3619⟩,⟨(R u71 Z748 71),Z1581,Z2760,Z3868⟩,⟨Z969,(R Z1813 u100 100),(R u57 Z2927 57),Z3967⟩⟩,⟨⟨⟨Z334,(R Z4097 u124 124),Z334,Z334⟩,Z1212,(R u44 Z2241 44),Z3443⟩,⟨(R Z596 u108 108),Z1471,(R u57 Z2497 57),Z3691⟩,⟨Z787,Z1603,Z2806,Z3896⟩,⟨(R Z1021 u116 116),Z1905,(R u57 Z3111 57),(R Z3987 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4034,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1102,(R u101 (R u71 Z2000 71) 101),Z3257⟩,⟨⟨(R u1 Z398 1),Z4124,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u57 Z1253 57),Z2346,Z3525⟩,⟨Z661,Z1528,Z2651,Z3784⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z1641,Z2859,(R Z3933 u124 124)⟩⟩,⟨⟨⟨Z153,(R Z4053 u100 100),Z153,Z153⟩,(R u7 Z1148 7),(R u57 Z2074 57),Z3321⟩,⟨⟨(R u90 Z472 90),(R Z4144 u124 124),(R u90 Z472 90),(R u90 Z472 90)⟩,(R (R Z1393 u89 89) u123 123),Z2409,Z3589⟩,⟨(R u7 Z710 7),Z1559,(R u37 Z2710 37),Z3833⟩,⟨Z945,Z1726,(R Z2907 u116 116),Z3952⟩⟩,⟨⟨⟨Z289,(R Z4077 u126 126),Z289,Z289⟩,Z1193,(R u44 Z2226 44),Z3385⟩,⟨⟨Z546,(R Z4162 u124 124),Z546,Z546⟩,Z1425,Z2465,Z3635⟩,⟨Z759,Z1585,Z2766,Z3876⟩,⟨Z977,(R u44 Z1829 44),(R u57 Z3002 57),Z3973⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4102,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1219,(R u37 Z2278 37),Z3458⟩,⟨Z602,(R Z1497 u125 125),(R Z2563 u58 58),Z3713⟩,⟨Z795,Z1607,Z2811,Z3900⟩,⟨Z1028,(R u37 Z1910 37),(R u57 Z3118 57),(R Z3993 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4038 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1123 u82 82),Z2028,(R Z3262 u123 123)⟩,⟨⟨(R u65 Z415 65),(R Z4129 u126 126),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1362,Z2359,Z3534⟩,⟨Z676,Z1534,Z2656,Z3801⟩,⟨Z880,Z1654,Z2872,Z3938⟩⟩,⟨⟨⟨Z161,Z4061,Z161,Z161⟩,(R u71 Z1165 71),(R u44 Z2128 44),Z3327⟩,⟨⟨Z496,Z4149,Z496,Z496⟩,Z1401,Z2418,Z3601⟩,⟨(R u7 Z720 7),Z1564,(R u101 Z2729 101),Z3854⟩,⟨Z952,Z1731,(R u57 Z2919 57),Z3956⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4085 u106 106),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1197,(R u44 Z2233 44),Z3397⟩,⟨⟨Z567,(R Z4166 u124 124),Z567,Z567⟩,(R u90 Z1432 90),(R Z2482 u108 108),Z3661⟩,⟨Z772,Z1590,Z2771,Z3880⟩,⟨Z995,(R u37 Z1885 37),(R u57 Z3012 57),(R Z3977 u124 124)⟩⟩,⟨⟨⟨Z360,(R Z4106 u100 100),Z360,Z360⟩,Z1223,Z2299,Z3473⟩,⟨(R Z621 u5 5),Z1502,Z2615,Z3754⟩,⟨Z799,Z1612,Z2824,Z3908⟩,⟨(R Z1049 u5 5),(R u101 Z1934 101),(R Z3183 u58 58),(R Z3997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4008 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1072 u69 69),(R u37 (R u7 Z1962 7) 37),(R Z3232 u64 64)⟩,⟨⟨(R u71 Z365 71),(R (R Z4111 u100 100) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1228,Z2329,Z3506⟩,⟨Z637,Z1510,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3763⟩,⟨Z804,(R Z1630 u64 64),Z2837,(R Z3922 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4045,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1128 u82 82),Z2034,Z3310⟩,⟨⟨Z444,(R Z4136 u106 106),Z444,Z444⟩,Z1367,(R (R Z2381 u106 106) u126 126),Z3572⟩,⟨Z699,(R Z1550 u126 126),Z2662,Z3824⟩,⟨Z926,(R u37 (R u1 Z1666 1) 37),(R Z2885 u64 64),Z3944⟩⟩,⟨⟨⟨Z247,Z4069,Z247,Z247⟩,(R u71 Z1174 71),Z2214,Z3339⟩,⟨⟨Z523,(R (R Z4155 u114 114) u124 124),Z523,Z523⟩,Z1412,Z2435,Z3616⟩,⟨(R u71 Z742 71),Z1572,Z2754,Z3862⟩,⟨Z964,Z1765,(R u57 Z2924 57),Z3963⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z4092 u114 114),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1205,(R u44 Z2238 44),Z3427⟩,⟨Z593,Z1468,(R Z2487 u108 108),Z3670⟩,⟨Z780,Z1597,Z2795,Z3885⟩,⟨(R (R Z1018 u82 82) u116 116),(R u101 Z1899 101),(R (R Z3074 u58 58) u64 64),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4013,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1089,(R u101 (R u71 Z1988 71) 101),(R Z3236 u64 64)⟩,⟨⟨(R u71 Z370 71),(R Z4115 u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u57 Z1248 57),Z2341,Z3515⟩,⟨Z652,Z1520,Z2648,Z3780⟩,⟨(R u1 Z823 1),Z1634,Z2850,(R Z3928 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4049,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1141 7),(R Z2060 u100 100),Z3317⟩,⟨⟨Z458,(R Z4141 u114 114),Z458,Z458⟩,(R (R Z1389 u89 89) u123 123),Z2398,Z3579⟩,⟨Z704,Z1556,Z2667,Z3828⟩,⟨Z940,(R u101 (R u65 Z1692 65) 101),Z2894,(R Z3948 u100 100)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4074,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1186,(R (R (R Z2220 u105 105) u108 108) u123 123),Z3380⟩,⟨⟨Z535,(R Z4159 u124 124),Z535,Z535⟩,(R u90 Z1421 90),Z2450,Z3620⟩,⟨(R u71 Z749 71),Z1582,Z2762,Z3873⟩,⟨Z970,(R Z1814 u100 100),(R (R u57 Z2929 57) u58 58),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z4098 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1213,(R u44 Z2242 44),Z3446⟩,⟨(R Z597 u108 108),Z1487,(R u57 Z2499 57),Z3696⟩,⟨Z790,Z1604,Z2807,Z3897⟩,⟨(R (R Z1022 u82 82) u116 116),(R u37 Z1906 37),(R u57 Z3112 57),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1104,Z2011,(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R u1 Z402 1),(R Z4126 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u57 Z1254 57),Z2348,Z3528⟩,⟨Z663,Z1529,Z2652,Z3786⟩,⟨Z868,Z1644,Z2860,(R Z3934 u124 124)⟩⟩,⟨⟨⟨Z154,(R Z4056 u106 106),Z154,Z154⟩,(R u7 Z1149 7),Z2086,Z3322⟩,⟨⟨(R u90 Z478 90),(R Z4145 u126 126),(R u90 Z478 90),(R u90 Z478 90)⟩,Z1394,Z2411,Z3591⟩,⟨(R u7 Z713 7),Z1560,(R u37 Z2712 37),Z3835⟩,⟨Z947,Z1728,Z2909,Z3953⟩⟩,⟨⟨⟨Z293,Z4078,Z293,Z293⟩,Z1194,(R u44 Z2229 44),Z3386⟩,⟨⟨Z551,(R Z4163 u126 126),Z551,Z551⟩,Z1426,Z2470,Z3639⟩,⟨Z761,Z1586,Z2767,Z3877⟩,⟨Z981,Z1831,(R u57 Z3003 57),(R Z3974 u114 114)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4103 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1220,(R u37 Z2285 37),Z3469⟩,⟨Z605,(R (R Z1498 u89 89) u125 125),(R Z2565 u58 58),Z3733⟩,⟨Z796,Z1608,Z2813,Z3901⟩,⟨Z1032,(R u37 Z1912 37),(R (R Z3179 u58 58) u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨Z61,Z4040,Z61,Z61⟩,(R Z1124 u82 82),Z2030,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u65 Z418 65),(R Z4132 u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1363,Z2370,Z3545⟩,⟨Z677,(R u90 Z1537 90),Z2658,Z3816⟩,⟨Z883,Z1655,(R Z2880 u64 64),Z3939⟩⟩,⟨⟨⟨Z163,(R Z4062 u124 124),Z163,Z163⟩,(R u71 Z1167 71),(R u44 Z2132 44),Z3328⟩,⟨⟨Z509,(R Z4150 u124 124),Z509,Z509⟩,Z1402,Z2420,Z3610⟩,⟨(R u7 Z723 7),Z1566,(R u101 Z2736 101),Z3858⟩,⟨Z954,Z1732,(R u57 Z2920 57),(R Z3957 u124 124)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),(R Z4086 u106 106),(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1198,(R u44 Z2234 44),Z3401⟩,⟨⟨Z573,(R Z4167 u126 126),Z573,Z573⟩,(R u90 Z1434 90),(R Z2483 u108 108),Z3663⟩,⟨Z774,Z1591,Z2772,Z3881⟩,⟨Z996,(R u37 (R Z1888 u5 5) 37),(R u57 Z3013 57),(R Z3978 u126 126)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z4107 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1224,(R u101 Z2304 101),Z3495⟩,⟨(R Z625 u5 5),Z1503,Z2616,Z3755⟩,⟨Z800,Z1617,Z2829,Z3910⟩,⟨Z1051,(R u101 Z1935 101),(R (R Z3184 u58 58) u64 64),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1075 u69 69),(R u37 (R u7 Z1971 7) 37),(R Z3233 u64 64)⟩,⟨⟨(R u71 Z366 71),(R (R Z4112 u100 100) u126 126),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1231,Z2332,Z3509⟩,⟨Z641,Z1514,(R (R Z2643 u113 113) u116 116),Z3775⟩,⟨Z811,(R Z1631 u64 64),Z2839,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4046,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1132 7),Z2051,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨Z447,(R (R Z4137 u106 106) u124 124),Z447,Z447⟩,Z1372,Z2382,Z3574⟩,⟨Z701,Z1553,Z2663,Z3825⟩,⟨Z932,(R u37 (R u1 Z1672 1) 37),Z2887,Z3945⟩⟩,⟨⟨⟨Z261,(R Z4070 u106 106),Z261,Z261⟩,(R u71 Z1175 71),(R (R (R Z2217 u105 105) u108 108) u123 123),Z3352⟩,⟨⟨Z525,(R (R Z4156 u114 114) u126 126),Z525,Z525⟩,Z1413,(R u44 Z2436 44),Z3617⟩,⟨(R u71 Z745 71),Z1579,Z2755,Z3864⟩,⟨Z966,Z1773,(R u57 Z2925 57),Z3964⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4095,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1209,(R u44 Z2239 44),Z3439⟩,⟨(R Z594 u108 108),Z1469,(R u57 Z2490 57),Z3689⟩,⟨Z783,Z1598,(R (R Z2800 u114 114) u126 126),Z3886⟩,⟨(R (R Z1019 u82 82) u116 116),(R u101 Z1901 101),(R u57 Z3106 57),Z3984⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4014 u124 124),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z1098,(R u101 (R u71 Z1997 71) 101),Z3245⟩,⟨⟨Z386,Z4118,Z386,Z386⟩,(R u57 Z1250 57),Z2343,Z3519⟩,⟨Z654,(R Z1525 u26 26),Z2649,Z3782⟩,⟨(R u1 Z827 1),Z1635,Z2855,Z3931⟩⟩,⟨⟨⟨Z141,Z4050,Z141,Z141⟩,(R u7 Z1145 7),(R u57 Z2067 57),Z3318⟩,⟨⟨Z467,Z4142,Z467,Z467⟩,(R (R Z1390 u89 89) u123 123),Z2401,Z3585⟩,⟨Z705,Z1557,Z2700,Z3829⟩,⟨Z943,(R u101 (R u65 Z1698 65) 101),Z2895,Z3949⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4075,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1187,(R u44 Z2224 44),Z3382⟩,⟨⟨Z538,(R Z4160 u126 126),Z538,Z538⟩,(R u90 Z1422 90),(R Z2459 u64 64),Z3632⟩,⟨(R u71 Z751 71),Z1583,Z2764,Z3874⟩,⟨Z971,Z1819,(R u57 Z3000 57),(R Z3971 u106 106)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4099 u126 126),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1215,(R u44 Z2243 44),Z3449⟩,⟨(R Z598 u108 108),(R (R Z1495 u89 89) u125 125),Z2542,Z3706⟩,⟨Z791,Z1605,Z2808,Z3898⟩,⟨Z1023,(R u37 Z1907 37),(R u57 Z3116 57),(R Z3990 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4036,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1105,Z2023,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R u1 Z404 1),(R Z4127 u124 124),(R u1 Z404 1),(R u1 Z404 1)⟩,(R u90 (R (R Z1335 u82 82) u89 89) 90),Z2349,Z3530⟩,⟨Z673,(R u90 Z1531 90),Z2654,Z3787⟩,⟨Z871,Z1649,Z2863,(R Z3935 u126 126)⟩⟩,⟨⟨⟨Z155,Z4057,Z155,Z155⟩,(R u71 Z1161 71),(R u44 Z2118 44),Z3324⟩,⟨⟨(R (R Z488 u66 66) u106 106),Z4146,(R (R Z488 u66 66) u106 106),(R (R Z488 u66 66) u106 106)⟩,Z1399,Z2414,Z3593⟩,⟨(R u7 Z714 7),Z1562,(R u37 Z2716 37),Z3837⟩,⟨Z948,Z1729,(R Z2910 u116 116),(R Z3954 u114 114)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z4079 u100 100),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1195,(R u44 Z2231 44),Z3388⟩,⟨⟨(R u44 Z553 44),Z4164,(R u44 Z553 44),(R u44 Z553 44)⟩,Z1428,Z2476,Z3645⟩,⟨Z768,Z1588,Z2768,Z3878⟩,⟨Z992,(R u44 Z1836 44),(R u57 Z3010 57),Z3975⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4104 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1221,(R u37 Z2291 37),Z3470⟩,⟨Z606,(R (R Z1499 u89 89) u125 125),(R Z2567 u58 58),Z3742⟩,⟨Z797,Z1609,Z2815,Z3905⟩,⟨(R Z1044 u5 5),(R u37 Z1913 37),(R (R Z3180 u58 58) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4041 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1125 u82 82),Z2031,Z3298⟩,⟨⟨(R u65 Z424 65),(R Z4133 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1364,(R (R Z2376 u106 106) u126 126),Z3547⟩,⟨Z678,(R u90 Z1538 90),Z2659,Z3820⟩,⟨(R Z885 u26 26),Z1656,(R Z2881 u64 64),Z3940⟩⟩,⟨⟨⟨Z184,(R Z4063 u126 126),Z184,Z184⟩,(R u71 Z1169 71),(R Z2142 u58 58),Z3335⟩,⟨⟨Z515,Z4152,Z515,Z515⟩,Z1403,Z2427,Z3613⟩,⟨(R u71 Z733 71),Z1568,(R u101 Z2742 101),Z3859⟩,⟨Z956,Z1734,(R u57 Z2921 57),(R Z3958 u126 126)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4088,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1199,(R u44 Z2235 44),Z3422⟩,⟨Z574,Z1437,(R Z2484 u108 108),Z3665⟩,⟨Z775,Z1592,Z2776,Z3882⟩,⟨Z1002,(R u101 Z1891 101),(R u57 Z3014 57),Z3979⟩⟩,⟨⟨⟨(R u71 Z362 71),(R (R Z4108 u100 100) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1225,(R u101 Z2311 101),Z3500⟩,⟨Z628,Z1504,Z2618,Z3756⟩,⟨Z801,Z1627,Z2832,(R Z3915 u100 100)⟩,⟨Z1054,(R u101 Z1939 101),Z3211,Z4000⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R Z4011 u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u37 (R u7 Z1973 7) 37),(R Z3234 u64 64)⟩,⟨⟨(R u71 Z368 71),(R Z4113 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1232,Z2335,Z3510⟩,⟨Z644,Z1515,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3776⟩,⟨(R u1 Z814 1),(R Z1632 u64 64),Z2841,Z3925⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4047 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1135 7),Z2053,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨Z453,(R (R Z4138 u106 106) u126 126),Z453,Z453⟩,Z1384,Z2392,Z3575⟩,⟨Z702,Z1554,Z2664,Z3826⟩,⟨Z935,(R u37 (R u1 Z1677 1) 37),Z2888,Z3946⟩⟩,⟨⟨⟨Z264,Z4071,Z264,Z264⟩,Z1182,(R (R Z2218 u105 105) u108 108),Z3353⟩,⟨⟨Z526,(R Z4157 u114 114),Z526,Z526⟩,Z1414,(R u44 Z2440 44),Z3618⟩,⟨(R u71 Z746 71),Z1580,Z2758,Z3866⟩,⟨Z968,Z1787,(R u57 Z2926 57),Z3966⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4096,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1210,(R u44 Z2240 44),Z3441⟩,⟨(R Z595 u108 108),Z1470,(R u57 Z2493 57),Z3690⟩,⟨Z785,Z1600,(R (R Z2804 u114 114) u126 126),Z3895⟩,⟨(R (R Z1020 u82 82) u116 116),(R u101 (R Z1904 u69 69) 101),(R u57 Z3110 57),Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4015 u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1099,(R u101 (R u71 Z1999 71) 101),Z3247⟩,⟨⟨Z387,(R Z4120 u114 114),Z387,Z387⟩,(R u57 Z1251 57),Z2345,Z3524⟩,⟨Z656,(R u90 Z1527 90),Z2650,Z3783⟩,⟨(R u65 Z849 65),Z1638,Z2856,Z3932⟩⟩,⟨⟨⟨Z152,Z4052,Z152,Z152⟩,(R u7 Z1146 7),(R u57 Z2070 57),Z3319⟩,⟨⟨(R u90 Z469 90),Z4143,(R u90 Z469 90),(R u90 Z469 90)⟩,(R (R Z1391 u89 89) u123 123),Z2404,Z3586⟩,⟨(R u7 Z707 7),Z1558,(R u37 Z2703 37),Z3830⟩,⟨Z944,Z1724,Z2901,(R Z3951 u106 106)⟩⟩,⟨⟨⟨Z287,(R Z4076 u124 124),Z287,Z287⟩,Z1191,(R u44 Z2225 44),Z3384⟩,⟨⟨Z545,Z4161,Z545,Z545⟩,(R u90 Z1423 90),Z2463,Z3633⟩,⟨Z758,Z1584,Z2765,Z3875⟩,⟨Z972,(R u44 Z1820 44),(R u57 Z3001 57),Z3972⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4100 u126 126),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1217,Z2276,Z3452⟩,⟨Z599,(R (R Z1496 u89 89) u125 125),(R Z2562 u58 58),Z3710⟩,⟨Z794,Z1606,Z2810,Z3899⟩,⟨Z1025,(R u37 Z1909 37),(R u57 Z3117 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4037,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1110,Z2025,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z410,(R Z4128 u126 126),Z410,Z410⟩,Z1341,Z2351,Z3531⟩,⟨Z675,(R u90 Z1532 90),Z2655,Z3789⟩,⟨Z877,Z1653,Z2866,(R Z3936 u126 126)⟩⟩,⟨⟨⟨Z158,(R Z4059 u114 114),Z158,Z158⟩,(R u71 Z1163 71),(R u44 Z2119 44),Z3325⟩,⟨⟨Z493,Z4148,Z493,Z493⟩,Z1400,Z2415,Z3596⟩,⟨(R u7 Z716 7),Z1563,Z2722,Z3841⟩,⟨Z950,Z1730,(R Z2911 u116 116),Z3955⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4080 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1196,(R u44 Z2232 44),Z3390⟩,⟨⟨(R u44 Z564 44),(R (R Z4165 u124 124) u126 126),(R u44 Z564 44),(R u44 Z564 44)⟩,(R u90 Z1431 90),Z2477,Z3651⟩,⟨Z770,Z1589,Z2770,Z3879⟩,⟨Z993,(R u37 Z1882 37),(R u57 Z3011 57),Z3976⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z4105 u100 100) u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1222,(R u37 Z2294 37),Z3472⟩,⟨Z609,Z1500,Z2594,Z3746⟩,⟨Z798,Z1611,Z2817,Z3906⟩,⟨(R Z1046 u5 5),(R u101 Z1933 101),(R (R Z3181 u58 58) u64 64),(R Z3996 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4042,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1126,Z2032,Z3299⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z4134 u106 106) u114 114),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1365,(R (R Z2378 u106 106) u126 126),Z3548⟩,⟨Z685,Z1540,Z2660,Z3821⟩,⟨Z917,Z1657,Z2882,Z3941⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4066,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R u71 Z1171 71),Z2170,Z3336⟩,⟨⟨Z520,(R Z4153 u114 114),Z520,Z520⟩,Z1404,Z2432,Z3614⟩,⟨(R u71 Z736 71),Z1569,(R (R Z2748 u113 113) u125 125),Z3860⟩,⟨Z958,Z1735,(R u57 Z2922 57),Z3960⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4089,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1200,(R u44 Z2236 44),Z3424⟩,⟨Z575,(R Z1445 u124 124),Z2485,Z3666⟩,⟨Z777,Z1594,Z2777,Z3883⟩,⟨Z1004,(R u101 Z1892 101),(R u57 Z3015 57),Z3980⟩⟩,⟨⟨⟨(R u71 Z363 71),(R Z4109 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,Z1226,(R u101 Z2317 101),Z3501⟩,⟨Z631,Z1508,Z2619,Z3757⟩,⟨Z802,(R Z1628 u64 64),Z2833,(R Z3916 u100 100)⟩,⟨Z1058,(R u101 Z1941 101),Z3225,Z4001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
