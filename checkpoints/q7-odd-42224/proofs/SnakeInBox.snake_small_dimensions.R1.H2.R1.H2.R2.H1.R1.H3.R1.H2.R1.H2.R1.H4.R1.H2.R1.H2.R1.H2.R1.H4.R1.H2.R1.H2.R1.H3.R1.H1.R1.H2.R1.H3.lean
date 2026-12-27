import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s2462517 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 17046683715) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 136902151184553) (lf 17114603743) (lf 141304224751841)) (node (lf 15944596496403) (lf 1613893) (lf 66527500754985) (lf 3440961)) (node (lf 24741763391493) (lf 14832738501) (lf 139104396091627) (lf 3219847)) (node (lf 8707655931444491223180) (lf 48933972287513) (lf 1024085) (lf 11274936360))) (node (node (node (lf 11074183301) (lf 15301640271) (lf 11074183301) (lf 11074183301)) (lf 2072769) (lf 9445746396616225063072) (lf 3227907)) (node (lf 32437539397651) (lf 125907840311429) (lf 136905372803303) (lf 3195211)) (node (lf 15369347237) (lf 62128917192781) (lf 69826572574827) (lf 14227767303)) (node (lf 35737416605737) (lf 1117015867454554312) (lf 17114816747) (lf 116559775957036))) (node (node (node (lf 92368641532036) (lf 138552693194836) (lf 92368641532036) (lf 92368641532036)) (lf 69823216705567) (lf 130307766132901) (lf 3162383)) (node (lf 18144022470681) (lf 128106595147973) (lf 9150666052579048063176) (lf 3375457)) (node (lf 1384489) (lf 14698586323) (lf 140203773485231) (lf 1695768)) (node (lf 132503030833297) (lf 68725987057755) (lf 16980484317) (lf 131953878499386))) (node (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 11806208975238511067168) (lf 131407277777063) (lf 3227943)) (node (lf 123156108116112) (lf 1679555) (lf 9224444023324234498218) (lf 3375473)) (node (lf 32438747504683) (lf 990910679573217428) (lf 141303419347153) (lf 10469629980)) (node (lf 1564839) (lf 139103322218701) (lf 1153061709118554334) (lf 13423370312)))) (node (node (node (node (lf 13020446852) (lf 116561655005256) (lf 13020446852) (lf 13020446852)) (lf 172627285327898) (lf 12986944728738600517712) (lf 141304224555201)) (node (lf 10537312389) (lf 55530236715013) (lf 62129454227497) (lf 3547567)) (node (lf 11342749859) (lf 15906480269) (lf 132507057823949) (lf 3473789)) (node (lf 91277957943850287122169894) (lf 66526963769369) (lf 141303956185305) (lf 125355600674856))) (node (node (node (lf 319495) (lf 16107823216) (lf 319495) (lf 319495)) (lf 1417373) (lf 15772475619) (lf 3449251)) (node (lf 14631010459) (lf 1630279) (lf 136904835915945) (lf 3211601)) (node (lf 56627600613411) (lf 101553310987325458780586000) (lf 69826572574767) (lf 16643981319)) (node (lf 62126769446957) (lf 14967087323) (lf 16846119099) (lf 131952938975276))) (node (node (node (lf 24740957921293) (lf 131956428636256) (lf 24740957921293) (lf 24740957921293)) (lf 140200686117039) (lf 1062977070778040484) (lf 3293455)) (node (lf 35736342732825) (lf 8560262142083443769540) (lf 1925227) (lf 3490145)) (node (lf 89464347790445215167578120) (lf 12544200349672429617172) (lf 9372022478413690945710) (lf 15435874328)) (node (lf 132504104607889) (lf 53332555767837) (lf 210015244632158) (lf 13087801408))) (node (node (node (lf 1187857) (lf 138555109113976) (lf 1187857) (lf 1187857)) (lf 17248559295) (lf 1071984270166999206) (lf 3506473)) (node (lf 2617548835) (lf 1925327) (lf 62129722712109) (lf 3482023)) (node (lf 10994736881380318601250) (lf 1777875) (lf 8892402629997261095088) (lf 125354795368476)) (node (lf 66524816023593) (lf 139103053717661) (lf 1148555359906676926) (lf 14228676692)))) (node (node (node (node (lf 4630585349) (lf 131954818023496) (lf 4630585349) (lf 4630585349)) (lf 1126004372998013082) (lf 12986944727638820388896) (lf 141303419248833)) (node (lf 10330428900450345582600) (lf 117111747322053) (lf 66528037642313) (lf 3342663)) (node (lf 15369281699) (lf 909391) (lf 139104127590605) (lf 3383707)) (node (lf 12819226795) (lf 16711885013) (lf 140754200363192) (lf 138549740404776))) (node (node (node (lf 22541666230281) (lf 16913129596) (lf 22541666230281) (lf 22541666230281)) (lf 1135012671697289372) (lf 1876069) (lf 3383707)) (node (lf 10478164982626875817996) (lf 1035941177416278210) (lf 132506789388457) (lf 3473749)) (node (lf 11342766243) (lf 123709085556881) (lf 110620845065368920025317422) (lf 11274616856)) (node (lf 62126769446929) (lf 14967070931) (lf 141304224768237) (lf 105565599039546))) (node (node (node (lf 9887797121270329483268) (lf 126459138850916) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1144019871287689390) (lf 1892455) (lf 3408153)) (node (lf 35736342700049) (lf 8560262142083443753096) (lf 1630363545496281130) (lf 3457381)) (node (lf 97318121824421) (lf 121510330785989) (lf 13577312605488242360368) (lf 17046683672)) (node (lf 1515685) (lf 68725718556701) (lf 141304358985967) (lf 116561118134336))) (node (node (lf 10805715081) (lf 17248559265) (lf 1908841) (lf 3522861)) (node (lf 11476967587) (lf 1053962173398220994) (lf 62129722662957) (lf 3375481)) (node (lf 1053944579064422562) (lf 14967005383) (lf 2056419) (lf 138548935098396)) (node (lf 1515689) (lf 9298167940976408625308) (lf 141304359002305) (lf 15302418532)))) (node (node (node (node (lf 11074084997) (lf 14227767375) (lf 11074084997) (lf 11074084997)) (lf 2072763) (lf 8302034753247350751392) (lf 9482761497348356702400)) (node (lf 10330573028833030774792) (lf 117111478853765) (lf 132506789404901) (lf 3457353)) (node (lf 11342749829) (lf 1958095) (lf 8855504637150434525356) (lf 3539327)) (node (lf 26941189365801) (lf 123709622493385) (lf 17114833147) (lf 13087637548))) (node (node (node (lf 92918464454789) (lf 125358553464916) (lf 92918464454789) (lf 92918464454789)) (lf 69823350956091) (lf 128108474425541) (lf 3326217)) (node (lf 4228128799) (lf 99135754527527676485877828) (lf 136905372803273) (lf 3244383)) (node (lf 127005338427555) (lf 132505178546321) (lf 140203907735783) (lf 548888)) (node (lf 132504104607919) (lf 16846119067) (lf 16980599005) (lf 116560715481146))) (node (node (node (lf 647185) (lf 139653278580836) (lf 647185) (lf 647185)) (lf 11806208975238511067168) (lf 131407277777123) (lf 3522841)) (node (lf 106113677893777) (lf 876623) (lf 16040943843) (lf 3309933)) (node (lf 8560118005452542083208) (lf 121510599237781) (lf 132507192074449) (lf 105563585773596)) (node (lf 12349374612) (lf 121510733455517) (lf 141304358756543) (lf 131954281152576))) (node (node (lf 14027071633) (lf 1614019) (lf 66528037642343) (lf 3522875)) (node (lf 1017906985415508131) (lf 7315529805) (lf 68726792429613) (lf 3473785)) (node (lf 59926403915789) (lf 53332287332425) (lf 1024121) (lf 105564391079976)) (node (lf 16711622825) (lf 12913153249393756454942) (lf 141304358904033) (lf 16643981379))))) (node (node (node (node (node (lf 1335429) (lf 17047249022) (lf 1335429) (lf 1335429)) (lf 1531963) (lf 17114587355) (lf 141304224751809)) (node (lf 46730922074131) (lf 46734412161093) (lf 57731273269289) (lf 3473729)) (node (lf 55528357437477) (lf 15906480325) (lf 139104127639781) (lf 3375485)) (node (lf 7449468971) (lf 66526426865689) (lf 827477) (lf 13892911144))) (node (node (node (lf 13221666949) (lf 15302516836) (lf 13221666949) (lf 13221666949)) (lf 12953428125) (lf 15504023779) (lf 3252619)) (node (lf 50031738724379) (lf 125908377182341) (lf 132506789404873) (lf 3244363)) (node (lf 125905692565637) (lf 62128917192777) (lf 62129856929839) (lf 15033171975)) (node (lf 26941055115281) (lf 6376104027) (lf 17114816731) (lf 123156845821996))) (node (node (node (lf 109960827576452) (lf 139652204838996) (lf 109960827576452) (lf 109960827576452)) (lf 12953575611) (lf 128108474179749) (lf 3211535)) (node (lf 35736342749213) (lf 110514274869385) (lf 8855486620552901755048) (lf 3408225)) (node (lf 22542605918217) (lf 1794259) (lf 9372026984762366017742) (lf 14227767320)) (node (lf 106114751733905) (lf 53332555816989) (lf 1153060609606910172) (lf 136351925076026))) (node (node (node (lf 1695889) (lf 136355548954736) (lf 1695889) (lf 1695889)) (lf 1441187618644951072) (lf 128108608413863) (lf 3408169)) (node (lf 123158188531868) (lf 1794253) (lf 1941613) (lf 3408241)) (node (lf 58827026571307) (lf 972894631594852500) (lf 141303419314385) (lf 13892812828)) (node (lf 12752191654) (lf 139103322218653) (lf 1153061709118554302) (lf 1597519)))) (node (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (lf 12819325099) (lf 12986944728738600517664) (lf 141303956250849)) (node (lf 14295474325) (lf 97926090784102505085681668) (lf 66527500738633) (lf 3178821)) (node (lf 125905424130211) (lf 663631) (lf 132507057823917) (lf 3506557)) (node (lf 11879702695) (lf 66526426767385) (lf 141303956185273) (lf 126455112319016))) (node (node (node (lf 581639) (lf 16643981391) (lf 581639) (lf 581639)) (lf 2072749) (lf 15504007331) (lf 3482023)) (node (lf 1286173) (lf 12027628456416746422278) (lf 128108608430249) (lf 3244369)) (node (lf 56628003282983) (lf 101553901283135817486237712) (lf 69826438324327) (lf 16912449543)) (node (lf 62125695672337) (lf 14832853203) (lf 9372081034554964132026) (lf 136350985551916))) (node (node (node (lf 24740957888517) (lf 136354475212896) (lf 24740957888517) (lf 24740957888517)) (lf 12819325103) (lf 1044961022799544484) (lf 3326223)) (node (lf 53328528777241) (lf 8560226109437932765320) (lf 7449976939) (lf 3514795)) (node (lf 89464347826474012186542088) (lf 121510599237843) (lf 1974385) (lf 16107044888)) (node (lf 7084346957107568115856) (lf 68725987057741) (lf 210015244632126) (lf 109964048269376))) (node (node (node (lf 5435957257) (lf 139654620758136) (lf 5435957257) (lf 5435957257)) (lf 17248559289) (lf 1044962122311188646) (lf 3522857)) (node (lf 2886000675) (lf 1794243) (lf 59930565189677) (lf 3506545)) (node (lf 129204227498147) (lf 14967054535) (lf 9445818464107209818288) (lf 126454307012636)) (node (lf 66524816023577) (lf 8265136760400524181660) (lf 141304359002361) (lf 15033172035)))) (node (node (node (node (lf 2483134469) (lf 136352864600136) (lf 2483134469) (lf 2483134469)) (lf 1581243) (lf 141302345490653) (lf 9482770506747171700960)) (node (lf 10330573015638421438472) (lf 125907840344261) (lf 66528037642281) (lf 3375433)) (node (lf 11611218085) (lf 1712335) (lf 139104127590573) (lf 3408255)) (node (lf 16040452263) (lf 15101272265) (lf 140754200232120) (lf 139649252048936))) (node (node (node (lf 40133852274697) (lf 17046683727) (lf 40133852274697) (lf 40133852274697)) (lf 1564735) (lf 59930162274341) (lf 3178761)) (node (lf 10478164982626875768844) (lf 1646665) (lf 136904835899593) (lf 3539285)) (node (lf 11745435815) (lf 132505178579089) (lf 110621361574202983892762670) (lf 11543085080)) (node (lf 97318524526761) (lf 16846151899) (lf 141304224768221) (lf 13087752250))) (node (node (node (lf 112709673787525) (lf 131956697071716) (lf 112709673787525) (lf 112709673787525)) (lf 1581121) (lf 1612349146718330950) (lf 3424537)) (node (lf 53328528744465) (lf 647245) (lf 16040960235) (lf 3359079)) (node (lf 128104447402149) (lf 121510330785941) (lf 13577312604388730732592) (lf 92369446043676)) (node (lf 1515669) (lf 123709890978005) (lf 141304358985951) (lf 123158187999296))) (node (node (lf 11879456905) (lf 9445602264933327044768) (lf 62129454243941) (lf 3359023)) (node (lf 15235063971) (lf 1679437) (lf 68727060930637) (lf 3408249)) (node (lf 1417261) (lf 1827015) (lf 2056403) (lf 139648446742556)) (node (lf 2039993) (lf 1826911) (lf 141304358969585) (lf 15436636262)))) (node (node (node (node (lf 13221568645) (lf 14228774996) (lf 13221568645) (lf 13221568645)) (lf 16980074653) (lf 9445746397716005191840) (lf 3162371)) (node (lf 84628054252200188107194376) (lf 125907571875973) (lf 136904835916005) (lf 3490121)) (node (lf 15369314469) (lf 1712209) (lf 9298240007368015970476) (lf 196615)) (node (lf 62125695688749) (lf 136904298930389) (lf 16980599019) (lf 109962706092076))) (node (node (node (lf 110510650499205) (lf 126458065109076) (lf 110510650499205) (lf 110510650499205)) (lf 69823350956079) (lf 128108474425509) (lf 3178765)) (node (lf 4228112411) (lf 99135754527527676485877768) (lf 136905372803241) (lf 3277151)) (node (lf 15503515811) (lf 132506252353681) (lf 132507192058031) (lf 1597464)) (node (lf 106114751766697) (lf 9224371956933029675162) (lf 141304224653533) (lf 123157785346106))) (node (node (node (lf 647199) (lf 131956831289446) (lf 647199) (lf 647199)) (lf 1441187619047669808) (lf 128108608643271) (lf 3391773)) (node (lf 123705863938193) (lf 876635) (lf 16846282987) (lf 3162479)) (node (lf 8560118009301034123400) (lf 119311307415701) (lf 132507192074417) (lf 10469531676)) (node (lf 12819308711) (lf 123709890928845) (lf 140204578824415) (lf 136352327729216))) (node (node (lf 14027202705) (lf 1630403) (lf 62129454243913) (lf 3350935)) (node (lf 1351717) (lf 5167947789) (lf 59930162339885) (lf 3506553)) (node (lf 11068532859376786292772) (lf 66526963769429) (lf 991333) (lf 11274838056)) (node (lf 12953526441) (lf 12913288357382577569822) (lf 141304358904001) (lf 16644595832))))) (node (node (node (node (node (lf 1597573) (lf 13422420040) (lf 1597573) (lf 1597573)) (lf 172627486793770) (lf 1144037465621479630) (lf 141304224686305)) (node (lf 46731190542357) (lf 55530505183301) (lf 66528037642341) (lf 3506497)) (node (lf 55528088969221) (lf 13758931085) (lf 130307900350637) (lf 3391869)) (node (lf 4228243495) (lf 66526963769417) (lf 2039929) (lf 116559507521576))) (node (node (node (lf 13221798021) (lf 15436734566) (lf 13221798021) (lf 13221798021)) (lf 16980123821) (lf 15772459235) (lf 3285391)) (node (lf 50029859659795) (lf 7822338331541218279556) (lf 132506789404841) (lf 3260747)) (node (lf 15369281669) (lf 53331750363153) (lf 69826572574823) (lf 15301640199)) (node (lf 62125695672361) (lf 6376087579) (lf 17114816699) (lf 125355869110316))) (node (node (node (lf 109962438189188) (lf 125359358771296) (lf 109962438189188) (lf 109962438189188)) (lf 12953575599) (lf 130307497435301) (lf 3244303)) (node (lf 35736342749209) (lf 119311039013061) (lf 9150634525732254580904) (lf 3440993)) (node (lf 89462576903014139050622984) (lf 1744981) (lf 8855513644349823500462) (lf 15033171992)) (node (lf 132504104607913) (lf 53332555767885) (lf 2089087) (lf 138550948364346))) (node (node (node (lf 1695919) (lf 138554572243056) (lf 1695919) (lf 1695919)) (lf 12953575601) (lf 131407143526599) (lf 3424553)) (node (lf 1008911880453062800) (lf 1925325) (lf 62129722712165) (lf 3441009)) (node (lf 32438613270563) (lf 990909030104334484) (lf 9445818464107210014928) (lf 116558702215196)) (node (lf 1515577) (lf 139103053717709) (lf 1153061709118423230) (lf 1695939)))) (node (node (node (node (lf 872488965) (lf 125357748158536) (lf 872488965) (lf 872488965)) (lf 12819325083) (lf 12986944728738600452128) (lf 141303956250817)) (node (lf 14295408773) (lf 97926681079912863791333380) (lf 66527500738601) (lf 3195205)) (node (lf 11611185315) (lf 647239) (lf 139104396091597) (lf 3539325)) (node (lf 12819243183) (lf 15101272277) (lf 141303956054201) (lf 131952670539816))) (node (node (node (lf 1122313) (lf 16644694136) (lf 1122313) (lf 1122313)) (lf 2072733) (lf 15772442787) (lf 3514795)) (node (lf 15944730714125) (lf 12027736546106338197510) (lf 136905372803301) (lf 3342673)) (node (lf 56628003266595) (lf 123709085556937) (lf 69826438324271) (lf 17046683655)) (node (lf 35737416572945) (lf 16846135515) (lf 2072701) (lf 138550008840236))) (node (node (node (lf 42334217805837) (lf 138553498501216) (lf 42334217805837) (lf 42334217805837)) (lf 17114325179) (lf 1062975421309026468) (lf 3490065)) (node (lf 35736342732817) (lf 8560262138234951729288) (lf 7315742763) (lf 3539297)) (node (lf 89464347826477860678582280) (lf 119311307530437) (lf 13577312605488510992464) (lf 16643981336)) (node (lf 8855301943827497320616) (lf 53332555702301) (lf 210015244501054) (lf 12885549120))) (node (node (node (lf 82209907429036952849055752) (lf 139654889193596) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12953460897) (lf 1071984270166769830) (lf 3162411)) (node (lf 1306066984232058915) (lf 1925315) (lf 68727060930661) (lf 3539313)) (node (lf 837765199746654370) (lf 1827033) (lf 9445818464106941382832) (lf 131951865233436)) (node (lf 66524279021593) (lf 9298167940976811344028) (lf 141304359002353) (lf 15033983072)))) (node (node (node (node (lf 4630618117) (lf 138551887888456) (lf 4630618117) (lf 4630618117)) (lf 1532077) (lf 123710025212065) (lf 9482770506746634698944)) (node (lf 10330573028833030774804) (lf 112713432342661) (lf 62129453998121) (lf 3408201)) (node (lf 95119098552453) (lf 1695943) (lf 130307497500845) (lf 3473791)) (node (lf 16040583343) (lf 16711950553) (lf 136904768684216) (lf 102266124582956))) (node (node (node (lf 40134926082057) (lf 17047347326) (lf 40134926082057) (lf 40134926082057)) (lf 35738356244527) (lf 13134568226422339960868) (lf 3211529)) (node (lf 121506572230805) (lf 44535120437257) (lf 136904835899561) (lf 3359067)) (node (lf 15503532199) (lf 132506252353737) (lf 132507192090855) (lf 12482723864)) (node (lf 106114751783081) (lf 14967070875) (lf 17249050875) (lf 109963645616186))) (node (node (node (lf 112710479126669) (lf 136354743648356) (lf 112710479126669) (lf 112710479126669)) (lf 35738356228145) (lf 1612349146718330918) (lf 3473689)) (node (lf 53330676293657) (lf 745549) (lf 15906726115) (lf 3457383)) (node (lf 6789194545579406164104) (lf 117112149942421) (lf 132507192107241) (lf 94568469331996)) (node (lf 12416491669) (lf 139103322218715) (lf 141304358985919) (lf 125357211287616))) (node (node (lf 14026940553) (lf 565315) (lf 66527500755045) (lf 3457327)) (node (lf 15235080355) (lf 5436448837) (lf 68727060930605) (lf 3424633)) (node (lf 26941055131685) (lf 122060287918278) (lf 1859795) (lf 94569274638376)) (node (lf 12953526441) (lf 69825498701915) (lf 141304358969569) (lf 16107044931)))) (node (node (node (node (lf 10000375941) (lf 15033172047) (lf 10000375941) (lf 10000375941)) (lf 1581229) (lf 9445746397716005126304) (lf 3187075)) (node (lf 1269787) (lf 125908377247941) (lf 128108608659657) (lf 3539273)) (node (lf 125905424130181) (lf 53331750395977) (lf 1957999) (lf 10469212167)) (node (lf 35737416622121) (lf 136903762026697) (lf 16980599003) (lf 11543371820))) (node (node (node (lf 110512261111941) (lf 131955623329876) (lf 110512261111941) (lf 110512261111941)) (lf 69823350956063) (lf 130307497681093) (lf 3195149)) (node (lf 6375596059) (lf 99135754527527676485861384) (lf 132506789159081) (lf 3318163)) (node (lf 15503581351) (lf 8265082710607389065360) (lf 140203907735727) (lf 13422362648)) (node (lf 97318390276241) (lf 1810525) (lf 17249050861) (lf 125356808634426))) (node (node (node (lf 647215) (lf 136354877866086) (lf 647215) (lf 647215)) (lf 1441187619047669792) (lf 128108608643239) (lf 3522845)) (node (lf 123708011454609) (lf 12175328519692063703106) (lf 15772442795) (lf 3211631)) (node (lf 8560118009301034107016) (lf 121510330671253) (lf 141303419363505) (lf 13087506460)) (node (lf 1564857) (lf 139103322218709) (lf 140204578824383) (lf 138551351017536))) (node (node (lf 7674638256168252833928) (lf 1728707) (lf 62129454243881) (lf 3375425)) (node (lf 24741763391523) (lf 14027432133) (lf 110016382146554406048989228) (lf 3539321)) (node (lf 11068532859376786292748) (lf 53332287332377) (lf 991317) (lf 13087604776)) (node (lf 16711688377) (lf 15101321435) (lf 141304358772929) (lf 16912449603))))) (node (node (node (node (node (lf 1597603) (lf 13893173320) (lf 1597603) (lf 1597603)) (lf 172627486793754) (lf 1843297) (lf 141304224686273)) (node (lf 46730922074117) (lf 55531042054213) (lf 62129454227529) (lf 3522881)) (node (lf 95119098552483) (lf 15906611405) (lf 139104396091621) (lf 3416479)) (node (lf 7449468967) (lf 53332287234073) (lf 1693419987324829752) (lf 123156577386536))) (node (node (node (lf 73735) (lf 16107044943) (lf 73735) (lf 73735)) (lf 16980123805) (lf 15369789603) (lf 3350935)) (node (lf 12483526811) (lf 8412634141899923931268) (lf 136904835915977) (lf 3178833)) (node (lf 1368103) (lf 62128917192721) (lf 62129856897071) (lf 16107044871)) (node (lf 35737416605713) (lf 1558297154291458074) (lf 16846250171) (lf 126455380754476))) (node (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (lf 17114341567) (lf 1062977070778040516) (lf 3260687)) (node (lf 53330676293663) (lf 128106595131529) (lf 9150666052579047833768) (lf 3473761)) (node (lf 89464347826477860678582308) (lf 51132995510293) (lf 9372026984762365821102) (lf 15301640216)) (node (lf 132503030800529) (lf 68725987057749) (lf 69826438225983) (lf 139650460008506))) (node (node (node (lf 13825851536) (lf 139654083887216) (lf 13825851536) (lf 13825851536)) (lf 12953575585) (lf 1071984270166999238) (lf 3457321)) (node (lf 1335331) (lf 1794255) (lf 68727060930667) (lf 3457393)) (node (lf 58827831877675) (lf 990910679573102740) (lf 9445818464107210014896) (lf 123155772080156)) (node (lf 35737953443865) (lf 121510330736797) (lf 1153061708313116862) (lf 14227767363)))) (node (node (node (node (lf 1409359877) (lf 126457259802696) (lf 1409359877) (lf 1409359877)) (lf 16845889723) (lf 12986944728738332016672) (lf 141303956119745)) (node (lf 116558702747780) (lf 97926681115943859833552900) (lf 57731139051561) (lf 3227973)) (node (lf 125905692565667) (lf 778319) (lf 132507057627309) (lf 3359103)) (node (lf 16040468655) (lf 14564368585) (lf 140754200363224) (lf 136350717116456))) (node (node (node (lf 22541666164741) (lf 16912449615) (lf 22541666164741) (lf 22541666164741)) (lf 16979959965) (lf 8634112179769926238370) (lf 3547567)) (node (lf 10478164982626875818004) (lf 15503794375) (lf 132506789388489) (lf 3391829)) (node (lf 10847144907794593103878) (lf 132506252353741) (lf 69826438291503) (lf 10469212184)) (node (lf 62126769446953) (lf 14832853147) (lf 208915598770268) (lf 139649520484396))) (node (node (node (lf 9887797112474236461060) (lf 139653010145376) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 17114325167) (lf 1062977070777794724) (lf 3375385)) (node (lf 53330676293661) (lf 8560262142083443769480) (lf 7449960491) (lf 3391845)) (node (lf 89464347826477860678565896) (lf 119311307530389) (lf 13577312605488510992432) (lf 16912449560)) (node (lf 8855301943827497320592) (lf 68725987057693) (lf 1720444884026638398) (lf 13893107776))) (node (node (lf 9731940489) (lf 17248559281) (lf 1071983720075411622) (lf 3391789)) (node (lf 11208532131) (lf 1925339) (lf 62129722662989) (lf 3252619)) (node (lf 1053944579064430763) (lf 1777863) (lf 9445818463007429755056) (lf 136349911810076)) (node (lf 1581241) (lf 9298167940976811278492) (lf 141304359002337) (lf 15301640259)))) (node (node (node (node (lf 10000343173) (lf 139651399532616) (lf 10000343173) (lf 10000343173)) (lf 1532061) (lf 9445746397716005191888) (lf 9482770504547611443392)) (node (lf 10330573028832560971784) (lf 125908377215173) (lf 66527500509225) (lf 3424585)) (node (lf 125905692598437) (lf 1827023) (lf 9298240007368016167116) (lf 3506559)) (node (lf 1450033) (lf 16711885001) (lf 1153058409375531192) (lf 105564659515436))) (node (node (node (lf 79791760605864921497911300) (lf 123159530176596) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 35738356244511) (lf 130307766132963) (lf 3227913)) (node (lf 10805813397) (lf 57729259970569) (lf 128108474212521) (lf 3211615)) (node (lf 11745419427) (lf 123709085524113) (lf 140203907735787) (lf 12885426200)) (node (lf 132503030849705) (lf 14698569883) (lf 16980599021) (lf 13893058618))) (node (node (node (lf 918828892453707908) (lf 138553766936676) (lf 918828892453707908) (lf 918828892453707908)) (lf 35738356228129) (lf 1612345848116068390) (lf 3490073)) (node (lf 53330676293649) (lf 745551) (lf 16846266603) (lf 3359083)) (node (lf 8560118009301034123428) (lf 121510599237829) (lf 132507192107217) (lf 102265050841116)) (node (lf 1351829) (lf 139103053766869) (lf 141304358887615) (lf 126456722931776))) (node (node (lf 11879587985) (lf 581699) (lf 57731273498665) (lf 3359035)) (node (lf 15235113123) (lf 6241787981) (lf 62129722466349) (lf 3449251)) (node (lf 26941055082509) (lf 1777753) (lf 16779067602) (lf 102265856147496)) (node (lf 16711688377) (lf 69825498701855) (lf 141304358969537) (lf 16107724912)))) (node (node (node (node (lf 13221601413) (lf 15034081376) (lf 13221601413) (lf 13221601413)) (lf 1581213) (lf 9445746397715736690848) (lf 3195139)) (node (lf 32437673631771) (lf 117111747289221) (lf 128108608659625) (lf 3162443)) (node (lf 11611185285) (lf 44535388905489) (lf 62129856929895) (lf 11274616839)) (node (lf 62126769446959) (lf 136904298930377) (lf 16980598971) (lf 13892943916))) (node (node (node (lf 110512261177481) (lf 136353669906516) (lf 110512261177481) (lf 110512261177481)) (lf 69823216705583) (lf 130307766132933) (lf 3244301)) (node (lf 1318945) (lf 114912455614661) (lf 136904835670185) (lf 3342687)) (node (lf 1035923583082487970) (lf 1745107) (lf 140203773485287) (lf 647192)) (node (lf 132503030833321) (lf 53332555817045) (lf 17249050845) (lf 126456320278586))) (node (node (node (lf 9961593105864873607174) (lf 138553901154406) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1441187619047604256) (lf 131407277777095) (lf 3359011)) (node (lf 105563922071696) (lf 1695949) (lf 16846250155) (lf 3285391)) (node (lf 1400875) (lf 990910679573217476) (lf 141303419347177) (lf 109961632350236)) (node (lf 1515687) (lf 123709890928797) (lf 140203773386943) (lf 139650862661696))) (node (node (lf 1220629) (lf 1859779) (lf 66527500755017) (lf 3408193)) (node (lf 55528088969251) (lf 14832771277) (lf 132507057873125) (lf 3187075)) (node (lf 11068532859376786243596) (lf 66526426865737) (lf 1024101) (lf 109962437656616)) (node (lf 16711622825) (lf 140202833862875) (lf 141304224751857) (lf 16913031292))))))
set_option maxRecDepth 524288 in
private def p2462517 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141c3af84910ed925be14b875e92db1d742be87650af61da42bc87710ec60ddc211833f0aee25ae1af859b0b3a0a741784969823a0a8c2254967880217824b2c3fd082d258e280856492c30ff41a1837492bf0d041af41b7836e019a4aec4ff12b7109422349598a7204d423449578ae2178a4aac8830d3d248e2cc892292a70e2c397469f85220d7a0e4c1c90372019a30ec61d0d3e0b724a8c1b1064e154a4a7c313063215a24a6c83d0c0a20da4a5c193031e056a4a4c297088d251e292854c928b109c22449438d420b724a0c57b0e8d24fe08d81d8927b16642f2493b8bde24e620085e4926f041c07c4935820e0552387c3e9067e0d82318c6310e1e1732499c59b0b3a0bc247fc24900cd1b4e47f86d2926317ac2c7492f8846111a496c1210e0f144c224465b8e0e196a495c507089124a606f8420837f044c0df815c924f0c0c18085c2924b16642e149238a72178a490c88904c5247e14b844a8e171b2c385491d831a019a32ec62f0cb9246e0da80668d9f1c1c3674629882218a436249199112098248bc2af08d519be383866e91cb1044357c8e50d5d226e44d86ce922b226c32d47e98fd20022489c81b00cd244619a84208f671ecc004490f8bde1f4a486c837108617d441f48d791ae096a469c4c711a623de0f9859291d7126c2c748d391ee20242c08815045a1d7c11087cb11d623dc4048581102a131c2c1880d03e616442568811096a1dfc1bb822d0ebe08843e5873d010a079c469890b8d02242631486530129241e1a18576920b233c3604903884e112a480c42d0aed23fe38886e091fb109c2bb88fb8b6e113228fc5270a3e23e602f82dd0c861c0435048f7898e23d60f988f38722164a1a6c575069a112a478c3df06c123be256858e91db0e6c43c48eb81921cf243cc3dd06c11f8624d8590898f1f8426388150afe203445b887891d3102c473c6850d931b2c36444438b12110c1b147058e0a239638386c290f3131c40a8579102607cc3f084c7102a15e4409857f101a160440481d9011a0024213887911bb112c46ac35b0b2921e626388150afe20343f08581101215e440981d9011a0024213808b0ebe1cf44038471093612d4256880f0efe204446e88e50f9603240f382630d0618ac37388e709c613d4226879b06aa0a7410a857710f21ed440b823911a9239e26388150af2204c2bf880d095a204424d880f100e1f84158858908e21604404854f0a4a0cfc1ba88170ba615da472c5f70c1e087440b880b0f3614941e784f50a9e238e2d788e1912e1b8a46ec1af034a1f2c10e879a9197153c2e485b1919e1b82263c4c704421f2a263c5b10fc222dc26388170bd6204c2be88090e7a07ac2f7880b071203542f688110b621f8446584710b0e1bd4314868111a708ac13181a90f35131e2d887e111ba204c2be8809098e234c465c5bd1162113c21382a30011131e39e88dd102607ac4658471098e2044302880b01aa0e24445858691bf1a0412e44c78e7a131c06488bf845a1d7a263c73d11ba204c0f585b11196131c24f880f0a4a172c38786310cfa0972263c8dd1026152c2d884c7084616d445f48dd8b62232c39e85ff0c022374408880b096a03543bf81e711a923762d887e1116e16c4465873d0c02202c06a85ff102222c411584230f36203c46dc1a911b3149412f88d7914e172a46ac49b096a203c3bf8525035e172c13088a7914e1c3a469c5b10fc222da468c3c9019e102a2d8c80d0b06202419f85b0919f1c4438748cd83ce09822d8c73d101a15ec40986030f96180440580d50bd6205c2ff88110b062024465822b0f3606a412f867d0c621c3c2e585cd0a4a203c1c885b0919708e410c87b49193167c2bb45b18b6215ec409859507e60dd4463c45b0b6a15da2d8c5b1101a15ec0f98812918b1bdc37a48c3910622e621288b9089922ae211849f08d116c640387e103e6204c2be88090b6222aa460c5250a9d16c62b885730b3616742d885b305e20a7422681d506c922ae45581f3102615f440488070fc222fc2ba84250872220c0e98364917f15f44598808917b068445dc0c904c522de0888125001122ae0f988130afa202440387e1115616f445b8883084a111c45cc3510aed22de0f988130afa20240f8877f03de1f2c39e81e5045608b40e981d10f361d7c22481a1019215d4211826306c2203c3408377090218a437a8586916b023400448b3867e15da455c5710b36167445548b18b7a1122457c3910b2922b609a81e308d611b421481950a8d22ae2d882f1053a111a454c3410aed229e388867c914b0cfc1ba463380be00dc32086ff0c65192e348862780be189c32548a3879e102a06cc0d900cd227e256889e9143142c0908448913f142c224489d8976224a44dc7070cfd226633f88978e0e1c12447c11b111d22560f98590912707fc2c848918e221b4a447c4b1038e057403a856e911b03cc217488b84ba222637a88878dee1a02442c0b3015e012c050809f0002017c30f87010c85188e02880a10c7e188600086230c411b4637486d08d0f18bc343488387ae0f9417848818e0e1aba43fc3d507c20bc243ec00105ba188437786a290f70f742e148798b42168c17848778212046400442ed85da002243ac321079a1042439c29706bd21c6438885108f2214a438c48508ea216a437c1a904b5) (ReplayFast.packedGroup 6 0xc3c1fd43f9861e0fe2147c275051d0a2e13a828a806f009c01b42ad80560ab2155c02b05550ca61858328911b0c64505461f849a187a2cbc60b0b2d0a9613c82a4867b0c4c19e454586321512202c31708090a9e13c82a68a870c642a145478632151a2a4c27f111910be13f842e875f0c642a442b184f60ac205ac0b5075d28e6200841a946f0abc23346478c8e017a30fc5a50bd1000630f8000923b00e40aa46798d1219e233bc7110ced1b7603b891c8d43109c07c453187e618c20b5c16b01f10b7616e85310d421c0436e4a358b9228ce1f9837494630eb41d485e4945f289426d4a2d8a7a15aa515c5370bc50bfe17f83070ad506ce0d981bd00cd28a6285844e940b14fc2f146df8a3a1542323c6df0c8d255e29c895714090dee1bd83830e89288e287856a9437286c5114a2786320c542364a258266078a511c56d0ade0c1c26982f094430eac1d48374943f0c0417f82c8943b09140334a199432125c23f878a943709e413d82c894331dfc240880e9237070c48d44db8bce179418c84db03c604d42a24a1783c2055250ac24f00cd284e18c83130ad928460e1806689f313e427a8852941f0c8c2a9496b8846119a1f8c4af088d0fb61f882e307d900f601e896a941b108c5024a0b884610942a44a09807e056a30dc6ff0c360002347c6ef0d1d1bd637a86f70dc9281e24e84668c6f1bbc31b4a058a72119a501c42b0aed280603889ff802e010a4fec33f06c927ee0ff859493f316542c984b90c2927de04c89f392fa098a4f8c33f071e0d824f5c3d70775279e1ef839906cd278e0d089208c530c8c2c386290de926563628410858f006c16380428487090c0f1459789720e7c2cb49538c1e24ce1ca8592910712ec25a886709da2162385c0cb0821199e1c389b28cb30e1c4ca46578e16195a329c5b5017d0a7e37b8652817f166441a859b100618b442188830cce213c05f8859071a254a05fc5990cce213c41a859b100618b442188831266167c2b98571017e219c286832f044208b4115865906be0d844f18929053e075c0308077001205bc2b7856b01f211842a446598b3218b4421866713cd18be317865892ab06a40f58920817f1664333884f0ea202fc3168843044208ac3ef87af035227ac435848503d624841bb838b12aa205a4f5c573073623b40e985928ccf16644f5886b0cce1e4c41a859b100618b442188830ae627c44f989f587220d824f9c35b13df07e42c946438c86017a333c9ef0b321d4405f862d1086200c41a893313e20a4414e881710b20e1c01a822104561f7c3d781a103ce040c315c14f0cce18ac32a809893e3166440188350c5a210c4f5886b0b36220c2b9839106bd27be238859913d621ac31688430722163a4f6c38903d606a44e949eb8b3227944f4c57b10b127962cc88350b36200c3168843110624cc2b985710a220a741b281d7089902fe2cc87510b32166c4018835126618b4421888313d2213c05f89e493d3032c06a8773044e1f7a4f3c38d109d27961c689e38ae6108417e835e93c30dec4e949df8c56199a4eec1ff13b712fc4ecc3970b29275e0f889d5826a078a4e9c0cf124324842c349d183fa1642316c5990c5a273e2c18858916f0e5c2c9462d8b3218b440b8803106a24cc2b88511052622dc226462d8b6a18b24e6c887029d199637b866493970c1422649c989321122316c5990c5a271e2be886a938b02144ca462d8b3218b44e0c2210fbd18b62cc858310b2200c41a8933138212d43c9862d03ce1d42316c5990c5a1d424e1c8e7082118b62cc858310b2200c41a8933138212b443384b50f2606bc0f9859306ee11c401a822d0ee6032404289830136049c32b814d0c5a19a24e0c5110ae211240e88590937f17fc44e49bd8c02213a4ddc14f13730984443c8870cc926de19180d5057a09844dac8870d2d26ce19184108d471a8c16e49b1819209724d7c8e5050d26b606a89ac90ef200c43b49ad835e079c01a814f013626ae33386e90ca926a611687729327166c2cc85710b22119c23585ff1325269e1be80d5012926961e4828693470e5c2c7428786f20a1a4d0c1af04c50a1e1438348933f12d44494995819626524cec2810691266e1ca858e933312cc2c749978702265601a809a9327064c2a34991893e11224c7c4bd0add25562cc8803106a24cc2cd857312a9263609881e293170a7422646a58202053a312c2dd0c4a1a924c4c587012a1bec4c3c6cb0cad21fe2b8842510fe170a4c2c29b0895260e0f18233130302544bfc25912fb221c329496992d204740ac844908960c0c00d82a492f70e142c34979892a0c8c15d49778716161a4bac423055e12742354973893e055a4b8c4ad0c1a16424b6c3d712e10ebe1d780a892d704740ac49538ae625aa461c29d06bd22d63ae857b0ed222dc45a857d0eca15ec3b4896d0ed60a5c3af847f12a6161a45ac57d0eca15ec3b485790ee21d8c3ae8973089a15c42ba8427118622d41b2497392da1dac2be87650af61da42bc87710ec61d7428385030a221db4178888308f20d041af83770b0d25c61a0836492db15ec3b4875d116e15ec3b4842312e225b42c3496f88460a5c24e844a92db15ec3b484230afa1d942bc87710ec61d744b683dd11061d9c281838512de11324b8c57d0eca15ec3b485790ee211c42258449052e)) (q (ReplayFast.packedGroup 6 0xd419184110d9a18bc0494aa581aa098a54fcaa514dd025e0a780fb03b201fc04b48bf83ce1d7c45f80c9010a2a7a553c4d30a892a960f381af03e608b42c98395072e2a8c1318681053e2a944058767010a265a552ca5311a52a8e06a80c90ecd29360f381af01aa294c13041df94de180c30085eb0bfe077c3e087d910ce08e4526881103e622c4550c58310a52a7e0a381271305293642480d503ce08b412e876d0d020a7c4e241df94de077c5264a9d91020d22526c6030f6218043dd80d503e6079c0d785eb0f8e29343df847d0a4a0d1c3da88b10b061ef21a3c3230aa21bb437286eb0c5e0d1a526c7b10f7603540f981e7035e29d43da89eb94a6098a0efca6f03be293430189eb14f92a6e202837493d7298430187d70a4a11f40f989eb06fa22c43e58323045608b43cb8759034a032c1e48a85950a154254cc6c90dd52a5e0888a95824a1b9a526c603149a29f62c187d4949b180c0f987cf14f9077e0ef8a6e9327108c24d8448914f07cc2ca41df83be07cc4c988a711622932548c681053e269a526c5eb149a08e44e74a4d83ce06bc2f58601149a19f434088cf053e2a44538884f134e02144d44a91908e269c042822d0ed5264e0f385eb0c0208b44c98239109e26543b94993835e17ac3008a4d0cfa294c467884f14e2211a458c4b313b1229e0d785eb101e205c29282390b96229c52641df835e18040ef88b1152203545498a53132622fa549c1e704c52a46422810314f308ac3d14a538d0a1b243408697053e079c5294a3f87920d2245fc80d020608ac3cd48b183be079c0d785eb0c02180c53c88b1094e202c40b80d504720984340829f147e22fa458c993116129e60f381af0bd6180401a8495029e19a44ef89870cea1b243418a4d0472294c4274a4d83ce096a4c9c1f314e922c60f381af1016205c40681f301aa08e4244859504c21a043328147024e078c1b78251032a11b20efc4230936077c4c98a4d01f622c20efca7503be25d24c9c49b100e07cc4c94a4d8936079c0d785ff0bd6180401a8381092a053c33489df0cca19d434186e514f20c8c427823904562932547c46708d6064c2a34a8d89c62a2e28e854e951308e4541c25b14ff229c5384a6f8e6a29fc0f9859114de1d2c2568a8094df29bc5418a8784421cda541c1f30b2211c42c983970e7a0e543a283230b061d1c3f087490a960ddc541862d0b8608b4271872f0aa60f240678a858dd61b242084a8384a6171411c8a8294df06945374a7f8e6a180c2f587370ea208e430185ff0bd6180453f8a838e6e1d2c0d787510e8a07cc292847d14e21c5433985510a9e0c8c39e83970b2a12cc3a384f114dd29fe3a48a7f1503160c3a34a7f83e61d0453ec49b1327165409ec36f0936108c2ff85eb03e6264c23584670aee04ec09e854704fa134c092844894f3108c53c4a7b884619343398a798aa61544271851d088e119c1408a7785520ae253ac39714e7129c2ca4a718a4a172a537c22b0e6529b634b86e494d70e5c4cc4a69878a299a521c0051485284e0028a1294cf0fd41fb88f881a700c4069809a94cb00d424a814e81db05940764a63834601240bf4a51800a2942530c6030bd61f7a52fc007000a1b9a52ec14f0cd61a7252dc0890dd126de01a81af092a26da52cc5710bc10d1e34b86c9068d295e2ff8a5589421642529c0d5068d294600386b4949f0abc233857506e90d1e1be8035092a0c8c4cb82bd068e1042526ca4b0f461ea406a81af04c1292e0d0825a932b032c1e4837d132a2712524c3971029291e1cb875e948b001c3774a43800e1eca520c0070dad28fe04289a7101525e601a838712f128f600387e894771aec1fc4a1b84660fcc2f24a13800e1ba24f5c6030c021f4a4cac323053e26524d6c1a50aa5250e2a986650dc90ab6186864b0559200e0d485528fff112c224830305491fee250858e8fef040c0a747f38a7e119a3f8c19f09ce23e23f6c53f085213823f2c81f07121d023f1c6ff07121bba3e4c7510716205a3ccc7990e8a0e2c405479987120e1439e477d884a15da3aec30706060d9239dc03900f91c4613c83648e030e1c4d64629870a18a2178c59d13d50ac618a82b0855b0c3415642ab861a0aaa156c27705590aae13b82aa800f001c1784005800a0bc2004c7f700111bfe3f680088def1ffc00446ef8e760022374c7fb00111b9e3e480088db71fcc00446d78eba002236ac7f100111b2e40180088d7b1df400446b58f32002234dc7e5001119ee3f1800885d70bac004427b84f6002213ec27d00110b86170800884f309e4004427f84fe002231cc67b0c71017e35e805e8cc31bbc33046998e02250a000c70100011a36380868c8c7b1c0431e46418dfe1902344c6ff0db519b637f866c8cd71a2433546718d1219c234bc6f70d2d01b6365806c8ceb1b2c34d46498dd21922339c6e90dcd197e37486d48c9b1ba434c44d18e2213421d3c711074d0626388818881db1c4407644d18dae13421d3c6b5074d062633981888c9319d40c440ed8cbe03b2036c64d00d9017e324805e8c83190402f46458c8a017a456c1f11159282e5098a1a935b12544d64969800a25a216ec31105b927161bc89c48c5312443144633804e18ca43fc27f10fd27ae1a089ea825f00a4097432b86160caa146c275051914ce188853287f7) (ReplayFast.packedGroup 6 0x6bc3cb4af581121eca579c57d02792bc6055808e948b1d042cd859d14892bbe09380fb028d2bb6067825c95d702243774ae9845a1cba573c2391495052e01a814a877f0efc2054ae5804e0262571c221045a1d62570c5f10c12213a487c90f0fbd2b7e2f785ed10912b7618583110aa10bde17b82f506912b6e115822d0ea9246624981af1232161a56cc27d04fe15da56bc30b061e103a503c2af140d2b56062823704b9207640e8605104d2b4e0ce823504b52b4656887df0bda1f62568c5f10c0e219a567c0c5012929a63238a3a874f0efc1fa83a6899b0c4418785c884830fdc1204143847e14a42e5413d82861e443c7878503e604f43c685ff088316442568ace827b1ddc0f987830f0a1cc409e859114d208b43a980c90b061e24266862d0b86110421b85110a0607642bb808f06860012534c2210ef104f60f9877b0e3e1e043bb86030c0217ac3bc87870f2603541be823915a21dfc19185830f12133409e8594899b08e424d878b03161c64343825f035208ac3ba413d827a1e2c23d818b0a4a1c6438b87150d0e19e4364867304be08142078411099a153209ec783027913360d8819f099a29a2568c8b1159f160c3c44acd89de1a8a529c2390b99276625c89a2831708e45384143828621043a787c510d2062c43281f314a61f744ec8591159712b40e649d983e6079c4ec8815070200d42f9860b10da213411c8ac981aa2b1e12e8ac18d020a7c04c49d989722762529c1f312e207362c1885683171f143a7884103e6294c2c8859303161f740e68815158a27ae0d781e701aa27aa0e6c3770fba2b04436839f096621340e68856958306bc0f3847103e608e4544825b10be1a04253829f0cca205401a8096831707cc4208a530e9e2b04563886d048e09cc0f1818b043e160c42b87e1027e000c088808f03b12b060d28ac0958f07cc2c983770b2211c42c188570fc2087c259885f0ee220542928ac5150b032c1e4832315092b161ca884c94a71d3c562886d0bee17d43ee884d03ce06bc06a826314a620540e681f30c4722c442b41cd8fba06bc0f380d504c61a0c33986810cca0a7c33f866f06fa07cc2a588310912025c016862300fe02140ec877101f608a40a387ad024e13c40f1855302fe093c50a831b008e073403e4623835e079c06a82630d0219941be81f3053e122404b8031005e1a14364867f0cb61ff43958983024e051c08180ff0f5a08a43b883c9015e21d431180b2958b2b140d281af0f5a08743ee49af864626ba562c5c503e6152c3a78ac50fba18540f3823904b62a24340885f053e19945398815006a0e0424a809694e70e7c5394ac58e9e183c426837d0b06215c10f877101960f245618815092a0c8c20886c70ce61544292885f093629ea561c1f311612b0610e87ac95770e7c4cc41df892a283a0a1c1df02852ade29285c8848309042e64143905a1d3441f81431576218c110822b045a1f6c3d5876f03ce0684064808504c61a0414f899710262adc2b8859b0b3a16dc5098aaf07e30a4c1f84ab7956e170a55dc1430f8620b43a6883f157615c42cd859d017e284c110822d0b6e1f6c3b781e7035e08e454480c9010a26c442e8681053e265c4098a6f155d2aee110822d0ede2abc3ed81af0192079c13186830ce6170c271882d0a22140c5098abb10ba11f4544854f10d6147455fc4030bc12aee21189068287050c11087da94df0a4c24e8446919711f429288ca82871f0c3a6883f0286218c302884b04561eac0d08a6f0d020a7c55d8ab8957b0ac41d08a9a9577079c04289a6956f141c5574143907e050c557c58310a928fe2928a71031316c42a74143835e1d340f387c310561ca441f87f904561eac537867d0cfe1a0432d829f155e03f451f822d0ede032404289971026127442e8a8910d617bc425837d01a60f2404d88850286058411a8527031128fe41f874d155e03ec0d78a6f0cfe22040f385bd045a1124227876f08460a04042885d151221ac2f7884b06fa28fa557c1e7035e29bc340866514ca204c55b849d10ba2abc55cc22d0edd2ade2de822d0ede2abc55ac85d08462ad2557c085019206bc53786810cca19fc32d81e710561ca43fc847d1512053c0a3886b006204ac09485ef155d2ad62248ab3824a04443744aaf90960f244424a6f83ce292c131823901aa21ac2f7884a83bf077c5374a3d800a28f2555c239136129be3a187b903e629bc2c8847104561e84555883d097212b44048839006a040c5578ab184421f42557c22b0f42079c0d0814f13be1a0c13180c9045a1d92555c7b90e8629bc11587a103e6164c1bb859108e2088411681a50fa21d940f380c904c61a0414f8665012e00d41cb880894df07cc30186010bd617fc3e88837108620f40f380d5047206bc130867d0d02233c14f866514e220ec53a8809006a12541c380968c7f1a3c31f4a5f8f9e297a520c005148122fe4c3809483bf077c54f88be938b02141e48aab138922fe45f81f30b2208843ec84ad14f922fe53781f30b260ddc2c881e7072a0e5c115822d154622fc0d087a30f521e6c3aa84ad138a02141e487a5155719444408286917f11c40f981e704c61a0414f8665012e00d440884ad117d2a7e0ef8a9f14de07cc2c98221045a2aac3ac4aad8cd618bc04b4aab810a0ddc1ca83970fa61f2c06583c91553))) (q (q (ReplayFast.packedGroup 6 0x74c4b64ba18722229a5cec96d0b0215fc3dc87bd06b6109c088844a97332e643da8b9f173a1f0a5cfc57b0afa1ef45cd87b8973b0ddc4534b9b884e044448f4b9986ee0e2c45387c291bb23743e185790f8a15ec3de857d0f72046c4b6808d0f66109c4598a358f6e16742cd8b7d1316290a46ec8dd08e212a425a84bb097e1efc3de87c10f6a0ac42bf85830f8a1ee40ff822b0f2a13c41c885930bd618043e387bb0a4a0c8c2a686e1119e0cfc51a48dd83fe165446e87bd0b060e443dc48dd83f223725b7c02304fd2d362cc857691bb23742c848d591aa113a46ec96d02362d343e285810f7202343d9842711b92d364b685bd0892113c2138b4c92db25b43dc857d0b061f0c5b787bc927f07fc49f4b978602113a5cac0e308312e4e23e81af03ce035452683470466147429287c70c5a2e462f585e2970716043e2857d0f86180444a4b71896a16424f9c0c903422d140f389f28c57123c01a862a92db0cfc4b64a9988222a642a9496d92da1f0c5bf896d0f862dc43de857f0f8a2e0c1ce8b8f86c22e360f985bf0b252e2e2f58592936f0e1c4db4b898c9a1b1a5c3c1e7035e29925c2cb5d04c52e0e4b687c316e20e441b08301054e009459e4b8183ca16525bfc39106c52df63db85030a22290a5bbc88702992dc64b687c316df2dc459e4b07884611aa4e6c9cd04c525b62bc87c5045a15ec3de85790f8a1d5c5b787b104561e545bb8b7f0eee2dc40d081e912da2df41b283670aea0ddc225873508e22c1a5bfc96d04561e5408d873501922df41b283670aea0ddc5b4844b0f8211c44aa4b7d8f6e17041f2844d084a290a5bbcb770eee2dee08d8b7983e207625bbc2970f6a07a40d084970e6a03241c5892096eb02fc5854b73870a274a5b8c12502221eca5b7c57904421f125b6c38f06c52dae01a82bc96d312c44954b67854609e25b2c0c704b92d8e25f89fa96c3097c5afc55316bb19cc3414b5b84521e5a5acc39111492b2e14f809a836f071c0db4aa98c16163c25084b9056129260fb8592850f0a1c3c884b5039919a60fc8932850f2b2c43282870cd2183c3ee8a49102a12cc0e64a4983ce261e5a2829f0d0222ea334c2870b06215c25988150cd2261c5a289af0fb919a6334858310ae12cc40a803507022b2c432808508e229243ee81e7019206bc0a6812703e6260a524c9af050d02ee05780b30176014431e8642935f07f44994287850e29240f289af10ca12ec3c881e70fba18342c949af909a0f24065837d010a2aa442f849b094e26bc42b4aa994920794143884d06fa11c42c18857096612d42c988150f22079c3ee85f7043a21b43d68525034a2a12325c45508a604ac32549af935e2052524c1cd109a12b425984b510ca20544ca87908c97192c1554287909a2b2c1e480cb010a0a1c5248790850f21941be84bf096a205442b832311ca0a1a524cacb0792032c0428a4910ca0df45544287850e29225abc35f06c22d5601182a694470f6c1978420838307041998a2296a70a5c5a7844a96a3169c2fc824d14552d3e2ba8362969b008c3d94b4b8b9216c42a648e191c2153a5a4c1f3126528a60908a28968f182c19a839f08412d160f380850192265a5a1c4b3073e229a58dc12516352d064a987a2967f17d455d4b3d83e6076259dc30b061a2b7453682ba917706bc45d40c1813e0304057451f8aa6153c19383210a3d0e9e05183a696730a6c13c4b37857e159259ac125022209e2599c42311412cc604487e8965f14dc2d085e08eb71c743ad88f8965b06845524b2b833a08ec12d4b29885604ec2344b2780fe2622296c52d0b952c960d680d104c52c8e1c58808964314842e54b1f806a0aea58ec12502422c6e08886b488130c2c1878408933b26742264b19884612742244b1790421fbc39288f8962b044435e413d88322c5409e48899112096a58ac57d0f092c4e06489548d4b00bc3524b1181a21912587c42704fd2bee213844c820b00bc082814e883304f420c8af38afa210251cc085131103a60a780e902992446097814c917b20c400380050ded106609e8af30f721d0c20c88bd091a125c24084931072202441d883d1616141c211859b0b3a29bc51e48bd8e8607b451c883d12221bf43438221045608b43e887a1117a1d92488c58712ee0ddc1c48809122220da51cca3903da0884115822d0fa21e843b2823915ce27b406489190cfa20dc1bb88cf08360fcc2e64a3990860884115822d0fa21e843b289ed019220dc4aa83771471281e2bd8838883307b43dc841908e2123424b8481092620e4404883b107a253421186070bda1f44421823901aa097433e88cf0b96147451b441983da1ee457d8843083220f44a6860707121f442c3823901aa222a20cc54b15f6210c0f68221045608b43e88af70f421d9411c8a8915ce1064064883b0cfa13c448c88cf10720e2c2e58423101214745034afb8be217bc2f687d1106e20f41c48afa961b035412e4419834a1614129823915ce185c33e86810d06233c46286730b9a161c2a983f306ee0c6c20c4a3d903628f2522c59d0b361d040028a449617141c2e14b0983422c1e064892096032c0c5804b0594be14343ec4b038a0e14444148007000a0022580c8531046143400380050da92bfe093845495fb1db4283876895f7124c0f681af15f303544904af7834a) (ReplayFast.packedGroup 6 0x30860de8039022a05725fccbf903c52fc62c0883100cd2ede09a8469176e078a5e4c52509da11cc5e4854f04661b840f18891024e2fc2297c23b0a5e172a60fc36f0b292f262768bc8983b08a43d04c1b91b2211a495c11b1255306660b85ff17a221b260bc8650bd6219a60acc13035229843ee4c138f5a17ac3d74c118fa206a43d04c0f8fae06a43d34c0d8faa06a43d24c0b916220e2604cc090c1a180c4324c098fb217fc3ee4c0797f61f7c2f987d8980b216c30687d698071f443018840980309e41af4bff8bd616425fec57f0e8d2fee2fb860d10cd2fe609886f697ef07944ed4bf586320c5c2f046578cae024a5f8c47308a91fc60d880af0b5e028c3f84be9807e05723e1c21904421f0c11c87da975703540f38be890f30e3443c494b87fe168c2f2446388c60ac22ebc583108901ce0ab807302b11576254859517722e0c09a8bf102b6252c2ae8135175610a40f185d70a8d2ee609a836f17712fce211811d021609ec2354bf1895216541b781350952289c5dc846b0ae210ac0f18ad9032a00e40334a418ec629025f7c4a90b292fb619f838d07ba2d5a5f5c82d0a1a14045094be9806a0e1c04d49cb8b3e16a445e49078b46241a184c30913952f9e07082728c37186c345828a97cb0e2404a4be38cc219125f0c40106e9248e2f6892297bf12644974b3389322cca5eec535085228da147c1c503f6055a008c011051d283624c8a0c93ff27fc0ec49f5867e27d25edc4a9097e0ac25ecc5f50b1d2f262398a3e968f12ec5e947f189e61fc2505c1fd1791006e1cf860b066a0b24167801b008201c40398b47083e0ea450548f18b9a241420541898c16266a043c08b11e1020e0c485ca8003020c043800097af154c53682bc97ab01fc0484bd38be616425e8c5f311392f3e25a8594979b126c2ca4bcb835a035c1314bc98bee164a5e3c4ad0b212f161238bc386da17925e0c4bf0a512efe14b844e8a530e742ca45218a52148447c4bbd802e00840ac4bbb864611ec4a348a38196228a5dcc4a908d92ede2eb819504a12ed619f8872917f01fc45f4bb388e614942294a9381aa06bc5494bb187e622925d7c323081d2eb6473840e9727264c5c984468c77190431d804e97570dbc2354acd89ca2b325d4c33f06bd2e9e214857697470f5c1b04b99895a111c17e8b958ade15940c783ae911b15bc2b2818f11192e4e01282a4970712a42c84b7d8bc2178c1f98233081e2bd64738260959712fc4d14abb864612542a84a9f89e2153a51ac6ed13e718bc04c48cd81aa23324b6c38711bb00d404c46d38da6114a3dac39b14911ece0ca85448f631804499434f92da23743bb834f146a1f0c39a8af50f661d5c3dc85810b061f143de8a9f0c022aec3da822104561ec44f98794953f1ecc3dc85810f8a08845c987bb16fa2e0c3d987b90b061ef42c087c512da0d3c57a875715961f0439a8a350f8623743bb87b103ce2a7c4ca83eb0f6a0c04259844696fb1ecc3dc85830f7a16043e28b7d172723743bb87b30f7216043e2859d170628d43e18acb0f822a7c1d5857697071ecc3dc85830f7a28d43e18b93086e22543d987b9146a1f0c2c087c50b061ef45c98437170623743bb896d069e2bd430185bb17292e4e3d987b90b021f1456587c1146a1f0c46e8777172616fc54f4b938f661ee42c187bd08461efc2c087c5146a1f0c39a8acb0f8223743bb896d0f6e21fc3dd822103a61ec42c88b9309661ed2565ca350f861ecc3dc85810b061f143de8a9d8bfe12b444a47b3869e1ecc4b64a35869e25b42be87b90f6702343d947c7871e21ca1a7c34f0f8615ec3de84270af21f142be87b9022228d42bb834f0f8615ec3de8111084e15f43dc85790f8a25b41a0835516fa11321a7cacb069e1f142bf87bd093612b425987bf05621f043da8b99153a1f1a5cfc39b0b252a7646e87770b021ee44b68735006a022c3ab807f173e2a743d84b9f8b021ee40fe85f711e52e6646e87770b021ee439a803517321ec410e879509ea06944658b9d87e62d625ccc5810f7225b439a808b0eae23743bb807f153b079c06488bb15331a0414f8090869f2b2c23888dd0eee25b41a785ff0c0617ac3e087b10f8e06bc54c87b9153a1ed425984a70f7a1efc292808b04561d5c39a879503ce13c445d8b5d0a9d2a761a785eb0f8e180c3d886010f7617fc3e088dd0eee25b403f8735070e079c5d44a99869e17fc3e088dd0eee180c3d881af0bd61f1c30087bb159611c44b6807f0b061ef42138111093612cc3df87b5045a16f4292832306f21d5c226855107920a0454e86e2869f0d3c0018ba512d923f61e4832306f2033c54c470183fa23ca1a7cb990f8225b439a88dd0eee01fc0eb822b0442074c3ca87b10b260d3c1cd835b073a1eec47e87b50e02040c3de4b99959625b425687bd0b061ee45c0c1d311e52b2e39a88dd0eee25b45cc8acb0f8615e42bd857d173e1f143de87b90f6a109c088892d0116125c22487950eae141c3e08b1304421ec2565cb9911ba1ddc4b6807f17461f045d387c50b0215fc5ce87b90f7a2e042ca81d50116109c0fe875708961ec4064829711761ed4340803515952e9e5d388a6975303540d780350646125404d8655053e19cc34086c50aa209842e3840e974f000c4b68391174b08b40474ba3914e2e743e285ff0b22)) (q (ReplayFast.packedGroup 6 0x17cc4508571042a094465847e590521a6c18c8313194612b42b285ff106207fc08d81d911aa32b234dc82d19721f3c64a8cb9105a15ec41185791062328c414806500c60c4c18c822b0d3615942b584b103951a6e651882d0af6208c414869b1392209416f82e705d215e4418822d148208643db8cb90f9e15f440d85ed0c0a20d440f823915da1a04462894f0962113c14b87e5100e11fc2c3494f994620b42bd882310521a6c4e488250af220c4115879f05be0b9c174822d148232e43e7806500c61e0c0e581a1090232f44a7469b905a15ec41181110d3532f62578b73100d32ee08d8b68997320b42bc8cb7844220c234dc1250d3532d606a8740994b0c5418b837707063292651ccb5194620b2653c3170632329a65ac82905ce0ba464f88231602317c659c315062e16046544cb192d601940f988a703c604fc21383690aed327e18a831716b2327a657c60d13a132b62c0881a995724cc40f4ca996b2206a653c2470bcd3296452881a99470b9c17485790af62c044184ca18af6208a64fc583103525ae18a831912d532760f5825a851f12c408d828e99370a5c1644c998af220b264bc57f104532560f587409927160c4114c9186320c5c41a85eb0bc1323e2538a36991b1604645c57f10710b461cf84a705a132263c28839091a20fa519c891119e2ecc55b82a91465321e434857f10a9321642a886309da21a2641c57b10a132062bf87d498ff1e242bf87909317043c28a898a98fb1e1c0d7884898f7152c63a84870f1131e62828515000d31de63b8c7910a211f44294c7988ee122442d4c778f121e34239878a98eb31d42448495101931d6429848f102131ce012827898e307fc5c14c6f8fbe17d43e94c6d90d6212c2fc886298d721642f9885298d30e744394a2b8b4228aa633c4ff089118c658686310cf925ee0f4897a98cb078c07c819104a1318e56c82ed05d616aa630c4b90a511ed630787b498bf142427f88bc98bb0a1c3b847f7891e1fda5f9c575088d2e6605f8b6f87ae170a542c509173126de0f389b693ff12a44ff4879867e21e228fcadd0a3d0d1e24a834694cf0e045424521862214824b4c30f14cd24662ba8b6e91cb0e04472461b84ea186a3b0c1e912311d6e3b0875a8833050420c403d807a25a24ffc1f913fd2f7e24f8bf2803712e400d4b2583ce2c9208ac1bd022915760fc855c9393108c4e44a6f884629ba1f8c50907e10ab601582ac97bb128c5ee4b318a0e2f7a581c08b16612b862818b02921f2b8448747ed8b421fb23f9c4290fe529463cf8a5094871edc5214a13905a284a4e5c5a71395313641a8005189926ae23e81af028d051604c89ab0289316e08c81d898b301d40204c5783fe076262ac29706c5314e43384ad10b1314608686ca989f0f4c1ed8006989b20d400386ca9177079c45d4c4b867e20fa624c3870131311e01e86e88387070c5f4491d80721ba208ac115123930966128157020e1ba201ec4b7007931161eb83410f8d256e14b84b712b52c1e24f8b069887180c4794c418b061f425c9c42308ce2a3c17284d3172530fe2c0885e987b01cc0218158849704cc12581e296df0d7c5b783609877224457f81e2987300e40ae4c3796b22a6c17183a913ea2d541af48e581960f244728085134930ce17282a6986312ec5fb81e5115e30dc40d8c3318621fa261bc89d0bfe12ec5fb81e50b0220c461986f7186312ec0db8c3098670424098858980e61622618c119167a2ee600b815c93ff2ee42ca4325864a035c208458993fe056206cc1e5168e07942c480d9186621945c18c310b2530ce0f2858916e203642bf8bd110a503660f2858916e2164c06c8c33072230d62c08838986715fc06cc1e50b122dc406c88571706164c2a58c31872a0e44614cc3117cd036661480d897cf16642f285e1032a2f9a614c59903ca16245c185930a962fc41ca8391186217845f3c54505ca0bbc26985c3045a0faa06cc0d90b1207942c885930a9630a45fb88150fba2fc45f3836d09b52f9e2388233072a0e444268841050e1dc411487ad035213c40da4a118212046437b41b581aa0c8c5b040d983ca16242a5824717e2136c18b8933036a03645088272836b091c6198061036a2f9a619c24709b630c61b68592985f02343774c2983ca16245b8874703ca30662c18c188da71b4c2a64c1991e61d0a2c4c1e50bd616243a7857f0e8e12d44578b5f8b021d0a489c1d90212046413e4705879e033c382461f86c60d8418082a68b13187c5fb81e51832244c59e84a9096a16242fa85f70bd617141588c2f1852210414387710452022437b8b5f04662632614c08d18521bda617c2b1167a15fc2c08839011a30a436a4c1586460e1c60a4913896a17ac0848119122530b60848119001130662e28c19096a17cc615c57f10a530a64c685d91149187e0f2861e982b032c1e7870588221c142d7461f8bd6187c08481190236244a5afcc150fba2054426885f10ae304c06a825f064611ec2788b5e92271bdc2bf86d48c3f16542ae83910b2a07645f885f30bee17ac30f8913045202240e781311662160437b41cf82ae01cc0e74bf18266093c0f1491383b2023c5de81331225187e1b6861e922717dc2f5823118422fc44894c2781f60762612c1570032056a30fc5a5049a187c0f1813306d21514611c4d90aed) (ReplayFast.packedGroup 6 0x141c25784489a0b07a40d082629a0715e45794d01860233fa1a5c3d707ca0d2c5d38577000a001c13f4cff9662141c152802513912e4e24d8b9299fb17fc2c84cfb821204643744cf983b2046430f4cf783e6229c2c984a10c2933d60f88135085604246324ba78b362e9a66ac42b19a90b2e00c802505951c3e045870e99e7023456c4cf187ca33b2677c023089533b600280070ddd33ae2d085a3000d04be014812e99d31414226497b892e25ea502c5a11409339e2d184030bd1048e15181230899339628484ff14252afe2d18abe99c708cc12e411d823a042c3744707822e1c1a670c005000e1b525c8c3d9195124d62cc8b90837b04540de89350dd1337e14c836299bb24045094cdb98de15942b3c07b0acd33661ed8a1299af168c6544cd5827611aa669c77d195133464738262999f06bc55d4ccd995224ba31fc63f0515311e09a898d188e00f2665c94b142533262cc85ef0bc12c8e1c18b22932b0f4c4ca4cc78a7e10a42374cc588e22622661c503089933062d0877c997f108c2bb4cbd87ca32b265cccb710a6122c4084cb7892212144064313868a0ba41894cb580660262659cca90895245e2bb842704f1072e0e58916932b0f6c1c68995000a09ec4524cb1871a32a45d44ca187c23282656c005000e1bfa655c497091a2032654c2a3053a329e0038278994b001c00286da99470f94650c51112493116211849d129231145704c9f884e15da5dac39307ba2ed264dc3e107aa284a64cc0c9012932460d78c90992f16942bb4b058fb214045824c95892e124c4084c938bda2c2a648c493124127ce4f986fc97c30e545f04c6f926e178c29e8066897f205c25f879287c720dc1f1876497e72fcc6374c7990b217d44224c4f80fe02525fac423022e112a5f9c60f0bee213a5f1c281057926f65f189bd10d92f8e2f585f510992f7642185eb10812eb60d48aa496ab14e42344ac587ca297a079c357089e111c0798425000a2b62526c0d5175a09724abc9570a72076c2364a278aea0d442264a1f877a27d250ec29717e631a250ac4df01f126be1c389f68f8f0cfc3e3406380c631e24cac063189d06de03181b6800b018c00241b380c606ca003c063000d253e0318a1c8dbb018c36e493780c6285247fc06311fd072603181c890ff018c43f48ad80c622b2033c06300cd246e08a89370dd123665ef8972906b108c14e85770b4e16a4509403d893e00f214ac13509560e4c157896108d610a42158a13052a1ba2418c387012920b61af802306c12096031891a903f0f5c1f28a1290370d7c1b0892716a900f62118bdf007a30f2403c37d0702202a0adc07500f6056a3e7c4a909361e223dbc78b10a21e7e0fc8bce8f0712a4253877e8ec712a44fd474197ba128c15788a5143e0ea4509432d8b3616745094189895a062214ac295065a0b22277cac510d10c6630588f6862f2174625883f10260abc0e588a515360c561d98576862721043b883e707b222f2174c3e907ae0f9452042e793ea21020e5c42b0aea0abc1c788a515360ea448c406590ba12ec42d406380c620b41738063105a01940e5874105d2018c41683130e82018c41681cb00ca0e3c174c807092225dc0f587b680c7018c0fc8783106213bc300881f0e820c5418b8b5910360c640e5894f0f9e018c4ed880705d2149423d822b0f3e06a4533822d0ec51f963f2826089df13bc0fc806289df0c5418b8b591036018c5b88c9289cb18042c9419f8362067c27284ef12d11ede4a787ce86331e0c41888350b323242032c94f0f0620c403282190f6d01960e587cf00c607c43c1883104561e7c0d486fd0d0e1bc4467820300ca0c6441a859917ea17bc4ca40658f6e1f3c0e580650b8a062c12888d91049265665a881e86331e0c418831904bd0c4e1898ca092d7035c0d88262863308cc11c83191069253e3c18cb691b32754031431380c60c5418984b719351e0e6598c9885d30ba4412406380c61e0a46ac39d16a523060fc85ab872a2f3a174c0630f0604d42548a2685bf06bc12d406380c620b42bc82df196e1f3a16fc8310b5608cc18c82df10690b9e2be881a85bf0ba417382df04720864521412f97c604ba2d5c063105a16ac65287408b57018c41681e903960d1e0d784931112161a18cc317063216642f44063868e072c17382e905be16ac3e781af00c620946598831045a18042f582191482207c41a87b7019e20a611c88d88d370444092827c81cb01fc59e40638b560d1c0a0831500c60c5c34d8831045a18042df821901ca2d6409e469b8d36325a2d5c21d068e17dc41a86031062183c40f814103960b9c17482df0f3e069427a82690426087c2d58a41079e16bc3848673192e072c34d8cb1104a208e23888c0868f2d241a3881e8b8f03ec4e64347839623543e781af10460c5418b831916b2206c47b8377072e201c3a08495006a293406a8233068e179c41a85c7175e07cc41448d58e8229241cb82df05ce0ba410f8a41039626bc40f8823062a0c5c4038995195120a655686cc9047079465581e5062a0c5c44a859308e22d641cb881b100e1d040f387cf194e20d464981cb05ce0ba416f869b043a20943cf8525034a299c10f8a408fcb2d742a8469b893625aa0e5c69b0396327c41141cb80c6328c414831306321a6c256856900ca159430687e50396)))) (q (q (q (ReplayFast.packedGroup 6 0x16044bf8d6b0e9e085c3b88915079216042e28253068a01ac0a2879112fe35ac3a7837d01aa08cc125898d042e038c3b88085134e194414f865b0d021b1405982630822011c0cb831b00ce1cec37b41458b8a094c1a2806b0b021d3c4bf8d6b1ade0d3c1958771028a27e440a8035158208a43d64ac186fa03545608a4a9adf1714129834500d625fc2c0874f1ad6051448a8d6d842e1dc20a2c2390f8a08cc0f1812706fa03542e2825313f2205401a81450342344a6b5c74f04a6079c3c88c310c2a2dc40e64d6983b204940888c629acf043435e49f9872e27e26b2c28303d61faa6b1c65b0ca1358604486f69abf16043c8497f80d625fa6aec581185935463b88d0f8af21dba616c57d10d125fe68187ea91e315e443148db9a1e15aa3f5c58110d10a0e2c0874e80d70a0c03588f112fe02ac06480e314d61fac0f38787137e08ac2ae88490f46236c42347eb8fd6265e115855d137e1e8c423884903522a0a3f5c787010a032453c81a10e470964340829f132e202c10c87bb01921e1c0d082590cfe196c33e88cf0e461fac2d6813d0b960ef42df852d018202cc44a80a30092013425c8521109125fe035822d0ecd23c603587f58afa212a297c0c90c5e3562035c28306fa0354116822b0432038c4bf834f0472291c04283c911e20c3c19581e503ce24143538d5100d6157439387f510b630b459e808f002e35740ac815d024e065c297825e9abb12d45504d5183ca08642d68d47827a1e342df8440920b1dd46188bf70aba1ea43cd87a713662414538432b8792021411c832a948f08641a78239045a035456d8a4703ce1d4c4df855d0eda236c3b54a4781aa0df410c834f04720974340829f15b608b452389bf0aba1db46a3876a948f07cc10c822d0b5a1d4c09e80990b7e00d4523859292ff0864115822d05061aa4042897f03ca07ac0f3882b0f860d3c3d5878f0d4e218c4e181d71a7735446904d25802e023a297c67d0cfe233c076865b0a5e221402480b2965706dc0aa49c399f607624bfc22d0d5224542be87c2922b0f24042832b81aa0df419546a98afa1dba353c37d01aa0f2459581a91a7e097c33e867f0d02233c32d829f028602cc02580490c66024a1dfc32311c90cae576832b05ef1a1436480d506fa2cac17b40d381aa034c0d6897e86571a04342829f0d92349404d41b183620c9c4e1826085ef0df420883bf0cfa19fc34088cf11020a7c1be8ae51a76026c1a482f704ea0caa296c263122a02ba195c2b51aa60cac35486a70d3214b43204d5b91ce0972035c3c9010a03541be854b1862097433f86810d0a196c440829f0d9202cc035834896570fdc478406b802a01aa05dc08503ce194414f865b11021a04059834904c609745958b25002a0bec0d080ba9ab3021404a4d578b7a113a141c57d0e9a0a0c6aaca6b0e8a35543988c31045a2fdc3a5872f0e7a08ac06783c906f234fc3994d5583ca086453587450e361ce42d6822d0456038c39787330832033c1e481a1171a097c1bb867d0d0a34c446786c9072e104439e8323064a0c743a5852b14ae1d226a8c5070962113c011808e85070a0c3a586ad1aa226fc3984d518bfe35543a2822d0e5e0f246a84d558e8a0de44ec873c9aa317fc53587450e361ce42d6822d043234bc071872f083219f434280cf0b82233c36488f10b9610444ec851d06361cf42b28325063a128429587489a5f08ac695c25b03421cca141c74514d60a0c575c3c915d129ae11c893f84320d3a141c6ad0e8a0a0c1bc873d15862a02141c6ad0e8a1c6c39c893f00fe29ac39881ff045a1cbc0678d3107ea0fdc4ed873d13661b0436686c3119e1a1c4408261069206c41418d2e94d724fc3568a81028216b4535822d0432038c1a7813d1a2e17046a84a6b8e8a1c6c39f812103aa04443998aeb0e5e033c6988d3f1a561cf453a8748927f2a043568a6b127e1cc2535c6ad0e8a16b40a0822d04560864071872f0e6604f406785bf1a7e29ac39e46ad8afa1d3231cc423176d01ae1be83490822026c03582f7056a0cac01b86390d59354e2e58d530b9934ae23e8d2a9a032c2c6808b3086430f1419084109aa70fdc2904d5193261d226a7c425089135361fa85cc86f70e241bd87429a9712cc227844905362c3a6a4c69b06c5351e0d48a88998710946614ba386822e8a6a2c8af1a8a23ca67cc1d9023633e2495c4a51255350e6a1833f13b62d645e7840505c60f5c5ab4d45897618526a1cbdb0b29200e24384f10646200a6a0c9db0ebd24ae211892a9a7f06a44d98d3d91ce097a69dc311061e173a69ccb1503b134de25989489a6b0f5c6544d338536113a53fca7f15d934c61e480cf11e134be29085ca9a5b0de44d94d2b8a4a06bc1fb82610fca19f419183271122192a694c5ff11dd349e08881250db534960358410997b0f5c65e4af5835e2bd45d7401f803e0a9a691ca1910ba120c4094b15824a2c52690caaf107d193632686f89a3f15f45034d1d826226342138c65041603e2072c0fb01c9346e21284e09a33085408f810d18c52f260d78bc89a2f06bc5444ac587ae2b1268ac51d0b9d344e10a87ac9a230a5c25782c89a1f0c6c20843bf87ea0efa67ec4bb19f9343608381b302a9342e2bc857b10ad1c4613e87108a57172c297852b12d131f64248c7d151134260d089d29a0f) (ReplayFast.packedGroup 6 0x17fc4794d739ae21d140d783910e1e1cbc067882904321cd26b8c39b09c9245648a8d6b0e861d343a48d71094222ba6b8c5ad0b8a094c6b886150fc22ff26b8c39b179a2ff248acd6b0e8624543a64d67834211f44374915922a22bc2568bfc9ab32e742e64c3b8c162e7a48ac4510b5a171412989150e9611f429281af10de1ccc0908215167a1cd4046823914e21bbc38a842718ca197c57f486f8a4a13d42a780830dc208cc61d445788fe11d44064029805600a422b46b984720d3a0c6c57d031918de4378ada89bb137407b842e87271ae431b8036831b35640e68d6707261e3c0f8822d0ede0324535822b0f5606a42e2834504a616ac130867d119e35c409a818d138535c6538885c872715f40e68d67157207346b98d751ae20d3c0358d5903ce06bc6b389b112fa19f43408813119e199415783930b9a172c1f9851d149e0dd4238849d0aea21542378127028e040c3534d75839a35640f381af10ba35c4544834e9ae708e41a78d718432359a6a1c005000e2b62677ccef0ffd239e1e480cf04be239c6964707893e1c1a68ec10b1a3906c606b81b08e830e3c3a04c9183d2324231cc49f0c71348e1c88d42943b12cc50e4bf5893e2fd24c5c42713150dee203837a997b05046914ca187ba32f263dc5ef1941317e1598c7a860b141c62f401f860a007a383c4230e0d35be3a684930e6135b6249814c9ab315f46b540cd819a098a07fc0c91ab1000607f80009ad707343a64d678b0207346164c1b8c02267a0e6c1cd183612d4035839513f5162625a81ff02361622334c6010cd1306e60d806b0c0219a40e64d6589aa10ba615cc2b10c935861cf8b629aaf2ff43a74d478f52345c3d34b45873e13960f984e495531db468b876a92fb2d144be8aaa839b01ac0e684ef8c022d220e6c06b039a160418cc585080e13bc18c4a8585ca2a1200dc39f1552006a05dc381017524160f9890496230314588491181d224420e6c5811a8e01ac0f98aa10399025e14f8665012d2a364c98a8d08d102ee06483d101762d126aac0350299133626685b115b9351e6a38d5e8067034401989f69a8f351c61f4d538afe21426a3cb15050616ac03581af15120d3c2c08585080e13bc45382871ad934ee1cf84b30b292f2610a82170ea92a0e0d78a82922b1d3c3a5874917921d1a3d8c1d7026516ae48a81eb0b56079c3c787b100d60d1469d8863127e348269dc1eb03ce1e3c0f28d3b03b2046c5574d3b83d6079c3c781e50b8a0d14129818d03d6079c3c7822b0f5606a42d68131026a296c42e876f019220a4195418d83c633ec10c822d04a2023c0c6801702a912f60db87f502ad04ce25e81b717d204cc0ab4be9897a06dc5f480669a631fd40ec4d2f8262055a689c98d0dd132d614a885c8f6335942d5c1e500d61ec448a806b158207942d58c1a977b2ef461e4c1b8b02073258ac58110c92b060f38d5e95430e545e6493f823624fa548cbeb1426291e1f085c2927f181449f499783522a7a4bfc85d1686203a4a2c21918c9069e06681a704bd09de13b8452927f141c43f8b68922b1ab40f2806b0b021ec43a749058c1624ca3faccfb0f1d1c8e3bb82170ea514ae08d8b14878b05dc3e2822b0f2905de10c8d1281a7034c0a2c1130212046435a40d38eea047c6b3406b80d6160442681770f0e034c0a289970fe9034e3a281eb109630c442480d3035216044268a6b045a2a8c2ae8c1a81a7034c3d1417780d61fd403582530e8a0d140f3817701a61e8c0d081410b022134116876701c62a8c042872281a708ac06943a7822225120bbc06b028b08e43dd821901a71604426406b8b0201ac0bb80d3028a0f1429583a68d4f08ac3d5452b81f60d140f2832503d60cac415878f045607643d5807f045a1aa43538d3b10c50f160a280d302ee160412583a7985a08b448a86a8828b1ab4069c1f300d603ec2c0817701a605141d38b3d00fe2a4458643a78e9e1cc4116872f15da033c1e486850d92276c4df873d1a5a1d2a0a2c0d3078a05dc2c0806b01f6094c1d38145045a038c1be8345148e34c41a7830f167a01fc06a83c9045a08ac48286a70a5630c4047802315422dc425a8d568a570d146a3414584a617140a287910c2a267c0e643a78b02094c1a2852a81a70f1449f80d3074d0bde6b0877081a70df40bb858100d603ec1298345167a01fc58680d305ee0ef420c80b701c50e9e12987390b021d3c38d893f078a0d3c0bb806b01f60d1459e822b045a34bc03f87330e5e038c33e867f0206033c1e48419119e0e9c32d87470b7e02cc5e38049009a354c3a5493f8b02094c1a281e70a5735543a743c582ee160412985c504321d3c10b8771050e24540a2861511290c760f8879082ef01ac2c0817706390cae49f83258e9e07ac434431d84720d3c10c8c2c8497079c0f4874c82ef08e42e2834f03e603ec12981d900fe086410a82170e9e1eb45518771050e0f242c88615028a269c328829f0cb61a04059817704c505163a781e718621e42035c253068a25fc0f985c504a60d140358581028a1e444bf8d6b0e9e092c1a78239161a19f434088cf053e27e440a831d078a172c28e85cd06fa03543fe872b13fe217c65a852a863b08e4586867d119e172c28e80d506fa1a1436485cd0ffa1cac2088325063a14ac4ff885e84971714129834500d6)) (q (ReplayFast.packedGroup 6 0xad453c428598ea104c14281cd10790a1601a81e7031a06bc41c87210fce20dc46680d5070e0c8c4db868313762bd43f28285086619cc1fb83f512a2148235bc4ef003d104e404818d10210fe62b9859b0b3a35aa18fc1a113721fda0d6ca6b003d02b60fc8d228067227441e401f803e21a420980330b8a094c08d81f103b234742c0883f010f0234374406d823607c445e8d128067007c3c78835069e00cc3d5806d04521dba036c01f0472204c48a803503ce20ac39487f9019226c433e86810d0a19dc467829f0b9a172c1038205013e028c0c184cf010e0e1c1fc86b70d76024434c8647015a0c7c0d6806c810f03244d7403395520cfc00f8835069e08e440989150f1e00d40f3882b0e520684573867d0cee233c560876f0b9a081c10283a5017a05840198377070e021c4254033958e00cc06a8a68958320d40b98253015608c24d7c1e7158d25fe2c0883e906b007c3c78aa9003e204c48a803503ce08543d581a1106a212c06a89ae906b007c209833f106a33642d3877c906b0e3419f8ba9106a25fa554c01f0fd620fa550c1f10116270a54cc08b1b0525860f285ab1a2620fc08c88bd811a0762393c1f1028204d425280670fea01ca209c01f190d0c660818c0c817715fc434401f81760c6400f85c504a607e46a281cd1081007e05d8319003e24543c88413069e08e440a803503ce21341c38ac88827171412984130936108c0e6884107220cfc2c785770c2a169c2d483051999104e2e281cd10820e4454c43198176007c18c884107361e7c05d879101760c64420839b102a007c48a8b6110ca1c9c1a788bd08260ac245ec33f12c225fc1ed88bd13961df2393c1af03ce08e468b825b10be1a0434186650ce61c9a18cc18d06322192546c509088d06fe04686fe817706fc05d801f151a17141298d7f15370cfc5ac8a9b07520ecc48b4a99867e0ac45ac8a9b075216a448bcba9105a245a546c3910175295e2d48576932b16a46544413884623ac19f85770b4e35cc209899492ff35cc19f89610efa32c2437c47b08fa1dfa0dfc0bb0736007c3cf81be8e4f06bc211849b006a12544378b86837f1c9c05d839b003e2d840df486f829a03ec0938a8c837f0d3c11c80bb003e171412981f3114e2f34238886f0f161e340df852514e2048452b8715011a197c35e842715fe3192437c01f03e62f34158834f017624540f3897f1a8e08a45548239122a079c43789b092ff079c158823910de2b9a460c035019227da393c0bb0e4e007a3b1cb9d156d1c9e48a839b16c21c9c0f988a7179a085423881bf0ec6049c0f182331182204456087a9006a032452581a117aa26ea460c2b1035e096c437c67d119e35620dfc1bf0f191d8e0f98215122a1d8c01a897f1022359c3cd4763842a1d8c56087a9019206845bb82628ec707cc0d7814d0cca1a0445d8bc91ace085c3b5472783ca079c2ca8bcd0f1a085423881bf8f161dd40d4886e817702ec00f89150b8a094c39384b5039a202441b899f0b12046c0ff80d5070e18546188763069e08e412e8681053e04c459e8b0300fe08c40df809a8ec7046c25a81ff042e07640ff81b71772023a393c0bb003e24542e28727069e08e40e68809106e1e1406a81e704ba1a0414f8bab00fe07cc6b44727839a202441b8785006a03541c381e7042a1e840c4c1a113ed02ee00f891501760d3c11c88c10ec606240e68785107a07cc5418aa1107502ee460876301761e140c689050f1902ee5c480c90e4e03ec1ca8b610176202441e8035167a22ec03f8a988177063405d4b89872a2d84560818d042e1d92560c2170ed91c9e1ca8b61158220f405dc82710221c9c05d4ac1831a06bc45d8809110e29923b1c1e715821e122e7c281175100ae015802705750b1e185830d1711007e6bd8915058e0e4419f88570b8a094c0f98d81114e23cc18c808708e221943b880c918761e4467c876317b6023442f8b590dee14941f98413021226340988ba90466007c15385cf06061c6438a86870ce6097c4cb81970f5a05dc6c281809877229c2388815006a06bc0f380c9139a22ec5eac0fb0d022cf414f8bd4981b06844e642c79af61714129857f07220cfc6c4878903fe351445788f317de30ec2388bdb10a2214c5ac84131752361c606898d0262343410a825100c20b1a6c4cd7b122a1714406803503ce0cfc1c8825303e636044538087187611c43b48853019222ec0d78681139a0a7c07d8bd51679303612987a5181a21ba4dac1af12f226d44664b89881e2e2415d4d8786be20b413c41bf805a06fa6c2c0f718c9360e4898cf8801302340044d81872230dc6bfccf7056130de1c8833f186d35f62bf88409af707346bccc8b1081319e2128c6699b30f4c66c4d778c0a2c2a6bac3dd0c0a206c43d834117d503360d680cc906b20d4158443986be10e42bb4d738ae6169c2d48d6b99520d7a68cc36706c20a6413e4bfd884a13fc4a44b618c1623ba48ac91503e61d3244dc489020613c4525889b08690ad627881030cfe1a0434186cf0cca19cc21a814f056a154a52bcd1903b1245648a8d6b0b8a1d0c3a6873114ae1d3c6b88d2294af1cc41c88bcf17f924566b589150e861d343a78a6b1ae21d146b9874914ae1d2c0d783910e1e22bc53a8bcd0e5e11c439e8747019e0c8c115873309e22d826b9cd730e96) (ReplayFast.packedGroup 6 0x20a418b46698d6e173a318c01b0176173c00f83990d3e19a44318605066a18c443d4669803e02ec48a80c900361a9c33481e70f1e08641a7882919691a9e0d486a68cd32454064801b0cd2098433e88cf003e02ec2e7869f07320f741a28219069e062c42e819f189615da34fc39907ba15cc34f832c8cd302ec00d87c28b9f006c41f806b0176173c00f801b107e063443184af0a0e181443f84471a0e00941d386e88c6318145f585c112c9173e00d8d208b570214485825c817716ac00f80bb052e006c434863110960d1448a87e50b2e1e3c0f385cf161a19fc44b8c4b0f8e0d8c1de808d0b5e2acc37484e315f5173e48a801b003e16ac05d87e50b2e1e3c0f388690c62212c11c834f042a1eac0d08aa50cfe1a0c44b86730cd2218c25782170ede0f3c2e785ae8e831d0442e47e58b561ade1c7801e8c63006c05d801f0b560e6448a85970c621e3c0f386b710c62a0c38bc85d156625ba318c239069e006c43480bb003e16ac1cc89150c62085c3d5876f0192165c3c781e70342098c33f8683112e19cc33488630d6f12bc3e38bfd19b119a627a85af077a21cc2ba8ab312de247c411885c8b2f0a5c25b811b08962d4c2b885968177006c05d88548c6308e410a834e8177006c05d45cf89c60e9c5598d330dd116ae00d8869003625fa2cbc42719e5148625988a689cb0e74259801888cb17fc4ec4285905a0d7c020c291194d006614b82cd059201d40208019002e2d4a0cfc5750856361a00dc01f072e2d8c232828504320d3c11c82530036245411680e3154608ac00f83970b5a229c47b84b9094e16fc09e8ba905822d641f9819f03ce18c20cfc7750f1a067c3c5446584a6006c48a8285045a038c10c834f003e0e5c2d6878703ce11944d185950b7e074c4fa841888cb12e42538c7d108d0b460d4878c850b0b4414288f685a3006c00f85c504a6185425c88a7050b0e5c00f41cd8afe1e2200dc01f168a073400f801b050a074469d428589660e7c5a981d31a75006e00f801b18561194168834f122a007c142839f0a421eb41148771155619f4467818b09ca217a290c01f073e14842bf87a504521da2290c01f122a2aac33e88cf031615fc272885088cb0b441a78239003e006c1cf825302e608c404589e705022d8c61582850352096c33f86cf08ca215c3c884f10912040c21a42d1842e0b44277c7690afe1dc2272c4a7114d0b4610a891501920b440bb831b8afe1e92168c01f003630ac00f8d61003e0a140d482630d0619cc33f86cf08ca215c3c884f10912040c18c8553132e10d4016831b0a4a0a04168885e88cb007c2bf878903e6359c5398850850b007c48a81e717ee31fa0e6c01f073e13940e6401b8b2e07fc00d41cd803e2d0c6bd418981fe1dba056ccbf10b9007e48a80ad10260734425838701aa007c2e287c3045608b43d5876f08ca0a142908aed0d020a7c0c484ef0f1d06261c380d5006a0622290c25303ca079c3c789c31a3a021a232c0ad003e08b43b7822b0f561f0c48a8813039a212c1c380d510aa119457684130d021e3c14f84ef83e2313c4e14465850a007c10c80ad122a171412981e503ce1e3c4b089c3011a075c374813119ea2ef412884c100c2010c5954285815a007c116876f0f8620fc2d58284882700d418f41cd815a007c0e68413107e312c1ee838d1b0e0fe4219c4271165104e0e68413015a007c116876f04320d3c4098915031a25f4431893f0f1d104e00f80ad122a171412981e503ce1e3c2d58d1d107e270c67983dd071a0fe20e6c0ad003e08b43b787c3122a094c42a81cd136219f4467828507ba0cfc1c68bed1b0e0d7c17e82810606104c4318605144624a420b807707e634542b54413815a007c116876f04321f0c48a89b10cfa233c11587ab0b8a094c538889b10ba33d43c74285922a26c4340829f015a204c41f838101fd073600f8219015a24542e2825303ca079c3c785ab107e312c4e183dd071a075c6c3813119ea25145de85711aea13020cfc1a9105102b600f85c5050a067c33480ac835b0c8c526419f850a007c48a819f1836267c08d85ff04320d3c0e68837107a06b441d85bd132506b606a8253105208ac608419f850a06b400f89150b8a094c35b89bf082608640e688390e421f9c41b883d01aa0e1c0cf883b18e212a40ff89ff115a11945db419f890e0c8c2928a710e2e1c543648673175e2eec0cf8550850b0a1400f8433039a13bc3c24433850a007c21984ef8b8a35c41c881f315362f341584433850a007c54e8915003e0a1427781e7035a17142098219069e10cc41e8837035e125419189b501aa1f941548525172620ea219c1e7031a25f4116876c850b0a1448a801f035a13bc2e281cd0f0a10cc2ff88f488670e4438787530efe1e1c1c380d50f1a317c191843313622934340868507e61a5c36488a513660aa41de85cf057110ce19f81e5115e23cc61b88c709850a1600f82850bfe23d435b801f122a10cc01a81e7039a20e441b848f01aa08ac18c87a0886707344044285922a06b400f86b718ea079c2e2828507221c3c219880b10221d7c53f880f0722203419f81f3186e229c479845b0aee16cc5d482810456226c3cd443387221c3c55181e7006a10cc4248387158d10ce01a83910e1e2a8c0f381af04c21a0414f8c4903ce06bc5518261108a))) (q (q (ReplayFast.packedGroup 6 0x100c1dd85e5041a029a005c1770192000425f800b0c6205dc297862d015610042f0853f193610042f0853f1276093425c8437142512e663d8aae80171fe441587290c6205dc25c852f0c5a152c04280c9000221742c483770702002c409824f049a24dc19b8401069e01a42f084170a3a15141de84c90d4e096433f86830cb6030404480b30142028c11587ab009a012c47c887d025b058409686488b1318c40bb84b90a5e18b42a58085019200041a2840112761784127854509a613642e183bd0d4e096433f8d21156622044ce452f819200043f584bf870616aa21bc343086d12e62be8863077f1fac0bb80ab0c6218b41df84bf08022cbc54883d5097112fe5a8824d199512e61a18401086f029c1dd43bf8a1a291a0bcc5810ba105de0bb81eb03ce16042e88ab901b208b43a9417782ee00041df8437154612e43b785eb00021d9c55184b90ede0df412980e302ee16b41a28179112a1db412e86830d0a19cc364821915b612fc3a9813d13d60ef43af840b094e0fcc5f344bf8ece07fc6a08b7110061da225cc88b116905e65e881f30ea62f1c0bc87690ebe00d418f8ada88db32b4280884888bb2b84580850110a510de1168176835b0fcc0d643bf82ee08b41df80530edd0efe0bb822d000222d437e8687077e18dc3b643bf82ee08b42f78401165e0efc2c18768877f31ec35b8a4085ef0ac412b42b78942255c5e942578bea24cc5f0857303ba1f9212ac5f30ff6128429c846d08d20dac52c41779aba16043b882290f5a05dc029884d0002068406a825906fa1a0414f8099006a20540f985830c4505e625c8bd282ef16043b88d5d03e608a43d6879117a221940bb884d175a1a0c33989db102a200c42b811b0b122cf409882f682ef014c6ae40ed849a078a02ac38306fa212a000c6310b02000443680550b7a015400086310b0221b4119825301da26f430085ff182e16fc0f9886d04320d14116877301c604f44c689db10ee1b2c40b8b3d0646008c4728859096a113a076c0010c62271a044c0c9010a02ba02ac0010c621604436862d04660154427808903ce07ac3c9886b1862208c449899f10ce1dcc25f83bf10b1022631880010b0221b431682330afa21ac47b889503e60da40f1857708ba03d404484371ac9022600086310b0221b431680550afa21ac47b8397102e2254427837d01aa170c11683bd0ee6021429786b30d9a26946968c5280ab00043188b49138d00764938511125d002e1c1837d1276212a000c6310b0200040f385d10c5a095412b81eb03ca08cc116821904560d3c3fb8235046e05dc318862d04a61dbc0c4840701c60f241be878f03c604c45f880850e521fe441581270c6218b437480670016046403481d90c4e007435f805510c6022436086cd0d8618bc32e8881012602cc44283490c660adc076817911f902261e4837d010a18c44688d2d07f618cc1d28089012501560db83b500aa1cea2e8c32501b21e42239c4730a3d0cce1d885768113358c2ad40018b0208cc318800107060df4044862d031324ec0bb884a811321a4029884c800300040448233046a15f4318862d12760ccc0bb86a710962a94340829f03110fb62448103028d06261168188866718c4316893b04a605dc425882b0ff21ca443180d50bda248c63785e50bc6217403484030a6e2fac492822d04560ef43b787ab010a00e43c780ff0c9e194432d8885025303f409480ec82ef17ac44d40558bda15642f14001811200041018581185a16842d185710b0208cc1a2825300a607cc42681e3024e0ccc43283ed0f2205dc02a89eb035e08a42e88815154a1eb464788b10d02217c42b8665020626aa1f6c1f313b6263450888150dee2cf419182f700462394143844b10ad0cce0f981e30be6227402a40018afa00020bbc0e307da04f2000c58101121ff4417872b046e08d4101823304a621a4199889b03e603542f981e310ca049c0bb879113d606bc40a8aa513ee29d445886810062215c63b829f0cca190c0a38001134d05de43481f3131a2fc441186f700ce1dc41188287184102262c08233011205dc1c1837d069e0864199c84d0fca21a20bbc34f066622f410c8581109a03540bb8217175a1dc43408085121122f62c0808904661f9449c85ef18590cce2c0833310ca08643e0455b879202ba199c581011208cc1a783330be6226a199c2191ab902de10c884c811316642d287c480ab225447b839706da179c0c98461027e019c2a2800301de001c199855b008a2cf404780b700a9014e0f985f5126500e60f881411426218c68987f5036e0ccc029803903b201f404480e280ab015403e48ad89b210ba411c1f3131a2b6441181191679226e2f2836d11ed20d60f38b2c876b07c46898067023230e2054c3b50151208e0448ad882fb05f40bd8013009d1fde3d787ab01b21dd23f2c5f512711f0e2f989d88f6307c409946b78b3a0f546bb469f8c621d0a334c57b062d18c62be83168b9f01ac3a1431780360c5c3b780bb0b9e007c1c7870e862f18c418b8915019202ac334869f003602ec2e78345003e1f0c10c825d0cfa233c62585cd07e6029c178832d103e16e42bb842d0dd233cc66f432d9752361c148832d19b91a7e00d801f122a07940f3878f0f62270a18bc01b10c6171433480bb0d4e245406485cf068a007c1598219069e) (ReplayFast.packedGroup 6 0x441f833f01921fe439488311026165c42a84f1038e0ef440f852d01822e9c051847310b9071e19f85990aee24940cf832d154e2afa026c78f03e22fc42cc840110f601345538cc882a7166419f81f10aee083440f842d19e6270a036c001107e0cfc3b780c90f56094c434806d02a6152c0d484f50c32098c1c6867f112e16bc1de81f11b0e08c4126898c82a7000441f825310c607c41188bf100ce169412681c703c626341da815303b733cc0ec406d90d2000441f876f01921eac129806d035213d4131867f112e16bc1de83cf10960e342008417083601e406f406d800220fc1298863067e07c41188bf10b4a093464b87270bc601b44c688ac83630c8c1c386df16f9058e0008acb101207fc4cf89331072058c41b40f3994616642e2850700962e64079401589ea00545d6409b8732165a028c22d00a2026c3c881cd00021e140f9808b1a7106262fa839b167e23ac17b41798be60e444774163975a2d74401409b80a207e40b1809a82ef15fc42241639782022c0adc913072233e2096c1f901ff12d4457409b80a200044208c8d0002094c0fc8b47096a046c5f88b3d039e04c45814055864611ec2a940518f1e0004550883e8097166464940478bea2e7a01bc57b0f790036031844c80171abc1a44001800218c4005800d03ce07ac3c9886b18622fdc4338817006e16b4115822d0f5e1dcc2ae81a910c211ec023885909e223f442789bd1691011e1168773102e306c473884e806f18c4005804a801b15f40058631008e213c02a8867001a1e4c4f5881710d607cc45889ce801b18c40058047109e035402a88670002097433f889710d6050407f886d13520df406a800104ba1a1436483210d020a7c33f88810cb619f4318800b100220cc04283c90ab602cc468809b159e06c46968349074a003401b86330c6a18f4346869900a20a3427581630a46134207fc6310016213c12985ad078e18542d788831125011e005863110d6101c0238b4880ab18c4005886b00aa1e4c318800b120a213c1be80d50002094c0f980ff0bfe09744fc8681102e0a7c46e40ff83e618c40058905109e035400089d9178e205c42c8035138a0c7c3b982290f5d0156318800b10d607e467e804b8b0221b200ac8990b5d002e005801501b2079c0f2817700a61e1c025878d00aa29d43bf83230b0223942e887cf17fd0156005801503ce012c02981e5068a16042e885eb1851012e06c81e50be61102023c581137900560058631008e02f40bb855d002a07cc53a804b0b0201542f58c171abe27ac40a405582ee00540058631008e02f42ae81f314ea012c1e48001019202144038581112a0a1c316805510221dfc0d7803913060fcc23085e0817b17cc25082b70ff6095429c8bd306d6076c2f3404782ee02140648001008e269c044c29f11bd011e00581f3008e005431881770112012c1cb88b10b26160c63c4089802a002c0f986310b0226f45b885d6808f005400585f313b2201c44e825302ee02ac0718631010a032400088f7112a12b41b6836901fe2cbc328829f0cb61a0412c81970bae0f242c080b3050e011c3168b4d18de178421785590006011403e4055879203240008055010a0324000878d0cb2271414f88530d02108c24d8259125a06843d440559ab634b2025c80b0f0e261c424403991d2097200ac00b0bea00e4025825708020052025c00b02ee0e545ec8581050d00e600580390c6217d41cf859317b205dc2c082870c5a077449d403985ee002a00ac99b08be3322005c17701920004005838303d616aa005c00b02ee021406480010c6200e40f3804b00aa212c1e4812d0bda08ac43187f70d4e34fc12f867f0d021a1432d8881053e1b2404480b30692234405e83a5009200541fd8393012504b625c8038809705dc005803903ce17bc0bc40398192000412e8681053e00e402a80fe807317bc3f5400b801607940f381eb0f1e2fc401c837707020154409840100ce0cdc01f87f5083e2fa403b8a1709b500e600581eb03ce1e3c0f28bf102ee0004129804b109600e409a89d7126e04b443185810ba208ac35388e7102612ac67d81ce825b14e425281b702b615b201cc177001607ac025884b0792079c0f280c9000218c41a28253097e18b411587f70072218c5f381a907e634f420540398f1e08ac5f883450072141c2808beb031209340b78403126e1e3c09689070a921ec20c4c98d0bca359419940398f1e08ac5f880ab068a170c10c8039126e06dc17f8b2f02de04b419c898e825b1e3c1d082b106ea1fd40f08575165603e448e40398a962fc451885e30a6e00e4033404b801607ac0f381e50c62094c1df804b0b021744316804d8f1e04d40268c9b124a08ac4eb893717e2100414a8cc90fea00f40e7851908b20cc42bb8369082d013629f8ba7198e0dc42f0404b801607ac1df81e70f1e07945f886310b021744316804b154e259a025c00b03d6079c3c7840702ee0efc2c085d10c6218b40c4893700d209341a7822b0fee218c353885d0ff220ac3948085068a170c1de83e107aa284c264804b06920a04690887f02361132025c0850192000435986b10cba022405980c10142028c025804d11f221f4293812c877f002c0f583be897f002c25cc1e702f10bfe2ef83a905fe0faa005c1770016015406480010b5508364928beb0686)) (q (ReplayFast.packedGroup 6 0x352c40745ab811616262c4883a8b4f1f5c2c4c0010e91156e3c585850e92156606c802c8a7f12cc46a406380c62bea006c575001a09f2298c3890716211c5da880e8a5f0a5c5b6452d88462642291c48b090e146622087da8a0b12dc69940fd81fa040443e44fb879e0fb2275c12503b1072e0e5874889b70d4c48944c98b42308c2f1404185320102250c57b0f49118e2ba842d0509116e003800507f309e413e835e85f713ec0bf82fb0869095612a845b07ba18041fc85c30a22128222dc46308b51286281843f0b82257c52f44638bd623da22dc255093612cc26442559262116c6b882550991116e22d8575084a2b14634445b852e252448f850303ae2b141b3425587220cfc12a87d5084612842bb425587220cfc2188c3703e623dc12a8cf7114e075c04682190b7e116c2318c651801134628a850514bd1286220854b094223ac4cc84c985622a6a250c6150b660fe2220c44103e61f6425084ad0faa23cc62044bf895a03cc47744b98b021f72250c441112911ce2418d5488bf109c44f4441981211643e88441190111662c08c08888307cc3ec84ad115d10be2d3899484ab0954640833f171e1f7212ac8f7088209542c587dd067e0d842dd8ac5074e109454a844884ab1e7c3bc84590fbe301c21787d30e6e0cfc1b08363077a0a0414b87cb006a0c8c24a8387057a1a5c362866701961d64660825488b316b421785c50c2a12b4453442f83e610bc220ca9703b110be19f87d511da0cb21f6c4f50b5d09b634786aa836303540d841cb862e1a7c0e583770af215ec3a7874707ba108c1fc88b2839709b418b869f04a617141f681ad095604d40e543ed84da1d1434f83930e9e08b410c872f0e6a08e4576838f055e19f429888a487cf15e43a7426d87ce0e4c3a783170f321cf43a28317045a1cbc2bd87470846033c34f831704321cd411c825d0d020cfc46285770b0e09b4248874a87cf0e4c3a7869f062e094c2e281ad043233d461782b70ddd0e4e2bc831686ff0e4c3d9894a84db15c44f2859f148a16e439a83f10e7a09b423884ad09621d34398837f04421cdc0d682390b0e1bf411586871a550dfe1bb837f07f21d0a136ca4504da1d1419785710b6a166c2ce89e50a0e01b42b7869f03921cda136c4070b6a16e4522859b0b3e16744f285710a0e16b41f3874909322cc403682fd0b9e15bc39b81c504da04f21f3c571148a0fc42cc85b508a22a142dc859d0ae6141c1f3829d089a075c4fe43e7880e2af21dfc3d719e10ed62c187428743033c131439387fe33221b8c317108600043a8420b824a044413e8cc083231fb450280f1041606440b6423f873a26620c1c23f040a060c2e54333877a0cca1b5c7d506d315ec3ed433385020cc61c88ba8865b15fc3ee432187ba0d7a18fc1a507d90bfe252895885ef0c5c3d586030f2d0a56045829513fa0bdc04581d9166a022c14a89f5045a342c64342f7852a022c17f831f05ed0bfe11682ff03e6321a17fc2950116342c17f831f884e0cfc1b28cc119ae15da17fcd0b05ef0a54045833f16ce0d92168c1a105a10a5619f83e707b20fa404580ab052a0bdc17f85a10aee10b413f8c87167a00945bf42ff862615fc67042f7852a0f9c1ec808b1982284c1c88254852b02ac14a8cc10af20c4a15bc1f118b50a561f48d0a851b211c1c4874884b3035468241e18af21f720e6c96f0222049413d41ad83121de40f68736831307ac0f4873082bb168c1dd4153823612c40ae40f783de078a054c31d03b1022607b80a90421014e2bc8840805b0224016403383f223ca016c1e10f220734029802d072209641a781e10f2200cc12b878d03121e1c1468753079e0e4438f877b0f0207cc09081d911622f3403f877f05620e1c5ac815303590a36114803284b3085401942578be623ba12ac36317220d820f0c02d00a607e45e08391067e23cc4578bdb03c1083645783f317b62d62029c05300fe00b400087850066044c59e405380022104000802d0f0a00cc0008215069e08a4029876482a7032411b80950ca20a7c32d88970d02054a029c0c900022f4441e81ff0fce1c8440c805313b620dc4048387079e26cc36686c30d0e197444b8ad502a71fc413140ad814e0142048c0ab014d0226115803280a3100c178402d80661e3c000883f03e2044c11481d90ede01fc04680c90dd204c44c682331a1a00b40448090809b32a4226403380a2013405685eb0bea17cc01987530eea1e443c381530f1900ce02680ad006615740fc8bc105620e4419f81e196b2071e2e985d9131a33cc67c416389da3052056c04d11ea00ce00087a1009a1e1405685eb006502b602880010eca1e8402685c5108202b42f9890d107a054e1e78014815b0004420804d0f0a267c64640338002058c019406d99522a32026c0510ede03243d5878f00da01342f785ed1096218c5d686810d060a7c33985ed10c617bc4258001107e166419f87ab04a607c42df8577015a0e3c409880310aa046c21381da815b07c45f8833f17520d844168d8700fe075c6898131106217640e7881305822292026c7ab00a21e3c000883f00da054c43181a90b320cfc3b780c904a601344258bad0d0619cc0e3838f1026200c0d8885508f602b20e3c1f117e208641a7876f038e01fc4e141c790c62eb434186730d020a7c33f865b0352) (ReplayFast.packedGroup 6 0x1bfe43087d30e8a000441b81bf056e1bfa430c2211099217e650828481eb03d40f1485d8b3610a429a84e08e9304d43a4485b8a06256a428c23701860972423c539094a336a41dc83700021d12418c2b116b1208e1008b70901f0e5c51986b0838f0e4440387e5179e071a403c1410b0a079410087d90e960c5c0168866838f0ac45ac833f072216140ff880711e61f6418b81c710cd201e0fd839112a6282c61b47e387222a6a22cc00108b11c46211849b08951b5e1ce83628a570e3c1ba42e984f2088437342798dde011e17082eb05da011c37b82790dae284c190871105d214aa36bc585062e1b2c02386d70ded09e602386f704fa09fc0f58317169a1b2a023c579062e1b2c37480010fd216b4170827905d607cc14a804707de0cc200cc38f00311c4636586d78b322b62174c7e305d200043f486fd0c5e1b5a174c0010fd21bf4343827d04fe0b8417582ed05d22aac4648a428daf1c4403f8b0319321b5a3f1c5790ded14ae2c3838388e209e4175827f0af215ec37b86d50896111c57084930a550c86377827904fa0ddc1c187e306421fa226ec53d0492179a228c45109b9019652a80648a5b14b403241cd839a019217fc2ff00c906460c880648ff72d5403247f788a22a9a00ec01d00c902f605e8064833f067c03247f3949e01923f8c9d700c91fb64ea80648fcb2fbc03247078e0e01923f0cd0100c918e631c80648faf24ac03247cf88a232f21a5c34b00c91efe5c980648f6f33fc03247b5974e01923d9c8ab00c91e9e62280648f3f311c032478b997e01923c1cbf500c91dee66a80648ed71e0c032474991b2019201ec03d00c91cee2288c768e4f31c4032471f960e0192385cbdf00c915762ae80648dbf2ccc03246db88a22e5235fca3700c91ade54780648d6724bc03246b194ea0192357c9c900c91aae49180648d332cc4032468d9706019232ecbcd00c9192650680648c6f29bc032463596320192319c99300c918c659480648c5b1fcc032462394f601922efc4511431175e50180648ba325bc03245bb92e601922d9c97500c916ae4758064827304e4032413b82760192157c2af00c914ee29d806488c3118403245358a6a0192215c42b00c904d609a806489871144261449b89360192252c4a500c9127e24f8064895312a403244ab89560192262c4510989129e2538064893b127403244a38946019209fc451027d1516228854488df11bc032446988d20192235c46b00c9119e23380648a8711442a145398a7201922a4c4510a9110a621480648847108c03243af88a20eba260c45109810ac622882b08933126403245a78fc201922c4c4ff0ac90486090842519d1158e000869e82e3001c0b845618ac61584224453199a226ca26dc4ad195d13262f6892486ff12bc4a4428d89ea26b20c6c39d141503ce04f820681370f24385406580ca217404d82210b75026e3eb858900ca2174641809b01e6211c2d983dd0bde166463d804b0b86140c1bf8ca481371f5c2c4806510ba1f5c0798847031a01fc04685ab0db61dac3a480c9051a07c408481310992026c64144c98e9207ac4078c3d07163312146c7d700ca21740c6874903d616ac3b5808d0db621843c5828d1906109c2648681118a136c2bc85870a62217a26dc471123e2862006c34106aa0032264c06510ba07ac0648aab1a0a1efc10a87a6851b349c641418d81e6211c0c6887910bd0636032857910b903ce032885d0b76019442e80f30fae101c146818d00d620ec3a481eb01aa320c3c5806510ba349c115822d0f4e32443b581a110b6274c2838471177e28620c6c7d700ca217407985c5080e01ac41d81f1031a023436d857b1a3a21420c6c06510ba2dec64140f38fae21842d385b3017e2184032885d0e92000406a883b052a1dac079822b0f4e132442d81a913da06345bd88708993218405f874901e60864000883b052a07c406a806510ba0e240f584c90a1a14040568ca4899302fc43085c317320ef41f284db194a2cbc26485cf87e608cc01c40f3800220ec14a876b01aa019442e838903d61e2c1158c910f4e216c0d089d308e2286424688510a0e03cc14b83a7129217066798b4e8b6701942dd885c8b4f1f5c2d3883b0b661e2c032885d052a1dac0678749071215e442f85ed1922216a2d9c06510ba16cc2ddc57910bd16ce0f887d70b4e20ec14a876b019e08ac2f6859910b6303c0c6891303b20adc2bb810904fd06360f8806510ba01fc6798749026207ac1c4898280cb07cc2c28065108e063441d87b5008e16ca0c6c065108e07cc0c685bb0b2506362fa860f0c1621843eb818d10b516ee0328395108d0196032883b0b4e088461f406583e6161403282210fae0c5c430855b8bd623ca032c85f0ab60e4403245b390c20c5c3eb40658e9207cc5e0880f0282161445387b700ca058c54c876a8ab7217c2ad87d7043e08743b587a70e9207cc2d984f5182a203c29484b31aa516ce60288f28ab71e2c42f81f30b0a0c5c43087490ab6216c2f988f28ab7079c2c2831710c20a543b583cf035e00542ad85b30f4e15fc09088508ab7033c0f9859306ee16442388585062e21841ce87490ab6203c0f38035012e1a0413145b390ba07cc0ec85ab0ed601fc18b88610be617ac42d885f079e1d2445d81e70cfe1a0444b829f0afe16bc32c885109c6))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf5c2c3857b109a11c423f8b17084a21ec40242a7854e21c43c082a70e0e07a400f84650b0e1bc444887988917007c38a865f0f310a9e3c0870708ca20ac245882703e60c441858317035e20cc2a88a6d054d122e41581f30bfe2f1c4254465803e1204241847d105620142328826854f17ac186830b116e2e2c402873f06ee2c7a00fc73f05b2016402e805b05a60b5c25f8805045a1d6c11087cd04561e74064848b0716007c413849112a9007e1538781003e20cc2cc85ed0a72211c2f0850d0a02100c42642a7897e2014245838b054e0b6402c805d00b60b4c16b822d0eb608843e680c904561e74648885f104e040c3d18b16891712fc40282210f9a0b6402c805d00b60b4c16b822d0eb6032400f8833105602f405b88270f0212540f3883a854f12fc40282210f9a08ac3ce801f10660744153882b017a02dc5c58bff104e1e04168837708e200d459d42a7897e20140eb81d101f608843e6800110320b6402c805d00b60b4c16b822d0eb60324115879d003e20cc2cc838b10be1e0408d81191226208430f848b069625541b28827054e1434264485f83d60e2c186830b092e00d40d08a5d0575007e00f83170e0d007e2bd801e899b0cfc1ee8d86803f0b6416b82d300ba016c02c8b17003e1334092811105d5133616c805900ba0b4c16b805b162e217c3c084bf100a1e8c4138495044213343e6485f897e201408d87d70a5a209c271885f10560c5c39386030f99217e1878311061612445a5401f85b2016402e82d305ae016c58b8423003e1e0424f811b089614b418185031099007e00f870784421f3200fc4bf05b2016402e82d305ae016c58b8805003e125c26688270d321e8c012811104f1133638384cc8fcb180c2d347bb83d61cfa383c1af03521e04383879c897f1f943dd849d097d1eee11087cd10be1eec40c838f0b8a0abc19f88a50e7e222c046877b008d222e5d18361080a0f723ddc2210f75217e11087cd0fa6217c419419f833e22ca42fc38f0b320abc19f877b114a18b46c38cf3075201041b147e584421f344158317094e20cc498873f073a1f92422c3d5109912fe2bd88208977037403381c90a7615b2209c1e708250ad624382b480db0b8c03644a9897612a21abc4bf06ad18661cc885e897f17fc25f46158732211226ec5fb09b90f8e1ee83e2880f101c30a4613880e184a070c40701c10fbe20383ee87d7101c1f54617880e185a20fc4070c310cf6203833c81c7101c0714405880e1012035c41f00d5107620e806a8837106c0354417882e01aa210c42100d5037606e806a87fb0ff403543d587aa01aa1e9c3d300d50e361c6806a86770cec0354337866e01aa19ac33500d5105620a806a87ff0ffc0354401880201aa197c32f00d50f6e1ed806a87c30f8403545f98bf201aa1efc3df00d5036e06d806a8c231844035460b8c1601aa1eec3dd00d51816302806a8bdf17bc035460f8c1e01aa2fec5fd00d50e6e1cd806a8c03180403545f58bea01aa304c60900d50e661cc806a91070c1c5cb487f8a6a258a43dc503129121c61c4873e90c3144431b484f8ac62062426c007000a19ea3f1c6fb0d921f8a422c5730b36167442f4837855e11aa326c64d05711f8e3f1873e8d27161441b806b061e0c443498697119e1b142e4884515ad0e7e1cf806a909720842c188f31031212623081e2872b0e54035484581aa20cc2fb87cc907706bc5c28adc89770c44186830b08e212ec25a882710421b4e27686d2906f20ac2fa860f10660c5c3e6480b8c06208a3ddc7bb0f991fee39f87cd0fcb000440c47e38712035456b47d390321eee000873e8f330c3418884528f0f304441e476790b216b43a246b788ce1adc26986b286af34a45ba84ad07ca0f5c1ab895d18991d162bf886c8cbb12a445745d388fe2622194c42306fd0bd60f781d884db12bc48f40ad85ea0a2c136832880d701ac05685791095156624c84230ff502b605688370b0201aa0bbc36d145d02b603580ad02ed13860ff87e4815b0e44056434d8d360d320dfc35b03b102b60df8585109e0c5c3e981fd0cba02b415887e2837f06fc105c49b114d06fe19f80ad05622d6420188f70ba615dc6698427037e0d8a056c33f116212cc14b836303aa240c0df406b80d6212c43087d3062e26f447a80ac816f05042ac40ad90c220ec3e9406b909a01ac11087d280d7213453c80ad0f0e07a4426857b108a082c427806b0e8a20dc05b87bb04722b9c33e86810cee233c46285cb0a3a138465086ff0f8e202a270c2390b36140c21284e102be081237fc49712ed082e41d884d0b3215ec42280ad0f0e1d1437f887b0902082c3b387990f8e0cfc438420b909a166442485070096328410588b890f720ec42685990af6211443cc423116521c63be8ca08f47141c35746ff852a20ea099c5390bc102b6056857b108902b605688610fa61d140008837109a1bfc65087c710161e6424881328ecf2a8c4aa46ff90c21f4c3a28001106e046c056884d1986140c14b852d0f3211e44268133845608b43d18b130ecd02b60f8884910c21f4c3a281eb109a1bfc0848219045a07643dd8767154601fc056884f15561a0414f813288db109c65d413382661e6404a40ad909a1bfc116821910c21f4c3a28001106e21342cc8adf10920cfc2bb842d1942170c28680ad08d9) (ReplayFast.packedGroup 6 0x19605287d10a0e0e4c420401d8e86029400e87d710821c9c425401d814a20643d0878500ca198c42085070442006c3e887e1034219241b8801d0fa618ea032c1e503da019441f4663814a12642bc884c8c9314e43248499166e1aca31dc37b15f118ae1f0881c8c3b0f541f08a3c814b029441945b187c2170a052c8190f42029441387d10b0a0c5c4218bd10f0a068441c81030b6220242bf88410c3a0ddc47b461d8f0a1d0c0f3822d0eca032431545b193b2029605288210fa10a26110884081a3049c154846e818b251c2d88a70814b20e46be8743140e0c5c421883f016e1e1441c883d091220643d0810310fa1ee40d484f10e421f9c05282b510122e1c331866f0d9e05ec0bf82fb086a0584144861d0826034406480c50c75187641c88190f4220f4503883f10fa1ee418b88430e8602dc3c287e70e42029415a8233126a22540f984c310910ad61cf88f6814b079c2448103035213c406a8aa5063219f433f8683056a00c401786770cde1b3c339817b05f610d44cb816502ce058430d828b0a3a1a2c49a861d0a4e08cc0528206910b094c05580cf0462097c5d780bf143521fe05b874290fb08646be487b8142028c32342518a7614e41284237846e2d92438c3b7107d213e20083749033213c40c821d0fa221c43c281e70e8521c618b884301b220fa382c3230e09206640c821d0fa12066427883f0456210444a8871103220f2438c84f107e08ac4208871133e322a438c84f107e08a43b288f706ee22543c281af10823234259880911821d0a42fc03513ed213e1158052909b225441f484b8af220fa423c1ed0e8521161c987d0907703740334833940e20fa04bc89503e623dc2388377012d20be42083170b0a0084503482b87fa105a010c0211615209e65784ad104320e41108d7c903b2cbc51e4819895a3232402c4010bc91fee27f85091479007600e8a068fc70f541f08310803b0074029801b0c0a1f8200ec499066a15e4420801b0c0a007400d8605161621fc1ea8a3c8fa712042c281411912108c24b8809092620f423885791082141c68387cd8d660e9c63947bb8a3a1afa3d9c11104f512ee30884ba8f3b319c659479986820f4c439478187b60f4c626475b8af621aa2c4c5350b1112fe19f84be8d1f11e44f644a985161a3c254473f81923412387c68507e61b2420646d7873e2662351c39104a90ee631083b885271474233401b804216144f2801b052604441108a948d2701841d7856a825f046c2b18784803f007c097464b803e2b3207ec01f01f9191e00f887c8c8b007c588463b803e18ea321c01f0c95190600f88f88c3b007c30e4625803e1892313c01f0c4d16de00f86468a57007c321405f803e017a293c01f0c8112a600f86a28773007c32243b1803e221218ac32f08410ba609a87b285432ab437e402180420a4c2be8ab280430a4c088812500421fa2149c9e505260c5c11087db13ca0a4c18b80210b3a166c2b88b3d0b6e0884116844d14be0a840474293862a07640f8831503b20ba42b88511089a08ac2248471052600840f2822d044215f41d88784876f07ac3a143b18fa21d943a187a116462c2218ac2e90ae21444226802100462e92174c59d0b36001c00282e8804316742cd8571195223ec2cd859d1952008418a833782220b8218ac59b0b3a32a4010800705d100862ce859b0ae6008400283e506c90c4652f830f800e001413c430d89c62eea185c5830f490b66200813285af0ec418a42d3876e0ee42bb42c783c21f6a153c57d0fb5095e39980010f2d066e293819b0aa102ee19b80dd00d501760118b7a80b7127c08d87f1026a09940ab40598846046c24f8448803f016440c801f0b0220ba02cc311100a0a9c02c83870e7d0166295882b0722007c417873f00b21e0425489fa80b314ac41583910622201400f82d905ae0b4c02e805b00b200d41638471091e12542ca8b17104e07f412b80ba858f0c44402852b10560a9c187830d06160b1c15d80d50d261c043e6467b894e1652188c52b10560e745b187810e1e19ec4108477062207cc63088268cf70cfc295882b052e12cc45886d7011a0754481867a8e1f14ac415870783e61ac237fc1ed0dfd0a9e00f882f054e15e400f882b0c1e17d405dc7cd017620ca369c33f16ad0b3619d88fe859312741cc81cd052e174416682c90236049462c461f893a108c4a44311803e20bc188830d06161b4a295c01f0af220ba153c01f105e15e415344bf855e14aa153c8f51055007e153861f003e20ac245c60111ed007e11087cd054e122c413881d003e0f7425f884f106619362008b2e803f0a9c11087cd0e0e1004419884f04421f34153870707fa122c40e88270c3e007c19f8ba90f760a0439f8619100a11fc32646198c32185428085c28c9b0c34185897707161932383c2a70916207430f82210836105c03c87070e1e037a383c2210ff5187e11087cd054e0e343e944bf854e0f84422448b803e08843e682a70a96122c41985990bde10042f285e1032a1fdc49283dd0fa5122e00f8479061e122c55b446583fa10261ca8592854f1c1c153840910560c5c41980b70e7d10263dd87e3081221c400f82d905ae0b4c02e805b00b2161c2be857b08fe206458b87c710091026438801f05b20b5c169805d00b601641de84090afa1b1440c88c507ca)) (q (ReplayFast.packedGroup 6 0x44c4098487036a17bc1ee84010839044e3c784ab00e31fd40e7406b8fb60c5c43587f1126e07c409a806b102612ac504406b8e9a1f6c000883f062e21ac3f88937026a07c407682950ede04744348231022604542dd815510aa01c403a81630dd20cfc200838d0bae1754035411d8e9a1f6c000883f0fe208cc0f8831710d608ac35385990f56063c42a84f1090e06d4083c3dd071a067a039c78f094a041c31a813500e621540dd87f50fe22de41108247048a0234631833f085603e42eb84df02dd01ce0fa81350f3e127c4a7811d00e506ee2c1883e820f04d4083894f01ed041e2a581bb0956204c24f81f5026a1d34030811503c6091c37481bd020e10ac0b5807100ea151c237837306de088a112c2d30775088e2a582230ede08941348869190a305403541bb837607d409a8c24894b1e3c43184a5026a07c425e471f87fe0f5420e470b95b61dc2381c57b0da3342c11587a4868f07a41a3445b867601f20acc13102120562176c6030b250b8617682eb05c20fbc22d46a58af20884432469d8562198e1c6833f109d192649b85e48c6f1d2c000883c897712ec20e462d80362c2a312c08d05c117fe0f5872e8667189451d42bd901e1c0a072c86d137a03940c8879281cb17fc4338a610b0a0dc431b87af0c5a0c8c2438751006a0e1c072869d0d9a0af4199866681cb18bc3358bab01ca2e1a31dc1e7070e00d451a46379006040c376866b170e1d4231ac1f5026a090a316c751019208a43b945db8936108c2344553896e247a0c7c13505d2127c3a4818f036e06cc38581ce83231d440f8819104a60004421855310b22dec0468d1d008d154e2a9887716f1154e1f5886d04561ebc0f8875103220004421808d008e1d6c4df8bc1131a219c40b88f30466121c0d484f1036a26f2223c2b7008d0fae43b81f10ea20644000884304a62de404680470afe347442c41918fbe087c4e0886d0ee61f7c0c8857910d62fcc23242c5929e28940334191858a064410e87ae858b219c0798bfb113906463a884f5182a205c4ee80f38af221aa056c11b18cd02961ee85c280cb10041ca837480bb19cc3688435015a154a00ec06500a60864162878500ca03cc3e8874303d6029400d801d107a20643c3805d08f21e8439087e70f722a2431d8843045a1d940c888bb09d213dc33e86810cee199440286a504660596102820702ca21ea162c06501e61f443a181eb014a006c00e88190f0e20f402e84790f42046c10c863b045a1d940c88b1309c62c8c2e184b71a9e1872144c1dd1009064600e881901e61e1c3e8883d00ba1ee4544884300ca11e431d80c904c61a0c200867315161782079c2c50511036e06d806680bb019402e822d00a50176032801d107a20643d0876500ba2024248874307160b144208b13156101763b280a50846019400e8819093a01743c2811b0a5a112c3a183030322210c07982210fa21e1c0f580c904c6086433e87b9119e08e42e583b78a3a0ba20c8c0a500ba1e1408d852d084612742258303076d0176032801d107a124c40c87a1034a029402e83eb09c613d431b8635108203ec00d88470b860f5451e81911086111c3408665028e049c2d9444780ca211c40c87a104321ee41108ae70fa10fae162884107d6111c42145658f9a18d2223c0a500ca007441e849310321e840d2849d084608843e882190f7208e43dd808287d70fac42041918a06064431a43eb814a218424e8423076f0abc483862d14790b162bc806480bb02942118065003a20f440c87a100ba1e140d28493076e210427a83eb10121274162876509f61c2433987bb0a9d0b1640c87a1003a20f4032805d0f0a124c0d2821f05890fae27a8493034a0c8c2a986e5118a1bfc3a143b780ca007441e805d0f0a124c40c87a1034a0884162c7d103d20b12152c22d07d503ce28d84d305d10176052805d101207c408d8423093e112c09a815905861c7a02ec11b0846127c22582b300ba1ffa032c83f00ca1f44052821f0eca2254259880910321e8400e883d0e86088442084f5182a1192032c83f014a2254259880910321e8400e883d133e1e140d288f70e86079c01a80970d021e143a181e7175a0e5200ec065108602943318649198203cc20187fb147a00742b885db088e0bf42b2401d854a1f4440c87a1014a198c44a883f00ca210c07984030ff60edc200801d18de20bc3c281a109020b1631d874281e700743318895107e02940328843054a1f4439088210a0e006c0258219058a08b41db8c6f0bc217943dc876500d214741198aed0cfa1a0433b8891118a20bc3c2848112f603cc321482f83e2223a410c663112a014c41f46638cc620643d082a50fa202942588785095a20fc257880912f61bf440ec687106a1d0a331c0a5095a20fc03288430af22104162804a8c9315d41a187fb0d361122315c88708e50b161ea84010c55019603282a5904e20fc110805280cb171405287d100ca0a942578845108220bc3248785025e2da4633844f1106223451e82bf058a2882324c7d10c921ee411c80a5054a12bc18b8065076e20643d087d315ce19f434088cf118a172c2c3851d0aca0dec19a42a590321e843e882a50f0a0c5c00e880908fe0edc3a189770dfa1a1c57387b90c93211410c8840854b007405280650b8a046c258844f18ce1b6c17e805d0549) (ReplayFast.packedGroup 6 0x16bc33384e309e6139c263839d1a961fbc3928769167a229c03f808d08e202cc05782e1014602840738647002600bc0a744338852355c59e8c2f06a6327c4c58cea805b0794016873086b310a41ac8791167a02341ae83530d7a15fc3c483d9993e168c0314359885216141d480b71aae07fc5e7835903b10ea610e84410e6e1f7421484330faa10f421f83a907b21d6422384e3182a1f2c1ce81c10966247c21382ea888f18cc6a58830887f08a459e83ef1316189221ec34109a2289a219c21d065910a6086811f043a102a210c1630f95105e0d7853088171bbc02386e687eb0cd44158618857f0f745d484010bde229415f8416874f0e542c7437380361f8201ec13500790dbe21186b6833b176c577863282570674095862b15a50d6e307846486370c6c277433d8b021d9218dc25315c50c2e1cd859285ef15e43b842d3814a166c2ce831085330e344524285850a1042149c3f50b910a161d1840e81af031c06b852a84d314e466d42578ace0cf2122c57b0faa16f42da85bf048a02340eb86e7074e2bec1ad83550871091619f836505462c3c45941b58af62032085c10b0369088e1ce828483a30e1c1c2874c839f250c53241c1853202341b141bb867e0e341b041b38bf219320d8c3990f3105ae2f78ca28297138c21f843d05261532035c49703da052a020c06b036208840204155871e05520a8c5fb09ba20ec20e40d3871a2ea2020c06b036201ac020801b0941010612b87a1067e1ccc12b87a10f2e010406987af02d601ac3cb81eb00821e6c1c5847f0b0e1bf4343806b03d608640a88ada81a71e6c0b58733052a1d54064806b071607ac23f8b2700d607ac1c5847f0b0e1bf414a87550366034c31782950eaa0324035838b03d623720d9c06b03d60e2c2c386fd0c5e03245bc88dd0ee905ae035878b09410546555879480831e5c12b87a1036606ec3ba873300820e3c0e08adb019201ac0f5833f1b0e0ef41ee83e507ae29442cd816b0902161c37e86fb0d0e1b2420583f3039e05443d741cf8b3615dc26c85bf0bc10706035837707121332020c79704ae1e840d980410e6601ac0e0837707120f7419f81d306c107063cb82570f421ccc0d98adb019206ec3ba806b067e32443d481bd0382194c2bb8427094106f609d842b0379070603581eb0902161c37e868702a32aac10c879480831e84035873302a207640468047067e0e3c0e085770b3616742dc8041175107062138702837b128c41b41bb828206ec0698b7883771ccc046804700d6075c38181b5884e154a0d9c06b036315e43d641818bf220120b5c16b07ca0f5c52884290aed05ae2eb882d0d69055615784051149054658d84a100d503b6259853f03a214a204bc39d0cf501ee259852880d7025c03580ed0f5a05440b58257080e1e8403d83cf052a1d5203dc1550f4a025c03587a902d61e5c0a8873300f61dd454986850d92095c3d080d50f56199c3cd839d0a410556076815482d7087c0b5417183ee126c457416b8f5605c43d0809703ee01ac3d480ed0f5a05443998755079e032c0b5879b070e0c8c0b18667182a1e9436086c509c6233c34b81810aba126c3598775050212545b54181812e1eac2fb87af00d61ea4158876282d71eac07687ad0a5212cc18d409782d6095c04b87a90f56136c185417181da16043d6409781da1eb404b85810f41025e3d580970e021e5a04bc1510e660c5c000807b0f5e1e843ba81af02e200d40c087a5012e125401a81af03ce035450781b109c615c42d085a31952171c22640978e6601ec3ba81e70f56025c37241818e6601ec3ba8495035e054406a80ed0f5a13b431d8a0e82e31ccc3d580010f4203b43cd823f02aa1e92076c2210b5a03b412b816b8f4223d43d541518f5605445a081f70f55055e1cd8a4882ab15fc3d641518f561e5c18b82570f421ebc2fa811d873623da08ac3d70b3a0d0440d411387ae257a076c7ab0f5a0bdc609406b80d61eaa03dc7ab062e02dc3d7406b8be618343d783170f2d00fe01f806b00e70884434406b8f1e01ac09887f500e625fa038c611107609ca037c38d084101ae3fa803f0f1e07d4038815500d607640398a5b1a4901ae01f878f000607d4110824301ee091410e821f190e1a840b781d900a20cfc0474051885a28542bb403f80e201ac3a6878f0fb60c5c000886b107e07c414a8bf100f603b40f1803f00ce1fd40ab8b79010e029c19f8051046201bc66084270d42262c483817080df055403781570982044c48d8577120e05ac0b885dd0baa0702089c451085a0604287855f0aaa2afc5094051867e16640288577084e10b4260881f17d6132203dc78f0e9a1f6c000883f0262021c223403f8f1e1f6c0f8831710d62fc40388067007e1fd40aa40718e9a1e3c038881302261f6c18b800110d620fc0f8807b052a03b40d982311a621664076829519e6029c1c7833f00a215dc216881f08c5044e412878e80e31e3c412874d0f1e1f6c000883f00f601c40db886280f704c40a88073810e2de2038c74d0fb6000441f878f03e20c5c435829501da06cc118859900e22dec2198cf280e31f6c18b886b0f1e07c4035854b17e20acc260807080d71d343c78135094a152c03987db062e0004435883f052a07c43f88bf101da08cc49b806b032e06cc36e807b0f5608c40c7885509e2))) (q (q (ReplayFast.packedGroup 6 0x18c02040bd89c6144c05e854e82ef0f7419f83f4817b06940204039834e1d341528177007207dc3f28c190e8d00e60d3874d054a05dc39b80a30ea200e405e874a80731cdc0518751034e1d341528177112a126c3a380390e5e0a541da4039834e1d341528177112a129c39e849b0e8e23dc1bb847100721cc40d780a3017e1d440ae85830e8608641a585c30456138c50786ed0dd61a1c3648884854b17ac30187510437028c39b417782ee069c3a6821b0e6e07dc47983a70e85086e0bb81a70e9a028c3a880bf112a23dc1b685e10aaa0c9a0bbc1a70e9a07cc01c87310e96069c3a6815d0b260ddc0bb874704421cdc10d81a70e9a164c2c884b3054a1d0c01c87310e7a006c176823317850bb60d7815d11ce2ba2152c1a711e61d320bbc1a70e9a164c2c8803908620e5c2614039834e1d340ae81f919fa0bb43a885990bd61a340bb824f007217843fb85450b860b941778033054900e617681770466069c3a683f302ba07e43a880d90bd6088439b8b8b06ee00cc3a1822d15d61cbc067803882ef069c3a681f919fa0bb43a885eb02ee2e2a176c1a70e9a07e4051873705da202c3a3839107690ba60d28a9e851313c44d641a7950e0a2405187510b3205742c281a70e620ba43a58d6f035e0d0c5b989e113a61cf43a183770af60cfc3a38c9f185e31521a1c0a30ea21cbc14a834285d308b439783f702ba028c3a885ed03420e8434088c512f61cf42c2857d0af61d0c3a3850700420efc212837e8513094c0d681a781461d442cc81a682bb01641f380bf0ea2201402c822105121d34119815d035a0f9c05f81a78afa15ec3a182e90e8d05760d3874b0456010402c82210e6e06a4144874d04321cd41f380bf0ea2096c33e8677081a1d0c1ee80a50af6081c3a3809d0a22140c67683ff06820572206c2890d5901662f786090ea2016439b43fd87fa10da144c395081a1cdc30080a3017e1d441448b8a886707cc2d34411872a23da206c3950c0229220d3c1a70ea20f9e02c8a86874f136c54043438afa1d0a0d3c1a70c0a0d0c1f383a70e990f9e3028599161625021a1c6050b32069c20085e10aaa2492195c6fd0df61a1c3648263032e1032193c537095a1d1c6ab84c9077e0ed216cc40102a1072e1a180a702b9069e1ea83e1036633b20cec5f905b105e627184f5163a11320b0c97b0dea333a061c125093a2612051c32707261d3c02c85c508661d1c0e5819d02f1020e280850d0621016618b83e700b20c5c00d894080b31a7c1ee86690e8e0fa43a5831704a6016427185030a261444020831103520d040d8873d09221e2c2d68327062e149451f854f04721b94462832b0b0d016634f83dd0cd21d1c1f4874b064e0c5c38d8739043208ac116873500821cbc11c81a9068e016439887190e2a046c34386790ce614b412f81a7040e081429284790186028c0b381610aa2020c17c864087d31814585432b862e16141954327887a0c9c3a583170b0a1a7c1f484110c0a00844a0441186ee0e145d4873d052e25021f4c37707ca0f741df8a45070a0cfc39e81c106420cfc480412182420102193c31707ce152c34f86690e8e072c00d83dd064d0ba65bd833f193e30ba0e5c69f003621e40e5801b0b5a10fc174869f062e16142e282530c2e1d2c2a185030b86256c1de83e90e7a1cbc19180cf082218a436088cf03160caa0e5c43f05d21a7c18b85c503960e142a1885b0e7910fe18b85c50d3e10f400d817906ee0e1419f873d10e61df41df443d87ce0c5a174c31707ce2ba43a580cf045608640208735035220a417444338cd21d42206c3bd0b7e236a0cec69f023606720bcc7510e62086c283822b045a01040bc872e84371d4418b874b068e324411c80cf0e6a086c39743f784560102193c3770d3e0cfc48b4059862e172c00d869f064e0294302874b0a4a0d1c02c8730864f1a7c0bc811b0a5a29c43a5819d88da30bc5bc41798d3e0c5c39881890342274c24084970c3e1cf2009c7370b0a0c5c3a88b5f002605e43a5412d8a160102009c013025a1cc2009c3cf0e6e033c0d785810e86004c1bb839d064d004e39b80cf035e098c33f889709f601041e785af09c61a1436486830ce61a043328585062e1d442d683f7033a1cf40098a1c833b0acc19184951576103428e83f3114a0ac40ce43f78b1e12cc25a85ab0e7a1cc41588323035e098c38788a4864f14c439e42bb87ca132215cc5251122233c2e4847d0a4a0c8c19383f70c85004615d80110571009621185b308d620543d18699004a1eca1b9c699004234d41b9442b904e20f2214c867062e110220bc859062e1f521ecc42b071e1d0448c43a9872a16aa087c10f008109ee39e84950e950016003800504f50d66009804086a700043a342e19142010213fc42b04fd045e08b8040851b2f6c457414f89ea238c14640b3870e079c06a8416815f161418b811f18a1004e2c283a9062e10a42f98215069e0d6414a84330026305c057857f18d502be59e835d06a60f64004401381aa0ef4009877111761a143648667102a0e7429080d5077a1dc445d86850d92199c40a839d0d0619cc34086650cfe196c3fe872b035e079c42b8489020a07cc59e809700fe023406080af05c2028c05080e70a3e18843254013835e079c06a83bd0afe2a4c33f86810d0a196c44b86650d92) (ReplayFast.packedGroup 6 0x15ec3b4407b8d5201060f980b7008223cc3b2404180f61dc402082210eb102de03d87710b0a180c2f580b680f715fc3b480f303e608042c2807b0bea183c05bc773062e1d6203dc0e50eda02dc3a9847d0afe1da400684f5034a07cc39782230ee617dc3ac883500021a0c3b28673141e01ec3af42238afe1da4072876d001a13d405b8753034a07cc46583f311620ac42c08b590ec90806479833c81e7126c0f98581115e1d9205bc585016e03cc18d40ff94661b82079c0f301fe202c3b8410f8c1e208a07fc33d01e6080407f40f38b0a02de3ac83170ee602dc3974063821e018a05fc0bf07ee03cc43640bf81ca21ac05f81be81fb020407e40bf84462164072886b017e0e240c8879303da08b42be89c10a0e1dcc42181a113a6120424b861f102d088e072875a817f039443581bf044603944358605017e08ac4f440f381ca03ca113c3df011606ea111c84301ca271a0dfc57910d903960f980e4822b06fc22540e58a960394220860d022a16041118303064e0d4c2a580e5088210ac3a3822705761da21a9c54b01ca25c422043278a960394220822309b6215a181c54b01ca110430688f2857732bc11082868447152c07284410c1a160c08ac8f3104d039608a858504a6088c20b857f022a161418b837118c2205c1298223082e03944794223822a161425688af06e1045615d85f3003a088c2a58441022a0aec2c0827e857717cc47a41dd800200e208ac54b044611042f98039000200743e185f30b8a0d5c2cc88f3067e0e4408a881b03ba0f945158d42850717145cc82bb061d09fe3a78001108109e60ee85e4847f1cf400088088447088c2cc85f303fa08fc4798581104d08fe3a785f303fa2f4c4798827043e3172111c5f3178a282a026c3430f19004e2588c66801b08740268223001a004c00e8001064d088e0068013015f160400e404180021cba009c1f3001a16140208371043a004c1814041801a17dc2f585f306fe01040268223001a02bc00088410f0a30743b283cf016615fc6058808808300342c28223016e0102111c2830e85058e3e586031029048e220860d06fd047e1a98838809b0034020c7d100270fdc25c400d815e004c1fb821d04521f7422087370eb2003402087cb02c61f5458e8b3c80830034009821d07ee1f740768c80801b0874009800d0f960e74009821d001a1f2c04681d703a60fdc3ee80af0082164c1ac811e801b004c10e808d0dce075c11487590e6e11041fb87dd008202bc0b18c150faa138c213800d198209fc026411f99020034439404187ee0102086c1fd1885010610e8041021a047c00986e68083085402080f51679010600980af045208743ee84410a96101c39b87590b0a01043bc81ff16e22f0421084168083161409184410a96109c1e784410e6e101c065823f0f960e1c01a8667092a305419186c502f21a5c5f14013815e16141298317002606443c983f710da08a43b983cf0ea20104086857f10b20fd42148407016608fc40b404180260fdc10a80f500822cf207ac08d18c5004e057858507ee08a412980f5016e03643a7872f0026355a07ac0af07ee0d741ac85f301ea09fc13c833f072215dc2d08223114e0d7c65484c286bb0cfc5c0835c809b2c74026435d815e0fdc07a827f04520c064fa839107de0c041b1427f8b4622a207ac1f311e615c413c80af0bd60d6413f8cf307220cc40f980f5114e17645ac82c1056109fe2ba836106ca0e742c681d9163a047c619854884f3094c13c811f021a102a13cc1f3167a023413f82790276078c45985d511e502be0f980af0bea10221a9c3530fa902be208860b0b0a183c214860106ba10bc18b886d087a210c114808d015e1b2c19f83ea887b1614217834506e110be1ae860f0c021f745ad85810c16161430784290c020c0c057808d067e2b641f5cc9f02450d762c2860f0c022cf458e841706ba0c5c3a2435d8c1e1804196430386e21f42057c573015e1dcc1f58bf30ea2210c3c988bb07361a04332857f10b22c74181835d06be04843c0435d97e60fac3c981af0736079c2b985710c1e10bc14b82a3102e11cc09381f3167a31941ae8c00815f183c2c283170fa202bc09183038736082a057c39b0c1e161418b8573087a1de405784d70606297c28b81b1076620c2181c303060e0d7a21ec58503fe2f3c09140af8b0a02bc091c57f082d02be23e85250b0a0c5c2b88b1d089a112469b8123085e162c15886e718ca049c5ac83f3156e1c5432f8454808302bc020422f845e0102091c123008110de3c18040801b0034020440d8dbe01021fac45f00810f9e514804082e705cc57b405782e6015a1dfc1730a3505b60b9816c82df05cc0b743b58a2a0102118c1730461085610a8040821b0434020411f823e0102114c2290081087610e804086ff2c5441e41c383860b121a1c34304320dfc0e386a510c506560ca8544874f15f441e437f874e071c1bf8862874f1f6431b83b5038e218c1d3859906950ed608d81f116f20024098842718c90e9e19f8b7b193e00221bfc57b10a50d0e1a18864869715e44324343838e23c217ec2fd0d65071e0e387d90b0a10a405b874a838f071c2c283430696267c429434b8b06071e215880713b6071a1a1c86308b21d2a193c0390e9d0bb62f7894d0a4a210a152c1c10da908ae28380a480c7)) (q (ReplayFast.packedGroup 6 0x78c0e981ba80df1814110808302a20f74169832f00dd0546110818c80f70544302822100f602fc072802107ba060404441518c0a05440c8839902ed064603d80bf01ca0884044857b0265063603d80bf01ca022430281818afa00720a8c22100f60604188850d0c0a03940a8801d065e1b6c262822d071a06320a8c22100f602fc1a2815102650636197850d00f61f8c3028315036e1a4c06f418180f602fc072860505ca1404169801d0ac60daa0a8c07b017e03942bd808882671f542b1883881b711d4240878880f7100406d807b0c0a0544166893c81b7036c0d980e507aa2fac1ee857d0c39036e03d859901b60cec47f818081b701ec072859903d206cc30280db10761c7c16c83e10c3a15f450940db837228b203dc4010b32181403d833b0c91029e11680a680f7166403d8180814f0864053407b8c0a06cc49b806100f6063420e80db049a18140d9818d0a9624940e58b0480f701ec000815c80f71664302813300f600720c6c3d507c2297a0bdc23f0f9502d63e580b50fb905ce0d081730fb102d607e87d881130c5c3ed404b81160102016c17b0f0a012c3c7818d0ef20c5c05f802d0112156c3c84089811200b6025818d0ef20c5c01680be8113012c0c68779062e02fc0c8834f0b4a1e3c0bd8785067e15dc10b872307220034072804d09ea16b416888f3115e17d423880cf09f61c3438486870ce6097c507854f04661dfc3b5851d0bd222c40e0845119ce02246008211016a0c020c8c17b0f0a012c3c7800d031a1de42d68317017e080c14a8230831b012c3c780e5009a00340bd878503fa088410f8791008206443bf818d017e0d6c458833f09f60af43c4419180961e3c00680e5009a08843c884f5043e01040ea835a8097012c3bc82210321075660a87308097012c3bb8219032106fe33180be809716140bd8785009606441ee81bf0c0a00840ea41bf83220fdc02581df037e05ec3c2804d04b21dfc100857b08f20b243c44201837e077c0c883f70402013212cc04d092208065898730809706440ea8201017e16640bd8785067e327c11182270efe012c24884710bbe01342f6850704d1012e1fb8201017e06fc06781df031205ec3c289d30b0e0b442f6804b0a0e0cac29b8282844f0cfc297420183be062412981bf02f61e1411c857915da1e4419f867d0d0219dc46788c514a6161c2bd83f3040e1e2404e801b05e21df464f878b0622088c2ef83e513e1077e0ef83890e61077e0bd878506ee15e43c883dd067e1cc41c5877f10e607562bd878880c70a5c0d88062837f010411681918af21e420bdc17b1abd063e1e385ae82f708843bc80010e6105a61468b58820b0f7c02040fd834a13d40ef40f3878e03ae191814e818307dc35840bf817e06fc06040bf844203cc06081910f261d4405f8867092603ac2c287df0c2e000442183f707ba08b402080c912aa1f1c3e440f3818206443c98751017e219c24980eb00360fdc11087df0002210c116804113da032405289550a22140c3e481b1061d03ae4f480c18ea221ac06080eb10b203f41b880fd044e0104006839b03221e4c12980e510ce23dc30089bd117619fc44b83ed04620ef407940eb818221ac07580fd86b61f7a075c86b01820dc43a2839b09150306435818f0fbe0dc4060804101d621642bf822d10d903ae045800d03221e4c0728867034a03b440b8495045a21b427a883516ba283a060c18f0fbe03540c8879303ce0dc443580e510ce00340d288010e5a0e8434086830d0a0a7c33286730d92020420b80c1102e125419180b3070e283c32c8b87050a0f3427480fc818312cc07682970a52088c0ea8902810306940f383a10d0619cc34086650cfe1b3c337865b0002040c24484f11006041417d8435063e0ba40bd8a630516061c07584cf0d16186c254866d0a4e02041e180c102d1063e43581d9040207f40c7422b89ea3052100c22110d9076610f8040831f0034072886709ea0d6c60a881711621d9a0a5c2810df219cc37d867514ee052a020c1d90ee2088402040b79a920bd203dc663071a0afc158404180821dbc05b818f00821dbc3ac82bb116a1bf4317807b040201fc39780d517c90806020876f0eb20aec45a86fd0d0e01ec5bd875304b21cba0b5c125066d01ee03d820081e735cc115407b8eb203cc03d80410ede006c1f183e90eda05ac3b982bb116a1bc4467818b04321d5a15dc0410bfe1dba115c33f0376327c111416b81e6006c03d876503d205ac2818a4103621a720f4c5ef0149063e0ec870a81e7063c07980410ede103405b40f381e607c43a9818f0eb207a4119820104321aac3ab82390ee508060208d50831f03cc3ac876d0402063c3ab4201840207c43a94201835e01043b7849303ca22d437e866b0d0e01ec3b2871d13422b4c3978aa50c8a198448880350ebe0b2405b40f380821dbc07985790e1507660208d0e81e703cc3a9875903d208cc0ec81e283d30684020876f03d2222445a41d98eb203cc3a982010eda063c0d080410ede07a445a86fd0cd601ec3b281270276088c0ec823101f6051c24684970ed22bf4194875e844702340238c2e8403063c3ab81a100821dbc0f488b50dfa19ac343807b0eca124c2bc8ae714961dc43b982330b32078c093813b028e33cc613418f80821dbc10c82f681e701043b7818f016f) (ReplayFast.packedGroup 6 0x108c2138cf3044e1f3a036c863011611f438b406585ca01b2029c1dd002100860d4825b046a0e844b582370c8213a4063401180a61d0c06a8065107e0dec00e8011004202fc2bc884107ee17b41d380c188f22552047c403017d007e10b80408023023c2118011018616cc09d87e88023035c404801100ca20fc01080bf018206741d380fb0f0a1d0c06b8065107e124408986fd0d0e268416f80b90cd606bc01a8b251ada03a40c2801e82270194089883e80a7019441f8021017e00742f78052822725dc3a140fb811e07c401e40d780ca21c2008c065107e20241c2808f00221e1424f80d7074e0c8c24885870df2188c0d48117086e052c29640d7811e00443c2842300420bfc05f40119012019441f808f01ae004407d87b700a503ee4048065107e25ec37e868704a60e9c0d7801d083e0e8407740d780ca20fc01080bf0a3a14e40b083a680230bcc032883f12f61bf43358497070a03ec00880d700390046032883f12f61be433986fb0cea125c1c2808f0846008405f8431024e156423783a705520c8c0b08a0f0022061c265868b0d1214ca07dc065107e023c0cb81af03420e9c096849905fa15a206bc08f00ca20fc129814701f6035c20f89d301df08b402040d78a121aba060c065107e023c00d805280cb161401080c1121a023c1d4808f004202fc0608585121a1b5c158839500ca10042c9857304f10306006802101822f7400e40c181ca20f4060878501de202407e881d0dd9031e13180c717962b4c06b86410c7a059c0be40ef9586023a060c021017e161443f408f940e20fc01080bf1af217ac00e4059849a02fa010c3931082008410c87b880430c5c2c282530406007411c88410b8a016430b80a303d6030458683890f0a1a0446285870042141c09787d708da11fc2638b7b0a0a2c0c0474059803a210402c8841062e161410180c10f0a008418b81eb003a253411c80ef0e321a1c5558c9d008206a411740ef803a253411c85cb03160eda060c1eb10821ee411c85c50b0a007400c80c10cfa1a0446788c514a6172c4bb858707e6147401084c706ee0e24176849d0fe503060f58c9d161a06bc4a6406f85aa0b6c27e403b83620e6414b8335095e0cfc688895d01be0012010cd1f1a410066010803b003201bc6904019804201bc099814101ca1cec060806f00321f6424487d480df00ec00c847100de04e407281130f7e03bc0fe8c1e82730084238803b00de1f3c00c87db084603d40eb8cee81eb2acc17a406f88e2008403780f5055e1dec37484230d7e0abc14d836f0d66112c2ab82ca81eb01bc23880e5055e0dbc3bd8b3880df008400c847d0a3201bc0fb88b080df0064010847d0a3200ec41f82210fd500ee010847100de03d401d847710aa2e6c0438226807704e407a806f004211c4157838f07b21afc29d806706720b3c01d81bd0dd104e607a802100de11c4431848910aa0a5c157836e81eb01bc010801908e214a407a81f70a3103d6238806f0a5200640a0847d091207dc3ea81cd09c903be3ec84950f9501be03781130042022c099801901de05c428c40ef804204cc03781130116006424a81710f95022e409849510c501be010813308e203943e78ab5004204cc07287cf084600642a5851901de11c42718ce501ea01bc09c81910682204c45983ad0e9a074401a808a832309ac08a4139888a0d042118111010e06d206ec0dd08b503d6010813301ca33941a084e30f9e108c40980190a96146407784710aee0b5c2d483ad01ea1d3401a813903a2022c0f7811481170d8403f808b00820f3c06586570b5d04e625d838d0aae361c20d8469027220ea07ac5ad088a03d41b2413398ea0394409848f10a9044e0a0848310de2042077c0ef004200642388113092a204c3e5816313a1044e28c886318122742077c021003211c42a580e50a321f3c4348607036601da010c01908e2161424b8481091a124c0778113026615e40c88c95102a008430381b38d32141c1b9829d0a6a095c2c44191884625240aa8191052e0d042118a5703660d040dac365075a15da0d9c2970d32174407ac11101e906463d3886482ab1174182886482671f2c2e881d7044d044e00c81130afa1f42089c48101de124c24b8471074e044c09982ef09260e9c238848108460b840aa81110c6204ec109853b02de1a820aac42301860baa099c42307e2159427f8a3d0b020c12089c221102a160440440ef891a124c4298497101a12042be8839004b06f419f838f0549008624b8c9500ee205200cc0bf062e1204249848d092e094c23880190b5a00840898c95004a1a643d180ef18e5044e18b848109261e9c3e98001034d008605f8133101a214c19f8021071e12fc0de81551116044c01182ea803302fc18b848d003215e442b4019817e0c5c2408471028206cc0c882af0031064605f8317092e06420d9c3170ac61f4a0bbc177032315e440a418d82622ef20bbc17716460cfc1c4837707ba1b4c416801b193e0c820bbcb23067e0e241bb80df036905460fa82c481bf0f6c4614089820a06ea041c27f0fb901ee20080be80df03942a58611011231b2010c60501ca01bc1ea802105c60e340bb86d280ef01bc1ea859d045a08641fe406f80f601bc1108077045a037a03dc07b0c0a0884041815105a60cbc2b783dd0ad61184052859f04a2)))) (q (q (q (ReplayFast.packedGroup 6 0x4e41c481bb037e034c11182c105860562053c0890e8e032400780a3040e1e246828681118a1bfc406833f13e20e3c1af8223052208c42bb84631a16023c05382f08213094c12440a381460f7468540a38112094c0678747049215e41c48857001e0f5c1f28ce10ca60ef419f857709b216fc05140bf837202fa044c0890af20422044c089021303bc42b408984a6047c102808910aa081c2d681090f121d1c0f38253023e081450f80368213094c1028b790232042436a42398af22152103c00d0da22152102c04b023d067e0c8821082cb0d446694161846609fc0f8816717f105160a281f116f22634111415f867e0e3c0e0846307f104ce257829707cd02fe0e380be81b701ec10840a3841e173c05f409d90d20054431403790aa215c072801510a500962488815090a215c23c842308e220dc249879108f204d2007c31704a6003c0f5821a801f09540778025001e095418b825301b600dc65581650b0e1bf4343862f013a028c10d80cf11b9028e18b80770146032455587610f8102765768077068e204201bc31704a60fdc01b8681118a027403b8cb904a2161a04ec3f7006e1a04462867d119e19dc18b825304a20c5c6a6813304a6161c2bd834f196e115c65c85cb0b9a081c3f7820503060fcc04e815f099e0b74178816105e60c420b2c31704a6094206dc21904a900de576825b00ee06a4026402584aa08e418b8219006d003e12a80db033e003c10c86b9062e04cc051838902ce2c3433e86810af6233c4628a710b0e214c1c181090f61003e18b857b03e21fb411981330146067c007802510a5003e3f7872501aa0c5c1c483f7035209844c0867d0d021a1433b88cf053e1b2410c8b21013203bc3de800f10ea05920cfc1330cd201dc1a1861507ba0e6410c83f70f7a06a4544819e81b709540518317026608641fb80ef005a0324682867d0d02233c462857b0f7a08e406d839900ee0f7430a88531506067a06dca5307e604cc18b83890b0e036c25f42578096095a12fc04b037509660848d2e84af04144f842559a160c5a128c13904350046000801083ab0754107424f856206fa126cce30421077e0ef8066846f15e411b42498e8e07ac3ea4237864a1f72118c19d03223382105c1d3042107e62b8819d0322001423341d78682295a0b4c3f3053104f600582a681ff1f54005836881c7035c0ca4059830e0164107400b827a03fc3ee800b0ef207cc5e78c80801703fc3ee8c8101c604f4005812d02d2012c45388f7167a1a6c221416982d20ac43e58441001a03940b980ff0fba13d439b813d001604b460a88f717e62ec446540e3801604b407680e3009505a609e816904161f520b4c0ff065904f60058391025903fe005812d0d4605a4005812d01ca075c30080ff056607e41c8813d0986229a0fcc73703ae180407f838708820c8c3ea8523001a13c4005812d01ca0cfc1c884e10ef205cc01a8bd705020cc43da8ac481ff1f2c38387d502d21104292800b025a0e74006833f16c61de407f817c83af002c47a812c82d3002c0968a6111e904f6005812d03f22d8c0b4822d05c60f5c36940e3801604b41ce8255052e12cc071813d1a6e247c0eb836706c60eac1838228827b002c096839d052e15c421385c081c712cc005812d052e06c43e3822707b6075c52f8425089502d603d8194804701ec05f400b801629f4071801f00461c9c0ff86388047008c22080e315c61f7400684f5031e1c24339800b01ca1de438380b481c7008c0058a7d068a038c2c087dd027a1c9c08d85bd0a5904f624d87dd043222542df813c804729f4118800b8046002c1a2839716c61de42c087dd01de08640718b8d0831008e005839f004618043ee857f0a421f52011c2b5001729f40058345046e12e454b8b3d11ee039400d8ae315e2008c661836d032b02fc0ca8210846f298425c422f97e61022005c2370e6e1f2c1c0844101ca160c3ea84b5133e046c5bd807f04920c8c11785bd15c6113c1e4809b0502002a124c601097108de11b8779072a00340728173088214943e5847b0e6e1604533824781de1f7211bc779001a03940b984410a4a1f2c23d873711ee12e43008a6701dd08c624d8395114d02ae055823081c302ac070422981560fba071c0ab01c5015e0558056808308a402042358b8a184a117c5c5080d08b62e28404843f17141d742178b8a151a05fc5e1017d08462f280be841f178c05f42038bce02fa100c5fd017d07d62fa80be83d3150405f41df849202fa0eac24f017d074e12380be839b14f405f41cb8a6e02fa0e3c539017d06f62fd80be837317b405f41b78be202fa0dac5eb017d06ce2fb80be833b168c05f41918b4202fa0c3c5a5017d04ae0f3812a830b1224144417d89120ba204dc37d0135030e21180c282b307c40ac40ad896202b202dc1f500b505de04684ea8227166c0894155886205520b8c0e519c9059e04682b682c3140442e414b8022300a0a3c0e517d504e61c581768267158c008412f81ca071a096c0110fa103660f281d7011a1b9c06c8571026226341078c6481b3166406c82c6822f18943ae41138a06346a07dc5510a9e0c8c27a881481d3204c072881081af0ffc05f40c78aea0d54226408b8e9a03943a5406d8fb600043a64019803211c4036808b067e031c2d18576818f2acc3ce408b8ae2) (ReplayFast.packedGroup 6 0x3a0a9c153001d08e657d800e8463165c007422f8872003a116cab3001d0896661800e843332a400742178f8e003a108c28f001d083e184800e841b267c007420b979e003a102c8b1001d07e6316800e83d3188c00741dd8efa003a0e7c503001d071e225800e824b049400741118222003a0d3c4af001d061e1da800e830b1444007417f853a003a0bec2a3001d056e226800e82b3113c00741578876003a0a7c427001d052e258800e8293141c0074147896a003a08dc11b001d050e14b800e827b12dc00741378966003a07ec53b02dd03d6007808701e9008619180fd029e1bb41e783cb07821a1c3388021003e0d3a08fc00f084612640e3806503f222ca06bc19d01ae0f4c1a0822481f7003c24c8c6681a3003c0d28423102a03ec01a89790a3a03440a6410d801e108c0c388b2804710c4007c11f001e008c10e8106821315e40d3874e80cf253c033813701ed041e18b81088207088c37340c5944202c61168374812304f4096400f823e05640a58023062e04241ad80b1001e051c24481a50206052c0118317021213c40fe810701220c8c0c286e10dda1b94467866b0d2e04343a7803512f2052409380f7048608cc4a7834f00d20314120814305590436011814b062e043408440918296008c18b8109020e02440b18700828f056401183170212052c1ad802d0296008c18b810903fa041c32e8023062e0424048814b020e025c058800f09e22eec370833f072228ca04bc221102902460a581470122055c0a3814b00460c5c04b810882af008c058800f034a13c4292817d0dc2232c44883f317660aa45ac4147801e15fc083c1070295029e30780a68123008c0a58317021202440a3414b801e15fc011831700e604220a3c9db005902fe35f80bf106e064c10b409783ee025a083c107023b052c00e40b1823e02c207fc01d0c0e2102058c15900460c5c058851881a7183c0ab408f833a023c108409183ee00fa019c1d31319008e08f800f0afe008c069809100661c0443440918122008c069801d006621a43a781fd050e1642069c1b3036e21a2058c221012b21a4072886480930124058409183b2008a019c221004703fc08f8022804f07ac01c4023823a02440118027001e00cc0698095190e15fc0d484f102b604b40ff80cf0e9e20541c3880306461bac364820d081d034e01980270282034c096803f03fe2f02069c34501a500ce08e80910046009c0a0800f012a13c40d4814702b604b401f81b50065056e1a2823f090e23f20a3c027028200fc0da8aca825f0774096411d81de003c2bd8027028200fc0ff811d00962f040ad411d825a034e2c08082812b04bc0274091804e003c2bd80818282003401f404f828200fa023c1e10211009e016811f004d00be46e87ca804f013c01786530046003c084800101aa04b4013803101de02044318219067e011c2e18147011e0242023c653067e15dc018886307ee207c0e5842d041e08cc20980e9071e07040234081806223d2013c04f0212079c01180d5005e003c24481af012a040c27880ef07420c6433f80270d9e020413a8434812b0fdc017409181220eea027c039005d00c60da81b910c500be0168d570046003c0ac87dd0e561ff40f3802f0062020443280e510d212341c48d0880630564006811f10d100be0ac8d570fba079c01180d5001e01040d0802f10d212341c48920805f040c0d081e701aa00040728865091213c404a8a93139a19fc018802f0cde1b3c0bf843505f618fc02740a383ce0354317896c8047034c32980230402028a069c11f190e047469080d300450476011820102ad02d6006874c8047047c05a80230282073c01f4119803e1f1205ac0ff0046003c2bd80b4820f160c00740b5825a00043a681f5072a27ba02ec5790211008e016800f0af6081407f81590376032408c820b001e0d14117805d023a21a40f48653014a152c083802309a602d2083c653020d08be00683f710d101760fa8c6d09e212240d081030632098c0188035005e0174341420b83ca092c0fa830a840f06740c8830e83d301dc431411981fe04b408c800e82bb15e40dd41198002057408c41d583d20752102c00f0af60424077815904fe21a40e7c1f502390416082825e837705743a7415f8afa04b20acc57f001d047e2bd800e82330d142bf80828213002c3ed40d383ee094c11740bf89aa134c35f40a7873e2922051c07b041502262ce8b6e806f0ae42a8400f801e022442b400f8472003c3ea835b001e1f540ec808910ae0394429800d006e1e240d284f9001e1f540fe84fb0e1219cc07e880d186a0e7404b847d0a9e14940d98592806f022442b800f0faa0764072800d09f207f401b874701ca214c60a89db1019025619181ce8113003c11087d4806f003c1ad87d4801f003c42a8089040e07cc42a80e510a60c5c1298747023e23cc0da81f510ae13e41e78c15006e20340f389db0f11003e129811f014e1d1c00780a30112081c19f8095011e15e442b86530aee057c05f8cb7162502fe329885308ba06e42e14095801e029c0448747019204240518207012a27c42bc88570ca602fc2c389550dfa214c34381b9049902fe3298457017e32e204ac00f014e02243a38109040e01fc0648095053e1a04131825d035208cc429857910ae194c0dc8210814f029c3a3800f0146)) (q (ReplayFast.packedGroup 6 0x180c0b18c090e9e1ff4292847b06460e1c01580b1110204740ec82870792299c042809b034a0d24363802d050219cc08d830d02b10146000801700a202bc01e82b103de02c2028c001002e07bc01e82b10162005c0ec85ad043a00f412981230b0203ca00bc01700e6005c028874d04260d3c11682f5015e00f44098387007e00d43fc872903b2087403f808701ce019c03483cf0196024c32786510cee233c32d81830761014600b80730b5a08d400b897f007e05040ec821d007a09c4137822d05ea021c046814f00ce0114128807d041e015a00bc03d004a03d42bc80510442025c0ec80170e9d01460c0804382a20184109811b0442087419f81670dee04c4028816f0491005e14e8790802707bc01e811b002608440e2814b02a608fc06280170ada01d402140f5807a00942bc80f5044208d2004c009074d03d60ec82210e9e025c11081ef053a1e4410881c502a608fc09880170ded038e00082ef01c503460db81bd10c9025e01e8096818b042c00040b196b20cfc1c888af016203141d9822e8177013403b8790817308640ac402b800211ec34a86c30dc61c4c000852505260c8c5dd802b0aa2066c27b84e9035629c4320896901722eba01ec221007900de00084790a4a032c1c485870de21bf437c862f0ce62b9401b40b780360cfc10b81dd103d029e45f8226807b0344053803d10d22bcc06880bb007a21a45798001007a21a4068814300760e6407a88650f22149423c821d016e069404686f7022208e4271854f0dc2232c44883f308a60aa4452403d807a03f2085c193043d03d60fd810a807b0004068839902860cfc10b83bd0176070414b803d005a03d4292847d02f208741f681a511c103d601d88f081770e6419f806f036208040df807b017600140ef819e81a3034407a411784fe0d92085c11b021600f42b881da81eb00040ec811710d21d3c1c480cb01ea1e440f6848100da28e44204119871e08c208bc1d900da03f62bc897e81eb07bc09e811b038501b60a1833f042e089c1c781c1052e15dc1d682290c4a0c1c0b58238807b046c142401983661642000c01900da000401e812f001500f6036800103ee09aa000c06d01ca0064000803d001600341bf80fd01ea04b4041817b09ea0de438240fd80da161408381f5051903d603680e5003200f41bf8083000204b41e8800d07da1c34343800b03520e840f28204807b00f4036824303fa16541bb839501ca00641bf800d000203cc1e485810e9e205404280cb0646199c36186c711020d241408241023600b40d2849503d103ce420880904561d0a01ec0d100d9000600c81d9025a01b4005800101ea00f40168243114e0e54072837f001a020c0bd827b01e503d603680df83e60812068c1f7040901b600c80d1107e037c110806c81bf0344434801912fd034600c80d10442057a068c0191a0500f609a82550079030e00d81850b6102ae00d80aa804306140e783108033008400c40ab830a073c6a14065833a03e200cc06500321fe42bc87fc80330064032c01b0521016e0a58342804b04e40e8873c80330064010c2431741006602d801904d21f74032811f0042030c01e80ab10ca1e444348189102a00943a781390dfe2c4c37e86fb0df219ac33a867301a20412055c28f01f901963ee886900ca2194061803d0f220624055821b01af205401281390dfe2c4c37e868715ce0462055c7910fba21a43a7804102720324648406584d209341308065053603d40be8815007a09f43c8818901be272c3e28ae70d02231437f874e807b07c401e402184d206744544019817e047c06185790e521f6c01f874d0032218c409824b01ae008405540d784d20a3c02080d7021b0f3c0594103811a040a055c105021a02aa06bc0d701fb03e40c880fb867e077207cc2190622061c0ad40c38512096c12f829501860a3c13e80df022e135c1df40f584c209341348111027618c407c80fb050614ec0eb816e817f15e4083405b81ea21a40f7821d017e074c07b813b02ca205402d802d023e21940d28025054102fe02d802d03de087407e8865004a069405f881505431d3c0e3c1ed027200d415086fe817f09a4144825f017d03f6134824d02fa093410e826904261bdc088813b0c6203e407d80fc82fb05f409281c6853b00d40f680cb13e61bfa14dc24d052a030c37b4165823e0a24061827d01be045c0c883be81eb15e410e8269067e03d4088813b01f20144033821300c205ba007c165001d0a5e587800e826704cc00740df8f16003a032c065001d01be06f800e807700ec0074023804601ba063c0c7001d05560aa800e8227044c00740198032003a14acb9b001d043e087800e8027004c007429190f2003a08ac115001d02de05b800e844f089c007406380c6003a0b8c171001d02f605e800e851f2c7400741218242003a0bcc179001d00f601e800e851b10cc00740c38186003a145cc9f001d042e085800e81db03b400742898c3e003a00dc01b001d06c60d8800e850b154c00742838f3a003a056c0ad001d09fe1a6800e84f32574007427588da003a136c26d001d016e02d800e84d71f94007416b82d6003a134c423001d0986206800e84bf1274007425b8ba2003a12ac5b3001d09462b0800e849b126400742498d42003a121c49b001d0906388800e82ef05dc007423f96f6) (ReplayFast.packedGroup 6 0xa3c0998143083e218c09088bb0d0a1b2445183f3002d003e040800b800616140058009004e08da005c00302be003c005815c801f002c0078377027206c4002c009000e0cfc0df806f000a081c0ee400f800215e4004800f00260324005801d003e00ac05d401f8002002c003801f049d007600084791625004e000800b0039003e082800b8212002c00480070712003c0098021009a00b408d805b015a00940dc8149173202e2012c0010012002c1c4800f002600842bc802d00b6046440a847f16e6065c0128223063a0962012c11b015100863478000802700f4000400f800200241fb800b0af2003c40a847f12ee1bf434380cf04ba08cc0a28001001211fc4bb86fd019e18bc2bc83890025003e1fb800b001215e41c480cf02662194000800908f2161c37e8687192209740b087908017002c2bc80ef0e9d002e0008041009600241c480d501de15e4007881500160304432400f800211fc4bb86fd0d0e003a009c8dd0f21003e0048d05047e1e42005c04b0286069c13c82950626045c68c40098006002400587db035a004c04840098006002c3ed815f0006002400587db001e078200fc399046100760038019849e000c147814303620e64031812102062d3c07c400f8006001c48780c30036003c2a5800b0fb600940e780e30621002600180910002000c39b800b0fb60e2400784790b0e1bec37e862f003a032c0048779014e00ba004c0010006002c3ed838908f2161c3798897001213ec00c401d8006002c07782c6802f00040018007032a15c403240138006007a007c00300161f6c0af8003000e002402380030fb2006c568814903f20224562800f039607541128059022603c40b64009800600241fb87dc8013000c02e400780060004083821b002e0024009800703d6032400e852508f206a44aa89ed04c60e2c46b867d0cfe1a0c11d823d1122233c32d867304ee00a42298ab70aa2153c15582f909d21a44199862707460e94024401d800600040f58011009a05cc24089210af20e2409c886507ba085a003c0030026002400b821b020e1f6400e81ad0ef2001c0b987dd006e057c0008003020e11e42928025017a008437281b1118a1bfc3e540258006006c12280a4803b000c083801d02bd007e11f833f02060364145401d8006001c00cc7dd003608fc19f828b0205004e00180010012005c10d8013019200741fb801f000e1e440d788290031007e00183f70696041a00ec0030002086c009810703d6004400b834308f2001c00e858706ee08c409c401d80020fdc37888cf0316006610a87c48027000c08383f703c10026001821b020e010400481ad002600440778019000e00cc3c8825701ad00660018017020e03bc1a540138006001c12340098006004c00440178006041c0af80030002152c10d8107003201dc01d8139002e07ac01285df0b0e1bf434380070176007457387c50e7e007a00ec003020e086c0f5801d0081009600180190076152c08d805b03e208fc0c681028033000c000821b020e0e24003801703d60064012803301de00b401ec4811a1100ce0018001020e086c0f580d507121e44015c48113c50096001821b000e005c00c810703d6010409983f7102a1e4437f86fd0d0e007655583c48033000c2a5805b003209d4081823e8033000c000810703d603541c4823f00fe040c14a85d31029005e0018007020e1f7400b8003003603ec5624017848a07e2009c04b047d002609680030afa041a003c0bf0007000c0f780250012000c0dd8013002e0064004800306b608841bf8791000e21a200cc00900060884420810f1859005e009800901ca088461680fe8027002400181bb01a60884434801310ca001c3c880090085001e01e8009000e2052009c0030c22004c00080030c2207640f7821d007a0ac419f8299071a01bc0e4801700ae011400c801d082a09ca004c00303de0024012c1d30402078c012800100f6036c101819103261512012c0030402074c0f7807b040607240e68070802f07bc0bb400980060d6c0048579002e000401f8003043a00f415880af10c613d40d281691195005e2bc81d9002e25fa00ec003129e0994133845a802f08b417a803f0282000c10e803d067e0e34043808d00de019c02280168033000c10e833f071a361c0378067002f072402b80dc80130004001821d007a0ac43088579007e218c0d284f5119616041f98299107d000e00b81ef000606cc00c822103b2002400e874e8013005c00181b303b2083401681ef003211c410e83cf001203ac00b8003036607bc11080e511e60dfa004c003007a234a001c00300e6005c00181d903de074c07b8127043a00f40128061042608843a788150e561ff43e280cb00d200b411f80330056002437b816700a101a6000847f006a07b404c864f0caa19dc09489df00d6053408081750332068c10480a1013e0ee2030c01703b2087401e81b701a21d3c40a80070f22010c028c57d01e5001e000847903de087401e81a5038d000e00080170af2076401e881303de08743a6822b10c606f401f814103a603dc116808f05ea07240b8827301c201e4030856b027e072c0018007047205fc578402b83de00f40e28153047e2804139401783de005c028802b13a208843a781d9003b23cc143801c80570004028801703de087401e82b104a6))) (q (q (ReplayFast.packedGroup 4 0x7c03f8223029e044401088bb0d020a7c5d5881500360a2c45480ab018d0086088814f01ca219400d828b11520554063401f8026006400a8009002e00b41a28023003e001c0da80208047002c072800710ca00c4010c01b167a2254088812502ae09f42bb4019801203b409b829504450056004800b0026005c01681e7003a00341e78015004200640744021801a00240098017005a20d434281e701aa029a00bc009023607fc1058147002e04540a78222803b004c00483450016012c07780ed002e00b400e8095003f205405983bd05cd007600980e5009603b40048017005a079c00682d1003a287c00a401d8012079c06a800b10be03a200bc11b18ad004e005800f0026204c00b802d003300d4004800d034203544fb40178016013a009c009001a003c00580d50026218c5d680a70d09004e00481a7052a088c113400f801600240f3803e801b00040058009000e02d400880190012002c05a8011001a01041fb800f070e01b4409400f8012002c05a800d001e0104016824b0026204c06480170d020a7c4b64017800200340058009016a0fdc434800f005a004c4098215069e04ac020810d079e092c3948007019a214405185b700be1b3438686bb0db2228c2d7802307f5004e001800d0016002405a801107ee21a40078041005a) (ReplayFast.packedGroup 2 0x19cc009805502f5004e007800b0012004406f874c801f0004006800b0012003c3a6808b003206a439e847b00721d3c27a8a0f0dc6225c27d85af0096287a007c013070e003c00c88d2801f004c1c3800d001600240078813016e089c10b8087077a053c088826d0139004e0048013003a005c01680150032)) (q (ReplayFast.packedGroup 1 0x40018007049e000c0d883990009000e001800f0026003404140138012003c029400d80060004004800d0016003c008808b035204b427a818f0e12) (ReplayFast.packedGroup 0 0x30016002400080110e9a001c0fa84108003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462517 : (runProg 6 (evenMask 217) (s2462517,get4 s2462517 0) p2462517).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h58 h64 h75 h90 h91 h94 h107
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u122 := (R u58 Z2946 58)
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s2462517 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4101,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1438,(R u107 Z2414 107),Z3302⟩,⟨Z441,Z1712,Z2656,Z3616⟩,⟨Z876,(R u101 Z1936 101),Z2781,Z3868⟩,⟨Z1125,Z2238,(R u58 (R u57 Z2952 57) 58),Z3988⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u94 (R u90 Z1539 90) 94),Z2487,Z3321⟩,⟨Z605,Z1757,Z2678,Z3663⟩,⟨(R u90 Z908 90),Z2025,Z2808,Z3921⟩,⟨Z1193,(R Z2275 u76 76),(R u121 Z3142 121),Z4008⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),Z4138,(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,Z1569,Z2580,Z3382⟩,⟨Z759,Z1847,Z2694,Z3758⟩,⟨Z970,(R u121 Z2096 121),Z2847,(R Z3950 u76 76)⟩,⟨Z1224,Z2332,(R u94 Z3204 94),Z4061⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4161,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1631 u64 64),Z2627,Z3501⟩,⟨(R (R Z806 u76 76) u79 79),(R u101 Z1890 101),Z2748,Z3826⟩,⟨Z1025,(R Z2166 u122 122),Z2899,Z3969⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2369,(R Z3258 u123 123),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4105,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z2456 u64 64),Z3306⟩,⟨(R u90 Z483 90),Z1728,Z2660,Z3620⟩,⟨(R u90 Z892 90),(R u101 Z1941 101),Z2791,Z3877⟩,⟨Z1151,Z2242,Z3095,Z3993⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4125,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u94 (R u90 Z1543 90) 94),(R u121 Z2525 121),Z3333⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1765,Z2682,Z3690⟩,⟨Z921,Z2033,Z2815,Z3933⟩,⟨Z1197,(R u101 Z2304 101),(R u121 Z3150 121),Z4013⟩⟩,⟨⟨⟨Z261,Z4149,Z261,Z261⟩,Z1588,(R Z2589 u122 122),Z3388⟩,⟨Z770,Z1865,Z2700,Z3762⟩,⟨Z993,(R Z2139 u41 41),Z2858,(R Z3955 u76 76)⟩,⟨Z1228,Z2342,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4066⟩⟩,⟨⟨⟨Z334,Z4165,Z334,Z334⟩,(R u94 Z1636 94),(R Z2642 u123 123),Z3514⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),Z2757,Z3830⟩,⟨(R Z1049 u5 5),(R u107 (R u75 Z2200 75) 107),Z2908,Z3974⟩,⟨Z1412,Z2374,(R Z3263 u123 123),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4110,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1499 u89 89),(R Z2461 u64 64),Z3310⟩,⟨(R Z567 u11 11),Z1749,Z2664,Z3651⟩,⟨(R u90 Z899 90),(R u37 (R u7 Z1974 7) 37),Z2796,Z3881⟩,⟨(R u71 Z1169 71),(R u107 Z2252 107),(R (R Z3100 u122 122) u123 123),Z3997⟩⟩,⟨⟨⟨Z158,Z4129,Z158,Z158⟩,(R u94 Z1550 94),Z2541,Z3341⟩,⟨(R Z676 u30 30),(R Z1814 u67 67),Z2686,Z3712⟩,⟨(R u91 Z945 91),Z2052,Z2829,(R Z3940 u76 76)⟩,⟨Z1202,(R u101 Z2313 101),Z3186,Z4050⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4153,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1603 u79 79),Z2594,Z3433⟩,⟨Z775,Z1870,(R (R Z2722 u49 49) u61 61),Z3780⟩,⟨Z997,Z2148,(R Z2884 u64 64),(R Z3959 u76 76)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z2348,Z3239,Z4070⟩⟩,⟨⟨(R u71 Z365 71),(R u94 Z1648 94),Z2647,Z3534⟩,⟨(R u65 Z843 65),(R u101 (R Z1904 u69 69) 101),Z2766,Z3858⟩,⟨(R Z1075 u69 69),(R u107 Z2207 107),(R u121 Z2939 121),Z3978⟩,⟨(R u91 (R u90 Z1422 90) 91),Z2381,Z3294,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u94 (R u90 Z1533 90) 94),Z2483,Z3316⟩,⟨(R Z571 u11 11),Z1753,Z2674,Z3656⟩,⟨(R u90 Z904 90),(R u101 (R u71 Z2000 71) 101),Z2802,Z3886⟩,⟨Z1183,Z2260,(R u121 Z3132 121),Z4004⟩⟩,⟨⟨⟨Z179,Z4134,Z179,Z179⟩,Z1557,Z2570,Z3359⟩,⟨(R u7 Z713 7),Z1839,Z2690,Z3753⟩,⟨Z956,Z2056,Z2837,(R Z3946 u76 76)⟩,⟨Z1217,(R u101 Z2322 101),(R u94 Z3194 94),Z4056⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4157,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1627 u30 30),Z2621,Z3439⟩,⟨Z798,(R u37 Z1880 37),(R u101 Z2738 101),Z3816⟩,⟨Z1020,Z2156,Z2891,Z3965⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z2362,Z3247,Z4075⟩⟩,⟨⟨(R u71 Z369 71),(R u101 (R u65 Z1692 65) 101),Z2652,Z3596⟩,⟨(R Z859 u89 89),(R u37 Z1908 37),Z2771,Z3862⟩,⟨Z1095,Z2234,(R u58 (R u57 Z2947 57) 58),Z3984⟩,⟨(R u91 Z1429 91),(R Z2404 u43 43),Z3298,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4102,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1447,(R u107 Z2420 107),Z3303⟩,⟨Z444,Z1723,Z2657,Z3617⟩,⟨Z877,(R u101 Z1937 101),Z2784,Z3873⟩,⟨(R u7 Z1145 7),Z2239,(R u58 (R u57 Z2954 57) 58),Z3989⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4121,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u94 Z1540 94),(R u121 Z2516 121),Z3322⟩,⟨Z609,Z1758,Z2679,Z3665⟩,⟨Z909,Z2028,Z2810,Z3925⟩,⟨Z1194,(R u37 Z2278 37),(R u121 Z3143 121),Z4010⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4139,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R u91 Z1580 91),Z2583,Z3384⟩,⟨Z761,Z1848,Z2696,Z3759⟩,⟨Z973,(R u121 (R u107 Z2102 107) 121),Z2853,(R Z3951 u76 76)⟩,⟨Z1225,Z2333,(R Z3205 u122 122),Z4062⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4162,(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R Z1632 u30 30) u64 64),Z2630,Z3509⟩,⟨(R (R Z807 u76 76) u79 79),(R u101 Z1891 101),Z2753,Z3827⟩,⟨Z1027,(R Z2167 u122 122),Z2902,Z3970⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2371,(R Z3259 u123 123),Z4083⟩⟩⟩,⟨⟨⟨⟨Z35,Z4107,Z35,Z35⟩,(R u94 Z1475 94),(R Z2458 u64 64),Z3307⟩,⟨(R u90 Z485 90),Z1734,Z2661,Z3632⟩,⟨Z894,(R u37 (R u7 Z1962 7) 37),Z2792,Z3878⟩,⟨(R u71 Z1161 71),Z2243,Z3096,Z3994⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4126,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u94 (R u90 Z1544 90) 94),(R u121 Z2529 121),Z3335⟩,⟨Z652,(R Z1787 u43 43),Z2683,Z3691⟩,⟨Z924,Z2034,Z2817,Z3935⟩,⟨Z1198,(R u101 Z2307 101),Z3155,Z4014⟩⟩,⟨⟨⟨Z264,Z4150,Z264,Z264⟩,(R u91 Z1590 91),(R Z2591 u122 122),Z3390⟩,⟨Z771,Z1867,(R u37 Z2703 37),Z3763⟩,⟨Z994,Z2144,Z2859,(R Z3956 u76 76)⟩,⟨Z1229,Z2343,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4067⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4166,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u94 Z1645 94),(R Z2644 u123 123),Z3515⟩,⟨(R u1 Z823 1),(R u101 Z1898 101),Z2760,Z3831⟩,⟨Z1056,(R u107 Z2201 107),Z2909,Z3975⟩,⟨Z1413,Z2377,Z3291,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4111,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u94 (R u90 Z1527 90) 94),Z2464,Z3311⟩,⟨(R Z568 u11 11),Z1750,Z2665,Z3652⟩,⟨(R u90 Z901 90),(R u101 (R u71 Z1988 71) 101),Z2797,Z3882⟩,⟨(R u71 Z1174 71),(R u107 Z2254 107),(R (R Z3101 u122 122) u123 123),Z3998⟩⟩,⟨⟨⟨Z159,Z4130,Z159,Z159⟩,Z1553,Z2560,Z3351⟩,⟨(R Z678 u30 30),Z1818,Z2687,Z3715⟩,⟨(R u91 Z948 91),Z2053,Z2832,(R Z3941 u76 76)⟩,⟨Z1209,(R u101 Z2316 101),Z3187,Z4052⟩⟩,⟨⟨⟨Z286,Z4154,Z286,Z286⟩,Z1606,(R (R Z2615 u49 49) u59 59),Z3434⟩,⟨Z776,(R u37 Z1873 37),(R u101 Z2729 101),Z3784⟩,⟨Z1000,Z2150,(R Z2885 u64 64),Z3960⟩,⟨(R u94 (R u90 Z1326 90) 94),Z2356,Z3240,Z4072⟩⟩,⟨⟨(R u71 Z366 71),Z1657,Z2648,Z3536⟩,⟨(R u65 Z847 65),Z1905,Z2767,Z3859⟩,⟨Z1076,(R u107 (R u75 Z2214 75) 107),(R u121 Z2940 121),Z3979⟩,⟨(R u91 (R u90 Z1424 90) 91),Z2382,Z3295,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u94 Z1536 94),Z2484,Z3317⟩,⟨Z572,Z1754,Z2675,Z3658⟩,⟨(R u90 Z905 90),Z2011,Z2803,(R Z3895 u76 76)⟩,⟨Z1186,Z2261,(R u121 Z3136 121),Z4005⟩⟩,⟨⟨⟨Z180,Z4135,Z180,Z180⟩,Z1562,Z2571,Z3372⟩,⟨(R u7 Z719 7),Z1843,Z2691,Z3754⟩,⟨(R u91 Z958 91),Z2057,Z2839,(R Z3947 u76 76)⟩,⟨Z1219,Z2325,Z3198,Z4058⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4158,(R u7 Z315 7),(R u7 Z315 7)⟩,(R (R Z1628 u30 30) u64 64),Z2623,Z3452⟩,⟨Z799,(R u37 Z1885 37),(R u101 Z2740 101),Z3818⟩,⟨Z1021,Z2158,Z2892,Z3966⟩,⟨(R u91 Z1372 91),Z2366,Z3251,Z4076⟩⟩,⟨⟨(R u71 Z370 71),(R u101 (R u65 Z1698 65) 101),Z2653,Z3613⟩,⟨Z864,(R u37 Z1912 37),Z2772,Z3863⟩,⟨(R Z1098 u30 30),Z2235,(R u58 (R u57 Z2948 57) 58),Z3985⟩,⟨(R u90 Z1431 90),(R Z2408 u43 43),Z3299,Z4098⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4103,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),(R Z2432 u79 79),Z3304⟩,⟨Z453,Z1724,Z2658,Z3618⟩,⟨Z880,(R u101 Z1938 101),Z2786,Z3874⟩,⟨(R u7 Z1146 7),Z2240,Z3052,Z3990⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u94 Z1541 94),(R u121 Z2519 121),Z3324⟩,⟨Z612,Z1760,Z2680,Z3666⟩,⟨(R u90 Z910 90),Z2029,Z2811,Z3927⟩,⟨Z1195,(R u37 Z2291 37),(R u121 Z3144 121),Z4011⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),Z4147,(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,(R u91 Z1584 91),Z2586,Z3385⟩,⟨Z764,Z1855,Z2697,Z3760⟩,⟨Z991,Z2117,Z2855,(R Z3953 u76 76)⟩,⟨Z1226,Z2340,Z3211,Z4063⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4163,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u94 Z1634 94),Z2632,Z3510⟩,⟨(R Z808 u79 79),(R u101 Z1892 101),Z2754,Z3828⟩,⟨Z1028,(R Z2168 u122 122),Z2906,Z3971⟩,⟨Z1394,Z2372,(R Z3260 u123 123),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4108,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u94 Z1476 94),(R Z2459 u64 64),Z3308⟩,⟨(R u90 Z486 90),Z1735,Z2662,Z3633⟩,⟨(R u90 Z895 90),(R u37 (R u7 Z1971 7) 37),Z2793,Z3879⟩,⟨(R u71 Z1163 71),(R u107 Z2250 107),Z3097,Z3995⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R u94 (R u90 Z1545 90) 94),(R u121 Z2532 121),Z3337⟩,⟨Z657,(R Z1791 u43 43),Z2684,Z3696⟩,⟨Z930,Z2048,Z2821,Z3937⟩,⟨Z1199,(R u101 Z2310 101),Z3158,Z4015⟩⟩,⟨⟨⟨Z267,Z4151,Z267,Z267⟩,(R u91 Z1592 91),(R Z2592 u122 122),Z3397⟩,⟨Z772,Z1868,(R u37 Z2710 37),Z3764⟩,⟨Z995,Z2145,(R Z2880 u64 64),(R Z3957 u76 76)⟩,⟨Z1230,Z2344,(R (R (R Z3234 u59 59) u61 61) u64 64),Z4068⟩⟩,⟨⟨⟨Z360,Z4167,Z360,Z360⟩,(R u94 Z1646 94),(R Z2645 u123 123),Z3517⟩,⟨(R (R Z833 u25 25) u49 49),(R u101 Z1899 101),Z2764,Z3832⟩,⟨(R Z1070 u69 69),(R u107 (R u75 Z2203 75) 107),Z2910,Z3976⟩,⟨Z1414,Z2378,Z3292,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4112,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u94 (R u90 Z1531 90) 94),Z2465,Z3314⟩,⟨(R Z569 u11 11),Z1751,Z2666,Z3653⟩,⟨Z902,(R u101 (R u71 Z1997 71) 101),Z2798,Z3884⟩,⟨(R u71 Z1175 71),(R u107 Z2255 107),(R (R Z3102 u122 122) u123 123),Z4001⟩⟩,⟨⟨⟨Z161,Z4131,Z161,Z161⟩,Z1555,(R Z2564 u49 49),Z3352⟩,⟨Z685,Z1831,Z2688,Z3733⟩,⟨(R u91 Z952 91),Z2054,Z2833,(R Z3944 u76 76)⟩,⟨Z1213,(R u101 Z2317 101),(R u94 Z3188 94),Z4053⟩⟩,⟨⟨⟨Z288,Z4155,Z288,Z288⟩,Z1611,(R (R Z2616 u49 49) u59 59),Z3436⟩,⟨Z777,(R u37 Z1875 37),(R u101 Z2732 101),Z3789⟩,⟨Z1017,Z2152,Z2886,Z3961⟩,⟨(R u90 Z1328 90),Z2358,Z3241,Z4073⟩⟩,⟨⟨(R u71 Z367 71),(R u37 (R u1 Z1666 1) 37),Z2649,Z3540⟩,⟨(R u65 Z853 65),(R u37 Z1906 37),Z2768,Z3860⟩,⟨Z1077,(R (R u107 Z2217 107) u123 123),(R u121 Z2942 121),Z3980⟩,⟨(R u91 Z1425 91),Z2385,Z3296,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4118,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u94 (R u90 Z1537 90) 94),Z2485,Z3318⟩,⟨Z599,Z1755,Z2676,Z3660⟩,⟨Z906,Z2022,Z2806,Z3897⟩,⟨Z1187,Z2263,(R u121 Z3137 121),Z4006⟩⟩,⟨⟨⟨Z183,Z4136,Z183,Z183⟩,Z1563,Z2573,Z3373⟩,⟨(R u7 Z720 7),Z1844,Z2692,Z3756⟩,⟨(R u91 Z961 91),Z2059,Z2841,(R Z3948 u76 76)⟩,⟨Z1220,Z2329,(R u94 Z3199 94),Z4059⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4159,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1629 u30 30) u64 64),Z2624,Z3458⟩,⟨Z804,(R u37 (R Z1888 u5 5) 37),(R u101 Z2745 101),Z3820⟩,⟨Z1022,Z2161,Z2894,Z3967⟩,⟨(R u91 (R u75 Z1373 75) 91),Z2367,Z3252,Z4077⟩⟩,⟨⟨Z386,(R u101 (R u65 Z1703 65) 101),Z2654,Z3614⟩,⟨Z865,(R u101 Z1932 101),Z2776,Z3864⟩,⟨(R Z1100 u30 30),Z2236,(R u58 (R u57 Z2949 57) 58),Z3986⟩,⟨(R u90 Z1433 90),(R u107 Z2409 107),Z3300,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4104,(R u65 Z33 65),(R u65 Z33 65)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),Z2435,Z3305⟩,⟨Z455,Z1726,Z2659,Z3619⟩,⟨Z891,(R u101 Z1939 101),Z2790,Z3875⟩,⟨(R u7 Z1148 7),Z2241,(R (R Z3077 u59 59) u64 64),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4124,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u94 Z1542 94),(R u121 Z2523 121),Z3328⟩,⟨(R (R (R Z646 u69 69) u73 73) u79 79),Z1761,Z2681,Z3689⟩,⟨Z917,Z2031,Z2813,Z3931⟩,⟨Z1196,(R (R Z2299 u41 41) u61 61),(R u121 Z3149 121),Z4012⟩⟩,⟨⟨⟨Z247,Z4148,Z247,Z247⟩,(R u91 Z1586 91),(R Z2588 u122 122),Z3386⟩,⟨Z768,Z1860,Z2698,Z3761⟩,⟨Z992,Z2135,Z2856,(R Z3954 u76 76)⟩,⟨Z1227,Z2341,Z3231,Z4064⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4164,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,(R u94 Z1635 94),(R Z2641 u123 123),Z3512⟩,⟨Z811,(R u101 Z1895 101),Z2755,Z3829⟩,⟨Z1032,(R Z2169 u122 122),Z2907,Z3973⟩,⟨Z1411,Z2373,(R Z3262 u123 123),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4109,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u94 Z1477 94),(R Z2460 u64 64),Z3309⟩,⟨(R (R Z488 u73 73) u76 76),Z1737,Z2663,Z3635⟩,⟨Z897,(R u37 (R u7 Z1973 7) 37),Z2795,Z3880⟩,⟨(R u71 Z1165 71),(R u107 Z2251 107),(R (R Z3099 u122 122) u123 123),Z3996⟩⟩,⟨⟨⟨Z155,Z4128,Z155,Z155⟩,(R u94 Z1546 94),Z2537,Z3339⟩,⟨(R Z675 u30 30),(R u107 Z1799 107),Z2685,Z3708⟩,⟨(R Z943 u27 27),Z2051,Z2824,(R Z3939 u76 76)⟩,⟨Z1200,(R u101 Z2311 101),(R (R (R Z3182 u30 30) u61 61) u64 64),Z4016⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4152,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u91 Z1597 91),(R Z2593 u122 122),Z3432⟩,⟨Z774,Z1869,(R u37 Z2716 37),Z3776⟩,⟨Z996,Z2147,(R Z2881 u64 64),(R Z3958 u76 76)⟩,⟨Z1232,Z2345,(R (R Z3236 u59 59) u64 64),Z4069⟩⟩,⟨⟨(R u71 Z361 71),(R u94 Z1647 94),(R Z2646 u123 123),Z3528⟩,⟨(R u65 Z840 65),(R u101 Z1901 101),Z2765,Z3854⟩,⟨(R Z1073 u69 69),(R u107 (R u75 Z2205 75) 107),Z2911,Z3977⟩,⟨(R u91 (R u90 Z1421 90) 91),Z2379,Z3293,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4113,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u94 (R u90 Z1532 90) 94),Z2482,Z3315⟩,⟨(R Z570 u11 11),Z1752,Z2667,Z3654⟩,⟨Z903,(R u101 (R u71 Z1999 71) 101),Z2800,Z3885⟩,⟨Z1182,(R u107 Z2257 107),(R Z3103 u123 123),Z4002⟩⟩,⟨⟨⟨Z164,Z4133,Z164,Z164⟩,Z1556,Z2568,Z3353⟩,⟨(R u94 Z690 94),Z1834,Z2689,Z3752⟩,⟨(R u91 Z954 91),Z2055,Z2834,(R Z3945 u76 76)⟩,⟨Z1215,(R u101 Z2320 101),(R u94 Z3193 94),Z4055⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4156,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1612,(R (R Z2618 u49 49) u59 59),Z3437⟩,⟨Z778,(R u37 Z1879 37),(R u101 Z2734 101),Z3801⟩,⟨Z1018,Z2154,Z2888,Z3964⟩,⟨(R u94 (R u90 Z1331 90) 94),Z2361,Z3246,Z4074⟩⟩,⟨⟨(R u71 Z368 71),(R u37 (R u1 Z1672 1) 37),Z2651,Z3589⟩,⟨(R u65 Z856 65),(R u37 Z1907 37),Z2769,Z3861⟩,⟨Z1088,Z2223,(R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123),Z3983⟩,⟨(R u91 Z1427 91),Z2392,Z3297,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4119,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u94 (R u90 Z1538 90) 94),Z2486,Z3319⟩,⟨Z602,Z1756,Z2677,Z3661⟩,⟨(R u90 Z907 90),Z2024,Z2807,Z3899⟩,⟨Z1191,Z2266,(R u121 Z3138 121),Z4007⟩⟩,⟨⟨⟨Z186,Z4137,Z186,Z186⟩,Z1568,Z2579,Z3375⟩,⟨Z758,Z1845,Z2693,Z3757⟩,⟨(R Z966 u67 67),(R u121 (R u107 Z2093 107) 121),Z2843,(R Z3949 u76 76)⟩,⟨Z1221,Z2330,(R u94 Z3200 94),Z4060⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4160,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1630 u30 30) u64 64),Z2626,Z3477⟩,⟨(R (R Z805 u76 76) u79 79),(R u101 Z1889 101),(R u101 Z2746 101),Z3823⟩,⟨Z1023,(R Z2164 u122 122),Z2896,Z3968⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2368,Z3257,Z4078⟩⟩,⟨⟨Z440,(R u101 (R u65 Z1704 65) 101),Z2655,Z3615⟩,⟨Z868,(R u101 Z1933 101),Z2780,Z3866⟩,⟨(R Z1102 u30 30),Z2237,(R u58 (R u57 Z2951 57) 58),Z3987⟩,⟨(R u90 Z1435 90),Z2411,Z3301,Z4100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462517 ok2462517)
