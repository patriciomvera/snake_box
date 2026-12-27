import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2468274 : Store4 := (node (node (node (node (node (lf 286725) (lf 140200686117039) (lf 139104060407996) (lf 15033983072)) (node (lf 10403111059) (lf 14832738445) (lf 3375445) (lf 10403111059)) (node (lf 123705863905425) (lf 123709890928845) (lf 16107044871) (lf 123705863905425)) (node (lf 4228243495) (lf 1941613) (lf 126455380754476) (lf 4228243495))) (node (node (lf 13221601413) (lf 581699) (lf 8389402689) (lf 14228774996)) (node (lf 47832446984211) (lf 123709085556881) (lf 3424613) (lf 47832446984211)) (node (lf 99517145063557) (lf 1843297) (lf 116558433779736) (lf 99517145063557)) (node (lf 12685058213) (lf 139104396091597) (lf 126455917625396) (lf 12685058213))) (node (node (lf 92919001391241) (lf 7896134315035445444742) (lf 3211535) (lf 138552693194836)) (node (lf 50031738724379) (lf 1531270608053633044) (lf 3424627) (lf 50031738724379)) (node (lf 3288670247) (lf 6778806307) (lf 123155772080156) (lf 3288670247)) (node (lf 434201) (lf 140203773452463) (lf 16107044918) (lf 434201))) (node (node (lf 1302673) (lf 1695949) (lf 3309881) (lf 139653412798566)) (node (lf 12819112095) (lf 119311307448473) (lf 12080701492) (lf 12819112095)) (node (lf 1417261) (lf 130857454854310) (lf 116559507521576) (lf 1417261)) (node (lf 106115557187765) (lf 1666398938913718322) (lf 12885549120) (lf 106115557187765)))) (node (node (node (lf 1597573) (lf 864796144299262110) (lf 17114710206) (lf 16107724912)) (node (lf 46731190542357) (lf 778319) (lf 3490133) (lf 46731190542357)) (node (lf 87650737709102135901454371) (lf 139103322218653) (lf 17046757502) (lf 87650737709102135901454371)) (node (lf 12819226795) (lf 62129722662957) (lf 12080037940) (lf 12819226795))) (node (node (lf 581639) (lf 1630403) (lf 3195139) (lf 15301640271)) (node (lf 963857191810515078) (lf 132505178546321) (lf 3359079) (lf 963857191810515078)) (node (lf 1368103) (lf 123710025212065) (lf 131951596797976) (lf 1368103)) (node (lf 11437260579116744491030) (lf 9298240007368016167084) (lf 12482723894) (lf 11437260579116744491030))) (node (node (lf 7379382255801213173892) (lf 1477224663142154308) (lf 3522845) (lf 139652339056726)) (node (lf 15944730714125) (lf 1540282755446358086) (lf 3187075) (lf 15944730714125)) (node (lf 127554691580068) (lf 1603340847750594596) (lf 138548935098396) (lf 127554691580068)) (node (lf 11511056562061215858712) (lf 132507192107241) (lf 13087752250) (lf 11511056562061215858712))) (node (node (lf 1695919) (lf 1925327) (lf 3350935) (lf 1695919)) (node (lf 14966841503) (lf 14967087323) (lf 12886007872) (lf 14966841503)) (node (lf 90673421238059478307651620) (lf 132506789404873) (lf 131952670539816) (lf 90673421238059478307651620)) (node (lf 106115557138605) (lf 1876181) (lf 123158187999296) (lf 106115557138605)))) (node (node (node (lf 872488965) (lf 532529) (lf 8523849841) (lf 13422420040)) (node (lf 99516071190675) (lf 1827023) (lf 3424599) (lf 99516071190675)) (node (lf 1351717) (lf 140202833862875) (lf 98966247473176) (lf 1351717)) (node (lf 3691421747) (lf 59930162339885) (lf 13087703092) (lf 3691421747))) (node (node (lf 1630343) (lf 55531042054213) (lf 3326211) (lf 16912449615)) (node (lf 720660063086346376) (lf 6107603027) (lf 3506535) (lf 720660063086346376)) (node (lf 88858040197222780681601030) (lf 123709890896033) (lf 94568469331996) (lf 88858040197222780681601030)) (node (lf 4362526745) (lf 110621361578709332567638062) (lf 13422362678) (lf 4362526745))) (node (node (lf 42334217805837) (lf 7969930299079227113608) (lf 3227943) (lf 138553498501216)) (node (lf 85837127663781805736230924) (lf 122609976533143) (lf 3441021) (lf 85837127663781805736230924)) (node (lf 32438747504683) (lf 1062977070777794724) (lf 11274731560) (lf 32438747504683)) (node (lf 1548349) (lf 132507124990160) (lf 123157785346106) (lf 1548349))) (node (node (lf 5435957257) (lf 1053962173398220994) (lf 3408201) (lf 5435957257)) (node (lf 123705863954585) (lf 51133398294557) (lf 14227767303) (lf 123705863954585)) (node (lf 130303739125925) (lf 128108474212521) (lf 11543167020) (lf 130303739125925)) (node (lf 139101174472877) (lf 8389615675) (lf 138551351017536) (lf 139101174472877)))) (node (node (node (lf 10000343173) (lf 106115624304800) (lf 1040449) (lf 131954818023496)) (node (lf 99516071190661) (lf 44535388905489) (lf 3490145) (lf 99516071190661)) (node (lf 55528357404677) (lf 140202833862815) (lf 13087473688) (lf 55528357404677)) (node (lf 3959840787) (lf 132507057873069) (lf 116560312827956) (lf 3959840787))) (node (node (lf 79790579942186610048679940) (lf 7822338331541218279556) (lf 3547567) (lf 123159530176596)) (node (lf 972865490711134344) (lf 1744981) (lf 3342703) (lf 972865490711134344)) (node (lf 1035923583015338118) (lf 1013431976446263456) (lf 105563585773596) (lf 1035923583015338118)) (node (lf 4362510361) (lf 140203907735783) (lf 14362001462) (lf 4362510361))) (node (node (lf 647185) (lf 647245) (lf 3473717) (lf 138553766936676)) (node (lf 121508719730829) (lf 123709622509769) (lf 10201653272) (lf 121508719730829)) (node (lf 102815948431523) (lf 1612345298024710182) (lf 13087604776) (lf 102815948431523)) (node (lf 68723570860061) (lf 1007699) (lf 138550948364346) (lf 68723570860061))) (node (node (lf 14027071633) (lf 14832771277) (lf 3244363) (lf 14027071633)) (node (lf 106113677893777) (lf 68725718556701) (lf 15033491552) (lf 106113677893777)) (node (lf 130304812884109) (lf 7315742763) (lf 116559775957036) (lf 130304812884109)) (node (lf 69823216705591) (lf 8389501021) (lf 1695939) (lf 69823216705591))))) (node (node (node (node (lf 9518817198302440767492) (lf 140200686117023) (lf 2089087) (lf 15301640259)) (node (lf 84672462880915) (lf 15906480269) (lf 3391829) (lf 84672462880915)) (node (lf 123708011454617) (lf 123709890928797) (lf 16107233392) (lf 123708011454617)) (node (lf 7449468967) (lf 59930565189677) (lf 131952938975276) (lf 7449468967))) (node (node (lf 11074183301) (lf 680003) (lf 925793) (lf 14362001487)) (node (lf 87421443301523) (lf 132505178579089) (lf 3457381) (lf 87421443301523)) (node (lf 125906229469349) (lf 12986944728738600452128) (lf 123155503644696) (lf 125906229469349)) (node (lf 12685058197) (lf 139104396091565) (lf 131953475846196) (lf 12685058197))) (node (node (lf 110511187435657) (lf 8486430125394151096454) (lf 3244303) (lf 139652204838996)) (node (lf 837756402579759250) (lf 1531274456545656852) (lf 3506547) (lf 837756402579759250)) (node (lf 128104447402149) (lf 7181492323) (lf 125354795368476) (lf 128104447402149)) (node (lf 532521) (lf 9372022478413690945710) (lf 16912449590) (lf 532521))) (node (node (lf 1433745) (lf 1794253) (lf 3359035) (lf 138554572243056)) (node (lf 10671579287) (lf 123709622395033) (lf 442375) (lf 10671579287)) (node (lf 59926403964965) (lf 1071984270166769830) (lf 117659019165736) (lf 59926403964965)) (node (lf 106115557187757) (lf 2072805) (lf 13893107776) (lf 106115557187757)))) (node (node (node (lf 1597587) (lf 1144019321196232862) (lf 17114579134) (lf 16912449603)) (node (lf 46731190509573) (lf 909391) (lf 3539285) (lf 46731190509573)) (node (lf 11208532131) (lf 9298154428528259072156) (lf 85772107743256) (lf 11208532131)) (node (lf 12819226791) (lf 68727060930605) (lf 102266661453876) (lf 12819226791))) (node (node (lf 1122439) (lf 1613893) (lf 3227907) (lf 15436734566)) (node (lf 1253401) (lf 132506252353681) (lf 3408231) (lf 1253401)) (node (lf 56628003266595) (lf 123710025179345) (lf 138548666662936) (lf 56628003266595)) (node (lf 4362526773) (lf 9298226494919463764140) (lf 12885426230) (lf 4362526773))) (node (node (lf 7379454313395251101828) (lf 1477220814650114056) (lf 3391779) (lf 125359358771296)) (node (lf 51129237020685) (lf 1540282755446358038) (lf 3219847) (lf 51129237020685)) (node (lf 1044928033423917192) (lf 1603336999258325028) (lf 139648446742556) (lf 1044928033423917192)) (node (lf 94905178124558541550665770) (lf 132507192074449) (lf 109963645616186) (lf 94905178124558541550665770))) (node (node (lf 927837191354318982) (lf 1794243) (lf 3547567) (lf 927837191354318982)) (node (lf 1318945) (lf 14967070875) (lf 13422878792) (lf 1318945)) (node (lf 90673421238059478307651596) (lf 132506789404841) (lf 138549740404776) (lf 90673421238059478307651596)) (node (lf 106115557138589) (lf 1876149) (lf 125357211287616) (lf 106115557138589)))) (node (node (node (lf 2483200005) (lf 106115691421857) (lf 8523849825) (lf 116561655005256)) (node (lf 117108257235091) (lf 1958095) (lf 3473751) (lf 117108257235091)) (node (lf 55528357404707) (lf 123710025195679) (lf 10200989720) (lf 55528357404707)) (node (lf 3959857203) (lf 68726792233005) (lf 109963242962996) (lf 3959857203))) (node (node (lf 1122313) (lf 55530236715013) (lf 3350935) (lf 16913129596)) (node (lf 7969714099905612644488) (lf 5704933395) (lf 3539303) (lf 7969714099905612644488)) (node (lf 127004935774371) (lf 1013431976714764496) (lf 98966515908636) (lf 127004935774371)) (node (lf 532535) (lf 132507192090855) (lf 647222) (lf 532535))) (node (node (lf 918820095555379332) (lf 8560226109437932765320) (lf 3309863) (lf 139653010145376)) (node (lf 88521223348365) (lf 122060287959238) (lf 3473789) (lf 88521223348365)) (node (lf 32438613270563) (lf 1892455) (lf 102265856147496) (lf 32438613270563)) (node (lf 33539064504349) (lf 132507124957392) (lf 125356808634426) (lf 33539064504349))) (node (node (lf 5436219409) (lf 1679437) (lf 3457353) (lf 5436219409)) (node (lf 123708011454623) (lf 53332555767837) (lf 14228185172) (lf 123708011454623)) (node (lf 130304812884139) (lf 132506789159081) (lf 102266124582956) (lf 130304812884139)) (node (lf 139101174472861) (lf 8523833403) (lf 139650862661696) (lf 139101174472861)))) (node (node (node (lf 11074084997) (lf 12953567392) (lf 1024113) (lf 138551887888456)) (node (lf 117110136316053) (lf 53331750363153) (lf 3514795) (lf 117110136316053)) (node (lf 99517145063587) (lf 140202699612375) (lf 109961363914776) (lf 99517145063587)) (node (lf 1482805) (lf 139104127639725) (lf 117659824472116) (lf 1482805))) (node (node (lf 92918464454789) (lf 1630279) (lf 3178761) (lf 125358553464916)) (node (lf 972865490711117960) (lf 46734814781461) (lf 3482023) (lf 972865490711117960)) (node (lf 1384489) (lf 1013430876934635680) (lf 109961632350236) (lf 1384489)) (node (lf 532533) (lf 132507192058031) (lf 15033172022) (lf 532533))) (node (node (lf 647199) (lf 745551) (lf 3506485) (lf 139653278580836)) (node (lf 8117414157133615939732) (lf 123709622509721) (lf 11274616839) (lf 8117414157133615939732)) (node (lf 1053937981860438178) (lf 1612349146650951718) (lf 109962437656616) (lf 1053937981860438178)) (node (lf 68723839311917) (lf 1007667) (lf 139650460008506) (lf 68723839311917))) (node (node (lf 936836693155217544) (lf 15906513101) (lf 3342667) (lf 936836693155217544)) (node (lf 123705863938193) (lf 123709890978005) (lf 15301640199) (lf 123705863938193)) (node (lf 846771849111306380) (lf 7449960547) (lf 117659287601196) (lf 846771849111306380)) (node (lf 106115691405487) (lf 14020088513050138345532) (lf 14228676692) (lf 106115691405487))))) (node (node (node (node (lf 1204357) (lf 140200551866543) (lf 140203773386943) (lf 15302418532)) (node (lf 1220629) (lf 663631) (lf 3424597) (lf 1220629)) (node (lf 123708011454609) (lf 139103322218701) (lf 16912449543) (lf 123708011454609)) (node (lf 7449600047) (lf 68726792478765) (lf 138550008840236) (lf 7449600047))) (node (node (lf 73735) (lf 811075) (lf 925761) (lf 15033172047)) (node (lf 118207768879251) (lf 132506252353737) (lf 3506533) (lf 118207768879251)) (node (lf 125905424130181) (lf 123710025212121) (lf 125354526933016) (lf 125905424130181)) (node (lf 103366241058964) (lf 132507057627309) (lf 138550545711156) (lf 103366241058964))) (node (node (lf 110512261177481) (lf 8486466157489704943750) (lf 3293455) (lf 131955757547606)) (node (lf 981886983952629915) (lf 14832836821) (lf 3252619) (lf 981886983952629915)) (node (lf 128104447385737) (lf 6913024035) (lf 126454307012636) (lf 128104447385737)) (node (lf 532505) (lf 1974385) (lf 17046683702) (lf 532505))) (node (node (lf 1695889) (lf 1925325) (lf 3440955) (lf 139654083887216)) (node (lf 12819095707) (lf 977398781112287384) (lf 1105974) (lf 12819095707)) (node (lf 59926403915789) (lf 130857387475110) (lf 123156577386536) (lf 59926403915789)) (node (lf 139101174472891) (lf 2072789) (lf 116561118134336) (lf 139101174472891)))) (node (node (node (lf 1597603) (lf 1581121) (lf 140203706269886) (lf 16913031292)) (node (lf 46732801187861) (lf 1712335) (lf 3359063) (lf 46732801187861)) (node (lf 11476967587) (lf 1826911) (lf 92369177608216) (lf 11476967587)) (node (lf 16040452263) (lf 68726792429645) (lf 105565196386356) (lf 16040452263))) (node (node (lf 1237127) (lf 46734412161093) (lf 3252619) (lf 16107044943)) (node (lf 88520954912905) (lf 8265082710607389065360) (lf 3424615) (lf 88520954912905)) (node (lf 56628540137507) (lf 123710025113761) (lf 139648178307096) (lf 56628540137507)) (node (lf 3691421721) (lf 9298240007367613317292) (lf 548918) (lf 3691421721))) (node (node (lf 24740957921293) (lf 1477224663142137864) (lf 3522851) (lf 126458870415456)) (node (lf 85837127663781805736280084) (lf 1540278906820018198) (lf 3375485) (lf 85837127663781805736280084)) (node (lf 127554691580040) (lf 1603340847750348836) (lf 94569274638376) (lf 127554691580040)) (node (lf 94905178124558541550665754) (lf 132507057856721) (lf 13893058618) (lf 94905178124558541550665754))) (node (node (lf 1187857) (lf 1925315) (lf 3211591) (lf 1187857)) (node (lf 106113677910173) (lf 122060556427418) (lf 1105999) (lf 106113677910173)) (node (lf 90673421238057828838834188) (lf 128108608430249) (lf 139649252048936) (lf 90673421238057828838834188)) (node (lf 139101174472885) (lf 1745077) (lf 126456722931776) (lf 139101174472885)))) (node (node (node (lf 78582687194285503361908741) (lf 106115624304800) (lf 1040497) (lf 123158724870216)) (node (lf 86321931657349) (lf 1712209) (lf 3490135) (lf 86321931657349)) (node (lf 55528357437477) (lf 140202833862871) (lf 102264782405656) (lf 55528357437477)) (node (lf 3959873587) (lf 132507057873125) (lf 12080242740) (lf 3959873587))) (node (node (lf 40133315338245) (lf 55531042086981) (lf 3490053) (lf 17046683727)) (node (lf 972865490711134356) (lf 6107619411) (lf 3162479) (lf 972865490711134356)) (node (lf 127005338443943) (lf 1013431976714764448) (lf 10469425180) (lf 127005338443943)) (node (lf 450601) (lf 140203907735787) (lf 1695798) (lf 450601))) (node (node (lf 918828891648401540) (lf 8560262138234951729288) (lf 3326247) (lf 126459138850916)) (node (lf 121506572181645) (lf 122060287959190) (lf 3539325) (lf 121506572181645)) (node (lf 58827831877675) (lf 1612349146651181126) (lf 105564391079976) (lf 58827831877675)) (node (lf 33539064438813) (lf 132506990739664) (lf 126456320278586) (lf 33539064438813))) (node (node (lf 10805715081) (lf 7315628109) (lf 3490121) (lf 10805715081)) (node (lf 106113677893785) (lf 68725987057693) (lf 14362402902) (lf 106113677893785)) (node (lf 103915460010125) (lf 1925227) (lf 105564659515436) (lf 103915460010125)) (node (lf 9298010295745849426076) (lf 8255135803) (lf 13423370312) (lf 9298010295745849426076)))) (node (node (node (lf 10000375941) (lf 12953551008) (lf 1024097) (lf 139651399532616)) (node (lf 7822230220957683957892) (lf 101553901350691461298487312) (lf 3375461) (lf 7822230220957683957892)) (node (lf 99517413531813) (lf 140202699612319) (lf 10201194520) (lf 99517413531813)) (node (lf 11363464594523139899412) (lf 132507057823949) (lf 123157382692916) (lf 11363464594523139899412))) (node (node (lf 92919001325701) (lf 56630687899719) (lf 3293449) (lf 126458065109076)) (node (lf 32437673631771) (lf 1531274456545771588) (lf 3359091) (lf 32437673631771)) (node (lf 2751782949) (lf 6913040483) (lf 116558702215196) (lf 2751782949)) (node (lf 3557105689) (lf 140203907735727) (lf 15301640246) (lf 3557105689))) (node (node (lf 647215) (lf 876623) (lf 3359031) (lf 131956831289446)) (node (lf 8117414157133615939724) (lf 119311441666201) (lf 11275395112) (lf 8117414157133615939724)) (node (lf 1053944579064430763) (lf 131407277777063) (lf 11274936360) (lf 1053944579064430763)) (node (lf 33538661785629) (lf 811091) (lf 13087801408) (lf 33538661785629))) (node (node (lf 10134659219) (lf 15906480325) (lf 3440973) (lf 10134659219)) (node (lf 123708011454621) (lf 139103322218715) (lf 15301927012) (lf 123708011454621)) (node (lf 1062952877763674276) (lf 16040960235) (lf 123156845821996) (lf 1062952877763674276)) (node (lf 106115691405471) (lf 16980353213) (lf 14362894422) (lf 106115691405471))))) (node (node (node (node (lf 1335429) (lf 140200551866527) (lf 17114710238) (lf 16107044931)) (node (lf 46731190509587) (lf 647239) (lf 3473749) (lf 46731190509587)) (node (lf 2886000675) (lf 123709890863261) (lf 16912539772) (lf 2886000675)) (node (lf 11745452199) (lf 68727060930661) (lf 139649520484396) (lf 11745452199))) (node (node (lf 319495) (lf 1614019) (lf 794689) (lf 15034081376)) (node (lf 118208171548823) (lf 123709085524113) (lf 3539301) (lf 118208171548823)) (node (lf 8412526040113556504708) (lf 123710025212113) (lf 126454038577176) (lf 8412526040113556504708)) (node (lf 3691307031) (lf 139104127393965) (lf 139650057355316) (lf 3691307031))) (node (node (lf 110512261243017) (lf 1646665) (lf 3326223) (lf 138552827412566)) (node (lf 1286173) (lf 1761367) (lf 3449251) (lf 1286173)) (node (lf 92919873962120) (lf 1603340847750594628) (lf 131951865233436) (lf 92919873962120)) (node (lf 335897) (lf 7584211025) (lf 105565599039546) (lf 335897))) (node (node (lf 1695903) (lf 1794255) (lf 3522875) (lf 139654889193596)) (node (lf 12819095703) (lf 1794139) (lf 12483354682) (lf 12819095703)) (node (lf 90671650296583557193433100) (lf 132506789404901) (lf 125355600674856) (lf 90671650296583557193433100)) (node (lf 103916399665309) (lf 2072757) (lf 117660629778496) (lf 103916399665309)))) (node (node (node (lf 873787397950718084) (lf 532541) (lf 1040509) (lf 17047249022)) (node (lf 86321931657363) (lf 1695943) (lf 3408215) (lf 86321931657363)) (node (lf 11476983971) (lf 123710025195735) (lf 94568200896536) (lf 11476983971)) (node (lf 16040583343) (lf 68726792429613) (lf 12080144436) (lf 16040583343))) (node (node (lf 1368199) (lf 55530505183301) (lf 3293443) (lf 16107823216)) (node (lf 119307817394313) (lf 5839167571) (lf 3457383) (lf 119307817394313)) (node (lf 56628540203047) (lf 123709890961617) (lf 92369446043676) (lf 56628540203047)) (node (lf 450613) (lf 1957999) (lf 1597494) (lf 450613))) (node (node (lf 24740957888517) (lf 8560262142083443769540) (lf 3211559) (lf 131956428636256)) (node (lf 85837127663780156267462668) (lf 122610110881991) (lf 3416479) (lf 85837127663780156267462668)) (node (lf 127554691563656) (lf 15906676901) (lf 98967321215016) (lf 127554691563656)) (node (lf 94905178115550791936065562) (lf 132507124990184) (lf 116560715481146) (lf 94905178115550791936065562))) (node (node (lf 3288473609) (lf 1925339) (lf 3375433) (lf 3288473609)) (node (lf 106113677910169) (lf 1810525) (lf 1695879) (lf 106113677910169)) (node (lf 90673421238059478307602444) (lf 132506789388457) (lf 98967589650476) (lf 90673421238059478307602444)) (node (lf 106115557073053) (lf 138553767657652) (lf 131954281152576) (lf 106115557073053)))) (node (node (node (lf 9463472261) (lf 12953567420) (lf 1040481) (lf 126457259802696)) (node (lf 99516339658901) (lf 53331750395977) (lf 3318163) (lf 99516339658901)) (node (lf 55528894341157) (lf 123710025162911) (lf 105563317338136) (lf 55528894341157)) (node (lf 3959840803) (lf 139104396091627) (lf 13893009460) (lf 3959840803))) (node (node (lf 40134925950981) (lf 117111478853765) (lf 3514795) (lf 117661971955796)) (node (lf 972861642219094152) (lf 5839151123) (lf 3244399) (lf 972861642219094152)) (node (lf 783718705347707014) (lf 1013431976714698912) (lf 102265050841116) (lf 783718705347707014)) (node (lf 450585) (lf 132507192090799) (lf 14227767350) (lf 450585))) (node (node (lf 918828892453707908) (lf 8560262142083443753096) (lf 3522861) (lf 131956697071716)) (node (lf 121508719730837) (lf 122060220711062) (lf 3383707) (lf 121508719730837)) (node (lf 102816082665643) (lf 1612349146651181094) (lf 11274838056) (lf 102816082665643)) (node (lf 68723570860077) (lf 1007715) (lf 131953878499386) (lf 68723570860077))) (node (node (lf 14026940553) (lf 100344827939109294114897932) (lf 3195211) (lf 14026940553)) (node (lf 123705863938201) (lf 51132995575837) (lf 15033171975) (lf 123705863938201)) (node (lf 130304812884133) (lf 7449976939) (lf 109962706092076) (lf 130304812884133)) (node (lf 1564735) (lf 2072701) (lf 1597519) (lf 1564735)))) (node (node (node (lf 11074117765) (lf 565315) (lf 1024065) (lf 14227767375)) (node (lf 1237015) (lf 132506252353741) (lf 3391845) (lf 1237015)) (node (lf 125905692598437) (lf 9371950412022486253726) (lf 13892780056) (lf 125905692598437)) (node (lf 103915996881045) (lf 132507057823917) (lf 125356405981236) (lf 103915996881045))) (node (node (lf 110511187370117) (lf 98530627489893313900199942) (lf 3326217) (lf 131955623329876)) (node (lf 32437539397651) (lf 1531274456545771540) (lf 3391859) (lf 32437539397651)) (node (lf 22542605918217) (lf 7181475939) (lf 117658213859356) (lf 22542605918217)) (node (lf 434217) (lf 140203773485287) (lf 15435874358) (lf 434217))) (node (node (lf 9961593105864873607174) (lf 12175328519692063703106) (lf 3408183) (lf 138553901154406)) (node (lf 6375596055) (lf 123709622493337) (lf 12080021511) (lf 6375596055)) (node (lf 1053944579064422562) (lf 130857454854342) (lf 13892911144) (lf 1053944579064422562)) (node (lf 68723570745373) (lf 679987) (lf 109964048269376) (lf 68723570745373))) (node (node (lf 10403094675) (lf 15906611405) (lf 3342673) (lf 10403094675)) (node (lf 106113677861009) (lf 123709890977949) (lf 15436144742) (lf 106113677861009)) (node (lf 1433647) (lf 130857723322538) (lf 125355869110316) (lf 1433647)) (node (lf 140200686117051) (lf 139104127525053) (lf 15033172035) (lf 140200686117051))))))
set_option maxRecDepth 524288 in
private def p2468274 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x38e1df835e8103038c04080a8898b0aac1ea44c180860aa403d403b807601ea138c00b0981055e0ab815904e201aa261c2010cd5005e16e8016801f140c00744bf89f212fa25dc507097512d626c84b4895f1394257449b89d2126a24bc4e1092d130627985fa892b13d424a447d89fa11f223ac50908e911ce26e847288d713ac235445789da115a114c031045111a60178680848b0a3c1224241851e0902121c28f048509c62778468847f0a1c110823e801b00341384009801209c2005c00b04e1003e304800e897f180400744bb8c1a003a25ac519001d12be2d7800e8937177400744978b22003a24ac5fd001d11f6302800e88eb183c00744738ab2003a235c5f5001d11a62fc800e88af17dc007426b84d6003a114c229001d093e234824e88ab11a422a443f88d210fa02fc49700bd000e24b8002887b125c21e4451898a1142214c4cb0851113626484b4821311ac084444b88d6115a217c4c7085d0ec626783b08687133c1a1401589360052222c49b0929110e24d8474886b12ec2574431897611ca1f0c4c307c110be26083e0876312fc1f0427788fa09da084c44d02110d0e225810880bf111402f431f8886017a00ac4350029000e2178002849f10c400140cd83aa0332010c6fb049d005e00b802085c308941a1429d82061b12059c2e1016504c6013813080730a2c1d84025804a00e211fc029047d08e6142829c844f089c11c404b8056012a024c02b00910ab614682ac815300b40544137805e04da09cc02f02710a46148831e848b08a41224241845209021e1c2930785090e114824280eb00ac03a44298852000a233c46b08cd118e26b84628d0b135c34246a180821bfc05d82810d17007402b46658836103c3324675877a0f42194c0470175086613c827f07a105d636e86a10dee0ae41fb819b0836103c34e82190e2a06bc27285c10b8a0ca43808713043a086c36182ab0dfe05d40bc867507dd086635581af0b5e13942e085c50d161c3410c82ab0d851c661dc83ce823f0e7c08f4717877e102238ac26104ce0c2a382c3a507a1093e12787048e2706bc0e085128e230da412a470f818e0c2a386c3b507320f42194c329020a19fc36183bd08191c2e05180b48e130f7415d834a8dfb029416a411f823e0d4236ec6fd0db91c1e0aa81ca8dbb103c36e470587a60f5413f837d04e11c0e0d785c08dfb1bf4380c1af037e1542127c2270452093a37ec6f703821c04358869d02c20fdc0cd832f06621bf402086bb043a02ec0ff80d703e91bf6198828d0df91c060e086b10dee058434e83f70336040c10d821d03fe07d406c86ff0d561bf237fc04100f51bf610d821d03fe080410181f500d6035c016802b01611bee149828d07a51be615782cc87170e3c1c586568def10740be43c1826a0f041b046f587da1a7a379c047029911ee0df858c815b0ee41af407580ea0064056804884bf11ec12f46f183d606921a2c2af04620b04351834686870d0c1a2866c8d2308c434846ef87f61b4c15f44d3847a0d62251c4d30945169e36e85a68ddb0cf41aa46e7814a020a2b6c6e70ad911e623c825e8a5b14b40db85c48dd717cc374c1b30b891b9e0da85c48d230cf41a344bd867a0abc16086910902135c25e46e584620d3236fc2f30dbd1b8e1a583dd05811b8611886968dbf08c416146dd835e1712246c4d709191aee07f821a84ab0ee41e9423781e6041435d40b3807e08dc12a4021803a008405982d104a11b6e154806a86f70cf41a4437786ee0dec1a346d9855e0b2a038c24b00e2092236bc3f3039503de07a80f70bd11b560c6814c8da71344242c4c709091b460c5814c83b719440ed857c840f06cc29a4205840a081c03546cf835e16e2366c31508151a960d7853483f707ec35246cb83761ada364c0f501ee1ace35985e88d8f1ac428846c5854a0b8c19d46c38402080c035410b829a042c0a746898d120672360c54f035e154235fc1b30aa11af60d985128d770ef403546b9836616f233bc67706b11ade0d985888d6b06cc2db46b3836616ea358c1af0a251a060c3868089a712ec26946af823a053a356c33d06951aae0d785b48d53003c113822904a919ce339834a8d4f06bc2d4417d835e16ea029c17b02fa0a0c02946a583fa01aa351c4a30976121a350c1af0ae11a7e2c6869d835e16aa34dc59f035e16f2224c599035e16da21cc4390891127e267849e8d33053c0a6810b024d1a5e15782c08d2b0bcc1614693823a051a2fdc5fb001d1a4615783e08943131c25045c98b92139c007468f8aaa040c2b2447787ce0fb4320444180be097c22084cb08ed126624d8498895b131c2564491898e1242346c0e505d91a2e18382ff04e11a2621b845a8d0f06ec2c94685897a0f82341c6830435111e077821a8867017c21984468d0703bc07f806a8d03043c09c467f81e60414035466b840601ac020866a891308ac1604437886e122233ec1230ce919ee15583368cf306bc2c94677893a12a626b84a888bb135c22e467586de053c03b83d4819b0344066804f017e02f4216c00300be10a426584408857000c216842a8ce71164338c4bb094519be2c981af0b61120e26784828cdb000c12f842b098a11e2335c14d029e042c09c421983de03f410c46698b96174c2e7826d84620af20d8c26d001d06ae0d581b10a21) (ReplayFast.packedGroup 6 0x1aa0fdc0090016003423e417b808601aa0b9c0090016003424a4171801a11aa076c5ef072e13ca029c05301d9057e02982468013014c004400b80a6002a006c05300190576029820482b7014c361415780a607ea0a1c053098501ae029806a821f19c41a3410d80ee0532029c5b500a618cc0d7810c80a7106c02940d3847a0b22034c0970de1014e029862f051a0a4c1e84067823a0692029c71d00a5019619e823d0cee1a42029c62f021e157c02985b500ca1c4c0f4815680cb06bc0d985970bc6047438d40538c5e043c133839b074a157c033851505260a341e9814306d601a40328139000e107c2f181e9034a17240bd80d300a5043e2af862f04d209840878715075505661b781230291055e0d985e280cf1c54033410d87ce165a033c62f04d2098403383ab021e04342af410f86de1bea086c1bf07d6165a033c62f00ce0d4c38f817302e216d423481b3035e178c38d859680cf18bc086826904c218ac08783ab02e205cc390815900d20a3c09b84ef00ce01940a785b5035e06dc2cb851f034a00f40488156821f09a41cf836702b60a3a086c63300d209a40af815d000e04340878173083e189c2f1472186d61c7a313c6270b2e1c6c38fc55f0e3b06d42da471b82920694349837300ea1722313c627037e157a313c63300ca051c0a4837300920874081841d0c4d1c561f385148e2706bc2cb470d836a16aa0bac1750bc91c162b081750a9d1bde2d281af0b851b0636086ef836a06fc2c446bf8d7e155223dc1c308f51b962d081af0b7d1b760ff821684f70f4c13d83ce8db70e541da83d089cf08c427345cd872e1002209c41301fa0872209c4e50b6a104c07685c4882716ec20985cc8bf30e3c11885dc8b9b170c1f38589065a1c4a2d7c3e70b110eb61cb84ae874b0e941cc84f48753010405841878446061a147c28f05260d8a117c3a904ca0eb20c3c3dd030d087e10f822e898f088c2fc43a78a3216ba1cdc39b074d09162e684c6806300c412242438062090a2e9c2f90ba51b361c180388947128c1fd406180c2010405480b88c0b1234254860505990b0611882c08d8b07042a74241806209022e3c1f1042d06f60e081b70b1106b62e381ad037a15421b0c13306c11aae19e84d285370a6c1264683834e0d62117c22f046619b2340c3cf07a609ec03c82ac8687065419e812d02a6044c1ac834309551116166844507c103b610e8217040203b233fc445094917761fd84d1090a12842ee42cf815a0ee412082cf080d0f1e118833d0d22127426784a9078e0d5200dc149003605322e9c3f10ddd0496092814e84fb09f41ea44758236048423a41b98402174a0d5c1ab0cfe16aa0d5c1b9035519fe2c681ad0a2d06ae0d585888cf7011c0a74669809602e200cc0b5003202e22e5c1d50399171e0e3854e8a2b1aac2cb44e785820f741a344c58252051a23cc33f08f103b607c80ed00d5091e38882470db50cb607a821c84ab0d9c05642478772101c0748408846f1734273841d0836107c20785d10bae171c2ed82470702095410d82370cfe0cb433a42558702171c2e684e704021b0c2d4867f055613141e883b5080a19ec12a85cf02ea162c0da85c90aa615cc1b7868084ab173418082fb098d091e12385cf081e176c20f85c7083a174412a821b0206172a12ac5cd09ce080436185a90cfe06d40db81af0aa614542c582df0082026c05d4247848e103c2ed841f0b8e106c2eb841d0ba2095418c85cd09ce1a0c1e983bd080a19a2341c5cd09ce0aac361806b0ba70ef42044255848e103c2ed841f0b8e106c2eb841d0ba2173427386c504aa0aac361823684ab0ae420785db083e171c20d85d7083a17442e684e704aa0f4c1de867f06721a0c2d486cd0986174a366c1b70a291a0e34186cd05c91b16123840f0bb6107c2e3841b0bae10742e885cd09ce0a941e983bd0cfe0ce417185cb8d8a1452123c41b0bae091c2e583730aa606d42d446698cfe086a123c41d0ba2106c2eb841f0b8e1b1428a8103043a16a4353858b03d614dc17c82470ba706d42a94247848e0ae41b7836b0ba6175434884a5094210dc268866907b20fea11bc21b046e1032362c1b70b511a061c785d2899f0d1c26782488cd712ac310c483057917d618685f48c1f02ec03e80a88c1b0abc164460984920d54254846e8c0b0f741aa413f867a123c249849f086210d41a5824b027e0d62301c0f904391806241848e8bfb0d1c2fdc6a3057917d62fa840688db16a41f885c2847f10bc2684187855e0acc1ac842908da08fa0adc187021e056a2fcc2b5056e19b22fbc2a30e0917d61d7835486930e3c1a445dd868e0f7415e45c983d208722d7c53303de15ba2c8c33f068d15661da840688f311e41a0842a8a3307ac0f485308a13088c10f82bc8913021424444fb8c52180c27d844089db13b42868503836e154227ec3eb0cb113d6319800d0012002c25d42718c4209c2279c49b074217ba1d3c3a3074e18bc00680090016003a276c1c7036a144a239c55f00120034005847284e3002413844eb817e073a24dc5e30935135e125834b099f127c23844978b2e125a1a4c115069112be2da800d0012002c25744c78012131a265c1f10746100224bc00d0016002424b449b801a002c004849a89930e2437244c7801a002c2e44271801a09c2216c1510859)) (q (ReplayFast.packedGroup 6 0xc4c0154309862200aa183c31500550a7e14f802a86030c040154305860e00aa181c30500550b7e181802a81f703ec01542bb861200aa145c3250055099e16f802a81fb03f40154215801a002c004845682ff0a2c1438285067a08c4304417d835e16ca08dc40f0c6103de143828b06a900ae274802b0b7606bc359859d03d2139420785bf0ca503360f482168137046c0998369029100ae274817d0b3a00ac1f5864a80571394015841b0c9d00ae04d817d0b3a00ac04c8091097e16ec29180470971026e272857d071e05f42ce802b013618e404b854105f2021407b861504620b0c36985b4805715f427280cd0c960e3c01540cd82fa0fac2ce402b82fa167407b802b0b6a160435984e50b7e07ac10a8540805705f42ce85810a0e1acc07b85bb09ca15f431285ff09ee13542688439094200ac0ed85d502b60cf41bd84c7088e159410d834702261744035854101d606541f8817f07da10bc31c82bb05f203320edc0ff0a3d00ae26884a10d6605f42ce85070b02139420d864f04ce0dec088802b06e6185434881da805719ec015426789ca106c32783690a8a056c13382ce8bab139420d864f0b7e0da4121854507a6056c1098077017516fe10e821701fe056a263c1e1098d16d627283fb0b6a0fc420f85d1098e17a22dac4e507f60fc420f85d103c217a210ac2f903b70fb431c40f78b0215f427283f703a2075c0ef81db0ba215042f481ff01ee08522c0c4e5081e194a2b2c0f5043506e60dc806a8a8b090c204452785f217e2291c1b50ac9141e2b281b50b7513fe121840689f30da41af44e98b7606dc29144e582fa16741f38650863b056c18e806a85a30b4405c436b86d20e5c1b583ce84c3090c13044e183ca131a1adc1a706b5137611e86f90cfe1a421c5c38b045f0f9c33140af82c208ba015c02b015d131e01584c681df00ac07740a78056029a029c02b00a50b3e01582ce82bf00ac0af426b805609aa26cc02b0d5106c601581b082bb00ac0ae415b8056056a0abc02b02ad050e015814280d700ac03544c9836e14a2216c1af0b450d4e38185a285530754216404586e60aa4022429d877a0804206425386a60a72057c353015d02b605682528297052c129436186c2094a133c26704a50986130825287871c5c12942cf859e094a0afc15f04a5095612a825287831c6412940e381c6094a1dfc3c104a50eee3888252826b04d412941338266094a1dcc3bb04a50d761ae825287670efc129436b8766094a0a1c35302850da61b5825286cb0da4129413986a604e21b1c36504a50d7e1b1825286930d7c12942438772094a018c3530061043e1a983c2805f0d4c121402d821e0af2015c4e5035e13841a48507083a13e420f84e909ca00ac01681b7036a136426e8103005e02c40cf821c869313941f38348805f00bc015814686db0dbc1ea4349835e138214ec18f0785094e12986e4824b00f4092426d855e09b2129c2530b6a17b2129c36d03da197c129841b0cb9094e2df864d0692149c1b681e10baa07b432f83f103d216040f5854503a2066c27f83ed04a618f420782f90cc20a742fc8616853b040c171829d09920c6410d820102b610140bd84c104321a2c05d45bf86da07b420e865e89930ce4155815b043511e631784c886db16fc0db819b0a4e11e41b6841d0c990db6081821c869306dc2df424d85f21112019c033049902be0a184470d76086c0358103015e1b54340414b808e0db40a542b5856a0d22263c21d042e03fc0ab442d87e6073436b80bd017e10b2251c0190cd10e3607f821c856b0e3c251421f856e0ad4263821f07191b0e0de86c689fb13f435fc6830a2d1af629481b70b811abe20486ad83120dfa351c3f10bf119ce339819c847f08fc1fd4683836e16aa33bc2a907a5195623d85548c67103c2f8462f8d461b822d0c005003a02a41d444fd838a1af2056c36b01590886110822305990e761ce83d488f3197c1f385a084a719541f585a0832711e427e85a4832306440c985a8841303841044045808a094a18ec31d081518ae144862a8c031b8430085148c570a1c3068622832f065c0a986d687270dcc1c9462786e60f4a1c9c0470d5d0e161c9838504bd12e61b9810a875b0e841d640298052009c1ac445588aa12e21c6c38d068d11e61f183e70b3d08961128478882707ac20943a981fe0ea2033c1e900cd17ee04c80910975178e04f86f882e3002c00481708b6b06cc2df4597836617022afc3730cf5147e02080ba846b0bdc11a82bc8a2b0abc069447f83761622222c2af057d04860e2851281a3048408d800e819b033402680d0830306041ab443f887e11fa1d8c23d067a0ec422284ab0d0513ce0d7858c8987130c2db44ef87d617aa23ec1b30b8511a6234847c898706cc2f2449588d2092c23ec3e70b19092e0d9824a87c310dc1f04469835e092e12585ae889f120415e4429872e09c21ebc1b3038615421cfc39f0aa90e9635f839f83861c32087c48707ae043a1cdc57f046215da1b3c2310d590d2619e8348859310a42278130852706ec2cd428f867a08c42fd834a827f08c409f417b805605ea146c3a1092d09a60dd81c30a9d092e0dd85aa804b092c0388024840b0024006820484cf0aa438840ef81fe03bc035426186d60f3a123c31b080d081600584b4814f02d405d80a70082) (q (ReplayFast.packedGroup 6 0x17408181b70a1d017621983c30af60abc02e8571035e086c10e81ff03a20e9c2e985728867104c2b843c38ae20f0c209c1b30ae90f0e18383c30ae20a7425c81b70436143c0ad82db055603521e1c571070f06d42a6405d80ba0e1c2bf8571035e0fac2b7405d881e107402e85868783040c0f0821c80bb160c02e850f070215c40d781b5036615bc2a685750352040c19c821b0ae6056c0ca83f1055619f41ea80d50afe0e6c1b482db097a15ea02ec1b70ae1010e15782e300c6010c02e8489017504c614e84b90665013e1aa8359030604c2026c04f009a0aa60ca82a8877f12e410d43938436085c07e81f482f70c2417e833280bb01ac0bd810100ba02e411d85e281ab0404020807b01760e4c06a832a8077030405e8286803f007c01d43938d420caa154c19705510e1602382e301710826046847881e30404078806a82bb101c205815d031e0822153c101054e00aa1a1c1b30a710d06207854886530b8c19440a1856e0284165433786d204d40a4431f87da14f216ec3ed00b1036e0db8510803b036c00e80dc85a31444270858c859f0fb42b042c782aa0544143425f8b12104c29a4227853e089a034c52d058e187403484870ce20b7412f82cf0726161c02383eb0cb6095c11582d1069a04442af4069858e1874023806904560c7c167825704bf199412f425786e60a9412b432d85660a2218fc2c70c3a0b7617182cf87ce1074333406980d2152c37580b783d60cb2034c2c70c3a0fb43218069010a0b3c161406987da190c0348649055e0b3c15e4069808e0b7405b80a50b8a06cc03485f285a30e3c12f421387220e0c10942cf85f2097e1f38666849f08c41a384e7069a16441ee83410026021c15e824f05e20bdc12f42c787da190c1f5865b0dd217cc1f38667083a040c263821d0b92176c0e881eb0b0e0fc4293854a844b120c24f82bd05860ac4159808b0e12084e089828882bf0d1c0458087044901a61f5865b00d20fb4321406988ea0c7c33380670b0e06940f085db07e20744034854b0a4e187402382dd0176107408140e3861213fa02cc3eb0986111c1c284e900b211dc25f852107ee0da42078643048616fc1e0827b0756156407183c3077e056c109815f00820b3c168824081e703cc18a802a80b3139402c847707ee10ca0a6c10b0272053202cc4c308ee18ec27480590c260b8c1528103065600ac17480210ac20bbc1c28579098e087419b85ce80430dcc010405989d2016431b86b50bca139423b850705b6040c10d834300560aac0ad82c686870c1c163c40f0c8509e619882790055016602c8643081e11da02cc5b7036a158411e82c700b108ce08c823306950b1e09485b7058e18ec27483850af206cc0db81a70bca148423b85bf071e07ac20e81030436056c10182ab00820c840a385a10222015c1bd8283093a13dc1e840598c7608f419e83850af213c426981b3036e12cc25585e50a42119c24f84770b7e131c1c7841d03a2173c1bd810307e206541a1811904360ec40fb870700b106a60f086dc833f07dc10980b90176027c0cf84c5035113a628f84c30c7e07b4274451f8a0e147c261454182b6148e082821c8a3f12fc290851d8206087205fc0bf01820a22283c41d08ed13ee0aa828689ef0ebc30244e9883619021c2c4770b6e103c1c2864289cb148425fc1b70b6d12e6079810500d5111e2b081b50b6d10a61d08428888302c405d82db015110ce20e864087770aac0154385836606dc0d785e50a4216640f485be86730dcc19c41e383c60cee10e8217020a055a19bc1d1056b0fc415a431f83da069210fc30105f612ba02cc059043d0aa602c82a885c301641c2428980b219b2112c05904490a1e02c844084bf016412f425d80b210ca02fc05900bd096e02c831e84b301641704251837e125a10ac29f065505fe0da85c082fb06bc257411b8a6a02342db40f7837a144202ec2a704a1016e0db852a80b3139410a817d0b2a097402c805d04b2096c02d82870512111c30f811b0c46183407b849282370cec0bf8307023505fe10a817d0b2a097402c805d04b2096c02d84470c3e0cdc308817f09710cde2d983370366178219bc2d90676091c19b815b023503de21a80f709710cde2d98285036e1472142c1030435091e15381050055085619d8631042a106c31642158676085408dc11b0c69085614284bf0c520eec30884470c3e08c4143824908de1234123833709ca0a7c1218214848f111c315861e842b0c1c123855904290cde2748369066d13a61e9833b0c62090c20786348777139415283ba89cb0cec20e863087770cec08d83bb0c6912fe0be83eb0b2912e61f584fa81ef0cf407b44578556056a223c17d07da1652197c33100f20cba200c30308010cee0be83e70b290ce615283d4866f15740da85b285930b8c081832a804f009c164433586e61bca190c0ff0dfd047e1b7811e855b0c84156402b867200aa199c33700550cc619a802a865f0ccc015432b867600aa080c10100550416082802a81e303c401540f381e600aa187c30f00550bfe17f802a85fb0bf401542fb85f600aa081c10300550b6e16d802a85b30b6401542e385c600aa193c32b00550c96198802a86330cbc01542a1854200aa155c2ab00550a9e153802a854b0a940154317864e00aa18ac31700550c4e18c802a8623) (ReplayFast.packedGroup 6 0x864199404f87e2119426881cb039a0fec0a880c1017a013a115c491095a0d6c37c41db8556076a013c30705b600ac198829d05560a7c01342258ad6106c0e4419d844a093a071c0e300d101760ee811704ba067422c867108b610dc38086e3008e08ac20b805c84bb077408b81af0b6209741ed81910a4e13842e1425d84620674339845b07ba10dc160422380d2106434e42218d920092030c04100fa0182108c037043903de07b802480d301a42d3420785fa08820a1c2df004903f607e802480d301a42b640258d4a14cc012831e804f0c741854025804e081c0a18547042214bc1b480250a92088c2a5824307a615140ad841d0555026604c803d0175088e0128340840f081c29c41438a6a0d0c0128549081e00942a4854b083a1a940a183a70b7e088a0a1c223004a152420d85470d4a14cc1e0853707e214d40ca81b50a5e0fac2a1828502b6050c1558373019a14ec16d853f047f0abc1d842238a1606dc29a4211836a14d20b0c18f01e101c614f839c809f0974170404b800a012c03e402984620cf411e8161009e084413a846f00e200a412441c9801e15a2044c00d0445000e04680890116021c0e4800308c108be1598087057d048609085aa8447002c00481c509690586157833d0462013c22740d582c20e4a066c16101a9014e0668052823f047c029406780ce014a0fac5c700a507be265805283d31a4c02941d982c21a6202bc16100ad05e60bc805283a705841d5405582c20152093c161024d05fe0b081f482ef0e64029414b8746014a099c17700a5047608e805281ef07bc02940d183d2014a05cc00f02fe15a2007c6bd001e1c0c2d183e70cc6107c26385ee801f17040d785a307da1704007842c816f0b6c198400f8b8213240ec81d3056e03dc31f85d707ce198c1f8822f01220264068800f02660fac0a580b700a607a411180b8845f0f9c33181030c7e019c194805307d602de30c80b70a8e149c32b41d383a6175a07bc0f70e06168c1f380b881ef0b0c07b41d987ce107433140f78b8203dc264418783da088a07bc0f7056e17042df81ed085903de2e0842d016e151c33185d707e2076415b85c1032a061c07b81b7050a14a207bc22303d2014c31f80b70a8e056c11f864501ee1864293822e847f02dc2a382f9055e0b2432b838b067a08fa164c123028e01042644187856e088c0f480530c7e02dc2a385d707e207642e081950c0e14040948187045f0fac32b418785f20cf41c783fb099a13442548685090a1284127837b022604640c341d3816e151c0e981d9045d02de35e85c1085a165c05b85ee858717040d7841d045f08bc2d142b78b2e17ba11bc2370bb102e6332866280fb02e403e80ba855b040c146c5c900a5091e02c859884730bec24d42238a82085a110c30f0661084619e8691009e12720f8c5130366145a0f1c3e70d8d04be2fb805281f31b3c2cd40f785b20c1c123401f81ee13fc00f840b080e1adc2c6815b01fe16240da854f02860dbc1e583ef030a099c015401f83c603e427f83f703260cf41f28599081607dc20383af0b1e137c0ad81ff0b1616241088593046206f40da85110a9e050c07f85bf00820f2c0e883fd03e204c402982f3003e120424e81650d2a1a441b38233010e084a00fc05300f6065403680c7067a118c2548357025204bc0a38111003e0a3c02b83d9056209cc2e581cb017a13ea108c40b09fe16240de81b50a22153c1b9814281f3102c29981e302b603e4107c1f3043904ae152812a83c7059c2c44185883a16920c1c2a5059104360068009001608a2031c3d304f60ab4086806300ee042c09c416783661632095c0f10055041e0ca81f90dad017e0f18052809f08f424684a90bea145201cc397051900de0f88052804f009420d8548804b14d40d783e70a6500462d282d10b15000611e833d004a000408c82330422135c24e84a7006e00440d984a90896013c3558355084a11440c18419041e12dc0b3816f06f200e2012c23d067a009c108834b093a129c25281b303860714254844b08860b0c01286ab06aa1094083843b025610641078169089a1b32013c23d067a0454089805f004e124c21881b3038a0b0a02fc23d084e0cf425584b1093e110c1a3824900e210941c881c5005308e421f8024804f044c08a823d067a1aac1aa8183004e01c4238849f06ee109420c81b30072115402740278d560cf40898115036608f41aa81830052013c0138453044608840c2805e804f08f41aa81830052013c0138453056e017c166818581be034a0c0c18503010b0e0278025087a114a112c3910706120c11885090449065e0ea83f30b96065c05f416585620bc415e40cf84620b0c2458487087219c41b386910232044c1c88165017e033a113c2a5044d095e1f38448835306bc2cc4053835215e412b80530b09095e2b881af07ce15ba0edc15b043506a62b881af07da15ba029c571078615c41c3857100a6104a02ec2e304ad014e1f5819b00ba15c420e840f0836161c2c18433035215cc0ca83f100a602240ed850e80a714c428c805283b7161c2bf805d010a15c408185bf050a0ca41d3815b0aee0e6c17c82ab03b6177416d83810af60f5415783b106d1017620e805d0836160a219c1d10352085c2b9815b03b2180c29843c3835e15ba02ec05d081e161a02ec5710866)))) (q (q (ReplayFast.packedGroup 6 0xaac1e840c7818e05fa04ec0c70139015e0638056818b031c06240c3818e030a012c0fb0049069e1828024833b0bfc01240d981b2009204ac0950049035e06b802481eb03d4012419983e600920cbc1eb0049023e0478024812f025c01241938806082a087c403021d0646201829080d3101c0344187881601a20bec40900d105ee206806882eb0c4c0344173876601a20b8c20300d105be100806882d30c6c034416383fe01a20aec3bd00d1056e1da806882ab090c0344153880a01a2067c1d5019d01560ea805482a3077c293412b85c604aa0a5c1e1042d04c617182a68237046c2f841218be2179c2f585df055e08c411e81cd049211c41fc86208237000405c4115861201a2083c29f04f901be037829a81e7079c01240ed860e01a206ec19b0325032e0db85bc8183096c143842b02aa066427540b7846212f202ec3b903160d7a02ac16f02d20144163401d836a170a00ac1b70b61004e18780b68007167c27385928003005424a8103041e00941f2801305fa12540f783e3000201a402e8003035e06442de80550b6d000e001801305fa000424a805d050a019400e83d1031e082a00ec495050a0004034801305fa0f9c02e858b07e6007416d859b07ca091c15781830b260f8c2cf8241055601ac2c4818f031606541d883628007004c17e849503de0f9c02e858b03aa0f8c2cf81830b26007416d859b07ca091c26f858f041a0b9c0008381014e044408a81130a9e000c19b828504160196188868c80bb12540f2833a80ab023402e401d892a040c10e849503ca004c17e83e3092a07bc1f383e50206060c10383310622098c19582ab05d600740358241000201a4142818f031601542cf82470b16166c2c9858907e60abc0ca81b5076213e42a74055804a06bc2db85bd0236097200ec1f301ba007402a4003867a13740328345034e000a053c2af04620d3425384a5089610dc34b8235057a022c04380cb02da01ce0a98155051101360e2868280770da41cf40378906127c0ce40298232084a009c013000201a420c8028806b03c416d80a6805300041f382230b19004e009801583c60f9c0de40138026005400fc36b002f0f9c36040158206004c00f8029006e07940e8839707ca0994000806901820b6c00a82a501e600ac1e883b700d6130400b8056802b00941f38257002a162408d80ec802b02ac1f3820d0cf206bc26f858f06ea0fdc00883e3032a07e42cf82310242127425384a50942118c2258107009a04c400a81190552065c14c8034802b06540fc8107009a04c411883f302de0054154819700e600d617b8276802b08c40458015019e00d417b803a826308c41f981630722065c01d808b006a0052090c231067a06541f9836704661a4408981630722041c2328485085e059419640c1802602ac014803703ca007c01283e507ce000403480c10b1216dc04680ed83220f8c02e85bc81830004034839707ce1bbc10683f7018206bc2a780110b360ce41f98195055e0f8c2c983b10b3d03061f383e5035100a61f3851d005100e61db86ac803f0aec0f985cc8027007c0098039080207b4377403b8396172c0a8803a80730f9c128801f87ce004c00080ad053e007c2a783d507a20da41298285005306f40f1401f815a004c14f870100020f541e8836904a6070414281e28027004c0f181b70759004e08183a1003e125c0f6821c8003004c1f38001061200e400fc1af0759000600f80010262115c205401f80260e8400080c1003e078c17e81c1030e125a00fc01307fe14740004013803e00040098103018205ec014830307ce02b60be84968053000433a801302620c4c03583d1080a1aea009c00107ce0f940f18029003e19d425c80ad00260ce436240ad83c6007c0008675097205ec1f380c10606070424b401f80020aac0ad801e8053078c1f3813b0359007e20583130371004e098832b060e0b92000c0010026007c181829f042a19d41f380f10051007e060801f0113086424d401f8002007a009c00101820e84044817509360c2400940898742000406081b3095e007e18482fd00270cc4197815c800303041e2801f060e0c241f180130742052c076800d0012002c0b9808904520b8c13381710852000405681c308e5004e1f38013005306ac0f1401387ce004c130865507ce004c13082688027007c1f3830700260a4c2f3401387c60fdc00985eb0376064a009c3e50986007c17180ab07ce0c341e280130d0e177a009c601047a1454247813f093e00a40098366803f0304090829f05560c642058407077a01ac1f380e5003e0bb40dd849a839b0cf411884ce800300040fd4121818207340ed81750666040409041db839a03040e281e302020ccc0bd8224839b03040ed81cd05fa08961818219836612ba0edc0c102ea07360ae833282eb0bf4181849a81830ed40608406800308c4000412183c606dc09040c1876a0e5c1e88313072e0aac357806a809f16340ba85f08087010c23f85aa808706cc2794027859e0f5c281855503da15ac20e850d0aaa07b42b5868f004e103c034402783da15ac0f0855303d6009406882b9044a1544013821b03b6158c157819507e20be40e884db0aae07dc101815b00da013c2428491085e093411782bd0086022c2ad8241046208b42b382550db6096411e851505ce08ac1868473075e) (q (ReplayFast.packedGroup 6 0xbe0aa817c8033040c00d80010a3a086c00c836d06de0aac18c83cf024a02940ab818f0326039c05a80d707d2089c1a8811f0246031a00cc02f0096000432c84ab00ca11c422f801b0672186c2e181030436147437b82ad098e0fb400c85d90c82017c0ca8231052a00ce019819e8097000432c84ab00ca006c19c804a80cb000400d83390c360c6416d83d100ca191c1d7823d0dd900be000865900360ce430d82ef090600bc13382db0c8209b4323402f8002196400d8339005e012e0258019055a1bda017c103043600bc07480e705a900be081821b00360ce402f8317055601ac0c783cf06d200bc169405f850a040c00d802b07a203b40c7806b0326017c066806c8097040c10d8001009e012c2e1404f803600ac1e882e90322054a025c1030556013c251804b0151013e00d810304360aac035818f079e029400081570bb20fcc0ca818b0c8e09041b784f90cb2186c0d785a507da08fc3204019820601b410d80010b86147400d83390c3603a40b881fd01ce00ac2ec80b500320a7c0ca83f3010a035c063804f07da0244135864105aa026c05b864680db0004024405581da01a2024c01d0ad5006e00d83c900aa000413f837d00da01240a4818d07d6074c044808f8146107c018408989720a32036c01b06fa0f2402a827f00021b0c06f8285008603c40aa4043831e043c0a680410149006e00d86c300aa000413f804301be0a1437b80ad033a103c022c51d0002058c05280c7055605e4190401b800209fc021801b008a0ab41f581d28093048c0e9811c808b010c13f800100da022417480688037010c00d805504fe000427e804909720c941e9836f008a074c0c5805280930134000821b051a074c1b7812302b201240c58007027101d617d821f036e0812021c27f000209bc02186c309fa034c033c0fd00cd010e13f817704de000403a83cd0086023c0698220811f09fc02a826f02ee01d41e68043009e000406c808f07da1c3c04b80bb028a069206cc27f00aa09bc1ca804d02ee01d41e68043009e00041f681d104fe0bbc261870f01e6028c20f82370bd61a8c2ef40a388fa17c2027c001009e1472021c05504fe0004021851d050a040c05182670e1e036437f80f1014b05c40b7806a8147040c01580cd01d2028a03ac17704de09fc00080750a3a0a1408183d305560c640ab804f018e035c05a80e7014701ac078816e80eb00041e9831700e9024e365869c811f0a2c03ac06d00d101361b982a507a500fe2958023836e170a002c005007a051c0118440803700fc0bb826f00ea01541b4827f0002038c19282ab06320a941b0804d043a086c0ab801b0362013c3618127018e0cdc047870b00d5006e00d813500d6039c00c86c3009f034c0cb404d86c201340f8804f036200f405d8023029d013e02780b5014602940358241026a0d7a027c0910126013a071c36907a500fe02a836904fe00fc02a8075000209fc0e9836901c6052409a806d09720a34078c40f0ded000e25084850006091a071c05504fe0004099811d0d86147406fc04f0d9608e203ac34f04fe01541ca8369029204d41e98075062e0c941558319054a086c03580e706920b54120403f81c600fa03ac08900020bec1f5804e80930f4c0a782ab0091013e365804e80db1064319405589da0e9402a80278d82040c013821c80ab0e9427681b5037e097c00086c1050a01d4081827f00aa01b401582e901a70fb4387406d8002170c155806b081e05ba02ac2ef09da0e940da81bf04be00042e186c1055a077c14280750702131c23683fb09a2121426a844b099a12a424685a90b5a138c13f826705c60b6c2db870f0b6216e4222822f05ce0abc045840f057a038c0b7822d0a2a08f4035825906b20b34036813d0282037c02a40758002170c207817080cf065c10e404586e605640e9806700ea07a201fc10d0691007e1f3804502aa05f40b8816f00d600fc034801f02d209040788348803f01140aa817d02e205bc03580d3003e0434006834906c60da409b40f186d21b02069c3a105460f4204ac1ed0379023608b808d0dbe0774344407181ea0872032c36907a9011620b8000807f0d9433b403b807e025405d403187ee106c207841d0bde1bd4261803100d2061c0ae815b02aa00ec0178045052a0a7c155849b00d6039c03282d7009e0fac09040458dea130c01d85df081e106c2f7803100d205540ae83af083a0fdc026851701e200ac19982db05de013c2f383eb055e08f42f586ed046219aa012c025033a0cca01dc40f083a00c420d85ef00d2057409586be8063106c2f7841d081e045407d849b053e00ec018836502aa0f4a018c03b083a106c2f7840f022a03ec018849b053e0622018c41d081e03b4018803b022a03ec24d8175083617bc0ae806b073e0dcc08380448077107420d85ef081e045407d849b053e1bd426180ed0bce0abc18685df0076034c11e848f092604fc24f84350aaa06a41d786ed0bd60dbc03841a984f60f441b78381035500ee20e840f01da090420d85ef02aa00ea07dc6f50986107420780ed083617bc0ad81a90bbe090407d803b80760d2207dc0ed0bce0abc0ba830d01a6123c24f80fb07020e540d5c6910bd504fe11e847b027e13ba0d4c40f083617bc0ad841d054a0626313839e82ff05dc1e840fb82b60dfc0be818900d6) (ReplayFast.packedGroup 6 0x14a005c6f70d86001c002821103ea03fc05240078006108c001841d0172001c002801f003a000c005800d0069002e001802500160014003815506d20f4c017807900ee08740d0814e801b0f9c005c003001606140058007000a000c00f84230b45002e00580110005002e0038005003e06fc00a40078006001c005800c802b0094001400d883a170c0db841d0a55002e1f386c3000f00140568015001a001c00180af098e005c20e85050c16170c2ec800b08ed005e20e861a802b0f9c006c003001a00460c281af083a170a006c00507ee02b400380ab041a000c00b866f004e137c2c780110b120054005c19503aa0cf41798231006e0034255847100160e441c180cf010e022c014828900e60d9c0968109094d009e0568003000a001c00b866f004e06bc1f285b6804f045c179808d07be0a3a003c027000a000c056802b000e0f9c26381b50b8600b42d44007800e000c0188035883a15aa018c3e7004d00b60ea82f5056900ae0578004804f1b04003c0030276001c012401587ca1662003c0ad000600140138047067a0dcc19a80150abe001c0a6812901d6044410b815d0c4e0f3c0bd829507020c341bd849d094a12a424c83590476068402381d901660c8c1798448804f011c09d80f5002a009621181c8802f0664038401586e6001c10d400d856205941fa83e0801708c4179833d0d2217f424e84a7094a12841ec82b10566118c22584370dbe022c0068073039e072c00580c9017a0604089816b00de0302006c051052e09da005c16d0192073a004c0e701c202c2003c6d102990016003808f0009001e2348005800e11f40024007800a10840014005800610742f840038062002400180950019000e00483e5006200240f181030436002405680310016078c081800d033207b40b8816f002a000c05b80ed05b61bf401a805504f2027424b8007000a04e40b94003806202b4004800b00020054123800d03da02940b881f703c613840cc804d001e040c108838901ae03e42c980cd002e000c0128069054205cc24b82ed0186020403f83a8800702b4123838909be164c06c848f020601842c481950b1e0104186832701421b6403d809f0b420ea402b808504e6000c23c834508ca044c08c833f00bd005e081806106320a2c012401582e2078c00681ed0332040c1088001001e005416d83fd017d005608180d701f206bc2db80cb0b61003629180a5042d002e00b8009806200242e1800b050a016a005c0ad0062009c00485c302c602942ec8523032a002c006801501da016c06881050b86182c28280ad00820b6c098819f06620fb430d845f05de00dc3204015814a148c068800b03a205c42e181630bb204140db80bb0082035c03080dd0c36190400a8025054200ac155800e8057191c305850507120334034817309ea0b9c0538111028e0d740a74025820a0c8419985a10502015a00ac6470c820abc0688171014a0414282830d02a60c9c07183d1001e0e2406c848f0596027c0d183a8801b002437b400b80ce1bda004c009004e00c4056841b001e002c1df82850436034c07e800d01aa00940db80150b610096056851b002b00b416e400d80a61b0a005c14b0436040c3614009815a009c0188163014a0414022800900160e3c0ef841b001e025c15580a3067a0ccc1d7815b05de012c19c823707e20fec26684d1095212841ab837b025204440a385230082031c0068059005a005428d400d860201d2005c04500620294082802702e20034155802b0666006c19c828d058a002c012404d8d4e162a012c0df01ba0fba006c0db004d002e16d86c28013011401880a5020a009c0b180ad009a106c00782ab01460ccc012815b05de069c0258143001209c4122800d00160ce41f881d70bf211aa026c031014a03dc291404580620294082802702e2058c07681530a46022402280c70836003c155804d07a2013c07183ed05c9038e37f85a10506015a06ec10501b901160448031014a009c2918153022a03440de804481bf041406d82e50556013a022c031014a148c068804501b503761338060808b029415583d1025e05fc022820481b7106c00740898062019c0de8031014a009c0b8806702a603b4082841b001e0aac1e8804f00360fbc13386b10111034e0ae804c804f009c28181c7004f009c2e180270a2600c414280ad01b6009c01886c10336019c06e80d30836170206ec26705c6091c01685b081b7009c2898031055a1b02013c031036a009c28640d3820605c405282ab01a603b4027408f8376023a06cc231055e120c24f86e102ca08d40af408f836616ba018c0310496023a06bc04705c6183c1c240d382020eea066c23d078d032e08b8208805b0be40ef815107b200b2018c03108d217c2016c38f046200b42fc40bf81da01541988161030d02ee0f1852a812f0da404b40b785fa040c00940ad815a1a6a05ac38d014902b606e80ad0836195a027c04f065502b620780cb0a4a107405640af832e01c2056c6b90bd602bc0568066815f1ae414285ea815b1ae42f58103055a02940b885bd055606d42b386ff019a0b6c2d0805705060a041e880a982a60cca051c33300360f4204bc15507a60aac0174089814a0aac2c4832b04ce036a036c40f0b4901960818041014a086a017c0a5005d017e14480bf07ea172a025c01b015d))) (q (ReplayFast.packedGroup 4 0x14006800900c605740774009802a0014006821b00c6056c02140058016001c00c80110206007400282e30d82002402383290026005a00ec0070dee0064008801d003e06fc12f401f802200640da801d85c603f400e86c100760194004807d0216136200ec01d0822072200ec2e3041a00140c182a5033a00843824011800e004200cc0070d8500560058014802f01f404e4015800e1b0407880190dee005400b809280331b0403685a50b12059c00a8017812e036a00ac00700160042006c00d001d000e1b6800280270494001400d86de000a005c3e3000500261b88002800f0fac001400587d2000e00184150006103c05c8005000e00040114007800e11dc00180050002106408d8007017601240018001098e17641f98103015a147400c819703060a14005836901360034120805d0326039c07285fb001200f404184ba801b0b6c009833101320c5425d80c501221b9a005c0010032060c30d84c70bb2170c0ca800b047e191a005c0190306000430d8231098e17642e18195050a147408182db00260cac10a8331052a0aac27a831500d6002c34883810071002e24e84a508ba110c0194007800a001c2d18003000201b2003c003081e00140df81c900021bda002c4170007001420e8002800b002c1f3803f000e002c00280d1016a) (q (ReplayFast.packedGroup 1 0x14361800108361b04081800d001e086c05282ab00060f4c00d80a880031bbc002841503920004078400980161bda002c42306a6105c36186c1002a) (ReplayFast.packedGroup 0 0xe1b2c34f80070012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2468274 : (runProg 5 (evenMask 217) (s2468274,get4 s2468274 0) p2468274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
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
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h60 h64 h88 h91 h122
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u60 Z3052 60)
  have u59 := (R u64 (R u60 (R u28 Z3059 28) 60) 64)
  have u52 := (R u64 (R u60 (R u28 Z3070 28) 60) 64)
  have u44 := (R u64 (R u60 (R u28 Z3071 28) 60) 64)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2468274 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1588,(R (R Z3208 u125 125) u128 128),Z4090⟩,⟨(R u65 Z424 65),(R u101 Z1940 101),Z3707,(R u65 Z424 65)⟩,⟨Z802,Z2366,Z3931,Z802⟩,⟨(R u7 Z1146 7),Z2753,Z4012,(R u7 Z1146 7)⟩⟩,⟨⟨(R u65 Z68 65),(R u37 (R u1 Z1672 1) 37),(R u64 Z3280 64),Z4115⟩,⟨Z509,Z2052,Z3778,Z509⟩,⟨Z904,Z2435,Z3951,Z904⟩,⟨(R u122 Z1332 122),Z2793,Z4029,(R u122 Z1332 122)⟩⟩,⟨⟨Z184,Z1813,Z3384,Z4138⟩,⟨Z609,(R (R Z2141 u44 44) u58 58),Z3837,Z609⟩,⟨(R u28 Z975 28),(R u57 Z2497 57),Z3973,(R u28 Z975 28)⟩,⟨(R u60 (R u28 Z1410 28) 60),Z2850,(R Z4046 u91 91),(R u60 (R u28 Z1410 28) 60)⟩⟩,⟨⟨(R u71 Z320 71),(R u101 Z1889 101),Z3586,Z4161⟩,⟨(R u71 Z739 71),Z2264,Z3904,(R u71 Z739 71)⟩,⟨Z1076,(R (R Z2642 u113 113) u123 123),Z3990,Z1076⟩,⟨Z1527,(R (R (R u57 Z2929 57) u58 58) u59 59),Z4068,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1600 u91 91),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4096⟩,⟨Z453,(R u37 (R u7 Z1973 7) 37),Z3713,Z453⟩,⟨Z833,Z2371,Z3938,Z833⟩,⟨(R u71 Z1169 71),Z2766,(R Z4017 u91 91),(R u71 Z1169 71)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u101 (R u65 Z1698 65) 101),Z3319,Z4120⟩,⟨(R Z545 u91 91),Z2056,Z3784,(R Z545 u91 91)⟩,⟨Z917,Z2465,Z3956,Z917⟩,⟨(R Z1367 u59 59),Z2801,(R Z4034 u91 91),(R Z1367 u59 59)⟩⟩,⟨⟨Z189,(R (R Z1839 u44 44) u52 52),Z3458,Z4146⟩,⟨Z657,(R (R Z2191 u44 44) u59 59),Z3866,Z657⟩,⟨(R (R Z1018 u88 88) u92 92),(R (R Z2563 u52 52) u58 58),Z3978,(R (R Z1018 u88 88) u92 92)⟩,⟨(R u28 Z1415 28),Z2886,Z4052,(R u28 Z1415 28)⟩⟩,⟨⟨(R u71 Z332 71),(R u101 Z1896 101),Z3613,(R u71 Z332 71)⟩,⟨(R u71 Z751 71),(R u101 Z2304 101),Z3910,(R u71 Z751 71)⟩,⟨Z1098,Z2679,Z3995,Z1098⟩,⟨Z1537,(R u122 (R u121 Z2980 121) 122),Z4072,Z1537⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u64 (R u28 Z1624 28) 64),(R u64 Z3266 64),Z4103⟩,⟨Z469,(R u101 (R u71 Z1999 71) 101),Z3719,Z469⟩,⟨Z864,Z2411,Z3942,Z864⟩,⟨(R u57 Z1239 57),Z2772,Z4021,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1726,Z3327,Z4128⟩,⟨(R Z593 u92 92),(R u57 Z2070 57),Z3791,(R Z593 u92 92)⟩,⟨Z938,Z2476,Z3961,Z938⟩,⟨(R u28 Z1400 28),Z2830,(R Z4038 u91 91),(R u28 Z1400 28)⟩⟩,⟨⟨Z267,Z1866,Z3501,Z4151⟩,⟨Z678,Z2214,Z3876,Z678⟩,⟨Z1025,(R Z2590 u113 113),(R Z3982 u91 91),Z1025⟩,⟨Z1500,(R (R Z2909 u88 88) u128 128),Z4058,Z1500⟩⟩,⟨⟨(R u7 Z341 7),(R u101 (R Z1904 u69 69) 101),Z3653,(R u7 Z341 7)⟩,⟨Z791,Z2336,Z3921,Z791⟩,⟨Z1109,Z2689,(R Z4000 u91 91),Z1109⟩,⟨Z1541,(R u57 Z3112 57),Z4077,Z1541⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1656 u88 88) u128 128),(R u64 (R u60 Z3271 60) 64),Z4110⟩,⟨Z480,Z2024,Z3762,Z480⟩,⟨Z883,Z2418,Z3947,Z883⟩,⟨(R u57 Z1254 57),Z2783,Z4025,(R u57 Z1254 57)⟩⟩,⟨⟨Z162,Z1760,Z3339,Z4133⟩,⟨(R Z597 u92 92),Z2117,Z3825,(R Z597 u92 92)⟩,⟨(R Z969 u91 91),(R Z2486 u128 128),Z3965,(R Z969 u91 91)⟩,⟨(R u28 Z1406 28),Z2837,(R Z4042 u91 91),(R u28 Z1406 28)⟩⟩,⟨⟨(R u7 Z306 7),(R u37 Z1873 37),Z3568,Z4156⟩,⟨Z698,Z2254,Z3896,Z698⟩,⟨Z1054,(R (R Z2618 u52 52) u59 59),Z3986,Z1054⟩,⟨Z1510,(R u57 Z2924 57),Z4063,Z1510⟩⟩,⟨⟨(R u71 Z369 71),(R u101 Z1933 101),Z3665,(R u71 Z369 71)⟩,⟨Z798,Z2348,Z3926,Z798⟩,⟨Z1122,(R u37 Z2710 37),Z4008,Z1122⟩,⟨Z1566,(R u64 Z3172 64),Z4084,Z1566⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1589,Z3211,Z4091⟩,⟨(R (R Z436 u89 89) u105 105),(R u101 Z1941 101),Z3708,(R (R Z436 u89 89) u105 105)⟩,⟨Z803,Z2368,Z3932,Z803⟩,⟨(R u7 Z1148 7),Z2760,Z4013,(R u7 Z1148 7)⟩⟩,⟨⟨(R u65 Z69 65),(R u37 (R u1 Z1677 1) 37),(R u64 (R u60 Z3281 60) 64),Z4116⟩,⟨Z520,Z2053,Z3780,Z520⟩,⟨Z905,(R Z2457 u44 44),Z3953,Z905⟩,⟨(R u122 Z1333 122),Z2794,Z4030,(R u122 Z1333 122)⟩⟩,⟨⟨Z185,Z1814,Z3385,Z4139⟩,⟨(R Z646 u69 69),(R (R Z2143 u44 44) u58 58),Z3840,(R Z646 u69 69)⟩,⟨Z1000,(R u57 Z2499 57),Z3974,Z1000⟩,⟨(R u60 (R u28 Z1412 28) 60),Z2858,(R Z4048 u91 91),(R u60 (R u28 Z1412 28) 60)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 Z1891 101),Z3589,Z4163⟩,⟨(R u71 Z742 71),Z2267,(R Z3905 u91 91),(R u71 Z742 71)⟩,⟨Z1083,(R Z2643 u113 113),Z3991,Z1083⟩,⟨Z1528,(R u122 (R u121 Z2977 121) 122),Z4069,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1605 u91 91),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4099⟩,⟨Z458,(R u37 (R u7 Z1974 7) 37),Z3715,Z458⟩,⟨(R u65 Z840 65),Z2380,Z3939,(R u65 Z840 65)⟩,⟨(R u71 Z1172 71),Z2768,Z4018,(R u71 Z1172 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1712,Z3321,Z4123⟩,⟨Z546,Z2057,Z3786,Z546⟩,⟨Z930,Z2466,Z3958,Z930⟩,⟨(R u28 Z1395 28),Z2804,(R Z4035 u91 91),(R u28 Z1395 28)⟩⟩,⟨⟨Z190,(R (R Z1842 u44 44) u52 52),Z3479,Z4147⟩,⟨Z670,(R (R Z2193 u44 44) u59 59),Z3868,Z670⟩,⟨(R Z1020 u92 92),(R (R Z2565 u52 52) u58 58),Z3979,(R Z1020 u92 92)⟩,⟨Z1469,Z2891,Z4053,Z1469⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u101 Z1898 101),Z3620,(R u71 (R Z333 u69 69) 71)⟩,⟨Z758,(R u101 Z2317 101),Z3916,Z758⟩,⟨Z1100,Z2680,Z3997,Z1100⟩,⟨Z1538,(R u122 (R u121 Z2981 121) 122),Z4073,Z1538⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1635,(R u64 Z3267 64),Z4105⟩,⟨Z470,(R u101 (R u71 Z2000 71) 101),Z3721,Z470⟩,⟨Z871,Z2412,(R Z3943 u91 91),Z871⟩,⟨(R u57 Z1242 57),Z2773,Z4022,(R u57 Z1242 57)⟩⟩,⟨⟨Z141,Z1728,Z3328,Z4129⟩,⟨Z594,(R u57 Z2074 57),Z3792,Z594⟩,⟨Z947,(R Z2482 u128 128),Z3962,Z947⟩,⟨(R u60 (R u28 Z1401 28) 60),Z2833,(R Z4039 u91 91),(R u60 (R u28 Z1401 28) 60)⟩⟩,⟨⟨(R Z295 u69 69),Z1867,Z3505,Z4152⟩,⟨Z689,(R (R Z2217 u105 105) u123 123),Z3877,Z689⟩,⟨Z1028,Z2594,Z3983,Z1028⟩,⟨Z1506,(R (R Z2910 u88 88) u128 128),Z4059,Z1506⟩⟩,⟨⟨(R u7 Z344 7),Z1905,Z3656,(R u7 Z344 7)⟩,⟨Z794,Z2342,Z3922,Z794⟩,⟨Z1111,Z2692,Z4001,Z1111⟩,⟨Z1542,(R u57 Z3118 57),Z4078,Z1542⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z1657 u88 88) u92 92) u128 128),(R u64 (R u60 Z3275 60) 64),Z4112⟩,⟨Z482,Z2029,Z3763,Z482⟩,⟨Z892,Z2420,Z3948,Z892⟩,⟨Z1288,Z2788,Z4026,Z1288⟩⟩,⟨⟨Z179,Z1765,Z3351,Z4134⟩,⟨(R Z598 u92 92),Z2126,Z3830,(R Z598 u92 92)⟩,⟨Z970,(R Z2487 u128 128),Z3968,Z970⟩,⟨(R u60 (R u28 Z1407 28) 60),Z2839,(R Z4043 u91 91),(R u60 (R u28 Z1407 28) 60)⟩⟩,⟨⟨(R u7 Z315 7),(R u37 Z1879 37),Z3569,Z4157⟩,⟨Z701,Z2256,Z3899,Z701⟩,⟨(R Z1072 u69 69),(R (R Z2619 u52 52) u59 59),Z3987,(R Z1072 u69 69)⟩,⟨Z1515,(R u57 Z2925 57),Z4064,Z1515⟩⟩,⟨⟨(R Z386 u88 88),(R u101 Z1934 101),Z3670,(R Z386 u88 88)⟩,⟨Z799,Z2356,Z3927,Z799⟩,⟨(R Z1123 u88 88),(R u37 Z2712 37),Z4009,(R Z1123 u88 88)⟩,⟨Z1581,(R Z3183 u58 58),Z4086,Z1581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1594,Z3257,Z4092⟩,⟨Z440,(R u37 (R u7 Z1962 7) 37),Z3710,Z440⟩,⟨Z804,Z2369,Z3935,Z804⟩,⟨(R u7 Z1149 7),Z2762,Z4015,(R u7 Z1149 7)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u37 (R u1 Z1678 1) 37),(R u64 (R u60 Z3282 60) 64),Z4118⟩,⟨Z523,Z2054,Z3782,Z523⟩,⟨Z906,Z2462,Z3954,Z906⟩,⟨(R (R Z1335 u89 89) u92 92),Z2795,Z4032,(R (R Z1335 u89 89) u92 92)⟩⟩,⟨⟨Z186,Z1817,Z3388,Z4143⟩,⟨(R Z649 u69 69),(R u122 Z2155 122),Z3854,(R Z649 u69 69)⟩,⟨Z1012,(R u57 Z2503 57),Z3975,Z1012⟩,⟨(R u60 (R u28 Z1413 28) 60),Z2859,(R Z4049 u91 91),(R u60 (R u28 Z1413 28) 60)⟩⟩,⟨⟨(R u71 Z322 71),(R u101 Z1892 101),Z3593,Z4164⟩,⟨(R u71 Z745 71),(R Z2273 u124 124),(R Z3906 u91 91),(R u71 Z745 71)⟩,⟨Z1095,(R (R Z2646 u113 113) u123 123),Z3992,Z1095⟩,⟨Z1530,(R u122 (R u121 Z2978 121) 122),Z4070,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1606,(R (R Z3262 u123 123) u128 128),Z4100⟩,⟨Z459,(R u101 (R u71 Z1988 71) 101),Z3716,Z459⟩,⟨(R u65 Z843 65),Z2382,Z3940,(R u65 Z843 65)⟩,⟨(R u71 Z1174 71),Z2770,Z4019,(R u71 Z1174 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1723,Z3322,Z4124⟩,⟨Z583,Z2059,Z3787,Z583⟩,⟨Z932,Z2470,Z3959,Z932⟩,⟨(R u28 Z1397 28),Z2805,(R Z4036 u91 91),(R u28 Z1397 28)⟩⟩,⟨⟨Z261,(R (R Z1844 u44 44) u52 52),Z3486,Z4148⟩,⟨Z675,(R (R Z2194 u44 44) u59 59),Z3873,Z675⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z2567 u52 52) u58 58),Z3980,(R (R Z1021 u88 88) u92 92)⟩,⟨Z1470,Z2897,Z4055,Z1470⟩⟩,⟨⟨Z334,(R u101 Z1899 101),Z3644,Z334⟩,⟨Z787,(R (R Z2325 u105 105) u125 125),Z3919,Z787⟩,⟨Z1101,Z2683,Z3998,Z1101⟩,⟨Z1539,(R u122 (R u121 Z2982 121) 122),Z4074,Z1539⟩⟩⟩,⟨⟨⟨Z61,(R (R Z1653 u88 88) u92 92),(R u64 (R u60 Z3269 60) 64),Z4107⟩,⟨Z477,Z2011,Z3722,Z477⟩,⟨Z877,Z2414,Z3944,Z877⟩,⟨(R u57 Z1248 57),Z2780,Z4023,(R u57 Z1248 57)⟩⟩,⟨⟨Z154,Z1729,Z3336,Z4130⟩,⟨(R Z595 u92 92),(R u57 Z2076 57),Z3818,(R Z595 u92 92)⟩,⟨Z950,(R Z2484 u128 128),(R Z3963 u91 91),Z950⟩,⟨(R u60 (R u28 Z1403 28) 60),Z2834,(R Z4040 u91 91),(R u60 (R u28 Z1403 28) 60)⟩⟩,⟨⟨(R Z296 u69 69),Z1868,Z3506,Z4153⟩,⟨Z696,(R (R Z2219 u105 105) u123 123),Z3879,Z696⟩,⟨Z1032,(R (R Z2615 u52 52) u59 59),Z3984,Z1032⟩,⟨Z1508,(R (R Z2911 u88 88) u128 128),Z4060,Z1508⟩⟩,⟨⟨(R u71 Z365 71),(R u37 Z1913 37),Z3658,(R u71 Z365 71)⟩,⟨Z796,Z2345,Z3924,Z796⟩,⟨Z1119,Z2700,Z4002,Z1119⟩,⟨Z1551,(R u57 Z3124 57),Z4080,Z1551⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z1658 u88 88) u92 92) u128 128),(R u64 (R u60 Z3276 60) 64),Z4113⟩,⟨Z491,Z2035,Z3775,Z491⟩,⟨Z901,Z2424,Z3949,Z901⟩,⟨(R Z1313 u58 58),Z2791,Z4027,(R Z1313 u58 58)⟩⟩,⟨⟨Z181,Z1773,Z3357,Z4135⟩,⟨Z602,(R (R Z2138 u44 44) u58 58),Z3833,Z602⟩,⟨(R u28 Z972 28),(R u57 Z2490 57),Z3971,(R u28 Z972 28)⟩,⟨(R u28 Z1408 28),Z2841,(R Z4044 u91 91),(R u28 Z1408 28)⟩⟩,⟨⟨(R u7 Z316 7),(R u37 Z1880 37),Z3572,Z4158⟩,⟨Z702,Z2258,Z3900,Z702⟩,⟨(R Z1073 u69 69),Z2627,Z3988,(R Z1073 u69 69)⟩,⟨Z1517,(R u57 Z2926 57),Z4066,Z1517⟩⟩,⟨⟨(R u65 Z415 65),(R u101 Z1937 101),Z3674,(R u65 Z415 65)⟩,⟨Z800,Z2358,Z3928,Z800⟩,⟨(R Z1124 u88 88),(R u101 Z2729 101),Z4010,(R Z1124 u88 88)⟩,⟨Z1582,(R u122 Z3203 122),Z4088,Z1582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1595,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4095⟩,⟨Z447,(R u37 (R u7 Z1971 7) 37),Z3712,Z447⟩,⟨(R u1 Z823 1),Z2370,Z3936,(R u1 Z823 1)⟩,⟨(R u71 Z1167 71),Z2764,Z4016,(R u71 Z1167 71)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u101 (R u65 Z1692 65) 101),(R u64 (R u60 Z3283 60) 64),Z4119⟩,⟨Z526,Z2055,Z3783,Z526⟩,⟨Z915,Z2463,Z3955,Z915⟩,⟨(R u28 Z1349 28),Z2799,Z4033,(R u28 Z1349 28)⟩⟩,⟨⟨Z187,Z1818,Z3390,Z4145⟩,⟨Z652,Z2170,Z3861,Z652⟩,⟨(R (R Z1017 u88 88) u92 92),(R (R Z2562 u52 52) u58 58),Z3976,(R (R Z1017 u88 88) u92 92)⟩,⟨(R u60 (R u28 Z1414 28) 60),(R u64 Z2867 64),Z4050,(R u60 (R u28 Z1414 28) 60)⟩⟩,⟨⟨(R u71 Z331 71),(R u101 Z1895 101),Z3596,Z4167⟩,⟨(R u71 Z748 71),Z2276,Z3908,(R u71 Z748 71)⟩,⟨Z1097,Z2674,Z3993,Z1097⟩,⟨Z1532,(R u122 (R u121 Z2979 121) 122),Z4071,Z1532⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 (R u28 Z1619 28) 64),(R u64 (R u60 Z3265 60) 64),Z4102⟩,⟨Z467,(R u101 (R u71 Z1997 71) 101),Z3718,Z467⟩,⟨(R u65 Z849 65),Z2409,Z3941,(R u65 Z849 65)⟩,⟨(R u71 Z1175 71),Z2771,Z4020,(R u71 Z1175 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1724,Z3325,Z4125⟩,⟨Z590,(R u57 Z2067 57),Z3789,Z590⟩,⟨Z935,Z2472,Z3960,Z935⟩,⟨(R u60 (R u28 Z1398 28) 60),Z2806,(R Z4037 u91 91),(R u60 (R u28 Z1398 28) 60)⟩⟩,⟨⟨Z264,Z1865,Z3500,Z4149⟩,⟨Z677,Z2201,Z3875,Z677⟩,⟨(R (R Z1022 u88 88) u92 92),(R u122 Z2585 122),Z3981,(R (R Z1022 u88 88) u92 92)⟩,⟨Z1472,(R (R Z2907 u88 88) u128 128),Z4056,Z1472⟩⟩,⟨⟨(R u7 Z340 7),(R u101 Z1901 101),Z3652,(R u7 Z340 7)⟩,⟨Z790,Z2329,Z3920,Z790⟩,⟨Z1102,Z2686,Z3999,Z1102⟩,⟨Z1540,(R (R u122 Z2998 122) u124 124),Z4075,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z1654 u88 88) u92 92) u128 128),(R u64 (R u60 Z3270 60) 64),Z4109⟩,⟨Z478,Z2022,Z3756,Z478⟩,⟨Z882,Z2415,Z3945,Z882⟩,⟨(R u57 Z1253 57),Z2781,Z4024,(R u57 Z1253 57)⟩⟩,⟨⟨Z157,Z1753,Z3337,Z4132⟩,⟨(R Z596 u92 92),(R u57 Z2080 57),Z3821,(R Z596 u92 92)⟩,⟨(R Z964 u91 91),(R Z2485 u128 128),Z3964,(R Z964 u91 91)⟩,⟨(R u60 (R u28 Z1404 28) 60),Z2836,(R Z4041 u91 91),(R u60 (R u28 Z1404 28) 60)⟩⟩,⟨⟨(R Z298 u69 69),Z1870,Z3534,Z4154⟩,⟨Z697,(R (R Z2222 u105 105) u123 123),Z3881,Z697⟩,⟨Z1051,(R (R Z2616 u52 52) u59 59),Z3985,Z1051⟩,⟨Z1509,(R u57 Z2923 57),Z4061,Z1509⟩⟩,⟨⟨(R u71 Z367 71),Z1931,Z3663,(R u71 Z367 71)⟩,⟨Z797,Z2347,Z3925,Z797⟩,⟨Z1120,(R u37 Z2703 37),Z4005,Z1120⟩,⟨Z1553,Z3158,Z4083,Z1553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u37 (R u1 Z1666 1) 37),(R u64 (R u60 Z3277 60) 64),Z4114⟩,⟨Z493,Z2051,Z3776,Z493⟩,⟨Z903,Z2434,Z3950,Z903⟩,⟨Z1331,Z2792,Z4028,Z1331⟩⟩,⟨⟨Z182,Z1787,Z3359,Z4136⟩,⟨Z605,(R (R Z2140 u44 44) u58 58),Z3835,Z605⟩,⟨Z973,(R u57 Z2493 57),Z3972,Z973⟩,⟨(R u60 (R u28 Z1409 28) 60),Z2843,(R Z4045 u91 91),(R u60 (R u28 Z1409 28) 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u37 (R Z1888 u5 5) 37),Z3574,Z4160⟩,⟨(R u7 Z723 7),Z2262,Z3903,(R u7 Z723 7)⟩,⟨(R Z1075 u69 69),(R (R Z2641 u113 113) u123 123),Z3989,(R Z1075 u69 69)⟩,⟨Z1520,(R u57 Z2928 57),Z4067,Z1520⟩⟩,⟨⟨(R u65 Z418 65),(R u101 Z1939 101),Z3696,(R u65 Z418 65)⟩,⟨Z801,Z2359,Z3930,Z801⟩,⟨Z1129,(R (R Z2748 u113 113) u125 125),Z4011,Z1129⟩,⟨Z1583,Z3204,Z4089,Z1583⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2468274 ok2468274)
