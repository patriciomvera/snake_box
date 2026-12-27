import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2471198 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 9224227824150619963546) (lf 130307497500845) (lf 141839281831940)) (node (lf 117108525670533) (lf 14362935495) (lf 8255283293) (lf 117108525670533)) (node (lf 7084274890716363292816) (lf 1777753) (lf 3391829) (lf 7084274890716363292816)) (node (lf 11879702699) (lf 6913024035) (lf 11879702699) (lf 11879702699))) (node (node (lf 22541666230281) (lf 12953559197) (lf 679987) (lf 22541666230281)) (node (lf 10330573011789929414664) (lf 1925339) (lf 794689) (lf 10330573011789929414664)) (node (lf 55528088969221) (lf 136903762043033) (lf 3285391) (lf 55528088969221)) (node (lf 97318524526761) (lf 8707908163813707907236) (lf 97318524526761) (lf 97318524526761))) (node (node (lf 1433745) (lf 105015911309471) (lf 1728691) (lf 1433745)) (node (lf 8117414157133615939732) (lf 1728595) (lf 3408153) (lf 8117414157133615939732)) (node (lf 127005875298467) (lf 16846119067) (lf 3383707) (lf 127005875298467)) (node (lf 12550824099) (lf 9076870067985174806694) (lf 12550824099) (lf 12550824099))) (node (node (lf 10403094675) (lf 55531042021381) (lf 16712130775) (lf 10403094675)) (node (lf 14966579351) (lf 9003002018649834406084) (lf 3506487) (lf 14966579351)) (node (lf 1053944579064430763) (lf 140202833862871) (lf 1572928) (lf 1053944579064430763)) (node (lf 1499305) (lf 1049465172316979368) (lf 1499305) (lf 1499305)))) (node (node (node (lf 10872832132) (lf 35738222026781) (lf 1957999) (lf 10872832132)) (node (lf 1237015) (lf 99135754527523827993837576) (lf 140204578824415) (lf 1237015)) (node (lf 6644129827) (lf 48934106505241) (lf 3473751) (lf 6644129827)) (node (lf 12819226795) (lf 15772475619) (lf 12819226795) (lf 12819226795))) (node (node (lf 756688309946753156) (lf 35738356244535) (lf 2007267) (lf 756688309946753156)) (node (lf 1269787) (lf 15906513101) (lf 3252619) (lf 1269787)) (node (lf 125905692565667) (lf 136904298930377) (lf 3539315) (lf 125905692565667)) (node (lf 797232803100295312) (lf 1892455) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 3288473609) (lf 7084410014100092207262) (lf 2040053) (lf 3288473609)) (node (lf 4228128799) (lf 14430150867) (lf 3178785) (lf 4228128799)) (node (lf 1384489) (lf 6241869853) (lf 1245208) (lf 1384489)) (node (lf 1098981675118133396) (lf 66527500754985) (lf 1098981675118133396) (lf 1098981675118133396))) (node (node (lf 1220629) (lf 117111478853765) (lf 16577781975) (lf 1220629)) (node (lf 18143888220177) (lf 9003002017000365523092) (lf 3277119) (lf 18143888220177)) (node (lf 97318390292645) (lf 123710025212065) (lf 139651399532616) (lf 97318390292645)) (node (lf 1581209) (lf 7181459499) (lf 1581209) (lf 1581209)))) (node (node (node (lf 78582687194285503361908741) (lf 4362575901) (lf 131407344877742) (lf 78582687194285503361908741)) (node (lf 819742003801809042) (lf 128106595147973) (lf 1148555359906676926) (lf 819742003801809042)) (node (lf 11476983971) (lf 66526426865689) (lf 3211615) (lf 11476983971)) (node (lf 16040583343) (lf 1876069) (lf 16040583343) (lf 16040583343))) (node (node (lf 24740957888517) (lf 96114251527134608856825886) (lf 2023651) (lf 24740957888517)) (node (lf 120409073885339) (lf 13758931085) (lf 3547567) (lf 120409073885339)) (node (lf 11611185285) (lf 6376104027) (lf 3449251) (lf 11611185285)) (node (lf 3691405347) (lf 131407277777123) (lf 3691405347) (lf 3691405347))) (node (node (lf 14026940557) (lf 35738356162593) (lf 8121147495) (lf 14026940557)) (node (lf 6375858207) (lf 14430134419) (lf 3424553) (lf 6375858207)) (node (lf 10920940892388331929608) (lf 123709890977949) (lf 136349911810076) (lf 10920940892388331929608)) (node (lf 11437260579116744491030) (lf 66527500509225) (lf 11437260579116744491030) (lf 11437260579116744491030))) (node (node (lf 46731190542357) (lf 954875284611965060) (lf 16712016089) (lf 46731190542357)) (node (lf 87046201075363972919820304) (lf 103367511432038939215151126) (lf 3211591) (lf 87046201075363972919820304)) (node (lf 8707709976289488486540) (lf 1013431976714764448) (lf 136353804124246) (lf 8707709976289488486540)) (node (lf 16711688361) (lf 16040943787) (lf 16711688361) (lf 16711688361)))) (node (node (node (lf 13221798021) (lf 12685107373) (lf 1007715) (lf 13221798021)) (node (lf 13745439023113) (lf 8560262138234951729288) (lf 1040449) (lf 13745439023113)) (node (lf 24741763391523) (lf 136903762043093) (lf 3391845) (lf 24741763391523)) (node (lf 35737416605737) (lf 13134550210374361710628) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 95118293049477) (lf 140200686117047) (lf 2056403) (lf 95118293049477)) (node (lf 1286173) (lf 1712209) (lf 3260687) (lf 1286173)) (node (lf 30239321546787) (lf 14832853147) (lf 3187075) (lf 30239321546787)) (node (lf 1466531) (lf 9076870068535266394278) (lf 1466531) (lf 1466531))) (node (node (lf 11879587985) (lf 1613893) (lf 7986798647) (lf 11879587985)) (node (lf 10671579287) (lf 12544200349672429731908) (lf 3309873) (lf 10671579287)) (node (lf 129204227498147) (lf 995415378645057692) (lf 117659958689846) (lf 129204227498147)) (node (lf 11437512784544503480342) (lf 136904835915977) (lf 11437512784544503480342) (lf 11437512784544503480342))) (node (node (lf 14295408787) (lf 56630687899719) (lf 17114816731) (lf 14295408787)) (node (lf 123705863938193) (lf 8191327264458147414166) (lf 3539273) (lf 123705863938193)) (node (lf 7449485359) (lf 1859683) (lf 1884262) (lf 7449485359)) (node (lf 102816351084699) (lf 59930565189677) (lf 102816351084699) (lf 102816351084699))))) (node (node (node (node (lf 1204357) (lf 9224218816401005428890) (lf 130307833233580) (lf 1204357)) (node (lf 14295474325) (lf 15436677319) (lf 1711434935858593852) (lf 14295474325)) (node (lf 1335331) (lf 66526426882133) (lf 3424597) (lf 1335331)) (node (lf 11879702695) (lf 15504023779) (lf 11879702695) (lf 11879702695))) (node (node (lf 40133852274697) (lf 12684992669) (lf 13651140118577370775602) (lf 40133852274697)) (node (lf 10330573015638421454856) (lf 15705260236) (lf 3162371) (lf 10330573015638421454856)) (node (lf 10773348923200854310916) (lf 123709622493385) (lf 3309935) (lf 10773348923200854310916)) (node (lf 106114751783085) (lf 9003056068993060733092) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 1433759) (lf 140200551866551) (lf 9224480056518695862450) (lf 1433759)) (node (lf 8117414157133615939724) (lf 5839167571) (lf 3490073) (lf 8117414157133615939724)) (node (lf 127005875364007) (lf 9224371956933029675162) (lf 109961363914776) (lf 127005875364007)) (node (lf 12550824083) (lf 1908841) (lf 12550824083) (lf 12550824083))) (node (node (lf 14161191059) (lf 117111747322053) (lf 17114783975) (lf 14161191059)) (node (lf 1318945) (lf 8117540287063797563540) (lf 3522871) (lf 1318945)) (node (lf 1417261) (lf 140202833862815) (lf 116561655005256) (lf 1417261)) (node (lf 1499289) (lf 1117020816129196200) (lf 1499289) (lf 1499289)))) (node (node (node (lf 1409359877) (lf 4362575931) (lf 1648386740300103726) (lf 1409359877)) (node (lf 30238247673875) (lf 99135754527527676485877768) (lf 1148555360443678942) (lf 30238247673875)) (node (lf 11208532131) (lf 66526426882073) (lf 3490135) (lf 11208532131)) (node (lf 16040452267) (lf 15504007331) (lf 16040452267) (lf 16040452267))) (node (node (lf 900812294652502148) (lf 35738356211743) (lf 2007251) (lf 900812294652502148)) (node (lf 32437673631771) (lf 14027432077) (lf 3350935) (lf 32437673631771)) (node (lf 15369281699) (lf 123709622395033) (lf 3252619) (lf 15369281699)) (node (lf 864788446912512144) (lf 108203214782563847118798886) (lf 864788446912512144) (lf 864788446912512144))) (node (node (lf 3288604689) (lf 9371810785588483047582) (lf 16443547861) (lf 3288604689)) (node (lf 6375612447) (lf 14698586323) (lf 3178789) (lf 6375612447)) (node (lf 10920688686960707141640) (lf 6241820749) (lf 139648178307096) (lf 10920688686960707141640)) (node (lf 1499191) (lf 57731273269289) (lf 1499191) (lf 1499191))) (node (node (lf 15944596496403) (lf 125907571875973) (lf 16577781943) (lf 15944596496403)) (node (lf 35736342732825) (lf 9003002018649834291348) (lf 3375425) (lf 35736342732825)) (node (lf 130304007577771) (lf 123710025179345) (lf 1736788) (lf 130304007577771)) (node (lf 2040001) (lf 16040960235) (lf 2040001) (lf 2040001)))) (node (node (node (lf 10000343173) (lf 4094009373) (lf 974947) (lf 10000343173)) (node (lf 963857191877664914) (lf 128107132035271) (lf 1148553160883421374) (lf 963857191877664914)) (node (lf 15235113123) (lf 66526426767385) (lf 3318163) (lf 15235113123)) (node (lf 1450033) (lf 59930162274341) (lf 1450033) (lf 1450033))) (node (node (lf 86321394720901) (lf 106115691405487) (lf 2023635) (lf 86321394720901)) (node (lf 837756402579759250) (lf 15906611405) (lf 3162383) (lf 837756402579759250)) (node (lf 15369347237) (lf 6376087579) (lf 3473785) (lf 15369347237)) (node (lf 3691405331) (lf 128108608643271) (lf 3691405331) (lf 3691405331))) (node (node (lf 10805715081) (lf 4362592289) (lf 8121147479) (lf 10805715081)) (node (lf 10805829787) (lf 14698569875) (lf 3457321) (lf 10805829787)) (node (lf 10920940892388331913224) (lf 123709890928845) (lf 1376296) (lf 10920940892388331913224)) (node (lf 11437512784544503578662) (lf 136904835916005) (lf 11437512784544503578662) (lf 11437512784544503578662))) (node (node (lf 46730922074117) (lf 1026932878649892996) (lf 1121531563521933528) (lf 46730922074117)) (node (lf 123705863954589) (lf 103367511405016791359471638) (lf 3227975) (lf 123705863954589)) (node (lf 8707709974640019669132) (lf 1013431976714698912) (lf 1835104) (lf 8707709974640019669132)) (node (lf 1116998272919339160) (lf 9224444023324234498218) (lf 1116998272919339160) (lf 1116998272919339160)))) (node (node (node (lf 7231862348606289805445) (lf 12685107357) (lf 1007699) (lf 7231862348606289805445)) (node (lf 48929945346057) (lf 8560262142083443753096) (lf 8523817057) (lf 48929945346057)) (node (lf 55528088969251) (lf 123709622509769) (lf 3539301) (lf 55528088969251)) (node (lf 26941055115281) (lf 13134568226422339960868) (lf 26941055115281) (lf 26941055115281))) (node (node (lf 112711552966797) (lf 140200686117039) (lf 2056371) (lf 112711552966797)) (node (lf 85837127663781805736280084) (lf 123709085556937) (lf 3293455) (lf 85837127663781805736280084)) (node (lf 30239724216359) (lf 14967070931) (lf 3219847) (lf 30239724216359)) (node (lf 1466515) (lf 8781695141208057757862) (lf 1466515) (lf 1466515))) (node (node (lf 14027071633) (lf 55530505183301) (lf 7986667575) (lf 14027071633)) (node (lf 12819095707) (lf 12544200349672429731860) (lf 3359031) (lf 12819095707)) (node (lf 129205167038635) (lf 1826911) (lf 1490998) (lf 129205167038635)) (node (lf 12819292327) (lf 136904835915945) (lf 12819292327) (lf 12819292327))) (node (node (lf 10537345173) (lf 179226167279687) (lf 17114816699) (lf 10537345173)) (node (lf 123708011454621) (lf 9076798002144061571222) (lf 3195211) (lf 123708011454621)) (node (lf 4228243499) (lf 6913040483) (lf 136354877866086) (lf 4228243499)) (node (lf 7010609527555859234970) (lf 7315693645) (lf 7010609527555859234970) (lf 7010609527555859234970))))) (node (node (node (node (lf 1335429) (lf 9224227823600260169882) (lf 130307833036972) (lf 1335429)) (node (lf 14295408773) (lf 15436792007) (lf 2089087) (lf 14295408773)) (node (lf 2617548835) (lf 48934106603545) (lf 3359063) (lf 2617548835)) (node (lf 12819243183) (lf 15772459235) (lf 12819243183) (lf 12819243183))) (node (node (lf 40134926082057) (lf 864795044787617948) (lf 2023669) (lf 40134926082057)) (node (lf 10330573015638421438472) (lf 1679437) (lf 3195139) (lf 10330573015638421438472)) (node (lf 95119098552483) (lf 136904298930389) (lf 3482023) (lf 95119098552483)) (node (lf 97318390276241) (lf 9003074083391570215076) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 11678236816) (lf 140200551866543) (lf 16712114405) (lf 11678236816)) (node (lf 8117414155484147122316) (lf 6107603027) (lf 3522841) (lf 8117414155484147122316)) (node (lf 819750800968704162) (lf 1810525) (lf 116558433779736) (lf 819750800968704162)) (node (lf 1548467) (lf 57731273498665) (lf 1548467) (lf 1548467))) (node (node (lf 10403111059) (lf 125907840344261) (lf 17114783959) (lf 10403111059)) (node (lf 18144022470681) (lf 9003002018649834406036) (lf 3391803) (lf 18144022470681)) (node (lf 90673421238059478307651620) (lf 1008928926708973726) (lf 117661166649416) (lf 90673421238059478307651620)) (node (lf 2039991) (lf 1117020815994978472) (lf 2039991) (lf 2039991)))) (node (node (node (lf 2483101701) (lf 4094124061) (lf 140203773485287) (lf 2483101701)) (node (lf 30238650343447) (lf 99135754527527676485861384) (lf 1148555360443678910) (lf 30238650343447)) (node (lf 11476967587) (lf 66526426865737) (lf 3539287) (lf 11476967587)) (node (lf 12819226791) (lf 15772442787) (lf 12819226791) (lf 12819226791))) (node (node (lf 900812294652559497) (lf 34638576148527) (lf 2007219) (lf 900812294652559497)) (node (lf 102815008792731) (lf 14832738501) (lf 3391749) (lf 102815008792731)) (node (lf 15369314469) (lf 136903761928345) (lf 3375481) (lf 15369314469)) (node (lf 1466419) (lf 108203214755541699262988326) (lf 1466419) (lf 1466419))) (node (node (lf 5436088337) (lf 1581121) (lf 2007269) (lf 5436088337)) (node (lf 6375596059) (lf 14295916691) (lf 3375401) (lf 6375596059)) (node (lf 10920940892388331929636) (lf 6241820701) (lf 94568469331996) (lf 10920940892388331929636)) (node (lf 30239992635415) (lf 66527500738601) (lf 30239992635415) (lf 30239992635415))) (node (node (lf 46730922074131) (lf 125908377247941) (lf 2039929) (lf 46730922074131)) (node (lf 35736342700049) (lf 1761367) (lf 3440961) (lf 35736342700049)) (node (lf 130303739076749) (lf 123710025179297) (lf 126458199326806) (lf 130303739076749)) (node (lf 2039977) (lf 16846266603) (lf 2039977) (lf 2039977)))) (node (node (node (lf 11074084997) (lf 12953559227) (lf 974931) (lf 11074084997)) (node (lf 1253401) (lf 8560262142083443769540) (lf 9408965512754617893054) (lf 1253401)) (node (lf 8338730055520019054755) (lf 123709622509781) (lf 3514795) (lf 8338730055520019054755)) (node (lf 26941189365801) (lf 13134568226422340206660) (lf 26941189365801) (lf 26941189365801))) (node (node (lf 95118293082253) (lf 106115691405471) (lf 2023603) (lf 95118293082253)) (node (lf 981871590655615122) (lf 14832738445) (lf 3211535) (lf 981871590655615122)) (node (lf 15369281669) (lf 14967087323) (lf 3506553) (lf 15369281669)) (node (lf 1499315) (lf 131407277777095) (lf 1499315) (lf 1499315))) (node (node (lf 11879456905) (lf 11806208975238779502624) (lf 8121147447) (lf 11879456905)) (node (lf 10805829783) (lf 981902380739747986) (lf 3522857) (lf 10805829783)) (node (lf 102816082665643) (lf 123709890928797) (lf 1409068) (lf 102816082665643)) (node (lf 11437512784544503578646) (lf 128108608659657) (lf 11437512784544503578646) (lf 11437512784544503578646))) (node (node (lf 46731190509573) (lf 1026937276964839556) (lf 1007675) (lf 46731190509573)) (node (lf 123705863954585) (lf 122610110881991) (lf 3342663) (lf 123705863954585)) (node (lf 1433647) (lf 1013431976446263456) (lf 136354475212896) (lf 1433647)) (node (lf 94905178124558541550665770) (lf 1941613) (lf 94905178124558541550665770) (lf 94905178124558541550665770)))) (node (node (node (lf 22541666164741) (lf 103916399599773) (lf 811091) (lf 22541666164741)) (node (lf 18143619751945) (lf 181426532859980) (lf 991329) (lf 18143619751945)) (node (lf 24741763391493) (lf 136904298930391) (lf 3359079) (lf 24741763391493)) (node (lf 35737416572945) (lf 9003074085041039229124) (lf 35737416572945) (lf 35737416572945))) (node (node (lf 148437157003280) (lf 140200686117023) (lf 1859795) (lf 148437157003280)) (node (lf 121506572230805) (lf 123709085524113) (lf 3326223) (lf 121506572230805)) (node (lf 56628540153895) (lf 14967070875) (lf 3391869) (lf 56628540153895)) (node (lf 12550856883) (lf 9076843046387410583718) (lf 12550856883) (lf 12550856883))) (node (node (lf 7674638256168252833928) (lf 55531042054213) (lf 17114800375) (lf 7674638256168252833928)) (node (lf 14966579355) (lf 12544182333624451366932) (lf 3408183) (lf 14966579355)) (node (lf 102816082649251) (lf 12913288357932669026334) (lf 117660227125306) (lf 102816082649251)) (node (lf 9076653868811560468630) (lf 136904835899593) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 14295441557) (lf 179227241021511) (lf 16846250171) (lf 14295441557)) (node (lf 123705863905425) (lf 9076770979996205891734) (lf 3244363) (lf 123705863905425)) (node (lf 7449468967) (lf 7181475939) (lf 2031736) (lf 7449468967)) (node (lf 9224227824150620029098) (lf 7315693613) (lf 9224227824150620029098) (lf 9224227824150620029098))))) (node (node (node (node (lf 1335443) (lf 1548349) (lf 130307430383788) (lf 1335443)) (node (lf 7822122132367603810436) (lf 1646665) (lf 69826438225983) (lf 7822122132367603810436)) (node (lf 6644080675) (lf 66526426882121) (lf 3408215) (lf 6644080675)) (node (lf 11745452199) (lf 15369789603) (lf 11745452199) (lf 11745452199))) (node (node (lf 110511187435657) (lf 1564735) (lf 2056437) (lf 110511187435657)) (node (lf 88520954929301) (lf 6241755205) (lf 3227907) (lf 88520954929301)) (node (lf 11611185315) (lf 136903762026697) (lf 3359091) (lf 11611185315)) (node (lf 106114751766673) (lf 9003074085041038983332) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 1187857) (lf 140200551866527) (lf 16712114389) (lf 1187857)) (node (lf 8117414157133615890572) (lf 5704933395) (lf 3440925) (lf 8117414157133615890572)) (node (lf 1035927981531660455) (lf 6241869909) (lf 117657945423896) (lf 1035927981531660455)) (node (lf 1548437) (lf 66527500755017) (lf 1548437) (lf 1548437))) (node (node (lf 14161240211) (lf 125908377215173) (lf 17114783927) (lf 14161240211)) (node (lf 35736342749209) (lf 9002984002601856041108) (lf 3211583) (lf 35736342749209)) (node (lf 90673421238059478307602444) (lf 1843297) (lf 1638472) (lf 90673421238059478307602444)) (node (lf 1581225) (lf 7449960491) (lf 1581225) (lf 1581225)))) (node (node (node (lf 2483200005) (lf 4362575917) (lf 140203773452463) (lf 2483200005)) (node (lf 47832447000599) (lf 119310502125765) (lf 1148555360443547838) (lf 47832447000599)) (node (lf 15235063971) (lf 48933972287513) (lf 3162463) (lf 15235063971)) (node (lf 16040452263) (lf 1053968771944571042) (lf 16040452263) (lf 16040452263))) (node (node (lf 24740957921293) (lf 34638576148511) (lf 2056439) (lf 24740957921293)) (node (lf 102814874558611) (lf 15906480325) (lf 3482023) (lf 102814874558611)) (node (lf 125905424130181) (lf 9150562459341049888920) (lf 3408249) (lf 125905424130181)) (node (lf 3959873587) (lf 108203214782563847118569510) (lf 3959873587) (lf 3959873587))) (node (node (lf 5436219409) (lf 4362592317) (lf 2007253) (lf 5436219409)) (node (lf 4228112407) (lf 14698602707) (lf 3408169) (lf 4228112407)) (node (lf 10920940888539839889416) (lf 123709890978005) (lf 1277980) (lf 10920940888539839889416)) (node (lf 34638307581975) (lf 57731139051561) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 15944596496389) (lf 125908377182341) (lf 1693419988264484952) (lf 15944596496389)) (node (lf 53328528744465) (lf 103367511432038939215151174) (lf 3547567) (lf 53328528744465)) (node (lf 6936768500368374268044) (lf 1013431976714764496) (lf 1753174) (lf 6936768500368374268044)) (node (lf 2039961) (lf 15906726059) (lf 2039961) (lf 2039961)))) (node (node (node (lf 13221666949) (lf 106115557187757) (lf 974899) (lf 13221666949)) (node (lf 18143619768341) (lf 7969930299079227113608) (lf 1040505) (lf 18143619768341)) (node (lf 1351717) (lf 119311441764553) (lf 3375461) (lf 1351717)) (node (lf 35737416622121) (lf 13134568226422340206628) (lf 35737416622121) (lf 35737416622121))) (node (node (lf 112711552868493) (lf 140200686117051) (lf 2056419) (lf 112711552868493)) (node (lf 981886983952621714) (lf 15906480269) (lf 3244303) (lf 981886983952621714)) (node (lf 1368103) (lf 16846135515) (lf 3539321) (lf 1368103)) (node (lf 1532083) (lf 9076870068535266394310) (lf 1532083) (lf 1532083))) (node (node (lf 14026940553) (lf 869299194305052832) (lf 7986798679) (lf 14026940553)) (node (lf 12819112095) (lf 1744981) (lf 3391789) (lf 12819112095)) (node (lf 102815948431523) (lf 123709890863261) (lf 136350985551916) (lf 102815948431523)) (node (lf 11437512780695877238806) (lf 128108608659625) (lf 11437512780695877238806) (lf 11437512780695877238806))) (node (node (lf 10537312403) (lf 1630279) (lf 17114816747) (lf 10537312403)) (node (lf 123708011454623) (lf 9076798002144061571270) (lf 3490121) (lf 123708011454623)) (node (lf 4228259887) (lf 1013430876934635680) (lf 1867876) (lf 4228259887)) (node (lf 94905178124558541550665754) (lf 7315742821) (lf 94905178124558541550665754) (lf 94905178124558541550665754)))) (node (node (node (lf 40134925950981) (lf 12953559213) (lf 811059) (lf 40134925950981)) (node (lf 10330573015638421454868) (lf 1925325) (lf 991297) (lf 10330573015638421454868)) (node (lf 55528357437477) (lf 136903762043081) (lf 3457383) (lf 55528357437477)) (node (lf 11215908654132681342992) (lf 9003074085041039229092) (lf 11215908654132681342992) (lf 11215908654132681342992))) (node (node (lf 1302673) (lf 105015911309487) (lf 1859763) (lf 1302673)) (node (lf 8117288054694580748428) (lf 114912656949392) (lf 3375385) (lf 8117288054694580748428)) (node (lf 127004935774371) (lf 14698569883) (lf 3416479) (lf 127004935774371)) (node (lf 12282388643) (lf 9076870068535266164902) (lf 12282388643) (lf 12282388643))) (node (node (lf 10134659219) (lf 46734143692805) (lf 16712130791) (lf 10134659219)) (node (lf 12819095703) (lf 12544200349672429617172) (lf 3473719) (lf 12819095703)) (node (lf 1053937981860438178) (lf 140202833862875) (lf 1523770) (lf 1053937981860438178)) (node (lf 1581239) (lf 136904835670185) (lf 1581239) (lf 1581239))) (node (node (lf 10537312389) (lf 127008023060679) (lf 16846119099) (lf 10537312389)) (node (lf 123708011454609) (lf 9076798002144061472918) (lf 3375445) (lf 123708011454609)) (node (lf 7449600047) (lf 6778806307) (lf 2080894) (lf 7449600047)) (node (lf 9224227824150620029082) (lf 130307900350637) (lf 9224227824150620029082) (lf 9224227824150620029082))))))
set_option maxRecDepth 65536 in
private def p2471198 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7522c0c26705c1 0x154a2c1c2f10842 0x3cc022458583da 0x11e415140f381f2) (w 0x14fc297458788ee 0xa8615083588b13 0xa74253852b09f9 0x14fc28043598002)) (q (w 0x425484a68b17 0x129429d84b4894f 0xe3a254c001007a 0x150426d410f821e) (w 0x1472275c4eb071f 0xeac28b851d8a82 0xdec08f813d072e 0xe3c296451788b2))) (q (q (w 0x14f629f853c8b1b 0x163e07b80ff0089 0x12ae01e84ab0979 0x11641d5841f03ad) (w 0x164604181c8897b 0x9c2293c5270845 0x9c61d1839f055e 0xbda2c9c53f0981)) (q (w 0xc2c2b245958592 0x166609e83aa8b2f 0xbea2cdc2cb0885 0x4d4004459d8592) (w 0x194048459f8256 0x6e400445a181b2 0x147429645a38376 0x138e25884e28b4b)))) (q (q (q (w 0xbf22d3c0790011 0x14ec27d45a98592 0x16ae01e829d096a 0x12fe26d8541097d) (w 0x133226dc0dd0169 0x10fc1d144cd871e 0x117c1e984728b5b 0x16c62c5852e8b5f)) (q (w 0x135a2d9c1270229 0x119417d44d78a7e 0xc0c16182dc8b6b 0x16e616582e48b6f) (w 0x7fa195c32b0ae5 0x14fc28c45bb846e 0x14662c485188b7b 0x16260c280d70089))) (q (q (w 0x123211ac2350089 0xe8a2dfc23908ce 0xa122e0c44b04ce 0xb9a2e1c45f08c2) (w 0x12342bf45c5859a 0x12be25785328b8f 0xe72299c1270391 0x62402245c98706)) (q (w 0x70c0e080088b97 0x173e1bd83988b9b 0x174611d823d0089 0x1122e9c43d05c9) (w 0x35c2e541a18342 0x8d206bc1ff0406 0x55c10142338466 0xd84232848e846b))))) (q (q (q (q (w 0x91412380448b97 0x175e11f81fc8bab 0xe7a27dc4fb0539 0x99c1ce45d9870e) (w 0x175e0aa85d68bb7 0x114056824103fd 0x14c428142418bae 0x4bc13783a28a07)) (q (w 0xf541d1412f8896 0xb822ebc38304ce 0x148427445dd84da 0xce405a44b98972) (w 0x1504282433980c2 0xf1409e814c89d3 0x116409e81d28a0b 0x9fc1ea83bc8a43))) (q (q (w 0xe5a2efc38308d2 0xe8a20cc4830832 0x1454261426b84d6 0x98c18b82e08987) (w 0x74a2f0c439084e 0x54a116c13b045a 0xf1c23745e3823a 0x179e1eb839e8bcb)) (q (w 0xc3c2f4c0250149 0x17b61ee84728bd7 0x17be1cc841d05b9 0x14022f8c5bd099d) (w 0x13f414e45018b26 0x13f615883a4853b 0x13422c9c1330391 0x16c416d44d18a62)))) (q (q (q (w 0x14c622982c308de 0x134a2d8c58d08dd 0xf6423944af895e 0x17ce06e80b689a7) (w 0x131225ac4b50079 0x68c02244b18962 0x116c0ea44c5834e 0x22c25445f5811e)) (q (w 0x106c16d45f7811a 0x95427585f48837 0xbaa275c229035e 0x722171c2e30856) (w 0xbae22782e70882 0xe5a2fcc43305c1 0xdec1e285050be2 0x17f60af82048bf7))) (q (q (w 0x7222f6c4450bd9 0x28a2ffc1b70432 0x18062fa84bf897e 0x180e231838b0885) (w 0x282302c08b0141 0x128c0004607811e 0x55c08a44a38a72 0x4940ab816e8c13)) (q (w 0x18361f8815e8c17 0xbca307c3fd0aed 0x10a41d046118586 0xa7c15043a1874e) (w 0x124c21784908543 0x10be274852c874f 0x157a248c2c305b5 0x8dc12b449388ea)))))) (q (q (q (q (q (w 0x11542ac4613842e 0x10ec0fd455988a6 0x12e401e41fb8402 0x10cc17f42018462) (w 0x14e426442f985f2 0x7f217fc03d0966 0xfac1f7848d086a 0x56c0fe44b388fa)) (q (w 0x125c2bf44b988fa 0xacc15a81708c2b 0xcdc19a848e856b 0x5660ac8114866b) (w 0x7f219bc47d03f9 0x1504293461782ae 0x15061e8846e8a4f 0x162230cc3870229))) (q (q (w 0xf342bb458980b2 0x187609e814e8c37 0xbc2000c4a50001 0xdc2252c2c3011e) (w 0xdec1d5461f86c2 0x2f605e83388c43 0x16ba19cc18b0c19 0x112c2eb45af888a)) (q (w 0x129618284a48baf 0x14c228bc3c50a2d 0x6f412045318606 0x4625680108483) (w 0xf2256c4b70079 0x14a4211403d8976 0x12de292851e8847 0x142a25dc51509ed)))) (q (q (q (w 0x14fc27244f78a2a 0x4629f801089cb 0x143a26ac4ef09a9 0x14ec00044ef8a72) (w 0x13ee29d84fa8003 0xf2279c52b09e5 0x116c252403d8a26 0x90610e8240894b)) (q (w 0xeee1dd8431077d 0x7ea1dfc1c10405 0x10c61198045015a 0x10c2285c44b0749) (w 0x68e10b81a3034e 0x7f20d3c47b0b75 0x6f4121821788f6 0xacc15782e88863))) (q (q (w 0x5c415882e88a1f 0x16020b8c50f056a 0xe1422142b18896 0x11a414142b58896) (w 0x151a17dc2f905f6 0x150a289c3070626 0x15a2289c5130b2e 0x7fa28ac54b0626)) (q (w 0xb8c1708061084e 0xa8a28fc2cd0386 0xa8a25cc1c30972 0x174a292c157066e) (w 0x10341db45298852 0x47c0a9452b88c6 0xf4c1c182708a73 0x4e408c814e84e3))))) (q (q (q (q (w 0x4ec0ca81508a77 0x7ac2b0453f8bee 0x152e12f82de8a8f 0x123a2b4c1390bed) (w 0x17d4252822706b6 0x15a22cbc4e90b03 0x47400845698276 0x1d4018825f003e)) (q (w 0x7e01482968023 0x11ca018c45f09a5 0x2203ac3d9063e 0x13e218fc07f00ee) (w 0xb1c16d44f989aa 0x66c01781668b77 0xf141bd83ac805f 0x9f20b3c459027a))) (q (q (w 0x13222e9c4ad09e6 0x32c078835d09de 0x27c25283310042 0x130c27b82db0142) (w 0xc1426e84e10b16 0x21a198c08f0586 0xe7a043c007000a 0xb7a261c38307a6)) (q (w 0x47c1cb44c98b16 0x10c01f81aa89df 0x9941ea839c8c1b 0x189619485ec8c47) (w 0xb72078c2ff01e1 0xa9e27d82db054e 0xbfe0e481b503e5 0x54227dc3810759)))) (q (q (q (w 0x292006c14d001a 0x752313c02101d2 0x4140a8422f845e 0x4840a9410582a6) (w 0xe1c1d24629803a 0x48e26581228c57 0x132e0e9856903a9 0x18b608c81390299)) (q (w 0x18b4253801d0bc5 0xb3e16784428bc7 0x1536110821f0a99 0x15522b1c3130ac5) (w 0x18be2a7862d8446 0x292162c2c505b1 0x168c0e446318096 0xf426c819e8c67))) (q (q (w 0x1366110854e833f 0x17ba31ac1af0a41 0x16f42c582610242 0x73e0e781508bdf) (w 0xa7614e837f094d 0xeb2091c4a30245 0x77c2ad437f883a 0x6bc046822e8947)) (q (w 0x8b60d7822c845f 0x159c2b785df0af1 0x5f40bc814c8bbf 0x18de00e80a082fb) (w 0x15e231cc37d09dd 0x1dc063463b8706 0x16de03485b68c7b 0xb4e16981bb0885))))))) (q (q (q (q (q (q (w 0x1892248c3050921 0x13dc270462588ba 0x13de18e861e89c3 0x17ae03880eb0bd5) (w 0x187e16e85010141 0x18fe230831d08e5 0xedc320c18f0289 0x13ba321c45f077a)) (q (w 0x10e417b44ef87fa 0x10a421e82e68c8b 0x10a622582670746 0x2323c11f0bf5) (w 0x18e2324c1b10366 0x1bc05243f987f2 0x12dc26f4639803a 0x35606a80908c97))) (q (q (w 0x12922cdc4470b35 0x7fa270c5f509c2 0x185a326c1c3015e 0x13c413d46178382) (w 0x1104172464f8002 0x194e27682548ca3 0x195603c80850011 0x3ac16d8501013d)) (q (w 0x117c19384d28a03 0x108420a84ca89a7 0x195e1c48442882b 0x72232cc2c905c1) (w 0x5040ee465b822e 0x28a0dfc1bf08d6 0x73e25884d5039e 0x197603680730001)))) (q (q (q (w 0x46c1ac465f8142 0x37c247435987ee 0x10e416883f78122 0x19861b082f705f2) (w 0x12dc0eb841f0759 0x1164286850909c6 0x75c32583ac8a13 0x14241798421083a)) (q (w 0x1164047830904f2 0x38607080908843 0x12a609d81390951 0xa0a284c45d08e5) (w 0x8021edc3db07be 0x107c1d5466382ee 0x176a1d5c521027a 0x8ec24645db8896))) (q (q (w 0x14641cb4665881e 0x534257846e872f 0x14662318664895f 0x11ba14ec37d0539) (w 0xdf620b841f072e 0xb7616e841d0729 0x88e22782230b21 0xe5e0e4821f03e5)) (q (w 0xb3a27ec2b709f9 0x452167c47908ca 0x220c6c189031a 0xd3424840198032) (w 0x36606c80928ccb 0xb92333c45d0afd 0xabc13a45a78b4e 0x19603280d884eb))))) (q (q (q (q (w 0x9ca06cc37f05e5 0x9ce17382e5055a 0x1761b6836b00b9 0xab610e80af0189) (w 0xdd41b780f90541 0x3e62088283057a 0xa8609e83cb0841 0x14021b5c15b0405)) (q (w 0x138c211437f869a 0xe2429544218bea 0x108e22284c28713 0x1d2261c44709a5) (w 0xe0c311407588c2 0x134e0e0852488c3 0xeaa280c44f0b4d 0x116c2c143ab88b2))) (q (q (w 0x100c14f84068a4b 0x9c62228270853f 0x3e21bfc07106fd 0x199c23940f98082) (w 0x11f41f782048807 0x146e271851a880f 0x1822295c3cf0a71 0x14e60e0838b024a)) (q (w 0xe922c1c4d10ca5 0x14640a245a78802 0xedc21b838b0b7e 0xcda1ddc4630776) (w 0x2c40ff433787de 0x11f41df45bf88fe 0xf601e8522877f 0x3bc291c0210145)))) (q (q (q (w 0x182609581c881df 0x16ea10bc237042d 0x1cc2f745bb80da 0x11fc2e682348c47) (w 0xa02058c21d0162 0x159a11ac321065a 0x92a190c577079e 0x6340b785cd8346)) (q (w 0x194e0ab821d0382 0xa8a2e6c1850b99 0x49c11146698802 0x6440b683f28447) (w 0x36c120824b031a 0x17541c683bf08fa 0xec01a82a30466 0x14058821d0382))) (q (q (w 0xffc334416d82ae 0x682094c12902e6 0x14e20c8c60b034a 0x5b4269413f827e) (w 0x14058821d0076 0x6860e0822282db 0x69620f841303a5 0x8ce161808f05e5)) (q (w 0x8ca061c2b30185 0xca41bb4233860a 0x92e093816e8483 0x55c10e81a38346) (w 0x5042d9441382da 0x14e60e081570716 0x175619483d90535 0x874334c12702e5)))))) (q (q (q (q (q (w 0x15da335c16d02ae 0x2c40ab816d0252 0xb72336c21d000a 0x544267858b0b7a) (w 0xb76012830f04ba 0x5bc08a81830355 0x76420b81d08357 0x76624f857c83a3)) (q (w 0x12842b9466f8892 0x110c16a84f70ce3 0x118c24f857d0892 0x11242be40bd817a) (w 0x51c2c480bc8ce7 0x4540c685ff0ca6 0x49c22481e502de 0xe340d081c1000e))) (q (q (w 0x2b40c884d308fa 0x1405882a3077e 0x76410e816d02ae 0x55c0d18560817b) (w 0x2f605e821d02da 0x159a0c1c183028d 0x9042b7818d8542 0x15f4250857309ee)) (q (w 0x18342a485cd093e 0xaa42b085790ab6 0x19a42c481490566 0x2f410e815702da) (w 0xacc03d80c68483 0x1624120812702e6 0x2f410e815702da 0x55c0b6824a8483)))) (q (q (q (w 0x10dc2d9424b843a 0x92c0c182410c2e 0x55c10e81c10292 0x2b40c885528307) (w 0x8740ab816d03f6 0x182c2a942418306 0xefe0c185528497 0x6440b980ad0185)) (q (w 0x92c2c483bf024a 0x55c0b681830482 0x5b40d180bd043a 0x15f2056c21d02ae) (w 0x2b421881e50c2a 0x1582056c21d02ae 0x4962bf80c38932 0x164063807b03e5))) (q (q (w 0x5bc0b982b30356 0x55c0b681c1024e 0x4fc1c580bd043a 0x16605685390826) (w 0x159a03dc5d50ce1 0x152403d832105ba 0x68413a83f50ad6 0xaa400280b10252)) (q (w 0x15408a81370326 0x2f4336866b0356 0x2b41c5813f0826 0x7bc0ab816d02de) (w 0x17fc03481c1043a 0x158409380590892 0x2b409f85530826 0x6cc04581d680ab))))) (q (q (q (q (w 0x1ee07584ea80b3 0x742056c4650cc1 0x4cc2ff40b1827a 0x4440a240bd889a) (w 0x4a616680088223 0x164209fc12b026a 0x12a40eb416d889e 0x5ce226859282df)) (q (w 0x10a20c1c27905dd 0x99c1714191864e 0x68e2f883988343 0xac20d5c0530051) (w 0x5c1724241862e 0xb24120401785c2 0x38607082f68483 0x28a125c06503fd))) (q (q (w 0x3e402240cf819e 0x9d61e8856681f3 0xe82134c26905c5 0x110a16ec26d0802) (w 0x9b415142e1870e 0xb46168844285df 0xe862b884570af5 0xe8422884530ad9)) (q (w 0xefe18885628743 0x1932013c0270089 0xffc285441388f6 0x49c09880088863) (w 0x50c11f81dc824f 0xf1427741dd88d6 0x1714004423f86f6 0x4d4095826709a7)))) (q (q (q (w 0x4d409584d289d7 0x13de19f82d489a7 0xe62139c12904e5 0x42c138426184c2) (w 0xe0c32183bd000a 0xedc0858640800b 0xf4c002410b877a 0xbbc174400588be)) (q (w 0x14e609881c884e3 0x1882090c12104c1 0xdac1514261827a 0x121b5c1c3015e) (w 0x36c05a40058502 0xa8c23e836a81b7 0x7f406d820286d7 0x80e12c85b681b7))) (q (q (w 0x158e30884f104f9 0xbae13384d305d5 0x134e13384d30bad 0x10e423f847d04e1) (w 0x11f61c2839e84e3 0x292293c2c70a4d 0x664295456d803a 0x15ee02a831e8ae3)) (q (w 0x12a40e884cd0295 0x1cc036809d012e 0x941e88152813b 0x54e039856c8297) (w 0x153a266c1e50ab5 0x15ec2a8456d8436 0x1324260457b8aae 0x132609585d88983)))))))) (q (q (q (q (q (q (q (w 0xb6a2c4c2190aa9 0x31a2c8c2c30606 0xdaa2c9c2a306ae 0xdaa1a8c35106ae) (w 0xec01a80d708fe 0x2bc1a882ad0182 0xc7c2ff81310012 0x2be0128150806b)) (q (w 0xd206bc1ef0a91 0xd60db821b00aa 0x4c42ff431f8a9e 0x1418e85ae86a3) (w 0x47c0d18504800b 0xc20d1c37b0332 0x3cc2c9436b8652 0x155201cc0090072))) (q (q (w 0x56c01c4035806a 0x16fc0fe864d02aa 0x19240ea403980aa 0x4460c3811081e7) (w 0x7720c3c1b90445 0x113426441bd837a 0x1ee104807a83bb 0x134a104c3c504c1)) (q (w 0x116c21042238896 0xe610e803884c3 0x36a104c4590411 0x13e4144442182ae) (w 0x116603384f68513 0x14021fdc3fb0729 0xab4093447f802e 0xa8c2ff83570076)))) (q (q (q (w 0x87401c85bf084e 0x49e10d816c8073 0x155c2a8857b0071 0x49e0db81268073) (w 0x8760cc85830a55 0xa400a80130851 0x99c14c829500ae 0x5613182a28027)) (q (w 0xb12014c3870ca9 0xd641ca4057868e 0x15e02b829d0732 0x15fa0f9c14903e5) (w 0xc7c2b9426388f6 0xce40898442852b 0x193424681fd05aa 0x15d214cc47b0b7e))) (q (q (w 0x14e201cc1b70072 0x172c2b9407f80fe 0x199c2248299053b 0x6dc10d82d70afa) (w 0x112403f80088533 0x58c30b815b0072 0x86c32681fd0532 0x6dc11384990172)) (q (w 0xca4015805c8073 0x43c1d884730ae6 0x724221803702d2 0x12e40f6804502e6) (w 0x57c001806100ce 0x62c1f880b5000e 0x123c246833d01ba 0x7f42be86670892))))) (q (q (q (q (w 0xae0db809503fe 0xb5201bc33d09b5 0x44c221833b053a 0x6dc01b82050672) (w 0x15ba02ec4490cce 0x140c24885730b96 0x1c41a680bb098e 0xce410280a90ada)) (q (w 0x123c246805d000e 0xac10c857d0cce 0x89c24c82d70072 0x93c250849f036e) (w 0x98c126812504a6 0x8a42ad402b8932 0xac2af857d03ca 0xe6266857c8057))) (q (q (w 0xaa02ec31d0159 0xcf41b2402b893e 0x62c208407f81ba 0xe9c23180a987e2) (w 0x11ec0fe80ad891e 0x144432e82a68177 0x3341f4810906ba 0x162c0fb81f50666)) (q (w 0x33613084dd09ca 0x3e2084c40f0af1 0x91c122848b076a 0x18fc18e836100ba) (w 0x76207cc47b0b96 0x334270410f8b0a 0xb0c04781af03aa 0xa0a066c475060a)))) (q (q (q (w 0x14aa089c625000a 0x159c012825d0512 0x183c323857900ea 0x59a0adc5770332) (w 0x3120b4c5210c96 0x24401d80770c5e 0xd5c2aa85a101be 0x10e42c3815b0b6a)) (q (w 0x159c24583a7061e 0x5a42bc8075076a 0x44c2ad8577035e 0x1742af83c304ee) (w 0x3e418e863f06c2 0x199c01582d7012a 0x76408781490932 0xee2a786710ade))) (q (q (w 0x159c11f86250aed 0x2c426e85bd006a 0x1d604785790542 0x27203bc45b0199) (w 0x47c30f80e701da 0x15dc0cc825d043a 0xb0c0158025006a 0x142b3808f060a)) (q (w 0x1dc2af814905ae 0xdac24c802b06ce 0x126403b855f00ea 0x7642ad83670056) (w 0x153c338803b021e 0xdfa002c1d903ca 0x5a201ac2c3011e 0x44c2af8577035e)))))) (q (q (q (q (q (w 0x156c02e80f904ee 0x17ac12e84c08077 0x15e42bb836b0ace 0x15bc02e803b0226) (w 0x2541a6855b006a 0x154c24c866705ae 0x1403881d903da 0x160ec81e50056)) (q (w 0x159201ac0710cc9 0x1761ef83db00ba 0xb5c2bc803b0aa5 0x142402e856f0056) (w 0x1264333830f0602 0x14182809503b2 0x159a015c1d903ca 0x14187802b06d6))) (q (q (w 0x11ba002c67103b2 0x19bc002402b8b4a 0xa52002c4990afe 0x83c10885550942) (w 0x14105855f000a 0x17d2002c49f0ce6 0x15f201dc46f0b1a 0x142b5405d8b0a)) (q (w 0x1de0f6857c80eb 0x15ba04ec2b30809 0xffc23e40c58bea 0xa601480bc819b) (w 0x1e432a859b0841 0x4cc05e8029024e 0x15ba014c1b70432 0xf420540bd8616)))) (q (q (q (w 0x32606480ce807b 0x114c13c83c70759 0xb3416580b6819f 0x39e23b8656816f) (w 0x1da076c59f0bad 0x17c41cd407788da 0x66408f83fd0a56 0x8a431a40f9879e)) (q (w 0x44e18c8658821f 0x1232093c3190501 0x52623d81fd0152 0x2ba0adc1b90a65) (w 0x1cc2a540af8796 0x6bc117816e82d3 0x8432f84f082df 0x4ec06885d304fa))) (q (q (w 0x75c2fa8139027a 0x129429b84b1071e 0xb0c29684e905e6 0xbd4140413b811e) (w 0x29c02f80d483ab 0x29e21285f880bf 0x179a06ac33d0be5 0x112c13841fd8706)) (q (w 0x16f429e8418841f 0x6461ee81908433 0x123a10dc53b0a7d 0xd342c8421d8cce) (w 0x8dc23d85ca847f 0x234072809e848b 0x93e0748522848f 0xd92129c1b7042d))))) (q (q (q (q (w 0xdc0ff40dd81ba 0x156a130c0070382 0x15242a9856f031a 0x4cc1c28430831b) (w 0xa26012861c84e3 0x1262578049029d 0x69a14ac2ab057d 0xf8a14cc1b7042a)) (q (w 0xea414142a18752 0xa161d482848507 0x15e2153c3b30af1 0xef42bc42ab876e) (w 0xafe1dc8578855b 0x51a161c3c10af1 0xf542bc41478752 0xb561ec8578858b))) (q (q (w 0x15e2179c46b0af1 0x117c2bc42f587ae 0xcce2348578863f 0x15e219dc4630af1) (w 0xed42bc434787a6 0xd761d483e086b3 0x15e21b2c38b0af1 0x9fc2bc4367881a)) (q (w 0x5060a0857884ff 0x15e20a1c1430af1 0x175c2bc436b8b5e 0xe0e301857886ff) (w 0x15e21c4c3890af1 0x11842bc438b8846 0xe6e32185788733 0x15e21d8c4c30af1)))) (q (q (q (w 0x14642bc41bf837e 0xed61dd85788767 0xe821dbc5c90af1 0x6f42bc43a18752) (w 0x42e0858578837b 0x15e2111c2230af1 0x39c2bc40318062 0x3b6076857881cf)) (q (w 0x15e20a4c3a90291 0xea405441fd83fa 0xea620d84828153 0xb9a070c0e105f9) (w 0x28217ec447064e 0x12c431380250436 0x9ec27d421b89aa 0xeee188846e8773))) (q (q (w 0x111431d83470745 0xf062c78612877b 0x17921e9c1df0ac1 0x8542b043d5860e) (w 0x7a42a443d78abe 0xf6e24e857287b3 0x5560b581550781 0x1524237842f0949)) (q (w 0xe0c0f4835b0792 0x11542c7815f06e6 0xc00f416b8606 0x3ec01b836d031a) (w 0x95c1d3828503d2 0x1040c0818b0766 0xaa4157855302d6 0x274202844d03ce))))))) (q (q (q (q (q (q (w 0x15bc22c8155053e 0x156c23d83db048a 0xcdc12982990ad6 0x15841e98237036e) (w 0xacc19a82a28007 0xce408683bc803f 0x7ac2be4041853e 0xe2b0800302d7)) (q (w 0x44c020815501b9 0x52419e82a3055e 0x111c10e81a7042e 0x199c00f847b091a) (w 0x10611b84b3090a 0x2a40f884710735 0xc940ea807f03f6 0x2400b8319064e))) (q (q (w 0x10fc22081c10386 0x111c246801f0082 0x11ec2428667043a 0x15f200bc2370966) (w 0xf4c001801707b6 0x5b413040178ac2 0x95c0c0815f021a 0x11ec00b815506da)) (q (w 0xc14c81f90966 0xda00bc561046e 0x5c28f82e30106 0xcf415182b3055e) (w 0x8dc00182990966 0x8dc23d80ad0ac2 0x143c15140178ac2 0x2401b833d0102)))) (q (q (q (w 0x11040e081c3091e 0x85c0fd842d086a 0x8dc23d84b3002e 0x157c1eb80030ac2) (w 0xb2419984428007 0x7e0b1829e802f 0x1c0ab805501b5 0x1061b98572806f)) (q (w 0x9dc13f82330add 0x13a428e80d880ab 0x206196803080ff 0x17da054c5d1091d) (w 0x2b605280a101d2 0x36607680790445 0xc7c1b2859b006d 0x54401084ac81b7))) (q (q (w 0x2141a840dd8bc6 0x49c23940e9889e 0x60a076c4470762 0x10bc1ea410d860e) (w 0xca42b9410d821a 0x49e19185728227 0x15ca07dc0fb0ae5 0xc742b94149864a)) (q (w 0x55e1aa857282ab 0x15ca0b6c2bb0ae5 0xd4c2b9418186ae 0x62e1b085728307) (w 0x15ca0d3c35f0ae5 0xda42b941c386c6 0x7c615e857283ab 0x15ca0fcc31b0ae5))))) (q (q (q (q (w 0xdb42b941fb862a 0x88e1a78572843b 0x15ca07bc0f70ae5 0x3fc2b940f581ea) (w 0x3f607e857281ff 0x15ca119c3770ae5 0xdc42b9424586de 0x9861ba857284a7)) (q (w 0xa2214cc45707a9 0x115c08642898796 0x94c02d8244821b 0xb1431d85da80b7) (w 0x36609380d8848b 0x404022815d042d 0x20c0e380d30166 0xd0c00381b900fa))) (q (q (w 0x94c23f82e500b6 0x1f623c82cb0446 0x2ce0f880ff04c1 0x110a069c0050a91) (w 0xeb2080c33f0682 0x110a0aec41f039a 0xac20e6c1b505e6 0x10210bc2cb0446)) (q (w 0x66c2fb429f8566 0x2bc29d811d032a 0xaee09e80250512 0x3de07b80ff0089) (w 0xbda07fc18b05ed 0x38215ec18b02aa 0x2070c4410376 0x3cc0e9808b0272)))) (q (q (q (w 0x39425442f78c92 0x2b42b4806b0146 0x13cc1dc406b8272 0x23c04684ad0bee) (w 0x4e60dd82d0815b 0x15da0ddc63b073d 0x1d42a442d186f6 0x7c60f8804480eb)) (q (w 0x3d607e80f50089 0x7ec164846501fd 0xc0e1ac848a81fb 0xd0a18ac2810585) (w 0x7ec2d441018202 0xc608980308633 0x642089c2c90579 0x646224832709d6))) (q (q (w 0x17f218dc1830545 0x10e04980650086 0x149a032c1fb0cb1 0xf242cc431d8366) (w 0xf24015832388aa 0x64c0a8402b88aa 0x120418e8056864b 0xd2c1bd83950242)) (q (w 0x2c007814e8243 0xb1c1fd80568017 0x119418c400f883a 0x4361ad810c858f) (w 0xe9218cc42d0ca1 0x110a18ec63b080a 0x1aa0e0c3870382 0x8b40eb80f100de)))))) (q (q (q (q (q (w 0x14b41c781af045e 0x14dc25880a30142 0x3c61f882c280d7 0xb9210bc127042d) (w 0x7c2193c2c903f6 0x3dc12982330386 0x75c02480ac83e3 0x4324817f0236)) (q (w 0x16413d84f105ee 0x115409e820902ce 0x2cc2e8411b879a 0x59e0fc818b053a) (w 0x186217bc16d0545 0xa04150814101e2 0xbbc133826f0012 0xb2c2cf839f074a))) (q (q (w 0x10f421982c9059a 0x7ec2ca40f1836a 0xa2c02680a28653 0x12ec29b84b10046) (w 0x2cc05440238a6a 0x2a615c8040809b 0x16f4311800f05b1 0xf3c187825d0b16)) (q (w 0xa2e0c185e0801f 0x1d215cc3b10641 0x7ac2b082b90102 0x4f42bb83cf0ace) (w 0x132040c57d0892 0x9a026c479034e 0x15f2013c2610386 0x8d406942b98a8e)))) (q (q (q (w 0xae41b580ed0ad6 0x4dc1e1863b055a 0x20609e80810676 0x9940b680270535) (w 0x15f2013c32b01ea 0x88431e40818102 0x20409240d381f6 0xc14050408182d6)) (q (w 0xf442ef40a1811e 0x186c09b813d0102 0x19742b140f58102 0x49c0f8416d811e) (w 0x2760b1809d093a 0x2740f8c1330aa9 0xcec15f83670212 0x158431d85c10bb6))) (q (q (w 0x15fc24d80d8813b 0xa8a04ec49f013a 0xedc1cc801905a6 0x113431d81dd0376) (w 0xa3c2cf83a283bb 0x8d6226804d05a6 0x167c01a80d30a9d 0xadc01383a30a92)) (q (w 0x8d415182b3055e 0x113419d863b03ba 0xe64154829e806b 0x113401a84890b0e) (w 0x3dc1b385070b16 0x13415140358212 0x1542a480270656 0xd9c19d8561006a))))) (q (q (q (q (w 0xab415f849d0212 0x18ec22a86150676 0xf0c13a809d0ad6 0x20407a8137027a) (w 0xba2013c081093e 0x155201ac06700c2 0x49c158404d84e2 0x4d4162826a80c3)) (q (w 0x206227801680cf 0x17da04ec1b90c11 0x25c00581cf02ee 0x193a04bc4d50132) (w 0x161a04cc0af001a 0x15bc2b381670516 0x15ac1858313093a 0xac2b086150622))) (q (q (w 0x59a015c49f05a2 0x1522069c1830b0e 0xc2c237402b8056 0x3d628e852d08aa) (w 0x12c2f4800b0245 0x67c12885e8839f 0xa2415d81cf012e 0x1354258813d0792)) (q (w 0x18c204bc177011a 0x4255801d0016 0x25c13d84f109ea 0x2640bb808d0962) (w 0x2e1e4813d09aa 0xa8a04bc3110ad5 0x73e133821704e2 0x144c16384970a29)))) (q (q (q (w 0x99c2d381ce83bb 0x1554226809703ba 0x13c408b8001023a 0xc4c04d827b029e) (w 0xde41c082770016 0xc8c1d783ab0112 0x147426a8059097a 0x11542968537071e)) (q (w 0xac1c8813d0792 0x3f42b7400b8a92 0xa140698240812f 0x15ac2b080970506) (w 0x2c30a83bb093e 0xac2a483c908aa 0x3d42d884bc8017 0xf2422a808f0616))) (q (q (w 0x1274005402b827a 0x67a005c5490056 0xae0a6804902ee 0x1582005c1e90015) (w 0x2e0058097893e 0x79c2b0807703b1 0x26e1c6815880ef 0x14c2069c4670afd)) (q (w 0x7e407f40f580e2 0x12842b040ff84fe 0x2ee11b80ba829b 0x81c106855f036e) (w 0x159c008821a82b3 0x4cc1e182c50aaa 0xea41fa83a5073a 0x15bc12c818b02b2))))))))) (q (q (q (q (q (q (q (q (w 0x162c29e823f05be 0x154c18885370a5e 0x1c4002856100ee 0x18ec30a849d069a) (w 0xe5c2024011889a 0x51415780870372 0x42c0c781bb0746 0x1541da8389055a)) (q (w 0x15041dd85670786 0x11b431d844d0022 0x1dc2a98311012a 0x11540e580050ac2) (w 0x15ac30a833b0172 0xe4c307802a8023 0xb7c20a84a90752 0x91c31382db0b76))) (q (q (w 0x162c29e85ef02b2 0x14bc0c584b109aa 0x3d41dd856f0a6e 0x13a400885770c36) (w 0x1dc2a98311071e 0x1c422a80050ac2 0x15ac30a849d069a 0xb0407f85668023)) (q (w 0x8fc16d85410ade 0xcec00884ff0a5a 0x1c41a6849d0c2a 0x1dc2a9856b0622) (w 0x19140b3401188aa 0xcec0c581f904fe 0xe8c101863280e3 0x104c2af4087889a)))) (q (q (q (w 0x75c0e881af044e 0x167c02a850d09c6 0x8840e580770216 0x18ec19d80050ac2) (w 0x161c198859680ab 0xabc03484ff035e 0xe8c31980870006 0x15bc04780550376)) (q (w 0x18ec226806700e2 0x159c1e1861b004e 0xc442a083bb093a 0x88422a80770aa6) (w 0x121400285610a9e 0x7400040038676 0x9f40b684f10142 0x4ec30881b10366))) (q (q (w 0x12c429684e9011e 0x127403840278a6e 0xc4414380270ade 0x158422a80770aa6) (w 0x2ec2af4027800a 0xc9202ac1ad035e 0x89c06482570952 0x97402b40718996)) (q (w 0x52c08281630246 0x161c0c981a9054a 0xe9c14e82570212 0xc4403880470ba2) (w 0x1dc2a9802508aa 0x142b0818b00aa 0x1b6036860480af 0x5a414683450151))))) (q (q (q (q (w 0x3ec0c5805704be 0x142b08221093a 0x162c26a852d071e 0x14d425d852f0b7a) (w 0x159c012806d04ea 0x14dc258854f004e 0x1dc2a980110006 0x161a02bc56b0622)) (q (w 0x15412985810302 0x12941ad80050ac2 0x54433181d080ab 0x15407784a902de) (w 0x28c03980e30196 0xcbc04784a50142 0x9403680570ade 0x1354013856704ea))) (q (q (w 0x14dc1c784e90962 0x121419d80030a5a 0x154c188809508da 0x153c110845500ee) (w 0x15ac00285610022 0x32425640038c2a 0x2c40cd8195094e 0xaec057853b023a)) (q (w 0x4609e80250512 0x129424380d10461 0x107c0d783ad04f6 0x5fc27384f1000a) (w 0x17dc0cd80dc804f 0x5fc01381d7011a 0x4f402c811d0002 0x23c13d40558232)))) (q (q (q (w 0x1540d281d1075a 0x47408c800109e2 0x9a02ac13d00b2 0x2b405881d70c92) (w 0x53c024817d003a 0x2c188801100aa 0x1354258851d09d2 0x14b41c780590a6e)) (q (w 0x115409e83c90776 0x197431b80008023 0x1640eb81b1004e 0x12c0cf401d827a) (w 0x360028153001a 0x10d4070849d03f1 0x12c052806902e6 0x841d6815104ee))) (q (q (w 0x48c0568577020e 0x15bc015800d0236 0x5fc00e808f011a 0x2c0e58311012a) (w 0x1354258851d09d2 0x14b41c780590a6e 0x115409e83c90776 0x154c0088555043e)) (q (w 0x159c002856100ee 0x5e40068000803b 0x23413d809909e2 0x7440d883ad011e) (w 0xc4400e8521034a 0x1354258851d0016 0x14b41c780590a6e 0x115409e83c90776)))))) (q (q (q (q (q (w 0x603b85530022 0x162c007825d0241 0x16b40b9400d8b7a 0x17a4146806904b2) (w 0x1134012804b009e 0x23406480b0801f 0x342bb800f033e 0x2bc150811702f2)) (q (w 0x414380250512 0x12ec0088555043e 0x14d41c784b109aa 0xeec29685370a5e) (w 0xc1e4813d0016 0x154c188846d08aa 0x15ac002856100ee 0x15ac00285610946))) (q (q (w 0x41ec80968003 0xe0f581248003 0x7ac2b0800501ad 0x36000857d0ad6) (w 0x1552007c21f0aa9 0x58c11240118262 0x862008554803b 0x57a013c16302c1)) (q (w 0xffc2aa402b82c6 0x12e0b184048093 0x1552027c1710aa9 0x12e42aa4055898a) (w 0x1660c3855480af 0x1552036c1730aa9 0xa42aa407185ba 0x1ce06685548053)))) (q (q (q (w 0x1552043c15b0aa9 0xdc2aa408d8136 0x26606d8554806f 0xc7204dc0e90aa9) (w 0x58c02140a182c6 0x20c0a482e48087 0x722052c44902ae 0x110416682e30032)) (q (w 0x2940ab808300b2 0x660a484490c5a 0xdac036828301c1 0x3202cc1ef03ca) (w 0xc0c070406d85ae 0x18c1fb40a58876 0xa0c15e82f90872 0x79422e85ed00b2))) (q (q (w 0x554001818b03de 0x46008812880b3 0xa8a031c47b0131 0x6240c28079009e) (w 0x16d406f82490122 0xb2416783a701ce 0xd6415380a50316 0x11742b781130316)) (q (w 0x100c0f781e503d6 0x15ac0a484850892 0x9ca027c00300da 0x18e04d80630caa) (w 0xec41b5804f036e 0x1b42b581490892 0x17c17e404f8006 0xa4c14882610b6a))))) (q (q (q (q (w 0x15bc089818b0592 0x12140a4840308ba 0x100c0f681e506ba 0x17e24284490292) (w 0x17c2f680590319 0x7b40f2845d009e 0x1b42b5814903de 0xf9c01e404f8006)) (q (w 0x1ec104819d032e 0x12142a785770156 0xf42f6818c807b 0x12dc0fa81f70a92) (w 0x43c26e84df09ca 0x17422e81af0452 0x82c23a82ed08da 0x64027803d8ab6))) (q (q (w 0x7b4036856b0292 0x151c0f781e50006 0x17d407584be80b3 0x153c0128309011e) (w 0x6bc11485670a92 0x79402c83b10ab6 0x174036856b0032 0x13c23681ef0a8e)) (q (w 0x11241d880628033 0x11ec01481b70292 0x1f202cc00308ba 0x146c0584063834e) (w 0x15242bb808f0b9e 0x45c02b82270ab6 0xb9c0e4818304b2 0x1954094847f0012)))) (q (q (q (w 0x11ec0148059006e 0x642af81b70136 0xf0c0f2845d009e 0x7bc02e84850806) (w 0x15ac0a4806308da 0x66224800300da 0x17b414180fd0319 0x17a014c45d0292)) (q (w 0x5240f28029007a 0x18b42c4855f0ac2 0x7b40f781eb0032 0xc6a014c003001a) (w 0xde164832701ce 0x15bc04783090c01 0x159c0758025006e 0x156c0d782290a92))) (q (q (w 0x17401483b10c5e 0x7140e380630ac2 0x7bc006814903ca 0x7ac00c85890abe) (w 0x1124236800308ba 0x4a432a82688007 0x1284001401988fe 0x21c00881c88007)) (q (w 0x7ac00185608023 0xa622a803a8007 0x86201bc0770aa5 0xee08f83fd0426) (w 0xb8201ec22b0b55 0x3ec2a7404f8372 0x166226809c80af 0x153a02ec1570a9d))))))) (q (q (q (q (q (q (w 0x24c0df405f8106 0xc4c2b34007800e 0x112c0c185dc80c7 0x1f608883f280f7) (w 0x1702041c215066d 0x153a043c3870256 0xc640084091818e 0x15fa008c44f05ca)) (q (w 0x69c2bf40938316 0x159c01280f88133 0x15ac17780150aee 0xc5200ac259000a) (w 0x143a04dc63b01b2 0x14414a409d8caa 0x296001857c80a3 0x3b2054c1290a01))) (q (q (w 0x18ec03340ab8b86 0x13e226804e80cf 0xbaa04ec44f0139 0x1dc0c640ad889e) (w 0x2c620b815c815f 0x1fa05dc3c50345 0xc2c014407f88ae 0x31e21580f08053)) (q (w 0x15fa064c3170b39 0x11dc2bf40cb88ca 0x34623c857e819b 0x15fa06bc33b0afd) (w 0x8e42bf40db8486 0x37e11b857e81bb 0x15fa070c1090afd 0x8f42bf40e78476)))) (q (q (q (w 0x3b61b3857e81d3 0x15fa077c1c30afd 0x123c2bf40f1874e 0x3ee24a857e81eb) (w 0x153a019c0330a9d 0x2fc2a740c18182 0x2d605c80b4817f 0x3ea00ec0b90039)) (q (w 0x17205cc26301b6 0x181a07ec3450076 0x88c2dc40ff8612 0x24c06482fa820b) (w 0x32616481fb0196 0x41e226863b0399 0x42606880cd0545 0x3a607480e70089))) (q (q (w 0x43e1df830d0a85 0x20a088c1af0051 0xca2041c1b701be 0x2d2089c0930196) (w 0x41208bc205007e 0xb0a082c4470292 0x35c07680cd00fa 0x37406985c680fb)) (q (w 0x46606680f481a7 0x23c237858d03ad 0x15f208dc4550616 0x486000811d83de) (w 0x29208ec0970239 0xa0403e4097812e 0x96400a80bb05aa 0x79429482e30ab6))))) (q (q (q (q (w 0x7640a481050806 0x17c22783270a92 0x7c036856b00ba 0x15dc08e8561012e) (w 0x4842a44015806e 0x162b0856b000a 0xd2412a817b0079 0x13b4017816507f2)) (q (w 0x96c26b85bd0076 0x15c407c84cf09a2 0xc41e18567004a 0x3ac108814908e6) (w 0xff40cc811f0bf6 0xff42fd80d70afa 0x113c052811f0332 0x4742bb80050a92))) (q (q (w 0x127c01c80150ac2 0x1603b80370ac2 0x2d200ac57d03d6 0x7fc0778099059a) (w 0x98c0db80f50886 0xa8a00fc44f042a 0x60c111800b01da 0xbe07882530812)) (q (w 0x171a018c3d90009 0xe606b80cd01da 0xee02b854d04ad 0x1574185808f0a49) (w 0x18a01ec35b0126 0x132a036c3010166 0x8bc116819f0c52 0x135401e807d835e)))) (q (q (q (w 0x14b429b838f09d2 0xf3404980bd08de 0x157a01ec455044e 0x14dc1c784d500fa) (w 0xf4036846f0a5a 0x89c1e6824d08aa 0x156c074804701be 0x95a01ec577000a)) (q (w 0x24c05e4047801e 0x12b408184a680fb 0x27c12380a90116 0x4403480850c4e) (w 0x14dc25886390002 0xf34007807d08de 0x38c01d80930ab2 0x3dc0ba821d03aa))) (q (q (w 0x156c0778055008e 0x384005855a801f 0x4dc08d40118812 0xf94140856f055a) (w 0x4017812703f6 0x10dc131855f035e 0x2c017c0d701ea 0x102400880f70ab6)) (q (w 0x1401e800f01e2 0x77c2bb83cd08da 0xdc0188015000a 0xe3c062855a801f) (w 0x2f4237837d0a5a 0x89c08f83cd07fa 0xee06e80930ab2 0x40fd80fd00b5)))))) (q (q (q (q (q (w 0xa4237856f0a5e 0xff41be855b08aa 0xec036811f079a 0xa611380dd01d2) (w 0x16f4178841d09dd 0x11bc296852f09d2 0x156c2b7830b011e 0xd6c0498559079a)) (q (w 0x145c017403b8aee 0xf341fe846d0ab6 0x3c400880f70812 0x142bb80290076) (w 0x440ef80048023 0xdc00a8031001e 0x1584250800580ee 0xba405b80be801f))) (q (q (w 0x3e0b5800e8023 0x5610080f30969 0x16002849d001d 0x125c00284990571) (w 0x113c00c4005800a 0x6606f801e801f 0x28c03780e50029 0x23c07f824f00d6)) (q (w 0x14dc258852d071e 0x98c00b4015804a 0x1431d844b036e 0x72409f8442802f) (w 0x1422581b704c6 0xd401c82ee803f 0x44404c80d5044e 0x1442b780410abe)))) (q (q (q (w 0x125c06b801f04ea 0xc9c06c863b0ab6 0x15c06080910896 0x1402e805f09b2) (w 0x8c035401f893a 0x44c06482770112 0xe3c11680150ade 0x11542a080250a5a)) (q (w 0x156c13a85670abe 0x18ec24b80d70032 0x127406c8063049a 0x15f401b801f000a) (w 0x2540f98036802b 0x3b40254015802a 0x7f41d182ab04da 0x18ec22582f5025a))) (q (q (w 0x158200cc00501ae 0x13c004401f83b2 0xa8c06882cb05a6 0xbd4097807100e6) (w 0x7c406b863b0896 0x4240404023800a 0xe8c1bf828104da 0x112c17a812d0032)) (q (w 0x40200cc0050c76 0x34404c82230596 0xf62012c0050896 0x168c00c4015802a) (w 0x1431d82f5025e 0x5600a801e8033 0x1200fc44b0009 0x99c002402987ba))))) (q (q (q (q (w 0xc62268004805f 0x1201ac3850009 0x9b4002403984de 0x8601080048077) (w 0x1201ec12b0009 0xe8c0024041826a 0x1260248004808f 0x12028c50b0009)) (q (w 0x13f40024055856a 0x16e177800480af 0x12034c59f0009 0x4c002406b815a) (w 0x1b631580048027 0x12037c20f0009 0xd1c0024071877a 0x1de1c5800480e7))) (q (q (w 0x1203ec1a10009 0xb14002408986fe 0x23e31d80048117 0x12048c2170009) (w 0x9140024095818e 0x2660c88004812f 0x1204fc0a10009 0x19c00240a18382)) (q (w 0x186030800480cf 0x12026c04d0009 0x13c00240a383e2 0x16602c8004809f) (w 0x12043c0870009 0x1ec002409b8136 0x16083800480f7 0x11a052c1df0029)))) (q (q (q (w 0x11e00f80390082 0x1404e83ed0095 0x21c03380a30252 0x7c04b80890116) (w 0xbfc166806880cf 0x174037856d039a 0x1be047801f00be 0x16c151802100a1)) (q (w 0x33404a80548043 0x53401280210092 0xbcc04780a30046 0x33402d4023836a) (w 0x12600f800505d2 0xb4029803f0021 0x4601c801f0036 0x76c02280ef01f5))) (q (q (w 0x27c07682c30286 0x78400880570066 0x19c00f83270502 0x17c02e80490872) (w 0x23c0da82f3004a 0xb3409480690072 0x1740f0806f0092 0x6d4179802500be)) (q (w 0x45c0164011811e 0xadc0de801b0056 0x2d200dc2a30086 0x3b420380b901de) (w 0x25409480390036 0x5c06d81cd059a 0x7840e4801d04c6 0xbcc0128067003e)))))))) (q (q (q (q (q (w 0x46008808f036a 0x1402480cd0635 0x9400880410252 0xbcc0478023093a) (w 0x15f40618655036a 0x34416581cc800b 0x82008c08f003e 0x3b4013401b811a)) (q (w 0xc9c2b6809b01c2 0x7c02f805d00b2 0x1c07780f48043 0x74131801701b6) (w 0x6c24e802100b2 0x23c01e81150022 0x1e1798141036a 0x98c06d824b037d))) (q (q (w 0x26c0e380e1004e 0xa8c02d818300ca 0x45400882f3003e 0x6d40a0808f007a) (w 0x3b4040809a802f 0x12740038017019a 0xf40a0801b05e6 0x15f404781b50022)) (q (w 0x2940f180c3000a 0x13c0044005802a 0xaac14082c90272 0xec02583eb0212) (w 0x11c00f807100ee 0xc06183b1011e 0x1e18f807303d6 0x6400380ab0215)))) (q (q (q (w 0x23c00181eb0186 0x140f2831f00e6 0x12742be4003801a 0x17402f807c800b) (w 0x142be8001024e 0x7ac002400783d6 0xa8c0748118800b 0x24404980cb0166)) (q (w 0x2609382c900f6 0x24008c4970af9 0x39c0a34009800a 0xfac08a80d30b8e) (w 0x8ca00ac00307de 0x5417b82970356 0xb34034808500da 0x3c21e84410872))) (q (q (w 0x7c03080a700fa 0x79c0938091005e 0x157c0d7811a801f 0x1ac2ad8215027a) (w 0x120a00ac00303be 0x1441fa80830926 0x14f400a807900d2 0x13423782130a5e)) (q (w 0x15bc151830b006a 0xe84017857d0a92 0xa140f380130786 0x3c1a281830006) (w 0x2414280370022 0x140038091024e 0x7ac0f4800d0006 0x18c0878544800b))))) (q (q (q (w 0xc14185130226 0x107408680f0800f 0x2c40e980cf044e 0x14b403f838f0a3a) (w 0x114414c8279060e 0x159c2b78003078e 0x2c20480f10126 0x159a004c003027a)) (q (w 0x125c0b5400b800a 0x28432a865a801b 0xa240db821504c6 0x15242af80cb0592) (w 0xc400280af0002 0x22000c003001a 0x40d78521044e 0x14dc1c784d50016))) (q (q (w 0x1274003846f0a5a 0x3400280370792 0x7a42ad800308a2 0x30c000c1df02d6) (w 0x60008560800b 0x12840004007893e 0x1e003857c8013 0x26401480870ca9)) (w 0xa0c08980ae8017 0x14003800b03ca 0x403a80030012 0x81d903de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2471198 : (runProg 5 (evenMask 217) (s2471198,get4 s2471198 0) p2471198).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h56 h58 h64 h90 h92 h120 h126
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u62 := (R (R (R Z4163 u56 56) u120 120) u126 126)
  have good : Claims4 f s2471198 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1497,Z2798,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨Z484,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u62 Z3166 62),Z484⟩,⟨Z805,Z2223,Z3708,Z805⟩,⟨(R u71 Z1158 71),(R u57 Z2503 57),(R u71 Z1158 71),(R u71 Z1158 71)⟩⟩,⟨⟨Z158,(R u90 Z1538 90),(R u57 Z2928 57),Z158⟩,⟨(R Z570 u28 28),(R u101 Z1901 101),(R u64 (R u62 Z3280 62) 64),(R Z570 u28 28)⟩,⟨Z880,Z2259,Z3823,Z880⟩,⟨Z1209,Z2590,Z1209,Z1209⟩⟩,⟨⟨(R u71 Z321 71),Z1591,(R u121 Z2944 121),(R u71 Z321 71)⟩,⟨Z701,Z2064,Z3433,Z701⟩,⟨Z958,(R u101 Z2322 101),Z3881,Z958⟩,⟨(R u121 Z1279 121),Z2646,(R u121 Z1279 121),(R u121 Z1279 121)⟩⟩,⟨⟨(R u65 Z418 65),Z1732,(R u121 Z3028 121),(R u65 Z418 65)⟩,⟨(R u71 Z749 71),Z2164,Z3578,(R u71 Z749 71)⟩,⟨(R Z1073 u69 69),Z2414,(R (R Z4075 u56 56) u120 120),(R Z1073 u69 69)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z2696 u120 120),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1503,Z2806,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨Z493,Z1842,Z3251,Z493⟩,⟨(R u1 Z830 1),Z2232,Z3721,(R u1 Z830 1)⟩,⟨(R u71 Z1169 71),(R u121 Z2525 121),(R u71 Z1169 71),(R u71 Z1169 71)⟩⟩,⟨⟨(R Z188 u67 67),Z1554,(R u121 Z2932 121),(R Z188 u67 67)⟩,⟨Z599,(R u101 Z1934 101),Z3322,Z599⟩,⟨Z897,Z2266,Z3841,Z897⟩,⟨(R Z1231 u120 120),Z2594,(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨(R u7 Z340 7),Z1600,(R u121 (R u90 Z2976 90) 121),(R u7 Z340 7)⟩,⟨(R u7 Z713 7),(R u121 Z2093 121),Z3469,(R u7 Z713 7)⟩,⟨Z970,(R u62 Z2339 62),(R (R Z3956 u56 56) u120 120),Z970⟩,⟨(R u90 Z1339 90),Z2656,(R u90 Z1339 90),(R u90 Z1339 90)⟩⟩,⟨⟨Z440,Z1753,(R u121 Z3039 121),Z440⟩,⟨Z769,Z2168,Z3610,Z769⟩,⟨Z1103,Z2465,Z4113,Z1103⟩,⟨(R u92 (R u90 Z1432 90) 92),(R u37 Z2719 37),(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩⟩⟩,⟨⟨⟨Z61,(R u62 Z1516 62),(R (R Z2855 u103 103) u120 120),Z61⟩,⟨(R Z540 u67 67),Z1847,(R Z3261 u128 128),(R Z540 u67 67)⟩,⟨(R u65 Z849 65),Z2239,Z3752,(R u65 Z849 65)⟩,⟨(R u71 Z1175 71),Z2541,(R u71 Z1175 71),(R u71 Z1175 71)⟩⟩,⟨⟨Z264,Z1577,(R u121 Z2936 121),Z264⟩,⟨Z635,(R u101 Z1938 101),Z3339,Z635⟩,⟨(R u90 Z907 90),(R u37 Z2278 37),Z3861,(R u90 Z907 90)⟩,⟨(R u57 Z1250 57),Z2621,(R u57 Z1250 57),(R u57 Z1250 57)⟩⟩,⟨⟨(R u71 Z364 71),Z1614,(R u57 Z3001 57),(R u71 Z364 71)⟩,⟨(R u7 Z725 7),(R u121 Z2106 121),Z3510,(R u7 Z725 7)⟩,⟨(R Z995 u28 28),Z2359,Z3977,(R Z995 u28 28)⟩,⟨(R Z1362 u28 28),Z2667,(R Z1362 u28 28),(R Z1362 u28 28)⟩⟩,⟨⟨Z453,(R Z1760 u97 97),(R u92 Z3098 92),Z453⟩,⟨Z782,Z2193,Z3644,Z782⟩,⟨Z1126,(R Z2484 u128 128),Z4144,Z1126⟩,⟨(R u92 Z1438 92),(R u101 Z2742 101),(R u92 Z1438 92),(R u92 Z1438 92)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u90 Z1531 90),(R u57 Z2923 57),(R u65 Z71 65)⟩,⟨Z548,Z1868,(R u64 (R u62 Z3268 62) 64),Z548⟩,⟨Z865,Z2252,Z3776,Z865⟩,⟨Z1193,(R Z2565 u58 58),Z1193,Z1193⟩⟩,⟨⟨Z290,Z1586,(R u121 Z2940 121),Z290⟩,⟨Z652,Z2011,Z3386,Z652⟩,⟨Z919,(R u101 Z2311 101),Z3866,Z919⟩,⟨(R u121 (R u90 Z1270 90) 121),Z2642,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩⟩,⟨⟨(R u71 Z368 71),Z1712,(R u57 Z3014 57),(R u71 Z368 71)⟩,⟨(R u71 Z742 71),(R Z2138 u58 58),Z3550,(R u71 Z742 71)⟩,⟨Z1056,(R Z2380 u126 126),Z4042,Z1056⟩,⟨(R Z1366 u28 28),Z2681,(R Z1366 u28 28),(R Z1366 u28 28)⟩⟩,⟨⟨(R u90 Z476 90),Z1773,(R u121 Z3143 121),(R u90 Z476 90)⟩,⟨Z799,Z2218,Z3660,Z799⟩,⟨(R u7 Z1139 7),Z2488,(R (R Z4158 u56 56) u120 120),(R u7 Z1139 7)⟩,⟨Z1490,Z2760,Z1490,Z1490⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1498,(R (R Z2801 u120 120) u126 126),(R u65 Z21 65)⟩,⟨(R u90 Z485 90),(R (R (R Z1814 u67 67) u97 97) u103 103),(R u62 (R Z3183 u58 58) 62),(R u90 Z485 90)⟩,⟨Z811,Z2226,Z3710,Z811⟩,⟨(R u71 Z1161 71),(R u121 Z2516 121),(R u71 Z1161 71),(R u71 Z1161 71)⟩⟩,⟨⟨Z159,(R u90 Z1543 90),(R (R u57 Z2929 57) u58 58),Z159⟩,⟨(R Z571 u28 28),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3317,(R Z571 u28 28)⟩,⟨(R Z889 u26 26),Z2260,Z3824,(R Z889 u26 26)⟩,⟨Z1210,Z2591,Z1210,Z1210⟩⟩,⟨⟨(R u71 Z330 71),Z1592,(R u121 Z2945 121),(R u71 Z330 71)⟩,⟨Z702,(R u57 Z2067 57),Z3437,Z702⟩,⟨Z961,Z2325,Z3948,Z961⟩,⟨(R u121 Z1280 121),Z2647,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z422 65),Z1749,(R u121 Z3036 121),(R u65 Z422 65)⟩,⟨Z758,Z2165,Z3579,Z758⟩,⟨Z1076,Z2418,Z4105,Z1076⟩,⟨(R u92 (R u90 Z1423 90) 92),(R Z2698 u120 120),(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u62 Z1504 62),(R (R Z2830 u39 39) u56 56),(R u1 Z37 1)⟩,⟨Z496,Z1843,(R Z3258 u128 128),Z496⟩,⟨(R u65 Z840 65),Z2233,Z3722,(R u65 Z840 65)⟩,⟨(R u71 Z1171 71),(R u121 Z2529 121),(R u71 Z1171 71),(R u71 Z1171 71)⟩⟩,⟨⟨(R Z191 u67 67),Z1559,(R u121 Z2933 121),(R Z191 u67 67)⟩,⟨Z602,(R u101 Z1935 101),Z3328,Z602⟩,⟨(R u90 Z899 90),Z2267,Z3854,(R u90 Z899 90)⟩,⟨(R Z1233 u120 120),Z2616,(R Z1233 u120 120),(R Z1233 u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z1604,(R u121 Z2980 121),(R u7 Z342 7)⟩,⟨(R u7 Z714 7),(R u121 Z2096 121),Z3488,(R u7 Z714 7)⟩,⟨(R Z991 u28 28),(R u62 Z2346 62),Z3959,(R Z991 u28 28)⟩,⟨Z1341,Z2657,Z1341,Z1341⟩⟩,⟨⟨Z441,Z1754,(R u121 Z3040 121),Z441⟩,⟨Z770,Z2169,Z3614,Z770⟩,⟨Z1106,Z2466,(R (R Z4136 u56 56) u120 120),Z1106⟩,⟨(R u92 (R u90 Z1433 90) 92),(R u101 Z2729 101),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u62 Z1520 62),(R u57 Z2920 57),(R u65 Z63 65)⟩,⟨(R Z541 u67 67),Z1850,(R Z3262 u128 128),(R Z541 u67 67)⟩,⟨(R u65 Z856 65),Z2243,Z3756,(R u65 Z856 65)⟩,⟨Z1182,Z2560,Z1182,Z1182⟩⟩,⟨⟨Z284,Z1581,(R u121 Z2937 121),Z284⟩,⟨(R Z646 u69 69),(R u101 Z1939 101),Z3382,(R Z646 u69 69)⟩,⟨(R u90 Z908 90),(R u37 Z2291 37),Z3862,(R u90 Z908 90)⟩,⟨(R u57 Z1251 57),Z2623,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u71 Z365 71),(R u64 Z1616 64),(R u57 Z3002 57),(R u71 Z365 71)⟩,⟨(R u71 Z733 71),(R u121 Z2109 121),Z3512,(R u71 Z733 71)⟩,⟨(R Z996 u28 28),Z2366,(R (R Z3995 u56 56) u120 120),(R Z996 u28 28)⟩,⟨(R Z1363 u28 28),Z2675,(R Z1363 u28 28),(R Z1363 u28 28)⟩⟩,⟨⟨Z455,(R Z1761 u97 97),(R Z3099 u128 128),Z455⟩,⟨Z788,Z2194,Z3645,Z788⟩,⟨Z1127,(R Z2485 u128 128),(R (R Z4149 u56 56) u120 120),Z1127⟩,⟨(R u92 Z1445 92),Z2748,(R u92 Z1445 92),(R u92 Z1445 92)⟩⟩⟩,⟨⟨⟨Z87,(R u90 Z1532 90),(R u57 Z2924 57),Z87⟩,⟨Z555,Z1870,(R u64 Z3270 64),Z555⟩,⟨Z868,Z2254,Z3783,Z868⟩,⟨Z1194,(R Z2567 u58 58),Z1194,Z1194⟩⟩,⟨⟨Z293,Z1588,(R u121 Z2941 121),Z293⟩,⟨Z675,Z2048,Z3388,Z675⟩,⟨Z922,(R u101 Z2313 101),Z3868,Z922⟩,⟨(R u121 (R u90 Z1271 90) 121),Z2643,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩⟩,⟨⟨(R u71 Z369 71),Z1724,(R u57 Z3015 57),(R u71 Z369 71)⟩,⟨(R u71 Z745 71),(R Z2140 u58 58),Z3572,(R u71 Z745 71)⟩,⟨Z1058,Z2382,(R (R Z4046 u56 56) u120 120),Z1058⟩,⟨(R u92 Z1372 92),Z2682,(R u92 Z1372 92),(R u92 Z1372 92)⟩⟩,⟨⟨(R u90 Z478 90),(R (R (R Z1787 u3 3) u33 33) u39 39),(R u121 Z3144 121),(R u90 Z478 90)⟩,⟨Z800,Z2219,Z3663,Z800⟩,⟨(R u7 Z1143 7),(R u57 Z2490 57),Z4159,(R u7 Z1143 7)⟩,⟨Z1494,(R u62 Z2770 62),Z1494,Z1494⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1499,(R (R Z2803 u120 120) u126 126),(R u65 Z22 65)⟩,⟨(R u90 Z486 90),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3211,(R u90 Z486 90)⟩,⟨(R u1 Z814 1),Z2227,Z3716,(R u1 Z814 1)⟩,⟨(R u71 Z1163 71),(R u121 Z2519 121),(R u71 Z1163 71),(R u71 Z1163 71)⟩⟩,⟨⟨Z161,(R Z1550 u126 126),(R u121 Z2930 121),Z161⟩,⟨(R Z572 u28 28),Z1905,Z3319,(R Z572 u28 28)⟩,⟨Z891,Z2261,Z3830,Z891⟩,⟨Z1220,Z2592,Z1220,Z1220⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1594,(R u121 Z2974 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z703,(R u57 Z2070 57),Z3439,Z703⟩,⟨(R Z964 u67 67),Z2329,Z3951,(R Z964 u67 67)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z2651,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩⟩,⟨⟨(R u65 Z424 65),Z1750,(R u121 Z3037 121),(R u65 Z424 65)⟩,⟨Z759,Z2166,Z3591,Z759⟩,⟨Z1098,(R Z2430 u103 103),Z4106,Z1098⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z2699 u120 120),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u62 Z1510 62),Z2843,(R u1 Z38 1)⟩,⟨Z499,Z1844,(R Z3259 u128 128),Z499⟩,⟨(R u65 Z843 65),Z2237,Z3724,(R u65 Z843 65)⟩,⟨(R u71 Z1172 71),(R u121 Z2532 121),(R u71 Z1172 71),(R u71 Z1172 71)⟩⟩,⟨⟨(R Z192 u67 67),Z1564,(R u121 Z2934 121),(R Z192 u67 67)⟩,⟨Z628,(R u101 Z1936 101),Z3330,Z628⟩,⟨(R u90 Z905 90),Z2269,Z3858,(R u90 Z905 90)⟩,⟨Z1235,Z2618,Z1235,Z1235⟩⟩,⟨⟨(R u7 Z343 7),Z1606,(R u121 (R u90 Z2981 90) 121),(R u7 Z343 7)⟩,⟨(R u7 Z720 7),(R u121 Z2100 121),Z3508,(R u7 Z720 7)⟩,⟨(R Z992 u28 28),(R u62 Z2348 62),Z3961,(R Z992 u28 28)⟩,⟨Z1355,Z2662,Z1355,Z1355⟩⟩,⟨⟨Z444,Z1755,Z3052,Z444⟩,⟨Z775,Z2170,Z3616,Z775⟩,⟨Z1121,Z2468,Z4142,Z1121⟩,⟨(R u92 (R u90 Z1435 90) 92),(R u101 Z2734 101),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u90 Z1527 90),(R u57 Z2921 57),(R u65 Z64 65)⟩,⟨Z546,Z1865,Z3263,Z546⟩,⟨Z859,Z2250,Z3763,Z859⟩,⟨Z1183,(R Z2562 u58 58),Z1183,Z1183⟩⟩,⟨⟨Z287,Z1582,(R u121 Z2938 121),Z287⟩,⟨(R Z647 u69 69),(R u101 Z1940 101),Z3384,(R Z647 u69 69)⟩,⟨(R u90 Z910 90),(R u101 Z2304 101),Z3863,(R u90 Z910 90)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z2626,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z1627 u28 28),(R u57 Z3003 57),(R u71 Z366 71)⟩,⟨(R u71 Z736 71),(R Z2112 u97 97),Z3515,(R u71 Z736 71)⟩,⟨Z1051,Z2368,(R (R Z4013 u56 56) u120 120),Z1051⟩,⟨(R Z1364 u28 28),Z2676,(R Z1364 u28 28),(R Z1364 u28 28)⟩⟩,⟨⟨Z458,(R Z1763 u97 97),(R u62 (R u57 Z3112 57) 62),Z458⟩,⟨Z791,Z2201,Z3651,Z791⟩,⟨Z1129,(R Z2486 u128 128),Z4150,Z1129⟩,⟨Z1469,Z2753,Z1469,Z1469⟩⟩⟩,⟨⟨⟨Z155,Z1534,(R u57 Z2926 57),Z155⟩,⟨Z557,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R u64 (R u62 Z3276 62) 64),Z557⟩,⟨Z876,Z2255,Z3784,Z876⟩,⟨Z1199,Z2588,Z1199,Z1199⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1589,(R u121 Z2942 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z685,Z2055,Z3390,Z685⟩,⟨Z926,(R u101 Z2317 101),Z3874,Z926⟩,⟨(R u121 Z1274 121),Z2644,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z386,Z1726,(R u121 Z3026 121),Z386⟩,⟨(R u71 Z746 71),(R Z2141 u58 58),Z3574,(R u71 Z746 71)⟩,⟨Z1060,(R Z2406 u39 39),Z4057,Z1060⟩,⟨Z1393,Z2687,Z1393,Z1393⟩⟩,⟨⟨(R u90 Z482 90),(R (R (R Z1788 u3 3) u33 33) u39 39),(R u121 Z3149 121),(R u90 Z482 90)⟩,⟨Z802,Z2220,Z3665,Z802⟩,⟨(R u7 Z1148 7),(R u57 Z2493 57),(R (R Z4162 u56 56) u120 120),(R u7 Z1148 7)⟩,⟨Z1495,(R u62 Z2771 62),Z1495,Z1495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1500,(R (R Z2805 u120 120) u126 126),(R u65 Z31 65)⟩,⟨Z488,Z1818,Z3231,Z488⟩,⟨(R u1 Z821 1),Z2231,Z3718,(R u1 Z821 1)⟩,⟨(R u71 Z1167 71),(R u121 Z2523 121),(R u71 Z1167 71),(R u71 Z1167 71)⟩⟩,⟨⟨Z185,Z1553,(R u121 Z2931 121),Z185⟩,⟨Z573,(R u37 Z1910 37),Z3321,Z573⟩,⟨(R u90 Z895 90),Z2263,Z3833,(R u90 Z895 90)⟩,⟨Z1222,Z2593,Z1222,Z1222⟩⟩,⟨⟨Z334,Z1595,(R u121 Z2975 121),Z334⟩,⟨Z704,(R u57 Z2074 57),Z3454,Z704⟩,⟨(R Z968 u67 67),(R u62 Z2335 62),Z3952,(R Z968 u67 67)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z2655,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩⟩,⟨⟨(R u65 Z431 65),Z1752,(R u121 Z3038 121),(R u65 Z431 65)⟩,⟨Z764,Z2167,Z3608,Z764⟩,⟨Z1102,Z2435,(R (R Z4110 u56 56) u120 120),Z1102⟩,⟨(R u92 (R u90 Z1431 90) 92),(R u37 Z2716 37),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u62 Z1515 62),Z2850,(R u1 Z43 1)⟩,⟨Z503,Z1846,(R Z3260 u128 128),Z503⟩,⟨(R u65 Z847 65),Z2238,Z3750,(R u65 Z847 65)⟩,⟨(R u71 Z1174 71),(R Z2537 u97 97),(R u71 Z1174 71),(R u71 Z1174 71)⟩⟩,⟨⟨Z261,Z1565,(R u121 Z2935 121),Z261⟩,⟨Z631,(R u101 Z1937 101),Z3335,Z631⟩,⟨Z906,Z2273,Z3859,Z906⟩,⟨(R u57 Z1248 57),Z2619,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u7 Z344 7),(R u64 Z1610 64),(R u121 (R u90 Z2982 90) 121),(R u7 Z344 7)⟩,⟨(R u7 Z722 7),(R u121 Z2102 121),Z3509,(R u7 Z722 7)⟩,⟨(R Z994 u28 28),Z2356,(R (R Z3976 u56 56) u120 120),(R Z994 u28 28)⟩,⟨Z1358,Z2663,Z1358,Z1358⟩⟩,⟨⟨Z451,Z1758,(R (R Z3076 u28 28) u58 58),Z451⟩,⟨Z776,Z2191,Z3620,Z776⟩,⟨Z1123,(R Z2482 u128 128),(R (R Z4143 u56 56) u120 120),Z1123⟩,⟨(R u92 (R u90 Z1436 90) 92),(R u101 Z2736 101),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1528,(R u57 Z2922 57),(R u65 Z70 65)⟩,⟨Z547,Z1866,(R u64 (R u62 Z3265 62) 64),Z547⟩,⟨Z864,Z2251,Z3775,Z864⟩,⟨Z1187,(R Z2563 u58 58),Z1187,Z1187⟩⟩,⟨⟨Z289,Z1583,(R u121 Z2939 121),Z289⟩,⟨(R Z651 u69 69),(R u101 Z1941 101),Z3385,(R Z651 u69 69)⟩,⟨Z917,(R u101 Z2310 101),Z3864,Z917⟩,⟨(R u121 (R u90 Z1268 90) 121),Z2641,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z1656 u128 128),(R u57 Z3013 57),(R u71 Z367 71)⟩,⟨(R u71 Z739 71),Z2117,Z3528,(R u71 Z739 71)⟩,⟨Z1054,Z2370,Z4014,Z1054⟩,⟨(R Z1365 u28 28),Z2677,(R Z1365 u28 28),(R Z1365 u28 28)⟩⟩,⟨⟨(R u90 Z472 90),Z1765,(R u121 Z3142 121),(R u90 Z472 90)⟩,⟨Z794,Z2217,Z3658,Z794⟩,⟨(R u7 Z1137 7),(R Z2487 u128 128),(R (R Z4154 u56 56) u120 120),(R u7 Z1137 7)⟩,⟨Z1470,(R u62 Z2758 62),Z1470,Z1470⟩⟩⟩,⟨⟨⟨Z157,(R u90 Z1537 90),(R u57 Z2927 57),Z157⟩,⟨(R Z569 u28 28),(R u101 Z1892 101),(R u64 (R u62 Z3277 62) 64),(R Z569 u28 28)⟩,⟨Z877,Z2257,Z3789,Z877⟩,⟨(R Z1206 u56 56),Z2589,(R Z1206 u56 56),(R Z1206 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),Z1590,(R u121 Z2943 121),(R u71 Z320 71)⟩,⟨Z700,(R (R Z2060 u103 103) u120 120),Z3432,Z700⟩,⟨Z947,(R u101 Z2320 101),Z3875,Z947⟩,⟨(R u121 Z1276 121),Z2645,(R u121 Z1276 121),(R u121 Z1276 121)⟩⟩,⟨⟨(R u65 Z415 65),Z1727,(R u121 Z3027 121),(R u65 Z415 65)⟩,⟨(R u71 Z748 71),(R Z2143 u58 58),Z3577,(R u71 Z748 71)⟩,⟨(R Z1072 u69 69),Z2411,(R (R Z4061 u56 56) u120 120),(R Z1072 u69 69)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z2693,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩⟩,⟨⟨(R u90 Z483 90),Z1799,(R u121 Z3150 121),(R u90 Z483 90)⟩,⟨Z804,Z2221,Z3707,Z804⟩,⟨(R u7 Z1149 7),(R u57 Z2497 57),(R (R Z4164 u56 56) u120 120),(R u7 Z1149 7)⟩,⟨Z1496,Z2786,Z1496,Z1496⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2471198 ok2471198)
