import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195139) (lf 155653) (lf 155653)) (node (lf 106113677910173) (lf 13893009460) (lf 106113677910173) (lf 106113677910173)) (lf 106115557187765) (lf 123710025162911)) (node (node (lf 7379454313395251101828) (lf 3309867) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8486285992611741450374) (lf 15302557780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1646665) (lf 1621357445551554600)) (node (node (lf 29139004465157) (lf 3539287) (lf 29139004465157) (lf 29139004465157)) (lf 8707655931444491223180) (lf 101553901350691461298487312) (lf 140203907735787)) (node (node (lf 1269787) (lf 10200743943) (lf 1269787) (lf 1269787)) (lf 11363464594523139899412) (lf 136903762043033) (lf 17249018041))) (node (node (node (lf 4630585349) (lf 3178765) (lf 4630585349) (lf 4630585349)) (node (lf 2885984291) (lf 15302311990) (lf 2885984291) (lf 2885984291)) (lf 69823216672799) (lf 106390194929471084095471648)) (node (node (lf 918820095555379332) (lf 3408183) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 89464347826477860678565896) (lf 16644833376) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 8560262138234951729288) (lf 136905372803273)) (node (node (lf 1237015) (lf 3309923) (lf 1237015) (lf 1237015)) (lf 16040468655) (lf 5704933395) (lf 70926084186161)) (node (node (lf 981886983818403986) (lf 2031751) (lf 981886983818403986) (lf 981886983818403986)) (lf 12349530262) (lf 6241869851) (lf 8255266875))) (node (node (node (lf 188423) (lf 3408153) (lf 188423) (lf 188423)) (node (lf 29140078338053) (lf 2031808) (lf 29140078338053) (lf 29140078338053)) (lf 1153027619828400288) (lf 9445746396616225063072)) (node (node (lf 5436088337) (lf 3195205) (lf 5436088337) (lf 5436088337)) (lf 1400875) (lf 6241755205) (lf 1941613)) (node (node (lf 118208171548823) (lf 3309935) (lf 118208171548823) (lf 118208171548823)) (lf 106114751783085) (lf 103367511432038939215151126) (lf 9445818464107209818288)) (node (node (lf 8117414157133615939724) (lf 16644243480) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614297241) (lf 68725987057741) (lf 141304358887647))) (node (node (node (lf 40134926082057) (lf 3211553) (lf 40134926082057) (lf 40134926082057)) (node (lf 56628003282983) (lf 117661166649416) (lf 56628003282983) (lf 56628003282983)) (lf 125907571875973) (lf 131407277777095)) (node (node (lf 82814444134824463330082835) (lf 3293515) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 26941055131685) (lf 663631) (lf 139104127590605)) (node (node (lf 84628054252196339615170568) (lf 3391869) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 3691421747) (lf 48934106603545) (lf 2040021)) (node (node (lf 10671579287) (lf 100066832859176) (lf 10671579287) (lf 10671579287)) (lf 12617998506) (lf 9298167940976408625308) (lf 141304358969537)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 88521223381137) (lf 15302295604) (lf 88521223381137) (lf 88521223381137)) (lf 103916399599773) (lf 140202699612319)) (node (node (lf 24740957888517) (lf 3457325) (lf 24740957888517) (lf 24740957888517)) (node (lf 31338833174565) (lf 138552693194836) (lf 31338833174565) (lf 31338833174565)) (lf 48933703852103) (lf 128108608659625)) (node (node (lf 99516071190675) (lf 3277151) (lf 99516071190675) (lf 99516071190675)) (lf 1433647) (lf 123709085556881) (lf 140203773485287)) (node (node (lf 10404368998033204142098) (lf 12214919222) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772698647) (lf 136903762026649) (lf 141303956185305))) (node (node (node (lf 4630683653) (lf 3211535) (lf 4630683653) (lf 4630683653)) (node (lf 87650737709102135901454371) (lf 138550679928886) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 106115557171377) (lf 123710025212065)) (node (node (lf 1433745) (lf 3522871) (lf 1433745) (lf 1433745)) (node (lf 97318121824393) (lf 16107995248) (lf 97318121824393) (lf 97318121824393)) (lf 12175328519692063703106) (lf 9150666052579048063176)) (node (node (lf 47830836387863) (lf 3424615) (lf 47830836387863) (lf 47830836387863)) (lf 1071953480082866342) (lf 1744981) (lf 111225898279995991998988336)) (node (node (lf 33537319477269) (lf 85772107743256) (lf 33537319477269) (lf 33537319477269)) (lf 1515577) (lf 14832853147) (lf 14020102025499227553852))) (node (node (node (lf 1237127) (lf 3522841) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 14227767363) (lf 125905692565667) (lf 125905692565667)) (lf 680003) (lf 15906709733)) (node (node (lf 10805715081) (lf 3211591) (lf 10805715081) (lf 10805715081)) (lf 10994736874783114616866) (lf 6241755149) (lf 68727060930637)) (node (node (lf 118209782145171) (lf 3457393) (lf 118209782145171) (lf 118209782145171)) (lf 132504104607919) (lf 122610110881943) (lf 974947)) (node (node (lf 4228128799) (lf 100066027552796) (lf 4228128799) (lf 4228128799)) (lf 106115288604825) (lf 68725718556701) (lf 140754603065566))) (node (node (node (lf 84122371432581) (lf 3359011) (lf 84122371432581) (lf 84122371432581)) (node (lf 88859811084653856798556166) (lf 14362992726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7822338331541218279556) (lf 130857454854342)) (node (node (lf 84672462880915) (lf 3293521) (lf 84672462880915) (lf 84672462880915)) (lf 90673421238059478307651620) (lf 1712335) (lf 1957999)) (node (node (lf 101715094462613) (lf 3506557) (lf 101715094462613) (lf 101715094462613)) (lf 3959873587) (lf 53332287332425) (lf 2072757)) (node (node (lf 1318945) (lf 15302197288) (lf 1318945) (lf 1318945)) (lf 12550750362) (lf 69825498701911) (lf 141304224751857)))) (node (node (node (node (lf 1335431) (lf 3449251) (lf 1335431) (lf 1335431)) (node (lf 123708011454621) (lf 138550545711156) (lf 123708011454621) (lf 123708011454621)) (lf 139101174472861) (lf 9371950412022486253726)) (node (node (lf 9887797121270329483268) (lf 3309873) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 57728185999399) (lf 126458199326806) (lf 57728185999399) (lf 57728185999399)) (lf 99135754527523827993837576) (lf 136904835915977)) (node (node (lf 117108525703317) (lf 3408225) (lf 117108525703317) (lf 117108525703317)) (lf 3154468903) (lf 132505178546321) (lf 9372022478413690945710)) (node (node (lf 120407194837147) (lf 14362001415) (lf 120407194837147) (lf 120407194837147)) (lf 93696104730989123407855654) (lf 136903761928345) (lf 1153058409375531192))) (node (node (node (lf 11074084997) (lf 3326223) (lf 11074084997) (lf 11074084997)) (node (lf 93469629776035) (lf 1597632) (lf 93469629776035) (lf 93469629776035)) (lf 106115288670369) (lf 141302345474265)) (node (node (lf 1187857) (lf 3440955) (lf 1187857) (lf 1187857)) (node (lf 97318121808009) (lf 16644882534) (lf 97318121808009) (lf 97318121808009)) (lf 1925325) (lf 7315742763)) (node (node (lf 47832447049751) (lf 3178857) (lf 47832447049751) (lf 47832447049751)) (lf 62125695688745) (lf 12544200348022960848916) (lf 132507192107185)) (node (node (lf 85837127663781805736230924) (lf 12886147096) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 31339638497305) (lf 53332555817045) (lf 14020102025498287898684))) (node (node (node (lf 22541129293829) (lf 3277083) (lf 22541129293829) (lf 22541129293829)) (node (lf 125905692565637) (lf 1867843) (lf 125905692565637) (lf 125905692565637)) (lf 1613893) (lf 57731273482311)) (node (node (lf 14027071633) (lf 3408201) (lf 14027071633) (lf 14027071633)) (lf 102815948431523) (lf 14832771277) (lf 13429734148749316948012)) (node (node (lf 7896026205551422750854) (lf 3359091) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766673) (lf 999917878962077846) (lf 1007699)) (node (node (lf 6375596059) (lf 117658213859356) (lf 6375596059) (lf 6375596059)) (lf 7084382990303170461848) (lf 123709890977949) (lf 70927023841377))) (node (node (node (lf 110511187370117) (lf 3309863) (lf 110511187370117) (lf 110511187370117)) (node (lf 127004935774371) (lf 16107823216) (lf 127004935774371) (lf 127004935774371)) (lf 56630687899719) (lf 130857387475110)) (node (node (lf 46730922074131) (lf 3424597) (lf 46730922074131) (lf 46730922074131)) (lf 97318390292645) (lf 1712209) (lf 62129856897071)) (node (node (lf 119307280507017) (lf 3408255) (lf 119307280507017) (lf 119307280507017)) (lf 3959840787) (lf 123709622509781) (lf 8523800679)) (node (node (lf 18143888220177) (lf 117659287601196) (lf 18143888220177) (lf 18143888220177)) (lf 68723570860085) (lf 69825364418591) (lf 141304224555201)))) (node (node (node (node (lf 873787397950718084) (lf 3514795) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123708011454609) (lf 13893025846) (lf 123708011454609) (lf 123708011454609)) (lf 69823216705591) (lf 53332555735073)) (node (node (lf 112710479126669) (lf 3473717) (lf 112710479126669) (lf 112710479126669)) (node (lf 89464347826477860678582308) (lf 139652339056726) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 119311039013001) (lf 132506789388489)) (node (node (lf 7822230220957885309074) (lf 3539297) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 7449468967) (lf 8855378520966094717072) (lf 62129856946225)) (node (node (lf 120407194820755) (lf 1867911) (lf 120407194820755) (lf 120407194820755)) (lf 93696104730988573316399126) (lf 9150562459341049888920) (lf 8389615675))) (node (node (node (lf 11074183301) (lf 3227927) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338083) (lf 15033958496) (lf 29140078338083) (lf 29140078338083)) (lf 869298094524989600) (lf 8302034753247350751392)) (node (node (lf 2214731785) (lf 3309887) (lf 2214731785) (lf 2214731785)) (node (lf 8560081976655523119240) (lf 138554572243056) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 1053962173398220994) (lf 16040960235)) (node (node (lf 87421443301523) (lf 3309933) (lf 87421443301523) (lf 87421443301523)) (lf 62125695639569) (lf 52232775721031) (lf 132506789224625)) (node (node (lf 121508719730837) (lf 123155503644696) (lf 121508719730837) (lf 121508719730837)) (lf 106115288719513) (lf 68725718605853) (lf 115457138711704186634747998))) (node (node (node (lf 40134925950981) (lf 3490077) (lf 40134925950981) (lf 40134925950981)) (node (lf 1368103) (lf 2031811) (lf 1368103) (lf 1368103)) (lf 11953868503918561476612) (lf 108203214782563847118798886)) (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (lf 129205167022243) (lf 13758931085) (lf 132507057823949)) (node (node (lf 31338296188951) (lf 3449251) (lf 31338296188951) (lf 31338296188951)) (lf 132504104607913) (lf 122060220711062) (lf 679987)) (node (node (lf 86441664369572614550798358) (lf 16644276252) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 94905178124558541550665754) (lf 123709890863261) (lf 141304359002361))) (node (node (node (lf 110512261177481) (lf 3424553) (lf 110512261177481) (lf 110512261177481)) (node (lf 127005338427555) (lf 17046683727) (lf 127005338427555) (lf 127005338427555)) (lf 127008023060679) (lf 57731273269289)) (node (node (lf 46731190542357) (lf 3408215) (lf 46731190542357) (lf 46731190542357)) (lf 130303739125901) (lf 53331750363153) (lf 110620845065368920025317422)) (node (node (lf 7969714099905612644488) (lf 3539327) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 33538661720085) (lf 136904298930391) (lf 7986798647)) (node (node (lf 10625473221738958618640) (lf 138550008840236) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 33538661785629) (lf 123710025195735) (lf 141303419248833))))) (node (node (node (node (node (lf 286725) (lf 3227907) (lf 286725) (lf 286725)) (node (lf 106113677910169) (lf 116560312827956) (lf 106113677910169) (lf 106113677910169)) (lf 106115557187757) (lf 140202833862815)) (node (node (lf 7379454317793297612932) (lf 3326251) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8486322021408760414342) (lf 126458065109076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 44535120453701) (lf 132506789404901)) (node (node (lf 46732801187861) (lf 3277149) (lf 46732801187861) (lf 46732801187861)) (lf 8707709976289488486540) (lf 123709085556937) (lf 140203907735783)) (node (node (lf 32437673631771) (lf 12080021511) (lf 32437673631771) (lf 32437673631771)) (lf 11363464596172608667668) (lf 123709622493337) (lf 16712016089))) (node (node (node (lf 1409392645) (lf 3195149) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 126456051843126) (lf 2886000675) (lf 2886000675)) (lf 11732412989545260630046) (lf 106390194929471083827036192)) (node (node (lf 385041) (lf 3424567) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 138553498501216) (lf 97318121824421) (lf 97318121824421)) (lf 8560262142083443769480) (lf 136905372803241)) (node (node (lf 30238247673875) (lf 3342691) (lf 30238247673875) (lf 30238247673875)) (lf 11745452199) (lf 6107619411) (lf 62129722499121)) (node (node (lf 981886983952621714) (lf 16912539772) (lf 981886983952621714) (lf 981886983952621714)) (lf 101167352037526) (lf 6376087635) (lf 8255135803))) (node (node (node (lf 319495) (lf 3424537) (lf 319495) (lf 319495)) (node (lf 10773096719422698307588) (lf 16913006716) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9445602263833815416992) (lf 7181492323)) (node (node (lf 9731940489) (lf 3227973) (lf 9731940489) (lf 9731940489)) (lf 32438747504683) (lf 7315497029) (lf 68727060930667)) (node (node (lf 118209782161559) (lf 3375473) (lf 118209782161559) (lf 118209782161559)) (lf 132503030849709) (lf 103367511405016791359471638) (lf 9445818464106941382832)) (node (node (lf 8117414157133615890572) (lf 138548666662936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 106115288703145) (lf 68725987057693) (lf 140754603065566))) (node (node (node (lf 79790579942186610048679940) (lf 3244321) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 56628540153895) (lf 15302459464) (lf 56628540153895) (lf 56628540153895)) (lf 125907840311429) (lf 131407277777063)) (node (node (lf 10134659219) (lf 3342667) (lf 10134659219) (lf 10134659219)) (lf 59926672416811) (lf 647239) (lf 130307497500845)) (node (node (lf 84628054252200188107210760) (lf 3416479) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 3959857203) (lf 53332287348809) (lf 2039989)) (node (node (lf 14966579355) (lf 12886278184) (lf 14966579355) (lf 14966579355)) (lf 12617998490) (lf 1826911) (lf 141304358904033)))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 1335429) (lf 1335429)) (node (lf 106113677893785) (lf 126455917625396) (lf 106113677893785) (lf 106113677893785)) (lf 106115557138605) (lf 140202699579551)) (node (node (lf 42333143932933) (lf 3522861) (lf 42333143932933) (lf 42333143932933)) (node (lf 22542605918217) (lf 139652204838996) (lf 22542605918217) (lf 22542605918217)) (lf 57729259970569) (lf 136905372803303)) (node (node (lf 117108257235091) (lf 3318163) (lf 117108257235091) (lf 117108257235091)) (lf 3288719399) (lf 132505178579089) (lf 140203773452463)) (node (node (lf 10404369013426501148690) (lf 1572999) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 34638307680295) (lf 136904298930377) (lf 141303956185273))) (node (node (node (lf 4630814725) (lf 3244303) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 139650191573046) (lf 11208532131) (lf 11208532131)) (lf 106115557171361) (lf 123710025179297)) (node (node (lf 1433735) (lf 3227961) (lf 1433735) (lf 1433735)) (node (lf 128104984289447) (lf 2031844) (lf 128104984289447) (lf 128104984289447)) (lf 1695949) (lf 8855486620552901755048)) (node (node (lf 47832447000599) (lf 3457383) (lf 47832447000599) (lf 47832447000599)) (lf 1450033) (lf 12544200349672429731908) (lf 111225898279995991730552880)) (node (node (lf 51131384569877) (lf 92369177608216) (lf 51131384569877) (lf 51131384569877)) (lf 31339772813353) (lf 14967070875) (lf 14020102025499227422780))) (node (node (node (lf 1368199) (lf 3162395) (lf 1368199) (lf 1368199)) (node (lf 95119098552453) (lf 14228676692) (lf 95119098552453) (lf 95119098552453)) (lf 811075) (lf 1062977070777794724)) (node (node (lf 11879456905) (lf 3227975) (lf 11879456905) (lf 11879456905)) (lf 10994736881380318601250) (lf 7315496973) (lf 68727060930605)) (node (node (lf 118209782210711) (lf 3482023) (lf 118209782210711) (lf 118209782210711)) (lf 106114751766697) (lf 119311441649815) (lf 974931)) (node (node (lf 6375612447) (lf 102265050841116) (lf 6375612447) (lf 6375612447)) (lf 136902151184553) (lf 68725718491165) (lf 17114710238))) (node (node (node (lf 92918464454789) (lf 3178789) (lf 92918464454789) (lf 92918464454789)) (node (lf 88859811120685952352403462) (lf 15034081376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412634141899923931268) (lf 130857454854310)) (node (node (lf 1220629) (lf 3227987) (lf 1220629) (lf 1220629)) (lf 90673421238059478307651596) (lf 1695943) (lf 62129856929895)) (node (node (lf 119307280507029) (lf 3539325) (lf 119307280507029) (lf 119307280507029)) (lf 3691405347) (lf 53332287332377) (lf 1876181)) (node (node (lf 18144022470681) (lf 16644374568) (lf 18144022470681) (lf 18144022470681)) (lf 1548349) (lf 53332690001951) (lf 141304224751841)))) (node (node (node (node (lf 1335443) (lf 3457285) (lf 1335443) (lf 1335443)) (node (lf 106113677861009) (lf 139650057355316) (lf 106113677861009) (lf 106113677861009)) (lf 9298010295745849426076) (lf 1843297)) (node (node (lf 86321394720901) (lf 3375413) (lf 86321394720901) (lf 86321394720901)) (node (lf 57727112241161) (lf 131955757547606) (lf 57727112241161) (lf 57727112241161)) (lf 99135754527527676485877768) (lf 136904835915945)) (node (node (lf 99516071190661) (lf 3440993) (lf 99516071190661) (lf 99516071190661)) (lf 4228243499) (lf 132506252353681) (lf 1974385)) (node (node (lf 102814874558611) (lf 14362402902) (lf 102814874558611) (lf 102814874558611)) (lf 93696104730989123407855638) (lf 9150593986187843240136) (lf 8523849851))) (node (node (node (lf 13221568645) (lf 3490067) (lf 13221568645) (lf 13221568645)) (node (lf 1351717) (lf 1695936) (lf 1351717) (lf 1351717)) (lf 141300197695665) (lf 123709890896033)) (node (node (lf 1140957193) (lf 3506491) (lf 1140957193) (lf 1140957193)) (node (lf 128104984289417) (lf 138553901154406) (lf 128104984289417) (lf 128104984289417)) (lf 1794243) (lf 7449960491)) (node (node (lf 84022336846697872777953286) (lf 3211625) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 26941055115281) (lf 12544200349672429617172) (lf 132507192074417)) (node (node (lf 88521223397517) (lf 10201096216) (lf 88521223397517) (lf 88521223397517)) (lf 1405154423445291048) (lf 68725987057755) (lf 2089087))) (node (node (node (lf 40133315338245) (lf 3293467) (lf 40133315338245) (lf 40133315338245)) (node (lf 8412526040113757855906) (lf 1867971) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 46734412161093) (lf 61029942616103)) (node (node (lf 14027202705) (lf 3424585) (lf 14027202705) (lf 14027202705)) (lf 129204227498147) (lf 15906513101) (lf 132507057873125)) (node (node (lf 1253401) (lf 3391859) (lf 1253401) (lf 1253401)) (lf 132504104607917) (lf 122060287959190) (lf 1007667)) (node (node (lf 4228112407) (lf 123155772080156) (lf 4228112407) (lf 4228112407)) (lf 9150418326558640242840) (lf 123709890928845) (lf 70927023743073))) (node (node (node (lf 110512261111941) (lf 3326247) (lf 110512261111941) (lf 110512261111941)) (node (lf 100617059377319) (lf 2031695) (lf 100617059377319) (lf 100617059377319)) (lf 98530627489893313900199942) (lf 1908841)) (node (node (lf 29139004465171) (lf 3490133) (lf 29139004465171) (lf 29139004465171)) (lf 97318390292621) (lf 62127843418185) (lf 69826572574767)) (node (node (lf 119309428007063) (lf 3441023) (lf 119309428007063) (lf 119309428007063)) (lf 1482805) (lf 136903762043093) (lf 8523800663)) (node (node (lf 53328528777241) (lf 15302230060) (lf 53328528777241) (lf 53328528777241)) (lf 33539064438813) (lf 105784551419033653416149022) (lf 141303956250849)))) (node (node (node (node (lf 1089541) (lf 3547567) (lf 1089541) (lf 1089541)) (node (lf 8264866511433774596240) (lf 116560447045686) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 69823216705583) (lf 106390194929471084095537232)) (node (node (lf 95118293049477) (lf 3506485) (lf 95118293049477) (lf 95118293049477)) (node (lf 89464347790445215167578120) (lf 15302656096) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 8560262142083443769540) (lf 132506789388457)) (node (node (lf 7822230218758660702340) (lf 3195235) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 7449600047) (lf 8855446076609906966672) (lf 62129856716849)) (node (node (lf 120409073901723) (lf 15435874311) (lf 120409073901723) (lf 120409073901723)) (lf 101717107859607) (lf 9150593986187708924056) (lf 8523833451))) (node (node (node (lf 13221798021) (lf 3277079) (lf 13221798021) (lf 13221798021)) (node (lf 29140078370853) (lf 1867968) (lf 29140078370853) (lf 29140078370853)) (lf 1153027620096901296) (lf 9445746397716005191840)) (node (node (lf 3288473609) (lf 3350935) (lf 3288473609) (lf 3288473609)) (node (lf 8560118005452542083208) (lf 16913465468) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1679437) (lf 15906726059)) (node (node (lf 100615582834835) (lf 3211631) (lf 100615582834835) (lf 100615582834835)) (lf 11216124826914795126800) (lf 48934106488855) (lf 9445818464107210014928)) (node (node (lf 6936696433977169445004) (lf 15302066200) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 136902151184567) (lf 53332555767885) (lf 115457138711704186634747966))) (node (node (node (lf 22541666230281) (lf 3522845) (lf 22541666230281) (lf 22541666230281)) (node (lf 30239321546787) (lf 16913031292) (lf 30239321546787) (lf 30239321546787)) (lf 125907840344261) (lf 108203214755541699262988326)) (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (lf 1053937981860438178) (lf 15906611405) (lf 132507057823917)) (node (node (lf 31338296188949) (lf 3187075) (lf 31338296188949) (lf 31338296188949)) (lf 132503030800529) (lf 1777753) (lf 13651140118577370775602)) (node (node (lf 10805829787) (lf 138548935098396) (lf 10805829787) (lf 10805829787)) (lf 94905178115550791936065562) (lf 9298167940976811344076) (lf 141304359002305))) (node (node (node (lf 110512261243017) (lf 3457321) (lf 110512261243017) (lf 110512261243017)) (node (lf 127005875298467) (lf 17047347326) (lf 127005875298467) (lf 127005875298467)) (lf 7896134315035445444742) (lf 62129453998121)) (node (node (lf 29138736029701) (lf 3424599) (lf 29138736029701) (lf 29138736029701)) (lf 130304812884133) (lf 62127843385361) (lf 110621361578709332567638062)) (node (node (lf 7969822190145161576596) (lf 3211649) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 11363464596172608782372) (lf 123709622509721) (lf 7986667575)) (node (node (lf 10625756950164884652048) (lf 100067638165556) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 68723570810925) (lf 140202833862875) (lf 9482770506747171700960))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3252619) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 123705863954585) (lf 117659824472116) (lf 123705863954585) (lf 123705863954585)) (lf 106115557187741) (lf 140202699612375)) (node (node (lf 1155085) (lf 3375405) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 131955623329876) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729259987013) (lf 136904835916005)) (node (node (lf 46732801122309) (lf 3211615) (lf 46732801122309) (lf 46732801122309)) (lf 8707709974640019669132) (lf 132505178579145) (lf 132507192058031)) (node (node (lf 32437539397651) (lf 12080701492) (lf 32437539397651) (lf 32437539397651)) (lf 1499191) (lf 136903762026697) (lf 16712016057))) (node (node (node (lf 4630618117) (lf 3244301) (lf 4630618117) (lf 4630618117)) (node (lf 6644097059) (lf 131953610063926) (lf 6644097059) (lf 6644097059)) (lf 11732696719070832476190) (lf 106390194929469984315408416)) (node (node (lf 9961593105864873607174) (lf 3473719) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 92919941079177) (lf 139653010145376) (lf 92919941079177) (lf 92919941079177)) (lf 8560262142083443753096) (lf 132506789159081)) (node (node (lf 47830433718291) (lf 3359079) (lf 47830433718291) (lf 47830433718291)) (lf 16040452267) (lf 5839151123) (lf 111225898279995991999184976)) (node (node (lf 1286173) (lf 17046683655) (lf 1286173) (lf 1286173)) (lf 101167352037526) (lf 6376087579) (lf 2072701))) (node (node (node (lf 581639) (lf 3473689) (lf 581639) (lf 581639)) (node (lf 95119098552483) (lf 17047224446) (lf 95119098552483) (lf 95119098552483)) (lf 565315) (lf 6913024035)) (node (node (lf 10805715085) (lf 3342661) (lf 10805715085) (lf 10805715085)) (lf 32438613270563) (lf 5167947789) (lf 62129722712109)) (node (node (lf 100615985488019) (lf 3408241) (lf 100615985488019) (lf 100615985488019)) (lf 106114751783081) (lf 103367511432038939215052822) (lf 9445818463007429755056)) (node (node (lf 1302559) (lf 139648178307096) (lf 1302559) (lf 1302559)) (lf 106115288703129) (lf 68725718556749) (lf 17181958382))) (node (node (node (lf 79791760533807327459983364) (lf 3277089) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 56628540137507) (lf 16644636744) (lf 56628540137507) (lf 56628540137507)) (lf 125908377182341) (lf 128108608413863)) (node (node (lf 10403094675) (lf 3440973) (lf 10403094675) (lf 10403094675)) (lf 59926672416781) (lf 778319) (lf 9298240007368015970476)) (node (node (lf 84628054252200188107194376) (lf 3441021) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 3557187619) (lf 53332287348761) (lf 2072805)) (node (node (lf 14966579351) (lf 116559507521576) (lf 14966579351) (lf 14966579351)) (lf 103366643761306) (lf 53332690034775) (lf 141304358904001)))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1597573) (lf 1597573)) (node (lf 123705863938201) (lf 131953475846196) (lf 123705863938201) (lf 123705863938201)) (lf 106115557138589) (lf 8265145767599913156766)) (node (node (lf 42334217805837) (lf 3211569) (lf 42334217805837) (lf 42334217805837)) (node (lf 57727112241189) (lf 123159664394326) (lf 57727112241189) (lf 57727112241189)) (lf 99135754527527676485877828) (lf 132506789404873)) (node (node (lf 117108525670547) (lf 3342687) (lf 117108525670547) (lf 117108525670547)) (lf 4228259887) (lf 132506252353737) (lf 8855513644349823500462)) (node (node (lf 87421711769747) (lf 13422878792) (lf 87421711769747) (lf 87421711769747)) (lf 34638307581975) (lf 123709622395033) (lf 141303956054201))) (node (node (node (lf 78582687194285503361908741) (lf 3260687) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 11476967587) (lf 15302344762) (lf 11476967587) (lf 11476967587)) (lf 141300197728441) (lf 141302345490641)) (node (node (lf 1433759) (lf 3359035) (lf 1433759) (lf 1433759)) (node (lf 101716168335497) (lf 16913301628) (lf 101716168335497) (lf 101716168335497)) (lf 1679555) (lf 9150666052579047833768)) (node (node (lf 30238650327059) (lf 3506535) (lf 30238650327059) (lf 30238650327059)) (lf 26941189365801) (lf 12544200349672429731860) (lf 111225898279994892218925104)) (node (node (lf 85837127663781805736280084) (lf 98966247473176) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 31339772813337) (lf 122060556427418) (lf 114852675792889672121417788))) (node (node (node (lf 1630343) (lf 3195163) (lf 1630343) (lf 1630343)) (node (lf 125905692598437) (lf 14362894422) (lf 125905692598437) (lf 125905692598437)) (lf 1614019) (lf 1892455)) (node (node (lf 14026940553) (lf 3342663) (lf 14026940553) (lf 14026940553)) (lf 96218878664867) (lf 100344827939109294114897932) (lf 62129722466349)) (node (node (lf 6715326495144419672198) (lf 3506545) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 97318390276241) (lf 122609976533143) (lf 974899)) (node (node (lf 2080595991) (lf 12886179868) (lf 2080595991) (lf 2080595991)) (lf 136902151184537) (lf 105180088500219139439820828) (lf 2105473))) (node (node (node (lf 110510650499205) (lf 3162407) (lf 110510650499205) (lf 110510650499205)) (node (lf 96218610196643) (lf 1867855) (lf 96218610196643) (lf 96218610196643)) (lf 8412670172895966150788) (lf 1071984270166769830)) (node (node (lf 15944596496403) (lf 3375445) (lf 15944596496403) (lf 15944596496403)) (lf 90673421238057828838834188) (lf 1827023) (lf 69826572574827)) (node (node (lf 119307817394327) (lf 3359103) (lf 119307817394327) (lf 119307817394327)) (lf 3691405331) (lf 48933972287513) (lf 1876149)) (node (node (lf 53328528793629) (lf 139649252048936) (lf 53328528793629) (lf 53328528793629)) (lf 33539064504365) (lf 69825498701855) (lf 141304224751809)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 123705863905425) (lf 102266795671606) (lf 123705863905425) (lf 123705863905425)) (lf 34638576148527) (lf 53332690051105)) (node (node (lf 95117487743109) (lf 3391797) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339370061861) (lf 16644751446) (lf 31339370061861) (lf 31339370061861)) (lf 99135754527527676485861384) (lf 128108608430249)) (node (node (lf 117108257235077) (lf 3490145) (lf 117108257235077) (lf 117108257235077)) (lf 7449468971) (lf 8855446076609906966728) (lf 70926084202605)) (node (node (lf 120409073885339) (lf 15033491552) (lf 120409073885339) (lf 120409073885339)) (lf 93696104703966975552176150) (lf 8265118743802991411352) (lf 8389615723))) (node (node (node (lf 10000375941) (lf 3522835) (lf 10000375941) (lf 10000375941)) (node (lf 24741763391523) (lf 14228652116) (lf 24741763391523) (lf 24741763391523)) (lf 141300197695649) (lf 123709622460577)) (node (node (lf 2214731789) (lf 3244351) (lf 2214731789) (lf 2214731789)) (node (lf 6789194545579406164104) (lf 139653412798566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1925315) (lf 7181459499)) (node (node (lf 84023517438318590189256710) (lf 3441003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62125695672361) (lf 990910679573102740) (lf 132507057660081)) (node (node (lf 121506840682651) (lf 116558433779736) (lf 121506840682651) (lf 121506840682651)) (lf 106115288719541) (lf 68725718605909) (lf 70927023792191))) (node (node (node (lf 22541666164741) (lf 3326235) (lf 22541666164741) (lf 22541666164741)) (node (lf 8412526040113556504708) (lf 16107724912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734143692805) (lf 56631493189671)) (node (node (lf 7674638256168252833928) (lf 3457353) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 129205167038635) (lf 14832738501) (lf 132507057873069)) (node (node (lf 18143619768341) (lf 3424627) (lf 18143619768341) (lf 18143619768341)) (lf 132503030833297) (lf 118761685827734) (lf 811091)) (node (node (lf 6375596055) (lf 15302098972) (lf 6375596055) (lf 6375596055)) (lf 1531963) (lf 139103322218709) (lf 70926889525345))) (node (node (node (lf 92919001391241) (lf 3375401) (lf 92919001391241) (lf 92919001391241)) (node (lf 127005338443943) (lf 2031823) (lf 127005338443943) (lf 127005338443943)) (lf 98531217785703672605851654) (lf 62129454243913)) (node (node (lf 46732801122323) (lf 3539285) (lf 46732801122323) (lf 46732801122323)) (lf 103915460059301) (lf 62128917192781) (lf 69826438324327)) (node (node (lf 119309428007061) (lf 3473791) (lf 119309428007061) (lf 119309428007061)) (lf 33538930286629) (lf 119311441764505) (lf 8523800631)) (node (node (lf 53328528777233) (lf 126455380754476) (lf 53328528777233) (lf 53328528777233)) (lf 68723570860077) (lf 105785658228184424664121374) (lf 141303956250817)))) (node (node (node (node (lf 872488965) (lf 3178761) (lf 872488965) (lf 872488965)) (node (lf 1335331) (lf 117659958689846) (lf 1335331) (lf 1335331)) (lf 69823216705567) (lf 106389051217826615441096736)) (node (node (lf 112710479093893) (lf 3522869) (lf 112710479093893) (lf 112710479093893)) (node (lf 89464347826474012186542088) (lf 126458870415456) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 7969930299079227113608) (lf 136904835899593)) (node (node (lf 7822230220957683957892) (lf 3228003) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702699) (lf 5839167571) (lf 70926084186217)) (node (node (lf 120409073868947) (lf 16107233392) (lf 120409073868947) (lf 120409073868947)) (lf 101167352037526) (lf 1794139) (lf 8523833435))) (node (node (node (lf 7231862348606289805445) (lf 3326231) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 24741763391493) (lf 15436611686) (lf 24741763391493) (lf 24741763391493)) (lf 1153027620096901280) (lf 9445746397716005126304)) (node (node (lf 5435957257) (lf 3547567) (lf 5435957257) (lf 5435957257)) (node (lf 8560118009301034123400) (lf 17047683198) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 5436448837) (lf 16040943787)) (node (node (lf 118207768879251) (lf 3244399) (lf 118207768879251) (lf 118207768879251)) (lf 11216124826914660876304) (lf 52232641470487) (lf 9445818464107210014896)) (node (node (lf 8117288054694580748428) (lf 126454038577176) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 101717107875993) (lf 68725987057749) (lf 115457138711704186634616894))) (node (node (node (lf 40133852274697) (lf 3522847) (lf 40133852274697) (lf 40133852274697)) (node (lf 56627600613411) (lf 17046683715) (lf 56627600613411) (lf 56627600613411)) (lf 112713432342661) (lf 108203214782563847118569510)) (node (node (lf 1812127763) (lf 3244363) (lf 1812127763) (lf 1812127763)) (lf 1053944579064422562) (lf 14832738445) (lf 139104396091565)) (node (node (lf 84628054144109948558278664) (lf 3219847) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 132504104607889) (lf 53332287348821) (lf 2072825)) (node (node (lf 10805829783) (lf 139648446742556) (lf 10805829783) (lf 10805829783)) (lf 94905178124557991190806554) (lf 9298167940976811344028) (lf 141304358969585))) (node (node (node (lf 6198790635083801870468) (lf 3506473) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005875364007) (lf 117661971955796) (lf 127005875364007) (lf 127005875364007)) (lf 8486430125394151096454) (lf 1621357445551800392)) (node (node (lf 46730922074117) (lf 3473751) (lf 46730922074117) (lf 46730922074117)) (lf 6936768500368374268044) (lf 62128917192721) (lf 110621361574202983892762670)) (node (node (lf 7969822190145161576584) (lf 3244417) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11363464596172608782356) (lf 136903762043081) (lf 17249018089)) (node (node (lf 10625756950164884619280) (lf 12886376500) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 68723570810909) (lf 123710025195679) (lf 3162371))))) (node (node (node (node (node (lf 1106053) (lf 3260675) (lf 1106053) (lf 1106053)) (node (lf 123708011454623) (lf 123157382692916) (lf 123708011454623) (lf 123708011454623)) (lf 139101174472891) (lf 122610245099679)) (node (node (lf 24740152582149) (lf 3391789) (lf 24740152582149) (lf 24740152582149)) (node (lf 1384489) (lf 16644735060) (lf 1384489) (lf 1384489)) (lf 40136939708425) (lf 128108608659657)) (node (node (lf 86321931657363) (lf 3244383) (lf 86321931657363) (lf 86321931657363)) (lf 8707709976289488437388) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 50031738724379) (lf 12214255623) (lf 50031738724379) (lf 50031738724379)) (lf 34638441930791) (lf 119311307448473) (lf 16711884985))) (node (node (node (lf 2483200005) (lf 3162383) (lf 2483200005) (lf 2483200005)) (node (lf 6644129827) (lf 16644489270) (lf 6644129827) (lf 6644129827)) (lf 11732696719070564040734) (lf 141302345490653)) (node (node (lf 1302673) (lf 3506487) (lf 1302673) (lf 1302673)) (node (lf 128104447402149) (lf 15436906598) (lf 128104447402149) (lf 128104447402149)) (lf 876621) (lf 136904835670185)) (node (node (lf 30238650343447) (lf 3408231) (lf 30238650343447) (lf 30238650343447)) (lf 16040452263) (lf 102157552558725185994768402) (lf 111225898279995991999184944)) (node (node (lf 18143888236565) (lf 17046757502) (lf 18143888236565) (lf 18143888236565)) (lf 12282282134) (lf 14967087323) (lf 14020102025499227553884))) (node (node (node (lf 1122439) (lf 3490073) (lf 1122439) (lf 1122439)) (node (lf 125905424130211) (lf 13423370312) (lf 125905424130211) (lf 125905424130211)) (lf 581699) (lf 13060772241828601151522)) (node (node (lf 11879456909) (lf 3162439) (lf 11879456909) (lf 11879456909)) (lf 58827831877675) (lf 7315628109) (lf 68726792478765)) (node (node (lf 118208171532435) (lf 3441009) (lf 118208171532435) (lf 118208171532435)) (lf 132503030849705) (lf 122610110881991) (lf 1007735)) (node (node (lf 2214846487) (lf 98966515908636) (lf 2214846487) (lf 2214846487)) (lf 136902151184565) (lf 51132995575837) (lf 17181958366))) (node (node (node (lf 79791760605864921497911300) (lf 3326241) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 56628540203047) (lf 14228774996) (lf 56628540203047) (lf 56628540203047)) (lf 8412670172896167502018) (lf 131407143297191)) (node (node (lf 10403111059) (lf 3178833) (lf 10403111059) (lf 10403111059)) (lf 90671650296583557193433100) (lf 909391) (lf 9298226494919463764140)) (node (node (lf 84122774184073) (lf 3473789) (lf 84122774184073) (lf 84122774184073)) (lf 3557187603) (lf 48934106505241) (lf 2072789)) (node (node (lf 999887088878043286) (lf 117659019165736) (lf 999887088878043286) (lf 999887088878043286)) (lf 103366643761306) (lf 69825498701915) (lf 141304358772929)))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 1204359) (lf 1204359)) (node (lf 106113677893777) (lf 16644472884) (lf 106113677893777) (lf 106113677893777)) (lf 106115557073053) (lf 9371954918371161129118)) (node (node (lf 9887797112474236461060) (lf 3244337) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 57727649128487) (lf 15302574166) (lf 57727649128487) (lf 57727649128487)) (lf 99135164195684672269221896) (lf 132506789404841)) (node (node (lf 86321931657349) (lf 3375457) (lf 86321931657349) (lf 86321931657349)) (lf 7449485359) (lf 123709085524113) (lf 9372026984762365821102)) (node (node (lf 102815008792731) (lf 14228185172) (lf 102815008792731) (lf 102815008792731)) (lf 93694038668630720082395158) (lf 136904298930329) (lf 136904835801273))) (node (node (node (lf 10000343173) (lf 3293455) (lf 10000343173) (lf 10000343173)) (node (lf 11476983971) (lf 16644522042) (lf 11476983971) (lf 11476983971)) (lf 141300197728433) (lf 123709890961617)) (node (node (lf 927837191354318982) (lf 3391803) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447402121) (lf 17047519358) (lf 128104447402121) (lf 128104447402121)) (lf 1794253) (lf 1925227)) (node (node (lf 47832446984211) (lf 3539303) (lf 47832446984211) (lf 47832446984211)) (lf 62125695688749) (lf 12544182333624451366932) (lf 132507192107241)) (node (node (lf 85837127663780156267462668) (lf 100065759117336) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 31339772715033) (lf 1810525) (lf 14020088513050138345532))) (node (node (node (lf 1122313) (lf 3244315) (lf 1122313) (lf 1122313)) (node (lf 125905424130181) (lf 15033983072) (lf 125905424130181) (lf 125905424130181)) (lf 1630403) (lf 61029942616163)) (node (node (lf 11879587985) (lf 3375433) (lf 11879587985) (lf 11879587985)) (lf 102816082665643) (lf 14027432133) (lf 68726792233005)) (node (node (lf 7895918115861830975622) (lf 3539313) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030833321) (lf 122060287959238) (lf 1007715)) (node (node (lf 4228112411) (lf 116558702215196) (lf 4228112411) (lf 4228112411)) (lf 136901614182553) (lf 123709890978005) (lf 70927023841393))) (node (node (node (lf 92919001325701) (lf 3211559) (lf 92919001325701) (lf 92919001325701)) (node (lf 100616656707747) (lf 1867983) (lf 100616656707747) (lf 100616656707747)) (lf 1630279) (lf 127558852591782)) (node (node (lf 29138736029715) (lf 3391829) (lf 29138736029715) (lf 29138736029715)) (lf 90673421238059478307602444) (lf 1958095) (lf 69826572574823)) (node (node (lf 101715094462601) (lf 3383707) (lf 101715094462601) (lf 101715094462601)) (lf 3959840803) (lf 53332287234073) (lf 1745077)) (node (node (lf 53328528793625) (lf 98967589650476) (lf 53328528793625) (lf 53328528793625)) (lf 33539064504349) (lf 69825364451415) (lf 141304224686273)))) (node (node (node (node (lf 1597603) (lf 3490053) (lf 1597603) (lf 1597603)) (node (lf 123708011454617) (lf 12886392886) (lf 123708011454617) (lf 123708011454617)) (lf 34638576148511) (lf 53332690018385)) (node (node (lf 95118293082253) (lf 3424565) (lf 95118293082253) (lf 95118293082253)) (node (lf 89462576903014139050622984) (lf 138552827412566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 128107132035271) (lf 136905372803301)) (node (node (lf 117108525670533) (lf 3514795) (lf 117108525670533) (lf 117108525670533)) (lf 4228243495) (lf 8265082710607389065360) (lf 62129856946257)) (node (node (lf 102815008776339) (lf 1867783) (lf 102815008776339) (lf 102815008776339)) (lf 93696104730989123407757334) (lf 9150593986187843240088) (lf 8389615707))) (node (node (node (lf 13221601413) (lf 3211543) (lf 13221601413) (lf 13221601413)) (node (lf 29139809902627) (lf 14362869846) (lf 29139809902627) (lf 29139809902627)) (lf 141300197630113) (lf 9445746397716005191888)) (node (node (lf 3288473613) (lf 3277119) (lf 3288473613) (lf 3288473613)) (node (lf 8560118009301034123428) (lf 16644964464) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1925339) (lf 109412288176133265261609002)) (node (node (lf 84023517546408279781031942) (lf 3457387) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62125695672337) (lf 1761367) (lf 141303419314353)) (node (node (lf 121508719730843) (lf 117657945423896) (lf 121508719730843) (lf 121508719730843)) (lf 106115288719529) (lf 51133398294557) (lf 69826438225983))) (node (node (node (lf 40133852209157) (lf 3391773) (lf 40133852209157) (lf 40133852209157)) (node (lf 8412526040113757855876) (lf 2031683) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 11953832472922519257092) (lf 108203214782563847118798918)) (node (node (lf 1204243) (lf 3490121) (lf 1204243) (lf 1204243)) (lf 102816082649251) (lf 15906480325) (lf 130307900350637)) (node (node (lf 31337759301653) (lf 3252619) (lf 31337759301653) (lf 31337759301653)) (lf 106114751733905) (lf 999917878962077846) (lf 811059)) (node (node (lf 6375858207) (lf 126454307012636) (lf 6375858207) (lf 6375858207)) (lf 94905178124558541550665770) (lf 123709890928797) (lf 1729453183866896480))) (node (node (node (lf 110511187435657) (lf 3408169) (lf 110511187435657) (lf 110511187435657)) (node (lf 127005875314855) (lf 16913129596) (lf 127005875314855) (lf 127005875314855)) (lf 98531217821735768159698950) (lf 62129454243881)) (node (node (lf 29139004497941) (lf 3359063) (lf 29139004497941) (lf 29139004497941)) (lf 130303739125925) (lf 62128917192777) (lf 69826438291503)) (node (node (lf 6789122479188201341064) (lf 3506559) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638464533) (lf 123709622509769) (lf 7986798679)) (node (node (lf 53328528744465) (lf 16644407340) (lf 53328528744465) (lf 53328528744465)) (lf 68723570860061) (lf 105785658223678075989245982) (lf 141303956119745)))) (node (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 2617548835) (lf 123157516910646) (lf 2617548835) (lf 2617548835)) (lf 69823216672815) (lf 106390194929471084095537184)) (node (node (lf 112711552966797) (lf 3359031) (lf 112711552966797) (lf 112711552966797)) (node (lf 89464347826477860678582280) (lf 131956428636256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 8560226109437932765320) (lf 128108474212521)) (node (node (lf 7822230220957885309060) (lf 3260771) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 11879702695) (lf 6107603027) (lf 62129722695761)) (node (node (lf 981871590655615122) (lf 2031623) (lf 981871590655615122) (lf 981871590655615122)) (lf 12349530278) (lf 6376104027) (lf 8523833403))) (node (node (node (lf 73735) (lf 3375385) (lf 73735) (lf 73735)) (node (lf 29139809902597) (lf 16107700336) (lf 29139809902597) (lf 29139809902597)) (lf 1153027620096835744) (lf 9445746397715736690848)) (node (node (lf 3288604689) (lf 3178821) (lf 3288604689) (lf 3288604689)) (node (lf 8560118009301034107016) (lf 139654889193596) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 6241787981) (lf 130857723322538)) (node (node (lf 100615985504407) (lf 3285391) (lf 100615985504407) (lf 100615985504407)) (lf 97318524526761) (lf 103367511432038939215151174) (lf 8892402629997261095088)) (node (node (lf 8117414157133615939732) (lf 131951596797976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136901614297257) (lf 53332555767837) (lf 115457101795695841518534718))) (node (node (node (lf 40134926016521) (lf 3178785) (lf 40134926016521) (lf 40134926016521)) (node (lf 30239724216359) (lf 17047249022) (lf 30239724216359) (lf 30239724216359)) (lf 125908377215173) (lf 108203214782563297027211302)) (node (node (lf 5570224147) (lf 3260747) (lf 5570224147) (lf 5570224147)) (lf 1417261) (lf 8707854109071898083468) (lf 132507057627309)) (node (node (lf 84628054252200188107210772) (lf 3375485) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8855234388183685070992) (lf 48934106603593) (lf 2040037)) (node (node (lf 14966595743) (lf 94569274638376) (lf 14966595743) (lf 14966595743)) (lf 103366643761306) (lf 9298154428528259072156) (lf 141304358969569))) (node (node (node (lf 7379382255801213173892) (lf 3522857) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 6715398561535624495238) (lf 123159530176596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8486466157489704943750) (lf 1621353597059530792)) (node (node (lf 46732801155093) (lf 3490135) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488486564) (lf 101553901283135817486237712) (lf 132507192090855)) (node (node (lf 7969822190145161560200) (lf 3277185) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 11363446580124630417428) (lf 119311441666201) (lf 17249018073)) (node (node (lf 88521357631641) (lf 13087703092) (lf 88521357631641) (lf 88521357631641)) (lf 68723570745373) (lf 140202833862871) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x31de18386c10f4d31d61b08bac98e716a41f14c5d8f261ef2625cc4b18b911b6226846c98e3100c21f4c6f83d210fa2efc1a50bbd31b61bf8c6b90f60a62634c87b06fd319e09e855298cb09343254c638a3a14b25b0c3a1073e04fc5b04c61828605ea62fc273073d225e3c9889698bb1d0c3a284db0d7212e262dc039023931662d3854e98af04842a04c5589aa134424d4b058dd22c12629c10f02fd314611d89e8989f0d845734c4d8bfe153a625c44d089e126a59fc357167d312609f83a0988f050c0be4c4589de13a43a14c43880a10f2620c40507c530fe3d587510a5530f61ab80ae987714742a14c398d962aa261bc4b70bb530d627b872c8bc309d4385866a8bbb178425785dc98671d343a58c109863225c1be4b8586b2110244bc897170a1eaa617c1210bc6154a616c6bd05b530ae122827105a208c2614c193037d309e13a87050cd530961ad80790579308e1b183f10701308629185e50a7d082604b82090385230e4ab88c2983f03fc08181f8983b28ec3af8a4098371a1c3344c198246058260bc7030cd12cee30f88fb967623ea5a4c3b71691305655a87791455304e54c877b145530461be8c0f95ee14b2606c7991817170c3d548e391c612a2604c56b01fe301e0b28c05912a0df2601c361072930061d082ad074d13e627c849297ff2fdc47887aa97fb0fc45a94bfb80f612825fcc6430c8a2b225fbc5bd0a592fd63a8852c97e70d845d24bf1824e048c5674bef86c20dfa56cc3f115b12fb612c83a297d70dfc5f4c7590a592d162f1855890f72d1443d4be78f5e2f96478852c97c7096414f4be18f522f7e589872c97bb04ac3bd839287bf063c1ef4bdb86a20d040574bd983e61892421c84312b2244c5e8c56f17a12f262b78bc890932564421481b90362122414c82901492f5e44a8164902b205443d4bd5827a03a25e9c277073d21e64ac887897a313dc3124afb82920e8a46ec8dd095123be57d88ee979f050c2aa46158c2a057a5dbc0e7176d2f360a183a0979307cc5e44bcb8ada2f260308164978f03fc2974bc585de2f0e195843897830d643a24bbf8d4a1d12481c26f073d08f611e82a091bf240c404c4a91012237a5dec09f060d2eee12f841507212ee6191822f05b92ede0f081a2908f245c4234bb587da0d8c5734bb38cf613dc2494bb182860e8a5d7c4790d0e19ba5d6c77904c60e425b4c7990f9e10643ba8b690f512eae34482b6975301040218394974f098c33c829c91b313d427e84a9011e23644ad882091ef03fc1c1425792de23da129c2530016095a5d2c3fb06f52e8e10983570792110245bc82d127e22da067c1df019e02ba5d0c1410aa52e7e30187c8973b17e42a74b9b827e02ba57ccaf9115925b64b6896f11252e66569895e868f0d1c0574b9784ee19ba5cac35d069202ba5c9c0cf064202ba3ffc7ff11b212a25c8c14316a92e3e4ae8800971b13f43964b8b8f261ea25c4c36307e20e045c3cadd0f512e164ac8964970714742a040bd892202f42464b518f3e0f5a479c74d0ea61ef2106c20b041a28e2478c965103325644784811912e226c408881912ca23cc5a84b818eea10641c94b7f8ea61eaa5becb7b15de02ba5bdc2cf07c12de61a2843896ef1bbc3924b7588f215625b9c8db0951216640c885896e3063c0f34b6f8bfe1f1a5b6c5e90f79076e0ed83e285cf0f3c3538b5c85970b9c17786b105952dae28186408b4316942d0862096d31ef45b3cb0f12bd2d9615e822b057d2d8e3ea85bd0c492d8613980ae96bf2bdc2974b5d8b221e425adcaf707012d6612382ba90af258c42b4b5784ee0aea5aac4790aa92d4e3cc87aa96a314c43a887aa96830bbc5a087a8969f1d745214b4d80322d2e226844f09412d26139839c968f0d1413982bc968b205444c4b4389d213ac251485b9036216a5a0c9671113252c4444b3f868a02ba59ec4a30942133c2364b3b9022244a59cc51d0a5d2cde1fe85c90f5d2cd623c866e966720dc426c95d1099221e4b18886962b2c544774b3187962702597c3cd13d5292e5258018965b0f3c1e48a409657263c53380ae965328ec10b8a9a964f0d6439e4b258b2215fc54a4b238f722c86587890e963f078c0cf4b1d88321ef244fc89f12de20fa58dc0a5095220a44ae88da963307943e34915922e245258bc61f12c3258458ac96312212c4e56a894496232c3c4a1492992b224a2454c81b11512c3e4b7896c961b24a44ac897296171a243354b0983c2039c0a64b078bd2187a582c5e30f712c0e4b988a392b2228a580c97315ff256447d489d9036227257ec161112b225457dc963108125463ad87ab12a22be64b7895e95ef2b6c44d4af58b921eaa579cae114c92bc64a8875a80cf0294033882712b62072577c18f07c52bb63bc86590eae0e52575c097060d20c6466880f814a203c4184ae98b86187a573c23b06f52b96117828495c7081c10c80ae95c31d7c5314a618b02298256fc3630f5e0df456ecac712c92b6e40c88f295b30d8c1be4ad7860e0c0c11682dc95ab258c4b043c3878610ea492c96f12492b4e4b7889e95a31a6c1ad82bf019a1d12567c005014a20044ae8828900b0014401c80510052b361b0837c9597258c4774ac9800a12a4401895711b92b1e4088896958b1e643d44ac392c6225225ac4b500312b0613386f10cb1) (ReplayFast.packedGroup 6 0x14742b588931136095c4238adb0c29338e30587c699c3234c4a34cdf81fe0ebc1bf8899102a01845d380ff075e0dfc44d8899108e235c40a83af0ad63344030867b17960a745d981ef04be293230ac9350c2a14b266ec6e90cd5336e3af8aac99b31d7466a4b73801a2dca66bc96306fd33563b28aaa99a7179c2f68b1a99a3016c0fb8164999f018433d82a0999b19cc33d866908f22992114c2c50c8a08a2665c05505393326290852c8fb31fb43ec8a44908b21145d94cc78eea097c379839116061eea46ac0ff06f9211646a8844998b2c242a94cc389ea2c6a65ac6b3000b001444082c8991710643ba8369075e2e04572839098e72d545324c4b80c22eca5c4c0610ade2eca572c25f15c92df648485f2946310545184b73802e005448f47eb8fda1fac51c4ae584b62fc252fc75d0ec6284252dc161113e2e0252cc4550a65295645388eb0a85294e3968a4f90f2251a526c4e3106211da525c0a706bd291e3ba839094630da412f82c307221d1c1eb49ff83c2039c0a842ad82f20ab40bd49a788060ee421c8c4917b526561a583c90871263e1a987f9087d26366498014931703941f1496f86c2255c1be8963958622824aec1951881256e1b283671009254e4a983e292b3100c1a0835107bf0f7c057495786c20e4a4aac3610721254e0ce84b29297102463949498fca322a49fc40916f924de3cc8b88926b1dec65a4019933a0062491c995124524864d18920923f268448f491d9316247248dc985123524ae4c78a4a922f264c48b490b9332242a47fc9a711fd22ee4c688ba889f013422744b980962b9223fc4eb08fd11ee275847a88fb13ac23e447789c611da23ac4e308e911ce271847288ef111c23b4475888e11d2239c44708e5005e00b84b8801b003425c4015802a12e200cca550031248e52780189243296c00c491f94b2006248eca310031246e4ff8018922f293400c490b94a6006247fca5f003122ee5238018896712cc00c444f889e0062256c4ad003111362268018901b22ec40648839176220a439c8bb10e5219e45d886690ab22ec42a483d917620f2254c90b0951029648580a4800b242c00248539216214a474c90b11d120be49f882e900f24fc403483592ae20d2293c9570a4d22ae4ab88aa9073255c41c48cb92ae232a415c95d1055231e4ae8b729003257440048c192ba2302411c95d1045205e4ad881690db256c436484b92b6212a45ec95b118d076645e81d881c322f4070487f917a21fa445c8bd11151d6e4ac875a91a72564469486992c621a2457c963115d209e48b88269017245c40548eb922e23fa46bc91711ad21764a5885c805b252c01648e592962522470c94b125523564a588d4845325bc114475b92aa1d6a434c9530eb51ade49a86b690bb24dc35b46479242191a41ac91d0c8d20ce4918646905f247c323482b9236191a293c8eb0a4d133647284cc89532384254422990d208a20ecc85d03b1038641a80e0904f20cc07040a5905e029240bc8270149204e41580a4805b204c016480b902e00b2002c80b0009201e4038004901b203400244838ac6120a5b0c3bd16c12fe66228c4a97e301045f848d989c2236237cc4e70df12d2e2258bf8967b2d2c59e4067807e019a65ac56119692b063bc8ac0984b1a946124c658d123192660c57d16a92e061b48b80968f0edc5a3426b808609aa099c041026509a602182688a4f112429346478896191a37dc4e70df513fe27084fe88af111422b46fd89ce1bf22fbc4e50bed17ce27285f28beb13942fa4459888a1162032c03f00c9018e01f806288ef011423b4475808a11d2239c04508e514062708500826f010409b4135808204d2613c68f184d2e4e2778b92819f13b40674469889a11a2040c047010101f6023807c80ff011c03f451989d2146228bc4e90a2d146e274851a8a2b13a428a414f8092053a0a8c04902a10536024814c95cb0c8c572428180960a02386c4ef0e1909fe025827e850b012c142460f89da183a233c44d08cd11ae226846a8e1f13bc387461189da1842306c4ed0c1911fe227847e88f7113c23d471189de1c42141c04b050511f6227847c8107011c0414c2d864a30b2584c049161132fe3f28440997b2fd43d54cbb8fce110265cc7e70bfe18ea65bc4790cd132d628e812b0a8132ce23c8bfa905b20b40524b8f800a2e3c41b4c318b9230c2658c36706ca08fc402480190020012657c263053932b6090855485a70b4c17f4cab92ca1ea2654c3d9112622b64b788ac90d725943d747fd82920e82121c00504861ff44ad886a95e325bc5784ca7800a191c40688bb124524ee16883e091b70414401c189000a200c42746f989521be446d895d127532962f1854e9947052c1d04ca1873e09cc5714be997d20df226ec4db09ba0c0a64fc04900960e9a64ecbe50f55326e0578c998092012c1ce4c9780f605fa64ac40919270b541f047018e021f12648c6db0c95322e2028c8b087d272e1fe83f11395323e1e98442991b17c42f78b1a991710145778b9499131f94381873c990b321405244838c36120c29f4c87814a07e4642c82712b6217a641c6db18c9320638487c498630ff40818c3098ff098c377865c98fb1e4c3d5455788f2155a45bc12102f5109621288b7014920b649f882c98f713f419c872a98f31e9c11986c1060d)) (q (ReplayFast.packedGroup 6 0x159c23888fd0a861d643aa83951b6a196a47ec779120223f445488e1072a1d5c32d4e558d16305a6f3c3af1bcd394e2b585bd0c3d39466d888289b23162c3f9850d0936128c019807d0192032c6c8863f1c9f169c5fc4e4d872a1d642a14b218f7a2c8430f4e4b8ef204ac2388c3a96232c443dd4e4982c2391e07880fd100139166d883949c8733ac3778b109c832c3c6d14e3f96ce33aa71ec6a30fea1e4271dc5b31c731e5c3d54e378f262c4e3d38b13023d2c363778b0c91f723ec30d4e358bd6179458d4e338f8a198c1cf4e31866a2f7a717c7330f8938b60ee83a097bf2f7c3d84b978d262e5a607c0ff181e25ac4b2889d10322fa2607c0ff16fe1eac46a8751181d38ae3e38549074138a6075817e9c4f1f3c5c545ef8a4617bc3b986ef08e233b2712c6770de21caa711c6c30f2a1ea2710c6f30dda2c6a658c38319620df270fc51d17ff16f45ff4e1d8a3a03fc5fb4b17962e1eaa70dc9610f55386601780390575385e019803b057538560f98ae89c27096432e4ce180be13ec7078ce10e552c366758b0d0cb9384606c81329c1f19d423884929c1b2454241852a9c171e9c704c9610c3523ee47d853e9c0f1d7c5164e0580c20d843bc8263174e227c11f823717e1380e13d83a69afb0eec6be87e104022f6c21d4e0189ee188a6ffc5550a9e07946f5c0e30299228e45388a311d625cc6f5484990f221240b28379054137f623f857d08f9208640b8821011d37ee0bf80e302a137e62a5866e962b2c542954df78a3a14fa6fac12102f937ce14f804f02f937c63aa86569bdf1e743dc4cc389fa330a6f6c12b0aca2f743ac85409a0703fc6814bc981ee2f226f5c5410ea22db26f4c46f0a89379e3ac874b15c937961b080ff0c2a23525bbc4f70cf61caa496c657125a24a447589730a7e1d446d1411f8fa62dda08cc1190012047a44fc395113e05826f1c51d0a5a14fc6f0cacb11f1377e1b08263075631b26eec8eb1135376e19a8cce9bb303fc4b74dd790f6333a6eacaf11125374e0f9815e9ba313543254dcf91d624b26e6cb0319d5372e1248251096937265cc83948f5b1eb458987289b8f0fa41f08405033d37163ad89649b870e541c8880703a620ec09a4dc18ad60d8407f83ad17ee2bdc1be4dbf864e1f121adc32306b52d7e00f802116bd36f60c983e286b708bc16d434786b60d1a650cca1088131362bc8c4c96bf2d7c1bf4dbb88e6232c46e4db98cb2195c1308831906211ca6dbc263175a19746dac8e111492e6e1dc839f074209f45cd4db385b208c26d8c36b06da200259dc56b167624d26d7cb8b1b5b2c4c3934dab9092244a6d4cae70476226440a8ba69b4f0d4c207843e9b4b305c38185469b471dcc2f487b89b431ea46cfcb130e49367656e837a9b370eec1d04d7b87e235ec6cccadd17f9365e1a9840b0885365633786691b270c9c13f48ef91de05826c8c7f30a1a162c3204d8f87b203746c6c3d707b21ac40c4885511c535c63fc8d709b171b2c19a8be096472c8c30d4d7f8a3a15842de87a712be25944b48257103224542968d7f01fe284a6c4c14916a92ce62b08b389ae715ac2de8d730f4d361e2b08c629b0b15ac27e81f716c5360e0c181eb035936062b684f703e62d8a67ac4790cd219bc67a8327096e1c3a6bfc5bd0a3a1dcc2f48bf70a82055430f4d7d87761f8421e4d7b876234fa6bcc56b17ed35de1b48419175a2c0c6784d75882e10544094d7392ca20642994d718a1a15dc3204aeb86a22baa297c5210a5d35be2f18c5c9adb071c0ea861e9ad707241c94af58f320fdc57a4d69838e05825ddc3691775359e1b481271a9535963aa865a9a33346414c4d1f918e34f468f8b1a9ac708dc400493988321eea1eec41907b90cee448833a8da31b4425489389ac321340c44a5d934a297458d4d5f83de049c0b14d5d8dda1eea46fc43919462f6a2e6c8df0b99356e0e683d89ab31384272861a9aaf1124222852a9a6b34d422b4ba99752261a166c2cd0651355667f8d2f1635354e02e81649aa33544402823d80aa08f26a8c23504b60a62572c39115ca0e4a3d1c7510f421e8c69988e29a9f0a8410f829e84d709ac14f4d4d813e137a6a5c417072535263438cb69a8f0ccc1504d45853a2fb60908bec9a87016c0f881649a8304841d04d3f86c6235269ec421083e20a20fac1f50c4934ee14c801f053d16c62d8861e9a73230c22b4d37898614ca69ac05500560a82699c52d098214ba698c80110dd34b669685f29a5f1124222852e9a5b147c2cf852c9a5717a45024d29902e20a445f88010a4214b429784c108ad349e0e481cb0f79321664281fa9a4b139c27287b89a4711242258af09a1f1e7c2f68d0e9a431e7c20d8d1f8de61eea68ec1b10a660214228803c9a37004c0a74d1984b20e7a68bcabf0fc2290a68ac5e31a271bbc3b887b89a23147c2d8852c9a1f10743de4d0d8302178c2d64b1196221c9a685c3bb087934262a583a29a0f115c682c8c31049340e47b88951795340611d89f299ff010401f816099fb21ec1504cf599ea155267dc12102c133e65658cf299ef095c41f4cf58296183c2a74cf38ad603e42df852c99e31e7c6754cef8cd219bc193870e99db1ee4580853e96db1dcc5b64ceb8ee21bbc3dd4ce999b2339e66d8aba99cb204c46584748a8f151c3e146158256) (ReplayFast.packedGroup 6 0x1c6c3af876317a602445468a7f140e274c28e80ff0b9228e429681dd11ea381c44e8c2281230ea43c8857d0b0a08cc195848101220cf470381dd146e147451a433d8ea21d641d487910b0a15f42ad833d0a3a2a3a19ec7a51d6e273c51a83fd1d36170c74c83810fa21f545638a8b150a25943e3873f0f5e366c0f28b2b0d8214443a240918466024454041dd8ec60e7c6cd8441087608ac0ee814f0806002412a409187521d8c3c8855b01223a7c4eb89d111da1ddc12b89cd0e4627742f48c571b3502462de83a90ec60e143c8855b065603e40f98cf311da23d440c8257113a216c4b28913131227ec0d681b101221d4c3a38381140a284c39189fc812302dc2de8be70f560b9426587d5067a223c44688911156208c42688e90766024427f8c23000218740e885a5031527ee1f583fd087627f24c4c7930fa21eac70a83fd1a551c6e53589c90ec61a9c1d487910b16287c48e8585143612ac2be8a1d0a3a33cc40c896511ea227407c85bd143226242ad849904660cac67789fb07fa0e043a98b7f17ce1f443ea86c11456289439e873f0e061c6a535c6a707521e442be858b0b0a12ac1d687631406281450389c70a3a33cc4768257126a178c2f487c7142528ce3b18cee924733e447c491d8eba336a3bfc39f088209cc73a473f8e0e1f1238dcec500f21c6c61247238f8e366c2f18c568e372d9414247198d821d12274c7d50f2617a42748da30e361c6470544e992e225dc56a89150f4e1c8c30d4499893212ae3af89ba893313a4353832b07520afc03982b700963acc3b089230eba1d8c25587910b1615f424c8a331da61cfc5068eb71402281450387450e861b041938ec514261e4c3e88d7e8e7f012c1d483ad0efe31143a18a6b064e3b4450f8a1b1d8a28ac3e8873e8eff29c45358a2489571d7c3b183a90ec201cc02586a70efe3b2c2558cef04de09cc75d891c8e7f1e4c3d98d7f0d821cfc70e86e91c8223b2765c04b07521fd45388a0d075a289413782731d760062763ca390fea2a7a600ca350fea2a12491c923183929ee3af8a3a924729ec1d484e90d4e0cac15f8073056e3acc6008763124530063ae87631da5248e1d487610d4e0cac15f82b71d66248c3c8858b0afa1d7c5048a671d9629ae0258273015e11040ee8c0094cf1f3c5358a671d8e29a2769c04b075229dc50883ad145209bc1398ebb1241248e1d486a706560afc15b8eb3124609bc7674ed1943a0eb4502492b94420eb450449238fee1f34389876100e6012c3538ed11236113c4958923089a12b4763851b122e15f424d4ed187523b0c767cecb1d9b1d7c5044ecb875a3b263af8a209d8f1e4c3d98e1d1afe23b438c8e409d87012c1398ebb1d831d7c5374a7b89d21a9c19583a9057e01cc02782b700963acc7618ec114f61d8c50983ad145609bc1398ebb11fd3b06353832b07520afc03982b71d661f843b18a33946633bc139804b1d8202ba677ccef142d3b0613783a91d813aee75d80ae9d87012c35383a90f221d8c2c2858b0afa3b0c6df84ef1d8a3072277c4ef09da1f0a762c0af0882077c3e34ec38eba0ea45098a8b154a2a6455f80ff075a387460e8a2b11ea366c40d8441024207a40ae4ebf944a0eb45064ebd8e8a1d0c1938eb98d721c4258bc5c303e62c5a274c3a906561a9c15b82bf1d6613a21ccc36908320e624dac9b5137229fc2b28a7c937315ac2b08a8c936b26d44dc855d136d13a61d486a709d23ae42ad875f0ec633bc73089bb0ec60eb475b856b140d33be4fe83ad136113ae73087f50a3513a62ad807300961a9c137875f0ec23af413980af095712ac27484eb19de126a75ec7611d7a3afc760cebb12393afe2ad8e6119460e840a289170aba248a75ec92b1d7705141d04eb98ab626bc50b8e61143e15ac3b08a1a9d6f1d843b18a029d6b1a9c03d82be9d671a9c758c079057d3abe087809d03793ab60f0814e9d5717ec3e34ea9810205f2753c17b005e05f2752c66508f9278e4f183b1136133be019846c8c5b11e45aa8cb70a9e19bc677804909de0c9c300862d096202bc251849b00da11b25f2c3810eb22f945bf4ea391362b1c56d896519793a862e48d869d370d8c74d4e9f93a226a44e78e1d138d3a7615b80cb05753a6e1f78e990702226c5638adb12ca30345448a970b7e318a74cc10301ee26d2605c79318153a5e1278247089e19ba74acac315aa0dec3a987ae962b2c5430d492d88e21dcc2b185e9125a1d3c3aa8cec99530d8c3cc8ca917493a4e030856f02c93a4607285ac9cb7396c1ca4e8f97ea1e9a746c7e508753a2e27b861a9d131bbc32c4e8787920d5c1a280af074b04fc1d24e858aea155271cc5b91c713a0e38587c496af0ef45ab4e81877a04fc0be4e7f861e0c2c32c4e7d81e60df273dc0f3100139d61078e749cf31bfc65b4e778dfe19aa73ac201015d364e5d78d93196d39ce36d824d18ca0c1c01b876b09b211a2738c43d087638b45c94e6f8d06305a736c7030f8939ae7038a2e973f359429f4733972a1ccc5cf4e69869e1cf2733c7950d8e1ea2732c5bd181d398e1a283cb0fc210f406787c695fb1584095836101fe2bf446a4e6187961fdc3c84e5f920a17d272ec25f04b62b3a72dc28b02c1396623c8b551b2a153c009814d83ca053272bcad3124a0e5432d812108de15526dac7790256))) (q (q (ReplayFast.packedGroup 6 0x12dc236870d0a22127a0aec3a901221d8c35389851402284450987eb140e057461289fc8fd7162c3ef879082bb1d8c1d4809114261a9c0ae8a050afa22443c8415d8ec628343ea84ab111a1d845018091142605744fe41dd8f321f2c703839f074209dc1398e9f0e1a1af41f4415d8ad60ea43f087c7073e178c13b81570eee282a048c0910f26297c048879309560eb40ee87610fd605745a789890eba2a8a3f5c75d1511077604887931235057625580910f261e7c703815d0ea21d1c1d48b4f0c2626e43ae83a1134629dc54b812119e617a45c1892313b505761d686a7075215f43b087910eba2d3c3e687f50fd628a44c481dd19460572048c4ab0122208a48dc75d145122ae2b287d114cd20c63b18ecc8fb301cc230849e8123024453d44eb84ee0e8a226c71313a50ece5128c9c812328fc3e68cef09561d8c35383a90eba1fd404887ad0ad60ecc19e89210fb2299c418844d073e093412287ad0ad61f3435382a51c8215f43fe8b4c889b0ea4353833d056e3acc1378ec3122e113c256844d09d520c63ae87f512421f6445588308fb31fd41d486a70eba34ac3ec82b690630ea4353875d0fea248419e856b0f9a16f453387ab12ca206448d80ff106214cc1198451056e3acc1378ec3122e113c25684eb8afa13aa48dc39f0ebe09bc12a891b1d663b0a490c7cd07521a9c0398c57057e08cc12587d911562824418c56b06c635fa3ecc7d915710ece3fa875d0f9a0d2c1ab834510620ecc4558a1107da27e2455c3f107ea27ba418c34506ae15ac1d486a70eba184c4188a67073e0e84025826f055222ac0a48a691d7522ae22784ad089a146c24f483187523b4c1cf43b38ad61f341d48761000e0ecc53b80af19461d7c73043b38d4e274c3e6856b0b7a1eac4b489151ab2257c587892514ce01cc1c28481050e0ea46c289210ee21bbc6878d2107660d8c07f8d7f193a08cc3aa82bb04b2197c02288308767260c1d988ab10252486039801b0f9a24845058a0504ee2cd2490c5bd0f5625a448a8d850ad635644b288191aae257c587836301fe35fc64e82330e96148415d8d0f1a4209dc4cd89f5102623a611c88048f5b1d8454540918ec233bc25580910ad62a2a048ce0707520e7c51f87f50d4e1f343b08cef09561d8c048857d0ebe328c47487ad150123a6139835705522d0c64d47ad82ba0e7c139804b141229bc67980af13aa3acc1fe815904661d646bf415d873e09cc13b804b0eba29dc55c8ab3015e24841ab8eb281230ea41d08121073e09dc0258a3f0d4e1d743e6876119de12ac3b1809108fe37841f5842f080a100c4e7815d155a315c695415d8f9a16f453387ab140a23a454889f113a225ac07f86ef0d9607cc40d8d730f5a057422884f1009e127a4e7ca8914fa273c2f48b169bc30ea475683a09a571fd41d4875d15723b4c3ec8eb2947f0ea43b08cef09561d8c35387910ebe156c2be875d147e34ac74d8e071b362ab45408a0901fe37841f58ead87c63a7e0738eac947f2d3c51b87d10ee628fc51a4e9b8d4e0ea43ae87910afa156c3af876119de12ac3b18d2b1cc32a045568e4194120fc407f8de19c3e2a3a6bfc0ff0b7a2732695c75d0ebe1f445564d178f2233e63af858b153533be6778a7e99e710141d0839f04e629ac1ab80af03c20f8a677c6a70b16398453d4b0588f232dc582854e98af01cc620c24f057d23c6269851a86eb16f41ba83770f6223c45fb4b1996320e82612c6a70fba1e442be875f0ec21cfc1ac8ec51cda01e42888eb308fe127c3a2803b093125ce2ae85bd0bd21e4c4b2891312e61e9c30d87171b45299e3b98a3e93131a9c4c44a3f8bd2055a4c4c58b1cc1056607c85c91939055e28e815702b605644c48bf682af15942de815681231d8c04841578c3e243c488825715962e0c0ab8d868933135c2364091911a0244255849914f63b344e987d907521d843e687f7143228fc5338b2b81fe2a2a533ca7f0ec208cc5338c23158e25945fe85bd15171d7c5404a6784660cac53f8761070a1a9c19e8e07073e0a941398a8b152629ac5a1855b0afa299a549c75f13a92a2e37787710f2607cc2e183fd0f56257c4b58b0f113a216c67587b9070206b418681d70bce0d9c0c5842310a622e253fc75f153529ae2028e75087128fe1cf827714571d7c5534a258eb2273250fcc2307e23a8a50cc7e113f71d7c55747d993f61f6468b49fb87522d3c3b087eb0f9a1fb43fb81dd12422f4c55949218dde1dc41cf83a1045627ec490824f155927ee090856b0292039c54b85e90a3a2e0c47c8aff159625cc6798da313b61e7c6208e068fd31fa43fa87ed15711fa651f87e91485274e3af89d28fe71fcc3fb8a3e93a728ec3fa8aa8939b3a8c1c049938ad617a470e89899bc22e0a474ca370fea2a4a448c7e113f9223e50983ad1455223625588238ec63b3a275c6a70942126c03c84ea8fd728d43f68a888e47106467841dd8fd62a8a048c4ab01220774519872306560ea421d4723881a3b3a19ec04700960af20eec6a707521e442be849906561d7c19e8e0703ba307238dc2771bf90cf648e86a707521e442c287630ebe02442be858b0ab612ac24c823306562a043af8a09075203fc611889b15b62a6c70e8a3714d2264c3bf4091923a1a9c1d487910afa162c2c2855b09561264119832b050e) (ReplayFast.packedGroup 6 0x37b2622c7791b6d2d7e0828b5e987f13946464c3d8f9e36ba612c77319d9305e2728cd2947f0eb451f41dd8eee07724fcc4e513f130360078eba980b157470f4b97876e260a5c8c3b11a051cce39b873296e7103c6be45ef8f3a17ba53cc6831b49297653c8a5c87bf10141ef4b678afe2e425a7c6891d2d28061db8a00968f0fdc6064b438662389257ec3ad15f92cd62af8e4a962f1a1c6c94afb8ad63872575c6a11b2108a61b7822885a71b5c16949b9875e26e23ecc69f0fb12b3e34f8c5687331dd41cc473f8fca1cfa552c3bf17a528ce0a98a3295470f3c75a4a89881e2baa526c04514991fce3f98ec693a7274c4f54a778d1a39e2538ca7516e529be0268dfc88ff013423f447d809a11f2169c24905a529a6117828094cf016c02a8e50947f0d8407f8cd70729282e5058aa4946b1a8c3c84a2f85aa0f9a512c7d50f6123f609585651ba5238627b8675091922961ca88fd114a150c4708d649373098c4dc4a0d80be01645674a0b8fee29120a8c0a700ea05440be49b98cf236d24bac567180a057a17bc4cf0a310bd604a8009007600c417a82f105ee0f8c06a84df036a067a4a9c3e903c2371a478c55b0ade158c4e08bcf1529165e009800912a511ee33a847103b9117e06080bf0e51077612b89251be2150a0adc3eb07f610e41a589f680d70ea43e989b903ba274c4f58a251482268453a8aab00d628bc0ad8903074233cc62f814913b2247c0f9824f14be29942b784f70eca2aec3c98a0a82b726e40ee8a2500d628bc52089d313d62aac4d086130e261ecc1d48a9508f61dcc2f48bd3156211fc377815b12e20cf4203c7651575056e34f8a95159623c422f8247049e247c4ba835700f2127c06884390882101c3fd406b83ba28944dc89d313d62aac4d08a410fa6184c389815307521e7c035815b152a11ec34f8bd3156211fc6898971159623c422f8a0d00f212843b58596941b093c123891f075225d222fc45108be283454348f18d3e28fc478890312ea247a506c0ff167125d64d08a75073e09cc75d48f18d3e11843ec88f10c9511ee54a89a114ca11ec4958ab104ee27ba0adc06b0f3e07744dc89d313d62aac52087d30e261ecc0a983a9141a2ac41cf87710dde344c12c827304de25c44bb8975159624544708a3514be29942b786751c0219640ad87550ed61d945438d791575297e53a89a10d3e27f451fc3571d6101ae0ee89b913a627ac55583a90bd22a541cf826f00d628d612785498ffa247a035c1dd13a627ac4dc83a90bd22a541cf827314ea26844fe81dd15561dac0ee89d313d626e41d4861314822aac2f48a9502a61ecc3898a0d073e09bc2f1835700d60afc34f89a11d4a166c2a7406b934201e4035847d0a92247a506c277141a1a244818afb140219ac48f8e970e1e385c35c864a944b07745074a0d84ee1a5459a49f98bd2179c6dd49ef8d1219ba4e9c3b1141d07764fc89ef03ba26e41d4839e83bb1d7c0ee87838eba2ab20eec75f0f2626e413b89d30902012c23e826f04e613dc2b787d307521d8454085bd154e1dc43778675164638dc2f186cb13e607744558a8e83bb29bc2a4854f12161e0c0ee89fc94032d1c1398345140200c415b4a0b8b860ff470d8624940f013423d4a01815201fc5a349fd994602ba4fcc3b11d99274e4e989f11d9927d62be8cf493e30ec44f7c75f13d1274e0a9809115c1273e1ab806b057d26e6767899d941e0eb45134983887610f41a28e7492c30eb41d889e0925b27a450483ab144124ae33a86ef0fa624b248dcb6719e11c6e138866a8a9305242ac44ed972e09dc0268d0908f50bee3af82fb14750cf63c987d10f710bee1d4825501221d8c3af82fb125612aa17dc6a306b20cf43fa8c4519421d843518359067a1fd462287910b2a0bec276854b02962e5c220839f1d7a09cc06880ae8a8f1d1475c874289db0e8c38d855885f71a8c3fa82fb0f2109563af8a3b09da0ea4411875f01221d8c4b086a306b21cfc3c8833d0ec213bc76285470b2a246c4c1874504aa1f1c17dc5491b3509564ce8285056e0af417d803104a926765b280c90881260e1ac80d1197d13b63b18a7b130612ac41183a913723afc4ce8a7118be0e7c65084ed05561e424dcc3a90d460d6439f833d09de2b8c22046b78dd60b1c35b499b8a3a172407c8be689db1f1c276862b0c0630f465d49858602104a4c1c71312c3208c27787630ec212ac1d4875f0122266451d8a09075a288462f87c50f8e240c1d0839f03ca09dc057870d06ae12c425b844119421dfc233860d018a032408c854902921e4425a82a7007922362b784f70faa2232491c6610f85151e60b87030a8e11ea490cb19015d246e7318e8c91232b2c56a8c3e911b07cc2e1862512c21ec2411c7e114f50d363bb874f0ea2196c6e7854283bb0d34035815d84960afa0abcd650a8502463ae888d01221a9c1d4815703ba1fac0ae87910afa208a0eeca4513122a920aec7eb0fc228e20abc3a901221a9c0ab87910ebe27ec3f08a3a82af02444fd857d0ab612ac0ae83a9111a1d8444887cd0fc21f7451a8a43146e03fc70e85bd103225945fe8e07073e0e8413b8e9f147a0f8c3bb83eb02ae387c2f181dc912315f430983a9111a208e353875f0ec21f1c2778c9f073e0e843e28dbf04ee0794057847f029e183403c8009095e)) (q (ReplayFast.packedGroup 6 0x8442078d0a93eb2e741d18713005e1dcc3ba87b30c262a3c51083bb13ea298c3c18061076216f457549f58d2227d25ceca7b005d0e8e0178a7b005e1dc41d18a2a96d71a843c843a38eea00bc3ae8ec907462cce3af8aa895d735046d443a394ea00bc1dd83b10ee6054c3fa868b0ebe1e442ad8c99151e15e41d1827d13fa0d745568a81072e2a6c2de8c33131f0fac21d43a39bf20e8a4aec3b10e9a0dfc44d8899108e20546a281608f6b2bdc1bf462d9a922992017ca87005e0f7e66a8aba81cb29d46f287b4805f1dd45138773152a1dc45588a4107621ecc1ef83eb07e20ff41fd8e6b13b227dc4ae8c9514e200bc19583531bda2adc0728aa10c5a0184532847918362aaa072ca75013e379410885d903860704072818f0f6b247c0038bda8c5b03fc1d8874b0ad635e447a881b10fe058409083a7199a2f8a017c7b5192a2574538809f01fe1d2c3a3874d005e2a846bc87d111ea206444e896518f20dfa017ca75192a2574538809f1bca08442ec81c30382039448f8007007200bc31647b594ea32544ae8a71013e37942d785bd154208440e181c101ca063c48f8007007200bc5ed862d860e134c06a893e87bf29d407f8775144e1dcc54a8771156229041d8828702a61d2c3a3874d11aa224c44d8899115a211c56d88151af22a8431687cd0f9e1ed455b898f14ca01842b68bcb02c22aac6198bc703d2071c09085b50b9211444ec8aeb16660f6473584051b4e10fc1d3835b063e0d7402583de966703740c48b33026d2bae34186d30dfe39dc325873d04b208cc1958296931f11e42bb868d14ee14345ce8ea514e2128c22e84d516d6032403e462d9556263c520874b01fe1d341d888d511362b6c6bc8aa10e8e30c44ec8211158e259463e85af17161b043ba8a270ee62a543b88ab10c5a299474b8d711b121a1c13d8ab7123e1b2c23089f704a2192a316ca750ee2263c3a683b111aa2b1c4b28c7d0b6a16bc5c584c70d821d1c61889d90e9603fc44d8adb1af22a8444c881511ae211c3ba8a270ee62a544cf8a5714e601842b68bcb02c22f1c0e3812108a218b432582330aaa154c575804d0c0217e464281fb0612218405788c70d5e1b1c53889f70a1235324c7ca410e9603fc3a683b111aa226c56d8d7915421d1c61889d904222b1c4b28c7d0b6a2e2c26386c11132205446b88470eea289c3b98a950ee2295c539855b0aee2f1c532845100c22f2c5558161038e0484316864b04662bac0fd8861118e388c3638ab713ee103c4c74aeb817e219e14b8259074d18b65588a5714e619cc3418ab71c46238c4638867119207ec23b80c109250e6e57586910af23ab4316879107362d52316c6910ec21d7c3164ead88f21a443374aeb88f22baa752c68d0a1a126a74dc56d14c936a63a580ff0ada23bc6d4485190a2062274bcab1152a29945d78aaa89db0efc27648a38bd2228a747c67508e2159c09581dc91c311c4470485d8dda21720fac4fd03e939e640688cc9ce7082c4ca4e6181de03ec40642a9855210e2589c4f70cea16f43c987d51625397609585969cb711c429f4e518d921ec2725c6c90b961ec20d5c6cb0f5106a60d581a90c3d390610584389b5f36bc1c14dcd9b9a31d271bc7511a2538d668788dc9c5f07a421e427f845e09fa019c03300f9389611d83829c43098c1c7424b849600d41834a4786d2291a70fc5750a9d29d67608a7498eb0eac63a4e1d81b20e5270dc3ab189d385e1b681230729384645788a0930710144c14dd983a6057a1cbca8101fe26ea1c7c3970e9a0e3a236c46d1bb138161d58a269bfb13742ed4beb81fe16f42b587a712d6259444e881917d5225644a815e940b1dcc5024df187760e7a617cc2f0f7937b6190870e97630f045d84de781fe27025c7c10501ea2e3c7084de5881224ea6f0c76115553766252849d0d2211fa6e9c713148a27a26e3c36117b936fe4f48aa70cee2aa2522caa90cf6298a51cc5810b22281a3efca450fbe28e26ddc05f09f1291e20c8a46986f12c461b4db795862b545bf837c9b5f04044ad4da981fe14b26d2c0f11991368e19c8331182d1c5e3ce85e70f721c5c30d4d938b7a35ea6c8c74309a61cf26bfc5bd0a6535f63de831b0f7135ce0fb805b02c535961e6858f0f2135665658ad51d1d35465658bea9a4b34945144d2f94421d7c5134d2b8f32308c56e87ae9a5306541f14d258eba289a233c25308ce00f2690c82d107604da276c4ed0f21347e2e4851d0abe3272687c23f046e2012684c3b90741340e03e8b3c99eb1c1c39e4cdd84b23372679c2d50daa1bfc35f4cf18b7e040c28e855d18211aee35d83e899db0f2403a817699871dd4676477f876e1dfa650c339198527e61d58ca08b2f0eb46ec4447888e27e227fc34f1ce5139e1d68de4801f003c2cb44838b7a1f443c987ab12be2c3c6d1855d04ae14743b985e90a7e259440c852b12d224542418b6d06362e0c0e984e70082187c30d80c11026232c23a84bd102e239c37784fe99df34bc6944ced9a4a347a316c5770c5933861d78e0499bf0ebc72d4a5f876e297a66bc3af1aa12b961d78ae499a70d8466f48a58ef62292277c4ef1d8921261d88848998719ec67047378e6e38ba650c3611b51299e01f8a66993f139c71044e189c2330a272c4e51c69326e0218e5c991b11246f34c578ef6) (ReplayFast.packedGroup 6 0x444d0896101fe14a43f381530e961d345b78eab0f8e1f1454a86030eee1584558888f1d061c0c38489d913ae02bc55b8a710bb202c404c8509097619042cc848108b6137c36086e313ee0fec11d8ba5066a226c44c8adb11122f1c17780251313341c047488f8e961d344474407880e260e0088aaa927f0fbc4ed44078022101a447c5c907fa3042003c0111542223c00880ab155615ac07f802f00222af43a5874d0eca2aec2de8d79182223d440c83eb07f622744b289f706fe08cc00383fd07e21f343ea89d91cd62adc39f893b1305001e00887470e9a35ec6188e6b13b224ec6de87a7123e1b040038a89127d260e6de8da7123e001c5ce4961802225763b58a86911f0044411c255150d1a161ae851117f1162e3f28e6c877f004412ac76b155502ae0088a40809b00440178abc802300bc0a9875f0022013412a8aae809b27c4008c3bf0ebe2a5c342847d0022313460d401194f6162c1e58a970fc20efc3b0875d111e29fc026855b1c562acc50d83fd07e200444e48e6b0156260a026ca7f111e0efc342847d14f6162c2aa854f009a079459f858b14f60f2c54b87e10eba1d2c3a687ad01fe15ac66d85bd131e3042342ca7b0b160f2c54b87e10d4e26243c8857d111d162e54b83bf0b1611f44118c4d104629ec54b87e1077e1d7c53f86850f0e38ac51e46858b16208c02683bf08fa155448e8a9714f61d7c0a9874b0e9a1eb407f856b0b7a35e460888f507d60ff41f8889d1cd60dfc1f189d513be2dcc584458b94f62a5c3f083bf0ec21d744ae855b0f0e15f464a858b0d09257653d8a970fc225745b7882292bb1d7c447804d1536247453d8a970fc20efc3b0875f0e961d3454080ff0ad616f46bc8c1111ea0fac1fe83f1113a39ac1bf83e113aa277c3e286bd059e2e744a4870c911f29ec54b87e1077e1d843ae8153146e2a344da86858d0a29f2411c3bf0f031d7c60d404d809201342aa43bf805e054c1b983bf0f021a4c53d83cb10461e442be84ed12ba0954447495d877e1e0453d83cb0d26208c3c885790ab61d7c0178aaf0bc224743d680ff0022352453f401187960fac1f88e6b07c210ec3e286bd0696398c00882da92471d845404781877e00bc0a9878107520ec44b089e313da38cc3f5ce2b0f211e061df878114f62a5c3f087eb0af215f4715875d0ebe1d84556874b13d228845318a9b1486370454047eb94f62a5c3f08781077e1d843af875d0e961d343c8868b0d222ab44f48aa914c6018471987eb1441212662685ff12451e063af802f0f022abc736875d0ebe1d840a983bf0f0e1e1453d83bb1cb22ab40178aaf0f021d2c3a68a2113d22aa453180610fd71fac54080ff0ada37046038c33181a2a6a3f5ce830a6e19340a983eb07e20fec73583e316de1f1c58481e30bc615540268a9b0faa21244f943bf805e054c1df87eb04aa25723f5c9f1077f1d7c3f583bf17a62a724aecaa518250efe3f583bf0796285a3f5c75f13d2208c55a8a970ebe39b453d8e830ec2268c3f58a8f148a298c3bd80610ace28845408c9901fe275c3e3895d0882180c5ca89de93471d843ae8153136a1a144d18a85157235c454f49a38ec21d7c0a9891d15361d1c3ea839715023014547468587d61a144d189f48fd71a443f54ab58ebe312a4fac3eb07e20ff473589f507c61f1c0ca818f0c19278e4f187e113d9208e4118a978ebe2ad250dcab31ae2286a53eca7d152e35c607f8d498b7a30ca6a2c801120a17da521c3eb0e962a0407f8aad1af228ec47a881b1c5e3a4a4d1c7c5193239c2342c9a314861a14680ce710f8933364a38b76956b00bc5574a8383a6058a505cab50eee2a623efca0b0fc21f7a53eca830eee29f264ac57d0b162a3263cc7030cd530360f485af19712ace55987791451286e50d8779150528f65538779144128de51b83bb143b28746064a37946e1ddc51e4c4b94760eec54eca210ef62a3a546ca9d0eee2a3260dca8f0eee2a9a50ec77914393036511877b15212a5e6068a96943b1ddc50e4c0d8eee2aca4efcc511a02277a0a6c14d0a9d29d6312859f0bed260e53a8982967f29d459f4a6b94ea29aa5f1ca751d0d2f6e53a8c0c93fb29d44fe492194ea24825cbca75172d1dfe53a877e8e6729d43994b7394ea2dca5ceca751ce92e6e53a8b9a868f29d41a348df94ea237a006ca750019005653a8014931b29d44c64b9594ea2f6a4acca7512b1005e53a8016934f29d44d3494994ea25225b0ca7516c12b8e53a8b9493af29d4571493f94ea24fa057ca75015d27264e4877913ad285e50b877b146d24660dd81c30b52068a424ca750ade018433d83eb17b602bc21f80b103d2380448c89131036234c4248d5f18960cc45264aeb813e0bf426e8039038527d64e4877b13a11a16514877b152d118e371825108c6192a017c7750d0a289c3b88ab1005e27ac13b89f5073d28ae5a78baa93eb1dd43428a27005e27ac1db8a408d0b1dd476487710d0a28aa44bc0cd01a60af2342c75f154a00bc4f4439b8d261a144f4402f87362aac3b0802e8747225c1bd439b8ed600be3b8802f14560e6c540875f005d0e6e017875f005e0a1c3b987750f66054c4fa83a3151e28841cd8a9a87470e8c3898a4501fe2e7401783b10eea1d1c3a68a211536298c1dd87f700c215b43ae895d155a34043e78c3113aa)))) (q (q (q (ReplayFast.packedGroup 6 0x3272169c7cd077e004460e87e715421f9455b87db1576030c2608093059a03ac2de800713821d2c3a38ea716aa29942b48c9d07d60fc41fd83fd1cd627dc4ec8de510910b3660e8011000e270451b89a10e8e1d340bf817b028205cc53284f7059a27ac702867b18621ccc4ec89f7172a103c21c42cd8d1217844f141918ad200444cf8a571c0a2ecc4b088c908ed05ce3438baf196e01dc19380ae812714a40088aa1000e270454a877b144e05cc2c9809302d60e82049c48102e630740088a950ef6289c2ae85bd000e27043a58747074204ec0b8813f01ae11840728c050f56040c4b5896513b2222c40c852b012627ac4c789b48127276400d877b144e19940588093007a08cc12889f70d960cd417784c5131103961f583f107f60ff421c8e6b13ee03944ec4173983a004454a877b144e001c4e087471a1204ec06b806902fe03ac0878c0502d30ff44ec406980d2199206bc91f04f60e7a061c011155600443a383a90f9a1d3460e83bf0fb62aec2608c3113b2001c4e083b9144e1dec54a8b2d13d610d4219842d0fca2adc3f38aa10c9a030c2ad857f02e605d453284f70cf61ccc4fb80d702d2247c128809b124105a64d082d304920b3430581e7032227b45de8a7081af00443a3874d186227642de899f14ae035c6de8e6b07e22ff40b48c3312ca25a401382371a1e234c48a880d10c6186c31288cd039611dc6dd8c1e82d31d341f88d9d17f9030e008874707521f343a68c1d077e1f6c55d84c118622764294800713820ee4513877b152a2cb44f58435086610b43f28ab70fce2a844d080c3028204f40b4816f1306299427b867b0e6627dc166891f04a2026c0dd81c3123200f40ca84d50bb50b366f28919012e02bc38582790599260e23c868713ad030e008874707521f343a68c1d077e1f6c55d84c11862276400389c10772289c3bd8a95165a27ac21a8433085a1f9455b87e715422d5453284f70cf61ccc4fb80c304a2026c0878921860e06ec0e185a913d9030e0088aa114ca15a455d85bd0a52001c4e0874b0e8e030c0758107193a247c1f882099bca39aa061c179010202a40618209037630dc2d489ed1bfa2b5c16888499b7a247a3c0c01112b91cce3a383fb1b1513060088822892f1d940088aaa88db03ac0bb4467979a2a521dfc011183a001c4e08abd018f1dd45138773009728dc54a402f8426080c0574011983a001c50d802f00221304025858f1aca085c0638a1d0bfe313431f849708f9031e1e6858f0ebe085c6b28761130632ec64c8d090f8a0e7c1558733064204fc355870d050202bc28784b1001601dc236404b983a286c260802f009616043c0404b89820f34003802f00221e443af8a3d193234243e2839f0f8e050c09f83270c1a02bc25b82130e1a1cdc220402f805e13041e6804b0b021e44424891d09820f3402585810f221a4434586930ce600bc1df87610ebe0dcc3a3874d14c627a45548a9b150224b427b87d51862275410580c71b1627cc207843c809700bc3af804b153a1f143318df0818f0fac21e404b898200bc3af8373153a0f343c88a390cde012c7418b5d1aca1d84552892104f61f1c6cd80a7042604ec0b581710c1a110425784b3172a031c23344c18ebe288a1dfc3bb1c661e42017c0070ebe285c53e8a17000e0efc3af8791144601345214011802200bc51b84c094fb16044dd4a1b983a286c3af80070fc226ec51b8a4394421dd45574a3782863422511c0071375286e3f08a178ebe2a3c3b98aae877f0f341dd83be94171a3c7344a018db21b4c53849f58c0a1f0a246c8d1091927c61278247123d27b637186d714e10f3e1e785810f21278e0bd817f028201d405749d793ae19a24efc00d002a005c48549d78f82153a4e4c10f020e247a4dac3bd136926f62de895c936b32645b049a384de2d624c7c24f012600f24c1c5790bfe050c2a949618e9a0df41bd802701ea358a332cc99073e0e8413e813f015d142603b80ae89d736b43d444c1982a1dc43ba8a22877f27143ba89ae82b70ef427540ab8d261a9c23e404d976219945e7402f94161dc43b98a90802327143b889bc800f00bc0088abd1482013426f80070fce2dba003c01115560efc008800715420ea41b9899d005e2af452089d31206013426f85491342054c3a58747049e02ac532856f0ed62a1c07f87651576056c2de8c9d17ce1f543608ab706b232fc34d8ad11c5a280405744118c0a1f1a1dfc011155600441b9800713a629044ce802f157a1f6c55d815b0f9a2a8402684df07521d2c3a380ab14ca15bc3b58a8701fe2ffa055c9030a92093c1cf827314bd0136008800706e626744e983a917a5001e055804d002200bc55e87e7000e2dbc26f4007802201340178abd01561f9c0038b6f098101361df804d000e004455089a1150e03fc2b5850915621de45138a41111e30cc2de85bf157627643ed8411172d1426008804d077e2a1c55085091555223e1f589a1076e056c55d87db1a01142600880ff0ad62684003874b0e8e1d3434485e114821d9455d888f0b7a35e44ec8c1110322e741f583f107f6259473589f7185636f41a5824d18e2247c3e6809b18ed056e1db89a107fa056c1cf89d904e62e7226fca950eee2ac2260ca950ef6289c13b8407876e0e7a04cc4c10919001e00889eb130602ac003804d080e) (ReplayFast.packedGroup 6 0x29fe2af84711876373c32e49d795a62c3c4eb8a46806f00dc2344a7d8082348253ccb0111e5287607e8a1c94d31b6c3a24a49987633dc0b0401d803a2082521c3250e2128f62b580ff1a22369471a4a23862e196250ec05502c9286e2908af089db1a4c2764a178a3e14840c445bb8b7613d43124a139586354248cc36712312816406890c93eb256c1bd49e7889211145248bc71365279602f8c9a93af33743dd49a3843e09a248cc0f5123114be07a852e93232394395498f8ac619e42388b9e885b17a42b1842c9313118432549839142255c090855292ef1474290813492c303d46644921832628bc00a44e189c21caa48cc521182123361318a4689432cf401d84a080d3041c03448bb82062b3245bc03708d501a609e806890d739e423a48498cf22992000c001026920ee6dd84e48f0303ac45b474d8aba2a1a3a5ce370a8109de13b8689169e2d5a3a3c115123d1cce03d83bd0d3e268c2508461169a1b3609d83a08ccb24ac45d462d858208c20ffc18f03fd044e08983671cf917862e18db68b17179c2d845758a4a03642a1454d843e196a2a5c92b003105be2e4816e8a13040c67887531809138e5618acb17d1137e1f0839f09830c8c5344133907604ca0ffc1ff037508be11784c0898b01040228544808f011c284422f874e08bc1f044c1874e0f841918280892f16fc0818c628227343c089446d8bd237da21ac4e319c910ce020804518762642089cdaf06f504260848113123d10b63e98e8a8823279c24189e4859b14744b88977159623ac7064173820e043c48b416f82061e4c6188759193903a66ad8d8e818f001c5028a128187013c0bb4069832603a2008c4330f8d001e0038c1d0022270416680c3000e00444e089a1183a031c55e80691d0600ba034c011155601a40b78011018e2af406189a1183a11040b98ab70e062b8c0c8c60b0f9105ce0b78c1d0186110403485370022031c55e84971576001c4e089a102e6156c59285750af629945438aa10b7a1f542168141167e11b44f54173818600440638abd190201a42088a71183a125c55d84c102de110400389c113421d1c3a68a3702e612040c88141172a2cfc4fb89eb0d9638145738ac712ca1ebc2d789bd19722a820c8c44102fa3a9c06580810d12178421a41738a6e268453286cd02e6050426f4069802201a45554093880a39aa034c011183a268400389c1018e2af40b78a950ef6289c06184410b162adc21e83eb1902125c55d874b0e8e01a42ad878101263aac53883a1027604fc06b8b9513ee1b2c2628be70206276420285d9032113162d785c913b210140c8cbb71d5d024e0088aa10f0205bc24b8abb0faa024a034c16f018630740088a950ef6289c21e83eb0882125c55d8007138226843a3874d1a1204ec09f80d7172a2cfc571806913ee27ac55b817f04761b2c0758115021e0e0454389d9158e1724435416f80222aac0088007138230741dc8a270ef62a540b78575150e125c55d857b154216f45928a650ab62cb44f583a9018e2af432680c30e8e130453c8c33156e1f5427b87ab12d625944b4889d11a624545b1861b039606420b7c01102de2aaa260c3eb0c5a10fa0b7c0c30022031c55e8c81183a001c4e083b9144e1dec54a841114e213042a5816f0d9a29943328011183a001c4e083b9144e1dec54a80c3018e2af4640841114e2152c0b786cd14ca130424b8abb087e0fac39985e30a9a17fc7378aa1098a2ada399c0c30022031c3e38abc8d9b1a1c23c845b0941152e0618011018e2af42608c1d000e27041dc8a270ef62a5424b8abb09be152c332c011183a001c4e083b9144e1dec54a8b2d13d6031c55e84971576030c3e38b6f0c162a842de846c8c5b26841fd89f719c62e522a5cc81087e0fac2a58ab70e061a0c4fa8d9114e1152e3e38b6f0bc62a84262c5bd0ad21f5427b8e090989137e6398a94898b1d1c3d587af0faa1b0455b8683191111b64d0832b172a2b8c4fb8ab707f619ec3ea84f70d962f7a063c011183a001c06389c0886b11043e380cb0867182c05743bf8d9a023417742d386ba1d12061c0070022270460e80c3059b137c558877902d728dc51340c38022030c55540e584ee2f8c15e40c3802230741df87e715421f6c55d84c10b7a1f3400389c113421d2c3a380c30426082c10180af13b21c2c08183fd180a327454a85690c59030e0088c1d077e1f9c55087db157613042de80c30fca2adc32687cd000e27044d0874b0e8e024c29b82cd0ab615fc53284f705a610b42a5816b02e2050409e80e50f5632744b5896512d2040c44e88d3103224544ec852b16c6186c22881cb032227ac34485e113de02bc138898f123d0646008899f14ae38140c8896100be218460f442d85a613dc29b85bd000e00444e08c1d0e961d1c21687ab193a257c4b5896512ce25a4082810301ea22b444e88d31032239448a89d90a562d8c30d84510bc611b40088a270c9a001c4e089a1133e295c53987470e9a013c0c889eb0d1201bc2f08075015e079c0c0818d031e247c735821d04e2091c1ec88051616192c6ba86e90d82117a216c3eb07e20ff473589d91b7a03943058b7085a7001c0088bcd13810b363e683bf183a1f9c00887e5156e1f6c55d80c30982024c55085bd000e27043a58747059a03ac1698141027a260c532856901ca)) (q (ReplayFast.packedGroup 6 0xa12338c671154d19b63368aa68cd719ac553466f8cde2a9a334c669154d1c0e3818aa688ff193423f47118c9a1c42141c64d05051aa632686a888fb193423e46838d062a9a345c68b154d1ab632686ac933326843af89988e771b4c39d4dd386b21a6c3a24dcf887e10f41a583d28a1716d42854dc787de22ea657c061195d36de1dc843c99eb1f143e38cf5185a0f8267ac013163e0f8a1a1c34319e906ae3cc81aa9b630ff42e484e29b5f0fec3658e269b5b01ec0a18c47169200ba6d4c7db0f8d087e1bd879f043d369e05c84929b3b13f419c872c9b1f17a412b8541024234226bccdf1080613041f04d719d462b326b7c20b079201ec2bf817e82db00bc0b68b489acb01ec1e482be988f15fc62348e78f2e239a6b1c3fb0d9638c26a8c36307e20dea577c40f16f62bba66fc405087a337c5ce4d49879a0e42695c3c9087531060378c4099cb2e7467282cf03660c0a690c233074533de1b183da8b130f342c48790982715bc0308c12806300c406a4b1d8f3e2c720d5c3f503552ac609381eb02bd2a9e553875f1561337e1a4843a863b16fc5ec42f185e20c7416d45659032159257cc3d915f21ea261bc7e10f8d14fe2a0853f024a21aa5b0c02908ad26260778b6090e301ec34a82ba8e93399c3a4836f11b9217634f898890371e7c163885c80cf04ac07f8361000e23b447a8ad304ae227440d8dc7072a30ec1bf816102be30dc18b8cdf003e02e403380a508e221c41454c99800e0d8c3cf8af097d304f42aa4b998b861f5467b4a1198ea2e645fe49cb9d4e3aa2359c3cd19321fd43c88d9b02da04fc571844087231a845ae4135872a0e440e98134843f33740138b5107b21eec359822101b6001206cccdd004e10645c08a4716a21eec06c821f1969271e3b08254927f271c4e5893e938f28441fb89c6934726740958be885170a2c4d1474b8ee6095c587874a9a0f1bc4680c2610cb92e9e02f8b3b86720a7a59ac41916ad24e63cf893895af08ec14c48a588e2229252cc79915e1283602e81f702c508963e8822481fb03f452c49358cf22b5a489c4710cf2098c1b0800706f6224c44c8ad3124a20545d683950cb62e9c210841f025e19145064547819602a428885468acb244c2b248a39bba2cd2448c3c10b021e4434586a108fa2f3a112c5bd0eea1e4c2f4851d114604ac59d89350842107c0fb890111f220a44548acb1af203f4112448d91221232198c33906622c6a67bc6cb07fe1ec265ecacb15aa32f2635c23b06c20eac1318c6b174918b612c862c8f7b10741ec81d10f792ffe3758bfe99db0b544ac830299cb10245ce82cf07c9338e2b58e6485b30b641f04cdd88360f5c18a87ba99931b8c36b8014998f12bc25b86e6808b150429f813100892bb64928ad30dde19dc1318aec99770d846184a698d3629a265cc1d512ad2a0e0e48a828db31b643a24cb7825625d2659c7991cd5225644a8acc995303dc566433f9d3a0cfc15b4c95968a3802644cbfd15ba2b62617cc2f15992bbe57780ae99031d8c63bc76d155531ce07c8ea0977f14445df4c638362132c3d74a1586c20d8c50a4c5780f2127a606c799181921ee43d829698a7178c21a4c4d83aa17d2625c6d90d321cea5f1c36318211af635e83250e19142e28f852c846b08d412e822886ab142c1aa8be28867158429b843319ee33fa61bc1c91bb108967238db1044a21a2619c0ff169e1584617c12b1129306e4498257126930564f689f6963f16ac58f47498b8a1d22546c6bd06b51d2636787b0844b1d24112839489b31714728436f8f2e2a32136c36f058a2d42118c26d046100de26c8036981b0d8c6ea8ad892b7256c1c1c10504820e0a4adc80512b608e45d24b0788b6303253cc3910726099c1328bf08acb159458348a3825615942f488a2816f02dc0d848a391462f7453c8c56982703dc5ebcbd70705303636c864a85d71acc1754c0b8d9e1b1c47148e78b6a147c64e4501902e239c2804bff8c86195a4ebc77513ad2fa607b896e97c71b7c3a24b57961e2b4c3cf8c2f1701167e2cf85230a7d0bd6003889315862c3c6b782f48e8f042c3a3480786c639aa099c8070265279602c89e4822b045400c49838b5e361a479c9c916ad1b165878ad303a20734479839285eb1dd44c1403f895e0bd200ec03f00391ade36286b6892f157424b446d8aba11b25cfc695173d0bd605382f4859b158c16647178fa61c5a586c7711619263e3bb898e81cb0edc07248df9932237a5dec41f198d29fe3bb8a7e803b02cc00e416f87fa05ba284c3fd0a1101362c0804c88f71ddc23d46b78f421ada5d9c3f51951264e3b9899292df001c4b74bb18fa2302a236c77308d92e7e2bf8cb296e71dec72e4a3f800e28fa548c3f11a5525ce3e789728b2f001c2cb44358eee2a42022c04508692486204892096e3084c6764957800e255a4aac00712a922de2408dd28647136445b427f864609fa5b7c0f516c30d9c1be4b5983020f8a024c049029602ba19fc33f015d2d5e0e1809b123d217e0c4884b10bd2d3e1b088d4960326e4510426b9a9e09aa111c22304d12b5e030829e95a32b741c14ab98eaa196255ac07118a50d1e35283471d6202ba2a4c9030a912ace0a0817c954b01d40bf4a9f810205da54bc67913d52a4628e855f1cb52a362da87aa95131b2c542c6ef1879) (ReplayFast.packedGroup 6 0x379c543422b84560a0275ac5070c81375e07f83b11bae0e02759c42b0c81035e684813b01ad04ce02081cd0265292e0568a4a9d630ec419a823b1bae06d273bce771b6d3abe287849c9d5b17f431c4eab8af6153a754c141167d3a9628782190c7d3a8623c857709353a762bf8601015e011c28784a29d17085c0bd4e8795c62fe2741c50d0e8939fe31b864103be086473ec0af15c61c143a14b578b1a085c32049138756244a53cc77914f122ae3ba8b56808b1dec022422591560892033c3ad00cd268e1b989a298270ec46094af98f322be266ec79f19b91ef63cf87bc985f0eb46174895875a2252732c3fd1cc932be33c8cae981b001c60646c58eea1b12588c771162139de1dc8e5089f315bc27c4e5b8eee396a5e4c3b11791341e33b8d06974f19ec5d34a0d8ade2832619c3ad186537e61dd8e76954b0f245524be98afe2fa249cc77512712c763ba8b1c93330ee44cc4d49876e10f2625c50518952d3e1d68b4e99071f946fc4a9b8fea352249fc3d5127d1fee34d8c828c27184c3fd45938c26164a2cdc6130b35086e309821a8bb7184c2ed45958c26165228bc6130a2d146e309851a8a2b184c28a460f8c26183a306c6130c19177630985dc8c7f18fc54d46398c722a6a31ec63d153518ee31d8a9a8c6f18dc54d46418c822a6a10ac2151535086610c8a9a840b081454d4207840e2a6a2fcc5f9153517462e88a9a8b9f173c54d4217842e2a6a315c62b153515c62b88a9a8af715ec54d45778aee2a6a2c6c58d153518ce3198a9a8c5f18bc54d46358c6a2a6a289c5131535143e2878a9a8a1b143454d46298c522a6a300c6011535180e3018a9a8bfb17f454d45fb8bf62a6a2ffc5ff1535189e3138a9a8a0f141c54d45d38ba62a6a2ecc5d91535140e2818a9a8fc71f8c54d45d78bae2a6a3fcc7f9153518c63188a9a8b07160c54d45d58baa2a6a2c7c58f15351fde3fb8a9a8fcf1f9c54d45798af22a6a108c21115351fc63f88a9a9ba3136c6e84e7986b210fa6d6c4790cdd3626348857d1b1129ce1e687e116b929b6539875f14d92e1e1fd8b8693af10644eb4cb1880636b24accdcb12b20bfa4faccb11a1e04144fa4d8988f205366c48013029939de3f0844080231cfc00843c38696102c1e14e7588062dea06cc36307e21e640038bfd19120e8c4af8ad3115a2c3c06c4e7185aa1b5c1824cf595aa2b2c1ff85c91af1335e66b829f00b6204a4a4c7e50e7e252467a4e6f85020e7a736c27110e129661b48a58954b084c5524e6984262e6a1a6c67508e20d324a4cb9d12911bee18d86fa9ccf135426884a49ccb040c2e48c109cc709643374aa18d0631e251cc3cd0f2228e43374a9b95361d7c5504e5d87fa17243d84e59827e272a562c3f115892c463c986770d960cd437787cf162139561d788cc8fe71c4c3f94e518876080c5714be988f22fa23e1c7030f85391e23786569c6f01d40be4d3182ca05840f88bf084d3291c5c08269024634c271ac36307de0dea56bc33515ad38ce1e483a5167d38c609f80ae9c4b0fbc1c0438987121972706c275015d13e602e84f897630ff45d8415784ae24940ab4ce18cf2098c03083610762001c5758c07112622640fb8925102a338473f89348fd31fa45fb87f29b5b10f421d8203172908c616b823083b702bc0ed8438933326646d6416d933205b2577c99915dd337e4cc8cde802326640084ce593323392676c99919d90cfe4cc833e868f26641a3473393321cca017c999005d278e4cc89e281cb26640724b3f93322cfa535c99914d527f64cc89fc89df26642774b9793322e5a3bfc9990efd2e764cc8b9c9b9726646e54b9b93322e6a5cac999172912ce4cc84b2969b26645a644b5933212d24acc99912b112b64cc84ac934f26644d34949933225225c9c99917252b8e4cc8ae2819f266406740af933202ba704c75f156d2bae1d58acc836b0fe4712403f9332102426884db0136063c0da8b9515d60c1c167803f015d349e2f68d270c3d315e352851118ad380e07b8e0187fa2b320a6c14d0aa937f62f187be9bf31c1c3e44ded8b92040c1fe87590702226c5638adb12ca35e65fa87ae8eb31d4c3ac8be6954f0cd4635464d8c9a35e2521c64d1485151e32685468d7b193435e487190e22a9a63ccc79154d275e4eb8aa68e371c6c55344df8c9a137a13bc277154d08be326822e96172c2c5534bd397a62a9a505ca0b154d035e06b8aa6809b01345534b9f973e2a9a072c0e5154d056e0ad8aa687370e6c55344c18c9a13022abc557154d28ae5158aa689db13b45534dbf8c9a36fa679ccf3154d2dd65ba8aa6985730ac5534b05960a2a9a5b3cb67154d27be4f78aa689ff13fc5534a6f8c9a29ba6eece03154d2c5e58b8aa694ef29dc5534dd99cee2a9a6eace6d154d365672a8aa69b1336545534b9b97362a9a660cd89154d309e6138aa698cb31945534bab97562a9a5d7ccc1154d2d565d78aa693432d54553427984f22a9a13ec27d154d09d613a8aa68ccf199c553427184e22a9a13dc27b154d11e623c8aa68e0b1c1455346638cc62a9a385c70b154d1c263848aa68dff1bfc55346ab8c9a1aaa330c661154d1a3e3478aa68d131a2455346938d262a9a34ac695154d1a463488aa68d0f1a1c553468d8d1a2a9a25cc64d09710a0632682808e1b193438642858c9a))) (q (q (ReplayFast.packedGroup 6 0x39403d89990d4e1d843af859108fe1282109c10902160ef4366416d86c6389200cc109077a00640a18b49054a00bc0be81770b0200e42a4401982123c3c09d8019021727c455540199e1e042c0b6813f167e04ec240810901ca0ef42c78df904260e7412782470032095448b439d877a3c3c09f810b02da084c0728b3f1bf2163c0b98a8e84272cfc3fa844082e72abc4958aa882173c4408582131369042e08483bd02fe00e4787813f167e04ec24080e5073a042c48f86a916c9042e085839d02120ef40bf80391e1e04fc59f813b01ca37e40b982a71be105ce1de8b650ec61d840b9811c873b0ef40bf8e3d021200e4787813b0739042e0858f0e8d53247c12386a8821704241de817f007204ec08587f7073b247c1238aaa854b04241de82a50739152e2418aac82e73a0c0b981070a951d1e71883bd17991cce5928a6114c9199634d86a315550d3634d8aaa856b01ec2c6817c84ab199447f410b877a38cc220410982122e8c4da410981ca0ef43e68255056a0964139826f005e2a9407589fd08fe38c408487e5136a0e843f387db0fc20d5c09084390e8e256c55d8ab707d61d34602834d0e6504265fa8255056a09bc1398aa5005e27f471880e508fe03ac3e6810b0fee1fc4084895b13922aec50789d90f260ff468f873394ca1ccc555410b84aa0ad41378273154a00bc4fe8e310f9a03941de85e902161da43f787ed141e1d1c4ad89c9156e1d344ec892b092e2994476807b1bea1d2a085cce701ca095415a826f04e62a9401789fd1c621ddc71b810b0212256c4e48a0f02d2120a085c0eb0fea042c600855d0a3a1fa46c788ec9c6f095415a8273005e27f471880e50e2624ac309875f14c601ec5518e339d022cfa718ca950ebe2a3a4fec3bd028638dc4fe4aa5805e0ef45528e3102f50ad61de8e33056a3c4603a89b49a831fe455b4255877a095403d8d411c660ad26a0c2550b220ef41378f0f027604fc48f8b3f159f2b3c55542559a820ef45e68f0f027e05c459f82bf0f12164c59f82bf0f120952787c3bd0741350607283bd0b1e15ec3f387f90b06299454a8abd156e2a1c33a86ef1e1e09646a08a7e9e1f0ef4719839d02e20ad2786c5a70c19256e3a38a8682b7172465e40e581ca01d45cd40e581ca1a4c0ad8aaa899f2af43e78aba88d714d4267876b08d5081610a8205015d1d2656a895b0e913c2e28780ae9e132b4c63a4f0784e236b2329c2590ce61ba4329866a9e0b096408ac1211805042e08581149e07143432049ad935a0fc44e14e798ff239e2780ce7d0c793bfe1998c84992f163464b4efd83360f9277dcd0f10251506292812f0a813be61e48359087106a62de88ed121e2fdc6f4861f0352321a77bc271096537a677b861e8cdb09641c68de90cd9161e03d858702fd3bde060861a9d7b1fe410b844082bf057c75e816096fb20245be4ef590122422539c69114e53bce15e82bf04ea08cc0178e2907013bc63ef858f0f2130d63ea8c34964f1fe45934eef871a0c5c07b8acd1136211c5588161112a02e421242198432081c057870504ea2c2a776c23f01f62fba775c7f71d59065e1f18197015d3ba61a88095060d2fd64fd8abc8f6b15ac2de80ff17d61d4c3da8bf49dcf0ec4772c3fb19c5300e0038c029677016c59d4ee38eba2af24fecc5f13f918d63fc86349dc30c7c1424d978ff2365a4adcb6f12b53a0e087810711fd2fb62bc854e87bb1a8474141dd8dde24940ee8bed0cb9014602882a084ef10643cf8369000a20141ee8b51109e16941f7818882b7056c09d82768f8717ec3e14edf840e180431f4edd8c76134431f4d178d4e345a76dcb3f08813b6623c8c589daf15dc31b4ed5840e086405745478a2618fa019c50d0936128c2a380329da719ac3748dfd82420e346fe85529da31014108843e9d831f447604ecf827e3422765c7430e8a1ae438846358c6a110268dcd1b05011cde39b8cbe95bf1e6456f4ec78f5a2a1a762c2110ba218f2352c6a51d0501e603c82b89d870ff46174ec187fa170c1d14ead880610ea74eccf90af2281a53bca770b1a050c5aa84790aa209f474e4e59814e396253bc68d0b1a143453b84791d422d5458b84a308b609e400b804718b208147564e7d8ff208641038e7c9d6303dc758473b8dfe1cea75fc8c311b930ce09c818d03cd23ae23884f711ae23ac70785430a8a015c29285eb100a204a30ac00706c60df44498ad31ace18545ee8c3315fa105475ec0b919093aee28e855f0a593ae61d78d769d6f1f4c5bb4cd783aa1efa536ca6d19ad34c65368d3099c329b4670491394da244a112ca6d0449019e53680668e9329b43a4433194da0cc2605ca6d18152b265368ac88a0329b42804a7994da29e24f2ca6d13c928f65368a3c94fb29b453e401d94da0072643ca6d190d299e5368a66993729b464d4c8d94da3232410ca6d104103a653680e89b1b29b46c6442594da10926dcca6d1b711e8e53687a29aeb29b46ba4c8594da3212572ca6d15c933be5368cee9a7b29b469e4b1b94da2c6a368ca6d0da1173653685cc9aab29b46aa44a994da12a23ffca6d0ffd20265368808918f29b446348e394da238a407ca6d101d20b6536882c905329b441440a594da029240bca6d102d237653688dc902729b44094c8b94da322a5a5ca6d16952fc65368bf09bcf) (ReplayFast.packedGroup 6 0x17ec3e34acf84b22a741318aa1156e19ec74b877b0ce619bc237829305221dac5438a49154b1db45074a49825603fc2b08a48953b2aac1318293052219cc12c8385050e28ec3b08a81154a29cc4dd8d89151e2a742b0812b0ec619bc766846f072e2922552c67318f229123bcc7791cad293e5278eb687df0d8c1f78cf091df03fc4b0812311dd2a2619a8a88912f093413745178e86364428b88970152033453fcb650509135625684b30bb5127626a8e670cc2127235bc6430d6d29b60608da694cf081431f4a619d9a283a05ec4f7118e2c6c4648477017a124c01080b916c6111252fc36908322d4212ec64504ba3a22529cc9104dd28d63cf8419119a2c0c3df4a238b7a1e9a1b5c775084234f464d8e44829b01842b6814d0aaa098c090893506d602fc0b148eb8eea2b4c5878e551702291c12c8ed2863b0c7430644f988e2235c27c87771b6a04ac132826711d5286e39f8144940b1f746ea49fd86a609ba4fbc32b066a27ce21f89f1880609ba4eec0a7040607944e5435586aa09ba388c50d0d421fd41a983dd0e861ae473a871086d7098c3bc83951c420dac20f84211a7a299c72449db8dde19dc13187790d960cd45888727083e10844a1894f15a621fc70b8a6c939f157429549b58fea2daa1a2c3c9087a00bc1a2843a8dc314343468ea088b31fdc3704445888a3afc22c499980ba124c060816292b7201409888129237179c6f749178636288a481c571166923fe19b8b8c806b00d408d488f86e6274c4e0481b933a27023f8c56f13811fbe5298cce8fdb024c51347e98f3e275a0ecc1ef084207623edc36908321e7c1ec8d0d16391f662c6821702fd1e762e18bd88ed32cec58d474b8b56078c30646c59daa18ec32086031e15076609386c50bda0762235c46b0c811c663ca879711b91c361b68e1c8dd70db450d46e18422110a366cd3d15c91af62e28d368d531fe421e86a908751aee10b843c8d53081c57146a58ff21a92353ce4b07fa38e40898e2311b917563238af08b171a5478345498bce1e742c58d7d1bd2349c643452f8cee31fa28dccd11b563612275c56b00ce2bea269c6c3147912861318c02883b0f2c51a440787761fdc65f8ae30c061f1a1d9c7950dd613aa1a6c56708e2167c2a18e5b118e04a472f42ab994a2c8a151cadd144909be4fb875f13e5084e2c18e8a83c31f3c0f040939902024a0acc1e5074105163fc82a2812727ac1d984a1028a290413780931045039e2b8854e8127283c1398259076e270466c8abb05562adc0738abd099e084c76a82af05ee024c2b6856114ca2a541db8acf0a91024e07f899f14ae239c0ac89d9081e27dc04986cb0f261bbc07f81e10356106c20e893712be25944b3824104722c3c40c88e51a260d342e2840711ba2c6c56488c3066e14bc22b86750e4d101e321881a869b361c6d28a051a5905663c986ef01fe001c2e4815b02b2039449387550a3a2aac1198659152a19d452f8a6485ef0edc21c42af87d610e2109cab7099e2af455d8a0f0ad6184c035816f19c627641f58b9681cf0aac66c8abb1382283c07f8273111e0abc3e687e70ad616f475180e704662f92073ccd9157627041398a0f01fe0aac44782af0fce16f42b587cd156e14a41db80e7173a29ac21c8e6b081e1e644fb8c050d962a545558a5f14ca11f42cd84f70233153c2f18e0a81cf283c44789c10ad603fc2de8cbd12222adc2948273076e276408c81f31b02385453285e304260bdc73583a107d21f2c0738953063b12dc38642f78b7a1e645fe8c0512d6259454a885b103215240398d1c855f2adc1db87c70882178c0f48b9d1daa27642b585bd0faa32f44888ae88557336455d89c1141e09cc1db82ab197e1f947168b9d1daa02bc4ec856b01a20324153834d057d0a9e11982a70e3237b2155ccd91576283c13983b705560fac1fe8439173a2762155ccd915760aac3fc85bd138215ac3e68abd141e03fc2948273076e120c0728a95046615241a68aab139e297c024847d0b361552155cabd19b22aec4e08a0f01fe14a413983b7055615ac2de87d1087611041f581e9173a120c63e8cbd01ca276408c8a9512d6259448882330a92216c40c831d1a3a13c41578eca85570edc151ced5088109be520840713d5078648d81aa82af110421d821108250516520815714ca12844f58cd5076e051455e839f167e0d5c1a2835905460aac55583b712062f6c48f807314be118442e847f0742127c0f284d30f8e146c3f34145828a0edc1d0414595760d6455b87cf0dde0d2c4fb86cb167e0edc19581450296078423f839f04de0a8c48f8aab0fb221742788729128a2b5426986e50d7606ac735415789420ecc4f58a41076e31dc507839f06b20d2c4fb8357167e0cac4e0825905460aac55b8675076e12046518a950ace055c3538abd12561bbc3f882071556175417b85190dc2192a2eacca3152a0e8409081e514fe18f42ea8a868d4f0e840f28da882af0edc6518a9508e2001c55b867515760fec3658a85157a0e8409081e502ae1f1c4a18c350fcd128652089eb076e2f4a1dec49702062d6a1d9c9eb003229021cec8c71cbd0d1e374866a8077315c01d8346854b1d5c3a783d884ab01d410a817c84271af43e5415d80de0572084c9d113ba120c4ed40e58f260eca00cc21301ca006457040e58212)) (q (ReplayFast.packedGroup 6 0x36e43218c17088e341a149c6c306621382148c35318e10a36286858d1cfa06a611285a70c7d01a6034883108060e2c0348b2b00d21d7c0d484030716054c0348293051a0a44131825f070a0a1c5f7889b108e235c56d8a51150211b42b58a8f02ca05846af8cd11b12048c5268c9b0856298a0d4c403071601a414682910ebe132c0d48bee8997054c1cb41a99136211c4498b0f050e0e14131806908061d7c0d480070716054c14982910ce60964540846d151e36242bc8a630eba336c335856d0f261ba46fe816088db04ac2b08160885703f422a8619091d100e3b08068871701a43b081a90806098c034867304b211b41c5875f148a2a043ae8aad0cde19ac6d6846f0dd210ac547438b8ce61fdc1c5446d94f601a20d4c069035227ea201c069080629ea227c96d0f7d10ae28e87930fa217a42ae8c248807096413180690ce61fd41c5ca39095501a60348aaa8597393c31f428f883210ec2018e6a84ef14740958bdd0ac22952112c50d16ad07363c9836908320fd45c08e1107b101a60d48abd051a0a44131825b04b2010c0348ce90f4a1e4c0e68ab7099e19ec74b82770eda08945074277956e1e942678abd04de09dc735876d14ae283c1f88d510ed62b1c54389650a3a388c2154277956e1e942678abd0f2629043b58a8704ee276465d8aa484ef100c69441cd99d201a413181a914820a3c146829104b6097c12c8043070a0a1c1c587f9039a39ac13b826f0eda0d4c2018ead07a6085c21f42779cd62af43c98a410ce609dc3b68a0f06c22e941fd8899158e22244b282ef0f5e02142d7876b0cd62a1c3828b371daa27640ca8405038109de3898abd0f2616743ba8a5718161b1c367888311ba1be446388350eda283c1b08ba507f6224c44c8b0f11120b2c3b58a870dd6203404380231a7a2c6c66b896e839b33a414682910c3e06a455e841906d229041c587f90e2633a43c980690b3a098c3ba8a5705260a3c14682910ce6096c12f8043089e2b4c4568b0f170211b4137876d0db60d4c507873d07e235443748b5107b222643df80dd039a13943d786b10da20b2413b84c309962204016885302020622272cb0f0f2629043fc826f0db60d4c39e86e90f7e178c0c085af0b5911b65698b81115a10641b487130f2616743ba8a5707ea1db45a883d9141e0b1c0e68d511132222423686cf05de13243d7446d961e237437c8809106a1efc4848c990a7a17ca227cce9051a0a444498574871706a455e8ce900d2098c14682910eda1dac50783611d8227643e88a870b7a0e2c1d183f11a5239aa034c76b00d108961b0849c80d3113c0d48abd0eea295c131825b04b2010c5438ce90b7a01a455b867b1d2e17a44b9851d0e9a206457f852d0a5611b42a0802910d501a61318291051a06a455e844f150e33a41c587d11482295c339804300d2089424189c10eda283c28483f107f62764735826f041633cc6f28a711392118c04f81bb032612b2034c26305220a340d48abd089e33a43398259050e2a543358dd90e0a29c43b68a870b7a1f445208385141e0d8476083a313b20fc41fd8e6b04de0d4c2318de5095a01a41e98a6a871716f43e8879314821dd433983eb0f56257c3298b0f13ae1eec735838b08020e8c507444f83522af4149828f051a0a44131825b04be0964021876b150e113c33d8e9714ca1474272876d141e33a41b08a710d5e290452b87930f9e127465d826f13b227b4207842b1cd60b54490895888571e4c1b0877501b235442e285b50856224a272cabd0a06116c3b28abb099e1e4c5528361197627642ec849d04de27b46a6449d8d962e1c5d2444f950e29043ba8673156e1fe45008dd914e2141c3a2835304de113c2408e970cfa3204674851d1266283c3c98361174a0fec449889915e2222441586c70d6a0ba2227c7f90a0e1d141a9826f15c639f45438a5714ca1d9455d8c810cde283c5038361174a3b7c300889b0ab615ec31e884715b627046f385af0bb203f469889d8885712a42ea4249849209ba0d4ca9d0ebe06a200bc42b08620c0a00ac017001a005422741a984c619cc12c8a9d0cd61c2c550828d05222adc520867b1d2e299456789c1005e12740d48ce9156e1f544ae85bd0eda283c15184e504dd0a8e36583fb05462fca272c5bd0eda13945078e6b0e3f36646a8461f92d622742bacd51154913963b684031276283c28489d9129636f447941a984c619cc12c8a9d0cd629045508ab70cf6299456789c1093a3a5c38587090dd219bc147829104b6097c0218a7115d21f044ae8a650eca2aec3ea84bb14822704017877b14ae11bc33985290a3a15742de861f035213943b28abb0b7a15743ea845b0976295c23780b109fa02bc2ba86c10d96192c1378c8108c60924507844f0a1230cc4ec45758a3a1ca44a1894504ae2b2c56a8d590a561e9c2ba8029100a1c6230fc5bd0a3a1f543bd81310bd630ec47d890111f2095c38f88a915aa243c3d3861f0ea635aa272c82909ca23043ca86c30f4e259440c8bf716c214aa574c25904c62a745508ab70cf62994339866b159e3a5c3bd866f04be010c3e38ab71482270424e8765157614dc23785e30c1a07143b581a98faa2a1c3a6851d0b7a37dc47d88f904ae1c7c56a81a914491276385802f0e121f9c2c686c515d229c4281849d0c7e180c0234ae98fce) (ReplayFast.packedGroup 6 0x1e7c20c838509061eac547895f0b021d8c49688aa86871d7453d83cd054e0644008898d0ec22a2c1158aaf070a0fac2008ecd06c23144556892d0fa216f41d142bd93aa337c70342a794f6163c1e682a68103002404080e2832306443f9858f01a229ec1e6841d054f1e4475e821715c61ce44ee863e832329ec00887f50f5a1d746978e7707d6033c3fa81908457394421e421b80222aba0c8ca8f11222882068ca9b14f5033e2a58aae8023004453d40c981ee1782008c7dd0e7e03241ae8ae300221f1c067860303ca366c068876115361d8c5458ecd03221d7c3ae843d07d60b743ee87b3007628a20c8c0d10ec63b343b08a8b153603243ee835d15c61f1c0f28d9b0c0600441ac89fd0852252410d819113c1086e73583ed0ebe0b720c8c7631d9a1f74143821b0f6600ec69240d181a22bca0acca8f160226ea068c83101a203263af80c881a305641e583cd0776120457189fd03221d7c4f48c5101a106463ee8d950e06064450341598fba1d7c50280c906562b8c4fe835913d219e43e38159144231ac674414b94fe0af20a2c57d1369032641880c919d10346510849906c226ec1d88c69195d03263ee87b3019200ec51083bb143503260a580c913d203443b08a8b13760ec400387dd0e020a9c4ef84e704c60514350850517f236443a286e90e0e1b0436e84d70d8a31441fd849b0b7a3a546e0846f124e1d5432f4145819227a43ee8701029626ec068876115160a9c4ef84e704c60d841cb83b1000e298c23e89b900c215b45478cad113d03463b087dd0e02052c4dd8a8b01a20a9c0a289de81a31f743d9803b14420eec20380d10c56320a0a2c4e709ca052c54580c913d226ec1d887dd06c2051411586a10f1e298c21d844100c20fac0f48c0908d908ae36e87dd06861d1428380110455139e3ee87030d163642272ca8b0fba1c04064814b137602a406883bb0f1e288415389df06aa36440a28702854f1f1c4cb85fb0c0a13ac547414593d2098c1b083b118a20fec5738a3f113204ac40a8a8f195e15f453140d182960e5c545855b019227a44dd8a510fba1ecc21d8a05028a0fac01d8dc105ba1d542be8ce114c503263ee83cb083a1a8c3b184410e7e13bc67487610ab63b345ce80c901a22a2c4ea82bf054e0af20a5c7dd0e7e052a24cc761072d08ae4fe822b186e27c44f981df0c1a16ac1f1422b9cd60fc41158a8f1376139c3d6439181ee3b0a16eca8f09ce26ea115c9fd02970f3427240c580160b74180403b86e630743d2875f1d920eec01d8aaf018a1f141c887070d6600bc39b40c589321a2c1dd83a109320eec0a58ae3197e3a343e287070e5e01245ce80c507761ff43e38b1f073e130411583e9130912661dd87ea8723086c1dd8a070f8a3654383839107422c640a74391802639ba10dc3bb072226d46cd87c71c5628140ac839f0e7e346a01dcc1d1d921d7c55783bb0ec210741ac8019140a32fc39f8e2b0efe29bc716821b0b2a029c5df8c5700761262533c7d50ca529561b18007115a2bc435a8cf694970bec0494a3986d235b46a54a2f9a4623b46ab45658aca361a507cbd11b563a4a388ccf9136909be3e78d7684130824137424d849a09ba148c29104dd0a3e147826e802f005c137415d82ba09ba16fc71104dd055e16f815694173bac13749ed9d5a09ba4ebcee904dd269e16f8a4a932b39c4137498d996209ba4a4c2df12910f0e1e1826e92ef3194137495d985609ba4accaef04dd0d0e1a1826e92973394137464d8c9a09ba49dca0b04dd24ce6e7826e89ff13fc137403f807e09ba490cced04dd243e73a826e91e70b7c66348df999209ba46dca6904dd0cfe19f826e8ff71fec1374883945e09ba435c2df15192196479826e90a73794137424b849609ba231c46304dd20d649d826e86b70b7c1ad482b9b9609ba3e0c8df04dd1eee4c6826e8f3726541374765972a09ba26ec4dd04dd1d4e4d3826e8e5b0b7c616470d929609ba37ccc9304dd1b9e5bd826e812f025c1374095812a09ba17cc2f904dd0bce179826e86830d0413742d585aa09ba372c2df0dc91b5e36b826e8dc70b7c373409b813609ba168c2d104dd0d2e1a5826e86bf0b7c1af42db85be0b6a182c30504dd0c06180826e86070c0c137409f813e09ba36fc6e304dd094e16f825285ff0bfc1374307860e09ba209c2df08251b5636a826e8dbb1b7c13746db8dba09ba122c24504dd0946128826e869f0d3c137435186a209ba207c40f04dd1026204826e8817102c137452580b6351a078c0f118310dc62bd863a8413103c73940ed841209ba070c371030a03b429280e11202150a368c0f7075a25ba353c0f511b51a362c7863f0c76134428c467d8416041c2c0813d02f5194e7048aa88c470ec40da431b80c227e2167c2cf04dd0c6618c831b12a9187e0eb8cb885fb0bf413746198f3635722eac9ff07c502e664380b9017e0a7a2bac51f12ee150641e88e2899f0d84267823706f5038e0be80e302fd14f610b83c51b2e09ba267c36106f62b3411f84ce8a5b143434c87448a5729d431144e5805e110219dc0a50675138656a86a6899f1c346e1446d8e7e3b52223c50d19f23acc4da442b8a1a1a3473e44038db609ba187c72d061e1c921c5c50d14cd093634f824d1ac907f6416886503f90d4e33b86ef09ee13f427a85e90bda))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ec0ca803f001a1b5449043558326220c0dd809f0e1a29c2153c853139230a443241d9955a2a3c5408aaf080e120a0a6ce690ea5051660d8b4e8213190431e85f90b3103462bb8ede80771bfc59340338a0e1b62008ca7b0ec20534549875f00760f1c7668a8b0066042400881450fea03440ec82a70f062abc1a3c7d11dcd0a9e20289fd129610fa0ecc75f0d821e0c5458033021215ac01d83c71d9a03fc00883bb028a34bc1538007075216f45fa875f03b21e4c3e8806117d628bc6ac88ef132e08dc11f88a11082200466886cc83b300cc54585bd021215ac01d83c71d9a03fc00883bb028a34bc153800707522fd43af87930fa22fac51787a71ab208dc11f895f12d625944508841132e076440c8cd115ca107c67740d180220344019803b07760f1c7668145151634bc15383a91cd60d1c4e2898113661d744e185bd0fa2036411d89ad07450d1e73580d1006600ec1dd83c71d9a0514545814d1a5e0a9c00383a901fe15ac1a38b4f1126226c56988ad108e2b6c5d48bbb1ace334468889e71052203c42687a306aa10645c083d9024606221aac0330ad603fc5a7889b15b63444003803b0752224c5698d67158e259445680111dc62afc2de8dc11af2285c35e8cf70d6229721a3ce6b080e247216fc189109a20a2165c7d11b250a9e1b08d2e829b00cc00880d100760ea41dd83c71d9a2a2c3ae814d123a27ec0acc7d107fa338a0a6c9c5135e270c1b087930fa230c20a2c75f00760f2c4f4403380660a9c2868cf90d42053453d89fd0fe610ac16581448067053453d89fd0fe60a9c1ee84030ec63b3436d86a10a1a1b7436a86c119f2056401d83a901a20044019847f0ec22ab44ef839705be17e47358ec50c6e24fc2d78ade854f1d7c0ac82a713d10d0e07f85c907fa14cc57b8b4e854f29ec3b08a8b0212298c2b68061029a1d8c766803b077628840088aaf01fe0ea406882a702422c2452d8e0705f727c41f142a780761e141538579029a29ec4fe87f30aaa154c23e86010bf20bec333873d1b221b544ef42fb829a1fcc3358dd90e0a277c1aa80ae854f05644f481090ec63b3401d8a7b07761d8454583a9000e03fc5478561140e28845318361137204ac030889f0d16398a0a6cce90ebe00440a68aae828b29ec2158144829b00ec3c3814d054e3b341fd8109075205643af8c510ec2034453d8a8b11ee226c56d80ff07761fcc17d8a631b1214342158a8f1306190217dc75f007605343b08a7b077628840ac89e90f261e1c1538ecd07f604241d48c51151623dc56389651132205444d8adb108e224c5878ad301fe001c34587f300c215b45c88afd02c2142c0e38a8f024223ac2a98e070bc6180457182fb12aa1efc12c834685f729444cb8793083e0e34768829713aa0ccc59b82bd901e302a153c2a7007505360ac803b029a3b34153c3c714f5056601d83cb14f5053601d814d077629ea0a6c03b0f0a03441b9803b07a21d7c62883fb0f4a04243f983a9002205642bc8761151623dc449889b11322b1c5698847102a25940a6850d1dbe2b8c1ee87430d8223cc35c8bf91486051422383e1042239ac3cc8b3713a905364f4847d155e298c4cb8a51029a28820acc0d10ebe11fc01989e902b2298a10dc8a3169d00ce3f980d1002233e401941458fe633e4781403b8076042606884aa8077042448e81450fa200ec2b78a7b0fea1d7c3b187611d9a2a2c2de821b1af60ec4703816f19be275210dc109123a05143e8803b0ade29ec3fa80d10ec21d7c54589e90ec616f417d8ecd01fe05bc64482bc828b1eb43af82a7083a29ec4fe87f504361e442bc803b0ada051448e81090f262a3c4ea899b0d820d0a153ca7b0fea086c3c88e9d007615b40a282a70ebe265c41880ff0822275466f82111cd611345c289e8889b0d8c0308679076208ec5da8c070cde226c44c8259108e205414b816106660cb40e38c84854f1d7c418841114f61fd410d87911d3a051401d891d01a2275466f82111cd60a9c17d83b113d10a9e07f8ad9113220545c28a51132e15b44f48c5100c20a741538e62885303fc1d68614882303fc53d87f504361e442bc803b0ada24740a281090f261d7c5478c73133623d4360889d06860d6431189e8843700ec2b6891d028a19cc34b86a30d1627a44cb8a5100c2086c41882a781fe0ec46288bd711ee226c44c884715b620540b0850b053a14940e38261101e32146058dec843700ec351869713d201842b6814514f61fd43b189fd054e3b3407f83b1180e07a4220414594f60fac3544109802227ea01dc91d14f61fd4068801115c226d40a2821b0b0a2a2c08489a5138a2a643b18ecd09d600ea084c91d14f62b844da85851516086c2de855b028a1e943fa80d100221f44418842901fe1134703810907fa05bc17d83b10821042666f89d1021215941f58e2e889b03fc3e885bd01a2101c6bd8c8905f61042214c37314f626d42c28a8b0436051448e87a50fea03444db8483135a0ff47038cdf1351107653d89fd081e11621a1c6350e890a9e53d87f50ec627f44f688071d99086e3888a7a832308ec0f983f9182503463af80d10d46086c53d87f5083a0d642c48a8b079e163c48e819107d634aa0c8c483151d0346068844d03220044153875d068639ac5578aad0f5a1006200840787e220c2200c5bd0fa2) (ReplayFast.packedGroup 6 0x7e65718ebc83b31e64458896507ae0f643d782c3030e060c15e41738b7a289208fc7c317e903b62548880819f0f344c640c7841a0c62037c76300222ccc3ae875f00de163c5fa87d301da0a1c3d68ecd0b02031c60e83cd0b22156c294801102a6298c4cb8a51151e291455681d909ee14740b985e9019e1e4c2de84e912e6141473581f907d60fec16688fb162a21e440c8aff0dd210f43a98b6d090e2fdc3c48a21125a19b41bc829681db1eb4766806f0b0230742c785910ab600445fa86530ebe298c54789e909ee1d7455680cf0a0a0fac1fd879a80df01bc53d40cd9126257c20e406f80de1eb45fa80cd19d202f604083cd0fee2d7434886ef0ee21a7468b89e90ce6085c3c987cf0ec63b3405e8a210d7628dc1f58a8f0a3a2a244c6840f1cd60c641b18af502061724618895f12d632744928b0f113a344c0b6853905121972066c83117ea1eb403780810fa60f34003875f0eba2ab40668a8f01da0c640818bb107fa257c4b58b0f113a0aac2f1811f00f627a45758167979a288208fcc6706322fd41e6875d155a1e4c03787ad02ce080c5e683fd02060dcc510836119760e044968233023d059e18c8373079a14a4623817f02fa288462d8141197624b408fcb3f154503b6040875f079a1d7455685bd0f26001c3e98529002219f41058ab5121609e407580ed12be25ac4b28967124a2c3c44e881911ca0aac08f8c4702fa28840a081670dde24e4735840510a610e41fd8b3f15d627a20b3c69108f22cf208fc5ed0bc629444cb807b02ce27a412286170aae1f4c3778dbf12360a4c08f40ed8b7a288c5fe86cb01d909e61e6867d04162ad4485875d155a0dcc0bd817f1ade04840a18141008e27a44968a2104f22bb42a5895f18f909e6348847904f219ba155c7930fa6344c19e869108f21ba4334424582fa05ec03d80eb17ee1d544d085550dde36fc72340cd955a001c5fa851d0aba17a4067897307fa206457f831917ee2e0c105878081030044599406f80222ccc53d824517ea33a43e7806f0f261eb41e682170fee1d8c3af87911d9a298c349839b01022e6c72c804d055e2a3c28e855f019a18442d3864101a61102066c63b0c7e16bc0668e291939020676683cd0fee1e443398a51132e085c3e78793002228844968cbb06320aac04085e30c7618fc34685af09e2034c6b1840f08850aae3e7897912e20aac44e8ad5024210740be89cb07d6032c2214081963a0202155c7cf12f225c444e88a915aa2e0420e8e6b07f62632122cbf519d21f3c03787930f5a004423e86ef0ebe28ec59483cd0fee1e443558209147600441e687f70f221aac00c8b2914c62a3c28e855f08e230942f1868d02a301d4071815084131f3c3c9854f0bc618046898b3f12e2110c56a83eb0f5231f436585c909cd02f63e78793075632ec6bb83190103310c735406f94f61eb467485bd0022299c5fa879302a60f3420087630ebe3b343be8aa914c6265c528800709ee15a428282ab01021e9c705895f12d625944b389690bc617b42f48ad3113a234c40c88e5122a2a3c4b08b630aa6319c2a78121028611bc510806f13d222dc49681f90f6e255a037c14314420d840a08a51132e2cfc05e83fb1de6013c0b3806f091e278c48584550612087438d88050dd2117c40940bd82ba242c1388245067d02063af8a630ad2004455487631d9a13dc282800714a2265c3be83cd0b7a299c3c986cb0d921b0c04080190696057451080bd12be25a458789151a4e1c5c66181f503ff082418c40bd97fa2ec4735831912b2257403a80e3121502060088aa90d861b2c531856909ee14140038a51132e0f342de8a6702a627a445b808103f21bcc05e40818f261eac5fe8bb107d639ac18c808101520d44535408190a6020421c890b0eca043c0ff40bd8d921e4c4af896512d22c3c4698915085a349c38b80bc83f313dc2de801114ce1e4c0fc8d9f0f4d07e62b484f70b7a004453387930d921b0c3b18a61000e2c8c2f685e90bce368c463872b119221844a28947129a11dc56a88d3122a36ec5d881f916c50a4e5a186c90525152e1f583fd07f60c643b28e408a0b07a41058b630632244456a8bb088031d7c1e687910ce61eb467485bd0022299c5fa87930f4a14a45548a630ad213dc3b18ecd000e0aac349839b1ac6263473581d90802013451042ab9552298c27b8bf508fa05cc37782ab151d0e8e1fd823b07450abe15783fb0ec907fe04d81fe8223044418c44ef8d92170451244e7881e0c62267c95f12d62b4c44e84ce878f0f2c1e344e5927a204c37e8c7a89c311845cf44d790a60c62223c57f088d12fe2eb831889570d8c3cc849c89372b5420e44999c1618940e58c86889b0cd4365844c88db158c470445987fa2b0c27043bf866a08ec1df421184220c62226c67b18690fde1fb8b5286332a4c4ec430d8eca10fa185c3190e4e0c2c18689548133167c2e684bf013109361a5824c888f1a5403d858b17d22d3220ecb6f06de136471189f511b9104610b8752880f29345c48c8687bb17942d842258ff208921e8c6c30d922b221e3c34b1415097637787750f2619dc13183af0e4e390c4a1894f083e1d8c4928aed113a21fc766825d1dda2cec5f843558ade210c0b24169802205a2153c3fb07e20fac01fc011138239ac1058853054e27241aa891f0136)) (q (ReplayFast.packedGroup 6 0x24a0dbc011148200444f582d3036e0eac6408a60836f00441d48a27073639dc10b82af0022136c75e81f90e6a04fc0db85a7075f185c55541b78c7e079c2c181b70b52177a169c2af002210342a689d313d60ebc5208a2705a61dfc205454d80222702206c01109b60abc2a685df138200444e989eb00220ebc5208a27081a0b4a2a6c011111e15323c0c0110e262a542b085fe8edb1db4371477f8eda23ca3bec53f080e1b42341c6830855152e2a58aba87db39ac1f68a60802b0054334437986920de23bdc35b0e5a19aa16dc4b7015a0b6c77e47778016340a1f7ca87152a39ac1f78a608ee710ec21f802f07a5110e1e4820b08851a3e3478bc08ae315c426385528edf131c31d475d812e07023a4c5e302422dd23a3c1c105e60f9239fc96b113a15d239dc4710ace12421d9c7930dde344c67581d706620eca39cc4f71ac51cde08884bf0a691cce56982571c99183e2aa81e50c1d1c4607f87108e5f16f407f861b1c16244436486c30e232b2c51e8a128e1f13dc2b485bd04c62c4c3778793177a1b243618b23182e368c5278ba68e1b1ba4366448d8ad211c427b86770b7a123422980070a3a23ec066849b124a23445ff8d0710751c2e2b680611ad22f2a1d9c677126a0ecc395826109f62c6a384cb390be51c1e0c988828e0b14744e7407180e2043c0bf47038d7e1b3433884c7140d1c06210815e894b15e426387df0f2202ac2a7445d8a06117425241e1883207822eec4c717d90d362388257124a2ffc1a644138d721b420d2c1a5082504760d2811c863306942ee40a1834a02820cfc1a5033d06860d281a0837706ec18c41c183820c620dec1bd063106fe0df83188bb3176418c45d18ba20c62100c2010631025e04b83188137026c18c410f821e0c6208bc117063106e60dc8318841f083c18c420b84160c62202c405063110362068318820f041c18c410d821a0c6204fc09f0631027604e8318832b065418c41b7836e0c620c7c18f063106360c68318836706cc18c419383260c62309c7b30c25183e3d9860e8dbb1ecc38746118f66184236dc7cb17e91b663e38bf48da31f145fa46cd8f922fd2301c60317e91b163f38bf48d7f1c245fa46098c122fd2302c60517e9182e3058bf48d771c2c5fa46b98e0e2fd229fc70317e9101e3f28bf487eb101c64241d987ea07621a6c77706991316262853e899f0eac26746b3875e276a0eec77303b9057e67f815e86a71dc41a946a78eea240a149c3fb05251a9608186a687671b0c1d9404180822e3a351c385134512763e7849c8d431fe478040c987fa032234ec7a114a9112e2258ca68d2f19dc54446958ee228d2146c7f905191a36008868c8c9b006432640e1824a038213bc77b04ed1a2e0038a488b7f0fc456f40678ac2019a2bac3ad1c0503e62df80f887bb15741ee43bf87f20efa1c5c58d0715112622485748d0b0ff4368467d87721aea297c7710a5d19e61d88eec82670374099466d820636c2250c3ab094118d61ac86a48c571a0c39d462393e210f207ec56d01f90d3e1a788da86e71a6458342ab86e60aaa30bc01114010e961dc83a480df29cc0374311849e2172111c31104450bc60088a66845b08b4178461594662902267c007099d183618a8cb489372b0c24d45cb8b96318a1e7c3cf17f917ee2fd8bf48bff270400889be8b3f0fc45438de70b7a2b7a10fc1af016a06b20d8cb0f115a0d8c1f88007043e2b6207cc0f903e606c21e2c3a907720f141e48a2714c2167c4f541a98736163428682170351178629b848100f61ccc5968d65167e080c559438387062dbc474837a808701040218c03130d175e25c83008813102418c45cd8fc62fd22d8cdc50f51131e2ff8bf4879f2b1426385cc8233046436486c31412040c2e1806f0f661f5452883450fc227c41738a2d14c61e645a3856909ee347c4b488e7122a20245b1861b1212072c2fb41199412040c2e1806f0faa28944b58965113a206424b8a8f0e8e16045108361070228ec119834506961f8455189f1079e298c51680ab0ad213dc3cc81188b572aa43ea8c39155601bc3f0876105ce2a0453185bd0ad213dc5128969122a186c2f18c36868b0d143d9806f15550d165fa83450fc22aaa2cfc3fb189d0b7e66e82df07b116665308a27133a2b322cacd2906310a961b482a507b6105400245918b1a16420e1c1c30631164603b821502fd162e003879906c61d6a2c4c77b06d21d6a2c2c7d119c515fe52389631b8d159636585648afb143c252456587f62b44713455787721f62288cad31ca90ed62bb85f90c7d0b4e1da86a8854f1444169416982a60a9c0b4454d8ede298224ec7930476127213fc27f0d7d152e1fa8e6a8a0b2914215c011155501f6286842b0ff211e42bb8a770946190403e8ed90d0910b630080ae883b0fec70d440f84fa19aa200c6450a990b261e58eda829f004c0a78ddc81db0f5c1ec82c9030e03b201fc37300220fac1fd83fd07e20c647358cdf007e054c1e942bd87e20af46a8439b80221fe452043718bf20dc21bcc7050e790cfe2fc8ed6867b03e407b8a028557004444783b105550c2616282c715910816102857b13c5014e029880a859b15ec3008ba0857b224c4568a5e855f004466a42ab94962672149cac30e9109e607f85610a3a1d64608424587922de2106c1e917a1) (ReplayFast.packedGroup 6 0x82c00b8cd90ec6163c778817f0ce6013c21e840509aa0acc0ab44d58ec6282466c8aad13d2314420e833519f9134e20483e287eb10240ca818f0bb602bc16784dc86ff168440142fd868a26ea178ccd9155a0bc455540179bc2005a12ec20f04021b9c057401799b22ab428c84d30fa22a042de8a3b09ce1d8c5048aab00222aa400b84d513760e5c0358c891cd6097421b820f040202bc16783e503660bf41fa830284bb13544dd8a8109ce146466c8aad0ec6282412e83bb07421f040908993151d0976273825d05eb10e43ac876484bb265c66c8aad15021d8c504851909aa26ec51084eb151e0d842c0856b00222aa403583970fa21e4c2de8a5107961e2c3c689e9177a146c17a8421102609744658a6308e60dfc29784791bfe146466c84790b8e1ddc2db45c788f23b6462a85da8a3715ac28d45818a322a0426a89bb0ad60044554876300d628241cb8cd9155a1f443c985bd09ce29444cb80b1014e0d4421c83bb07961e3451089e906c213ac5de8a8f05ea108440988cb0062097453184731bd62ebc297837f925e249c44e8acb142619e411b8cee84bb1f443c98361177a13ac2b580070e1e01842c08a4d108900c604b81c3037606540c985db09ba00c412e42f58fa21e4c1b08bbd09d615ac2de80070e22171c2c082f50cf20dfc572823711422b2c677471183de17b459045818ad61f0a26accd9155a14643e88a810b7a139c3b18a0904160f3426a8a2d07e2120c1a28a8f0b021c445e6892c8e2333645568763141229444cb8c8901b203ac6308a2089ab0f3428c8cd90416139c21c8765031e0f9416882f303760704087810709a9097616884d4802f00445548cd9155a14642698a8114761d8c5048017145a0fc43a389bb00d6161200bc01115523364556851909a61f445408a3b09ce1d8c50480cf137601ac12e820f04021d94057843b059e0f940d9801705fa0fd636082330f69097628c8a811476033c4dd856b00222aa4269876300d628241cb8cd9155a1f443c985bd09ce001c52889971a16188c51083cb06c213ac4f48a8f177a10fc4fb8765038a1f141fa8a631b1236fc12e82630d861b246368711046e210443b891112e234ec38b87a687eb1f443c98361177a13ac2b585bd000e1c3c27b8a0f0e5e07dc1fa87b711a633323e2ca2100222aa43b189bb00d6336455687d10f2628241b089e9177a265c2758a8f0ad616f45288dcd1b12298c0308a0f19a607dc11f82370b8e2fc40b047c380c21c2c66980f11df5134e51d8aab19b22ab428c8a8109ce1d8c50482f11432134c51683f10f4226ec67183a90f0d1e8650c874789ce082c1e6843c89a700445548a1919b22ab428c82f1150216f42738763141229444cb86d10db2178c06789bb072e15ac3a381e904022e4c729843b12220ea41e58acb1ab2284c4f486bd09a51d1e50c80cf13761b6466c8aad0ec628244cb8d0b087e28843b284eb0c162a3a17bc34b05ed18060c787468b6f10240df81c303261e8228ccaab0a321fdc51d4519955616dc51d8a2d0ec22a0427382111a16288466c8aad0ec628241f889970f0610fc1e683cb06a21d944dd89e908522d3c54788930a3218045698d891caa1b622dbc5b71475171e1b08007107e21045698ac30cf22b922dbc409042210fc3b587648a33084400885790c023b7c31d85d90a31133636c843f0c061d9217cc19503820be41f2408d8b8e02342298d3309e62064266434d8c060b22070c56708e2001c07083630a3a19d446a8c111126226c2db85c7069a326456d8b4b08aa2ce23d9c0ff0f650b761c2801113d21d8c5048dbf0a0a1d846c482dd15011efe37486d08ebb243c0ca875d0f1d1ece0338d868f5b17ec36c47638ec62aaa3d3cb1b1592048c6b947a3813e070a3d0c09b12151e7e0c981ba8f1f0f8c0c780ae8f13178c3864787887a08043b2843a8f0b083c05746a78d4e2a3a3c1c43b087a0d0476a477f89ee1fba3b6c86b073d1dae2048759831e0f8a3a1c2170ff218fa39ac6c5042e1cc62208b3f0dc7180c36c46df8c062cfa338c4c70db1136e35f827f0ce1134633483ff140d00c604a84db09a200c418346d384a21b7c4eb469b86ba1a2e20384408c671d8455d46158d8a1102270c09b021e070a223c00b1c323b84620431789c2111a145c0ff0a3a04ac13b8c3b0d1624045af889d1152115c5f78395117e0c5c436828a8bff09c46d9454d8032085c72c81f8874b0ee41d281f887ff131c36640e7898e039a0dbc011148206dc55542d382620e720dbc011055e2aec3fc81b70d8216bc20186170b4e173c2e88a8707fe0b4c53043ff87fe040c29e8ac712ca1ebc3c986d88a7b2b340da87ec881b004454381030e2617fc1e1875911aa3994563875112ca2cda192c2af00222aec3fc81b70d8216bc389850d05a6298421584030c2e1a643b583fb0b5206a45438de70bfe16fc13c8e6b152a15dc1da8edf1daa2b8c3a1832507d10f0e00887131d3617fa169c01118ed06de64081b70e620b4c1d4801110363af452041b780220b4c1e1881b036e29041ac83a91d790f0e15784db0a9a0f0c60e876d0a790f0e2a682d3036e0ea426d82af081a1fe41ac86150c661d0c34d86e3078518561ac87f908811536369842a881b18544d8411f8aa6281a00ac5cd023e0052205c28701250b4e0db82870022))) (q (q (ReplayFast.packedGroup 6 0x19cc368832704a60a020abc08914761b143b08a8101e22a3c28e80170ec628240818cd9155a17241dd83fd0f0627c45168be30ac226ec5948d090c2a04fc3b240f18d8a19c2044caab0ec624b451089e919b22ab4504801707fa29440088aa90ec22a042e488bb020603c40ab889b11322b1c2408c5118720cd456d888912ca2cdc17783bf0ea2022438c8d390a61055e0e68763125a288451d86c513d233645568a09002e0ff44cb85c91176040c449889915a6205407881d513761ecc0ab41d599f200445548763141233645568b29079a033c0378a2d0cee098c25085bf02421c846f940f18ec62824510801719b22ab41fe892d11762b1c4b28899102a226c56d8847020617240e68011155228ec4f48a5114c6141475d8a8f03aa26ec030856d0e1603f40788d431af2326c390829e83ab004436283cd1de21aac1ff86610bb907360088763141228844f4801719b22ab40e6841d18722b1c4b28e5d124507363b1892d144228ec36280c71376248c3b18a0919b2005c556857511362b6c3628c7302af19c454740cb87fa17242b68c0e818f005c66c8aad0ec628243b080cf150228b43cc8cba80cb180c1c540178ec6031c03280cb02ae005c51d8019155626ec0358080802f055c17880cb00ca031c00b8cd9155a1d8c5048a3b00322aac4dd80910022020450c876114c630e42768a81072e15bc27b86750b7a356410989110419055e06580650752031c3b18a0919b22ab400b83fb02ae28ec00c82111556024400880810fee298c2768c390cea2a14195844082af032c0e680c681a7075402040cb80ca1d8c5048cd9155a005c1fd89e9076228ec55589bb00221d845548c3915020cd406582f102e6259c472844d14c601bc34b867714321efc39340cb802e27a4032876314122aac0088aa9066a28ec1d889bb0ec22a0466c8aad1872082c06383a907f61fdc2c787910ce6032c3c987cf0d2e02f45f0804d1cb213c4320863f0ba21842065c20b0c2a1b444d3843d073e0c84057866301a6032c35586410372155a032c15705e201943b18a0919b22ab400b83fb1556004451d85ab05cf26ec159cce31245055e0328157018e1d8c5048cd9155a005c1fd8aab002228ec0c0821100321fdc4b589bb0ec2352444e8a81080a34fc5164065955628ec15982f1002e1d8c5048c5113d2336455681570f26031c1fd8a51132e00445548c390302127419a8565168225ac4b3836506ce008c43f88e51be220042268259103e0a5c3b084cb01660192159c0170ec628246288a3b155608440ab80c7002e1d8c5048cd9155a00443fb8aa90ec21f3c2b284ab072e28b42028db682af055c2c04213818e0edc3b18a0919b22ab400b83fb1a921104202832b145a1e645f041578426055c17880c70ec6282466c8aad002e0fec67189bb003228ea109caab1246005c3b18a0918a227a40ab82f1018e336455685bd1dce1c7c4dd8a2d15560f0460e820b080a286421e4157818e055c0e6ca3b0d8a08441db873082af37845558a81018e28ec36280170ec6282462889e919b22ab41fd801107762aa461c851b066a28b43cc8bb5112622645638257102a22244b282ef0f5e02142d781571376333c5318cf90f2219cc68c4157818e0eec28d801115520844362858f05ce18ec0bd81bd0bf62eda063c76314123364556801707f628840638157125a0eb451d8aab137600442d541579bc2005c5108157018e073451d87631412336455683fb150213ac2c282fc839b1d8c1598a08818f37843b18a09018e26ec00b815714420eb41b08cd9155a0fec54088d5158e259421581818ec6282466c8aad07f62aa461c8e26818f055c510876319b22ab400b80c7075224b451d8aab068a1fdc040858f080a1e4451681e10d25031e0638157144233645568017069a28ec1e48345080a28b427581110b0612fc10985870a6a048419181cd030206f2275ca3b080a28b4540842b1442055c20c876314120d8466c8aad002e0fec5288997155230e43e784ab17162da457c8241047225ac2d281d1113a2dbc401434d8ec6282451082b386c2336455689e9093a13aa0abca210ec6282466c8aad002e0fec0ab83a9125a0eb451d8aab1376082c0088a19068a16ac2c78ef1056606e41a6863a856705fc159844082af28843b18a0919b22ab400b83fb02ae26ec28c82f119c616064918aaa8a33378455589bb0ec6282466c8aad002e0fec1b08a8111aa2b1c4b2889b15b60e5c51d82110d8a265c0088c390a320f2c68b8a630ada35e42d7851b145a10a454785790edd146e10886c5080a10f228cccd9155a005c0088c39155226ec3b18a0907f60d8454088d5113222241cb8a3b04221b144cb89e918a20cd46eb82e914c60b0467c84dd145a16fc21485af0ede2a3a26ec40507c1055e6f08a810ec628245108cd9155a005c1fd815701d62b34563896509ba0bc42de8aab0f62004461c44dd89ba13ae2158aa889bb1d8c5048cd9155a005c1fd80eb159a226444488151126095c55582e794761b1408781071216082c00b83cd0b1e3bc43398253068a0b9c34980ab0372298c2ee863b18a62a3a129ccd9155a1b2c3b18a0907f627a46288253066a2b5c31682e882af2a045108aab14761d8c5048cd9155a005c1fd80111552055c2de85ab09ab3144151415780222aa451d83cd1432) (ReplayFast.packedGroup 6 0xd443b28341031e065c17881ba88131b9c01743f78d721cf212ec4e70872139c12e43ed877e2cc44d541558242055464a43cd8d7e19aa05ec4e701790f2e273834b08850f1e21c86db134e1d2c78681be878308043c243bf87922cba1ddc6b712522ffa1d0c41516350e5e1b48d7514f10e4e1ac836486cf101426f41df880a1b4436c843d0876077c5c94365880e10141a9c413087e1b640ef8784869b379c543856b0b7a35e21a2c34908810c9e203832388260c861dc802f0d363b3c057417387f605ca18ec3590d150c3630586d88617043c083891e85fb35b42f58b8285e3026c48f41c786c20c2c64381c9038e0e4a173c0af008e035216ec6bb0da10b26362815b0dbe0852159ce6b152a29845138a8707da033a14fc99f152a298451387b3150d095636c86c50c0618a418642538696082210ac211080a10fa109cb3f059211041e489c0841b149c6ba42098422067e273843e81771afc3684043870a010c4aa8299053a105c05d413b8a1e2d5a037c6c5042e0ee4220843d036a06944d383a100de1eb409d819e83ab1df455b41cd824204ac2b88a948303180c0f340bb81760cea0b3c4dd1cd5056e36286d8802300444fe8c8e8233180c31d40cf800e03fc2198428818f139c3d08a27017b0ee43c340ad84ca2b22055c07b0b1a37ec15a4091842a151a026c409009902265dc830081031d9c319406f8da21db41f44065815a0192026c6e70ed602ba00bc76314123364556801707fa01340378089147602445558011010201ac05589ba8123005c66c8aad0ec62824026808907fa02444dd85850b01024651d801719b22ab43b18a09009a02243c9806f05e200645108cbb0b0102260378cd9155a005c02685c305e21d8c50483fd147602241d48aab0022020450c80bd137602440f98a63111a2f4461c891106962b5421d83f7030102f60378a3b15560204008804d19b22ab43b18a09002e0ff4055c7610b5604645404089947601bc66c8aad002e0134178876314120ff45558089144200641734089947601341788cd9155a1d8c504801707fa2864173801100de01341788cd9155a1d8c504801707fa16ac063406f9556005c66c8aad0ec6282402680891762259c472896b113a257c58789250f2628ec4f482f107fa29444cb8011155202ac53180bd125a0ec44dd876100de2a0434b86770dde344c326810306a628b4395829502d902f600b8cd9155a1d8c504804d01120ff405e89bb0b0a248a05ec01719b22ab43b18a09009a02243c98a3b05e20ff41e687611502120c65d8167151d02ae0088aa9002e33645568763141201340448bb112d224544b388e512ca20644af8b0f0f2627a42e182f107fa001c52889970ec22a0408185690a1614cc0b780e51a4e07d42298295193e2dda044caab147627a402682f119b22ab43b18a09002e0ff450c8089015602f44dd83b1056502f61dd8a19002201bc51b8d09073e1b4436c813f064e0c72055c011155228ec4f48cd9155a005c02685c305e21d8c50483fd14a2265c510892d06c2116442080ab018e26ec16e80f70aea23f46718893158e2a3c54089650ae636243d582630e9e1de2055c763125a288466c8aad002e01342e184d5141102260088aa913d233645568017009a170c17887631412298c04489bb03e603dc1d88a0e811301341788011155227a42828cd9155a005c2e187631412298c27b8d63147628641fe8a51132e1d840678a81145a040c2b4879902b6239c64e8a1f180a24442908d0f0c4a186c48381ed0bed0136044804d1556082451d408993d22aac51d804d0156022466c8aad0ec6282400b83fd00220eec3fb8cf915521d843c887cf15021a442e480bd0d2e26ec3c18d7b030327c4516404d9556005c3b18a090156013451d8019137603dc5318cd9155a02243c983fd01021fdc3e7876109da2a0423e8d1f0ada2a3c0ad85790a9e25c468a404d8ec628244f48a63009a26ec1d88aab0112005c66c8aad0ec628240088aa90ec21f3c0658a80809b2aac3b18a0919b22ab400b8089147602ac1dc8a630f260ff400887f70ec2163c5548a810f221f3c0818d1f0d56013454740ab947607341068a63155607340ea8089144228ec00b87631412336455680110156060439f89ba83ab28ec0e681d5041b2aac104c7f70796345a0eac1cd1442298c0448a3b0696005c3b18a0919b22ab455580810fee0f2c1e387cf051e28b405589bb075a15d4065868511262a0409586a681573364556808901021f3c1e587f70f261d8c504801707fa1d84594858f15021e440818d1f0d2602ac1048a8e839b2aac3b1892d0112288466c8aad0f26282400b801115521f3c65d8922811302240e68a3b076e1b1439883b718be3b520e6ca211556022400b8763141233645568007132e1f7c51d876107962a0468b85c90206298c2528a8f0f663aec2af89bb11da2ca42c78ef104ae1a4c21a84710bc630ec346812104a902260448aaa836b0ee462481f882af0ee475e40899476022436289e9002e33643b18a090776055c1d889bb16523bc430a843d073e34243d686d1027e04ec3318765033e13041f481a482af28ec04480f1151e005c3b18a090d8a1d84540810319b22ab42e4801115520eec4f483fd02ae314461c81b51bda09e474a88990ab6157c4dd887711121e445318df100de)) (q (ReplayFast.packedGroup 6 0x2241fd81730d96257c4b2896712d2095c40c88e5122a02d4532856909ee25845b1861b039604540818ded092e067208aca611576014c3be8ab7138e2a1c05183a9103602240b98969122a001c300802f0d96257c12b89651032259c47280b514ca15a43ea85bd09ee186c2f18115038604e40838579061504e630286110c0200bc4e3813d140e164c2f58151055a09c40578139123d04f6300802f13c605c4085813d16e206320e1c32b085e1c3439441718c0200bc30282bf0b56184403a817104e2247c0c6c0af031a079a08acabb14c2001c029877d156e028c1d4881b0c0200bc04486cb138e2a1c0b9895f04ae259440c896711ca02d45328a2706c218142de8115152a281c2c98ebb0bd603ac154817e822b2aec55b8a8702e625a448a8a650ad21f542de84f70c362d8c0e58965103225841fd8a57133e14dc08a89cd033b239c12082391a89045655d8ab7150e05cc4b5888b0d960fec1d480eb06ee067408a810b027a05dc1588438822b04540cc419d838602145e241998c1e176a08ac4af096e1b942ab8037037616a40e140b58faa181414389c7150e16f4240831700f62a5428e855d0e0a2fdc22880eb02ee048461d846f08ea19a424f88bd0dd213c4498867f0e490226300802f0c0a0d2c324879b049a0afc2d5815d13e201d4138891f011202bc2d0813903321822051c77d156e1f5453089c7150e16f451380a3033a040c1fe85091ae2338c54a856913820c5c53240a38efa2adc3ea860106c20a1c4e38a870b7a295c4cf83fb02e60a8c365829319c625ac11988a1122225141f689c1113a222c0178acd070603ac431893d022a29942b484f716c6186c0e58c1f0146117c19b80b505d61bf208ac87100f6096408a8176833b18044e38a870b7a1a1c2738ab70faa0674017879a833b139c53089c71bce32243444053944e29841b080070c0a271c5438abb0b7a295c4cf87d10f26181c1d4899d1036014c18c8bb102060ff44af896b12ca25a460288ad161e227442d8819122a2a541c08317046629942b489611a4e239c6bf84510056114c2ab82df04720fcc4028801159239ac427819d03160ebc10f8ab71a7a186216fcabb0fa2161c31986130fb62634735405395761e4c3e88361000e271c54385bd14ae267c34583fb090631f454a895f12ca25a418b88ad161e206448a8a650ad225842a48d2709621014735841905be09b41ec88030d4a1154120808700a512c610584b104163be2345c4e7049a0f2c27f86128c0f2aec3c987d114c218144e38a870b7a289c65d868b07f6161463e89c112be082c3f48e6b080a181a345ca2714c22aec3c987d1138e2a1c65d85bd14ae267c06c84e70d1339ac10785950c650fd601883f48d0f14fc3418407080627f439e46018d7618020b9c6cb02e51a1659f85268af309c42bc460787923be4258c613087902264e386050c920d2c1e4862d05f20adc01b84b1011112d60c984b48407271c324834b0d0a18b20cec605096e050459f8527002606743bd83e88283080c0a086070336079a293c6050c223bdc2bc42f9849a271c302834b079218b43088468841f139c324834b060e025c1c74201832a0be410782010a4d15ce2b98685806e0c1a33cce6b047612aa06bc3b901ad0c4e1f8879906c61f542e18b4708b21c7c644895f1222009c11b80f3115a07d43128805034e07b41ed83d90626204a300c2750c010f3638185dd07990b7616e80ae899b1b144f884cc8c1318240f346738c262ec405e416790ee221c56182e9176a0b040b346658cca194a335c6c5089910de12e84370855198e21582fe8cc308ec6ed442d8ff21a0c73f863b0a2610b2223c405032a0702007c405001d005e22380168c9b1b4c00b4317862e005a1b9c373002d01f603e80168c97374c00b40338066005a128c251002d192644b8016849b093400b46178c2e005a31fc82b002d18ce60a80168c5b25dc00b452d8a5a005a124c249002d086610c80168c5718ac00b4629932a005a308cc41002d183e6e880168c0b1a2400b46019616005a2f5c9ef002d177634380168b8f2c5c00b45b796aa005a2d5cbab002d13fe27f801686230c4400b45a191be005a1a7c34f002d163e62580168b0f1fec00b4581937a005a2bcca2b002d118e23180168ae7294c00b45718dae005a123c247002d093e12780168adf1a6400b446188c2005a232c465002d155e32580168807100c00b44eb8c92005a22dc45b002d124634f801686731d7c00b43038d8a1eb2167c059092109ae2758a948367139c100820f0eca02bc16781b30605016e437882900b60ce413543958e9a119a1c7c4e7121e1e3a1b6c4e70c021d9204dc1c3037e026c0c98835123d0cee3fb8d40816f360c19d81f1016d0dae1e986a9156d0bc61ca838f06da0daa08bc12f12b5043626b810d037e070c0c982f0821b043408b454f8daa1bfc49d439198de0e422a3c3eb1952139a29ac60f0a9d149e05782cf07c914666d986dc8a0b0d5c3c744ed844a0c9431a43f387e60c2452f44eb961e2b4c58e87491701135603b8b9a899710fc1f1818f15c5130630286d8894b101c11541b383660f9208bc117123d1136273878686a727f41a94443887a10e450c834b13d510ee273840713fa10ea219c30b08550ca621c835117350a0e3b98283059e1ae4194442b89ce) (ReplayFast.packedGroup 6 0x2a5428e855f1d7616c44b081050896087411c822705da0ba4042832b0376184425a4107820e0c2c08585fe80eb29945138361138e2a1c02281031a3e0e0454a8233059a0f243028b3f057e16ac03a8e0c822b011452082170c0a10141228115020e0c2c08582710a321c6a08ac217022905064f88633040501c60628abb00761f3c3028a2714c20d843c989c7150e29044cf8045028239ac1f88419028e093403883170d9606ac0818a95126e2be44af89650a3a16241208239030a22b422586b514bd05063028abb008a271c0848217079201c42c6831700f61f6415a80ab01c60794085811d0baa359422e842f0bbe18ea084ca2714c20d844e38a871382206c61881090d960fec3d48add169d0426319820e818b2aec01d87cf0c0a289c53083610f2629040628a650282042473583f10832051c0cd86cb16d2343457c419b94820f2473583f114ca12bc3e78793138e2a1c51380450c920d2c17c81390b561b040818d1f04ea2da42938a95040a178c7484147944e29844e38a871382206c5a787e9112505065308a27138e2a1c02285d10b4e040c1fe8cbb1a3e0ea440d8a950af6319c2a98ea90a4d0426532828714c2271c5438abb144e011408486cb07f61ea44b5889d169e27041f681450206347c54a857b0bf205046338684828b10142ca41098c0a298451389c7150e0114324834b13e2080c1008cbb0752206c15f8217048a01d40ed40c5957600ec3e78a2714c20d843c98a41138e2a1c4cf8045021209344e0881b186217440628e6b07e234fc214826b1125042625b84af00761c4c1438a61138e2a1c55d8a41144e011436583fb0dca389c188896b113a2d3c4e083ed042e01c42c6807b02a21f62062ca2714c20d844e38a87049a27c440d8c310402083a01dca41008a2adc19d8359043200ec06283a9088100ee302804506762adc1ac803314e2185c01d40c594c22aec0228a41156e051406283fb0676271c5438a27028e39ac20c81090b5e17440db85a702060aa4347896f138218bc0908553053d042652081471cd6298455d8045156e051406283fb06760d6410c828702120f2475e4109944e106453289c7150e295c4cf804513820f0c0848b4f16e6165c278889311362a540908ad3115a235c2fc855914be09b423782c304d2115402b848e828f271c5438a2714c22aec0228ab7028a03141fd8605055227045a7889b15b60f0c6f3833b184e066c2d781b70b4e0a7c299868f08a2144c3178557015e154c0a3810a83372adc6138045157629840a280c50552086419d89c70212144c1ac80af042a17f40cd4145956e0d64022833b0c0a289c4e38a8702e2143429684ed07f606dc30b89c10d420cfc2f1814515290ac62d286a482a3038c08e40158a7e1a0c2e681510a1a163c3158014855b100c2b9407d8bba01f20cdc5ad0336069473c40c58696192430289c70ff200cc20185870a9e13fc613803708d227c406242a987920a661ac8ebc85273b5426641cb8d7e15c40e5421f84221b1431d81e78d8a180c3b28208839709fc1e641c38e0e18fa0cec25b046e0a620ccc455059d06363fc89fd087d01f62e3800b00f905c63fc850d13fa100c3a241518a7e1734268413d89ce24ca09cc21109ce1e6a08ac3c9080a06fc0c78b3f0871028e362825280e3084430283c90b1a01ec0718071169a091c73640898aee2c12029c4050ba20802022ccd91482320402989eb138e2a1c55d85bd144e29841d58045011208ec15181d481132aec0298045011227ac5138a610756271c54385bd0d0e2adc3ea80a302060ff42848c891ae22a54735856913e2299441a85c681472aec3438ab70faa0eac00389c7150e16f452b899f014629942b4867b016239ac1f8871f019a126c48c8ad3122225146878bbb1472139440986c31b3902c610584e709ae0c2c215809b07ea134a051cabb0d0e2adc3ea81530756271c54385bd14ae267c24085dd014639ac3cc83f10e3e2ff4644823f046e259407a880d103223140588a950a3a1624382844b094e115a058c5370b6e096426740a384160452044c9eb144e29841d589c7150e16f44e083d3053e022411d8ee705461f3455b853f0da1022651389c7150e27046f389eb075616f43438ab70faa338c6c983eb07fa39ac0448a65141e07a417a404580a627ac5138a6107560d844e38a87157616f43e880a30746289c55d87d100a627ac1d589c7150e1e4c65d83610b7a295c4cf80d909ce39ac0228a6501622adc09e8139152904f627b867b0ad21e4c3e880070b7a14742f4897309d21d6c58a8e0b11f621e440c84550d86121c4b08d4f089504e609c824904a20c2c48f819317a904e610589c70272139c04d80b50c66176c04f8305060e0b442154115822a04e626b830a822b139c04d80b50332176c1248251013e1e7c25640b5832a134a058c9c70d06100c4fe81691a4215ca022ca5713d6289c1d587d1133e271c54385bd01b239ac3c98cbb06c212040448a950a3a15742f4848302d22adc4b98bbd15fe0114058838e8147289c5308abb0fa2014c4f583ab138e2a1c3c98cbb0b7a27041e98de719c6364c773829f07d639ac0448a6501462adc3098a0f03d2188a051c40313fa06cc21c408989ae171a029cc81138e2a1c55d85bd14ae267c530800700a618043be8ab70faa028c1d4881b005e)))) (q (q (q (ReplayFast.packedGroup 6 0x33da03ecc4d187501de10b83b90ff227f42204075800a082c1dc84e7065101c61ae8b9a808b10141cf83e110d60f1a006c463001900ee35d840e80731b140f386d8803f1b1420286d10db20f843388603029e1cb200ec3070072064c08d401588c209442ab400599b229046408005008a1b144e38a871576289c530801f042e00542e4810307fa0074532803b00e227ac575889b15b63aec54a84c70af618ec76e85de80e31b1404586d8803b2aec00a8045003e085c00286c5138e17742c6830300ea177c7338edd00ee180c16e4015803e001402286c500e200ec00a85d914e21afc36683ff0116281c33484eb09b5005601d807114ca007c5138a6106c2001402286c5138e2a1c00a8ab714ae267c03e89eb075619ec04886cb07f608ec19a841d1136226440a888915ae067415082ef04b2097c02c805f079a29c425d801d011e2094402852101ea04b441381cf12dd02460228217000a1b1422684e70396087c0ba87a314e101f6022800500fa022e10b81530d8a180c109407d800a01140ad4071808a007c10b80050d8a163403380750bb201c203ac005008a1b145ab850300e302ec53840678bf6174431d401f944e29841b089c7150e01140028015156e295c4cf89c11036007c532856d00ce17241fe8575019619b41a18e6512322b1c43b845108a611543a8851f12ca1ebc36087210d961c74361862d159206744f5406794c2270440d89c7000a01145438a2700a239ac1f880cf152a001402280f080a31b1416483d303bd007e002804501e217742408a61138e379c40d89c1144e0d840038a87133e2a5414f851d0ac204ac03385c5178e0a2c23784750cde232412c88c1147e227c00f8456807700140228302800b3364002402d875627aa002cc8115761e4c4e38a87144e295c4cf8a6106c200ec4f583ab00ea01c473583f1083200143e7849d019a30c406c8ad3115a06c42da80c4800b27ac03e8a2708320fc41d583610f26271c5438a4114ae267c0228ab70d0602442e48103117615fc2df889311322b1c12f825b00d222b440a8a5f07b21ac40c2818700a205c4076800514ca114c0458059047e00b2028c23b03b21b3c17180510611024655b86170d0629040228109012217640838a7081232904022833b156e1a0c30b837913d61e4c51387750122281c33486e90dfe29c428380330d4227f42f1844f08390426022833b156e1434112862b0bb229c203eca2708320fc41d583610f261dd44e38a8714ae27046f38d3f0b2e2dcc449889b024e048c56988ad108e235c56d8bbb148e0f6412c80691d2e15b45e5850b00fa11dc52688c91a86358203ec56d033229b4645407180ea298451389eb07560d843c98a41138e2a1c02280710f9e127461889f10c66084403e80e90bb229c416a8835061610ac0e182fe81d327c404d836d06160b4412482fe80fb01145208a61144e27ac1d589c7150e0d843c980710f9e30c41088075093a27c44e083d30c4601f42d785d90c62189c14f8a7105aa33141f3407d93e20db421c407180ea27ac53089c7150e29045138045156e0cec341861706f23b54038807d14ca0a4420e889b15b60424538850700662b8c07485c902063aec54a857b1dbd03a630b807d021229c402284050bb203a411541098d06041e37f827f1bb103a602286830c2e0de476a8091140e19a437f8a710a0e3ad401986a102ea2b8c0f181be81233b542bd842c80fb1a0c30b8379008a1434296838b0c562b8c0f18a7106e608b41f44071956e298451389eb07560d8452089c7150e01144e0836b00e210142dc851f053e399403e83c280eb298451389eb07560d843c989c7150e295c4cf859d00ea39ac1f8841901221f3c24e80cd1862036456988ad036203162e28b81158e03a46554091944e39ac20c83f113d60eac4e38a871482011455b833b0d0602441468a65018a172408188bb0afe25bc44d825902422b6c75d866f152a15ec2fc811e818b01145208217144e39ac20c859d0756271c54387750ba20dc454a851d0182107411d8893057a2ecc5698a59058a0b1c5c0882f026204bc42840c193fa067a048ca27083227ac1d58a41138e2a1c52b80451382379c69f8b730b2e224c44d8a950242049c0918ad3108e235c03e85f90ab2291c53283c308de27940348bcb0332124c0608c8a80eb298451389eb07560d843c98a41138e2a1c02280750f9e127461889f1042217443ae40758b3a298451389eb07561e4c4e38a871482011455b833b0d0600fc038828d14ca05142e481031176226c5638adb12ca3aec59b8a950d8215ec2fc837901220b340574071956e29845208045067600fc51389eb07560d843c989c7150e295c4cf89c11bce0dac5a789f1080a224c44d8ac70b922b4c4238adb12ca0a7c59b807d0d8e1b3c53283c3118e03f47328d431a7a323201dca6115761e4c5208a27138e2a1c52b899f008a181401d87cf018a01c40838e6b07e2051c0848af515ba01d2084c41907e21f3c14383610f261dd409c86cb03562da457c895f12d616940e88ad3115a2c3c44e8a5f04da186435283810482200c06e86eb073220cc4398222820f29943e787130c0a289c53083610f26271c54387751482267c0228109042e0f240a086cb07f61ea44b58965113a222c40c8075080a045412285af0bb229c43578107040a) (ReplayFast.packedGroup 6 0x11c0498ee7068e1f343ea84dd0da22adc39682d707820222023ca6107f6270440d8ee50b0a1f343ea8ab703be0e4c1e9400f801e011c123824f0965011e0ca800f096e1244202804b05b612cc59f8073008e0ae2025c195096e124420282310f1e0d5c03c804786b60f9a01ac195080a111c01a81be803f10144118529028a1be400f403b89ae000c324834b0922243c1c7828500f100c6001840507c63a7c11740038672000a00dc4511afd00261fe80e4800b16f4644400399023364520803b1576298401883fb000a024c0018a65050e271c543805b0012040c03781b50f262adc3e78d1f0095002601d8a611576000c018805b042e00141dc83fb012608ec5328007138e0a1c5438a57133e035c004801b008e043c54a8071156e01d418186c50c2a146c05d89a714e2068c2ec809d037901d619a867b0d96157c3c987cf1c4e2d046c58c3d12be13cc27d86f30dda095c5878821187e31740e98b8280e30ee40388ebc80b70fec00280930476299414389c7150e295c1c289c11bce223c2b68061172223dc44d8899108e2b6c40a870b02c2142c090805b00db0fec47b889b15b617246f68c731232302c41e813680b70014049899f10ce01261968efe80772904002809314c22aec0018a650062271c54385bd008a2adc06c89c10efa00141dc83fb007501163ea867b0e7100ee00289c7150e120c2334031948200c40018a65157629844e38005150e00ec0a68e6b07e201140818005029a39ac3cc8077156e085c1dc89c7150e035c0048047152a347c3e687cf08820c0c3b2802583420092023c1430af63a9a022c005017a139c10b83b901260a1c06b843909c21d943188e58807700c40018a651576271c530800501260a1c5438a57070a27046f3888f0ada018401d868706061b1455b80bb14e212ec01c83fd0b9219b448c88410e162f2c0b081e9099a39ac5f185bf0a3e14743618541026d00f642f81fa80770014049800314ca270403089c7150e15b45308287111e379c0188abb00760ff42e4816f0cda1f343e78841156e2f2c0b08683080627f41bc873d03d20484148874500661bfc735851314e20e9c5f180af0cce14742fe8559152900ee55d89c7150e000c53289c10ada29840028093050e223c6f38031000e295c4cf838509ce084400e8e6b06c60fc469f88931136226456388ad161e211c56d881512ca1c2c285803b1af6063466e8ac50b8a2adc361867b118e016a01dc7cd0f9e08244fe8ab6803b084427381450df218cc53885d9013e07041b6801d013500c65208031000629944e38a870ad22aec2de8a61000a024c52b899f029a39ac3cc83f100761a1c03a80d7156e040c00d87d50cf6287c6448cbd11ce327414a8237128a14841e88c34807700c4002814d1cd62aec53083f1138e2a1c241804a80632aec4e38a870b7a000c5328a61000a024c14389c11482379c44780c500c239ac4f886f900621a1c55b87d506aa032c0f48145002b0054538403194c229040028abb018a39ac4f886f90126000c5328287111e271c54385690fa205bc0a2801f8c6629c40d9801593e21b9c1f1876b0f1e064c3b280310c9a046a001ca4100062aec00a801f000a13541dc858d042e05f409f85dd173602a401e846101ad007e52089c7150e16f453083fb000a024c11d85dd050e267c1dc801f0a6e14742ae848300761df406b802f156e006c0b986cb066a25ac4b28ded111620641748961008e043c0228e6a808f0b14163844b0b15007e0258004802b000c00a801f148100f62c680470afa02ba00fc0051736085c00f80a9014e0d44287809505cd009609f8180803f00142c689c7077213545cd821702fe038c05480a706a2143c08e809705cd00560018abb14c2271c0028a8716ce2a5428e855d1482271c54385bd0bba001426a814d1736007c735809508c2094400a879907e200f436080eb17cd007e06b800480072aec0488a61000a024c143888f138212044e38a87000608ec1fd88f711362b6c00f8c73152a3a5c23c85771982155413e827b123e0124230806d1d5d007e53083fb1382271c543800501260a1c447823b11ee2264444889b15b6224c12b80911bce2904240800714ae03b436583350aca0ba417786c5003e03c436c8e6b152a178c162851d0ac22ce401284c481db02445308a410422095c4e38de7138212040038a8714ae2adc19d850d011239ac0768a950f02361c28585af0c7a178c6fb8b8308ea04a409288c9109a062428e8d330d3a231a076c50d0c560ed4370845b14e1022620284ca80070244530800501260a1c4478a41138217744e38a8702e22adc00180890d8a00ec14986711cd62a541b1851d0ac23992044c5dd000e001404989c7150e295c4cf87930f9e11640b789710ac2022454a4003812217745208171156e041c735803914c200140498287111e271c6f38ad9158e259444d8adb11262c3c1f8879906c602444e085dd0902001c5438a571c4e1f3c36186c901120dbc46e84a9152a230c28e8b3915e2115c0018646812329840028093050e223c52089c10bba271c54380ed018a39ac08383fd02b2024467140c5948227040028093138e0314543410789ce051426b83e30c66064c00a891e81db29044e080d9800a024c4e38a871dce0d1c3ea81d4818b364c16580918faa1a1c55b408b8312)) (q (ReplayFast.packedGroup 6 0x1d44290851f11362b1c44a88a1004221644b2812701f2172c0d68457016622fc461884b072e062a002c3390009003e4c58034800b32040018005001e16341088abb14c2016c362806700ca2adc0488095013a0a1c33b833518d6289c1dc8615073e0c7c1af813b0372164204ec6c501e2163410889eb077e024c64b80ab0372046204ac0030d8a19f451380950cee2a9a04ac6c5077e10f2048c4e70b1a087c3628254811f1b1410884d70866085202dc0030b1a084402d83fb01221a5c55b833b044a06a4286856f0e862fe41958ae31dbe079423f84a3009e023c001823b144e3814131887b08390246001858d042227ac1df87ed012601dc248807b09da0ad429b80e3156e27fc08581e1057639ac25c840507c9016e108824d09ce006c4f58ab700b601e62738211144e381403c8e6b012217642e88a710c661eec16c82d50c7e0c2c331409189ce03a41008632811f0ee433e81b902f50196362858d044a14342b780651d0d003e640800e8113000c3e786b280f309bc00140298e46000a007c003000a120455d89c114c200a41fd800f076208ec03c8ab70d960cd434b867701e22a544e38a871bce23dc13c889b1132171456d881511122ce411e852505de34d4682808e80f300a453089c1001e08ec1d883fb000e08444e3839b0a1a2a1c6f388f71126226c44c8adb102a022473583630f3202442d781b71b0e01e429640918006095c4cf86410c7a156c2bb85e30a162a546fb8b830a3a04945788d331696194432a8cca80f32a540688ae2801f29841fd89eb0fda024c1d6800f156e1b2c4e38a87169e2b1c4b28e27059203c4159400f94c21fb41d6809313d608444e3839b0a1a18d419286170c7a17e400782b28053000c53080071382295c4cf8481138e006c5438de7156e00a41d88677003a39ac1b18ad91136226456d80690f32224c40a80f10d8a2a54104851d0ac22ce41958af11a66142c69a86431d7d01a600183b115b22b1c4b2889b15b60fc41b18677000e1e4c3e78d7b019a126c2da85c5115a2c3c43b87bd1a26388c19888dd118e230c4828d350e1100ee1438a611382289c1e9866b0006098c1b086770762139c10887cf1d7239ac21c832b0eca0db4636818f0bb2174411983e514e20bcc31440298006006c55b89eb0fda024c05183ad00761f3c3778e6b1272008e4b68ad8803715bc0b840059902000c00d820b133e2aec5308007000a0fec41185290b7a00a41dc8a3701260e5454a823b0a3a120c0388ab70faa19dc19a86cb02e6358c4af896b12ca259c4b484f509fa095c445881911ca245417782e917ee1c9c17e8023062a2082014c8230b7a295c4cf8a2700d208ec70282a3156e01d401480471cd500a6001841d11262b4c63a84a103a608ec2de82a3156e267c52b8075080e15bc56389651132205444d8adb04ae22b41fd800702a61e6411a8a310f5e1b0436386cf054e012c2248a5900e61574382812f17c601e40148333022d01e6001855d04c608ec1b0800718d60a5c3288c2116be2b22039c30d152901a651388230b7a0fec52b899f041627ac1df849100f601a455b817312be25ac569889d00e601e42028e6b00ee1574001817312ca1e6428e85890c8a1f541fd8c05103216f4382802912d224544af8257000e258417e8091100a0cdc197881280ef27ac03d8491077e2a54592807680f3000c10588230b7a289c4f583bf092201ec1fd8069156e05cc4af8ad312d622740398a57133e2de40a5832b167e071403c8e6b012a02462ae800302e625943cc851d0b1219143ea83fb180a20642de87050052259c47286cb12c2024439388ff100a1bc44094095952a2c94559409180061e640b9896711ca259440c896b1116257c12b86cb0faa16f41fd80070a3a1c14602858906ea00a432186510c9e0bbc61088d90e5101ce1fd82a300e62b3203cc00302962cfc1ab818f032e0f9408584b9057501de071810b0bc101a64f5807b09220efc1ac831d1aca120c0858b2501c500160018a61000e2aec52b899f0036082c0a9824d09ce271c03489eb150e289c70282630b7a0d8403b8ab70faa19dc0588e6b07e21e645fe8a11000a126c2678415082e03d40828877122214742ae80b912a216ec1ee8b4a80ef27f403a8407087d01d600185bd04c6054c3e8879302d2120c26787aa80e703ac11981771e0a0aea038c3b90642101c1a24047880a011c252406989ce006c105805b8772015621c8ecf0ec9006e640801a80972b8c1fb80ae808f0d94203801f8862132a00dc0031046007c00d8385008e267c52b8abb13822984735854b012616f407f856b07622ed45f1891909c616fc449851f0a3a210436386cf181608d4564883d00aa28740b081ef026d011e00d801f104614a4273804713d62aec4e08a611cd60ec416585bd0b3e35ec36087d5156e27f42b784070e7a10fc35c83c0808f139c248834b0c920edc15b827307820bda00dc003003e208c29484811036006c52b8abb13822984735854b144e16f407f856b000e285477287990b3e34fc06785851b82138c48c87d50d8e1b3c44987550a3e228449387ff0952231c4568d67126225044648d8d08e61bec32b865f00d21a0200dc81b003e208c55d89c114c239ac07f856b000a2b643e687d51136113455b8adb07a6006c2c3401f9046007c55d89c114c2) (ReplayFast.packedGroup 6 0xff42e180f703e606445e48c0710820d8c42b8e6b035a27c45ac401f800627040008a65006e024c0308849070a2adc53082ab0fe22aec52b899f001201ac1fd801f047639ac6a883630f32224c44d8899158e22b4423881512ca1494150832d00de203c05288b9084e0f5c16382e30f5e17042d988e280df07bc5418d5b02c501ae0048ab7080e139c1a9403780062adc53089c10556000453287f10012101c55d847d144e0d8401b83fd0b8603dc0f98575185e2254603889b152a0484030891513d6130430b864b09e22d1430e40378006289c4e08abb156e00045328a610012005c1fd8037063627aa01bc003157629840048ab7002e0fec513836113820aac0008a650fe2295c4cf8393006e224c44d8ac7108e2b6c4b289c7150e166c6f382b3069a01ac2de89191b8203f428586bd0d8e1d54056877880d7000c5308a650fe2270423e8a870b36379c1598d7f091633ec2aa4037957629840048ab7002e0fec51389c1169e00be4e38ec6805b000c2038001079219941ac802d0a2e1ae4017402d880e0f245c2401f880e0d94202801f03bd005e273843b07a6199400b802c8013336400188230ee200044cf8a571576298453287930fa216f42b480090e261bbc33a84f71626184c00d8b230d921b0c2f685e7006e01ac339809312ce0cc44c8406b80061f440008a6514ae267c3b88a2706c201ac4f58e050e1d01ae00187d10f260f241a583cb051e38fc5d8403780062aec0008a651046002453087d112562a542de852908fa166c4e08de700d605646448e6b028a14d200ac1b302790026411800114ca15a455d85bd0fa2298455b801507f6120c54a8037146e000c2de87d107f631f44b5889d000229942b48ab7006e0f144b2881912c225a448a895f161e2494456879314ae267c3b88a27083a27ac332835900de040c00488e7193a35fc119824104721d5422982b71592096437a865f090a1962037c00306c2054c3b88d270a9201bc735841904da0f64352880304820e02037c20b080a10e201bc9c10556303a00acab710462aec530801502d2120c54a8a37156e295c4cf8529006e289c03a89ea802b2adc2018823000229942b48abb0b7a1f4453085291382379c1558c0f02b232241f58e6b0366051437c8014806f000c00083c90ca619941ac86490b0e100c15b80370bad00b6000865306b200b2032c3fb13f100b632486530cca0ab200dc6cb07f6368200bc00306b2000427384030b0e1924183846505fe025c25c807f0571000666c8000800b377c001400186722aec640801b000200140398a61138e00945138017005a0192012c21700320ee403783030c2a1d4c1a083510eca2f6c01240658006006c03989c7150e01dc54a851d00ca001453083fd000e289c00b8361117627ac7328893158e19dc1318ad3124a2594250853b0cba196c3a78c310e2a2cda00bc0030002085c2c6800509220f2400b407780021b1410b858d000a131c31d8edd0606177a039c0030002006c2c680050ee21e4c53083fd138e2a1c2e4810300ca1bbc3e78c7d12be25ac4b28925161e227440c8d1300e601dc23f8a950a3a14c464e84510a7201ec4f586770cae19743ab8289070101ee2488bfa80ef085c29b8a371c0a01da039c1030b920ff429e8c89197639ac2088a2680cb000c0008ab7067601cc032847e802f01ec64b801702a101ce000858d000a0894286856f18aa1d0c2d385de8037320400d40658ade14342bb8edf15c61d14192833f0c2d006e4e38001000a01944e08a61150e0cf41fe85c900362adc039881b0762024a039ca8714c203c454a85610a3a09e45f186cb1cd601a648782928037001453083fd138e270419e8a8700020194362801b0a1a15bc155853d11362b6c6398a950aee131c76f8ea50c6e06dc02540658006271c000800509021dc43c9807300ca1f3c4cf8a5713822984543833d07fa31f44af896b124a2c3c44e8ceb1a2600d42ba81d70cee0ec40348c3102261d5c45a8917084501963c989c7000200144e08ab714c20cec543833d003614341fe82ab0a7a226c5638adb12ca31cc59b8a950d8215dc76f806480e7271c00285c9150d0196571852c806b2704049859880030ce455d8001006a001454a8c8114c20ff403289c7150e125c081848311ea22745758a27077201cc3e687d506462ada039c497103225941fe82870b862dfc5fe83bd1cd608ec033c00313e2137a032c3fd13d61fb44e38491049a0d8454383bd092e08cc40c8d6512ca0d645cc865280032aec6408005006a298403289eb02d6000c4e38a8702060ff452b899f0b8614dc0a9848104c62bac267889317622b4c2508c7503a600043e687d5098201cc32986170ade0a9c025400182060ff472e87ab1c7220443ca84c311ba230c41c800108ad01960028035138e2a1c530810307fa0a1c248807b049a17843f6823306c20e04563896517622e643298003079200641ac84070826052a02dcb4706d2372201acc811576016c0028035138e27045308a87152a0cf44e983fd0b0a2bec28483ef11ea1f3436c889d0e9614f417d405b9576320400289c7006a29841fe888f13822a1c67185850f9a1f542608ab70c2e15bc153830d009500d62058003000a170c240881b138e29841fe8e99133e295c4e08a27150e07cc6e0859906c215ac1a184e31812))) (q (q (ReplayFast.packedGroup 6 0x2e143294051800a014202ac9fd041101361fd87a5000a1b1409583910d46300c0d283d51ddd012e20186c50cca0d3c28986e30095011e000857b0a9900ce00189fd08061fe4332834f003e00641e4864902ba00cc28982b70142175a021ce391c46392c5be403189121972013c0030dde1e4c36583fb0036389c278895f0c722c3c68a402183e2354a00fc7f904a5002600184710cea0e2423d400599b2000c002801f0002299427b867514c2002423e8abb0faa00c42e180271732358c010402780062aec01885c307fa009c1d487d50002299427b8a57133e11f402182871c0a0eac47880671cd60d8c5a3879912be25ac4b38969115a22744728915168618940fa81ed014a204c45c842707b206140d38d0f02d9010e001803115761f540008a6508fa01347358b470043257c4b2896712d22494469881911ca245402a80030fda170c3ea815309ee19d4003899f0c4a186c0fa81ed0086125c2388e0f08da17945ff8021088a018c364881d061e205a021c0030bc60ff43ea899f152a387c543810311ce2fdc2fb875512122b0441640318006009c1d48abb0faa000453284f70cea00b41fd8043050e38146c580311965010e0018abb004e00b436583fb07521f540008a6509ee19d44f580431cd606ac3cc896900362f8448a86f1066e011c02ac5691045011e0a9899f0b021262016c045005a3812022c1ff13d5009e0018abb0002299427b8a57133e11f402385c3004e289c3f688f100320ee4022831300ce39aa013c0031576011c2e183fd0faa000453284f70cea295c4cf8055004e2e6436582a312be25ac4b48bdf048208e4569889d122a0cbc19b853d01e6200441481ed0c3e188202ac00315761f5427b8a57133e098c22c88a110ee25142508c75174e2d0c0e984250626158c02a402780060d842e180070002299452b899f08fa01347358b470f321c7c644895f1862009c0798925150e090c132840100b611c40908e85152901361df89f10812110a023cabb0faa011c0498019077200b40188678808f000c55d800114ca19d45138047154e000c0008047144e2aec3ea8a6514ae267c0268e6b07e20154246882280af000c20a86f11889015600183f104c6054c52b899f099e16045fe404d938e02c2023c003144e0d8455d87d502a6000453284f70cea001c52b899f13d60efc0ff83fb0d96010c73581ab0f3212ac4af896b12ce25a45f0824104722b4c456889d11ca245419b82e1159a33dc1eb80db038e073c1bf40438416101412285050871001666c80048057000c53087ed06c2024c40d89c114ae267c01a8895180e224c091805d00ae2b4c1cb8a79100a0e3411c8228801b0d8465b40058006270400f800114ca19d45308abb0faa001404983b1001a1b2c19a823b0efd0036001800114ca13dc4e087f10faa024c1d880470e260a1c356800d1cd61f544e08d9310450016001801f15761f54530800114ca1fc44e084f7001211f4513881b008e010c4f583d300c226e41318a95000a39ac032802a800b000c4e089b9152a098c55d87d50fe219d40038a57133e0fc400288a712d221f46b38bbb09de388c71d8768800b000c03087d509ee19d442388d7122a357c24a800512be25ac569889d09420554566402b80060d840008a650fe22704003847d0056227c09085590c161d9412e402b89ce20d422680eb086d00163ea8ce309de388c71d8445066203ec0158004808f0324488879c8087206c00f8a6100862aec3ea89c11dca208a021c003050e0004532801f001211f4324834b09ce010c735804715761e6453083f1144e0d8440d87d51382001c52b899f114e22cc4b4889b1ace13bc7118e3b006a26241bd88e31cc22154110808a808f000c55d879914c20fc4513836110361f543f889c109ee19d40038a57133e245427c804711262b1c56988ad12ca359c56284ef1c4638ec36088c705fe2414160852b07ae07dc1d040478006206c5308abb0faa27041f88ce30fe2289c4cf8a570cea13e454a8915108e1e641b08007006a26241bd80fb02aa090c50682650c8a088460188a1115e2b5443483d71c760832021c20f016a18ca018c367000500b610583b909ce0152006c00309ce00040a2822f0dce1be441a80310ed60134006814907821d9404b8083095a145406a401f99b2000c0048001133e295c55d8a6114ca2adc203801f064e289c016836113d62a5c01f8e0504c6011c2e18043047610744fc8c6b1126226c563805900be0cb4569885912ca12845d681d3084a204c3cc8229100a1ebc0c280f305ca06ba021c003157600245308ab7003e0c9c01689eb0002299454b8407007e011c2e18a2704c638141b08153000e295c4cf840313fa01bc449889b11322b4c4568859102a01cc73587991776010c119823f046e01ac0c280f3035e0f6c04282c1060101ae400883700d501ce00189fd080e27c441a828280df000c55b80091576298400f8327005a27ac0008a65152e101c01f80471c0a289c45d802e80d7000c1318ad304ae249409a898f08e2178c386865c808f000c1938a2704c638141b0800114ca295c4cf820b006e011c11d841d13f231ac7358893158e016402f879904522b4c456896509422eb46ba88050b0203743d782e307b500de20380c0803f2aec55b800114ca29844e087f1055600dc0498061003e) (ReplayFast.packedGroup 6 0x73454a84a10ace01341ac89ea802b29840028ab7001a2704155800b0d8a01444e386710565004e423815e801f000c0038ad304ae1ccc6b385430a8a099429185f51cc22432006c003144e29840028ab7055e2aec4e082ab00161b14003800114ca267c23e804b002e27f44f583d3007e03dc2ba89ed1372098c449889b113239ac54a8ad310b220540738bbb126a2a1c2e480b680172984002800d001e024c005801319b2007c55d401399b2104455d8e6b07e2271c00187cf0f260004377809310920ee45328a57133e2a1c0098a9508e214742af8c25194207742f785f112be388c26c8b1b0836098458640138006000423e857b179d002e001800d001e0ee400c8005042e29840008ab7002a055c1d281f906920d74140813f1cb2004c0058583023a2a7a00ac003000229941dc8ab7008e2a5423882af15761e4c19d8e7707d6024c424838502a6001c52b89c7017a1014543823b1cd6157c1b180151846224c44d88ad04ae249411a88d7086a30ec0cc813307b21edc70983a4802b02f411d838502a603ac00a88750772085c0ab83a503f20cac12c813f01860a6a00ac0030abe11c40038257046a10d461d85f10081003e002800114ca003410b8a2714c2003c00a801d07be000c53083f90cea1bbc0a98007133e1e4c3e78daf0d96006c4af8965187a13ec2798925161e20641978ceb0f7210840fe882d121200845438cbb0206347c696838700610086001899f0f9e1e4c6d7895f161e33ac69e8421000e1bbc3dc896b10b625941fc836114ae160c01385af0ba6173c53886af1986168c2d2875b035a19140808e7a803b000c377800f144e054c003800114ca295c4cf8cd915761e4c1fe87cf003a381413184591b9a249c4b884210a5e1ee423884cf0085007666c8abb0f9e0ff44f589c7150e172463e895f161e00740148e6a803b085c4f8879a802b000c0028a61001a003c5138361042e054c003800114ca295c4cf8ab7055e2aec3c983fd002a0aa44f58a971c0a098c635841d047627e4199832d1126226c5638913009e0164569885912ca2a541788c750af604842108179102607f440780eb1072172c09a80dd01be06b457885b90c86238a00ac003001e2adc1578abb0676289c10b800114ca295c4cf803313d62a5c7028015052239aa00ac00307fa1e4c1b088cd0832228456188af1c02044c71a8a5f07b204040798907046e18340c181870d2a311423885f2801f000c51382170002299466c8abb001e1bbc33a801507f60784365801f1cd630f41df84051785005666c8abb001e085c27380790f3627aa007c33b156e003c00a89eb077e0a6200ac00319b22aec5138001109231ac20e832b11262b4c10a8e05119a39aa007c00f156d00361ef800314c227040068093076200045328a57133e001400a87cf003e271c5438de7019615b400e8e6b07e22b64644849b11ce2b1c2e28877128a25c44b28e230765007e00183fb0d2d005600189c100022994006809300c229841d88849070a295c4cf8005156e004407b83fd138e2a1c1e1866d10821c2c0b08015047614f4036889b15b6142a00ac00300c20ec407b866d108205940f4802102c21c2c49383fd0b92246419d8385000e0a4400a8e6b14fa2f8c37b826115710056001856708e20ff407b833b00c20ec4003840313fa0a44735836315b2301c449889b03d607c449288d70e76124c27884bd0e8214043748d008023000c55b89c100022994049806114c20ec4424899f000a271c5438de7078600441fd823b17ae23dc44d8899108e205438580490541004655b8005001f0cec02a400d87be206c51389c1000229945308a57133e001400689eb0022003c00f80890075003e001800514c200045328a27138200344f5801100c20f4c1b0881b06762adc007803f040e27e41be876511260a3c7844011938e379a007c00313820004532800d13d601841e9881b144e2984002833b156e00fc4fc80110c46151c735851111250036006881b144e27040008a6514c2295c002800f0f9e007c4e38de700460194735801500a618ca00fc0030f9e1bbc2ba80631d1e224a007c0030f2629845138361103627040008a6514ae194c007857501ee224c44d8ac715a6211c56d8965138e2a1c1e18343166e142c558802108a21154229858714f21b1c20f8d54801f0a1c3298359001a1e4c5308a2706c2206c4e080070002299452b899f000a007c1fd89c7150e379c1e18b4f1126226c44c8ad3115a2b6c444850b042a39ac20c8b810056359c1ec826d0246062401e880310aa021c05f824118160bba006c81b144e27040008a6514c2295c00287cd0676003c0f4821101ee0ff40068062801f000c0008a65000a0cec33a86ef0f9a29845138361103627040078a9508e236d4095856704ce11ec2f7883f1126257c2ba8daf09ce019c5438de70e0209da033ca570a5212fc0868e6b07e2388c1e7400f800a0cec3e6881b144e27045308a570a6e018c4e38de7004639ac007806594c236bc1fd896b113a1662007c003080a0014000847d001e17642e886270c6229c43dd855105aa254a011c0230051003e27386490696135c04d800f0c66092c183891f013e1eea031c0030f2615d41fe8893158e2b4c58789651a26187c021405f8b061cdc08884bf08ca11aa02ec4c71d55016e10b86c50792)) (q (ReplayFast.packedGroup 5 0x14513800f002600241fc8017150e040c0088a9500360f7a00cc2571dea006200dc0030abe147423886cb0b9233d40468be71bc623e43ca879705a630ea008c003001a00140058010802f000c004800114ca004c33a8a270ece005c55d40098006004c0078a2706c2085c36280070002299423e8cd915760ff44e38a870206172400d8a950a3a157c75d8e6511da20641d48925001225944c68e6b0f322bd438a8be68037131c2bd863b1dba31642ef40138006003c513800114ca11f402d8ab713d60abc7028abb005e0ff408185c91176226c56d8ebb00ba2a52007c003144e00045328cd91576003c33a8013002f005c4f583bf0e69006603e8df6802f2a9c00140118002004200ac2170002017a009c00300022994007867519b22aec5138361000e295c4cf808f138e00b40228e6b150e098c1f88013152a11c428e855f114a04c400a8aeb181a2f8c44986430b6a171412b839d1bed0056001867506c211c402b82630abe229409781310f320fc4082801510ea224c5d38d51046e045a00ac003020a14741b08007115a095c4928af11bee2ffc32282b10549004e001801188fa0172007c00319b22aec51382170d8a00045328a57133e11f402d8ab713d62a5c01f8263006e386c11d8c6b13f2224c199832d00b22b4c2508c7503a6109402e8229022e2a52006c003000a002c362800114ca298452b899f1382003400780930762004c07b8eb119b22aec1fe80691cd6271c54380e10021004e04983b10002299466c80391576198419a823b07f61b2c0b3400f87be27040098a87001e001400586c50b9219c414f401394c227040078a27001a002c00280030002299423e80e7152a159c23881cd0d8a001c04085751126095c23d87890a89003e0018a61144e2704002800b0d8a00045328cd900a22aec73583f1001e2a1c10d80118ce22a52007c003000a336455d8a610016014473583f1144e0d8440d800114ca003433a89c1000e295c4cf847d0a52039c0e68a95137211c42b38db513d6099c05186cb0776003c01a896f12ea226c0e48012801f000c6da82650ace11c43cc83f1000e03ec077800f100a20fc467895f0f5e026448088a913320e5a006c0031382002c0008a6514c2295c4cf8005156e0abc1558abb001a024c00889c71092018407b83fd150e0f0c06585c90cda1f5c48c884110ee25f44bf870b1a86343c4168261053900365308005156e0abc55d89c10556002c0008a6514ae289c00683fb002a03dc2ba889b15b6005c54383c301960d0c2e4850b0fae114c206897b0d8e231a00bc00314c200141578abb0aea224c569800b000229944cf847d01ce) (q (ReplayFast.packedGroup 2 0xe1404983b900e2212402e843d08822adc54a83eb065633642388abb004a031c0ef801504761b2c7358a870776157c0078c231522224c2da85c50031003e3cc823b020a03d4007888512be0bbc17487af099216d4184400f8006157c238800704ae08d461d80d308690026006800b14c2001c0008a6514ae) (ReplayFast.packedGroup 1 0xc1d19020ce4001800108fa00144cf8a5714c22994003800b0d8a00340a982170012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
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
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h60 h95 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3319,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z787,Z4024,Z787,Z787⟩,Z1527,Z2415⟩,⟨⟨Z190,Z3524,Z190,Z190⟩,⟨Z966,(R Z4134 u50 50),Z966,Z966⟩,Z1818,(R (R Z2673 u50 50) u60 60)⟩,⟨⟨Z457,Z3724,Z457,Z457⟩,Z1125,Z2035,Z2834⟩,⟨⟨Z599,Z3895,Z599,Z599⟩,(R Z1313 u58 58),Z2259,(R u122 Z3091 122)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3372,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z817 1),(R Z4044 u50 50),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1572,Z2459⟩,⟨⟨(R Z295 u69 69),Z3574,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z996,(R Z4150 u60 60),Z996,Z996⟩,Z1868,Z2690⟩,⟨⟨Z493,Z3773,Z493,Z493⟩,(R u71 Z1165 71),(R u57 Z2074 57),Z2874⟩,⟨⟨(R Z650 u69 69),(R Z3934 u60 60),(R Z650 u69 69),(R Z650 u69 69)⟩,(R (R (R Z1390 u89 89) u95 95) u123 123),(R u37 Z2285 37),(R u57 Z3123 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3433,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,(R (R Z4076 u32 32) u60 60),Z881,Z881⟩,(R Z1657 u95 95),Z2487⟩,⟨⟨(R u7 Z343 7),Z3633,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1023,(R u37 Z1910 37),Z2753⟩,⟨⟨Z526,Z3824,Z526,Z526⟩,Z1210,Z2193,Z2909⟩,⟨⟨Z702,(R Z3957 u60 60),Z702,Z702⟩,Z1430,Z2343,Z3245⟩⟩,⟨⟨⟨Z161,Z3470,Z161,Z161⟩,⟨Z924,Z4106,Z924,Z924⟩,Z1754,Z2626⟩,⟨⟨Z410,Z3668,Z410,Z410⟩,Z1077,(R u37 (R u7 Z1962 7) 37),Z2796⟩,⟨⟨Z570,Z3874,Z570,Z570⟩,(R u57 Z1239 57),Z2227,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R u71 Z742 71),Z3982,(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R (R Z1495 u89 89) u95 95) u125 125),Z2381,Z3297⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z795,(R Z4028 u50 50),Z795,Z795⟩,Z1534,Z2424⟩,⟨⟨Z264,Z3531,Z264,Z264⟩,⟨Z972,Z4138,Z972,Z972⟩,Z1823,Z2677⟩,⟨⟨Z469,Z3754,Z469,Z469⟩,Z1129,Z2052,Z2843⟩,⟨⟨(R Z621 u5 5),Z3906,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1349,Z2265,Z3095⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z833,Z4048,Z833,Z833⟩,Z1643,Z2465⟩,⟨⟨(R u71 Z321 71),Z3579,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1002,(R Z4154 u50 50),Z1002,Z1002⟩,(R u37 (R Z1888 u5 5) 37),Z2694⟩,⟨⟨Z500,Z3787,Z500,Z500⟩,(R Z1177 u95 95),Z2117,Z2883⟩,⟨⟨Z664,Z3939,Z664,Z664⟩,Z1394,(R u101 Z2311 101),(R Z3180 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3439,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z897,Z4085,Z897,Z897⟩,(R u37 (R u1 Z1677 1) 37),(R u122 Z2578 122)⟩,⟨⟨(R u71 Z365 71),Z3644,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1046 u5 5),(R u37 Z1914 37),Z2767⟩,⟨⟨Z535,Z3829,Z535,Z535⟩,Z1217,Z2203,(R u57 Z2920 57)⟩,⟨⟨(R u7 Z713 7),Z3963,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1437,Z2348,(R (R Z3262 u95 95) u123 123)⟩⟩,⟨⟨⟨Z178,Z3477,Z178,Z178⟩,⟨Z940,Z4117,Z940,Z940⟩,Z1760,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3694,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1098,(R u101 (R u71 Z1988 71) 101),Z2806⟩,⟨⟨Z575,Z3878,Z575,Z575⟩,(R u57 Z1248 57),Z2234,(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z758,(R Z3993 u50 50),Z758,Z758⟩,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2388,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3333,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z800,Z4032,Z800,Z800⟩,Z1542,Z2434⟩,⟨⟨(R Z270 u5 5),Z3550,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z979,Z4142,Z979,Z979⟩,Z1842,Z2681⟩,⟨⟨Z479,Z3759,Z479,Z479⟩,(R u7 Z1141 7),Z2056,Z2858⟩,⟨⟨Z629,Z3923,Z629,Z629⟩,Z1363,Z2269,(R Z3103 u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3390,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z4066 u32 32),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,Z1649,Z2473⟩,⟨⟨Z334,Z3593,Z334,Z334⟩,⟨Z1008,(R Z4159 u60 60),Z1008,Z1008⟩,(R u101 Z1892 101),(R u37 Z2710 37)⟩,⟨⟨Z512,Z3793,Z512,Z512⟩,Z1189,(R Z2142 u58 58),Z2889⟩,⟨⟨Z678,(R Z3945 u32 32),Z678,Z678⟩,Z1408,Z2330,(R Z3184 u58 58)⟩⟩,⟨⟨⟨Z153,Z3446,Z153,Z153⟩,⟨Z909,(R Z4091 u50 50),Z909,Z909⟩,Z1712,Z2597⟩,⟨⟨(R u71 Z369 71),Z3653,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1054,(R u101 Z1933 101),(R Z2776 u50 50)⟩,⟨⟨Z545,Z3833,Z545,Z545⟩,Z1222,(R Z2218 u105 105),(R u57 Z2924 57)⟩,⟨⟨(R u7 Z720 7),Z3972,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1441,Z2359,Z3267⟩⟩,⟨⟨⟨Z182,Z3505,Z182,Z182⟩,⟨Z947,Z4125,Z947,Z947⟩,Z1773,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z444,Z3710,Z444,Z444⟩,Z1103,Z2011,Z2813⟩,⟨⟨Z581,Z3882,Z581,Z581⟩,(R u57 Z1254 57),Z2250,(R u57 Z3010 57)⟩,⟨⟨Z769,Z4009,Z769,Z769⟩,Z1507,Z2401,Z3306⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3337,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z804,Z4040,Z804,Z804⟩,Z1566,Z2450⟩,⟨⟨Z288,Z3568,Z288,Z288⟩,⟨Z992,Z4146,Z992,Z992⟩,Z1862,Z2685⟩,⟨⟨Z489,Z3764,Z489,Z489⟩,(R u7 Z1148 7),Z2060,Z2863⟩,⟨⟨Z638,(R Z3928 u50 50),Z638,Z638⟩,Z1367,Z2273,(R u57 Z3112 57)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3425,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z869,(R Z4072 u32 32),Z869,Z869⟩,(R Z1653 u95 95),Z2483⟩,⟨⟨(R u7 Z339 7),Z3611,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1019,Z4163,Z1019,Z1019⟩,(R u101 (R Z1904 u69 69) 101),(R u101 Z2729 101)⟩,⟨⟨Z520,Z3816,Z520,Z520⟩,Z1201,Z2175,Z2904⟩,⟨⟨Z697,Z3953,Z697,Z697⟩,Z1426,Z2339,Z3232⟩⟩,⟨⟨⟨Z157,Z3456,Z157,Z157⟩,⟨Z917,(R Z4098 u60 60),Z917,Z917⟩,(R Z1737 u50 50),Z2616⟩,⟨⟨(R u1 Z389 1),Z3661,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1067,(R u101 Z1938 101),Z2791⟩,⟨⟨Z552,Z3861,Z552,Z552⟩,Z1226,(R (R Z2222 u105 105) u123 123),(R u57 Z2928 57)⟩,⟨⟨Z728,(R Z3977 u60 60),Z728,Z728⟩,Z1470,Z2370,Z3291⟩⟩,⟨⟨⟨Z186,Z3510,Z186,Z186⟩,⟨Z956,Z4130,Z956,Z956⟩,Z1799,Z2657⟩,⟨⟨Z453,Z3718,Z453,Z453⟩,Z1112,Z2029,Z2829⟩,⟨⟨Z594,Z3886,Z594,Z594⟩,Z1305,Z2255,(R u57 Z3014 57)⟩,⟨⟨(R Z779 u32 32),Z4015,(R Z779 u32 32),(R Z779 u32 32)⟩,Z1517,Z2409,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3321,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z790,Z4025,Z790,Z790⟩,Z1528,Z2418⟩,⟨⟨Z191,Z3525,Z191,Z191⟩,⟨Z967,Z4135,Z967,Z967⟩,Z1819,Z2674⟩,⟨⟨Z459,Z3746,Z459,Z459⟩,Z1126,Z2048,Z2837⟩,⟨⟨Z602,Z3903,Z602,Z602⟩,(R Z1314 u58 58),Z2262,(R u122 Z3092 122)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3373,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z4045,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1574 u32 32),Z2460⟩,⟨⟨(R u7 Z305 7),Z3575,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z997,Z4151,Z997,Z997⟩,Z1869,Z2691⟩,⟨⟨Z496,Z3774,Z496,Z496⟩,(R u71 Z1167 71),(R u57 Z2076 57),Z2875⟩,⟨⟨(R Z651 u69 69),Z3936,(R Z651 u69 69),(R Z651 u69 69)⟩,(R (R Z1391 u89 89) u123 123),(R u37 Z2287 37),(R u57 Z3124 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3434,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z887 u50 50),(R Z4077 u32 32),(R Z887 u50 50),(R Z887 u50 50)⟩,Z1658,(R u57 Z2499 57)⟩,⟨⟨(R u71 Z361 71),Z3635,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1025,(R u37 Z1911 37),Z2755⟩,⟨⟨Z529,Z3826,Z529,Z529⟩,Z1212,Z2194,Z2910⟩,⟨⟨Z704,Z3958,Z704,Z704⟩,Z1431,Z2345,(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨Z162,Z3471,Z162,Z162⟩,⟨Z926,(R Z4108 u50 50),Z926,Z926⟩,Z1757,Z2627⟩,⟨⟨(R u65 Z415 65),Z3670,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1080,(R u37 (R u7 Z1971 7) 37),Z2798⟩,⟨⟨Z571,Z3875,Z571,Z571⟩,(R u57 Z1242 57),Z2228,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨(R u71 Z746 71),(R Z3984 u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2382,Z3298⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,Z4029,Z796,Z796⟩,Z1537,Z2427⟩,⟨⟨Z265,Z3534,Z265,Z265⟩,⟨Z973,Z4139,Z973,Z973⟩,Z1834,Z2678⟩,⟨⟨Z470,Z3756,Z470,Z470⟩,(R u7 Z1135 7),Z2053,Z2850⟩,⟨⟨(R Z625 u5 5),(R Z3910 u32 32),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1352,Z2266,Z3096⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),Z4049,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1644,Z2468⟩,⟨⟨(R u71 Z328 71),Z3583,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1003,(R (R Z4155 u50 50) u60 60),Z1003,Z1003⟩,(R u101 Z1889 101),Z2696⟩,⟨⟨Z503,Z3789,Z503,Z503⟩,Z1182,(R Z2138 u58 58),Z2884⟩,⟨⟨Z671,Z3940,Z671,Z671⟩,Z1396,(R u101 Z2317 101),(R Z3181 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3441,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z902,Z4086,Z902,Z902⟩,(R u37 (R u1 Z1678 1) 37),(R Z2590 u113 113)⟩,⟨⟨(R u71 Z366 71),Z3645,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1049 u5 5),(R u37 Z1915 37),Z2768⟩,⟨⟨Z538,Z3830,Z538,Z538⟩,Z1219,Z2205,(R u57 Z2921 57)⟩,⟨⟨(R u7 Z714 7),Z3964,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1438,Z2349,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩⟩,⟨⟨⟨Z179,Z3488,Z179,Z179⟩,⟨Z943,Z4119,Z943,Z943⟩,Z1761,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z440,Z3701,Z440,Z440⟩,Z1100,(R u101 (R u71 Z1997 71) 101),Z2807⟩,⟨⟨Z576,Z3879,Z576,Z576⟩,(R u57 Z1250 57),Z2236,(R u122 (R u121 Z2980 121) 122)⟩,⟨⟨Z759,(R Z3996 u60 60),Z759,Z759⟩,Z1500,Z2389,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3334,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z801,Z4033,Z801,Z801⟩,Z1551,Z2435⟩,⟨⟨Z284,Z3563,Z284,Z284⟩,⟨Z980,Z4143,Z980,Z980⟩,Z1843,Z2682⟩,⟨⟨Z480,Z3760,Z480,Z480⟩,(R u7 Z1143 7),Z2057,Z2859⟩,⟨⟨Z631,Z3924,Z631,Z631⟩,Z1364,Z2270,(R u57 Z3106 57)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3408,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z864,(R Z4069 u32 32),Z864,Z864⟩,Z1650,Z2476⟩,⟨⟨(R u7 Z335 7),Z3595,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1015,Z4160,Z1015,Z1015⟩,(R u101 Z1898 101),(R u37 Z2716 37)⟩,⟨⟨Z514,Z3794,Z514,Z514⟩,Z1194,(R Z2143 u58 58),Z2892⟩,⟨⟨Z680,Z3946,Z680,Z680⟩,(R (R Z1416 u32 32) u60 60),Z2332,Z3211⟩⟩,⟨⟨⟨Z154,Z3447,Z154,Z154⟩,⟨Z912,(R Z4092 u50 50),Z912,Z912⟩,Z1723,Z2601⟩,⟨⟨(R u71 Z370 71),Z3654,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1056,(R u101 Z1934 101),Z2780⟩,⟨⟨Z546,Z3835,Z546,Z546⟩,Z1223,(R (R Z2219 u105 105) u123 123),(R u57 Z2925 57)⟩,⟨⟨(R u7 Z722 7),Z3973,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1444,Z2366,Z3272⟩⟩,⟨⟨⟨Z183,Z3506,Z183,Z183⟩,⟨Z948,(R Z4126 u60 60),Z948,Z948⟩,Z1787,Z2647⟩,⟨⟨Z446,Z3713,Z446,Z446⟩,Z1105,Z2023,Z2815⟩,⟨⟨Z582,Z3883,Z582,Z582⟩,Z1288,Z2252,(R u57 Z3011 57)⟩,⟨⟨Z771,(R Z4011 u50 50),Z771,Z771⟩,Z1508,Z2404,Z3307⟩⟩⟩,⟨⟨⟨⟨Z35,Z3339,Z35,Z35⟩,⟨Z806,Z4041,Z806,Z806⟩,Z1568,Z2456⟩,⟨⟨Z290,Z3569,Z290,Z290⟩,⟨Z993,(R Z4147 u50 50),Z993,Z993⟩,Z1865,Z2686⟩,⟨⟨Z490,Z3767,Z490,Z490⟩,(R u7 Z1149 7),Z2061,Z2869⟩,⟨⟨Z641,Z3929,Z641,Z641⟩,Z1375,Z2275,(R u57 Z3116 57)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z875,(R (R Z4073 u32 32) u50 50),Z875,Z875⟩,(R Z1654 u95 95),Z2484⟩,⟨⟨(R u7 Z340 7),Z3613,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1020,(R Z4165 u60 60),Z1020,Z1020⟩,Z1905,(R u101 Z2736 101)⟩,⟨⟨Z522,Z3820,Z522,Z522⟩,(R Z1206 u32 32),Z2179,Z2906⟩,⟨⟨Z699,(R Z3954 u50 50),Z699,Z699⟩,Z1427,Z2340,Z3233⟩⟩,⟨⟨⟨Z158,Z3458,Z158,Z158⟩,⟨Z919,Z4100,Z919,Z919⟩,Z1750,Z2618⟩,⟨⟨(R u1 Z392 1),Z3663,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1072 u69 69),(R u101 Z1939 101),Z2792⟩,⟨⟨Z558,Z3866,Z558,Z558⟩,Z1227,Z2223,(R (R u57 Z2929 57) u58 58)⟩,⟨⟨(R u71 Z733 71),Z3978,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1472,Z2376,Z3294⟩⟩,⟨⟨⟨Z187,Z3512,Z187,Z187⟩,⟨Z958,Z4131,Z958,Z958⟩,Z1813,Z2666⟩,⟨⟨Z454,Z3719,Z454,Z454⟩,Z1120,Z2030,Z2830⟩,⟨⟨Z595,Z3888,Z595,Z595⟩,(R Z1310 u58 58),Z2256,(R u57 Z3015 57)⟩,⟨⟨(R Z782 u32 32),Z4017,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1518,Z2411,Z3311⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3322,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z791,Z4026,Z791,Z791⟩,Z1529,Z2420⟩,⟨⟨Z247,Z3527,Z247,Z247⟩,⟨Z969,Z4136,Z969,Z969⟩,Z1821,Z2675⟩,⟨⟨Z460,Z3752,Z460,Z460⟩,Z1127,Z2049,Z2839⟩,⟨⟨Z605,Z3904,Z605,Z605⟩,Z1341,Z2263,(R u122 Z3093 122)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z827 1),Z4046,(R u1 Z827 1),(R u1 Z827 1)⟩,(R Z1577 u32 32),Z2461⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3577,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z999,Z4152,Z999,Z999⟩,Z1870,Z2692⟩,⟨⟨Z497,Z3784,Z497,Z497⟩,(R u71 Z1171 71),(R u57 Z2080 57),Z2880⟩,⟨⟨Z652,Z3937,Z652,Z652⟩,(R (R Z1392 u95 95) u123 123),(R u37 Z2291 37),Z3158⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3436,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z891,(R Z4078 u32 32),Z891,Z891⟩,(R u37 (R u1 Z1666 1) 37),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z362 71),Z3641,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1028,(R u37 Z1912 37),Z2757⟩,⟨⟨Z531,Z3827,Z531,Z531⟩,Z1213,Z2195,Z2911⟩,⟨⟨Z705,Z3959,Z705,Z705⟩,Z1432,Z2346,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩⟩,⟨⟨⟨Z163,Z3472,Z163,Z163⟩,⟨Z932,(R Z4111 u60 60),Z932,Z932⟩,Z1758,Z2630⟩,⟨⟨(R u65 Z418 65),Z3674,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1092,(R u37 (R u7 Z1973 7) 37),Z2803⟩,⟨⟨Z572,Z3876,Z572,Z572⟩,(R u57 Z1244 57),Z2230,(R u122 (R u121 Z2977 121) 122)⟩,⟨⟨(R u71 Z749 71),Z3990,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1497 u95 95) u125 125),Z2383,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z797,Z4030,Z797,Z797⟩,Z1538,Z2430⟩,⟨⟨Z267,Z3546,Z267,Z267⟩,⟨Z974,Z4140,Z974,Z974⟩,Z1839,Z2679⟩,⟨⟨Z473,Z3757,Z473,Z473⟩,(R u7 Z1137 7),Z2054,Z2855⟩,⟨⟨Z626,Z3916,Z626,Z626⟩,Z1358,Z2267,Z3097⟩⟩,⟨⟨⟨Z61,Z3386,Z61,Z61⟩,⟨(R u65 Z843 65),(R Z4059 u50 50),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1645,Z2469⟩,⟨⟨(R u71 Z330 71),Z3589,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1004,(R Z4156 u50 50),Z1004,Z1004⟩,(R u101 Z1890 101),Z2698⟩,⟨⟨Z505,Z3791,Z505,Z505⟩,Z1183,(R Z2140 u58 58),Z2885⟩,⟨⟨Z675,Z3942,Z675,Z675⟩,Z1397,(R (R Z2325 u105 105) u125 125),Z3182⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3443,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z903,Z4088,Z903,Z903⟩,(R u101 (R u65 Z1692 65) 101),Z2594⟩,⟨⟨(R u71 Z367 71),Z3651,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1050,Z1931,Z2769⟩,⟨⟨Z540,Z3831,Z540,Z540⟩,Z1220,Z2214,(R u57 Z2922 57)⟩,⟨⟨(R u7 Z716 7),(R Z3965 u32 32),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1439,Z2351,Z3264⟩⟩,⟨⟨⟨Z180,Z3498,Z180,Z180⟩,⟨Z944,(R Z4120 u50 50),Z944,Z944⟩,Z1763,(R Z2643 u113 113)⟩,⟨⟨Z441,Z3707,Z441,Z441⟩,Z1101,(R u101 (R u71 Z1999 71) 101),Z2808⟩,⟨⟨Z579,Z3880,Z579,Z579⟩,(R u57 Z1251 57),Z2238,(R u122 (R u121 Z2981 121) 122)⟩,⟨⟨Z762,Z3998,Z762,Z762⟩,Z1505,Z2392,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3335,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z802,Z4034,Z802,Z802⟩,Z1564,Z2439⟩,⟨⟨Z285,Z3564,Z285,Z285⟩,⟨Z981,(R Z4144 u60 60),Z981,Z981⟩,Z1844,Z2683⟩,⟨⟨Z481,Z3762,Z481,Z481⟩,(R u7 Z1145 7),Z2058,Z2861⟩,⟨⟨Z635,Z3926,Z635,Z635⟩,Z1365,Z2271,(R u57 Z3110 57)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3410,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z865,(R Z4070 u32 32),Z865,Z865⟩,Z1651,Z2479⟩,⟨⟨(R u7 Z336 7),Z3609,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1017,Z4161,Z1017,Z1017⟩,(R u101 Z1899 101),(R u37 Z2719 37)⟩,⟨⟨Z515,Z3805,Z515,Z515⟩,Z1195,(R Z2165 u105 105),Z2901⟩,⟨⟨Z682,Z3951,Z682,Z682⟩,Z1421,Z2335,Z3218⟩⟩,⟨⟨⟨Z155,Z3449,Z155,Z155⟩,⟨Z915,Z4096,Z915,Z915⟩,Z1727,Z2610⟩,⟨⟨Z386,Z3656,Z386,Z386⟩,Z1058,(R u101 Z1936 101),Z2783⟩,⟨⟨Z547,Z3837,Z547,Z547⟩,Z1224,(R (R Z2220 u105 105) u123 123),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z723 7),(R Z3974 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1447,Z2367,Z3278⟩⟩,⟨⟨⟨Z184,Z3508,Z184,Z184⟩,⟨Z950,(R Z4127 u60 60),Z950,Z950⟩,Z1788,Z2653⟩,⟨⟨Z450,Z3715,Z450,Z450⟩,Z1107,Z2025,Z2817⟩,⟨⟨Z588,Z3884,Z588,Z588⟩,Z1299,Z2253,(R u57 Z3012 57)⟩,⟨⟨Z773,Z4012,Z773,Z773⟩,Z1509,Z2406,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3351,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z811,Z4042,Z811,Z811⟩,Z1569,Z2457⟩,⟨⟨Z291,Z3570,Z291,Z291⟩,⟨Z994,Z4148,Z994,Z994⟩,Z1866,Z2687⟩,⟨⟨Z491,Z3769,Z491,Z491⟩,(R u71 Z1158 71),(R u57 Z2067 57),Z2870⟩,⟨⟨Z644,Z3932,Z644,Z644⟩,(R (R Z1388 u89 89) u95 95),Z2276,(R u57 Z3117 57)⟩⟩,⟨⟨⟨Z87,Z3430,Z87,Z87⟩,⟨Z876,(R Z4074 u32 32),Z876,Z876⟩,(R Z1655 u95 95),Z2485⟩,⟨⟨(R u7 Z341 7),Z3620,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1021,(R Z4166 u60 60),Z1021,Z1021⟩,(R u37 Z1906 37),(R u101 Z2742 101)⟩,⟨⟨Z523,Z3821,Z523,Z523⟩,(R Z1208 u32 32),Z2183,Z2907⟩,⟨⟨Z700,Z3955,Z700,Z700⟩,Z1428,Z2341,Z3234⟩⟩,⟨⟨⟨Z159,Z3467,Z159,Z159⟩,⟨Z921,Z4101,Z921,Z921⟩,Z1751,Z2619⟩,⟨⟨(R u1 Z398 1),Z3665,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1075 u69 69),(R u101 Z1940 101),Z2794⟩,⟨⟨Z568,Z3868,Z568,Z568⟩,Z1228,Z2224,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R u71 Z736 71),Z3979,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1473,Z2378,Z3295⟩⟩,⟨⟨⟨Z188,Z3514,Z188,Z188⟩,⟨Z961,Z4132,Z961,Z961⟩,Z1814,(R (R Z2668 u50 50) u60 60)⟩,⟨⟨Z455,Z3721,Z455,Z455⟩,Z1123,Z2031,Z2832⟩,⟨⟨Z597,Z3889,Z597,Z597⟩,(R Z1311 u58 58),Z2257,(R u122 Z3089 122)⟩,⟨⟨(R Z783 u32 32),(R Z4019 u32 32),(R Z783 u32 32),(R Z783 u32 32)⟩,Z1519,Z2412,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3323,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z794,Z4027,Z794,Z794⟩,Z1530,Z2421⟩,⟨⟨Z259,Z3528,Z259,Z259⟩,⟨Z970,(R Z4137 u60 60),Z970,Z970⟩,Z1822,Z2676⟩,⟨⟨Z467,Z3753,Z467,Z467⟩,Z1128,Z2051,Z2841⟩,⟨⟨Z609,Z3905,Z609,Z609⟩,Z1346,Z2264,(R u122 Z3094 122)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z830 1),(R Z4047 u60 60),(R u1 Z830 1),(R u1 Z830 1)⟩,(R Z1578 u32 32),Z2464⟩,⟨⟨(R u71 Z320 71),Z3578,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1000,(R Z4153 u50 50),Z1000,Z1000⟩,(R u37 Z1876 37),Z2693⟩,⟨⟨Z499,Z3786,Z499,Z499⟩,(R u71 Z1174 71),Z2086,Z2881⟩,⟨⟨Z653,Z3938,Z653,Z653⟩,(R (R (R Z1393 u89 89) u95 95) u123 123),(R u101 Z2304 101),(R Z3179 u58 58)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3437,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z894,Z4080,Z894,Z894⟩,(R u37 (R u1 Z1672 1) 37),(R Z2511 u50 50)⟩,⟨⟨(R u71 Z363 71),Z3642,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1032,(R u37 Z1913 37),Z2762⟩,⟨⟨Z532,Z3828,Z532,Z532⟩,Z1215,Z2201,(R u57 Z2919 57)⟩,⟨⟨(R u7 Z710 7),Z3962,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1433,Z2347,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩⟩,⟨⟨⟨Z164,Z3475,Z164,Z164⟩,⟨Z935,Z4115,Z935,Z935⟩,Z1759,Z2639⟩,⟨⟨(R u65 Z424 65),Z3689,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1097,(R u37 (R u7 Z1974 7) 37),Z2804⟩,⟨⟨Z574,Z3877,Z574,Z574⟩,(R u57 Z1245 57),Z2232,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨(R Z754 u95 95),Z3991,(R Z754 u95 95),(R Z754 u95 95)⟩,(R (R Z1498 u89 89) u125 125),Z2385,Z3300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3328,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z798,(R Z4031 u60 60),Z798,Z798⟩,Z1540,Z2432⟩,⟨⟨(R Z269 u5 5),Z3547,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z977,(R Z4141 u50 50),Z977,Z977⟩,Z1840,Z2680⟩,⟨⟨Z477,Z3758,Z477,Z477⟩,(R u7 Z1139 7),Z2055,Z2856⟩,⟨⟨Z628,Z3922,Z628,Z628⟩,Z1362,Z2268,Z3098⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z849 65),(R Z4062 u60 60),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1647,Z2472⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3591,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1006,(R Z4157 u50 50),Z1006,Z1006⟩,(R u101 Z1891 101),Z2700⟩,⟨⟨Z509,Z3792,Z509,Z509⟩,Z1186,(R Z2141 u58 58),Z2886⟩,⟨⟨Z677,Z3943,Z677,Z677⟩,Z1402,Z2329,(R Z3183 u58 58)⟩⟩,⟨⟨⟨Z141,Z3445,Z141,Z141⟩,⟨Z906,Z4090,Z906,Z906⟩,(R u101 (R u65 Z1698 65) 101),Z2595⟩,⟨⟨(R u71 Z368 71),Z3652,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1051,(R u101 Z1932 101),Z2773⟩,⟨⟨Z541,Z3832,Z541,Z541⟩,Z1221,(R (R Z2217 u105 105) u123 123),(R u57 Z2923 57)⟩,⟨⟨(R u7 Z719 7),Z3971,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1440,Z2356,Z3266⟩⟩,⟨⟨⟨Z181,Z3500,Z181,Z181⟩,⟨Z945,(R Z4121 u50 50),Z945,Z945⟩,Z1765,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z443,Z3708,Z443,Z443⟩,Z1102,(R u101 (R u71 Z2000 71) 101),Z2811⟩,⟨⟨Z580,Z3881,Z580,Z580⟩,(R u57 Z1253 57),Z2241,(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z765,Z3999,Z765,Z765⟩,Z1506,Z2394,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3336,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z803,(R Z4035 u32 32),Z803,Z803⟩,Z1565,Z2440⟩,⟨⟨Z287,Z3566,Z287,Z287⟩,⟨Z991,Z4145,Z991,Z991⟩,Z1850,Z2684⟩,⟨⟨Z484,Z3763,Z484,Z484⟩,(R u7 Z1146 7),Z2059,Z2862⟩,⟨⟨Z637,(R Z3927 u50 50),Z637,Z637⟩,Z1366,Z2272,(R u57 Z3111 57)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3424,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z866,(R Z4071 u32 32),Z866,Z866⟩,Z1652,Z2482⟩,⟨⟨(R u7 Z337 7),Z3610,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1018,(R Z4162 u60 60),Z1018,Z1018⟩,(R u101 Z1901 101),Z2722⟩,⟨⟨Z519,Z3806,Z519,Z519⟩,Z1198,Z2170,Z2903⟩,⟨⟨Z688,Z3952,Z688,Z688⟩,Z1425,Z2336,Z3231⟩⟩,⟨⟨⟨Z156,Z3452,Z156,Z156⟩,⟨Z916,(R Z4097 u60 60),Z916,Z916⟩,(R Z1735 u50 50),Z2615⟩,⟨⟨Z387,Z3658,Z387,Z387⟩,Z1060,(R u101 Z1937 101),Z2786⟩,⟨⟨Z549,Z3854,Z549,Z549⟩,Z1225,(R Z2221 u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z725 7),Z3975,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1469,Z2368,(R (R Z3289 u32 32) u60 60)⟩⟩,⟨⟨⟨Z185,Z3509,Z185,Z185⟩,⟨Z952,Z4129,Z952,Z952⟩,Z1791,Z2654⟩,⟨⟨Z452,Z3716,Z452,Z452⟩,Z1109,Z2028,Z2824⟩,⟨⟨Z593,Z3885,Z593,Z593⟩,Z1302,Z2254,(R u57 Z3013 57)⟩,⟨⟨Z776,(R Z4014 u60 60),Z776,Z776⟩,Z1510,Z2408,Z3309⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z814 1),Z4043,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1571,Z2458⟩,⟨⟨Z293,Z3572,Z293,Z293⟩,⟨Z995,Z4149,Z995,Z995⟩,Z1867,Z2689⟩,⟨⟨Z492,Z3771,Z492,Z492⟩,(R u71 Z1161 71),(R u57 Z2070 57),Z2871⟩,⟨⟨(R Z647 u69 69),(R Z3933 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R (R Z1389 u89 89) u95 95) u123 123),(R u37 Z2278 37),(R u57 Z3118 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3432,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,(R Z4075 u32 32),Z878,Z878⟩,(R Z1656 u95 95),Z2486⟩,⟨⟨(R u7 Z342 7),Z3632,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1022,Z4167,Z1022,Z1022⟩,(R u37 Z1907 37),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z525,Z3823,Z525,Z525⟩,Z1209,Z2191,Z2908⟩,⟨⟨Z701,Z3956,Z701,Z701⟩,Z1429,Z2342,Z3237⟩⟩,⟨⟨⟨Z160,Z3469,Z160,Z160⟩,⟨Z922,Z4102,Z922,Z922⟩,Z1752,Z2620⟩,⟨⟨(R u1 Z402 1),Z3666,(R u1 Z402 1),(R u1 Z402 1)⟩,Z1076,Z1957,Z2795⟩,⟨⟨Z569,Z3873,Z569,Z569⟩,Z1231,Z2225,(R u122 (R u121 Z2974 121) 122)⟩,⟨⟨(R u71 Z740 71),Z3980,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1494 u89 89) u95 95),Z2380,Z3296⟩⟩,⟨⟨⟨Z189,Z3515,Z189,Z189⟩,⟨Z964,Z4133,Z964,Z964⟩,Z1817,(R (R Z2671 u50 50) u60 60)⟩,⟨⟨Z456,Z3722,Z456,Z456⟩,Z1124,Z2034,Z2833⟩,⟨⟨Z598,Z3890,Z598,Z598⟩,(R Z1312 u58 58),Z2258,(R u122 Z3090 122)⟩,⟨⟨Z785,Z4021,Z785,Z785⟩,Z1520,Z2414,Z3318⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
