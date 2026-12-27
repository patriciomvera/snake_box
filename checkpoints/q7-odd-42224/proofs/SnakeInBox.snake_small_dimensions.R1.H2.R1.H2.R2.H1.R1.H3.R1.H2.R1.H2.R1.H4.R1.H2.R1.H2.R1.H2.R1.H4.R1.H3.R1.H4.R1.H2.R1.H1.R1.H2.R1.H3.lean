import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s1724061 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 32438613270563) (lf 8191327264458147414166) (lf 3539285)) (node (lf 9731940489) (lf 34638441930775) (lf 1876069) (lf 94568200896536)) (node (lf 7896026205551422750854) (lf 103916399665309) (lf 15906676909) (lf 109963242962996)) (node (lf 88521156264080) (lf 8560262138234951729288) (lf 3482023) (lf 117661166649416))) (node (node (lf 13221568645) (lf 6936768500368374268044) (lf 14564384981) (lf 3457383)) (node (lf 10403111059) (lf 31339772813353) (lf 128108608413863) (lf 94568469331996)) (node (lf 7969822190145161560200) (lf 34638576148511) (lf 2023651) (lf 13893025846)) (node (lf 99517145063587) (lf 6241787981) (lf 3424537) (lf 1695870))) (node (node (lf 40133852274697) (lf 35737416605737) (lf 14967070875) (lf 3359103)) (node (lf 117108525670547) (lf 12416622745) (lf 128108608659625) (lf 100066832859176)) (node (lf 121508719730837) (lf 1630403) (lf 2023655) (lf 126456320278586)) (node (lf 8412526037914533249156) (lf 1958095) (lf 3391797) (lf 126459138850916))) (node (node (lf 95118293049477) (lf 12282388627) (lf 69825498701915) (lf 524295)) (node (lf 47830433718291) (lf 35738222026797) (lf 7449976939) (lf 11543248940)) (node (lf 14966841503) (lf 8412670172895966150788) (lf 16846250171) (lf 13423370312)) (node (lf 57727112241189) (lf 119311307530437) (lf 3522881) (lf 57727112241189)))) (node (node (node (lf 1597573) (lf 102815948431523) (lf 9076798001593970114710) (lf 3473751)) (node (lf 14026940553) (lf 11437260579666835849238) (lf 128108474179749) (lf 10201071640)) (node (lf 84628054144109948558278664) (lf 103916332548252) (lf 1957999) (lf 117659824472116)) (node (lf 15235063971) (lf 12175328519692063703106) (lf 3178765) (lf 13422788680))) (node (node (lf 13221798021) (lf 8707709976289488437388) (lf 14564368585) (lf 3359083)) (node (lf 1220629) (lf 31339772715033) (lf 8781695141208057757862) (lf 10469507100)) (node (lf 102814874558611) (lf 105015911309487) (lf 2056403) (lf 125356540198966)) (node (lf 99517413531813) (lf 14832738501) (lf 3195163) (lf 126458065109076))) (node (node (lf 110512261111941) (lf 11879702697) (lf 53332555817045) (lf 3473791)) (node (lf 117108525703317) (lf 1414164371881812010) (lf 15638257865) (lf 109962437656616)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 16577781943) (lf 1597504)) (node (lf 56627600613411) (lf 12396576851988690042896) (lf 3424567) (lf 15436071014))) (node (node (lf 1302673) (lf 33538661720085) (lf 122609909481630) (lf 1695879)) (node (lf 47832446984211) (lf 68723570860061) (lf 16040960235) (lf 116559775957036)) (node (lf 35736342732825) (lf 127008023060679) (lf 210015244632158) (lf 14362001475)) (node (lf 89462576903014139050622984) (lf 990910679573217476) (lf 3424585) (lf 89462576903014139050622984)))) (node (node (node (lf 1597587) (lf 33538393350181) (lf 53332287348809) (lf 3375457)) (node (lf 7674638256168252833928) (lf 7010591510958326464662) (lf 1044961022799544484) (lf 116558433779736)) (node (lf 84628054252200188107194376) (lf 35738356244535) (lf 16040943847) (lf 12080611380)) (node (lf 8338730055520019054755) (lf 1925325) (lf 3260687) (lf 14362992726))) (node (node (lf 1122439) (lf 11745452199) (lf 977398781112287384) (lf 3449251)) (node (lf 46731190542357) (lf 101717107974313) (lf 57731273498697) (lf 117658213859356)) (node (lf 981871590655615122) (lf 11806208975238779568176) (lf 1728691) (lf 12482773050)) (node (lf 125906229469349) (lf 14832738445) (lf 3391773) (lf 125358687682646))) (node (node (lf 6198790635083801870468) (lf 11879653521) (lf 53332555767837) (lf 10470088732)) (node (lf 99516339626117) (lf 7010609527555859234970) (lf 15638241449) (lf 11275075624)) (node (lf 10805829783) (lf 125908377215173) (lf 16577798361) (lf 14227767360)) (node (lf 100617059377319) (lf 14698586323) (lf 3391803) (lf 100617059377319))) (node (node (lf 1433735) (lf 103916265447573) (lf 12986944727638820388896) (lf 15301927012)) (node (lf 118208171548823) (lf 35738221912093) (lf 1941613) (lf 126455380754476)) (node (lf 53328528744465) (lf 44535120437257) (lf 3187075) (lf 15436636262)) (node (lf 89464347826477860678565896) (lf 990910679573102740) (lf 3195211) (lf 89464347826477860678565896)))) (node (node (node (lf 4630814725) (lf 90673421238059478307602444) (lf 53332287332377) (lf 3490145)) (node (lf 1812127763) (lf 9076653869361651826838) (lf 61029942616135) (lf 126454038577176)) (node (lf 6789122479188201341064) (lf 35738356211743) (lf 1941713) (lf 12214362166)) (node (lf 29140078370853) (lf 1925315) (lf 3227925) (lf 15436734566))) (node (node (lf 1122313) (lf 16040583343) (lf 14832853203) (lf 3391869)) (node (lf 86321931657363) (lf 12416639145) (lf 1621353597059760200) (lf 10469998620)) (node (lf 121508719730843) (lf 11806208974138999439392) (lf 1024053) (lf 116560715481146)) (node (lf 125905692565637) (lf 909391) (lf 3522857) (lf 15301640288))) (node (node (lf 24740152582149) (lf 12148170915) (lf 121510666338508) (lf 12080701492)) (node (lf 6641530511650192507012) (lf 9224218816401005428890) (lf 1908937) (lf 11275321384)) (node (lf 12819095707) (lf 117111747289221) (lf 1908921) (lf 15435874368)) (node (lf 8486285992611741450374) (lf 14698569875) (lf 3375425) (lf 8486285992611741450374))) (node (node (lf 1140957193) (lf 828761849185206420) (lf 15772475619) (lf 1032199)) (node (lf 118209782210711) (lf 68723570810909) (lf 15906726117) (lf 102266661453876)) (node (lf 88521223381137) (lf 99135754527527676485877768) (lf 3285391) (lf 1597566)) (node (lf 8560118005452542083208) (lf 1540279456911376406) (lf 3178833) (lf 8560118005452542083208))))) (node (node (node (node (lf 1106053) (lf 58827831877675) (lf 9076798002144061571222) (lf 3359063)) (node (lf 10805715085) (lf 1396149973103861798) (lf 130307497681093) (lf 98966247473176)) (node (lf 1253401) (lf 103916399599773) (lf 15906480301) (lf 12080242740)) (node (lf 1335331) (lf 8560262142083443769480) (lf 3522821) (lf 13422559304))) (node (node (lf 13221601413) (lf 8707709976289488486564) (lf 119311441764505) (lf 3506535)) (node (lf 14161207443) (lf 31339772813337) (lf 131407143526599) (lf 98966515908636)) (node (lf 10404368998033204142098) (lf 69823216705591) (lf 2023635) (lf 116560447045686)) (node (lf 99517413499043) (lf 5436448781) (lf 3473689) (lf 117661971955796))) (node (node (lf 40134926082057) (lf 35737416605713) (lf 16846119067) (lf 3383707)) (node (lf 117110136283283) (lf 12416524441) (lf 1908967) (lf 102265856147496)) (node (lf 6936696433977169445004) (lf 1728707) (lf 2023639) (lf 12483264570)) (node (lf 8412526040113556504708) (lf 1712209) (lf 3522869) (lf 15301836900))) (node (node (lf 112711552966797) (lf 12550824099) (lf 69825498701911) (lf 1105984)) (node (lf 30238650343447) (lf 35738222026781) (lf 7315742763) (lf 13087637548)) (node (lf 1318945) (lf 1630279) (lf 16846119099) (lf 1695939)) (node (lf 26940786663433) (lf 121510599237829) (lf 3547567) (lf 26940786663433)))) (node (node (node (lf 1204359) (lf 129205167038635) (lf 1777753) (lf 3490135)) (node (lf 11879587985) (lf 105015777091735) (lf 130307497435301) (lf 13087473688)) (node (lf 84628054252200188107210772) (lf 103916332482716) (lf 69826438324327) (lf 12080382004)) (node (lf 11476983971) (lf 1695949) (lf 3162383) (lf 13422805064))) (node (node (lf 73735) (lf 7449468967) (lf 119311307448473) (lf 3285391)) (node (lf 46730922074131) (lf 35737953542185) (lf 9076843046387410583718) (lf 13087506460)) (node (lf 120409073885339) (lf 105015911309471) (lf 2056371) (lf 126456051843126)) (node (lf 95119098552453) (lf 15906480325) (lf 3244315) (lf 14228095060))) (node (node (lf 92919001391241) (lf 97318390276241) (lf 68725987057755) (lf 3506559)) (node (lf 99516071190661) (lf 1414164371881811994) (lf 15638257833) (lf 13892911144)) (node (lf 8117414155484147122316) (lf 46734143692805) (lf 16577650871) (lf 13422362688)) (node (lf 30239724216359) (lf 14027399313) (lf 3506487) (lf 1032316))) (node (node (lf 1433745) (lf 11363464596172608667668) (lf 12986944728738600517712) (lf 14228185172)) (node (lf 84023517546408279781031942) (lf 35738221977645) (lf 16846282987) (lf 117659287601196)) (node (lf 53328528777241) (lf 7896134315035445444742) (lf 210015244632126) (lf 14362894422)) (node (lf 89464347826477860678582308) (lf 990910679573217428) (lf 3457353) (lf 89464347826477860678582308)))) (node (node (node (lf 1597603) (lf 26941055082509) (lf 53332287348761) (lf 3408225)) (node (lf 1204243) (lf 9076653869361651925158) (lf 1062975421309026468) (lf 117657945423896)) (node (lf 119307817394327) (lf 35738356244527) (lf 1076488969238724782) (lf 12080627764)) (node (lf 1351717) (lf 1794255) (lf 3293455) (lf 786511))) (node (node (lf 1237127) (lf 12819226795) (lf 1794139) (lf 3187075)) (node (lf 29138736029701) (lf 101717107974297) (lf 57731273498665) (lf 10469769244)) (node (lf 981886983952629915) (lf 11806208975238779568160) (lf 1126035161941164210) (lf 13087752250)) (node (lf 125905424130181) (lf 663631) (lf 3375401) (lf 126458199326806))) (node (node (lf 7379382255801213173892) (lf 797232803100295312) (lf 68725987057693) (lf 11275395112)) (node (lf 117108525670533) (lf 9224227824150620029098) (lf 15638241481) (lf 125355600674856)) (node (lf 12819112095) (lf 117111478853765) (lf 16577798329) (lf 14362001472)) (node (lf 127005875314855) (lf 14295916691) (lf 3522875) (lf 127005875314855))) (node (node (lf 1695919) (lf 101716973625493) (lf 15504023779) (lf 15436144742)) (node (lf 118209782161559) (lf 68723839311917) (lf 68726792478765) (lf 11543740460)) (node (lf 53330676293657) (lf 57729796874249) (lf 3195139) (lf 1015875)) (node (lf 97318121824421) (lf 52232641372183) (lf 3244363) (lf 97318121824421)))) (node (node (node (lf 78582687194285503361908741) (lf 103915728511147) (lf 48933972287513) (lf 3514795)) (node (lf 10134659219) (lf 9076653868811560468630) (lf 61029808136231) (lf 10201563160)) (node (lf 7969714099905612644488) (lf 69823350956087) (lf 1941681) (lf 13087719478)) (node (lf 24741763391493) (lf 1925339) (lf 3277079) (lf 1015887))) (node (node (lf 22541666164741) (lf 1450033) (lf 16846135515) (lf 3416479)) (node (lf 99516071190675) (lf 12416639129) (lf 15638257893) (lf 10470015004)) (node (lf 88521223348365) (lf 565315) (lf 827477) (lf 117660227125306)) (node (lf 125906229436549) (lf 1712335) (lf 3195179) (lf 15435874400))) (node (node (lf 24740957921293) (lf 12148170899) (lf 121510666272924) (lf 12214255623)) (node (lf 7822122132367603810436) (lf 9224227823600260169882) (lf 1908905) (lf 98967589650476)) (node (lf 14966579355) (lf 125908377182341) (lf 1777849) (lf 1015872)) (node (lf 8486322024707295297670) (lf 1744981) (lf 3408193) (lf 8486322024707295297670))) (node (node (lf 5435957257) (lf 846776247694688404) (lf 15504007331) (lf 1106046)) (node (lf 6715326495144419672198) (lf 68723570745373) (lf 15906726061) (lf 12080119860)) (node (lf 88521290514584) (lf 119310502125705) (lf 3326211) (lf 13422420040)) (node (lf 8560118009301034123400) (lf 12617996333166656798742) (lf 3211601) (lf 8560118009301034123400))))) (node (node (node (node (lf 1204357) (lf 10994736874783114616866) (lf 9076770979996205891734) (lf 3408215)) (node (lf 10805715081) (lf 1396149973103861782) (lf 130307497681061) (lf 100065759117336)) (node (lf 31338296188951) (lf 103915996946589) (lf 130307497500845) (lf 13893009460)) (node (lf 11208532131) (lf 8560262142083443753096) (lf 3547567) (lf 125357748158536))) (node (node (lf 11074183301) (lf 8707709976289488486540) (lf 14564384969) (lf 3539303)) (node (lf 12013756563) (lf 35737953558569) (lf 9076870068535266394310) (lf 100066027552796)) (node (lf 87421711769747) (lf 69823216705583) (lf 2023603) (lf 117659958689846)) (node (lf 125905692565667) (lf 14027432133) (lf 3490073) (lf 14227865684))) (node (node (lf 92918464454789) (lf 35737416572945) (lf 9224371956933029675162) (lf 3408255)) (node (lf 86321931657349) (lf 833265998702641304) (lf 15638257865) (lf 11274813480)) (node (lf 8117288054694580748428) (lf 1859779) (lf 2023607) (lf 12483280954)) (node (lf 1368103) (lf 53331750395977) (lf 3359031) (lf 15301853284))) (node (node (lf 253969) (lf 12550824083) (lf 69825498701855) (lf 1597575)) (node (lf 47830836387863) (lf 68723839311931) (lf 7449960491) (lf 109962706092076)) (node (lf 35736342749209) (lf 56630687899719) (lf 138004414546106) (lf 14227767363)) (node (lf 57727649128487) (lf 121510599237781) (lf 3342663) (lf 57727649128487)))) (node (node (node (lf 1335431) (lf 1053937981860438178) (lf 53332287348821) (lf 3539287)) (node (lf 14027071633) (lf 101717107859607) (lf 1062977070778040516) (lf 109961363914776)) (node (lf 84628054252196339615170568) (lf 103915929829532) (lf 69826438324271) (lf 125356405981236)) (node (lf 12013854883) (lf 1679555) (lf 3211535) (lf 14227767375))) (node (node (lf 188423) (lf 11879702695) (lf 14564368537) (lf 3482023)) (node (lf 15944596496389) (lf 35737953542169) (lf 9076870068535266164902) (lf 109961632350236)) (node (lf 120407194820755) (lf 105015844126878) (lf 1859795) (lf 12214829110)) (node (lf 125905692598437) (lf 13758931085) (lf 3277083) (lf 14228111444))) (node (node (lf 110512261177481) (lf 11879686313) (lf 53332555816989) (lf 3539327)) (node (lf 117108257235077) (lf 1414164371814563866) (lf 1908965) (lf 116559507521576)) (node (lf 8117414157133615890572) (lf 117111747322053) (lf 2023641) (lf 647232)) (node (lf 56628540153895) (lf 941365585509941392) (lf 3522871) (lf 56628540153895))) (node (node (lf 1695889) (lf 101716973740197) (lf 12986944728738600517664) (lf 14362402902)) (node (lf 100615582834835) (lf 35738221977629) (lf 15772442795) (lf 11543511084)) (node (lf 53328528777233) (lf 8486430125394151096454) (lf 210015244501054) (lf 1597536)) (node (lf 89464347826474012186542088) (lf 972894631594852500) (lf 3539273) (lf 89464347826474012186542088)))) (node (node (node (lf 873787397950718084) (lf 59926672416781) (lf 48934106505241) (lf 3440993)) (node (lf 1543675923) (lf 9076653869361651925142) (lf 1062977070777794724) (lf 10201333784)) (node (lf 119307280507017) (lf 69823350956091) (lf 1958125) (lf 102266795671606)) (node (lf 24741763391523) (lf 1925327) (lf 3326223) (lf 1695840))) (node (node (lf 1368199) (lf 12819226791) (lf 6376087579) (lf 3219847)) (node (lf 46730922074117) (lf 12416639157) (lf 57731273269289) (lf 125354795368476)) (node (lf 1286173) (lf 11806208975238779502624) (lf 1024101) (lf 109963645616186)) (node (lf 99517413499013) (lf 647239) (lf 3424553) (lf 14362312790))) (node (node (lf 7379454313395251101828) (lf 12282405043) (lf 121510733455517) (lf 11543830572)) (node (lf 117110136348821) (lf 9224227824150620029082) (lf 15638241449) (lf 126455112319016)) (node (lf 14966595743) (lf 125907571875973) (lf 16577667257) (lf 786496)) (node (lf 127005875298467) (lf 14698602707) (lf 3195197) (lf 127005875298467))) (node (node (lf 927837191354318982) (lf 846777897163571364) (lf 15772459235) (lf 1015815)) (node (lf 100615985488019) (lf 68723839311901) (lf 68726792429613) (lf 11543756844)) (node (lf 53330676293649) (lf 99135164195684672269221896) (lf 3227907) (lf 1597564)) (node (lf 6789194545579406164104) (lf 1540282755513507910) (lf 3260747) (lf 6789194545579406164104)))) (node (node (node (lf 10000343173) (lf 103915460059301) (lf 53332287234073) (lf 3539297)) (node (lf 10403094675) (lf 1515577) (lf 1612349146718330950) (lf 10201579544)) (node (lf 7969822190145161576596) (lf 69823350956079) (lf 1071986469257216176) (lf 109963377180726)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 3375385) (lf 1695868))) (node (node (lf 40133852209157) (lf 35737416622125) (lf 14832853147) (lf 3441021)) (node (lf 117108257235091) (lf 101716973658265) (lf 15638257893) (lf 94569274638376)) (node (lf 103914654638229) (lf 581699) (lf 827445) (lf 12483035194)) (node (lf 6641602578041397330052) (lf 1695943) (lf 3309867) (lf 1015904))) (node (node (lf 9887797112474236461060) (lf 12550856883) (lf 1826911) (lf 12214919222)) (node (lf 1237015) (lf 1548349) (lf 15638012073) (lf 100067101294636)) (node (lf 12819095703) (lf 7822338331541218279556) (lf 15638143161) (lf 1032256)) (node (lf 1384489) (lf 6241820693) (lf 3440961) (lf 1384489))) (node (node (lf 5436219409) (lf 846777897163456660) (lf 15772442787) (lf 85772107743256)) (node (lf 7895918115861830975622) (lf 95509714816837451367415836) (lf 130307900350637) (lf 12080144436)) (node (lf 88521290514576) (lf 119310502109321) (lf 3350935) (lf 13893173320)) (node (lf 8560118009301034107016) (lf 119311441649815) (lf 3375445) (lf 8560118009301034107016))))) (node (node (node (node (lf 1335429) (lf 102816082665643) (lf 9076798002144061472918) (lf 3424599)) (node (lf 11879456905) (lf 1396146674501730326) (lf 125909316706469) (lf 102264782405656)) (node (lf 31338296188937) (lf 103916332548268) (lf 1067481769849749676) (lf 116560312827956)) (node (lf 12013838499) (lf 876635) (lf 3383707) (lf 126457259802696))) (node (node (lf 13221666949) (lf 8707709974640019669132) (lf 14564384921) (lf 3211625)) (node (lf 7748434236364146507923) (lf 35737953558553) (lf 9076870068535266394278) (lf 102265050841116)) (node (lf 102815008792731) (lf 69823216705567) (lf 2056419) (lf 12214599734)) (node (lf 125906229436579) (lf 14832771277) (lf 3522841) (lf 125358553464916))) (node (node (lf 92919001325701) (lf 11879702701) (lf 1810525) (lf 3441023)) (node (lf 99516339658901) (lf 1531963) (lf 15638257833) (lf 13087604776)) (node (lf 8117414157133615939732) (lf 1613893) (lf 16577781975) (lf 548928)) (node (lf 30239321546787) (lf 53331750363153) (lf 3408183) (lf 15436054630))) (node (node (lf 9961593105864873607174) (lf 1482805) (lf 122610177917086) (lf 13422878792)) (node (lf 47832447000599) (lf 68723570860085) (lf 1630363545496281130) (lf 13892943916)) (node (lf 53330676293663) (lf 98531217821735768159698950) (lf 1711436585126035516) (lf 14228676692)) (node (lf 26940786647049) (lf 119311307415701) (lf 3375433) (lf 26940786647049)))) (node (node (node (lf 1335443) (lf 1417261) (lf 48934106603545) (lf 3318163)) (node (lf 14027202705) (lf 105015642742935) (lf 1062977070778040484) (lf 13892780056)) (node (lf 84628054252200188107210760) (lf 1564735) (lf 69826438291503) (lf 126455917625396)) (node (lf 15235113123) (lf 1794253) (lf 3244303) (lf 14228774996))) (node (node (lf 581639) (lf 12819243183) (lf 14564270233) (lf 3252619)) (node (lf 29139004497941) (lf 35737953443865) (lf 1908841) (lf 116558702215196)) (node (lf 120409073868947) (lf 105015575691422) (lf 1859763) (lf 12214845494)) (node (lf 99517145063557) (lf 15906611405) (lf 3326235) (lf 14362083414))) (node (node (lf 110512261243017) (lf 11879686289) (lf 53332555767885) (lf 10201653272)) (node (lf 117110136316053) (lf 138001528627387) (lf 15638241481) (lf 117659019165736)) (node (lf 2080595991) (lf 125907840344261) (lf 2023609) (lf 1695808)) (node (lf 100616656707747) (lf 14430150867) (lf 3359035) (lf 100616656707747))) (node (node (lf 1302663) (lf 103916265447589) (lf 12986944728738332016672) (lf 1106016)) (node (lf 118207768879251) (lf 68723839311925) (lf 9224444023324234498218) (lf 125355869110316)) (node (lf 53330676293661) (lf 8486466157489704943750) (lf 1720444884026638398) (lf 15302418532)) (node (lf 89464347826477860678582280) (lf 990909030104334484) (lf 3162443) (lf 89464347826477860678582280)))) (node (node (node (lf 1089541) (lf 90673421238059478307651620) (lf 53332287332425) (lf 3473761)) (node (lf 1812111379) (lf 9076626847213796245654) (lf 1892455) (lf 125354526933016)) (node (lf 119307280490633) (lf 35738356211759) (lf 1958065) (lf 12214337590)) (node (lf 55528088969251) (lf 1794243) (lf 3490065) (lf 15302516836))) (node (node (lf 1630343) (lf 16040452263) (lf 14967087323) (lf 3375485)) (node (lf 83418980840616371454885892) (lf 101717107875993) (lf 57731139051561) (lf 126454307012636)) (node (lf 85837127663781805736230924) (lf 11806208975238511067168) (lf 1024085) (lf 13893058618)) (node (lf 125906229502117) (lf 778319) (lf 3457321) (lf 14362329174))) (node (node (lf 1155085) (lf 12550840499) (lf 121510330736797) (lf 12080021511)) (node (lf 117110136283269) (lf 9224227824150619963546) (lf 128108474212521) (lf 11275305000)) (node (lf 10671579287) (lf 125908377247941) (lf 1908953) (lf 15301640256)) (node (lf 6715398561535624495238) (lf 14430134419) (lf 3350935) (lf 6715398561535624495238))) (node (node (lf 1187857) (lf 846777897163571348) (lf 15369789603) (lf 1106044)) (node (lf 118209782145171) (lf 68723570810925) (lf 68726792233005) (lf 100067638165556)) (node (lf 88521357631641) (lf 99135754527523827993837576) (lf 3252619) (lf 1032259)) (node (lf 8560118009301034123428) (lf 1540282755513507862) (lf 3342667) (lf 8560118009301034123428)))) (node (node (node (lf 11074084997) (lf 130303739076749) (lf 119311441764553) (lf 3359079)) (node (lf 12013707411) (lf 35737953558581) (lf 1612345848116068390) (lf 92369446043676)) (node (lf 7969822186296669536392) (lf 69823350956063) (lf 2056439) (lf 12214460470)) (node (lf 95119098552483) (lf 5436448837) (lf 3408153) (lf 1032271))) (node (node (lf 22541666230281) (lf 35737416622121) (lf 16846151899) (lf 3539325)) (node (lf 99516339626131) (lf 12416622761) (lf 128108608659657) (lf 98967321215016)) (node (lf 121508719763613) (lf 1614019) (lf 696373) (lf 125356808634426)) (node (lf 8412490009117514285188) (lf 1827023) (lf 3391789) (lf 1032288))) (node (node (lf 95118293082253) (lf 12282388643) (lf 53332690034775) (lf 12483354682)) (node (lf 30238247673875) (lf 35738222026805) (lf 15638012073) (lf 102266124582956)) (node (lf 14966579351) (lf 8412634141899923931268) (lf 135255501242552) (lf 13422362691)) (node (lf 26940786663461) (lf 12544200349672429617172) (lf 3506497) (lf 26940786663461))) (node (node (lf 82209907429036952849055752) (lf 1499191) (lf 8634112179769926238370) (lf 92369177608216)) (node (lf 7896026205551489900678) (lf 103916399665325) (lf 15906676941) (lf 13087703092)) (node (lf 88521290481808) (lf 8560262142083443769540) (lf 3449251) (lf 116561655005256)) (node (lf 32438747504683) (lf 9076798002144061571270) (lf 3391829) (lf 32438747504683))))))
set_option maxRecDepth 524288 in
private def p1724061 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12443a48c381ba100a460c0dd08ba100a45fc47308ea144a45ec19f0412088222fc45f07e920ae23686079056181a1eac405080e0f5423348038a86200a45dc4c30abd22e615f827c8c3f22d43e545f7893e187c31b43898bee0e223edc8830fb60cca45bc25705fe09ea45ac5370f5922ce38988b18a721f2a457c501092922b629c8712902b0ad440a48ab821e21fc19c48a989b2157a418c297052a08d441848a787da14c413d48a584f214c41f648a38fb6220a450c0e301be1f5244fc45d081122760e787dc9107039c142487986ca127a2d3c41d1105168631885a08b0b16142d345b7855a1d722c6c58d00cd16d606a82768b0316042db457f8afe16d443c489b8bc20cd21a7c34f09a6123244cc7d703e1225e31885b4912b06dc13d48938976123a448c0b111051f5e3eb85b4911f03dc14b488d85c605a4199488b8b6e18b42d14889885e157a443c41902e6042a1a4c41706920f7a441c16b1105221620d888380860442440c1cf0525066e0cd81f08beb0b841984579871215e42fa45a58c36169243fc7d70b4121f643981b303f2123c24883ab00420d720c0c5410992060243dc1cd050521e625981cd03d5180e321860290ef095c13a4875836607e225fc47306a212fc248487383660d6c248487182c60cca437c7d90c6d21b612480748bdf03341f645718ae217bc1c4418186d2210429684aa82f705ec03481808883056c22084668a3f147c2af486b82a205f2434c323050921864308075024e0cac16a4861840e2182433c35109192196094882490c711dc24745f18be20e22430c32905a5217e2e0833890bb1ef417986ec90b706c413c485986461d7242bc20905b1212e231856c82a70b5416c81531095215621680c9023d214e2a2855e90a314fc29c87aa909f0bac17786f2909b09340d681fc9087210c383853b0e19212e1198074909311cc24645b18c7616c2423c1a9049a07f2422c1d303f1210e29e853f0f4d21061b48547080920fe18782da907b15042a1836e90770d44290849090730d442484837839e097c14b4835867e0d041c042998a4a0a62419c22f1063054c03a482f834209d2416c25904e90d861c18381074a0d82415c57f0c2916a631a85a88b7f18ec2df482981862092413c25b017609da2e0c26b0b82176a2ddc6350b751d9e3b38014904b0f4c05347338e66197c00a48238fe20cd2409c8190c21202e2978490900f11dc24845c58b8a190c2ce480180ce0e242c686350be11fee1cd845a8fbb0a4c14b815d01f91e1e1a383ec8dcb14b41f084908933199c3b087890a6a14dc29c87850efe1c0440381b1036e202c36486e5093215042a2854f0f161e1c38e8821039a0b743a582410c830a9418d87dd066112663c485350f0a14dc3bf88070a721c043b086671016030c1e9855704b606dc37281b10d921e2c31c84990d1a14cc24383ef07da111c205855b08421e0c410878105ba118c3a58241055e05cc19c846d0bbe186630d86188aaf155c24483ec89331e2429c87010a6a1e1440381b10d9214dc3bf86390d1a1264157874a8c730b042c3c42d0abd12663c587890a6e1dfc3b086670a721c0429a8785100e202c1e981b70dca06c436484990abe0ad43a5871d05e60904409831b0b0e1764198449989321d2a24dc6390c76184a24cc78b0f1214dc3bf878308421e0423187610cce14e438085350f0a201c405855b10420b7420581b70dca06c43648193048205cc40083390e3a17642ee87fb0b0e15fc3c386030c8216d41fa85690932126c0f54807900e1e2a40ec3cf0809201e3c485370efe14e438087610cce14d43c28823103a1d2c41282b50e3a0afc36482c10d1a153c2ac829d0636201c2c385d9066605cc3c1482585ba0bd413d80d50d5920763b086670f1214d43c285370efe14e4380882304f2033c06180d70d1a005423b882509220f9c2af878b0e9620743c148258f1214d42668784904714bc298825b04b200541ad80d70922155c1f6482184b6030c13b481f8fe215aa40ec5430a8a1e0438e846310011fc63f886408b9b16142e6481b88a205bc23648198c86190240bc2af066d205612a8294902719042e2831b050a15b406e80e708ba100c3c0481187a614ca407c157014203ea406c5870c060fda405c1a703760052404c45d0ad1201e2e28641050615ac0e281cd0a121e1c402c473094d200e1e7840290030a9c18d80e70ada0a143ffc6470b9318c42e447fb8ff61dfc3fec5370f111fee29386670efa1d843fd84a506d610842af82b50e0214e43c447fb8a1213ac3c585150a5614a429386670efa1d84247848d00520d5c1ce84430f1214e438082b5034e157c00a840b08420f9c3c08783014e118c06e85690ff30fdc3fbc6470feb18c430347f387a214ca3f8c6430bb11fbe1e7842107fd170e2c285c28fdb0f3c1ff47eb81aa09ea2f2c05f045116562f2857d80ce15f42ca47e988a611b23f3c4cd0fc51f9628081b7091d1f8e280848e8fc302a413b47df8c7618e230fc6430c3d1f7614187db8bb21f6632185c48313062423f47d78c6217723eac00100ce15cc31a858c8aef00042bac5770ae917862c285e08bff18ec2ff45f380020e242ba862f0be5170631d85c0898f131c0e981fa8fa70afc2af4399873200523e8c44d08be11b23e7c35107d11f3614f82a70d05) (ReplayFast.packedGroup 6 0x1ef421281730f961ed418a85c70fe20cca430c255056a0b7417082e3041e09dc37986b9036a068c41e485f84ee0614012883d817e18d23bdc30f10291de626984250abd1dc6193856c8b1300e40884571862a223202ec219042e017410185710b111dbe0e280dd053501fe3a7807e8edb151439740f981f210120ccc19910bd1c6e18e831f0af50d260588451106a167c2ff83488b8f0c5442540978e0a025a086c25503e207bc0c981c504f20a5c05480dd02191696149829702ba026c07e459782e605a435945958e42004c00480110c6110d6301859c81f303e423383fe869708d40ec433d88e6224a166c2b50abd083e15a825504e907964258724800300040e5c449089e0e220c1c3c7078a05c2032c0650eb505c623084651001053601f81710221025e0098011001218b203fc01300220024317406590a21d7c3d5869b0e861c4404b86f305c2019435c876d00fd019609a869b0f7a0c442fa85d90fb217742d088190b9e0b843d5817308321e6c3b986750f56165405580b50f9610d4032871a812f025c3d540a5896e0dda04bc3110d361e6c3b9875f012e1ae40b480b1111a17642ee87d90b421dba04bc305029a0c1404b855b014a02fc31a818184b2068c13a40a5828e09dc05282590c69025e182820f0d361d7c04b87cb062221ec3e388830f6a1e6c3b9867510d20a0c06e81c503021e243de83110506071443480dd10f6220c3b581730986060c19b85d9103215ac2b6850908ba234a0c1c41b00860c4414181cb10d2038c43d8883048a079438d833d016a0d2a04bc7cb0f7a172432383110ada11742b587d90bb2172c2d285c70b2e04d434d879b0cea09fc0b9841908c6119423083370f6a091411f854300ce0b5c2de85ad012e0b34272820503061dc431a414d80c203440a6477584b602fc13b4771817e0f5c0a3880f0805025e091809701be042a1a5c1110696168c2c583768beb09042fa471b86460aa438d88688edf1db42cac111021600ec01f871a8aeb072c2ca443585920b2c2b68201086a15d22d5c5ab024516560e38890876b172c2c983f8867b0ed42ca833c8edb10643de475f854a0a9c33f41ff8ebe1a8417086a680ff01fc188874280ff05a40588241067217742d08111007e00ec08585d90b9e1f643b9879b0e8601fc0ff476b8a82150c3d94767897a11cc3b1c4910ec3123c1d5835c8ebf0b8c17886de83ff22440ff82c88e931d2418886df0e6a0904021833910fe04423a4c3330bb217743ec85a10216044401d8043007e1d7c3bd871b8e36224403fc1c70505016e02d83c700fd1c6e0e582828dff055c050810084430c0c02f82208bcb0c0c2f246e38412235400946c784ca233c22b81290022158416a46ab8802100c2a3836c8d1711d4299467384ca098c1cb466d875e0eac1f746678ac6194416a4091808a0242332c2651049194e21e85630ca6196613182d88cab14c41f746538ac60e5c328826505b112a625485210959194609783968383089411084fb0a02004c00481c08c870c0c43040158cde005231ac6770c6918ce32786328c631974318462f8cc618ba316c6590c5918ee33587668c5319b431446218ce6188230dc6510c35183e338860e8c1719ec30545f18ca617c22f5c6550bd517a633385e8873b19a41ce4341806e0d022ebc3bd10790dbe1de836e86d70ef41b5436d877a0db21b3c6690bad0cf61da833d06cd0e76332839c8027004c1ce400980120e72008c011073900563b680148c6b1dd400a46338d160052318c71b002918be3a480148c5b1bfc00a46298ed60052310c7710029186e35580148c1f1dbc00a460b8ef200522f8c6c7002917ae37180148bd31d8400a45d78ec600521cbc39700290d061a0801486870d0c00a438d871a005219fc33f00290d161a280148003175c00045af8bae16ba033c60f00cd166631785988bc718d42f845738c6a15ca2eac6350ba9160e31985828037178c00d45b98bc616e22e8c6310bd1165e31d85d080ff186c03f45938c36182a2c7c62d0c41162e31685ea89cf190c31484e680ff165c03f40678b26019a2c1c58b00cd15ee2c780668037160c00d40018af60002448c02d114121f6004887c90c309744304835882e22421b0c83506c121ae2078832830310940c0408d811a21aa426c4d110990f261d983c886cf00bc1b340eb805a03aa45fc3c1117d20562a28814907b0d0441e435d867e0d7202ac03100a90146018805080a700c402943cd87760f3207ec03301f90406019810081f700cc07d40ff806603fa0ecc03503b1075e01a81d683b700d40ed4467877e119a1afc33f06bd06261a2818888ff0d1423f4469877e11a21b7c34106dd0dae1a0836a8a270f04289436d86820db2220c3bf0881203e019880e91b3151c1b484a49067039c1fb42d785ae019a2b9c573000107d602281f48ba7178c2e945cf8c86173a045c08b1065091e127824700e9235e10482d291ab15841694575824600042ba85aa91a7100c29684a691a3152c07c82948c5709742b0820b05a516460e281fa880f14040d684948803100429184068a57151c1b4840685af18ac2c842d185ae14ac16848cf887610f416a48cd8e7a1d14231873a919703bc20148c987820ef42564439887210dc1ff48c781ba0fda404c5091011231601a8037095921d623984a48093)) (q (ReplayFast.packedGroup 6 0x1fdc1fd4749899a201a3a0c2f30661195632a83fa8e7f10141ff815f013603ea2e5c5cb0e7b164c1fb43d5880210141ea853102c2234239dc293052e0c3c06e87f90add1ce61fe84aa8bab0f3c1f442fd8b1a175417e4735819a0fb4010811e8c470d4c2f746178826239c40685d8893b12ac0c2823683ff05cc40b41b9893a188c0c3c59307e9027e452809f037104ce1ad80250929027e04f81330186035c399409f813e1d0c29a8616813f04cc04f8687114a033c0dc409f813e1d0c09985370a7214d439c86f90e7e0f9c23b81a70921027e39a8103013e1b0c09980a9030e244438a873b0abe1d0c39e8731058a14dc29a81730e721cfc48d80d509c607fc3a4473b813e1b0c2a085430e821cec0e680e7050e172c2c988328e6b040c20588cd0e6a21bc39c891b0a861cec209873c9237244404f81330abe1d0c162853504e61cfc23b883892230b340dc4187813e1b0c14e82a9030e157a466c41d0e7912be12c82b11139027e26d84af013e0afc0dc46a782d6042a04fc09f03710fe624784950a420f9c2af409f826606c404f827505ba1d0c29b873901aa033c06180d70d4e1a1c3998477091e124427883e706a2157c16687350a82150c38a87410e76039c1b2841507f218143ef856708a61cf204fc1330a5e027c12c8911092104ce09988a58e7221be29b87428e6f2064425465f86ca246a32ac5930c45185e266873e826704cc257c73f0a6a1d0a249c58b0c2d04ce09981b98df214e43a141878a8a1c520adc1a503720e6209cc365076904ce0c388fd0e2a197c39e84af0bee0a7415f82c10e621b0c34381730caa09ec249835106b61cd420e80430e6e1ccc1e983eb114a0f4c32f80dd01ce209439d8139087a1aac0ad81328e6f197c0c3873d095e17dc1608687057e1b0c24983510e6a010c20e83570e6205cc14e88fd0e2a1cdc43783eb114a0374073873b0a861014355836d086e0cf427c8012914b043c2ce87d9050a0c6c3a2486f879e1cec073810f0b3a180c4194493830e12bc32a827b05ba197c2fb82c10d0e0afc361829d11fa1c541f883ed1226111c1e7849109261cec25e84f101ce1d0c3a081cd0ace21bc14346558a62096c12c83ed06b61cca2fbc279114a096c12c8926895f1cc40c388fd0e2a10b434384210e76039c214865f06d61cd41538173119a09f413c82dd0a5e096c12c873306b619542488493088e1d0c25784bd09aa13c43a086c30ace07341b285f6919b102c15f85550aba1b0c021810f0b3a1f6414381c5039a1d0436fc4730955061e32f8193036206ec0db81a70d861b7c39983d30e8623340c3829d056a0b0439887150d0e0bcc120873d02e60ce42ec85dd0bbe180c2d08619125e10a42ae842112520dac3a08473046d24be39e865f07da0fac1a884470e6a1074021810f08da20cc496c0dd1257117435548cd85ba09bc4668730925310b421486870e6a05cc1578043096a226644c8338919b1cf40db86df03621b0c12081bb034e1ccc1e98557119a102c21684290842153434387350e7605cc1578043067217742d08897021e24340738714919b06ec0d3873307a606c436183ed059a157c1a887150a82150c39a87450e821cec1b2831b1235061e13b827d1042061c0dd873290671cec4668832924f0d6c19f492582ce0cca491c2ef05ca1be2471c2e511c51f4e26f87d290c3218416f87108fdf150c3f74907857e247a20dc0970556106a436c23110d9235e13188d690d7220c483886a90db062c106425184a221b2490c31b0509247e0d4825705fe09d248ec02706bd02b601d80ad02211f5612a82b3052d039612f8261067d038607280e10fa9246e25a81cd054a189624f86251233173443d4917819e22da48ac3510922244e29683ec9223009c39948e58b421852471c2dd05de0bcc17a86f90dbe1a9c47181b503461ccc472825b04ed15a62318568921f0aa447c490d84aa0ad4087811101ba242e054829711fa07140c981e8846f150425584a5046e075a484c1b7115d138e23b87e481330b2c04c82c90596138c09185af07110ed61da8286920f164c2e54905836e06ec0d38900920709dc13e825b04b206dc0dd85ea8ef3150c3bc49018d421dd42f542cd8a8a0b3247fc305017e09ea47ec2b504aa09e247dc2a9055e1c5a47cc32311ef212c3ff888291eb096c29948f388e61f92478c4530d5d0c8606880bf0c75038e0718320898b13142a4847b03aa129a471c27504fa096c12c88e291df096431942e785ca0b9c37d450d8a1a15aa476c6b3060a1bb20a7c14f059507ae12d8630833707ac2bb803b033507ae0ca81c703d523ae1418575050907be0f7810e8edf11dc1a2416582ca0cca0f7c76f03dd0c8619082848be702ac2f948e98f3a004c00480110c69239e0b9833291cb02fc471c0d10e65238617188df82de0cca46ec3150be9236e224846c805700b4015810e91ab0e841cf83de91a70d0c1a2853291430ecc1db846e862708fc189833091270ee41db85688ee311943b8406580ca1b5a20dc6cb0835221628484a6906b03440da827c8837002400980110be10196032872d0f561a6c3a1853f0e221d6c2a282b5055e218444987890836010c12a87cb0f7a0c540b983330bba168444b8885106a043c05486b901ba09e413b829703260c140e286f3048207a2449c4d90abe) (ReplayFast.packedGroup 6 0x193a422c9810d1d0a8e42282a293a31d5c1538728939f1ad406888b8939b1c8c153875093970f4c4e4853104f127260d081af06851f36439835b0f9a11d44e3c45708aa002224dc9c70df61a8c17a849a938f0ab435482f9093527161f683eb07520d7a4e1c00b000600344bf49c1806600d414b49bf84b602fc13c449b82d6114c238849b0acd26f63a582a70e3926ae3a582ad0e01227612f889c808b092c02281ab03f9220612f88808f9b21cc069852d07dd12b63e684ad108a12b44d587cc930f261c38840b3814202ca4cdc99b0e0d26ee38782ad0eb126e6149829702ba24424dbc70b055a1d5246cc70d055a1d5a404c36911b220241ff49b5863a143c2b547cd895a1f342a282a385461a123e6c29d095a1a0c499853f0d210a8e3e682a290ef0b7443b88e2936306840d7860a931b1abc3d2816b131920be12c882e935f034441d496d860209da45cc60f017e1ad245ac30f128d20ee0d788b8895b0a74256875b0a6e1d44499896d036225f2256c4ad0f960a7434e89a10a8a24cc45a44ad90761a6c41d84df054e12b4166872c895b20ec3de84ad081610a42a687ab02e6118c153829d11121cb429d87c3036223f44d786b908a211b44d88946935f19dc05f80d1095e18d241ec255061e0c54149809f039e0c041078277035e20f241dc53509be0a744d78697036214dc41d8690935f0a7415389af03621ca42a289330a6e1e9a4d7c2a7095a137c14e89af0e5214dc391883b907624ca4d7c88909be151416688fd1266102c4d789b38a6e1e924d7c54502e6118c29b89af0d5e26343f489b1861e184440a8603118d26be33580bf095e0c82256c29d11121d4c2568933131d26b63fa8647109526ae4d582ad0eb60a742a2893313560ab446649ab853a15144998990935314dc38849a78a7214d4386410588c6104c42589470c96041439e49a587d60fa4061833e934714dc3ad48c5918a1d6a4d0c75d054e1cba4cfc725054e1d4a4cec727054e1d52119c62f054e18c2106c2330419266e1568750933306c446449978a6e1a6a4cac5370d2116de2db8712932714dc3e549918e2214dc383498f8f6a14dc3d1498d8f4a1eac357846308a6251a478c0bf11e1262e29b87bc931311444a34987855a1d6a4c2c753055a1c224c1c30504f9260638282ad0e9d211642282a30e2d2116156884492ff18b4156862e92db137c3ad896d12fb14d43ab496d8a4220e4466c5370ea1103e466840f0f4a104c3d1440f8832103c3d748cd8d221a54206869285471bec1518688919314d434b48c5854e1cb2422c7cd0ded085610a8566895b15142a18725054e1a4a0abc2d70b5a048c16540fd82e60abc4b540b382ae03f201ec0b3007a0442253c37b0d8a0a7c360437b85560a8438b410983ee021c0fc404d908a0134265855f0212074c25184ab006e0dec46644a383a6132c251873b119904260e984cb095a129c462836b0a5e10bc3ee404d83a60984149830f052e03b40ae80dd0016211402684cb0abe102c4648251098e00e41bd84ab08e625b4084897b8f7a25e629c870a821304244b9c70d0a6a1c42084c1090d2e14d434d410992ee05ac05781090b4217744b9497785f20bb43ad497382d625cc4bac7570a6a1d6a4b9c2ad066525b6358867d0d661a8c35486bb0d72118c15682ef0c2d21160e98845111f098444748458996157c1fe81d3108a233628b81fa87fb074c26584ad094e0ff42978296908b132c2af81d30e760ff414b852f04be129c1a0801f100f145c0fb473b8062074c26588c9095a12ac293852f08f60a5c14988d302ba08e40228074809b132c2af81d31192095414b829300660574026811507fa12b425582390a4e11ec03a88d304a20114263411583a6095414b80330996157c3ee8807022a0dac42284ab035e068429388d2809b074c12a8293052e057401984cb0abe232407b88cd03f60dec256804d12210dee1bd836a809b132c0e98255052e00cc46480ed01ee0a4c04d88fd119a07ec0d8815d0abe102c1948075009a0dac256850912da1cec4b8c7c512df14d43e5473b84aa0a4c187896f0f7a1ed4231873a92df15ac32586190a6a1a5c3dc87b102d6118c3f4496d8d6a14d435c48cd84aa074c14988cd052d0a662a084cb0abd0a4614c829083730d942088463037125ae021841d022125a62b188e8832308cc11a8190905b069c4164967860a1faa226c44d08c211b2422c2b7108925960908151023d23ce25d88f292c7144423c84a692c309e400e805292bf10842af4591879e10841f542878b220a1a4aec1730671256e47182bf12452566285880092af0c6c4aac56d12a71fc4473495189b6157a4a7c15f01f504e607384150271253630685cd050d1cce12c825b0e65252e2f0860c929305cc425810f0b0a19324a3c56d102611b24a2c3cf0842150c3f7881d0e7e057c1f58943886e119a2b9c0ab016a15ca444c5431111250626a855e927f13c419e493d899a157a49dc541117524e62a084bd0abd11ae437846a926f0c7418f8800926b180c1fa493389be24c6214855e925f0ccc43f810e9253007401281f8924f008401481f8923705ac3f444ad899612b2488c239065923360ae8250914b044408780ab01d5222621284df0abd21be30383f490670a5c11a832c902f033c0db85f6900f0b0444447f78ada))) (q (q (ReplayFast.packedGroup 6 0x1484174829d0aa60afc2aa82c10eba1b6434e816f0482039c209813911560b3c3c580390f8a20e4433848b07010ba63e58525104209d430581a70bd10b3e14e82bf06721b642ee819d0afd0a8e16e82cf0e260a8c305854f10410b3e17c87ca8547153c16e852504ea068c37a82fb0f9504e60e68138849b13c42b340bd8a861edc3b6852301ba039c34e80bd023a0fb408f808506a20152119c7a100260044305420d8bba0cda0fcc46310d507d60978265001e00141cd8667041a0b620f9c1d30a9207ca0d5c1ab03e9012626b804883e7130436f41d193821f720c4c03706d50426084805303f1050e12e81d106520a4a096c3e907d6009c04d8344820f14c41ff4105871e10dc2c8891d07d10076003801d1252009c0fe8491045a11cc0ed4081895a136c3278081054626f44d088c5133a10740828537139901ae26d81b106ba092440584db00a601ac08481db08ee1d843a44105853a04544cf8463020a041c06a8143137e09e42978259046621cc0964105820a050e0d8812d8a6a2742082c91b0c261f7c229829d025a04142b3852f0a6a13c413c83f913a104b616e82e904ea095c04f41158a86257a083c6a5054e1aa2082c4531236184c3ef85670a6a13c424789d08103193c26d84ad053a15141268115130226dc4c285b7130e26ac20e85371336157c0a2808107ce04144bf8025003a0e940fe41058a6e266c231829d04c2030404d8295061e212c325861912360c92040c29d0a8a093408a8981028a193c2db8987095a26ac4db841d130a14dc4cd846306d6136c082808113760d9409681c503e6050c4bf83d307ea0d9420e85371336118c30486030fea162c2c786110c8e15a4284818911b2041c1f7844708da05cc0e1c5390df5041e20e8347091614741e1846f020e0dd20c4c4b1093d050e3278115130e050c082412d895a193c08a89ab049a261414e898106d616dc4c389b7083a15140a28105010226ec1b2812d04c225fc0a1c1b3134d04b623182970526037418789ad07f502062a284db009a074c25484ab0a2e14bc23984c709460b3c00f80530102021409481c30606050a082c29d0a8a093408a8981028a12b41b5864f09b604b408289ba828b003c44e412d83a6201c2544105822a193c4c384ad135609344c28365134e193c08a85b7130e12b44d589b7083a09344c28537133606244bf83d304c22604422854509b60a7419383ef06ae04b4299848f0a3613e408281fd0022114c0298081010a110c0a283258d520ab4351412d87a60984293847500220c944128295025a19444194325816603d42348444820b14dc4cd835707a609842318545053a13c427c8483020a0044299830f0ac60c9414a432784c20a7426d8545130e26dc29b899b0abe118c22383e309221254457852708ea13c428d84ff020a07dc008830f10da10f414a82db064b037404f83fb05ce18143ef85668313193c08a85b7130e12b44d589b7083a09344c28537133626041b5884509b60a7400281891376188433587cd06b621cc24a88af061a149c296852f08ea13c427f83ef001221b424d8447086610f416c83b3078a0f1c082809f064a0c9c18a82e70e8e19843708567100218dc285820309cd19ae3278115134e261a310c64f022a0a7426d8987124e07dc1d2c51b092a269a0c4c54503a61cec0fc4115849a193c26d84ad053a0b344b0843113aa0a742a2825513820dac26d82cd081604543e587bd0f6a1e243ad863508c6030c41088fd036206a40c48301107a0b3c42589c30f8d04562a2825513820dac26d82cd0816045447e8277036206a40c48301059e0e941c783d108aa0d7c1f743a5813e102c12a8545074a111c289897d02e617a418a8535128e118c3d845e98a6a1f12289c5350f710e9e29a87b0874b0e941d385651022234a1d3c39107320d7c1e983ee874b14b423f83ef07220d7a167c1d3137212a20c4c5451382136c026830b0bd20f4c0c483a707de0d7c1c883ab074a0b3a1d3c3a708b506261cd856303121fca1d3c3910cda0e9c167c1890a660b3c14981d103e6144c28e45e9867e0e341cb834308b60fba08ac5450186035430581150c5200542f4861b0c421026231891b06ca21ba126c5450c9e136c256829d12be26243bf87ad0f561d443d2866b0f1e266c0b9841d04aa2584126863b07ae03dc14b829503a60c3c1b6840908ba11044a388f1014d26262a2864f09b612b414e85370f961ef43c489870eb619dc3ce841d12c209540b9824d0c6a0f5c07b8297052a074c187836d0812117422080a7017e262435c424d84aa136c0d789dd041e23f4126825101a22344195830a93bf0564196496184aa06840e7810912c110261eb80f7081127760d788fd13b700740fe464f8d36193c341c5390d050ff62a283fd0abd27661e3817508e1275e1e3846e932b0c0c094814a8c0f181c1fd4879896221e2327c9950a8a1a6c32784db059a266447e85370d22108406180d7095e18ca4eac1af01ae23f24cac69b095a193c14e82a3132a1a64464835d89b615042af81b1067a11cc28d851509fe12440fe84a500420dac210835c932b1a74342868906361a6c34a84ad0d1a193c24b836d132a25144e9c6930822118c42589c386ca061e0c3864a849307f40fc82490a36218c0ed480b803a0084405827892c325840fc49819386) (ReplayFast.packedGroup 6 0x1e3a029c3930a6a131a002c393000a140412384c6800b1b2c0fb879d000a0afc1fe4005872a0e2c28384db06ce19a403985390e0a06c400281db000e09643a4827900d609240d8806d0a6e1e3c1d280cf00a501ae0d8894104920f9c1be811700d50d9e1de83c10a8221d2002c1b109b6073c28d81fd13ba00141b34283853e0c6c1414005800a01b42a289410a6e1e3c2bf842d00a507de1ca838b0f3a141c0fb81b107fb14e438241f7872a0e2c28384d106f607dc382437b8a721e720fbc2bf0a3607da168c79d048f14d43cb4239822a24c40c4422f8ab609da112c2bf105d04ae29b81278a6a1e9a045c5350da5017e09383030412017c0458503044d022e00681490606001c095820900be022c0d18842824f0c0c00680070256082402f80130c6e049c335800d000e04ac27d801284431f64144421f86f61bec15286f68323017c104800d000e04ac18184c70322089c0d181a58a7a1c420cfc7d910322484460856c83230c0c00680070256082402f808b0f85017e006800702560c0c031805f07f9022e0d2819f044d021e0ac808b045e01d4043811b02420a2c37f414984c61a9c104800d000e04ac181814907fa0b440318127048e22f41124149801a017c0c8808b02920564123414984120034003812b0606052431b84570025067e27e86728323017c13186a704120034003812b0606067c112405f84120034003812b0606098c031805f002611f431b856102b2190c19781910472087c277419f84120034003812b0606098c0cf88bd0442018c009847d0c6e06440ac8074844b089428181c08dbf1b4436486cf0d821b5433f846306ca039c3fb46a78346259a339c505002507960f287268cd7091c112434d869a115c1f4466786a6034c1f64385837a007c1c24661884e10bc0c4465986460a0a328c25704ed0e461c887fa82570c0c09585630ce6215a327c4290f9d07ae12c81ea8c6f158432c462589f2123a310c3d71195185e18d872d0c2e14d4309461786360c5438a85610ac61654293834e81d70b5c2cd80ea8c271f1418d87288c0b09742a583cf103a1fbc07c80330882158c3f9843705b6063c09645d788a605bc2318411128d16de4698399072e15922c5c0c712d915fe26c89308aab13fc27c88e88aa7061431a45518eea20bc4d786348967073425986248a430fac4e389c48a2f043c2e2828881f70f3c3f6873f02be271400280fa89cf071444244c78a0613ec47444c1841613ec28884ee8963244c246442b90ce0d44215891288d30034234424b8996092a0fac00b03e901362a4804c895f151c40442a98a8a24320cdc2a90335126e15488ea84931344124448388c6185a0c1c3b70305038601680e082e30edc0b8412d8a5a04b2234c00f095d11160ee806481f3152c07c405b82da016a1fec2630dc50f8e4e088308093012443e424b85720ff20a2c00d028904e6154813883eb158c0fa41ab849606aa026c2b900990ed608180808767096c47f434f89fe0d3a1c7c2e510c10dbe2a5888e86430354190436d8ac225a21b0c2570e650ca601b85d6864f00dc1b74325806e0db2167c1730f7d0a86087888b03d108ce06e8163023905ae2908762819b03341b08101819606bc13c40cd809e137c2a0854503620922042c0850c3d02f639a89650201021605e87c5064a033404285430f6e15043e4876d0a46149406b827905d20a742aa82c10db20fb434e8353071d03362918085005200942a683ec817b02142a187b70a821f243b6852306b602f40d981bb004a1b6438983ed05420ca205ec08506b6150c3db85410f921db42918521074a12443c584d50aa21b641f680d7019a1c4c34e82a1027102162a187b70a821f243b685230a4205ac16786d9039a02f44b787c5064e1c4c1508329074a1e2c1b281390d3a03241f683eb0f7e0ea422a841104660ed406e84f9091e154c42a811d010a01521d2c52109a620e2193c96f0f8a02f416786d902d6150c3db85410f921db4292852101aa09e414e8553058220e4193438f82721e2a1b5c0a90f0d0d7610582d8817b0b3c36c867b0bae150c3db85410f921db44b880bd0d3a0aa409c83290f16134c1a8837f0702022402840bd92e21f2c45685430f6e10b40b587bf0a4603241f683510f16104416786d90a821f241b2876d039a069c160860b017a1d7415283b4864b14f438942e98a4a0afc13c42cf92e205ac16780d511650b3e2a684d502d6148c29083ed07d60ea422a87cb046613e424781b11159023602781210706023408f42a381ce104c353416b8f9622b42a787cb064a14943b685430f6e1aec3df82a3059e0ba437a816b04f215043e485230a6a1f140d881a70db2182c0e6832907da02f41a8878b06ca10441da4329885210b4193c78b02721a72192c76d0a861edc35d87bf05460b3c17486f502d6149413c82150db20a943ae4215836217a20b5c0a9019e1a74073841302d60aa404086d882d705ac229810b0b3e16842d887df0bba04dc3ae821512b90ba62a187b70eda149417f875d0e8a05bc18882e904f202a4067869d01ce104c153888d05f321fc08542e9836e17a2167c5250f960b3c37a82e9104209d40d1860a85d3150c3db85410f921db414e8553057e0b0436c869d02721e2c2f48521036e20e2167c6bb05461efc33d85d70a861edc2a087c90eda)) (q (ReplayFast.packedGroup 6 0xc3c411856c8c5309542a28815052603740e286288c930bfc0da81a3138a0f4c2db458b857609542a2858b013e0e9c23185c70c9619242c9858f0f1e14d43cac7c10f0a0fd61b2841107e91e3e3e387c30f120d9443c841107f6071406e87d4881b103440d4787920a083a390c6fb0cab14e43ad43d58a8a0aec1ea8587099a195237cc6bf0a721b5a32ac973099f14f4267462990f210441b28654899f14e43e143a7874e1ed21eac01f0a8a0aec1ea855e87070f2c1c143d5899a210a079c545057603cc1ea44618df2171c384444d91ba1baa215c351099e0dfa159c463128d046620881188463133c215416182c2250a0c5c25d0315061e23088da82db06840d780148097012c0b64179834206bc3144177903215b20b6c17700e904662318365030e118c1b283f502de118c30686030bc21844199873f089a05b41d0831d1002142c2b4404b809605e408c41718ad626d42858170803f007c216861e803f1e1c00f87bd085a26ca00fc721003e102c213842f085a1e5c118877f0f52118c1b287ab05661e5435742b388c60acc12a858b0f1e027a3cbc42f08161e5c23187990a6e1f1c3c486b906ca05bc228882b0e751e6615982550b16027c2e385370c961f1c3c4859306ca1cea3cbc427056d1e560b7879190de1fa23c7c1870b8d1e1e2168734869709741de834b05290a6e21686ae846310b43d1418b831608c2017c02d005e0fea0c5c29b03160b4a3bec2eb0edb0904198423185360b4c11881d88ed3069c0dd862e8ec30904376436786ce1ed23a7c2dd05fe0cc4199824102de1a823a3c7b50c520bcc0da86ea82db05b44eb473f863e249239dc46307e915ee40c884b0ed1132e2bd871b047e0cda124c7b50b8e1d0a0e9c84f0e220bcc36d416782ce11b2034c92302961c4200fc1d30e4210b400f8735085a1ce4216861f0cc210b4217842700d206fe251853701db14ec3e14069898615240ea82b304aa270423988f3094a142428a833d109206ec19f80bb01da09dc40a82dd061e01a43d1877f0d5e044e2eb87aa80d30adc23185370ade1b5c35c86f30c9a05bc120889a803f10b4330842f084e0acc12a8549081609240638301060a044c39a88fd013e130c0ea8069037e007c08c80dd09961e9429d87b88997187c4c784630ff2171a251c1270f5501a62a481d511fa0acc12a89c108e606ec25285b701da205408c891100ab01a402a42b78a6e1ed20e9c2b703a6152433084cb09451ce64c587a48e6f21444c8473593461d42399c5370d991c86216872113210f8e36685370dad044e08983e28e4310b442840c58172031431a470591c21fc42e34199848206621f1c17907c5053e0d181b50c1502660a780988dcf09e40d789c48dc7130c16646cb88aa115c04b41d588f6075231bc00f0c6d1b1e06180d711a51a3e3a982af0d9d19ce09480a68cd7111c23645ef86b617ba010c3cf019204841f68021138907560ea84aa8cd319a420684170f0119a63d184110efd12a626584df0649128e25584a90a5e0a5c07684a285bf0d5c424414b84ce0b7a0a3c45708aa0042041c14702960544041817e869b0f3c20f834c8c8700440048013002906f600981bc86af0d6c1ab839d0022004c19f464188ee14ca282c3570a0a12521acc45706b118de0ea81d08c0b037408745cb806600dc2024291806600d414840fb879e03ec20243ff929e0ffa27ec1ad08e61f8a02fc3cf09f90016002805e8a4300142904087800a021a0c8c0050321052600281488b0300143e643d5800a0f52128c00504a100260028008802300140084507800a1b1a0e0c0050381004e002801287c700141f14153800a054a1f8c0050c8501d6002807485cf11cc280886685bf027c16f82e70eb50bde427875b05ee1b821acc0d306b20fc2268c9770d720bbc35444c187d2009c1f541fb83a60ae41b7824b0996097425184d0811f022404781fa88f3136c1c5428d88f21584260412d825a0da414644fd883e1f3a277c58103d90a3640e828d0955134639c8296898f164406080d30c620d04302447d8a021bca20dc5610f8e1bcc23c84c0874311b41d0846e87831eac1dfc6b908ae115447443bb862a0eea1dec25d052d04b623d852d06d2107c42087ed01f200cc21b812c87770b7c19943958996150416185868727118c2e5438b8572214a036c1af00d90df6214891486f70d941fa436788c60fda124c0c704910b4606782c1085a18e42fb855704a7069c0dd807387a60d0a036c0cb04f901ae45181fe800b0b441c9839507161d3c1b38005053a01ac20d400580da00141dd83c1099a1474039836704a61e843a7879504760ef41df837d0a9e156c1bd8705056a1f9416087210a5a1a3c18d83ff02e60cdc3c883fd8e6e17621bec79d07fa01ae036800507760f04266851d00e60d9c129879d0fca06dc0354367800a13343ce837b0e0a0afc0d8848f00d714bc13c83f900d5092612a82b304ed091e18888e083ef0bb446f4117836e22da029c24112b90016002839300a61e5c2808555099a0d9c3738799022e1c840e687a10e9e076e12082f30c81045e26683670f321b9c2a2874f04820bcc3ca87a107fa0ad4166840b022e0abc347863900d5045e1de83bf0a6e1e3c3f7863912621e44347877d06ca118c4ae894b07e9014e1ca838b0902014c283406b8a6e) (q (ReplayFast.packedGroup 6 0x21c18d80e901720c6c08d87cd0d461ac406782c11096044c326809f11c6173443482330665046e3da87110d721c1406782c10226027a074c01f010e0c6c1e7854301d217643ec88190ada117433940e98a860f3c2e580e90b161f3435186a10582205c08cc5350d69044e3a7865081d3150c1e785cb0e221ae406782c111c2044c16888a9013e14fc37940878cb61c6438f872d0dee1a9406782c102de114c17a8087065a095c13b82ff0dba090419c85db0fbe159c29a84f10e5224e426682310e56045438e81190e49021e17a816f0582033c32e83330a6a176439488190bee07942b683830a861174310405580c2049c003801f02360c6c02a8087017317643ec881910961c24160887b0f661dac45d4087800e018400f812702360c6c02a80b9019204d42c58149013e0b9418983310e7e09140ad808705820c142da890304fa149429888a901e5021e18d87090cae1c0c23084630b1a19343e785a90b7617342e981c710d20b2416580e9010d056e18d82b70db61bc4160893a82931e5438486db1096052432685cd134e21ec38784bd08e608dc173818881731ed438887d508c61e540e687cf013d015600f8007024e018408d831b079e150c2e580210e2201542ec87d908f21c3c20b879680ab03242c8845508ae025c1e783ed0a86172c18d858b0db602e4199816309f6269c2f784cd06a2015205cc0c9079e0fb42e589230172052419f85ef134d046e32e872d0dee0b043ca832d0042079432685e10b161b7440b85350e51008616080c9079e150c2c888a905a203cc010813f04f9018600f844d0636007c030844d024e001c08d85d905060f3c2a1819e823707dc29c86b880c3007c0ad806080cf052418185310a520f441e9834305a60d64105800880c3046c0938007003e113403082830bb1018609a877d0a7219d43cd87b500c2118c04f814b04921f3c18983bb06621cfc32681c703be05d42e185cd0ba609ac16b806712420b2416580950b5a16f4043c123070e0812030c7f102920c0c3be80c9026a099c1ed86770f6a01841f583ed08ae11541e0836d06ba0cfc33387890cbe106a030c67702920c0c06485310a520f441e9834306b20184004820b05a60b6404381c08237007c08d815b8636113208dc1270192164422a8457000e0f3c1f685430b9604d41ed801f089a1fdc3fc814b033e176429e83330a72058c1e087c30aaa1334118835b00ab11d4247815b01de188408d805508cd1fe606483cf07da172c05c830302920cfc03080090052082c27d82268fef1fc40cf85d88fe31df429c86f2889b14e439642b7839a21ec3e787d908c6176422642838a7a0c6c3ec8819050621ec425856b038a1ecc3d8876b056d04c6169813105b11f8e12c833e833f0c6c0cf47dd89a6219a3e6c16f05ea0cca3cbc7d910320a14330c92d0ad914fe0798916882f0acc420440d8b1623743a14127824e1cd21f1c39305090ade2848159897a2012093c3e3000e049c0b7879706360a940ac87ab05ea14e419987070bb20b043ec812b10f624e43d441598a7e14dc38887d50582056423187cd0f69056618d82a50a6e11e4308840d10361ed420b854311521e22098c1590261049e09386610d5d049e3cb831b000e0adc3d5812710961e8c2a188510e0e0b042af84cd0255049e3d582a5063619342f0858b0dd2214438380c705820c144818126856f1f7423182b7000e14fc29b87cd8a861f3407647dd8f2e001c29f87dd0a6e1f563e385410fa91f76152831b039a1f3c04f879513511f5638887c7058222ea3e7c6590ffe15b23e6c711058224f23d0c0c7058209da3cec81f0be91e6606382c102390d76132812906ba00423cbc01f0e461c5600f87148f2b031c160825712d91036231840c8ed3149439b452b8fb214aa39bc5310ce7230c142452b8a560ace06e8284853706d413d407b80f611c2083c525020d02e605c8672800f10b40038738822709041788330800f1cd4003840b003e109c217829b0ed20c6c15987a302261dfa159c16f08a214dc15987b485370a6c330c5370d71001e21680068707069c1c1402380460d7a003c7390e6a007c00383e3054a1da2003c3e30ab6007c39a8661085e109c3b4831b0e6e031c4c780070f56212c32685e10b161ba4182877504ee09f412c81b50c75001e00387fc8f1f0b7432888e2800f0c6c4c785370cbe1f1c00380ec8edb214438340078a8212f400347698e461c5629b872c8ce7099407782908c930994148458b84821d022c3c1bb0029137616e876d11d9001e23982370956001c0c2876689af14a405344798fb221ea1eac1bb034e17c21c1c1bb0c610cb618d83150e290aee3b4827a85230f5c33940f3938a00a41f6401f81e6151400f82bb0b0e13344b8401f81e61eb407985450576007c29d893d0f89040626d82cc80e7013c0238031019e09e40d081b100e62712019c0cf023e09e408080330342272419f83ec81e7007c23c80f2837f0d4426b838080e313741c1406f806600d4037807105220ef419640f3803e03cc3de81bf059a133428941bf92f603ce2a282bb003e0f5412a82cd13821b8c26684d9064a03cc0df80cf04ee09e4324897505760954067827705ba0e9c231858b0f1e14d43c286b50f2a10440b786030c221fa23c7c4630dae1f1c3e187890d721bcc0b782410c52) (ReplayFast.packedGroup 6 0x276406540798bba16842ed85ff0bb220640b98419023e01e20bec25704f606ec0d38635025207d414880830aaa116423c83a910921f1a0bac01f132d056e1eb80f70805054e05f814f81a218d20a6c2f9066d01ee22880b1062a05cc20c807b111904fe053823513bd048e22880b102e610640914127876a1b02091c11300f701ec078c5df0c3205cc20c80cd01e104860ad849a823f05cc0a682450b42083208ec69f0d7a001405f80d10be101ee2ee85df0b42186403d8110803723541cf83a30bfa180400d81078fb2126a078c41908e2061c2ec85db0bba20642ff85a100f103be0b980cd88ca251a065c1f103d207340e385730c4e14ec25c4079883200ac0ad811107be235419d83710195016610c821700b201e410182010be60442065c3c90bf617e42f1850d0b05031e23186928077095415a8276803700ec00d40c5824613940e540bd899a1404247852707e2093c2f240bb80760442046c0e707c5013e26f838a803f007c33d87cb010a013c046871305a217a2046c01f116101b6182806d104e053a036c0c71305013e00f861e8097134c24a848f06aa1dba019c351006612fa023c351114e00ce12983ec803f007c003804b0cde023405d870b019e0af401989cb085a0e54036804707d60c9c02740bb8096049a046c04b0e7101c62978278808f0af433780cf1396096c12c8015008e02f2036c2c3044a032c41380148097001c062804b0cc6023406782bd139601b4019842d07d60e5403883270a4a013e027811e811b1c84025c0c5000e012c06782bd006610b41ca832700e214942918277023e013c1f5407189b618e2027c04f09be023409f8120808b0b743c7827d104220bc0d7863480670af40678423079e0fb41f580ef075201c409f845b086e02ec019852504ae0964083840306160d04078862302fa0c940d584a1008901c61e783ed04fa09dc410882f035e14942e5833e80970314003801f085a0b0c1ca8073064e012c38886f7063601c402781bf134d01c6384884b0c96164c23183950e1e0fd4380404b818a001c1618073003e05d40258539072a0c9c161842d00e2013c0df80c98a7a1f0a038c7b508c60a7c18d8789082203341f181770d7203742ec80c910e20472025c29f06360e5419382c3085a0b7417784d105ee052c02586770f6a032406e86ff07c610443c4804f09be24cc03881210a3e14940a94175803e1132039c4db022900ce15e8073006502ee00580ba823f09e40d886e681df0af40678121023a00c4023807301de1f8a066c29f063605d2062c007023e0b0c4288707018a10bc02784df0199031608f8751003e1c8c18d87ab000e214438380c50f460b0c3bf85d70d5e031c29a87a709aa06c413c852f091e1d8c28d804703f9047e4d18007023e214429b84df009e10bc1618711019b1f4c29283290199047e42881c10cd214dc38a831b0382062400387110f6a1e2429d884b0f86192c26a81b10b261cec1b287c708e60cf428a811e83b7048c0e5c5af0395070600380c58a86109c062411f8a821292062c2c312a1012e33b8191018a047c08e8047009618d410382650252135c16c417587fa07da065c0cb1075059e232816680fb05d419b807d08e101b6417882700da18ba0adc3b9076e15ba05dc2bd01760f5c077811f009e1aaa0a4c1a1035e18c2089c16f00430bc41994007803e001c01087270da21d54337811302921c2c3de82c112761eec0b186ed102e056c3dc4163839a076a0adc5350f79052601081278a721ef2089c0210e71028e3ec8769010e09ec20081b503460d02043c7d90565008600380210eb6021c2a088bb0582070a043c0210eb6049c3628007010e1bec4be80cf0eb2028c1f683eb07520b0400f8717039a198c2f7805506a217dc0d387530e9618bc2318411096a0d94089811b10960a041fd86090b1e127a08dc64b0b260fd2089c463019e073407483230e621e5422d843d0cca03744a683fa81d3212c48c864c81471d6c331852305a225f2043c0210ca901562a1859107da0d4419287ef080a057c4a14021824e001c00f80550d821b5c18d80a3053a129c35f80cf00421a7c22982f5010e1b3c42585d70c8a1b243ef85670a6a13c411886d2810f0f3c2a1859107da22ec45483a9064a021c22d4021824e015400f80a3094e1afc067829d0d820c6c36b800700421b3c231884b0c96164c29a86d312721b5405c83ed06a20fd436440b98a620f4c1ea827880430f3c2a185cb0041028e00f80550d820c6c36b8127000e028c34f87cd0bb21f6440c8285109615b406e86cf08ba200a051c01f00aa1b0418d86d7024e001c05186cf109619342f085cd0df20b043ca809f11c621a419980dd02c61e62051c6d7000e0f3c2a185cb0042018629c86be80ab049c003801f00aa0a74152821f0e5a033c03086a502de028c392846301720cb412b82790a6a1ca449c83830e560f4c1f683510e3a10441b2879081731c9417a845303ca175c322871d0fbe159c29a84f104621ca2051c3cf0a8616441f688bb11520e441d483250b2a021e21b87ee80c3007c39680cf0cba1e54010832d0e4a0794326864b0bc2164c03086dd060a09f43d081b503d50186231879511c60cb4067865d048214d419a872902c617dc3cc838301ba028c1f683510e3a10441fb4055824e001c00f806100aa))))) (q (q (q (ReplayFast.packedGroup 6 0xf7a03cc0570a6e00040c9801f0162027c06680ed0d3601ec3b9879b0dae04dc39681f901321ed44448789027a0b7447380790bb211243ec85cf103221a416482cb0ad6037c062413d8d7226fc13e882f024104de35c89bf11fa15141c780a90242239c41b85dd01ba168444340ed8a6e007c08340cd8162027c02b8537000203340ba8173083201ec076813705ba239c2ee85df0b42186401580bb030e04ee16e88e70bb220643b885dd112e173c3ec87730d721cb4077830510d2196437982cb01be07840cd85aa826f02c40668175013e01ec29b8001032609d413e825b04b204860a786b881db106402b85370002064c00f83db041e23f416e80a911ce047c0788447088a04f40bd40cd8a6e007c157869a8163015c29b80010326007c12b82750d360bfc18086f30d72041c09140578a6e000400f805681231864450405786360c54187809f00ae0ad4396405784ae064c13c827501520b7417f83010d361cb437985970d72205422880dd020e221c2cf85a10b62177409b82130671006e20c811f03ce03c40ff400187b621444d4853700020a7415f82b5003600b618d872c80030f6c29b879b0ee6007c34d867510a226a4083802d0dae015c12d825704b2095404f8635065a1cb403d801703f21ae43da89af01460b74182878911ce1bcc03c85d90fb2173c43482c901be080c100800080af0f6c29b802d0dae007c42889a9020e1a6c20c81730f361dcc02b809f00f60c5435c80930de60b8447385d90bba177c3ec85cf1032168430c82490b8e1dc40c380a30f1201e4227809110d20b2416580df0406076a048c56b0a1215b420c81730f361dcc33a872d04961f1c28581710af201042cd88a480f30c5447385d9103215ac28481730832177c30c81870ada1dc42e787d900f61e6c3b9867508e227641e280f102e202ac3e3824b0e5a1964115815680af0f6c29b802d0dae007c42889a9020e1a6c48386f300b21ae4091845100ad0166180855080af14dc1ed802d0dae21444d489070de6007c083869b083205cc33b830f06361cb42a28143052a0a4c44080dd027605ec35c80b105e2221c2ce859f0b42180c2d885dd0c2a0d9c09b833908e2234407b805704760f0c03a80910c6900b600f83db10a226a429b81070d3600b404f807b0d7201e4224844f00b21bcc18280cd0125016604f8121083205cc3cd87730cea17d412080590bb2177439688190b42225c12482a90146010c3c44093860a09d413b8775004a068c31a407987b614dc00f869b10a226a4083802d013e01ec35c8121083205cc33b894708c61ed42a180a30f12010c04986f3060a01e4066c77504b220d431a4093883205cc3b986750bea09042ee85df0b42225c30c82a903561cb203cc30504ea09dc3ba8025034616da016c3db10a226a429b801f0d36041c090841902e61e6c3b98257005a114435c830102761dd413a8277004a02a431a811f03221bcc12081ff029a017406e872d0a8a0ef2016c3db10a226a412b8537003e1a6c0838121083205cc3cd877300f2184430e8027103217842c288e7066e0b741228241047e09d413b86f3004a068c0548635019a221c049884b005901e61ed88511352095c29b801f0d36041c090841902e6061c0b3847101da1bcc09182410d7207fc18087e100f103b612b80e301d90486187831506361d0c39682570a8a0a5414980dd02761ae40588451110e2394090413b84ae0c0442f827482430c543a18257061e0c6c39685450526071414a80dd083205cc23684630f6a028c3c480430542090429d86f301c61f0a083c69b055e020436b40eb8a8609544e082790376069c2db80f706de0f5c09f881481c70bfc0db8274805b00b4075407785ba0bcc17a878f11c609d408e802500ed028e2a18425115101de48f882f1201006e42889a9056a05d43b986d70e5a009c0fc801b0f6901961828152804f05cc20c86110c3a1f6440c85e10b0a07fc05d80ee8037153c2ac855b10a226a415a872d0dae1e6c33a877302ea05cc20c801f030e006c04f807b0d72009c223844f00ca0164379830501c601dc08f824502fe02a419b815502a2176420183d70145038e03d86b90de60c143cd877302e601740ff823b0a761f0c23e81b7007e04ec114409981c61ffc3b8405d883217642ee81070b4202ea02cc241081a0b842ec85db0bba1f642e785bf0b4221a404c80bb00b20172013c07b0d7219d43b981ab04821bcc182853b0f8606dc2718909007e0ecc0138634807f225429787e4803710640b9855910a226a415a872d0f3619d43b9801f0036239c2ec85dd0fb220642d080bb01de06ac22384510d72041c180811f007e02a40be40ef848a048200dc41902e6156442889a9056a1cb43cd86750ee6007c16e80ef0162114409180cd023e11c40d586f3078608ec11f85830bf206fc13981c10f860d2400d83c8838314043f2851d0446081c45f41bf822e03b2077c2dd058e1e6c33a87730d7203bc223803f02a700140a9817d800a095c45b81b50c6a04a404182908197001408b87e501a202fc1a2403f8f3619d43b9817308321bcc12083370bb217742d088970176041c08f803f03e2032c05484b702fa1f0a05dc0b5017503be20c80ef03560904122823f05f906ae20c80ef02e611c40c383370bb217743ec8819112e01e405a8121007e) (ReplayFast.packedGroup 6 0xad412a8545096e010c1578415102a18a414980dd018e07140b3810e818b208406b86348107040429a870d0106031436982bf00e503160808083079e10843c28671000e040c1578043020a184c0ad83250f72107409b82e505e60bd404f86ef0d6a0a3406a8520810704040038103018a1b4c08e808312b504763d880070f72118c08e861313a2255208ec7b1000e040406286d30f72118c15f87850206095408e86b50b6a0c0404f83150102255208ec463082a04d448d804d0c221f04301837a818b1ec43c28007055e010c08e82f305ea1bbc06287b901e21ca208ec785000e010c15787b1082a1ee40b9846301e22554394830f102a037408788ab0b42090430a86ef0fd20312066c3931105020e17a82f305ba095c03b80b1057e1a7c08e80cd00ba04a433280ff0106057428341b3898226920d5c7970bb101ae078839300d6078c14441a985ba095c3f580d510ba00140da81550029068615786a50d5a1acc02180f0833f095c16e86eb0d6200144b380d502aa1d1a0a7c00504fe053c31586ca833b117c225882a833711bc24983788333125c49a834b0b3a1812058c54505ea0b7415a878f041e16d441081d101ae02c20cbc3e90982030419f41918da21b3c3608463054e255a0c3c7090dee1c2c0bfc31b01ce120a0bec31b065a1a940bdc25702eb0c042da41718072211a0b5c41d026f05cc4aa892d125d041621081050dc60c92063c2b5000e0abc0818193033a031c47e86f101ae030c09b85ea82cf13bc2d141638a8a095415a8815052e0c3c0e283330fae07b20adc4210a8603ea082c421079e1fbc08280f882af1c2c35988ed04aa0ad42da414d88c6255209fc41d082a1eba070c1ed03920382080c001094503c618d80e70299031e0038169041e23f417f80a9013e03c4088406388ea189201fc47309760cf4246811f005300a419f4007803e001c341869a800f000400382c10d221a6c15a82c10d0a0c6c15f867f053a1a5429a869702ae133401f854108e623cc340858b0bb22064425869308420f3c2e584af0f2d00fe26686950d3204040e681630d0200fc0db87e700c614b409f8055018d055e15a82c10d0a0c6c15f867f053a0354139867d05ea114c3e685d90bb61f643ef887b0ace24fc34c4155803203a622b8455017501f64a081b105d1001e00f800700021a4434d815501d219fc342831b00fa136c08a855f0d2a1a4c425864d0bc21f3433e80d513320ba20aac0e90cfe1a1418d869b0d2a10a434684210d26175c33e80d50a6a1a5c0d884d50b0209e44df88ee81d31a6c34282a506361a54074869912761084349884b0c9a17842c586810a6a23cc34b40e98d2a1a14152831b020205542a180e90d25055624b855f0afe1334346832501f6274a080c31b084210a4349865f0d19001e00f800700021a4434d867f0202151412a842108d214d40ab885b0d2d001e0aa81dd000d05560aa869a82af035c061863282ab0774003815504aa000434886990a82270426186e30d2a0454086811f08161a4c23185350d2e11cc25285090a2a14442b4833d091a0d5c32581bb07c20f9c19f87f30886164c46380a682ab007c12a80010d2215140aa867d01aa16d41808687062a15fc34686950a6a1a5c07589d282ab15142bf868d0d2a05bc2298155099a23220aac2cd022a102c349836508c621bc2364153855e0ab435f4151853e067a096c549025904f6155813c826f152409b40e384ae038a0a7c421098d0536209894880d70a9c035412d883e04b209fc3230f9d04f61758198803b06cc00e4059857e016209dc3150e0904de12f863681570984055412791f6049a05dc3030175049625d84fc824712ec17341218a96056a08fc54903a90436194823880e309643534023875a008a024c4d5057e06c4084809900e2012207ac1b1041d03c643f857081df17b4326837707e615b2065c65d0d4a032c36e40ed836a22da06fc0df0bb902fe35c80bf0241037e2d088970219033635e811d116d031635a8305041e00ec0da81a3117102ee1ae8561002102d612e80b501c61a841808786816b1ad43778301000a273c01d40b1830a186a055c0f5024a029a04cc929021101f6040807c80f706c426a894100f60074174407b8362135403d407d8ebe1a1203dc16b128101e636183010d3d01960d883d480c71a1c17f868080bb01740d481a1035e17aa02ec6bd036a068c2f840218d66165c0104057838a1962013c7d910321964273856a8037069c43140198252020c4ca80a700c614a41ec835c8003262c1ed8851135214dc03c82bf0dae05d420c817300f20ad414e80570a6e000400c82dd11ce17742ef85a10c3200ac05d81870036027c03d813a80370bfc18086f302461ae200cc175083201e415a829d00ae14dc00081930ee61e6c396802703f21ed400c809f003602a405580b504f60f74297829d013e02642a1817308da117402e85d90fb2206432c873710f615ac0e2855d110a1f1a02ec79b0ee619d40b98193081a01f426586f30aee065c3f387c2803705cc20c811f00ba07fc0f381df0222171432c40198a6e01e414e817500ae0ad439681f90f6a05cc20c87730f3600040c9801f04ae09ec054811f0032111c22886b900ba019447381ff04221bca00cc419023e05cc00d80f1022207fc2ce859f0fb220642ff80ef0032)) (q (ReplayFast.packedGroup 6 0x12d402180a9125e23f406e819302c502c629c82af0a8a1e0c38587af0f76010c15a84b50162055c12080df11b902c612a82b500860abc2a282e5062a05a4446892f0bc20374077881502c60a5c1a3823503261d240ec40178a7210840c480170106102c08180b1022e1b7a041c541097a11cc252849d046e123c24886e504c6020a08bc0170162108404980b5022e118c42589550c9a0b7417982f50b9a068444186f70dba095c06a8894822f108400b80b50162024c08180bf8e4a1c2405f82f305ea067a05fc7b3016f036c47340b58f061ebc39381390f7502c620584210122062418d831f063a1b0437b871d0e32196c392872704ae010c0b980590e56150425e8473094a127419e86e50922020e274853300f3158c1ab405988c60d9425a819d033606e41e283c712b1005e29c8016807f1b4402c86ce802f09742a282c7084206242058103010612f4239811f094a12ac2848035002e02540828173016201e407587010d7e1c242b584630c9a25544a3858505ba074c22380fd0a0202a400c803e8163040c093409582d20bd405a881f0665005e12e82c70842102c1ed830f017e04140b980b100f203ac32b87030e021afc384804308c615a4326864b0b0a186407e810f08de02a404a80dd078e1c6c2cc80b7002e219431640b184ba108420581030d461a7c15a80b101c6205408b86a0817f04d417a811d017e1b3c38482b501c62054375811781ba045a05fc4630ad2204c48d408384ba0b1c210808302b204d403c80eb020a1c0435f87090e1e05cc021846312aa02fc0e941598106108412e840b0206165c0158105024f1a8c34f86b101620abc0a6402b85ea02d419985d90bb617742ef87df0b42225c30c802b02b2049c3684159903215ac2b682f508a615ec425856708e21ecc3c084e1136a060a093c7830e16010c15a80e30ec20aa205ac2af0d1e1b242eb86d08107102c2108091016a04d4082817301d6195c37e87010d7e1c243878043096a118c1b281b9033a066c28583c5010503ae12e82b502e901e609a829d055e054c03c85b4816b0c3c12e8421081612040818113020a1a8c34f80b1016a0abc12080ea82270c3c12e854505ea044c08e8453024e1b2436784090da904ee437891a824f165c18e831f061e024407582450482049c32b86fd0e021c2438784b508c60d9423581b9033a0f144ac4127856a2054071849901ba1bc43758043021e118c1b289350b3903ae2cb80eb067203742ec88150c061c04384870f08c60fd208ec70b0da20ad440a80e301ba1bb408bc24101d5044e14e82af0d1e0a5436486d10daa118c1b280dd0c0e246a075c2af0b2e22ac021849881b711e42ec4093854e049a03dc8510046001c081809309aa00043bf87070f4a01240d882bf02e610740e28877010201ec04f8315066617642ee87d90b42196439180f5039e23f419080a9061605c4088407b82060afc0d88877009200d43bf87a5083a05cc26a825704f209d418086af08a603ac391807b003a0c6c218854d0ece1d8c06d8947064a14b404d889e81d70afc12b8275060209e4054810301020e2c21880eb061e0cac199825101e317740fe85a10b1103ae15f881511a203dc12889db01b5024e01180070126027c18a82e500021dfc38387a50d9a05cc15783330bb217743ec88190b42212c07e87a30152150c06987230cb215ac43d81c50a1205643d440d3856a03aa049c0d300021dfc38387a50d9a010c0b9841d02261c8c26680f105e60bd437486af09c6024a078c043055e03c43d1841d02e6095c3b2878d11ce24bc2ec85dd0bbe03743ec85a101fa02a408b86e9023a1abc180864904f6069c0dd863a823b0904157841d02e6010c056805b0935044e15782b501c61ba4120858b0bba168444b82a8820b1c2c35982b506021dd4107882d0b0d034e187831b00021dfc38387a50d9a1c8c02182b5102a05cc20e82af01c6037437482f3048222aa05ac2b50169024e19081168047008c04980c8818f176419940c5832e0faa05fc0050a8a118c20e83650ab60662049c5390045024644987930c9605cc0484083878e24da02cc2ef055a0532026c0c101a60052017c02b086a00ba016c2ad02d202bc2e0833280470404003810301061c440168421020a056c19280230dae0afc14c4023800e040c080802d01061c44082815b064a0d8c396831b118a10841e787890cee1f0c25b87bd127605cc02685dd0c2a07fc199823b04820b743798059088e16442ea84c104e6008c1af85030451016620e817300860c6c236845d0d560374087859d0fb20a12026c41d008616842e880fd06d60dda022c8190fb21984434402d81061c4408080070f6a024c36b82bf009a1cb4462802d01ce1ef424182dd008a0894062404d81061c4404986d7057e1ed43c487c30202001c081854508d21ef4040804d0d7202fc02c809f04920c5432685e1008a239a026c0070206020423182bf082a04d409d804d013e1f1c48383650c521bcc49a830f0bb2044a049c0830f12001c3da82af0086024c39680f10f79024e04187c30e22040400381030a8a095415a87bd01260b7413b82751042035c2a985a48127001c0b982b504aa1e2425b8043055e1ed406386b901aa024c47e86f30326090444c40c788c6001c0b982af018e0c3c19981770bb1031e231800702e6) (ReplayFast.packedGroup 6 0x8618a81030f6a092432685e1010223e4473838f0e5900763de8173020600842a1801d0e5a2314000831b0f5610841e78073128a0afc1928711024a074c199802782a2176200ec54309aa0e2c0fd801c80431e243de841d0f6a008439688c5007d008600087ab0f7a1ed423181890f1219dc0818545057207cc12e81450f8e02040158711004205dc2ec88e705ee0104268402186ca118c20e8173061e0a4c14a81c501ba0fec30686090c0616142c78611021e11bc1b9849e802f005433b8023000e040c36b82af002e008404f8315004e1cb400087ab08420f3c4a28045064a176449d840d058a23cc3794027862a1e2402182af0f7a10740b98677071e0ccc49785d90bba037440c85a101fa02a4069871110a215b421083cf125500862a18103004e00043d58421079e251419284bd08e624ec16282570041009e2a1825d003a12f423980010f560f3c010c5330ac2158c2aa82de803b00043d5842100c1005e00382af002a1ef401187b5002e027c124831511f2193439685e1071e239a00bc0010f561ef43da81890f12010c157841d02e6005c3e38541097a11cc25581c5012a1cb418d80e70a2d005e3da84630f12010c157841d02e619d43b9879b06ca12d409c819b03721cb41e183c5078e1424285850f099a151412e80170e2200740bb859d0b66176407e810f007a239c13480e0803b0abc0b9830f126e10cc22f85550c1a14742c285b9047607ba00bc2af056a038c49a86f30b3a16cc12082a8802b008c003807b002e007404f895b004e0ed400a8421079e150c03985cb057e008200ac3b5062a040c017801511ce255429c85d908c601343ec872500ae012200ac3b5062a13543d787270a72220c38587d903620afc2ec85710d66160406a89bf04f2096400a4027862a00744ad81030a8a0ae4039806f028a0204015897911ce176429c881908c100760818027076a007421083cf0a8601cc4a285cb057e0c9409281d3004325e429c86f7063606ac473401d804e0ed426a81dd020600bc01081730a72013402481b1057e095c03b801d006a17dc05483f909e2146c0fe80390222167c2d087df0bba159c473845302f9013637b8709007f0c6c046401d89aa01240d882bf04ae00d413c83e7003a030c2488749068900861da81030f5e1c9c18d80e70a721c2c0248021038a08842ec402183620afc12b890704ea1bb41808020804f1354081854505720e2c039806f028a0434205808103e6009c015803f0a72040c0408545057201bc384870108c6175c4aa86a303a601060d680bc807f05cc048825d061e0c7c18e829501ba14e438486570dfa1c04387846306ca06741fd860d0c061fd42c286110c8e043c1d0856900822562015c4d5071606c447e83e701ae030c1a28490804f040c04084d50716102c2a282b9028a050c037825d004e1c2c177802b0a4e14b423a88bf007e0c3c195825100ea01943598581009a005409480a7051e042404784850a3901960b480af005a0ccc0c980f0807f097414a829301660b5416d886d043606b4280884d0a0a147404483cc805721cc00a83d30a6615842b183570c8613fc2464027836223f406b80c30029005e03d8023000e040c00b802b013e0c54172803f012601941e78543128a172c19284bd08e624ec16288f30162239c2ec80270d821c74021816a81630c5439386d10dda009c2ec88dc80cb024c1728189032202c4032403f8056151401f83cf0b96016419286e3016a14e4380841d0e1502d61e7853902a60b9418a86bf0e021c2c021813680b315141e785cb103a1fbc07c80f7086e10fc2ea84c1067e0394320403f805e00fa015c103005601641e78543128a0c9425e847312760b1412b85330ac2158c1ab83ed04e6124202cc02b03120164058c541097a11cc252849d0a2a0cf202cc539005e040c02c86df016a05cc04980b108c6212c4a389550c9a114c17985cd11061bdc26680ca816300bc08180590dbe02d404980be80b300bc048831b063e0c74360871d0e32196c39287270e56010c0b980588057151412e802b079e018425e84730dc614cc2b0856306ae21241f6849109fe140401281bc80c315141e785cb04ba0c9402a881d0fde03e404d84370ac61754260853308ee0cfa015c189012a00ac26682cd00c1025612e8545097a11cc25285150a2221241ab85630fe500ae29c802a805f04fc0588782805702540b980b1005e00ac05c80df08c6212c380811b0e1d02c609f84130f0100be18e831f012a05cc1578091016202e4231802f01be1bf4380870f0086016206fc4cd059902e638480eb0d6102c609a8112812b1e0c3858105027e03ac0b481130055005e03d8023000e102c2108189002e027c18a82e5007e024c0c880650a8212f423984a50956127411b85090922063404a856b07ce19342f0858b11ce02c43f385390db502c626e827a80cb0b9418a80b511ce25542ec84630fb21c9443d87b2807f0b9418a854501621b2436886cf007e175c0b984630b8e1afc34f89470c9a192c15a825501aa111c2f085930c3223f405c833508de01941f7823b078602ac244848b0a3a24444638294816315141728315031202c425e8473094a142404a8539055e0c5406f881f11cd037e18a879d02ad02c615782e5062a14e4058817311ce25542ee84630b421ecc3c0870901fa))) (q (q (ReplayFast.packedGroup 6 0x1bda011c31b004623dc3da40238a721c24209804c80430054214802d000e040c00c84ad03ba008c15f822510421f4c2928275035e05b40a4805d02f218d4179817e800300b4000872306361e8c00a8007020600642568023005e008401f840f02fe0afc112898d06421e3a016c0150032151415c8933005e005400c8545057224cc011803f01ea04aa00cc023002a001c0818019084a00c433b80350e2200043d583cf01460b14016814b05da0bdc2688037000a199c14580610c6900b60188015003200d438880010f56028c0038103058a01a40168059019100b60188015003200d438880010f56028c0038103058a01a43de8173079e1b5c212854300461ae4057813d0de614f43e184d306a2017c02a88af0066064c0164035800e00c436b82af002a00642128103006a1cb418d80010f5625141b18369007a1f1c25987c28063005400c84250046001c0818031007e0f3c05182c500d20144177892305ea074c35180050cce053c316828b00c303043244051800e040c0188015003200fc05182c500a2269c02cc3cf084a199c1a6805f00b2015422a80c1068211dc00984f90fb9014601889a7000e165c0818031002a00640a9803f01460b141e784250a86008c269805f00aa111c01983330bb61f7c29c85670e1613c44aa813308ba048406c4033802a001c081830f062a027c12e88cf08b60d3c27f852702660b540c580a101b100c600a8019084a001c08180350066251401e803105ca0bcc17a809f002a0f3c212811901aa0d34333859108aa14d437780050176183a01ec369079e028c212835100aa035c06182730e920d02018c0150032001c0818425006a00cc4a28369007a0144018808a80a3005400c8425006a001c01983cf007a150c01180d5069a199c2c884550a2605cc028833312aa176422e87d90806037429a82850e51014600a830f062a0c6c196861706c2165429984ed05a500c6003859700a21a9435b831b0061014629a87b90c261f04394804981b61f32019c03305ca027c12b82f505e6008c00086e90d5e00141908895025500ce00380150032109401e803500021b3403787a4806311e40634019802a001c0818019007e00c401981a50f8500de002862b00ce0efc0624033800e040c00a8019007e269c018c42909a60d4403a8327021a12fc42482c50a2a140428c84c5070900660118015000e040c0308429007a00d401884c9127600cc01b80190f7a1ed439680e708260c6c1f14033897e01d41398032806300540308429006a001c01e802302060c9c0248019006200da024c7bd0dae1ed43e3872d0826073418d80e707260a2200cc00702060b9417982f5013e067c00c831b01ce012420980cc809306a4359401984ae040c39386dd0d4a05cc209846301aa005c03881b50c62006422388b50a0d00de003804900ca1ef2019c037006500c6269835107020dfc0188089008e035c0284061800e040c030809300021e8c36687230636039c207806b0041018601180070206151410782b504aa00ec01285a5030a103c00087a3064218ec4c6809b0ef500d626c82cc80470b7400a80070206008c26f84ad006a1ef4017842907161cb418d817f11ce1ed42ec8543079e1f4c0a88710808311743354035802a008c26f800702060184214838b006a150c1e789450fa60da4020835100be01540a084070619010600a84290a861f4c4d34035802a008c26f806108520e2c0038103095a0b7402080350a72061a020c0150046137c03084290716001c08184ad05ba0102030c015000e040c01184ad00c2150c02bc4250fa600fe000876c80470b7400a80070206015c269803f00e61ef4017842906a2008c3bc805f079e0fb413881410e220b14184830d0d72097428088af0fba04cc0c9821d0a4e0364016809d107d008e00a83510852134c00381030f6a008c0bf809f0e5a151412e8075064e11cc424834f0aaa0db43f94073802a015c2698007020601cc214835100ee1de402f83cf07da09c40a082c506120c3412e8501115e1f74099821d0a4e036404e812102c20b6a03bc539002a01cc214803f00ae134c16e8007020601dc0c38075006e04341938271006501de1a8842909a60b3403a8327024611cc424830d069e13e4365809707a2193a03ac35108560e041e5851900a204cc2584073807e015c00086cd0eda1e9400a8061084a1de416e8007056a01be391831b11ce25542ec845d0a5611e43d4406185ba001c081840f00021e8c3d2876d0046118c0bf8173013e25543918301061e1abc40a87e901ba2034308403f802a001c01e8429007d015e0308057019101a6264812c80cb1ed40bf872c80c3001c00a8101085200f416e84d900ae1c443de86d7059a1cb418d88e70bb21f640bf87b5079e11e420b87c680af269c00a84d9000e0404214803d059a015c0038015020210a401e8103128a0da4289808b05ba14d430987c1016e1ca202bc2dd0093001c020c5130a6a184c0a687b0807f001c08182af0e66041a01ec29d0126151445440358fa606c41d24023862a008a015c54508d200aa011c9530b8d008600087a4802f095c00b401d89ee13cc1c4401786021faa00ac0070046005433b87bd02e6005c00e809f062a008401a872d118a00043d58421079e01cc02282bf0bb201a41994035857201cc017c0010f55) (ReplayFast.packedGroup 6 0x1bd400086e0805b0004389402980a60154022845b001100861e98050803b003c0b9816f0d3a1aec160806c802714c412d803c800f1f2c10a80070eba015c01087ad0052035c061800b039e0ac4042893309b60262003c75d00ae1a7404980070f96264c3d6872f0eee19e404282bf126600b4009878b0f6e0b7420a80e700e61d140bd8257120e1aec37a8075006200cc19c823b048601ac26d800f08a600e431e86150ace1f4400e40398b4217240878039050d01d602b869d0e5e264c3d6802d0f6e039c15f808512661e2c20a801305ba001c3e585db0bba1f7c2d0810b015209e400781b108a61f1427a856680e70c443ed400780ae1a74003875c805b02140164013904220bc4d880130c15015e4b882bd0362264c3d680cf085a015a032c02b006a10e200ec065003901be032849a80d701942be406980ca15d2033c065112100ce153803280330bcc00c40658f3e00043a64063802a00043e5402f81ae03b2014c255056209e2001c2c1104e033c216827704fa14c412c800307d9009e013802f0fe60012007c7bf00021d52002c00f041200140984003800600a202fc0030365012e001804a808f000c023405d80061b1a02cc0030b6d015e00185f680ab000c1cb405380060e62028c0030685013e0018652808b000c1c6403d87fe1012011c083004500ee19e8022806f2104011403586d2008a017c47b004500ae2a38022804f1504011400d892e11fa005c0010c15000e0068003001619ec000862e80471d6400087c88037096c414401381ae09f2008c4d306f900261ce80130012004419f834307d100563ad88cd003e1a24015803b0e2e006c3ae87550eb6195437d80150e6200dc19187530a86251401683630d8a008c0138057018618bc012897c804f0d8c1e7842100aa27143ab836909661d62011c3cf08420c8c33180d700aa0fb43ab834706a61d2c022841d008612dc011401585fe095c00a802f01ae0a6a00ac01f002a095c17f86890076003c10481a304ea153c2ad80270262013c294807f0a06089c1d683b107d1009e0d182ff0e2e1a2433183d10ac6009c46b8441101e0c3c20188f70ea500be00f801504ae0bfc331862f01860f4c410855b134a0fb41c883a900fe04bc32988cf104a081c0ae832e802b095c17f8071002a00bc317402588ee1f9a00dc75b0dc20094390801b05f61aa4466803512f9006e00f868900561c5c00d803b876a23ec362402b80561c8200dc75b12fa09fc00f8689004a1c8412b87550eb6133439a80350d5200ec00d80550ab61084214810d04f21d4c3a581b10d8a020c032401b8152006c138863f022a161402c403b807602a402b80d70186006c13a862f0c7e0afc23b85850d8a20e4028403b845e015201ac257060203542da855b00a9006e06a80d701861aa43178453049a006a012c03d006a1d6c46685390df6083c012803a807b1cc43ad803d00ba070a01ec7550eba1d6c29b87510386007c34488fb0e6200dc3a987170646198c29a8421128a0f3c3ab803d00aa1d2c3cb80a901aa167402940358e621d743aa875b060e0c2c00f8689006a00dc3a985370ea2035429a842100aa1d5a02ec7550eba007c34480370ea6150c3ad86c5005a233201bc71711f2243c1da86c4806b0c1c015c75b13461d444be8545056a13342af840b0eb61d743aa8255003e1a24331857f00ba043408a805f0e961d4c01588fd007600dc23186c5034e06ec01a80430c5e0d1c243853300c60c2c05580670eb2129428489110ad20a5432580dd0e79019e1b284b506ee24d42f340638ac201e201ac1a7037618bc231825507de018c24688490a4e1d6401a836502761aa2031c4f90cda121403f843b0a65017e02b80d701860f9c3a4862e80bb0ad40db850107f223f201bc8cd11fa198c1e9803712f9015602a854f00ba1d7202ac05f0d8a007c34486630bee24e40d381bb0c5e0f4c1f6855706a20b343a580550e2d017e15f807c80bb198c266855f059a0afc38b86c500be01741f6891304a6124202ec01f0d120d6c1a883570e960f441f5843b00aa11cc3f9825b04b218ba02ac75900aa017202fc4cd0abe0afc36282cd0e2e0a743aa801f0d12198c23a806309f209bc13681a70fba12c415d805f0e960d1c1e9856109d6010c20e873111f20c8c3a9894500aa1e5c1b189630bce0dd40eb83c3045a1472032c1390eb1018600080210f59017e0dd862f07a623d202ec1390ea50166151875280af009439040538b4e1aa2028c5a70e95009601280c30c5e069c4ba404f8ac204c2017c0c1005d013606188b6807f0c4443d40378376069c1a1403581aa0f4c1f7868b028d00ce18c816480630c5c11e8740805f0c0c1328154805b108415f87d3022a250425480fa804f0bfc12b88b70a660b640c786c68047179c1bb40218002264a00cc2af00a50056068829a800f0b3c000c0150032137c0008021079e150c21287d3000e040c256802306a200b401785390f7a00c418d802711cd00be0168015003200042128021079e150c003810300460d4426f87d3095a1c444bc802f0063101c0e9402f86362554473845d0bb2021c201402d800200542128019009e150c3e9802e8047133c00a8019000210942a187d312e5008600c80010a86015c00a4001802a0004016800702060064256802112f6008c017c72d0a72)) (q (ReplayFast.packedGroup 5 0x11401d8009000e000c15a80d50db20904179872f007200643c585df083a010c30c88ab006e03743db83cf0842164402084028013005400088b2800b00540238001000a000c4594005803e000434e8085001e13343e5855f0816018408a87b70afe1e2c00282f302e6000404280070db20abc0218019048222ac2ee803701ba168444b872f12d6095448540058a7200b2001c01500c2005400087cb0006014c29a80250f89000e00087cb0006015404f804f0d7600143978255010a002447e803d0025002606b80c300b1001600784530002001c36c82a50a6a1f1401e801a800700043e5800508421edc001869d000e1b6401f872f08521e2c09c8189055e0074018809f0046004a002c001007e1cbc01080070db2000c34e82af001e1f2c00e808500120014005805300d61aec229800d013e006c009c535007500362b1802700ca0c3c024400b801e0004042801d0f96000c010803f0012001402f8455087614cc02e891304f601b4079835300190026000872f000e1b6434e82af04b2096c12b860b013e035c01982e50062012c1f6878b0f6e239c1a3835b083a010c00985dd00760d8c2e880a4800b000401f872f0056027c017800b002e0134014860b000a1584004400b805e00fc01080010006003c042803d00a6002c02f80c300e2003201fc2b5041e01d44108051001500ae00087cb05ca008400386d900061a74157800f003a00c402587b711ce17642ee87d90b4200fc015878b01fa02a413d806d01e5008600080070db2000c34e82af0f96007429883d1079e015c01087b7013e083c018872e80430144029802080af14a402a802f000a0082018c2e500e5002629483e900be00242b283ab075a01540318056805300a4018401d803a00c2017c02f0061009e0138030800b00140184075830200c2012c02500610136026803080e303a4018406d912a00c2035c0710061019646b803080c708240184057844e00c202ac2ff0061014e0d1803080a306d4018404f860a00c2025c31110b100f60db803080771f140008756806f05cc0738413115500a617f88b7005e01341f280290412013c22d83af0762089a00dc2e50622091c06d85db00761f7c12640118022030c025400d87b600dc1e983ed138a0ea422d839b087610f4299801b001a019407f815d119e027c00a805300aa232401e805080ab1a6c01e872c80a70b9417183c080a300043974047800225c2022c53500c500f60b982a700e60e9a01bc04500aa116a016c02d0df500ce1a980d707d900ae01583cf083e00ca01ac169015900ce01a803700661fb201cc4d308520044023826f126100ce0af84668063) (q (ReplayFast.packedGroup 2 0x400386bb001e007c34e8061000a1f2c00082b50e5e000c1788777010a0a7422980190bb61f7c2b384f109ea00ec005878b007209cc008400b85e200642ee88970b4217643ec85df048205cc20e804300b600d4455806f00d20c5c0f4819500cd001e0078015003e000434e8173010a0184002829d0f96) (ReplayFast.packedGroup 0 0x5002a000400186d9057e22ca001c009002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1724061 : (runProg 6 (evenMask 217) (s1724061,get4 s1724061 0) p1724061).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h58 h120 h122 h124 h128
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u58 (R u57 Z2914 57) 58)
  have u61 := (R u58 (R u57 Z2915 57) 58)
  have u49 := (R u58 (R u57 Z2916 57) 58)
  have u41 := (R u58 (R u57 Z2917 57) 58)
  have u25 := (R u58 (R u57 Z2918 57) 58)
  have u60 := (R u124 Z3052 124)
  have u64 := (R u128 Z3264 128)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1724061 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1028,Z2218,Z3715⟩,⟨(R u71 Z361 71),Z1347,Z2541,Z3941⟩,⟨Z545,Z1532,(R u120 Z2792 120),Z4022⟩,⟨(R (R Z810 u96 96) u112 112),Z1868,Z3335,Z4106⟩⟩,⟨⟨(R u65 Z65 65),Z1123,(R u124 Z2252 124),Z3789⟩,⟨(R u65 Z424 65),Z1396,Z2630,Z3961⟩,⟨Z598,Z1565,(R u121 Z2936 121),Z4040⟩,⟨Z892,(R u37 Z1907 37),Z3434,(R Z4131 u127 127)⟩⟩,⟨⟨Z159,Z1193,(R u101 Z2317 101),Z3880⟩,⟨Z473,(R u124 Z1436 124),Z2677,Z3982⟩,⟨Z697,(R u101 (R u65 Z1698 65) 101),(R u124 (R u121 Z3027 121) 124),Z4060⟩,⟨Z914,(R u101 (R u71 Z2000 71) 101),Z3564,Z4153⟩⟩,⟨⟨Z290,(R u121 Z1277 121),Z2385,(R Z3909 u96 96)⟩,⟨Z497,Z1502,(R u37 Z2703 37),(R Z4002 u96 96)⟩,⟨(R u71 Z751 71),Z1763,(R u121 Z3149 121),Z4080⟩,⟨Z974,Z2145,Z3619,Z974⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1054,Z2222,Z3721⟩,⟨(R u71 Z367 71),(R Z1366 u59 59),Z2583,(R Z3945 u96 96)⟩,⟨Z568,(R (R Z1549 u96 96) u126 126),Z2806,Z4026⟩,⟨(R u65 Z847 65),(R u37 (R Z1888 u5 5) 37),Z3372,(R Z4112 u126 126)⟩⟩,⟨⟨(R u65 Z71 65),Z1128,(R u124 Z2263 124),Z3801⟩,⟨Z440,Z1402,Z2643,(R Z3965 u96 96)⟩,⟨Z631,Z1590,(R u121 Z2940 121),Z4044⟩,⟨Z901,(R u101 Z1936 101),Z3443,Z4135⟩⟩,⟨⟨Z183,(R u120 Z1215 120),Z2330,Z3884⟩,⟨Z479,(R (R Z1469 u25 25) u61 61),(R u124 Z2681 124),Z3987⟩,⟨Z702,Z1726,(R u121 Z3040 121),(R Z4066 u96 96)⟩,⟨Z921,(R Z2034 u56 56),Z3575,(R Z4161 u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z1305,(R (R Z2433 u112 112) u127 127),Z3920⟩,⟨Z509,Z1510,(R u101 Z2729 101),Z4008⟩,⟨Z770,Z1799,(R (R (R Z3232 u59 59) u61 61) u64 64),Z4087⟩,⟨Z991,(R Z2164 u122 122),Z3654,Z991⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1087,Z2228,Z3758⟩,⟨Z386,Z1388,(R Z2591 u122 122),Z3951⟩,⟨Z572,Z1554,(R u120 Z2833 120),(R Z4032 u126 126)⟩,⟨Z859,(R u101 Z1892 101),Z3386,Z4117⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1167 71),(R Z2271 u112 112),Z3861⟩,⟨Z453,Z1422,Z2650,Z3972⟩,⟨(R Z647 u69 69),(R Z1628 u64 64),(R u121 Z2944 121),(R Z4050 u96 96)⟩,⟨Z905,(R u101 Z1940 101),Z3452,Z4141⟩⟩,⟨⟨Z188,(R u120 Z1227 120),Z2342,Z3898⟩,⟨Z483,Z1494,(R u120 Z2686 120),(R Z3992 u112 112)⟩,⟨(R u71 Z736 71),Z1752,(R u124 Z3086 124),(R Z4070 u96 96)⟩,⟨Z948,(R u121 Z2096 121),Z3591,Z948⟩⟩,⟨⟨(R u71 Z328 71),Z1326,(R Z2461 u64 64),Z3928⟩,⟨Z526,Z1514,Z2753,Z4012⟩,⟨Z776,Z1831,Z3318,Z4094⟩,⟨Z996,(R Z2169 u122 122),Z3663,Z996⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1102,Z2236,Z3762⟩,⟨(R u1 Z398 1),Z1392,Z2600,Z3955⟩,⟨Z593,Z1559,(R u128 (R u120 Z2899 120) 128),Z4036⟩,⟨Z875,(R u101 Z1899 101),Z3415,Z4123⟩⟩,⟨⟨Z141,(R u71 Z1175 71),(R u101 Z2307 101),Z3874⟩,⟨Z467,(R u124 Z1429 124),(R (R Z2668 u56 56) u60 60),(R Z3978 u126 126)⟩,⟨Z688,(R Z1632 u64 64),(R u58 (R u57 Z2953 57) 58),Z4056⟩,⟨Z909,(R u37 (R u7 Z1974 7) 37),Z3515,(R Z4147 u112 112)⟩⟩,⟨⟨Z259,(R u121 Z1270 121),(R (R Z2376 u112 112) u126 126),Z3904⟩,⟨Z487,Z1498,(R u124 (R u120 Z2690 120) 124),(R Z3998 u127 127)⟩,⟨(R u71 Z745 71),Z1756,(R u128 (R u124 Z3096 124) 128),(R Z4074 u96 96)⟩,⟨Z966,(R u121 Z2109 121),Z3614,Z966⟩⟩,⟨⟨(R u7 Z335 7),(R Z1338 u122 122),(R u121 Z2525 121),(R Z3937 u127 127)⟩,⟨Z538,Z1519,(R u120 Z2780 120),Z4018⟩,⟨Z795,Z1843,Z3324,(R Z4102 u127 127)⟩,⟨Z1020,(R (R Z2194 u41 41) u59 59),Z3689,Z1020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1032,Z2219,Z3716⟩,⟨(R u71 Z362 71),(R (R Z1363 u25 25) u59 59),Z2573,Z3942⟩,⟨Z546,Z1534,(R u120 Z2795 120),Z4023⟩,⟨Z811,Z1869,Z3338,(R Z4107 u112 112)⟩⟩,⟨⟨(R u65 Z68 65),Z1124,Z2253,Z3791⟩,⟨(R u65 Z428 65),Z1397,Z2632,Z3962⟩,⟨(R Z621 u5 5),Z1566,(R u121 Z2937 121),Z4041⟩,⟨Z895,(R u37 Z1909 37),Z3436,Z4132⟩⟩,⟨⟨Z161,Z1196,(R u101 Z2322 101),Z3881⟩,⟨Z476,(R u124 Z1440 124),(R u124 (R u120 Z2678 120) 124),Z3983⟩,⟨Z699,(R u101 (R u65 Z1703 65) 101),(R u124 (R u121 Z3028 121) 124),(R Z4063 u126 126)⟩,⟨Z915,Z2011,Z3570,(R Z4156 u126 126)⟩⟩,⟨⟨Z293,(R u121 Z1279 121),Z2388,(R Z3910 u96 96)⟩,⟨Z499,Z1503,(R u37 Z2710 37),Z4004⟩,⟨Z758,Z1765,(R u121 Z3150 121),Z4084⟩,⟨Z976,Z2154,Z3620,Z976⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1058,Z2223,Z3722⟩,⟨(R u71 Z368 71),Z1373,Z2586,Z3947⟩,⟨Z569,(R (R Z1550 u96 96) u126 126),Z2817,(R Z4027 u112 112)⟩,⟨(R u65 Z849 65),(R u101 Z1889 101),Z3382,(R Z4113 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u7 Z1148 7),Z2264,Z3823⟩,⟨Z444,Z1405,Z2644,Z3967⟩,⟨Z635,Z1591,(R u121 Z2941 121),Z4045⟩,⟨Z902,(R u101 Z1937 101),Z3445,(R Z4138 u126 126)⟩⟩,⟨⟨Z184,Z1220,Z2332,Z3885⟩,⟨Z480,(R (R Z1470 u25 25) u61 61),(R u124 Z2682 124),Z3989⟩,⟨Z703,Z1727,(R u121 Z3041 121),(R Z4067 u96 96)⟩,⟨Z922,(R u120 Z2056 120),Z3578,(R (R Z4167 u126 126) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R Z1309 u25 25),(R Z2456 u64 64),Z3922⟩,⟨Z519,Z1511,(R u101 Z2740 101),Z4009⟩,⟨Z771,Z1813,(R (R (R Z3233 u59 59) u61 61) u64 64),Z4088⟩,⟨Z992,(R Z2166 u122 122),Z3656,Z992⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1088,Z2230,Z3759⟩,⟨Z387,Z1389,(R Z2592 u122 122),Z3952⟩,⟨Z579,Z1555,(R Z2858 u127 127),(R Z4033 u127 127)⟩,⟨Z864,(R u101 Z1895 101),Z3388,(R Z4118 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u71 Z1169 71),Z2276,Z3866⟩,⟨Z454,Z1423,Z2651,(R Z3973 u112 112)⟩,⟨(R Z649 u69 69),(R Z1629 u64 64),(R (R u121 Z2945 121) u122 122),Z4052⟩,⟨Z906,(R u37 (R u7 Z1962 7) 37),Z3508,Z4142⟩⟩,⟨⟨Z189,(R Z1229 u96 96),Z2345,Z3900⟩,⟨Z484,Z1495,(R u124 Z2687 124),Z3993⟩,⟨(R u71 Z739 71),Z1753,(R u124 Z3087 124),(R Z4071 u96 96)⟩,⟨Z952,(R u121 Z2100 121),Z3596,Z952⟩⟩,⟨⟨(R u71 Z332 71),Z1328,(R u121 Z2516 121),Z3930⟩,⟨Z529,Z1515,Z2762,(R Z4015 u126 126)⟩,⟨Z777,Z1837,Z3319,(R Z4099 u126 126)⟩,⟨Z997,Z2188,Z3665,Z997⟩⟩⟩,⟨⟨⟨Z61,Z1104,Z2238,Z3763⟩,⟨(R u65 Z415 65),Z1393,Z2613,(R Z3958 u126 126)⟩,⟨Z594,Z1560,(R u128 (R u120 Z2900 120) 128),Z4037⟩,⟨Z876,(R u101 Z1901 101),Z3427,(R Z4128 u126 126)⟩⟩,⟨⟨Z155,Z1182,(R u101 Z2310 101),Z3875⟩,⟨Z469,(R u124 Z1430 124),(R u120 Z2674 120),(R Z3979 u127 127)⟩,⟨Z689,(R u37 (R u1 Z1666 1) 37),(R u58 (R u57 Z2954 57) 58),Z4057⟩,⟨Z910,(R u101 (R u71 Z1988 71) 101),Z3519,(R Z4148 u112 112)⟩⟩,⟨⟨Z261,(R u121 Z1271 121),(R (R Z2379 u112 112) u126 126),Z3905⟩,⟨Z488,Z1499,(R u124 (R u120 Z2691 120) 124),Z3999⟩,⟨(R u71 Z746 71),Z1758,(R u128 (R u124 Z3097 124) 128),(R (R Z4077 u96 96) u126 126)⟩,⟨Z969,Z2117,Z3615,Z969⟩⟩,⟨⟨(R u7 Z341 7),(R Z1339 u122 122),(R u121 Z2529 121),(R Z3938 u127 127)⟩,⟨Z540,Z1520,(R u120 Z2783 120),(R Z4019 u96 96)⟩,⟨(R (R Z807 u96 96) u112 112),Z1853,Z3327,Z4103⟩,⟨Z1021,(R Z2195 u59 59),Z3690,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1046 u5 5),Z2220,Z3718⟩,⟨(R u71 Z365 71),(R (R Z1364 u25 25) u59 59),Z2574,Z3943⟩,⟨Z552,Z1543,Z2798,Z4024⟩,⟨(R u65 Z840 65),Z1870,Z3339,Z4108⟩⟩,⟨⟨(R u65 Z69 65),Z1126,(R u124 Z2257 124),Z3792⟩,⟨(R u65 Z430 65),Z1399,Z2641,Z3963⟩,⟨Z626,Z1568,(R u121 Z2938 121),Z4042⟩,⟨Z897,(R u101 Z1932 101),Z3437,(R Z4133 u112 112)⟩⟩,⟨⟨Z179,Z1199,Z2325,Z3882⟩,⟨Z477,(R Z1441 u96 96),(R u120 Z2679 120),(R Z3984 u96 96)⟩,⟨Z700,(R u101 (R u65 Z1704 65) 101),(R u124 (R u121 Z3029 121) 124),(R Z4064 u127 127)⟩,⟨Z917,Z2022,Z3572,(R Z4157 u127 127)⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1280 121),Z2392,Z3914⟩,⟨Z500,Z1504,(R u37 Z2716 37),Z4005⟩,⟨Z764,Z1773,(R (R Z3155 u126 126) u127 127),Z4085⟩,⟨Z977,Z2156,Z3651,Z977⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1072 u69 69),Z2224,Z3724⟩,⟨(R u71 Z369 71),Z1375,(R Z2588 u122 122),Z3948⟩,⟨Z570,(R (R Z1552 u96 96) u126 126),Z2821,Z4028⟩,⟨(R u65 Z851 65),(R u101 Z1890 101),Z3384,Z4114⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1161 71),(R u124 Z2265 124),Z3830⟩,⟨Z451,Z1406,Z2645,Z3968⟩,⟨Z638,(R (R Z1603 u96 96) u127 127),(R u121 Z2942 121),(R Z4048 u126 126)⟩,⟨Z903,(R u101 Z1938 101),Z3446,(R Z4139 u127 127)⟩⟩,⟨⟨Z186,(R u120 Z1221 120),Z2333,Z3886⟩,⟨Z481,(R (R Z1473 u25 25) u61 61),(R u124 (R u120 Z2684 120) 124),Z3990⟩,⟨Z704,Z1749,(R u128 (R u124 Z3084 124) 128),(R Z4068 u96 96)⟩,⟨Z926,(R Z2059 u112 112),Z3579,Z926⟩⟩,⟨⟨(R u71 Z322 71),Z1316,(R Z2458 u64 64),Z3924⟩,⟨Z522,Z1512,(R u101 Z2745 101),(R Z4010 u112 112)⟩,⟨Z773,Z1814,(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z4090 u112 112)⟩,⟨Z994,(R Z2167 u122 122),Z3660,Z994⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1092,Z2232,Z3760⟩,⟨(R u1 Z389 1),Z1390,(R Z2593 u122 122),(R Z3953 u112 112)⟩,⟨Z581,Z1557,(R u128 (R u120 Z2887 120) 128),Z4034⟩,⟨Z865,(R u101 Z1896 101),Z3390,(R Z4119 u112 112)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u71 Z1172 71),(R u37 Z2291 37),Z3868⟩,⟨Z455,(R u124 Z1424 124),Z2657,Z3974⟩,⟨Z652,(R Z1630 u64 64),(R u58 (R u57 Z2951 57) 58),Z4053⟩,⟨Z907,(R u37 (R u7 Z1971 7) 37),Z3510,(R Z4145 u126 126)⟩⟩,⟨⟨Z190,(R u121 Z1265 121),Z2362,Z3902⟩,⟨Z485,Z1496,(R u124 Z2688 124),Z3994⟩,⟨(R u71 Z740 71),Z1754,(R u124 Z3088 124),(R (R Z4072 u96 96) u112 112)⟩,⟨Z958,(R u121 Z2102 121),Z3599,Z958⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1336 u122 122),(R u121 Z2519 121),(R Z3935 u126 126)⟩,⟨Z531,Z1516,Z2771,(R Z4016 u127 127)⟩,⟨Z778,Z1840,Z3321,(R Z4100 u126 126)⟩,⟨Z1017,(R (R Z2191 u41 41) u59 59),Z3666,Z1017⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1107,Z2241,Z3764⟩,⟨(R u65 Z418 65),Z1394,(R (R Z2615 u49 49) u59 59),(R Z3959 u127 127)⟩,⟨Z595,Z1562,(R u120 Z2908 120),Z4038⟩,⟨Z877,(R u101 (R Z1904 u69 69) 101),Z3432,(R Z4129 u126 126)⟩⟩,⟨⟨Z156,Z1184,(R u101 Z2311 101),Z3876⟩,⟨Z470,Z1434,(R u124 Z2675 124),Z3980⟩,⟨Z690,(R u37 (R u1 Z1672 1) 37),(R u58 (R u57 Z2955 57) 58),(R Z4058 u112 112)⟩,⟨Z911,(R u101 (R u71 Z1997 71) 101),Z3524,(R (R Z4151 u112 112) u126 126)⟩⟩,⟨⟨(R Z269 u5 5),(R u121 Z1274 121),Z2382,Z3906⟩,⟨Z493,Z1500,(R u120 Z2692 120),Z4000⟩,⟨(R u71 Z748 71),Z1760,(R u124 Z3098 124),(R (R Z4078 u96 96) u127 127)⟩,⟨Z970,(R u58 Z2136 58),Z3616,Z970⟩⟩,⟨⟨(R u7 Z344 7),(R Z1340 u122 122),(R u121 Z2532 121),Z3939⟩,⟨Z541,Z1525,Z2786,Z4020⟩,⟨(R (R Z808 u96 96) u112 112),Z1859,Z3328,Z4104⟩,⟨Z1022,Z2205,Z3707,Z1022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1051,Z2221,Z3719⟩,⟨(R u71 Z366 71),(R (R Z1365 u25 25) u59 59),Z2577,Z3944⟩,⟨Z563,(R (R Z1548 u96 96) u126 126),(R Z2804 u126 126),Z4025⟩,⟨(R u65 Z845 65),(R u37 Z1885 37),Z3341,Z4109⟩⟩,⟨⟨(R u65 Z70 65),Z1127,(R u124 Z2259 124),Z3794⟩,⟨Z436,Z1400,Z2642,Z3964⟩,⟨Z628,Z1569,(R u121 Z2939 121),(R Z4043 u112 112)⟩,⟨Z899,(R u101 Z1933 101),Z3439,Z4134⟩⟩,⟨⟨Z181,(R u120 Z1212 120),Z2329,Z3883⟩,⟨Z478,Z1447,(R u120 Z2680 120),Z3986⟩,⟨Z701,Z1712,(R u121 Z3039 121),(R Z4065 u96 96)⟩,⟨Z919,Z2029,Z3574,(R Z4160 u126 126)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1288,(R (R Z2432 u112 112) u127 127),Z3916⟩,⟨Z503,Z1507,(R (R Z2722 u49 49) u61 61),Z4007⟩,⟨Z768,Z1791,(R (R Z3182 u61 61) u64 64),Z4086⟩,⟨Z982,Z2158,Z3652,Z982⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1076,Z2227,Z3756⟩,⟨(R u71 Z370 71),Z1384,(R Z2589 u122 122),Z3950⟩,⟨Z571,Z1553,Z2824,Z4029⟩,⟨(R u65 Z856 65),(R u101 Z1891 101),Z3385,Z4115⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1163 71),(R u124 Z2269 124),Z3854⟩,⟨Z452,Z1411,Z2647,Z3971⟩,⟨Z644,(R (R Z1604 u96 96) u127 127),(R u121 Z2943 121),(R Z4049 u127 127)⟩,⟨Z904,(R u101 Z1939 101),Z3449,(R Z4140 u112 112)⟩⟩,⟨⟨Z187,(R u120 Z1224 120),Z2340,Z3896⟩,⟨Z482,Z1477,(R u120 Z2685 120),Z3991⟩,⟨(R u7 Z716 7),Z1750,(R u128 (R u124 Z3085 124) 128),(R Z4069 u96 96)⟩,⟨Z945,(R u121 Z2093 121),Z3589,Z945⟩⟩,⟨⟨(R u71 Z327 71),Z1325,(R Z2460 u64 64),(R Z3926 u112 112)⟩,⟨Z523,Z1513,Z2748,Z4011⟩,⟨Z774,Z1817,(R (R Z3236 u59 59) u64 64),Z4092⟩,⟨Z995,(R Z2168 u122 122),Z3661,Z995⟩⟩⟩,⟨⟨⟨Z35,Z1098,Z2234,Z3761⟩,⟨(R u1 Z392 1),Z1391,Z2594,Z3954⟩,⟨Z587,Z1558,(R u128 (R u120 Z2894 120) 128),(R Z4035 u96 96)⟩,⟨Z868,(R u101 Z1898 101),Z3397,Z4121⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u71 Z1174 71),(R u101 Z2304 101),Z3873⟩,⟨Z465,Z1428,Z2663,Z3975⟩,⟨Z678,(R Z1631 u64 64),(R u58 (R u57 Z2952 57) 58),Z4055⟩,⟨Z908,(R u37 (R u7 Z1973 7) 37),Z3512,(R Z4146 u127 127)⟩⟩,⟨⟨Z247,(R u121 Z1268 121),Z2373,Z3903⟩,⟨Z486,Z1497,Z2689,(R Z3997 u126 126)⟩,⟨(R u71 Z742 71),Z1755,(R u128 (R u124 Z3095 124) 128),(R Z4073 u96 96)⟩,⟨Z964,(R u121 Z2106 121),Z3613,Z964⟩⟩,⟨⟨Z334,(R Z1337 u122 122),(R u121 Z2523 121),(R Z3936 u126 126)⟩,⟨Z535,Z1518,Z2773,Z4017⟩,⟨Z785,Z1842,Z3322,(R Z4101 u127 127)⟩,⟨Z1018,(R (R Z2193 u41 41) u59 59),Z3670,Z1018⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1121,Z2251,Z3784⟩,⟨(R u65 Z421 65),Z1395,(R (R Z2618 u49 49) u59 59),Z3960⟩,⟨Z596,Z1563,(R u121 Z2935 121),Z4039⟩,⟨Z891,(R u37 Z1906 37),Z3433,(R Z4130 u127 127)⟩⟩,⟨⟨Z158,Z1187,(R u101 Z2316 101),Z3879⟩,⟨Z472,(R u124 Z1435 124),Z2676,Z3981⟩,⟨Z694,(R u101 (R u65 Z1692 65) 101),(R u58 (R u57 Z2956 57) 58),Z4059⟩,⟨Z913,(R u101 (R u71 Z1999 71) 101),Z3528,(R (R Z4152 u112 112) u127 127)⟩⟩,⟨⟨Z287,(R u121 Z1276 121),Z2383,Z3908⟩,⟨Z496,Z1501,(R u124 Z2693 124),Z4001⟩,⟨(R u71 Z749 71),Z1761,(R u124 (R Z3102 u122 122) 124),Z4079⟩,⟨Z971,(R Z2139 u41 41),Z3618,Z971⟩⟩,⟨⟨Z360,Z1341,Z2537,Z3940⟩,⟨Z544,Z1531,(R u120 Z2791 120),Z4021⟩,⟨(R (R Z809 u96 96) u112 112),Z1865,Z3333,Z4105⟩,⟨Z1025,Z2217,Z3708,Z1025⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1724061 ok1724061)
