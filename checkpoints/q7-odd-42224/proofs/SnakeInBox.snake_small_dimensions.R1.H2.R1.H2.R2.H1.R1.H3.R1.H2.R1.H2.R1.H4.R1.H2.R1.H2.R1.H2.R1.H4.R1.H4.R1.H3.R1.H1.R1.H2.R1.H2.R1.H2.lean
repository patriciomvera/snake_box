import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2267088 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 130304812916909) (lf 48934106505241) (lf 3244369)) (node (lf 1187857) (lf 11363464594523139899412) (lf 13134568226422340206660) (lf 13422362631)) (node (lf 119307817394313) (lf 105015911309487) (lf 132507192058031) (lf 11275108392)) (node (lf 55528894275619) (lf 7315529805) (lf 3482023) (lf 12885917760))) (node (node (lf 11074084997) (lf 7449600047) (lf 14967087323) (lf 3375461)) (node (lf 10403111059) (lf 35737953558581) (lf 62129454243941) (lf 1106044)) (node (lf 121508719730837) (lf 680003) (lf 1007735) (lf 11543740460)) (node (lf 56627600613411) (lf 1827023) (lf 3408153) (lf 1597564))) (node (node (lf 22541666230281) (lf 62126769446953) (lf 123709890977949) (lf 3359091)) (node (lf 83572884127876) (lf 855787295844155546) (lf 16175145129) (lf 10201366552)) (node (lf 14966579351) (lf 98530627489893313900199942) (lf 7986667575) (lf 102266795671606)) (node (lf 6715398561535624495238) (lf 6107619411) (lf 3375413) (lf 819279))) (node (node (lf 24740957921293) (lf 132504104607889) (lf 123710025113761) (lf 3408255)) (node (lf 118209782145171) (lf 106115557187757) (lf 62129722662957) (lf 126454307012636)) (node (lf 106113677893777) (lf 119311039013001) (lf 1024065) (lf 117660227125306)) (node (lf 1044928033423917192) (lf 122610110881991) (lf 3440961) (lf 126458199326806)))) (node (node (node (lf 1597573) (lf 8707709976289488486564) (lf 15101272279) (lf 3473749)) (node (lf 10805715085) (lf 93694038668630720082395158) (lf 13134568226422339960868) (lf 1106004)) (node (lf 972865490711134344) (lf 1581121) (lf 1076488969238724782) (lf 11543150636)) (node (lf 55528894308389) (lf 14027432133) (lf 3211529) (lf 1597524))) (node (node (lf 13221798021) (lf 16040468655) (lf 1810525) (lf 3506533)) (node (lf 46730922074131) (lf 35737953558553) (lf 62129454243881) (lf 10200973336)) (node (lf 8117414157133615939724) (lf 1613893) (lf 1007715) (lf 548916)) (node (lf 56628540137507) (lf 132505178579145) (lf 3326235) (lf 117661166649416))) (node (node (lf 79790579942186610048679940) (lf 106114751783081) (lf 1826911) (lf 3539315)) (node (lf 47830433718291) (lf 68723839311931) (lf 7449976939) (lf 92369446043676)) (node (lf 18143888220177) (lf 8486430125394151096454) (lf 8389615675) (lf 13893025846)) (node (lf 22542605918217) (lf 51132995624981) (lf 3506485) (lf 16107044943))) (node (node (lf 95118293082253) (lf 3557187619) (lf 1013431976714764448) (lf 10201653272)) (node (lf 7896026205551422750854) (lf 103916332482716) (lf 68726792429613) (lf 11274715176)) (node (lf 123708011454617) (lf 8560226109437932765320) (lf 8389533793) (lf 131953878499386)) (node (lf 58827831877675) (lf 122060287959238) (lf 3227975) (lf 126458870415456)))) (node (node (node (lf 1597587) (lf 8707709976289488437388) (lf 14564384921) (lf 3408215)) (node (lf 11879587985) (lf 93696104730989123407757334) (lf 108203214755541699262988326) (lf 15033491552)) (node (lf 102815008792731) (lf 869299194305052832) (lf 111225344864161882050265136) (lf 109962706092076)) (node (lf 95119098552483) (lf 15906611405) (lf 3162383) (lf 15033983072))) (node (node (lf 319495) (lf 12819226791) (lf 53332555767885) (lf 3457383)) (node (lf 29138736029701) (lf 31339638497305) (lf 57731139051561) (lf 10201096216)) (node (lf 2080595991) (lf 46734143692805) (lf 811059) (lf 1695796)) (node (lf 100616656707747) (lf 123709085524113) (lf 3309863) (lf 131954818023496))) (node (node (lf 110511187370117) (lf 97318390276241) (lf 123710025195735) (lf 3219847)) (node (lf 47832446984211) (lf 68723570860077) (lf 130857723322538) (lf 102265050841116)) (node (lf 88521357631641) (lf 99135754527527676485877828) (lf 68727732019261) (lf 12214632502)) (node (lf 89464347826474012186542088) (lf 12544200349672429731860) (lf 3424567) (lf 14362001492))) (node (node (lf 9961593105864873607174) (lf 3691405331) (lf 6913040483) (lf 11543085063)) (node (lf 84628054252200188107210772) (lf 34638576148511) (lf 132507057873069) (lf 11274838056)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 3195139) (lf 12885549120)) (node (lf 102815948431523) (lf 999917878962077846) (lf 3457353) (lf 16107044964)))) (node (node (node (lf 2483101701) (lf 7449485359) (lf 1008925627905540248) (lf 3277149)) (node (lf 1204243) (lf 12752183462) (lf 127558852591782) (lf 15436144742)) (node (lf 981886983952621714) (lf 106115624206496) (lf 1085498367919587504) (lf 123156845821996)) (node (lf 94569074278532) (lf 778319) (lf 3293455) (lf 15436636262))) (node (node (lf 1368199) (lf 1450033) (lf 68725718556749) (lf 3309933)) (node (lf 46732801187861) (lf 94905178124558541550665754) (lf 15638257865) (lf 13892780056)) (node (lf 10671579287) (lf 97926681079912863791333380) (lf 974935) (lf 819252)) (node (lf 127005875314855) (lf 8855378520966094717072) (lf 3522857) (lf 14362001487))) (node (node (lf 110512261243017) (lf 132503030833297) (lf 1843297) (lf 3441021)) (node (lf 100615985504407) (lf 33538661785629) (lf 59930565189677) (lf 10469670940)) (node (lf 123708011454623) (lf 128107132035271) (lf 8255299647) (lf 105565599039546)) (node (lf 97318121824393) (lf 1761367) (lf 3359035) (lf 16107044948))) (node (node (lf 1302663) (lf 33538661720085) (lf 6913024035) (lf 12214919222)) (node (lf 84122774184073) (lf 106115691405487) (lf 7584211047) (lf 13892911144)) (node (lf 93469629776035) (lf 1794255) (lf 3293443) (lf 123158187999296)) (node (lf 59927477755949) (lf 48934106603593) (lf 3244363) (lf 16107143280))))) (node (node (node (node (lf 1106053) (lf 130304812884133) (lf 53332287332425) (lf 3375445)) (node (lf 2214731785) (lf 11363464596172608667668) (lf 13134568226422340206628) (lf 13422878792)) (node (lf 720660063086346376) (lf 105015911309471) (lf 1080995317913796814) (lf 126455112319016)) (node (lf 29140078370853) (lf 6241755205) (lf 3514795) (lf 13422362691))) (node (node (lf 13221568645) (lf 11879702699) (lf 14832853147) (lf 3391845)) (node (lf 84672462880915) (lf 31339772813353) (lf 57731273498697) (lf 85772107743256)) (node (lf 6936696433977169445004) (lf 811075) (lf 974947) (lf 12214255668)) (node (lf 30239724216359) (lf 1958095) (lf 3490073) (lf 13422420040))) (node (node (lf 40133852274697) (lf 97318524526761) (lf 123160135155868) (lf 3391859)) (node (lf 85771907383428) (lf 103366643761306) (lf 132506789159081) (lf 126454038577176)) (node (lf 14966841503) (lf 98531217785703672605851654) (lf 1908953) (lf 105565330604086)) (node (lf 8486285992611741450374) (lf 5839151123) (lf 3391797) (lf 1695844))) (node (node (lf 24740957888517) (lf 8855234388183685070992) (lf 123709890961617) (lf 3441023)) (node (lf 118209782210711) (lf 106115557187741) (lf 68727060930605) (lf 131951865233436)) (node (lf 123708011454621) (lf 128107132035209) (lf 925793) (lf 123157785346106)) (node (lf 1044931881915957384) (lf 122610110881943) (lf 3547567) (lf 131955757547606)))) (node (node (node (lf 1204359) (lf 8707655931444491223180) (lf 123709622509721) (lf 3490133)) (node (lf 10805715081) (lf 93696104730989123407855654) (lf 1892455) (lf 14362001415)) (node (lf 972865490711117960) (lf 96716463925156082222497824) (lf 1974385) (lf 100067101294636)) (node (lf 55528088969221) (lf 14832771277) (lf 3227913) (lf 14362001475))) (node (node (lf 1105927) (lf 11745452199) (lf 53332555817045) (lf 3539301)) (node (lf 46732801122323) (lf 31339772715033) (lf 57731273269289) (lf 100065759117336)) (node (lf 8117414157133615890572) (lf 46734412161093) (lf 1007699) (lf 1597492)) (node (lf 56628540203047) (lf 132506252353741) (lf 3490077) (lf 123158724870216))) (node (node (lf 79791760533807327459983364) (lf 132503030849705) (lf 6510338135) (lf 3252619)) (node (lf 30238650343447) (lf 33539064504365) (lf 7315742763) (lf 94568469331996)) (node (lf 35736342732825) (lf 8486466157489704943750) (lf 1007723) (lf 12214501430)) (node (lf 89462576903014139050622984) (lf 46734814781461) (lf 3522869) (lf 16107823216))) (node (node (lf 95118293049477) (lf 3557187603) (lf 1013431976714698912) (lf 10470088732)) (node (lf 1253401) (lf 1564735) (lf 68726792233005) (lf 100066832859176)) (node (lf 123708011454609) (lf 8560262138234951729288) (lf 8389533761) (lf 12483264570)) (node (lf 32438747488291) (lf 999917878962077846) (lf 3342663) (lf 131956428636256)))) (node (node (node (lf 1597603) (lf 1433647) (lf 15101272265) (lf 3473751)) (node (lf 14027071633) (lf 93696104730988573316399126) (lf 128108608413863) (lf 819207)) (node (lf 102814874558611) (lf 106115624304816) (lf 132507192107217) (lf 13892943916)) (node (lf 95119098552453) (lf 14832738445) (lf 3211535) (lf 819267))) (node (node (lf 581639) (lf 16040452263) (lf 68725987057749) (lf 3506535)) (node (lf 46730922074117) (lf 35737953443865) (lf 62129453998121) (lf 13087473688)) (node (lf 4228112407) (lf 55530236715013) (lf 679987) (lf 688180)) (node (lf 127004935774371) (lf 132505178546321) (lf 3375401) (lf 13422788680))) (node (node (lf 92919001391241) (lf 132503030833321) (lf 123710025162911) (lf 3375485)) (node (lf 84023517438318590189256710) (lf 68723570860061) (lf 1941613) (lf 13087506460)) (node (lf 106113677910173) (lf 99135754527523827993837576) (lf 8389369917) (lf 126456051843126)) (node (lf 89464347826477860678582280) (lf 12544182333624451366932) (lf 3473719) (lf 15033172052))) (node (node (lf 1187975) (lf 3959840803) (lf 7181475939) (lf 11543830572)) (node (lf 84628054252196339615170568) (lf 4228341815) (lf 132507057627309) (lf 13087604776)) (node (lf 87650737709102135901454371) (lf 1695949) (lf 3227907) (lf 13893107776)) (node (lf 1053937981860438178) (lf 122060220711062) (lf 3490121) (lf 1015908)))) (node (node (node (lf 2483200005) (lf 3154468903) (lf 6376104027) (lf 3318163)) (node (lf 3422724115) (lf 12752183446) (lf 1071984270166769830) (lf 16107044871)) (node (lf 1286173) (lf 106115489988768) (lf 1085498367919390896) (lf 11543543852)) (node (lf 94569275629700) (lf 909391) (lf 3326223) (lf 16107044931))) (node (node (lf 1630343) (lf 26941189365801) (lf 51132995575837) (lf 3285391)) (node (lf 46732801122309) (lf 855787295844155546) (lf 15638257833) (lf 10201235480)) (node (lf 12819095707) (lf 112163408068740) (lf 974903) (lf 15435874356)) (node (lf 100617059360931) (lf 5839167571) (lf 3309867) (lf 14362992726))) (node (node (lf 6198790635083801870468) (lf 106114751733905) (lf 53332690051153) (lf 3473789)) (node (lf 118208171548823) (lf 68723570810925) (lf 68726792478765) (lf 117658213859356)) (node (lf 88521223381137) (lf 128107668906183) (lf 14093861976347205419070) (lf 109963645616186)) (node (lf 128104447402121) (lf 103367511432038939215151174) (lf 3391803) (lf 1015892))) (node (node (lf 1433735) (lf 11363464596172608782372) (lf 59930430972003) (lf 12483354682)) (node (lf 88520954929289) (lf 106115691405471) (lf 62129856897071) (lf 11274977320)) (node (lf 1351717) (lf 1925327) (lf 3326211) (lf 12885721152)) (node (lf 90673421238059478307651620) (lf 48934106603545) (lf 3260747) (lf 90673421238059478307651620))))) (node (node (node (node (lf 1204357) (lf 130303739076749) (lf 53332287332377) (lf 3391829)) (node (lf 3288473609) (lf 1499191) (lf 13134550210374361710628) (lf 1105999)) (node (lf 972865490711134356) (lf 864796144030826654) (lf 1080995317913600174) (lf 131952670539816)) (node (lf 24741763391493) (lf 7315497029) (lf 3547567) (lf 13423370312))) (node (node (lf 10000375941) (lf 11879702695) (lf 14967070875) (lf 3424613)) (node (lf 1220629) (lf 31339772813337) (lf 57731273498665) (lf 92369177608216)) (node (lf 8117288054694580748428) (lf 1614019) (lf 974931) (lf 12482723892)) (node (lf 56628003282983) (lf 1712209) (lf 3522841) (lf 13893173320))) (node (node (lf 40134926016521) (lf 106114751783085) (lf 121510666272924) (lf 3473779)) (node (lf 1237015) (lf 104466155389082) (lf 15638012073) (lf 131951596797976)) (node (lf 1318945) (lf 127008023060679) (lf 1900760) (lf 13087719478)) (node (lf 8486322024707295297670) (lf 48933972369477) (lf 3424565) (lf 15435874383))) (node (node (lf 42334217805837) (lf 3691421747) (lf 123709622460577) (lf 3539327)) (node (lf 6715326495144419672198) (lf 103916399599773) (lf 62129722466349) (lf 10469998620)) (node (lf 106113677861009) (lf 8560262142083443769540) (lf 925761) (lf 12483067962)) (node (lf 1044931881915941000) (lf 119311441649815) (lf 3178821) (lf 14362312790)))) (node (node (node (lf 1335431) (lf 8707709976289488486540) (lf 14564384969) (lf 3539285)) (node (lf 11879456905) (lf 93696104730989123407855638) (lf 108203214782563847118798918) (lf 14362402902)) (node (lf 32437673631771) (lf 106115691421873) (lf 62129856946257) (lf 102266124582956)) (node (lf 55528894341157) (lf 15906513101) (lf 3293449) (lf 14362894422))) (node (node (lf 73735) (lf 12819226795) (lf 68725718605909) (lf 3359079)) (node (lf 29139004497941) (lf 35737953542185) (lf 62129454227529) (lf 102264782405656)) (node (lf 2214846487) (lf 55530505183301) (lf 1007667) (lf 13422362676)) (node (lf 88858040197222780681601030) (lf 132505178579089) (lf 3178785) (lf 13422592072))) (node (node (lf 79791760605864921497911300) (lf 132504104607919) (lf 6376087639) (lf 3449251)) (node (lf 47830836387863) (lf 33539064504349) (lf 7449960491) (lf 10469408796)) (node (lf 53328528777241) (lf 1646665) (lf 1007707) (lf 117659958689846)) (node (lf 89464347826477860678582308) (lf 51132995510293) (lf 3359031) (lf 1015887))) (node (node (lf 112711552966797) (lf 3959873587) (lf 1013431976446263456) (lf 11274616839)) (node (lf 13745439023113) (lf 4362592311) (lf 110016382146554406048989228) (lf 102265856147496)) (node (lf 2617548835) (lf 8560262142083443769480) (lf 8389402689) (lf 13087801408)) (node (lf 10994736874783114616866) (lf 122060287959190) (lf 3375433) (lf 15033401440)))) (node (node (node (lf 873787397950718084) (lf 3288719399) (lf 15101272217) (lf 3490135)) (node (lf 14027202705) (lf 105015642742935) (lf 130857454854342) (lf 1106020)) (node (lf 120409073885339) (lf 106115624304800) (lf 132506789224625) (lf 11543412780)) (node (lf 94569275629730) (lf 663631) (lf 3244303) (lf 1597540))) (node (node (lf 1122439) (lf 16040583343) (lf 53332555767837) (lf 3539303)) (node (lf 46732801155093) (lf 1531963) (lf 16175145191) (lf 109961363914776)) (node (lf 10805829783) (lf 55531042086981) (lf 13651140118577370775602) (lf 14362001460)) (node (lf 100617059377319) (lf 132506252353681) (lf 3408169) (lf 688207))) (node (node (lf 110511187435657) (lf 106114751766673) (lf 1008928926708908190) (lf 3391869)) (node (lf 100615582834835) (lf 35738221977629) (lf 62129722712165) (lf 109961632350236)) (node (lf 106113677910169) (lf 99135754527527676485877768) (lf 14020088513050138345532) (lf 131953610063926)) (node (lf 89464347826477860678565896) (lf 12544200348022960848916) (lf 3506487) (lf 819284))) (node (node (lf 1302673) (lf 3959840787) (lf 6778806307) (lf 425991)) (node (lf 84628054252200188107210760) (lf 4228309039) (lf 130307833036972) (lf 109962437656616)) (node (lf 11208532131) (lf 1794253) (lf 3252619) (lf 12885590080)) (node (lf 1417261) (lf 1777753) (lf 3162443) (lf 131956831289446)))) (node (node (node (lf 9463472261) (lf 4228243495) (lf 6241869907) (lf 3440993)) (node (lf 1812127763) (lf 12282282134) (lf 130857387475110) (lf 16107233392)) (node (lf 85837127663781805736280084) (lf 565315) (lf 1085498367650955440) (lf 126455380754476)) (node (lf 1368103) (lf 1712335) (lf 3277079) (lf 16107724912))) (node (node (lf 1122313) (lf 26941055115281) (lf 68725718556701) (lf 3441009)) (node (lf 86321931657363) (lf 104466222637226) (lf 128108608430249) (lf 117657945423896)) (node (lf 14966579355) (lf 1630279) (lf 7986798679) (lf 16107044916)) (node (lf 127005875298467) (lf 6107603027) (lf 3440941) (lf 15033172047))) (node (node (lf 7379382255801213173892) (lf 132504104607913) (lf 53332690051105) (lf 3359103)) (node (lf 118209782161559) (lf 68723570810909) (lf 68727060930661) (lf 123155772080156)) (node (lf 106113677893785) (lf 119310502125705) (lf 1024113) (lf 13893058618)) (node (lf 792726454291169416) (lf 103367511432038939215151126) (lf 3522875) (lf 123159664394326))) (node (node (lf 1433759) (lf 11363464596172608782356) (lf 59930162520101) (lf 12885426183)) (node (lf 119307817394327) (lf 106115691372719) (lf 7449960551) (lf 117659019165736)) (node (lf 24741763391523) (lf 1925339) (lf 3350935) (lf 126456722931776)) (node (lf 90673421238059478307602444) (lf 53332287348809) (lf 3293515) (lf 90673421238059478307602444))))) (node (node (node (node (lf 1335429) (lf 6936768500368374268044) (lf 48933972287513) (lf 3424597)) (node (lf 5435957257) (lf 31339772698647) (lf 13134568224772871192612) (lf 688135)) (node (lf 972861642219094152) (lf 860289795624386718) (lf 1080995317645164718) (lf 11275305000)) (node (lf 55528357437477) (lf 7315628109) (lf 3178761) (lf 688195))) (node (node (lf 11074183301) (lf 12819243183) (lf 122060556427418) (lf 3457381)) (node (lf 29138736029715) (lf 35737953558569) (lf 62129454243913) (lf 94568200896536)) (node (lf 8117414157133615939732) (lf 1630403) (lf 974899) (lf 12885426228)) (node (lf 56628540153895) (lf 101553310987325458780586000) (lf 3244315) (lf 13422461000))) (node (node (lf 40134926082057) (lf 132503030849709) (lf 123160135041180) (lf 3506547)) (node (lf 30238247673875) (lf 1548349) (lf 1080992019110232232) (lf 10201563160)) (node (lf 18144022470681) (lf 7896134315035445444742) (lf 1024123) (lf 109963377180726)) (node (lf 1384489) (lf 48933972369429) (lf 3473717) (lf 15436734566))) (node (node (lf 9887797112474236461060) (lf 3959857203) (lf 1013431976714764496) (lf 10200743943)) (node (lf 7895918115861830975622) (lf 106115557073053) (lf 68726792429645) (lf 94569274638376)) (node (lf 123705863905425) (lf 7969930299079227113608) (lf 794689) (lf 126456320278586)) (node (lf 32438613270563) (lf 122609976533143) (lf 3211591) (lf 15033204832)))) (node (node (node (lf 1335443) (lf 8707709974640019669132) (lf 119311441666201) (lf 3359063)) (node (lf 14026940553) (lf 93696104703966975552176150) (lf 108203214782563847118798886) (lf 15033171975)) (node (lf 10404368998033204142098) (lf 106115691323553) (lf 62129856946225) (lf 105564659515436)) (node (lf 55528894275589) (lf 15906480325) (lf 3178765) (lf 15033172035))) (node (node (lf 188423) (lf 16040452267) (lf 51133398294557) (lf 3408231)) (node (lf 46731190542357) (lf 35737953542169) (lf 62129454227497) (lf 105563317338136)) (node (lf 4228128799) (lf 55531042054213) (lf 811091) (lf 647220)) (node (lf 88859811084653856798556166) (lf 132506252353737) (lf 3457315) (lf 126457259802696))) (node (node (lf 92919001325701) (lf 106114751766697) (lf 6376054815) (lf 3187075)) (node (lf 47832447000599) (lf 68723570860085) (lf 16040960235) (lf 100066027552796)) (node (lf 87046201075363972919820304) (lf 40136939708425) (lf 1007675) (lf 123157516910646)) (node (lf 89464347790445215167578120) (lf 12544200349672429731908) (lf 3408183) (lf 1695868))) (node (node (lf 918828891648401540) (lf 3691405347) (lf 1013430876934635680) (lf 11275395112)) (node (lf 31337759301653) (lf 34638576148527) (lf 110016824881924623630434348) (lf 105564391079976)) (node (lf 2885984291) (lf 8560262142083443753096) (lf 3187075) (lf 109964048269376)) (node (lf 102816082665643) (lf 118761685827734) (lf 3408201) (lf 15435874404)))) (node (node (node (lf 1409359877) (lf 4228259887) (lf 14564270233) (lf 3539287)) (node (lf 7674638256168252833928) (lf 104465886920854) (lf 130857454854310) (lf 15435874311)) (node (lf 981871590655615122) (lf 869299194305052832) (lf 1085498367919587536) (lf 117659287601196)) (node (lf 92370051022980) (lf 647239) (lf 3260687) (lf 15435874371))) (node (node (lf 1237127) (lf 8781505959783715651750) (lf 68725987057693) (lf 3195245)) (node (lf 46731190509573) (lf 94905178124558541550665770) (lf 132506789404841) (lf 10201194520)) (node (lf 12819112095) (lf 55531042021381) (lf 974951) (lf 15033172020)) (node (lf 127005338443943) (lf 8265082710607389065360) (lf 3457321) (lf 1695828))) (node (node (lf 110512261177481) (lf 132504104607917) (lf 1004422578034032798) (lf 3416479)) (node (lf 118207768879251) (lf 68723839311925) (lf 68726792478821) (lf 13892812828)) (node (lf 123705863954585) (lf 99135754527527676485861384) (lf 778303) (lf 12214829110)) (node (lf 92919941079177) (lf 12544200349672429617172) (lf 3522871) (lf 15435874388))) (node (node (lf 1433745) (lf 33538930286613) (lf 7181492323) (lf 1105972)) (node (lf 84628054252200188107194376) (lf 106115691405495) (lf 1957999) (lf 11274936360)) (node (lf 11476983971) (lf 1925325) (lf 3285391) (lf 117660629778496)) (node (lf 59926672416811) (lf 53332287348821) (lf 3195211) (lf 15436054630)))) (node (node (node (lf 10000343173) (lf 7449468967) (lf 6376087579) (lf 3514795)) (node (lf 10134659219) (lf 104465886920854) (lf 1908841) (lf 1015815)) (node (lf 88521223397517) (lf 581699) (lf 1085497268139327664) (lf 131952938975276)) (node (lf 30239321546787) (lf 1695943) (lf 3375385) (lf 1015875))) (node (node (lf 40133852209157) (lf 62125695672361) (lf 105181121531399715726917660) (lf 3482023)) (node (lf 86321931657349) (lf 104466222637210) (lf 16175145161) (lf 123155503644696)) (node (lf 12819095703) (lf 56630687899719) (lf 7986798647) (lf 1015860)) (node (lf 127005875364007) (lf 5704933395) (lf 3522861) (lf 15034081376))) (node (node (lf 7379454313395251101828) (lf 132503030800529) (lf 106389051217826615441096736) (lf 3383707)) (node (lf 100615985488019) (lf 68723570745373) (lf 62129722662989) (lf 10469802012)) (node (lf 123705863938201) (lf 128106595147913) (lf 1024097) (lf 12482936890)) (node (lf 1044931881915957412) (lf 103367511405016791359471638) (lf 3350935) (lf 14362116182))) (node (node (lf 927837191354318982) (lf 11363446580124630417428) (lf 59930162274341) (lf 12886007872)) (node (lf 119307280507017) (lf 106115691372703) (lf 132507192090855) (lf 123156577386536)) (node (lf 55528088969251) (lf 1053962173398220994) (lf 3449251) (lf 131954281152576)) (node (lf 130304007577765) (lf 53332287348761) (lf 3342667) (lf 130304007577765))))))
set_option maxRecDepth 524288 in
private def p2267088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe8422b434b864e0d2a1a3c327068d14261d1850886930c9c1a4495589f2254e238848e92a30d1424a459d8776033c1ee45978b3a165c038494f819e1d822b8c57100012206197835290ab014c440465f834e07422eec5e30bb9176632f85d88b37024442a42598cbe166a123c259048e01fa2d3c1f1057915ce08780010ae6169a4a6c23500fd25160ac89449297038c14d4949853206d4412484d909a09f24a3c39107260832465c00b006e000c01a80c3020509e605282791196042a4a2c07f128700dc01c829692830e2c1c8851a927f06243f8493d85ba0b3c368464f849e0c6a2d6c3cb079d164603885910c9e16b249dc07700ea0c1a1f5c0db08a60faa49cc3a1073a11b21f8c34507e118ee1b983790889165e31d8596926f062438d492d84ca22c248ac07502d622b4170831a867724544964325864a0cea49ac27f126716dc0e643cb8a5e0f2c242493187760f4224dc3a3073e126a439c29b05320364439492f836a0a62496c51d0a3e0e44267837e925705740b484429253009c06142fb85c60bea493c13f00fd249602c810892470c5418d813f1095248605f810a923f0bfc17e807e923b0ca41b2491b91e615fc13d4919831a060c380491784ca20aa48ac325064e0d92489c0b90d45244612d884a921f0374084480386ee200a486c3a3073a1472271c3bb07bd111e27484e30fe1110e22383750885242e0c881f1040d24260c881b303e205e2483c1b70a02125a482c267059e0a02481c0c507bd162e325858a86df105c262805906dd240630785ec91ff18b42d948fd84fa20c41e848fb898215122ffc5ff06e123e60c484af03a923de23884a51156234c24148f581ee170c13e4853853a0a6c118885291e714b429885550b4a120a478c3bb07f20cbc1e9847990ae120223bc47708f22012477c43307a123b625f88eb88261512474c52b07a1239e13288a4818f032c063881091cb0624471c26504fd206e167881a91c3067414e4843865e210a426c53307a116de42685b68c9b155432683d091bf06c441d48dd819e150414642fb85f60aee08882ba8cb70cfc248462784aa091403f45a58cb6189a2c2c5850b49236e2e180f691b30cfc46bc471091904f609e81188b0316042db48d583720a6245cc0af117120ce0ce833d093117e62fc83708c0b20cc30248d38c4616d2468c3bb079d210e23884808c8311c41dd853d07a6210c301865f0c81233e06e83ee88bb117407848cd865e12b424448cb807a0752464c0b9118f10d446048c5890a14bc1e948c188062302461c32f1091230619783d6917f037414d48bd85d60a6245cc14d117122ee20388b9808e03da45bc0b507a503ee07d81dc8bf7130c28f457786e215dc2fd48b5833a12422e2c1a305de0a2a2d1c61f0b4515fe2e285c70afe160432c86270aaa14a4241482d8596099c415415782ae20b2459c0dd053922c629f81a7051522be24f8481091211c40c681890e3a12ec37348ad80ee09541838318915712940d381cc9153069c25581d0914f02d4141460f8cbe183a0cdc2f7057d06560ca80070335229616d827a9147059412d8318914313fc24a489f81b201fa44ec16908dd092e125807e91370984126807e8beb0244114807e8adf15bc2fa8370913311c424144bd869612f41a3422f899e141411a822f0579225e1dd83dc810f0d4c0438350912b02d4203827d0a660f4a449c537091d22462a782b6911f203413d488d82ba057c3bc488b846608a40f1464d8cb2181e32686069103093c44048898a760bcc14648878b5601fc0888303057d16ae0f785aa910b058c18c45f78bee0dc22d5c3010579160e2c185aa9107172c14048818322077243fc1f10585216617c885890fb090c03f487b898a21b243cc2ff062121de0f1817503c921d617b829a90e706d403f487190620f4a437c24b03c521b620b854490d720c4140486989f2123a433c25303c921960dc81e090c70d141f7465b8c7e196a430c1b10539217e0b4841502112176192832706d5216e406848490b30bec03f48578c4e18fc3044851836a214242ac22710a704dc03f485185fa0a5a427c249036a078a426c5810b8d212e124807e8c47195c311438986da0dac1c4833a90930eec1e9484785ba10f42aa45bd8b8a19342de4845908a093c129877e908b1c3c12e871e8f131e2400a4843877614d2420c6890f6e01fa312c64d0c4920fe12e81e2907b20542d945cd8b9a197c2cf459380e20dc42c986510bed20ee14c829d027e039a2ebc5850bad20e6310865d8cbe19722e8c64d0ba120de0dc84988b9716142e5483581e6170e2e188338cae1682418c60b0b9120be0bd81e4905b059c03f459b8c8214d22c3c25d02aa0c62026c071009a164432785868afb01c42be859a9057060c13d482985b6209e0c6827a904b05640b5807e9047062413d482188221ea240fc2670aaa09f440ec8010cb1182e2c1860a9037099c13e46558cae195240cc3b508d5205e310862d8cbe18b240ac65f0b99204e047851e9023000403885710ca2164a2bac0010ae715d42b9480f890620362e3880b8c7e189a404c26504f9201e32b8604900b00041b885730c9617e2401c37d088920062bf85c48fff0ed412f851c8ffb195c2e147fb896e06e40f144fb8eb61d943af832f079d06ae0d584fb091d0aa615082a90d51) (ReplayFast.packedGroup 6 0x14c4297887104fd0c2e0e3897f0ff22174057849f091611c4263830b0eae14fc0d38869135218d42e588e50e7d0c2e4d480af0e7e062418787810296090416a88a70b8e20042c085e1039a0c2c0ce88bc861f104c39f818908e21f3c35085ab0b82171c316865d1016120c2708721061e1dac133850f05d60bf448f8825076213e429b854f0ab6224e224846c8a1f0a640ce89350a1e224a187c2f705c20c3a2d5c7cf0d4209fc1418267058e0b643b5872105ee0c3e4be83130b560c3a4d6c80d114d25fe24f84b5098212fc3fb87070f661fcc238832f080e02bc4d4873f120306244bf485d90ba24043fc84c11355240648087ec93571c1c4d4c2b10e7d2406285857090bb1fb442e8707113f13042b8485d8fda1fcc42e87b3097e15c62b187f886ab17c42e94271923e0a6414d81bf113d09be1e083c31009033606680c91021074e13782710ae1031e15580c6830b0b9c18d417d88d211bc22483a507b624041aa40c7808e12ac29f81a7115205f414781d3030a08f406349a789d2259a0e0c499092a08cc0e0460587a6181407945a9890214bc1e7410f875e104c237409d8572027415b82b90996043c2d485fe934b17f42ea49a38e320b9c36e49a18d9a0b9c384484987f621224cfc5af0c1104761fd8930821b04340a3811c933b247c18a499b880a23ba4ccc7ab068a1f724cbc3bf07a509d613a83bf0af513f627e848c8b8b09b42e242f184da032c1784995833a0a624c9c5f908ea15d24c8c1bd092d18e63118807066e062c46244ed89da0dc431c498f877a0f3a098c1310571263601685910b25260e18d89830629067e145819f0519137e1a0849085e30bc414644d589be135423f85ff04f20efc369c0a907a519263e78013001200443244619847a07522f2c1d1018a238221fc2670f21106e20d83d10aee10fa19cc5ff0ade09e42f282730da60ce22bbc3d107060f4a21fc5770c3210fa2c8c321063a0f4a20dc3bd08360f420a7c591029d262e190832304b1261e37c89869313134c47849878012004c00885de930b153c12c498385fe226a4bbc0b5031225da4c0c3bd08560f424bfc4850c5618a42e5860b04fe14cc45b497d86360c5417f862692f712e4238876692f30f9414e4977880e248a4bac769097e1d6a45dc8a70b8622ea2b9c0090ae524de0c18936805b00bc01680f292e717c42e3496988e21294241485d815e10d44b4885c92e30cbc4b7c353090a25b631185ee92d70cbc304880b090925a62d0880711811e56398879492cf061c2414749818a03ca322c74900260024008864492cb201c4b1459f8c1e167a4b1c405015e10d41e849618156257e05d880492bb0cbc242495b8af217a41a149598a7e069c252895688bb033c1dd84050b82172430785a30c1611724abc4710921251625c8345081a12641f7819d018a0a2222ec59d08ba0f42491c4b1065e2312483c1890fe5221e25c8496910309ac13f47a1808e12cc0ea4061847a01840fe479d881a1eaa3ccc3bf07a11e560098011001218fa3c8c0b504f91e3627088cc8c3712c44404001800216ec0f645738026004430d419f8346067a20fc41f0ae5067e0cf80c682fb067c0be81d08f1301d41314785830e07523b6c53b05151d161728069040d1cae17b82e10622189c379c0d9053519ae132866b04fa09ae3fe85ce84d309a413585748607044418182c085770b84122825505751b4e23a82588d671c0426e87048577216415d807e8d131b240c486de8cd70994146465784ca0a2a0cbc20d040e13c40098009032d0c3e18789068ca30b94443459d8a82167200ac69d0029192e348864a8c931a8432446478cd2191a322c6790c89190e33f86428c7f19dc31f46378d121e22318c68d0c6d187e34c86308c3719ac30f46158d2a186a2efc66f0c290dfe34185de864f0e7c193434b873e0d2a1a3c39f068d0d261cf834886870e5c1a14341872e0d021a1c31f06850d0618f83408027004c1bf400980120dfa008c01106fd00563ce80148c971e4400a46498f420052323c6b3002919163a280148c871db400a463f8e56005231bc78d002918c63cc80148c3f1b4c00a461b8f2a005230ac6f30029177e3c2801484f3177c13c45a98bbe16a21b8c61b06e101c630d80708003186c000458d8c3616322f4c64b0bd117de32885f68ae319442b845e38ca218da2dcc5e30b7116fe2f185be8af7195c2bd45db8cae176a2fec61f0c2917ce30f85f282e718fc0b945f18c7e18c22d7c63f0be114d632285348b33191c29a45958c9214d22bdc6430a690dc62fe837082e716bc0b940718b3201c22bcc59500e100062bc800084f315ec000427784ee09e248ac0371245241e0b589448677243419d40c7805e031a456c075115922e612a891488ef0c8c23b485d880622e2117c3a3045d0e2642e8388809b00b4026459d87f616720d5c53f035512f62068862864f0c9c25e488984da22220d6c031035906be01881ae86730c7419c404b805a012a024c02d00910d0e0198342868300cc1a043a7872a0e9a069c02f01a512de25b89068beb0e8c2fa405f806a017a02dc03500b5017601a805c87730e741dc43b7873a0eda073c03701cd03a601b80e881cb00dc07241c38072070a0e0c0390381071601c81c488ab0e8422a45038746140a282c3a30a09141e1d1850688af)) (q (ReplayFast.packedGroup 6 0xc3a0e9c1d3051d05f645a86ed02fa1d6c07687410ed614ec462849f097e12e43b487650ece13740d384f908e2123c317862313752316356817d10da1d6a45ac17d0eb621ec35648958982224a42ec5690ed10cc6208854482fb1ab40be83310dd9154e240896d06a113ee2a9876a86630cc427d4553898226f43b444fb8ed61574462854484ef14fc0d388a9069e12420bec34d0d5a03b43a0876b02fa1d8420882770ec615143af849f0866100c3928765054606241978553104617242e3860b1016217427d45538e4a1d7433d82c705920b6c49e87590e1a057418a831b0c4e036c0a183ec84ef05f43b084110ed615143af849f0e4a1d940c4832f04ee18ac244848509ba11c43b484b50ecd09de07687410e4a0a8c2a2849f0ed6172c2dc882311ca0b1c164893d0eb2057c18d823904ed05f61a680ed0e821dac0be87670eca0cc42a2875f096a0eec1fc87690e4a13741518189119a18ac31485cb0c16208c2a984fa88ef12d42a24331916a1daa195c331065611da0bec17d0eb215843b5417d8ebe270c19f84ab01da1d040d3854107b21dac1dd83f913821d8c0b48895085210f40be84690da200f4085885f017a05040744895867e03b43a08541069a22524e0c33f095603b43a081a70a820d344e0876a93870cfc25580ed0e82069c2a0834d0ed610543b1875f138310cc44ac76508e2225424889b78be21822076c72501da1d7a40cc4dd031222620edc16102a6247c4db40ed8eca20643b481db0ed603b43ad8413138103b63b588190ed2076c0768409138315a43b140ed90321da4256834d0ed613740ed83f50cf61d841a385690ec61054356830f0dda03b44b5c4bb106d20660ed876b10321ab445ac4151201206640c876b0eba19ec16382c9127a0b6c3ac870d04ae25f41898161123d20664b5875b016a076c45a881913820cbc3b249c187ea1dac42483d70ec210cc4bac4090ec50c3e197830e916b130425a86ed0ece1d9415888b49033180c3b586530c1e25ac3ad80b503b60fd43b5875d0cf61d94197855f0ec610243b083470776151c29c89750892206414d8299018a138c19f876703721bb4258830e90330bfc48f889b02d60ed428f881909a610a432649758a721dac2a3865d0c1e0f741ed80c5067e0a6c3b382eb092a13dc2ad496b83b61dac20989018abe1d8a45ac49f0ed6062423888a70b92171c305880b090625dc26e897483b71dac2a281db116a12d44b548b58eca151424f876708e2270426084bf12021bb43ad876103120cbc29e83f9067e12144ce84e30c42031431688b5053927060ed876b12d715ac3b441db8a8a1dac0ed84b5112715743b441db83b61d8444989018eca151424f84c10dda12fc33d875b06920cbc46786ad080e0c3a0edc54503b60fe43ad84bf1127224c3b441db8eb215143b5875d0cf627043b181db085210f4368816308de224c3b48515076a247c44248938aba1daa0edc3bb0eca15143b5875d0cf625ac3b484dd13861bb40c489010c4218a4307860b09f60f4425c80a5017202d43b386d10d5a14f40ae81db021603141b18893112d270e26284bb0eb603b6076876692d71d9424f88ed098212d44b549c18eca127c3b5843313821da426084b5097e25ae37687670eb622540c4847112d527062b4876a937f21c414148ef877602d4477499f933e0d5a46bc4a10a6e13e446b49558942255246cc53909f223624dec4dd0ec925ee155897a9377120c0c4872483b7150c14d829d123e059408481db00aa131a4dcc35f02ca0422329c5610eb111fe2ca82590b96180c329828107aa11fc2aa49b78c4e0c4a2c7c34b081a0d22033c58f00cd26d61f284988a9b152c2a649b387760f6a2c9c351091a18b42f6454d8a9a164a4d8c52f090d22ee05a88ba935f147c28b82290a1125a60c4896892c310ac2188960933b128c238899c90470994411499d8c22184c31185af0be212141a981c90921212e4d4899d123e054c42583129353058412d831a8b9b0a3c2e680f2934b0eec1e883db12ff201c308497b816a117447247a1847e1e824a4c80b115d175630585d481db128c23883bb07f203b41978429090223c642b83ce81db0fe419f853d077611c419788f109021884314860f0be60f7c1ed835106a611241d280ed08ce10543564901893e2334241897b0eb50c3e05a830e918b13043b448bd84b2170244ac3bb0eb60fe427d485d8a5e1212408c3dd0b3e03c22f0c14d01e1135615982410f41045e16282bd05c6045a164c2d705921c9220ec109020e056c061430b90ae122215fc18f04fd092e08982be835723744d2859c829714ec15080b90bc1051e12f824a807f127c35087cd0f3e1a7c057885d12fe1fe41858707098a12ec3d987f706921fcc2038471065e14343f2840909f216ac224845307de031439f814b0f0200fc403862307a60f5c4628481083a06040c784d4807f031429b80eb0f9a1e7c34f862f0b421984247819d112a1d5c07281ab0352026415280f101e6020c0a3803f1021225614c82eb05ee156c2a7876a8297101c057814b055e0b54078850f0b4121a64a483188bc30b54176866a8b5710241f4450d865e11c4203853d067e23c442486030c1218b42d7848d0a1a0d42287c7fd100e2252185c7f3015e127c18587f709721ecc203832f0e7e0c3e15881891202) (q (ReplayFast.packedGroup 6 0x78a12dc737055e1de2073c0e70a8e1cfc0738547139e0a941ae87db04b6277c3f6435d81ce151c3ab425b939e039c2a3854f01da0d7429585211386116447382f705361a843e787e5018a066c22588970c3a1b92073c9cf01ce096c41a82a510bb157c3ab483581ce117e2af873e86bb1314206854485a30b3c168870884b7039c4e7825b06b90286050883486bb157c4e1433992ca1cca12dc4c50a8a10342b1855f0e7e1a843e787f90fb61f943f9825d08be0ce4425818d05ce1c82073c9cf098a096c2a28413081a1f9c39b87d30d221efc3ee87ed0eb20abc05a83bb0a721de412e835d0fd211c407380ed059e099c12c847f0b8210f414086dd031a268c42540e7898a151420682f701ce0a6442e89bc91d71cec157877c84b7273c26288eb13ad066e17b82e305360a640da89dd04b601fc09c819a93c31ce4157877a86bb13142a281b912d60d740f149df898a23aa4eec2e3024e0c4211bc311046e049a4edc55f13ad27663a582a50e65275e39b82a50e9d27562af87be93a700d401c81e28b1f06e42c74965855e1dd2073c2f705320a6c18c831302ea04d407382e1000a06624b1c2f7062518764b28610867313142a2840d08260fd41a689c30e7e1a843f2869f0f9a1f3c3cf87db0fda1fcc15280b50a720eec225875708be212c16382e301da153c13382810b82172430782590c16225c23988b7130215dc06483370671117e22583bb0a7215141fa849b0dca053421a89630c06181c307861d112e117c0628563074a0a7449487f893a311c42508482939f13142a284131391273643b81c49227244c14042a985521aaa4e5c53712a9272635f855f0d8d271e2af874e938b1dfc157873c93871cfc157878093831ddc1578734937b00e40da891f00fe0c6409a829a93271d34152873481bf247c06f48998e620abc3b94895912a22643a14895855e22524bac63f055e190a06fc0df00fd24f63aa82a50e7924a628f851d04662406267850891df09b4179829291cf10141fd87dc91331c9c15286ae81bf037c14d489585521c8a449c4c500b2079242ec4c500ae079241ac13901cd20ce02f8108803f041400f81088ed31da437782af0d491da615682b10d5d1d963b086ef05421baa3b0c2ad05461d0a3aec43d02390c3e20384b1061d1d663f686d78aba1faa24dc4bb0372126c41b8497053a0a6401d8235027e01fc37686d701aa0374029834703c6105c2cd892902151bb60ef808d03c11b5e25d81b9106e0a6424b8235093600ec14e813f00fe151433dc03b053a0f9433d883b03c2078c002800f04a20662368c0b9015a1aea16ac2dd05aa1e0233dc35d068d15ce36b85728cab08b411881788ca71da4147457588e6264a247c25b0492247c03f829f81b20a7a10cc0d90211085610c8215091d13ee0c0857487270624244412782c2054c03f406f824e048c1c9806e8677057418d42c98caa201c1e7852b0aa905f6214855481db03b43a0817d05920a9439242c98ed6194c392833b0dda1dac44980ed0e820994164853b106600f40be87590e1a19ec18d831905ce0bac36880ad04fa17042e388151016195c0ce84fa8eb320cc01e833b0dda1d740f1819d0eb11d763b5833b112a1bb23acc0ed0e82099429d8833007a0cec376817d0ed615140f2817b11ce170440a828f019e1d643b0467b81da1d0413282c90a761dac419803d02fa19ec36880ad04fa17042e38815101613ec0ce828f019e1d843af88350a8a1d662af897489f70cec37681e303ba127c25d84fb0eca05ec44c87668cf71dac0b1890085931dac19d86ed05921d641638833007a1d7433d872505b624f438689a9049e0c4c18d88b502a61d8c03f823103c6130442e48338ed6194c3b5890106761bb43b5889511de0b1c0be80ed0e821514204876110661d7a4ddc145063123be3b5833b0dda23bc449c25d112523be47787630abe1daa4bbc02100b923be477817d0ed622d418d86d1028a1d7c057843d01ee16844038623023a1d842048545106b20d43b248ef86761bb40be83f50a8a13143ad84070ebd22d60b1831a906b0cec376849f097613ec262876710861d6a419c72506db0fec0678265016a20d43c8433b86da127c19d8767097222d43ad4769839203ca1b6c0ed0e8205f43b480cf0a820db419d876705561d7c392876507f602d447285c1102a183c147883309c51da619d876702fa03b43a082ab038e03ac3b0875f0e4a1d9405a88e50b92171c305880b12ee1d6c25c840d068a218c0e083e9001e17560a080e486db03b43a082650e490cee0be80ed0e820aac3b5853f034e0cec1b683f5082610343b1875f0ec21c94067826511de1754147436d86da12943b2436d8e4a1d7c1b6876901da1d040be82ab0ed602d43b288e5101a20624b6c329007a0daa1b6c0ed0e82099419d81a70a7e122c0be82ab038e03ac3b5867b097e0db43b0834b019e008c14787630b9e0ffc40388ef0ebd0db6076874104ca069c29f817d05561d943af8471016a23942e088150c5a0a3c24880c5067a0fba19dc96d0eb5043e29f80cf08020cfc08783df0a6614bc14783550921043e29f86170c26175c2f8828f0a621242011c413075e0d941b6802300b6022c046810f08da108419d496d895622d20bfc4d702fe2012462c53f019e0cfc27148b582fa1d7c3928765080e) (ReplayFast.packedGroup 6 0xb9400681f100da27dc26982bb03fe0734383887d02220b0a094c391025107363c082390fe61fe417281cd0e7d0f7e1dd80cf07bd073625781f103120ab44fc81cd031216cc2da88150c4625a424187f70a4605e40ce81bd0cae1d5a4fcc2eb0b4d27de172806d03e2003410682bb13eb1e044f9c5650ff127c6362830f0f6127be455883d125907360e6819d02f101b6172806d0b4d21f6006890b04a221f249fc705127e1cf23a2c55d0ca315843bf42bd83e20b9415e82c3027601b4006887f048e1d140cb43058a1612cc2568700840b099446e406d83e2003443f82e500da01a40098859058604ec32883050caa08d410284d08e8b07c400682e503221d141618655027601fa0cbc20d09e6065a4f6c70713cf157438244a9844e279a250c4a113d61fbc25487f093d7129425787f489431c0438284a10e0527a62af875892f309944bc88b093cf0aec18244b393ce12bc25987ac93cf1fc425887b093cb104420b83468edb0bcc3b6487f85ca045443f4639816618e24f1c2f90581146628e838d0a31278625a849693bb10cc40e49db84ce239a4ecc04101e9275e3a58747061e1d424e9c4150a89270e274832f0b51270612e831a903b0b6c274818d103926de27485470aa920762a48905103a15524cfc1ef040d249e01a831b062a089c04689268f0b12c43c249578e7e15143f984b50fee130438384bf0f66127c4ab80c504ee1d5c06e86c713270c3c3ed42778546062423882650a7e069c14785cf0ba6188c2c085f104ee12124b9c4a512e525e62eb862a92af255c4bbc4bf0a8925ce238853f034e23944b9849092af0fbc23b83488c9313cc2788648917710d405c83bb07ee23f245cc41511f5164602981028837164420d48238546208a20dc3990835194e1558652833f0aac0cf4277895609da440c53d117103be18e80ee83b70b9c0ed40cd805e033240cc2a51101037e00580de8a1b12a440c4321856222ea137c32104dd129e253850c90a71874429432d801a0cb246cc4a111b10db6152836c918b0fe44624023897e008a472c2a311c920ee155883a9087128c42148ef8a7623ba154c0eb05510c9e01d8326869700ec1a5434980760d220bbc1770385220613280b511020a3a4a5c8dd0bae165248ec0eb071200f402d8605011e2472494c1ef057923ae23688df8842115a463c47107760cfc1fc832f092226dc1e948b987f20cfc1dd847109460cbc24286210c52183c2f9860b07be0d4c1e98899818a00f40528106912b096431045e1819e0ffc2f048698b4a155241dc1a71075213e199818f090920ee255810e906b11c4251848282730b1409c81168fff0cbc1e943f385ee0a621adc3f306b60fb232dc84f036a092432d802103bd1e5630e883a868f00ec1a3465b80ee01744274645923e252c03f4633836a0c0414c45fd933e0f3a2c7c54f01d9154e37a82b10e5914860c684e113a1144e18983150492049a27fc4ff0e460aac37444ff854a0ac437544638e021ce41518750884f02bc46343ad8946255a196c00f11bd0a1e251847112b9096e25184710cb5080e143849081c7080c07182a881df0cb4199880481c7096c260854507ea080c07383ab075a109c0a380e308aa067407783398d5e158436340ef93c223ac4e0852106720cbc25184710a6e0cfc077849088ab0a7409f829881df18bc31988070bfa212407784e2884f20d433440e38692051c071894b02860fca1d6c8990d710eae4b581b900760eaa12dc4c10a8a080c07389d304b60aa44b581b9075725e41a3425b8982039c1d583a504b50aa644a82a90d5d0eae28f83ab0a39096e260854504b610241fa820301ce0eb427b851909a6115435a86bb0d821af421386c288ab270429089e111d60ce4213c32f067e0f9625184710aa50eb61f289c10a42278447583ad06710f9635a86bb0d821af436183ad865e14e419f84a308e2164a12dc2031392270c2af825a8757133c2898509125201dc445897703bd080e260854501ce080c1d58409075a276c1f243e1900e231a1d6c4c10a8a0eac20489c88127146428e838d01260eda1d5c0e70406130412e89d3121a151420c8347075a125424c84b709fe06cc412831907c201fc42c8143027603b422a83ab08c6109c3ca864500120044152864688ab0c6c163854507ea147c23584d308520e4427a81f505ce115435d86c70d521af4351854f07761b443264455858e27644c9854f07760f9432680b5015e26821f2c73f07c70a943ab43e180ea22e41da851f09ea0dd41c8845708d50eb612e83ad03be078c010805d00ee1ffc1da8509099e147a1d6c25d125211941da831904620714003805d10ed080e260825d13a624342a28203081221a41a3891f12d60f841da89290539080e260825d13a624342a2841904060eb41f283e101c625ac18c8299125206d4049807e87c309744e9890d05fa247c14a81e30932023c28f89010a390eb614e858f07e5080e260825d13a624342a283e307c2214414d829d12d60bfc48f892908aa023c1d6809306fa079418d85090a32080c27a4817902e12324e7c5690ad61de24dec3df0b3317f42cc4975877610f4057864c92cb17f431445a98aaa196430386250b511b3e36782e70e15239e16d818d050120d60058003001a25d230ec03700720a72290c76f055e1cb21aec1df0042)))) (q (q (ReplayFast.packedGroup 6 0x1f5c3f780b5056213443fb41bf804606fc2ae87da837f02d401182b10a7206fc25084a909a21f7c1ce87e689a3148c2938189095e1374407827e89531fb41ce87e4894302d4011850b0562148c29384b309420624187827f0b8e202c24184dd0f65128601182418aba1fca0dfc5630047090429c8537037e1df43bb80230ee910de187877a80471dfc3c0877b016a0ac40e380eb0a4a149c0c4830f04fe1dbc2e480230c16266c3bc41bf8a7214dc0df87e10fae1fd43f7830f0f5e0e8e2068976837f14ec29c82b1038e149429383a3037e1fe43f187d9016a1fc449f830f04fe1ec42e4839d0c16266c3f543ab818a21d20dfc1110a7212d42a283f50c3a0eac21b840909a206740df864504c212843f9855f0fcd1286088861d0562149c0c484a10f4e011c25884a9015a1b640e881270b6a1ff418d82c704f513464da829c89530ac4293827f0b92171c2d185810bca03ca250c1890562149429380b5061e09fc3d987ab0b92182c4cd44378f521f4418787de87570ac42928527081a23b43f287d10fbe1f7405a8189133620c413f43a38562071c075874d0eaa1d2c25a80b513ae10341a2802310c607043a780c5000e101448e43598fe20d643d843a1895e120a120c56104810e7e18787ee873b12e4204854480470d1401142418ace0ac429c85370a46149c3f287f706f2255c3fc8241120e0e7c13f839d0b8e1ecc2c0880b068a12e43f984af11f225b4242439f816a1f6a1cec2b10a4e09fc2db84d486f7234c24243798fda10243f2437392ae1fe21acc30f0fb10c861d5854486070cbc45b430189821fd216bc6230a410b0e13c85ea85830cfc1ed42bb834e2552100c15d06210446088855d0f9d044615d877305821efc08886b9082a0802088c7cb07460e7408882bb0ee6145c25f87a5096a1f1c16087bf05861eec19f84c10df21f0c28d82570e26061c238849f008e10044b887b685870e7c1d085aa8583157c3e742bb82221f2c1ce83a30576130428b42bb85761f3a15ec32f0776112c19f899d07b50aee37c8731057615b43df42bb8f960e8c1ce81110a2e12fc3d287c307421edc18786b9082a11b4233815f0c750a9e0c182828523012c2c585788513069c0cb422f84da1db2100c169127104463e1837b06e6044427a4129854623da088c22f0f960e7c1bc83a30c92080408881290f8d0446269811084a7062415181d082231cc41bc837b073a0dcc1d185610ee6095c28e84bf0f4a044416e8573116a2752088c11113a9091e151892c84030de432484d304020b1c1ce83a30abe1efc28e84b5097e1f1c3d287310223151c1ce83a112d2062431286590aaa1584214877308d6051408887b706421ae2117c7cb0df208bc12984c1121908de1708312845f0dec1b984f483e30a8c48b4129896a1252088c37906f60dcc0b4815d0f7e10dc2b940e58312223c4b440c185c626a442c8512812f104c204834680db0304172800d03e201b404b8111060604a4072420f826603c2094c24709e60832072c111012e0ddc07285030e8a0bdc0944111812e0ddc172800d03e201b408882bb041a13cc281812910b2058418d412983e20b94036800d0576081c0ba82368223025c07282e5001a07c4036822f05120a442cd82a7032221f4107811102510a9e072822f0ac21bba148c1f11216083427989e6851308bc04b80e505ca00340f8806d0582044443e8289041a13cc4f64289848e279a117c2e5051208bc2d3428993ea025c07282e503e201b410684f30ca108be4fa81c7012e0b940f8806d04720a2410784d309e61fc43bf87f50eaa08bc49f88f6851308e417589f502f6073415e8290812f0b94006887f03e201b400985a705860444144820d09a2091c11380970a0d0a463fa87550fe227bc39e4097851207c417282c30222025c153428993ea0a24006887f002613c426982e500da07c4161811110fa169c17587f10efe1c1415d89e905ee081c25087f50eaa05ec238873d09060a8c4bc42898ac20392117c2ad0e7907fe3f781890e75065e148852705110306072856113d20af44fa877e812f07c404b81bd02f207fc254409783e20b944f4890901ca21fc0368197012e0514180822f068e06f445980c0845f07c403682e5041a21fc0de8909032e08bc24e40c181821dd42b587d8818324240f881bd02f205ec17d80c105ae15744f842d78ef61b043d682d706410c06172887f03e206f4484806d032e1d84106409785ca21fc0f8806d1212065c072809705f7157439e409792120b9443f81f100da083404b89470026133c0de819701ca27a406089f50fe20bec3ec40c18dde15ac382409785ca0034003887f03e206f4484806d032e0834181800f025603044fb830100fe08bc4c8849d053a037407c834706b2025a4fbc1bd053127a60f882e5001a0aec45a800d03e20b9403682bb10fe0394484819713d1170e2e180f093eb15740724761897208bc24b44a985ca00340f8806d01ca083415d82bd0e890f7e29c873485f7264424e84b9068e1ec4459830f0d890a9e0f8806d05ca083400684a90b4d07363b08727054e1c8a072c2bd05ca07c4036800f13ee1f6c3f981cd1216081c38381750e7e27d417d83f30eae14ec269833b0eae1b1c07280b5061e23943d985c10b8e183c40589690fee12e425e84990fca0cf41fd83de839b) (ReplayFast.packedGroup 6 0x2d42b283fb11da1ecc407c3bb1186180c1d6c33f0c1e240c1d64321898223b4190438784ca0bb41c381aa8837201c20d438784ca02d41fd80cf11ba052c2e78807070d1f3e13287908f970fe4461438989ca1d9447687610ac20e2436387070c8a1eca3b0c5610e7d159622c837912ae1f921c4c4e50eca23b42b084e50eca1c1c39f87b3082a255c3f289d3096a1fcc3b087f68567014449042af86120e2407582b3055e1ba4071856513891d962b089f2871315942b084e50d8e10542a2838909821fe20e6c765039a1ba21d6c62d11c20eb21c4c73f055a1c1a18fc31f06461232160c3bb07f20b021b2c4a3118d0c9623884a512cd0c76191831d090e1e4a02dc389064a016c04783648a9706343f34335866a0f5a29ac4bb0372077a1c3c52b0a96106a1c1c383070e12220d9c4bb0365080e19f84a308e215ec4de862f040506be238853482db05b40d742bf81760cdc43882be8f8f02ec19b82bf10620f5a15fc0bb057d1f0e0558996836706cc24c42438486267a3dfc79f0a8e262a3ccc0ab0f3116b620185ac86d7069c4a94029871200a41b547a583161e923ddc1a704b51ede05c880885870b0c1a147a5866e12123cac71b065e1c423b9c4c110cd051e260814703c5041e01a81068edb158c3714761831222023a2c60d11911cc623884a5134d14d62f885348e57158c3ec47138ac6005237ec0bf017a192a027c04f017e056c081815100fd056e029815b0205004e4a18013052d159e238832f11e21212272c56709c91be6197899c8457157c3d941778ffa201c4264123845605da08cc1190276048a376c435017224c235cc44b13651ace1cb895a805f00bc01984e30d1516b61978623100e062424285ad124611cc23a89608b5b0cbc31188070b5a2302328c9e512d515ae0c4832f137d123e247877909cb15843f6448f8ace157c3c04131817a02fc318409d826202721efc5390f51021e00383de80930d4c043804888ab013c0ee439d8e420b9c372435b874a0d42032c4e500ca07f20e1c1b9091e078a011c16502aa01fa003c0070046070c328867b02be104406e85450c3a0a6c467856d13720d220e1c02303860d6c204841113910d6e0e18545096a0d6c20e839d0a761d521cec55d06df14ec3ab435b80461b142ae86c68387008c0e1835b073a10542af836e873b151425a839d0a721f8a1cec55d06b50dbe29c87dc86b714e43f24339820a042c06d805300fd06f60de8498864f0c9c1fb84030f510c9e3e883fd0f4d055e02a815b0215001e00381570a760e720afc5370a761d4a0abc53b0e85001e003802302ae1abc29b85390efa0c9c3bb415786720d6c20a815f01ba0c9c30e88b3119e06d41a4815712490c9e0dc88b282bf105445c867b097606e424d896b02be00ec1a383270532115402c823500fe2194085850509a2009c1bb832506dd0d6e19c80230386102447d86c70ad61b1219cc02306720d6c20880dd07de1514254c4bb098a0d221adc0230ace1afa19cc67b0976070c25489e5106d001e0038339082a15141ad85370a721df420e877686b7001c19c84150a8a105429b853906b619ec3fb88cf0ad60d24249c8ed0fe90d6e25a835b083b22cc24988ce86bf0d24467435b8fc615ac3f2433980460ce20e1c5390d79001e35c80070dda1be435940078cf6104406e854507de00ec1a488b305360d6c1af82310386050c0078007083a01fa37cc6ed0a7215843f246ed88220374459854509260fba35cc0230d7e159c35746b38a721dda33dc5370a721f82328c5370d850c9e24e8327092d17d63ed82cf0ebd066e0cd803907e504564068486802304540084013836a01fa008c0110012004c325451786ca147c28b803b0be9192601b803b07dd19164c987f28c770b9c38a41db83b6166a313c84310ae0c0e20383028bab246449b86e6822317541f440c182220302036c11100d9179608889268b6f0444488448f8222123a289c1110a25066e088819a81bf044406f45ab822219122d3c1111095076e08881da824f0444093459b822225f2138c11104e1051e08881468b1704444c1400982220022008c111002115e6088862680270444009457382221caa2b6c111123d149e088859a8a4b044448a4523822221ca283c11110a511e6088889a82af04440ab4423822220921f6c11110b101fe088807e8257050c09f83ec8233048c095842302310c163ab85410fc9015e1da846e804714ec01187570a76008c02b85390e9a10244e3402380ae14e429b80230fc210243f480978abe1fda011c057004614e41828409012e25ac37e43058222015c0758305097606e441b84970c3a0a6422a867b1299015e011853b0a6e015c3a984a90dd50e762b0875680af008c29b85250a46015c38187d70fde0e7447d87f50fee13744ef85450f5e127c2038478873b14dc01180570e060e74281c3010a890e7629b80570ac61fa202bc4a900ae008c23b8704860b008c37f82518abe1c1a02bc0eb0a72008c02b8251073a0c1426ac4bb06411346047809503c50c1628585250a461bec37a87070e02101c18286b308f30c0c197847884a30944254c4bb0a89094601185630dfd015e08886fd12d612ec0dc832d00760d1c3ca888705321154002823500fe1bb402b819904a2078a250c5a301e506fe2e3858103a1008e29b8023037e)) (q (ReplayFast.packedGroup 6 0x8c07e885086c3103c487435386360c5412a83ec86870f5c19787ee8587099c167827a852720c4482424d85c609fc0b0812707da093213fc315063609841f641c984ba13042a289c1062609fc09b83ed00fe08c411a81470a3a0d840e4427f80ee01d404589cd028d08361d980770986147448085fa84030b8c17b820083df049c17281ef023e08320e9c14913b1068e1a183eb0bce068c0e9425b90e21e32126c24d0625087618d831505fe16da0f0c1010127222c04940d18c220fd4003802f041e150c20a83470bde18bc3d587dd077603443f4825b09460cfc2b3819d06a605ec01e81e081a30fd41dd83cf0c0e1964304880b0c1a172c30184150d22001c2a186610b9e194424a84990e9e13dc119819d04ca08743f5848f004609744e083190a8e0b1c17582590aaa156c149847d08f6139c22680d1050202ec3dd421d879e181c32c860910161eac34884dd027a214c2948555139e0b1c011864e82db10541fa88070abe1f4c46887dc827b1374256848081930f741ed80c9058503c61dd83f90ad501c6239847110c50136212813c8033033c05a8265000e180c30688150c1e172c2c28205051e138c13f80f301e204bc10e86530032020c0268071067e16c40b6466b800e099c4c245bd830608fc14085bd03f918ee06b83ee869f0d3c398444386360c4c0b283ec830b10dc3ec87d5030a1cca1bdc01f10650d564a18545053603f406c84790631061637d83c30f4e06143a582a304ca0dec25a87d7069209dc1aa80c50fa210441f7437b93a60dea1aac33f06a90f0e25f886c830b1bec3d387db0a8e061438a82db0abe1f4c20a84770fae11c41e1842907810f0e0b4861d13a6105444e83c30a2a15b418c43c38abe1f4c1da889c830b1f6c12b83c3088605740c244438abe1f4c20a8169113a0c6446583b50ad90f0e12b835f12560c6c18c82e705fa0bfc2218841082a0ed447543c190ce0d3e274886881df188c2bd884f01dd09be151834e81df0f0c1e0826f01de195a21bc7d911720dee3e982d58abe1f6a157c4e90c75072628c80930a3a0c6449d83b681a70a3c145813301a505b60e4816c85530eec26e8007065e23341fc86210c5618a42d482590b96182c21c842d08e611d414087c312bd0736238832f09620dec45440438efe0734260854510b61dfc0e684c10a8a0fd43bb84370ede0d1c393800705521abc021896b0eea1dec3be80b5101d0aa63bf81cd098219ac2a240438eee1c9c3a184370ede1dfc0e684c10a8a03ac1548775083202d422c877b055e0b5402144378efe23b424741cd910e1dc43be86ef0efe1dbc21b877b0e4e07340c487770eea0c3c44086ae886f150c21b488f8956096c47f81d0886f10dc37748878dde1dfc25f84368ee31bbc3bf84b5086d07362388775065e1bbc2588727000e0c3c0c486af090a0d7c208862b0e8607340d3877090ff05ec0c6884503c91dc613285cb0bae16e4471828f1132074221bc4370e4d0ea61d489ae886f1dc42a284370eee216e204848e886f1dbc2a2885b082a1abc21b877490b7151433583d908311dc642d85448ab3156412c467d89620cbc1c9404384ca001c1978407016a19f43b883bb0f96033c30286030c1a010c40a8585040a0a3c078812f043a053a40bc00708e2129440b896890b7104c247434f91ca171c405858109620624238897311520d3c24245e190b60a02157c415082610242f0876f055e1dda1afc4110a8a12d41af487d8306099415181a712662292439c2f912511da6133818d059609ea172c2e5024e07bc4f145e181c61da227ac0af0bc10df61ba837d09e921c642b87ca90cf12c44d34107806e041a10dc1670046123a0eac18903a90026278800882e3132c0b8821b00012196274818d1069170e2e1880889f7063c27d4863864617e42f4c0c90bd20d0c271475d815e1d722fdc3b30bf521663f387ab061e1bfa429c7190f561f9c41bc18d11990cd621883348e83099413387409033152440c435591620d544ac459f86ca1ec21e8c3bd07a10e6619789b10605083e1cc8836805b0fec1ec802f0b3e00b2097c12f041d21363e5897f0581212e05a87cf07f6170e06785c2906f0e5c4d987b8904b11242ce47bb864612120bfc7bb064612140bf84809033099c45e881a8f7710b44c747658016000c32347618a62121a2b0c7e70fa60c3c39b44eb91b60a0a26dc4eb09b617fa0a5c761000e052c2b046ed833a20541c346b984ce03b2359c82304d6091a2b0c5610fb519ae20a848e806300cc018849086bf12fc1af465789ce12022d6c7e501ba1b1a2c8c26b11c9159e251856686d714fc1b543f787ee1bb229cc3f70a71080e29e82028aeb12c42d6447f800e11fa2a0c54112950c8e1918574883b104420e4565800e19aa027c003009d0dae252836a8a7314e435c44e58a821eea094c18902510aee29b82ba84ef12ac13b43658a7a0d9220dc00710310b0629e82c087d700cc359425b8a7a096a1c4c1650b210e1e00386568643102c1f542ed8a5e0f52157c3f9101220c4461414b829615843f9414b89ca0e243b288b9055e11642b086c70aca0eec1fd873f016a20943fb83210eae0bb41328387019e23740d5894b0296173c239841a904b13941c4873f0aca0eec45c86c7055e116423888250eae0bb413283871295209645c86c70e7e) (q (ReplayFast.packedGroup 6 0x70a060c00301810a9e00185b684e3000c289426b800616aa0ffc0030b4d049e00181268223000c2cd4097800609c203fc0030b1501ee001857880f3000c2b94073800615b202dc0030a4d00ee00185228073000c23c403780060fb201ac00300fd00ae16c82a6801b04441f7400b887a02e416e800b05021724400860b0cb223a42aa400b8a5a14cc3264003801a000c0058321001a002c0018035082a191c039807b00f22104209837f081218c41dd83f503fe1a14015863f054a00641818614806b00d41a18096806b0034001800b00760034001800b04d600e400a88ed06fe00dc01a885f0c8e177c0ff883b08ed00ee3248630807300340058003006e00d4135885f0c8e177c01c837f00f601e403986150c7e0c3c420403984d600dc01a885f0006003400585df007200ec30a83010752016a04bc0970d390e7e245839e8393122c0e4420d89160832028c8a100a111de23b8050893714d402841b38366014224cc8d500a1057e245815e892f122c33d441d883a01420dec1bd00a1070e0e180508247122c09143f187e2014224ac4d500a1124e24589ea88f72784028446789360142212c95100a107060e0805084e309c4028442393320142207c94500a1102e25b805087d712f402841b7836e01421a2c34500a10f762808050837306e402843d18916131a1e6c4bb00a10ea625c8050838b122c0e24391893a01421c7c49700a10e3624c805086d31254028434b89160d2a1b3c48b0a110d26245834886171fec0284107896a014201cc30b0d06041c0ff868500560034001800b00720fd420a84090eca18dc1e8868c868719241d4868c807301e41ba810700720e341c884670c92115a185c10700720e341c7803b006a104c1b3410780720e341c7803b006a0034001800b0c96041c3418369097e0f72083c07b00f201cc420810706161a7404b866f0d2a0c3c33b430b801a000c005864b0ad21a82083c00d0006002c3258669079a19bc31b810708221a341f5868307760f7420183430072134c27986a10d2a19cc219832f030e0c2c1e741078cd2000c005826b006a00dc084810702ba030a1f5c039071a0e3c01d8035082e0d9a1e6c0970d3a0f3413543218c96157c350403980720034001800b0c960c841eec5630d3900e601c84090c9100e601c866f06421a7434681ff0d0a00ac0068003001618dc1d483f508261054341876507a319dc15280b500321f2c34a43a9801a002c0018637006a00dc0a5867f10be277c2a287650d0612ec0288695094e02d433b403986421a741bb807b007600e428283a9093a1a621e6c035001a000c01b800b10be158c32543a98d2a0c060ff81a7139618bc31186a10a1a19da04bc00d0006002c18080968687127c01d80390956126434c432180e601ec03c8841007600e41908699096a1262190c14b0cfe122c1a186830cee0ea405280b5064219a21d4c3010cde07fc137869486870ddc25f83a88643052c33f83010cde07fc005800d000614ec01a803710be041c32583f508221a3419f85390df21a52180c4c1007200d441f42c5885a0f42154c0470cbd07ce16282e103e509ae006800b0006025a0ffc61d0cf1025e0a5864280a3014438e80970fd20d0c0a5877d0d32105421282e70fee1b840ff843d0fad07fe3f7873b02961df4028871d0d32025c3f48343082a1094170876704ce1fdc17386e1058e274c24f816907ba142c47d83c304ae1c0c3d7831903fe0bac0c280b9065e241402bc5e10b9214bc30583d480a31fdc1a180970fd2014420587ef0e760c843eb80b90dc202940a5877d02d2001c34c82db07ba041447d824d06be031438187670ea61d0417982a3104609ac14640518e761fbc0c683210fae02e437080a503ea025c3f4834302961df40b487e10fee0b6c274842313a60414085849f0bca0b8c3b382670a920aa438180510ea60a8c41183b30b8e0f344a440518fae1fbc39d818d0fc21fdc16d814b0efa0c8405c86e10686029421180970fd205a4082810b0bca0b8c3b382670a920aa44e9849f0d32014406c87af098e11e41fc89c3110a10a402b856c85530d0c04b87e913a6127c39d87c50f2e1a5c1f5830105521eba190c7d70fee103c1a1814b0efa025c3f484150e761fbc0b4869911f60f0c38183490f5e0cbc23d87cb0fc20d7c190875308f20fbc3fb82a30632031416d82eb0ac911ee1a180970fd2274c3f781f50e76182440588af09d21fda212c169062a0c6c4e9824f0af209540a1813f08da217c1b1837a88470d0c04b84150fd10fae43d8342876713a42bf88f310550e7e11a850886870fac36180970fd21cec34c87f7073e1c0c0a5877d13be1ebc1d9847b0dc21f5c212843d0ece0d0c30686070b9619643c887cf114e14b43a9855505ee18cc3f7842309ba0634422831888f70e7c381814b0efa1a6406087670fae10963fb839f0e061b0c1f5814b0efa0ecc04b87e913be1ebc39d80b5087e17242e3860b10161fbc19783030f9614bc3f0813d0812140a1a1c4070e7602d41a143b38e761a6416e82cf0dc203043b3439f873e025c3f483b309250e7e3eb87af0e760e7c361440f8aba1fd21f5c6c30e760ac438180e307bb1fd41d9c55d0fed055e02c80dd06c2214401140518d3205740ab810b020a15b402880d501b2187c03f81bb0531090e0c9824281fb) (ReplayFast.packedGroup 6 0x1ae02e80e30eb101a639b87d307ea02e43f6843d0fce01a42a285290a56131426087ab0fd60cbc1ea8857027901a63f68545079a131426087ab0fce1fac197847109ba04f42d2884680bb1f9c39b875900ba1b743f680690ec60b4c2a4807103ea1e3c347806b0e9e09b417984c10a8a0fd43e98203087a1edc1df87c70b82200440a85d90cb20e1c15b8171108d01ae39b87ed00ba1b743e9843d0eb201a43b180070172206c26084670b921514238860b07ea20641eb83bb065e1e743ee40698e6e01a40a5877900e20b84127896280d301a43f6805d0dba0b74003814b0ef201c4170824f0e9e099403586bf015a20242e0881500da01d4045831305d60a2c0ce81470eb101b60a5877900e20b841278037062501ae0a58779004601c40a5877905c221ca034c14b0ef201c4170864e80bb01c40a58779049e0b9c02e8763063601c403682e7024e0b94089811f0486192a008c07105ce07bc17284f309e2004202ec07102961de4173827102961de403882e703fe1d3c136824f0fda0bac39b800700ba05ec16185c1102a0a2c0ce831b024e08d436b81c908f5017605f814b0ef201c417380a3049e081c03580690636049c11881df03ba131402e40bf82961de403882e7049e08b4093831a814701c40a5877905ce093c19d4093800a02fc035811880e31cdc03880930e9e1c641a987eb0a961f4c3f687e709d20d7c3ee83c30f560fe400586dd07760cbc16d80070f7a1a3c2a3848f049a1d8c1338091092a1bfc2588393138618843158629085a10e433585cb0c1602144ed409188e2225441a40718e32024c3ac874f0d7e06cc051854b0fda0b6c00387bd0f1e1a3c3f384e903c20d3420687d30fba02d40a5800b01220eec3bc86dd0b821724126860f0c161d8c16288490aee19ac19b807083c31fb43f384e90a961afc16d87ab096a1bfc07184950fa626b441a41b387ea028e2a284c1097e12d437f40938e32028c3ac87ed05b6078437f81f10b8e202c2478093020e1cc43f340938fda0b6c0f086ff0546024c13285450fa60fd420887dd0776080c0d986dc840702e421e88fc83c3024c17584c110f6151410182a10ef209742c388a30632078401a42038126130419887dd0a8a1f4c1dd83f504ca1fb416d824b11fa10f4101424b8fa602e4101c6dd091e06ce17981a3849a1d8a097c19d0719024e3f382650d7e0a943f688290b8e202c16d82eb09d2063404986ff0e62200432c85c90b4617043078815050a1f4c2b0814b10b21de409782f30a8e1d8c42385570dba167417187dd0846092c006412f816a0a9413280070f1e1a3c1fa840d025e1f7406783bb09c6170c1b682bf0106068a049c2a50fda052c260877904ba151418c83f5028a1f4c42580b500161f7427586dd081a00f4049812681471c64146875905461bfc15286bf0a1610dc3f382a10ef20a9435f83c305461bfc260854b06621f741dd854507ea1eac1a3825d04ca0a143f684e900161b740ae80c106321d8c2a482030366102c37e8307027e04ec02780a30c950a360a5871904ca124c24585c710161fb43bc87e709d2063425b828d13a220d43f587ab0982151443d840d0d7e08143ee428d8fce06343f684e904ca001c14683870916171c40585c90c16067406283cd093a1afc10287dd07d61f4c1cc87aa896f1fb438c84930fce13a4132848b0b8e202c37f87310aba1d64083840f10da061433e87aa881f099435f82050fba103c25ac5610f5512762a289e50719122e3f682db0915124e3f6871905b609942e787fd0917209c3f3447981b20dea221c32f0c81106e2bf828087db0fd420889310fb906be1dd81af09c90f2e21e834e86a7142c3ac4341887a270a195c15500710c2e011810885af099c166827a852306e4185829d007a1d2203fc07f06260bf401142538932085e0298072842b01cc18c41f98cd618842904133859a0a02069c3f90776153c13380070b82172430782590c160b041e78799089a0caa055c2d70c5d024635f88a70562039c37f40858f8602ec191404b85ee258c18a8225026a024401a4045927e1c143e4869b0926011418780ca808b1c142498471054624fc3e4869b008a238c13785c10b8e20542c0880b0f4a0882022c705092624fc3e4869b0156011402588230b8208542e34045834e11c41518265000e09dc19781cd090a0114310862b102a18b42dc824709ca22ac09982170b2e034a025c0bb0e0a069c24984710546099449f80070f921a6c1488581101617c44558253044225a424283cb06d607e404285cf09920e142bd804b0aa216242f184ee852302ec382849308e2099449f80070f921a6c2e98247044216cc2da862d0c460dac1e585588443069c1518265000e0a3c12381331156094c10b8085052108563828815048e18b41b58221034e0a8c1328007051e04cc2498471127e1f2434d879b0b02202c455825312d212141e58085070a153412c40cb834e11c41518265000e02d420d88e312e624d406780cb0b82171c1a0862d0b0217ac10a8253008215f21a1c3390642055403d421d830a1b12001c0030439055e001815681fb000c07e433980060d4a0edc00303b50936001824c84ff000c13f41c9800607220f7c00303dd086e001821a85cb000c17243218006110a0a3c003028d008e00180228603000c19c41c38006))))) (q (q (q (ReplayFast.packedGroup 6 0x209c406886481df1e9c126875f0a9e1ccc13384c10a8a1a1c0a484a308e2001c19f81a3021e173c2e981a901de17c427e41c98e661b4406686fb09821514071825d0d761f6c0ea874b0cb6072428e851f099e0d9a0eac7db05ba1594067814982921f420e4c4c10a8a09740a4816d022703ec08982148293157c04940cd8d761ccc00382b10faa1f6c0c484a50a8e0a2c3d38349008e07243a581490db21b4416e855f019a0a0c3e885c10b8e024c32e858110160fa40e881d512d211240ce823909a6156c14c84f700e603ec28d41498fb6151c39982b1049a1d7c2fa826702920abc072428b8fb6086e25f854503ef157c05141db85ce076a0e4c2b10436091a0a4c267008e0ac4003818903921d2c0ed8715059620b407285c10b8e17642c082b703ee1e12066c04709561ccc1588787067e10043ea818908e225bc141888f09d60ccc2e481a50342052406684a08393069c13682ab039220f414543538a92207a1a2c6bb0687038c15886fa866308b401a4327817e1512191c2e106720c4c0ac803685e3028c049834680971dd41f9804b10e90bbe03a8478840b037408c810900aa01cc45f41b382b205441024083800e099c13e85c1102a0bc422e88dd03660db41778083029d0c5e13382cd01720a042e4860b07ee158c3f1408586ce146a02ec05d0109088602e822081970174065401980ba0062077c05d01dd05fe02e817e85cb017426d42d380ba2012161c05d0645027602e809c819b017406640c780ba031a0a7c05d029d067e02e819e855b017427642a980ba2632150c05d06e10a7602e856e852701742fb428d80ba17fa125c05d0af9090e02e85f8843720f40e44217845e0a3c4a786ac80fb01f43c4420f82961c3a103c1510069017602e872e840b00d401c83dd0a39080e29e83ac819712940654019854a0062100c183076507be15285c283c301742ba41df85ba080a0e4c4ab05510706270883683670a9442541a3854a08120c9c2a50f9d05c603b821a82db116420c416b88b20eda008c46d002105a6235801082cf11a4008416388de00420adc167002105660b5801082a30564008413d88a2004208fc441002104660b480108227119400840fb876a0042078c4610021037e1d8801081a70ebc00840d188a6004205fc4150021024e204801080ff058c008406b87521034049405d80fe1adc03586f70f8201742a287b50f9a0c3c2af87a30147104c008405d80d61bdc02e87c100fe1adc1d487a3061e1ed203fc7cd00ba15743e4810713a6157c008406b8f9a01741e6800700d61adc3e0854507ea1ed405a855f0022104c20487a30f72083c4bf87ca80d71f0402e87b5079a001c43d854506621e8c1fa8415065e083c0088611086605b202ec06b0dee02fc3e084a5031211c4003805d0c5e188c242807f13a61ed43e6832f01461e8a035c07f0f82001c03587c90aba1f32035c8b9002213041e183310f460c9c03587b480ff01fc05fc0110abe1f32051c39b072e12fc3e487c109ba205a03fc6b70f9a001c3da87c100fe1bdc4ef87a3080e01aa03fc39b072e0c3c40b87a309ba23b43e44071818203b2035c39b072e0e5423884a3065e164a02ec39707361232009c2e1068500463ac801100d6123c36e807103ea095c4d1833a802301ac36e87d300ba004c03881f50fda1afc0a58779134601fc0088763020e028c39b81db028a049c16788590e9e0f7442584250fb90046038814b0ef2095c03586dd0022028e03f807103ea01ac3e986bf02961de44d1825700ba004c37f81110e6e0c5c3a780b505d61f9c2c8840e80ff01c40fa806b0fa61afc0a5877913461b7439b81db016a1d3c0d1873700261bfc0d3805d0fda206c2e08815045d01ae035873680db06842f384de80d71f4c03586bf00fe01b2049c345001f0704007800c80ff004c25f885880db1f4c03586bf0fa602e43f682dd00ba004c37f87e710b2062414185450b921034305875d0fb901ae02e87ed05ba01ac3a787b70b92182c05c843d00261bfc1f683c30a8a1eac083826f0fcd01ae05c87ed05ba017400986ff07860d7c3d587dd01e21f9a02ec0130dfe01c40fa87ed0e6e0a8c15882ad0e9e1afc3bc805d0eb21f9c1e1807f06be06243e987ab13460b843ee80b90ec60a4c3e5406991e6106a02ec0130dfe1cdc151874f055a1de415886bf00e201ec06c82ff0535004e03580690dba017403881f50e6e01b4009874f05421de444689a30635004e24780690dba01c4051801300da07d44d1815d04020c4404980730c9606c442a401381aa02f40ad803500260bf424740a380da01a436e807103ea054424789a310f101b6038824f091d01a6247806d00d601c412780690046022c42881910326035432540698fda1cdc08d806d08ce01ac03887bd0d1e01e43b1806902f606440c9864b01aa214414e829b01be075c175855d071204240c280a5082e104421e89050f56034c3ee406980e201b403580690fd613041aa82170ee501a63f38071049e01a43e9408b804606d407d885080db01ac3f6873700da0f343e9843d01721f9c43d854506621eac1f6832f100e0342034c73701721fb421e82dd00d601a426e800b02f6224c3d5832f095a0f5c2d486090a52202c09e406d8e9e1f9c39b82650fda01ac034854710f61eac3ac84c106621f4c3ee80b90885) (ReplayFast.packedGroup 6 0x5c00d81d0837f01fc18d4151862a0544189415b8232105c102831506360bfc039809502b6237c0b1415182a200e20dec38507020d5a0d6c48d0922087c0d641b189f6090a0c8c7210abe06420d4c2c705a2258c076419183221c820ccc019060506462ae871f03321c5c04985450e2e024c47d86e7097e1c4438d81910e2a0c3c38441998e3e083c0c8867103321b9c12e84c10a8a02c41fa87110e2a0eec0d481b1092a1c243858795003222da0d8c20f0a8a1c541fa81910a7a0cfc27188c5018a1c2c14d8113028d06a61078715032203ac07186170c22172c403875d0d9601fc06089c10e1a0b1c21f89a083331c6c384871f032206a425f8198835306442a280a303331c5418787108323066435381910e42068e2af80be83231c7c38a86a703221b9c38485d508ee1a9c38d81a30e16151438482a30e3612fc388826f04ee22640e641a386be1c5c2a283c3020e220438841918322130438f81998aba1c820c8c3270abe1c820bac2c7059e0c4417b80ec82af055c103831882cb0b2c0c685e082af056418c41478a3a147c267839e82670df422b413186320c4c03f82e882430fec27489748207157439f40ff865a066207ec3f7017221aa045c10b011e058a02cc16b0a3500a603980fb02c5009e17f829e8007000c01481bf0f4e009c06e841110a20c2a013c02900061eb401480030f520eec396808b035211c4013805906fe05d40c8886107e61c4407f875b03f21ec202cc1a908e20eec01480030e5a0354428887501fa008c3ad80bd021219ac36a80bf0c060fda013c0290006022c01380fd01fe01643d840ff81b2051c260829506a9016601480030aba1eca014c08b035201640ab84c5082e0d2c01440fd90a2008c081403b84ce04ca001c00301ba21440d1802303b9000e09880d9000603f407f81650352125c05f83f5018a022c0bd812100761cac19f84e312ca0a1a0b2c2a7028e0a5418c4121800606c405f403b8ac61fc2001c1bf0006059401d4003800623ec08580a5026206a40758563037a112c3f14003821604c406c82a703860a540f184c10116009c052813101aa06a40758003018604840b38449037b06d40de855d0fc621343ec41bd8b5a21343ed41b584821fc2098c8510046068c08483f5034604c405f41a38116075c0298073052d04c642880230352040c052813104ba130402581e3033a068c0d8c55f0fc9068e1b281718abe1fca098c72b10ea03b443081a90116009c0b8876d086a125c0528131067e112c4d24171817a1c4a098c08b02f60c5c39a408b8352022c0d1819d036205c40e48109020602940da81d503b2079409887d10db602fc0de87df07c218ba0f2c171011607240eec4110211076620b882083ab072412e84c103c906d60458171039204240da80be8393068c045805303b208520dac87b0ac605c40d1819d0116000c0d481b505d601cc18680530712079405284c1030a167c3f841b5853605c60d181b502e1068e045800303460a9c186829e82e3036414a88a30069022e0b8808a83870c6410c82a6837f014c01dc073007506f63f189cb0fbd06de46486e48353094c1e681c28347077404580530429056e0ad80df002105c61248022829301cc08c80bf06320bbc01a8225053104de08c8318826b06e41f940b7816e0cdc17687a4821f01cc497826a81df0d8406e81710a0d034e0db886e819b05440688010818f097c10640b1898a029e051854481430a9c18c4089842208240448137066101460a881590069012e3998007018e041c2a287d50fb60fd416a832701460bc404986bb068a1e9c028838d06d21f440ce8233014e1b6436880b10ebe012c3a5826503aa033c2e680ef008e1bea025c30905ee21d402581bd014207ca058c6d90da21aec00382b504ce206c2e085c7102a160410b874b08ce1bec023818909620742053c0c7020e151416a82f106d213dc1c6819d01261f443998327068a1aec05187db0a8e1f5400386870f0e046c126875f0bea099c066874b05e608bc06785cf0ba215943fe85db0cc6029c058827b0572156c0c0844f083d03363d387d5092a076c37d87150baa011c25881bf0ed1031e28580c7030a0bac06980c70a160614087874b05e61d7c009871507861e9c06686fb09561ccc11c887d0fb5043e063850b030a0bac08786f30071043e063850b030a0bac069c31905aa0462066c50b030a0bac1e1825d0982228c2c383190a8a0c9c01a8101111614640b5851c818f1ccc35d8343019a0bac35d873301de1bec069874b05e60bd43af824d0db21b44063871504ae08da063c1a704ca001c3c3802b0b82171c40a8581051e031c06787a707461f42069c0cd01de1bec39987d501a61b64126875f04ce076c38a82cb01ca13a43ed40d38faa11c406680ef0df61294399818905d61b4416a87db05ba0a0c2e3880b12d2121439884d306521c5412b831902a2043c3d384bf0146034c28b410f819a0bac07786fb0fb61f5439986d103120b7414185c70b02129435d8047132a0742077c2eb0e6609742608313063215140a280ef0e960a6c09a82990fb606d401a855f02b103be1fa82c70d760bcc3af82e30db21f6c36881ef0291033606686fb01de13042a282d5014503be06686fb01c61aec39987a703921b64126875f04ce1f543ed85f501de1d2c0ff82e70e2a)) (q (ReplayFast.packedGroup 6 0xfbc16e80db0bc20a9c0bd818d06360c640c882e1060e195411884550029015e132849f01720f341d48705127e1ec43fc88e5065e0b7421e8056801f1c143f880b90ff20b7421e800f017e151403c87b107a21f2c20e87e280f302fc2a28119040a0ea43f184710776151c1a7847f0322099c03c80ec801f23241fb87b1001e1f8a084c24f0abe0c8a081c6070cb2180c0c0818f000e1524133884704b2135c27381ac81ff0ac401540fd89d21fe2055c0ab1395027e084809f0215005e0d3836b031218d42e585d70b72239400b822081ef008c18c40f58b320f6a077c0730625039e29783c5077e0ef40d885e081bb099c0b240cf80961f62066c14b0085031e17582f306260b8407640bb8ae21ecc44f844b07b20d1c05983050eae097447d840b0e7e1fcc1b482650fb605b427b802306360c6416382eb017619842ad854f01da077406081910dca063407e40bb865e0eec059875704ca0ff41ec83050d3e201c3e588c9079e07643e180bb0dca10c416180c10b1e15ea038c44b00e21ecc059875707b203ac2ce816d0c2623ec2a285f10fe61fe446c83cc80e30f6405983050eae131443d85450d8e039c1fa80cf0fb6112c44b86170b0a175c27a888900e21b92059c0c700061b1c05986e5007e1f6a063c0b308ce1b9400186c7001202b406687f90a8a09743f987db08e2031c22580a302261ecc28f84a31311031e00186c70166119c29e86e5001202b406687f901c615141fa87db07761fcc42687b3018e02c4039814d0536031440840cd81661b9400186c7001202b423387f30fb6129c3d98563016102ce0ff800902360e74059819b01da000c3638267058e14f43f9854f031a11c43ed83bb016a220c2ca40b380060f641e681b903fe0b9c059849b06ba03fa059c30d093102a613382cd117500f62e5858511c600f407b409b8c8a1cfa042c51d0a3205ac2688077011e020643b81c480ab02fc084837b00220d8c2a2400f81ba0a6c077805500e5003613682f31121002639f80090e5a07dc0404009801e1aa439f87390e66052c393834d08be002437481030e7a23ec260825d01c6026c1788735001a1b343ae8603102a02140eb840b071a033c0ab819d05d6065a042c60f0776101c46282030e450036399814b0e4e0024374845f02061cf447d809b0e6a0eec00780e304ba1aa4203834d0e7e1ce433a811b018201fc0df872506320b1c4d082eb09d2003439181d704061884421400d8776101c197854704da23742a081ab0b9e113440382c901521f2a004c73f05f6117c0a587270e7e1ccc066843d0d9a01fc21684390852002404d87350a86003c35487390e5219d41268725010a0c6c18c82e7001a1c8c17f811302d204cc28f408589620cbc11c825703220b442748187091218ac31485bf0c1607ec3e581e903ce02cc04240cd82961c9c004809b0e6a117c1788543001e1aa4023873909621ccc203832f0e7e151c394867502aa05042ae83a50b6a17bc39e861b067e06cc1c6819d019a08e412b81cf030e0642066c51f0636134c16385a88013003c35480470e7212c40e3814b0e4e117c39984070e7e1ca433a8545029205540a083a50b4217bc30d833d02561cd406683ef018a157439e8039020e002439184ff001a26ec07a412b8e7e0cfc09541418962101c19788070c4618e40a04155808e12c4203832f0bfa0d5c2f788070c4618e40e44149808e12c4203832f0e5219d42148439087a1b3403f8163074a0d5c2f788070c4618e40e486d302fd05060e483ce801f117c00740a9816602a421c82c2822f095c0c8400f817e003a04cc2e10321003e04c811701020d3422f80030292151424f87330e7e1ce42a3814106920f4446782610e6a04dc1fc800e82831cfc2a2812b820e0bea08bc7390e7e0bec078c14b0e4e117c2a281190e661cfc47d81070dd203c4009827f049a064416386cd0a8e0f2a078c7230a8a041c47d86e9034e14fc2388081069a0d2424f832f0e5219d4392854904da03c439a83ef018a07bc17988ef058e173c2e985db0c4615ec13a85f11122120414387a5077a0dac266816f09ce0b4a078c53f035d038603a815502820dea04cc14b0e4d020639689770101021605482d28103040c39e40098e66052c39387390e7e0d34203845f06920fa41f7854501a204f407083d10a8e00e400783190532055c0788123046606ec08b851b0c7e04c42798008801f0cbc17e807300a203ec18d8163058e10a40d485a903b6134c4018084801b0bac35480470e66101c39c84b1065e0d3439f87290cea0a14155853b001e11c41a4883b039a1cd40c5809b001a0fbc04c80c50512173c40386230385003e17586a90e721ccc39f87290cea041c040809b001e08d4118838e8137117c04940818556011c20384b1065e0d3439486750e6a0d1c1dd80cf071a18140ce80b30152065c2e788070c460f3c21c817e801f0a141758047080e12c40e3832f001e0cf430d809b010204ac01a409b8bda17bc40a88070c4618e40e4819f07a614c404d81c2835306440d489c2807b00f441741ef862a0c6c49d813f044e00d20f2c55d0dc90776170876a809316bc2f8804883b310ac1e741ad877e0ef41694049835a01242c685b083af125439140e58dea03943d641d5831a122204ec2f3013a22220e4c52f077e070e32b817e802f) (q (ReplayFast.packedGroup 6 0x1d5c0b78008803b008c00d80930a16052c00e80428047001404d86c6803b1f94059870680371fcc285814b0086012c00e801b0a16052c02180050e0e1304071825d00e21f941d187b30e7e02d401182c7007a1d5c24a810f009218ac31485cb0c1609f429983028093142c421828709a6204c43f403d865e0b1c28785cf016a1e7c2028265032617042e485c70bb2182c4058303084e260419a852b0a5e1b941ce80c1031a03b404e848680470074285814b0086006c38384c100e21f9439f80b507461ecc12e800501c610144e08313028a0124011849508161d5c093803d0e8a1b92024c0b5080a18ac314803d0c161d5c21381ff0dc9008e421828709a605ec0c68088803b0014363401b800a1b1c00d801d07461eca00ec01b0a16052c0218009010e0ac434f879f0fca1f6c1ff844b12f60eec05a8757003a1b940a680a910220eac076401d87760ac4285814b008609340ab80ed105a099c2a785c10b960afc2ca860f08e211d4064401b8e7e142c0a58043061e012a002c0050982006c142850b0296010c1e188fb04ba02fc2af801d01ee008c05d818a8047008c12e8081028e014c0b58377073e146200ec00511f602fc12e83c30982006c142801d06320404069888b0109007600288fb017e09741e184c100360a141188235010a1272002c3c300360a14285800501aa007407681710abe0dbc3d9818b0e0e1a7c3cf82f3030a0654083849d0e7e067415181e10b9e08ba012c2cf0011008637685c0803b0354002801b0a16093400980cf003a06641908261006d00761638009123205c400e86f50e0e1b2420184e90015007641185c90c16157c0db87b2800b142c06680bf00360a1408c8545020e012409b800501f624ec0088163049a10844018445073e2502002c50b017e1514024813705d6061408c831b058e01640838349093e006c1428037006a0dec11680c5000a03a41ec818b07d2013409e801d00121c0423182470aca173c05c87fd0dbe07c4037401d81da1524002826d06f6142c0c282c7050a11c407886b30dea0cbc00e810b014a178406e817b00de030c0128090803b1bd402f80f9003a008403b80918236035c048898680ef0b1c432810309d21894092865902f90016002805f013d006e285801b017e0f0c06a811911f6151424f8107009204dc18d82eb030a01dc06c800880ef006c05f83c301aa046447d8545009204dc02c831b058e041c03b80fb0022058c214842108ae0d7c3ab87510e8e1bac183854708e20f0400940d9858e01cc01b87510e8e1bac076874108e2062419782870bc2188431280b90cd619643678757079226da02cc075027e0dea024c1190072145407080108037142c066801b020e0f0c0258545082227940438369001213dc42e800306aa0bac17b80ed0092142c0cb40498a9e112c0b8822b0abe156c383869f0f3e0784330401b81d6142c0c8805901da03541e180d902be1d443a386eb0a9e11c425188fb07ea1044067874d065e0eec225833f02fe0b0442680f50036184c139804881b3000c12840d58a16033202cc50b019a217400182f700260f0c1f988750246036406a803901ee01dc119813906ea052402c4199862a0cac190419587fa0af20c8c0090322142c02580cc8323142c0c88195032f157c0c541958806001c19f85390df205c20c8c3c30455062e3f2841106e5005e252801682ff0a1c31485f30c42183c197833f11020fe41dd82c1017e0d4422d8566810302040f1416f88020eec0cc40cb8172015a019c0b512e600cc0c480ca828f051c18c416d809e1c1202ac07b028601520b4c0a312ed031e0638190826307d40984165864606420abc1db03210226044819080fb07d403e4013802606420aac339032105260fa837c822304440c8407b80f606420a0c1f5115d04ee4568190826b09140c84133849e0642095c1f504c5046e1058190821307d40ca410383ea0ba206bc4f103210246279819080f309540c8406f85ce0642020c0410c31013e0668309019e01bc362804f0dc6003c39e406f8e7a1fe43f8855f00f203b4067806f01621ec420380b5065e1fe421e82dd07ae183430485cb1016064c08487550322219409a4079819e01bc05887b1080e02d43cd869b0fe20cbc3fc80578a9210f41eb860d0c0e172c32c8057007501be06780b506121a6c3718079016203043d880ed04ce02443aa893d01ae0b2c04187e3012601bc3fc40d78612064442282e7037d024606080ed0f62033c24a81db0fe20644238832f09460372027c6c500061d5402782e301da0244179821c8123013c17180ed0ff21cf41738191058e1b14001875504ca21ec3d881a300df152400385450fe2111c24f83cd031a0cbc238809101ba0f1c1e489c2809f1b140ae80cf135209c419d852500de0924027406f8e7a057418480c113520cec43d80ed049e0a9c422813b028601bc05280db01ae1fe206dc0bf0022059c1c583b881af27743f840bd82ba02f420880d70209003e3bf800f00f3157c3fc4057820611f4423400f817202fc2a2849f00ae000c382800f0ff2183430487f1127e0b7421e85cb101601e414087b10a62257202bc7f10eaa02fc2a2849f023202e402b8471008a21ec3d8832f01b61f8c3e5884d07f20cfc30484490b5e0d6c00840db817e1514254875504ca127c08c863b0ff2) (ReplayFast.packedGroup 6 0x4cc05883cd0eae04ec18d8319018e1ecc23884f901b60b1c1ce832f0892050c05c855b006a178433286610426063c0c085dd0c4609d400688430996000201bc31503de0152013c55d00ae014c004818d017e052c3c081190a8a009c1d483cd0f661c1c19781c10c5618a42e5860b00ba1d5c04b841d006e1f9202ec8e510460294163810b0bca0412013c14b0f0202fc2a2811900ae014c004818d000e001427c85210c4218ac316865d0b96235c19e80270f660f4444080030fca1d5c1f4826508920344153831b06320b1c17582810ab602942a7830105f203b2013c0bf02961e0402b84e10012151424f84f90a42189431e86210c5a02ac0ce8119098a1c1c11f82bb0a221d5c1d2815b040a0fcc013801102c6040c08f845680af00140da40178546005a029c7db0097157401e404982c6237c008403d800a1f6201cc06f003900de1dd83f904b60f3c0528429011500be16e843d017201a2014c23f03060192011c07f00390086076818905ad007600281e50dc5006e24183a1001712b437a4005800a142c0a580430036008c1a685470016008406786c1005e00dc04988fb0a8a1a94083834908e20fbc1f48009018a03440c4827700720a1c35586250cb2007427483c1108e10a4351824d00fe00a4098401d8046002c002850b0296010c01086c1019e00bc0498545020e23ec352800903120a1c31585cb006e00740248912805f157c00d40218036157c00580050d76002c00280210d4a1af401183f9077600dc002800b0d62199c011801b0a16052c02186c100120cbc2588189005e045c02481650d46032c076402f80460cbc00d80050016199c2a3850b0296010c2748341138607543518439085a18843158629049a172c30580ed120a01743354021800a002c35e8023069a0d1c00d850b0296010c26080e304ba157c06783bb005e1a8c126807f009203b418c82eb001200f424a86c10d560e340108768807b142c0a580430016001400d855f11f6033c1dd802f0d46097403f804907ea1304011833f028e0e94360832f09d20f92017c50b0296010c005801b000a157c47d80cf006e097407184c10a8e002421e83f50172077c326826509a600f4355400b8036157c285814b0086012c00d8023001600bc004804d89d20cbc05a818d008e0c0c299852f022a239a023c18d09d2183430485cb10161d84473402f8046002c197850b0296010c02685450126101c00d8037000a045c00e80490012021c0b280b501da011c3e586030c1a183c3df85cb005e241421f805701c61a22023c68b0f16015c36d400b80160024024801d0a16052c0218117009a15140498023080e00dc00d85470fbe1b7c1dd897503be134c01e80768017142c0a58043009a151404982f10046101c01b834d00161a4c3ef8009016a014c36f824d00fe03b402f8751008e1c0412e80710929011e133804709560ac40c1882d11ea0e342e485c7033a168c2c081cb01e608f411d812d029d01de00280e309fd002e00480530a16052c021804d0a8a024c17880370046006c00286930fbe1b7c126807f01da017c3a8800b01c60ac4380400b816a101c40d85c90b8e168c2c0800b04ba0a44038c113028d002e3c98693080e1c0448c804703a2002c097405f816a0a940414053816a142c0a58043009a15140498023080e006c01b85470d261f7c3ae89750c1a006426985cb0ea200f412e80ff0e0101360118407003600dc0a5849f0982041c02687010d261e4c02380530012002e05a82b1123213ac45385c90b8e168c305858101e60b140e88041025a0694125814f05ca002a029c0230982013438080470f26127c203801b006e142c0a58043022e0074024800902ca1b7c05a82b101da10f40ef81770f2223d41a983bd0bde17040a281bd055a176418c84cb05d62242026c1070982127c0118407006e006c285814b00860cbc004830f016a1bc4336804d022e01240b286c900ae03b2026c0b508e20cbc0c684e90bc214cc31340378036142c0a58043058e00940a880ed006e056413f40238036086c00d855f0036151c3c18681000a1ad4285814b0086008c04980cf11f615143d686f5093e041c1a4847107de0fa40048553018a034405a81890072013436a843d05ba0804141857f02ca00742e485c709ae139c07685e108fe168c2c1860b01ce0cdc1df83bd03a6043416982a9034207ac0b9404d8a16052c0218023019e024c47d86f50a8a041c00286b50f5a0024019874706920fa406880390aa6006c126807f009203b40ba84e904ce0392011c7ad0a16052c02187a900460eec0254023809a11c401180490a16052c021824d01da0f7c00d8547000a1ad400480cf016a099c45e89da809b008c024850b0296010c12680ed0f520f7c3c186810036001435a81070a8a0fd40678009077602d413388e7103a17042e48439085a183c335860b08e611d4424828d04860cdc2f482788093142c0a58043022e01bc0df40238f520f7c00d85470d02001435a850b0296010c36a8009019e1eb405a82dd07760fec21e875d004604843268019020e045c26987470a8a00f6089851e8047006c3ae8603077611c412c801d05be048200ec50b0296010c08b81650d72002200dc01b02d21ecc002801d11f61b1c04d8706803b1fcc00d850b0296010c0028093019e0074363869f0fca)))) (q (q (ReplayFast.packedGroup 5 0xba005c2b1000a015c0c682db114e171c40587310016028c00bc3a90a89002e02b84e9031a012400585310035002e02b84e9031a20a42e3880b063a16040058049002e1bec3d087a6802f063441485c7101613a416d805d0706005c0ea8581016a013421683370dea0a7402080670b7900b600380b5005a014a00fc01d0d55002e02b801f001605b200ec0390039006605a801902390076088801d00b201ec077405186260c5409a805080bb063448d4043808615743c0401d82a6007202cc16100390156171801c80a7052c02f404f859e0d4a00cc3fb003100a616c802880670c3c0194045809e0112024c35902d9009e1588026808f02640aa403b800a1ec201bc0050d3500d600286c4805700143cd4027815a00aa00fc0050965005e23984d9090500563ab81290e0d004e002816c801b0cbc14085e10b9214bc30587fe80030014000805300ae052c3bf8009001e00743fc815d009e24fc0d18545001a004c00a831b06320b8c2af893b040a0f4420e4015829600143bf800f003a1fe40d18545093e057403c808d012a03f42af82db0216058c052842900d1004e0a5800500021dfc00680530012003c00e80bd00ae1fe40d1854502ba013c00b80130212157c0958227044a08a411188bf02f21d5400a80450566007c1c883e701b5004e00680530002001402b814b0efe0024007801d0ff2068c0ae804f002601bc0ab807b062a1d540f78059028601141f8400d82960014000877f00a6015c004800f003a1fe40d1854502ba013c2af800d002e009c009806f02ae00da013c05300ae00040a580050efe0024007801d02ba1fe40d18545001a005c3f183bb0a8e001c027816d01fa01f40958227062a0b8c0768267004e0ea423888950649009e0a5800500021dfc0298009001e00740ae87f90346157c024800d01b60ee41ba8456802f052c002877f009e05b418d8319058e01bc03980fd0eaa07c402285c70752202c3d8832f028100360298001029600143bf80570012003c00e87f90abe1f8c0d1815d00ea012406f808f012a1ec4085831b065e029403780470f9500062b1805300ae00240a58005017e009c2ae87810232151400980ed00021c1c00b83a9001a00741ce81bf062a016403d400d87521ecc197818904ce127c3cf800701720b342f0803b0a5e11d423985c10b9220542ec860b0f960f543f2843b085e107415087570b760a8c00685c503d9005e383818904ce153c08c869f000e03ac23884f907a20d3400b8757022208141ce87e501720eec45e803a8003014c02b8009029615743c08027002603b4133854f017e151424f81190f3e1a7c00380050006) (ReplayFast.packedGroup 4 0xfc05885450f661f2c1bc400b85a60a4c036400380161574004800300521914018400380161574005814b00860044004801700ae0634270803d004e1f6c38387b30eae070400184950c421b1c313862d016a101c299801505b2003201ec05700120634008800b04ca009c3d987db0e0e0704310862b0c5a172c01e83cd002a0b6405c8280807b1a7c19385450d8e05bc1bc40158296010c0118057031a001c008800b069223641bc87e507d2112406882a701420c6c17580550b1e0052018c0010d8d00a600887b2802f015c25687b2802b015c00584e109f2274441c855a8023002c2ae80270146005c013800b00ae0054257823f030e00441a684e109f211c429b83250c4218ac312862d0b9616fc31e8031063e144439f87db047e0b6405c802900c207f414083a700c609a43004015804e02c43834011801615740a58043004e008c39f80a30162005c003800b00ae1c1c257823f0296010c27084f912d2005431086250c5a197431e89cb0a2206741d283f30532004407682eb0892153c2ad40278ac6002e02b80090016010427485470026000401a802710021964423803c801700f400480410026071c2af800b000200d200cc7070d8e1a7c3ab8033003201ac3f24041800a1fe2017c0050ea9003e00d800f0069006e0c484af09ba)) (q (ReplayFast.packedGroup 3 0x4402b80ed004a157401a8049005e0114035802d0fc50046001814b0086001c008801d0ead004636380030296010c39f80b5000e008c01c8057050a0034383830f11ca00cc2e0860f0f660064051806b0852059c41287e4801b04cc18d400b8aba004a003c0030296010c003809902ca014402d8046800f015c076800d002210f400480070172006c010804f005600dc01a85c10b92171c26b84e7061e18b4305880b00761d740518545093e0ea405b84710cd60ef41df800a802303b400686c70e7e015c18787b3007e029a006c057001a10f400480b9009e1374009400d80ae1b1c39f82cd087e172430580af0e0e) (q (ReplayFast.packedGroup 2 0x24000800b0d8e0ac405a8013001a26ac058800f092a00fc3d98545094e0de2007c00907c61b1a005c00f0015003601c8023003a003427f86a4801f000400180090296010c002800700ae0a8c158800f003d001e000814b0086000c00380110046011a008c0030296010c00380390046003400e8009000a) (ReplayFast.packedGroup 1 0x600143fc85630001000e2af800180021f6c02580018296010c0018057000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267088 : (runProg 6 (evenMask 217) (s2267088,get4 s2267088 0) p2267088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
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
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h60 h63 h64 h92 h122 h124
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u114 := (R u124 (R u122 (R u121 Z2974 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2267088 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1117,Z2232,Z3691⟩,⟨Z334,(R Z1313 u58 58),(R Z2562 u58 58),Z3915⟩,⟨Z590,Z1590,Z2839,(R Z3993 u114 114)⟩,⟨Z873,(R u37 Z1908 37),Z3335,(R Z4077 u126 126)⟩⟩,⟨⟨(R u65 Z64 65),(R u7 Z1149 7),(R u101 Z2304 101),Z3775⟩,⟨(R u65 Z424 65),Z1395,Z2648,(R Z3936 u126 126)⟩,⟨Z697,(R u37 (R u1 Z1677 1) 37),(R u57 Z2919 57),(R Z4015 u126 126)⟩,⟨Z921,(R u101 (R u71 Z1999 71) 101),Z3433,(R Z4100 u126 126)⟩⟩,⟨⟨Z158,Z1200,Z2359,Z3833⟩,⟨(R (R Z490 u90 90) u106 106),(R Z1497 u125 125),(R u124 Z2691 124),(R Z3954 u114 114)⟩,⟨(R u71 Z749 71),Z1787,(R u57 Z3015 57),Z4034⟩,⟨Z964,(R u57 Z2076 57),Z3563,(R Z4120 u114 114)⟩⟩,⟨⟨Z261,Z1228,Z2470,Z3882⟩,⟨Z535,Z1528,Z2766,Z3975⟩,⟨Z798,Z1862,(R u64 (R u63 Z3268 63) 64),Z4057⟩,⟨(R Z1020 u92 92),Z2201,Z3616,Z4142⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1124,(R u124 Z2255 124),Z3712⟩,⟨(R u71 Z362 71),Z1362,(R Z2567 u58 58),(R Z3922 u106 106)⟩,⟨(R Z597 u92 92),Z1606,(R Z2858 u127 127),(R Z3999 u90 90)⟩,⟨Z879,(R u101 Z1932 101),Z3352,(R Z4086 u106 106)⟩⟩,⟨⟨(R u65 Z71 65),(R u71 Z1165 71),Z2329,Z3782⟩,⟨Z444,Z1400,Z2654,(R Z3942 u90 90)⟩,⟨Z702,Z1712,(R u57 Z2923 57),(R Z4020 u90 90)⟩,⟨Z932,Z2049,Z3449,Z4106⟩⟩,⟨⟨Z162,Z1213,Z2382,Z3841⟩,⟨Z497,Z1504,(R u37 Z2703 37),Z3960⟩,⟨Z769,Z1814,(R u57 Z3112 57),Z4040⟩,⟨Z973,Z2124,Z3569,Z4124⟩⟩,⟨⟨Z287,(R u57 Z1244 57),(R Z2484 u128 128),Z3896⟩,⟨Z545,(R (R Z1551 u90 90) u126 126),Z2771,(R Z3981 u90 90)⟩,⟨Z803,Z1867,(R u64 Z3278 64),Z4061⟩,⟨Z1032,(R (R Z2217 u105 105) u123 123),Z3645,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1128,(R u124 Z2259 124),Z3718⟩,⟨(R u71 Z368 71),Z1366,Z2618,Z3926⟩,⟨Z628,(R Z1653 u92 92),Z2882,Z4005⟩,⟨Z891,(R u101 Z1939 101),Z3382,Z4090⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1172 71),Z2340,Z3789⟩,⟨Z454,Z1408,Z2663,Z3946⟩,⟨(R u7 Z716 7),Z1727,(R u57 Z2927 57),(R Z4024 u90 90)⟩,⟨Z945,Z2055,Z3505,Z4110⟩⟩,⟨⟨Z182,Z1220,Z2409,Z3868⟩,⟨Z509,Z1509,(R (R Z2748 u113 113) u125 125),Z3964⟩,⟨Z785,Z1839,Z3167,(R Z4044 u114 114)⟩,⟨Z994,(R Z2140 u58 58),Z3575,(R Z4132 u106 106)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1251 57),(R u57 Z2490 57),Z3901⟩,⟨Z569,Z1565,Z2783,Z3985⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),Z3319,Z4068⟩,⟨Z1054,(R Z2221 u123 123),Z3656,(R Z4154 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1139 7),(R Z2271 u106 106),Z3746⟩,⟨Z387,(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R Z2644 u113 113) u123 123),Z3930⟩,⟨(R Z651 u69 69),(R (R Z1657 u92 92) u128 128),(R Z2907 u128 128),Z4010⟩,⟨(R (R Z915 u90 90) u114 114),(R u37 (R u7 Z1973 7) 37),Z3388,Z4094⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1182,Z2346,Z3816⟩,⟨Z459,Z1470,(R u124 Z2681 124),Z3950⟩,⟨(R u71 Z742 71),Z1735,(R u63 (R u57 Z3011 57) 63),(R (R Z4028 u90 90) u114 114)⟩,⟨Z952,Z2060,Z3515,Z4116⟩⟩,⟨⟨Z187,Z1224,Z2435,Z3876⟩,⟨Z525,Z1517,Z2760,(R Z3971 u106 106)⟩,⟨Z794,Z1850,(R u63 Z3226 63),Z4050⟩,⟨Z1002,Z2170,Z3589,(R Z4136 u106 106)⟩⟩,⟨⟨(R u71 Z327 71),Z1305,(R u57 Z2503 57),Z3906⟩,⟨Z574,Z1581,(R u63 Z2811 63),Z3989⟩,⟨(R (R Z859 u89 89) u113 113),(R u101 Z1895 101),Z3325,Z4072⟩,⟨Z1091,Z2225,Z3665,(R Z4163 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1120,Z2234,Z3707⟩,⟨(R u7 Z339 7),(R Z1314 u58 58),(R Z2563 u58 58),Z3916⟩,⟨(R Z593 u92 92),Z1591,(R Z2853 u127 127),Z3994⟩,⟨Z875,(R u37 Z1910 37),Z3337,Z4079⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1158 71),(R u101 Z2311 101),Z3776⟩,⟨(R (R Z436 u89 89) u105 105),Z1396,Z2650,Z3939⟩,⟨Z699,(R u37 (R u1 Z1678 1) 37),(R u57 Z2920 57),(R Z4017 u90 90)⟩,⟨Z922,(R u101 (R u71 Z2000 71) 101),Z3437,Z4103⟩⟩,⟨⟨Z159,Z1209,(R (R Z2378 u106 106) u126 126),Z3835⟩,⟨(R (R Z491 u90 90) u106 106),(R (R Z1498 u89 89) u125 125),Z2692,Z3955⟩,⟨(R u71 Z751 71),Z1788,(R u124 (R u122 Z3092 122) 124),Z4035⟩,⟨Z966,(R u57 Z2080 57),Z3564,(R Z4121 u114 114)⟩⟩,⟨⟨Z264,Z1231,Z2472,Z3883⟩,⟨Z538,Z1529,Z2768,Z3976⟩,⟨Z800,Z1863,(R u64 (R u63 Z3272 63) 64),Z4058⟩,⟨(R Z1021 u92 92),Z2203,Z3620,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1125,Z2256,Z3713⟩,⟨(R u71 Z365 71),Z1363,Z2594,Z3923⟩,⟨(R Z598 u92 92),Z1627,Z2859,Z4000⟩,⟨Z880,(R u101 Z1933 101),Z3353,Z4087⟩⟩,⟨⟨Z88,(R u71 Z1167 71),Z2330,Z3783⟩,⟨Z450,Z1402,Z2657,Z3943⟩,⟨Z704,Z1723,(R u57 Z2924 57),(R Z4021 u90 90)⟩,⟨Z935,Z2051,Z3456,Z4107⟩⟩,⟨⟨Z163,Z1215,(R u63 Z2388 63),Z3854⟩,⟨Z499,Z1505,(R u37 Z2710 37),Z3961⟩,⟨Z770,Z1817,(R u63 (R u57 Z3116 57) 63),(R Z4041 u106 106)⟩,⟨Z991,Z2126,Z3570,Z4125⟩⟩,⟨⟨Z290,(R u57 Z1245 57),(R Z2485 u128 128),Z3898⟩,⟨Z546,Z1553,Z2773,Z3982⟩,⟨Z804,Z1868,(R u64 Z3279 64),(R Z4063 u126 126)⟩,⟨Z1034,(R Z2218 u105 105),Z3651,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1129,(R u124 Z2266 124),Z3721⟩,⟨(R u71 Z369 71),Z1367,Z2630,(R Z3927 u114 114)⟩,⟨Z631,(R (R Z1654 u92 92) u128 128),Z2888,Z4007⟩,⟨Z902,(R u101 Z1940 101),Z3384,(R Z4091 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u71 Z1174 71),Z2341,Z3791⟩,⟨Z455,Z1411,Z2666,Z3947⟩,⟨(R u7 Z722 7),Z1728,(R u57 Z2928 57),(R (R Z4025 u90 90) u106 106)⟩,⟨Z947,Z2056,Z3508,(R Z4112 u126 126)⟩⟩,⟨⟨Z184,Z1221,Z2415,Z3873⟩,⟨Z515,Z1510,Z2753,Z3967⟩,⟨Z787,Z1842,(R u64 Z3174 64),Z4045⟩,⟨Z995,(R Z2141 u58 58),Z3577,(R Z4133 u106 106)⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1253 57),(R u57 Z2493 57),Z3902⟩,⟨Z570,(R u63 Z1566 63),Z2795,Z3986⟩,⟨Z833,(R u101 Z1889 101),Z3321,Z4069⟩,⟨(R Z1072 u69 69),(R (R Z2222 u105 105) u123 123),Z3658,(R (R Z4156 u114 114) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u7 Z1141 7),(R u37 Z2278 37),Z3756⟩,⟨(R u1 Z395 1),(R (R (R Z1390 u89 89) u92 92) u123 123),(R Z2645 u123 123),Z3931⟩,⟨Z652,(R (R Z1658 u92 92) u128 128),(R Z2909 u128 128),(R Z4011 u114 114)⟩,⟨(R (R Z916 u90 90) u114 114),(R u37 (R u7 Z1974 7) 37),Z3390,Z4095⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1183,Z2347,Z3823⟩,⟨Z460,(R Z1494 u89 89),(R u124 Z2682 124),(R Z3951 u106 106)⟩,⟨(R u71 Z745 71),(R (R Z1763 u106 106) u114 114),(R u63 (R u57 Z3012 57) 63),(R Z4029 u90 90)⟩,⟨Z954,(R u57 Z2067 57),Z3524,Z4117⟩⟩,⟨⟨Z188,Z1225,Z2437,Z3877⟩,⟨Z526,Z1518,Z2762,Z3972⟩,⟨Z795,Z1852,(R u63 Z3237 63),Z4053⟩,⟨Z1006,Z2191,Z3591,(R (R Z4138 u106 106) u126 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z1310 u58 58),Z2542,Z3908⟩,⟨Z577,Z1582,Z2813,(R Z3990 u106 106)⟩,⟨Z864,(R u101 Z1896 101),Z3327,(R Z4073 u114 114)⟩,⟨Z1098,Z2227,Z3666,Z1098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1121,Z2236,Z3708⟩,⟨(R u7 Z340 7),Z1341,(R Z2565 u58 58),Z3919⟩,⟨(R Z595 u92 92),(R Z1604 u127 127),(R Z2856 u127 127),Z3995⟩,⟨Z876,(R u37 Z1911 37),Z3339,Z4080⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1161 71),(R u101 Z2317 101),Z3778⟩,⟨Z440,Z1397,Z2651,Z3940⟩,⟨Z700,(R u101 (R u65 Z1692 65) 101),(R u57 Z2921 57),(R Z4018 u90 90)⟩,⟨Z924,Z2011,Z3439,Z4104⟩⟩,⟨⟨Z160,Z1210,(R (R Z2380 u106 106) u126 126),Z3839⟩,⟨Z493,(R (R Z1499 u89 89) u125 125),(R u124 Z2693 124),Z3956⟩,⟨Z758,Z1799,(R (R u124 (R (R Z3103 u92 92) u123 123) 124) u128 128),Z4037⟩,⟨Z969,Z2119,Z3566,Z4122⟩⟩,⟨⟨Z267,(R u57 Z1239 57),Z2479,Z3886⟩,⟨Z540,Z1534,Z2769,(R Z3978 u126 126)⟩,⟨Z801,Z1865,(R u64 (R u63 Z3273 63) 64),(R Z4059 u114 114)⟩,⟨(R Z1022 u92 92),Z2205,Z3632,(R Z4145 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1126,(R u124 Z2257 124),Z3715⟩,⟨(R u71 Z366 71),Z1364,Z2615,Z3924⟩,⟨Z602,Z1634,Z2862,Z4001⟩,⟨Z882,(R u101 Z1934 101),Z3357,Z4088⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1169 71),Z2335,Z3784⟩,⟨Z452,Z1405,Z2659,Z3944⟩,⟨(R u7 Z710 7),Z1724,(R u57 Z2925 57),(R Z4022 u90 90)⟩,⟨Z938,Z2053,Z3469,(R Z4108 u114 114)⟩⟩,⟨⟨Z164,Z1217,(R u63 Z2394 63),Z3861⟩,⟨Z500,Z1506,(R u37 Z2716 37),(R Z3962 u90 90)⟩,⟨Z771,Z1818,(R u63 (R u57 Z3117 57) 63),Z4042⟩,⟨Z992,Z2135,Z3572,(R Z4128 u126 126)⟩⟩,⟨⟨Z293,(R u57 Z1248 57),(R Z2486 u128 128),Z3899⟩,⟨Z548,(R u63 Z1560 63),Z2776,Z3983⟩,⟨(R u1 Z814 1),Z1869,(R u64 Z3280 64),Z4066⟩,⟨(R Z1046 u5 5),(R (R Z2219 u105 105) u123 123),Z3652,(R Z4151 u126 126)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1135 7),(R u124 Z2268 124),Z3722⟩,⟨(R u71 Z370 71),Z1384,(R (R Z2641 u113 113) u123 123),(R Z3928 u114 114)⟩,⟨Z635,(R (R Z1655 u92 92) u128 128),Z2904,(R Z4008 u106 106)⟩,⟨(R (R Z912 u90 90) u114 114),(R u37 (R u7 Z1962 7) 37),Z3385,(R Z4092 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u71 Z1175 71),Z2342,Z3792⟩,⟨Z456,Z1447,(R u124 Z2678 124),Z3948⟩,⟨(R u71 Z736 71),Z1729,(R (R u57 Z2929 57) u58 58),(R Z4026 u90 90)⟩,⟨Z948,Z2057,Z3509,(R Z4114 u106 106)⟩⟩,⟨⟨Z185,Z1222,(R Z2432 u127 127),Z3874⟩,⟨Z522,Z1512,Z2754,Z3968⟩,⟨Z790,Z1843,(R Z3183 u58 58),Z4046⟩,⟨Z996,(R Z2142 u58 58),Z3578,(R (R Z4134 u106 106) u114 114)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1254 57),(R u57 Z2497 57),(R Z3903 u90 90)⟩,⟨Z571,(R u63 Z1571 63),(R (R Z2804 u114 114) u126 126),Z3987⟩,⟨(R u65 Z840 65),(R u101 Z1891 101),Z3322,(R Z4070 u106 106)⟩,⟨Z1076,Z2223,Z3661,Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u7 Z1146 7),(R u37 Z2281 37),Z3760⟩,⟨(R u1 Z398 1),(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R Z2646 u113 113) u123 123),Z3932⟩,⟨Z675,(R u37 (R u1 Z1666 1) 37),(R Z2910 u128 128),Z4012⟩,⟨Z917,(R u101 (R u71 Z1988 71) 101),Z3427,Z4096⟩⟩,⟨⟨Z141,Z1194,Z2348,Z3828⟩,⟨Z467,(R (R Z1495 u89 89) u125 125),Z2683,Z3952⟩,⟨(R u71 Z746 71),Z1765,(R u57 Z3013 57),(R Z4030 u90 90)⟩,⟨Z958,(R u57 Z2070 57),Z3530,Z4118⟩⟩,⟨⟨Z189,Z1226,Z2439,Z3880⟩,⟨Z529,Z1519,Z2764,Z3973⟩,⟨Z796,Z1853,(R u64 (R u63 Z3266 63) 64),Z4055⟩,⟨(R Z1017 u92 92),Z2193,Z3596,Z4140⟩⟩,⟨⟨(R u71 Z330 71),(R Z1311 u58 58),Z2548,Z3909⟩,⟨Z579,Z1584,(R u63 Z2817 63),Z3991⟩,⟨Z865,(R u101 Z1901 101),Z3328,Z4074⟩,⟨Z1102,Z2228,Z3668,Z1102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1123,Z2238,Z3710⟩,⟨(R u7 Z341 7),Z1349,(R Z2566 u58 58),(R Z3921 u106 106)⟩,⟨(R Z596 u92 92),(R Z1605 u127 127),(R Z2857 u127 127),(R Z3997 u126 126)⟩,⟨Z877,(R u37 Z1913 37),Z3351,(R Z4085 u106 106)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1163 71),(R (R Z2325 u105 105) u125 125),Z3780⟩,⟨Z443,Z1399,Z2653,Z3941⟩,⟨Z701,(R u101 (R u65 Z1698 65) 101),(R u57 Z2922 57),(R Z4019 u90 90)⟩,⟨Z926,Z2033,Z3445,(R Z4105 u106 106)⟩⟩,⟨⟨Z161,Z1212,(R (R Z2381 u106 106) u126 126),Z3840⟩,⟨Z496,Z1500,(R Z2696 u114 114),(R Z3958 u126 126)⟩,⟨Z759,Z1813,(R u63 (R u57 Z3106 57) 63),Z4038⟩,⟨Z970,Z2121,Z3568,Z4123⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1242 57),(R Z2482 u128 128),Z3895⟩,⟨Z541,Z1540,Z2770,Z3980⟩,⟨Z802,Z1866,(R u64 (R u63 Z3274 63) 64),Z4060⟩,⟨Z1028,Z2214,Z3644,(R Z4147 u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1127,Z2258,Z3716⟩,⟨(R u71 Z367 71),Z1365,Z2616,Z3925⟩,⟨(R Z621 u5 5),Z1640,Z2863,Z4002⟩,⟨Z884,(R u101 Z1937 101),Z3372,Z4089⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1171 71),Z2336,Z3786⟩,⟨Z453,Z1406,Z2660,Z3945⟩,⟨(R u7 Z713 7),Z1726,(R u57 Z2926 57),(R Z4023 u90 90)⟩,⟨Z940,Z2054,Z3483,Z4109⟩⟩,⟨⟨Z181,Z1219,(R u63 Z2401 63),Z3866⟩,⟨Z503,Z1507,(R u101 Z2729 101),Z3963⟩,⟨Z782,Z1822,(R u63 (R u57 Z3118 57) 63),Z4043⟩,⟨Z993,(R Z2138 u58 58),Z3574,(R Z4129 u126 126)⟩⟩,⟨⟨(R Z296 u69 69),(R u57 Z1250 57),(R Z2487 u128 128),Z3900⟩,⟨Z549,Z1564,Z2777,Z3984⟩,⟨(R u1 Z817 1),Z1870,Z3318,Z4067⟩,⟨Z1051,(R (R Z2220 u105 105) u123 123),Z3653,(R Z4153 u114 114)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1137 7),(R u124 Z2269 124),Z3724⟩,⟨Z386,(R (R Z1388 u89 89) u92 92),(R (R Z2642 u113 113) u123 123),Z3929⟩,⟨(R Z647 u69 69),(R Z1656 u128 128),(R Z2906 u128 128),Z4009⟩,⟨(R (R Z914 u90 90) u114 114),(R u37 (R u7 Z1971 7) 37),Z3386,Z4093⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1177,Z2345,Z3811⟩,⟨Z458,Z1469,Z2680,Z3949⟩,⟨(R u71 Z739 71),Z1732,(R u63 (R u57 Z3010 57) 63),(R Z4027 u90 90)⟩,⟨Z950,Z2059,Z3512,(R Z4115 u106 106)⟩⟩,⟨⟨Z186,Z1223,(R Z2434 u127 127),Z3875⟩,⟨Z523,Z1513,Z2758,Z3970⟩,⟨Z791,Z1844,(R u64 (R u63 Z3221 63) 64),(R Z4048 u126 126)⟩,⟨Z999,(R Z2143 u58 58),Z3579,(R Z4135 u106 106)⟩⟩,⟨⟨(R u71 Z321 71),Z1300,(R u57 Z2499 57),(R Z3904 u90 90)⟩,⟨Z572,Z1580,Z2806,Z3988⟩,⟨(R u65 Z849 65),(R u101 Z1892 101),Z3324,Z4071⟩,⟨Z1080,Z2224,Z3663,(R Z4160 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u7 Z1148 7),(R u37 Z2291 37),Z3763⟩,⟨(R u65 Z415 65),(R (R Z1392 u92 92) u123 123),Z2647,(R Z3935 u126 126)⟩,⟨Z680,(R u37 (R u1 Z1672 1) 37),(R Z2911 u128 128),Z4013⟩,⟨Z919,(R u101 (R u71 Z1997 71) 101),Z3432,(R Z4099 u126 126)⟩⟩,⟨⟨Z156,Z1195,Z2353,Z3830⟩,⟨Z477,(R (R Z1496 u89 89) u125 125),(R u124 Z2690 124),Z3953⟩,⟨(R u71 Z748 71),Z1773,(R u57 Z3014 57),(R (R Z4032 u90 90) u126 126)⟩,⟨Z961,(R u57 Z2074 57),Z3534,Z4119⟩⟩,⟨⟨Z190,Z1227,Z2457,Z3881⟩,⟨Z531,Z1520,Z2765,(R Z3974 u114 114)⟩,⟨Z797,Z1854,(R u64 (R u63 Z3267 63) 64),(R Z4056 u106 106)⟩,⟨(R Z1018 u92 92),Z2194,Z3613,(R Z4141 u114 114)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z1312 u58 58),Z2560,Z3910⟩,⟨Z581,Z1585,Z2833,Z3992⟩,⟨Z868,(R u101 (R Z1904 u69 69) 101),Z3333,Z4075⟩,⟨Z1115,Z2230,Z3670,Z1115⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267088 ok2267088)
