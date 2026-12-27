import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s1570478 : Store4 := (node (node (node (node (node (node (lf 141839281831940) (lf 3359063) (lf 141839281831940) (lf 141839281831940)) (lf 56628540203047) (lf 1925325) (lf 132507057873069)) (node (node (lf 1187857) (lf 3506559) (lf 1187857) (lf 1187857)) (lf 7449468967) (lf 102762974708232082422267924) (lf 811059)) (node (node (lf 963870386419859607) (lf 138552827412566) (lf 963870386419859607) (lf 963870386419859607)) (lf 94905178124558541550665770) (lf 123709890928845) (lf 1148555359906676926)) (node (lf 53328528793625) (lf 1581121) (lf 107598678076773038304280644) (lf 3309863))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (lf 22542605918217) (lf 15906480325) (lf 69826572574827)) (node (node (lf 1204243) (lf 125355600674856) (lf 1204243) (lf 1204243)) (lf 35737416605737) (lf 118211661586583) (lf 7986798679)) (node (lf 720660063086346376) (lf 1548349) (lf 69825498701855) (lf 3260675)) (node (lf 88521223381137) (lf 46734143692805) (lf 61029808136231) (lf 3359031))) (node (node (node (lf 40134926016521) (lf 3457387) (lf 40134926016521) (lf 40134926016521)) (lf 10994520702001000833058) (lf 12396716465226405969936) (lf 1144046262788341934)) (node (node (lf 10182728842672787832836) (lf 1867876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1466419) (lf 1794139) (lf 16846250171)) (node (lf 121506840682651) (lf 139100905906333) (lf 53332689952801) (lf 3260687)) (node (lf 11476967587) (lf 125908377182341) (lf 57731273498665) (lf 3408193))) (node (node (node (lf 1155085) (lf 3252619) (lf 1155085) (lf 1155085)) (lf 130303739125925) (lf 14698586323) (lf 16175177937)) (node (node (lf 47830433718291) (lf 117660629778496) (lf 47830433718291) (lf 47830433718291)) (lf 11437512784544503578646) (lf 53332555816989) (lf 1139548160517701820)) (node (lf 4228112407) (lf 69823216705591) (lf 6778806307) (lf 3473689)) (node (lf 10773348923200854310916) (lf 40136939708425) (lf 9224444023324234498218) (lf 3490121)))) (node (node (node (node (lf 10872832132) (lf 3490135) (lf 10872832132) (lf 10872832132)) (lf 96218610196643) (lf 5436448837) (lf 139104396091621)) (node (node (lf 5435957257) (lf 116558433779736) (lf 5435957257) (lf 5435957257)) (lf 16040468655) (lf 117112149942421) (lf 2056403)) (node (node (lf 13745439023113) (lf 126459138850916) (lf 13745439023113) (lf 13745439023113)) (lf 94905178124557991190806554) (lf 139103322218653) (lf 2089153)) (node (lf 53328528777241) (lf 1441187619047702560) (lf 107598678076771388835266596) (lf 3424553))) (node (node (node (lf 13221601413) (lf 3424613) (lf 13221601413) (lf 13221601413)) (lf 57727112224777) (lf 15906480269) (lf 69826438324327)) (node (node (lf 10134659219) (lf 139649252048936) (lf 10134659219) (lf 10134659219)) (lf 62126769446953) (lf 118211594469526) (lf 8523849851)) (node (lf 102815008792731) (lf 68723570860061) (lf 12913288357382577635358) (lf 3350935)) (node (lf 123705863938193) (lf 11953868503918762827780) (lf 108203214782563847118569510) (lf 3506487))) (node (node (node (lf 84122371432581) (lf 3342703) (lf 84122371432581) (lf 84122371432581)) (lf 102815948431523) (lf 123709085524113) (lf 62129856946225)) (node (node (lf 117108525670547) (lf 2080894) (lf 117108525670547) (lf 117108525670547)) (lf 3959840803) (lf 14967087323) (lf 68727732019261)) (node (lf 6936696433977169445004) (lf 1564735) (lf 12986944728738600517712) (lf 3490065)) (node (lf 15235080355) (lf 1026937276964839556) (lf 62129454227529) (lf 3522881))) (node (node (node (lf 9887797121271134789636) (lf 3375485) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 130303739076749) (lf 14698569875) (lf 1007733)) (node (node (lf 47832446984211) (lf 131954281152576) (lf 47832446984211) (lf 47832446984211)) (lf 12819292311) (lf 68725987057749) (lf 69826975096895)) (node (lf 10805829787) (lf 69823216672799) (lf 15772459235) (lf 3244315)) (node (lf 95119098552453) (lf 99135754527523827993837576) (lf 68726792478821) (lf 3244363)))) (node (node (node (node (lf 2483101701) (lf 3277151) (lf 2483101701) (lf 2483101701)) (lf 127005875298467) (lf 7315497029) (lf 139104127590605)) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (lf 12819226791) (lf 120960574849172) (lf 1728691)) (node (lf 10330573015638421454868) (lf 102816351084699) (lf 139103053652125) (lf 1974497)) (node (lf 53328528744465) (lf 1581247) (lf 125909249589412) (lf 3195179))) (node (node (node (lf 7231862348606289805445) (lf 3359079) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10920940892388331929608) (lf 62127843418185) (lf 13503584176538450182190)) (node (node (lf 14161240211) (lf 123156845821996) (lf 14161240211) (lf 14161240211)) (lf 97318524526761) (lf 48934106603545) (lf 8523833451)) (node (lf 981871590655615122) (lf 68723570745373) (lf 1008928926708973726) (lf 3178761)) (node (lf 8265006124671624741008) (lf 125907840344261) (lf 131407143297191) (lf 3506491))) (node (node (node (lf 110512261111941) (lf 3457393) (lf 110512261111941) (lf 110512261111941)) (lf 1417261) (lf 1080987069898653840) (lf 62129454063665)) (node (node (lf 117108525670533) (lf 117659958689846) (lf 117108525670533) (lf 117108525670533)) (lf 12282388643) (lf 14967070931) (lf 14020088513050675216444)) (node (lf 8117414157133615890572) (lf 69823350956091) (lf 12986944727638820388896) (lf 3277077)) (node (lf 24741763391523) (lf 179227241021511) (lf 1925227) (lf 3342661))) (node (node (node (lf 95118293049477) (lf 3473789) (lf 95118293049477) (lf 95118293049477)) (lf 8707709976289488486540) (lf 46734814781461) (lf 1007735)) (node (node (lf 118207768879251) (lf 125357748158536) (lf 118207768879251) (lf 118207768879251)) (lf 12282306713) (lf 68725987057693) (lf 14093884496544902398014)) (node (lf 10671579287) (lf 106115691405471) (lf 15772442787) (lf 3522845)) (node (lf 774711505958748292) (lf 114362699792580) (lf 62129722662989) (lf 3178833)))) (node (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (lf 1035927981531660455) (lf 14027432133) (lf 9298240007368016167116)) (node (node (lf 11879587985) (lf 1376296) (lf 11879587985) (lf 11879587985)) (lf 1450033) (lf 103367511432038939215151174) (lf 7852564565)) (node (lf 10268893333) (lf 9224227824150620029082) (lf 53332690034775) (lf 3187075)) (node (lf 88521357631641) (lf 1613893) (lf 61029942616103) (lf 3522861))) (node (node (node (lf 40133852209157) (lf 3506535) (lf 40133852209157) (lf 40133852209157)) (lf 11342749833) (lf 53331750363153) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 1638472) (lf 46730922074131) (lf 46730922074131)) (lf 132503030833321) (lf 53332287332425) (lf 16980598971)) (node (lf 85837127537679366701088780) (lf 106115557187741) (lf 53332690051161) (lf 3195149)) (node (lf 2885984291) (lf 125907571875973) (lf 130857387475110) (lf 3326269))) (node (node (node (lf 756688309946753156) (lf 3359091) (lf 756688309946753156) (lf 756688309946753156)) (lf 97318390292645) (lf 5704933395) (lf 13577312605488242360368)) (node (node (lf 954848893111279748) (lf 139650191573046) (lf 954848893111279748) (lf 954848893111279748)) (lf 1499191) (lf 9224371956933029675162) (lf 16980599005)) (node (lf 6375612447) (lf 69823350956079) (lf 1013431976714698912) (lf 3326231)) (node (lf 55528357437477) (lf 15436677319) (lf 15906726115) (lf 3375433))) (node (node (node (lf 1302673) (lf 3383707) (lf 1302673) (lf 1302673)) (lf 3288719399) (lf 64327672045589) (lf 1007715)) (node (node (lf 118209782145171) (lf 123159664394326) (lf 118209782145171) (lf 118209782145171)) (lf 1581209) (lf 123709890977949) (lf 17114816735)) (node (lf 14966841503) (lf 140200551866551) (lf 59930430971941) (lf 3309861)) (node (lf 30239724216359) (lf 114362699776136) (lf 68726792429645) (lf 3391829))))) (node (node (node (node (node (lf 1204357) (lf 3408215) (lf 1204357) (lf 1204357)) (lf 10846928735012546469922) (lf 1925339) (lf 139104127639781)) (node (node (lf 3288473613) (lf 3539327) (lf 3288473613) (lf 3288473613)) (lf 7449600047) (lf 102762974726246480931749908) (lf 679987)) (node (node (lf 963870386419851410) (lf 139652339056726) (lf 963870386419851410) (lf 963870386419851410)) (lf 94905178124558541550665754) (lf 139103322218709) (lf 2089213)) (node (lf 53330676293663) (lf 35738356260913) (lf 107598678076773038304280612) (lf 3326247))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (lf 57727112241189) (lf 13758931085) (lf 69826572574823)) (node (node (lf 1543675923) (lf 126455112319016) (lf 1543675923) (lf 1543675923)) (lf 62125695672361) (lf 122609976533143) (lf 7986798647)) (node (lf 1269787) (lf 35738222026797) (lf 69825364451415) (lf 3285391)) (node (lf 106113677893785) (lf 55530236715013) (lf 108203214782563847118798918) (lf 3408183))) (node (node (node (lf 40134926082057) (lf 3211631) (lf 40134926082057) (lf 40134926082057)) (lf 10994736874783114616866) (lf 123709085556937) (lf 1974385)) (node (node (lf 10182981046450943836164) (lf 1884262) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3959873587) (lf 6376104027) (lf 16846119099)) (node (lf 103914386186389) (lf 1135012671898730668) (lf 53332555800657) (lf 3293455)) (node (lf 15235063971) (lf 954875284611965060) (lf 62129454243913) (lf 3440961))) (node (node (node (lf 15944059559941) (lf 3449251) (lf 15944059559941) (lf 15944059559941)) (lf 130303739125901) (lf 14295916691) (lf 16174948529)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 11437512780695877238806) (lf 68725718605909) (lf 2089087)) (node (lf 6375596055) (lf 69823216705583) (lf 7181492323) (lf 3490073)) (node (lf 95119098552483) (lf 44535120437257) (lf 1941613) (lf 3539273)))) (node (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (lf 127004935774371) (lf 6241787981) (lf 132507057823949)) (node (node (lf 5436088337) (lf 125354526933016) (lf 5436088337) (lf 5436088337)) (lf 11745452199) (lf 120960574963908) (lf 2056371)) (node (node (lf 18143619751945) (lf 131956697071716) (lf 18143619751945) (lf 18143619751945)) (lf 105015911276699) (lf 139103053717709) (lf 2072817)) (node (lf 35736342732817) (lf 1441187619047604256) (lf 107598678076773038304034852) (lf 3457321))) (node (node (node (lf 11074183301) (lf 3457381) (lf 11074183301) (lf 11074183301)) (lf 10920688686960707141640) (lf 8707854109071898083468) (lf 69826438324271)) (node (node (lf 10403094675) (lf 1409068) (lf 10403094675) (lf 10403094675)) (lf 62125695639569) (lf 122060220711062) (lf 8389615723)) (node (lf 102814874558611) (lf 35738221912093) (lf 123710025195735) (lf 3449251)) (node (lf 123708011454621) (lf 11953940561512800755716) (lf 131407143526599) (lf 3522871))) (node (node (node (lf 92918464454789) (lf 3375473) (lf 92918464454789) (lf 92918464454789)) (lf 129205167038635) (lf 132505178546321) (lf 62129856913457)) (node (node (lf 86321931657349) (lf 102266795671606) (lf 86321931657349) (lf 86321931657349)) (lf 3959840787) (lf 14832853203) (lf 68726792364093)) (node (lf 8117414157133615939732) (lf 35738356244535) (lf 12986944728738600517664) (lf 3522833)) (node (lf 15235113123) (lf 1630279) (lf 62129454227497) (lf 3547567))) (node (node (node (lf 95117487743109) (lf 3391869) (lf 95117487743109) (lf 95117487743109)) (lf 6936768500368374268044) (lf 981902380739747986) (lf 958563)) (node (node (lf 47832447049751) (lf 116561655005256) (lf 47832447049751) (lf 47832447049751)) (lf 12282290327) (lf 53332555767837) (lf 69826438225983)) (node (lf 10805829783) (lf 96114251522628260181950494) (lf 15369789603) (lf 3277083)) (node (lf 125905692598437) (lf 99135754527527676485877768) (lf 59930565189677) (lf 3260747)))) (node (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (lf 127005875364007) (lf 5167947789) (lf 139104127590573)) (node (node (lf 10805715081) (lf 1277980) (lf 10805715081) (lf 10805715081)) (lf 16040452263) (lf 1761367) (lf 137454121795762)) (node (lf 10330573011789929414664) (lf 138001260044443) (lf 9298167940976811344076) (lf 1974465)) (node (lf 53330676293657) (lf 12953575585) (lf 1062975421309026468) (lf 3260715))) (node (node (node (lf 1122313) (lf 3408231) (lf 1122313) (lf 1122313)) (lf 10920940892388331913224) (lf 62128917192781) (lf 132507192090855)) (node (node (lf 7748434236364146507923) (lf 1490998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106114751783085) (lf 53332287348809) (lf 8523833435)) (node (lf 1286173) (lf 11658630518499585654812) (lf 1144037465621479582) (lf 3227913)) (node (lf 8265006124671490523280) (lf 112713432342661) (lf 130857387704518) (lf 3522875))) (node (node (node (lf 110511187435657) (lf 3482023) (lf 110511187435657) (lf 110511187435657)) (lf 33538393350181) (lf 1728595) (lf 13577312605488510992464)) (node (node (lf 702645114753925252) (lf 125356540198966) (lf 702645114753925252) (lf 702645114753925252)) (lf 12282388627) (lf 16846151899) (lf 14020088513050138345532)) (node (lf 1302559) (lf 35738356211759) (lf 15101321437) (lf 3211543)) (node (lf 55528088969251) (lf 179227241136199) (lf 7315742763) (lf 3211591))) (node (node (node (lf 112711552966797) (lf 3506557) (lf 112711552966797) (lf 112711552966797)) (lf 8707709974640019669132) (lf 51133264076869) (lf 974947)) (node (node (lf 118208171548823) (lf 131954818023496) (lf 118208171548823) (lf 118208171548823)) (lf 1499305) (lf 68725718556749) (lf 14093884496544365527102)) (node (lf 12819095707) (lf 140200686117051) (lf 1053968771944571042) (lf 3522847)) (node (lf 1368103) (lf 936859236700815496) (lf 62129722662957) (lf 3211601)))) (node (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (lf 1035927981531652258) (lf 14832771277) (lf 8855504637150434525356)) (node (node (lf 14027071633) (lf 105564391079976) (lf 14027071633) (lf 14027071633)) (lf 35737416622121) (lf 103367511432038939215151126) (lf 8523800679)) (node (lf 10268893321) (lf 9224227824150619963546) (lf 69825498701915) (lf 3195139)) (node (lf 106113677910173) (lf 46734412161093) (lf 57731273252903) (lf 3178801))) (node (node (node (lf 40134925950981) (lf 3539303) (lf 40134925950981) (lf 40134925950981)) (lf 792726454291169416) (lf 62127843385361) (lf 1144046262788374758)) (node (node (lf 15944596496389) (lf 1736788) (lf 15944596496389) (lf 15944596496389)) (lf 106114751766673) (lf 53332287332377) (lf 17114816747)) (node (lf 85837127663781805736280084) (lf 103916399599773) (lf 53332690051153) (lf 3162383)) (node (lf 2886000675) (lf 125908377247941) (lf 1071983720075411622) (lf 3277119))) (node (node (node (lf 900803498022609028) (lf 3391859) (lf 900803498022609028) (lf 900803498022609028)) (lf 130304007577771) (lf 6107619411) (lf 13577312604388730732592)) (node (node (lf 1237015) (lf 105565599039546) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 1810525) (lf 16980484317)) (node (lf 2080595991) (lf 69823350956063) (lf 1859683) (lf 3375385)) (node (lf 55528088969221) (lf 15436792007) (lf 15906726059) (lf 3408201))) (node (node (node (lf 1433745) (lf 3408255) (lf 1433745) (lf 1433745)) (lf 4228259887) (lf 102762974726248130400632900) (lf 1007699)) (node (node (lf 118209782210711) (lf 125358687682646) (lf 118209782210711) (lf 118209782210711)) (lf 1384601) (lf 139103053766869) (lf 17114718431)) (node (lf 1318945) (lf 140200551866543) (lf 57731139018789) (lf 3211559)) (node (lf 56628003282983) (lf 876635) (lf 68726792429613) (lf 3424597))))) (node (node (node (node (node (lf 1335429) (lf 3424599) (lf 1335429) (lf 1335429)) (lf 10847144907794660253730) (lf 15705260236) (lf 130307900350637)) (node (node (lf 2214731785) (lf 1245208) (lf 2214731785) (lf 2214731785)) (lf 11879702695) (lf 102762974726248130400518164) (lf 111830139851395718072385586)) (node (node (lf 1253401) (lf 125359358771296) (lf 1253401) (lf 1253401)) (lf 94905178124558541550600218) (lf 123709890928797) (lf 2089201)) (node (lf 18143888220177) (lf 35738356260897) (lf 107598382910851810972958756) (lf 3375401))) (node (node (node (lf 10000375941) (lf 3375461) (lf 10000375941) (lf 10000375941)) (lf 26940786663433) (lf 15906611405) (lf 62129856897071)) (node (node (lf 1812127763) (lf 131952670539816) (lf 1812127763) (lf 1812127763)) (lf 62126769446957) (lf 122060220809414) (lf 7986667575)) (node (lf 10404224882845128286226) (lf 35738222026781) (lf 69825364418591) (lf 3293443)) (node (lf 123705863938201) (lf 55531042086981) (lf 108203214782563847118798886) (lf 3424567))) (node (node (node (lf 9740205143287027277828) (lf 3285391) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 10994736881380318601250) (lf 114912724066449) (lf 62129856946281)) (node (node (lf 86321931657363) (lf 1966192) (lf 86321931657363) (lf 86321931657363)) (lf 3691405347) (lf 6376087579) (lf 9372081034554964132026)) (node (lf 121506572230805) (lf 1135012671898730652) (lf 53332555735073) (lf 3326223)) (node (lf 11476983971) (lf 1026932878649892996) (lf 62129454243881) (lf 3473729))) (node (node (node (lf 9887797112474236461060) (lf 3187075) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 130304007577765) (lf 14698602707) (lf 1085498367919390896)) (node (node (lf 47830836387863) (lf 125357211287616) (lf 47830836387863) (lf 47830836387863)) (lf 11437512784544503480342) (lf 68725718605853) (lf 69827243663455)) (node (lf 6375858207) (lf 69823216705567) (lf 6913024035) (lf 3522841)) (node (lf 125905424130211) (lf 99135754527527676485877828) (lf 62129722712165) (lf 3162443)))) (node (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (lf 127005338443943) (lf 7315529805) (lf 132507057823917)) (node (node (lf 5436219409) (lf 131951596797976) (lf 5436219409) (lf 5436219409)) (lf 12819226795) (lf 120960574963860) (lf 1859795)) (node (node (lf 48930482233353) (lf 131956831289446) (lf 48930482233353) (lf 48930482233353)) (lf 105015911211163) (lf 121510330736797) (lf 2072801)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 129757741859012) (lf 3506473))) (node (node (node (lf 13221666949) (lf 3506533) (lf 13221666949) (lf 13221666949)) (lf 10920940892388331929636) (lf 1712209) (lf 69826438291503)) (node (node (lf 12013707411) (lf 109962706092076) (lf 12013707411) (lf 12013707411)) (lf 62126769446929) (lf 53332287348821) (lf 8389615707)) (node (lf 120409073885339) (lf 68723839311917) (lf 140202699612375) (lf 3482023)) (node (lf 123705863905425) (lf 11953940565911115702276) (lf 131407143526567) (lf 3359035))) (node (node (node (lf 110510650499205) (lf 3408241) (lf 110510650499205) (lf 110510650499205)) (lf 129205167022243) (lf 1080987069898653896) (lf 62129856716849)) (node (node (lf 117108525703317) (lf 105565330604086) (lf 117108525703317) (lf 117108525703317)) (lf 11289668611578869858322) (lf 16846135515) (lf 14020088513050675347548)) (node (lf 8117414157133615939724) (lf 35738356244527) (lf 12986944728738600452128) (lf 3195157)) (node (lf 8338730055520019054755) (lf 56630687899719) (lf 57731139051561) (lf 3178821))) (node (node (node (lf 95118293082253) (lf 3416479) (lf 95118293082253) (lf 95118293082253)) (lf 8707709976289488486564) (lf 1744981) (lf 958547)) (node (node (lf 10256777031044749778962) (lf 117661166649416) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 855784546461073558) (lf 68725987057741) (lf 14093884496544902529118)) (node (lf 12819112095) (lf 106115691405495) (lf 15772475619) (lf 3326235)) (node (lf 125905424130181) (lf 99135754527527676485861384) (lf 68726792478765) (lf 3293515)))) (node (node (node (node (lf 2483134469) (lf 3342687) (lf 2483134469) (lf 2483134469)) (lf 819750800968704162) (lf 7315628109) (lf 130307497500845)) (node (node (lf 11879456905) (lf 116558702215196) (lf 11879456905) (lf 11879456905)) (lf 16040583343) (lf 52232641372183) (lf 8389566565)) (node (lf 10330573015638421454856) (lf 7010609527555859234970) (lf 9298167940976811278492) (lf 1843393)) (node (lf 53330676293649) (lf 1581245) (lf 129757741613220) (lf 3309867))) (node (node (node (lf 22541129293829) (lf 3424615) (lf 22541129293829) (lf 22541129293829)) (lf 11879653543) (lf 53331750395921) (lf 140203773485287)) (node (node (lf 1220629) (lf 1523770) (lf 1220629) (lf 1220629)) (lf 132503030849709) (lf 53332287348761) (lf 8523833403)) (node (lf 33537319477269) (lf 11658900734477227884572) (lf 1144036915530088606) (lf 3326217)) (node (lf 1335331) (lf 125908377215173) (lf 130857387704486) (lf 3195197))) (node (node (node (lf 110512261177481) (lf 3506545) (lf 110512261177481) (lf 110512261177481)) (lf 90673421238059478307651620) (lf 5839167571) (lf 13577312605488510992432)) (node (node (lf 954848893111279762) (lf 126456051843126) (lf 954848893111279762) (lf 954848893111279762)) (lf 12550824099) (lf 14967070875) (lf 14020088509751603462204)) (node (lf 2214846487) (lf 35738356211743) (lf 15101321377) (lf 3227927)) (node (lf 55528357404707) (lf 127008023060679) (lf 109412288176133265261609002) (lf 3227975))) (node (node (node (lf 918828891648401540) (lf 3539325) (lf 918828891648401540) (lf 918828891648401540)) (lf 8707709976289488437388) (lf 51133264076821) (lf 974931)) (node (node (lf 118209782161559) (lf 123159530176596) (lf 118209782161559) (lf 118209782161559)) (lf 1499289) (lf 68725718556701) (lf 14093884494345342271550)) (node (lf 14966579355) (lf 105015911309487) (lf 1876069) (lf 3178785)) (node (lf 30239321546787) (lf 110514207752328) (lf 68727060930637) (lf 3342673)))) (node (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 15906513101) (lf 1957999)) (node (node (lf 14027202705) (lf 117659019165736) (lf 14027202705) (lf 14027202705)) (lf 62125695688745) (lf 103367511405016791359471638) (lf 8523800663)) (node (lf 10268876937) (lf 9224218816401005428890) (lf 69825498701911) (lf 3227907)) (node (lf 123705863954589) (lf 55530505183301) (lf 61029808365639) (lf 3309873))) (node (node (node (lf 22541666230281) (lf 3359083) (lf 22541666230281) (lf 22541666230281)) (lf 1400875) (lf 62128917192721) (lf 1080995317913796782)) (node (node (lf 46731190542357) (lf 1753174) (lf 46731190542357) (lf 46731190542357)) (lf 132503030833297) (lf 48933972287513) (lf 17114816731)) (node (lf 85837127663781805736230924) (lf 139100906021037) (lf 53332690051105) (lf 3211535)) (node (lf 6644097059) (lf 117111747289221) (lf 62129454243941) (lf 3350935))) (node (node (node (lf 900812294115631236) (lf 3424627) (lf 900812294115631236) (lf 900812294115631236)) (lf 103915460059301) (lf 5839151123) (lf 16175194349)) (node (node (lf 17044108140563) (lf 109964048269376) (lf 17044108140563) (lf 17044108140563)) (lf 11437260579116744491030) (lf 53332555817045) (lf 16980484285)) (node (lf 4228112411) (lf 34638576148527) (lf 6913040483) (lf 3408153)) (node (lf 55528357404677) (lf 1646665) (lf 16040943787) (lf 3424585))) (node (node (node (lf 1433759) (lf 3441023) (lf 1433759) (lf 1433759)) (lf 7449485359) (lf 102762089264516544363790356) (lf 1007667)) (node (node (lf 819742003801809042) (lf 126458199326806) (lf 819742003801809042) (lf 819742003801809042)) (lf 105565331456152) (lf 121510733455517) (lf 17114718399)) (node (lf 35736342749213) (lf 140200551866527) (lf 64328745918501) (lf 3227943)) (node (lf 56628540153895) (lf 181426532859980) (lf 68726792233005) (lf 3473749))))) (node (node (node (node (node (lf 1335443) (lf 3473751) (lf 1335443) (lf 1335443)) (lf 10847144912193109418018) (lf 1679437) (lf 139104127639725)) (node (node (lf 3288473609) (lf 105563317338136) (lf 3288473609) (lf 3288473609)) (lf 12819243183) (lf 121510330785989) (lf 2056419)) (node (node (lf 18143619768341) (lf 126458870415456) (lf 18143619768341) (lf 18143619768341)) (lf 94905178115550791936065562) (lf 123709890863261) (lf 2089185)) (node (lf 35736342732825) (lf 1441187619047702576) (lf 107598678058756990325784612) (lf 3408169))) (node (node (node (lf 11074117765) (lf 3391845) (lf 11074117765) (lf 11074117765)) (lf 26940786647049) (lf 14832738445) (lf 69826572574767)) (node (node (lf 3422740499) (lf 138549740404776) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 122060220809366) (lf 2056315)) (node (lf 10404368998033204142098) (lf 68723839311931) (lf 12913153249393756520478) (lf 3326211)) (node (lf 106113677893777) (lf 55531042021381) (lf 108203214755541699262988326) (lf 3473719))) (node (node (node (lf 9740205152083120300036) (lf 3309935) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 102816082665643) (lf 123709085556881) (lf 62129856946257)) (node (node (lf 117108257235091) (lf 2064508) (lf 117108257235091) (lf 117108257235091)) (lf 3691405331) (lf 104576584825608357357961242) (lf 2072701)) (node (lf 121508719730837) (lf 1135012671898615964) (lf 53332287299617) (lf 3457297)) (node (lf 12013854883) (lf 1026937276696404100) (lf 57731273269289) (lf 3506497))) (node (node (node (lf 9887797121270329483268) (lf 3219847) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 130304812884133) (lf 14430134419) (lf 974965)) (node (node (lf 47832447000599) (lf 126456722931776) (lf 47832447000599) (lf 47832447000599)) (lf 12819292327) (lf 53332555767885) (lf 69826975227967)) (node (lf 86441664369572614550798358) (lf 69823216672815) (lf 15504023779) (lf 3195163)) (node (lf 125905692565667) (lf 99135164195684672269221896) (lf 68727060930667) (lf 3195211)))) (node (node (node (node (lf 1409359877) (lf 3211615) (lf 1409359877) (lf 1409359877)) (lf 127005338427555) (lf 6241755205) (lf 132507057627309)) (node (node (lf 82209907429036952849055752) (lf 139648178307096) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 16040452267) (lf 117112082825364) (lf 1859763)) (node (node (lf 10330320810210796666888) (lf 139653412798566) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 138001528610971) (lf 139103053717661) (lf 2072769)) (node (lf 35736342700049) (lf 12953575585) (lf 129757741858980) (lf 3522857))) (node (node (node (lf 13221798021) (lf 3539301) (lf 13221798021) (lf 13221798021)) (lf 10920940888539839889416) (lf 53331750395977) (lf 13503521126143666995246)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (lf 91882494582086001678942224) (lf 48934106603593) (lf 8389615675)) (node (lf 120409073868947) (lf 68723839311901) (lf 140202699579551) (lf 3547567)) (node (lf 8265006124671624773784) (lf 117111747322053) (lf 127008828350631) (lf 3391803))) (node (node (node (lf 110511187370117) (lf 3441009) (lf 110511187370117) (lf 110511187370117)) (lf 1053937981860438178) (lf 1080978823225868432) (lf 62129722695729)) (node (node (lf 117108257235077) (lf 109963377180726) (lf 117108257235077) (lf 117108257235077)) (lf 12550856883) (lf 14832853147) (lf 14020088513050675347516)) (node (lf 8117414155484147122316) (lf 35738356244511) (lf 12986944728738332016672) (lf 3227925)) (node (lf 1351717) (lf 179226167279687) (lf 62129453998121) (lf 3227973))) (node (node (node (lf 112711552868493) (lf 3441021) (lf 112711552868493) (lf 112711552868493)) (lf 8707655931444491223180) (lf 51132995624981) (lf 958515)) (node (node (lf 10256777044239291965458) (lf 123158724870216) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 1581239) (lf 53332555702301) (lf 14093884496544902529086)) (node (lf 14966595743) (lf 106115691405487) (lf 15504007331) (lf 3391773)) (node (lf 125905692565637) (lf 114912455614661) (lf 68727060930661) (lf 3342667)))) (node (node (node (node (lf 4630618117) (lf 3375457) (lf 4630618117) (lf 4630618117)) (lf 1035923583082487970) (lf 7315496973) (lf 139104127393965)) (node (node (lf 14026940553) (lf 123155772080156) (lf 14026940553) (lf 14026940553)) (lf 8781505959783715651750) (lf 65427317907479) (lf 8389566549)) (node (lf 10330573015638421438472) (lf 9224227824150620029098) (lf 1826911) (lf 1144052859925168320)) (node (lf 87046200935750735069642768) (lf 1581217) (lf 1892455) (lf 3391789))) (node (node (node (lf 22541666164741) (lf 3457383) (lf 22541666164741) (lf 22541666164741)) (lf 11342766217) (lf 62128917192777) (lf 131407411994799)) (node (node (lf 15944596496403) (lf 1572928) (lf 15944596496403) (lf 15944596496403)) (lf 97318390276241) (lf 48934106505241) (lf 16980599019)) (node (lf 51131384569877) (lf 106115557187757) (lf 1843297) (lf 3178765)) (node (lf 2617548835) (lf 117111478853765) (lf 127008761233574) (lf 3277117))) (node (node (node (lf 110512261243017) (lf 3539313) (lf 110512261243017) (lf 110512261243017)) (lf 90673421238059478307651596) (lf 6107603027) (lf 13577312605488510795824)) (node (node (lf 954846693886673028) (lf 131953610063926) (lf 954846693886673028) (lf 954846693886673028)) (lf 12550824083) (lf 14698569883) (lf 16980599021)) (node (lf 4228128799) (lf 69823350956087) (lf 15101305041) (lf 3277079)) (node (lf 24741763391493) (lf 14362935495) (lf 16040960235) (lf 3342663))) (node (node (node (lf 148437157003280) (lf 3359103) (lf 148437157003280) (lf 148437157003280)) (lf 1433647) (lf 51132995510293) (lf 974899)) (node (node (lf 118208171532435) (lf 125358553464916) (lf 118208171532435) (lf 118208171532435)) (lf 1581225) (lf 68725718491165) (lf 17114816751)) (node (lf 14966579351) (lf 105015911309471) (lf 59930162520101) (lf 3195173)) (node (lf 56627600613411) (lf 114362699792520) (lf 68727060930605) (lf 3375445)))) (node (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (lf 26940786663461) (lf 14832738501) (lf 62129856929895)) (node (node (lf 7674638256168252833928) (lf 123156577386536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 62126769446959) (lf 103367511432038939215052822) (lf 8523800631)) (node (lf 10805780617) (lf 9224227823600260169882) (lf 53332690001951) (lf 3252619)) (node (lf 123705863954585) (lf 55531042054213) (lf 65428391780423) (lf 3277107))) (node (node (node (lf 40133852274697) (lf 3391851) (lf 40133852274697) (lf 40133852274697)) (lf 58827831861283) (lf 12396644407632368042000) (lf 1144046262788374702)) (node (node (lf 46730922074117) (lf 1835104) (lf 46730922074117) (lf 46730922074117)) (lf 8855301943827497287824) (lf 53332287234073) (lf 17114816699)) (node (lf 88521223397525) (lf 139100906021021) (lf 53332690018337) (lf 3244303)) (node (lf 11208532131) (lf 125907840311429) (lf 57731273498697) (lf 3375425))) (node (node (node (lf 900812294652502148) (lf 3506547) (lf 900812294652502148) (lf 900812294652502148)) (lf 95119232770189) (lf 14430150867) (lf 16175194289)) (node (node (lf 30238247673875) (lf 116561118134336) (lf 30238247673875) (lf 30238247673875)) (lf 11437512784544503578662) (lf 68725987057755) (lf 16980353213)) (node (lf 6375596059) (lf 34638576148511) (lf 7181475939) (lf 3424537)) (node (lf 10773096719422698307588) (lf 44535120453701) (lf 15772442795) (lf 3457353))) (node (node (node (lf 11678236816) (lf 3473791) (lf 11678236816) (lf 11678236816)) (lf 7449468971) (lf 102762974726248130400632852) (lf 811091)) (node (node (lf 963857191877664914) (lf 131955757547606) (lf 963857191877664914) (lf 963857191877664914)) (lf 1531963) (lf 139103053766813) (lf 17114587327)) (node (lf 35736342749209) (lf 9371810785588483047582) (lf 59930162274341) (lf 3260711)) (node (lf 56628540137507) (lf 1794253) (lf 132507057873125) (lf 3539285))))))
set_option maxRecDepth 524288 in
private def p1570478 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b40a444718cfe11c42c34ac581e2129a561c45508fd2b061e58abe92d318744b44abf87320fc255ec6d10cf611ea55dc45509392ae62fd85f712152ade21b865a956b036c2534ab381b6145c2534ab18bba093a557c1ed0b1d2ab60f1824904d52aae12481cc9553116c28c8498954f21bc3664aa58d521bc2551c06d034205423e7c8610f9d1fe643683990ff211ea399c8610e652a8602b83f8953f15bc3494a9d8b860f341f2849910021f62402c54b0e571cac4024a9b895212ac23285329533243c35188d8952f240c35288d8952b1f241c44a938d5e2a4627886d08fdf1fbc1fe49f18cde27c2495ca6f12560e22547c22b03e60bb2546c115146e0e32545c55d0b82289c52685829513143c2464a878a0a1242542c43907d52a0e53f89f50da12a0640d855094ff1a5c274847e94fb00cc53a4a7b8cf611fa53cc0e301be249a516c3271459292e1cf8a4a94ef27d423f4a7583e608c2539c6cf14e325ec32d4a6f81ce1a941704a6d85760acc03f479b8f3601da535c82b0b0129a60c4855093631b34415c9b11055299e25f8a5294cb1a543b2c5ef0d9d1d7e431875e8e5f1cbc3b2473d8e7a01da531c55d0b4529863e187a5145d1e2e03982728e5b1cb43c54a5f80ee1fc4432873a94bb24a4119478990c61e22520c0bd1481296e4c1855094b308cc1c5892992521e2252bc43703260fb41c58a5592521f72529c4370aa129461928a508fd31fa41fe4a51830e0e22527c78b10a61d824abc9570ff129364138786949715742c04a49873e17242c54a478976064c0884a4589720e7c23e4a4183122902521c4bd1483010c08b4a3f852618fa51ec1d704651fae19183868e470ff439187ea947707cc2d34a3980e609d21aec1f906ba0b7a3b1c8210ec528de494875e946b0cf412582729467173c21b83ea9463159c1ea85b6945f1a8c0fe82de938f1abc1b0869f138e1b3a516c6af06961b3c515c935070d28a62c186790d9d26d634a89b4944f17040fe822c932f19f433b8996944b07f42e3822e9447064c4c286ce900321e44004a2181561eee267813086d701dc1b58741108a1eea50fc09900fd28762b389ae94370eec2024a1983da0f042c84a178c6615b42d94a158a5611942524a1386ae0e1a508c7a110d1283e2b4858c941b033c2474a0b81320a2403f47e587561f9443287cc8e331c643f283fc9413188c28e86f2940f0ab421e865a940b1aa43674a038bae18fc14a828f062d28061ea89b713ff1a342db41b38d3e0d5c31185c5090906be0d78079036527f60438085071527ee0ba84d50a651bd622a849a8de71bd433886f293f31ad418049f78cee19f437849f590de1fee43187fa93e71a7c1b082e093e319f436849ef93c601fc4f6c12906ee0c624f1c24713c527ae1da858c93d3188c32949e7934e196a4f2c7e707f9278e1ba831693c30dec1be807e93bf0f5446149dd8d12129a4edc2490639276606689d78a1e275622f848c93a71d641fe87298e521fba1b8c36f06e1274628e86f0939f05a44dfc319063a05b44df49cd856201fa4e5c0cd02412726346848c938f1bc44e2c97110d1264627485509063264441849c385ae0b5400449c191761a6446049bf851a01fa4dec5670b1926ee309858e8edf21b43b746658bc619924dcc6bf063d26de1ea84a8936b1aa42fd86ce936719ec36849b190a621c24d7c3b50b2108260f182b1041208ea1b8c37100fd26b641588530ff926ae143816d00fd1dc639787709353196c2c589a7909a209e436882688330fdc1fa841907911cae395881a933b1a342b5899d091d269622a848093471d4c3b3c8670ecd1e5e436879692ff25fc3fc49a183d608ea3c8c8670f21267e3468590927324e43b7499d818e00224cdc463016520a643188288f2721143c94999916e1c3c463477f908a1dfa4cbc95b070d2656376899392e2205a4c8c8791095263e312861f131b01dc1fe873d10ce1f9a4c5c4030a2926261cc848e930f14142464985926a0e324c1c7c7103f208440f49818a9621ae435897f90da20624bec45f095125ee499884c92f31954376897792e2212a4adc6ef10ef256c43b483590c620d23d5c72f0f5525d6275818d0a9525ce412897190f221da4b7c83510c621f24b6c171015e03f24b5c187071925a628b86ec92cf159c2da496590fa1e9643187a492c721f44b0c8631009257e230869292bb07f42d2495b90f21efa4acc45f0949255e436875c90b31a14368885910f221a24aac0c708c612324a9c4f50da1254642c8684929f01dc023873b10ca1cc24a6c6a30b4a1a04171494b89b61b324a4c06d04e9251e3eb874580ee1ca43a2494580da01fa4a1c4f10a952506036809e927f071410d493d8c1a163a49bc193126d24ee49a8388927321b43e0493787121b4449ac7c1126721b4435446988d21a4a498c825125f21e4418492d85be24ae3df87a190f21e82494c8630f85249e00080770e36219c39e471f80021c7638f871c924b214c41547c98e5e1f22491c4fb0a161012490c86d0ff1247e00083fd0e3a21843f4491d825a0c7248dc7a105c11e6e39d88650f3506a619d830d04e106760d4819d00fd12160fe85a50d020b7a23ec47d0cda121248cc2010c4a169248bc0eb0a3e0d5448ac49b0d060b82489c43309de1542270c4e10a32152a488c3b50915) (q (ReplayFast.packedGroup 6 0x1cf25d6c325031a0e225d5c22d002208c25d4c3510fd52e9e26e854a974b102c204847c97470a7432c865b050215fc1164ba1806e00741194b9f8866139c2a4440f88fe103c2404b9d85360d341c344c788ae137428d84c69737055c0ac86f086cb1ad42908364967b196c32a843316790d8e35a83630c4e1bba5ccc3a70e352e5e5c6858b074a1f2a3bfc61d0b69131635a869f06960b0c1c487bf0f421eb44b889f305be27e41818b950de21bbc06f80e3050206ec2628127040a1dfc3b54b9586a22d52589c2a903262c4c1c64b938efa081a5c8c6230d361bb25c7c54f0c9a1bca5c6c5e50abe160a5c5c45709ba11fa5c4c6210bca19521b2c3650de12e1e40f878c970b0ec42c649798b8a188c4bc4b838b0608b42ad81f30b692e0603e8079057d2dfe4bb865496fb00cc08b4b7b8d6e180c3704b7986a229425bbc74107512dd60f980db05d92d7e5af84a896e70f2c30e85b296e31efc4b886f296df0d641ad872496db209c3ed4b6b8c22180c2024b698be2196a5b3c6b506a227425b2c1d90b05225e0c98187112d2d8e154819316260e2a5b0c8010eb52c2e21b865910ae213c42a872f1615269e4d3865496bf03ec29984a496bb207c42a4b5b897602f4275847e96b31ad44e84b578ace163a5aac6b516712c4e3e3881f0f861f743af8b1296a71a1c34485b705d612a25a8c56707aa28c42d982eb042608444db863f08ce00242eb8b4f8772163251fc5b3147e16da5a6c3d50ace28c42d982930c7e08542eb81bf0b1d2d2e3768b4992c612624d4c2a30be610dc4d44b47873e161a5a2c4dd09ce1fba5a1c5e30c3a19525a0c6b506a22cfe1c3887716712cf631087ca9677159c3cf87ed0cb619642f1861d0b1a16cc1cc83cb07c9274634e89d096731a6c31186ee966f1c943ea83d096631a8c0fe85c116612cd63ee884e966707f4598c55d0b4d009e0138150965f146c290898c965b00f40c881169657010c2e782329653116423f4b278f1e1f8a592c69f03f2189c16f89650ddd2c8e2f98a48963f12ac25486fb163d295e02182a90b9e295a590c79f0ec12c7e34685b2963b173c21b803b07420fb258dc2a911892c66219898c962f0f2c2554b1594de22f2585c7dd103e2c2a589c19316152c4650088b8961f0f542d98b0d8d1a1292585c4bb0086173c21b8a4307da11dc2a847eb85421faa57dc9710ddd29060c484eb09762bec5204b0987aa0fca583c61708092c161e58a33808612fc5194aff83f22bfa581c7f7102e2c0623e8551073210b41fc4aff83ea29e257ec3a108f92bee21b875f15012be6151865a95ef251c1e94af58ace16442c7842107852bb634f82de959318d42d949ef82e202bc08149e5867601b413549cd8d1212324dcc29f0bce26324a4c33b1291266e31a856d0bc121e637f855890db0adc4e648678492250420248658d861362431c5690d2521861678379137120f6361883d0631217e0948377062921761678379066f1afc18b42bb8096027a159c33705660aec429485b85ae266a429c37100fe04a418a48518daa1b3c27284f70d561fa241fc4cf0d8620fc422c2d506392106344848e907f1b0c004883d05ae0c7241ec12f001120de13886010809208619d8ac890270cec4f7480d8d4a2bb23dec29515e91c9e3de87268f731ef43dc476d8f7a1db23acc7bd0eb11cd63de873487fb204c1fe4077902601da000c81300011c8642287208efb21843be475590c21d523a7c8610e9d1f5643087d48f97219c4f2471b90ce1c6a3dac8670f691d36433874c8e73219c39c473b90ca1cea0b3c7cb02cd023e3e5808e8f1f1f2c3c747998f961e623b9c8630ee51f7643187dc8e9721b43a5474790da1d1a3d7c86d0f5d1cfe410873e9013208440447e190421f823a4c8530e911d0e42987428fdb214c42847df90a620da3cfc8530fbd175643c85d4898f21e4263468590be1a123b9c85d0d091d2e42d86848bab20f42ea4749908217523a3c83f0ba9131e40684c687fb1fb41fe42cd8f3e0b320b3c77302cd023e3a5808e8e871d1c047473f8e92023a03bc74300ed1cee39d80768e4b1cfc03b40018e4a0002390c72100011c9e393800095eb1bf42eb865d0c7d0f7e25983de953b1a8454e49ef859e27ba48bc6a5122d290625c8a4095db12c45764a498d32292248cc6a3123128d63038a3493c70b3c4f149f3858627ca3d9c3790f6524fe145893e95630a3c5584a21828a2882579c62315e315742d24aef87aa16ca576c45501ce126a345c68b00ed2bae30e87008f671afc380471b8e3600023c1c7cb0f651ca61fe87290f051eb643c87ac935702644d54ae9856e01fa573c6c30631254643c895095cb178c13942b5857a0ad403f4ae384920c5a4a0c6c1062d1da602989408e3b049c000871d0ed11f9e1fe862f0fce219c4214ae18d1a16d256fc30d04d52b7628b84a4884f1094213827095b729dc3684ad7859e0cec56b4ad9859e2b5e360824b062d2b5630685948a471494291898c88e311c423d47758eea01da1efc54907be12623bac73b10ca1dd2569c60d15a307ac2ca491b90f2246a567c1fd0c4616a2566c6a90da11dde433877695970f5425547e58fca0ff23a0c7190f991a2e42287408637106c228431586361a2c18a4ac9899e13340a480711385133626684cf063125062258940958f) (ReplayFast.packedGroup 6 0x152a682cc350e79340e0c989d1022a1cbc4414d018d0612724c9c6f11326152a67fc45f12b225f46548177091a33f6264853299f717a40e9891e99f31a8c07383cd15752dfe5bf86ee99ef02e405f871a99eb138c4c64b358cb62cd41f642db8e5e1e3c16d811499e702d40874cf19672188c5bf4cef819a1242676c9330f0d33ae4b88b3896db16045b683e499c71ab45548ce30da133a635686d0882b1b44367841509be1fa2673c65b14e229cc42b84df09da1aac3e48387071a314c1a981951319339615381950719338e49988028e571cac2a44ce18a3e14644c64cdf8cf21602538ca710da9337617484a699b70d641ad898c99b31714312865899ab179c66a4cd7853e26e44c68cd58d561b3a669c18119a3189c310898c950711542748a82930326043684ccf92e22a92666c389146e0452665c4370b8627a2664c0c9198f03440044cc58312250a608cc1107d91b161ff84010ade1b143494c6d98da2062661c5ef0b9229ca660c29d165d32fe2f784371496264440f882c997b159c60e4cbb8b860f341f54cb9903e0f7c23d4cb78d9a21ac2a4472b8e561262531c5bd0d36188c5314af38b7a2bca65aca0506ae24ea659c3990b0132c6196838685a30b4410882ec98bb317424f43c38786184420f8caf8dc232b6343858e995710dc2a74ca9895212940bb80a901f925de379897718e1329e59c86790b4532963268b190d621bba651c7c31036213c43e838b0de627440c181950c4e1884359898d167a2c6420a854898f31ea43d2880910fa31e2650c9830a9d327e2b384010c0631de5ab8c770b19327640b882312e21f24379864b0715326e58c854e992b184c64a4c9987162fa432b4c1586b2189c14f8c150de52e7e273839b173e25fe4bf847a99171ac46454c9788aa126264ac1eb16ad324e1ac829f071532465d98240991f117c2454c8d8c462ce437986b1165d322e359898c991314745978af7073a0f92643c73d0f6a0cd2642c56d0d25320e27d848c963310f458c4c8181ce12d45378683093531fe33f858898fb24bc2d14c7b896a2ef43df880112e231e624d867b13a131de01783c298eb0f342d14c7393060e2a638c4370b9e1962637c5f30ca9255e4ab8a4698db248423f483983260e2a06cc5a3107220d4404887d093219ec60f40d581aa000c06c4c6b8c92160a634c4ff0809319e073804302253196210840498c70f04015859498c3064c1548043086e173c08b87610ebe1fb43e1881b0cb20e2c375854e96c3126c5b0811098bf06240884c5d901220e2527c233149e045252bc4bf14ad316e3cf881c98b30aa45954c5783ce31560f78008925324a41184a5d94ba0e32629c35518a3060c1c44bf7864e22d25f4c7ed0f8929de34b80bd09ea29dc5fb48db97d2236a4d6c699073e173452289ad0b1531361458c4c95c70b545714c4f85ae04ac18c4c4d838a093a0aec13b027a057403387390e79312e1e78c498faa1fa2623c5a50b4607ec6214c458ec6207c0888ab30a95310e4a383ce98831f7c3d34c3f805a0f1261ec841083e273261dc0370176045a5fdc67d0ddd17ae2f58bfa98730b44169800881c303940708926986f076415185f3151530d616282c70e3530ce1da859118631a342474c2f8d9a1aac35687ee985b12ec402880c9857261436a4c09886e12f402186970bde30241cf86790b022db41f64c298dda25dc3294c27940a30964bd865498471d7c40d4c218fda196a60dcc1b0bf6249443886ce983f1a7428e86ec98071a542f78c02983b1a74400897109322dcc3764c1b8bf62d9260cc5b70b660a4e14982148edb0e7c2e685810cfe11ea2e9c303014a0c0418185d3024e1db43f74c018d2e115c2718c010da1305e28b8498982b25dc32c4995932a1522606c4b10d2e13a4366886910de21cc40087fb103e30344644c1381f2119c4db49a589622692608c79f0ff925ae154896a958712c45614c0f897610f40c88990931f196c32a843d0866263a602c69709d23012604c4bb0bde172c021839f1811303627484550d3a147453f849b020e152a605c36105862d644b28a6e98131a5c27484370d9a0fb43ee886e980f12ec53f49378d2e13a449b4b5585860d84517896516a93016357832703260aa44c286d098071abc19382a91445300643787fb08f52ffe1508a2297fb04241714bfb8abe2d925fcc2c90ac21d2a5fbc6af0652254a5fac55f0b010d76161835c86bf0b0c071835e97e719fc2d34bf18fd2158438f430785920c1a16dc2db04612fbe14d8359070d2fb63c8873c97d715bc10885b497d30c9c45b42cb85960c025f3c45708f518ae31586ee97cb0a9c5f1c18f07192f860c080e302292f7e0ad830297bb13cc2fa86cc97432e841d54bb38ac22eca5edc4650d252f6601f811697af200424e4a3d97aa1c7c01b8a3c97ab07440fa822c97a7063c3924bd196ea04525e7c56b00112f3601b81db04652f2e0388030979308cc0db8230978f2ebc2da4bc5840e08c25bacb7504610d7e1af82e0972f2e345cb85f10f952f0e2f885e50afe1fbc393845901721202165c2cb0e3d297e52f843e9783195430e85e0977f145c3784bbd83260e225ddc42d0ab1061601e8185022d2ee630b8bb78c0e10125dac36906ce1cf25d9c1d30b052ec601e818f022d2ebe0f981cf04592cf632d8b3d087a))) (q (ReplayFast.packedGroup 6 0x26ac0a6830f0d2529b6124800513b60cec5718867062a1ae461e850d00e604a4066848b073210841dd878b04e2073c0f182b514da22dc46388991b6636d66da85cb0b9e23c26dac90b0b9a23ca6d9c885118a36cc3c38c59117136ce6a78827118217bc2c543af875e14342454db1837e071410789e510a536be1db80d1091d36b60f8802107f136ae5188b5105d62c7a6d4c6670ce21b3a6d3c8c91b4b1c1c45f4a8580822a126d1c14b029e024403a4aed86c22bb24c5c4011315276e19d812d0d86270c4ed4b2981722ca2660c2ab1981191e32386270aa215240c88b2e866f0dcc19b49a78c46269a4d4c699073e26a220ac71f082936860778d9c9b3f01c413a4d9d832200f408a4d33924224cc69948458d8221126cdc24704d53666361812d063125062ed8940958b119c5624d978d161d5c0774d95977a333e66787be9b271aa45258a050da217e46c8c4df1319360602181148eeb36045a041978eea065a526ca4d1491363e2ae869f03fa17042d3883b106a1eac43e8d8d93ee28ba555c2d50ade078c5554d8b9abe12326c4c45f12b232a40bb86d5000603f26c3c09304751dfe0f9877e9b0b092c30086330bc135ee09688649acb1a342c64c3198621632689c03d1a2525ee34c897a997f1a5c65f4c7b8d3a31ea4d4c1d91351318625f8c60981317246044cd789d21a5c35486d110d225c460f84ad1002115434e851d093221bc3fd847b10e6207c1ef89d105061bd40b0854b0a92022c39287d507a2102439d87f10c461102651c51d19452f0e1568cd68afb15f45e14d13887a344a585c5cf161528962e38a24997f170c65f4c7b8a3a31ea5d1c5cb17452e5e34c8b969353173c4d444d98cea136262ec4b718b9350e34e8d649a5f1a646974d338d2e34ca1e1c3c3078d330e34a8cc2922b1a9448a4c818d4a3202242c6a309092e7e25c8b9e92f31a6c4bc476d8d321db260dc695183534c63468d7a957b1a5c55e4cf98d2a350a541c4ad150526ce34b89b290a70ce4429486785aa219a549c3291525336614e8cd8895f12bc67c4c018d5a30025eec69717b904be361812e94971a5469845bf8b7e292a46dcbf711b5131e35984c6970b159c5c24d838c162e126c0c327118d273e03c89ce93371aec4cd4ac98ada2b226bfc5c5055208b2682c03d006e3412512ca25164e0faa590cb210229262605a89889ae7092c18e4c5f81ce12d462f4d6f886e170c1f24a118d5e0d2c5084a37946e044241ec1fd107914062808404988317dc6b7483d8b8e3102268cd73117109663e1838a80d701ac001802f0042097412c82610632027c215814102610a360bc84d10a6504be09782d7000e000c201883d051a0c723ddc7bb0dc1312e28e851b1895283e1da8a0e996f03240044c898b9210dc25f86a90bde1b3465b886f10e221cc29087dd0fda207c32985510c42189c0c88c889afb1aa42f784ed09be33446144c778ace16cc51f84010bae31da6bdc48b091a00b405480089af313a445d4c11982211ea610c5e3184135de34884a49aeb25645af8c3f87fe13244ea8c3f091535ce45e85c30c4603626b8c56f041616d26b7c9330da535b621c81950aa135ae21c854e9ad31a5469884149acf0e741d1891e9acb14744e8867b0931358e35486ec98bb1a8c1e680e718ba168a6b0c4bf086e0622525c69914952af649089331579216e095885a9abf1434435c4fd08091b56247848d083e0f120c4c18909e2154443586d38daa19a43694d5d8e062322418c8310ca9356e38488c89ab3230c6a688c09aaf17dc5024d3d815e34f26a2cd45118925ee2f784e90caa25ec366496987aa2bbc4b484a49aab1a6c1ac862d0ddd354e20e845098db06342758c6c9a3b1aa42f78d1c9aa31a542f78c269a371a5468d4adb8d2e2b6a46fc421079122be46f82a5115d346e2f78d1b1a99353e34a88c0851b0a341274d4d8d2a17bc6a5c55d0b7a160a6a4c4090b1131b6636854a95071a5c5414d438bde1aa46a14d478e1623126a2c8bb117e22f446085ef1819350e366869b0c4621a44978d418aba16f42d24d3f83262efa69ec17101fd28461618327145e28443684d3b89e2260269cc6a9152125fe4bf85488bbb0b3c2b385b7147e16cc10886c10bae17743498b570b1a0c7c0588b4b805e002250fc6a90d3a17bc2e48b7f0c42189c34a86cf198621a4218843b12e2148c37840d9879a1a74259851d01b219e433f8b4a82d305a450f4d3787aa16e25dfc043097e045a26cc4530cf62efc26c4d35851a0a440e64bdb8d7a2f6a699ca7b0d9934c635585e90d9d34be240867f0b0133a621b854897e3157c5f840f581ea25f2272c4e519d134b633e86ce826b04d409b85509a5709ec2a8854b011a0594392419b834e066c03f4d29811202142a74bf397e612624e2c9c50ddd349e3df8bbc8bdb1aac2f686ce9a4b064c1c64d238e46348640885289a3f179c5974d1d8b7a33c268dc82b140926ce499892109d226cc6034d198c52263268bc72f0229345643b8bbc93730ab42fa89b89a27064415581150cb61fb43b0492783f207d44934c2398460452688c801093d343e0bb80fc9a1b0e6401983f498831a8c07384b7079a343424e86830cfe0b8c62085a69a1b1a8c40588070f561f7c17186810b4d2c7e1ea8b1e9a1732a42a9848c9a13064c683c4bb09d2) (q (ReplayFast.packedGroup 6 0x144ed824900be0bc40f181c3039e122413882990566197c450885d118a17bc2e588c90d5222941a48287057e02741e385b50b6e18741ea8b7f114f1a7445e43c7917617bc00288b9078e292420288290d82213c5e048a58492217456c828917d5228e41485828847092402f833b04e200144ed840510ce266c21148a184920cec0e182d511421afc18b86fd0b690f1e45d85ef13820f1c45c842b1492136c4d848a18492017c19d82710566078c32f8b810386108c57186c1051216d232fc1c30cbe16d2244c4891b6e1ae4463489d89622272244c00513b612245dc88c6913f10940a6489d88aa039c24e489b8d0219cc16f44898912231a3dec92f12e2298c5c883cb15b9142655986f085130a2431f44898492017c19d82710566231445b833b0d721b8419d824900be09c415986b904e6078c16a8317050e0afc04e8095063a05cc1a481c300b600144ed82f1000e142428883c9080a178437e837f0c821a4c23582f51612122444588f111ee24145b188a089132264243c885117222ec45f839f14ad0e4e5c98b6e80bf00144ed833b00e6017c433437184162aaa134c86d15590826138826b0bc6073c2c1414591921aa459c8cf110f60aa44138d4d11c9016e02d82d51b66092419d890d0d120c5c6db868d00be051410481bf063a05cc134827106e60dc41c984870e2e06940ce837505f9121e4f0837903420bf21b9c7bd0b690dc6243803304920b5419d805b121a1a2418b805f0412073c3468145000a276c17883491b6e1b541b889e106e61c1c0298899118a226c45b4371800a276c16a8db318ce016c486868904920cec18b8db7063a05cc02f82f10d1a051410481cf04d209c42438371069214d44668489113e227445088a7114a22a4451888d12e63532244c05b000a276c16a8db318ce2434344824906760c5c6db831d02e6017c178868d028a08240e7826904e2121c1b88535119a00cc2f1834909120db436a81cf1192238448088ff11fa1aa446e8b3891c3231c46286a911ba223459c890691bb220c43d878f104e230c1178d4d03fa234a466c5050ab10dc604b837091370aa411987890f8636e2244cdbd0911121e19d805b121a0b541248689062e017c11a8c67063a05cc1348271041206fc346800513b60fe420e84050bae121c1fa43718bc60dc440984899b8622da243c5b507b509a64d5828700fe025404e823507f1082619d890d0d1a0b541248689062e017c0a2831d02e6319c1358d35039a26ac159807f012a082211ac489090e0542104c2e713de272c17e414584920b540f18aad046a073202dc24906760b540a2868d0d120c5c18e805f02e6016c0f18aad056e34d403f405b867600144ed824905aa016c0a28689062e017c1788db70d1a14146338db30e0e082413442f183ce2514139420985aa092418b831d02e614d410489ab050e156404e807e8413092416a827104d606fc10442698e0e1c5445b88990692231446182a91192230468e88c680b7319c6d982d5049200144ed833b00b603340a2868d0d120c5c18e805f02e636dc1788dbb04e209ac2f18945039e06fc6de89ef1b7e27841b98aa3034214340908405006609a46e188e311d2238446e88cd1136239c2598437079a28926e1c8871b83231c6a788c11166226454588c29b7f0be438b4dbd90ba0db438b4dbb82e626ac143807f012a048417489ee85e3017c124833b155a0bc415b89e1084536de16a824906760c5c18e817300be00144ed8cc3856a29b202dc33b00b62b8c344890c987b0d5c4594b1b886e330a443cb1b1131016e124805b056622dc19d805f0492221c13981cf00b626ac61e8173056a0a1c03f82b705320d246db8db9871e22fa6dbc7c30f122cae44288c511722cac44c488780b6017c4d58c3d02e60ad412482b31b660cec443885d0e2d279645e888d8d522742443c00513b625142f1805b00be26ac61e8173056a0a1c03f82b704920acc14c834918ce279405a8887111a22fa443c8e3110e2382633c45f121922361c787c30f8a1d7c3f6888d117210dc6db865a911b22944468d3f11e5221e46288b9096610dc6db865b10ae1f243978899071e221c63388cc871f0e3c1c54db78c8636d42e488a0987b092400289db06760534422850d08092516302894493cb092402d82b3050e26ac02f833b029205cc03f82b705f90e3e0c9888484131a4c501820884d31b042eb8693041316ec22f83d680bf092400289db06760b54039806d080a0dc44f08571108a1b040b9881306fe34d414a82690bc1016e124800513b60cec02f81e3155a2794039805b080a0824422817300fd017e6d98249000a276c19d805f10ba217c1b6837500fe01b4536871680bf001402f824913b60cec17e838f06e201b41388a6d187a027a6d9c00513b60cec35c850f17721b8261ec41d089929b6138860f106d251630a8404921b00144ed82d5028a0ebc20285710d821a4a485c9711213231459c88c288470a1c21146d58daa243448485c5121524362e085cb12191b5645088a50b7a228a211c2b306fd0516124800513b60cec16a8a6d028a079c2b58d3508460eec2028605108a09cc0b98944884715ac0f3848b0b2614343028404828b29b4124800513b60cec36a8423091614340a288450809108e124833b05aa00141e28421083e108c3c582710386) (ReplayFast.packedGroup 6 0x54417a80d6850f270414c86d5050d086610c88c0850f23044628219918623242f781cd934e352a08cc33b0492017c04e809510be05540a2834915c61a9c200885d0c76122402d800513b60bc416a826b084e06fc1768297023205440ce824904d627040e782710bc623140e68d79117d0736366886f1052356208cc005000e046406b4155856a183c13841458676017c124809510be09a442e809d0802122400289db05e218ec08e8155028a23140cdc5ef1181055619d81cf118a09ac14c8878828b1b5444c814505ca231208ec36d02390516473814511d1025604e84010912016c19d800513b6092402f82f105aa0254159833704e209ac2f1860f039e18ec08e834902aa235c10c88d282ab270446088c5118623243118d4b0d461aa457d8824823b092419d805f056609ac0df809d04e21074213805b000a001c14b88530336027c0a8811d01ad025604e833b0492017c04a8155039a26ac14381e304d209cc094889e850f025444c41cd955a22620aac0950676092402f83150252055204ac2490676025414381cd062a04a415a88c4850f025404e833b0492017c1438270839b025404e833b0492017c0e68273050f183c46241cd93560a641a48095013a101c244805b067600144ed824900be0bc40e788c51b6e1a9c35f830f029a052426d8507016a22fc10e86c71b82230c45988bb118223242f4869b0aba17040fe8a270f0a1e1c49789711242169c3788a4518950256244833b000a276c124805f05e20a1c0e688c305522304459809511920d5c68e4095867600144ed824900be0bc414388c305aa12240e688c111661a8c0fe805b1176157404e81cf04e6107421288df0bc60874321826b17020aa436a86bf062e0c741a489ab13c2054404a80b5078e22fc274848711720fcc1e585a7107620cc49787c91a66212c1c585470cb50a1e02d833b000a276c124805f05e2270424488b70552222a04ec48900b60cec00289db0492017c178840510ce15c442286c10252027413982710bc2073c14c82b5050e270444484230c822174462888b9182230c45985ef1515108e04e8249067600144ed8405108a04a407f84229113092419d800513b61014422812900be05561348898813b017c124809d02aa073619d81cf04d60acc45b4155813a22dc0aa800513b6178c19d805f0492219c1a4848900b60bc416a8337023e073210cc8d511b235343548ceb1049073646089c1039a352c46141cd904a25c446188c90d522ce20aac00513b6101430088c4813b00144ed84050c02231400289db080a0cec02f8249108a04a41348899091200144ed84050676017c1248845025209a443383490ae20bc416a82a9013a05540e68d350432217443cc8c31182347446442e58702051446141558676017c124800513b61014422812904d20bc4300809d0daa12241c085e310ce0d2436381cf1186051442e8dc2813b00144ed84050c020cec4338349010b055416a824906761afc18b89e100be068c00289db09120214135805b013a025404c82f1000a237c45d82e5090e0fe445c4487917617bc15485cb0e0e22fc25c84370cb6213449088270ed90f1e510887885cb136c27482dd90f222fa142c2e50cee0b720aac1a3023e0dc42b7805f04920cec16a8155010a099613581cd050a0afa0aac0050676276c124805f00b612240d180ff023e0b5403d807906fe2b8c43386a7080e0554042826a82ab02042b78265039a07cc0aa88b286df010c25e839f04621e1c49088271a5d06ae3e4883882ab17bc15485cb0d2a05543d187a70f421e9449987ed0f7e21f43668655071623245c4869f0c4e1bc45cd84c31319055645d81550d3e23220aac5ef0b961a5416f82e502aa23220d3c78f046105561548b7f0c4e0554668873d0e8a138c61a8c2f19da2eaa0aac15502c6333c1c541a3867600144ed824900be0bc4460415980be092419d8273037e0f1a042c1bf023e021207fc33b0492217c07f82b505aa15bc10881cd023e0dc400289db00be0bc446088c5010a226207fc33b000a276c124805f05e229b402d8249067609c416a856f042207340e783711182231407f8898823f1c540ac805b000a092419d805f0566276c24486c7023e109c2894159867600144ed824905660dc402f8a6d05e2016c13888df1b620b5419b84890356068c0cd81a71aa601641b7829715c6219c30e86a7080e23140ac88bf1132270413581cf04e2178c243888b111e22242e584e912f61b34434886f12e220a45c68209198219cc3764487918222ec6048b09117105666a28884823f0014003815105f2035a042c05f00b6073c0e181e3067600144ed824905e20f1c1328a6d01fe237c04285b50bae1014213841d05fa0fe408f811d02a1021602f805b0912073c0e181e3067600144ed824905e227041e3826514da03fc2f186c705aa001c04286bf062e0d241bd89e102b2228406b8151033a121c45b48a1839e06840a880b50e0e22e445f88bb09d226b20acc4270e0e144a042c5cb116e22ec44388b3119222e4354869f06ae29245bf8825105e20a4313862112e21f243c7886f154a0e2c11986cd17ba05642618085131903fe2f182490676217442f82ef01fe22dc45d88b9149220bc3c78c590cbf0bd444240ff800e16d42db85d707aa18fc14a82d105ea03fa1e3c05b0676)))) (q (q (ReplayFast.packedGroup 6 0x21cc0c18195103e26342178548994306640a442179942085a563c12b158e01fa304c6090b1d328617681c5062d325e27f814a842f0bb418b828b042d31e628e8c67831a0cbc69d418b854e2dba0bec17d03161c92628c35b18a130be28e8c96984b1c945b7829b07152f7e463832d11550c8e45a8323115511c61cf8827124211c45224bad8306152a5accbf7118d1bd628e8b5912c61bd202ec07900b92d1e22a887b110224844048cb8961703145a34877975a21dc5b34a8188c235ea473c21306ea0bb22e9cbdf0ba5190633886670c810b4e0c986710cce12ec27489370dd22602059c2d308ce03e447380b2804719d43338399004611ec1fb87fb085a2a0235bc6b7190908462b782109537064c44c88c5110e2d8c3738b0a82df2a6c255817502de0522453c8a71191306e09580b28093032c02481a1024128361e08a0c981302d456d44a389461c025e5c6bd0a5a1c025e0c41f0a2528c60658bca937707ac4dd405787aa015c5188b1f07ea082c078884497570d4c14f83869727068403f4a258cea19c433388710ffa28943664b81831a26144824b7b89fa286a5b2c50f19dd1da615e81a10ed11ca63948206968f032c0044aeb95d6195a108c2110b6d289623d85e314492bee61286ce95db0aa46384a998cea199c1cf84b908f5235654c869b0d3e235254bc3d5140216e42db80f1023615b42b7800907ee0fd431f83b300f701ec22848d1952e1a7c34e88d0920719cc33385cd168d23f6481869b0d3a23f2483c45f120d2b76288877890bf056c42f4aad9952123a555c12d08092a861bc82cf05d92a7e19f8318875f117c1d74a9188ce1a4a513ca1b191d28961cc89bc944315ac34943bb877618542ca49f5876e00221dec50d077927be3c0820693d31cbc06d811493cf1afc1678692846f08dc1fb49db8ce2199c3b2490f82c20452481c903121d273e2b381eb0b21240e3508902936b06fc10a49b1854a34924d6c2e70b6d269e26d84909347064c65083889337117c6c484a892e70b5c004492d9a1e1292494c3b51aca2442486c1eb0ace24f2483c3410a1e1b84456848b0c2e0f12482c6710cce2a42480c50511ff117c48848f18ace18344f548e98d7e0b5454f48e793f6129a472c61511c1238e02683b3088a0fe21dec0d1077a1242470c1ef077e165246fc4cd0809237656c840491b3143c491824b1121235e1cc849091a7145c37948b1803e1242457c111156632aa456c48b005a1232454c9250b0100a60168029029d22962b38b7b147d22862b686c11b09223e30883d512fa0bac2db488b8a5613e4444c4651af5219e339866710cd21e62e5858290cf17cc2e58b6490bf029409389a301dd214e1ea8a3105ce1772422c3b9001120ee66489d48ef31ae4370464193021b44374893a8c770ed4248440b8a96102c2a746378eaa03ba308c56f0d1a0f544db895916be132469845bb8a3a31e214ac2950715132e19e86e089871df45b74489879a35ba243c195055a0e32226c011129d077e000877903bd10a615285f7184d109e2fa86d2884701c40a743c785520e1a1b6c32f12d50cde0fe8af2808b1ccc022430f88aa147463642f18d2e0e7c2f7847b13ea1b32172c65b16ba32aa159c1c504290a5e354884b109a25c449986ed09861b4214acbe90cb10a1e2f887ee84d307cc4944265865a306a126cb0d0b7509261508d24846b06543a241c983fa0a120e1c1e91b3d068e1618aec82ab0a841968357023e284c337892c828b028c171411f9426047649a8a0482330b1c06f82e2812700fc1f64075918e01d438788b680eb231c08c811f0dc61ae419f82d50c8601d43708511028a15c412685e101260c5a06bc56b023901d6386807481270a54320407585aa1ae419f86430702035c0a2824d062e211409485710d26100c04286e3000a178c301815511be01d4179837f00f6354c46081a315421b6c04940758dc60e04002807482ab0e0406b81450c06093419f884502520b5435c83170ae21a4c20180850dc60014287815500eb01d403d82f306fd055622f83db0c8605546a9844d00aa026c11a83f482ab117c1ed8381000a05541e2823507ee0bec02a81b081af021419f86b905aa0ffc288870d0dc2178c3088429084210740aa86930392070c0e58317063a04a42458381049200140038aa101ae05440d889ab1b0d092646081a38702230c2de862303460a9445788ad0b7e20a442788b1086e27a20d1c5bd0caa213441388bb0b7e22e20acc5c9086e279a0aac6e307020bcc17d809308be0f6c1f888c309a222fa049c2d5000a001c06b846b02a2053c4e781b113f625b404984ab07f20f620a2c085067e1ae416a8005000e101409684ff063a368c0e5895f05f6035a08fcd5d118d04760f2858e8233190c2b7820b0b6a0bdc17988c7013b15bc16a86b90d261c0c19f86b905aa280c04e40ff886e194a04ec56f05aa1a2437084cb0a22101412688450bc218dc18b812906fd02661968cb1126a26d2042c05f06e2226402f80ff023e027419d81a302b2183c45988c5116e02141a4835715c61afc464409582c2044202fc4890676092404a885d00be027442f8155023200144ed82f104d2016c14382490676001402f809510ba217c134809d02aa046402d84010c7604740a2834915c61a1c16a8007039e09cc13284250132) (q (ReplayFast.packedGroup 6 0x34ec1ab80cb118e13a434b8aa510f622044908809103e22f42568455025e152423d8c2f028310b456040cb9a76009c03d8357020a032c0a088c70d5213a434b8aa5110621ec3e4893319622b343668321064e178c45a8d8d1186231446088ab010a0024038816f11720f540278dc107ee198c13a416f897217343a8414186ae231c35484e90d2e2a94441887b0f9224cc6588acd0d9a230c4558b590bc602146c68c5516ad032e1ab81fd1aba1efc4348141036622d46c688c7118227042748aa519622b346c7888311560c841e587ab010a072400480db019601c40b741b38d6a068c4b286f082830d5c6ae88690f7e165c46384e90d2e2a945088cb1159a220c45a83210f5636340e488ab01b6021400480cb00e228c41ec816e825f12b45a3407b8c861c5a013c8bb1a760bd4013807b1a8e147445e88b505860d5c35a8b250552148428d812f02821e9c3d087a50fda1efc43e838b0dde06542a08621118226342e58b6882832d541ab810513e6036c28b84ab0796230c56586431b6a0aa445c88c1138212e421b839f07ca1f8c3ed87c90ea214f41c5412f916a2d5415486430a2e0d5c0d9812f0f4e1e843df838b0a7e150408dc11b118504be45a86b506ae0504097861d12b61faa0d9c609118504be1a088b513e6036c2538465095605041ec8c9f080a0a2431f8b6b115601cc147827080f7009c28e85210a2e34ec1ab82f5020a0cfc35c870b117a231444381f1118227042e5812f0f461e841ae87bf00f60e2c25c853d0ea104be19f86b90e16231446085cb138222f46c6888706ae2ad40d9807b097226a41cf88ab010a00240058071025e036c14282e1058e30d449387d3032a01041e9838b14aa0fa2097c0cb073e10dc25c85cb067e04142558049079604bc1f281510fb6136c3a841f18a3a22f43858887118a145c1ab81f10f4e1e843df838b0a7e15041ae88c30c12046e08d88b886bb1e9443e87a70fbe07f42e286e5167107c619f86b90e160d5c55a81b31186159c3048693193e11942028b6b15b906ce46283570b2e28bc0d9867d106a21f4484414193e6068c06d81f30956129c57083d8825f1ae419f817b137e0e2c0a087c518421b8208dc5cf1675009e69d8027116a351c1ab86b50de2220c3d581a303e627cc06d82c3145e0d7444088090fc21f24154838b0306065404e88bd095a30bc6b78b1d166d0276461809d140212e445c409d89260aa44618aab1621009e3638d3b06ae0bd417f833f0e1623144438c151186046c45e84ad08aa009c46089c10b96328c3c487a512c220a448b8915185e03a404e88b907a21f4c3da812f11560cd4042891d070e00243e3881f146904be2e581d90be62f545cc858a813b0d5c6398437073e25dc5cf819512fe13746684027867e1c2c2b38215004e027448e8007025e07c45b58b56813b0cfc35c870b013a0022013c56701960ee402789bd07f2164436d8d530136009a10ac3d715e9046e35c8d850926190c1548c1518d201ee46188b907aa0a3454b811b08320fdc1fa8005076601ec10a4d8589261c2c4628887182a230c30488b918d312e45554c1586ae188c379888310fe1eac3ef81b295570d5c2e78c73086e25dc0c18195182a188c3108af70e8a10dc5a28ce9102e206c4b887dd0de20f941cd8c8a923b1ae419f80c505ae04ac627831d0496091c6c28149029601cc63441c585ae04ac6b98404813b0b5404e86930b6a11ac0e2891c946b1ae419f8a3509b61b8421186170c0e2aaa51ac04f00e2032c19f854b0a9205ec21681510a2213fc2028a35005e0fe269dc2f511653296123807e95e307f4578479d811a01dc652879d055d1d0e28e8d3a806b00d43a143a78aba17040fe8493145e072416380db01da12ac3a983cb186a169c49883a69b83106401783f4874f076c1d34dbf92e21e846df4ab585821a4455a82e09b7f0f545658dbd81b609326dcc28105bd093614282e103e619f44fb86ef0a2e1874126428d959626dc4fd86910519108e06584229463013c5184b4d81121542304c3d50ace2d3414986089b1b03146c64c73855231cc6554db78ac616926d9c69712770cbc49d4db1831a0e2c3858886846b060c11a493b92762b326d1c8750f9232c25a3c3571172231c34b8b469b1b0b5c0788c1a9b131aa45ee8cd09b0f0b5c60d4d8582da0dfa3a8c39f124211c4522847b03a6076c22c87210ea20302658c2a11961325e0968c96852716dc2d981bf05250d061a088aa968f14742748b47111922a63fe867911512bd62b38c190b6e00140df8af49af31d3c0604d6f85be0b8407489269acb18740f985b8874f0e9c2c34bc180e205440a48031099e2f026aec7a112e23632465c35706a2232a60dc467183528c61dc81ef1461356649789710b4a19e45c84b9391262e4c4634d4d876a0fd2544c0cd1511351663388c29a7712b44ba4d35867a22aa4e6c0cd13992c6e1548b1a96830aa45a044d789ae11aa687c8b516ce22f2650c1e70011225623686b7112a1232146c28d0631062e0948ca082fb2fbc0be838903160e32675c3b507e127362878341139a1b82491c6b90d252256491889482f305e467e4217859e085a5d3c51b174d319e26888c497271aa4633419983322e4a667c6ef1aaa18a459746e58cf21b942d24cc18c1a0ad413a4cb98d521474566898119c6) (ReplayFast.packedGroup 6 0x163c34382bc92ef13d46d942bd90260af44a44037806e045a1bfc12f01e506c6096837f029e01b40d8496f894e1a344dd412f8b8a04ba4b2c7cf075109b6303824b04d90a1e3a288dd167a2e2414348dd8b92172c4a7479b8d72098c1678a9f025a2372157c79b055d256e27384330aa10276668816f013a0a7c29d8c989277324c1c5816f0a422e3a48ec52119a121de2b4858e906f086c11d461799162634668855f0e8d098e28886170dc105b6096837f029e01b413181b102da0c521fdc3fb0ddd0ee62ca858f07722f3a013c02711911fae62980eb0a3e34443df47b5819e26723cec1fd1afd1e0e2fd8cb48ea3188c4978971194d082e0f1820b04750f0e30981eb0785180e2b48603155d198e2308c828c5f15ac4d7460190de162e41487fb18fe11ea2c2c0850011009e17d802687870f0c2ca44ef92e20d5c33e89f7199e145c6df88c2894314845d643fb8716154413e879c877b06541c5808d0aa107d645581f511250dfe19f8c9682b317cc1528159164509361588d9a83eb0634195838883671a5415485ef023d032e1ab80ca804f009c45f40cb819630520d4c9710f42036c250824c80bb220443f88090fbe01720bbc9d5091e0ed41ec8959095205dc67e406385ae1a4a02ec4b30b8e0f345f9405b8b0a19ac2c540358a3a12cc6744027916e226401a802705ea016c459835700c601743df897113ca231a02ec35700b9018e17a88b306ae117c02e87bf0f4225c44638aa50a2e129c06d82e10cde0d74449405d918e17f4449405b806a0bd4459835700ba231c02d87bf12e2279202dc03505ea009c459835700ba231c35481331962016c45a8327173a0e1c62882a705860d5c45e8d0f0a3a1cf444181b30ece1e443d5878303ea27cc180830301d2018a02dc6a9117a22ac446805b110621ec3d58933035219bc6a78a2f1186159c60c871711e20f5a0d4c05b067603340d4848d091e136c28684fd1abe1b34360824b0bc607140048071005e09ca0d4c05b06760334348868908c2118c0638009077a01c4202824b063a36ec0d4826b0bc600bc4d386cc80bb0bd4013803511660d5c066845f13aa143427e8405118e01743df87a112e2198c55288c30a2e15b455a83a70d260b0c36088b480bb03344ea84fd0a1a10142e884db08be123c1ab8cb111560dfc1c3838917de0a64154888702f608d4300884907f622d42778d4f141a0ed402e44ef8d520d5c50886d10c5e27121fdcd8d0676016c125800900e220da1bfc6a9019a117c247835706422fdc6c6805b0d82092c0048a0d00e200bc6a782730bc61764366869310d20b041d341738d2a364a063c05b06761a44344846108c6002418b83bd04961012031c12707f6090a02ec5690b1e315c0788ac50242017429940359132031c01382f5006a22d44658063117a21dc4494063916a2a242308d0f11061f245d488ab1772273201ac8bd116614741ab81730dca224c3df87c50f8e06343d08971103e27dc4e886f31a8e0b7c17086b10d66189c15481f501d203ac58c854d09de33443f4871f00c600d20b9c8b30d722a245b2850f067e1d44346869108c21c2c37088c516d6280c2108c150c36230c4a085db063a05cc1bf82910b691db619e86b90d221184231813111b2092c58386e082630c5c098831c8ed3108430d4751951227342308bb8818f009c4ec845f05ea22cc4498357031a1b943df87c70f4225c4331881f1186351c14788b9086e1d444ea88ad018e00242b788b50a131ad428489f28ea3117c26d84fb0a1615342028517156a1ada372cdb11125198e3d08d5d156607222b7c56f0c130b5449145fd831a0cbc1c444ab963218bc3f38849086a1d121d3c7a112e20b845598aa486bb0634278893a851f26dc1ea8dbc8513230c30488b884e3188c6ac4027804e22da107c5b50b6e18741e58b490de505be6688c8b0ddd009e0138898813b1bcc37886b319a1009e0138d3b013a22ec1ab818d09d636cc463409d9176027428e8517031a13ac385816f06ae230c45e8d47110e0e2c3df87c71b7e207c45c81f18972294a0b7c3570196231204ec8bb0e1605bc4628357031a0aa41c587bf0f8e1e844b8881f13ee1d0c17082df01b607cc04e88bc82df3054462413182e604c20aac2a9097231c45ae8a52825f188c154851d0a420e2c14a87bf086e10f4219892f12e2311c33c8cce81e70aa43118b710715032e1ae812f0cfa28ba013c8931176009c69d80cb0a3a22f403d88c502aa231c17a83570a2e2b1435484e90d2e083c08288c303e223040b780f3117105be34b84e90d520d5c25c816f0f4620646b682710d9a21bc3fd88290ed909c628e85210a3617a42fc8b2f0fde07e43ac82df050a0b1c076420f918607c43068c5716ad07c65ef88ab1b461b420aac07b0a3a148428d851706ae041446386a909d21a5c46281f107ba055446085c1074e1e8c3d389330fbe1b3459985e90bf2312a0aaca11116a2b1408281550f4624cc5668bdf010a28c4004415583fa165c1ab8a2f03920b1c06d80ed094e1d4c3468465186a360c00584050012174402f87cb115617f40aa41f18b2e145c1ab88b907b212e425584a501b6114c0e487a30f521e94490881f10fa11ec6b6839b199d04be31185c516720d744b7848481e70f543b48acb094a03cc346807f1832083c2db40cb804e))) (q (ReplayFast.packedGroup 6 0x1fd434b84e90d522e9c2a881f5131a11042f4839f0c021b320fac6970bf207d4553462b8d2e13a435485ef0b961b344bd88730dd6207c684461386b20d6c1ab8b6f0e8a1d543fa80ef1b021102301c6a9065a24da1fdc4a107f5162e51b838a8b07160c06ac7c7103e064c25d84ab01a909660c98b2d054e1d7c12c45838f861f1c3af881f169a045a288c2ad087a296c1c5401380260aa4668839b008d131635a89930a36256c48e44ab8a4212844c98819081b248420040d5897615445d387bf0f821f0c4b889210ebe12ec08b847d08022e9406a413b86560e3449c813a80cf1cbc3b88c3b00ce04e206ac3e3123a0352200c66914f50f0e4fe8114851f1ad435886b3066a1ee43f741f5881210342c540d588821fcc3f887cb0e761ac43154093880222fc06a88990126061400bc3211132064c0fa8893002e23140b789830711005e27580bd032612ec32183890f821f0c3e3876f12421d7c40f813d002e11f20fac3211132064c099833f116a1c2c26288c48127035444c8093030b0d5c2384093917e100406a88990e1623140c984bb0126224c05e84eb02de205c411881912e21f24490838b03ea11f41568399030a27044608b5b17160e9433d891c830b184c568416f89d602f40c984bb174e25d43a184a10aa2256c5298517117a10f445c82f3116613bc3ad8b7d1605024e45f840101aa226438588c503260f0c26d84e709ba024c40b8823103225c43e488270716324c15282ad02de22ac48e8521011219a433c8c9d0de631ac4604093917e100406a88990e160f0c26e84e709b604cc46281930976024c45c8159138223040c288b50512220c3e487ab07160a3c45e851d0dea153c07286510a210a3e0c982f311660d7c4f981a30a22036c0f985bd1402230a0c2c8bf118a064c25d86c705fe1ae43bc85e3030a1efc3e0880112e2209c6a588c3035222f428e8455093627442a786f301ca1ac431384aa835325c43d082f311660a340d4828e830b064c5de838b05d60a94156887b066a0c3c41387b70a421c8c2a786511719056644c88bf118a064c25d808900ea22ac152838b0f7e20044b886f30c46230c23588a4812722fc20080d511321c2c1e184dd09ce136c4628193097610dc65585170a42147445e8075138223042e4839f02b222ac0c288b50d6a14443df87c312e21f74049891c8a230e2c64982eb055a263443d88271719061635c8779030a098c5db4075917e147445e85170266231444c819300ea22d40448323098b1314238c2f3116502260f589a680eb1b1c03a818501110f0e09988c5032612ec3638511102e208c40c89710f92209c1c58299054a0ab445583c307ba0a2417f830f0a421bcc4c98c9d0c46192433486791186160c64a88c0878722e423883c30c2607ac6cf4471938223042e484708a23064c25d86c7174e12842a5855112b6294c28b851d087a22e445e82f3116613bc3df88250716324c175830f0ca20a9439e8883058622ac5cb87ab05c2230406d896e89df1e844b884ef1b7e05bc16f820111850c3e0c98bbd0716324c1528c8681131ae45b586e10a2210142b4860300120b5c5484017802e0222175c38b055a24ea0c2c4ff1111035620088bf032612ec10e80d506421c2c44388c5071a2c4c3df87c10f861f1c45c89710ede1d7c40f8289067e224c05e84eb030a1d0c523812f027612841ab8b6f014a18da144c8b9116a343c35a83510dde2424378861d07aa2bbc28b8b0c839b02f43ae875f0ede24843e1813d08fa0e341c48bef17ca005c20982a102b905c64b388c281ab100410e88bf032612ec013828901aa224c05e84eb0e16221c46289a9025e0d241ab8351116622d435c82cf063227ec4e289c111820c3c2e588bd016605c41ea828d094a0bac4ff41718d720b3c18c88c3042e07340b885e30f7527161678319117e064c10e84eb1352221c05e84bb138a22f469e851d08aa1d0c1878217102e19a465e49c5918a087445f84bb16a2230c10b85c501b6293c08880330eba1d7c490881b160104be45f819309761cd4334812f13810a26200821d117e12ec3858887118a0a2426d84e709ba27141a4835706a20d6c1ac88b3116a1ae43cd8779059e178c4a08a9f062e04b411e8c4d16d60bb446080db0b96344c59e86171099271626d88c5043a221c0c984bb10722d8c3df87c3117220044b8878906fe230c23588a51182172c11681f30b72187414a853b0de511ae1e583d5185e22f2144c70b0802087445f81930976009c4d4846b0cd22704097834906ae0d4445988b5059e1ae46278a9f062e04b44dd412f87ba231410e88bf1326147409788bd11862d44144446b804e22fc2008193043a1c2c4d488c5110e1cd41a4835706a222cc45a82cf0d72313c54f879b062e27ec09688ab137623042e585f3039a230c4df82cf08d634f435b82d111ce093a4dfc3d51596084425282eb15622b824ddcb6b0dc20ee428881c1080a00242ef8b4e9353231444388b916562e1c0f84735918a08744438193097620e45b187bf0f821f1c45c89711242207c5d385510a9610b4219843d0a3a04bc48e88bd118619ec1ea8abf08f510060138884879310041e48059012e0fc2044c4bb08fa154408b8089174a0f8c22080470e6a1fd24d3c613195d267648e80470d621c64398491d8dde2474378497f8c1a) (q (ReplayFast.packedGroup 6 0x5b4202412f80021b8c1c088c70126009c442806701aa226400b870b118a048c44986b904c612ec0c981cf0a2204bc3df87c7103e2e9c2a5895b027312840f885170a3a22e445e82f309de22ca097c2ff112622140c988c707020e2c187829902a609b420284ff0361048e44c84bb032602f4275816f09562064206801281ab0e043718027012600044638067110a12ec0c980d51126048c1a08321067e075c0e880a7116a1efc3e187c70d6a1eb44b8875f103e27443778365174e04bc5df870b051104be25d80b919ee1c743a98303060a0b0c13f822a82471b8c1c0846d0002231c01388850126019c10e84bb03261c2c462888716c60dfc41c88b911861efc3e187c5025e20044b8875f0fda136c26e84e708d60a2401b8779114a178c46081d30b962e245038b45013a1c9c08dc0b901ba162a06ac21d097604cc05e84eb0dca096406a4067910a0d5c4598067014b0bcc44c406786a222d41ad835906ae12ec0c9806706420cfc19e8893115602f427581cd03ae0a840e8813b165a044405280e11b2d019e1ab88b306a222d416786b9069212ec0c986e306320c5c09189fb00ce0a840ec88c10e16231409c8893189e04b45b589bb0ef2136c08d4139832602f4275813a80cf0d241a888b50d720d5c45982cf0632048c10e835b06b212ec0c988ab0f362b8c3858893118a221c05e84eb18c2019c40b882310322074263872f0ee21e3c49087ed006e2cb408b813908fa2dbc114828708261f3c5d04067817a3184275835711660d6c1ac84bb03262e9c3a1895b0aa222f421e8b1916de1cf432887cf0e720024033800b0ffe215c23e83ab0b962e22092c4bb0326160a053c193177a094c1c540138976064c28880d519261cec398838b1326146c0538817104620644b8872f12421bbc08b801308f9029e0c984bb0a22035464981f112b60bac441872f089a045a000c6e3070213a43548027110a12ec000893717ee0c8434b835d1126180c36380a711320bcc459827d0e2d029e36383810dc6009c44286a9000224dc5ef8bf70d2e0d7444984e90126073c10e873505fa190c16c80a712fe2302053c4e90d52064c25d89930a42147434b81db03a6029c39387210e3e1fd43ab80ef057200f40218c250f821f1c499881f0d9a15442fc844080031b8c1c0835711660d6c1ac8027110a1b1c04981cf05e622641138bdf065e224c00088c106ae22cc1a888b50d8e1b8c1c0897f0e2d046e45c81f1086e055440e8623023500061ab83510976064c27486a90d2e1b8c0ed81d3014e1c841668001181a115428e85770a96207c342400183a6076c35480a70e3e2dbc390875706b60d5c25d8001104603bc3978d9c814f12ec27486970172116459481250fee1fec053886f12a215dc36640019a121bac27484bb032615445d381d303b60d5c1ac835b044e0e0c35487270e42000438f87d70eae1e045b780ef1b3a35b421a82b50eb60f3c5f88207044631f215cc1d303b612ec0c984e9022a04943af80b90f86206c38f83bd18490ad625d84e90d2e074c0928cf70e7a367401e875d0ec224cc39686cd0af208c2092c4bb09d20492115cda10e79089e25d819309d21a5c66b8acd10ea21bc3e4872f0ff62f946928b29044e365c08a4125948e1d744908d330afe11f2049c6e3070211b4049812483eb258c4fb4037817e00da092c2b906ae22cc01388850e2e0bcc44c864306a222d41ab88b3059e0d641ad8349118e1a5c27486a9097607d440b882310322004397878f124224cc59486d10d9a2f7c19783830bc6049445e851d08aa2b0c24d810901b62a3a092c8b51126021445982cf032612ec249822b1b3a0ad409288c08457036c07782ed0eae07cc345803d04550ad60c984bb148e045405a8043016622e400481ef077107d644c864306ae22cc1ac835b118e1a5c27481930976342428b851d117a194415a8acd10ea21bc39787fb165207d43e48be483eb12ec0c984e90aa210b4684851d06b20d6c1ab8b6f03ea1cf43aa88c101de184c5238115085e33dc01988b9036a21141fc42b58ca2190c463832117be0cbc449808501f6002415a80710c0223040fa8081102601fc361824714d918060f78cc08573231c3548027110a12ec27481931b66224c49b8b590642180c34b87170c020bcc459827d91560ae410e8643010a231c35488850326264c28e88bd0a42145c31b8817104620643d089710f921cbc4998ab50dde0e3c366827d0bc60abc0438117022a02d406d8c1b0cc918de15c821d0c861aa44c985210a36145c2a8842d0c6e0e3c1de83fb055e220c43d82790f5624cc14286cd01b6178c25384670ccb070c0044601918e1aa4442893716b2180416c82fc8c0322644598643118e1aa444284bb09d2064c4c9851d117a180c4558db31126021449b83270642148428b869701f60ad4328800900e2180441188190f9224cc1c786cd054e0a6c2f1812504ea07bc4604601918e1aa444284bb09d2064c4c985210d2e1544300842d0c6d194623380f9094d18de35487bf0f8225c449986ef0d9a187433240fb859e27b407d89dc8c03221446386031156064c2748db3112601c432186a9126e0c8425d838f077a0a6414d81f5118218340f78274824b1a5c27486a909761cf43b381f5102e2064490893316521b3409285f90bd2131c4c641f58e8a) (ReplayFast.packedGroup 6 0x41c32b840f087d043635486970d9e21bc3fd88750f1e309c539861d021a29d42da41b98bde0aa435486970d9e21d43e4838d17ca21bc41487fb0f1e0d6c1ac83570b962ecc539810d072608c2086c10d02162e940eb419791321a5c00e80010a6e06e444281e106420cb4193832f116a080c44981a511560214585821909b607340cb80090b96173c4608a31117108660428151029601c409580088407178c2f788c116ae26f44558893005e02140d28009161604ac0e6814a832f1aa436682a916fe189c434887510e225c43e487ed0716196c5cd808b032d078615486a90d2e0e1c3df87c10f8625c449987890dde281430e85e30bde191446081d58ace2f1c5ab41d186b20d6c39e879106a20aa466d8cd11712157c425884d0baa209c64841b986ae197c459401d803a231a0b7c18f17ca00f43e1875f0f122dd4087401d803a226202fc6a917ba0d5c34b8a1317560e243688cd5055a05fc67a401d918a230c0dc82f505521aa434b80010a6e1714311877502da22d40b78bdf110a017c59c8d1d19e2220c43d887f0bce17d436587c90f1e24843ef87ed071619640bf818f01f607445e4823103f61cf44c6877719ee115c0f0801d09050746086810b044211fc33f85a481f717141548d7f046607ec0eb405f916a05bc197889300be221419086a90552171431182cf00021b8c1c08349070a2b640e881d50bc6179c2fa86cb0432073c1118659109621544b88b9101f6020401e873f00c209d41398247057d03ee28b834915b20d6466d82030a46130445e840501f61e2c2238ca48447088c0408cad1025088e216835b06b21aa434b853719b61d1410184c108ae1fd45c88405087e21ec2838073085612f43fc4219910a188c2e282a904321964425885712e21e3c5c88b2b046600f466d82030982110c202421986b60d642e282a90a6e10b40eb82330f0a25c45c88203010210ec40988b90d0e1b0c2c683b10809080e28b835919b6148c26088bd080a1944283807308560efc00441d7807a010c52f41d586921aa415485c50c461a5c0b686551096215c426892f0e5e1e3c4998bdd0d9a138c0ea81d7046207cc17680db022a11d408741d7807a08846db8cda83ab0d6c1ac86230b8a0aa46bf823303ee00f466d873d0ac61d1c3c8824083a3171434b88c1043217bc2ae86551096215c426892f0e5e209c4998d410b021b34110847308ee045a0b7c8850552024c34b85c50c46309c3548153118205bc1a4816d11562b5c19d85f50bce178c0e887c112661b442718cdb0102063c01e881314ba1a1c0e7858e83a3188c34b85c502da0aa461386a902a60d641ad88ab02de17d42f380010a6e0e345f2817b19b61d1426084e3052e115c3fa84050cb210fc2838073097a30240a841cd89f2141c0e2c1c50d8210120dcc8c3019622ca0d8c5f7023d06a60c3897682df1aa40ac889282db0cb42144159865e25ac49a80fe82ab130c101415385522cfa09dc6970bde0e7c367886f0ff620a46974139854a31ba097c5f90a4504961e58a3a82470cb46ab40ff8d2e0cbc4a940d589c61b42053c70d118d0276055831e8127188c2de8d5081131c44462407583b217ac5d9825517da0912000c001117d019e2108030802f063c39e40138f4225c40d1877f0ddd00463df87a10f5a174c4f9400187021b8c01388850976064c00088c70126073c03380d51132005c38588c50026029c15287bf0f861f143e389710ebe1fb440f8ba712b6022426d80ff00ea045c008809d087a00fc69486571172147431188bd11860a2437186b90351027648e809d0d62148438c8cab0e62011a07fc5e30be61b8465688c080eb0e043718027110a02fc05c81930976000404988c700ce035444c80170e16231400980a70f7e1f1c40f808909b61f143f682a50246224c07f843d0cae153c3108075168a23040ea872681ff0e043718027110a02fc05c81930976000404988c700ce035444c80170e16231400980a70f7e1f1c40f808909b6256c5d389710246224c48e809d0d6214845a28cab0e4e22e40ea8159118102264ad8ba70a2204e42a540138dc60e040138001118e221406a88990126019c00b870b118a12ec0c988ab025e049445a86b50026136c26e84e70112230407f87bf0f8625c43af828917b2247207fc6b51132064c1c58c93055a2474441887f0e5e1eac3f68117002203fc1af847081ff2634668894f11ba179407f40138976064c2558012824b04bc371838108da22ac0498027110a0004463806701aa226400b870b118a048c44984bb03260bfc35c8263024a136c26e84e70ef202242f1860713822304202812d02761efc3e087c30f8a25c4490875f0fda136408b848100220e7c2bd8a07133904ee0c98bbd0716324c19a828f055a1edc48e87930e4621ec310855f0e8e06e412041258976064c25581250a220c3a097c6e3070222ac0498027110a0004463806701aa226400b870b118a048c25d8193016a02e405f812f116a1ad409d84db09ba139c2378479011223040ef8bf90f82206443d82ea827712ec0c9851102761efc3e38971103e131209dc6b50976064c4c9851b0a42144405c8c930e7a1d9c67b8127059206e418487b10f5e207c43d83fa825f1b8c1c08093004e221400088c700ce035400b870b118a048c44986b904c604bc26d87790c0e))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c22a84b101ce046c15288ab03d62d5c2f18605140a28fc43483cb17ad017e000871100021c342cb801d00ee00040b182f30216231409d88c7116622e434b86a906ae24240d4888310f6224c3e489330246017c455832117ee07ac44581e1928a06de2ca83b907620712085c01d02c60bcc2cb83db027622f42588185118e22cc45c86a901ce242444188810f921cbc3d5880914de0a1440682c50402149408588830e5e039c25881b71a1a044a0dbc88310f61eac4908a6f0cde26920b1c597003a01dc00083dd07b205540828163142a0bcc4628c3d0c46170c46388b30d2e1aa40d4816d1212224c455888310f607ac3e4893300be0c845fb81b70d1a129465485550aa608620dbc9450b1d058e0aa8163117a30f42cb88c711661aa425789631211058e179801c80ef00043868076821733dc00b83c30e7901de085807682831e844b882851aca1bba085c711000101de462846d138201dc5ac88c102aa231c00e82f3021501de23689c11182231c0aa82ff003a087400086a90bde0bcc0a0810b065a2f7c46188b306ae058c441887b110221fc3e487ab126620243f68bdd0d9a136c27181b7055a0a7c0f0807701c60b841428681058a08143bd87910f9609043a4407780ee185c3ca8241058a06ec16f41e18c4233443e580e30ef6078417041b78d522f7417988b306ae17bc29b86e3071605ec0bf818f1b12195432b85c9085a22e421f87f30fe215643e5873b0a2e174413b880d0c7e22f469b83d5046d058e08588b306ae0504461832f11260cb419085ef0d521bbc552861d0c42189c28b820717ba1b3426d84e30f961f4c00b81b7055a192c3268d890a46058c45e83d304122c3c45c4209897a0e7c5b683e50d02246c3ec41b786ae230c00e800107161efc3e087c51002209c3f682090b9222e41e881b68413196c2168559033a083415882470b6a156c346856d041235ec0398404802f05fc00b42078a2e189c4598357003a230c10e886910ea21bc3e487dd0ff620a4109838b055a192c32681df1172081c6df85251179077e25e839f14920fb42c08d2f0072158405c81de842721bc41487fb10d222cc1ab88c302fe063c103873d097a0e7c2e485811a5e158467b410b828217bc3548a0510d221d443789710f921f7461e86ef154a0e1c1c486270c96193428b82ad02fe042c4618207900222cc45c8b37036f36fc44e88bc828317bc35486230b7a15744598357167221ec43f88270fbe1fb42df858114c6194c0a088b882ab007409dc2fb1109024e31185ef0d52281468d809310d20ab414f892f12e22bcc37781b706ae0552085c4bd073e04ec08583ec803b0074386800083c30a141628204803b0004388801c821b0cec08641d785021f9a0e6c8b3107a22f20cbc17f17a505365e48bc482370e1c3df88010f4212c40738a6f15762dcc4cb40a196ae2d0c2da401d918e231400e8898805f0c040dd8204803b065c082838105fa00740cb802f03c20c9c45a83210d520564154810500021b8c050856717be224c042810d0b6e16d41e5861d0dde220c44087c90f1e20241c5817b029a178c2c68b57039e07bc595800910a60fbc0e6811a829b1aa4377887f0fda2204404887b12661b8c34b8b7f0b9e22e4366865710a6136c216811b917a156422a84b1182d043604282cf04260b9c0ce8d9915ae101428380730c2a238410c814d020f02ac00440a183360b640f08327116a1aa40ac82a90d2e165c000853717be224c46085cb16fe18743108627021a2f7436684e3023602840ed810682371c643f882a90236263421f817f0cb62fa41c5411b8102063c01e881307161a1c3e185b50f1229d2086c5cb05521a5c43a886f0f9220a41c58bb302fe063c03b89ef03ad041e35482a90b962dfc31386210d2e12f4021839f01422cd40e984310876041c36684e30fd2263438f817f0235041e434887510de25c43e487dd154a0e2c1f4852302fe2bda050ca4d18b100be0cb801d06ae041c459832106a222d41a486a902b2000416780a10bc617bc4608b57137a00bc5ef8893010a2b5c6cc8009080a07340958073021a0c52050c351116a0b3c1c2832106b60d641ab83490d52056415486e3040e23045ef88930bba021456b8d99080a18545ab89bd170a23840e7839911720f5c00484bd092602842e78043166a10ec6cb8a4e840f0d4445a82cf070a0cb4190835b06b20d5c1a486a902b20aa434b8597000214dc2e58bdf1126080c5ee86cd09b6138c0e88081007a204c3438689040e02d405c80bf08ee11d410c8bf1033a160447389e9105d081e01e85cb05521aa434b8597040e07cc17680db021e1d743b088270fda2ecc5c48728840f00f4118836f0f0a1e3445c89710ec625a45d884b11179080e2e5869710ea21bc0eb872f105207cc5d982ed040e036c3bd878119ee01dc01e810e83af172c34b887510de21c43c787fb10521fb45e682311766196c01e81d70e7a13cc1d28cf70e361164241410786ae22cc00085370b2e06e41a888b506921aa40ac88c11126041c2f185f716ae22ac0f781e7067600240e6812b062a097c086c247033a0532083c6e300021aa41a888b50a6e165c0dc88c10ace0d6c1ac82a90d2e1b3c434887510de21c440087c90ff61fb45f2838d021a173c45c8745166e214c3fa88bd08aa12c460e8abb0dd6) (q (ReplayFast.packedGroup 6 0x10c34a86a9039a231438888bf0326147452e8d9513020a6c153835b09da137c0b98cdb10de17a42af88a2839b1a542f78c5919da2812097c027023a04cc34a88bd096e231438888bf0a3a2e4a08ec6950bde04744b5401d804e1a543548037020a165c34d83d9003a266c0e688cf11da0d5c07381c90f461e843d289330f7e21f43678a4b17ca2fbc0978aa4839b0734013401d917200dc2cb83d90d36170434a801d0dc6077c044827e84e3061c34a86a9199a2a3408a82a70eba24cc13886ce83bf009c34d869504ee09f445e88bf0a3a077c6ca427f88be35d213ec4bf096e23e213bc69b0b821a5400e8088821b1a54354810d159a0e6443a848f0e5e33ca138ca4b09ca17e466d41978bde047c65a829f032d09962bf83e8806f00dc0e8c1d11175075634a832d0f0500de12c802703aa199c33986751176230446388b9113222fc02184bd073e17342748193153230443ff87fd0ff610bc3978925103634fc01b89030b022e9c05c8cfa84c71a5419685fb17fd0966388825882b3039c3d081591aca0a1212cc8bb0407011c46241d5800222ea0d9c103024106964d787b51865057e35c84ca819f0f04067849081330d641c94027910a0bec04c8203004e2212065c6890d821b0c50d848a804f0e04371815f1132009c06588c30e220bd43868887118a22cc46381b3034a2f7a0d9c6a906ae159c50987bf0f861e844b887890dde18742da81f305be19bc08f85e30c8a0752065c6e30702057c01388990112032c69d40998406026444240a7816a235a04cc3810dc623040af8027014e0bec44c82f511660d5c04c88ab034a06cc04441a597ee0cbc44981a5019a141410c420384c622ea0efc3590b8e0f3406c81df0c5213b412c41df879a0364115862919b62a1452a8ce4831f14340a6c4fd031d0266150809881271a5434d8092821b1a542e0855d0b0e20ac368404780021a7c45982f300021a7c459869b11861b8c45386730cce04341318643110e226402388bf032612ec54d883911721f043e187c50f8e36ac1ea8921104e1d7c3c487ed103e053446040478e1a011a086c10d06a222d2086c0010d3e22cc17982630002011c35c810d11260cfc38688bf03261a6c461869f11661b8c45381df0c86221c44c8a9b071622e43e08dab104e0a3446082e910ce082445541df821a011c35c82630c861b8c1a4835700021a6c45388931166230c19f8209059e0c5c18c870d13f622fc1798a9b137e22e2086c10d03a3000434f8470821b011c0008899021a06e638688be8357177c0e58572805f1df4017417f8b92077a0acc69f0f4225c45fd8a6e829b00dc4ad8ba70b962e243e5877b029a16042c381d30af905362e5839907ea0fc4019842d17460532086c263097619d433382a9017a2d6c63687ff0dd206aa058c2d917a205343be8196813702c426b404780021a7c45980a50dc6190c00088a70d36230c34f88b3118e199c1318105043a0aa404d88b516b20d441c380470f821f0c45589330f1236a44ed85e311822d5c0e781ef03ce2cac60980088137190c00082630ce2231c0ac88930552087437188a70d36230c34f88b30cce041423681b9008e22ac04d88530ace31dc45c83cb097a2a6c2e78043117e04342da861d02fe19542f18b57137a073c1cc8b2b164e0fa20bfc84b10ae213c3f689710f921f7451286f307160fac26d851702f62eea04dc00104c619c446381591126199c0dc804711560cec04286e3114e1a6c461869f116611b446085ef02fe22e41ea8c1316a60024409804d07ee37041fa8449013600b45e0417f8b96098c154869d0d3619cc33384bd008605fa0dcc64300021a7c45982cf04c619c446381591126087437188a70d36230c33383490dce06e4460885311722a6c2e788bf02da22ac042833b15ae04346cc82ed080a03e4472800883730d641ad80010dce0d2413182a90d3e22cc463869b0ce619c433385ef0c5606e42e582650caa0e1442b884d04061cbc4138bdd0d9a1604271847708e62ec40e8417f873e160459a882f105a20a421d87c90fc2213c1c583e90caa05fc3138af684db03e46c34263910a00040afc69f1a7500be16186b5005e068a0adc9710f42057c0ad89f705c10966259825880d70ffc035425f832a1442065c69b0195081e351820684b31a7465c42538c42191a0a0c69f028101ae03c806a84831a5464441e1867607820dbc33b036d08de25a8d0284671a943f5422b89be338a114c6951451086619d8218844f1a6c13842238d361d4202ec6a100b9088619d8ac684270cbc5c0420d897232fa104c33f0f35081e2e08af0838b1a6c19b41b1859e27b20c7c33b0389058e35c8a9e82ab0cbc4824123859e239a08dc28b0565042e5b586e080ef30d4170405f831e0ab41c54047865a0a945158122805302fc0238114803b188c6a882a901250006000871100021c340aa805f003a01dc00082f311660d5c46188c70ace06a4449810b06422fdc5ef837103d6273c5ab84210c0a101427c812d00521b0c00489c308d1042e00e800100ee017c0aa88c70d2e231446182f3116614dc085811b03d622ac15281b08237159c1ab8b570b22178c2108a05023e32d443482a5055a0a7c0bf897111561d145528605102a101426085268217007403b805f02aa231c34b88c30ace231437182f31166) (ReplayFast.packedGroup 6 0xd7418184df10bd09f622f897d12b22d7c07c84c909a622b40048c3914410176082838105fa1b8c1c082cf00ba117c11b85670d261c5c36086c3143626f43058404846f117c16783d902ee25f44ac8b5f0152132436188ad179e1a4a02ec6e307020f5c11b805d113108de16785670b661c5c32e8633137a286c361895e81b309f414488ee80bb1aa445f81930512036445e851d13a222e446188831102010c1e685c700ba1cbc3f0823707d22a140fd81f7177e006c070428984fa12d447640d986b20d6c45f81930dc623f445e88b91186010c06c4141864e0d4445f8bbd0f7e25c468740d98a3a0f342e38141025e036421784391a31082e2b185a28143117c685895880c7117c50a8863144d004e0d486a9002e009c37180a105e6018c45a8bf7119622cc14485670e22231400987bf14262de41c48299054a224c0bd88ab0a0a07ac1dd89cf16ae181451f8a1b07ae1184295811d0ab2082c04b844e85131aa41ec82890f4a21f4388890885130b0c4f98a6f01b625f445e406380c605b6197816d17bd018e17988b30d3e0d5c14086a90512230c2b38711143223140d387bf12e21bbc30e8d710012118c03141a786ae069a144c2f311660a1c044403781ce00da143c3570d522ce444187c9034f284c1c482a5030e22ac0b6c8930676069a009c69f002502860b688b5064e0d4400b8027020a1c4445c8899118a221c0218b410b9e0e1c46187c30f8a159c3c487ed165608c40e781f3014105b60138105070205b417e40378f42200401b416d8352005c0b68321065e2f7c140889313c614140ce8085199208620b6c0270e220b3c3718899118a221c140816d0ace1a4c22f83d7135a17720b6c6a9118605b41a4815285031b04065c6c30a02032a0b6c8b90b9e010c16786a907b2230c0b688ab02de224c0c3896b0f7e1f0c4b8875f0f122e445e88517096e080e4ac88bc82db188c34d85cf0d5217dc0b689790caa19ac28b884b12b224bc63a88bc83a3145c4ac41a983a2096400b8027035222d41a8832711761aa449b88be83530a0445d80010d3e22cc000869d0d3619d434b86a9040606a445f84e90976064c49b88c3117a22e444c8bdf1126159c3068085127a26f40f78399001211ec13687ff016a1cbc52142819176011c00086e90d3619d434b88c505020e1446188b9117e2f7c25e84e91a0e183440c87f913790a0600082d3117d09de45d88a70001007600e848c84e30d241a8816f116909961cc8c8e82df031c0b74017802e231a0efc4bf00861d7c3ee8d3f13120fa206ec9710f421422052c2a114b9005e00b88c08133064c06e40379a0229ba00bc037004e04143718381002e0c84193832f116a0264052845f11322f7c4498085034e0bcc4cd83d90e2e22840ebcd5f003a362a052c32f06421b8c45c88bd114e22645ef8893096e0294459835701ce069c45f851d111a07362dd89631901069e0428505023a118c063800901a207a40388219029e26ac56f4099804e04141c0821d01320bf20b7c0850239047e1548a3314aa20e204cc017064e22d41978321006e1b8c04c845f17be224c042811d01ca0ddc17484a7187e14ca072c08510762b646af4099802e0c9c45a82cf004e0cbc34a86a9006e0f5c45e869d023e22fc0c9851d096a22e4449804302de230c2e681a7118a285c6af81cd013222344c98237110621ec27686cb09be03943e4882717660e2c14d82a701c226341d18bf48133010c0c982d906920e0c5e88bc904621d7c04c881b1ad5073635487850f1a25c43b18c1f1a7e187405a89c90b65069e2e685ef055210dc172416f808612d428e81930d3a1aa42e083cd01b218a4316812f085e10e40a08cdb131a039411b41419552137c402412f8a9e316c1f5411f865e0c845ef8893010a141408e868908c600244f180d1033a086208ec505130e00764568cb6802f1a543548037004e04143718381023a007422f899b07b2165c00b88b3117e1c5c1ab869f0326190c6ca8bbd196a145c28d87bf0bf217a425387a112e2036c37781d70509005e22f86950e2223142f788b91166281408f8cb50b920d5c34f886910de0a7c1d38829002e1a0461a83a30b01007608e801d004e0f5c09781330d2a1aa445e88b311860d5c0738711028223144348764825f04bc0138133917a22cc45f835701ce31ea097c0930111047600e80a480f70e0403d401d9172009c10e81050702007417e40dd9b2a2acc66640738d5231e200ec5cd004e010c00e86950d5200dc3718073023a224c46180dd03b222ac099827f117e0f2c25f8b1b118a04bc5de87c10f8624cc3ee82650d9d04ce22f8505130e323c45680c900120f1461c80850d89037644985cd004e010c354846d0dc60734462871104fe22fc1e584bf0326098c52e88ab05360a9c0978bbd199a1f043e189330ebe1f740b98d691a7e0fa406e874f0746030a097c351116a22840428d5f1075047622f80430d2a04cc08e88c50e2222fc25f8b93156609c2039c01d006e04bc01388bd096e1a741eb82d90b9a010c44988c303be073c0ec81db03a622ac0d38a170e22357c45f81930a3a36541a4835106b222d4167833b1b32101430780730f1628e415e83130532053c54680b502de03820d3c5cd043a1a5435488c5110e17bc50f8a73140a10ec43a8099034d077e25b869d0b9a))) (q (ReplayFast.packedGroup 6 0x1d401381050dc60e0408f82f300f6117c67f871707aa05641da88ff02ee051c569834682b3009c03a801305e6041445f86e319fe0f5446a8d4f004e064c19088b311820d5c0ea8d9506ba146c0318011116901ee03982f3004e01d40ac4073802601cc03a8027020a1b8c1c0811f076a01ec47f845f0e2e123c0a382fd068a0d1c167860d15aa27ac631825d0d0e034c055865102f20c7a03dc013023e01cc03d8027020a0e041da88c502e60f6c4788567137a0d1c6c185ff1abe1014230891082e70ed467583f50896198402c8c631861057e03a88be82a71efc3e087a1126627c45374073918e0e04013811f00f6041446088991a9e0bf403a88bf004e1aa41318073117a117c00983210dc6223c461869b02a62ef46ca87bf0f821f0c28b852112e224cc3af84a71aaa2b340b980db0a7236720a9c5c10aba1a6c01386a904c601cc0c9832100260f741a8835b06b222d40318d3909e221a443a886f10e624bc3e48829103e34945f2817d188e1d143ea86eb0fea0f3c2a685a70882087c2fc8d4880e70c840138047096a22d40398062823f01d4190802701f722ec45f88c705a6000203dc6e300ea01ea06cc93314c901d638680890642096401788c70d52004c01383810c8601d417988b306ae03644618909050e220c45a83450f560b0c4808b1481b30ed450e89cf03da07941a3800908c6047203ac0130642096401788c70d5214dc1c0889901b2141403a891112520d0c3468267135d036632188871132004c1da88c70d520c84013838111260d1c4b587bf12e203ec461890906b6036207dc3b5143a099c4de40d98f8a1fb43e187890c46171432a86590bc617d42ca81cf01f501d614083b5064214145438911125203440a180c90d1a1a4400489af038206fc18f834906e6054c461402f8112231c6a788c10d52009c532886910ea1e843d687c900ea0874179809311660d5c0d38bab032e00bc45a40758d522304532886f105221d43cc87c90bde190c6a780271132221c4b585cb17ca2fbc1c3889306a20d6c1388075115502c61d4858703a6090c165406391260cec455404786a206a200bc5bb14de07d464040138026009c08286e3002e011c0e680d908be1c341798cff07b202c42b38c951432018c45a8323117e22cc08f8bbc80c715bc03140b1804e04140098047039a036438686e305e633fc1ec870b0796005c05888b508be230445c88c5051622fc45985c9086e1a7c06e81850fb2224c1f2850f04c902c6058889708be15bc35c88b9118a0a2c45f88b311261a7c0d1832b1156057c26d850b09f61b6c5298405102e15b412585e10d6e1e844b8861d11a62ad20afc45f191e057c45684210789068e21b845f0712268c3df87c70a2e1e8440f84a7156a294c34984db1a610566190813281b3011c00b8013004e077c38580d907ae068c45c88c505e622f445f81930a3a32ac40b81591165068e6a288be830b0b0c2e48437097e1ad452883250f7e1f0c4d187a10f5a25c43ee851b034627cc4fc86ef07ca037c0dd86211acd011e0238898823f1a7c06e87be808f011c0c280170026009c08286e30702073438682fd04fa0f2c45c870b118a047c45f41cd82c6004a023c89900261c2c0138185002e004c0ef88c5008e22e40e689d7016a318445f41cd912e0aa41c587c7103e22fc25f811f19560f2c0e840479b6a07344628043008e0aa447b88f51072064c25f843714ae1f1452c8c73052a0e742bf87ed0a42146c5038cd083bf1c3400941cd91d6011c4794185802e004c0c28026835334545b341858e161c3406c88b9118a226445e88bf0a3a064c63940998dc609da00bc35708e2005a031c9731245005e013801306a222d400b81050dc60e0404c816305fa117c35c82cf1246159c1ec82370a06018a04cc02700260d4445a801706ae0d24459870d117e1c2c1eb86e30bba351200bc185117202641ac83570692058c386870b0162005c22f86e31166226445f828b118a224c13f8db5086e31841e5813503be206a00bc16308be005a058c45f0d72143c483833f003a1b8464786090ae21da200bc6b9116622644608017059e010c2e688ab1a6a248c57182090e162b642b98893118a221c2cb896b0f861d7c3c480b10e1a0a2a0b1c8bb026f011c6a3409981320d5c1a48383070a22e437188a70002041419086b91166226446088bd11760b3c02e80430b9a12dc38583191126231469e82ed03e608c43c68763103e045c09b8a530371029619588b311760174449409986ae0d2404c80a511710176104805c814b1ae408288b3113223044558d35059e010c2e682090e160c6444988c5110e34f44b5826905d9026645c80178372064c44c88c10b9a010c00b405d859e1ae4287833f02c61b8418b8d3d1282313417640398d82218a008c2c3064e0d4434a86a9196a0e242fc8010802f07640524013918e005c01381a90026017408286e307020bcc0e6845f19fe0f6438b890d17be22fc354828b116622e445583570d3e2ef404c87bf0f8200e41d389330cde0b1416385ed0829073617980d9117e050637188d10d5222cc45e835701ce14740e689d080bb004c0d48017004e04141c0805d116a0bf402e82d902820a24145c8b9097e22fa144c45f09260c9c1a886a9113222e445f804303262ef404c8ccd0f7e199c33b86410f5a) (q (ReplayFast.packedGroup 6 0xbe013802b0046026402e88bf118e011c017405b80b61c2c03a835700e61b8c01588d1004e22f446188c501ce12d428e8a090b76258c48a4075805622ca039c1b900b700ac013805b117e017646388bd096a050202dc01301320f6c011805b076a35341f883b50aae08e44cf891080b7022404c88c31182008c4638059843a024c023c16d17ed005e28e801680570bcc011c027020a008c1c082fc8047011c02c801300561b8c4478899008e016422f80130056008c371805b11fe05dc28584fb0db61b6463184051872218a02dc0270056004c01180590e16011c22f805b020a1b8c02e88bf00e622d435a88c5055220e448587be80e7117c167892300e6143c1d78779003a1764042861a80e70b3c35c80730ae6001c00281cb01a6198c0984073859e100c2ef8131063a02ac059405d86920d4445a86b9059e248c0d5831680b3009c082838105fa22640238013012e008c02d8059076a26f436d86d712221184085405980461c2c462802700ba064c02c80970b2e004c1ee82a910721efc3e3880112e2207c03988fb096a14746a189d108160f44358807480e70164009805d004e0aa441c87bf12e21f1c40f87c50fda20040c980970b2e0f742e58b89117a12d428e8d4313a2102c03a83d080bb00ac45f40598026025c023802300b6009c082834906a222d435c8059076a287408f89bc80b3009c015804700461c2c04b810506920d4445a805d117e0b3c02d86b9063234f417681f305a2225c18b82d9118a22f446086e3114e12d4154835906b60d24236810500e634940528059112223643b68895115a041a02cc5cb096a1474154835906b601645e68231045a00f40e98b6f01c21c7c05b845d16c1016628e878d0f12207c427805880e7172c0398892812f00ac011870b00b6025c44c88bf118a009c15488390f7e25c445e8a091185025e013810506920d4445a86b9059e0c6469e821680eb1acc62440738a3a1f143e387ed103e01665c484e11935011e0b1802280571c34011c8c7002600ac02d8027020a1b8c1c080470002117c17e888f00462fdc1978bdf112602146d780e500120ba40648d8680470e040138105002600ac02386e300020bf4011807300b22262039c45f1b5e0ebc47f81770e2e13f406480090ad610142ff89ea80b3117c23680271a9e016445f8bbd0f7e1f043d68971104e24cc56684db191e00741cc88c1159a137c27686a900260f7401382631496230c45587e907fa17042ae8d55010a1f3c3ca8587116a076c058405988be004c6d783af00b60d241a888b5059e366420286c1189e1a4c2b8800880470164011889880b3009c023889707020414009802b0dc6000417e845f00b623fc0bb871709b601641c487c112662b3436988bf0cce178c6ca8c630a2e194406940598026009c082834906a222d416784cd0a2a360c305868718c60c6410b80af01a5008e0138047112e0e04082802b05fa353c46088930002117c02d80270dc622fc1ae834906a222d41678023079622fc69c84f110d221d449787c91a4a230c34d85c10aba169c0f9821f044a0bb406d810c80470b3c22f895916be27ec57340018026009c45d80010d361a7c45f80fb118622cc0c984e909762fdc1978bdf07aa304c44980850012008c1fa804d16a6204a023c0130056009c082838104b21c44023805900e60cbc5ef88c5110e230c460889304e2347202cc45f07aa26dc03a80a1042203e44fa404788be0ed447f890105fa123c2a985570ca20fe400f80d28057231c1c086e3004e0414009802b01320164453805b0d52353c0238bf711320cbc5ef88bd117e230444984b50a3a064c0428141012e0d241bb837505ce22344c9807f10f6136c3658827003a1a34229820f07b6230c2e0855d01e623142258cb307e1025e0428ad9018e075a02cc3b500420f6c50e89bd05fa1c5c32e860d0cc22fac6d64021876a0fd41f8809700b2008400f8c32808f011c44c40cb810a0072023c02b0132353c35486e3114e009c45e88bf1182064c1318047096a147445588b51b2a2e4c4c080850692136c03dc0c7003900ae013810507020bf4463825900261b8c0158bf7065e2f7c449816f010a0ddc1ba811d00fe067423084490a6a2332015c01304b21c4437188a700b601ec03983b5137a032c0158887070d00ae1da89bd0bc6287435487bf0f8225c449986ef0da6187426d8beb12221244231802b0011032e0098a1d004e04141a48351116a0b3c4a080cb023f0b3c4a08319062e34f40e082610246093a03dc2590026009c08283db00e60ed403ac3f507e2025c02c8557116101ce017825880b7004c01381050dc60c8403a807300b601ec17981370e161b7436f88bb125233fc1e583d5117e230445988c3118a0d5c2de82231a4d01ee0098073004e04141c08137117601ec17e801300e6016c03a813711761c2c0af802706421b8c08f88b506a223145de87bf12e22e5444788c2823f117c01380130dc60b3c49186110daa0c844608d35118623144d88be90c4604e202dc0750642009c09982f300e6004c04c805b00f71b7436f892880b7004c04c815f004e064c236807306420f7444c88bd1182011c25a851d116a0cfc69a889303b20a841c687c10f861f143e388270ebe1fb440f8c3b09c2102c38588c50b9617cc5c48b7700b501ce463801300e6) (ReplayFast.packedGroup 6 0x18f42518216805300a409f805a80c710f42a8405d8b7a263a023c5730d25003600680238e06231a006c001001a2322008c9310b01003636380110d7e2d6435d86bd0d4e1c1c00682d90d2e22fc45a8405032612ec274834d069e101c4c086d110d221d443788730f5a1f2439787fb103e2ca42a8838d0046023422a8a830a321a2c39e8ce114ee33dc3b58074804712ec0c98001071a0234345873b1b2e20443f88111022a14a405f8c0107c61104602894e8023008c25884550e0e1a5c45f819309d2011c19386af069a0d3c54189810da202e405f887510de21cc39787fb103e11ec2a884090e0a231460281f1181e253c392873d022a1f3c38f84970756158400840478e0e22fc01184b1092600341a4846d020a22d41678705008e0c841978319112604b469e809b02522a8429882f30e02085c2d689e6808f231427481930d2e0bcc44388991a4a30ac58987c10bea17bc2f3893313662af402380bf0fc900a6037886d0386107415d40238e0e22fc27484bb0326003416c86970e0a231401183270d5e0d341a78c050da221d443788730f921cbc3fd881f1a4a121c5948d2b03e2365c3998029148d008e38388bd0e0a231445f84e90976064c00686c7069222d4167802306420cbc5ef885d06322b644f18ae3112604b4094812b080a01fc004805d1a0e15440f88517085a22e438083b3009a2c2431e405d865e224c45a8349059e0c8418c81290d8e2f7c4f1807f010204b456c8405080e01b40958ae3001212ec0c982d90002208c40c881d0e5e1fb4031836b0506019c05a805b11322bb445c84450766013402e405b80da012c02d406789761a5c27489211652291c5c58d3301de179c4e9406397be22d41a482cf06420c6409489e300fe01b40958ae3001204b456c840502c2023c08a80b50066016c44c8043117211141d9805d80d600c202dc86d03d2019c51c40238e0e22f438288c5117e13a425d8193001a000402e816500460e343e0893300b6011c690405d89d2064c684805d1046206405a80bd0f9224cc4498d2513621b4c1368299110e22ac03185e303861612047c157012901ce3638321065e2fdc5ef885d11261afc16789e310262b64042806d189e36640ce84050012141c2238219005a007c215825b013d01a60238cd500b22632011c2f3110d0036006834b1165003634b86c70692000445a86bf0e0e22cc1a98355001a0c841c18385065e0cb45ef8ae3112622fc62784bb09d2002400580230cfa19c433d86ab0d5a1b2438288c51632154440b8823103220743d089211a661fb423d86570cb618743808517185a22f42968069080e2e7c1d28405117223043028c57036d01a64c6871907fa1cdc42380690c62023c2cc8bfc80471b1c5ef832f11261afc1908ae3189e0024038800b117e13a445986970e0a231401186cd0bc617bc46081ef077209cc5ab88b90496091c46181f10c7a205c3808801095e22f4296806591ca1012011c4e90976000434b886910de21cc3d087fb103e2ca4683855112b6303c0f88517085a1d1439e8701102a1f4438d8c350c3a008c22a80e70d4a01cc3b9402391721a5c294802307320eac4bd85bd004e0fc2006c70711660d541a9800d0e0a231435686ab0d2e22fc0c984bb09d22c642a8882310321f24499805900c9003604486430e0e22cc1a988b50d7e1a5c1a488bf032612ec27489810da2145c43a88730e021f2440f8d25136215440f88299110e22ac006842d1172224c0318085189e0024038805103d209ac11d8247043616c41fb40898e0a2312032c6ad0d560192043ccf7186a01cc3a54075824e08fc1834065931a2f0c5f1401584ae095400a806480e719cc0de82e280bf07742c4400d89ea02f4006838d0f822484499840101fd003627a80bd00be21d4437872f0ee21fec08b813d08fa021c006841302b9017e27a80bd01fe1b4c20087ff0e5e1dc408b813d010e003420b815c80bb26cc40c8d0680b724cc02386970da21b4c55e86ab08221c8a023c697008d01662798426808f1ab406a402f8d8235ca015c32f118d009e46183d51179008e2718be680270b7c170820103fe29e2008c69715b621641648cf68003004c01580010022008c47f850b09f61b6c50784048047004c0158027020a008c00082f30dc600443868cff07aa0f2c38588c3118222cc45f88c506ae064c31185bd14c6088c41a87bf109621f402f8c93191a10cc2f88652802301d43718013004600ac00082f308be009c0828011076a123c65483d511aa23fc26d8381118e00bc38b88bf008e2b4c5ef404786ae36545de85170f7e1f0425387a11266036c4f882e0805f008c0158013118e1aa403a83570002117c1798027020a00441da848f19520f5438889011212224c4418187065e2a52008c07506ae1b8c0098023005600041798027020a00bc67f83d511aa117c46388bf1182353c1ae8193112607541d78daf115600445fb8085003a05340044011804e064c1ab835d0056000422f8bbd1b2a1f0428d893300222b3445a84db019500be0098023005600041798027020a028446083d5118e230c02c80888003058c12c802b0002231a015c02f0e1a1b8c01588d1004e01d41ab88bf117a005e07384b5002d00be011805b00260264015802700ba22fc01783b5143a07b40f2823900120fe423185571221)))) (q (q (ReplayFast.packedGroup 6 0x22fc25380db01fa02a44ea848f09b6107c0a68893065e17f43df87c10f4224cc4f8815505c100960178033004a00b645a8bf7005a012e383804a80a313c4529404b916622fc45e834b0586064c495402d97ee1c14383802d112e1abc1c088b3117e0d14449834b058613c452880510f7e1f046a787ad0ede24cc0f58301027a1b4c11e806115c900b622f86af005a275426d88b3118a22fc6af834b03260e243e087c71266311453286d3051623042f18a0e805b117c35780d1019222cc46288bf00120d2c0c981e307121f043e187c712661d7c40f8a650096230431788b8804b00bc01982510d7e22cc00f88bd001a224c0c3832f0e0e22fc25a8c5f09e21d6c3ae875f0f4220043b789330f86206c48b813d0da617f41c684e101060d4c4dc82ae801b021419d8c4f00b600940068009043207a4038824d029e0c440b4826a803f1afc1c0845f003e0c841978ae31126009400e401f8e0a231438388bf08be1afc00f89d5091e107c0128893131614542968bcb099e2564016868f138628641db88c100aa22e2016c693063e16ac123863c804b021419d8c4f1abe002412581e900e20c54135824d02522ba200fc705118a041438388bf08be1afc654805b112606bc02e80d3115a007c016898b004a01f403c852f06361c041fc863d1172273c0cd8d60804b034c012845f115a017c07e807f00260adc15d841b0a29017635f805b1126117c00382d7015202ac02e869300260c6412e824b080a0eec46085730bde16bc5008d611171017e22f86bf0562091c02e80d301fa07a4456802500261454212826e80bb0b5c04e405b810a0cec6278cc680a30d2c54989350bf900ce01987070e06022444988ab117e014446340558bde3582028c32b09e2011a025c4bf115d011e2fb89b1126a1b4a019c89905e61c0c45988ab1b4a2f7c463819300660e243df87c10f4224cc01780470096353c46088bd0bf601ba025c45f0f8224cc6a785ed104e230438285fb118a1b4c6d486cf09b613b426f80990cf2323c00e87ef01be0e640da805f0e4d011e0c983890f8224cc3df87a1008e199c33782df05c229bc0f980db117a117c38284a9094e1bec46289670bee0f6436984db11fd011e0c983890f8224cc025845f008e22d435786cf0da2178c26d889901ae0072025c705117a01d4462404783260e243e08933020a012c26d86d30bee0222019c34b116a00bc02a8d4f006601ac45e403386aa041422f8705008e23140288ab90f8a0a9426d84df0fda27540198ca907aa230c02e88c080ab0d2c45a86bf0692015445e86a501ce12d4035866d00e61c1446289b10bee0a943df87c50da620043f6805a80e721d43e489b1011101ae25a80e70d4a0d2c45a86bf06921c1402388c500a21efc3e087c50bee0a9440089330fda1b3c33d805b8936145c29d8aea80ab0414382804b09b6014602388c518821f02025c8ff0065011e4d888c48067117c246801d195223a41ec402f9176002e000800b1191003600688988053053c048814a80171c0c005400d810a313c18b8d9906320024123824b080a04a4038807f056e070c20e8421057604fc025400b918e023c5ac86bf00562f7c3828321001a041434b88c51126021400582cf06f221744f18813036201cc56b8c4f1b320c6403688bf080a002427480291132221c5b1838f11721f0422283b3009a2484035803100b602d456188bc80170e04082800b043a0bf2005c8b3118a1a5c006800b117a12c407386a5005e0f7438388bf032613a412f8c2d0136147c05f80330f42024c14280770fa61cf410083d08067064c082875b0f7e045404f838e805f1a9407384b1118a1a5c006810511721c1c45f819309d207c412f8c2d0136205c411851f017e1e843e48077012a0e3a005c08f113222cc0158893118a2d6435f8bdf0642041438388bf001622e401782b7056201fc4f0852f02520c6418a87011aee092c1ea863c805f0214052896d006600bc00480fd03d201c40e1816b04d6176c44f8618805f1afc6278047005d00ce04281eb006611942968865094a0f5402a807100a2093410d89a080ab270c41f8d99127e01544f040a5810a1afc58f8013006600bc00481e900e201441268836805f0b5c017403383d60782009c4650a5a129a005c4bb001a13a412f8193011e226401588930d2e2f7c1288b590642041421b81f1102e208c40c881b0f421f243978921104e1f741c78299053e002c142811503e600cc4d088c10bde05fa005c933086e13a425d8493010a1a5c06d80e30e4a1d1439e87d500160f4c00980090386178c69986cd02121aac35683e707361fba009c92109d2361c05280b503d62914460400b89d212ec04286a3041a23040f580a50012002c61a8012814b1afc6278d8713c202d44a485e31a650286366867910f1027e14f894e808f1bfc37e8b0e805f02140958467005e011a025c04b03d200c204dc9571585023e000808f119102663df87c10f4224cc170867d14c9025e3d081c8812b0a7c39e408f8e06023a049c6a5006d023e4638707001a22fc0c984bb09d224dc1c486ab0d5a1f043e3893313662af440f86d3017e10442a887190f9a1c1446285ef086e0eaa046cb2107d101d615285f7070e1efc3e087a1126601be6968a6e80ab01544d0406780022322006c001001a232202dcb0907e6) (q (ReplayFast.packedGroup 6 0xc17788b30d2a30dc45585ef0aba17140fe86a3000e22ec02588270b020e6404788b50e1202b41c888c919f2136c278807b1125023e49986af05861d2c229894b0915012e41981c51ab5001e46282f71132000c17788b303fa001c27480ac800f33e46ad40039ab60e044cc82f705f2221417788b311721b8c34f86a9000623040658115015a0e541c883cb004e302c28e8077096a039c45a88bb093e0ed44d7880b100225843d5881710fa331460f88930c3a04040f9811b037e0b8c66482c110820c5a001c2f9110a0bbc45988b90006231417b88990b961a542f780ad0d52039c34f80170a3a12d41b383691a262cdc24f8803100e258449987ed10fa1b3404e84ed0095000e2ba86e305ee0be44628381117a009c001870f133202b41ca839707221a542f780070d1a117c07d83c90831001e37188b30176001c06e8ca9094a02bc07b86870d1e145c0a08319099222d40a5808f138d059e3a083ac82cb060c0ca873c827f06041b4813e82c713c4534416188c6117c0814157876a042a0aac3531b71051649787a1123208041a9889a80c70654031413f81c605542908166826b05d40ab412b8ad60b5434940198b022fd42ae8630801f003c00c822e82530b1c0a241258d7e0c6418b812903822ac4019411d8b8a2b3a08ac0cb003e03ec08e85d701d900be0178ab681e71aac30f8afa81df02c453840c5885a0fda061c51d044d028e349870108c204fa045c12b024a01fa041c6bf0676031462789e106f60df40d08220807b00f422a847b07be016a01ec54b01161522017c4bf00860aa421b85c910ae213c42a87c90e5e1e3c3ee881f10720e3469f8115179a28cc2a7802f05b604d424a80a301de1d4c3a680c2800b00f404140038006001405d868d01e5034e0698a7d07ed00e601c87c082bf0c9c161834b02bb29841e3415b87fe100c30c40eb8f1203aa0acccd5013a2c620abc4d502810396366839919bd015e4ef805701960394252811d0b1e16442328c648273117c01b80cb0271016e352805a814317bc0504047865a011a00bc6a5002d055634f815a826f1a6c09b40878b8a021a01fc4bf007d054e1968248829f13f4540414d8a6e1c5a0a3c5370a25050e29b8450828314dc299413f8a6e14c2095c1ad117d04960cf88be815b1c5445f407b810a01ea054c0a9015a0bb409284a881d720a4075400793be03cc00380ba814b04ac052413d947a08c401e872482732f6c50d41378d5217142fb82a30c462dfa068c32f055217bc34a896b18561f043e184f7104e24cc3c4858110a22f344b240758196007c08e80e501a203cc37b8591038e01d2099c21d00190076063801c8263299c62d8a32824f117c34941238196164205dc92d095101ce27486970b920e7c2f780bb0cf619fc0394037806e230a08fcb0f1185047614988c2822f0854461411198ee230a086caf51185015e02b88c2821726f44614109939e230a083caef118504062da88c281ff23a446140fd8b2e242207dca3f118503e616888c281e7306446140ed96ae230a075cb831185039656488c281c32cec46140df943a230a06ec9b71185035e31c88c281ab18d446140d38b72230a068c5b71185032e2b388c28193165c1ed40bd8b2e0f6205dc39f0d3212e427482f1115211ea053c0a707d902de0f78592814321cc41680a08167064466940b18a86151c6154051831a0142025ccd100961952055c2a91a4902960c7814a813f0ed40d2409d8d5a137c366409b8bee2be201cc933104e076401c4095853a0aac345409388ce03c4254406b89e201aa048c2e305be0584076408f918e0ca444940878c4a07ec2d44083855608c2040c36101b900fe01f8191022901e605f8afc80ef13a434b869f0d52147422a801701ce30b4406836906ce064440588030e7a1eac4908c07017e021a03ac95f143501ce53586cc80df0aac14e898c80d717dc19886d280c31efc3e087a1126627c416f405f8c3e082a02ec14310c1016e24d849901d62cda02ac92f0f42188c2e281fd1299012e37686f304f6322a01cc5fb045100de35d8c8480671c043838530805f055c487402d875e117c01c886b11fd0036381800c803b0b3c042833b15ae007428688de801b003444c4029891e2dec24640258c0a21da006c2f30019007e2d988c2801b00bc0198025016a003445a801f16b2012a00fc45f13aa1c14247870709b622cc4638b59118a22fc1a586af03260e243e089330da6299436885e31182199c0f583b50b1e035c45c828b0d0e068a006c025016a00bc0198105118e007c006889301760cbc45e88b30e0e22fc278802902a617f2014c8bd06aa0d4c25a832f030e039c0198705118a00a445c802d0bde23040f58c32805b13c40c486d3087a21d44a78d1680530cbc27884b5030e358452985e30bea17bc2f3882311821f240f5858f16ae0e34243855b118619243278ce118b9003635f8085067600341be89e102020adc036802904d607a442d800880530cec125830d1abe00a200fc8c7020a015400f4025805e00cc4638025005a0d240198251020a0dec1be88b300fe020402a88bd1b4a039c3528193096a162c088875b0eba1d843d08801006e24cc3f68a6f122a245c142866f0cfa0b1428c8279055e1c944dc877d0d9a081429d859b0b42194a02ac8b306fa0d2422f87070dfe) (ReplayFast.packedGroup 6 0x121c034402197560d4c0fc8060803313a403186970032202c40187c91266314c034401989d2018c22a86a50d2e016c28f8519166e1c9439e8abb0f9e1d3c07480190ff621bc66a80590f95006e0268bf6803311ec23f801b01820eac0c68912801f000c45b8001000e369c4648703118e007445d84e90d2e003445988b9008a1c1444388c5113223042e585ef001e339c00886d3185603bc00c842d06a621a443788730a820e641f888010ff6207c01386a50079003e00188b7000223240038703118e007445d8697001a22cc45c80450e0a221c46288c10bde28b445a86bf1b4e008c44988990b9613a417e832117be2b8c6278b0b0012013c038818b001e0fe41fa8031085a277c01381cf020612b40508121103e05ec4c8400f80e2062c02786bf189e2b8c3818b4b07660084551842300fe050c09680d7001e00ca010c6bf028e056c264882104ea282c380401d9172000c45b800111920114003800d05fa22cc38188c71b4e1c1444388c5113200844608d4f0bde28b445a86bf0046224c00e832117be2b8c627809d001100762f785cb19ce02c400e83990032136c2a2807b071a00e445540198bde172c00886d318560d4c4378871046a20a43f688490032195200ec42d07e2007467783cb004e00446af86a504660d4c2e8822b1631008e015804a804322e400188b7000223240228007001a0bf438188c71b4e1c144438157076a178c00e8021112600ac0c689850da5008645c8007001a000c45b80011192011403a89df01be0ed406582fd1b4e33bc0668d5f1082123c06a869102e2028c03e89b4803b136c2788cef1125003600188b7000223240038703118e22e46d380450e0a221c462889905ea221400588bb001a00740ab80210bc60f2c01384b5004622d446d86af1a4a288c3df87c10cce19b44008933093a1b4c06d84db09e203e431d8cc91125008e00388b9000622dc17a8885001622ec00088c9008a226438288c5110e1c0c6d388c7001a007406f81cf0042277c0ab85e301960b3c35f895f002a1f043cb8933128a22ac5ef804700d6095426d8893047a18ec02e8124803b002c45d8193118e000446488c11a9e172c2f78c03116a00543e187c50f8e1e243f6881f0caa196c30e842d0f6603ac069851703b2009c45584b5003a250c4494015801622ec463836d0156224c00e8bde801b22dc00088c90dfa0b9c00681711181001e45c8003116e00044648045000e005446082f5110a002c45d80210192117c01186ff19b9008e00188b7000223246d28703118e001c45c801511820bd44428705118a002c45d80450042032447f84db008e22ac1da845f091e22642e28887004622d446d86af1a4a1efc3e0892f12661b4c36885e30cce19ac2ca8c6301523282011c00b1176032447f84db08be231c2e282cf0d7e00b409589e71126156c015836d04261efc3e0892f126602a436980090bc6318a00ac003116e00044648703118e3694003804511321c1446285c50aba00541bc8023110a002c0c988bb01a2224c00e88ab17be00e40a9402385ea001a00ac003116e00044648703118e1c144628da5000e011444c88b51806197a006c8b7000223241a48379116a236c3578065070d001e00188b70002232438288c50046000c45b8001119201143218887000622dc45988b900022324022889902be22d40fe86a3000e23046d382fd009a00542f185f71156003444984f1031a0e343df87c10f861e84499878913e21e7417181cf01b6009404f859511760e641d88abd080a12b400988bc802b171402680af02be023c0798014815f2eac0a287be811f1714337869702ba22ec1aa809f039e1e743c387891266213c36984df131d00560268ce7086610f40258893001a22ac00a84db09d222ec1da8cee802b012c3698c2b10ea05943cc878f0e721e445ea82450029012e278804a809b1b1c1978bdf11260036518808501060022003c003116e22cc00088c9008a22642f785bd001a001a022c133027500362f78695000622dc4598001119218946d38a2d116a011444c800d0275011635f85ef0d2a22dc36388b31172087461b8a8b05fa22ac0e78105008a0c841978893011e021404189e1161600240d0806d009a2a8c471803102920edc0968146811f16f42ae8ae31616313c0048071009e00c41cc8581104a20a4497884f1662196c1e580c4808b17bc34a8a8b03b607f42de808f19ce0d540ac843d10ea1c943c78044813b031c6d7408f82ba0f1c33e806581b21f02022c0450461012e0c68c2a80231b4c49a83c6801f0fdc1fc83cb13be0e64598855d0021001e418820680071c4c0014005986a2ed2001c8c50006001c4608d5b0c460bdc44c85c505de22cc0fe86a305f222141c08999015a0e541c88b550d5222d40478785000a003c3d387a50fbe21f408e8d63183e03f41e7852106ce251a007c8c5011e1d6c02588ab0d52188c2e281fd0d46001404e883510fa358c60f80fd0a2e148445e8367176a019425380db05c630d4682800f022614fc08740658d221a242328467062e2b8c004824b00c9027631185c503fa1a8c08e894d090a038c07383671885023e2e281fd0d4624bc02a82270186047406d8517162e22f2025c6230b8a07f435185f7054604dc32a836706d2212c42b87a10f1e046409e40078702266446282f71132))) (q (ReplayFast.packedGroup 6 0x221c012401d802a00a445e800b110a000c00988bb000e0bec44c8705118a369438188c70e1222dc00e88b502be34ea00ec4db019e255400484f11126137c27686a1079a170c21b86bf0056147c00e8085013622aa012c6a10016221400183cd1176001c17d88990e0a23142e185751b4a10dc38188c7004a1e7c3ef87ed091232ec02f8ab7007617d4013816708b61caa015c43709b613c44aa80cf11260024066812b0922114c1cc8a9c8053002c44280131176001c17d889900060f7400a80bd0e06231c38488b70e0a231407a895911661be40af801f1169009e005888505f6226400183dd017a369438488b70e0a231428b802b04050096005888505f6226400183dd017a1c1446285c31b4a10dc38188c70e1222dc438881d00a2152452988930a2e05ec4ac88bd079a00ac0058885019a001c38288c50006369421b8703118e1c2445b84070bea2adc369884f06422f7c5ac87dd014a053c1f28405128a0e642b48c570b2500560058885002622ec0038705118a000c6d284370e06231c1ee8709116e0bec44c888705ea173c03a80e107ae207422f8051141a224c06689d5091e00a426d813901aa15240b88517038e2b1400440138e0a231400588850006369421b8703118e1c2445b869709d2005400988ab17be0a942fb8a710b9e009200ac703118e1c144628da50016221400184e9086e1c2445b86e30d0619d433d845508b2115c17a82fb1166226444385cf005e00543f68aed156e179c2fa87ef0f961d6440788430a52152440b87a102aa02440fe8630802b13a434b8871103a2f7436685490bce348a009c703118e1c144628da500162214001807311821c2445b86e3002a0e6401388bd05ea0bec4598899110e00b4091810b03ce07bc4a2800901e2004a016c437005e173c45e83a107360e6427483dd110a02f4351815f03fa024c45a802d07c208c43c287870f1a1e840a28921103e29fc0288063025235e4392402d8d460f7405e85cf117a01cc46084e9086e00b42608945006201442a488930a2e021425280090d1a02da018c1fd0d46205c411892f0f1e169c3ce855b039e164a017c35503060e2c4c18990805b173c21b801d15da336430f87ef0f96263411a880f008214a4097402780162214001801507360e6438188c70e0a23146d284e9086e1c2445b8493004e0f34350872b004a00ae28c851f0d420f342e18437003a2bb466c861f19c235b462d8a84803b170c425884f125e1f7402f801c804f1c0c4638705118a36940018073118213a434b846d086e0f7438488b70212045c091810b1132221c13085e304ce173c538885d16b100560058885002a009617d8898802b369438488b70e0a2314005888500061c0c46384e90d2e11ec3fd881b14a6060c03187fd0fda1e7c3fb8073118210dc15485cf15da2adc60883e50c3a179c2fa803b0796005466c859d0b3e263439e86ad05ea254461a88b2803f024c22f8a0d0256002200ec7cb010e2a1439e400b8e12002a00cc1fd0d461e84497895d129a159453c40158196007a005c705116e04cc4438899020a231400185cf001a1c0c6d288c7097e10dc00580e10f8a02ac41c8b5905fa0d2400a400b8326000c25f81331132010c1ee8705110e002c45d88c5017a006445e895912fa145c06d8c23195500660c98437097e010c2e783cd197604bc09887e30fba147c28c87c9109e263c36580aa801b003c46080030022006c46285ef0b92001c44280731176006445b870911921aa4006824109da137c01288b30d3e0074010c2f71131007626d8003086e010c00e8021016630a2012c0031182001c442801900470bbc45b4021808612fc21b8cab1046206c39787dd014e2efa00ec4db000612fc28b851d117a14f422f8959094e323c1e580db0732023200cc0110036231403985ef0b921b1c1c08193029a04cc44c8887005d001e17a8007001f02b46d28018800f2304008801b1a9e001c00e8709116e000c4628073117610dc2f785c90d8e041409d8887001e196c0118bf717be2134449807b018e209c49980cd09b60394247401d8022006c36382f90299006e38987050033019c45b4007800e0046463870300ce2662003c00705f222da006c8c500060f746658c671096117c3de40079a9e230400088c9000e022445980030b9217bc006400f8c8622cc4438ce6801b190c00088c906920414001813b1132221c1e38a2d0f821f1445a89330fda0dec3698ab70cb6136c045842d05b9001e00088c90d8e0d2408288c100060c845fb832f17be0dec4f0837d11260214041806d03322c2c004814902a20124186830b025a04ec44c8cc3118a369c2e680db116601cc21b82a90bde22ec32d8d5f02c2212c04b8036800722e400188b70002232402288990e0a231444380070e06369c463800d11660bf400783490dfe1bf408f88bd0d4a00644608d4f0bde008c5168893116a0dec4f0837d0332014c0088bdf010a020c58581b2802317bc1e38011013213a406d89cb117500661a488990002232400d8171078e0a444da87c101da037c49985e3117613a4369400f9172000c45b800111920114003800d05fa04144598703118e369c38288c51132007445d800f0aea006c01088bd095a0062010c0cb00ae1bec083401989d21a5c35280210032205c41188190f4220043e48933122e) (q (ReplayFast.packedGroup 5 0x332c66c8d1e801f13a421b84bf0d36188c4ca851b0a421a5c490893316521b342f3806f123e07dc00a400d8d2e13a435a87d90fb61f744b8893310360d8c5ee86cd181e347a005c69709d212fc51981310fb61f740c089331036213c5ee86cd19d2179c129851b00de31c2002c007119200044cc80091176001c464800f1166000c00988990b9e12fc21b84e900e62304005801503fa03843d3881d0ffa0014607807915fd002e00488bb0d2e13a400388c9001e22cc0058003002622642e7800d097e000415182ab053a005c00280e3012a1c943db87d506662b34434886f0fba1fec519807907a6188c00c40178d2e13a435487a30f5224cc40f8bdd0d9a347c67440158d2e13a435485cf008612fc11887870f1a1e24499881f109e2f74366825318e1004e00388c900020bdc45b400d801222ec00388c90006000445b8a4100410026004800f1165002600688bd000e23240738c0b001222d2007c00711920004011400d800e232400088b708be003400a88b5001e001c46486b50926190c0018001116e1a7c4f9836101021e943ad87d910fa00fc07e836506c62bdc009400d88be001c00183dd01b6129c4be8517026a0f2c05e80071192000c00088b713320034354839507220bdc1778899116628cc34f87d9010225c445a86ed062a187408d8170802b001c4648001116e0024007c2ef1165002600388c9000600044cc86a9001e1f643f187dd12e204fc397881b007e002445e8017183e00d41b3862109da3642004c003097e001c4648001133210dc00787dd1036058c449884f0fc61cbc006845f000e232400088b7067226640018437097e0e5c17b88990086173c089809b016a22ac2478085014a0f04004400f800e23240018001116e003c009ca330041003e00388c9000222dc1e58021000e23240018437097e190c082869f05b20f7410e80430b9e0fb41cc800f117a134400b851d022a0da446085ef0482344c6be400f88be2ab2002c2d900060f7400388c9000222dc236800f00362664462807311820bdc44c80050eb61d8402a879f160a0432002c043097a1a7c01f811317c202fc05c8927050a0014171400b800e232400080771331001e3818da5001622140018709116e1c144628013097212cc00388bb117a0bec17a845f1132221c4598a0d0b9e0054065801d116a2d641a583c70f861f143c487ed15da2adc30e85e302e22ebc076401d88be1afc07f8973024d005600588850026001c00183dd1b4a12cc45e82f511660bec44c84b911761c0c4638709116e1c1446280bd02be256445a86f9003d004e38488b7001622143828013002a0bec01488bd003a) (ReplayFast.packedGroup 2 0x2006c4624001800e232400088b7015a001c4648001116e000c17c88848007001c4648001116e008400388c9000a1ad400488bb000612fc21b864307ba010c2e7801109d201cc460800b0796044434d8623132a00341f6839b0742003c40c884d181e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1570478 : (runProg 6 (evenMask 217) (s1570478,get4 s1570478 0) p1570478).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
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
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h26 h60 h64 h90 h92 h123 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u124 := (R (R (R Z4031 u26 26) u60 60) u90 90)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s1570478 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3716,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z935,(R u101 Z1892 101),Z2783⟩,⟨⟨Z334,Z3885,Z334,Z334⟩,(R u7 Z1148 7),Z2141,(R u57 Z2927 57)⟩,⟨⟨(R Z544 u67 67),Z4145,(R Z544 u67 67),(R Z544 u67 67)⟩,Z1469,Z2366,(R Z3263 u123 123)⟩,⟨Z765,Z1606,Z2562,Z3505⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,Z973,(R u101 Z1937 101),Z2808⟩,⟨⟨Z387,Z3993,Z387,Z387⟩,Z1193,Z2211,(R u57 Z3013 57)⟩,⟨(R Z594 u108 108),Z1500,Z2392,Z3323⟩,⟨Z795,Z1727,Z2613,Z3572⟩⟩,⟨⟨⟨Z160,Z3806,Z160,Z160⟩,(R Z1044 u5 5),(R Z2034 u39 39),(R Z2857 u103 103)⟩,⟨⟨(R Z461 u26 26),(R (R Z4028 u26 26) u90 90),(R Z461 u26 26),(R Z461 u26 26)⟩,Z1235,Z2276,(R u121 Z3149 121)⟩,⟨Z682,Z1546,Z2444,Z3386⟩,⟨(R u65 Z843 65),Z1758,Z2651,Z3615⟩⟩,⟨⟨⟨Z247,Z3854,Z247,Z247⟩,Z1109,(R u121 Z2096 121),(R u128 Z2899 128)⟩,⟨⟨Z497,Z4071,Z497,Z497⟩,(R Z1364 u28 28),Z2333,(R Z3209 u122 122)⟩,⟨(R u7 Z722 7),Z1566,(R u57 Z2497 57),Z3436⟩,⟨(R Z889 u26 26),Z1822,Z2748,Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z3722,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,Z944,(R u37 Z1906 37),Z2790⟩,⟨⟨(R u7 Z341 7),Z3951,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1165 71),Z2152,(R u121 Z2940 121)⟩,⟨⟨Z548,Z4153,Z548,Z548⟩,Z1473,Z2371,(R u128 (R u124 Z3297 124) 128)⟩,⟨Z771,(R (R Z1629 u28 28) u64 64),Z2566,Z3510⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3778,(R u65 Z68 65),(R u65 Z68 65)⟩,Z986,(R u101 Z1941 101),Z2817⟩,⟨⟨(R u65 Z415 65),Z3998,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1200,(R (R Z2220 u108 108) u123 123),(R u57 Z3106 57)⟩,⟨Z628,Z1510,(R Z2408 u39 39),Z3328⟩,⟨Z799,(R Z1734 u33 33),Z2619,Z3578⟩⟩,⟨⟨⟨Z178,Z3825,Z178,Z178⟩,Z1054,Z2055,Z2863⟩,⟨⟨Z473,(R (R Z4033 u26 26) u90 90),Z473,Z473⟩,(R u57 Z1253 57),(R u101 Z2304 101),Z3167⟩,⟨Z699,Z1553,(R Z2456 u64 64),Z3397⟩,⟨(R u65 Z853 65),(R Z1763 u97 97),Z2659,Z3619⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3873,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1121,(R u121 Z2109 121),(R u57 Z2915 57)⟩,⟨⟨Z509,Z4075,Z509,Z509⟩,(R u92 Z1373 92),Z2341,Z3230⟩,⟨(R u71 Z733 71),Z1572,(R u121 Z2519 121),Z3445⟩,⟨Z902,Z1842,Z2758,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3754,(R u1 Z38 1),(R u1 Z38 1)⟩,Z958,(R u37 Z1911 37),Z2796⟩,⟨⟨(R u71 Z362 71),Z3961,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1172 71),(R (R Z2169 u108 108) u122 122),(R u121 Z2944 121)⟩,⟨(R Z569 u28 28),Z1490,Z2375,(R u128 (R u124 Z3307 124) 128)⟩,⟨Z776,(R u128 (R u92 Z1639 92) 128),(R (R Z2591 u116 116) u122 122),Z3519⟩⟩,⟨⟨⟨Z87,Z3784,Z87,Z87⟩,(R Z995 u28 28),Z2023,(R Z2832 u39 39)⟩,⟨⟨(R u65 Z431 65),Z4010,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1209,Z2227,(R u57 Z3116 57)⟩,⟨(R Z647 u69 69),Z1520,(R Z2430 u103 103),Z3351⟩,⟨Z809,Z1750,Z2639,Z3595⟩⟩,⟨⟨⟨Z183,Z3829,Z183,Z183⟩,Z1076,(R Z2061 u103 103),Z2878⟩,⟨⟨Z484,Z4042,Z484,Z484⟩,(R u121 Z1276 121),(R u101 Z2313 101),(R Z3181 u64 64)⟩,⟨Z704,Z1557,(R Z2461 u64 64),Z3417⟩,⟨Z865,(R (R (R Z1788 u3 3) u33 33) u39 39),Z2700,Z3641⟩⟩,⟨⟨⟨Z290,Z3877,Z290,Z290⟩,Z1126,Z2126,(R u57 Z2919 57)⟩,⟨⟨Z523,Z4108,Z523,Z523⟩,(R u92 Z1428 92),Z2345,(R Z3234 u64 64)⟩,⟨(R u71 Z742 71),Z1582,(R u121 Z2532 121),Z3458⟩,⟨(R Z911 u90 90),(R (R Z1865 u108 108) u116 116),Z2765,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z968 u67 67),(R u101 Z1932 101),Z2800⟩,⟨⟨(R u71 Z368 71),(R (R Z3981 u26 26) u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1182,Z2191,(R u57 Z2954 57)⟩,⟨(R u92 Z575 92),Z1496,Z2383,Z3318⟩,⟨Z785,Z1712,Z2601,Z3534⟩⟩,⟨⟨⟨Z156,Z3791,Z156,Z156⟩,(R u92 Z1010 92),Z2029,Z2850⟩,⟨⟨Z444,(R (R Z4022 u26 26) u90 90),Z444,Z444⟩,Z1221,Z2234,(R u121 Z3138 121)⟩,⟨Z674,Z1529,Z2436,Z3373⟩,⟨(R u1 Z817 1),Z1754,(R (R Z2645 u116 116) u123 123),Z3604⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3833,(R Z188 u67 67),(R Z188 u67 67)⟩,Z1103,(R u57 Z2074 57),(R Z2884 u64 64)⟩,⟨⟨(R Z492 u90 90),Z4049,(R Z492 u90 90),(R Z492 u90 90)⟩,Z1341,Z2325,(R u128 Z3187 128)⟩,⟨(R u7 Z714 7),Z1562,(R Z2483 u108 108),Z3430⟩,⟨Z877,(R (R (R Z1814 u67 67) u97 97) u103 103),(R u101 Z2732 101),Z3652⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3881,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1135 7),Z2136,(R u57 Z2923 57)⟩,⟨⟨Z535,Z4140,Z535,Z535⟩,(R u124 (R u92 Z1439 92) 124),Z2359,(R u128 Z3240 128)⟩,⟨(R u71 Z751 71),Z1592,Z2554,Z3495⟩,⟨Z922,(R (R Z1870 u108 108) u116 116),Z2770,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3718,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z938 u3 3),(R u101 Z1901 101),Z2784⟩,⟨⟨(R u7 Z337 7),Z3886,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1149 7),Z2142,(R u57 Z2928 57)⟩,⟨⟨(R Z545 u67 67),Z4146,(R Z545 u67 67),(R Z545 u67 67)⟩,Z1470,Z2367,(R u128 (R u124 Z3291 124) 128)⟩,⟨Z768,Z1608,Z2563,Z3506⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,Z974,(R u101 Z1938 101),Z2811⟩,⟨⟨(R u1 Z389 1),Z3994,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1195,Z2214,(R u57 Z3014 57)⟩,⟨Z599,Z1502,Z2394,Z3324⟩,⟨Z796,Z1728,Z2615,Z3574⟩⟩,⟨⟨⟨Z161,Z3820,Z161,Z161⟩,(R Z1046 u5 5),Z2048,Z2859⟩,⟨⟨(R Z465 u26 26),(R (R Z4029 u26 26) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,(R u57 Z1248 57),(R u37 Z2278 37),(R u121 Z3150 121)⟩,⟨Z684,(R Z1548 u90 90),Z2446,Z3388⟩,⟨(R u65 Z847 65),(R Z1760 u97 97),Z2653,Z3616⟩⟩,⟨⟨⟨Z258,Z3861,Z258,Z258⟩,Z1112,(R u121 Z2100 121),(R u128 Z2905 128)⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,(R Z1365 u28 28),Z2335,Z3211⟩,⟨(R u7 Z723 7),Z1568,(R u57 Z2499 57),Z3437⟩,⟨Z891,Z1831,Z2753,Z3660⟩⟩⟩,⟨⟨⟨⟨Z35,Z3724,Z35,Z35⟩,Z947,(R u37 Z1907 37),Z2791⟩,⟨⟨(R u7 Z343 7),Z3954,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1167 71),(R (R Z2164 u108 108) u122 122),(R u121 Z2941 121)⟩,⟨⟨Z557,Z4154,Z557,Z557⟩,Z1485,Z2372,(R u128 (R u124 Z3301 124) 128)⟩,⟨Z772,(R (R Z1631 u28 28) u64 64),Z2567,Z3512⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3780,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z991 u28 28),Z1957,Z2821⟩,⟨⟨(R u65 Z418 65),(R (R Z3999 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1201,(R (R Z2221 u108 108) u123 123),(R u57 Z3110 57)⟩,⟨Z631,Z1514,Z2409,Z3333⟩,⟨Z800,(R Z1735 u33 33),Z2632,Z3579⟩⟩,⟨⟨⟨Z179,Z3826,Z179,Z179⟩,Z1058,Z2056,Z2866⟩,⟨⟨Z477,Z4034,Z477,Z477⟩,(R u57 Z1254 57),(R u101 Z2307 101),Z3178⟩,⟨Z701,Z1554,(R Z2458 u64 64),Z3399⟩,⟨(R u65 Z856 65),Z1765,Z2660,Z3620⟩⟩,⟨⟨⟨Z285,Z3874,Z285,Z285⟩,Z1123,(R Z2112 u97 97),(R u57 Z2916 57)⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,(R u92 Z1375 92),Z2342,Z3231⟩,⟨(R u71 Z736 71),Z1579,(R u121 Z2523 121),Z3446⟩,⟨Z903,Z1843,Z2760,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,Z961,(R u37 Z1912 37),Z2797⟩,⟨⟨(R u71 Z365 71),(R (R Z3962 u26 26) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1174 71),Z2170,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z570 u28 28),Z1493,Z2376,(R u128 (R u124 Z3308 124) 128)⟩,⟨Z777,(R u128 Z1642 128),(R Z2592 u122 122),Z3522⟩⟩,⟨⟨⟨Z141,Z3786,Z141,Z141⟩,(R Z996 u28 28),Z2025,Z2833⟩,⟨⟨Z436,(R (R Z4017 u26 26) u90 90),Z436,Z436⟩,Z1210,Z2228,(R u57 Z3117 57)⟩,⟨Z652,(R Z1521 u26 26),(R Z2432 u103 103),Z3353⟩,⟨Z810,Z1751,(R (R Z2641 u116 116) u123 123),Z3596⟩⟩,⟨⟨⟨Z185,Z3830,Z185,Z185⟩,Z1087,Z2064,(R Z2880 u64 64)⟩,⟨⟨(R Z487 u90 90),Z4044,(R Z487 u90 90),(R Z487 u90 90)⟩,(R u121 Z1277 121),(R u101 Z2316 101),(R Z3182 u64 64)⟩,⟨Z705,Z1558,(R u128 Z2464 128),Z3424⟩,⟨Z868,(R (R (R Z1791 u3 3) u33 33) u39 39),(R u37 Z2710 37),Z3644⟩⟩,⟨⟨⟨Z293,Z3878,Z293,Z293⟩,Z1127,Z2128,(R u57 Z2920 57)⟩,⟨⟨Z526,Z4110,Z526,Z526⟩,(R u124 (R u92 Z1429 92) 124),Z2346,(R Z3235 u64 64)⟩,⟨(R u71 Z745 71),Z1583,(R Z2537 u97 97),Z3467⟩,⟨Z917,(R Z1866 u108 108),Z2766,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z969 u67 67),(R u101 Z1933 101),Z2802⟩,⟨⟨(R u71 Z369 71),Z3984,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1187,Z2193,(R u57 Z3010 57)⟩,⟨(R u92 Z580 92),Z1497,Z2385,Z3319⟩,⟨Z787,Z1723,Z2604,Z3545⟩⟩,⟨⟨⟨Z157,Z3792,Z157,Z157⟩,(R Z1019 u116 116),Z2030,(R Z2853 u103 103)⟩,⟨⟨Z451,(R (R Z4025 u26 26) u90 90),Z451,Z451⟩,Z1222,Z2236,(R u121 Z3142 121)⟩,⟨Z675,Z1534,Z2437,Z3382⟩,⟨(R u1 Z823 1),Z1755,(R Z2646 u123 123),Z3610⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3835,(R Z189 u67 67),(R Z189 u67 67)⟩,Z1106,(R u57 Z2076 57),(R Z2885 u64 64)⟩,⟨⟨Z493,Z4050,Z493,Z493⟩,Z1358,Z2329,(R u128 Z3198 128)⟩,⟨(R u7 Z716 7),Z1563,Z2488,Z3432⟩,⟨Z880,(R (R (R Z1817 u67 67) u97 97) u103 103),(R u101 Z2736 101),Z3653⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3882,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1137 7),Z2138,(R u57 Z2924 57)⟩,⟨⟨Z538,Z4141,Z538,Z538⟩,(R u124 (R u92 Z1440 92) 124),Z2361,(R u128 Z3245 128)⟩,⟨Z758,Z1594,Z2557,Z3500⟩,⟨Z924,(R u37 Z1885 37),Z2771,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3719,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z940 u3 3),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z2786⟩,⟨⟨(R u7 Z339 7),(R (R Z3942 u26 26) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1161 71),Z2143,(R u57 Z2929 57)⟩,⟨⟨Z546,Z4147,Z546,Z546⟩,Z1471,Z2368,(R u128 (R u124 Z3295 124) 128)⟩,⟨Z769,Z1609,Z2564,Z3508⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3775,(R u65 Z66 65),(R u65 Z66 65)⟩,Z976,(R u101 Z1939 101),Z2813⟩,⟨⟨(R u1 Z398 1),Z3995,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1197,(R (R Z2217 u108 108) u123 123),(R u57 Z3015 57)⟩,⟨(R Z620 u5 5),Z1503,Z2401,Z3325⟩,⟨Z797,Z1729,Z2616,Z3575⟩⟩,⟨⟨⟨(R Z163 u3 3),Z3823,(R Z163 u3 3),(R Z163 u3 3)⟩,(R Z1049 u5 5),Z2050,Z2860⟩,⟨⟨Z467,(R (R Z4030 u26 26) u90 90),Z467,Z467⟩,(R u57 Z1250 57),(R u37 Z2291 37),Z3155⟩,⟨Z685,(R Z1549 u90 90),Z2450,Z3390⟩,⟨(R u65 Z849 65),(R Z1761 u97 97),Z2654,Z3617⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3866,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1115,(R u121 Z2102 121),(R Z2908 u116 116)⟩,⟨⟨Z500,Z4073,Z500,Z500⟩,(R Z1366 u28 28),Z2339,Z3225⟩,⟨(R u7 Z725 7),Z1569,(R u57 Z2503 57),Z3439⟩,⟨Z894,Z1839,Z2754,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,Z950,(R u37 Z1908 37),Z2792⟩,⟨⟨(R u7 Z344 7),Z3956,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1169 71),(R (R Z2166 u108 108) u122 122),(R u121 Z2942 121)⟩,⟨⟨Z564,Z4158,Z564,Z564⟩,Z1487,Z2373,(R u128 (R u124 Z3302 124) 128)⟩,⟨Z774,(R (R Z1632 u28 28) u64 64),(R (R Z2588 u116 116) u122 122),Z3514⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3782,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z992 u28 28),Z2011,Z2824⟩,⟨⟨(R u65 Z421 65),Z4005,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1202,Z2224,(R u57 Z3111 57)⟩,⟨Z635,Z1515,Z2420,Z3335⟩,⟨Z802,(R Z1737 u33 33),Z2633,Z3589⟩⟩,⟨⟨⟨Z180,Z3827,Z180,Z180⟩,Z1067,(R Z2058 u103 103),Z2869⟩,⟨⟨Z479,Z4035,Z479,Z479⟩,(R Z1256 u26 26),(R u101 Z2310 101),(R Z3179 u64 64)⟩,⟨Z702,Z1555,(R Z2459 u64 64),Z3413⟩,⟨Z859,Z1773,Z2663,Z3632⟩⟩,⟨⟨⟨Z287,Z3875,Z287,Z287⟩,Z1124,Z2117,(R u57 Z2917 57)⟩,⟨⟨(R Z515 u3 3),Z4106,(R Z515 u3 3),(R Z515 u3 3)⟩,(R Z1393 u123 123),Z2343,(R Z3232 u64 64)⟩,⟨(R u71 Z739 71),Z1580,(R u121 Z2525 121),Z3449⟩,⟨Z906,Z1844,Z2762,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3757,(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z964 u67 67),(R u37 Z1913 37),Z2798⟩,⟨⟨(R u71 Z366 71),Z3971,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1175 71),Z2188,(R u57 Z2951 57)⟩,⟨(R Z571 u28 28),Z1494,Z2379,(R u128 (R u124 Z3309 124) 128)⟩,⟨Z778,(R u128 (R u92 Z1645 92) 128),(R (R Z2593 u116 116) u122 122),Z3524⟩⟩,⟨⟨⟨Z153,Z3787,Z153,Z153⟩,(R u92 Z1001 92),Z2026,Z2843⟩,⟨⟨Z440,(R (R Z4018 u26 26) u90 90),Z440,Z440⟩,Z1212,Z2230,(R u57 Z3118 57)⟩,⟨Z664,(R Z1525 u26 26),(R Z2434 u103 103),Z3359⟩,⟨Z811,Z1752,(R (R Z2642 u116 116) u123 123),Z3599⟩⟩,⟨⟨⟨Z186,Z3831,Z186,Z186⟩,Z1098,(R u57 Z2067 57),(R Z2881 u64 64)⟩,⟨⟨(R Z489 u90 90),Z4045,(R Z489 u90 90),(R Z489 u90 90)⟩,(R u121 Z1279 121),(R u101 Z2317 101),(R Z3184 u64 64)⟩,⟨(R u7 Z710 7),Z1559,(R u128 Z2471 128),Z3425⟩,⟨Z871,Z1799,Z2722,Z3645⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3879,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1128,Z2130,(R u57 Z2921 57)⟩,⟨⟨Z529,Z4133,Z529,Z529⟩,(R u124 (R u92 Z1430 92) 124),Z2348,(R Z3236 u64 64)⟩,⟨(R u71 Z746 71),Z1590,Z2541,Z3469⟩,⟨Z919,(R (R Z1868 u108 108) u116 116),Z2767,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u101 Z1934 101),Z2806⟩,⟨⟨(R u71 Z370 71),Z3991,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1189,Z2194,(R u57 Z3011 57)⟩,⟨(R u92 Z586 92),Z1498,Z2388,Z3321⟩,⟨Z788,Z1724,Z2606,Z3550⟩⟩,⟨⟨⟨Z158,Z3801,Z158,Z158⟩,Z1023,Z2031,(R Z2855 u103 103)⟩,⟨⟨Z453,(R (R Z4026 u26 26) u90 90),Z453,Z453⟩,Z1224,Z2238,(R u121 Z3143 121)⟩,⟨Z678,Z1535,Z2439,Z3384⟩,⟨(R u1 Z827 1),Z1756,Z2648,Z3613⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3837,(R Z190 u67 67),(R Z190 u67 67)⟩,Z1107,(R u57 Z2080 57),(R u128 Z2887 128)⟩,⟨⟨Z494,Z4067,Z494,Z494⟩,(R Z1362 u28 28),Z2330,(R u128 Z3199 128)⟩,⟨(R u7 Z719 7),Z1564,(R u57 Z2490 57),Z3433⟩,⟨Z883,Z1818,(R u101 Z2742 101),Z3654⟩⟩,⟨⟨⟨(R u71 Z330 71),Z3883,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1139 7),Z2139,(R u57 Z2925 57)⟩,⟨⟨(R Z540 u67 67),Z4142,(R Z540 u67 67),(R Z540 u67 67)⟩,(R u92 (R Z1441 u90 90) 92),Z2362,(R u128 Z3246 128)⟩,⟨Z761,Z1595,Z2559,Z3501⟩,⟨Z926,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z2773,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3721,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z943 u3 3),Z1905,Z2788⟩,⟨⟨(R u7 Z340 7),Z3945,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1163 71),Z2148,(R u121 Z2939 121)⟩,⟨⟨Z547,Z4148,Z547,Z547⟩,Z1472,Z2370,(R u128 (R u124 Z3296 124) 128)⟩,⟨Z770,(R (R Z1628 u28 28) u64 64),Z2565,Z3509⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3776,(R u65 Z67 65),(R u65 Z67 65)⟩,Z982,(R u101 Z1940 101),Z2815⟩,⟨⟨(R u1 Z401 1),Z3997,(R u1 Z401 1),(R u1 Z401 1)⟩,Z1199,(R (R Z2219 u108 108) u123 123),Z3105⟩,⟨(R Z621 u5 5),Z1504,(R Z2404 u39 39),Z3327⟩,⟨Z798,Z1732,Z2618,Z3577⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3824,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1051,Z2052,Z2862⟩,⟨⟨Z470,(R (R Z4032 u26 26) u90 90),Z470,Z470⟩,(R u57 Z1251 57),Z2299,Z3158⟩,⟨Z697,(R Z1552 u90 90),Z2453,Z3395⟩,⟨(R u65 Z851 65),(R Z1762 u97 97),Z2657,Z3618⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3868,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1120,(R u121 Z2106 121),(R u57 Z2914 57)⟩,⟨⟨Z503,Z4074,Z503,Z503⟩,(R u92 Z1372 92),Z2340,Z3229⟩,⟨Z728,Z1571,(R u121 Z2516 121),Z3443⟩,⟨Z897,Z1840,Z2755,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3752,(R u1 Z37 1),(R u1 Z37 1)⟩,Z956,(R u37 Z1910 37),Z2795⟩,⟨⟨Z360,Z3959,Z360,Z360⟩,(R u71 Z1171 71),(R (R Z2167 u108 108) u122 122),(R u121 Z2943 121)⟩,⟨⟨(R Z567 u28 28),Z4161,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1489,Z2374,(R u128 (R u124 Z3303 124) 128)⟩,⟨Z775,(R u92 Z1638 92),(R (R Z2589 u116 116) u122 122),Z3515⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3783,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z994 u28 28),Z2022,(R Z2829 u39 39)⟩,⟨⟨(R u65 Z424 65),Z4008,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1205,Z2225,(R u57 Z3112 57)⟩,⟨Z644,Z1516,Z2427,Z3339⟩,⟨Z807,Z1749,Z2636,Z3591⟩⟩,⟨⟨⟨Z182,Z3828,Z182,Z182⟩,(R Z1072 u69 69),(R Z2060 u103 103),Z2872⟩,⟨⟨Z481,Z4038,Z481,Z481⟩,(R u121 Z1274 121),(R u101 Z2311 101),(R Z3180 u64 64)⟩,⟨Z703,Z1556,(R Z2460 u64 64),Z3415⟩,⟨Z864,(R (R (R Z1787 u3 3) u33 33) u39 39),Z2666,Z3635⟩⟩,⟨⟨⟨Z289,Z3876,Z289,Z289⟩,Z1125,Z2124,(R u57 Z2918 57)⟩,⟨⟨(R Z519 u3 3),Z4107,(R Z519 u3 3),(R Z519 u3 3)⟩,(R u124 (R u92 Z1427 92) 124),Z2344,(R Z3233 u64 64)⟩,⟨(R u71 Z740 71),Z1581,(R u121 Z2529 121),Z3452⟩,⟨Z909,Z1845,Z2764,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3758,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z966 u67 67),(R u37 Z1915 37),Z2799⟩,⟨⟨(R u71 Z367 71),Z3973,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1177,Z2189,(R u57 Z2952 57)⟩,⟨(R Z572 u28 28),Z1495,Z2382,(R u128 Z3314 128)⟩,⟨Z780,(R u128 (R u92 Z1651 92) 128),Z2594,Z3528⟩⟩,⟨⟨⟨Z155,Z3789,Z155,Z155⟩,(R u92 Z1004 92),Z2028,Z2845⟩,⟨⟨Z441,(R (R Z4019 u26 26) u90 90),Z441,Z441⟩,Z1220,Z2232,(R u121 Z3136 121)⟩,⟨Z671,Z1528,Z2435,Z3372⟩,⟨(R u1 Z814 1),Z1753,(R (R Z2644 u116 116) u123 123),Z3602⟩⟩,⟨⟨⟨Z187,Z3832,Z187,Z187⟩,Z1100,(R u57 Z2070 57),(R Z2883 u64 64)⟩,⟨⟨(R Z490 u90 90),Z4046,(R Z490 u90 90),(R Z490 u90 90)⟩,(R u121 Z1280 121),(R u101 Z2320 101),(R u128 Z3186 128)⟩,⟨(R u7 Z713 7),Z1560,(R u128 Z2475 128),Z3427⟩,⟨Z876,(R (R (R Z1813 u67 67) u97 97) u103 103),(R u101 Z2729 101),Z3651⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z3880,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,Z1129,Z2135,(R u57 Z2922 57)⟩,⟨⟨Z532,Z4134,Z532,Z532⟩,(R u124 (R u92 Z1438 92) 124),Z2349,(R u128 Z3239 128)⟩,⟨(R u71 Z749 71),Z1591,Z2548,Z3489⟩,⟨Z921,(R (R Z1869 u108 108) u116 116),Z2768,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,Z971,(R u101 Z1936 101),Z2807⟩,⟨⟨Z386,Z3992,Z386,Z386⟩,Z1191,Z2195,(R u57 Z3012 57)⟩,⟨(R u92 Z589 92),Z1499,Z2389,Z3322⟩,⟨Z791,Z1726,Z2611,Z3559⟩⟩,⟨⟨⟨Z159,Z3803,Z159,Z159⟩,Z1041,(R Z2033 u39 39),(R Z2856 u103 103)⟩,⟨⟨Z455,(R (R Z4027 u26 26) u90 90),Z455,Z455⟩,Z1233,Z2241,(R u121 Z3144 121)⟩,⟨Z679,Z1536,Z2442,Z3385⟩,⟨(R u65 Z840 65),Z1757,Z2650,Z3614⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3840,(R Z191 u67 67),(R Z191 u67 67)⟩,Z1108,(R u121 Z2093 121),(R u128 Z2894 128)⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,(R Z1363 u28 28),Z2332,(R u128 Z3200 128)⟩,⟨(R u7 Z720 7),Z1565,(R u57 Z2493 57),Z3434⟩,⟨(R Z885 u26 26),Z1819,(R u101 Z2745 101),Z3656⟩⟩,⟨⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z3884,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,(R u7 Z1145 7),Z2140,(R u57 Z2926 57)⟩,⟨⟨(R Z541 u67 67),Z4143,(R Z541 u67 67),(R Z541 u67 67)⟩,Z1447,Z2365,(R u128 Z3247 128)⟩,⟨Z764,Z1604,Z2560,Z3503⟩,⟨Z932,(R u101 Z1891 101),Z2780,Z3715⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1570478 ok1570478)
